module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Karpiński, Marek Piotrów, "Reusing
   Comparator Networks in Pseudo-Boolean Encodings", arXiv:2205.04129,
   https://arxiv.org/abs/2205.04129, DOI: https://doi.org/10.1109/ICTAI56018.2022.00117.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04129.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range

/-!
# Comparator Networks, Direct Selectors, and Multi-Way Merging Network (Sections 2.1–2.2)

This module formalizes Subsections 2.1 (`\ref{ssec:4oe}`) and 2.2 (`\ref{ssec:mwmn}`) of Karpiński
and Piotrów (`arXiv:2205.04129`):

## Main definitions

* `Papers.arxiv_2205_04129.directSelectorClauses`, `directSelectorSat`: CNF clause encoding of
  the direct selection network of order `(n, k)` (`main.tex:258-268`).
* `Papers.arxiv_2205_04129.selectTopKNet`, `concreteFourWayMergerFamily`: concrete
  comparator-network top-`k` selector and `m`-merger family witnessing `IsMMerger` unconditionally.
* `Papers.arxiv_2205_04129.skipIndex`, `chunkFour`, `multiWayMergeStep`, `multiWayMerge`:
  Algorithm 1 (`multiWayMerge`, , `main.tex:358-392`).
* `Papers.arxiv_2205_04129.fourWaySelect`: 4-Way Merge Selection Network (`main.tex:283-294`).

## Main results

* `directSelectorClauses_card`, `directSelectorClauses_card_6_3`,
  `directSelectorClauses_card_full`, `directSelectorSat_iff`: exact clause counts (`∑ C(n, p)`,
  `41` for `(6, 3)`, `2^n - 1` for `(n, n)`) and semantics of direct selection networks.
* `selectTopKNet_isMMerger`: `selectTopKNet n k` is a genuine comparator-network `m`-merger of
  order `(n, k)` for all `m, n, k`.
* `multiWayMergeStep_lengths_antitone`: each iteration of Algorithm 1 preserves the non-increasing
  length ordering of input sequences (`main.tex:399-400`).
* `multiWayMerge_isTopKSorted`, `multiWayMerge_perm`: Theorem (`main.tex:394-396`) and
  specification (`main.tex:365`, `402-403`) — the output of Algorithm 1 is top-`k` sorted and a
  permutation of the inputs.
* `fourWaySelect_spec`, `fourWaySelect_example_18_6`: correctness of the 4-Way Merge Selection
  Network and verification of the `(18, 6)` example (`main.tex:302-310`).
-/

public section

namespace Papers.arxiv_2205_04129

/-! ### Direct selection network encoding (`main.tex:258-268`, `296-300`) -/

/-- The index subsets `I ⊆ Fin n` with `1 ≤ |I| ≤ k` parameterizing the clauses
`x_{i_1} ∧ … ∧ x_{i_p} ⇒ y_p` of the direct selection network of order `(n, k)`
(`main.tex:259-263`). -/
def directSelectorClauses (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun I => 1 ≤ I.card ∧ I.card ≤ k

/-- Satisfaction of the direct selection network clauses of order `(n, k)` under binary input
`x : Fin n → Bool` and output `y : Fin k → Bool` (`main.tex:262`). -/
def directSelectorSat {n k : ℕ} (x : Fin n → Bool) (y : Fin k → Bool) : Prop :=
  ∀ I, ∀ hI : I ∈ directSelectorClauses n k, (∀ i ∈ I, x i = true) →
    y ⟨I.card - 1, by
      simp only [directSelectorClauses, Finset.mem_filter] at hI
      omega⟩ = true

/-- The number of clauses in the direct selection network of order `(n, k)` is
`∑ p ∈ [1, k], n.choose p` (`main.tex:262-267`). -/
theorem directSelectorClauses_card (n k : ℕ) :
    (directSelectorClauses n k).card = ∑ p ∈ Finset.Icc 1 k, n.choose p := by
  have hpart : directSelectorClauses n k =
      (Finset.Icc 1 k).biUnion fun p => (Finset.univ : Finset (Fin n)).powersetCard p := by
    ext I
    simp only [directSelectorClauses, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨I.card, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨p, ⟨h1, h2⟩, hp⟩
      exact ⟨hp ▸ h1, hp ▸ h2⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp
  · intro p _ q _ hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro I hIp hIq
    rw [Finset.mem_powersetCard] at hIp hIq
    exact hpq (hIp.2.symm.trans hIq.2)

/-- Example (`main.tex:265-268`): the direct selector of order `(6, 3)` uses
`C(6, 1) + C(6, 2) + C(6, 3) = 41` clauses. -/
theorem directSelectorClauses_card_6_3 : (directSelectorClauses 6 3).card = 41 := by
  rw [directSelectorClauses_card]
  decide

/-- Remark (`main.tex:296-300`): the direct `n`-sorter (direct selector of order `(n, n)`) uses
`2^n - 1` clauses. -/
theorem directSelectorClauses_card_full (n : ℕ) :
    (directSelectorClauses n n).card = 2 ^ n - 1 := by
  rw [directSelectorClauses_card]
  have hsum : ∑ p ∈ Finset.range (n + 1), n.choose p = 2 ^ n := Nat.sum_range_choose n
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext p
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hsum
  simp only [Nat.choose_zero_right] at hsum
  omega

/-- Semantic characterization of the direct selection network clauses: `(x, y)` satisfies all
clauses iff whenever at least `p + 1` inputs are `true`, the output `y p` is `true`. -/
theorem directSelectorSat_iff {n k : ℕ} (x : Fin n → Bool) (y : Fin k → Bool) :
    directSelectorSat x y ↔
      ∀ p : Fin k, p.1 + 1 ≤ (Finset.univ.filter fun i => x i = true).card → y p = true := by
  constructor
  · intro hsat p hp
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hp
    have hImem : I ∈ directSelectorClauses n k := by
      simp only [directSelectorClauses, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
      omega
    have hItrue : ∀ i ∈ I, x i = true := fun i hi => (Finset.mem_filter.mp (hIsub hi)).2
    have hres := hsat I hImem hItrue
    have hidx : (⟨I.card - 1, by omega⟩ : Fin k) = p := Fin.ext (by change I.card - 1 = p.1; omega)
    simpa [hidx] using hres
  · intro h I hI hItrue
    simp only [directSelectorClauses, Finset.mem_filter] at hI
    have hsub : I ⊆ Finset.univ.filter fun i => x i = true := by
      intro i hi
      simp [hItrue i hi]
    have hcard : I.card ≤ (Finset.univ.filter fun i => x i = true).card := Finset.card_le_card hsub
    have hidx : (⟨I.card - 1, by omega⟩ : Fin k).1 + 1 ≤
        (Finset.univ.filter fun i => x i = true).card := by
      dsimp only
      omega
    exact h ⟨I.card - 1, by omega⟩ hidx

/-! ### Concrete comparator-network top-`k` selector and `m`-merger -/

/-- The comparator layer placing the maximum of wires `≥ i` onto wire `i` while leaving wires `< i`
untouched. -/
def selectWire (n : ℕ) (i : Fin n) : ComparatorNetwork n :=
  (List.finRange n).filterMap fun j => if h : i < j then some ⟨i, j, h⟩ else none

/-- A concrete comparator network on `n` wires that selects and sorts the top `k` elements into
non-increasing order. -/
def selectTopKNet (n k : ℕ) : ComparatorNetwork n :=
  ((List.finRange n).take k).flatMap (selectWire n)

private theorem eval_comparators_from_wire {n : ℕ} (i : Fin n) (cs : ComparatorNetwork n)
    (hupper : ∀ c ∈ cs, c.upper = i) (v : Fin n → Bool) :
    (∀ a : Fin n, a < i → ComparatorNetwork.eval cs v a = v a) ∧
    (v i ≤ ComparatorNetwork.eval cs v i) ∧
    (∀ c ∈ cs, ComparatorNetwork.eval cs v c.lower ≤ ComparatorNetwork.eval cs v i) ∧
    (∀ b : Fin n, i ≤ b → ∃ j : Fin n, i ≤ j ∧ ComparatorNetwork.eval cs v b = v j) := by
  induction cs generalizing v with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _
      simp
    · simp
    · intro _ hc
      cases hc
    · intro b hb
      exact ⟨b, hb, by simp⟩
  | cons c cs ih =>
    have hcu : c.upper = i := hupper c List.mem_cons_self
    have hrest : ∀ c' ∈ cs, c'.upper = i := fun c' hc' => hupper c' (List.mem_cons_of_mem c hc')
    obtain ⟨hpre, hmono, hlow, hsrc⟩ := ih hrest (c.apply v)
    have hv_lt : ∀ a : Fin n, a < i → c.apply v a = v a := fun a ha => by
      have hau : a ≠ c.upper := by rw [hcu]; exact ne_of_lt ha
      have hal : a ≠ c.lower := ne_of_lt (lt_trans ha (hcu ▸ c.lt))
      exact c.apply_other v hau hal
    have hvi : v i ≤ c.apply v i := by
      rw [← hcu, c.apply_upper]
      exact le_max_left _ _
    have hclow : c.apply v c.lower ≤ c.apply v i := by
      rw [c.apply_lower, ← hcu, c.apply_upper]
      exact le_trans (min_le_left _ _) (le_max_left _ _)
    have happly_src : ∀ b : Fin n, i ≤ b → ∃ j : Fin n, i ≤ j ∧ c.apply v b = v j := by
      intro b hb
      by_cases hbu : b = c.upper
      · subst hbu
        rw [c.apply_upper]
        rcases le_total (v c.upper) (v c.lower) with hle | hle
        · exact ⟨c.lower, le_of_lt (hcu ▸ c.lt), max_eq_right hle⟩
        · exact ⟨c.upper, le_of_eq hcu.symm, max_eq_left hle⟩
      · by_cases hbl : b = c.lower
        · subst hbl
          rw [c.apply_lower]
          rcases le_total (v c.upper) (v c.lower) with hle | hle
          · exact ⟨c.upper, le_of_eq hcu.symm, min_eq_left hle⟩
          · exact ⟨c.lower, le_of_lt (hcu ▸ c.lt), min_eq_right hle⟩
        · exact ⟨b, hb, c.apply_other v hbu hbl⟩
    have hclow_preserved :
        ComparatorNetwork.eval cs (c.apply v) c.lower ≤ ComparatorNetwork.eval cs (c.apply v) i :=
      by
        by_cases hmem : ∃ c' ∈ cs, c'.lower = c.lower
        · obtain ⟨c', hc', heq⟩ := hmem
          exact heq ▸ hlow c' hc'
        · have hfix : ∀ (ds : ComparatorNetwork n) (w : Fin n → Bool),
              (∀ d ∈ ds, d.upper = i) → (∀ d ∈ ds, d.lower ≠ c.lower) →
              ComparatorNetwork.eval ds w c.lower = w c.lower := by
            intro ds
            induction ds with
            | nil => intro _ _ _; simp
            | cons d ds ihd =>
              intro w hdu hdl
              have hdu' : d.upper = i := hdu d List.mem_cons_self
              have hne1 : c.lower ≠ d.upper := by rw [hdu', ← hcu]; exact ne_of_gt c.lt
              have hne2 : c.lower ≠ d.lower := Ne.symm (hdl d List.mem_cons_self)
              rw [ComparatorNetwork.eval_cons,
                ihd (d.apply w) (fun d' hd' => hdu d' (List.mem_cons_of_mem d hd'))
                  (fun d' hd' => hdl d' (List.mem_cons_of_mem d hd')),
                d.apply_other w hne1 hne2]
          have hEq := hfix cs (c.apply v) hrest (fun d hd heq => hmem ⟨d, hd, heq⟩)
          rw [hEq]
          exact le_trans hclow hmono
    refine ⟨fun a ha => by rw [ComparatorNetwork.eval_cons, hpre a ha, hv_lt a ha],
      by rw [ComparatorNetwork.eval_cons]; exact le_trans hvi hmono, ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · rw [ComparatorNetwork.eval_cons]
        exact hclow_preserved
      · rw [ComparatorNetwork.eval_cons]
        exact hlow c' hc'
    · intro b hb
      obtain ⟨m, hm, hbm⟩ := hsrc b hb
      obtain ⟨j, hj, hmj⟩ := happly_src m hm
      exact ⟨j, hj, by rw [ComparatorNetwork.eval_cons, hbm, hmj]⟩

private theorem selectWire_eval {n : ℕ} (i : Fin n) (v : Fin n → Bool) :
    (∀ a : Fin n, a < i → ComparatorNetwork.eval (selectWire n i) v a = v a) ∧
    (∀ b : Fin n, i < b →
      ComparatorNetwork.eval (selectWire n i) v b ≤ ComparatorNetwork.eval (selectWire n i) v i) ∧
    (∀ b : Fin n, i ≤ b →
      ∃ j : Fin n, i ≤ j ∧ ComparatorNetwork.eval (selectWire n i) v b = v j) := by
  have hupper : ∀ c ∈ selectWire n i, c.upper = i := by
    intro c hc
    simp only [selectWire, List.mem_filterMap, List.mem_finRange, true_and] at hc
    obtain ⟨j, hj⟩ := hc
    split_ifs at hj with h
    · injection hj with hc'
      rw [← hc']
  obtain ⟨hpre, _, hlow, hsrc⟩ := eval_comparators_from_wire i (selectWire n i) hupper v
  refine ⟨hpre, fun b hbi => ?_, hsrc⟩
  have hmem : (⟨i, b, hbi⟩ : Comparator n) ∈ selectWire n i := by
    simp only [selectWire, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨b, by simp [hbi]⟩
  exact hlow ⟨i, b, hbi⟩ hmem

private theorem eval_prefix_selectWire {n : ℕ} (r : ℕ) (v : Fin n → Bool) :
    ∀ a b : Fin n, a.1 < r → a < b →
      ComparatorNetwork.eval (((List.finRange n).take r).flatMap (selectWire n)) v b ≤
      ComparatorNetwork.eval (((List.finRange n).take r).flatMap (selectWire n)) v a := by
  induction r with
  | zero => intro a _ ha; omega
  | succ r ih =>
    by_cases hr : r < n
    · have htake : (List.finRange n).take (r + 1) =
          (List.finRange n).take r ++ [⟨r, hr⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hr])]
        simp
      rw [htake, List.flatMap_append, List.flatMap_singleton, ComparatorNetwork.eval_append]
      set w := ComparatorNetwork.eval (((List.finRange n).take r).flatMap (selectWire n)) v
      obtain ⟨hpre, hsel, hsrc⟩ := selectWire_eval ⟨r, hr⟩ w
      intro a b ha hab
      by_cases har : a.1 < r
      · have halt : a < ⟨r, hr⟩ := har
        rw [hpre a halt]
        by_cases hbr : b.1 < r
        · rw [hpre b hbr]
          exact ih a b har hab
        · have hge : ⟨r, hr⟩ ≤ b := le_of_not_gt hbr
          obtain ⟨j, hj, hbj⟩ := hsrc b hge
          rw [hbj]
          exact ih a j har (lt_of_lt_of_le halt hj)
      · have har_eq : a = ⟨r, hr⟩ := Fin.ext (by change a.1 = r; omega)
        subst har_eq
        exact hsel b hab
    · have htake : (List.finRange n).take (r + 1) = (List.finRange n).take r := by
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      rw [htake]
      intro a b _ hab
      exact ih a b (lt_of_lt_of_le a.2 (le_of_not_gt hr)) hab

/-- `selectTopKNet n k` produces a top-`k` sorted permutation of any binary input of length `n`. -/
theorem selectTopKNet_evalList_isTopKSorted (n k : ℕ) (x : BinSeq) (hx : x.length = n) :
    IsTopKSorted k ((selectTopKNet n k).evalList x hx) := by
  rw [isTopKSorted_iff_forall]
  intro i j hik hij
  simp only [Fin.getElem_fin, ComparatorNetwork.evalList_getElem]
  have hi : i.1 < n := by simpa [ComparatorNetwork.evalList_length] using i.2
  have hj : j.1 < n := by simpa [ComparatorNetwork.evalList_length] using j.2
  exact eval_prefix_selectWire k (fun t : Fin n => x[t.1]'(hx ▸ t.2))
    ⟨i.1, hi⟩ ⟨j.1, hj⟩ hik hij

/-- `selectTopKNet n k` is a genuine comparator-network `m`-merger of order `(n, k)` for every
`m`, `n`, and `k` (Definition 3, ). -/
theorem selectTopKNet_isMMerger (m n k : ℕ) : IsMMerger m n k (selectTopKNet n k) := by
  rw [isMMerger_iff]
  intro T _ _ hsum
  exact ⟨selectTopKNet_evalList_isTopKSorted n k T.flatten hsum,
    (selectTopKNet n k).evalList_perm T.flatten hsum⟩

/-- Concrete zero-axiom inhabitant of `FourWayMergerFamily` realized by `selectTopKNet`. -/
def concreteFourWayMergerFamily : FourWayMergerFamily where
  net _ n k := selectTopKNet n k
  isMMerger r n k _ _ := selectTopKNet_isMMerger r n k

/-! ### Algorithm 1: Multi-way Merging Network (, `main.tex:358-404`) -/

/-- A tuple of binary sequences is ordered in non-increasing order by length (`main.tex:363`). -/
def LengthsAntitone (T : List BinSeq) : Prop :=
  T.Pairwise fun a b => b.length ≤ a.length

/-- The skip condition checked at 1-based index `j` (`1 ≤ j ≤ |T| - 4`) in lines 5–6 of
Algorithm 1 (`main.tex:371-374`). -/
def skipCond (k : ℕ) (T : List BinSeq) (j : ℕ) : Bool :=
  decide (1 ≤ j ∧ j + 4 ≤ T.length ∧
    min (T.getD j []).length k + min (T.getD (j + 1) []).length k +
      min (T.getD (j + 2) []).length k + min (T.getD (j + 3) []).length k <
      min (T.getD (j - 1) []).length k)

/-- The skip index `s` computed in lines 4–6 of Algorithm 1 (`main.tex:370-375`): `0` if `|T| ≤ 4`
or no index satisfies the skip condition, and otherwise the largest `1 ≤ j ≤ |T| - 4` satisfying
`min(|x_j|, k) > ∑_{c ∈ {1,2,3,4}} min(|x_{j+c}|, k)`. -/
def skipIndex (k : ℕ) (T : List BinSeq) : ℕ :=
  if 4 < T.length then
    ((List.range (T.length - 3)).filter (skipCond k T)).foldl max 0
  else
    0

/-- Partition a list of binary sequences into consecutive groups of 4 followed by a final nonempty
remainder group of size `< 4` (lines 7–10 of Algorithm 1, `main.tex:376-383`). -/
def chunkFour : List BinSeq → List (List BinSeq)
  | [] => []
  | [a] => [[a]]
  | [a, b] => [[a, b]]
  | [a, b, c] => [[a, b, c]]
  | a :: b :: c :: d :: rest => [a, b, c, d] :: chunkFour rest

/-- One while-loop iteration of Algorithm 1 (`main.tex:370-388`): skips the first `s` sequences,
merges the remaining sequences in chunks of at most 4 via `M`, retains the top `k` elements of each
merged group, and aggregates the non-top-`k` elements into `out`. -/
def multiWayMergeStep (M : FourWayMergerFamily) (k : ℕ) (T : List BinSeq) (out : BinSeq) :
    List BinSeq × BinSeq :=
  let s := skipIndex k T
  let kept := T.take s
  let groups := chunkFour (T.drop s)
  let merged := groups.map fun g => (M.net g.length g.flatten.length k).evalList g.flatten rfl
  (kept ++ merged.map (List.take k), (merged.map (List.drop k)).flatten ++ out)

private theorem foldl_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hl x List.mem_cons_self)) fun y hy => hl y (List.mem_cons_of_mem x hy)

private theorem foldl_max_mem_or_eq {l : List ℕ} {a : ℕ} :
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih (a := max a x) with h | h
    · rw [List.foldl_cons, h]
      rcases le_total a x with hax | hxa
      · exact Or.inr (by rw [max_eq_right hax]; exact List.mem_cons_self)
      · exact Or.inl (max_eq_left hxa)
    · exact Or.inr (List.mem_cons_of_mem x h)

theorem skipIndex_eq_zero_of_le_four {k : ℕ} {T : List BinSeq} (h : T.length ≤ 4) :
    skipIndex k T = 0 := by
  simp [skipIndex, Nat.not_lt.mpr h]

theorem skipIndex_le_sub_four {k : ℕ} {T : List BinSeq} (h : 4 < T.length) :
    skipIndex k T ≤ T.length - 4 := by
  simp only [skipIndex, h, ↓reduceIte]
  refine foldl_max_le (Nat.zero_le _) fun j hj => ?_
  rw [List.mem_filter, List.mem_range] at hj
  omega

theorem skipIndex_spec_of_pos {k : ℕ} {T : List BinSeq} (hs : 0 < skipIndex k T) :
    4 < T.length ∧ skipCond k T (skipIndex k T) = true := by
  by_cases h4 : 4 < T.length
  · refine ⟨h4, ?_⟩
    have hmem : skipIndex k T ∈ (List.range (T.length - 3)).filter (skipCond k T) := by
      have hfold := foldl_max_mem_or_eq
        (l := (List.range (T.length - 3)).filter (skipCond k T)) (a := 0)
      rcases hfold with h0 | hmem
      · have : skipIndex k T = 0 := by simpa [skipIndex, h4] using h0
        omega
      · simpa [skipIndex, h4] using hmem
    exact (List.mem_filter.mp hmem).2
  · rw [skipIndex_eq_zero_of_le_four (Nat.le_of_not_lt h4)] at hs
    omega

theorem chunkFour_flatten (L : List BinSeq) : (chunkFour L).flatten = L := by
  match L with
  | [] => rfl
  | [a] => simp [chunkFour]
  | [a, b] => simp [chunkFour]
  | [a, b, c] => simp [chunkFour]
  | a :: b :: c :: d :: rest =>
    simp [chunkFour, chunkFour_flatten rest]

theorem chunkFour_mem_length_bounds {L g : List BinSeq} (hg : g ∈ chunkFour L) :
    1 ≤ g.length ∧ g.length ≤ 4 := by
  match L with
  | [] => simp [chunkFour] at hg
  | [a] => simp only [chunkFour, List.mem_singleton] at hg; subst hg; simp
  | [a, b] => simp only [chunkFour, List.mem_singleton] at hg; subst hg; simp
  | [a, b, c] => simp only [chunkFour, List.mem_singleton] at hg; subst hg; simp
  | a :: b :: c :: d :: rest =>
    simp only [chunkFour, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp
    · exact chunkFour_mem_length_bounds hg

theorem chunkFour_length_lt {L : List BinSeq} (hL : 1 < L.length) :
    (chunkFour L).length < L.length := by
  match L with
  | [] => simp at hL
  | [_] => simp at hL
  | [a, b] => simp [chunkFour]
  | [a, b, c] => simp [chunkFour]
  | a :: b :: c :: d :: rest =>
    simp only [chunkFour, List.length_cons]
    by_cases hrest : 1 < rest.length
    · have ih := chunkFour_length_lt hrest
      omega
    · match rest with
      | [] => simp [chunkFour]
      | [_] => simp [chunkFour]
      | _ :: _ :: _ => simp at hrest

theorem multiWayMergeStep_length_lt (M : FourWayMergerFamily) (k : ℕ)
    (T : List BinSeq) (out : BinSeq) (h : 1 < T.length) :
    (multiWayMergeStep M k T out).1.length < T.length := by
  simp only [multiWayMergeStep, List.length_append, List.length_take, List.length_map]
  set s := skipIndex k T
  by_cases h4 : 4 < T.length
  · have hs : s ≤ T.length - 4 := skipIndex_le_sub_four h4
    have hdrop : 1 < (T.drop s).length := by
      rw [List.length_drop]
      omega
    have hch := chunkFour_length_lt hdrop
    rw [List.length_drop] at hch
    omega
  · have hs0 : s = 0 := skipIndex_eq_zero_of_le_four (Nat.le_of_not_lt h4)
    have hdrop : 1 < (T.drop s).length := by simpa [hs0] using h
    have hch := chunkFour_length_lt hdrop
    simp only [hs0, List.drop_zero, Nat.min_eq_left (Nat.zero_le _), Nat.zero_add] at hch ⊢
    exact hch

/-- Algorithm 1 (`multiWayMerge`, , `main.tex:358-392`) while loop. -/
def multiWayMergeLoop (M : FourWayMergerFamily) (k : ℕ) (T : List BinSeq) (out : BinSeq) :
    BinSeq :=
  if 1 < T.length then
    let step := multiWayMergeStep M k T out
    multiWayMergeLoop M k step.1 step.2
  else
    match T with
    | [] => out
    | x :: _ => x ++ out
termination_by T.length
decreasing_by exact multiWayMergeStep_length_lt M k T out ‹1 < T.length›

/-- Algorithm 1 (`multiWayMerge`, , `main.tex:358-392`). -/
def multiWayMerge (M : FourWayMergerFamily) (k : ℕ) (T : List BinSeq) : BinSeq :=
  multiWayMergeLoop M k T []

private theorem chunkFour_head_le_of_antitone :
    ∀ {L : List BinSeq}, LengthsAntitone L →
      ∀ g ∈ chunkFour L, ∀ x ∈ L.head?, g.flatten.length ≤ 4 * x.length
  | [], _, g, hg => by simp [chunkFour] at hg
  | [a], _, g, hg => by
    simp only [chunkFour, List.mem_singleton] at hg
    subst hg
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    simp
    omega
  | [a, b], hant, g, hg => by
    simp only [chunkFour, List.mem_singleton] at hg
    subst hg
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rw [LengthsAntitone, List.pairwise_cons] at hant
    have hb : b.length ≤ a.length := hant.1 b List.mem_cons_self
    simp
    omega
  | [a, b, c], hant, g, hg => by
    simp only [chunkFour, List.mem_singleton] at hg
    subst hg
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rw [LengthsAntitone, List.pairwise_cons] at hant
    have hb : b.length ≤ a.length := hant.1 b List.mem_cons_self
    have hc : c.length ≤ a.length := hant.1 c (List.mem_cons_of_mem b List.mem_cons_self)
    simp
    omega
  | a :: b :: c :: d :: rest, hant, g, hg => by
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rw [LengthsAntitone, List.pairwise_cons] at hant
    have hb : b.length ≤ a.length := hant.1 b List.mem_cons_self
    have hc : c.length ≤ a.length := hant.1 c (by simp)
    have hd : d.length ≤ a.length := hant.1 d (by simp)
    simp only [chunkFour, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp
      omega
    · have hrest_ant : LengthsAntitone rest :=
        (((List.pairwise_cons.mp hant.2).2 |> List.pairwise_cons.mp).2 |> List.pairwise_cons.mp).2
      cases hrest_eq : rest with
      | nil => simp [hrest_eq, chunkFour] at hg
      | cons e es =>
        rw [hrest_eq] at hg hrest_ant
        have he : e.length ≤ a.length := hant.1 e (by simp [hrest_eq])
        have hrec := chunkFour_head_le_of_antitone hrest_ant g hg e (by simp)
        omega

private theorem chunkFour_flatten_lengths_antitone :
    ∀ {L : List BinSeq}, LengthsAntitone L →
      (chunkFour L).Pairwise fun g₁ g₂ => g₂.flatten.length ≤ g₁.flatten.length
  | [], _ => by simp [chunkFour]
  | [_], _ => by simp [chunkFour]
  | [_, _], _ => by simp [chunkFour]
  | [_, _, _], _ => by simp [chunkFour]
  | a :: b :: c :: d :: rest, hant => by
    simp only [chunkFour, List.pairwise_cons]
    have h1 := List.pairwise_cons.mp hant
    have h2 := List.pairwise_cons.mp h1.2
    have h3 := List.pairwise_cons.mp h2.2
    have h4 := List.pairwise_cons.mp h3.2
    have hda : d.length ≤ a.length := h1.1 d (by simp)
    have hdb : d.length ≤ b.length := h2.1 d (by simp)
    have hdc : d.length ≤ c.length := h3.1 d (by simp)
    refine ⟨fun g hg => ?_, chunkFour_flatten_lengths_antitone h4.2⟩
    cases hrest : rest with
    | nil => simp [hrest, chunkFour] at hg
    | cons e es =>
      rw [hrest] at hg h4
      have hed : e.length ≤ d.length := h4.1 e List.mem_cons_self
      have hge := chunkFour_head_le_of_antitone h4.2 g hg e (by simp)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
      omega

private theorem pairwise_append_of {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise R) (h₂ : l₂.Pairwise R) (hcross : ∀ a ∈ l₁, ∀ b ∈ l₂, R a b) :
    (l₁ ++ l₂).Pairwise R :=
  List.pairwise_append.mpr ⟨h₁, h₂, hcross⟩

/-- Proof sketch step (`main.tex:399-400`): every iteration of Algorithm 1 preserves the
non-increasing ordering of sequence lengths. -/
theorem multiWayMergeStep_lengths_antitone (M : FourWayMergerFamily) (k : ℕ)
    {T : List BinSeq} (hant : LengthsAntitone T) (out : BinSeq) :
    LengthsAntitone (multiWayMergeStep M k T out).1 := by
  simp only [multiWayMergeStep]
  set s := skipIndex k T
  set groups := chunkFour (T.drop s)
  set merged := groups.map fun g => (M.net g.length g.flatten.length k).evalList g.flatten rfl
  have hkept_ant : LengthsAntitone (T.take s) := hant.sublist (List.take_sublist s T)
  have hdrop_ant : LengthsAntitone (T.drop s) := hant.sublist (List.drop_sublist s T)
  have hgroups_ant : groups.Pairwise fun g₁ g₂ => g₂.flatten.length ≤ g₁.flatten.length :=
    chunkFour_flatten_lengths_antitone hdrop_ant
  have hmerged_take_ant : LengthsAntitone (merged.map (List.take k)) := by
    simp only [LengthsAntitone, merged, List.map_map, List.pairwise_map]
    refine hgroups_ant.imp fun {g₁ g₂} hlen => ?_
    simp only [Function.comp_apply, List.length_take, ComparatorNetwork.evalList_length]
    exact min_le_min_left k hlen
  refine pairwise_append_of hkept_ant hmerged_take_ant fun x hx y hy => ?_
  by_cases hs0 : s = 0
  · simp [hs0] at hx
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
    obtain ⟨h4, hcond⟩ := skipIndex_spec_of_pos hspos
    simp only [skipCond, decide_eq_true_eq] at hcond
    obtain ⟨hs1, hs4, hstrict⟩ := hcond
    obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx
    have hix_s : ix < s := by
      have := List.length_take_le s T
      omega
    have hix_len : ix < T.length := by omega
    have hx_ge : (T[s - 1]'(by omega)).length ≤ (T.take s)[ix].length := by
      rw [List.getElem_take]
      by_cases hEq : ix = s - 1
      · simp [hEq]
      · exact (List.pairwise_iff_getElem.mp hant) ix (s - 1) hix_len (by omega) (by omega)
    have hget_m1 : T.getD (s - 1) [] = T[s - 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hget_0 : T.getD s [] = T[s]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hget_1 : T.getD (s + 1) [] = T[s + 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hget_2 : T.getD (s + 2) [] = T[s + 2]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hget_3 : T.getD (s + 3) [] = T[s + 3]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    rw [hget_m1, hget_0, hget_1, hget_2, hget_3] at hstrict
    have hsum_lt : (T[s]'(by omega)).length + (T[s + 1]'(by omega)).length +
        (T[s + 2]'(by omega)).length + (T[s + 3]'(by omega)).length <
        (T[s - 1]'(by omega)).length := by
      omega
    have hdrop_eq : T.drop s =
        T[s]'(by omega) :: T[s + 1]'(by omega) :: T[s + 2]'(by omega) :: T[s + 3]'(by omega) ::
          T.drop (s + 4) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    simp only [merged, List.map_map, List.mem_map] at hy
    obtain ⟨g, hg, rfl⟩ := hy
    simp only [Function.comp_apply, List.length_take, ComparatorNetwork.evalList_length]
    have hg_le : g.flatten.length ≤
        (T[s]'(by omega)).length + (T[s + 1]'(by omega)).length +
        (T[s + 2]'(by omega)).length + (T[s + 3]'(by omega)).length := by
      have hgroups_eq : groups =
          [T[s]'(by omega), T[s + 1]'(by omega), T[s + 2]'(by omega), T[s + 3]'(by omega)] ::
            chunkFour (T.drop (s + 4)) := by
        change chunkFour (T.drop s) = _
        rw [hdrop_eq]
        rfl
      rw [hgroups_eq] at hgroups_ant hg
      rcases List.mem_cons.mp hg with rfl | hg_tail
      · simp [Nat.add_assoc]
      · have hle := (List.pairwise_cons.mp hgroups_ant).1 g hg_tail
        simpa [Nat.add_assoc] using hle
    exact le_trans (Nat.min_le_right _ _) (le_trans hg_le (le_trans (le_of_lt hsum_lt) hx_ge))

private theorem multiWayMergeStep_invariants (M : FourWayMergerFamily) (k : ℕ)
    {T : List BinSeq} {out : BinSeq}
    (htop : ∀ x ∈ T, IsTopKSorted k x)
    (hout_true : true ∈ out → k ≤ T.flatten.count true)
    (hout_ne : out ≠ [] → ∃ x ∈ T, k ≤ x.length) :
    let step := multiWayMergeStep M k T out
    (∀ x ∈ step.1, IsTopKSorted k x) ∧
    (step.1.flatten ++ step.2).Perm (T.flatten ++ out) ∧
    (true ∈ step.2 → k ≤ step.1.flatten.count true) ∧
    (step.2 ≠ [] → ∃ x ∈ step.1, k ≤ x.length) := by
  dsimp only [multiWayMergeStep]
  set s := skipIndex k T
  set groups := chunkFour (T.drop s)
  set merged := groups.map fun g => (M.net g.length g.flatten.length k).evalList g.flatten rfl
  have hgroup_top : ∀ g ∈ groups, ∀ x ∈ g, IsTopKSorted k x := by
    intro g hg x hx
    have hmem_drop : x ∈ T.drop s := by
      rw [← chunkFour_flatten (T.drop s)]
      exact List.mem_flatten.mpr ⟨g, hg, hx⟩
    exact htop x (List.mem_of_mem_drop hmem_drop)
  have hmerged_spec : ∀ g ∈ groups,
      IsTopKSorted k ((M.net g.length g.flatten.length k).evalList g.flatten rfl) ∧
      ((M.net g.length g.flatten.length k).evalList g.flatten rfl).Perm g.flatten := by
    intro g hg
    obtain ⟨hg1, hg4⟩ := chunkFour_mem_length_bounds hg
    exact (M.isMMerger g.length g.flatten.length k hg1 hg4).evalList_spec rfl
      (hgroup_top g hg) rfl
  have h1 : ∀ x ∈ T.take s ++ merged.map (List.take k), IsTopKSorted k x := by
    intro x hx
    rcases List.mem_append.mp hx with hxk | hxm
    · exact htop x (List.mem_of_mem_take hxk)
    · simp only [merged, List.map_map, List.mem_map] at hxm
      obtain ⟨g, hg, rfl⟩ := hxm
      exact (hmerged_spec g hg).1.take_isTopKSorted
  have hperm_take_drop : ∀ L : List BinSeq,
      ((L.map (List.take k)).flatten ++ (L.map (List.drop k)).flatten).Perm L.flatten := by
    intro L
    induction L with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.flatten_cons]
      have hmid :
          ((ys.map (List.take k)).flatten ++
            (y.drop k ++ (ys.map (List.drop k)).flatten)).Perm
          (y.drop k ++
            ((ys.map (List.take k)).flatten ++ (ys.map (List.drop k)).flatten)) := by
        rw [← List.append_assoc]
        have hcomm := List.perm_append_comm (l₁ := (ys.map (List.take k)).flatten)
          (l₂ := y.drop k)
        exact (hcomm.append_right _).trans (by rw [List.append_assoc])
      have hrearr :
          (y.take k ++ (ys.map (List.take k)).flatten ++
            (y.drop k ++ (ys.map (List.drop k)).flatten)).Perm
          ((y.take k ++ y.drop k) ++
            ((ys.map (List.take k)).flatten ++ (ys.map (List.drop k)).flatten)) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left (y.take k) hmid
      rw [List.take_append_drop] at hrearr
      exact hrearr.trans (List.Perm.append_left y ih)
  have hperm_merged_drop : merged.flatten.Perm (T.drop s).flatten := by
    have haux : ∀ gs : List (List BinSeq), (∀ g ∈ gs, g ∈ groups) →
        ((gs.map fun g => (M.net g.length g.flatten.length k).evalList g.flatten rfl).flatten).Perm
          gs.flatten.flatten := by
      intro gs hgs
      induction gs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.flatten_cons, List.flatten_append]
        exact (hmerged_spec g (hgs g List.mem_cons_self)).2.append
          (ih fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
    have h := haux groups (fun _ hg => hg)
    rwa [chunkFour_flatten] at h
  have h2 : ((T.take s ++ merged.map (List.take k)).flatten ++
      ((merged.map (List.drop k)).flatten ++ out)).Perm (T.flatten ++ out) := by
    have hstep1 :
        ((T.take s ++ merged.map (List.take k)).flatten ++
            ((merged.map (List.drop k)).flatten ++ out)) =
        (T.take s).flatten ++ (((merged.map (List.take k)).flatten ++
            (merged.map (List.drop k)).flatten) ++ out) := by
      simp [List.flatten_append, List.append_assoc]
    have hstep2 :
        ((T.take s).flatten ++ ((T.drop s).flatten ++ out)) = T.flatten ++ out := by
      have : (T.take s).flatten ++ (T.drop s).flatten = T.flatten := by
        rw [← List.flatten_append, List.take_append_drop]
      rw [← List.append_assoc, this]
    rw [hstep1, ← hstep2]
    exact List.Perm.append_left _
      (((hperm_take_drop merged).trans hperm_merged_drop).append_right out)
  have h3 : true ∈ (merged.map (List.drop k)).flatten ++ out →
      k ≤ (T.take s ++ merged.map (List.take k)).flatten.count true := by
    intro hmem
    have hsub : ∀ {L : List BinSeq} {z : BinSeq}, z ∈ L → z.count true ≤ L.flatten.count true := by
      intro L z hz
      induction L with
      | nil => cases hz
      | cons a as ih =>
        simp only [List.flatten_cons, List.count_append]
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · have := ih hz; omega
    rcases List.mem_append.mp hmem with hdrop | hold
    · rw [List.mem_flatten] at hdrop
      obtain ⟨d, hd, htrue⟩ := hdrop
      rw [List.mem_map] at hd
      obtain ⟨y, hy, rfl⟩ := hd
      rw [List.mem_map] at hy
      obtain ⟨g, hg, rfl⟩ := hy
      have htk := ((hmerged_spec g hg).1.drop_true_imp_take_count htrue).1
      have hy_mem : ((M.net g.length g.flatten.length k).evalList g.flatten rfl).take k ∈
          T.take s ++ merged.map (List.take k) :=
        List.mem_append_right (T.take s)
          (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩)
      have hle := hsub hy_mem
      omega
    · have hkT : k ≤ T.flatten.count true := hout_true hold
      by_cases hdrop_true : true ∈ (merged.map (List.drop k)).flatten
      · rw [List.mem_flatten] at hdrop_true
        obtain ⟨d, hd, htrue⟩ := hdrop_true
        rw [List.mem_map] at hd
        obtain ⟨y, hy, rfl⟩ := hd
        rw [List.mem_map] at hy
        obtain ⟨g, hg, rfl⟩ := hy
        have htk := ((hmerged_spec g hg).1.drop_true_imp_take_count htrue).1
        have hy_mem : ((M.net g.length g.flatten.length k).evalList g.flatten rfl).take k ∈
            T.take s ++ merged.map (List.take k) :=
          List.mem_append_right (T.take s)
            (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩)
        have hle := hsub hy_mem
        omega
      · have hzero : (merged.map (List.drop k)).flatten.count true = 0 :=
          List.count_eq_zero.mpr hdrop_true
        have hcnt_perm := h2.count_eq true
        simp only [List.count_append, hzero, Nat.zero_add] at hcnt_perm
        omega
  have h4 : (merged.map (List.drop k)).flatten ++ out ≠ [] →
      ∃ x ∈ T.take s ++ merged.map (List.take k), k ≤ x.length := by
    intro hne
    by_cases hdrop_ne : (merged.map (List.drop k)).flatten ≠ []
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hdrop_ne
      rw [List.mem_flatten] at hb
      obtain ⟨d, hd, hbd⟩ := hb
      rw [List.mem_map] at hd
      obtain ⟨y, hy, rfl⟩ := hd
      have hlen_drop : 0 < (y.drop k).length := List.length_pos_of_mem hbd
      rw [List.length_drop] at hlen_drop
      refine ⟨y.take k, List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩), ?_⟩
      rw [List.length_take]
      omega
    · have hout_ne' : out ≠ [] := by
        intro h0
        apply hne
        simp [not_not.mp hdrop_ne, h0]
      obtain ⟨x, hx, hxk⟩ := hout_ne hout_ne'
      have hx_split : x ∈ T.take s ∨ x ∈ T.drop s := by
        rw [← List.mem_append, List.take_append_drop]
        exact hx
      rcases hx_split with hxt | hxd
      · exact ⟨x, List.mem_append_left _ hxt, hxk⟩
      · rw [← chunkFour_flatten (T.drop s), List.mem_flatten] at hxd
        obtain ⟨g, hg, hxg⟩ := hxd
        have hglen : x.length ≤ g.flatten.length := by
          clear h1 h2 h3 hxk hg hdrop_ne hout_ne' hne
          induction g with
          | nil => cases hxg
          | cons a as ih =>
            simp only [List.flatten_cons, List.length_append]
            rcases List.mem_cons.mp hxg with rfl | hxg
            · omega
            · have := ih hxg; omega
        let y := (M.net g.length g.flatten.length k).evalList g.flatten rfl
        refine ⟨y.take k, List.mem_append_right _
          (List.mem_map.mpr ⟨y, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩), ?_⟩
        rw [List.length_take]
        have hylen : y.length = g.flatten.length := ComparatorNetwork.evalList_length _ _ _
        omega
  exact ⟨h1, h2, h3, h4⟩

private theorem multiWayMergeLoop_spec (M : FourWayMergerFamily) (k : ℕ)
    (T : List BinSeq) (out : BinSeq)
    (htop : ∀ x ∈ T, IsTopKSorted k x)
    (hout_true : true ∈ out → k ≤ T.flatten.count true)
    (hout_ne : out ≠ [] → ∃ x ∈ T, k ≤ x.length) :
    IsTopKSorted k (multiWayMergeLoop M k T out) ∧
      (multiWayMergeLoop M k T out).Perm (T.flatten ++ out) := by
  unfold multiWayMergeLoop
  split_ifs with h
  · have hinv := multiWayMergeStep_invariants M k htop hout_true hout_ne
    have ih := multiWayMergeLoop_spec M k (multiWayMergeStep M k T out).1
      (multiWayMergeStep M k T out).2 hinv.1 hinv.2.2.1 hinv.2.2.2
    exact ⟨ih.1, ih.2.trans hinv.2.1⟩
  · cases T with
    | nil =>
      have hout0 : out = [] := by
        by_contra hne
        obtain ⟨x, hx, _⟩ := hout_ne hne
        cases hx
      subst hout0
      simp
    | cons x rest =>
      cases rest with
      | nil =>
        dsimp only
        have hx : IsTopKSorted k x := htop x List.mem_cons_self
        refine ⟨?_, by simp⟩
        by_cases hout0 : out = []
        · simpa [hout0] using hx
        · obtain ⟨y, hy, hyk⟩ := hout_ne hout0
          have hyx : y = x := List.mem_singleton.mp hy
          subst y
          rw [isTopKSorted_iff_take]
          have htake_eq : (x ++ out).take k = x.take k := List.take_append_of_le_length hyk
          rw [htake_eq]
          refine ⟨hx.isSorted_take, ?_⟩
          by_cases htrue : true ∈ out
          · have hcnt_x : k ≤ x.count true := by simpa using hout_true htrue
            have hxt := ((isTopKSorted_iff_take k x).mp hx).2
            have hcnt_app : k ≤ (x ++ out).count true := by
              rw [List.count_append]
              omega
            omega
          · have hzero : out.count true = 0 := List.count_eq_zero.mpr htrue
            have hxt := ((isTopKSorted_iff_take k x).mp hx).2
            rw [List.count_append, hzero, Nat.add_zero]
            exact hxt
      | cons _ _ =>
        simp at h
termination_by T.length
decreasing_by exact multiWayMergeStep_length_lt M k T out ‹1 < T.length›

/-- Theorem (Section 2.2, `main.tex:394-396`): The output of Algorithm 1 (`multiWayMerge`) is
top-`k` sorted. -/
theorem multiWayMerge_isTopKSorted (M : FourWayMergerFamily) (k : ℕ)
    (T : List BinSeq) (htop : ∀ x ∈ T, IsTopKSorted k x) :
    IsTopKSorted k (multiWayMerge M k T) :=
  (multiWayMergeLoop_spec M k T [] htop (by simp) (by simp)).1

/-- Ensure clause of Algorithm 1 (`main.tex:365`, `402-403`): the output of Algorithm 1 is a
permutation of the concatenated input sequences. -/
theorem multiWayMerge_perm (M : FourWayMergerFamily) (k : ℕ)
    (T : List BinSeq) (htop : ∀ x ∈ T, IsTopKSorted k x) :
    (multiWayMerge M k T).Perm T.flatten := by
  rw [multiWayMerge]
  simpa using (multiWayMergeLoop_spec M k T [] htop (by simp) (by simp)).2

/-- Unconditional concrete instantiation of Theorem (Section 2.2) using
`concreteFourWayMergerFamily`. -/
theorem multiWayMerge_concrete_spec (k : ℕ) (T : List BinSeq)
    (htop : ∀ x ∈ T, IsTopKSorted k x) :
    IsTopKSorted k (multiWayMerge concreteFourWayMergerFamily k T) ∧
      (multiWayMerge concreteFourWayMergerFamily k T).Perm T.flatten :=
  ⟨multiWayMerge_isTopKSorted concreteFourWayMergerFamily k T htop,
   multiWayMerge_perm concreteFourWayMergerFamily k T htop⟩

/-! ### 4-Way Merge Selection Network (`main.tex:283-294`) and `(18, 6)` Example -/

/-- Split a binary sequence into consecutive chunks of length at most 5 (`main.tex:290-291`). -/
def chunkFive : BinSeq → List BinSeq
  | [] => []
  | a :: b :: c :: d :: e :: rest => [a, b, c, d, e] :: chunkFive rest
  | rem => [rem]

private theorem chunkFive_flatten (x : BinSeq) : (chunkFive x).flatten = x := by
  match x with
  | [] => rfl
  | [a] => simp [chunkFive]
  | [a, b] => simp [chunkFive]
  | [a, b, c] => simp [chunkFive]
  | [a, b, c, d] => simp [chunkFive]
  | a :: b :: c :: d :: e :: rest =>
    simp [chunkFive, chunkFive_flatten rest]

/-- The 4-Way Merge Selection Network (`main.tex:283-294`) selecting the top `k` sorted elements
from `x`: splits `x` into chunks of length at most 5, selects top `min(|chunk|, k)` via direct
comparator selection on each chunk, and merges via `multiWayMerge`. -/
def fourWaySelect (M : FourWayMergerFamily) (k : ℕ) (x : BinSeq) : BinSeq :=
  if k = 0 then x
  else if k = 1 then (selectTopKNet x.length 1).evalList x rfl
  else
    let sortedChunks := (chunkFive x).map fun c =>
      (selectTopKNet c.length (min c.length k)).evalList c rfl
    multiWayMerge M k sortedChunks

/-- Correctness of the 4-Way Merge Selection Network (`main.tex:283-294`): for any `M`, `k`, and
binary sequence `x`, the output is top-`k` sorted and a permutation of `x`. -/
theorem fourWaySelect_spec (M : FourWayMergerFamily) (k : ℕ) (x : BinSeq) :
    IsTopKSorted k (fourWaySelect M k x) ∧ (fourWaySelect M k x).Perm x := by
  unfold fourWaySelect
  split_ifs with hk0 hk1
  · subst hk0
    exact ⟨isTopKSorted_zero x, List.Perm.refl x⟩
  · subst hk1
    exact ⟨selectTopKNet_evalList_isTopKSorted x.length 1 x rfl,
      (selectTopKNet x.length 1).evalList_perm x rfl⟩
  · set chunks := (chunkFive x).map fun c =>
      (selectTopKNet c.length (min c.length k)).evalList c rfl
    have htop : ∀ y ∈ chunks, IsTopKSorted k y := by
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨c, _, rfl⟩ := hy
      set z := (selectTopKNet c.length (min c.length k)).evalList c rfl
      have hmin : IsTopKSorted (min c.length k) z :=
        selectTopKNet_evalList_isTopKSorted c.length (min c.length k) c rfl
      by_cases hck : c.length ≤ k
      · have hlen_le : z.length ≤ min c.length k := by
          rw [ComparatorNetwork.evalList_length]
          exact le_min le_rfl hck
        have hsort : IsSorted z := (isTopKSorted_of_length_le hlen_le).mp hmin
        exact hsort.isTopKSorted k
      · have hEq : min c.length k = k := Nat.min_eq_right (le_of_not_ge hck)
        rwa [hEq] at hmin
    have hperm_chunks : chunks.flatten.Perm x := by
      have haux : ∀ cs : List BinSeq,
          ((cs.map fun c => (selectTopKNet c.length (min c.length k)).evalList c rfl).flatten).Perm
            cs.flatten := by
        intro cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.flatten_cons]
          exact ((selectTopKNet c.length (min c.length k)).evalList_perm c rfl).append ih
      simpa [chunks, chunkFive_flatten] using haux (chunkFive x)
    exact ⟨multiWayMerge_isTopKSorted M k chunks htop,
      (multiWayMerge_perm M k chunks htop).trans hperm_chunks⟩

/-- Example (`main.tex:302-310`): the 4-Way Merge Selection Network with `n = 18, k = 6` on the
input `011000010000001011` selects all 6 ones into the first 6 output positions. -/
theorem fourWaySelect_example_18_6 (M : FourWayMergerFamily) :
    let input : BinSeq :=
      [false, true, true, false, false, false, false, true, false,
       false, false, false, false, false, true, false, true, true]
    (fourWaySelect M 6 input).take 6 = [true, true, true, true, true, true] := by
  intro input
  have hspec := fourWaySelect_spec M 6 input
  have hcnt : (fourWaySelect M 6 input).count true = 6 := by
    rw [hspec.2.count_eq true]
    decide
  have hlen : (fourWaySelect M 6 input).length = 18 := by
    rw [hspec.2.length_eq]
    rfl
  have htk := (isTopKSorted_iff_take 6 (fourWaySelect M 6 input)).mp hspec.1
  have hsort : IsSorted ((fourWaySelect M 6 input).take 6) := htk.1
  have htake_cnt : ((fourWaySelect M 6 input).take 6).count true = 6 := by
    rw [htk.2, hcnt]
    omega
  have htake_len : ((fourWaySelect M 6 input).take 6).length = 6 := by
    rw [List.length_take, hlen]
    omega
  rw [(isSorted_iff_eq_replicate _).mp hsort, htake_cnt, htake_len]
  rfl

end Papers.arxiv_2205_04129
