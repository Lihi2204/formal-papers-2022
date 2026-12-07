module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Basic.Real.Basic

/-!
# Binary Trial Run Combinatorics and Alternating Composition Sums

This module develops the combinatorial foundation for `q`-binary trial waiting-time and
longest-run distributions on `List Bool`, connecting `(0, 1)`-pair counts and longest-run
statistics to bilinear `q`-weighted sums over positive and weak integer compositions.

## Main declarations

- `allBoolWords`, `zeroOnePairs`, `listLongestRun`:
  boolean words of fixed length, `(false, true)` pair counts, longest contiguous runs, and
  stopping-time suffix decompositions.
- `boundedPosCompositions`, `exceedsCompositions`, `liftInt`, `boundedPosCompositionsInt`,
  `posCompositionsOfLengthInt`, `exceedsCompositionsInt`:
  bounded, unrestricted, and threshold-exceeding positive compositions and their `ℤ`-sum lifts.
- `exp00`, `exp10`, `exp11`, `exp01`, `runPairQSum`, `runPairStepX`:
  alternating run-pair exponents, bilinear `q`-sums, and two-sided step recurrences.

## Source correspondence

Staged source: `q-sooner_and_laterf_combine_2022-12-03.tex`
(`arXiv:2206.13053v6`):
- Sections 2–3 binary word statistics and stopping-time decompositions: `allBoolWords`,
  `zeroOnePairs`, `listLongestRun`.
- Section 3 positive composition families (`S_{r, s}^k`, line 1622) and bilinear recurrences:
  `boundedPosCompositions`, `exceedsCompositions`, `exp00`, `exp10`, `exp11`, `exp01`,
  `runPairQSum`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2206_13053

open Combinatorics

/-! ### Boolean words, `(0, 1)`-pair counts, and longest runs -/

/-- The finite set of all boolean words `w : List Bool` of length `n`. -/
def allBoolWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (allBoolWords n).image (List.cons false) ∪ (allBoolWords n).image (List.cons true)

theorem allBoolWords_def (n : ℕ) :
    allBoolWords n =
      match n with
      | 0 => {[]}
      | m + 1 =>
        (allBoolWords m).image (List.cons false) ∪ (allBoolWords m).image (List.cons true) := by
  cases n <;> rfl

@[simp] theorem allBoolWords_zero : allBoolWords 0 = {[]} := rfl

theorem allBoolWords_succ (n : ℕ) :
    allBoolWords (n + 1) =
      (allBoolWords n).image (List.cons false) ∪ (allBoolWords n).image (List.cons true) := rfl

@[simp, grind =]
theorem mem_allBoolWords_iff {n : ℕ} {w : List Bool} :
    w ∈ allBoolWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allBoolWords_zero, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allBoolWords_succ, Finset.mem_union, Finset.mem_image, ih]
    refine ⟨by rintro (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩) <;> simp, fun hlen ↦ ?_⟩
    rcases w with _ | ⟨b, u⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases b
      · exact Or.inl ⟨u, hlen, rfl⟩
      · exact Or.inr ⟨u, hlen, rfl⟩

/-- The number of ordered index pairs `i < j` in `w : List Bool` with `w[i]? = some false` and
`w[j]? = some true`, which equals the exponent of `q` in the `q`-binary trial weight of `w`. -/
def zeroOnePairs : List Bool → ℕ
  | [] => 0
  | false :: w => w.count true + zeroOnePairs w
  | true :: w => zeroOnePairs w

theorem zeroOnePairs_def (w : List Bool) :
    zeroOnePairs w =
      match w with
      | [] => 0
      | false :: u => u.count true + zeroOnePairs u
      | true :: u => zeroOnePairs u := by
  cases w with | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] theorem zeroOnePairs_nil : zeroOnePairs [] = 0 := rfl

@[simp, grind =]
theorem zeroOnePairs_cons_false (w : List Bool) :
    zeroOnePairs (false :: w) = w.count true + zeroOnePairs w := rfl

@[simp, grind =]
theorem zeroOnePairs_cons_true (w : List Bool) :
    zeroOnePairs (true :: w) = zeroOnePairs w := rfl

@[simp]
theorem zeroOnePairs_singleton (b : Bool) : zeroOnePairs [b] = 0 := by
  cases b <;> simp

@[simp]
theorem zeroOnePairs_append (u v : List Bool) :
    zeroOnePairs (u ++ v) = zeroOnePairs u + zeroOnePairs v + u.count false * v.count true := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b <;> simp [ih, List.count_append]
    ring

theorem zeroOnePairs_append_true (w : List Bool) :
    zeroOnePairs (w ++ [true]) = zeroOnePairs w + w.count false := by
  simp [zeroOnePairs_append]

theorem zeroOnePairs_append_false (w : List Bool) :
    zeroOnePairs (w ++ [false]) = zeroOnePairs w := by
  simp [zeroOnePairs_append]

@[simp]
theorem zeroOnePairs_replicate (n : ℕ) (b : Bool) :
    zeroOnePairs (List.replicate n b) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => cases b <;> simp [List.replicate_succ, ih, List.count_replicate]

private lemma sum_range_getElem?_eq_count (b : Bool) (w : List Bool) :
    (∑ i ∈ Finset.range w.length, if w[i]? = some b then 1 else 0) = w.count b := by
  induction w with
  | nil => simp
  | cons c u ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, ih,
      List.count_cons]
    cases c <;> cases b <;> simp

/-- `zeroOnePairs w` equals the cardinality of ordered index pairs `(i, j)` in `range w.length`
with `i < j`, `w[i]? = some false`, and `w[j]? = some true`. -/
theorem zeroOnePairs_eq_card_filter (w : List Bool) :
    zeroOnePairs w =
      #((Finset.range w.length ×ˢ Finset.range w.length).filter fun p ↦
        p.1 < p.2 ∧ w[p.1]? = some false ∧ w[p.2]? = some true) := by
  rw [Finset.card_filter, Finset.sum_product]
  induction w with
  | nil => simp
  | cons b u ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have htop :
        (∑ x ∈ Finset.range (b :: u).length,
          if 0 < x ∧ (b :: u)[0]? = some false ∧ (b :: u)[x]? = some true then 1 else 0) =
        if b = false then u.count true else 0 := by
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [Nat.succ_pos, true_and, List.getElem?_cons_zero, Option.some.injEq,
        List.getElem?_cons_succ, lt_self_iff_false, false_and, ↓reduceIte, add_zero]
      cases b
      · simpa using sum_range_getElem?_eq_count true u
      · simp
    have hrest :
        (∑ i ∈ Finset.range u.length, ∑ j ∈ Finset.range (b :: u).length,
          if i + 1 < j ∧ (b :: u)[i + 1]? = some false ∧ (b :: u)[j]? = some true then 1 else 0) =
        zeroOnePairs u := by
      rw [ih]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.length_cons, Finset.sum_range_succ']
      simp
    simp only [List.length_cons] at htop hrest
    dsimp only
    rw [htop, hrest]
    cases b <;> simp [Nat.add_comm]

/-- The maximum length `m` of a contiguous run `List.replicate m b` occurring as an infix of `w`. -/
def listLongestRun (b : Bool) (w : List Bool) : ℕ :=
  ((Finset.range (w.length + 1)).filter fun m ↦ List.replicate m b <:+: w).sup id

theorem listLongestRun_def (b : Bool) (w : List Bool) :
    listLongestRun b w =
      ((Finset.range (w.length + 1)).filter fun m ↦ List.replicate m b <:+: w).sup id := rfl

theorem le_listLongestRun_iff {b : Bool} {k : ℕ} {w : List Bool} :
    k ≤ listLongestRun b w ↔ List.replicate k b <:+: w := by
  constructor
  · intro hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · by_contra hnot
      have hsup : listLongestRun b w ≤ k - 1 := by
        rw [listLongestRun_def, Finset.sup_le_iff]
        intro m hm
        rw [Finset.mem_filter] at hm
        dsimp only [id]
        by_contra hlt
        have hkm : k ≤ m := by omega
        have hrep : List.replicate m b = List.replicate k b ++ List.replicate (m - k) b := by
          rw [← List.replicate_add, Nat.add_sub_of_le hkm]
        exact hnot ((hrep ▸ List.prefix_append _ _).isInfix.trans hm.2)
      omega
  · intro hinf
    have hlen : k ≤ w.length := by simpa using hinf.length_le
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hinf⟩)

theorem listLongestRun_le_iff {b : Bool} {k : ℕ} {w : List Bool} :
    listLongestRun b w ≤ k ↔ ¬ List.replicate (k + 1) b <:+: w := by
  rw [← not_lt, ← Nat.succ_le_iff, le_listLongestRun_iff]

theorem listLongestRun_lt_iff {b : Bool} {k : ℕ} {w : List Bool} :
    listLongestRun b w < k ↔ ¬ List.replicate k b <:+: w := by
  rw [← not_le, le_listLongestRun_iff]

theorem listLongestRun_eq_iff {b : Bool} {k : ℕ} {w : List Bool} :
    listLongestRun b w = k ↔
      List.replicate k b <:+: w ∧ ¬ List.replicate (k + 1) b <:+: w := by
  rw [le_antisymm_iff, and_comm, le_listLongestRun_iff, listLongestRun_le_iff]

theorem listLongestRun_mono_infix {b : Bool} {u v : List Bool} (h : u <:+: v) :
    listLongestRun b u ≤ listLongestRun b v :=
  le_listLongestRun_iff.mpr ((le_listLongestRun_iff.mp le_rfl).trans h)

theorem listLongestRun_le_length (b : Bool) (w : List Bool) :
    listLongestRun b w ≤ w.length := by
  simpa using (le_listLongestRun_iff.mp (le_refl (listLongestRun b w))).length_le

@[simp]
theorem listLongestRun_nil (b : Bool) : listLongestRun b [] = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using listLongestRun_le_length b [])

@[simp]
theorem listLongestRun_replicate_self (n : ℕ) (b : Bool) :
    listLongestRun b (List.replicate n b) = n :=
  le_antisymm (by simpa using listLongestRun_le_length b (List.replicate n b))
    (le_listLongestRun_iff.mpr (List.infix_refl _))

@[simp]
theorem listLongestRun_replicate_not (n : ℕ) (b : Bool) :
    listLongestRun b (List.replicate n (!b)) = 0 := by
  refine Nat.eq_zero_of_le_zero (listLongestRun_le_iff.mpr fun ⟨s, t, h⟩ ↦ ?_)
  have hmem : b ∈ List.replicate n (!b) := by rw [← h]; simp
  rcases List.mem_replicate.mp hmem with ⟨_, hbeq⟩
  cases b <;> simp at hbeq

/-- Splitting `listLongestRun b` across an opposite-bit separator `!b`. -/
theorem listLongestRun_append_not_cons (b : Bool) (u v : List Bool) :
    listLongestRun b (u ++ (!b) :: v) = max (listLongestRun b u) (listLongestRun b v) := by
  refine le_antisymm ?_ (max_le
    (listLongestRun_mono_infix (List.prefix_append _ _).isInfix)
    (listLongestRun_mono_infix ((List.suffix_cons (!b) v).trans (List.suffix_append _ _)).isInfix))
  rw [le_max_iff, le_listLongestRun_iff, le_listLongestRun_iff]
  have hinf := le_listLongestRun_iff.mp (le_refl (listLongestRun b (u ++ (!b) :: v)))
  set k := listLongestRun b (u ++ (!b) :: v)
  rcases hinf with ⟨s, t, hst⟩
  by_cases h1 : s.length + k ≤ u.length
  · left
    have htake := congrArg (List.take u.length) hst
    rw [List.take_append_of_le_length le_rfl, List.take_length] at htake
    have hlen_eq : u.length = (s ++ List.replicate k b).length + (u.length - (s.length + k)) := by
      simp; omega
    rw [hlen_eq, List.take_append, List.take_of_length_le (by simp)] at htake
    exact ⟨s, t.take (u.length - (s.length + k)), by simpa [List.append_assoc] using htake⟩
  · by_cases h2 : u.length + 1 ≤ s.length
    · right
      have hdrop := congrArg (List.drop (u.length + 1)) hst
      have hu1 : u ++ (!b) :: v = (u ++ [!b]) ++ v := by simp
      rw [hu1] at hdrop
      have hlen_u1 : (u ++ [!b]).length = u.length + 1 := by simp
      rw [← hlen_u1, List.drop_left] at hdrop
      rw [hlen_u1, List.append_assoc, List.drop_append_of_le_length h2] at hdrop
      exact ⟨s.drop (u.length + 1), t, by simpa [List.append_assoc] using hdrop⟩
    · exfalso
      have hget := congrArg (fun l : List Bool ↦ l[u.length]?) hst
      have hrhs : (u ++ (!b) :: v)[u.length]? = some (!b) := by
        rw [List.getElem?_append_right le_rfl]; simp
      have hlhs : (s ++ List.replicate k b ++ t)[u.length]? = some b := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
          List.getElem?_replicate_of_lt (by omega)]
      rw [hlhs, hrhs] at hget
      cases b <;> simp at hget

@[simp]
theorem listLongestRun_not_cons (b : Bool) (v : List Bool) :
    listLongestRun b ((!b) :: v) = listLongestRun b v := by
  simpa using listLongestRun_append_not_cons b [] v

@[simp]
theorem listLongestRun_append_replicate_not (b : Bool) (u : List Bool) (m : ℕ) :
    listLongestRun b (u ++ List.replicate m (!b)) = listLongestRun b u := by
  induction m generalizing u with
  | zero => simp
  | succ m _ =>
    have hrep : u ++ List.replicate (m + 1) (!b) = u ++ (!b) :: List.replicate m (!b) := by
      simp [List.replicate_succ]
    rw [hrep, listLongestRun_append_not_cons, listLongestRun_replicate_not, Nat.max_zero]

@[simp]
theorem listLongestRun_replicate_not_append (b : Bool) (m : ℕ) (v : List Bool) :
    listLongestRun b (List.replicate m (!b) ++ v) = listLongestRun b v := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- Stopping-time suffix characterization on `w ++ [x]`. -/
theorem listLongestRun_append_singleton_ge_and_lt_iff {b x : Bool} {k : ℕ} (hk : 1 ≤ k)
    {w : List Bool} :
    k ≤ listLongestRun b (w ++ [x]) ∧ listLongestRun b w < k ↔
      x = b ∧ listLongestRun b w < k ∧
        List.replicate (k - 1) b <:+ w ∧ ¬ List.replicate k b <:+ w := by
  constructor
  · rintro ⟨hge, hlt⟩
    rw [le_listLongestRun_iff] at hge
    rw [listLongestRun_lt_iff] at hlt
    rcases hge with ⟨s, t, hst⟩
    rcases List.eq_nil_or_concat t with rfl | ⟨t', y, rfl⟩
    · simp only [List.append_nil] at hst
      have hrep : List.replicate k b = List.replicate (k - 1) b ++ [b] := by
        conv_lhs => rw [← Nat.sub_add_cancel hk]
        rw [List.replicate_succ']
      rw [hrep, ← List.append_assoc] at hst
      rcases List.append_inj' hst rfl with ⟨hsw, hbx⟩
      simp only [List.cons.injEq, and_true] at hbx
      refine ⟨hbx.symm, listLongestRun_lt_iff.mpr hlt, ⟨s, hsw⟩, fun hsuf ↦ hlt hsuf.isInfix⟩
    · exfalso
      simp only [List.concat_eq_append, ← List.append_assoc] at hst
      rcases List.append_inj' hst rfl with ⟨hw, _⟩
      exact hlt ⟨s, t', by simpa [List.append_assoc] using hw⟩
  · rintro ⟨rfl, hlt, ⟨u, rfl⟩, _⟩
    refine ⟨le_listLongestRun_iff.mpr ⟨u, [], ?_⟩, hlt⟩
    simp only [List.append_nil, List.append_assoc]
    congr 1
    rw [← List.replicate_succ', Nat.sub_add_cancel hk]

/-- Stopping-time prefix-and-run decomposition on `w ++ [x]`. -/
theorem listLongestRun_append_singleton_decomp_iff {b x : Bool} {k : ℕ} (hk : 1 ≤ k)
    {w : List Bool} :
    k ≤ listLongestRun b (w ++ [x]) ∧ listLongestRun b w < k ↔
      ∃ u : List Bool,
        w ++ [x] = u ++ List.replicate k b ∧
        u.length = w.length + 1 - k ∧
        listLongestRun b u < k ∧
        (1 ≤ u.length → u.getLast? = some (!b)) := by
  rw [listLongestRun_append_singleton_ge_and_lt_iff hk]
  constructor
  · rintro ⟨rfl, hlt, ⟨u, rfl⟩, hnotsuf⟩
    have hrep : List.replicate (k - 1) x ++ [x] = List.replicate k x := by
      rw [← List.replicate_succ', Nat.sub_add_cancel hk]
    refine ⟨u, by rw [List.append_assoc, hrep], by simp; omega,
      lt_of_le_of_lt (listLongestRun_mono_infix (List.prefix_append _ _).isInfix) hlt, fun hu ↦ ?_⟩
    have hne : u ≠ [] := List.ne_nil_of_length_pos hu
    rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne) with ⟨c, u', hrev⟩
    have hu_eq : u = u'.reverse ++ [c] := by simpa using congrArg List.reverse hrev
    rw [hu_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq]
    by_contra hcb
    have hcb' : c = x := by cases x <;> cases c <;> simp_all
    rw [hcb'] at hu_eq
    refine hnotsuf ⟨u'.reverse, ?_⟩
    have hcons : [x] ++ List.replicate (k - 1) x = List.replicate k x := by
      rw [List.cons_append, List.nil_append, ← List.replicate_succ, Nat.sub_add_cancel hk]
    rw [hu_eq, List.append_assoc, hcons]
  · rintro ⟨u, heq, _, hult, hlast⟩
    have hrep : List.replicate k b = List.replicate (k - 1) b ++ [b] := by
      conv_lhs => rw [← Nat.sub_add_cancel hk]
      rw [List.replicate_succ']
    rw [hrep, ← List.append_assoc] at heq
    rcases List.append_inj' heq rfl with ⟨hw, hxb⟩
    simp only [List.cons.injEq, and_true] at hxb
    subst hw
    have hlt_w : listLongestRun b (u ++ List.replicate (k - 1) b) < k := by
      rcases eq_or_ne u [] with rfl | hne
      · simp only [List.nil_append, listLongestRun_replicate_self]; omega
      · have hgl := hlast (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne))
        have hu_split : u = u.dropLast ++ [!b] := by
          have hdl := (List.dropLast_append_getLast hne).symm
          rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hgl
          rwa [hgl] at hdl
        have hcomb : u ++ List.replicate (k - 1) b =
            u.dropLast ++ (!b) :: List.replicate (k - 1) b := by
          conv_lhs => rw [hu_split]
          simp
        rw [hcomb, listLongestRun_append_not_cons, listLongestRun_replicate_self, max_lt_iff]
        exact ⟨lt_of_le_of_lt (listLongestRun_mono_infix
          (List.IsPrefix.isInfix ⟨[!b], hu_split.symm⟩)) hult, by omega⟩
    exact ⟨hxb, hlt_w, ⟨u, rfl⟩, fun hsuf ↦ (listLongestRun_lt_iff.mp hlt_w) hsuf.isInfix⟩

/-- Stopping-time decomposition directly on a word `v : List Bool` relative to `v.dropLast`. -/
theorem listLongestRun_dropLast_decomp_iff {b : Bool} {k : ℕ} (hk : 1 ≤ k) {v : List Bool} :
    k ≤ listLongestRun b v ∧ listLongestRun b v.dropLast < k ↔
      ∃ u : List Bool,
        v = u ++ List.replicate k b ∧
        u.length = v.length - k ∧
        listLongestRun b u < k ∧
        (1 ≤ u.length → u.getLast? = some (!b)) := by
  rcases List.eq_nil_or_concat v with rfl | ⟨w, x, rfl⟩
  · simp only [listLongestRun_nil, List.dropLast_nil]
    refine ⟨fun ⟨h, _⟩ ↦ by omega, fun ⟨u, h, _, _, _⟩ ↦ ?_⟩
    have hlen := congrArg List.length h; simp at hlen; omega
  · rw [List.concat_eq_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil x []),
      List.dropLast_singleton, List.append_nil, listLongestRun_append_singleton_decomp_iff hk]
    simp

/-! ### Positive composition families and integer-sum lifts -/

/-- Positive integer compositions of `m` of exact length `ℓ` whose parts are all `< k`. -/
def boundedPosCompositions (ℓ m k : ℕ) : Finset (List ℕ) :=
  (posCompositionsOfLength ℓ m).filter fun x ↦ ∀ v ∈ x, v < k

theorem boundedPosCompositions_def (ℓ m k : ℕ) :
    boundedPosCompositions ℓ m k =
      (posCompositionsOfLength ℓ m).filter fun x ↦ ∀ v ∈ x, v < k := rfl

@[simp, grind =]
theorem mem_boundedPosCompositions_iff {ℓ m k : ℕ} {x : List ℕ} :
    x ∈ boundedPosCompositions ℓ m k ↔
      x.length = ℓ ∧ (∀ v ∈ x, 1 ≤ v) ∧ (∀ v ∈ x, v < k) ∧ x.sum = m := by
  simp only [boundedPosCompositions, Finset.mem_filter, mem_posCompositionsOfLength_iff]; tauto

/-- Positive integer compositions of `r` of exact length `s` having at least one part `> k`. -/
def exceedsCompositions (r s k : ℕ) : Finset (List ℕ) :=
  (posCompositionsOfLength s r).filter fun x ↦ ∃ v ∈ x, k < v

theorem exceedsCompositions_def (r s k : ℕ) :
    exceedsCompositions r s k =
      (posCompositionsOfLength s r).filter fun x ↦ ∃ v ∈ x, k < v := rfl

@[simp, grind =]
theorem mem_exceedsCompositions_iff {r s k : ℕ} {x : List ℕ} :
    x ∈ exceedsCompositions r s k ↔
      x.length = s ∧ (∀ v ∈ x, 1 ≤ v) ∧ x.sum = r ∧ ∃ v ∈ x, k < v := by
  simp only [exceedsCompositions, Finset.mem_filter, mem_posCompositionsOfLength_iff]; tauto

@[simp]
theorem exceedsCompositions_zero_mid (r k : ℕ) : exceedsCompositions r 0 k = ∅ := by
  ext x
  simp only [mem_exceedsCompositions_iff, List.length_eq_zero_iff, Finset.notMem_empty, iff_false]
  rintro ⟨rfl, _, _, v, hv, _⟩; simp at hv

theorem disjoint_boundedPosCompositions_exceedsCompositions (s r k : ℕ) :
    Disjoint (boundedPosCompositions s r (k + 1)) (exceedsCompositions r s k) := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  rcases (mem_boundedPosCompositions_iff.mp hx1).2.2 with ⟨hlt, _⟩
  rcases (mem_exceedsCompositions_iff.mp hx2).2.2.2 with ⟨v, hv, hgt⟩
  have := hlt v hv; omega

/-- Disjoint partition of `posCompositionsOfLength s r` into parts `≤ k` vs some part `> k`. -/
theorem posCompositionsOfLength_eq_union_bounded_exceeds (s r k : ℕ) :
    posCompositionsOfLength s r =
      boundedPosCompositions s r (k + 1) ∪ exceedsCompositions r s k := by
  ext x
  simp only [Finset.mem_union, mem_posCompositionsOfLength_iff, mem_boundedPosCompositions_iff,
    mem_exceedsCompositions_iff]
  refine ⟨fun ⟨hlen, hpos, hsum⟩ ↦ ?_,
    by rintro (⟨hlen, hpos, _, hsum⟩ | ⟨hlen, hpos, hsum, _⟩) <;> exact ⟨hlen, hpos, hsum⟩⟩
  by_cases h : ∀ v ∈ x, v < k + 1
  · exact Or.inl ⟨hlen, hpos, h, hsum⟩
  · push Not at h
    rcases h with ⟨v, hv, hle⟩
    exact Or.inr ⟨hlen, hpos, hsum, v, hv, by omega⟩

/-- Lifts a `ℕ`-indexed composition family `F : ℕ → Finset (List ℕ)` to integer sums `m : ℤ`. -/
def liftInt (F : ℕ → Finset (List ℕ)) (m : ℤ) : Finset (List ℕ) :=
  if 0 ≤ m then F m.toNat else ∅

theorem liftInt_def (F : ℕ → Finset (List ℕ)) (m : ℤ) :
    liftInt F m = if 0 ≤ m then F m.toNat else ∅ := rfl

@[simp]
theorem liftInt_natCast (F : ℕ → Finset (List ℕ)) (m : ℕ) : liftInt F (m : ℤ) = F m := by
  simp [liftInt]

theorem liftInt_of_nonneg (F : ℕ → Finset (List ℕ)) {m : ℤ} (hm : 0 ≤ m) :
    liftInt F m = F m.toNat := by
  rw [liftInt, ite_eq_left hm]

@[simp]
theorem liftInt_of_lt_zero (F : ℕ → Finset (List ℕ)) {m : ℤ} (hm : m < 0) :
    liftInt F m = ∅ := by
  rw [liftInt, ite_eq_right (not_le.mpr hm)]

/-- Integer-sum lift of `Combinatorics.boundedPosCompositions`. -/
def boundedPosCompositionsInt (ℓ : ℕ) (m : ℤ) (k : ℕ) : Finset (List ℕ) :=
  liftInt (fun m' ↦ boundedPosCompositions ℓ m' k) m

theorem boundedPosCompositionsInt_def (ℓ : ℕ) (m : ℤ) (k : ℕ) :
    boundedPosCompositionsInt ℓ m k = liftInt (fun m' ↦ boundedPosCompositions ℓ m' k) m := rfl

/-- Integer-sum lift of `Combinatorics.posCompositionsOfLength`. -/
def posCompositionsOfLengthInt (ℓ : ℕ) (m : ℤ) : Finset (List ℕ) :=
  liftInt (posCompositionsOfLength ℓ) m

theorem posCompositionsOfLengthInt_def (ℓ : ℕ) (m : ℤ) :
    posCompositionsOfLengthInt ℓ m = liftInt (posCompositionsOfLength ℓ) m := rfl

/-- Integer-sum lift of `Combinatorics.exceedsCompositions`. -/
def exceedsCompositionsInt (r : ℤ) (s k : ℕ) : Finset (List ℕ) :=
  liftInt (fun r' ↦ exceedsCompositions r' s k) r

theorem exceedsCompositionsInt_def (r : ℤ) (s k : ℕ) :
    exceedsCompositionsInt r s k = liftInt (fun r' ↦ exceedsCompositions r' s k) r := rfl

@[simp]
theorem boundedPosCompositionsInt_natCast (ℓ m k : ℕ) :
    boundedPosCompositionsInt ℓ (m : ℤ) k = boundedPosCompositions ℓ m k := by
  simp [boundedPosCompositionsInt]

@[simp]
theorem posCompositionsOfLengthInt_natCast (ℓ m : ℕ) :
    posCompositionsOfLengthInt ℓ (m : ℤ) = posCompositionsOfLength ℓ m := by
  simp [posCompositionsOfLengthInt]

@[simp]
theorem exceedsCompositionsInt_natCast (r s k : ℕ) :
    exceedsCompositionsInt (r : ℤ) s k = exceedsCompositions r s k := by
  simp [exceedsCompositionsInt]

@[simp, grind =]
theorem mem_boundedPosCompositionsInt_iff {ℓ : ℕ} {m : ℤ} {k : ℕ} {x : List ℕ} :
    x ∈ boundedPosCompositionsInt ℓ m k ↔
      x.length = ℓ ∧ (∀ v ∈ x, 1 ≤ v) ∧ (∀ v ∈ x, v < k) ∧ (x.sum : ℤ) = m := by
  by_cases hm : 0 ≤ m
  · rw [boundedPosCompositionsInt, liftInt_of_nonneg _ hm, mem_boundedPosCompositions_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by omega
  · rw [boundedPosCompositionsInt, liftInt_of_lt_zero _ (lt_of_not_ge hm)]
    simp only [Finset.notMem_empty, false_iff]; rintro ⟨_, _, _, hsum⟩; omega

@[simp, grind =]
theorem mem_posCompositionsOfLengthInt_iff {ℓ : ℕ} {m : ℤ} {x : List ℕ} :
    x ∈ posCompositionsOfLengthInt ℓ m ↔
      x.length = ℓ ∧ (∀ v ∈ x, 1 ≤ v) ∧ (x.sum : ℤ) = m := by
  by_cases hm : 0 ≤ m
  · rw [posCompositionsOfLengthInt, liftInt_of_nonneg _ hm, mem_posCompositionsOfLength_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by omega
  · rw [posCompositionsOfLengthInt, liftInt_of_lt_zero _ (lt_of_not_ge hm)]
    simp only [Finset.notMem_empty, false_iff]; rintro ⟨_, _, hsum⟩; omega

@[simp, grind =]
theorem mem_exceedsCompositionsInt_iff {r : ℤ} {s k : ℕ} {x : List ℕ} :
    x ∈ exceedsCompositionsInt r s k ↔
      x.length = s ∧ (∀ v ∈ x, 1 ≤ v) ∧ (x.sum : ℤ) = r ∧ ∃ v ∈ x, k < v := by
  by_cases hr : 0 ≤ r
  · rw [exceedsCompositionsInt, liftInt_of_nonneg _ hr, mem_exceedsCompositions_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ by omega
  · rw [exceedsCompositionsInt, liftInt_of_lt_zero _ (lt_of_not_ge hr)]
    simp only [Finset.notMem_empty, false_iff]; rintro ⟨_, _, hsum, _⟩; omega

theorem boundedPosCompositionsInt_subset_pos (ℓ : ℕ) (m : ℤ) (k : ℕ) :
    boundedPosCompositionsInt ℓ m k ⊆ posCompositionsOfLengthInt ℓ m := fun _ hx ↦ by
  rcases mem_boundedPosCompositionsInt_iff.mp hx with ⟨hlen, hpos, _, hsum⟩
  exact mem_posCompositionsOfLengthInt_iff.mpr ⟨hlen, hpos, hsum⟩

theorem exceedsCompositionsInt_subset_pos (r : ℤ) (s k : ℕ) :
    exceedsCompositionsInt r s k ⊆ posCompositionsOfLengthInt s r := fun _ hx ↦ by
  rcases mem_exceedsCompositionsInt_iff.mp hx with ⟨hlen, hpos, hsum, _⟩
  exact mem_posCompositionsOfLengthInt_iff.mpr ⟨hlen, hpos, hsum⟩

theorem disjoint_boundedPosCompositionsInt_exceedsCompositionsInt (s : ℕ) (r : ℤ) (k : ℕ) :
    Disjoint (boundedPosCompositionsInt s r (k + 1)) (exceedsCompositionsInt r s k) := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  rcases (mem_boundedPosCompositionsInt_iff.mp hx1).2.2 with ⟨hlt, _⟩
  rcases (mem_exceedsCompositionsInt_iff.mp hx2).2.2.2 with ⟨v, hv, hgt⟩
  have := hlt v hv; omega

theorem posCompositionsOfLengthInt_eq_union_bounded_exceeds (s : ℕ) (r : ℤ) (k : ℕ) :
    posCompositionsOfLengthInt s r =
      boundedPosCompositionsInt s r (k + 1) ∪ exceedsCompositionsInt r s k := by
  by_cases hr : 0 ≤ r
  · rw [posCompositionsOfLengthInt, boundedPosCompositionsInt, exceedsCompositionsInt,
      liftInt_of_nonneg _ hr, liftInt_of_nonneg _ hr, liftInt_of_nonneg _ hr,
      posCompositionsOfLength_eq_union_bounded_exceeds]
  · have hlt := lt_of_not_ge hr
    rw [posCompositionsOfLengthInt, boundedPosCompositionsInt, exceedsCompositionsInt,
      liftInt_of_lt_zero _ hlt, liftInt_of_lt_zero _ hlt, liftInt_of_lt_zero _ hlt,
      Finset.union_empty]

@[simp]
theorem boundedPosCompositionsInt_zero_left (m : ℤ) (k : ℕ) :
    boundedPosCompositionsInt 0 m k = if m = 0 then {[]} else ∅ := by
  ext x
  split_ifs with hm
  · subst hm
    simp only [mem_boundedPosCompositionsInt_iff, List.length_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ by simp [h]⟩
  · simp only [mem_boundedPosCompositionsInt_iff, List.length_eq_zero_iff, Finset.notMem_empty,
      iff_false]
    rintro ⟨rfl, _, _, hsum⟩; exact hm hsum.symm

@[simp]
theorem posCompositionsOfLengthInt_zero_left (m : ℤ) :
    posCompositionsOfLengthInt 0 m = if m = 0 then {[]} else ∅ := by
  ext x
  split_ifs with hm
  · subst hm
    simp only [mem_posCompositionsOfLengthInt_iff, List.length_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ by simp [h]⟩
  · simp only [mem_posCompositionsOfLengthInt_iff, List.length_eq_zero_iff, Finset.notMem_empty,
      iff_false]
    rintro ⟨rfl, _, hsum⟩; exact hm hsum.symm

@[simp]
theorem exceedsCompositionsInt_zero_mid (r : ℤ) (k : ℕ) :
    exceedsCompositionsInt r 0 k = ∅ := by
  ext x
  simp only [mem_exceedsCompositionsInt_iff, List.length_eq_zero_iff, Finset.notMem_empty,
    iff_false]
  rintro ⟨rfl, _, _, v, hv, _⟩; simp at hv

theorem posCompositionsOfLengthInt_one_left (m : ℤ) :
    posCompositionsOfLengthInt 1 m = if 1 ≤ m then {[m.toNat]} else ∅ := by
  by_cases hm : 1 ≤ m
  · rw [posCompositionsOfLengthInt, liftInt_of_nonneg _ (by omega),
      posCompositionsOfLength_one_left, ite_eq_right (by omega), ite_eq_left hm]
  · ext x; rw [ite_eq_right hm]
    simp only [mem_posCompositionsOfLengthInt_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hlen, hpos, hsum⟩
    have := length_le_sum_of_forall_pos hpos; omega

theorem boundedPosCompositionsInt_one_left (m : ℤ) (k : ℕ) :
    boundedPosCompositionsInt 1 m k = if 1 ≤ m ∧ m < (k : ℤ) then {[m.toNat]} else ∅ := by
  ext x
  have hmem : x ∈ boundedPosCompositionsInt 1 m k ↔
      x ∈ posCompositionsOfLengthInt 1 m ∧ ∀ v ∈ x, v < k := by
    simp only [mem_boundedPosCompositionsInt_iff, mem_posCompositionsOfLengthInt_iff]; tauto
  rw [hmem, posCompositionsOfLengthInt_one_left]
  by_cases h2 : 1 ≤ m ∧ m < (k : ℤ)
  · rw [ite_eq_left h2.1, ite_eq_left h2]
    simp only [Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl v hv; rw [List.mem_singleton.mp hv]; omega
  · rw [ite_eq_right h2]
    by_cases h1 : 1 ≤ m
    · rw [ite_eq_left h1]
      simp only [Finset.mem_singleton, Finset.notMem_empty]
      exact ⟨fun ⟨hx, hk⟩ ↦ h2 ⟨h1, by subst hx; have := hk _ (List.mem_singleton_self _); omega⟩,
        False.elim⟩
    · rw [ite_eq_right h1]; simp

theorem exceedsCompositionsInt_one_mid (r : ℤ) (k : ℕ) :
    exceedsCompositionsInt r 1 k = if (k : ℤ) + 1 ≤ r then {[r.toNat]} else ∅ := by
  ext x
  have hmem : x ∈ exceedsCompositionsInt r 1 k ↔
      x ∈ posCompositionsOfLengthInt 1 r ∧ ∃ v ∈ x, k < v := by
    simp only [mem_exceedsCompositionsInt_iff, mem_posCompositionsOfLengthInt_iff]; tauto
  rw [hmem, posCompositionsOfLengthInt_one_left]
  by_cases h2 : (k : ℤ) + 1 ≤ r
  · rw [ite_eq_left (by omega : 1 ≤ r), ite_eq_left h2]
    simp only [Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact ⟨r.toNat, List.mem_singleton_self _, by omega⟩
  · rw [ite_eq_right h2]
    by_cases h1 : 1 ≤ r
    · rw [ite_eq_left h1]
      simp only [Finset.mem_singleton, Finset.notMem_empty]
      exact ⟨fun ⟨hx, v, hv, hkv⟩ ↦ h2 (by subst hx; rw [List.mem_singleton.mp hv] at hkv; omega),
        False.elim⟩
    · rw [ite_eq_right h1]; simp

/-- Exact nonemptiness criterion for `boundedPosCompositionsInt ℓ m k`. -/
@[simp]
theorem boundedPosCompositionsInt_nonempty_iff (ℓ : ℕ) (m : ℤ) (k : ℕ) :
    (boundedPosCompositionsInt ℓ m k).Nonempty ↔
      (ℓ : ℤ) ≤ m ∧ m ≤ (ℓ : ℤ) * (k - 1 : ℕ) := by
  induction ℓ generalizing m with
  | zero =>
    simp only [boundedPosCompositionsInt_zero_left, Nat.cast_zero, zero_mul]
    split_ifs with hm
    · subst hm; simp
    · simp; omega
  | succ ℓ ih =>
    constructor
    · rintro ⟨_ | ⟨a, x'⟩, hx⟩
      · simp at hx
      · rcases mem_boundedPosCompositionsInt_iff.mp hx with ⟨hlen, hpos, hlt, hsum⟩
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.sum_cons, Nat.cast_add] at *
        have ha1 := hpos a List.mem_cons_self
        have hak := hlt a List.mem_cons_self
        have hx' : x' ∈ boundedPosCompositionsInt ℓ (m - a) k :=
          mem_boundedPosCompositionsInt_iff.mpr ⟨hlen,
            fun v hv ↦ hpos v (List.mem_cons_of_mem a hv),
            fun v hv ↦ hlt v (List.mem_cons_of_mem a hv), by omega⟩
        rcases (ih (m - a)).mp ⟨x', hx'⟩ with ⟨hlo, hhi⟩
        have ha_hi : (a : ℤ) ≤ (k - 1 : ℕ) := by omega
        push_cast; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      push_cast at hlo hhi
      have hk2 : 1 ≤ k - 1 := by nlinarith
      let a : ℕ := min (k - 1) (m - ℓ).toNat
      have ha_int : (a : ℤ) = min ((k - 1 : ℕ) : ℤ) (m - ℓ) := by simp [a]; omega
      have hrem_lo : (ℓ : ℤ) ≤ m - a := by
        have : (a : ℤ) ≤ m - ℓ := ha_int ▸ min_le_right _ _; linarith
      have hrem_hi : m - a ≤ (ℓ : ℤ) * (k - 1 : ℕ) := by
        rcases min_cases ((k - 1 : ℕ) : ℤ) (m - ℓ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [ha_int, hmin]; linarith
        · rw [ha_int, hmin]
          have hk_int : (1 : ℤ) ≤ (k - 1 : ℕ) := by exact_mod_cast hk2
          nlinarith
      rcases (ih (m - a)).mpr ⟨hrem_lo, hrem_hi⟩ with ⟨x', hx'⟩
      rcases mem_boundedPosCompositionsInt_iff.mp hx' with ⟨hlen, hpos, hlt, hsum⟩
      refine ⟨a :: x', mem_boundedPosCompositionsInt_iff.mpr ⟨by simp [hlen], ?_, ?_, ?_⟩⟩
      · intro v hv; rcases List.mem_cons.mp hv with rfl | hv
        · exact le_min hk2 (by omega)
        · exact hpos v hv
      · intro v hv; rcases List.mem_cons.mp hv with rfl | hv
        · have : a ≤ k - 1 := min_le_left _ _; omega
        · exact hlt v hv
      · simp only [List.sum_cons, Nat.cast_add]; omega

/-- Exact nonemptiness criterion for `posCompositionsOfLengthInt ℓ m`. -/
@[simp]
theorem posCompositionsOfLengthInt_nonempty_iff (ℓ : ℕ) (m : ℤ) :
    (posCompositionsOfLengthInt ℓ m).Nonempty ↔
      (ℓ = 0 ∧ m = 0) ∨ (1 ≤ ℓ ∧ (ℓ : ℤ) ≤ m) := by
  cases ℓ with
  | zero =>
    rw [posCompositionsOfLengthInt_zero_left]
    split_ifs with hm <;> simp [hm]
  | succ ℓ =>
    simp only [Nat.succ_ne_zero, false_and, Nat.le_add_left, true_and, false_or]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hlo ↦ ?_⟩
    · rcases mem_posCompositionsOfLengthInt_iff.mp hx with ⟨hlen, hpos, hsum⟩
      have := length_le_sum_of_forall_pos hpos; omega
    · refine ⟨(m.toNat - ℓ) :: List.replicate ℓ 1, mem_posCompositionsOfLengthInt_iff.mpr
        ⟨by simp, fun v hv ↦ ?_, by simp; omega⟩⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · rw [(List.mem_replicate.mp hv).2]

/-- Exact nonemptiness criterion for `exceedsCompositionsInt r s k`. -/
@[simp]
theorem exceedsCompositionsInt_nonempty_iff (r : ℤ) (s k : ℕ) :
    (exceedsCompositionsInt r s k).Nonempty ↔ 1 ≤ s ∧ (s : ℤ) + k ≤ r := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨hs, hlo⟩ ↦ ?_⟩
  · rcases mem_exceedsCompositionsInt_iff.mp hx with ⟨hlen, hpos, hsum, v, hv, hkv⟩
    rcases List.append_of_mem hv with ⟨u₁, u₂, rfl⟩
    have hu1 := length_le_sum_of_forall_pos (K := u₁) fun z hz ↦ hpos z (by simp [hz])
    have hu2 := length_le_sum_of_forall_pos (K := u₂) fun z hz ↦ hpos z (by simp [hz])
    simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons] at hlen hsum
    exact ⟨by omega, by omega⟩
  · refine ⟨(r.toNat - (s - 1)) :: List.replicate (s - 1) 1,
      mem_exceedsCompositionsInt_iff.mpr ⟨by simp; omega, fun v hv ↦ ?_, by simp; omega,
        r.toNat - (s - 1), List.mem_cons_self, by omega⟩⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · rw [(List.mem_replicate.mp hv).2]

theorem foldr_max_lt_iff {k : ℕ} (hk : 1 ≤ k) (x : List ℕ) :
    x.foldr max 0 < k ↔ ∀ v ∈ x, v < k := by
  induction x with
  | nil => simp; omega
  | cons a u ih => simp only [List.foldr_cons, max_lt_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem le_foldr_max_iff {k : ℕ} (hk : 1 ≤ k) (x : List ℕ) :
    k ≤ x.foldr max 0 ↔ ∃ v ∈ x, k - 1 < v := by
  rw [← not_lt, foldr_max_lt_iff hk]; push Not
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ by omega

theorem filter_foldr_max_lt_posCompositionsOfLength {ℓ m k : ℕ} (hk : 1 ≤ k) :
    (posCompositionsOfLength ℓ m).filter (fun x ↦ x.foldr max 0 < k) =
      boundedPosCompositions ℓ m k := by
  ext x; simp [boundedPosCompositions_def, foldr_max_lt_iff hk]

theorem filter_le_foldr_max_posCompositionsOfLength {ℓ m k : ℕ} (hk : 1 ≤ k) :
    (posCompositionsOfLength ℓ m).filter (fun x ↦ k ≤ x.foldr max 0) =
      exceedsCompositions m ℓ (k - 1) := by
  ext x; simp [exceedsCompositions_def, le_foldr_max_iff hk]

private lemma sum_concat_bij {M : Type*} [AddCommMonoid M]
    (S : Finset (List ℕ)) (A : Finset ℕ) (S' : ℕ → Finset (List ℕ))
    (hne : ∀ x ∈ S, x ≠ [])
    (hmem : ∀ a x', x'.concat a ∈ S ↔ a ∈ A ∧ x' ∈ S' a) (f : List ℕ → M) :
    ∑ x ∈ S, f x = ∑ a ∈ A, ∑ x' ∈ S' a, f (x'.concat a) := by
  rw [← Finset.sum_sigma (s := A) (t := S') (f := fun p ↦ f (p.2.concat p.1))]
  refine Finset.sum_bij' (fun x _ ↦ (⟨x.getLastD 0, x.dropLast⟩ : Σ _ : ℕ, List ℕ))
    (fun p _ ↦ p.2.concat p.1)
    (fun x hx ↦ ?_) (fun p hp ↦ (hmem p.1 p.2).mpr (Finset.mem_sigma.mp hp))
    (fun x hx ↦ ?_) (fun ⟨a, x'⟩ _ ↦ by simp [List.concat_eq_append]) (fun x hx ↦ ?_)
  · rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
    · exact absurd rfl (hne [] hx)
    · have hlast : (x' ++ [a]).getLastD 0 = a := by simp
      simp only [Finset.mem_sigma, List.concat_eq_append, hlast,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil a []), List.dropLast_singleton,
        List.append_nil]
      exact (hmem a x').mp (by simpa [List.concat_eq_append] using hx)
  · rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
    · exact absurd rfl (hne [] hx)
    · simp [List.concat_eq_append]
  · rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
    · exact absurd rfl (hne [] hx)
    · simp [List.concat_eq_append]

/-- Splitting a sum over `boundedPosCompositionsInt (ℓ + 1) m k` by its last part. -/
theorem sum_boundedPosCompositionsInt_succ_concat {M : Type*} [AddCommMonoid M]
    (ℓ : ℕ) (m : ℤ) (k : ℕ) (f : List ℕ → M) :
    ∑ x ∈ boundedPosCompositionsInt (ℓ + 1) m k, f x =
      ∑ a ∈ Finset.Icc 1 (k - 1),
        ∑ x' ∈ boundedPosCompositionsInt ℓ (m - a) k, f (x'.concat a) := by
  refine sum_concat_bij _ _ _
    (fun x hx ↦ List.ne_nil_of_length_pos
      (by have := (mem_boundedPosCompositionsInt_iff.mp hx).1; omega))
    (fun a x' ↦ ?_) f
  simp only [mem_boundedPosCompositionsInt_iff, Finset.mem_Icc, List.concat_eq_append,
    List.length_append, List.length_singleton, Nat.add_right_cancel_iff, List.mem_append,
    List.mem_singleton, List.sum_append, List.sum_singleton, Nat.cast_add]
  refine ⟨fun ⟨rfl, hpos, hlt, hsum⟩ ↦ ⟨⟨hpos a (Or.inr rfl), by have := hlt a (Or.inr rfl); omega⟩,
      rfl, fun v hv ↦ hpos v (Or.inl hv), fun v hv ↦ hlt v (Or.inl hv), by omega⟩,
    fun ⟨⟨ha1, hak⟩, rfl, hpos, hlt, hsum⟩ ↦ ⟨rfl, fun v hv ↦ hv.elim (hpos v) (fun h ↦ h ▸ ha1),
      fun v hv ↦ hv.elim (hlt v) (fun h ↦ by omega), by omega⟩⟩

/-- Splitting a sum over `posCompositionsOfLengthInt (ℓ + 1) m` by its last part. -/
theorem sum_posCompositionsOfLengthInt_succ_concat {M : Type*} [AddCommMonoid M]
    (ℓ : ℕ) (m : ℤ) (f : List ℕ → M) :
    ∑ x ∈ posCompositionsOfLengthInt (ℓ + 1) m, f x =
      ∑ a ∈ Finset.Icc 1 (m - ℓ).toNat,
        ∑ x' ∈ posCompositionsOfLengthInt ℓ (m - a), f (x'.concat a) := by
  refine sum_concat_bij _ _ _
    (fun x hx ↦ List.ne_nil_of_length_pos
      (by have := (mem_posCompositionsOfLengthInt_iff.mp hx).1; omega))
    (fun a x' ↦ ?_) f
  simp only [mem_posCompositionsOfLengthInt_iff, Finset.mem_Icc, List.concat_eq_append,
    List.length_append, List.length_singleton, Nat.add_right_cancel_iff, List.mem_append,
    List.mem_singleton, List.sum_append, List.sum_singleton, Nat.cast_add]
  refine ⟨fun ⟨rfl, hpos, hsum⟩ ↦ ?_, fun ⟨⟨ha1, _⟩, rfl, hpos, hsum⟩ ↦
    ⟨rfl, fun v hv ↦ hv.elim (hpos v) (fun h ↦ h ▸ ha1), by omega⟩⟩
  have hxlen := length_le_sum_of_forall_pos (fun v hv ↦ hpos v (Or.inl hv))
  exact ⟨⟨hpos a (Or.inr rfl), by omega⟩, rfl, fun v hv ↦ hpos v (Or.inl hv), by omega⟩

/-- Splitting a sum over `exceedsCompositionsInt m (ℓ + 1) k` by its last part. -/
theorem sum_exceedsCompositionsInt_succ_concat {M : Type*} [AddCommMonoid M]
    (ℓ : ℕ) (m : ℤ) (k : ℕ) (f : List ℕ → M) :
    ∑ x ∈ exceedsCompositionsInt m (ℓ + 1) k, f x =
      (∑ a ∈ Finset.Icc 1 k,
        ∑ x' ∈ exceedsCompositionsInt (m - a) ℓ k, f (x'.concat a)) +
      (∑ a ∈ Finset.Icc (k + 1) (m - ℓ).toNat,
        ∑ x' ∈ posCompositionsOfLengthInt ℓ (m - a), f (x'.concat a)) := by
  let A := Finset.Icc 1 k ∪ Finset.Icc (k + 1) (m - ℓ).toNat
  let S' : ℕ → Finset (List ℕ) := fun a ↦
    if a ≤ k then exceedsCompositionsInt (m - a) ℓ k else posCompositionsOfLengthInt ℓ (m - a)
  have hbij : ∑ x ∈ exceedsCompositionsInt m (ℓ + 1) k, f x =
      ∑ a ∈ A, ∑ x' ∈ S' a, f (x'.concat a) := by
    refine sum_concat_bij _ A S'
      (fun x hx ↦ List.ne_nil_of_length_pos
        (by have := (mem_exceedsCompositionsInt_iff.mp hx).1; omega))
      (fun a x' ↦ ?_) f
    simp only [A, S', Finset.mem_union, Finset.mem_Icc, mem_exceedsCompositionsInt_iff,
      List.concat_eq_append, List.length_append, List.length_singleton, Nat.add_right_cancel_iff,
      List.mem_append, List.mem_singleton, List.sum_append, List.sum_singleton, Nat.cast_add]
    constructor
    · rintro ⟨rfl, hpos, hsum, v, hv, hkv⟩
      have ha1 := hpos a (Or.inr rfl)
      have hxlen := length_le_sum_of_forall_pos (fun z hz ↦ hpos z (Or.inl hz))
      by_cases hak : a ≤ k
      · rw [ite_eq_left hak, mem_exceedsCompositionsInt_iff]
        rcases hv with hv | rfl
        · exact ⟨Or.inl ⟨ha1, hak⟩, rfl, fun z hz ↦ hpos z (Or.inl hz), by omega, v, hv, hkv⟩
        · omega
      · rw [ite_eq_right hak, mem_posCompositionsOfLengthInt_iff]
        exact ⟨Or.inr ⟨by omega, by omega⟩, rfl, fun z hz ↦ hpos z (Or.inl hz), by omega⟩
    · rintro ⟨haA, hS'⟩
      by_cases hak : a ≤ k
      · rw [ite_eq_left hak, mem_exceedsCompositionsInt_iff] at hS'
        rcases hS' with ⟨rfl, hpos, hsum, v, hv, hkv⟩
        have ha1 : 1 ≤ a := by rcases haA with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        exact ⟨rfl, fun z hz ↦ hz.elim (hpos z) (fun h ↦ h ▸ ha1), by omega, v, Or.inl hv, hkv⟩
      · rw [ite_eq_right hak, mem_posCompositionsOfLengthInt_iff] at hS'
        rcases hS' with ⟨rfl, hpos, hsum⟩
        exact ⟨rfl, fun z hz ↦ hz.elim (hpos z) (fun h ↦ by omega), by omega,
          a, Or.inr rfl, by omega⟩
  rw [hbij, Finset.sum_union]
  · congr 1
    · exact Finset.sum_congr rfl fun a ha ↦ by simp only [S', ite_eq_left (Finset.mem_Icc.mp ha).2]
    · exact Finset.sum_congr rfl fun a ha ↦ by
        have hgt := (Finset.mem_Icc.mp ha).1
        simp only [S', ite_eq_right (by omega : ¬ a ≤ k)]
  · exact Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega

/-! ### Alternating run-pair exponents, bilinear `q`-sums, and word bijections -/

/-- `(0, 1)`-pair exponent for `(0, 0)`-alternating `0^{y₁} 1^{x₁} ⋯ 1^{x_{s-1}} 0^{y_s}`. -/
def exp00 (x y : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range x.length, (y.take (j + 1)).sum * x.getD j 0

/-- `(0, 1)`-pair exponent for `(1, 0)`-alternating `1^{x₁} 0^{y₁} ⋯ 1^{x_s} 0^{y_s}`. -/
def exp10 (x y : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range (x.length - 1), (y.take (j + 1)).sum * x.getD (j + 1) 0

/-- `(0, 1)`-pair exponent for `(1, 1)`-alternating `1^{x₁} 0^{y₁} ⋯ 0^{y_{s-1}} 1^{x_s}`. -/
def exp11 (x y : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range y.length, (y.take (j + 1)).sum * x.getD (j + 1) 0

/-- `(0, 1)`-pair exponent for `(0, 1)`-alternating `0^{y₁} 1^{x₁} ⋯ 0^{y_s} 1^{x_s}`. -/
def exp01 (x y : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range x.length, (y.take (j + 1)).sum * x.getD j 0

theorem exp00_def (x y : List ℕ) :
    exp00 x y = ∑ j ∈ Finset.range x.length, (y.take (j + 1)).sum * x.getD j 0 := rfl

theorem exp10_def (x y : List ℕ) :
    exp10 x y = ∑ j ∈ Finset.range (x.length - 1), (y.take (j + 1)).sum * x.getD (j + 1) 0 := rfl

theorem exp11_def (x y : List ℕ) :
    exp11 x y = ∑ j ∈ Finset.range y.length, (y.take (j + 1)).sum * x.getD (j + 1) 0 := rfl

theorem exp01_def (x y : List ℕ) :
    exp01 x y = ∑ j ∈ Finset.range x.length, (y.take (j + 1)).sum * x.getD j 0 := rfl

@[simp] theorem exp00_nil_left (y : List ℕ) : exp00 [] y = 0 := by simp [exp00]
@[simp] theorem exp10_nil_left (y : List ℕ) : exp10 [] y = 0 := by simp [exp10]
@[simp] theorem exp10_singleton_left (m : ℕ) (y : List ℕ) : exp10 [m] y = 0 := by simp [exp10]
@[simp] theorem exp11_nil_right (x : List ℕ) : exp11 x [] = 0 := by simp [exp11]
@[simp] theorem exp01_nil_left (y : List ℕ) : exp01 [] y = 0 := by simp [exp01]
@[simp] theorem exp01_singleton_singleton (m r : ℕ) : exp01 [m] [r] = r * m := by simp [exp01]

private lemma getD_concat_lt {x : List ℕ} {j : ℕ} (hj : j < x.length) (a d : ℕ) :
    (x.concat a).getD j d = x.getD j d := by
  simp [List.concat_eq_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private lemma getD_concat_length (x : List ℕ) (a d : ℕ) :
    (x.concat a).getD x.length d = a := by
  simp [List.concat_eq_append, List.getD_eq_getElem?_getD]

private lemma take_concat_of_le {y : List ℕ} {k : ℕ} (hk : k ≤ y.length) (b : ℕ) :
    (y.concat b).take k = y.take k := by
  simp [List.concat_eq_append, List.take_append_of_le_length hk]

theorem exp00_concat {x y : List ℕ} (hy : y.length = x.length + 1) (a b : ℕ) :
    exp00 (x.concat a) (y.concat b) = exp00 x y + y.sum * a := by
  rw [exp00, List.length_concat, Finset.sum_range_succ, getD_concat_length,
    take_concat_of_le (by omega), ← hy, List.take_length]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [take_concat_of_le (by omega), getD_concat_lt hj]

theorem exp10_concat {x y : List ℕ} (hx : 1 ≤ x.length) (hy : y.length = x.length) (a b : ℕ) :
    exp10 (x.concat a) (y.concat b) = exp10 x y + y.sum * a := by
  have hlen : (x.concat a).length - 1 = (x.length - 1) + 1 := by simp; omega
  rw [exp10, exp10, hlen, Finset.sum_range_succ, Nat.sub_add_cancel hx, getD_concat_length,
    take_concat_of_le (by omega), ← hy, List.take_length]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [take_concat_of_le (by omega), getD_concat_lt (by omega)]

theorem exp11_concat {x y : List ℕ} (hx : x.length = y.length + 1) (a b : ℕ) :
    exp11 (x.concat a) (y.concat b) = exp11 x y + (y.sum + b) * a := by
  rw [exp11, List.length_concat, Finset.sum_range_succ, ← hx, getD_concat_length]
  have htake : ((y.concat b).take x.length).sum = y.sum + b := by
    rw [hx, ← List.length_concat (a := b), List.take_length]; simp [List.concat_eq_append]
  rw [htake]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [take_concat_of_le (by omega), getD_concat_lt (by omega)]

theorem exp01_concat {x y : List ℕ} (hy : y.length = x.length) (a b : ℕ) :
    exp01 (x.concat a) (y.concat b) = exp01 x y + (y.sum + b) * a := by
  rw [exp01, List.length_concat, Finset.sum_range_succ, getD_concat_length]
  have htake : ((y.concat b).take (x.length + 1)).sum = y.sum + b := by
    rw [← hy, ← List.length_concat (a := b), List.take_length]; simp [List.concat_eq_append]
  rw [htake]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [take_concat_of_le (by omega), getD_concat_lt hj]

theorem exp00_cons_eq {x y : List ℕ} (hy : y.length = x.length) (b₀ : ℕ) :
    exp00 x (b₀ :: y) = b₀ * x.sum + exp10 x y := by
  rcases x with _ | ⟨a, x'⟩
  · simp
  · have hsum : ∑ j ∈ Finset.range x'.length, x'[j]?.getD 0 = x'.sum := by
      clear hy; induction x' with
      | nil => simp
      | cons c u ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
        simp [ih, Nat.add_comm]
    simp only [exp00, exp10, List.length_cons, Nat.add_sub_cancel, Finset.sum_range_succ',
      List.take_zero, List.sum_nil, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.take_succ_cons, List.sum_cons,
      List.getElem?_cons_succ]
    have hsplit :
        ∑ j ∈ Finset.range x'.length, (b₀ + (y.take (j + 1)).sum) * x'[j]?.getD 0 =
          b₀ * x'.sum + ∑ j ∈ Finset.range x'.length, (y.take (j + 1)).sum * x'[j]?.getD 0 := by
      simp only [Nat.add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    rw [hsplit]
    ring

theorem exp11_cons_eq {x y : List ℕ} (hx : x.length = y.length) (a₀ : ℕ) :
    exp11 (a₀ :: x) y = exp01 x y := by
  simp only [exp11, exp01, hx, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

theorem count_true_add_count_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b u ih =>
    cases b <;> simp only [List.count_cons, List.length_cons] <;>
      rw [beq_self_eq_true, ite_eq_left rfl] <;>
      simp [show (false == true) = false by rfl, show (true == false) = false by rfl] <;>
      omega

/-- Bilinear `q`-weighted sum `∑ x ∈ X, ∑ y ∈ Y, q ^ expFn x y` over composition pairs. -/
def runPairQSum (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (X Y : Finset (List ℕ)) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, q ^ expFn x y

theorem runPairQSum_def (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (X Y : Finset (List ℕ)) :
    runPairQSum q expFn X Y = ∑ x ∈ X, ∑ y ∈ Y, q ^ expFn x y := rfl

@[simp] theorem runPairQSum_empty_left (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    (Y : Finset (List ℕ)) : runPairQSum q expFn ∅ Y = 0 := by simp [runPairQSum]
@[simp] theorem runPairQSum_empty_right (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    (X : Finset (List ℕ)) : runPairQSum q expFn X ∅ = 0 := by simp [runPairQSum]
@[simp] theorem runPairQSum_singleton_singleton (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    (x y : List ℕ) : runPairQSum q expFn {x} {y} = q ^ expFn x y := by simp [runPairQSum]

theorem runPairQSum_union_left (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    {X₁ X₂ : Finset (List ℕ)} (h : Disjoint X₁ X₂) (Y : Finset (List ℕ)) :
    runPairQSum q expFn (X₁ ∪ X₂) Y = runPairQSum q expFn X₁ Y + runPairQSum q expFn X₂ Y :=
  Finset.sum_union h

theorem runPairQSum_union_right (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    (X : Finset (List ℕ)) {Y₁ Y₂ : Finset (List ℕ)} (h : Disjoint Y₁ Y₂) :
    runPairQSum q expFn X (Y₁ ∪ Y₂) = runPairQSum q expFn X Y₁ + runPairQSum q expFn X Y₂ := by
  simp only [runPairQSum, Finset.sum_union h, Finset.sum_add_distrib]

/-- Intermediate `X`-step sum `∑ x' ∈ U, ∑ y ∈ Y, q ^ expFn (x'.concat a) y` for modular
two-sided composition recurrences. -/
def runPairStepX (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (a : ℕ) (U Y : Finset (List ℕ)) : ℝ :=
  ∑ x' ∈ U, ∑ y ∈ Y, q ^ expFn (x'.concat a) y

theorem runPairStepX_def (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (a : ℕ)
    (U Y : Finset (List ℕ)) :
    runPairStepX q expFn a U Y = ∑ x' ∈ U, ∑ y ∈ Y, q ^ expFn (x'.concat a) y := rfl

theorem runPairQSum_bounded_left (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    (ℓ : ℕ) (m : ℤ) (k₁ : ℕ) (Y : Finset (List ℕ)) :
    runPairQSum q expFn (boundedPosCompositionsInt (ℓ + 1) m k₁) Y =
      ∑ a ∈ Finset.Icc 1 (k₁ - 1),
        runPairStepX q expFn a (boundedPosCompositionsInt ℓ (m - a) k₁) Y :=
  sum_boundedPosCompositionsInt_succ_concat ℓ m k₁ _

theorem runPairQSum_pos_left (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    (ℓ : ℕ) (m : ℤ) (Y : Finset (List ℕ)) :
    runPairQSum q expFn (posCompositionsOfLengthInt (ℓ + 1) m) Y =
      ∑ a ∈ Finset.Icc 1 (m - ℓ).toNat,
        runPairStepX q expFn a (posCompositionsOfLengthInt ℓ (m - a)) Y :=
  sum_posCompositionsOfLengthInt_succ_concat ℓ m _

theorem runPairQSum_exceeds_left (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    (ℓ : ℕ) (m : ℤ) (k₁ : ℕ) (Y : Finset (List ℕ)) :
    runPairQSum q expFn (exceedsCompositionsInt m (ℓ + 1) k₁) Y =
      (∑ a ∈ Finset.Icc 1 k₁,
        runPairStepX q expFn a (exceedsCompositionsInt (m - a) ℓ k₁) Y) +
      (∑ a ∈ Finset.Icc (k₁ + 1) (m - ℓ).toNat,
        runPairStepX q expFn a (posCompositionsOfLengthInt ℓ (m - a)) Y) :=
  sum_exceedsCompositionsInt_succ_concat ℓ m k₁ _

private lemma step_pair_factor (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (a b : ℕ)
    {ℓ_y : ℕ} {r : ℤ} {U V : Finset (List ℕ)}
    (hV : V ⊆ posCompositionsOfLengthInt ℓ_y (r - b)) (w : ℤ)
    (hstep : ∀ x' ∈ U, ∀ y' ∈ posCompositionsOfLengthInt ℓ_y (r - b),
      q ^ expFn (x'.concat a) (y'.concat b) = q ^ w * q ^ expFn x' y') :
    (∑ y' ∈ V, ∑ x' ∈ U, q ^ expFn (x'.concat a) (y'.concat b)) =
      q ^ w * runPairQSum q expFn U V := by
  rw [Finset.sum_comm, runPairQSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' hx' ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y' hy' ↦ hstep x' hx' y' (hV hy')

private lemma stepX_bounded_aux (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (a : ℕ)
    (ℓ_y : ℕ) (r : ℤ) (k₂ : ℕ) (U : Finset (List ℕ)) (w : ℕ → ℤ)
    (hstep : ∀ b : ℕ, ∀ x' ∈ U, ∀ y' ∈ posCompositionsOfLengthInt ℓ_y (r - b),
      q ^ expFn (x'.concat a) (y'.concat b) = q ^ w b * q ^ expFn x' y') :
    runPairStepX q expFn a U (boundedPosCompositionsInt (ℓ_y + 1) r k₂) =
      ∑ b ∈ Finset.Icc 1 (k₂ - 1),
        q ^ w b * runPairQSum q expFn U (boundedPosCompositionsInt ℓ_y (r - b) k₂) := by
  rw [runPairStepX, Finset.sum_comm, sum_boundedPosCompositionsInt_succ_concat]
  exact Finset.sum_congr rfl fun b _ ↦
    step_pair_factor q expFn a b (boundedPosCompositionsInt_subset_pos _ _ _) (w b) (hstep b)

private lemma stepX_pos_aux (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (a : ℕ)
    (ℓ_y : ℕ) (r : ℤ) (U : Finset (List ℕ)) (w : ℕ → ℤ)
    (hstep : ∀ b : ℕ, ∀ x' ∈ U, ∀ y' ∈ posCompositionsOfLengthInt ℓ_y (r - b),
      q ^ expFn (x'.concat a) (y'.concat b) = q ^ w b * q ^ expFn x' y') :
    runPairStepX q expFn a U (posCompositionsOfLengthInt (ℓ_y + 1) r) =
      ∑ b ∈ Finset.Icc 1 (r - ℓ_y).toNat,
        q ^ w b * runPairQSum q expFn U (posCompositionsOfLengthInt ℓ_y (r - b)) := by
  rw [runPairStepX, Finset.sum_comm, sum_posCompositionsOfLengthInt_succ_concat]
  exact Finset.sum_congr rfl fun b _ ↦
    step_pair_factor q expFn a b Finset.Subset.rfl (w b) (hstep b)

private lemma stepX_exceeds_aux (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) (a : ℕ)
    (ℓ_y : ℕ) (r : ℤ) (k₂ : ℕ) (U : Finset (List ℕ)) (w : ℕ → ℤ)
    (hstep : ∀ b : ℕ, ∀ x' ∈ U, ∀ y' ∈ posCompositionsOfLengthInt ℓ_y (r - b),
      q ^ expFn (x'.concat a) (y'.concat b) = q ^ w b * q ^ expFn x' y') :
    runPairStepX q expFn a U (exceedsCompositionsInt r (ℓ_y + 1) k₂) =
      (∑ b ∈ Finset.Icc 1 k₂,
        q ^ w b * runPairQSum q expFn U (exceedsCompositionsInt (r - b) ℓ_y k₂)) +
      (∑ b ∈ Finset.Icc (k₂ + 1) (r - ℓ_y).toNat,
        q ^ w b * runPairQSum q expFn U (posCompositionsOfLengthInt ℓ_y (r - b))) := by
  rw [runPairStepX, Finset.sum_comm, sum_exceedsCompositionsInt_succ_concat]
  congr 1
  · exact Finset.sum_congr rfl fun b _ ↦
      step_pair_factor q expFn a b (exceedsCompositionsInt_subset_pos _ _ _) (w b) (hstep b)
  · exact Finset.sum_congr rfl fun b _ ↦
      step_pair_factor q expFn a b Finset.Subset.rfl (w b) (hstep b)

private lemma hstep_exp00 (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt ℓ u) (r : ℤ) (a b : ℕ)
    {x' : List ℕ} (hx' : x' ∈ U) {y' : List ℕ}
    (hy' : y' ∈ posCompositionsOfLengthInt (ℓ + 1) (r - b)) :
    q ^ exp00 (x'.concat a) (y'.concat b) = q ^ ((a : ℤ) * (r - b)) * q ^ exp00 x' y' := by
  have hxlen := (mem_posCompositionsOfLengthInt_iff.mp (hU hx')).1
  rcases mem_posCompositionsOfLengthInt_iff.mp hy' with ⟨hylen, _, hysum⟩
  rw [exp00_concat (hylen.trans (congrArg (· + 1) hxlen.symm)), pow_add, mul_comm]
  have hw : (a : ℤ) * (r - b) = ((y'.sum * a : ℕ) : ℤ) := by rw [← hysum]; push_cast; ring
  rw [hw, zpow_natCast]

private lemma hstep_exp10 (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (r : ℤ) (a b : ℕ)
    {x' : List ℕ} (hx' : x' ∈ U) {y' : List ℕ}
    (hy' : y' ∈ posCompositionsOfLengthInt (ℓ + 1) (r - b)) :
    q ^ exp10 (x'.concat a) (y'.concat b) = q ^ ((a : ℤ) * (r - b)) * q ^ exp10 x' y' := by
  have hxlen := (mem_posCompositionsOfLengthInt_iff.mp (hU hx')).1
  rcases mem_posCompositionsOfLengthInt_iff.mp hy' with ⟨hylen, _, hysum⟩
  rw [exp10_concat (by omega) (hylen.trans hxlen.symm), pow_add, mul_comm]
  have hw : (a : ℤ) * (r - b) = ((y'.sum * a : ℕ) : ℤ) := by rw [← hysum]; push_cast; ring
  rw [hw, zpow_natCast]

private lemma hstep_exp11 (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (r : ℤ) (a b : ℕ)
    {x' : List ℕ} (hx' : x' ∈ U) {y' : List ℕ}
    (hy' : y' ∈ posCompositionsOfLengthInt ℓ (r - b)) :
    q ^ exp11 (x'.concat a) (y'.concat b) = q ^ (r * (a : ℤ)) * q ^ exp11 x' y' := by
  have hxlen := (mem_posCompositionsOfLengthInt_iff.mp (hU hx')).1
  rcases mem_posCompositionsOfLengthInt_iff.mp hy' with ⟨hylen, _, hysum⟩
  rw [exp11_concat (hxlen.trans (congrArg (· + 1) hylen.symm)), pow_add, mul_comm]
  have hr : r = (y'.sum : ℤ) + b := by omega
  have hw : r * (a : ℤ) = (((y'.sum + b) * a : ℕ) : ℤ) := by rw [hr]; push_cast; ring
  rw [hw, zpow_natCast]

private lemma hstep_exp01 (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (r : ℤ) (a b : ℕ)
    {x' : List ℕ} (hx' : x' ∈ U) {y' : List ℕ}
    (hy' : y' ∈ posCompositionsOfLengthInt (ℓ + 1) (r - b)) :
    q ^ exp01 (x'.concat a) (y'.concat b) = q ^ (r * (a : ℤ)) * q ^ exp01 x' y' := by
  have hxlen := (mem_posCompositionsOfLengthInt_iff.mp (hU hx')).1
  rcases mem_posCompositionsOfLengthInt_iff.mp hy' with ⟨hylen, _, hysum⟩
  rw [exp01_concat (hylen.trans hxlen.symm), pow_add, mul_comm]
  have hr : r = (y'.sum : ℤ) + b := by omega
  have hw : r * (a : ℤ) = (((y'.sum + b) * a : ℕ) : ℤ) := by rw [hr]; push_cast; ring
  rw [hw, zpow_natCast]

theorem runPairStepX_exp00_bounded (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt ℓ u) (a : ℕ) (r : ℤ) (k₂ : ℕ) :
    runPairStepX q exp00 a U (boundedPosCompositionsInt (ℓ + 2) r k₂) =
      ∑ b ∈ Finset.Icc 1 (k₂ - 1),
        q ^ ((a : ℤ) * (r - b)) *
          runPairQSum q exp00 U (boundedPosCompositionsInt (ℓ + 1) (r - b) k₂) :=
  stepX_bounded_aux q exp00 a (ℓ + 1) r k₂ U _ fun b _ hx' _ hy' ↦ hstep_exp00 q hU r a b hx' hy'

theorem runPairStepX_exp00_pos (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt ℓ u) (a : ℕ) (r : ℤ) :
    runPairStepX q exp00 a U (posCompositionsOfLengthInt (ℓ + 2) r) =
      ∑ b ∈ Finset.Icc 1 (r - (ℓ + 1 : ℕ)).toNat,
        q ^ ((a : ℤ) * (r - b)) *
          runPairQSum q exp00 U (posCompositionsOfLengthInt (ℓ + 1) (r - b)) :=
  stepX_pos_aux q exp00 a (ℓ + 1) r U _ fun b _ hx' _ hy' ↦ hstep_exp00 q hU r a b hx' hy'

theorem runPairStepX_exp00_exceeds (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt ℓ u) (a : ℕ) (r : ℤ) (k₂ : ℕ) :
    runPairStepX q exp00 a U (exceedsCompositionsInt r (ℓ + 2) k₂) =
      (∑ b ∈ Finset.Icc 1 k₂,
        q ^ ((a : ℤ) * (r - b)) *
          runPairQSum q exp00 U (exceedsCompositionsInt (r - b) (ℓ + 1) k₂)) +
      (∑ b ∈ Finset.Icc (k₂ + 1) (r - (ℓ + 1 : ℕ)).toNat,
        q ^ ((a : ℤ) * (r - b)) *
          runPairQSum q exp00 U (posCompositionsOfLengthInt (ℓ + 1) (r - b))) :=
  stepX_exceeds_aux q exp00 a (ℓ + 1) r k₂ U _ fun b _ hx' _ hy' ↦ hstep_exp00 q hU r a b hx' hy'

theorem runPairStepX_exp10_bounded (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (a : ℕ) (r : ℤ) (k₂ : ℕ) :
    runPairStepX q exp10 a U (boundedPosCompositionsInt (ℓ + 2) r k₂) =
      ∑ b ∈ Finset.Icc 1 (k₂ - 1),
        q ^ ((a : ℤ) * (r - b)) *
          runPairQSum q exp10 U (boundedPosCompositionsInt (ℓ + 1) (r - b) k₂) :=
  stepX_bounded_aux q exp10 a (ℓ + 1) r k₂ U _ fun b _ hx' _ hy' ↦ hstep_exp10 q hU r a b hx' hy'

theorem runPairStepX_exp10_pos (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (a : ℕ) (r : ℤ) :
    runPairStepX q exp10 a U (posCompositionsOfLengthInt (ℓ + 2) r) =
      ∑ b ∈ Finset.Icc 1 (r - (ℓ + 1 : ℕ)).toNat,
        q ^ ((a : ℤ) * (r - b)) *
          runPairQSum q exp10 U (posCompositionsOfLengthInt (ℓ + 1) (r - b)) :=
  stepX_pos_aux q exp10 a (ℓ + 1) r U _ fun b _ hx' _ hy' ↦ hstep_exp10 q hU r a b hx' hy'

theorem runPairStepX_exp10_exceeds (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (a : ℕ) (r : ℤ) (k₂ : ℕ) :
    runPairStepX q exp10 a U (exceedsCompositionsInt r (ℓ + 2) k₂) =
      (∑ b ∈ Finset.Icc 1 k₂,
        q ^ ((a : ℤ) * (r - b)) *
          runPairQSum q exp10 U (exceedsCompositionsInt (r - b) (ℓ + 1) k₂)) +
      (∑ b ∈ Finset.Icc (k₂ + 1) (r - (ℓ + 1 : ℕ)).toNat,
        q ^ ((a : ℤ) * (r - b)) *
          runPairQSum q exp10 U (posCompositionsOfLengthInt (ℓ + 1) (r - b))) :=
  stepX_exceeds_aux q exp10 a (ℓ + 1) r k₂ U _ fun b _ hx' _ hy' ↦ hstep_exp10 q hU r a b hx' hy'

theorem runPairStepX_exp11_bounded (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (a : ℕ) (r : ℤ) (k₂ : ℕ) :
    runPairStepX q exp11 a U (boundedPosCompositionsInt (ℓ + 1) r k₂) =
      ∑ b ∈ Finset.Icc 1 (k₂ - 1),
        q ^ (r * (a : ℤ)) *
          runPairQSum q exp11 U (boundedPosCompositionsInt ℓ (r - b) k₂) :=
  stepX_bounded_aux q exp11 a ℓ r k₂ U _ fun b _ hx' _ hy' ↦ hstep_exp11 q hU r a b hx' hy'

theorem runPairStepX_exp11_pos (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (a : ℕ) (r : ℤ) :
    runPairStepX q exp11 a U (posCompositionsOfLengthInt (ℓ + 1) r) =
      ∑ b ∈ Finset.Icc 1 (r - ℓ).toNat,
        q ^ (r * (a : ℤ)) *
          runPairQSum q exp11 U (posCompositionsOfLengthInt ℓ (r - b)) :=
  stepX_pos_aux q exp11 a ℓ r U _ fun b _ hx' _ hy' ↦ hstep_exp11 q hU r a b hx' hy'

theorem runPairStepX_exp11_exceeds (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (a : ℕ) (r : ℤ) (k₂ : ℕ) :
    runPairStepX q exp11 a U (exceedsCompositionsInt r (ℓ + 1) k₂) =
      (∑ b ∈ Finset.Icc 1 k₂,
        q ^ (r * (a : ℤ)) *
          runPairQSum q exp11 U (exceedsCompositionsInt (r - b) ℓ k₂)) +
      (∑ b ∈ Finset.Icc (k₂ + 1) (r - ℓ).toNat,
        q ^ (r * (a : ℤ)) *
          runPairQSum q exp11 U (posCompositionsOfLengthInt ℓ (r - b))) :=
  stepX_exceeds_aux q exp11 a ℓ r k₂ U _ fun b _ hx' _ hy' ↦ hstep_exp11 q hU r a b hx' hy'

theorem runPairStepX_exp01_bounded (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (a : ℕ) (r : ℤ) (k₂ : ℕ) :
    runPairStepX q exp01 a U (boundedPosCompositionsInt (ℓ + 2) r k₂) =
      ∑ b ∈ Finset.Icc 1 (k₂ - 1),
        q ^ (r * (a : ℤ)) *
          runPairQSum q exp01 U (boundedPosCompositionsInt (ℓ + 1) (r - b) k₂) :=
  stepX_bounded_aux q exp01 a (ℓ + 1) r k₂ U _ fun b _ hx' _ hy' ↦ hstep_exp01 q hU r a b hx' hy'

theorem runPairStepX_exp01_pos (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (a : ℕ) (r : ℤ) :
    runPairStepX q exp01 a U (posCompositionsOfLengthInt (ℓ + 2) r) =
      ∑ b ∈ Finset.Icc 1 (r - (ℓ + 1 : ℕ)).toNat,
        q ^ (r * (a : ℤ)) *
          runPairQSum q exp01 U (posCompositionsOfLengthInt (ℓ + 1) (r - b)) :=
  stepX_pos_aux q exp01 a (ℓ + 1) r U _ fun b _ hx' _ hy' ↦ hstep_exp01 q hU r a b hx' hy'

theorem runPairStepX_exp01_exceeds (q : ℝ) {ℓ : ℕ} {u : ℤ} {U : Finset (List ℕ)}
    (hU : U ⊆ posCompositionsOfLengthInt (ℓ + 1) u) (a : ℕ) (r : ℤ) (k₂ : ℕ) :
    runPairStepX q exp01 a U (exceedsCompositionsInt r (ℓ + 2) k₂) =
      (∑ b ∈ Finset.Icc 1 k₂,
        q ^ (r * (a : ℤ)) *
          runPairQSum q exp01 U (exceedsCompositionsInt (r - b) (ℓ + 1) k₂)) +
      (∑ b ∈ Finset.Icc (k₂ + 1) (r - (ℓ + 1 : ℕ)).toNat,
        q ^ (r * (a : ℤ)) *
          runPairQSum q exp01 U (posCompositionsOfLengthInt (ℓ + 1) (r - b))) :=
  stepX_exceeds_aux q exp01 a (ℓ + 1) r k₂ U _ fun b _ hx' _ hy' ↦ hstep_exp01 q hU r a b hx' hy'

end Papers.arxiv_2206_13053
