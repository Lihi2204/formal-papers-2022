module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import Mathlib.Data.List.Sublists
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.GetD

/-!
# Slicewise Polynomial-Time Constructive Pathwidth Approximation

For each fixed `p : ℕ`, this module constructs an explicit deterministic polynomial-time algorithm
`approxPathDecomp p : Cslib.Complexity.Graph → List (List ℕ)` (certified in
`Turing.MultiTapeTM.ComputableInPolyTime` under `encGraph`) which, given any graph `G` with
`G.induced.pathwidth ≤ p`, outputs a valid path decomposition of `G.induced` whose bags all have
cardinality at most `approxBagBound p` (`= (p ^ 2 + 5 * p + 2) / 2`).

The algorithm performs dynamic programming over pairs `(S, K)` where `S ⊆ V(G)` has size at most
`p + 1` and `K` is a connected component of `G \ S`, using the caterpillar component dichotomy:
at the first bag `B_{t'}` of a step-1 width-`≤ p` path decomposition meeting `K` in a single vertex
`v`, at most one connected component of `K \ {v}` has pathwidth `p`, while every other connected
component has pathwidth strictly less than `p` and is decomposed recursively.

This discharges the initial path-decomposition construction step of Theorem
(`fopathwidth.tex:1616–1623`) on multi-tape Turing machines under standard Lean axioms alone.
-/

public section

namespace Papers.arxiv_2210_09899

open scoped List

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Bag-size recurrence and encoded bag-list representation -/

/-- Bag-size upper bound produced by `approxPathDecomp p` on graphs of pathwidth at most `p`:
`approxBagBound 0 = 1` and `approxBagBound (p + 1) = approxBagBound p + p + 3`. -/
@[expose]
def approxBagBound : ℕ → ℕ
  | 0 => 1
  | p + 1 => approxBagBound p + p + 3

/-- Every `approxBagBound p` is at least `p + 1` (hence positive). -/
theorem succ_le_approxBagBound : ∀ p : ℕ, p + 1 ≤ approxBagBound p
  | 0 => le_rfl
  | p + 1 => by have := succ_le_approxBagBound p; simp [approxBagBound]; omega

/-- Binary encoding of path-decomposition bag lists (`List (List ℕ)`). -/
abbrev encBags : List (List ℕ) ↪ List Bool := encList (encList encNat)

/-- Binary encoding of a DP state `(S, K)` (separator list `S` and component list `K`). -/
abbrev encPWState : (List ℕ × List ℕ) ↪ List Bool := encPair (encList encNat) (encList encNat)

/-- Binary encoding of a DP table mapping solved states `(S, K)` to their bag lists. -/
abbrev encPWTable : List ((List ℕ × List ℕ) × List (List ℕ)) ↪ List Bool :=
  encList (encPair encPWState encBags)

/-- Length bound on `encBags` when every bag has encoded length at most `M`. -/
theorem length_encBags_le (bs : List (List ℕ)) (M : ℕ)
    (hbs : ∀ A ∈ bs, (encList encNat A).length ≤ M) :
    (encBags bs).length ≤ bs.length * (2 * M + 2) := by
  induction bs with
  | nil => simp [encBags]
  | cons A bs ih =>
    have hA := hbs A List.mem_cons_self
    have hr := ih fun B hB ↦ hbs B (List.mem_cons_of_mem _ hB)
    simp only [encBags, encList_cons, List.length_append, length_frame, List.length_cons] at hr ⊢
    nlinarith

/-- Exact encoded length formula for `encPWState`. -/
theorem length_encPWState (sk : List ℕ × List ℕ) :
    (encPWState sk).length =
      2 * (encList encNat sk.1).length + 1 + (encList encNat sk.2).length :=
  length_encPair sk

/-- Length bound on `encPWTable` when every entry has encoded length at most `M`. -/
theorem length_encPWTable_le (es : List ((List ℕ × List ℕ) × List (List ℕ))) (M : ℕ)
    (hes : ∀ e ∈ es, (encPair encPWState encBags e).length ≤ M) :
    (encPWTable es).length ≤ es.length * (2 * M + 2) := by
  induction es with
  | nil => simp [encPWTable]
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    have hr := ih fun e' h ↦ hes e' (List.mem_cons_of_mem _ h)
    simp only [encPWTable, encList_cons, List.length_append, length_frame, List.length_cons] at hr ⊢
    nlinarith

/-! ### Executable path-decomposition validator and bag deduplicator -/

/-- 4-state automaton step recognizing contiguous `true` runs in `List Bool`:
`0` = before any `true`, `1` = inside `true` run, `2` = after `true` run, `3` = non-contiguous. -/
@[expose]
def intervalStep (st : ℕ) (b : Bool) : ℕ :=
  if b then
    if st == 2 || st == 3 then 3 else 1
  else
    if st == 1 then 2 else st

/-- Executable contiguity test: returns `true` iff the `true` entries form a contiguous interval. -/
@[expose]
def intervalOkBool (bs : List Bool) : Bool :=
  bs.foldl intervalStep 0 != 3

private lemma intervalStep_le_three {st : ℕ} (h : st ≤ 3) (b : Bool) : intervalStep st b ≤ 3 := by
  unfold intervalStep; split_ifs <;> omega

private lemma foldl_intervalStep_eq_three (bs : List Bool) :
    ∀ {st : ℕ}, st = 3 → bs.foldl intervalStep st = 3 := by
  induction bs with
  | nil => intro _ h; exact h
  | cons b bs ih => intro st h; subst h; exact ih (by cases b <;> rfl)

private lemma foldl_intervalStep_of_two (bs : List Bool) :
    bs.foldl intervalStep 2 = if true ∈ bs then 3 else 2 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | false => simpa [intervalStep] using ih
    | true => simp [intervalStep, foldl_intervalStep_eq_three bs rfl]

private lemma foldl_intervalStep_of_one (bs : List Bool) :
    bs.foldl intervalStep 1 ≠ 3 ↔
      ∀ (i j : ℕ) (hi : i < bs.length) (hj : j < bs.length),
        i ≤ j → bs[j] = true → bs[i] = true := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [List.foldl_cons, show intervalStep 1 false = 2 from rfl,
        foldl_intervalStep_of_two, ne_eq]
      by_cases hmem : true ∈ bs
      · simp only [ite_eq_left hmem, not_true_eq_false, false_iff, not_forall]
        obtain ⟨k, hk, hbk⟩ := List.getElem_of_mem hmem
        exact ⟨0, k + 1, by simp, by simp [hk], Nat.zero_le _, by simpa using hbk, by simp⟩
      · simp only [ite_eq_right hmem, show (2 : ℕ) ≠ 3 by omega, not_false_eq_true, true_iff]
        intro i j hi hj _ hbj
        cases j with
        | zero => simp at hbj
        | succ j =>
          have : bs[j]'(by simpa using hj) = true := by simpa using hbj
          exact absurd (List.mem_of_getElem this) hmem
    | true =>
      simp only [List.foldl_cons, show intervalStep 1 true = 1 from rfl, ih]
      constructor
      · intro h i j hi hj hij hbj
        cases i with
        | zero => rfl
        | succ i =>
          cases j with
          | zero => omega
          | succ j =>
            exact h i j (by simpa using hi) (by simpa using hj) (by omega) (by simpa using hbj)
      · intro h i j hi hj hij hbj
        exact h (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega)
          (by simpa using hbj)

/-- Exact characterization of `intervalOkBool`: no `false` occurs between two `true` entries. -/
theorem intervalOkBool_eq_true_iff (bs : List Bool) :
    intervalOkBool bs = true ↔
      ∀ (a b c : ℕ) (ha : a < bs.length) (hb : b < bs.length) (hc : c < bs.length),
        a ≤ b → b ≤ c → bs[a] = true → bs[c] = true → bs[b] = true := by
  simp only [intervalOkBool, bne_iff_ne, ne_eq]
  induction bs with
  | nil => simp
  | cons x bs ih =>
    cases x with
    | false =>
      simp only [List.foldl_cons, show intervalStep 0 false = 0 from rfl, ih]
      constructor
      · intro h a b c ha hb hc hab hbc hba hbc'
        cases a with
        | zero => simp at hba
        | succ a =>
          cases b with
          | zero => omega
          | succ b =>
            cases c with
            | zero => omega
            | succ c =>
              exact h a b c (by simpa using ha) (by simpa using hb) (by simpa using hc)
                (by omega) (by omega) (by simpa using hba) (by simpa using hbc')
      · intro h a b c ha hb hc hab hbc hba hbc'
        exact h (a + 1) (b + 1) (c + 1) (by simpa using ha) (by simpa using hb)
          (by simpa using hc) (by omega) (by omega) (by simpa using hba) (by simpa using hbc')
    | true =>
      simp only [List.foldl_cons, show intervalStep 0 true = 1 from rfl,
        foldl_intervalStep_of_one]
      constructor
      · intro h a b c ha hb hc hab hbc _ hbc'
        cases b with
        | zero => rfl
        | succ b =>
          cases c with
          | zero => omega
          | succ c =>
            exact h b c (by simpa using hb) (by simpa using hc) (by omega) (by simpa using hbc')
      · intro h i j hi hj hij hbj
        exact h 0 (i + 1) (j + 1) (by simp) (by simpa using hi) (by simpa using hj)
          (Nat.zero_le _) (by omega) rfl (by simpa using hbj)

/-- Executable validator checking that `bags` is a path decomposition of `G` restricted to vertex
set `dom` with every bag contained in `dom` and of length at most `bound`. -/
@[expose]
def isValidBagsBool (G : Graph) (bound : ℕ) (dom : List ℕ) (bags : List (List ℕ)) : Bool :=
  !bags.isEmpty &&
  bags.all (fun B ↦ decide (B.length ≤ bound) && B.all (fun u ↦ dom.elem u)) &&
  dom.all (fun u ↦ bags.any (fun B ↦ B.elem u)) &&
  dom.all (fun u ↦ dom.all (fun v ↦
    !G.adjBool u v || bags.any (fun B ↦ B.elem u && B.elem v))) &&
  dom.all (fun u ↦ intervalOkBool (bags.map fun B ↦ B.elem u))

/-- Exact mathematical specification of `isValidBagsBool`. -/
theorem isValidBagsBool_eq_true_iff (G : Graph) (bound : ℕ) (dom : List ℕ)
    (bags : List (List ℕ)) :
    isValidBagsBool G bound dom bags = true ↔
      bags ≠ [] ∧
      (∀ B ∈ bags, B.length ≤ bound ∧ ∀ u ∈ B, u ∈ dom) ∧
      (∀ u ∈ dom, ∃ B ∈ bags, u ∈ B) ∧
      (∀ u ∈ dom, ∀ v ∈ dom, G.toSimpleGraph.Adj u v → ∃ B ∈ bags, u ∈ B ∧ v ∈ B) ∧
      (∀ u ∈ dom, ∀ (a b c : ℕ) (ha : a < bags.length) (hb : b < bags.length)
        (hc : c < bags.length), a ≤ b → b ≤ c →
        u ∈ bags[a] → u ∈ bags[c] → u ∈ bags[b]) := by
  simp only [isValidBagsBool, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq,
      Bool.or_eq_true,
    Graph.adjBool_eq_false_iff, intervalOkBool_eq_true_iff, List.length_map, List.getElem_map,
    and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦
      ⟨fun h hadj ↦ h.resolve_left (fun hn ↦ hn hadj),
       fun h ↦ (Classical.em (G.toSimpleGraph.Adj u v)).elim (fun ha ↦ Or.inr (h ha)) Or.inl⟩)
      (forall₂_congr fun u _ ↦ Iff.rfl)

/-- Extract a Mathlib/PaperLib `IsPathDecomposition` of `G.induced` with bag size `≤ bound` from
`isValidBagsBool G bound G.distinctVertices bags = true`. -/
theorem isPathDecomposition_of_isValidBagsBool {G : Graph} {bound : ℕ} {bags : List (List ℕ)}
    (h : isValidBagsBool G bound G.distinctVertices bags = true) :
    let X : Fin bags.length → Set {v // v ∈ G.vertices} :=
      fun i ↦ {v | v.val ∈ bags[i.val]}
    G.induced.IsPathDecomposition X ∧ ∀ i : Fin bags.length, (X i).ncard ≤ bound := by
  obtain ⟨hne, hlen, hcov, hedge, hint⟩ := (isValidBagsBool_eq_true_iff G bound _ bags).mp h
  let X : Fin bags.length → Set {v // v ∈ G.vertices} := fun i ↦ {v | v.val ∈ bags[i.val]}
  refine ⟨⟨List.length_pos_of_ne_nil hne, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
    obtain ⟨B, hBm, hvB⟩ := hcov v.val (Graph.mem_distinctVertices.mpr v.2)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hBm
    exact ⟨⟨i, hi⟩, hvB⟩
  · intro u v hadj
    obtain ⟨B, hBm, huB, hvB⟩ := hedge u.val (Graph.mem_distinctVertices.mpr u.2)
      v.val (Graph.mem_distinctVertices.mpr v.2) hadj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hBm
    exact ⟨⟨i, hi⟩, huB, hvB⟩
  · intro a b c hab hbc v ⟨hva, hvc⟩
    exact hint v.val (Graph.mem_distinctVertices.mpr v.2) a.val b.val c.val a.isLt b.isLt c.isLt
      hab hbc hva hvc
  · classical
    have himg : Subtype.val '' X i ⊆ (bags[i.val].toFinset : Set ℕ) := by
      rintro _ ⟨v, hv, rfl⟩; exact List.mem_toFinset.mpr hv
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    calc (Subtype.val '' X i).ncard
        ≤ (bags[i.val].toFinset : Set ℕ).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
      _ = bags[i.val].toFinset.card := Set.ncard_coe_finset _
      _ ≤ bags[i.val].length := List.toFinset_card_le _
      _ ≤ bound := (hlen bags[i.val] (List.getElem_mem i.isLt)).1

/-- Step of `dedupBags`: append a canonicalized bag `B` only when it is not contained in the last
kept bag (always keeping the very first bag). -/
@[expose]
def dedupStep (acc : List (List ℕ)) (B : List ℕ) : List (List ℕ) :=
  if acc.isEmpty then [B]
  else
    let prev := (acc.reverse.headD [])
    if B.all (fun u ↦ prev.elem u) then acc else acc ++ [B]

/-- Canonicalize every bag against nodup domain `dom` and drop consecutive subset bags so the output
contains at most `dom.length + 1` sublists of `dom`. -/
@[expose]
def dedupBags (dom : List ℕ) (bags : List (List ℕ)) : List (List ℕ) :=
  (bags.map fun B ↦ dom.filter (fun u ↦ B.elem u)).foldl dedupStep []

/-- Invariant preservation for a single step of `dedupBags`. -/
theorem dedupStep_properties (dom : List ℕ) (acc : List (List ℕ)) (B : List ℕ)
    (hB : B <+ dom) (hacc : ∀ A ∈ acc, A <+ dom)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < acc.length), ∃ u ∈ acc[i + 1], u ∉ acc[i]) :
    let acc' := dedupStep acc B
    acc' ≠ [] ∧
    (∀ A ∈ acc', A <+ dom) ∧
    (acc ≠ [] → acc'.headD [] = acc.headD []) ∧
    (acc = [] → acc'.headD [] = B) ∧
    (∃ A ∈ acc', ∀ u ∈ B, u ∈ A) ∧
    (∀ A ∈ acc, A ∈ acc') ∧
    (∀ (i : ℕ) (hi : i + 1 < acc'.length), ∃ u ∈ acc'[i + 1], u ∉ acc'[i]) := by
  rcases acc with _ | ⟨A₀, rest⟩
  · simp [dedupStep, hB]
  · have hne : (A₀ :: rest) ≠ [] := List.cons_ne_nil _ _
    have hlast_mem : (A₀ :: rest).reverse.headD [] ∈ A₀ :: rest := by
      have hrev_ne : (A₀ :: rest).reverse ≠ [] := by simp
      obtain ⟨l, ls, heq⟩ := List.exists_cons_of_ne_nil hrev_ne
      have : l ∈ (A₀ :: rest).reverse := heq ▸ List.mem_cons_self
      rw [heq]; exact List.mem_reverse.mp this
    have hlast_eq : (A₀ :: rest).reverse.headD [] =
        (A₀ :: rest)[(A₀ :: rest).length - 1]'(by simp) := by
      rw [← List.getLast_eq_getElem hne, ← List.head_reverse (by simp : (A₀ :: rest).reverse ≠
        []), List.headD_eq_head?_getD,
        List.head?_eq_some_head (by simp), Option.getD_some]
    unfold dedupStep
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    split_ifs with hsub
    · simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hsub
      exact ⟨hne, hacc, fun _ ↦ rfl, by simp,
        ⟨_, hlast_mem, hsub⟩, fun _ h ↦ h, hchain⟩
    · simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq, not_forall] at hsub
      obtain ⟨u, huB, hun⟩ := hsub
      refine ⟨by simp, fun A hA ↦ (List.mem_append.mp hA).elim (hacc A)
        fun h ↦ (List.mem_singleton.mp h) ▸ hB,
        fun _ ↦ rfl, by simp,
        ⟨B, by simp, fun _ h ↦ h⟩, fun A hA ↦ List.mem_append_left _ hA,
        fun i hi ↦ ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < (A₀ :: rest).length
      · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
        exact hchain i hlt
      · have hieq : i = (A₀ :: rest).length - 1 := by simp at hi hlt ⊢; omega
        have h1 : ((A₀ :: rest) ++ [B])[i + 1] = B := by
          rw [List.getElem_append_right (by omega)]
          simp
        have h0 : ((A₀ :: rest) ++ [B])[i] = (A₀ :: rest).reverse.headD [] := by
          rw [List.getElem_append_left (by omega), hlast_eq]; congr 1
        rw [h1, h0]
        exact ⟨u, huB, hun⟩

/-- Correctness and linear-length bound of `dedupBags`: preserves `isValidBagsBool`, preserves
containment of `S` in the head bag, produces only sublists of `dom`, and bounds output length by
`dom.length + 1` whenever `dom` is duplicate-free and satisfies the interval property. -/
theorem dedupBags_spec {G : Graph} {bound : ℕ} {dom : List ℕ} (hdom : dom.Nodup)
    {bags : List (List ℕ)} (hval : isValidBagsBool G bound dom bags = true) :
    let out := dedupBags dom bags
    isValidBagsBool G bound dom out = true ∧
    (∀ A ∈ out, A <+ dom) ∧
    (∀ u ∈ dom, u ∈ bags.headD [] → u ∈ out.headD []) ∧
    out.length ≤ dom.length + 1 := by
  obtain ⟨hne, hlen, hcov, hedge, hint⟩ := (isValidBagsBool_eq_true_iff G bound dom bags).mp hval
  let cbags := bags.map fun B ↦ dom.filter (fun u ↦ B.elem u)
  have hcb_ne : cbags ≠ [] := by simp [cbags, hne]
  have hcb_len : cbags.length = bags.length := List.length_map _
  have hcb_mem (i : ℕ) (hi : i < cbags.length) (u : ℕ) (hu : u ∈ dom) :
      u ∈ cbags[i] ↔ u ∈ bags[i]'(hcb_len ▸ hi) := by
    simp [cbags, hu]
  -- Track that `acc` is derived from a strictly increasing sequence of indices in `cbags`.
  have hfold : ∀ (k : ℕ) (hk : k ≤ cbags.length),
      let acc := (cbags.take k).foldl dedupStep []
      (k > 0 → acc ≠ [] ∧ acc.headD [] = cbags[0]'(List.length_pos_of_ne_nil hcb_ne)) ∧
      (∀ A ∈ acc, A <+ dom) ∧
      (∀ i (hi : i < k), ∃ A ∈ acc, ∀ u, u ∈ cbags[i]'(Nat.lt_of_lt_of_le hi hk) → u ∈ A) ∧
      (∃ idx : ℕ → ℕ, (∀ r < acc.length, idx r < k) ∧
        (∀ a b, a < b → b < acc.length → idx a < idx b) ∧
        ∀ (r : ℕ) (hr : r < acc.length), ∃ _ : idx r < cbags.length, acc[r] = cbags[idx r]) ∧
      (∀ (r : ℕ) (hr : r + 1 < acc.length), ∃ u ∈ acc[r + 1], u ∉ acc[r]) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨fun h ↦ by omega, by simp, fun i hi ↦ by omega,
        ⟨id, fun r hr ↦ by simp at hr, fun _ _ _ hb ↦ by simp at hb, fun r hr ↦ by simp at hr⟩,
          fun _ hr ↦ by simp at hr⟩
    | succ k ih =>
      intro hk
      obtain ⟨hhead, hsub, hcovk, ⟨idx, hidx_lt, hmono, hidx_eq⟩, hch⟩ := ih (by omega)
      set acc := (cbags.take k).foldl dedupStep []
      have htake : cbags.take (k + 1) = cbags.take k ++ [cbags[k]] :=
        List.take_succ_eq_append_getElem hk
      have hB_sub : cbags[k] <+ dom := by simp [cbags]
      have hp := dedupStep_properties dom acc cbags[k] hB_sub hsub hch
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨fun _ ↦ ⟨hp.1, ?_⟩, hp.2.1, fun i hi ↦ ?_, ?_, hp.2.2.2.2.2.2⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hp.2.2.2.1 rfl
        · exact (hp.2.2.1 (hhead hkpos).1).trans (hhead hkpos).2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · obtain ⟨A, hAm, hA⟩ := hcovk i hlt
          exact ⟨A, hp.2.2.2.2.2.1 A hAm, hA⟩
        · exact hp.2.2.2.2.1
      · have hcases : dedupStep acc cbags[k] = acc ∨
            dedupStep acc cbags[k] = acc ++ [cbags[k]] := by
          rcases acc with _ | ⟨A₀, rest⟩
          · exact Or.inr rfl
          · unfold dedupStep
            simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
            split_ifs
            · exact Or.inl rfl
            · exact Or.inr rfl
        have hgoal : ∀ L : List (List ℕ), (L = acc ∨ L = acc ++ [cbags[k]]) →
            ∃ idx' : ℕ → ℕ, (∀ r < L.length, idx' r < k + 1) ∧
              (∀ a b, a < b → b < L.length → idx' a < idx' b) ∧
              ∀ (r : ℕ) (hr : r < L.length), ∃ _ : idx' r < cbags.length, L[r] = cbags[idx' r] := by
          rintro L (rfl | rfl)
          · exact ⟨idx, fun r hr ↦ Nat.lt_succ_of_lt (hidx_lt r hr), hmono, hidx_eq⟩
          · let idx' (r : ℕ) : ℕ := if r < acc.length then idx r else k
            refine ⟨idx', fun r hr ↦ ?_, fun a b hab hbl ↦ ?_, fun r hr ↦ ?_⟩
            · dsimp [idx']; split_ifs with h
              · exact Nat.lt_succ_of_lt (hidx_lt r h)
              · omega
            · have hbl' : b < acc.length + 1 := by simpa using hbl
              dsimp [idx']; split_ifs with ha hb hb
              · exact hmono a b hab hb
              · exact hidx_lt a ha
              · omega
              · omega
            · have hr' : r < acc.length + 1 := by simpa using hr
              by_cases hlt : r < acc.length
              · obtain ⟨hcb_lt, her⟩ := hidx_eq r hlt
                exact ⟨by simpa [idx', hlt] using hcb_lt, by
                  rw [List.getElem_append_left hlt, her]; simp [idx', hlt]⟩
              · have hreq : r = acc.length := by omega
                exact ⟨by simpa [idx', hlt] using Nat.lt_of_succ_le hk, by
                  simp [idx', hreq]⟩
        exact hgoal (dedupStep acc cbags[k]) hcases
  obtain ⟨hhead, hsub, hcov_all, ⟨idx, hidx_lt, hmono, hidx_eq⟩, hch⟩ :=
    hfold cbags.length le_rfl
  simp only [List.take_length] at hhead hsub hidx_lt hmono hidx_eq hch
  have hcov_all' : ∀ i (hi : i < cbags.length),
      ∃ A ∈ cbags.foldl dedupStep [], ∀ u, u ∈ cbags[i] → u ∈ A := fun i hi ↦ by
    simpa only [List.take_length] using hcov_all i hi
  obtain ⟨hout_ne, hout_head⟩ := hhead (List.length_pos_of_ne_nil hcb_ne)
  have hout_pos : 0 < (cbags.foldl dedupStep []).length := List.length_pos_of_ne_nil hout_ne
  change let out := cbags.foldl dedupStep []; _
  set out := cbags.foldl dedupStep []
  have hout_int : ∀ u ∈ dom, ∀ (a b c : ℕ) (ha : a < out.length) (hb : b < out.length)
      (hc : c < out.length), a ≤ b → b ≤ c → u ∈ out[a] → u ∈ out[c] → u ∈ out[b] := by
    intro u hu a b c ha hb hc hab hbc hua huc
    have hmon {x y : ℕ} (hxy : x ≤ y) (hy : y < out.length) : idx x ≤ idx y :=
      (Nat.eq_or_lt_of_le hxy).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hmono x y h hy).le)
    obtain ⟨hla, hea⟩ := hidx_eq a ha
    obtain ⟨hlb, heb⟩ := hidx_eq b hb
    obtain ⟨hlc, hec⟩ := hidx_eq c hc
    rw [hea, hcb_mem _ hla u hu] at hua
    rw [hec, hcb_mem _ hlc u hu] at huc
    rw [heb, hcb_mem _ hlb u hu]
    exact hint u hu (idx a) (idx b) (idx c) (hcb_len ▸ hla) (hcb_len ▸ hlb) (hcb_len ▸ hlc)
      (hmon hab hb) (hmon hbc hc) hua huc
  have hout_val : isValidBagsBool G bound dom out = true := by
    rw [isValidBagsBool_eq_true_iff]
    refine ⟨hout_ne, fun A hA ↦ ?_, fun u hu ↦ ?_, fun u hu v hv hadj ↦ ?_, hout_int⟩
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hA
      obtain ⟨hk, her⟩ := hidx_eq r hr
      rw [her]
      have hcb_card : (cbags[idx r]).length ≤
        (bags[idx r]'(by omega)).length := by
        have hnd : (cbags[idx r]).Nodup := by
          simp only [cbags, List.getElem_map]; exact hdom.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        calc (cbags[idx r]).toFinset.card
            ≤ (bags[idx r]'(by omega)).toFinset.card :=
              Finset.card_le_card fun x hx ↦ by
                have hxm := List.mem_toFinset.mp hx
                simp only [cbags, List.getElem_map, List.mem_filter, List.elem_eq_mem,
                  decide_eq_true_eq] at hxm
                exact List.mem_toFinset.mpr hxm.2
          _ ≤ _ := List.toFinset_card_le _
      exact ⟨hcb_card.trans (hlen _ (List.getElem_mem _)).1,
        fun x hx ↦ (hsub _ hA).subset (by rwa [← her] at hx)⟩
    · obtain ⟨B, hBm, huB⟩ := hcov u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hBm
      obtain ⟨A, hAm, hA⟩ := hcov_all' i (by omega)
      exact ⟨A, hAm, hA u ((hcb_mem i (by omega) u hu).mpr huB)⟩
    · obtain ⟨B, hBm, huB, hvB⟩ := hedge u hu v hv hadj
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hBm
      obtain ⟨A, hAm, hA⟩ := hcov_all' i (by omega)
      exact ⟨A, hAm, hA u ((hcb_mem i (by omega) u hu).mpr huB),
        hA v ((hcb_mem i (by omega) v hv).mpr hvB)⟩
  -- Length bound `out.length ≤ dom.length + 1`: fresh witnesses `u_r ∈ out[r+1] \ out[r]` are
  -- pairwise distinct elements of `dom`.
  have hout_len : out.length ≤ dom.length + 1 := by
    classical
    let wit (r : Fin (out.length - 1)) : ℕ := (hch r.val (Nat.add_lt_of_lt_sub r.isLt)).choose
    have hwit_spec (r : Fin (out.length - 1)) :
        wit r ∈ out[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt) ∧
          wit r ∉ out[r.val]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub r.isLt)) :=
      (hch r.val (Nat.add_lt_of_lt_sub r.isLt)).choose_spec
    have hwit_dom (r : Fin (out.length - 1)) : wit r ∈ dom.toFinset :=
      List.mem_toFinset.mpr
        ((hsub _ (List.getElem_mem (Nat.add_lt_of_lt_sub r.isLt))).subset (hwit_spec r).1)
    have hwit_inj : Function.Injective wit := fun r₁ r₂ heq ↦ by
      have hlt₁ := Nat.add_lt_of_lt_sub r₁.isLt; have hlt₂ := Nat.add_lt_of_lt_sub r₂.isLt
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hr12 : r₁.val + 1 ≤ r₂.val := hlt
        have h1 := (hwit_spec r₁).1
        have h2 := heq ▸ (hwit_spec r₂).1
        have hmid := hout_int (wit r₁) (List.mem_toFinset.mp (hwit_dom r₁))
          (r₁.val + 1) r₂.val (r₂.val + 1) (by omega) (by omega) (by omega) hr12 (by omega) h1 h2
        exact (hwit_spec r₂).2 (heq ▸ hmid)
      · have hr21 : r₂.val + 1 ≤ r₁.val := hgt
        have h2 := heq.symm ▸ (hwit_spec r₂).1
        have h1 := (hwit_spec r₁).1
        have hmid := hout_int (wit r₁) (List.mem_toFinset.mp (hwit_dom r₁))
          (r₂.val + 1) r₁.val (r₁.val + 1) (by omega) (by omega) (by omega) hr21 (by omega) h2 h1
        exact (hwit_spec r₁).2 hmid
    have hcard : out.length - 1 ≤ dom.toFinset.card := by
      calc out.length - 1 = (Finset.univ.image wit).card := by
            rw [Finset.card_image_of_injective _ hwit_inj, Finset.card_fin]
        _ ≤ dom.toFinset.card := Finset.card_le_card fun _ hx ↦ by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact hwit_dom r
    rw [List.toFinset_card_of_nodup hdom] at hcard
    omega
  refine ⟨hout_val, hsub, fun u hu huh ↦ ?_, hout_len⟩
  change u ∈ out.headD []
  rw [hout_head, hcb_mem 0 (List.length_pos_of_ne_nil hcb_ne) u hu]
  rcases bags with _ | ⟨B₀, _⟩
  · exact absurd rfl hne
  · simpa using huh

/-! ### Connected components, induced subgraphs, and bounded-size subsets -/

/-- Induced subgraph of `G` on an explicit vertex list `dom`. -/
@[expose]
def subgraphOn (G : Graph) (dom : List ℕ) : Graph where
  vertices := dom
  edges := G.edges

/-- One breadth-first expansion step inside `dom`, preserving the canonical ordering of `dom`. -/
@[expose]
def bfsStep (G : Graph) (dom frontier : List ℕ) : List ℕ :=
  dom.filter fun u ↦ frontier.elem u || frontier.any (fun w ↦ G.adjBool w u)

/-- Connected component of `v` in `G[dom]`, listed in the canonical order of `dom`. -/
@[expose]
def compOf (G : Graph) (dom : List ℕ) (v : ℕ) : List ℕ :=
  (bfsStep G dom)^[dom.length] (dom.filter fun u ↦ u == v)

/-- All connected components of `G[dom]`, each listed in the canonical order of `dom`. -/
@[expose]
def componentsOf (G : Graph) (dom : List ℕ) : List (List ℕ) :=
  (dom.filter fun v ↦ (compOf G dom v).headD 0 == v).map (compOf G dom)

private lemma bfsStep_sublist (G : Graph) (dom frontier : List ℕ) :
    bfsStep G dom frontier <+ dom :=
  List.filter_sublist

private lemma iterate_bfsStep_sublist (G : Graph) (dom init : List ℕ) (hinit : init <+ dom) :
    ∀ t : ℕ, (bfsStep G dom)^[t] init <+ dom
  | 0 => hinit
  | t + 1 => by rw [Function.iterate_succ_apply']; exact bfsStep_sublist G dom _

/-- Exact reachability characterization of `compOf G dom v` for `v ∈ dom`. -/
theorem mem_compOf_iff (G : Graph) {dom : List ℕ} {v : ℕ} (hv : v ∈ dom) (u : ℕ) :
    u ∈ compOf G dom v ↔
      ∃ hu : u ∈ dom, (G.toSimpleGraph.induce {x | x ∈ dom}).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  let H := G.toSimpleGraph.induce {x : ℕ | x ∈ dom}
  have hiter : ∀ (t : ℕ) (x : ℕ),
      x ∈ (bfsStep G dom)^[t] (dom.filter fun y ↦ y == v) ↔
        ∃ (hx : x ∈ dom) (w : H.Walk ⟨v, hv⟩ ⟨x, hx⟩), w.length ≤ t := by
    intro t; induction t with
    | zero =>
      intro x
      simp only [Function.iterate_zero, id_eq, List.mem_filter, beq_iff_eq]
      constructor
      · rintro ⟨hx, rfl⟩; exact ⟨hx, .nil, le_rfl⟩
      · rintro ⟨hx, w, hwl⟩
        cases w with
        | nil => exact ⟨hv, rfl⟩
        | cons _ _ => simp at hwl
    | succ t ih =>
      intro x
      simp only [Function.iterate_succ_apply', bfsStep, List.mem_filter, Bool.or_eq_true,
        List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true, Graph.adjBool_eq_true_iff, ih]
      constructor
      · rintro ⟨hx, ⟨_, w, hwl⟩ | ⟨y, ⟨hy, w, hwl⟩, hadj⟩⟩
        · exact ⟨hx, w, by omega⟩
        · have hadj' : H.Adj ⟨y, hy⟩ ⟨x, hx⟩ := hadj
          exact ⟨hx, w.concat hadj', by rw [w.length_concat hadj']; omega⟩
      · rintro ⟨hx, w, hwl⟩
        refine ⟨hx, ?_⟩
        have hsplit : ∀ {a z : {x : ℕ | x ∈ dom}} (q : H.Walk a z),
            q.length = 0 ∨ ∃ (y : {x : ℕ | x ∈ dom}) (p : H.Walk a y) (hadj : H.Adj y z),
              q = p.concat hadj := by
          intro a z q; induction q with
          | nil => exact Or.inl rfl
          | @cons a b c hab q ihq =>
            rcases ihq with h0 | ⟨y, p, hyc, rfl⟩
            · cases q with
              | nil => exact Or.inr ⟨a, .nil, hab, rfl⟩
              | cons _ _ => simp at h0
            · exact Or.inr ⟨y, .cons hab p, hyc, rfl⟩
        rcases hsplit w with h0 | ⟨y, p, hadj, rfl⟩
        · exact Or.inl ⟨hx, w, h0.trans_le (Nat.zero_le t)⟩
        · simp only [_root_.SimpleGraph.Walk.length_concat] at hwl
          exact Or.inr ⟨y.val, ⟨y.2, p, by omega⟩, hadj⟩
  rw [compOf, hiter]
  refine ⟨fun ⟨hu, w, _⟩ ↦ ⟨hu, ⟨w⟩⟩, fun ⟨hu, ⟨w⟩⟩ ↦ ⟨hu, ?_⟩⟩
  classical
  refine ⟨w.bypass, ?_⟩
  have hnd : (w.bypass.support.map Subtype.val).Nodup :=
    w.bypass_isPath.support_nodup.map Subtype.val_injective
  have hsub : (w.bypass.support.map Subtype.val).toFinset ⊆ dom.toFinset := fun x hx ↦ by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr z.2
  have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le dom)
  rw [List.toFinset_card_of_nodup hnd, List.length_map,
    _root_.SimpleGraph.Walk.length_support] at hcard
  omega

/-- Two vertices in the same component of `G[dom]` have identical canonical `compOf` lists. -/
theorem compOf_eq_of_mem {G : Graph} {dom : List ℕ} {v u : ℕ} (hv : v ∈ dom)
    (hu : u ∈ compOf G dom v) : compOf G dom u = compOf G dom v := by
  obtain ⟨hud, hreach⟩ := (mem_compOf_iff G hv u).mp hu
  have hmem_eq : ∀ x, x ∈ compOf G dom u ↔ x ∈ compOf G dom v := fun x ↦ by
    rw [mem_compOf_iff G hud x, mem_compOf_iff G hv x]
    exact ⟨fun ⟨hx, hr⟩ ↦ ⟨hx, hreach.trans hr⟩, fun ⟨hx, hr⟩ ↦ ⟨hx, hreach.symm.trans hr⟩⟩
  have hfilter (w : ℕ) : compOf G dom w = dom.filter (fun x ↦ decide (x ∈ compOf G dom w)) := by
    rcases dom with _ | ⟨d₀, ds⟩
    · simp [compOf]
    · simp only [compOf, List.length_cons, Function.iterate_succ_apply', bfsStep]
      refine List.filter_congr fun x hx ↦ ?_
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      change _ ↔ x ∈ bfsStep G (d₀ :: ds) _
      simp [bfsStep, hx]
  rw [hfilter u, hfilter v]
  exact List.filter_congr fun x _ ↦ by simp [hmem_eq x]

/-- Partition and canonicality properties of `componentsOf G dom` on a duplicate-free `dom`. -/
theorem componentsOf_spec (G : Graph) {dom : List ℕ} (hdom : dom.Nodup) :
    let cs := componentsOf G dom
    (∀ K ∈ cs, K ≠ [] ∧ K <+ dom ∧ K.Nodup) ∧
    (∀ u ∈ dom, ∃ K ∈ cs, u ∈ K) ∧
    (∀ K₁ ∈ cs, ∀ K₂ ∈ cs, K₁ ≠ K₂ → ∀ u ∈ K₁, u ∉ K₂) ∧
    (∀ K ∈ cs, ∀ u ∈ K, ∀ v ∈ dom, G.toSimpleGraph.Adj u v → v ∈ K) ∧
    (∀ K ∈ cs, ∀ u ∈ K, ∀ v ∈ K,
      ∃ (hu : u ∈ dom) (hv : v ∈ dom),
        (G.toSimpleGraph.induce {x | x ∈ dom}).Reachable ⟨u, hu⟩ ⟨v, hv⟩) ∧
    (∀ (S : Set ℕ), S.Nonempty → S ⊆ {x | x ∈ dom} →
      (∀ u ∈ S, ∀ v ∈ dom, G.toSimpleGraph.Adj u v → v ∈ S) →
      (∀ (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S),
        (G.toSimpleGraph.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) →
      ∃ K ∈ cs, {x | x ∈ K} = S) := by
  have hcomp_in_cs {v : ℕ} (hv : v ∈ dom) : compOf G dom v ∈ componentsOf G dom := by
    have hvv : v ∈ compOf G dom v := (mem_compOf_iff G hv v).mpr ⟨hv, .refl _⟩
    have hne : compOf G dom v ≠ [] := List.ne_nil_of_mem hvv
    let r := (compOf G dom v).headD 0
    have hr_mem : r ∈ compOf G dom v := by
      obtain ⟨a, as, heq⟩ := List.exists_cons_of_ne_nil hne
      dsimp [r]; rw [heq]; simp
    have hr_dom : r ∈ dom :=
      (iterate_bfsStep_sublist G dom _ List.filter_sublist _).subset hr_mem
    have heq := compOf_eq_of_mem hv hr_mem
    refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr_dom, ?_⟩, heq⟩
    rw [beq_iff_eq, heq]
  refine ⟨fun K hK ↦ ?_, fun u hu ↦ ⟨compOf G dom u, hcomp_in_cs hu,
      (mem_compOf_iff G hu u).mpr ⟨hu, .refl _⟩⟩,
    fun K₁ hK₁ K₂ hK₂ hne u hu₁ hu₂ ↦ ?_,
    fun K hK u hu v hv hadj ↦ ?_,
    fun K hK u hu v hv ↦ ?_,
    fun S ⟨v₀, hv₀⟩ hSdom hclosed hconn ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hK
    have hvd := (List.mem_filter.mp hv).1
    have hsub :=
      iterate_bfsStep_sublist G dom (dom.filter fun u ↦ u == v) List.filter_sublist dom.length
    exact ⟨List.ne_nil_of_mem ((mem_compOf_iff G hvd v).mpr ⟨hvd, .refl _⟩), hsub,
      hsub.nodup hdom⟩
  · obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hK₁
    obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hK₂
    exact hne ((compOf_eq_of_mem (List.mem_filter.mp hv₁).1 hu₁).symm.trans
      (compOf_eq_of_mem (List.mem_filter.mp hv₂).1 hu₂))
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hK
    have hwd := (List.mem_filter.mp hw).1
    obtain ⟨hud, hr⟩ := (mem_compOf_iff G hwd u).mp hu
    have hadj' : (G.toSimpleGraph.induce {x | x ∈ dom}).Adj ⟨u, hud⟩ ⟨v, hv⟩ := hadj
    exact (mem_compOf_iff G hwd v).mpr ⟨hv, hr.trans hadj'.reachable⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hK
    have hwd := (List.mem_filter.mp hw).1
    obtain ⟨hud, hru⟩ := (mem_compOf_iff G hwd u).mp hu
    obtain ⟨hvd, hrv⟩ := (mem_compOf_iff G hwd v).mp hv
    exact ⟨hud, hvd, hru.symm.trans hrv⟩
  · have hv₀d : v₀ ∈ dom := hSdom hv₀
    refine ⟨compOf G dom v₀, hcomp_in_cs hv₀d, ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, mem_compOf_iff G hv₀d x]
    constructor
    · rintro ⟨hxd, ⟨w⟩⟩
      have hwalk : ∀ {a b : {y // y ∈ dom}}, a.val ∈ S →
          (G.toSimpleGraph.induce {y | y ∈ dom}).Walk a b → b.val ∈ S := by
        intro a b ha p; induction p with
        | nil => exact ha
        | @cons a c b hac p ih => exact ih (hclosed a.val ha c.val c.2 hac)
      exact hwalk hv₀ w
    · intro hxS
      have hxd : x ∈ dom := hSdom hxS
      obtain ⟨w⟩ := hconn v₀ x hv₀ hxS
      have hlift : ∀ {a b : S}, (G.toSimpleGraph.induce S).Walk a b →
          (G.toSimpleGraph.induce {y | y ∈ dom}).Reachable ⟨a.1, hSdom a.2⟩ ⟨b.1, hSdom b.2⟩ := by
        intro a b p; induction p with
        | nil => exact .refl _
        | @cons a c b hac p ih =>
          have hac' : (G.toSimpleGraph.induce {y | y ∈ dom}).Adj
              ⟨a.1, hSdom a.2⟩ ⟨c.1, hSdom c.2⟩ := hac
          exact hac'.reachable.trans ih
      exact ⟨hxd, hlift w⟩

/-- Enumerate all sublists of `vs` of length at most `m` (recursion on fixed `m : ℕ`). -/
@[expose]
def subsetsLe : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, vs =>
    [[]] ++ (List.range vs.length).flatMap fun i ↦
      (subsetsLe m (vs.drop (i + 1))).map fun s ↦ vs.getD i 0 :: s

/-- Every element of `subsetsLe m vs` is a sublist of `vs` of length at most `m`, and conversely
every sublist of `vs` of length at most `m` belongs to `subsetsLe m vs`. -/
theorem mem_subsetsLe_iff (m : ℕ) :
    ∀ (vs s : List ℕ), s ∈ subsetsLe m vs ↔ s <+ vs ∧ s.length ≤ m := by
  induction m with
  | zero =>
    intro vs s
    simp only [subsetsLe, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h ▸ List.nil_sublist vs, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | succ m ih =>
    intro vs s
    simp only [subsetsLe, List.singleton_append, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.mem_map, ih]
    constructor
    · rintro (rfl | ⟨i, hi, t, ⟨ht_sub, ht_len⟩, rfl⟩)
      · exact ⟨List.nil_sublist vs, Nat.zero_le _⟩
      · have hget : vs.getD i 0 = vs[i] := by simp [List.getD_eq_getElem?_getD, hi]
        rw [hget]
        have h1 : vs[i] :: t <+ vs[i] :: vs.drop (i + 1) := ht_sub.cons_cons vs[i]
        rw [List.getElem_cons_drop hi] at h1
        exact ⟨h1.trans (List.drop_sublist i vs), by simp; omega⟩
    · rintro ⟨hsub, hlen⟩
      rcases s with _ | ⟨x, t⟩
      · exact Or.inl rfl
      · have hsub_split : ∀ (l : List ℕ), x :: t <+ l →
            ∃ (i : ℕ) (hi : i < l.length), l[i] = x ∧ t <+ l.drop (i + 1) := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons a l' ihl =>
            intro hl; cases hl with
            | cons _ h' =>
              obtain ⟨i, hi, heq, hts⟩ := ihl h'
              exact ⟨i + 1, by simp [hi], by simpa using heq, by simpa using hts⟩
            | cons_cons _ htl =>
              exact ⟨0, by simp, rfl, by simpa using htl⟩
        obtain ⟨i, hi, heq, hts⟩ := hsub_split vs hsub
        have hget : vs.getD i 0 = x := by simp [List.getD_eq_getElem?_getD, hi, heq]
        exact Or.inr ⟨i, hi, t, ⟨hts, by simp at hlen; omega⟩, by rw [hget]⟩

/-! ### The fixed-`p` caterpillar dynamic-programming algorithm -/

/-- Every bag returned by `dedupBags dom bags` equals `dom.filter (fun u ↦ B.elem u)` for some
input bag `B ∈ bags`. -/
theorem mem_dedupBags {dom : List ℕ} {bags : List (List ℕ)} {A : List ℕ}
    (hA : A ∈ dedupBags dom bags) :
    ∃ B ∈ bags, A = dom.filter (fun u ↦ B.elem u) := by
  have haux : ∀ (l acc : List (List ℕ)),
      (∀ C ∈ acc, ∃ B ∈ bags, C = dom.filter (fun u ↦ B.elem u)) →
      (∀ C ∈ l, ∃ B ∈ bags, C = dom.filter (fun u ↦ B.elem u)) →
      ∀ C ∈ l.foldl dedupStep acc, ∃ B ∈ bags, C = dom.filter (fun u ↦ B.elem u) := by
    intro l; induction l with
    | nil => intro _ ha _; exact ha
    | cons C ls ih =>
      intro acc ha hl
      refine ih _ (fun D hD ↦ ?_) (fun C' h ↦ hl C' (List.mem_cons_of_mem _ h))
      unfold dedupStep at hD; dsimp only at hD
      split_ifs at hD
      · exact (List.mem_singleton.mp hD) ▸ hl C List.mem_cons_self
      · exact ha D hD
      · exact (List.mem_append.mp hD).elim (ha D)
          fun h ↦ (List.mem_singleton.mp h) ▸ hl C List.mem_cons_self
  exact haux _ [] (by simp)
    (fun C hC ↦ by obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC; exact ⟨B, hB, rfl⟩) A hA

/-- Every bag returned by `dedupBags dom bags` is a sublist of `dom`. -/
theorem sublist_of_mem_dedupBags {dom : List ℕ} {bags : List (List ℕ)} {A : List ℕ}
    (hA : A ∈ dedupBags dom bags) : A <+ dom := by
  obtain ⟨_, _, rfl⟩ := mem_dedupBags hA
  exact List.filter_sublist

/-- `dedupBags dom bags` is a sublist of `bags.map (fun B ↦ dom.filter (fun u ↦ B.elem u))`. -/
theorem dedupBags_sublist_map (dom : List ℕ) (bags : List (List ℕ)) :
    dedupBags dom bags <+ bags.map (fun B ↦ dom.filter (fun u ↦ B.elem u)) := by
  have hsub : ∀ (l acc : List (List ℕ)), l.foldl dedupStep acc <+ acc ++ l := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons B l ih =>
      intro acc
      refine (ih (dedupStep acc B)).trans ?_
      have hd : dedupStep acc B <+ acc ++ [B] := by
        unfold dedupStep; dsimp only; split_ifs with h1
        · rw [List.isEmpty_iff.mp h1]; simp
        · exact List.sublist_append_left acc [B]
        · exact List.Sublist.refl _
      simpa [List.append_assoc] using hd.append (List.Sublist.refl l)
  unfold dedupBags
  exact hsub (bags.map fun B ↦ dom.filter (fun u ↦ B.elem u)) []

/-- `dedupBags dom bags` has length at most `bags.length`. -/
theorem length_dedupBags_le (dom : List ℕ) (bags : List (List ℕ)) :
    (dedupBags dom bags).length ≤ bags.length := by
  simpa using (dedupBags_sublist_map dom bags).length_le

/-- Pre-filtering every bag against `dom` leaves `dedupBags dom bags` unchanged. -/
theorem dedupBags_map_filter (dom : List ℕ) (bags : List (List ℕ)) :
    dedupBags dom (bags.map fun B ↦ dom.filter (fun u ↦ B.elem u)) = dedupBags dom bags := by
  unfold dedupBags
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun B _ ↦ List.filter_congr fun u hu ↦ ?_
  simp [hu]

/-- Upper bound `intervalStep st b ≤ 3` whenever `st ≤ 3`. -/
theorem intervalStep_le_three' {st : ℕ} (h : st ≤ 3) (b : Bool) : intervalStep st b ≤ 3 :=
  intervalStep_le_three h b

/-- Every iteration of `bfsStep G dom` stays a sublist of `dom`. -/
theorem iterate_bfsStep_sublist' (G : Graph) (dom init : List ℕ) (hinit : init <+ dom) (t : ℕ) :
    (bfsStep G dom)^[t] init <+ dom :=
  iterate_bfsStep_sublist G dom init hinit t

/-- All DP states `(S, K)` for width parameter `p + 1` on `G`: `S` a sublist of `G.distinctVertices`
of length at most `p + 2`, and `K` a connected component of `G \ S`. -/
@[expose]
def pwStates (p : ℕ) (G : Graph) : List (List ℕ × List ℕ) :=
  let V := G.distinctVertices
  (subsetsLe (p + 2) V).flatMap fun S ↦
    (componentsOf G (V.filter fun u ↦ !S.elem u)).map fun K ↦ (S, K)

/-- Lookup a state `sk` in a DP table `T`. -/
@[expose]
def pwLookup (T : List ((List ℕ × List ℕ) × List (List ℕ))) (sk : List ℕ × List ℕ) :
    Option (List (List ℕ)) :=
  (T.find? fun entry ↦ decide (entry.1 = sk)).map Prod.snd

/-- Characterization of `pwLookup T sk = some bags`. -/
theorem pwLookup_eq_some_iff {T : List ((List ℕ × List ℕ) × List (List ℕ))}
    {sk : List ℕ × List ℕ} {bags : List (List ℕ)} :
    pwLookup T sk = some bags ↔
      ∃ entry, (T.find? fun e ↦ decide (e.1 = sk)) = some entry ∧ entry.2 = bags := by
  simp [pwLookup]

/-- Solve one DP state `(S, K)` using the lower-width solver `recSolve : Graph → List (List ℕ)`
(for width `≤ p`) and the table `T` of already-solved strictly smaller components. -/
@[expose]
def solvePWState (p : ℕ) (recSolve : Graph → List (List ℕ)) (G : Graph)
    (T : List ((List ℕ × List ℕ) × List (List ℕ))) (S K : List ℕ) : Option (List (List ℕ)) :=
  let V := G.distinctVertices
  let dom := V.filter fun u ↦ S.elem u || K.elem u
  let b0 := recSolve (subgraphOn G K)
  if isValidBagsBool G (approxBagBound p) K b0 then
    some (dedupBags dom (b0.map fun B ↦ S ++ B))
  else
    let cands : List (ℕ × List ℕ) :=
      K.flatMap fun v ↦ (subsetsLe (p + 1) S).map fun S₀ ↦ (v, S₀)
    let tryCand (cand : ℕ × List ℕ) : Option (List (List ℕ)) :=
      let v := cand.1
      let S₀ := cand.2
      let dropped := S.filter fun x ↦ !S₀.elem x
      if !(dropped.all fun x ↦ K.all fun u ↦ !G.adjBool x u) then none
      else
        let S' := V.filter fun u ↦ S₀.elem u || (u == v)
        let subComps := componentsOf G (K.filter fun u ↦ u != v)
        let isSmall (Ka : List ℕ) : Bool :=
          isValidBagsBool G (approxBagBound p) Ka (recSolve (subgraphOn G Ka))
        let small := subComps.filter isSmall
        let big := subComps.filter fun Ka ↦ !isSmall Ka
        let prefixBags : List (List ℕ) :=
          [S ++ [v]] ++ small.flatMap fun Ka ↦
            (recSolve (subgraphOn G Ka)).map fun B ↦ S' ++ B
        if big.isEmpty then
          some (dedupBags dom prefixBags)
        else if big.length == 1 then
          match pwLookup T (S', big.headD []) with
          | some E => some (dedupBags dom (prefixBags ++ E))
          | none => none
        else none
    match cands.find? fun c ↦ (tryCand c).isSome with
    | some c => tryCand c
    | none => none

/-- Base-case success of `solvePWState` when `recSolve (subgraphOn G K)` already validates. -/
theorem solvePWState_isSome_of_valid {p : ℕ} {recSolve : Graph → List (List ℕ)} {G : Graph}
    {T : List ((List ℕ × List ℕ) × List (List ℕ))} {S K : List ℕ}
    (h : isValidBagsBool G (approxBagBound p) K (recSolve (subgraphOn G K)) = true) :
    (solvePWState p recSolve G T S K).isSome = true := by
  simp [solvePWState, h]

/-- Non-base-case reduction of `solvePWState` when `recSolve (subgraphOn G K)` does not validate. -/
theorem solvePWState_of_not_valid {p : ℕ} {recSolve : Graph → List (List ℕ)} {G : Graph}
    {T : List ((List ℕ × List ℕ) × List (List ℕ))} {S K : List ℕ}
    (h : ¬ isValidBagsBool G (approxBagBound p) K (recSolve (subgraphOn G K)) = true) :
    solvePWState p recSolve G T S K =
      let V := G.distinctVertices
      let dom := V.filter fun u ↦ S.elem u || K.elem u
      let cands := K.flatMap fun v ↦ (subsetsLe (p + 1) S).map fun S₀ ↦ (v, S₀)
      let tryCand (cand : ℕ × List ℕ) : Option (List (List ℕ)) :=
        if !((S.filter fun x ↦ !cand.2.elem x).all fun x ↦ K.all fun u ↦ !G.adjBool x u) then none
        else
          let S' := V.filter fun u ↦ cand.2.elem u || (u == cand.1)
          let sc := componentsOf G (K.filter fun u ↦ u != cand.1)
          let isSmall (Ka : List ℕ) : Bool :=
            isValidBagsBool G (approxBagBound p) Ka (recSolve (subgraphOn G Ka))
          let bg := sc.filter fun Ka ↦ !isSmall Ka
          let pf := [S ++ [cand.1]] ++ (sc.filter isSmall).flatMap fun Ka ↦
            (recSolve (subgraphOn G Ka)).map fun B ↦ S' ++ B
          if bg.isEmpty then some (dedupBags dom pf)
          else if bg.length == 1 then
            match pwLookup T (S', bg.headD []) with
            | some E => some (dedupBags dom (pf ++ E))
            | none => none
          else none
      match cands.find? fun c ↦ (tryCand c).isSome with
      | some c => tryCand c
      | none => none := by
  simp [solvePWState, h]

/-- Advance the DP table at component-size slice `sz`. -/
@[expose]
def pwTableStep (p : ℕ) (recSolve : Graph → List (List ℕ)) (G : Graph)
    (T : List ((List ℕ × List ℕ) × List (List ℕ))) (sz : ℕ) :
    List ((List ℕ × List ℕ) × List (List ℕ)) :=
  let slice := (pwStates p G).filter fun sk ↦ sk.2.length == sz
  let added := (slice.filter fun sk ↦ (solvePWState p recSolve G T sk.1 sk.2).isSome).map
    fun sk ↦ (sk, (solvePWState p recSolve G T sk.1 sk.2).getD [])
  T ++ added

/-- Build the full DP table across all component sizes `0, 1, ..., |V(G)|`. -/
@[expose]
def buildPWTable (p : ℕ) (recSolve : Graph → List (List ℕ)) (G : Graph) :
    List ((List ℕ × List ℕ) × List (List ℕ)) :=
  (List.range (G.distinctVertices.length + 1)).foldl (pwTableStep p recSolve G) []

/-- Constructive fixed-`p` polynomial-time pathwidth approximation algorithm: given any graph `G`
with `G.induced.pathwidth ≤ p`, outputs a valid path decomposition of `G` with every bag of size at
most `approxBagBound p`. -/
@[expose]
def approxPathDecomp : ℕ → Graph → List (List ℕ)
  | 0, G =>
    let V := G.distinctVertices
    if V.isEmpty then [[]] else V.map fun v ↦ [v]
  | p + 1, G =>
    let V := G.distinctVertices
    if V.isEmpty then [[]]
    else
      let T := buildPWTable p (approxPathDecomp p) G
      let top := componentsOf G V
      let raw := top.flatMap fun K ↦ (pwLookup T ([], K)).getD [K]
      if raw.isEmpty then [[]] else raw

/-! ### Soundness and completeness of `approxPathDecomp` -/

/-- Soundness invariant of a DP table `T` on graph `G` at width parameter `p + 1`. -/
@[expose]
def PWTableSound (p : ℕ) (G : Graph) (T : List ((List ℕ × List ℕ) × List (List ℕ))) : Prop :=
  ∀ entry ∈ T,
    let S := entry.1.1
    let K := entry.1.2
    let bags := entry.2
    let dom := G.distinctVertices.filter fun u ↦ S.elem u || K.elem u
    entry.1 ∈ pwStates p G ∧
    isValidBagsBool G (approxBagBound (p + 1)) dom bags = true ∧
    (∀ A ∈ bags, A <+ dom) ∧
    (∀ u ∈ S, u ∈ bags.headD []) ∧
    bags.length ≤ dom.length + 1

/-- `componentsOf G dom` is duplicate-free whenever `dom.Nodup`. -/
theorem nodup_componentsOf (G : Graph) {dom : List ℕ} (hdom : dom.Nodup) :
    (componentsOf G dom).Nodup := by
  unfold componentsOf
  rw [List.nodup_map_iff_inj_on (hdom.filter _)]
  intro x hx y hy heq
  rw [← beq_iff_eq.mp (List.mem_filter.mp hx).2,
    ← beq_iff_eq.mp (List.mem_filter.mp hy).2, heq]

/-- Helper: concatenating valid bag lists `seg K` over a duplicate-free list `cs` of pairwise-
disjoint vertex sets satisfies the interval property. -/
theorem flatMap_interval_of_disjoint {cs : List (List ℕ)} (hnd : cs.Nodup)
    (hdisj : ∀ K₁ ∈ cs, ∀ K₂ ∈ cs, K₁ ≠ K₂ → ∀ u ∈ K₁, u ∉ K₂)
    (seg : List ℕ → List (List ℕ))
    (hsub : ∀ K ∈ cs, ∀ B ∈ seg K, ∀ u ∈ B, u ∈ K)
    (hint : ∀ K ∈ cs, ∀ u ∈ K, ∀ (a b c : ℕ) (ha : a < (seg K).length) (hb : b < (seg K).length)
      (hc : c < (seg K).length), a ≤ b → b ≤ c → u ∈ (seg K)[a] → u ∈ (seg K)[c] → u ∈ (seg K)[b])
    {u : ℕ} {a b c : ℕ} (ha : a < (cs.flatMap seg).length) (hb : b < (cs.flatMap seg).length)
    (hc : c < (cs.flatMap seg).length) (hab : a ≤ b) (hbc : b ≤ c)
    (hua : u ∈ (cs.flatMap seg)[a]) (huc : u ∈ (cs.flatMap seg)[c]) :
    u ∈ (cs.flatMap seg)[b] := by
  induction cs generalizing a b c with
  | nil => simp at ha
  | cons K rest ih =>
    obtain ⟨hK_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hdisj_r : ∀ K₁ ∈ rest, ∀ K₂ ∈ rest, K₁ ≠ K₂ → ∀ x ∈ K₁, x ∉ K₂ :=
      fun K₁ h1 K₂ h2 ↦ hdisj K₁ (List.mem_cons_of_mem _ h1) K₂ (List.mem_cons_of_mem _ h2)
    have hK_not_rest {x : ℕ} (hxK : x ∈ K) {i : ℕ} (hi : i < (rest.flatMap seg).length) :
        x ∉ (rest.flatMap seg)[i] := fun hxi ↦ by
      obtain ⟨K₂, hK₂, hB₂⟩ := List.mem_flatMap.mp (List.getElem_mem hi)
      have hne : K ≠ K₂ := fun heq ↦ hK_not (heq ▸ hK₂)
      exact hdisj K List.mem_cons_self K₂ (List.mem_cons_of_mem _ hK₂) hne x hxK
        (hsub K₂ (List.mem_cons_of_mem _ hK₂) _ hB₂ x hxi)
    simp only [List.flatMap_cons, List.length_append] at ha hb hc hua huc ⊢
    by_cases ha1 : a < (seg K).length
    · rw [List.getElem_append_left ha1] at hua
      have huK : u ∈ K := hsub K List.mem_cons_self _ (List.getElem_mem ha1) u hua
      have hc1 : c < (seg K).length := lt_of_not_ge fun hge ↦ by
        rw [List.getElem_append_right hge] at huc
        exact hK_not_rest huK (by omega) huc
      have hb1 : b < (seg K).length := by omega
      rw [List.getElem_append_left hc1] at huc
      rw [List.getElem_append_left hb1]
      exact hint K List.mem_cons_self u huK a b c ha1 hb1 hc1 hab hbc hua huc
    · rw [List.getElem_append_right (by omega)] at hua huc ⊢
      exact ih hrest_nd hdisj_r (fun K' h ↦ hsub K' (List.mem_cons_of_mem _ h))
        (fun K' h ↦ hint K' (List.mem_cons_of_mem _ h))
        (by omega) (by omega) (by omega) (by omega) (by omega) hua huc

/-- Each successful `solvePWState` step produces a valid canonicalized bag list. -/
theorem solvePWState_sound (p : ℕ) (recSolve : Graph → List (List ℕ)) (G : Graph)
    {T : List ((List ℕ × List ℕ) × List (List ℕ))} (hT : PWTableSound p G T)
    {S K : List ℕ} (hsk : (S, K) ∈ pwStates p G) {bags : List (List ℕ)}
    (hsol : solvePWState p recSolve G T S K = some bags) :
    let dom := G.distinctVertices.filter fun u ↦ S.elem u || K.elem u
    isValidBagsBool G (approxBagBound (p + 1)) dom bags = true ∧
    (∀ A ∈ bags, A <+ dom) ∧
    (∀ u ∈ S, u ∈ bags.headD []) ∧
    bags.length ≤ dom.length + 1 := by
  let V := G.distinctVertices
  have hVnd : V.Nodup := G.nodup_distinctVertices
  obtain ⟨S₁, hSm, hKm⟩ := List.mem_flatMap.mp hsk
  obtain ⟨K₁, hKm', hpair⟩ := List.mem_map.mp hKm
  have hSS : S₁ = S := (Prod.mk.inj hpair).1
  have hKK : K₁ = K := (Prod.mk.inj hpair).2
  rw [hSS] at hSm hKm'; rw [hKK] at hKm'
  obtain ⟨hS_sub, hS_len⟩ := (mem_subsetsLe_iff (p + 2) V S).mp hSm
  have hc_rest := componentsOf_spec G (hVnd.filter fun u ↦ !S.elem u)
  obtain ⟨_, hK_sub_r, hK_nd⟩ := hc_rest.1 K hKm'
  have hK_sub : K <+ V := hK_sub_r.trans List.filter_sublist
  have hSK_disj : ∀ u ∈ S, u ∉ K := fun u huS huK ↦ by
    have hmf := (List.mem_filter.mp (hK_sub_r.subset huK)).2
    simp [huS] at hmf
  let dom := V.filter fun u ↦ S.elem u || K.elem u
  have hdom_nd : dom.Nodup := hVnd.filter _
  have hmem_dom (u : ℕ) : u ∈ dom ↔ u ∈ S ∨ u ∈ K := by
    simp only [dom, List.mem_filter, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2,
      fun h ↦ ⟨h.elim (fun hx ↦ hS_sub.subset hx) (fun hx ↦ hK_sub.subset hx), h⟩⟩
  have hbound_step : approxBagBound (p + 1) = approxBagBound p + p + 3 := rfl
  unfold solvePWState at hsol
  dsimp only at hsol
  split_ifs at hsol with hbase
  · obtain rfl := Option.some.inj hsol.symm
    obtain ⟨hb_ne, hb_len, hb_cov, hb_edge, hb_int⟩ :=
      (isValidBagsBool_eq_true_iff G (approxBagBound p) K _).mp hbase
    let raw := (recSolve (subgraphOn G K)).map fun B ↦ S ++ B
    have hraw_val : isValidBagsBool G (approxBagBound (p + 1)) dom raw = true := by
      rw [isValidBagsBool_eq_true_iff]
      refine ⟨by simp [raw, hb_ne], fun A hA ↦ ?_, fun u hu ↦ ?_,
        fun u hu v hv hadj ↦ ?_, fun u hu a b c ha hb hc hab hbc hua huc ↦ ?_⟩
      · obtain ⟨B, hBm, rfl⟩ := List.mem_map.mp hA
        obtain ⟨hbl, hbs⟩ := hb_len B hBm
        exact ⟨by simp; omega, fun u hu ↦ (hmem_dom u).mpr <|
          (List.mem_append.mp hu).imp id (hbs u)⟩
      · obtain ⟨B₀, hB₀⟩ := List.exists_mem_of_ne_nil _ hb_ne
        rcases (hmem_dom u).mp hu with huS | huK
        · exact ⟨S ++ B₀, List.mem_map_of_mem hB₀, List.mem_append_left _ huS⟩
        · obtain ⟨B, hBm, huB⟩ := hb_cov u huK
          exact ⟨S ++ B, List.mem_map_of_mem hBm, List.mem_append_right _ huB⟩
      · obtain ⟨B₀, hB₀⟩ := List.exists_mem_of_ne_nil _ hb_ne
        rcases (hmem_dom u).mp hu with huS | huK <;> rcases (hmem_dom v).mp hv with hvS | hvK
        · exact ⟨S ++ B₀, List.mem_map_of_mem hB₀,
            List.mem_append_left _ huS, List.mem_append_left _ hvS⟩
        · obtain ⟨B, hBm, hvB⟩ := hb_cov v hvK
          exact ⟨S ++ B, List.mem_map_of_mem hBm,
            List.mem_append_left _ huS, List.mem_append_right _ hvB⟩
        · obtain ⟨B, hBm, huB⟩ := hb_cov u huK
          exact ⟨S ++ B, List.mem_map_of_mem hBm,
            List.mem_append_right _ huB, List.mem_append_left _ hvS⟩
        · obtain ⟨B, hBm, huB, hvB⟩ := hb_edge u huK v hvK hadj
          exact ⟨S ++ B, List.mem_map_of_mem hBm,
            List.mem_append_right _ huB, List.mem_append_right _ hvB⟩
      · simp only [raw, List.length_map, List.getElem_map, List.mem_append] at ha hb hc hua huc ⊢
        by_cases huS : u ∈ S
        · exact Or.inl huS
        · exact Or.inr (hb_int u (((hmem_dom u).mp hu).resolve_left huS) a b c ha hb hc hab hbc
            (hua.resolve_left huS) (huc.resolve_left huS))
    obtain ⟨h1, h2, h3, h4⟩ := dedupBags_spec hdom_nd hraw_val
    refine ⟨h1, h2, fun u huS ↦ h3 u ((hmem_dom u).mpr (Or.inl huS)) ?_, h4⟩
    rcases hrec : recSolve (subgraphOn G K) with _ | ⟨B₀, _⟩
    · exact absurd hrec hb_ne
    · simp [raw, hrec, huS]
  · obtain ⟨cand, hfind, hsol⟩ :
        ∃ cand ∈ (K.flatMap fun v ↦ (subsetsLe (p + 1) S).map fun S₀ ↦ (v, S₀)),
          (let v := cand.1
           let S₀ := cand.2
           let dropped := S.filter fun x ↦ !S₀.elem x
           if !(dropped.all fun x ↦ K.all fun u ↦ !G.adjBool x u) then none
           else
             let S' := V.filter fun u ↦ S₀.elem u || (u == v)
             let subComps := componentsOf G (K.filter fun u ↦ u != v)
             let isSmall (Ka : List ℕ) : Bool :=
               isValidBagsBool G (approxBagBound p) Ka (recSolve (subgraphOn G Ka))
             let small := subComps.filter isSmall
             let big := subComps.filter fun Ka ↦ !isSmall Ka
             let prefixBags : List (List ℕ) :=
               [S ++ [v]] ++ small.flatMap fun Ka ↦
                 (recSolve (subgraphOn G Ka)).map fun B ↦ S' ++ B
             if big.isEmpty then some (dedupBags dom prefixBags)
             else if big.length == 1 then
               match pwLookup T (S', big.headD []) with
               | some E => some (dedupBags dom (prefixBags ++ E))
               | none => none
             else none) = some bags := by
      revert hsol
      generalize hf : List.find? _
        (K.flatMap fun v ↦ (subsetsLe (p + 1) S).map fun S₀ ↦ (v, S₀)) = fc
      cases fc with
      | none => intro h; cases h
      | some c => intro h; exact ⟨c, List.mem_of_find?_eq_some hf, h⟩
    obtain ⟨v, hvK, hS₀m⟩ := List.mem_flatMap.mp hfind
    obtain ⟨S₀, hS₀_in, rfl⟩ := List.mem_map.mp hS₀m
    obtain ⟨hS₀_sub, hS₀_len⟩ := (mem_subsetsLe_iff (p + 1) S S₀).mp hS₀_in
    dsimp only at hsol
    by_cases hdrop_bad :
        (!((S.filter fun x ↦ !S₀.elem x).all fun x ↦ K.all fun u ↦ !G.adjBool x u)) = true
    · rw [ite_eq_left hdrop_bad] at hsol; cases hsol
    rw [ite_eq_right hdrop_bad] at hsol
    have hdrop : ∀ x ∈ S, x ∉ S₀ → ∀ u ∈ K, ¬ G.toSimpleGraph.Adj x u := by
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_filter,
        List.elem_eq_mem, decide_eq_false_iff_not, Graph.adjBool_eq_false_iff] at hdrop_bad
      exact fun x hxS hx0 u huK ↦ hdrop_bad x ⟨hxS, hx0⟩ u huK
    let S' := V.filter fun u ↦ S₀.elem u || (u == v)
    have hmem_S' (u : ℕ) : u ∈ S' ↔ u ∈ S₀ ∨ u = v := by
      simp only [S', List.mem_filter, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq,
        beq_iff_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun h0 ↦ hS_sub.subset (hS₀_sub.subset h0))
        fun hv ↦ hv.symm ▸ hK_sub.subset hvK, h⟩⟩
    have hS'_dom {u : ℕ} (hu : u ∈ S') : u ∈ dom :=
      (hmem_dom u).mpr <| ((hmem_S' u).mp hu).imp (fun h ↦ hS₀_sub.subset h)
        (fun h ↦ by rw [h]; exact hvK)
    have hS'_len : S'.length ≤ p + 2 := by
      rw [← List.toFinset_card_of_nodup (hVnd.filter _)]
      have hfs : S'.toFinset ⊆ insert v S₀.toFinset := fun u hu ↦ by
        rcases (hmem_S' u).mp (List.mem_toFinset.mp hu) with h0 | huv
        · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr h0)
        · rw [huv]; exact Finset.mem_insert_self v _
      calc S'.toFinset.card ≤ (insert v S₀.toFinset).card := Finset.card_le_card hfs
        _ ≤ S₀.toFinset.card + 1 := Finset.card_insert_le _ _
        _ ≤ S₀.length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
        _ ≤ p + 2 := by omega
    let Kv := K.filter fun u ↦ u != v
    have hKv_nd : Kv.Nodup := hK_nd.filter _
    have hcKv := componentsOf_spec G hKv_nd
    let subComps := componentsOf G Kv
    have hsc_nd : subComps.Nodup := by
      unfold subComps componentsOf
      rw [List.nodup_map_iff_inj_on (hKv_nd.filter _)]
      intro x hx y hy heq
      rw [← beq_iff_eq.mp (List.mem_filter.mp hx).2,
        ← beq_iff_eq.mp (List.mem_filter.mp hy).2, heq]
    let isSmall (Ka : List ℕ) : Bool :=
      isValidBagsBool G (approxBagBound p) Ka (recSolve (subgraphOn G Ka))
    let small := subComps.filter isSmall
    let big := subComps.filter fun Ka ↦ !isSmall Ka
    let seg (Ka : List ℕ) : List (List ℕ) :=
      (recSolve (subgraphOn G Ka)).map fun B ↦ S' ++ B
    let tail : List (List ℕ) :=
      if big.isEmpty then [] else (pwLookup T (S', big.headD [])).getD []
    -- Unify `big = []` and `big = [Kstar]` by proving `E = tail` covers `big`!
    obtain ⟨hbig_spec, rfl⟩ :
        ((big = [] ∧ tail = []) ∨
          ∃ Kstar ∈ subComps, big = [Kstar] ∧ Kstar ∉ small ∧
            isValidBagsBool G (approxBagBound (p + 1))
              (V.filter fun u ↦ S'.elem u || Kstar.elem u) tail = true ∧
            (∀ u ∈ S', u ∈ tail.headD [])) ∧
        bags = dedupBags dom ([S ++ [v]] ++ small.flatMap seg ++ tail) := by
      by_cases hb0 : big.isEmpty = true
      · rw [ite_eq_left hb0, Option.some.injEq] at hsol
        exact ⟨Or.inl ⟨List.isEmpty_iff.mp hb0, by simp [tail, hb0]⟩, by
          have ht : tail = [] := by simp [tail, hb0]
          rw [ht, List.append_nil, ← hsol]⟩
      · rw [ite_eq_right hb0] at hsol
        by_cases hb1 : (big.length == 1) = true
        · rw [ite_eq_left hb1] at hsol
          cases hlk : pwLookup T (S', big.headD []) with
          | none => rw [hlk] at hsol; cases hsol
          | some E =>
            rw [hlk, Option.some.injEq] at hsol
            obtain ⟨Kstar, hbig_eq⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp hb1)
            have hKm_big : Kstar ∈ big := by rw [hbig_eq]; exact List.mem_singleton.mpr rfl
            have ⟨hK_sc, hK_ns⟩ := List.mem_filter.mp hKm_big
            have hhd : big.headD [] = Kstar := by simp [hbig_eq]
            have htail_eq : tail = E := by
              dsimp only [tail]
              rw [ite_eq_right hb0, hlk]
              rfl
            simp only [pwLookup, Option.map_eq_some_iff] at hlk
            obtain ⟨entry, hfe, rfl⟩ := hlk
            have hent_eq : entry.1 = (S', Kstar) := by
              have he := List.find?_some hfe
              simp only [decide_eq_true_eq, hhd] at he
              exact he
            have hTs := hT entry (List.mem_of_find?_eq_some hfe)
            refine ⟨Or.inr ⟨Kstar, hK_sc, hbig_eq,
              fun hs ↦ by have := (List.mem_filter.mp hs).2; simp [this] at hK_ns,
              ?_, ?_⟩, ?_⟩
            · rw [htail_eq]; simpa [hent_eq] using hTs.2.1
            · rw [htail_eq]; simpa [hent_eq] using hTs.2.2.2.1
            · rw [← hsol, htail_eq]
        · rw [ite_eq_right hb1] at hsol; cases hsol
    -- Verify `isValidBagsBool` for `raw := ([S ++ [v]] ++ small.flatMap seg) ++ tail`!
    let mid := small.flatMap seg
    let raw := ([S ++ [v]] ++ mid) ++ tail
    have hseg_spec {Ka : List ℕ} (hKas : Ka ∈ small) :=
      (isValidBagsBool_eq_true_iff G (approxBagBound p) Ka _).mp (List.mem_filter.mp hKas).2
    have hmid_S' {B : List ℕ} (hBm : B ∈ mid) : ∀ s ∈ S', s ∈ B := by
      obtain ⟨Ka, _, hBs⟩ := List.mem_flatMap.mp hBm
      obtain ⟨B₀, _, rfl⟩ := List.mem_map.mp hBs
      exact fun s hs ↦ List.mem_append_left _ hs
    have hmid_sub {B : List ℕ} (hBm : B ∈ mid) {u : ℕ} (hu : u ∈ B) (hunS' : u ∉ S') :
        ∃ Ka ∈ small, B ∈ seg Ka ∧ u ∈ Ka := by
      obtain ⟨Ka, hKas, hBs⟩ := List.mem_flatMap.mp hBm
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hBs
      have huB₀ := (List.mem_append.mp hu).resolve_left hunS'
      exact ⟨Ka, hKas, List.mem_map_of_mem hB₀, ((hseg_spec hKas).2.1 B₀ hB₀).2 u huB₀⟩
    have hsub_part {Ka : List ℕ} (hKa : Ka ∈ subComps) : Ka ∈ small ∨ Ka ∈ big := by
      by_cases hs : isSmall Ka = true
      · exact Or.inl (List.mem_filter.mpr ⟨hKa, hs⟩)
      · exact Or.inr (List.mem_filter.mpr ⟨hKa, by simp [hs]⟩)
    have hraw_val : isValidBagsBool G (approxBagBound (p + 1)) dom raw = true := by
      rw [isValidBagsBool_eq_true_iff]
      refine ⟨by simp [raw], fun A hA ↦ ?_, fun u hu ↦ ?_,
        fun u hu w hw hadj ↦ ?_, fun u hu a b c ha hb hc hab hbc hua huc ↦ ?_⟩
      · rcases List.mem_append.mp hA with hAm | hAt
        · rcases List.mem_cons.mp hAm with rfl | hAmid
          · refine ⟨by simp; have := succ_le_approxBagBound p; omega, fun u hu ↦
              (hmem_dom u).mpr <| (List.mem_append.mp hu).imp id fun h ↦
                (by rw [List.mem_singleton.mp h]; exact hvK)⟩
          · obtain ⟨Ka, hKas, hAs⟩ := List.mem_flatMap.mp hAmid
            obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hAs
            obtain ⟨hbl, hbs⟩ := (hseg_spec hKas).2.1 B₀ hB₀
            have hKa_K : ∀ x ∈ Ka, x ∈ K := fun x hx ↦
              (List.mem_filter.mp ((hcKv.1 Ka (List.mem_filter.mp hKas).1).2.1.subset hx)).1
            exact ⟨by simp; omega, fun u hu ↦ (List.mem_append.mp hu).elim hS'_dom
              fun h ↦ (hmem_dom u).mpr (Or.inr (hKa_K u (hbs u h)))⟩
        · rcases hbig_spec with ⟨_, hte⟩ | ⟨Kstar, hKsc, _, _, htv, _⟩
          · simp [hte] at hAt
          · obtain ⟨_, htlen, _, _, _⟩ := (isValidBagsBool_eq_true_iff _ _ _ _).mp htv
            obtain ⟨hal, has⟩ := htlen A hAt
            have hKs_K : ∀ x ∈ Kstar, x ∈ K := fun x hx ↦
              (List.mem_filter.mp ((hcKv.1 Kstar hKsc).2.1.subset hx)).1
            refine ⟨hal, fun u hu ↦ ?_⟩
            have hm := List.mem_filter.mp (has u hu)
            simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hm
            exact hm.2.elim hS'_dom fun h ↦ (hmem_dom u).mpr (Or.inr (hKs_K u h))
      · have hcov_kv {x : ℕ} (hxK : x ∈ K) (hxv : x ≠ v) :
            ∃ B ∈ mid ++ tail, x ∈ B := by
          obtain ⟨Ka, hKa, hxKa⟩ := hcKv.2.1 x (List.mem_filter.mpr ⟨hxK, by simp [hxv]⟩)
          rcases hsub_part hKa with hKas | hKab
          · obtain ⟨B₀, hB₀, hxB⟩ := (hseg_spec hKas).2.2.1 x hxKa
            exact ⟨S' ++ B₀, List.mem_append_left _
              (List.mem_flatMap.mpr ⟨Ka, hKas, List.mem_map_of_mem hB₀⟩),
              List.mem_append_right _ hxB⟩
          · rcases hbig_spec with ⟨hbe, _⟩ | ⟨Kstar, _, hbe, _, htv, _⟩
            · simp [hbe] at hKab
            · have rfl_K : Ka = Kstar := List.mem_singleton.mp (hbe ▸ hKab)
              subst rfl_K
              obtain ⟨_, _, htcov, _, _⟩ := (isValidBagsBool_eq_true_iff _ _ _ _).mp htv
              obtain ⟨B, hBm, hxB⟩ := htcov x
                (List.mem_filter.mpr ⟨hK_sub.subset hxK, by simp [hxKa]⟩)
              exact ⟨B, List.mem_append_right _ hBm, hxB⟩
        rcases (hmem_dom u).mp hu with huS | huK
        · exact ⟨S ++ [v], by simp [raw], List.mem_append_left _ huS⟩
        · by_cases huv : u = v
          · exact ⟨S ++ [v], by simp [raw], by simp [huv]⟩
          · obtain ⟨B, hBm, huB⟩ := hcov_kv huK huv
            exact ⟨B, by simpa [raw, List.append_assoc] using Or.inr hBm, huB⟩
      · have hedge_S'_kv {s x : ℕ} (hs : s ∈ S') (hxK : x ∈ K) (hxv : x ≠ v)
            (hsx : G.toSimpleGraph.Adj s x) : ∃ B ∈ raw, s ∈ B ∧ x ∈ B := by
          obtain ⟨Ka, hKa, hxKa⟩ := hcKv.2.1 x (List.mem_filter.mpr ⟨hxK, by simp [hxv]⟩)
          rcases hsub_part hKa with hKas | hKab
          · obtain ⟨B₀, hB₀, hxB⟩ := (hseg_spec hKas).2.2.1 x hxKa
            exact ⟨S' ++ B₀, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨Ka, hKas, List.mem_map_of_mem hB₀⟩)),
              List.mem_append_left _ hs, List.mem_append_right _ hxB⟩
          · rcases hbig_spec with ⟨hbe, _⟩ | ⟨Kstar, _, hbe, _, htv, _⟩
            · simp [hbe] at hKab
            · have hKK' : Ka = Kstar := List.mem_singleton.mp (hbe ▸ hKab); subst hKK'
              obtain ⟨_, _, _, htedge, _⟩ := (isValidBagsBool_eq_true_iff _ _ _ _).mp htv
              obtain ⟨B, hBm, hsB, hxB⟩ := htedge s
                (List.mem_filter.mpr ⟨(List.mem_filter.mp hs).1, by simp [hs]⟩) x
                (List.mem_filter.mpr ⟨hK_sub.subset hxK, by simp [hxKa]⟩) hsx
              exact ⟨B, List.mem_append_right _ hBm, hsB, hxB⟩
        rcases (hmem_dom u).mp hu with huS | huK <;>
          rcases (hmem_dom w).mp hw with hwS | hwK
        · exact ⟨S ++ [v], by simp [raw], List.mem_append_left _ huS,
            List.mem_append_left _ hwS⟩
        · by_cases hu0 : u ∈ S₀
          · by_cases hwv : w = v
            · exact ⟨S ++ [v], by simp [raw], List.mem_append_left _ huS, by simp [hwv]⟩
            · exact hedge_S'_kv ((hmem_S' u).mpr (Or.inl hu0)) hwK hwv hadj
          · exact absurd hadj (hdrop u huS hu0 w hwK)
        · by_cases hw0 : w ∈ S₀
          · by_cases huv : u = v
            · exact ⟨S ++ [v], by simp [raw], by simp [huv], List.mem_append_left _ hwS⟩
            · obtain ⟨B, hBm, hwB, huB⟩ :=
                hedge_S'_kv ((hmem_S' w).mpr (Or.inl hw0)) huK huv hadj.symm
              exact ⟨B, hBm, huB, hwB⟩
          · exact absurd hadj.symm (hdrop w hwS hw0 u huK)
        · by_cases huv : u = v
          · subst huv
            have hwv : w ≠ u := hadj.ne.symm
            exact hedge_S'_kv ((hmem_S' u).mpr (Or.inr rfl)) hwK hwv hadj
          · by_cases hwv : w = v
            · subst hwv
              obtain ⟨B, hBm, hwB, huB⟩ :=
                hedge_S'_kv ((hmem_S' w).mpr (Or.inr rfl)) huK huv hadj.symm
              exact ⟨B, hBm, huB, hwB⟩
            · obtain ⟨Ka, hKa, huKa⟩ := hcKv.2.1 u (List.mem_filter.mpr ⟨huK, by simp [huv]⟩)
              have hwKa := hcKv.2.2.2.1 Ka hKa u huKa w
                (List.mem_filter.mpr ⟨hwK, by simp [hwv]⟩) hadj
              rcases hsub_part hKa with hKas | hKab
              · obtain ⟨B₀, hB₀, huB, hwB⟩ := (hseg_spec hKas).2.2.2.1 u huKa w hwKa hadj
                exact ⟨S' ++ B₀, List.mem_append_left _ (List.mem_cons_of_mem _
                  (List.mem_flatMap.mpr ⟨Ka, hKas, List.mem_map_of_mem hB₀⟩)),
                  List.mem_append_right _ huB, List.mem_append_right _ hwB⟩
              · rcases hbig_spec with ⟨hbe, _⟩ | ⟨Kstar, _, hbe, _, htv, _⟩
                · simp [hbe] at hKab
                · have hKK' : Ka = Kstar := List.mem_singleton.mp (hbe ▸ hKab); subst hKK'
                  obtain ⟨_, _, _, htedge, _⟩ := (isValidBagsBool_eq_true_iff _ _ _ _).mp htv
                  obtain ⟨B, hBm, huB, hwB⟩ := htedge u
                    (List.mem_filter.mpr ⟨hK_sub.subset huK, by simp [huKa]⟩) w
                    (List.mem_filter.mpr ⟨hK_sub.subset hwK, by simp [hwKa]⟩) hadj
                  exact ⟨B, List.mem_append_right _ hBm, huB, hwB⟩
      · -- Interval property on `raw = ([S ++ [v]] ++ mid) ++ tail`!
        have hpre_mem {i : ℕ} (hi : i < ([S ++ [v]] ++ mid).length) (hs : u ∈ S') :
            u ∈ ([S ++ [v]] ++ mid)[i] := by
          cases i with
          | zero =>
            rcases (hmem_S' u).mp hs with hu0 | rfl
            · exact List.mem_append_left _ (hS₀_sub.subset hu0)
            · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
          | succ i => exact hmid_S' (List.getElem_mem (by simp at hi; omega)) u hs
        by_cases huS' : u ∈ S'
        · by_cases hb_pre : b < ([S ++ [v]] ++ mid).length
          · rw [List.getElem_append_left hb_pre]
            exact hpre_mem hb_pre huS'
          · have hc_tail : ¬ c < ([S ++ [v]] ++ mid).length := by omega
            rw [List.getElem_append_right (by omega)] at huc ⊢
            have hclen : c < ([S ++ [v]] ++ mid).length + tail.length := by
              simpa only [raw, List.length_append] using hc
            have hblen : b < ([S ++ [v]] ++ mid).length + tail.length := by
              simpa only [raw, List.length_append] using hb
            rcases hbig_spec with ⟨_, hte⟩ | ⟨Kstar, _, _, _, htv, hth⟩
            · rw [hte, List.length_nil, Nat.add_zero] at hclen
              exact absurd hclen hc_tail
            · obtain ⟨htne, _, _, _, htint⟩ := (isValidBagsBool_eq_true_iff _ _ _ _).mp htv
              have hu0_t : u ∈ tail[0]'(List.length_pos_of_ne_nil htne) := by
                have hhd_eq : tail.headD [] = tail[0]'(List.length_pos_of_ne_nil htne) := by
                  obtain ⟨E₀, Es, heq⟩ := List.exists_cons_of_ne_nil htne
                  simp [heq]
                rw [← hhd_eq]
                exact hth u huS'
              exact htint u (List.mem_filter.mpr ⟨(List.mem_filter.mp huS').1, by simp [huS']⟩)
                0 (b - ([S ++ [v]] ++ mid).length) (c - ([S ++ [v]] ++ mid).length)
                (List.length_pos_of_ne_nil htne) (by omega)
                (by omega) (Nat.zero_le _) (by omega) hu0_t huc
        · -- `u ∉ S'`: the three zones `[S ++ [v]]`, `mid`, and `tail` contain pairwise disjoint
          -- subsets of `dom \ S'` (`S \ S₀`, `⋃_{Ka ∈ small} Ka`, and `Kstar`)!
          have hnot_mid_of_S (huS : u ∈ S) {B : List ℕ} (hBm : B ∈ mid) : u ∉ B := fun huB ↦ by
            obtain ⟨Ka, hKas, _, huKa⟩ := hmid_sub hBm huB huS'
            exact hSK_disj u huS
              (List.mem_filter.mp ((hcKv.1 Ka (List.mem_filter.mp hKas).1).2.1.subset huKa)).1
          have hnot_tail_of_not_big (hnb : ∀ Kstar ∈ big, u ∉ Kstar)
              {B : List ℕ} (hBt : B ∈ tail) : u ∉ B := fun huB ↦ by
            rcases hbig_spec with ⟨_, hte⟩ | ⟨Kstar, _, hbe, _, htv, _⟩
            · simp [hte] at hBt
            · obtain ⟨_, htlen, _, _, _⟩ := (isValidBagsBool_eq_true_iff _ _ _ _).mp htv
              have hm := List.mem_filter.mp ((htlen B hBt).2 u huB)
              simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hm
              exact hm.2.elim huS' (hnb Kstar (by rw [hbe]; exact List.mem_singleton.mpr rfl))
          have hnot_0_of_kv (huK : u ∈ K) : u ∉ S ++ [v] := fun h0 ↦
            (List.mem_append.mp h0).elim (fun hs ↦ hSK_disj u hs huK)
              fun hv ↦ huS' ((hmem_S' u).mpr (Or.inr (List.mem_singleton.mp hv)))
          simp only [raw, List.length_append, List.length_singleton] at ha hb hc
          by_cases ha0 : a = 0
          · subst ha0
            have hua0 : u ∈ S ++ [v] := by simpa [raw] using hua
            have huS : u ∈ S := (List.mem_append.mp hua0).resolve_right
              fun hv ↦ huS' ((hmem_S' u).mpr (Or.inr (List.mem_singleton.mp hv)))
            have hc0 : c = 0 := by
              by_contra hc_pos
              by_cases hcm : c < 1 + mid.length
              · have hmem : u ∈ mid[c - 1]'(by omega) := by
                  rw [List.getElem_append_left (by simp; omega)] at huc
                  rcases c with _ | c; · omega
                  simpa using huc
                exact hnot_mid_of_S huS (List.getElem_mem _) hmem
              · rw [List.getElem_append_right (by simp; omega)] at huc
                exact hnot_tail_of_not_big
                  (fun Kstar hKb huKs ↦ hSK_disj u huS (List.mem_filter.mp
                    ((hcKv.1 Kstar (List.mem_filter.mp hKb).1).2.1.subset huKs)).1)
                  (List.getElem_mem _) huc
            have hb0 : b = 0 := by omega
            subst hb0; exact hua
          · by_cases ham : a < 1 + mid.length
            · have huam : u ∈ mid[a - 1]'(by omega) := by
                rw [List.getElem_append_left (by simp; omega)] at hua
                rcases a with _ | a; · omega
                simpa using hua
              obtain ⟨Ka, hKas, _, huKa⟩ := hmid_sub (List.getElem_mem _) huam huS'
              have hcm : c < 1 + mid.length := lt_of_not_ge fun hge ↦ by
                rw [List.getElem_append_right (by simp; omega)] at huc
                refine hnot_tail_of_not_big (fun Kstar hKb huKs ↦ ?_) (List.getElem_mem _) huc
                have hne : Ka ≠ Kstar := fun heq ↦ by
                  have h1 := (List.mem_filter.mp hKas).2
                  have h2 := (List.mem_filter.mp hKb).2
                  change (!isSmall Kstar) = true at h2; rw [← heq, h1] at h2; simp at h2
                exact hcKv.2.2.1 Ka (List.mem_filter.mp hKas).1 Kstar
                  (List.mem_filter.mp hKb).1 hne u huKa huKs
              have hucm : u ∈ mid[c - 1]'(by omega) := by
                rw [List.getElem_append_left (by simp; omega)] at huc
                rcases c with _ | c; · omega
                simpa using huc
              let seg' (X : List ℕ) : List (List ℕ) :=
                (recSolve (subgraphOn G X)).map fun B ↦ B.filter (fun z ↦ !S'.elem z)
              have hmid_len : (small.flatMap seg').length = mid.length := by
                dsimp [mid, seg, seg']
                clear * -
                induction small with
                | nil => rfl
                | cons x xs ih => simp
              have hmid_iff : ∀ (ls : List (List ℕ)) (i : ℕ)
                  (hi : i < (ls.flatMap seg).length)
                  (hi' : i < (ls.flatMap seg').length),
                  u ∈ (ls.flatMap seg')[i] ↔ u ∈ (ls.flatMap seg)[i] := by
                intro ls; induction ls with
                | nil => intro _ hi; simp at hi
                | cons X xs ih =>
                  intro i hi hi'
                  simp only [List.flatMap_cons, List.length_append, seg, seg',
                    List.length_map] at hi hi' ⊢
                  by_cases hlt : i < (recSolve (subgraphOn G X)).length
                  · rw [List.getElem_append_left (by simp [hlt]),
                    List.getElem_append_left (by simp [hlt])]
                    simp [huS']
                  · rw [List.getElem_append_right (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                    simp only [List.length_map]
                    exact ih (i - (recSolve (subgraphOn G X)).length)
                      (by dsimp [seg]; omega) (by dsimp [seg']; omega)
              have hmem_b' := flatMap_interval_of_disjoint (hsc_nd.filter _)
                (fun K₁ h1 K₂ h2 ↦ hcKv.2.2.1 K₁ (List.mem_filter.mp h1).1
                  K₂ (List.mem_filter.mp h2).1) seg'
                (fun X hXs B hBs z hz ↦ by
                  obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hBs
                  exact ((hseg_spec hXs).2.1 B₀ hB₀).2 z (List.mem_filter.mp hz).1)
                (fun X hXs z hz i j k hi hj hk hij hjk hzi hzk ↦ by
                  simp only [seg', List.length_map, List.getElem_map, List.mem_filter]
                    at hi hj hk hzi hzk ⊢
                  exact ⟨(hseg_spec hXs).2.2.2.2 z hz i j k hi hj hk hij hjk hzi.1 hzk.1, hzi.2⟩)
                (a := a - 1) (b := b - 1) (c := c - 1)
                (by rw [hmid_len]; omega) (by rw [hmid_len]; omega) (by rw [hmid_len]; omega)
                (by omega) (by omega)
                ((hmid_iff small (a - 1) (by change a - 1 < mid.length; omega)
                  (by rw [hmid_len]; omega)).mpr huam)
                ((hmid_iff small (c - 1) (by change c - 1 < mid.length; omega)
                  (by rw [hmid_len]; omega)).mpr hucm)
              have hubm := (hmid_iff small (b - 1) (by change b - 1 < mid.length; omega)
                (by rw [hmid_len]; omega)).mp hmem_b'
              rw [List.getElem_append_left (by simp; omega)]
              rcases b with _ | b; · omega
              simpa using hubm
            · -- Both `a, b, c` are in `tail`!
              rw [List.getElem_append_right (by simp; omega)] at hua huc ⊢
              rcases hbig_spec with ⟨_, hte⟩ | ⟨Kstar, _, _, _, htv, _⟩
              · simp [hte] at ha; omega
              · obtain ⟨_, htlen, _, _, htint⟩ := (isValidBagsBool_eq_true_iff _ _ _ _).mp htv
                have hud_t := (htlen _ (List.getElem_mem _)).2 u hua
                exact htint u hud_t _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)
                  (by simp; omega) (by simp; omega) hua huc
    obtain ⟨h1, h2, h3, h4⟩ := dedupBags_spec hdom_nd hraw_val
    exact ⟨h1, h2, fun u huS ↦ h3 u ((hmem_dom u).mpr (Or.inl huS)) (by simp [raw, huS]), h4⟩

end Papers.arxiv_2210_09899
