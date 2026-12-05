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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range

/-!
# Greedy Boolean Sequence Cover and Approximation Ratio (Section 3, Algorithm 2 & Theorem 3)

This module formalizes Algorithm 2 (`greedyBooleanSequenceCover`, ,
`main.tex:584-600`) and Theorem 3 (, `main.tex:608-716`, including Claims 1–3)
of Karpiński and Piotrów (`arXiv:2205.04129`).

## Main definitions

* `Papers.arxiv_2205_04129.IsGreedyTrace`, `IsGreedyOutput`: exact relational specification of
  Algorithm 2 (`main.tex:584-600`) capturing all tie-breaking choices among longest subsequences.
* `Papers.arxiv_2205_04129.greedyBooleanSequenceCover`: deterministic executable realization of
  Algorithm 2 on an ordered list of candidate sequences.
* `Papers.arxiv_2205_04129.tightTarget`, `tightGreedySeq`, `tightBlocks`, `tightPool`: the
  parametric tightness family (`m = M^2`, `M ≥ 2`) from `main.tex:619-632`.
* `Papers.arxiv_2205_04129.CoverAssignment`: explicit cover-position assignment `(g_{S'}, g_O)`
  realizing `f_{S'}`, `f_O`, `g_{S'}`, `g_O`, and the partition sets `O_i` (`main.tex:639-671`).

## Main results

* `IsGreedyOutput.subset`, `IsGreedyOutput.mutuallyDisjointIn`,
  `greedyBooleanSequenceCover_isGreedyOutput`: Algorithm 2's output specification (`main.tex:590`).
* `theorem_main_tight_family`, `theorem_main_exists`: **Theorem 3, Part 1** (`main.tex:609-611`,
  `619-632`) — for every `M ≥ 2`, there exist `S, S', O, d` with `len(S') = M = √(len(O))`.
* `greedy_partition_nonempty` (Claim 1), `greedy_partition_length_le` (Claim 2),
  `greedy_partition_card_le` (Claim 3 upper bound): the three structural claims (`main.tex:677-695`)
  on the partition `{O_1, …, O_{|S'|}}`.
* `claim3_lower_bound_counterexample`: concrete 4-literal witness showing that `O_i` can be empty
  (`|O_2| = 0`), clarifying that only the upper bound `|O_i| ≤ |s̄_i|` of Claim 3 holds in general
  and suffices for Theorem 3.
* `booleanSequenceCover_greedy_approx_sq`, `booleanSequenceCover_greedy_approx`, `theorem_main`:
  **Theorem 3 (, `main.tex:608-616`)** — for all `S, S', O, d`,
  `len(O) ≤ len(S')^2` and `len(S') ≥ √(len(O))`, and this bound is tight.
-/

public section

namespace Papers.arxiv_2205_04129

/-! ### Algorithm 2: `greedyBooleanSequenceCover` (, `main.tex:584-600`) -/

section GreedyAlgorithm

variable {X : Type*} [LinearOrder X]

/-- Exact execution trace of Algorithm 2 (`greedyBooleanSequenceCover`, ,
`main.tex:584-600`): repeatedly selects a longest nonempty subsequence `s ∈ S` of `d`, removes
`s` from `S` and `d`, and stops once no nonempty subsequence of `d` remains in `S`. -/
inductive IsGreedyTrace : Finset (BoolSeq X) → BoolSeq X → List (BoolSeq X) → Prop
  | stop {S : Finset (BoolSeq X)} {d : BoolSeq X}
      (hstop : ∀ s ∈ S, s.IsSubseq d → s.length = 0) :
      IsGreedyTrace S d []
  | step {S : Finset (BoolSeq X)} {d : BoolSeq X}
      (s : BoolSeq X) (rest : List (BoolSeq X))
      (hsS : s ∈ S) (hsSub : s.IsSubseq d) (hsPos : 0 < s.length)
      (hsMax : ∀ t ∈ S, t.IsSubseq d → t.length ≤ s.length)
      (hrest : IsGreedyTrace (S.erase s) (d.sub s) rest) :
      IsGreedyTrace S d (s :: rest)

/-- `S'` is a valid output of Algorithm 2 on inputs `S` and `d` if it is the
underlying set of some greedy execution trace. -/
def IsGreedyOutput (S : Finset (BoolSeq X)) (d : BoolSeq X) (S' : Finset (BoolSeq X)) : Prop :=
  ∃ tr : List (BoolSeq X), IsGreedyTrace S d tr ∧ tr.toFinset = S'

theorem IsGreedyTrace.subset {S : Finset (BoolSeq X)} {d : BoolSeq X}
    {tr : List (BoolSeq X)} (h : IsGreedyTrace S d tr) :
    tr.toFinset ⊆ S := by
  induction h with
  | stop _ => simp
  | step s rest hsS _ _ _ _ ih =>
    intro x hx
    rw [List.toFinset_cons, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hsS
    · exact Finset.mem_of_mem_erase (ih hx)

theorem IsGreedyTrace.nodup {S : Finset (BoolSeq X)} {d : BoolSeq X}
    {tr : List (BoolSeq X)} (h : IsGreedyTrace S d tr) :
    tr.Nodup := by
  induction h with
  | stop _ => exact List.nodup_nil
  | step s rest _ _ _ _ hrest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    have hsub := hrest.subset (List.mem_toFinset.mpr hmem)
    exact Finset.notMem_erase s _ hsub

theorem IsGreedyTrace.pos_length {S : Finset (BoolSeq X)} {d : BoolSeq X}
    {tr : List (BoolSeq X)} (h : IsGreedyTrace S d tr) :
    ∀ s ∈ tr, 0 < s.length := by
  induction h with
  | stop _ => intro _ hs; cases hs
  | step s rest _ _ hsPos _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hsPos
    · exact ih x hx

theorem IsGreedyTrace.mutuallyDisjointIn {S : Finset (BoolSeq X)} {d : BoolSeq X}
    {tr : List (BoolSeq X)} (h : IsGreedyTrace S d tr) :
    MutuallyDisjointIn tr.toFinset d := by
  induction h with
  | stop _ => simp
  | step s rest _ hsSub _ _ hrest ih =>
    have hs_notMem : s ∉ rest.toFinset := by
      intro hmem
      exact Finset.notMem_erase s _ (hrest.subset hmem)
    rw [List.toFinset_cons, mutuallyDisjointIn_insert_iff hs_notMem]
    exact ⟨hsSub, ih⟩

/-- Ensure clause of Algorithm 2 (`main.tex:590`): any output `S'` satisfies `S' ⊆ S`. -/
theorem IsGreedyOutput.subset {S : Finset (BoolSeq X)} {d : BoolSeq X} {S' : Finset (BoolSeq X)}
    (h : IsGreedyOutput S d S') : S' ⊆ S := by
  obtain ⟨tr, htr, rfl⟩ := h
  exact htr.subset

/-- Ensure clause of Algorithm 2 (`main.tex:590`): sequences in any output `S'` of Algorithm 2
are mutually disjoint in `d`. -/
theorem IsGreedyOutput.mutuallyDisjointIn {S : Finset (BoolSeq X)} {d : BoolSeq X}
    {S' : Finset (BoolSeq X)} (h : IsGreedyOutput S d S') : MutuallyDisjointIn S' d := by
  obtain ⟨tr, htr, rfl⟩ := h
  exact htr.mutuallyDisjointIn

/-- Deterministic selection of the first longest nonempty subsequence of `d` in list `L`. -/
private def pickLongestAux (d : BoolSeq X) : List (BoolSeq X) → Option (BoolSeq X)
  | [] => none
  | a :: as =>
    let best := pickLongestAux d as
    if a.IsSubseq d ∧ 0 < a.length then
      match best with
      | none => some a
      | some b => if b.length ≤ a.length then some a else some b
    else
      best

private theorem pickLongestAux_none_iff (d : BoolSeq X) (L : List (BoolSeq X)) :
    pickLongestAux d L = none ↔ ∀ s ∈ L, s.IsSubseq d → s.length = 0 := by
  induction L with
  | nil => simp [pickLongestAux]
  | cons a as ih =>
    unfold pickLongestAux
    split_ifs with h
    · cases hbest : pickLongestAux d as with
      | none =>
        dsimp only
        simp only [reduceCtorEq, false_iff, not_forall]
        exact ⟨a, List.mem_cons_self, h.1, Nat.ne_of_gt h.2⟩
      | some b =>
        dsimp only
        split_ifs <;>
        · simp only [false_iff, not_forall]
          exact ⟨a, List.mem_cons_self, h.1, Nat.ne_of_gt h.2⟩
    · rw [ih]
      constructor
      · intro hrest s hs hsub
        rcases List.mem_cons.mp hs with rfl | hs
        · by_contra hne
          exact h ⟨hsub, Nat.pos_of_ne_zero hne⟩
        · exact hrest s hs hsub
      · intro hall s hs hsub
        exact hall s (List.mem_cons_of_mem a hs) hsub

private theorem pickLongestAux_some_spec (d : BoolSeq X) (L : List (BoolSeq X)) {s : BoolSeq X}
    (hs : pickLongestAux d L = some s) :
    s ∈ L ∧ s.IsSubseq d ∧ 0 < s.length ∧ ∀ t ∈ L, t.IsSubseq d → t.length ≤ s.length := by
  induction L generalizing s with
  | nil => simp [pickLongestAux] at hs
  | cons a as ih =>
    unfold pickLongestAux at hs
    split_ifs at hs with ha
    · cases hbest : pickLongestAux d as with
      | none =>
        rw [hbest] at hs
        dsimp only at hs
        injection hs with has
        subst has
        have hnone := (pickLongestAux_none_iff d as).mp hbest
        refine ⟨List.mem_cons_self, ha.1, ha.2, fun t ht htsub => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact le_rfl
        · rw [hnone t ht htsub]
          exact Nat.zero_le _
      | some b =>
        rw [hbest] at hs
        dsimp only at hs
        obtain ⟨hbmem, hbsub, hbpos, hbmax⟩ := ih hbest
        split_ifs at hs with hle
        · injection hs with has
          subst has
          refine ⟨List.mem_cons_self, ha.1, ha.2, fun t ht htsub => ?_⟩
          rcases List.mem_cons.mp ht with rfl | ht
          · exact le_rfl
          · exact le_trans (hbmax t ht htsub) hle
        · injection hs with hbs
          subst hbs
          refine ⟨List.mem_cons_of_mem a hbmem, hbsub, hbpos, fun t ht htsub => ?_⟩
          rcases List.mem_cons.mp ht with rfl | ht
          · omega
          · exact hbmax t ht htsub
    · obtain ⟨hsmem, hssub, hspos, hsmax⟩ := ih hs
      refine ⟨List.mem_cons_of_mem a hsmem, hssub, hspos, fun t ht htsub => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · have h0 : t.length = 0 := by
          by_contra hne
          exact ha ⟨htsub, Nat.pos_of_ne_zero hne⟩
        omega
      · exact hsmax t ht htsub

private theorem length_filter_ne_lt {L : List (BoolSeq X)} {s : BoolSeq X} (hs : s ∈ L) :
    (L.filter fun x => decide (x ≠ s)).length < L.length := by
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨s, hs, by simp⟩

private def greedyTraceFuel : ℕ → List (BoolSeq X) → BoolSeq X → List (BoolSeq X)
  | 0, _, _ => []
  | n + 1, L, d =>
    match pickLongestAux d L with
    | none => []
    | some s => s :: greedyTraceFuel n (L.filter fun x => decide (x ≠ s)) (d.sub s)

/-- Executable deterministic trace of Algorithm 2 (`greedyBooleanSequenceCover`, ,
`main.tex:584-600`) on an ordered candidate list `L` and target sequence `d`. -/
def greedyTraceExec (L : List (BoolSeq X)) (d : BoolSeq X) : List (BoolSeq X) :=
  greedyTraceFuel L.length L d

/-- Executable deterministic Algorithm 2 (`greedyBooleanSequenceCover`, ). -/
def greedyBooleanSequenceCover (L : List (BoolSeq X)) (d : BoolSeq X) : Finset (BoolSeq X) :=
  (greedyTraceExec L d).toFinset

private theorem greedyTraceFuel_isGreedyTrace :
    ∀ (n : ℕ) (L : List (BoolSeq X)) (d : BoolSeq X),
      L.length ≤ n → IsGreedyTrace L.toFinset d (greedyTraceFuel n L d)
  | 0, L, d, hlen => by
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    exact IsGreedyTrace.stop (by simp)
  | n + 1, L, d, hlen => by
    unfold greedyTraceFuel
    cases hpick : pickLongestAux d L with
    | none =>
      refine IsGreedyTrace.stop fun s hs hsub => ?_
      exact (pickLongestAux_none_iff d L).mp hpick s (List.mem_toFinset.mp hs) hsub
    | some s =>
      obtain ⟨hmem, hsub, hpos, hmax⟩ := pickLongestAux_some_spec d L hpick
      have hlt : (L.filter fun x => decide (x ≠ s)).length < L.length := length_filter_ne_lt hmem
      have hih := greedyTraceFuel_isGreedyTrace n (L.filter fun x => decide (x ≠ s)) (d.sub s)
        (by omega)
      have hset : (L.filter fun x => decide (x ≠ s)).toFinset = L.toFinset.erase s := by
        ext x
        simp [and_comm]
      rw [hset] at hih
      exact IsGreedyTrace.step s _ (List.mem_toFinset.mpr hmem) hsub hpos
        (fun t ht htsub => hmax t (List.mem_toFinset.mp ht) htsub) hih

theorem greedyTraceExec_isGreedyTrace (L : List (BoolSeq X)) (d : BoolSeq X) :
    IsGreedyTrace L.toFinset d (greedyTraceExec L d) :=
  greedyTraceFuel_isGreedyTrace L.length L d le_rfl

/-- The deterministic executable algorithm `greedyBooleanSequenceCover` always produces a valid
`IsGreedyOutput`. -/
theorem greedyBooleanSequenceCover_isGreedyOutput (L : List (BoolSeq X)) (d : BoolSeq X) :
    IsGreedyOutput L.toFinset d (greedyBooleanSequenceCover L d) :=
  ⟨greedyTraceExec L d, greedyTraceExec_isGreedyTrace L d, rfl⟩

end GreedyAlgorithm

/-! ### Theorem 3, Part 1: Tightness family (`main.tex:609-611`, `619-632`) -/

section Tightness

/-- Target sequence `d̄ = ⟨0, 1, …, M² - 1⟩` of length `M²` (`main.tex:622`). -/
def tightTarget (M : ℕ) : BoolSeq ℕ :=
  BoolSeq.ofList (List.range (M * M))

/-- Greedy trap sequence `s_g = ⟨M - 1, 2M - 1, …, M² - 1⟩` of length `M` (`main.tex:623`). -/
def tightGreedySeq (M : ℕ) : BoolSeq ℕ :=
  BoolSeq.ofList ((List.range M).map fun r => (r + 1) * M - 1)

/-- The `r`-th optimal block `⟨rM, rM + 1, …, rM + M - 1⟩` of length `M` (`main.tex:624`). -/
def tightBlock (M : ℕ) (r : Fin M) : BoolSeq ℕ :=
  BoolSeq.ofList ((List.range M).map fun j => r.1 * M + j)

/-- The optimal solution `O` consisting of all `M` disjoint blocks (`main.tex:630-631`). -/
def tightBlocks (M : ℕ) : Finset (BoolSeq ℕ) :=
  Finset.univ.image (tightBlock M)

/-- The candidate pool `S = O ∪ {s_g}` (`main.tex:624`). -/
def tightPool (M : ℕ) : Finset (BoolSeq ℕ) :=
  insert (tightGreedySeq M) (tightBlocks M)

private theorem tightTarget_length (M : ℕ) : (tightTarget M).length = M * M := by
  simp [tightTarget]

private theorem tightTarget_count (M x : ℕ) :
    (tightTarget M).count x = if x < M * M then 1 else 0 := by
  rw [tightTarget, BoolSeq.count_ofList]
  have hnodup : (List.range (M * M)).Nodup := List.nodup_range
  by_cases hx : x < M * M
  · have hmem : x ∈ List.range (M * M) := List.mem_range.mpr hx
    simp [hx, List.Nodup.count hnodup, hmem]
  · have hmem : x ∉ List.range (M * M) := by simpa using hx
    simp [hx, List.count_eq_zero.mpr hmem]

private theorem tightGreedySeq_length (M : ℕ) : (tightGreedySeq M).length = M := by
  simp [tightGreedySeq]

private theorem tightGreedySeq_count {M : ℕ} (hM : 1 ≤ M) (x : ℕ) :
    (tightGreedySeq M).count x = if ∃ r < M, (r + 1) * M - 1 = x then 1 else 0 := by
  rw [tightGreedySeq, BoolSeq.count_ofList]
  have hinj : Function.Injective (fun r : ℕ => (r + 1) * M - 1) := by
    intro a b hab
    dsimp only at hab
    have ha : 1 ≤ (a + 1) * M := Nat.mul_pos (Nat.succ_pos a) (by omega)
    have hb : 1 ≤ (b + 1) * M := Nat.mul_pos (Nat.succ_pos b) (by omega)
    have hmul : (a + 1) * M = (b + 1) * M := by omega
    have hadd : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_right (by omega) hmul
    omega
  have hnodup : ((List.range M).map fun r => (r + 1) * M - 1).Nodup :=
    List.nodup_range.map hinj
  by_cases hx : ∃ r < M, (r + 1) * M - 1 = x
  · have hmem : x ∈ (List.range M).map fun r => (r + 1) * M - 1 := by
      rw [List.mem_map]
      obtain ⟨r, hr, rfl⟩ := hx
      exact ⟨r, List.mem_range.mpr hr, rfl⟩
    simp [hx, List.Nodup.count hnodup, hmem]
  · have hmem : x ∉ (List.range M).map fun r => (r + 1) * M - 1 := by
      rw [List.mem_map]
      rintro ⟨r, hr, rfl⟩
      exact hx ⟨r, List.mem_range.mp hr, rfl⟩
    simp [hx, List.count_eq_zero.mpr hmem]

private theorem tightBlock_length (M : ℕ) (r : Fin M) : (tightBlock M r).length = M := by
  simp [tightBlock]

private theorem tightBlock_count (M : ℕ) (r : Fin M) (x : ℕ) :
    (tightBlock M r).count x = if r.1 * M ≤ x ∧ x < (r.1 + 1) * M then 1 else 0 := by
  rw [tightBlock, BoolSeq.count_ofList]
  have hinj : Function.Injective (fun j : ℕ => r.1 * M + j) := fun a b h => by
    dsimp only at h
    omega
  have hnodup : ((List.range M).map fun j => r.1 * M + j).Nodup := List.nodup_range.map hinj
  by_cases hx : r.1 * M ≤ x ∧ x < (r.1 + 1) * M
  · have hmem : x ∈ (List.range M).map fun j => r.1 * M + j := by
      rw [List.mem_map]
      refine ⟨x - r.1 * M, List.mem_range.mpr ?_, by omega⟩
      have hmul : (r.1 + 1) * M = r.1 * M + M := Nat.succ_mul r.1 M
      omega
    simp [hx, List.Nodup.count hnodup, hmem]
  · have hmem : x ∉ (List.range M).map fun j => r.1 * M + j := by
      rw [List.mem_map]
      rintro ⟨j, hj, rfl⟩
      have hjM : j < M := List.mem_range.mp hj
      have hmul : (r.1 + 1) * M = r.1 * M + M := Nat.succ_mul r.1 M
      exact hx ⟨by omega, by omega⟩
    simp [hx, List.count_eq_zero.mpr hmem]

private theorem tightBlock_injective {M : ℕ} (hM : 1 ≤ M) : Function.Injective (tightBlock M) := by
  intro r₁ r₂ h
  have hc := congrArg (fun b => b.count (r₁.1 * M)) h
  rw [tightBlock_count, tightBlock_count] at hc
  have h1 : r₁.1 * M ≤ r₁.1 * M ∧ r₁.1 * M < (r₁.1 + 1) * M := by
    rw [Nat.succ_mul]
    omega
  simp only [h1, and_self, ↓reduceIte] at hc
  by_contra hne
  have h2 : ¬ (r₂.1 * M ≤ r₁.1 * M ∧ r₁.1 * M < (r₂.1 + 1) * M) := by
    intro ⟨hle, hlt⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · have : (r₁.1 + 1) * M ≤ r₂.1 * M := Nat.mul_le_mul_right M hlt'
      rw [Nat.succ_mul] at this
      omega
    · have : (r₂.1 + 1) * M ≤ r₁.1 * M := Nat.mul_le_mul_right M hgt'
      omega
  simp [h2] at hc

private theorem tightGreedySeq_notMem_tightBlocks {M : ℕ} (hM : 2 ≤ M) :
    tightGreedySeq M ∉ tightBlocks M := by
  intro hmem
  rw [tightBlocks, Finset.mem_image] at hmem
  obtain ⟨r, _, hr⟩ := hmem
  by_cases hr0 : r.1 = 0
  · have hc := congrArg (fun b => b.count 0) hr
    rw [tightBlock_count, tightGreedySeq_count (by omega)] at hc
    have h1 : r.1 * M ≤ 0 ∧ 0 < (r.1 + 1) * M := by simp [hr0]; omega
    have h2 : ¬ ∃ q < M, (q + 1) * M - 1 = 0 := by
      rintro ⟨q, _, hq⟩
      have : 2 ≤ (q + 1) * M := by
        calc
          2 ≤ 1 * M := by omega
          _ ≤ (q + 1) * M := Nat.mul_le_mul_right M (Nat.succ_pos q)
      omega
    simp [h1, h2] at hc
  · have hc := congrArg (fun b => b.count (M - 1)) hr
    rw [tightBlock_count, tightGreedySeq_count (by omega)] at hc
    have h1 : ∃ q < M, (q + 1) * M - 1 = M - 1 := ⟨0, by omega, by simp⟩
    have h2 : ¬ (r.1 * M ≤ M - 1 ∧ M - 1 < (r.1 + 1) * M) := by
      intro ⟨hle, _⟩
      have : M ≤ r.1 * M := by
        calc
          M = 1 * M := (Nat.one_mul M).symm
          _ ≤ r.1 * M := Nat.mul_le_mul_right M (by omega)
      omega
    simp [h1, h2] at hc

/-- **Theorem 3, Part 1 (parametric family, `main.tex:609-611`, `619-632`)**: for every `M ≥ 2`,
on `(tightPool M, tightTarget M)`, `S' = {tightGreedySeq M}` is an output of Algorithm 2,
`O = tightBlocks M` is an optimal solution to `\textsc{BooleanSequenceCover}`, `len(S') = M`,
`len(O) = M^2`, and `len(S') = √(len(O))`. -/
theorem theorem_main_tight_family (M : ℕ) (hM : 2 ≤ M) :
    {tightGreedySeq M} ⊆ tightPool M ∧
    tightBlocks M ⊆ tightPool M ∧
    IsGreedyOutput (tightPool M) (tightTarget M) {tightGreedySeq M} ∧
    IsOptimalCover (tightPool M) (tightTarget M) (tightBlocks M) ∧
    seqSetLen {tightGreedySeq M} = M ∧
    seqSetLen (tightBlocks M) = M ^ 2 ∧
    (seqSetLen {tightGreedySeq M} : ℝ) = Real.sqrt (seqSetLen (tightBlocks M) : ℝ) := by
  have hS'_sub : {tightGreedySeq M} ⊆ tightPool M :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have hO_sub : tightBlocks M ⊆ tightPool M := Finset.subset_insert _ _
  have hsg_sub : (tightGreedySeq M).IsSubseq (tightTarget M) := by
    rw [BoolSeq.isSubseq_iff_count_le]
    intro x
    rw [tightGreedySeq_count (by omega), tightTarget_count]
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨r, hr, rfl⟩ := h1
      have hmul : (r + 1) * M ≤ M * M := Nat.mul_le_mul_right M hr
      have hpos : 1 ≤ (r + 1) * M := Nat.mul_pos (Nat.succ_pos r) (by omega)
      omega
    · exact Nat.zero_le _
    · exact le_rfl
  have hall_len : ∀ t ∈ tightPool M, t.length = M := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact tightGreedySeq_length M
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
      exact tightBlock_length M r
  have hgreedy : IsGreedyOutput (tightPool M) (tightTarget M) {tightGreedySeq M} := by
    refine ⟨[tightGreedySeq M], ?_, by simp⟩
    refine IsGreedyTrace.step (tightGreedySeq M) []
      (Finset.mem_insert_self _ _) hsg_sub (by rw [tightGreedySeq_length]; omega)
      (fun t ht _ => by rw [hall_len t ht, tightGreedySeq_length]) ?_
    refine IsGreedyTrace.stop fun s hs hsub => ?_
    have hsB : s ∈ tightBlocks M := by
      have hne : s ≠ tightGreedySeq M := Finset.ne_of_mem_erase hs
      have hmem : s ∈ tightPool M := Finset.mem_of_mem_erase hs
      rcases Finset.mem_insert.mp hmem with rfl | hB
      · exact absurd rfl hne
      · exact hB
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hsB
    have hle := (BoolSeq.isSubseq_iff_count_le _ _).mp hsub ((r.1 + 1) * M - 1)
    rw [BoolSeq.count_sub, tightBlock_count, tightTarget_count, tightGreedySeq_count (by omega)]
      at hle
    have hpos : 1 ≤ (r.1 + 1) * M := Nat.mul_pos (Nat.succ_pos r.1) (by omega)
    have hmul : (r.1 + 1) * M ≤ M * M := Nat.mul_le_mul_right M r.2
    have hblk : r.1 * M ≤ (r.1 + 1) * M - 1 ∧ (r.1 + 1) * M - 1 < (r.1 + 1) * M := by
      rw [Nat.succ_mul]
      omega
    have hlt_mm : (r.1 + 1) * M - 1 < M * M := by omega
    have hsg : ∃ q < M, (q + 1) * M - 1 = (r.1 + 1) * M - 1 := ⟨r.1, r.2, rfl⟩
    simp [hblk, hlt_mm, hsg] at hle
  have hO_disj : MutuallyDisjointIn (tightBlocks M) (tightTarget M) := by
    rw [mutuallyDisjointIn_iff]
    intro x
    rw [tightBlocks, Finset.sum_image (fun _ _ _ _ h => tightBlock_injective (by omega) h)]
    rw [tightTarget_count]
    by_cases hx : x < M * M
    · simp only [hx, ↓reduceIte]
      have hq : x / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr hx
      let qFin : Fin M := ⟨x / M, hq⟩
      have hsum :
          ∑ r : Fin M, (tightBlock M r).count x = (tightBlock M qFin).count x := by
        refine Finset.sum_eq_single qFin ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro r _ hrne
        rw [tightBlock_count]
        have hnot : ¬ (r.1 * M ≤ x ∧ x < (r.1 + 1) * M) := by
          intro ⟨hle, hlt⟩
          have hdiv : x / M = r.1 := by
            have h1 : r.1 ≤ x / M := (Nat.le_div_iff_mul_le (by omega)).mpr hle
            have h2 : x / M < r.1 + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
            omega
          exact hrne (Fin.ext hdiv.symm)
        simp [hnot]
      rw [hsum, tightBlock_count]
      split_ifs <;> omega
    · simp only [hx, ↓reduceIte]
      have hzero : ∀ r : Fin M, (tightBlock M r).count x = 0 := by
        intro r
        rw [tightBlock_count]
        have hlt : (r.1 + 1) * M ≤ M * M := Nat.mul_le_mul_right M r.2
        have hnot : ¬ (r.1 * M ≤ x ∧ x < (r.1 + 1) * M) := by omega
        simp [hnot]
      simp [hzero]
  have hO_len : seqSetLen (tightBlocks M) = M ^ 2 := by
    rw [seqSetLen_eq, tightBlocks,
      Finset.sum_image (fun _ _ _ _ h => tightBlock_injective (by omega) h)]
    simp [tightBlock_length, sq]
  have hO_opt : IsOptimalCover (tightPool M) (tightTarget M) (tightBlocks M) := by
    rw [isOptimalCover_iff]
    refine ⟨hO_sub, hO_disj, fun S'' _ hdisj'' => ?_⟩
    have hle := seqSetLen_le_of_mutuallyDisjointIn hdisj''
    rw [tightTarget_length] at hle
    rw [hO_len, sq]
    exact hle
  have hS'_len : seqSetLen {tightGreedySeq M} = M := by
    rw [seqSetLen_singleton, tightGreedySeq_length]
  have hsqrt : (seqSetLen {tightGreedySeq M} : ℝ) = Real.sqrt (seqSetLen (tightBlocks M) : ℝ) := by
    rw [hS'_len, hO_len, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)]
  exact ⟨hS'_sub, hO_sub, hgreedy, hO_opt, hS'_len, hO_len, hsqrt⟩

/-- **Theorem 3, Part 1 (`main.tex:609-611`)**: there exist `S, S', O, d` (in fact with
non-degenerate `len(S') = 2`, `len(O) = 4`) such that `S', O ⊆ S`, `S'` is an output of
Algorithm 2, `O` is optimal, and `len(S') = √(len(O))`. -/
theorem theorem_main_exists :
    ∃ (S S' O : Finset (BoolSeq ℕ)) (d : BoolSeq ℕ),
      S' ⊆ S ∧ O ⊆ S ∧ IsGreedyOutput S d S' ∧ IsOptimalCover S d O ∧
        2 ≤ seqSetLen S' ∧ (seqSetLen S' : ℝ) = Real.sqrt (seqSetLen O : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := theorem_main_tight_family 2 le_rfl
  exact ⟨tightPool 2, {tightGreedySeq 2}, tightBlocks 2, tightTarget 2,
    h1, h2, h3, h4, by omega, h7⟩

end Tightness

/-! ### Theorem 3, Part 2: Partition construction, Claims 1–3, and `len(S') ≥ √(len(O))` -/

section ApproximationBound

variable {X : Type*} [LinearOrder X]

/-- The finite set of literal-occurrence positions `(l, p)` (`0 ≤ p < |d|_l`) representing the
indices `{1, …, |d|}` of `d` (`main.tex:639-664`). -/
def coverPositions (d : BoolSeq X) : Finset (X × ℕ) :=
  d.elems.toFinset.biUnion fun l => (Finset.range (d.count l)).image fun p => (l, p)

/-- A cover-position assignment `(gS, gO)` matching `main.tex:639-665`: maps each greedy sequence
`tr[i]` and each `o ∈ O` to pairwise disjoint subsets of `coverPositions d` having exact literal
multiplicities `|s|_l` and `|o|_l`. -/
structure CoverAssignment (tr : List (BoolSeq X)) (O : Finset (BoolSeq X)) (d : BoolSeq X) where
  /-- Positions of `d` covered by the `i`-th greedy sequence `tr[i]` (`g_{S'}(i)`). -/
  gS : Fin tr.length → Finset (X × ℕ)
  /-- Positions of `d` covered by each `o ∈ O` (`g_O(o)`). -/
  gO : BoolSeq X → Finset (X × ℕ)
  /-- Greedy cover sets lie in `coverPositions d`. -/
  gS_sub : ∀ i, gS i ⊆ coverPositions d
  /-- Greedy cover sets are pairwise disjoint. -/
  gS_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (gS i₁) (gS i₂)
  /-- Greedy cover sets match literal multiplicities. -/
  gS_count : ∀ i l, ((gS i).filter fun p => p.1 = l).card = (tr[i]).count l
  /-- Greedy cover sets have cardinality equal to sequence length. -/
  gS_card : ∀ i, (gS i).card = (tr[i]).length
  /-- Optimal cover sets lie in `coverPositions d`. -/
  gO_sub : ∀ o ∈ O, gO o ⊆ coverPositions d
  /-- Optimal cover sets are pairwise disjoint. -/
  gO_disj : ∀ o₁ ∈ O, ∀ o₂ ∈ O, o₁ ≠ o₂ → Disjoint (gO o₁) (gO o₂)
  /-- Optimal cover sets match literal multiplicities. -/
  gO_count : ∀ o ∈ O, ∀ l, ((gO o).filter fun p => p.1 = l).card = o.count l
  /-- Optimal cover sets have cardinality equal to sequence length. -/
  gO_card : ∀ o ∈ O, (gO o).card = o.length
  /-- Sequences shared by `O` and `S'` occupy the same positions (`gO (tr[i]) = gS i`). -/
  shared_eq : ∀ i : Fin tr.length, tr[i] ∈ O → gO (tr[i]) = gS i

/-- The partition block `O_i` (`1 ≤ i ≤ |S'|`) defined in `main.tex:666-671`: all nonempty
sequences `o ∈ O` whose cover set `gO o` intersects `gS i` and is disjoint from `gS j` for every
`j < i`. -/
def partitionBlock {tr : List (BoolSeq X)} {O : Finset (BoolSeq X)} {d : BoolSeq X}
    (A : CoverAssignment tr O d) (i : Fin tr.length) : Finset (BoolSeq X) :=
  (O.filter fun o => 0 < o.length).filter fun o =>
    (A.gO o ∩ A.gS i).Nonempty ∧ ∀ j : Fin tr.length, j.1 < i.1 → Disjoint (A.gO o) (A.gS j)

/-- Remaining target sequence `d` after subtracting the first `r` sequences of `tr`. -/
private def remTarget (d : BoolSeq X) (tr : List (BoolSeq X)) (r : ℕ) : BoolSeq X :=
  (tr.take r).foldl BoolSeq.sub d

private theorem remTarget_count (d : BoolSeq X) (tr : List (BoolSeq X)) (r : ℕ) (l : X) :
    (remTarget d tr r).count l =
      d.count l - ∑ j ∈ Finset.univ.filter (fun j : Fin tr.length => j.1 < r),
        (tr[j]).count l := by
  induction r generalizing d tr with
  | zero => simp [remTarget]
  | succ r ih =>
    cases tr with
    | nil => simp [remTarget]
    | cons a as =>
      have hfold : remTarget d (a :: as) (r + 1) = remTarget (d.sub a) as r := rfl
      rw [hfold, ih (d.sub a) as, BoolSeq.count_sub]
      have hsum :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (a :: as).length => j.1 < r + 1),
              ((a :: as)[j]).count l =
            a.count l +
              ∑ j ∈ Finset.univ.filter (fun j : Fin as.length => j.1 < r),
                (as[j]).count l := by
        let S₀ := Finset.univ.filter (fun j : Fin (a :: as).length => j.1 < r + 1)
        have h0 : (⟨0, Nat.succ_pos _⟩ : Fin (a :: as).length) ∈ S₀ := by
          simp [S₀]
        rw [← Finset.add_sum_erase S₀ (fun j => ((a :: as)[j]).count l) h0]
        congr 1
        symm
        refine Finset.sum_nbij (fun j : Fin as.length => j.succ) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.succ_lt_succ hj.2⟩⟩
        · intro j₁ _ j₂ _ heq
          exact Fin.succ_injective _ heq
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hj
          have hpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 => hj.1 (Fin.ext h0))
          have hjlt : j.1 < as.length + 1 := j.2
          refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by change j.1 - 1 < r; omega⟩
          · ext
            simp only [Fin.val_succ]
            omega
        · intro j _
          rfl
      rw [hsum]
      omega

/-- Prefix-suffix characterization of `IsGreedyTrace`: at step `i`, the remaining pool is
`S \ (tr.take i).toFinset`, the remaining target is `remTarget d tr i`, and `tr[i]` is maximal
among subsequences of `remTarget d tr i` in that pool; after `tr.length` steps, no nonempty
subsequence of `remTarget d tr tr.length` remains in `S \ tr.toFinset`. -/
private theorem isGreedyTrace_step_spec {S : Finset (BoolSeq X)} {d : BoolSeq X}
    {tr : List (BoolSeq X)} (htr : IsGreedyTrace S d tr) :
    (∀ i : Fin tr.length, ∀ t ∈ S, t ∉ tr.take i.1 →
        t.IsSubseq (remTarget d tr i.1) → t.length ≤ (tr[i]).length) ∧
    (∀ t ∈ S, t ∉ tr → t.IsSubseq (remTarget d tr tr.length) → t.length = 0) := by
  induction htr with
  | stop hstop =>
    refine ⟨fun i => Fin.elim0 i, fun t ht _ hsub => hstop t ht hsub⟩
  | @step S d s rest hsS hsSub hsPos hsMax hrest ih =>
    constructor
    · intro i t ht hnot hsub
      rcases i with ⟨i, hi⟩
      cases i with
      | zero =>
        exact hsMax t ht hsub
      | succ i =>
        have hts : t ≠ s := fun heq => hnot (by simp [heq])
        have ht' : t ∈ S.erase s := Finset.mem_erase.mpr ⟨hts, ht⟩
        have hnot' : t ∉ rest.take i := fun hmem => hnot (by simp [hmem])
        have hsub' : t.IsSubseq (remTarget (d.sub s) rest i) := hsub
        exact ih.1 ⟨i, Nat.lt_of_succ_lt_succ hi⟩ t ht' hnot' hsub'
    · intro t ht hnot hsub
      have hts : t ≠ s := fun heq => hnot (by simp [heq])
      have ht' : t ∈ S.erase s := Finset.mem_erase.mpr ⟨hts, ht⟩
      have hnot' : t ∉ rest := fun hmem => hnot (List.mem_cons_of_mem s hmem)
      exact ih.2 t ht' hnot' hsub

/-- Existence of a coherent `CoverAssignment` for any greedy trace and mutually disjoint `O ⊆ S`
(even with arbitrary literal multiplicities in `d`). -/
theorem exists_coverAssignment {S : Finset (BoolSeq X)} {d : BoolSeq X}
    {tr : List (BoolSeq X)} (htr : IsGreedyTrace S d tr)
    {O : Finset (BoolSeq X)} (hOdisj : MutuallyDisjointIn O d) :
    Nonempty (CoverAssignment tr O d) := by
  classical
  have hS'_disj : MutuallyDisjointIn tr.toFinset d := htr.mutuallyDisjointIn
  have hnodup : tr.Nodup := htr.nodup
  let offsetS : Fin tr.length → X → ℕ := fun i l =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin tr.length => j.1 < i.1), (tr[j]).count l
  have hsum_tr : ∀ l : X, (∑ i : Fin tr.length, (tr[i]).count l) ≤ d.count l := by
    intro l
    have hbij : ∑ i : Fin tr.length, (tr[i]).count l =
        ∑ s ∈ tr.toFinset, s.count l := by
      refine Finset.sum_nbij (fun i : Fin tr.length => tr[i]) ?_ ?_ ?_ ?_
      · intro i _; exact List.mem_toFinset.mpr (List.getElem_mem i.2)
      · intro i₁ _ i₂ _ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
      · intro s hs
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hs)
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact (mutuallyDisjointIn_iff _ _).mp hS'_disj l
  have hoffS_bound : ∀ i : Fin tr.length, ∀ l : X,
      offsetS i l + (tr[i]).count l ≤ d.count l := by
    intro i l
    have hsub : insert i (Finset.univ.filter (fun j : Fin tr.length => j.1 < i.1)) ⊆
        Finset.univ := Finset.subset_univ _
    have hnot : i ∉ Finset.univ.filter (fun j : Fin tr.length => j.1 < i.1) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin tr.length => (tr[j]).count l)
      hsub
    rw [Finset.sum_insert hnot] at hle
    have htot := hsum_tr l
    dsimp only [offsetS]
    omega
  have hoffS_mono : ∀ {i₁ i₂ : Fin tr.length}, i₁.1 < i₂.1 → ∀ l : X,
      offsetS i₁ l + (tr[i₁]).count l ≤ offsetS i₂ l := by
    intro i₁ i₂ hlt l
    have hsub : insert i₁ (Finset.univ.filter (fun j : Fin tr.length => j.1 < i₁.1)) ⊆
        Finset.univ.filter (fun j : Fin tr.length => j.1 < i₂.1) := by
      intro j hj
      rw [Finset.mem_filter]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨Finset.mem_univ _, hlt⟩
      · rw [Finset.mem_filter] at hj
        exact ⟨Finset.mem_univ _, lt_trans hj.2 hlt⟩
    have hnot : i₁ ∉ Finset.univ.filter (fun j : Fin tr.length => j.1 < i₁.1) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin tr.length => (tr[j]).count l)
      hsub
    rw [Finset.sum_insert hnot] at hle
    dsimp only [offsetS]
    omega
  let gS : Fin tr.length → Finset (X × ℕ) := fun i =>
    (tr[i]).elems.toFinset.biUnion fun l =>
      (Finset.Ico (offsetS i l) (offsetS i l + (tr[i]).count l)).image fun p => (l, p)
  have hgS_mem : ∀ i l p, (l, p) ∈ gS i ↔
      offsetS i l ≤ p ∧ p < offsetS i l + (tr[i]).count l := by
    intro i l p
    simp only [gS, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq,
      List.mem_toFinset]
    constructor
    · rintro ⟨l', _, p', hp', rfl, rfl⟩
      exact hp'
    · intro ⟨h1, h2⟩
      have hpos : 0 < (tr[i]).count l := by omega
      exact ⟨l, (BoolSeq.count_pos_iff_mem _ _).mp hpos, p, ⟨h1, h2⟩, rfl, rfl⟩
  have hgS_sub : ∀ i, gS i ⊆ coverPositions d := by
    intro i ⟨l, p⟩ hmem
    rw [hgS_mem] at hmem
    have hbd := hoffS_bound i l
    have hpos : 0 < d.count l := by omega
    simp only [coverPositions, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq, List.mem_toFinset]
    exact ⟨l, (BoolSeq.count_pos_iff_mem _ _).mp hpos, p, by omega, rfl, rfl⟩
  have hgS_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (gS i₁) (gS i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro ⟨l, p⟩ h1 h2
    rw [hgS_mem] at h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hoffS_mono hlt l; omega
    · have := hoffS_mono hgt l; omega
  have hgS_count : ∀ i l, ((gS i).filter fun p => p.1 = l).card = (tr[i]).count l := by
    intro i l
    have heq : (gS i).filter (fun p => p.1 = l) =
        (Finset.Ico (offsetS i l) (offsetS i l + (tr[i]).count l)).image fun p => (l, p) := by
      ext ⟨l', p⟩
      simp only [Finset.mem_filter, hgS_mem, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, rfl⟩
        exact ⟨p, hp, rfl, rfl⟩
      · rintro ⟨p', hp', rfl, rfl⟩
        exact ⟨hp', rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Ico]
    omega
  have hgS_card : ∀ i, (gS i).card = (tr[i]).length := by
    intro i
    rw [Finset.card_biUnion]
    · rw [(tr[i]).length_eq_sum_count]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Ico]
      omega
    · intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨l, p⟩ h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨_, _, h1'⟩ := h1
      obtain ⟨_, _, h2'⟩ := h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  let remO : List (BoolSeq X) := (O \ tr.toFinset).toList
  have hremO_nodup : remO.Nodup := Finset.nodup_toList _
  have hremO_mem : ∀ o, o ∈ remO ↔ o ∈ O \ tr.toFinset := fun o => Finset.mem_toList
  let avail : X → List ℕ := fun l =>
    (List.range (d.count l)).filter fun p =>
      decide (∀ i : Fin tr.length, tr[i] ∈ O →
        ¬ (offsetS i l ≤ p ∧ p < offsetS i l + (tr[i]).count l))
  have havail_nodup : ∀ l, (avail l).Nodup := fun l => List.nodup_range.filter _
  have havail_len : ∀ l,
      (avail l).length = d.count l - ∑ o ∈ O ∩ tr.toFinset, o.count l := by
    intro l
    let used : Finset ℕ := (Finset.univ.filter fun i : Fin tr.length => tr[i] ∈ O).biUnion
      fun i => Finset.Ico (offsetS i l) (offsetS i l + (tr[i]).count l)
    have hused_sub : used ⊆ Finset.range (d.count l) := by
      intro p hp
      simp only [used, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico] at hp
      obtain ⟨i, _, h1, h2⟩ := hp
      have := hoffS_bound i l
      exact Finset.mem_range.mpr (by omega)
    have hused_card : used.card = ∑ o ∈ O ∩ tr.toFinset, o.count l := by
      rw [Finset.card_biUnion]
      · have hbij :
            ∑ i ∈ Finset.univ.filter (fun i : Fin tr.length => tr[i] ∈ O),
              (Finset.Ico (offsetS i l) (offsetS i l + (tr[i]).count l)).card =
            ∑ o ∈ O ∩ tr.toFinset, o.count l := by
          refine Finset.sum_nbij (fun i : Fin tr.length => tr[i]) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_inter.mpr ⟨hi.2, List.mem_toFinset.mpr (List.getElem_mem i.2)⟩
          · intro i₁ _ i₂ _ heq
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
          · intro o ho
            rw [Finset.mem_coe, Finset.mem_inter] at ho
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ho.2)
            exact ⟨⟨i, hi⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho.1⟩),
              rfl⟩
          · intro i _
            rw [Nat.card_Ico]
            omega
        exact hbij
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        rw [Finset.mem_Ico] at h1 h2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hoffS_mono hlt l; omega
        · have := hoffS_mono hgt l; omega
    have havail_finset : (avail l).toFinset = Finset.range (d.count l) \ used := by
      ext p
      simp only [avail, used, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_Ico, not_exists, not_and]
    rw [← List.toFinset_card_of_nodup (havail_nodup l), havail_finset,
      Finset.card_sdiff_of_subset hused_sub, Finset.card_range, hused_card]
  have hsum_remO : ∀ l,
      (∑ m : Fin remO.length, (remO[m]).count l) ≤ (avail l).length := by
    intro l
    have hbij : ∑ m : Fin remO.length, (remO[m]).count l =
        ∑ o ∈ O \ tr.toFinset, o.count l := by
      refine Finset.sum_nbij (fun m : Fin remO.length => remO[m]) ?_ ?_ ?_ ?_
      · intro m _; exact (hremO_mem _).mp (List.getElem_mem m.2)
      · intro m₁ _ m₂ _ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hremO_nodup).mp heq)
      · intro o ho
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((hremO_mem o).mpr ho)
        exact ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij, havail_len l]
    have hdisj_si : Disjoint (O \ tr.toFinset) (O ∩ tr.toFinset) :=
      Finset.disjoint_sdiff_inter O tr.toFinset
    have hpart : (∑ o ∈ O \ tr.toFinset, o.count l) + (∑ o ∈ O ∩ tr.toFinset, o.count l) =
        ∑ o ∈ O, o.count l := by
      rw [← Finset.sum_union hdisj_si, Finset.sdiff_union_inter]
    have hO := (mutuallyDisjointIn_iff O d).mp hOdisj l
    omega
  let offsetO : Fin remO.length → X → ℕ := fun m l =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin remO.length => t.1 < m.1), (remO[t]).count l
  have hoffO_bound : ∀ m : Fin remO.length, ∀ l : X,
      offsetO m l + (remO[m]).count l ≤ (avail l).length := by
    intro m l
    have hsub : insert m (Finset.univ.filter (fun t : Fin remO.length => t.1 < m.1)) ⊆
        Finset.univ := Finset.subset_univ _
    have hnot : m ∉ Finset.univ.filter (fun t : Fin remO.length => t.1 < m.1) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin remO.length => (remO[t]).count l) hsub
    rw [Finset.sum_insert hnot] at hle
    have htot := hsum_remO l
    dsimp only [offsetO]
    omega
  have hoffO_mono : ∀ {m₁ m₂ : Fin remO.length}, m₁.1 < m₂.1 → ∀ l : X,
      offsetO m₁ l + (remO[m₁]).count l ≤ offsetO m₂ l := by
    intro m₁ m₂ hlt l
    have hsub : insert m₁ (Finset.univ.filter (fun t : Fin remO.length => t.1 < m₁.1)) ⊆
        Finset.univ.filter (fun t : Fin remO.length => t.1 < m₂.1) := by
      intro t ht
      rw [Finset.mem_filter]
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨Finset.mem_univ _, hlt⟩
      · rw [Finset.mem_filter] at ht
        exact ⟨Finset.mem_univ _, lt_trans ht.2 hlt⟩
    have hnot : m₁ ∉ Finset.univ.filter (fun t : Fin remO.length => t.1 < m₁.1) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin remO.length => (remO[t]).count l) hsub
    rw [Finset.sum_insert hnot] at hle
    dsimp only [offsetO]
    omega
  let gOrem : Fin remO.length → Finset (X × ℕ) := fun m =>
    (remO[m]).elems.toFinset.biUnion fun l =>
      (((avail l).drop (offsetO m l)).take ((remO[m]).count l)).toFinset.image fun p => (l, p)
  have hgOrem_slice_len : ∀ m l,
      (((avail l).drop (offsetO m l)).take ((remO[m]).count l)).length = (remO[m]).count l := by
    intro m l
    rw [List.length_take, List.length_drop]
    have := hoffO_bound m l
    omega
  have hgOrem_slice_nodup : ∀ m l,
      (((avail l).drop (offsetO m l)).take ((remO[m]).count l)).Nodup := fun m l =>
    (havail_nodup l).drop.take
  have hgOrem_mem : ∀ m l p, (l, p) ∈ gOrem m ↔
      ∃ idx, offsetO m l ≤ idx ∧ idx < offsetO m l + (remO[m]).count l ∧
        ∃ hidx : idx < (avail l).length, (avail l)[idx]'hidx = p := by
    intro m l p
    simp only [gOrem, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨l', _, p', hp', hll', rfl⟩
      subst hll'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
      have hj_lt : j < (remO[m]).count l' := by rwa [hgOrem_slice_len m l'] at hj
      have hbd := hoffO_bound m l'
      refine ⟨offsetO m l' + j, by omega, by omega, by omega, ?_⟩
      simp [List.getElem_take, List.getElem_drop]
    · rintro ⟨idx, h1, h2, hidx, rfl⟩
      have hpos : 0 < (remO[m]).count l := by omega
      refine ⟨l, (BoolSeq.count_pos_iff_mem _ _).mp hpos, (avail l)[idx]'hidx, ?_, rfl, rfl⟩
      have hj : idx - offsetO m l <
          (((avail l).drop (offsetO m l)).take ((remO[m]).count l)).length := by
        rw [hgOrem_slice_len m l]; omega
      have hget :
          (((avail l).drop (offsetO m l)).take ((remO[m]).count l))[idx - offsetO m l]'hj =
            (avail l)[idx]'hidx := by
        rw [List.getElem_take, List.getElem_drop]
        congr 1
        omega
      exact hget ▸ List.getElem_mem hj
  let gO : BoolSeq X → Finset (X × ℕ) := fun o =>
    if h1 : ∃ i : Fin tr.length, tr[i] = o then
      gS h1.choose
    else if h2 : ∃ m : Fin remO.length, remO[m] = o then
      gOrem h2.choose
    else
      ∅
  have hgO_eq_gS : ∀ i : Fin tr.length, gO (tr[i]) = gS i := by
    intro i
    have hex : ∃ j : Fin tr.length, tr[j] = tr[i] := ⟨i, rfl⟩
    simp only [gO, hex, ↓reduceDIte]
    have hEq : hex.choose = i := Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hex.choose_spec)
    rw [hEq]
  have hgO_eq_gOrem : ∀ m : Fin remO.length, gO (remO[m]) = gOrem m := by
    intro m
    have hnot : ¬ ∃ i : Fin tr.length, tr[i] = remO[m] := by
      rintro ⟨i, hi⟩
      have hmem := (hremO_mem (remO[m])).mp (List.getElem_mem m.2)
      rw [Finset.mem_sdiff] at hmem
      exact hmem.2 (List.mem_toFinset.mpr (hi ▸ List.getElem_mem i.2))
    have hex : ∃ m' : Fin remO.length, remO[m'] = remO[m] := ⟨m, rfl⟩
    simp only [gO, hnot, ↓reduceDIte, hex]
    have hEq : hex.choose = m :=
      Fin.ext ((List.Nodup.getElem_inj_iff hremO_nodup).mp hex.choose_spec)
    rw [hEq]
  have hO_cases : ∀ o ∈ O, (∃ i : Fin tr.length, tr[i] = o) ∨
      (∃ m : Fin remO.length, remO[m] = o) := by
    intro o ho
    by_cases hmem : o ∈ tr.toFinset
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hmem)
      exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · have hmem' : o ∈ remO := (hremO_mem o).mpr (Finset.mem_sdiff.mpr ⟨ho, hmem⟩)
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem'
      exact Or.inr ⟨⟨m, hm⟩, rfl⟩
  have hgOrem_sub : ∀ m, gOrem m ⊆ coverPositions d := by
    intro m ⟨l, p⟩ hp
    rw [hgOrem_mem] at hp
    obtain ⟨idx, _, _, hidx, rfl⟩ := hp
    have hmem_avail : (avail l)[idx]'hidx ∈ avail l := List.getElem_mem hidx
    rw [List.mem_filter, List.mem_range] at hmem_avail
    have hpos : 0 < d.count l := by omega
    simp only [coverPositions, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq, List.mem_toFinset]
    exact ⟨l, (BoolSeq.count_pos_iff_mem _ _).mp hpos, (avail l)[idx]'hidx, hmem_avail.1, rfl, rfl⟩
  have hgOrem_disj_gS : ∀ m (i : Fin tr.length), tr[i] ∈ O →
      Disjoint (gOrem m) (gS i) := by
    intro m i hiO
    rw [Finset.disjoint_left]
    intro ⟨l, p⟩ h1 h2
    rw [hgOrem_mem] at h1
    rw [hgS_mem] at h2
    obtain ⟨idx, _, _, hidx, rfl⟩ := h1
    have hmem_avail : (avail l)[idx]'hidx ∈ avail l := List.getElem_mem hidx
    rw [List.mem_filter, decide_eq_true_eq] at hmem_avail
    exact hmem_avail.2 i hiO h2
  have hgOrem_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (gOrem m₁) (gOrem m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro ⟨l, p⟩ h1 h2
    rw [hgOrem_mem] at h1 h2
    obtain ⟨idx₁, ha₁, hb₁, hidx₁, rfl⟩ := h1
    obtain ⟨idx₂, ha₂, hb₂, hidx₂, heq⟩ := h2
    have hidx_eq : idx₁ = idx₂ := (List.Nodup.getElem_inj_iff (havail_nodup l)).mp heq.symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hoffO_mono hlt l; omega
    · have := hoffO_mono hgt l; omega
  have hgOrem_count : ∀ m l, ((gOrem m).filter fun p => p.1 = l).card = (remO[m]).count l := by
    intro m l
    have heq : (gOrem m).filter (fun p => p.1 = l) =
        (((avail l).drop (offsetO m l)).take ((remO[m]).count l)).toFinset.image
          fun p => (l, p) := by
      ext ⟨l', p⟩
      simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨hmem, rfl⟩
        rw [hgOrem_mem] at hmem
        obtain ⟨idx, h1, h2, hidx, rfl⟩ := hmem
        refine ⟨(avail l')[idx]'hidx, ?_, rfl, rfl⟩
        have hj : idx - offsetO m l' <
            (((avail l').drop (offsetO m l')).take ((remO[m]).count l')).length := by
          rw [hgOrem_slice_len m l']; omega
        have hget :
            (((avail l').drop (offsetO m l')).take ((remO[m]).count l'))[idx - offsetO m l']'hj =
              (avail l')[idx]'hidx := by
          rw [List.getElem_take, List.getElem_drop]
          congr 1; omega
        exact hget ▸ List.getElem_mem hj
      · rintro ⟨p', hp', rfl, rfl⟩
        refine ⟨?_, rfl⟩
        rw [hgOrem_mem]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
        have hj_lt : j < (remO[m]).count l := by rwa [hgOrem_slice_len m l] at hj
        have hbd := hoffO_bound m l
        refine ⟨offsetO m l + j, by omega, by omega, by omega, ?_⟩
        simp [List.getElem_take, List.getElem_drop]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      List.toFinset_card_of_nodup (hgOrem_slice_nodup m l), hgOrem_slice_len m l]
  have hgOrem_card : ∀ m, (gOrem m).card = (remO[m]).length := by
    intro m
    rw [Finset.card_biUnion]
    · rw [(remO[m]).length_eq_sum_count]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        List.toFinset_card_of_nodup (hgOrem_slice_nodup m l), hgOrem_slice_len m l]
    · intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨l, p⟩ h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨_, _, h1'⟩ := h1
      obtain ⟨_, _, h2'⟩ := h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  refine ⟨⟨gS, gO, hgS_sub, hgS_disj, hgS_count, hgS_card, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro o ho
    rcases hO_cases o ho with ⟨i, rfl⟩ | ⟨m, rfl⟩
    · rw [hgO_eq_gS i]; exact hgS_sub i
    · rw [hgO_eq_gOrem m]; exact hgOrem_sub m
  · intro o₁ ho₁ o₂ ho₂ hne
    rcases hO_cases o₁ ho₁ with ⟨i₁, rfl⟩ | ⟨m₁, rfl⟩ <;>
      rcases hO_cases o₂ ho₂ with ⟨i₂, rfl⟩ | ⟨m₂, rfl⟩
    · rw [hgO_eq_gS i₁, hgO_eq_gS i₂]
      exact hgS_disj i₁ i₂ (fun h => hne (by rw [h]))
    · rw [hgO_eq_gS i₁, hgO_eq_gOrem m₂]
      exact (hgOrem_disj_gS m₂ i₁ ho₁).symm
    · rw [hgO_eq_gOrem m₁, hgO_eq_gS i₂]
      exact hgOrem_disj_gS m₁ i₂ ho₂
    · rw [hgO_eq_gOrem m₁, hgO_eq_gOrem m₂]
      exact hgOrem_disj m₁ m₂ (fun h => hne (by rw [h]))
  · intro o ho l
    rcases hO_cases o ho with ⟨i, rfl⟩ | ⟨m, rfl⟩
    · rw [hgO_eq_gS i]; exact hgS_count i l
    · rw [hgO_eq_gOrem m]; exact hgOrem_count m l
  · intro o ho
    rcases hO_cases o ho with ⟨i, rfl⟩ | ⟨m, rfl⟩
    · rw [hgO_eq_gS i]; exact hgS_card i
    · rw [hgO_eq_gOrem m]; exact hgOrem_card m
  · intro i _
    exact hgO_eq_gS i

/-- Key counting lemma: if `gO o` is disjoint from `gS j` for all `j < r`, then `o` is a
subsequence of `remTarget d tr r`. -/
private theorem isSubseq_remTarget_of_disjoint_prefix {tr : List (BoolSeq X)}
    {O : Finset (BoolSeq X)} {d : BoolSeq X} (A : CoverAssignment tr O d)
    {o : BoolSeq X} (ho : o ∈ O) {r : ℕ}
    (hdisj : ∀ j : Fin tr.length, j.1 < r → Disjoint (A.gO o) (A.gS j)) :
    o.IsSubseq (remTarget d tr r) := by
  rw [BoolSeq.isSubseq_iff_count_le]
  intro l
  rw [remTarget_count]
  let prefixL : Finset (X × ℕ) :=
    (Finset.univ.filter fun j : Fin tr.length => j.1 < r).biUnion fun j =>
      (A.gS j).filter fun p => p.1 = l
  let oL : Finset (X × ℕ) := (A.gO o).filter fun p => p.1 = l
  let dL : Finset (X × ℕ) := (coverPositions d).filter fun p => p.1 = l
  have hoL_sub : oL ⊆ dL := Finset.filter_subset_filter _ (A.gO_sub o ho)
  have hpreL_sub : prefixL ⊆ dL := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨j, _, hpj⟩ := hp
    exact Finset.filter_subset_filter _ (A.gS_sub j) hpj
  have hdisj_o_pre : Disjoint oL prefixL := by
    rw [Finset.disjoint_left]
    intro p hpo hpp
    rw [Finset.mem_biUnion] at hpp
    obtain ⟨j, hj, hpj⟩ := hpp
    rw [Finset.mem_filter] at hj hpo hpj
    exact Finset.disjoint_left.mp (hdisj j hj.2) hpo.1 hpj.1
  have hpreL_card : prefixL.card =
      ∑ j ∈ Finset.univ.filter (fun j : Fin tr.length => j.1 < r), (tr[j]).count l := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ => A.gS_count j l
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      exact (A.gS_disj j₁ j₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdL_card : dL.card = d.count l := by
    have heq : dL = (Finset.range (d.count l)).image fun p => (l, p) := by
      ext ⟨l', p⟩
      simp only [dL, coverPositions, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_range, Prod.mk.injEq, List.mem_toFinset]
      constructor
      · rintro ⟨⟨l'', _, p', hp', rfl, rfl⟩, rfl⟩
        exact ⟨p', hp', rfl, rfl⟩
      · rintro ⟨p', hp', rfl, rfl⟩
        have hpos : 0 < d.count l := by omega
        exact ⟨⟨l, (BoolSeq.count_pos_iff_mem _ _).mp hpos, p', hp', rfl, rfl⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  have hunion : (oL ∪ prefixL).card ≤ dL.card :=
    Finset.card_le_card (Finset.union_subset hoL_sub hpreL_sub)
  rw [Finset.card_union_of_disjoint hdisj_o_pre, A.gO_count o ho l, hpreL_card, hdL_card] at hunion
  omega

/-- **Claim 1 (`main.tex:677-682`)**: the blocks `{O_1, …, O_{|S'|}}` form a partition (pairwise
disjoint with union `O_+`) of the nonempty sequences `O_+ = {o ∈ O | |o| > 0}` in `O`. -/
theorem greedy_partition_nonempty {S : Finset (BoolSeq X)} {d : BoolSeq X}
    {tr : List (BoolSeq X)} (htr : IsGreedyTrace S d tr)
    {O : Finset (BoolSeq X)} (hOsub : O ⊆ S) (A : CoverAssignment tr O d) :
    (∀ i₁ i₂ : Fin tr.length, i₁ ≠ i₂ →
        Disjoint (partitionBlock A i₁) (partitionBlock A i₂)) ∧
      (Finset.univ.biUnion (partitionBlock A) = O.filter fun o => 0 < o.length) := by
  have hdisj : ∀ i₁ i₂ : Fin tr.length, i₁ ≠ i₂ →
      Disjoint (partitionBlock A i₁) (partitionBlock A i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro o h1 h2
    simp only [partitionBlock, Finset.mem_filter] at h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr h1.2.1 (h2.2.2 i₁ hlt)
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr h2.2.1 (h1.2.2 i₂ hgt)
  refine ⟨hdisj, ?_⟩
  ext o
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, partitionBlock, Finset.mem_filter]
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · rintro ⟨hoO, hoPos⟩
    have hex : ∃ i : Fin tr.length, (A.gO o ∩ A.gS i).Nonempty := by
      by_contra hnone
      push Not at hnone
      have hall_disj : ∀ j : Fin tr.length, Disjoint (A.gO o) (A.gS j) := fun j =>
        Finset.disjoint_iff_inter_eq_empty.mpr (hnone j)
      have hnot_tr : o ∉ tr := by
        intro hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hself := hall_disj ⟨i, hi⟩
        have hsh : A.gO tr[i] = A.gS ⟨i, hi⟩ := A.shared_eq ⟨i, hi⟩ hoO
        rw [hsh, disjoint_self, Finset.bot_eq_empty] at hself
        have hcard : (A.gS ⟨i, hi⟩).card = (tr[i]).length := A.gS_card ⟨i, hi⟩
        rw [hself, Finset.card_empty] at hcard
        omega
      have hsub := isSubseq_remTarget_of_disjoint_prefix A hoO (r := tr.length)
        (fun j _ => hall_disj j)
      have h0 := (isGreedyTrace_step_spec htr).2 o (hOsub hoO) hnot_tr hsub
      omega
    classical
    let hits : Finset (Fin tr.length) :=
      Finset.univ.filter fun i => (A.gO o ∩ A.gS i).Nonempty
    have hhits_ne : hits.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := hits.min' hhits_ne
    have hi₀_mem : i₀ ∈ hits := Finset.min'_mem hits hhits_ne
    refine ⟨i₀, ⟨hoO, hoPos⟩, (Finset.mem_filter.mp hi₀_mem).2, fun j hj => ?_⟩
    by_contra hnotd
    have hj_ne : (A.gO o ∩ A.gS j).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnotd
    have hj_mem : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
    have hle : i₀ ≤ j := Finset.min'_le hits j hj_mem
    exact not_lt_of_ge hle hj

/-- **Claim 2 (`main.tex:684-689`)**: for every `1 ≤ i ≤ |S'|` and every `o ∈ O_i`,
`|o| ≤ |s̄_i|`. -/
theorem greedy_partition_length_le {S : Finset (BoolSeq X)} {d : BoolSeq X}
    {tr : List (BoolSeq X)} (htr : IsGreedyTrace S d tr)
    {O : Finset (BoolSeq X)} (hOsub : O ⊆ S) (A : CoverAssignment tr O d)
    (i : Fin tr.length) {o : BoolSeq X} (ho : o ∈ partitionBlock A i) :
    o.length ≤ (tr[i]).length := by
  simp only [partitionBlock, Finset.mem_filter] at ho
  obtain ⟨⟨hoO, hoPos⟩, _, hpre_disj⟩ := ho
  have hnot_take : o ∉ tr.take i.1 := by
    intro hmem
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    have hj_lt : j < i.1 := by
      have := List.length_take_le i.1 tr
      omega
    have hj_len : j < tr.length := lt_trans hj_lt i.2
    have hget' : tr[j]'hj_len = o := by simpa [List.getElem_take] using hget
    have hd := hpre_disj ⟨j, hj_len⟩ hj_lt
    have hsh : A.gO o = A.gS ⟨j, hj_len⟩ := by
      rw [← hget']
      exact A.shared_eq ⟨j, hj_len⟩ (hget'.symm ▸ hoO)
    rw [hsh, disjoint_self, Finset.bot_eq_empty] at hd
    have hcard : (A.gS ⟨j, hj_len⟩).card = o.length := by
      rw [A.gS_card ⟨j, hj_len⟩]
      simpa [Fin.getElem_fin] using congrArg BoolSeq.length hget'
    rw [hd, Finset.card_empty] at hcard
    omega
  have hsub := isSubseq_remTarget_of_disjoint_prefix A hoO (r := i.1) hpre_disj
  exact (isGreedyTrace_step_spec htr).1 i o (hOsub hoO) hnot_take hsub

/-- **Claim 3 upper bound (`main.tex:691-695`)**: for every `1 ≤ i ≤ |S'|`, `|O_i| ≤ |s̄_i|`. -/
theorem greedy_partition_card_le {tr : List (BoolSeq X)}
    {O : Finset (BoolSeq X)} {d : BoolSeq X} (A : CoverAssignment tr O d)
    (i : Fin tr.length) :
    (partitionBlock A i).card ≤ (tr[i]).length := by
  classical
  by_cases hne : (partitionBlock A i).Nonempty
  · obtain ⟨o₀, ho₀⟩ := hne
    have hne₀ : (A.gO o₀ ∩ A.gS i).Nonempty := (Finset.mem_filter.mp ho₀).2.1
    let fallback : X × ℕ := hne₀.choose
    have hcard_le : (partitionBlock A i).card ≤ (A.gS i).card := by
      refine Finset.card_le_card_of_injOn (fun o =>
          if h : (A.gO o ∩ A.gS i).Nonempty then h.choose else fallback) ?_ ?_
      · intro o ho
        simp only [Finset.mem_coe, partitionBlock, Finset.mem_filter] at ho
        have hne' := ho.2.1
        simp only [hne', ↓reduceDIte]
        exact (Finset.mem_inter.mp hne'.choose_spec).2
      · intro o₁ ho₁ o₂ ho₂ heq
        simp only [Finset.mem_coe, partitionBlock, Finset.mem_filter] at ho₁ ho₂
        have hne₁ := ho₁.2.1
        have hne₂ := ho₂.2.1
        simp only [hne₁, hne₂, ↓reduceDIte] at heq
        have hp₁ : hne₁.choose ∈ A.gO o₁ := (Finset.mem_inter.mp hne₁.choose_spec).1
        have hp₂ : hne₁.choose ∈ A.gO o₂ := heq ▸ (Finset.mem_inter.mp hne₂.choose_spec).1
        by_contra hneq
        exact Finset.disjoint_left.mp (A.gO_disj o₁ ho₁.1.1 o₂ ho₂.1.1 hneq) hp₁ hp₂
    rw [A.gS_card i] at hcard_le
    exact hcard_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Algebraic helper: `∑ i, (f i)^2 ≤ (∑ i, f i)^2` for `f : ι → ℕ`. -/
private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    omega

/-- **Theorem 3, Part 2 (, `main.tex:611-616`, `710-715`)** in `ℕ`: for any
`S, S', O, d` where `S'` is an output of Algorithm 2 on `(S, d)` and `O ⊆ S` is mutually disjoint
in `d` (in particular, any optimal solution `O`), `len(O) ≤ len(S')^2`. -/
theorem booleanSequenceCover_greedy_approx_sq {S S' O : Finset (BoolSeq X)} {d : BoolSeq X}
    (hgreedy : IsGreedyOutput S d S') (hOsub : O ⊆ S) (hOdisj : MutuallyDisjointIn O d) :
    seqSetLen O ≤ (seqSetLen S') ^ 2 := by
  obtain ⟨tr, htr, rfl⟩ := hgreedy
  obtain ⟨A⟩ := exists_coverAssignment htr hOdisj
  obtain ⟨hpart_disj, hpart_union⟩ := greedy_partition_nonempty htr hOsub A
  have hO_eq_pos : seqSetLen O = seqSetLen (O.filter fun o => 0 < o.length) := by
    rw [seqSetLen_eq, seqSetLen_eq]
    refine (Finset.sum_filter_of_ne fun o _ hne => Nat.pos_of_ne_zero hne).symm
  have hS'_len : seqSetLen tr.toFinset = ∑ i : Fin tr.length, (tr[i]).length := by
    rw [seqSetLen_eq]
    symm
    refine Finset.sum_nbij (fun i : Fin tr.length => tr[i]) ?_ ?_ ?_ ?_
    · intro i _; exact List.mem_toFinset.mpr (List.getElem_mem i.2)
    · intro i₁ _ i₂ _ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff htr.nodup).mp heq)
    · intro s hs
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hs)
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  calc
    seqSetLen O = ∑ o ∈ O.filter (fun o => 0 < o.length), o.length := by
      rw [hO_eq_pos, seqSetLen_eq]
    _ = ∑ i : Fin tr.length, ∑ o ∈ partitionBlock A i, o.length := by
      rw [← hpart_union, Finset.sum_biUnion]
      intro i₁ _ i₂ _ hne
      exact hpart_disj i₁ i₂ hne
    _ ≤ ∑ i : Fin tr.length, ∑ _o ∈ partitionBlock A i, (tr[i]).length := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun o ho => ?_
      exact greedy_partition_length_le htr hOsub A i ho
    _ = ∑ i : Fin tr.length, (partitionBlock A i).card * (tr[i]).length := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i : Fin tr.length, (tr[i]).length ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_right _ (greedy_partition_card_le A i)
    _ ≤ (∑ i : Fin tr.length, (tr[i]).length) ^ 2 :=
      sum_sq_le_sq_sum Finset.univ (fun i : Fin tr.length => (tr[i]).length)
    _ = (seqSetLen tr.toFinset) ^ 2 := by rw [hS'_len]

/-- **Theorem 3, Part 2 (, `main.tex:611-616`)** in `ℝ`: for any `S, S', O, d`
where `S'` is an output of Algorithm 2 on `(S, d)` and `O` is an optimal solution,
`len(S') ≥ √(len(O))`. -/
theorem booleanSequenceCover_greedy_approx {S S' O : Finset (BoolSeq X)} {d : BoolSeq X}
    (hgreedy : IsGreedyOutput S d S') (hOopt : IsOptimalCover S d O) :
    Real.sqrt (seqSetLen O : ℝ) ≤ (seqSetLen S' : ℝ) := by
  obtain ⟨hOsub, hOdisj, _⟩ := (isOptimalCover_iff S d O).mp hOopt
  have hsq : seqSetLen O ≤ (seqSetLen S') ^ 2 :=
    booleanSequenceCover_greedy_approx_sq hgreedy hOsub hOdisj
  have hsqR : (seqSetLen O : ℝ) ≤ (seqSetLen S' : ℝ) ^ 2 := by exact_mod_cast hsq
  exact (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _, hsqR⟩

/-- **Theorem 3 (, `main.tex:608-616`)**: complete combined statement —
(1) tightness is achieved with `len(S') = √(len(O))` (with `len(S') ≥ 2`), and
(2) for every `S, S', O, d` with `S'` an output of Algorithm 2 and `O` optimal,
`len(S') ≥ √(len(O))`. -/
theorem theorem_main :
    (∃ (S S' O : Finset (BoolSeq ℕ)) (d : BoolSeq ℕ),
        S' ⊆ S ∧ O ⊆ S ∧ IsGreedyOutput S d S' ∧ IsOptimalCover S d O ∧
          2 ≤ seqSetLen S' ∧ (seqSetLen S' : ℝ) = Real.sqrt (seqSetLen O : ℝ)) ∧
    (∀ (S S' O : Finset (BoolSeq X)) (d : BoolSeq X),
        IsGreedyOutput S d S' → IsOptimalCover S d O →
          Real.sqrt (seqSetLen O : ℝ) ≤ (seqSetLen S' : ℝ)) :=
  ⟨theorem_main_exists, fun _ _ _ _ hg ho => booleanSequenceCover_greedy_approx hg ho⟩

end ApproximationBound

/-! ### Formalization Note: Counterexample to Claim 3's lower bound `1 ≤ |O_i|` (`main.tex:692`) -/

/-- Counterexample showing that the lower bound `1 ≤ |O_i|` stated in Claim 3 (`main.tex:692`)
does not hold in general: on `d = ⟨0, 1, 2, 3⟩`, `S = {⟨0, 1⟩, ⟨2⟩, ⟨1, 2⟩, ⟨0, 3⟩}`, the greedy
trace `[⟨0, 1⟩, ⟨2⟩]` is a valid run of Algorithm 2, `O = {⟨1, 2⟩, ⟨0, 3⟩}` is optimal (covering
all 4 literals of `d`), yet for **every** `CoverAssignment` realizing `g_{S'}` and `g_O`, the
second partition block `O_2` is empty (`(partitionBlock A ⟨1, _⟩).card = 0`). Only the upper bound
`|O_i| ≤ |s̄_i|` is needed for Theorem 3, which holds unconditionally. -/
theorem claim3_lower_bound_counterexample :
    let d : BoolSeq ℕ := BoolSeq.ofList [0, 1, 2, 3]
    let s₁ : BoolSeq ℕ := BoolSeq.ofList [0, 1]
    let s₂ : BoolSeq ℕ := BoolSeq.ofList [2]
    let o₁ : BoolSeq ℕ := BoolSeq.ofList [1, 2]
    let o₂ : BoolSeq ℕ := BoolSeq.ofList [0, 3]
    let S : Finset (BoolSeq ℕ) := {s₁, s₂, o₁, o₂}
    let O : Finset (BoolSeq ℕ) := {o₁, o₂}
    IsGreedyTrace S d [s₁, s₂] ∧
      IsOptimalCover S d O ∧
      ∀ (A : CoverAssignment [s₁, s₂] O d),
        (partitionBlock A ⟨1, by decide⟩).card = 0 := by
  intro d s₁ s₂ o₁ o₂ S O
  have hs₁_sub : s₁.IsSubseq d := by
    rw [BoolSeq.isSubseq_iff_count_le]
    intro l
    rw [BoolSeq.count_ofList, BoolSeq.count_ofList]
    by_cases hl : l < 4
    · rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
    · have h0 : ([0, 1] : List ℕ).count l = 0 := by
        rw [List.count_eq_zero]; simp; omega
      rw [h0]; exact Nat.zero_le _
  have hs₂_sub : s₂.IsSubseq (d.sub s₁) := by
    rw [BoolSeq.isSubseq_iff_count_le]
    intro l
    rw [BoolSeq.count_sub, BoolSeq.count_ofList, BoolSeq.count_ofList, BoolSeq.count_ofList]
    by_cases hl : l < 4
    · rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
    · have h0 : ([2] : List ℕ).count l = 0 := by
        rw [List.count_eq_zero]; simp; omega
      rw [h0]; exact Nat.zero_le _
  have hs₂_ne_s₁ : s₂ ≠ s₁ := by
    intro h
    have hc := congrArg (fun b => b.count 0) h
    rw [BoolSeq.count_ofList, BoolSeq.count_ofList] at hc
    simp at hc
  have ho₁_ne_o₂ : o₁ ≠ o₂ := by
    intro h
    have hc := congrArg (fun b => b.count 1) h
    rw [BoolSeq.count_ofList, BoolSeq.count_ofList] at hc
    simp at hc
  have ho₁_notSub1 : ¬ o₁.IsSubseq (d.sub s₁) := by
    intro h
    have hc := (BoolSeq.isSubseq_iff_count_le _ _).mp h 1
    rw [BoolSeq.count_sub, BoolSeq.count_ofList, BoolSeq.count_ofList, BoolSeq.count_ofList] at hc
    simp at hc
  have ho₂_notSub1 : ¬ o₂.IsSubseq (d.sub s₁) := by
    intro h
    have hc := (BoolSeq.isSubseq_iff_count_le _ _).mp h 0
    rw [BoolSeq.count_sub, BoolSeq.count_ofList, BoolSeq.count_ofList, BoolSeq.count_ofList] at hc
    simp at hc
  have htrace : IsGreedyTrace S d [s₁, s₂] := by
    refine IsGreedyTrace.step s₁ [s₂] (by simp [S]) hs₁_sub (by simp [s₁]) ?_ ?_
    · intro t ht _
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [s₁, s₂, o₁, o₂]
    · refine IsGreedyTrace.step s₂ [] (Finset.mem_erase.mpr ⟨hs₂_ne_s₁, by simp [S]⟩) hs₂_sub
        (by simp [s₂]) ?_ ?_
      · intro t ht hsub
        have htS : t ∈ S := Finset.mem_of_mem_erase ht
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
        rcases htS with rfl | rfl | rfl | rfl
        · exact absurd rfl (Finset.ne_of_mem_erase ht)
        · exact le_rfl
        · exact absurd hsub ho₁_notSub1
        · exact absurd hsub ho₂_notSub1
      · refine IsGreedyTrace.stop fun t ht hsub => ?_
        have htS : t ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
        rcases htS with rfl | rfl | rfl | rfl
        · exact absurd rfl (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))
        · exact absurd rfl (Finset.ne_of_mem_erase ht)
        · exact absurd (hsub.trans ((d.sub s₁).sub_isSubseq s₂)) ho₁_notSub1
        · exact absurd (hsub.trans ((d.sub s₁).sub_isSubseq s₂)) ho₂_notSub1
  have hO_opt : IsOptimalCover S d O := by
    rw [isOptimalCover_iff]
    refine ⟨by intro x hx; simp only [O, S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
      ?_, ?_⟩
    · rw [mutuallyDisjointIn_iff]
      intro l
      rw [Finset.sum_pair ho₁_ne_o₂]
      rw [BoolSeq.count_ofList, BoolSeq.count_ofList, BoolSeq.count_ofList]
      by_cases hl : l < 4
      · rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
      · have h1 : ([1, 2] : List ℕ).count l = 0 := by rw [List.count_eq_zero]; simp; omega
        have h2 : ([0, 3] : List ℕ).count l = 0 := by rw [List.count_eq_zero]; simp; omega
        rw [h1, h2]
        exact Nat.zero_le _
    · intro S' _ hdisj'
      have hle := seqSetLen_le_of_mutuallyDisjointIn hdisj'
      have hOlen : seqSetLen O = 4 := by
        rw [seqSetLen_eq, Finset.sum_pair ho₁_ne_o₂]
        simp [o₁, o₂]
      have hdlen : d.length = 4 := by simp [d]
      omega
  refine ⟨htrace, hO_opt, fun A => ?_⟩
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro o ho
  simp only [partitionBlock, Finset.mem_filter] at ho
  obtain ⟨⟨hoO, _⟩, _, hdisj0⟩ := ho
  have hdisj0' : Disjoint (A.gO o) (A.gS ⟨0, by decide⟩) := hdisj0 ⟨0, by decide⟩ (by decide)
  have huniq_pos : ∀ (l : ℕ) (S_pos : Finset (ℕ × ℕ)), S_pos ⊆ coverPositions d →
      (S_pos.filter fun p => p.1 = l).card = 1 → (l, 0) ∈ S_pos := by
    intro l S_pos hsub hcard1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (S_pos.filter fun p => p.1 = l).card)
    rw [Finset.mem_filter] at hp
    have hpd := hsub hp.1
    simp only [coverPositions, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
      List.mem_toFinset] at hpd
    obtain ⟨l', hl', q, hq, hEq⟩ := hpd
    have hll' : l' = l := (Prod.mk.inj hEq).1.trans hp.2
    subst hll'
    have hcnt1 : d.count l' ≤ 1 := by
      have hmem : l' ∈ ([0, 1, 2, 3] : List ℕ) := (BoolSeq.mem_elems_ofList_iff _ _).mp hl'
      rw [BoolSeq.count_ofList]
      rcases List.mem_cons.mp hmem with rfl | hmem
      · decide
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · decide
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · decide
          · rcases List.mem_singleton.mp hmem with rfl
            decide
    have hq0 : q = 0 := by omega
    have hp0 : p = (l', 0) := by
      rw [← hEq, hq0]
    exact hp0 ▸ hp.1
  have hs₁_0 : (0, 0) ∈ A.gS ⟨0, by decide⟩ :=
    huniq_pos 0 _ (A.gS_sub ⟨0, by decide⟩)
      (by rw [A.gS_count]; change s₁.count 0 = 1; rw [BoolSeq.count_ofList]; decide)
  have hs₁_1 : (1, 0) ∈ A.gS ⟨0, by decide⟩ :=
    huniq_pos 1 _ (A.gS_sub ⟨0, by decide⟩)
      (by rw [A.gS_count]; change s₁.count 1 = 1; rw [BoolSeq.count_ofList]; decide)
  simp only [O, Finset.mem_insert, Finset.mem_singleton] at hoO
  rcases hoO with rfl | rfl
  · have ho₁_1 : (1, 0) ∈ A.gO o₁ :=
      huniq_pos 1 _ (A.gO_sub o₁ (by simp [O]))
        (by rw [A.gO_count o₁ (by simp [O])]; rw [BoolSeq.count_ofList]; decide)
    exact Finset.disjoint_left.mp hdisj0' ho₁_1 hs₁_1
  · have ho₂_0 : (0, 0) ∈ A.gO o₂ :=
      huniq_pos 0 _ (A.gO_sub o₂ (by simp [O]))
        (by rw [A.gO_count o₂ (by simp [O])]; rw [BoolSeq.count_ofList]; decide)
    exact Finset.disjoint_left.mp hdisj0' ho₂_0 hs₁_0

end Papers.arxiv_2205_04129
