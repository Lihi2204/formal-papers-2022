module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Hellerstein, Thomas Lidbetter, R. Teal
   Witter, "A Local Search Algorithm for the Min-Sum Submodular Cover Problem",
   arXiv:2209.03054, https://arxiv.org/abs/2209.03054. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03054.Convergence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Min-Sum Submodular Cover: Applications and Intended-Domain Witnesses

This module formalizes the two special cases highlighted in Section 1 of Lisa Hellerstein, Thomas
Lidbetter, and R. Teal Witter, *A Local Search Algorithm for the Min-Sum Submodular Cover Problem*
(`arXiv:2209.03054`), together with concrete non-degenerate intended-domain joint-hypothesis
witnesses for all main theorems:

* **Pipelined Set Cover** (Section 1, lines 197–215): weighted and unweighted set coverage
  functions (reusing `Cslib.Algorithms.Lean.Submodular.weightedCoverage`) are normalized,
  monotone, submodular, and second-order supermodular.
* **Min-Sum Facility Location** (Section 1, lines 216–237): facility-location utilities
  `u(S) = ∑_b max_{a ∈ S} M_{a, b}` for `M_{a, b} ≥ 0` are normalized, monotone, submodular, and
  second-order supermodular.
* **Intended-domain non-vacuity witnesses**: concrete 3-element Pipelined Set Cover and
  3-facility, 2-customer Min-Sum Facility Location instances whose utilities are strictly
  non-modular, monotone, submodular, and second-order supermodular, with distinct positive modular
  costs, demonstrating joint satisfiability of Theorems 1, 2, 4, Lemma 1, and Fact 3 (including
  both a locally optimal permutation and a non-locally-optimal permutation making strict progress).

## Main definitions

* `Papers.arxiv_2209_03054.pipelinedSetCoverUtility`: unweighted coverage utility
  `u(S) = |⋃_{i ∈ S} D_i|` via `Cslib.Algorithms.Lean.Submodular.weightedCoverage`.
* `Papers.arxiv_2209_03054.maxUtility`: single-customer facility-location utility
  `max ({0} ∪ {v(a) | a ∈ S})`.
* `Papers.arxiv_2209_03054.facilityLocationUtility`: multi-customer facility-location utility
  `∑_b max_{a ∈ S} M_{a, b}`.

## Main results

* `Papers.arxiv_2209_03054.isSecondOrderSupermodular_weightedCoverage`,
  `Papers.arxiv_2209_03054.isSecondOrderSupermodular_pipelinedSetCoverUtility`: weighted and
  unweighted coverage functions are second-order supermodular.
* `Papers.arxiv_2209_03054.isSubmodular_facilityLocationUtility`,
  `Papers.arxiv_2209_03054.isSecondOrderSupermodular_facilityLocationUtility`: facility-location
  utilities are monotone, submodular, and second-order supermodular.
* `Papers.arxiv_2209_03054.pipelinedSetCover_joint_witness`,
  `Papers.arxiv_2209_03054.facilityLocation_joint_witness`: unconditional non-degenerate
  intended-domain joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2209_03054

open Cslib.Algorithms.Lean.Submodular

/-! ### Closure of Second-Order Supermodularity under Finite Sums -/

section SumClosure

variable {ι α : Type*} [DecidableEq α]

/-- Finite sums of second-order supermodular functions are second-order supermodular. -/
theorem isSecondOrderSupermodular_sum (s : Finset ι) {g : ι → Finset α → ℝ}
    (hg : ∀ b ∈ s, IsSecondOrderSupermodular (g b)) :
    IsSecondOrderSupermodular (fun S => ∑ b ∈ s, g b S) := by
  refine isSecondOrderSupermodular_of_secondDiff_antitone fun A B hAB i j => ?_
  have hmg : ∀ (T : Finset α) (x : α),
      marginalGain (fun C => ∑ b ∈ s, g b C) T x = ∑ b ∈ s, marginalGain (g b) T x := by
    intro T x
    simp [marginalGain, Finset.sum_sub_distrib]
  rw [hmg, hmg, hmg, hmg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun b hb => (hg b hb).secondDiff_antitone hAB i j

end SumClosure

/-! ### Application 1: Weighted Coverage and Pipelined Set Cover (Section 1) -/

section PipelinedSetCover

variable {α U : Type*} [DecidableEq U]

/-- Marginal gain formula for `weightedCoverage`:
`u(i | S) = ∑ u ∈ cover i \ S.biUnion cover, w u`. -/
theorem marginalGain_weightedCoverage [DecidableEq α] (cover : α → Finset U) (w : U → ℝ)
    (S : Finset α) (i : α) :
    marginalGain (weightedCoverage cover w) S i =
      ∑ u ∈ cover i \ S.biUnion cover, w u := by
  unfold marginalGain weightedCoverage
  have hbi : (insert i S).biUnion cover = (cover i \ S.biUnion cover) ∪ S.biUnion cover := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨a, rfl | ha, hu⟩
      · by_cases hmem : ∃ b ∈ S, u ∈ cover b
        · exact Or.inr hmem
        · exact Or.inl ⟨hu, hmem⟩
      · exact Or.inr ⟨a, ha, hu⟩
    · rintro (⟨hu, _⟩ | ⟨a, ha, hu⟩)
      · exact ⟨i, Or.inl rfl, hu⟩
      · exact ⟨a, Or.inr ha, hu⟩
  rw [hbi, Finset.sum_union Finset.sdiff_disjoint]
  ring

/-- Second-order marginal difference formula for `weightedCoverage`:
`u(i | S) - u(i | S ∪ {j}) = ∑ u ∈ (cover i ∩ cover j) \ S.biUnion cover, w u`. -/
theorem secondDiff_weightedCoverage [DecidableEq α] (cover : α → Finset U) (w : U → ℝ)
    (S : Finset α) (i j : α) :
    marginalGain (weightedCoverage cover w) S i -
        marginalGain (weightedCoverage cover w) (insert j S) i =
      ∑ u ∈ (cover i ∩ cover j) \ S.biUnion cover, w u := by
  rw [marginalGain_weightedCoverage, marginalGain_weightedCoverage]
  have hpart : cover i \ S.biUnion cover =
      ((cover i ∩ cover j) \ S.biUnion cover) ∪ (cover i \ (insert j S).biUnion cover) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
      Finset.mem_insert]
    constructor
    · rintro ⟨hui, hnotS⟩
      by_cases huj : u ∈ cover j
      · exact Or.inl ⟨⟨hui, huj⟩, hnotS⟩
      · refine Or.inr ⟨hui, ?_⟩
        rintro ⟨a, rfl | ha, hua⟩
        · exact huj hua
        · exact hnotS ⟨a, ha, hua⟩
    · rintro (⟨⟨hui, _⟩, hnotS⟩ | ⟨hui, hnotjS⟩)
      · exact ⟨hui, hnotS⟩
      · exact ⟨hui, fun ⟨a, ha, hua⟩ => hnotjS ⟨a, Or.inr ha, hua⟩⟩
  have hdisj : Disjoint ((cover i ∩ cover j) \ S.biUnion cover)
      (cover i \ (insert j S).biUnion cover) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_insert] at h1 h2
    exact h2.2 ⟨j, Or.inl rfl, h1.1.2⟩
  rw [hpart, Finset.sum_union hdisj]
  ring

/-- Nonnegative weighted set-coverage functions are second-order supermodular (Section 1). -/
theorem isSecondOrderSupermodular_weightedCoverage [DecidableEq α] (cover : α → Finset U)
    {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) :
    IsSecondOrderSupermodular (weightedCoverage cover w) := by
  refine isSecondOrderSupermodular_of_secondDiff_antitone fun A B hAB i j => ?_
  rw [secondDiff_weightedCoverage, secondDiff_weightedCoverage]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => hw u
  intro u hu
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_biUnion] at hu ⊢
  exact ⟨hu.1, fun ⟨a, ha, hua⟩ => hu.2 ⟨a, hAB ha, hua⟩⟩

/-- Unweighted Pipelined Set Cover utility `u(S) = |⋃_{i ∈ S} D_i|` (Section 1, lines 204–207),
defined via `Cslib.Algorithms.Lean.Submodular.weightedCoverage` with unit weights. -/
def pipelinedSetCoverUtility (cover : α → Finset U) (S : Finset α) : ℝ :=
  weightedCoverage cover (fun _ => (1 : ℝ)) S

/-- `pipelinedSetCoverUtility cover S` equals the real cardinality of `S.biUnion cover`. -/
theorem pipelinedSetCoverUtility_eq_card (cover : α → Finset U) (S : Finset α) :
    pipelinedSetCoverUtility cover S = ((S.biUnion cover).card : ℝ) := by
  unfold pipelinedSetCoverUtility weightedCoverage
  simp

@[simp]
theorem pipelinedSetCoverUtility_empty (cover : α → Finset U) :
    pipelinedSetCoverUtility cover ∅ = 0 := by
  rw [pipelinedSetCoverUtility_eq_card]
  simp

/-- Pipelined Set Cover utility is monotone. -/
theorem monotone_pipelinedSetCoverUtility (cover : α → Finset U) :
    Monotone (pipelinedSetCoverUtility cover) :=
  monotone_weightedCoverage cover (fun _ => zero_le_one)

/-- Pipelined Set Cover utility is submodular. -/
theorem isSubmodular_pipelinedSetCoverUtility [DecidableEq α] (cover : α → Finset U) :
    IsSubmodular (pipelinedSetCoverUtility cover) :=
  isSubmodular_weightedCoverage cover (fun _ => zero_le_one)

/-- Pipelined Set Cover utility is second-order supermodular. -/
theorem isSecondOrderSupermodular_pipelinedSetCoverUtility [DecidableEq α] (cover : α → Finset U) :
    IsSecondOrderSupermodular (pipelinedSetCoverUtility cover) :=
  isSecondOrderSupermodular_weightedCoverage cover (fun _ => zero_le_one)

end PipelinedSetCover

/-! ### Application 2: Min-Sum Facility Location (Section 1) -/

section FacilityLocation

variable {α β : Type*}

/-- Single-customer facility-location utility `max ({0} ∪ {v a | a ∈ S})`: equals `0` on `∅`
and `S.sup' h v` on nonempty `S`. -/
def maxUtility (v : α → ℝ) (S : Finset α) : ℝ :=
  if h : S.Nonempty then S.sup' h v else 0

@[simp]
theorem maxUtility_empty (v : α → ℝ) : maxUtility v ∅ = 0 := by
  unfold maxUtility
  simp

/-- When `v` is nonnegative, `maxUtility v S` is nonnegative. -/
theorem maxUtility_nonneg {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (S : Finset α) :
    0 ≤ maxUtility v S := by
  unfold maxUtility
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact (hv a).trans (Finset.le_sup' v ha)
  · exact le_rfl

/-- Insertion formula for `maxUtility` when `v` is nonnegative:
`maxUtility v (insert a S) = max (v a) (maxUtility v S)`. -/
theorem maxUtility_insert [DecidableEq α] {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (a : α) (S : Finset α) :
    maxUtility v (insert a S) = max (v a) (maxUtility v S) := by
  unfold maxUtility
  by_cases hS : S.Nonempty
  · have hins : (insert a S).Nonempty := ⟨a, Finset.mem_insert_self a S⟩
    simp only [hins, hS, ↓reduceDIte, Finset.sup'_insert]
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hSe
    simp [max_eq_left (hv a)]

/-- `maxUtility v` is monotone when `v` is nonnegative. -/
theorem monotone_maxUtility {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) : Monotone (maxUtility v) := by
  intro A B hAB
  unfold maxUtility
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    simp only [hA, hB, ↓reduceDIte]
    exact Finset.sup'_mono v hAB hA
  · by_cases hB : B.Nonempty
    · simp only [hA, hB, ↓reduceDIte]
      obtain ⟨b, hb⟩ := hB
      exact (hv b).trans (Finset.le_sup' v hb)
    · simp only [hA, hB, ↓reduceDIte]
      exact le_rfl

/-- Closed-form second-order marginal difference for `maxUtility`:
`f(i | S) - f(i | S ∪ {j}) = max (min (v i) (v j) - maxUtility v S) 0`. -/
theorem secondDiff_maxUtility [DecidableEq α] {v : α → ℝ} (hv : ∀ a, 0 ≤ v a)
    (S : Finset α) (i j : α) :
    marginalGain (maxUtility v) S i - marginalGain (maxUtility v) (insert j S) i =
      max (min (v i) (v j) - maxUtility v S) 0 := by
  simp only [marginalGain, maxUtility_insert hv]
  set m := maxUtility v S
  set a := v i
  set b := v j
  rcases le_total a b with hab | hba <;>
    rcases le_total a m with ham | hma <;>
    rcases le_total b m with hbm | hmb
  · rw [min_eq_left hab, max_eq_right ham, max_eq_right hbm, max_eq_right ham,
      max_eq_right (by linarith : a - m ≤ 0)]; ring
  · rw [min_eq_left hab, max_eq_right ham, max_eq_left hmb, max_eq_right hab,
      max_eq_right (by linarith : a - m ≤ 0)]; ring
  · have ha : a = m := le_antisymm (hab.trans hbm) hma
    have hb : b = m := le_antisymm hbm (hma.trans hab)
    rw [ha, hb]; simp
  · rw [min_eq_left hab, max_eq_left hma, max_eq_left hmb, max_eq_right hab,
      max_eq_left (by linarith : 0 ≤ a - m)]; ring
  · rw [min_eq_right hba, max_eq_right ham, max_eq_right hbm, max_eq_right ham,
      max_eq_right (by linarith : b - m ≤ 0)]; ring
  · have ha : a = m := le_antisymm ham (hmb.trans hba)
    have hb : b = m := le_antisymm (hba.trans ham) hmb
    rw [ha, hb]; simp
  · rw [min_eq_right hba, max_eq_left hma, max_eq_right hbm, max_eq_left hma,
      max_eq_right (by linarith : b - m ≤ 0)]; ring
  · rw [min_eq_right hba, max_eq_left hma, max_eq_left hmb, max_eq_left hba,
      max_eq_left (by linarith : 0 ≤ b - m)]; ring

/-- `maxUtility v` is submodular when `v` is nonnegative. -/
theorem isSubmodular_maxUtility [DecidableEq α] {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) :
    IsSubmodular (maxUtility v) := by
  rw [isSubmodular_iff_marginalGain_le]
  intro A B x hAB _
  have hdiff : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hdiff]
  generalize B \ A = D
  induction D using Finset.induction with
  | empty => simp
  | insert y s _ ih =>
    rw [Finset.union_insert]
    have hstep := secondDiff_maxUtility hv (A ∪ s) x y
    have hnn : 0 ≤ max (min (v x) (v y) - maxUtility v (A ∪ s)) 0 := le_max_right _ _
    linarith

/-- `maxUtility v` is second-order supermodular when `v` is nonnegative. -/
theorem isSecondOrderSupermodular_maxUtility [DecidableEq α] {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) :
    IsSecondOrderSupermodular (maxUtility v) := by
  refine isSecondOrderSupermodular_of_secondDiff_antitone fun A B hAB i j => ?_
  rw [secondDiff_maxUtility hv, secondDiff_maxUtility hv]
  exact max_le_max_right 0 (sub_le_sub_left (monotone_maxUtility hv hAB) _)

/-- Min-Sum Facility Location utility `u(S) = ∑_b max_{a ∈ S} M_{a, b}` (Section 1, lines 222–225)
for nonnegative service-value matrix `M : α → β → ℝ`. -/
def facilityLocationUtility [Fintype β] (M : α → β → ℝ) (S : Finset α) : ℝ :=
  ∑ b : β, maxUtility (fun a => M a b) S

@[simp]
theorem facilityLocationUtility_empty [Fintype β] (M : α → β → ℝ) :
    facilityLocationUtility M ∅ = 0 := by
  unfold facilityLocationUtility
  simp

/-- Facility location utility is monotone when `M` is entrywise nonnegative. -/
theorem monotone_facilityLocationUtility [Fintype β] {M : α → β → ℝ}
    (hM : ∀ a b, 0 ≤ M a b) : Monotone (facilityLocationUtility M) := by
  intro A B hAB
  unfold facilityLocationUtility
  exact Finset.sum_le_sum fun b _ => monotone_maxUtility (fun a => hM a b) hAB

/-- Facility location utility is submodular when `M` is entrywise nonnegative. -/
theorem isSubmodular_facilityLocationUtility [DecidableEq α] [Fintype β] {M : α → β → ℝ}
    (hM : ∀ a b, 0 ≤ M a b) : IsSubmodular (facilityLocationUtility M) := by
  unfold facilityLocationUtility
  exact isSubmodular_sum Finset.univ fun b _ => isSubmodular_maxUtility (fun a => hM a b)

/-- Facility location utility is second-order supermodular when `M` is entrywise nonnegative
(Section 1, line 182). -/
theorem isSecondOrderSupermodular_facilityLocationUtility [DecidableEq α] [Fintype β]
    {M : α → β → ℝ} (hM : ∀ a b, 0 ≤ M a b) :
    IsSecondOrderSupermodular (facilityLocationUtility M) := by
  unfold facilityLocationUtility
  exact isSecondOrderSupermodular_sum Finset.univ fun b _ =>
    isSecondOrderSupermodular_maxUtility (fun a => hM a b)

end FacilityLocation

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Concrete 3-subset Pipelined Set Cover family `D₀ = {0, 1}`, `D₁ = {1, 2}`, `D₂ = {0, 2}`
over ground set `Fin 3`. -/
def exampleCover : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}

/-- Concrete distinct positive costs `(1, 2, 3)` on `Fin 3`. -/
def exampleCost : Finset (Fin 3) → ℝ :=
  modularSum fun i : Fin 3 => (i.1 + 1 : ℝ)

private theorem exampleCover_utility_eval (S : Finset (Fin 3)) :
    pipelinedSetCoverUtility exampleCover S =
      if S = ∅ then 0 else if S.card = 1 then 2 else 3 := by
  rw [pipelinedSetCoverUtility_eq_card]
  by_cases h0 : S = ∅
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    by_cases h1 : S.card = 1
    · simp only [h1, ↓reduceIte]
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      fin_cases a <;> simp [exampleCover]
    · simp only [h1, ↓reduceIte]
      have hge2 : 2 ≤ S.card := by
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have huniv : S.biUnion exampleCover = Finset.univ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
        fin_cases a <;> fin_cases b <;> fin_cases x <;>
          first
          | exact absurd rfl hab
          | exact ⟨_, ha, by decide⟩
          | exact ⟨_, hb, by decide⟩
      rw [huniv]
      simp

private theorem exampleCover_objective (π : Equiv.Perm (Fin 3)) :
    objective (pipelinedSetCoverUtility exampleCover) exampleCost π =
      3 * ((π 0).1 + 1 : ℝ) + ((π 1).1 + 1 : ℝ) := by
  rw [objective_eq_sum_sub, Fin.sum_univ_three]
  have h0 : prefixSet π 0 = ∅ := prefixSet_zero π
  have h1 : prefixSet π 1 = {π 0} := by
    simpa [h0] using prefixSet_succ π 0
  have h2 : prefixSet π 2 = {π 1, π 0} := by
    simpa [h1] using prefixSet_succ π 1
  have h3 : prefixSet π 3 = Finset.univ := prefixSet_eq_univ π le_rfl
  have hne : π 1 ≠ π 0 := fun h => by have := π.injective h; simp at this
  have hc1 : exampleCost {π 0} = ((π 0).1 + 1 : ℝ) := by
    simp [exampleCost, modularSum]
  have hc2 : exampleCost {π 1, π 0} = ((π 1).1 + 1 : ℝ) + ((π 0).1 + 1 : ℝ) := by
    simp [exampleCost, modularSum, Finset.sum_pair hne]
  have hu0 : pipelinedSetCoverUtility exampleCover ∅ = 0 := pipelinedSetCoverUtility_empty _
  have hu1 : pipelinedSetCoverUtility exampleCover {π 0} = 2 := by
    rw [exampleCover_utility_eval]
    simp
  have hu2 : pipelinedSetCoverUtility exampleCover {π 1, π 0} = 3 := by
    rw [exampleCover_utility_eval]
    have hne_empty : ({π 1, π 0} : Finset (Fin 3)) ≠ ∅ := by simp
    have hcard : ({π 1, π 0} : Finset (Fin 3)).card = 2 := Finset.card_pair hne
    simp [hne_empty, hcard]
  have hu3 : pipelinedSetCoverUtility exampleCover Finset.univ = 3 := by
    rw [exampleCover_utility_eval]
    have hne_univ : (Finset.univ : Finset (Fin 3)) ≠ ∅ := by decide
    have hcard_univ : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    simp [hne_univ, hcard_univ]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [h0, h1, h2, h3, hc1, hc2, hu0, hu1, hu2, hu3]
  ring

/-- Unconditional non-degenerate intended-domain joint-hypothesis witness on a 3-element
Pipelined Set Cover instance:
1. `u` is normalized, monotone, submodular, second-order supermodular, and strictly non-modular.
2. `c` is modular and strictly positive on singletons.
3. The non-decreasing cost permutation `1` is move-locally optimal (giving a witness for
   `LocalSearchConverges`, Lemma 1, Theorem 1, and Theorem 4).
4. The reversed permutation `Equiv.swap 0 2` is NOT move-locally optimal and strictly improves
   under one step of Algorithm 1 (giving a nontrivial witness for Fact 3 and Theorem 2). -/
theorem pipelinedSetCover_joint_witness :
    let u := pipelinedSetCoverUtility exampleCover
    let c := exampleCost
    let π_rev : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    u ∅ = 0 ∧
      Monotone u ∧
      IsSubmodular u ∧
      IsSecondOrderSupermodular u ∧
      ¬ IsModular u ∧
      IsModular c ∧
      (∀ S : Finset (Fin 3), 0 ≤ c S) ∧
      (∀ i : Fin 3, 0 < c {i}) ∧
      IsNonDecreasingCost c (1 : Equiv.Perm (Fin 3)) ∧
      IsMoveLocalOpt u c (1 : Equiv.Perm (Fin 3)) ∧
      LocalSearchConverges u c 1 (1 : Equiv.Perm (Fin 3)) ∧
      ¬ IsMoveLocalOpt u c π_rev ∧
      objective u c (localSearchStep u c π_rev) < objective u c π_rev := by
  dsimp only
  set u := pipelinedSetCoverUtility exampleCover
  set c := exampleCost
  set π_rev : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hc_mod : IsModular c := isModular_modularSum _
  have hc_pos : ∀ i : Fin 3, 0 < c {i} := by
    intro i
    simp only [c, exampleCost, modularSum, Finset.sum_singleton]
    positivity
  have hc_nn : ∀ S : Finset (Fin 3), 0 ≤ c S := by
    intro S
    rw [hc_mod.eq_sum]
    exact Finset.sum_nonneg fun i _ => le_of_lt (hc_pos i)
  have hnot_mod : ¬ IsModular u := by
    intro hmod
    have h01 := hmod.eq_sum ({0, 1} : Finset (Fin 3))
    have hu01 : u {0, 1} = 3 := by
      rw [show u = pipelinedSetCoverUtility exampleCover from rfl, exampleCover_utility_eval]
      simp
    have hu0 : u {0} = 2 := by
      rw [show u = pipelinedSetCoverUtility exampleCover from rfl, exampleCover_utility_eval]
      simp
    have hu1 : u {1} = 2 := by
      rw [show u = pipelinedSetCoverUtility exampleCover from rfl, exampleCover_utility_eval]
      simp
    have hsum : ∑ i ∈ ({0, 1} : Finset (Fin 3)), u {i} = 4 := by
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hu0, hu1]
      norm_num
    linarith
  have hord : IsNonDecreasingCost c (1 : Equiv.Perm (Fin 3)) := by
    rw [isNonDecreasingCost_iff]
    intro i j hij
    simp only [c, exampleCost, modularSum, Equiv.Perm.coe_one, id_eq, Finset.sum_singleton]
    have hle : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
    linarith
  have hid_opt : ∀ σ : Equiv.Perm (Fin 3),
      objective u c (1 : Equiv.Perm (Fin 3)) ≤ objective u c σ := by
    intro σ
    rw [exampleCover_objective, exampleCover_objective]
    have hne : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
    have hv0 : (σ 0).1 = 0 ∨ (σ 0).1 = 1 ∨ (σ 0).1 = 2 := by omega
    have hv1 : (σ 1).1 = 0 ∨ (σ 1).1 = 1 ∨ (σ 1).1 = 2 := by omega
    have hvne : (σ 0).1 ≠ (σ 1).1 := fun h => hne (Fin.ext h)
    rcases hv0 with h0 | h0 | h0 <;> rcases hv1 with h1 | h1 | h1 <;>
      simp [h0, h1] at hvne ⊢ <;> norm_num
  have hid_local : IsMoveLocalOpt u c (1 : Equiv.Perm (Fin 3)) := by
    rw [isMoveLocalOpt_iff]
    intro i j
    exact hid_opt _
  have hid_conv : LocalSearchConverges u c 1 (1 : Equiv.Perm (Fin 3)) := by
    rw [localSearchConverges_iff]
    refine ⟨0, Nat.zero_lt_one, ?_⟩
    rw [localSearch_zero, localSearchStep_eq_self_iff]
    exact hid_local
  have hrev_obj : objective u c π_rev = 11 := by
    rw [exampleCover_objective]
    have h0 : π_rev 0 = 2 := by decide
    have h1 : π_rev 1 = 1 := by decide
    rw [h0, h1]
    norm_num
  have hmove_obj : objective u c (movePerm π_rev 2 0) = 6 := by
    rw [exampleCover_objective]
    have h0 : movePerm π_rev 2 0 0 = 0 := by
      rw [movePerm_apply_of_lt π_rev (by decide : (0 : Fin 3) < 2)]
      simp [π_rev]
    have h1 : movePerm π_rev 2 0 1 = 2 := by
      rw [movePerm_apply_of_lt π_rev (by decide : (0 : Fin 3) < 2)]
      simp [π_rev]
    rw [h0, h1]
    norm_num
  have hrev_not_local : ¬ IsMoveLocalOpt u c π_rev := by
    rw [isMoveLocalOpt_iff]
    intro hopt
    have hle := hopt 2 0
    linarith
  have hrev_step : objective u c (localSearchStep u c π_rev) < objective u c π_rev := by
    have hle := objective_localSearchStep_le_movePerm u c π_rev 2 0
    linarith
  exact ⟨pipelinedSetCoverUtility_empty exampleCover,
    monotone_pipelinedSetCoverUtility exampleCover,
    isSubmodular_pipelinedSetCoverUtility exampleCover,
    isSecondOrderSupermodular_pipelinedSetCoverUtility exampleCover,
    hnot_mod, hc_mod, hc_nn, hc_pos, hord, hid_local, hid_conv, hrev_not_local, hrev_step⟩

/-- Concrete 3-facility, 2-customer service-value matrix for Min-Sum Facility Location. -/
def exampleFacilityMatrix : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 3
  | 0, 1 => 1
  | 1, 0 => 2
  | 1, 1 => 4
  | 2, 0 => 5
  | 2, 1 => 2

/-- Unconditional non-degenerate intended-domain witness for Min-Sum Facility Location:
`facilityLocationUtility exampleFacilityMatrix` is normalized, monotone, submodular,
second-order supermodular, and strictly non-modular, paired with distinct positive costs. -/
theorem facilityLocation_joint_witness :
    let u := facilityLocationUtility exampleFacilityMatrix
    let c := exampleCost
    u ∅ = 0 ∧
      Monotone u ∧
      IsSubmodular u ∧
      IsSecondOrderSupermodular u ∧
      ¬ IsModular u ∧
      IsModular c ∧
      (∀ S : Finset (Fin 3), 0 ≤ c S) ∧
      IsApprox u c 3 (1 : Equiv.Perm (Fin 3)) := by
  dsimp only
  set u := facilityLocationUtility exampleFacilityMatrix
  set c := exampleCost
  have hM : ∀ a b, 0 ≤ exampleFacilityMatrix a b := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [exampleFacilityMatrix]
  have hc_mod : IsModular c := isModular_modularSum _
  have hc_nn : ∀ S : Finset (Fin 3), 0 ≤ c S := by
    intro S
    rw [hc_mod.eq_sum]
    exact Finset.sum_nonneg fun i _ => by
      simp only [c, exampleCost, modularSum, Finset.sum_singleton]
      positivity
  have hnot_mod : ¬ IsModular u := by
    intro hmod
    have h01 := hmod.eq_sum ({0, 1} : Finset (Fin 3))
    have hu0 : u {0} = 4 := by
      simp only [u, facilityLocationUtility, Fin.sum_univ_two, maxUtility,
        Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton, exampleFacilityMatrix]
      norm_num
    have hu1 : u {1} = 6 := by
      simp only [u, facilityLocationUtility, Fin.sum_univ_two, maxUtility,
        Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton, exampleFacilityMatrix]
      norm_num
    have hu01 : u {0, 1} = 7 := by
      have hins0 : maxUtility (fun a => exampleFacilityMatrix a 0) {0, 1} = 3 := by
        rw [maxUtility_insert (fun a => hM a 0)]
        simp only [maxUtility, Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton,
          exampleFacilityMatrix]
        norm_num
      have hins1 : maxUtility (fun a => exampleFacilityMatrix a 1) {0, 1} = 4 := by
        rw [maxUtility_insert (fun a => hM a 1)]
        simp only [maxUtility, Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton,
          exampleFacilityMatrix]
        norm_num
      simp only [u, facilityLocationUtility, Fin.sum_univ_two, hins0, hins1]
      norm_num
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hu0, hu1, hu01] at h01
    norm_num at h01
  have hord : IsNonDecreasingCost c (1 : Equiv.Perm (Fin 3)) := by
    rw [isNonDecreasingCost_iff]
    intro i j hij
    simp only [c, exampleCost, modularSum, Equiv.Perm.coe_one, id_eq, Finset.sum_singleton]
    have hle : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
    linarith
  have happrox : IsApprox u c 3 (1 : Equiv.Perm (Fin 3)) := by
    simpa using theorem_cost (monotone_facilityLocationUtility hM) hc_mod hc_nn hord
  exact ⟨facilityLocationUtility_empty exampleFacilityMatrix,
    monotone_facilityLocationUtility hM,
    isSubmodular_facilityLocationUtility hM,
    isSecondOrderSupermodular_facilityLocationUtility hM,
    hnot_mod, hc_mod, hc_nn, happrox⟩

end Witnesses

end Papers.arxiv_2209_03054
