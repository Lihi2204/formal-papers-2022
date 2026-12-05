module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Carette, "A normal approximation for
   joint frequency estimatation under Local Differential Privacy", arXiv:2205.11121 (v1),
   https://arxiv.org/abs/2205.11121. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11121.SBSAndPMDH
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Matrix Representation and Inversion for PMDH/TMDH

This module formalizes the block matrix representation of the Perturbed Multi-Dimensional
Histogram (PMDH) expectation operator, the multiplication law for subset incidence blocks, the
ordered Stirling number recursion and alternating sum, the nilpotent Neumann series expansion, the
closed-form matrix inverse for True Multi-Dimensional Histogram (TMDH) parameter recovery, the
Sherman–Morrison rank-one update for linear constraints, and the explicit three-column verification,
under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2205_11121.NonemptySubset`: nonempty subsets of a finite column index type `ι`.
* `Papers.arxiv_2205_11121.kmBlock`: subset incidence block matrices indexed by cardinalities
  `α` and `β`, with multiplication rule `kmBlock_mul_kmBlock`.
* `Papers.arxiv_2205_11121.pmdhMatrix` and `Papers.arxiv_2205_11121.pmdhBaselineVec`:
  block-triangular PMDH expectation matrix and baseline vector, satisfying `pmdh_exp_vec_eq`.
* `Papers.arxiv_2205_11121.orderedStirling`: ordered Stirling numbers `k! * S(δ, k)`, with
  triangular recurrence `orderedStirling_succ_succ`, binomial convolution
  `orderedStirling_succ_eq_sum`, and alternating sum `altSum_orderedStirling`.
* `Papers.arxiv_2205_11121.pmdhNeumannStep`: strictly lower-triangular nilpotent step matrix,
  with power formula `pmdhNeumannStep_pow_eq` and nilpotency `pmdhNeumannStep_pow_card_eq_zero`.
* `Papers.arxiv_2205_11121.pmdhInvMatrix`: explicit closed-form inverse of `pmdhMatrix` when
  `q ≠ p`, proved via the finite Neumann series in `pmdhInvMatrix_mul_pmdhMatrix`,
  `pmdhMatrix_mul_pmdhInvMatrix`, and `inv_pmdhMatrix`, with unbiased recovery
  `pmdh_inv_mulVec_exp`.
* `Papers.arxiv_2205_11121.sherman_morrison_mul_eq_one`,
  `Papers.arxiv_2205_11121.sherman_morrison_inv`, and
  `Papers.arxiv_2205_11121.pmdhMatrix_sherman_morrison`: rank-one constraint update formulas.
* `Papers.arxiv_2205_11121.fin3_kmBlock_32_mul_21` and
  `Papers.arxiv_2205_11121.fin3_pmdhMatrix_mul_pmdhInvMatrix`: concrete three-column
  verification on `Fin 3`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2205_11121

/-! ### Nonempty Subset Index Type and Subset Incidence Blocks -/

/-- Nonempty subsets of a finite column index type `ι`, indexing the rows and columns of the
PMDH matrix across co-occurrence orders `1 ≤ α ≤ Fintype.card ι`. -/
@[expose]
def NonemptySubset (ι : Type*) : Type _ :=
  { J : Finset ι // J.Nonempty }

instance instDecidableEqNonemptySubset (ι : Type*) [DecidableEq ι] :
    DecidableEq (NonemptySubset ι) :=
  inferInstanceAs (DecidableEq { J : Finset ι // J.Nonempty })

instance instFintypeNonemptySubset (ι : Type*) [Fintype ι] :
    Fintype (NonemptySubset ι) :=
  inferInstanceAs (Fintype { J : Finset ι // J.Nonempty })

@[ext]
theorem NonemptySubset.ext {ι : Type*}
    {J S : NonemptySubset ι} (h : J.1 = S.1) : J = S :=
  Subtype.ext h

theorem NonemptySubset.card_pos {ι : Type*}
    (J : NonemptySubset ι) : 0 < J.1.card :=
  J.2.card_pos

theorem NonemptySubset.card_le {ι : Type*} [Fintype ι]
    (J : NonemptySubset ι) : J.1.card ≤ Fintype.card ι :=
  Finset.card_le_univ J.1

/-- Subset incidence block matrix `kmBlock ι α β` on `NonemptySubset ι`, having entry `1` at
`(J, S)` if `J` has cardinality `α`, `S` has cardinality `β`, and `S ⊆ J`, and `0` otherwise. -/
@[expose]
def kmBlock (ι : Type*) [DecidableEq ι] (α β : ℕ) :
    Matrix (NonemptySubset ι) (NonemptySubset ι) ℝ :=
  Matrix.of fun J S ↦ if J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1 then 1 else 0

/-- Defining formula for `kmBlock`. -/
theorem kmBlock_def (ι : Type*) [DecidableEq ι] (α β : ℕ) :
    kmBlock ι α β =
      Matrix.of fun J S ↦ if J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1 then 1 else 0 :=
  rfl

@[simp]
theorem kmBlock_apply (ι : Type*) [DecidableEq ι] (α β : ℕ)
    (J S : NonemptySubset ι) :
    kmBlock ι α β J S = if J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1 then 1 else 0 :=
  rfl

theorem kmBlock_apply_of_mem (ι : Type*) [DecidableEq ι] (α β : ℕ)
    {J S : NonemptySubset ι} (hJ : J.1.card = α) (hS : S.1.card = β) (hSJ : S.1 ⊆ J.1) :
    kmBlock ι α β J S = 1 :=
  ite_eq_left ⟨hJ, hS, hSJ⟩

theorem kmBlock_apply_of_not_mem (ι : Type*) [DecidableEq ι] (α β : ℕ)
    {J S : NonemptySubset ι} (h : ¬ (J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1)) :
    kmBlock ι α β J S = 0 :=
  ite_eq_right h

theorem kmBlock_eq_zero_of_lt (ι : Type*) [DecidableEq ι]
    {α β : ℕ} (h : α < β) : kmBlock ι α β = 0 := by
  ext J S
  rw [kmBlock_apply, Matrix.zero_apply]
  refine ite_eq_right fun ⟨hJ, hS, hSJ⟩ ↦ ?_
  have hle : S.1.card ≤ J.1.card := Finset.card_le_card hSJ
  omega

theorem kmBlock_eq_zero_of_zero_left (ι : Type*) [DecidableEq ι] (β : ℕ) :
    kmBlock ι 0 β = 0 := by
  ext J S
  rw [kmBlock_apply, Matrix.zero_apply]
  refine ite_eq_right fun ⟨hJ, _⟩ ↦ ?_
  exact absurd hJ J.card_pos.ne'

theorem kmBlock_eq_zero_of_zero_right (ι : Type*) [DecidableEq ι] (α : ℕ) :
    kmBlock ι α 0 = 0 := by
  ext J S
  rw [kmBlock_apply, Matrix.zero_apply]
  refine ite_eq_right fun ⟨_, hS, _⟩ ↦ ?_
  exact absurd hS S.card_pos.ne'

theorem kmBlock_diag_apply (ι : Type*) [DecidableEq ι] (α : ℕ)
    (J S : NonemptySubset ι) :
    kmBlock ι α α J S = if J = S ∧ J.1.card = α then 1 else 0 := by
  rw [kmBlock_apply]
  by_cases hJS : J = S
  · subst hJS
    simp
  · have h1 : ¬ (J.1.card = α ∧ S.1.card = α ∧ S.1 ⊆ J.1) := by
      rintro ⟨hJ, hS, hSJ⟩
      exact hJS (NonemptySubset.ext (Finset.eq_of_subset_of_card_le hSJ (by omega)).symm)
    have h2 : ¬ (J = S ∧ J.1.card = α) := fun h ↦ hJS h.1
    rw [ite_eq_right h1, ite_eq_right h2]

/-- The diagonal blocks `kmBlock ι α α` for `1 ≤ α ≤ Fintype.card ι` partition the identity
matrix on `NonemptySubset ι`. -/
theorem sum_kmBlock_diag (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∑ α ∈ Finset.Icc 1 (Fintype.card ι), kmBlock ι α α = 1 := by
  ext J S
  rw [Matrix.sum_apply]
  simp_rw [kmBlock_diag_apply]
  by_cases hJS : J = S
  · subst hJS
    rw [Matrix.one_apply_eq]
    have hmem : J.1.card ∈ Finset.Icc 1 (Fintype.card ι) :=
      Finset.mem_Icc.2 ⟨J.card_pos, J.card_le⟩
    rw [Finset.sum_eq_single J.1.card]
    · simp
    · intro α _ hne
      exact ite_eq_right fun h ↦ hne h.2.symm
    · intro hnot
      exact absurd hmem hnot
  · rw [Matrix.one_apply_ne hJS]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    exact ite_eq_right fun h ↦ hJS h.1

/-- Product of two subset incidence blocks with mismatched intermediate cardinalities vanishes. -/
theorem kmBlock_mul_eq_zero_of_ne (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α β α' γ : ℕ) (h : β ≠ α') :
    kmBlock ι α β * kmBlock ι α' γ = 0 := by
  ext A C
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  rw [kmBlock_apply, kmBlock_apply]
  split_ifs with h₁ h₂
  · exact absurd (h₁.2.1.symm.trans h₂.1) h
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

/-- Multiplication law for subset incidence block matrices: for `γ ≤ β ≤ α`,
`kmBlock ι α β * kmBlock ι β γ = (Nat.choose (α - γ) (α - β) : ℝ) • kmBlock ι α γ`. -/
theorem kmBlock_mul_kmBlock (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α β γ : ℕ) (hγβ : γ ≤ β) (hβα : β ≤ α) :
    kmBlock ι α β * kmBlock ι β γ = (Nat.choose (α - γ) (α - β) : ℝ) • kmBlock ι α γ := by
  rcases Nat.eq_zero_or_pos γ with rfl | hγpos
  · rw [kmBlock_eq_zero_of_zero_right, kmBlock_eq_zero_of_zero_right, Matrix.mul_zero, smul_zero]
  ext A C
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hAC : A.1.card = α ∧ C.1.card = γ ∧ C.1 ⊆ A.1
  · obtain ⟨hA, hC, hCA⟩ := hAC
    rw [kmBlock_apply_of_mem ι α γ hA hC hCA, mul_one]
    have hterm : ∀ B : NonemptySubset ι,
        kmBlock ι α β A B * kmBlock ι β γ B C =
          if B.1.card = β ∧ C.1 ⊆ B.1 ∧ B.1 ⊆ A.1 then (1 : ℝ) else 0 := by
      intro B
      rw [kmBlock_apply, kmBlock_apply]
      by_cases hB : B.1.card = β ∧ C.1 ⊆ B.1 ∧ B.1 ⊆ A.1
      · rw [ite_eq_left ⟨hA, hB.1, hB.2.2⟩, ite_eq_left ⟨hB.1, hC, hB.2.1⟩, mul_one,
          ite_eq_left hB]
      · rw [ite_eq_right hB]
        by_cases h₁ : A.1.card = α ∧ B.1.card = β ∧ B.1 ⊆ A.1
        · have h₂ : ¬ (B.1.card = β ∧ C.1.card = γ ∧ C.1 ⊆ B.1) :=
            fun h ↦ hB ⟨h₁.2.1, h.2.2, h₁.2.2⟩
          rw [ite_eq_right h₂, mul_zero]
        · rw [ite_eq_right h₁, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hcard :
        (Finset.univ.filter fun B : NonemptySubset ι ↦
          B.1.card = β ∧ C.1 ⊆ B.1 ∧ B.1 ⊆ A.1).card =
          ((A.1 \ C.1).powersetCard (β - γ)).card := by
      refine Finset.card_bij (fun B _ ↦ B.1 \ C.1) ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_filter] at hB
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff hB.2.2.2 Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hB.2.2.1, hB.2.1, hC]
      · intro B₁ hB₁ B₂ hB₂ hEq
        rw [Finset.mem_filter] at hB₁ hB₂
        exact NonemptySubset.ext (by
          rw [← Finset.union_sdiff_of_subset hB₁.2.2.1,
            ← Finset.union_sdiff_of_subset hB₂.2.2.1, hEq])
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hDisj : Disjoint C.1 T := Finset.disjoint_left.2 fun x hxC hxT ↦
          (Finset.mem_sdiff.1 (hT.1 hxT)).2 hxC
        have hne : (C.1 ∪ T).Nonempty := C.2.mono Finset.subset_union_left
        refine ⟨⟨C.1 ∪ T, hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_,
          Finset.subset_union_left, Finset.union_subset hCA (hT.1.trans Finset.sdiff_subset)⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hDisj, hC, hT.2]
          omega
        · exact Finset.union_sdiff_cancel_left hDisj
    rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset hCA, hA, hC]
    have hsub : (α - γ) - (β - γ) = α - β := by omega
    rw [← hsub, Nat.choose_symm (by omega : β - γ ≤ α - γ)]
  · rw [kmBlock_apply_of_not_mem ι α γ hAC, mul_zero]
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    rw [kmBlock_apply, kmBlock_apply]
    split_ifs with h₁ h₂
    · exact absurd ⟨h₁.1, h₂.2.1, h₂.2.2.trans h₁.2.2⟩ hAC
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

/-! ### PMDH Matrix Representation and Expected Co-Occurrence Equation -/

/-- Block-triangular PMDH expectation matrix `M` mapping ground-truth co-occurrence counts to
expected perturbed co-occurrence counts (up to the baseline vector `N • pmdhBaselineVec ι p`). -/
@[expose]
def pmdhMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    Matrix (NonemptySubset ι) (NonemptySubset ι) ℝ :=
  ∑ α ∈ Finset.Icc 1 (Fintype.card ι),
    ∑ β ∈ Finset.Icc 1 α, (p ^ (α - β) * (q - p) ^ β) • kmBlock ι α β

/-- Defining block-sum formula for `pmdhMatrix`. -/
theorem pmdhMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    pmdhMatrix ι p q =
      ∑ α ∈ Finset.Icc 1 (Fintype.card ι),
        ∑ β ∈ Finset.Icc 1 α, (p ^ (α - β) * (q - p) ^ β) • kmBlock ι α β :=
  rfl

@[simp]
theorem pmdhMatrix_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ)
    (J S : NonemptySubset ι) :
    pmdhMatrix ι p q J S =
      if S.1 ⊆ J.1 then p ^ (J.1.card - S.1.card) * (q - p) ^ S.1.card else 0 := by
  rw [pmdhMatrix, Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kmBlock_apply]
  by_cases hSJ : S.1 ⊆ J.1
  · rw [ite_eq_left hSJ]
    have hα : J.1.card ∈ Finset.Icc 1 (Fintype.card ι) :=
      Finset.mem_Icc.2 ⟨J.card_pos, J.card_le⟩
    have hβ : S.1.card ∈ Finset.Icc 1 J.1.card :=
      Finset.mem_Icc.2 ⟨S.card_pos, Finset.card_le_card hSJ⟩
    rw [Finset.sum_eq_single J.1.card]
    · rw [Finset.sum_eq_single S.1.card]
      · simp [hSJ]
      · intro β _ hne
        have hcond : ¬ (J.1.card = J.1.card ∧ S.1.card = β ∧ S.1 ⊆ J.1) :=
          fun h ↦ hne h.2.1.symm
        rw [ite_eq_right hcond, mul_zero]
      · intro hnot
        exact absurd hβ hnot
    · intro α _ hne
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have hcond : ¬ (J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1) :=
        fun h ↦ hne h.1.symm
      rw [ite_eq_right hcond, mul_zero]
    · intro hnot
      exact absurd hα hnot
  · rw [ite_eq_right hSJ]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    have hcond : ¬ (J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1) :=
      fun h ↦ hSJ h.2.2
    rw [ite_eq_right hcond, mul_zero]

theorem pmdhMatrix_apply_of_subset (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ)
    {J S : NonemptySubset ι} (hSJ : S.1 ⊆ J.1) :
    pmdhMatrix ι p q J S = p ^ (J.1.card - S.1.card) * (q - p) ^ S.1.card :=
  (pmdhMatrix_apply ι p q J S).trans (ite_eq_left hSJ)

theorem pmdhMatrix_apply_of_not_subset (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ)
    {J S : NonemptySubset ι} (hSJ : ¬ S.1 ⊆ J.1) :
    pmdhMatrix ι p q J S = 0 :=
  (pmdhMatrix_apply ι p q J S).trans (ite_eq_right hSJ)

/-- Baseline expectation vector `P` on `NonemptySubset ι`, with entry `p ^ J.1.card`
corresponding to the empty-subset (`t_∅ = N`) contribution. -/
@[expose]
def pmdhBaselineVec (ι : Type*) (p : ℝ) :
    NonemptySubset ι → ℝ :=
  fun J ↦ p ^ J.1.card

/-- Defining entry formula for `pmdhBaselineVec`. -/
theorem pmdhBaselineVec_def (ι : Type*) (p : ℝ) :
    pmdhBaselineVec ι p = fun J ↦ p ^ J.1.card :=
  rfl

@[simp]
theorem pmdhBaselineVec_apply (ι : Type*) (p : ℝ)
    (J : NonemptySubset ι) :
    pmdhBaselineVec ι p J = p ^ J.1.card :=
  rfl

theorem pmdhBaselineVec_eq_sum (ι : Type*) [Fintype ι] (p : ℝ) :
    pmdhBaselineVec ι p =
      ∑ α ∈ Finset.Icc 1 (Fintype.card ι),
        p ^ α • fun J : NonemptySubset ι ↦ if J.1.card = α then (1 : ℝ) else 0 := by
  ext J
  simp only [pmdhBaselineVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hmem : J.1.card ∈ Finset.Icc 1 (Fintype.card ι) :=
    Finset.mem_Icc.2 ⟨J.card_pos, J.card_le⟩
  rw [Finset.sum_eq_single J.1.card]
  · simp
  · intro α _ hne
    rw [ite_eq_right hne.symm, mul_zero]
  · intro hnot
    exact absurd hmem hnot

/-- Matrix-vector equation for expected PMDH co-occurrence counts: for every nonempty subset
`J`, `(M *ᵥ T + N • P) J = E[cooccCount J]`. -/
theorem pmdh_exp_vec_eq {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (J : NonemptySubset ι) :
    (pmdhMatrix ι p q *ᵥ (fun S ↦ (trueCoocc B S.1 : ℝ)) +
      (N : ℝ) • pmdhBaselineVec ι p) J =
      ∫ ω, cooccCount J.1 ω ∂pmdhMeasure B p q hp0 hp1 hq0 hq1 := by
  rw [pmdh_exp_coocc B J.1 p q hp0 hp1 hq0 hq1]
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pmdhBaselineVec_apply, Matrix.mulVec]
  simp_rw [dotProduct, pmdhMatrix_apply]
  have hterm : ∀ S : NonemptySubset ι,
      (if S.1 ⊆ J.1 then p ^ (J.1.card - S.1.card) * (q - p) ^ S.1.card else 0) *
        (trueCoocc B S.1 : ℝ) =
        if S.1 ⊆ J.1 then
          (q - p) ^ S.1.card * p ^ (J.1.card - S.1.card) * (trueCoocc B S.1 : ℝ)
        else 0 := by
    intro S
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter]
  have hbij :
      (∑ S ∈ Finset.univ.filter (fun S : NonemptySubset ι ↦ S.1 ⊆ J.1),
        (q - p) ^ S.1.card * p ^ (J.1.card - S.1.card) * (trueCoocc B S.1 : ℝ)) =
        ∑ S ∈ J.1.powerset.erase ∅,
          (q - p) ^ S.card * p ^ (J.1.card - S.card) * (trueCoocc B S : ℝ) := by
    refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS
      exact Finset.mem_erase.2 ⟨S.2.ne_empty, Finset.mem_powerset.2 hS.2⟩
    · intro S₁ _ S₂ _ hEq
      exact NonemptySubset.ext hEq
    · intro S hS
      rw [Finset.mem_erase, Finset.mem_powerset] at hS
      refine ⟨⟨S, Finset.nonempty_iff_ne_empty.2 hS.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hS.2⟩, rfl⟩
    · intro _ _
      rfl
  rw [hbij]
  have hempty : (q - p) ^ (∅ : Finset ι).card * p ^ (J.1.card - (∅ : Finset ι).card) *
      (trueCoocc B ∅ : ℝ) = (N : ℝ) * p ^ J.1.card := by
    rw [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, trueCoocc_empty, mul_comm]
  rw [add_comm, ← hempty]
  exact Finset.add_sum_erase J.1.powerset
    (fun S ↦ (q - p) ^ S.card * p ^ (J.1.card - S.card) * (trueCoocc B S : ℝ))
    (Finset.empty_mem_powerset J.1)

/-- Function-level matrix-vector equation for expected PMDH co-occurrence counts. -/
theorem pmdh_exp_vec_eq' {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pmdhMatrix ι p q *ᵥ (fun S ↦ (trueCoocc B S.1 : ℝ)) +
      (N : ℝ) • pmdhBaselineVec ι p =
      fun J ↦ ∫ ω, cooccCount J.1 ω ∂pmdhMeasure B p q hp0 hp1 hq0 hq1 :=
  funext (pmdh_exp_vec_eq B p q hp0 hp1 hq0 hq1)

/-! ### Ordered Stirling Numbers and Nilpotent Neumann Series -/

/-- Ordered Stirling numbers `orderedStirling δ k = k! * S(δ, k)`, counting ordered partitions
of a `δ`-element set into `k` nonempty parts. -/
@[expose]
def orderedStirling (δ k : ℕ) : ℕ :=
  k.factorial * Nat.stirlingSecond δ k

/-- Defining formula for `orderedStirling`. -/
theorem orderedStirling_def (δ k : ℕ) :
    orderedStirling δ k = k.factorial * Nat.stirlingSecond δ k :=
  rfl

theorem orderedStirling_zero_left : orderedStirling 0 0 = 1 := by
  rw [orderedStirling, Nat.factorial_zero, Nat.stirlingSecond_zero, mul_one]

@[simp]
theorem orderedStirling_zero_succ (k : ℕ) : orderedStirling 0 (k + 1) = 0 := by
  rw [orderedStirling, Nat.stirlingSecond_zero_succ, mul_zero]

@[simp]
theorem orderedStirling_succ_zero (δ : ℕ) : orderedStirling (δ + 1) 0 = 0 := by
  rw [orderedStirling, Nat.stirlingSecond_succ_zero, mul_zero]

theorem orderedStirling_eq_zero_of_lt {δ k : ℕ} (h : δ < k) :
    orderedStirling δ k = 0 := by
  rw [orderedStirling, Nat.stirlingSecond_eq_zero_of_lt h, mul_zero]

@[simp]
theorem orderedStirling_self (δ : ℕ) : orderedStirling δ δ = δ.factorial := by
  rw [orderedStirling, Nat.stirlingSecond_self, mul_one]

@[simp]
theorem orderedStirling_one_right (δ : ℕ) : orderedStirling (δ + 1) 1 = 1 := by
  rw [orderedStirling, Nat.factorial_one, Nat.stirlingSecond_one_right, mul_one]

/-- Triangular recurrence for ordered Stirling numbers:
`orderedStirling (δ + 1) (k + 1) = (k + 1) * (orderedStirling δ k + orderedStirling δ (k + 1))`. -/
theorem orderedStirling_succ_succ (δ k : ℕ) :
    orderedStirling (δ + 1) (k + 1) =
      (k + 1) * (orderedStirling δ k + orderedStirling δ (k + 1)) := by
  rw [orderedStirling, orderedStirling, orderedStirling,
    Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  ring

/-- Binomial convolution identity for ordered Stirling numbers:
`orderedStirling δ (k + 1) = ∑ β ∈ Finset.Icc 1 (δ - k), orderedStirling (δ - β) k * δ.choose β`. -/
theorem orderedStirling_succ_eq_sum (δ k : ℕ) :
    orderedStirling δ (k + 1) =
      ∑ β ∈ Finset.Icc 1 (δ - k), orderedStirling (δ - β) k * Nat.choose δ β := by
  induction δ generalizing k with
  | zero =>
      simp
  | succ δ ih =>
      by_cases hkδ : δ < k
      · have hlt : δ + 1 < k + 1 := by omega
        have hsub : δ + 1 - k = 0 := by omega
        rw [orderedStirling_eq_zero_of_lt hlt, hsub]
        simp
      · push Not at hkδ
        have hsplit :
            (∑ β ∈ Finset.Icc 1 (δ + 1 - k),
              orderedStirling (δ + 1 - β) k * Nat.choose (δ + 1) β) =
              (∑ β ∈ Finset.Icc 1 (δ + 1 - k),
                orderedStirling (δ + 1 - β) k * Nat.choose δ (β - 1)) +
              (∑ β ∈ Finset.Icc 1 (δ + 1 - k),
                orderedStirling (δ + 1 - β) k * Nat.choose δ β) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          have hβ1 : 1 ≤ β := (Finset.mem_Icc.1 hβ).1
          obtain ⟨β', rfl⟩ := Nat.exists_eq_add_of_le' hβ1
          rw [Nat.add_sub_cancel, Nat.choose_succ_succ, mul_add]
        have hS1 :
            (∑ β ∈ Finset.Icc 1 (δ + 1 - k),
              orderedStirling (δ + 1 - β) k * Nat.choose δ (β - 1)) =
              orderedStirling δ k + orderedStirling δ (k + 1) := by
          have hbij :
              (∑ β ∈ Finset.Icc 1 (δ + 1 - k),
                orderedStirling (δ + 1 - β) k * Nat.choose δ (β - 1)) =
                ∑ β' ∈ Finset.Icc 0 (δ - k),
                  orderedStirling (δ - β') k * Nat.choose δ β' := by
            refine Finset.sum_bij (fun β _ ↦ β - 1) ?_ ?_ ?_ ?_
            · intro β hβ
              rw [Finset.mem_Icc] at hβ ⊢
              omega
            · intro β₁ hβ₁ β₂ hβ₂ hEq
              rw [Finset.mem_Icc] at hβ₁ hβ₂
              omega
            · intro β' hβ'
              rw [Finset.mem_Icc] at hβ'
              refine ⟨β' + 1, Finset.mem_Icc.2 (by omega), Nat.add_sub_cancel β' 1⟩
            · intro β hβ
              have hβ1 : 1 ≤ β := (Finset.mem_Icc.1 hβ).1
              have hsub : δ + 1 - β = δ - (β - 1) := by omega
              rw [hsub]
          rw [hbij]
          have hIcc : Finset.Icc 0 (δ - k) = insert 0 (Finset.Icc 1 (δ - k)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : (0 : ℕ) ∉ Finset.Icc 1 (δ - k) := by simp
          rw [hIcc, Finset.sum_insert hnot, Nat.sub_zero, Nat.choose_zero_right, mul_one, ih k]
        have hS2 :
            (∑ β ∈ Finset.Icc 1 (δ + 1 - k),
              orderedStirling (δ + 1 - β) k * Nat.choose δ β) =
              k * (orderedStirling δ k + orderedStirling δ (k + 1)) := by
          cases k with
          | zero =>
              rw [zero_mul]
              refine Finset.sum_eq_zero fun β hβ ↦ ?_
              rw [Finset.mem_Icc] at hβ
              by_cases hβδ : β ≤ δ
              · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ δ + 1 - β)
                rw [hm, orderedStirling_succ_zero, zero_mul]
              · have hlt : δ < β := by omega
                rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
          | succ k' =>
              have hsub : δ + 1 - (k' + 1) = δ - k' := by omega
              rw [hsub]
              have hterm : ∀ β ∈ Finset.Icc 1 (δ - k'),
                  orderedStirling (δ + 1 - β) (k' + 1) * Nat.choose δ β =
                    (k' + 1) * (orderedStirling (δ - β) k' * Nat.choose δ β +
                      orderedStirling (δ - β) (k' + 1) * Nat.choose δ β) := by
                intro β hβ
                have hβle : β ≤ δ - k' := (Finset.mem_Icc.1 hβ).2
                have hsucc : δ + 1 - β = (δ - β) + 1 := by omega
                rw [hsucc, orderedStirling_succ_succ]
                ring
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← ih k']
              have htail :
                  (∑ β ∈ Finset.Icc 1 (δ - k'),
                    orderedStirling (δ - β) (k' + 1) * Nat.choose δ β) =
                    orderedStirling δ (k' + 2) := by
                rw [ih (k' + 1)]
                by_cases hdk : δ = k' + 1
                · subst hdk
                  simp [orderedStirling_eq_zero_of_lt (Nat.lt_succ_self k')]
                · have hIcc : Finset.Icc 1 (δ - k') =
                      insert (δ - k') (Finset.Icc 1 (δ - (k' + 1))) := by
                    ext x
                    simp only [Finset.mem_Icc, Finset.mem_insert]
                    omega
                  have hnot : δ - k' ∉ Finset.Icc 1 (δ - (k' + 1)) := by
                    simp only [Finset.mem_Icc, not_and, not_le]
                    omega
                  have hzero : orderedStirling (δ - (δ - k')) (k' + 1) = 0 :=
                    orderedStirling_eq_zero_of_lt (by omega)
                  rw [hIcc, Finset.sum_insert hnot, hzero, zero_mul, zero_add]
              rw [htail]
        rw [orderedStirling_succ_succ, hsplit, hS1, hS2]
        ring

/-- Re-indexed binomial convolution identity for ordered Stirling numbers: for `k + 1 ≤ δ`,
`orderedStirling δ (k + 1) = ∑ β' ∈ Finset.Icc k (δ - 1), orderedStirling β' k * δ.choose β'`. -/
theorem orderedStirling_succ_eq_sum' {δ k : ℕ} (hkδ : k + 1 ≤ δ) :
    orderedStirling δ (k + 1) =
      ∑ β' ∈ Finset.Icc k (δ - 1), orderedStirling β' k * Nat.choose δ β' := by
  rw [orderedStirling_succ_eq_sum]
  refine Finset.sum_bij (fun β _ ↦ δ - β) ?_ ?_ ?_ ?_
  · intro β hβ
    rw [Finset.mem_Icc] at hβ ⊢
    omega
  · intro β₁ hβ₁ β₂ hβ₂ hEq
    rw [Finset.mem_Icc] at hβ₁ hβ₂
    omega
  · intro β' hβ'
    rw [Finset.mem_Icc] at hβ'
    refine ⟨δ - β', Finset.mem_Icc.2 (by omega), by omega⟩
  · intro β hβ
    have hβle : β ≤ δ := by
      have := (Finset.mem_Icc.1 hβ).2
      omega
    rw [Nat.choose_symm hβle]

/-- Alternating sum identity for ordered Stirling numbers: for every `δ ≥ 1`,
`∑ k ∈ Finset.Icc 1 δ, (-1 : ℝ) ^ k * (orderedStirling δ k : ℝ) = (-1 : ℝ) ^ δ`. -/
theorem altSum_orderedStirling (δ : ℕ) (hδ : 1 ≤ δ) :
    ∑ k ∈ Finset.Icc 1 δ, (-1 : ℝ) ^ k * (orderedStirling δ k : ℝ) = (-1 : ℝ) ^ δ := by
  induction δ, hδ using Nat.le_induction with
  | base =>
      simp
  | succ δ hδ ih =>
      obtain ⟨δ', rfl⟩ := Nat.exists_eq_add_of_le' hδ
      have hterm : ∀ k ∈ Finset.Icc 1 (δ' + 2),
          (-1 : ℝ) ^ k * (orderedStirling (δ' + 2) k : ℝ) =
            (-1 : ℝ) ^ k * (k : ℝ) * (orderedStirling (δ' + 1) (k - 1) : ℝ) +
              (-1 : ℝ) ^ k * (k : ℝ) * (orderedStirling (δ' + 1) k : ℝ) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [Nat.add_sub_cancel, orderedStirling_succ_succ]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hfirst :
          (∑ k ∈ Finset.Icc 1 (δ' + 2),
            (-1 : ℝ) ^ k * (k : ℝ) * (orderedStirling (δ' + 1) (k - 1) : ℝ)) =
            ∑ k ∈ Finset.Icc 1 (δ' + 1),
              (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * (orderedStirling (δ' + 1) k : ℝ) := by
        have hbij :
            (∑ k ∈ Finset.Icc 1 (δ' + 2),
              (-1 : ℝ) ^ k * (k : ℝ) * (orderedStirling (δ' + 1) (k - 1) : ℝ)) =
              ∑ k' ∈ Finset.Icc 0 (δ' + 1),
                (-1 : ℝ) ^ (k' + 1) * ((k' : ℝ) + 1) * (orderedStirling (δ' + 1) k' : ℝ) := by
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_Icc] at hk ⊢
            omega
          · intro k₁ hk₁ k₂ hk₂ hEq
            rw [Finset.mem_Icc] at hk₁ hk₂
            omega
          · intro k' hk'
            rw [Finset.mem_Icc] at hk'
            exact ⟨k' + 1, Finset.mem_Icc.2 (by omega), Nat.add_sub_cancel k' 1⟩
          · intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
            obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
            rw [Nat.add_sub_cancel]
            push_cast
            rfl
        have hIcc0 : Finset.Icc 0 (δ' + 1) = insert 0 (Finset.Icc 1 (δ' + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hbij, hIcc0, Finset.sum_insert (by simp), orderedStirling_succ_zero, Nat.cast_zero,
          mul_zero, zero_add]
      have hsecond :
          (∑ k ∈ Finset.Icc 1 (δ' + 2),
            (-1 : ℝ) ^ k * (k : ℝ) * (orderedStirling (δ' + 1) k : ℝ)) =
            ∑ k ∈ Finset.Icc 1 (δ' + 1),
              (-1 : ℝ) ^ k * (k : ℝ) * (orderedStirling (δ' + 1) k : ℝ) := by
        have hIccTop : Finset.Icc 1 (δ' + 2) =
            insert (δ' + 2) (Finset.Icc 1 (δ' + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotTop : δ' + 2 ∉ Finset.Icc 1 (δ' + 1) := by
          simp only [Finset.mem_Icc, not_and, not_le]
          omega
        rw [hIccTop, Finset.sum_insert hnotTop,
          orderedStirling_eq_zero_of_lt (Nat.lt_succ_self _), Nat.cast_zero, mul_zero, zero_add]
      rw [hfirst, hsecond, ← Finset.sum_add_distrib]
      have hcombine :
          (∑ k ∈ Finset.Icc 1 (δ' + 1),
            ((-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * (orderedStirling (δ' + 1) k : ℝ) +
              (-1 : ℝ) ^ k * (k : ℝ) * (orderedStirling (δ' + 1) k : ℝ))) =
            -∑ k ∈ Finset.Icc 1 (δ' + 1),
              (-1 : ℝ) ^ k * (orderedStirling (δ' + 1) k : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ]
        ring
      rw [hcombine, ih, pow_succ]
      ring

/-- Strictly lower-triangular Neumann step matrix
`N_mat = ∑ α ∈ Icc 2 D, ∑ β ∈ Icc 1 (α - 1), (p / (q - p)) ^ (α - β) • kmBlock ι α β`. -/
@[expose]
def pmdhNeumannStep (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    Matrix (NonemptySubset ι) (NonemptySubset ι) ℝ :=
  ∑ α ∈ Finset.Icc 2 (Fintype.card ι),
    ∑ β ∈ Finset.Icc 1 (α - 1), (p / (q - p)) ^ (α - β) • kmBlock ι α β

/-- Defining block-sum formula for `pmdhNeumannStep`. -/
theorem pmdhNeumannStep_def (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    pmdhNeumannStep ι p q =
      ∑ α ∈ Finset.Icc 2 (Fintype.card ι),
        ∑ β ∈ Finset.Icc 1 (α - 1), (p / (q - p)) ^ (α - β) • kmBlock ι α β :=
  rfl

/-- Exact `k`-th power formula for `pmdhNeumannStep` for all `k ≥ 1`:
`pmdhNeumannStep ι p q ^ k = ∑ α ∈ Icc (k + 1) D, ∑ β ∈ Icc 1 (α - k),
κ(α - β, k) * r ^ (α - β) • kmBlock ι α β`. -/
theorem pmdhNeumannStep_pow_eq (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    pmdhNeumannStep ι p q ^ k =
      ∑ α ∈ Finset.Icc (k + 1) (Fintype.card ι),
        ∑ β ∈ Finset.Icc 1 (α - k),
          ((orderedStirling (α - β) k : ℝ) * (p / (q - p)) ^ (α - β)) • kmBlock ι α β := by
  let D := Fintype.card ι
  let r := p / (q - p)
  induction k, hk using Nat.le_induction with
  | base =>
      rw [pow_one, pmdhNeumannStep]
      refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
      have hα2 : 2 ≤ α := (Finset.mem_Icc.1 hα).1
      have hβle : β ≤ α - 1 := (Finset.mem_Icc.1 hβ).2
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ α - β)
      rw [hm, orderedStirling_one_right, Nat.cast_one, one_mul]
  | succ k hk ih =>
      rw [pow_succ, ih, pmdhNeumannStep]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hinner : ∀ α ∈ Finset.Icc (k + 1) D, ∀ β ∈ Finset.Icc 1 (α - k),
          (∑ α' ∈ Finset.Icc 2 D, ∑ γ ∈ Finset.Icc 1 (α' - 1),
            ((orderedStirling (α - β) k : ℝ) * r ^ (α - β) * r ^ (α' - γ)) •
              (kmBlock ι α β * kmBlock ι α' γ)) =
            if 2 ≤ β then
              ∑ γ ∈ Finset.Icc 1 (β - 1),
                ((orderedStirling (α - β) k : ℝ) * (Nat.choose (α - γ) (α - β) : ℝ) *
                  r ^ (α - γ)) • kmBlock ι α γ
            else 0 := by
        intro α hα β hβ
        have hαD : α ≤ D := (Finset.mem_Icc.1 hα).2
        have hβle : β ≤ α - k := (Finset.mem_Icc.1 hβ).2
        have hβD : β ≤ D := by omega
        by_cases hβ2 : 2 ≤ β
        · rw [ite_eq_left hβ2]
          have hmem : β ∈ Finset.Icc 2 D := Finset.mem_Icc.2 ⟨hβ2, hβD⟩
          rw [Finset.sum_eq_single β]
          · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
            have hγ1 : 1 ≤ γ := (Finset.mem_Icc.1 hγ).1
            have hγβ : γ ≤ β := le_trans (Finset.mem_Icc.1 hγ).2 (Nat.sub_le β 1)
            have hβα : β ≤ α := by omega
            rw [kmBlock_mul_kmBlock ι α β γ hγβ hβα, smul_smul]
            have hexp : r ^ (α - β) * r ^ (β - γ) = r ^ (α - γ) := by
              rw [← pow_add]
              congr 1
              omega
            congr 1
            calc
              (orderedStirling (α - β) k : ℝ) * r ^ (α - β) * r ^ (β - γ) *
                  (Nat.choose (α - γ) (α - β) : ℝ)
                  = (orderedStirling (α - β) k : ℝ) * (Nat.choose (α - γ) (α - β) : ℝ) *
                      (r ^ (α - β) * r ^ (β - γ)) := by ring
              _ = (orderedStirling (α - β) k : ℝ) * (Nat.choose (α - γ) (α - β) : ℝ) *
                      r ^ (α - γ) := by rw [hexp]
          · intro α' _ hne
            refine Finset.sum_eq_zero fun γ _ ↦ ?_
            rw [kmBlock_mul_eq_zero_of_ne ι α β α' γ hne.symm, smul_zero]
          · intro hnot
            exact absurd hmem hnot
        · rw [ite_eq_right hβ2]
          refine Finset.sum_eq_zero fun α' hα' ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
          have hα'2 : 2 ≤ α' := (Finset.mem_Icc.1 hα').1
          have hne : β ≠ α' := by omega
          rw [kmBlock_mul_eq_zero_of_ne ι α β α' γ hne, smul_zero]
      have hstep1 :
          (∑ α ∈ Finset.Icc (k + 1) D, ∑ β ∈ Finset.Icc 1 (α - k),
            ∑ α' ∈ Finset.Icc 2 D, ∑ γ ∈ Finset.Icc 1 (α' - 1),
              ((orderedStirling (α - β) k : ℝ) * r ^ (α - β) * r ^ (α' - γ)) •
                (kmBlock ι α β * kmBlock ι α' γ)) =
            ∑ α ∈ Finset.Icc (k + 1) D, ∑ β ∈ Finset.Icc 2 (α - k),
              ∑ γ ∈ Finset.Icc 1 (β - 1),
                ((orderedStirling (α - β) k : ℝ) * (Nat.choose (α - γ) (α - β) : ℝ) *
                  r ^ (α - γ)) • kmBlock ι α γ := by
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [Finset.sum_congr rfl (fun β hβ ↦ hinner α hα β hβ)]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext β
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      have hstep2 :
          (∑ α ∈ Finset.Icc (k + 1) D, ∑ β ∈ Finset.Icc 2 (α - k),
            ∑ γ ∈ Finset.Icc 1 (β - 1),
              ((orderedStirling (α - β) k : ℝ) * (Nat.choose (α - γ) (α - β) : ℝ) *
                r ^ (α - γ)) • kmBlock ι α γ) =
            ∑ α ∈ Finset.Icc (k + 2) D, ∑ β ∈ Finset.Icc 2 (α - k),
              ∑ γ ∈ Finset.Icc 1 (β - 1),
                ((orderedStirling (α - β) k : ℝ) * (Nat.choose (α - γ) (α - β) : ℝ) *
                  r ^ (α - γ)) • kmBlock ι α γ := by
        by_cases hkD : k + 1 ≤ D
        · have hIcc : Finset.Icc (k + 1) D = insert (k + 1) (Finset.Icc (k + 2) D) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : k + 1 ∉ Finset.Icc (k + 2) D := by
            simp only [Finset.mem_Icc, not_and, not_le]
            omega
          have hzero : Finset.Icc 2 ((k + 1) - k) = ∅ := by
            rw [Nat.add_sub_cancel_left]
            exact Finset.Icc_eq_empty (by omega)
          rw [hIcc, Finset.sum_insert hnot, hzero, Finset.sum_empty, zero_add]
        · have h1 : Finset.Icc (k + 1) D = ∅ := Finset.Icc_eq_empty hkD
          have h2 : Finset.Icc (k + 2) D = ∅ := Finset.Icc_eq_empty (by omega)
          rw [h1, h2]
      rw [hstep1, hstep2]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hαk2 : k + 2 ≤ α := (Finset.mem_Icc.1 hα).1
      let S₁ := Finset.Icc 2 (α - k)
      let S₂ := Finset.Icc 1 (α - (k + 1))
      let f : ℕ → ℕ → Matrix (NonemptySubset ι) (NonemptySubset ι) ℝ := fun β γ ↦
        ((orderedStirling (α - β) k : ℝ) * (Nat.choose (α - γ) (α - β) : ℝ) *
          r ^ (α - γ)) • kmBlock ι α γ
      have hL :
          (∑ β ∈ S₁, ∑ γ ∈ Finset.Icc 1 (β - 1), f β γ) =
            ∑ β ∈ S₁, ∑ γ ∈ S₂, if γ + 1 ≤ β then f β γ else 0 := by
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hβle : β ≤ α - k := (Finset.mem_Icc.1 hβ).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext γ
        simp only [S₂, Finset.mem_filter, Finset.mem_Icc]
        omega
      have hR :
          (∑ γ ∈ S₂, ∑ β ∈ Finset.Icc (γ + 1) (α - k), f β γ) =
            ∑ γ ∈ S₂, ∑ β ∈ S₁, if γ + 1 ≤ β then f β γ else 0 := by
        refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        have hγ1 : 1 ≤ γ := (Finset.mem_Icc.1 hγ).1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext β
        simp only [S₁, Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hL, Finset.sum_comm, ← hR]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hγle : γ ≤ α - (k + 1) := (Finset.mem_Icc.1 hγ).2
      have hstirling :
          (∑ β ∈ Finset.Icc (γ + 1) (α - k),
            (orderedStirling (α - β) k : ℝ) * (Nat.choose (α - γ) (α - β) : ℝ)) =
            (orderedStirling (α - γ) (k + 1) : ℝ) := by
        have hbij :
            (∑ β ∈ Finset.Icc (γ + 1) (α - k),
              orderedStirling (α - β) k * Nat.choose (α - γ) (α - β)) =
              ∑ β' ∈ Finset.Icc k (α - γ - 1),
                orderedStirling β' k * Nat.choose (α - γ) β' := by
          refine Finset.sum_bij (fun β _ ↦ α - β) ?_ ?_ ?_ ?_
          · intro β hβ
            rw [Finset.mem_Icc] at hβ ⊢
            omega
          · intro β₁ hβ₁ β₂ hβ₂ hEq
            rw [Finset.mem_Icc] at hβ₁ hβ₂
            omega
          · intro β' hβ'
            rw [Finset.mem_Icc] at hβ'
            refine ⟨α - β', Finset.mem_Icc.2 (by omega), by omega⟩
          · intro _ _
            rfl
        have hnat :
            (∑ β ∈ Finset.Icc (γ + 1) (α - k),
              orderedStirling (α - β) k * Nat.choose (α - γ) (α - β)) =
              orderedStirling (α - γ) (k + 1) := by
          rw [hbij, ← orderedStirling_succ_eq_sum' (by omega : k + 1 ≤ α - γ)]
        exact_mod_cast hnat
      have hfactor :
          (∑ β ∈ Finset.Icc (γ + 1) (α - k), f β γ) =
            ((∑ β ∈ Finset.Icc (γ + 1) (α - k),
              (orderedStirling (α - β) k : ℝ) * (Nat.choose (α - γ) (α - β) : ℝ)) *
              r ^ (α - γ)) • kmBlock ι α γ := by
        simp only [f]
        rw [← Finset.sum_smul, ← Finset.sum_mul]
      rw [hfactor, hstirling]

/-- Nilpotency of the Neumann step matrix: `pmdhNeumannStep ι p q ^ Fintype.card ι = 0`. -/
theorem pmdhNeumannStep_pow_card_eq_zero (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    pmdhNeumannStep ι p q ^ Fintype.card ι = 0 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hzero | hpos
  · rw [hzero, pow_zero]
    have hempty : IsEmpty (NonemptySubset ι) := by
      refine ⟨fun J ↦ ?_⟩
      have hposJ : 0 < J.1.card := J.card_pos
      have hleJ : J.1.card ≤ Fintype.card ι := J.card_le
      omega
    exact Subsingleton.elim 1 0
  · rw [pmdhNeumannStep_pow_eq ι p q (Fintype.card ι) hpos]
    rw [Finset.Icc_eq_empty (Nat.not_succ_le_self _), Finset.sum_empty]

/-! ### Explicit PMDH Matrix Inverse and Unbiased Estimator Recovery -/

/-- Explicit inverse `M⁻¹` of the PMDH expectation matrix when `q ≠ p`. -/
@[expose]
def pmdhInvMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    Matrix (NonemptySubset ι) (NonemptySubset ι) ℝ :=
  ∑ α ∈ Finset.Icc 1 (Fintype.card ι),
    (q - p)⁻¹ ^ α • ∑ β ∈ Finset.Icc 1 α, (-p) ^ (α - β) • kmBlock ι α β

/-- Defining block-sum formula for `pmdhInvMatrix`. -/
theorem pmdhInvMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    pmdhInvMatrix ι p q =
      ∑ α ∈ Finset.Icc 1 (Fintype.card ι),
        (q - p)⁻¹ ^ α • ∑ β ∈ Finset.Icc 1 α, (-p) ^ (α - β) • kmBlock ι α β :=
  rfl

@[simp]
theorem pmdhInvMatrix_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ)
    (J S : NonemptySubset ι) :
    pmdhInvMatrix ι p q J S =
      if S.1 ⊆ J.1 then (q - p)⁻¹ ^ J.1.card * (-p) ^ (J.1.card - S.1.card) else 0 := by
  rw [pmdhInvMatrix, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kmBlock_apply]
  by_cases hSJ : S.1 ⊆ J.1
  · rw [ite_eq_left hSJ]
    have hα : J.1.card ∈ Finset.Icc 1 (Fintype.card ι) :=
      Finset.mem_Icc.2 ⟨J.card_pos, J.card_le⟩
    have hβ : S.1.card ∈ Finset.Icc 1 J.1.card :=
      Finset.mem_Icc.2 ⟨S.card_pos, Finset.card_le_card hSJ⟩
    rw [Finset.sum_eq_single J.1.card]
    · rw [Finset.sum_eq_single S.1.card]
      · simp [hSJ]
      · intro β _ hne
        have hcond : ¬ (J.1.card = J.1.card ∧ S.1.card = β ∧ S.1 ⊆ J.1) :=
          fun h ↦ hne h.2.1.symm
        rw [ite_eq_right hcond, mul_zero]
      · intro hnot
        exact absurd hβ hnot
    · intro α _ hne
      have hzero :
          (∑ β ∈ Finset.Icc 1 α,
            (-p) ^ (α - β) * if J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1 then (1 : ℝ) else 0) =
            0 := by
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        have hcond : ¬ (J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1) :=
          fun h ↦ hne h.1.symm
        rw [ite_eq_right hcond, mul_zero]
      rw [hzero, mul_zero]
    · intro hnot
      exact absurd hα hnot
  · rw [ite_eq_right hSJ]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hzero :
        (∑ β ∈ Finset.Icc 1 α,
          (-p) ^ (α - β) * if J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1 then (1 : ℝ) else 0) =
          0 := by
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have hcond : ¬ (J.1.card = α ∧ S.1.card = β ∧ S.1 ⊆ J.1) :=
        fun h ↦ hSJ h.2.2
      rw [ite_eq_right hcond, mul_zero]
    rw [hzero, mul_zero]

theorem pmdhInvMatrix_apply_of_subset (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ)
    {J S : NonemptySubset ι} (hSJ : S.1 ⊆ J.1) :
    pmdhInvMatrix ι p q J S = (q - p)⁻¹ ^ J.1.card * (-p) ^ (J.1.card - S.1.card) :=
  (pmdhInvMatrix_apply ι p q J S).trans (ite_eq_left hSJ)

theorem pmdhInvMatrix_apply_of_not_subset (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ)
    {J S : NonemptySubset ι} (hSJ : ¬ S.1 ⊆ J.1) :
    pmdhInvMatrix ι p q J S = 0 :=
  (pmdhInvMatrix_apply ι p q J S).trans (ite_eq_right hSJ)

private def pmdhDiagonalInv (ι : Type*) [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    Matrix (NonemptySubset ι) (NonemptySubset ι) ℝ :=
  ∑ α ∈ Finset.Icc 1 (Fintype.card ι), (q - p)⁻¹ ^ α • kmBlock ι α α

private lemma Icc_one_eq_insert_self {α : ℕ} (hα : 1 ≤ α) :
    Finset.Icc 1 α = insert α (Finset.Icc 1 (α - 1)) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma self_notMem_Icc_one_sub (α : ℕ) : α ∉ Finset.Icc 1 (α - 1) := by
  simp only [Finset.mem_Icc, not_and, not_le]
  omega

private lemma pmdhDiagonalInv_mul_pmdhMatrix (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (hqp : q ≠ p) :
    pmdhDiagonalInv ι p q * pmdhMatrix ι p q = 1 + pmdhNeumannStep ι p q := by
  let D := Fintype.card ι
  have hsub : q - p ≠ 0 := sub_ne_zero.2 hqp
  rw [pmdhDiagonalInv, pmdhMatrix]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcollapse :
      (∑ α' ∈ Finset.Icc 1 D, ∑ α ∈ Finset.Icc 1 D, ∑ β ∈ Finset.Icc 1 α,
        ((q - p)⁻¹ ^ α' * (p ^ (α - β) * (q - p) ^ β)) •
          (kmBlock ι α' α' * kmBlock ι α β)) =
        ∑ α ∈ Finset.Icc 1 D, ∑ β ∈ Finset.Icc 1 α,
          (p / (q - p)) ^ (α - β) • kmBlock ι α β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hβα : β ≤ α := (Finset.mem_Icc.1 hβ).2
      rw [kmBlock_mul_kmBlock ι α α β hβα (le_refl α), Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one, one_smul]
      have hpow : (q - p)⁻¹ ^ α * (p ^ (α - β) * (q - p) ^ β) = (p / (q - p)) ^ (α - β) := by
        have hinvpow : (q - p)⁻¹ ^ α = (q - p)⁻¹ ^ (α - β) * (q - p)⁻¹ ^ β := by
          rw [← pow_add, Nat.sub_add_cancel hβα]
        rw [hinvpow, div_eq_mul_inv, mul_pow]
        calc
          (q - p)⁻¹ ^ (α - β) * (q - p)⁻¹ ^ β * (p ^ (α - β) * (q - p) ^ β)
              = (p ^ (α - β) * (q - p)⁻¹ ^ (α - β)) * ((q - p)⁻¹ * (q - p)) ^ β := by
                rw [mul_pow]
                ring
          _ = p ^ (α - β) * (q - p)⁻¹ ^ (α - β) := by
                rw [inv_mul_cancel₀ hsub, one_pow, mul_one]
      rw [hpow]
    · intro α' _ hne
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [kmBlock_mul_eq_zero_of_ne ι α' α' α β hne, smul_zero]
    · intro hnot
      exact absurd hα hnot
  rw [hcollapse]
  have hdiagSplit :
      (∑ α ∈ Finset.Icc 1 D, ∑ β ∈ Finset.Icc 1 α,
        (p / (q - p)) ^ (α - β) • kmBlock ι α β) =
        (∑ α ∈ Finset.Icc 1 D, kmBlock ι α α) +
          ∑ α ∈ Finset.Icc 1 D, ∑ β ∈ Finset.Icc 1 (α - 1),
            (p / (q - p)) ^ (α - β) • kmBlock ι α β := by
    have hinner : ∀ α ∈ Finset.Icc 1 D,
        (∑ β ∈ Finset.Icc 1 α, (p / (q - p)) ^ (α - β) • kmBlock ι α β) =
          kmBlock ι α α + ∑ β ∈ Finset.Icc 1 (α - 1),
            (p / (q - p)) ^ (α - β) • kmBlock ι α β := by
      intro α hα
      rw [Icc_one_eq_insert_self (Finset.mem_Icc.1 hα).1,
        Finset.sum_insert (self_notMem_Icc_one_sub α), Nat.sub_self, pow_zero, one_smul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hshift :
      (∑ α ∈ Finset.Icc 1 D, ∑ β ∈ Finset.Icc 1 (α - 1),
        (p / (q - p)) ^ (α - β) • kmBlock ι α β) = pmdhNeumannStep ι p q := by
    rw [pmdhNeumannStep]
    rcases Nat.eq_zero_or_pos D with hD0 | hDpos
    · simp [D, hD0]
    · have hIcc1 : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc1, Finset.sum_insert (by simp)]
      simp [D]
  rw [hdiagSplit, sum_kmBlock_diag, hshift]

private lemma neumannSeries_mul_pmdhDiagonalInv (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (hqp : q ≠ p) :
    (∑ k ∈ Finset.range (Fintype.card ι + 1), (-1 : ℝ) ^ k • pmdhNeumannStep ι p q ^ k) *
      pmdhDiagonalInv ι p q = pmdhInvMatrix ι p q := by
  let D := Fintype.card ι
  let r := p / (q - p)
  have hsub : q - p ≠ 0 := sub_ne_zero.2 hqp
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_smul, one_mul, add_mul, Finset.sum_mul]
  have hrange :
      (∑ k ∈ Finset.range D,
        ((-1 : ℝ) ^ (k + 1) • pmdhNeumannStep ι p q ^ (k + 1)) * pmdhDiagonalInv ι p q) =
        ∑ k ∈ Finset.Icc 1 D,
          ((-1 : ℝ) ^ k • pmdhNeumannStep ι p q ^ k) * pmdhDiagonalInv ι p q := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.2 (by omega)
    · intro k₁ _ k₂ _ hEq
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.2 (by omega), Nat.sub_add_cancel hk.1⟩
    · intro _ _
      rfl
  rw [hrange]
  have hterm : ∀ k ∈ Finset.Icc 1 D,
      ((-1 : ℝ) ^ k • pmdhNeumannStep ι p q ^ k) * pmdhDiagonalInv ι p q =
        ∑ α ∈ Finset.Icc (k + 1) D, ∑ β ∈ Finset.Icc 1 (α - k),
          ((-1 : ℝ) ^ k * (orderedStirling (α - β) k : ℝ) *
            (q - p)⁻¹ ^ α * p ^ (α - β)) • kmBlock ι α β := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    rw [pmdhNeumannStep_pow_eq ι p q k hk1, pmdhDiagonalInv]
    simp_rw [Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
    have hαD : α ≤ D := (Finset.mem_Icc.1 hα).2
    have hβ1 : 1 ≤ β := (Finset.mem_Icc.1 hβ).1
    have hβα : β ≤ α := by
      have := (Finset.mem_Icc.1 hβ).2
      omega
    have hβmem : β ∈ Finset.Icc 1 D := Finset.mem_Icc.2 ⟨hβ1, le_trans hβα hαD⟩
    rw [Finset.sum_eq_single β]
    · rw [kmBlock_mul_kmBlock ι α β β (le_refl β) hβα, Nat.choose_self,
        Nat.cast_one, one_smul]
      have hpow : r ^ (α - β) * (q - p)⁻¹ ^ β = (q - p)⁻¹ ^ α * p ^ (α - β) := by
        have hinvpow : (q - p)⁻¹ ^ α = (q - p)⁻¹ ^ (α - β) * (q - p)⁻¹ ^ β := by
          rw [← pow_add, Nat.sub_add_cancel hβα]
        dsimp only [r]
        rw [hinvpow, div_eq_mul_inv, mul_pow]
        ring
      congr 1
      calc
        (-1 : ℝ) ^ k * ((orderedStirling (α - β) k : ℝ) *
            (p / (q - p)) ^ (α - β) * (q - p)⁻¹ ^ β)
            = (-1 : ℝ) ^ k * (orderedStirling (α - β) k : ℝ) *
                (r ^ (α - β) * (q - p)⁻¹ ^ β) := by
              dsimp only [r]
              ring
        _ = (-1 : ℝ) ^ k * (orderedStirling (α - β) k : ℝ) *
                ((q - p)⁻¹ ^ α * p ^ (α - β)) := by
              rw [hpow]
        _ = (-1 : ℝ) ^ k * (orderedStirling (α - β) k : ℝ) *
                (q - p)⁻¹ ^ α * p ^ (α - β) := by
              ring
    · intro α' _ hne
      rw [kmBlock_mul_eq_zero_of_ne ι α β α' α' hne.symm, smul_zero]
    · intro hnot
      exact absurd hβmem hnot
  rw [Finset.sum_congr rfl hterm]
  let I := Finset.Icc 1 D
  let g : ℕ → ℕ → ℕ → Matrix (NonemptySubset ι) (NonemptySubset ι) ℝ := fun k α β ↦
    ((-1 : ℝ) ^ k * (orderedStirling (α - β) k : ℝ) *
      (q - p)⁻¹ ^ α * p ^ (α - β)) • kmBlock ι α β
  have hL :
      (∑ k ∈ Finset.Icc 1 D, ∑ α ∈ Finset.Icc (k + 1) D, ∑ β ∈ Finset.Icc 1 (α - k), g k α β) =
        ∑ k ∈ I, ∑ α ∈ I, ∑ β ∈ I, if k + β ≤ α then g k α β else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hαsum :
        (∑ α ∈ Finset.Icc (k + 1) D, ∑ β ∈ Finset.Icc 1 (α - k), g k α β) =
          ∑ α ∈ I, if k + 1 ≤ α then ∑ β ∈ Finset.Icc 1 (α - k), g k α β else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext α; simp only [I, Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    rw [hαsum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαD : α ≤ D := (Finset.mem_Icc.1 hα).2
    by_cases hkα : k + 1 ≤ α
    · rw [ite_eq_left hkα, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext β; simp only [I, Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    · rw [ite_eq_right hkα]
      exact (Finset.sum_eq_zero fun β hβ ↦
        ite_eq_right (by have := (Finset.mem_Icc.1 hβ).1; omega)).symm
  have hR :
      (∑ α ∈ Finset.Icc 1 D, ∑ β ∈ Finset.Icc 1 (α - 1), ∑ k ∈ Finset.Icc 1 (α - β), g k α β) =
        ∑ α ∈ I, ∑ β ∈ I, ∑ k ∈ I, if k + β ≤ α then g k α β else 0 := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαD : α ≤ D := (Finset.mem_Icc.1 hα).2
    have hβsum :
        (∑ β ∈ Finset.Icc 1 (α - 1), ∑ k ∈ Finset.Icc 1 (α - β), g k α β) =
          ∑ β ∈ I, if β ≤ α - 1 then ∑ k ∈ Finset.Icc 1 (α - β), g k α β else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext β; simp only [I, Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    rw [hβsum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβ1 : 1 ≤ β := (Finset.mem_Icc.1 hβ).1
    by_cases hβα : β ≤ α - 1
    · rw [ite_eq_left hβα, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp only [I, Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    · rw [ite_eq_right hβα]
      exact (Finset.sum_eq_zero fun k hk ↦
        ite_eq_right (by have := (Finset.mem_Icc.1 hk).1; omega)).symm
  have hswap :
      (∑ k ∈ Finset.Icc 1 D, ∑ α ∈ Finset.Icc (k + 1) D, ∑ β ∈ Finset.Icc 1 (α - k), g k α β) =
        ∑ α ∈ Finset.Icc 1 D, ∑ β ∈ Finset.Icc 1 (α - 1), ∑ k ∈ Finset.Icc 1 (α - β), g k α β := by
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
  rw [hswap]
  have halt :
      (∑ α ∈ Finset.Icc 1 D, ∑ β ∈ Finset.Icc 1 (α - 1), ∑ k ∈ Finset.Icc 1 (α - β), g k α β) =
        ∑ α ∈ Finset.Icc 1 D, (q - p)⁻¹ ^ α •
          ∑ β ∈ Finset.Icc 1 (α - 1), (-p) ^ (α - β) • kmBlock ι α β := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα1 : 1 ≤ α := (Finset.mem_Icc.1 hα).1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβle : β ≤ α - 1 := (Finset.mem_Icc.1 hβ).2
    have hδ : 1 ≤ α - β := by omega
    have hfactor :
        (∑ k ∈ Finset.Icc 1 (α - β), g k α β) =
          ((∑ k ∈ Finset.Icc 1 (α - β), (-1 : ℝ) ^ k * (orderedStirling (α - β) k : ℝ)) *
            (q - p)⁻¹ ^ α * p ^ (α - β)) • kmBlock ι α β := by
      simp only [g]
      rw [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hfactor, altSum_orderedStirling (α - β) hδ, smul_smul]
    congr 1
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  rw [halt, add_comm]
  calc
    pmdhDiagonalInv ι p q +
        ∑ α ∈ Finset.Icc 1 D, (q - p)⁻¹ ^ α •
          ∑ β ∈ Finset.Icc 1 (α - 1), (-p) ^ (α - β) • kmBlock ι α β
        = ∑ α ∈ Finset.Icc 1 D,
            ((q - p)⁻¹ ^ α • kmBlock ι α α +
              (q - p)⁻¹ ^ α • ∑ β ∈ Finset.Icc 1 (α - 1), (-p) ^ (α - β) • kmBlock ι α β) := by
          rw [pmdhDiagonalInv, Finset.sum_add_distrib]
    _ = pmdhInvMatrix ι p q := by
          rw [pmdhInvMatrix]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [← smul_add]
          congr 1
          rw [Icc_one_eq_insert_self (Finset.mem_Icc.1 hα).1,
            Finset.sum_insert (self_notMem_Icc_one_sub α), Nat.sub_self, pow_zero, one_smul]

private lemma matrix_neumannSeries_mul_one_add {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (D : ℕ) (hX : X ^ D = 0) :
    (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k • X ^ k) * (1 + X) = 1 := by
  have h1 :
      (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k • X ^ k) * (1 + X) =
        (∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k • X ^ k) +
          ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k • X ^ (k + 1) := by
    rw [mul_add, mul_one, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Matrix.smul_mul, ← pow_succ]
  rw [h1, Finset.sum_range_succ' (fun k ↦ (-1 : ℝ) ^ k • X ^ k) D,
    Finset.sum_range_succ (fun k ↦ (-1 : ℝ) ^ k • X ^ (k + 1)) D]
  have hcancel :
      (∑ k ∈ Finset.range D, (-1 : ℝ) ^ (k + 1) • X ^ (k + 1)) +
        (∑ k ∈ Finset.range D, (-1 : ℝ) ^ k • X ^ (k + 1)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← add_smul, pow_succ]
    simp
  have hXD1 : X ^ (D + 1) = 0 := by rw [pow_succ, hX, Matrix.zero_mul]
  rw [hXD1, smul_zero, add_zero, pow_zero, one_smul]
  calc
    (∑ k ∈ Finset.range D, (-1 : ℝ) ^ (k + 1) • X ^ (k + 1)) + 1 +
        ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k • X ^ (k + 1)
        = ((∑ k ∈ Finset.range D, (-1 : ℝ) ^ (k + 1) • X ^ (k + 1)) +
            ∑ k ∈ Finset.range D, (-1 : ℝ) ^ k • X ^ (k + 1)) + 1 := by abel
    _ = 0 + 1 := by rw [hcancel]
    _ = 1 := zero_add 1

/-- Left inverse property for the PMDH matrix: `pmdhInvMatrix ι p q * pmdhMatrix ι p q = 1`
whenever `q ≠ p`. -/
theorem pmdhInvMatrix_mul_pmdhMatrix (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (hqp : q ≠ p) :
    pmdhInvMatrix ι p q * pmdhMatrix ι p q = 1 := by
  rw [← neumannSeries_mul_pmdhDiagonalInv ι p q hqp, Matrix.mul_assoc,
    pmdhDiagonalInv_mul_pmdhMatrix ι p q hqp]
  exact matrix_neumannSeries_mul_one_add (pmdhNeumannStep ι p q) (Fintype.card ι)
    (pmdhNeumannStep_pow_card_eq_zero ι p q)

/-- Right inverse property for the PMDH matrix: `pmdhMatrix ι p q * pmdhInvMatrix ι p q = 1`
whenever `q ≠ p`. -/
theorem pmdhMatrix_mul_pmdhInvMatrix (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (hqp : q ≠ p) :
    pmdhMatrix ι p q * pmdhInvMatrix ι p q = 1 :=
  mul_eq_one_comm.2 (pmdhInvMatrix_mul_pmdhMatrix ι p q hqp)

/-- Invertibility of `pmdhMatrix ι p q` whenever `q ≠ p`. -/
theorem isUnit_pmdhMatrix (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (hqp : q ≠ p) :
    IsUnit (pmdhMatrix ι p q) :=
  isUnit_iff_exists_inv.2 ⟨pmdhInvMatrix ι p q, pmdhMatrix_mul_pmdhInvMatrix ι p q hqp⟩

/-- Matrix inverse equality `(pmdhMatrix ι p q)⁻¹ = pmdhInvMatrix ι p q` whenever `q ≠ p`. -/
theorem inv_pmdhMatrix (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (hqp : q ≠ p) :
    (pmdhMatrix ι p q)⁻¹ = pmdhInvMatrix ι p q :=
  Matrix.inv_eq_right_inv (pmdhMatrix_mul_pmdhInvMatrix ι p q hqp)

/-- Unbiased recovery of the ground-truth co-occurrence vector from the expected PMDH vector:
for `q ≠ p`, `M⁻¹ *ᵥ (E[C] - N • P) = T`. -/
theorem pmdh_inv_mulVec_exp {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (p q : ℝ) (hqp : q ≠ p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pmdhInvMatrix ι p q *ᵥ
      ((fun J : NonemptySubset ι ↦
        ∫ ω, cooccCount J.1 ω ∂pmdhMeasure B p q hp0 hp1 hq0 hq1) -
        (N : ℝ) • pmdhBaselineVec ι p) =
      fun S ↦ (trueCoocc B S.1 : ℝ) := by
  rw [← pmdh_exp_vec_eq' B p q hp0 hp1 hq0 hq1, add_sub_cancel_right, Matrix.mulVec_mulVec,
    pmdhInvMatrix_mul_pmdhMatrix ι p q hqp, Matrix.one_mulVec]

/-! ### Sherman–Morrison Rank-One Constraint Update -/

private lemma onesMatrix_mul_mul_onesMatrix {n : Type*} [Fintype n]
    (X : Matrix n n ℝ) :
    Matrix.of (fun _ _ ↦ (1 : ℝ)) * X * Matrix.of (fun _ _ ↦ (1 : ℝ)) =
      (∑ i, ∑ j, X i j) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext i l
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]

/-- Right-inverse identity for the Sherman–Morrison rank-one update `M + b • J`, where `J` is the
all-ones matrix. -/
theorem sherman_morrison_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (M MInv : Matrix n n ℝ) (b : ℝ)
    (hMMInv : M * MInv = 1)
    (hdenom : 1 + b * (∑ i, ∑ j, MInv i j) ≠ 0) :
    (M + b • Matrix.of (fun _ _ ↦ (1 : ℝ))) *
      (MInv - (b / (1 + b * (∑ i, ∑ j, MInv i j))) •
        (MInv * Matrix.of (fun _ _ ↦ (1 : ℝ)) * MInv)) = 1 := by
  let J₁ : Matrix n n ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  let s : ℝ := ∑ i, ∑ j, MInv i j
  let c : ℝ := b / (1 + b * s)
  have hs : 1 + b * s ≠ 0 := hdenom
  have hc : b - c - b * (c * s) = 0 := by
    dsimp [c]
    field_simp
    ring
  have hT2 : M * (c • (MInv * J₁ * MInv)) = c • (J₁ * MInv) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMMInv, Matrix.one_mul]
  have hT4 : (b • J₁) * (c • (MInv * J₁ * MInv)) = (b * c * s) • (J₁ * MInv) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc J₁ MInv J₁, onesMatrix_mul_mul_onesMatrix MInv, Matrix.smul_mul,
      smul_smul]
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hMMInv, hT2, Matrix.smul_mul, hT4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((J₁ * MInv) i j) * hc

/-- Left-inverse identity for the Sherman–Morrison rank-one update `M + b • J`, where `J` is the
all-ones matrix. -/
theorem sherman_morrison_left_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (M MInv : Matrix n n ℝ) (b : ℝ)
    (hMInvM : MInv * M = 1)
    (hdenom : 1 + b * (∑ i, ∑ j, MInv i j) ≠ 0) :
    (MInv - (b / (1 + b * (∑ i, ∑ j, MInv i j))) •
      (MInv * Matrix.of (fun _ _ ↦ (1 : ℝ)) * MInv)) *
      (M + b • Matrix.of (fun _ _ ↦ (1 : ℝ))) = 1 := by
  let J₁ : Matrix n n ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  let s : ℝ := ∑ i, ∑ j, MInv i j
  let c : ℝ := b / (1 + b * s)
  have hs : 1 + b * s ≠ 0 := hdenom
  have hc : b - c - b * (c * s) = 0 := by
    dsimp [c]
    field_simp
    ring
  have hT2 : (c • (MInv * J₁ * MInv)) * M = c • (MInv * J₁) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, hMInvM, Matrix.mul_one]
  have hT4 : (c • (MInv * J₁ * MInv)) * (b • J₁) = (b * c * s) • (MInv * J₁) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc J₁ MInv J₁, onesMatrix_mul_mul_onesMatrix MInv, Matrix.mul_smul,
      smul_smul, mul_comm c b]
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hMInvM, Matrix.mul_smul, hT2, hT4]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((MInv * J₁) i j) * hc

/-- Sherman–Morrison formula for the matrix inverse `(M + b • J)⁻¹` when `M * MInv = 1` and
`1 + b * ∑ i, ∑ j, MInv i j ≠ 0`. -/
theorem sherman_morrison_inv {n : Type*} [Fintype n] [DecidableEq n]
    (M MInv : Matrix n n ℝ) (b : ℝ)
    (hMMInv : M * MInv = 1)
    (hdenom : 1 + b * (∑ i, ∑ j, MInv i j) ≠ 0) :
    (M + b • Matrix.of (fun _ _ ↦ (1 : ℝ)))⁻¹ =
      MInv - (b / (1 + b * (∑ i, ∑ j, MInv i j))) •
        (MInv * Matrix.of (fun _ _ ↦ (1 : ℝ)) * MInv) :=
  Matrix.inv_eq_right_inv (sherman_morrison_mul_eq_one M MInv b hMMInv hdenom)

/-- Specialization of the Sherman–Morrison inverse formula to the PMDH matrix `pmdhMatrix ι p q`
augmented with a rank-one linear constraint `b • J`. -/
theorem pmdhMatrix_sherman_morrison (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p q b : ℝ) (hqp : q ≠ p)
    (hdenom : 1 + b * (∑ J, ∑ S, pmdhInvMatrix ι p q J S) ≠ 0) :
    (pmdhMatrix ι p q + b • Matrix.of (fun _ _ ↦ (1 : ℝ)))⁻¹ =
      pmdhInvMatrix ι p q - (b / (1 + b * (∑ J, ∑ S, pmdhInvMatrix ι p q J S))) •
        (pmdhInvMatrix ι p q * Matrix.of (fun _ _ ↦ (1 : ℝ)) * pmdhInvMatrix ι p q) :=
  sherman_morrison_inv (pmdhMatrix ι p q) (pmdhInvMatrix ι p q) b
    (pmdhMatrix_mul_pmdhInvMatrix ι p q hqp) hdenom

/-! ### Concrete Three-Column Verification (`Fin 3`) -/

/-- Three-column subset incidence block identity: `kmBlock (Fin 3) 3 2 * kmBlock (Fin 3) 2 1 =
(2 : ℝ) • kmBlock (Fin 3) 3 1`. -/
theorem fin3_kmBlock_32_mul_21 :
    kmBlock (Fin 3) 3 2 * kmBlock (Fin 3) 2 1 = (2 : ℝ) • kmBlock (Fin 3) 3 1 := by
  rw [kmBlock_mul_kmBlock (Fin 3) 3 2 1 (by decide) (by decide)]
  norm_num

/-- Explicit six-block expansion of `pmdhMatrix (Fin 3) p q` for three columns. -/
theorem fin3_pmdhMatrix_eq (p q : ℝ) :
    pmdhMatrix (Fin 3) p q =
      (q - p) • kmBlock (Fin 3) 1 1 +
        (p * (q - p)) • kmBlock (Fin 3) 2 1 +
        (q - p) ^ 2 • kmBlock (Fin 3) 2 2 +
        (p ^ 2 * (q - p)) • kmBlock (Fin 3) 3 1 +
        (p * (q - p) ^ 2) • kmBlock (Fin 3) 3 2 +
        (q - p) ^ 3 • kmBlock (Fin 3) 3 3 := by
  rw [pmdhMatrix_def, Fintype.card_fin]
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [hIcc1, hIcc2, hIcc3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceEqDiff,
    Nat.sub_self, Nat.reduceSub, pow_zero, pow_one, one_mul]
  abel_nf

/-- Explicit six-block expansion of `pmdhInvMatrix (Fin 3) p q` for three columns. -/
theorem fin3_pmdhInvMatrix_eq (p q : ℝ) :
    pmdhInvMatrix (Fin 3) p q =
      (q - p)⁻¹ ^ 3 •
        ((q - p) ^ 2 • kmBlock (Fin 3) 1 1 +
          (-p * (q - p)) • kmBlock (Fin 3) 2 1 +
          (q - p) • kmBlock (Fin 3) 2 2 +
          p ^ 2 • kmBlock (Fin 3) 3 1 +
          (-p) • kmBlock (Fin 3) 3 2 +
          kmBlock (Fin 3) 3 3) := by
  rw [pmdhInvMatrix_def, Fintype.card_fin]
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [hIcc1, hIcc2, hIcc3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceEqDiff,
    Nat.sub_self, Nat.reduceSub, pow_zero, pow_one, mul_one, smul_add, smul_smul]
  have h1 : (q - p)⁻¹ • kmBlock (Fin 3) 1 1 =
      ((q - p)⁻¹ ^ 3 * (q - p) ^ 2) • kmBlock (Fin 3) 1 1 := by
    congr 1
    by_cases h : q - p = 0
    · simp [h]
    · field_simp
  have h2 : ((q - p)⁻¹ ^ 2 * -p) • kmBlock (Fin 3) 2 1 =
      ((q - p)⁻¹ ^ 3 * (-p * (q - p))) • kmBlock (Fin 3) 2 1 := by
    congr 1
    by_cases h : q - p = 0
    · simp [h]
    · field_simp
  have h3 : (q - p)⁻¹ ^ 2 • kmBlock (Fin 3) 2 2 =
      ((q - p)⁻¹ ^ 3 * (q - p)) • kmBlock (Fin 3) 2 2 := by
    congr 1
    by_cases h : q - p = 0
    · simp [h]
    · field_simp
  have h4 : ((q - p)⁻¹ ^ 3 * (-p) ^ 2) • kmBlock (Fin 3) 3 1 =
      ((q - p)⁻¹ ^ 3 * p ^ 2) • kmBlock (Fin 3) 3 1 := by
    congr 1
    ring
  rw [h1, h2, h3, h4]
  abel_nf

/-- Explicit `(3, 1)` block cancellation in the product `pmdhMatrix (Fin 3) p q *
pmdhInvMatrix (Fin 3) p q` for `q ≠ p`. -/
theorem fin3_block31_cancellation (p q : ℝ) (hqp : q ≠ p) :
    ((p ^ 2 * (q - p)) • kmBlock (Fin 3) 3 1) * ((q - p)⁻¹ • kmBlock (Fin 3) 1 1) +
      ((p * (q - p) ^ 2) • kmBlock (Fin 3) 3 2) *
        ((-p * (q - p)⁻¹ ^ 2) • kmBlock (Fin 3) 2 1) +
      ((q - p) ^ 3 • kmBlock (Fin 3) 3 3) * ((p ^ 2 * (q - p)⁻¹ ^ 3) • kmBlock (Fin 3) 3 1) =
      0 := by
  have hsub : q - p ≠ 0 := sub_ne_zero.2 hqp
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h31_11 : kmBlock (Fin 3) 3 1 * kmBlock (Fin 3) 1 1 = kmBlock (Fin 3) 3 1 := by
    rw [kmBlock_mul_kmBlock (Fin 3) 3 1 1 (le_refl 1) (by decide)]
    simp
  have h33_31 : kmBlock (Fin 3) 3 3 * kmBlock (Fin 3) 3 1 = kmBlock (Fin 3) 3 1 := by
    rw [kmBlock_mul_kmBlock (Fin 3) 3 3 1 (by decide) (le_refl 3)]
    simp
  rw [h31_11, fin3_kmBlock_32_mul_21, h33_31, smul_smul, ← add_smul, ← add_smul]
  have hcoeff :
      (q - p)⁻¹ * (p ^ 2 * (q - p)) + -p * (q - p)⁻¹ ^ 2 * (p * (q - p) ^ 2) * 2 +
        p ^ 2 * (q - p)⁻¹ ^ 3 * (q - p) ^ 3 = 0 := by
    field_simp
    ring
  rw [hcoeff, zero_smul]

/-- Explicit right-inverse verification on `Fin 3`:
`pmdhMatrix (Fin 3) p q * pmdhInvMatrix (Fin 3) p q = 1` for `q ≠ p`. -/
theorem fin3_pmdhMatrix_mul_pmdhInvMatrix (p q : ℝ) (hqp : q ≠ p) :
    pmdhMatrix (Fin 3) p q * pmdhInvMatrix (Fin 3) p q = 1 :=
  pmdhMatrix_mul_pmdhInvMatrix (Fin 3) p q hqp

/-- Explicit left-inverse verification on `Fin 3`:
`pmdhInvMatrix (Fin 3) p q * pmdhMatrix (Fin 3) p q = 1` for `q ≠ p`. -/
theorem fin3_pmdhInvMatrix_mul_pmdhMatrix (p q : ℝ) (hqp : q ≠ p) :
    pmdhInvMatrix (Fin 3) p q * pmdhMatrix (Fin 3) p q = 1 :=
  pmdhInvMatrix_mul_pmdhMatrix (Fin 3) p q hqp

/-- Explicit matrix inverse formula on `Fin 3`:
`(pmdhMatrix (Fin 3) p q)⁻¹ = pmdhInvMatrix (Fin 3) p q` for `q ≠ p`. -/
theorem fin3_inv_pmdhMatrix (p q : ℝ) (hqp : q ≠ p) :
    (pmdhMatrix (Fin 3) p q)⁻¹ = pmdhInvMatrix (Fin 3) p q :=
  inv_pmdhMatrix (Fin 3) p q hqp

/-- Concrete numerical verification on `Fin 3` at `p = 1 / 4` and `q = 3 / 4`. -/
theorem fin3_pmdhMatrix_numeric_example :
    pmdhMatrix (Fin 3) (1 / 4) (3 / 4) * pmdhInvMatrix (Fin 3) (1 / 4) (3 / 4) = 1 ∧
      pmdhInvMatrix (Fin 3) (1 / 4) (3 / 4) * pmdhMatrix (Fin 3) (1 / 4) (3 / 4) = 1 :=
  ⟨fin3_pmdhMatrix_mul_pmdhInvMatrix (1 / 4) (3 / 4) (by norm_num),
    fin3_pmdhInvMatrix_mul_pmdhMatrix (1 / 4) (3 / 4) (by norm_num)⟩

end Papers.arxiv_2205_11121
