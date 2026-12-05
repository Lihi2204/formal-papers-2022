module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "A globally
   convergent method to accelerate large-scale optimization using on-the-fly model
   hyperreduction: application to shape optimization", arXiv:2206.09942,
   https://arxiv.org/abs/2206.09942, DOI: https://doi.org/10.1016/j.jcp.2023.112082. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09942.HyperreductionDefs

/-!
# EQP Training Constraints and Reduced Mesh Motion

This module formalizes the optimization-aware EQP training constraint sets, simplified
residual constraints (Remark 8), feasibility and linear program properties (Remark 9), and
the reduced linear-elasticity mesh motion operator for shape optimization (Section 3.4) from
Wen and Zahr (`arXiv:2206.09942`), under standard Lean axioms.

## Main Definitions and Results

1. **EQP constraint sets**: `eqpNonnegSet`, `eqpVolSet`, `eqpPrimalResSet`,
   `eqpAdjointResSet`, `eqpGradSet`, `eqpQoISet`, and `eqpSensResSet`.
2. **Simplified residual constraints & feasibility**: `mem_eqpPrimalResSet_iff_of_zero`,
   `mem_eqpAdjointResSet_iff_of_zero`, `mem_eqpSensResSet_iff_of_zero`,
   `eqp_lp_feasible`, `eqp_lp_sum_le_card`, and `ne_zero_of_mem_eqpVolSet`.
3. **Reduced linear-elasticity mesh motion**: `fullMeshElemMatrix`, `reducedMeshElemMatrix`,
   and `reducedMeshElemMatrix_eq_fullMeshElemMatrix_of_mem_range`.
-/

public section

namespace Papers.arxiv_2206_09942

/-! ## 1. EQP Constraint Sets and Feasibility -/

section EQPConstraints

/-- Nonnegativity constraint set for EQP element weights. -/
def eqpNonnegSet {Ne : ℕ} : Set (Fin Ne → ℝ) :=
  {ρ | ∀ e, 0 ≤ ρ e}

/-- Membership characterization for `eqpNonnegSet`. -/
@[simp]
theorem mem_eqpNonnegSet_iff {Ne : ℕ} {ρ : Fin Ne → ℝ} :
    ρ ∈ eqpNonnegSet ↔ ∀ e, 0 ≤ ρ e := by
  rfl

/-- Domain volume accuracy constraint set for EQP element weights. -/
def eqpVolSet {Ne : ℕ} (vol : ℝ) (volElem : Fin Ne → ℝ) (δ : ℝ) : Set (Fin Ne → ℝ) :=
  {ρ | |vol - ∑ e, ρ e * volElem e| ≤ δ}

/-- Membership characterization for `eqpVolSet`. -/
@[simp]
theorem mem_eqpVolSet_iff {Ne : ℕ} {vol : ℝ} {volElem : Fin Ne → ℝ} {δ : ℝ}
    {ρ : Fin Ne → ℝ} :
    ρ ∈ eqpVolSet vol volElem δ ↔ |vol - ∑ e, ρ e * volElem e| ≤ δ := by
  rfl

/-- Primal residual manifold accuracy constraint set for EQP weights. -/
def eqpPrimalResSet {Ne n Nμ : ℕ}
    (rHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n))
    (rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n))
    (yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n))
    (Ξ : Set (EuclideanSpace ℝ (Fin Nμ))) (δ : ℝ) : Set (Fin Ne → ℝ) :=
  {ρ | ∀ μ ∈ Ξ, linftyNorm (rHat (yHatStar μ, μ) - rTilde ρ (yHatStar μ, μ)) ≤ δ}

/-- Membership characterization for `eqpPrimalResSet`. -/
@[simp]
theorem mem_eqpPrimalResSet_iff {Ne n Nμ : ℕ}
    {rHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ} :
    ρ ∈ eqpPrimalResSet rHat rTilde yHatStar Ξ δ ↔
      ∀ μ ∈ Ξ, linftyNorm (rHat (yHatStar μ, μ) - rTilde ρ (yHatStar μ, μ)) ≤ δ := by
  rfl

/-- Adjoint residual accuracy constraint set for EQP weights. -/
def eqpAdjointResSet {Ne n Nμ : ℕ}
    (rLamHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n))
    (rLamTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n))
    (lamHatStar yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n))
    (Ξ : Set (EuclideanSpace ℝ (Fin Nμ))) (δ : ℝ) : Set (Fin Ne → ℝ) :=
  {ρ | ∀ μ ∈ Ξ,
    linftyNorm (rLamHat (lamHatStar μ) (yHatStar μ) μ -
      rLamTilde ρ (lamHatStar μ) (yHatStar μ) μ) ≤ δ}

/-- Membership characterization for `eqpAdjointResSet`. -/
@[simp]
theorem mem_eqpAdjointResSet_iff {Ne n Nμ : ℕ}
    {rLamHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {rLamTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {lamHatStar yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ} :
    ρ ∈ eqpAdjointResSet rLamHat rLamTilde lamHatStar yHatStar Ξ δ ↔
      ∀ μ ∈ Ξ, linftyNorm (rLamHat (lamHatStar μ) (yHatStar μ) μ -
        rLamTilde ρ (lamHatStar μ) (yHatStar μ) μ) ≤ δ := by
  rfl

/-- Gradient reconstruction accuracy constraint set for EQP weights. -/
def eqpGradSet {Ne n Nμ : ℕ}
    (gLamHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nμ))
    (gLamTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nμ))
    (lamHatStar yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n))
    (Ξ : Set (EuclideanSpace ℝ (Fin Nμ))) (δ : ℝ) : Set (Fin Ne → ℝ) :=
  {ρ | ∀ μ ∈ Ξ,
    linftyNorm (gLamHat (lamHatStar μ) (yHatStar μ) μ -
      gLamTilde ρ (lamHatStar μ) (yHatStar μ) μ) ≤ δ}

/-- Membership characterization for `eqpGradSet`. -/
@[simp]
theorem mem_eqpGradSet_iff {Ne n Nμ : ℕ}
    {gLamHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nμ)}
    {gLamTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nμ)}
    {lamHatStar yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ} :
    ρ ∈ eqpGradSet gLamHat gLamTilde lamHatStar yHatStar Ξ δ ↔
      ∀ μ ∈ Ξ, linftyNorm (gLamHat (lamHatStar μ) (yHatStar μ) μ -
        gLamTilde ρ (lamHatStar μ) (yHatStar μ) μ) ≤ δ := by
  rfl

/-- Quantity of interest accuracy constraint set for EQP weights. -/
def eqpQoISet {Ne n Nμ : ℕ}
    (jHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n))
    (Ξ : Set (EuclideanSpace ℝ (Fin Nμ))) (δ : ℝ) : Set (Fin Ne → ℝ) :=
  {ρ | ∀ μ ∈ Ξ, |jHat (yHatStar μ, μ) - jTilde ρ (yHatStar μ, μ)| ≤ δ}

/-- Membership characterization for `eqpQoISet`. -/
@[simp]
theorem mem_eqpQoISet_iff {Ne n Nμ : ℕ}
    {jHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ} :
    ρ ∈ eqpQoISet jHat jTilde yHatStar Ξ δ ↔
      ∀ μ ∈ Ξ, |jHat (yHatStar μ, μ) - jTilde ρ (yHatStar μ, μ)| ≤ δ := by
  rfl

/-- Sensitivity residual accuracy constraint set for EQP weights, measured in the entrywise
maximum norm `matMaxNorm`. -/
def eqpSensResSet {Ne n Nμ : ℕ}
    (rSensHat : (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (rSensTilde : (Fin Ne → ℝ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (wHatStar : EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n))
    (Ξ : Set (EuclideanSpace ℝ (Fin Nμ))) (δ : ℝ) : Set (Fin Ne → ℝ) :=
  {ρ | ∀ μ ∈ Ξ,
    matMaxNorm (rSensHat (wHatStar μ) (yHatStar μ) μ -
      rSensTilde ρ (wHatStar μ) (yHatStar μ) μ) ≤ δ}

/-- Membership characterization for `eqpSensResSet`. -/
@[simp]
theorem mem_eqpSensResSet_iff {Ne n Nμ : ℕ}
    {rSensHat : (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {rSensTilde : (Fin Ne → ℝ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {wHatStar : EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ} :
    ρ ∈ eqpSensResSet rSensHat rSensTilde wHatStar yHatStar Ξ δ ↔
      ∀ μ ∈ Ξ, matMaxNorm (rSensHat (wHatStar μ) (yHatStar μ) μ -
        rSensTilde ρ (wHatStar μ) (yHatStar μ) μ) ≤ δ := by
  rfl

/-- Simplified primal residual constraint when `yHatStar` solves the ROM primal equation on
`Ξ`. -/
theorem mem_eqpPrimalResSet_iff_of_zero {Ne n Nμ : ℕ}
    {rHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ}
    (hzero : ∀ μ ∈ Ξ, rHat (yHatStar μ, μ) = 0) :
    ρ ∈ eqpPrimalResSet rHat rTilde yHatStar Ξ δ ↔
      ∀ μ ∈ Ξ, linftyNorm (rTilde ρ (yHatStar μ, μ)) ≤ δ := by
  simp only [mem_eqpPrimalResSet_iff]
  refine forall₂_congr fun μ hμ ↦ ?_
  rw [hzero μ hμ, zero_sub, linftyNorm_neg]

/-- Simplified adjoint residual constraint when `(lamHatStar, yHatStar)` solves the ROM adjoint
equation on `Ξ`. -/
theorem mem_eqpAdjointResSet_iff_of_zero {Ne n Nμ : ℕ}
    {rLamHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {rLamTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {lamHatStar yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ}
    (hzero : ∀ μ ∈ Ξ, rLamHat (lamHatStar μ) (yHatStar μ) μ = 0) :
    ρ ∈ eqpAdjointResSet rLamHat rLamTilde lamHatStar yHatStar Ξ δ ↔
      ∀ μ ∈ Ξ, linftyNorm (rLamTilde ρ (lamHatStar μ) (yHatStar μ) μ) ≤ δ := by
  simp only [mem_eqpAdjointResSet_iff]
  refine forall₂_congr fun μ hμ ↦ ?_
  rw [hzero μ hμ, zero_sub, linftyNorm_neg]

/-- Simplified sensitivity residual constraint when `wHatStar` solves the ROM sensitivity
equation on `Ξ`. -/
theorem mem_eqpSensResSet_iff_of_zero {Ne n Nμ : ℕ}
    {rSensHat : (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {rSensTilde : (Fin Ne → ℝ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {wHatStar : EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ}
    (hzero : ∀ μ ∈ Ξ, rSensHat (wHatStar μ) (yHatStar μ) μ = 0) :
    ρ ∈ eqpSensResSet rSensHat rSensTilde wHatStar yHatStar Ξ δ ↔
      ∀ μ ∈ Ξ, matMaxNorm (rSensTilde ρ (wHatStar μ) (yHatStar μ) μ) ≤ δ := by
  simp only [mem_eqpSensResSet_iff]
  refine forall₂_congr fun μ hμ ↦ ?_
  rw [hzero μ hμ, zero_sub, matMaxNorm_neg]

/-- Zero weights satisfy the primal residual constraint when `rHat` vanishes on `Ξ` and
`rTilde 0` vanishes. -/
theorem zero_mem_eqpPrimalResSet {Ne n Nμ : ℕ}
    {rHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ}
    (hzero : ∀ μ ∈ Ξ, rHat (yHatStar μ, μ) = 0)
    (htilde0 : ∀ μ ∈ Ξ, rTilde 0 (yHatStar μ, μ) = 0) (hδ : 0 ≤ δ) :
    (0 : Fin Ne → ℝ) ∈ eqpPrimalResSet rHat rTilde yHatStar Ξ δ := by
  rw [mem_eqpPrimalResSet_iff_of_zero hzero]
  intro μ hμ
  rw [htilde0 μ hμ, linftyNorm_zero]
  exact hδ

/-- Zero weights satisfy the adjoint residual constraint when `rLamHat` vanishes on `Ξ` and
`rLamTilde 0` vanishes. -/
theorem zero_mem_eqpAdjointResSet {Ne n Nμ : ℕ}
    {rLamHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {rLamTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {lamHatStar yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ}
    (hzero : ∀ μ ∈ Ξ, rLamHat (lamHatStar μ) (yHatStar μ) μ = 0)
    (htilde0 : ∀ μ ∈ Ξ, rLamTilde 0 (lamHatStar μ) (yHatStar μ) μ = 0) (hδ : 0 ≤ δ) :
    (0 : Fin Ne → ℝ) ∈ eqpAdjointResSet rLamHat rLamTilde lamHatStar yHatStar Ξ δ := by
  rw [mem_eqpAdjointResSet_iff_of_zero hzero]
  intro μ hμ
  rw [htilde0 μ hμ, linftyNorm_zero]
  exact hδ

/-- Zero weights satisfy the sensitivity residual constraint when `rSensHat` vanishes on `Ξ`
and `rSensTilde 0` vanishes. -/
theorem zero_mem_eqpSensResSet {Ne n Nμ : ℕ}
    {rSensHat : (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {rSensTilde : (Fin Ne → ℝ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {wHatStar : EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ}
    (hzero : ∀ μ ∈ Ξ, rSensHat (wHatStar μ) (yHatStar μ) μ = 0)
    (htilde0 : ∀ μ ∈ Ξ, rSensTilde 0 (wHatStar μ) (yHatStar μ) μ = 0) (hδ : 0 ≤ δ) :
    (0 : Fin Ne → ℝ) ∈ eqpSensResSet rSensHat rSensTilde wHatStar yHatStar Ξ δ := by
  rw [mem_eqpSensResSet_iff_of_zero hzero]
  intro μ hμ
  rw [htilde0 μ hμ, matMaxNorm_zero]
  exact hδ

/-- Unit weights are nonnegative. -/
theorem unitWeights_mem_eqpNonnegSet {Ne : ℕ} :
    (unitWeights : Fin Ne → ℝ) ∈ eqpNonnegSet :=
  fun _ ↦ by rw [unitWeights_apply]; exact zero_le_one

/-- Unit weights satisfy the domain volume constraint whenever the element volumes sum to
`vol` and `δ ≥ 0`. -/
theorem unitWeights_mem_eqpVolSet {Ne : ℕ} {vol : ℝ} {volElem : Fin Ne → ℝ} {δ : ℝ}
    (hvol : vol = ∑ e, volElem e) (hδ : 0 ≤ δ) :
    unitWeights ∈ eqpVolSet vol volElem δ := by
  simp [mem_eqpVolSet_iff, hvol, hδ]

/-- Unit weights satisfy the primal residual constraint whenever `rTilde unitWeights = rHat`
and `δ ≥ 0`. -/
theorem unitWeights_mem_eqpPrimalResSet {Ne n Nμ : ℕ}
    {rHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    {rTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) →
      EuclideanSpace ℝ (Fin n)}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ}
    (hunit : rTilde unitWeights = rHat) (hδ : 0 ≤ δ) :
    unitWeights ∈ eqpPrimalResSet rHat rTilde yHatStar Ξ δ := by
  simp [mem_eqpPrimalResSet_iff, hunit, hδ]

/-- Unit weights satisfy the adjoint residual constraint whenever
`rLamTilde unitWeights = rLamHat` and `δ ≥ 0`. -/
theorem unitWeights_mem_eqpAdjointResSet {Ne n Nμ : ℕ}
    {rLamHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {rLamTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {lamHatStar yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ}
    (hunit : rLamTilde unitWeights = rLamHat) (hδ : 0 ≤ δ) :
    unitWeights ∈ eqpAdjointResSet rLamHat rLamTilde lamHatStar yHatStar Ξ δ := by
  simp [mem_eqpAdjointResSet_iff, hunit, hδ]

/-- Unit weights satisfy the gradient reconstruction constraint whenever
`gLamTilde unitWeights = gLamHat` and `δ ≥ 0`. -/
theorem unitWeights_mem_eqpGradSet {Ne n Nμ : ℕ}
    {gLamHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nμ)}
    {gLamTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nμ)}
    {lamHatStar yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ}
    (hunit : gLamTilde unitWeights = gLamHat) (hδ : 0 ≤ δ) :
    unitWeights ∈ eqpGradSet gLamHat gLamTilde lamHatStar yHatStar Ξ δ := by
  simp [mem_eqpGradSet_iff, hunit, hδ]

/-- Unit weights satisfy the quantity of interest constraint whenever `jTilde unitWeights = jHat`
and `δ ≥ 0`. -/
theorem unitWeights_mem_eqpQoISet {Ne n Nμ : ℕ}
    {jHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {jTilde : (Fin Ne → ℝ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ}
    (hunit : jTilde unitWeights = jHat) (hδ : 0 ≤ δ) :
    unitWeights ∈ eqpQoISet jHat jTilde yHatStar Ξ δ := by
  simp [mem_eqpQoISet_iff, hunit, hδ]

/-- Unit weights satisfy the sensitivity residual constraint whenever
`rSensTilde unitWeights = rSensHat` and `δ ≥ 0`. -/
theorem unitWeights_mem_eqpSensResSet {Ne n Nμ : ℕ}
    {rSensHat : (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {rSensTilde : (Fin Ne → ℝ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {wHatStar : EuclideanSpace ℝ (Fin Nμ) →
      (EuclideanSpace ℝ (Fin Nμ) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ}
    (hunit : rSensTilde unitWeights = rSensHat) (hδ : 0 ≤ δ) :
    unitWeights ∈ eqpSensResSet rSensHat rSensTilde wHatStar yHatStar Ξ δ := by
  simp [mem_eqpSensResSet_iff, hunit, hδ]

/-- Any EQP linear program feasible set containing `unitWeights` is nonempty. -/
theorem eqp_lp_feasible {Ne : ℕ} {C : Set (Fin Ne → ℝ)} (hunit : unitWeights ∈ C) :
    (eqpNonnegSet ∩ C).Nonempty :=
  ⟨unitWeights, unitWeights_mem_eqpNonnegSet, hunit⟩

/-- Any minimizer of the $\ell_1$ sum objective over a feasible set containing `unitWeights`
has weight sum bounded above by the element count `Ne`. -/
theorem eqp_lp_sum_le_card {Ne : ℕ} {C : Set (Fin Ne → ℝ)} {ρStar : Fin Ne → ℝ}
    (hunit : unitWeights ∈ C)
    (hmin : ∀ ρ ∈ eqpNonnegSet ∩ C, ∑ e, ρStar e ≤ ∑ e, ρ e) :
    ∑ e, ρStar e ≤ (Ne : ℝ) := by
  have hle := hmin unitWeights ⟨unitWeights_mem_eqpNonnegSet, hunit⟩
  simpa [unitWeights_apply] using hle

/-- Inclusion of a domain volume constraint with tolerance strictly below `|vol|` rules out
the trivial zero weight vector. -/
theorem ne_zero_of_mem_eqpVolSet {Ne : ℕ} {vol : ℝ} {volElem : Fin Ne → ℝ} {δ : ℝ}
    {ρ : Fin Ne → ℝ} (hρ : ρ ∈ eqpVolSet vol volElem δ) (hδ : δ < |vol|) :
    ρ ≠ 0 := by
  rintro rfl
  simp only [mem_eqpVolSet_iff, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hρ
  linarith

/-- Inclusion of a nontrivial gradient-reconstruction constraint with tolerance strictly below
`linftyNorm (gLamHat (lamHatStar μ) (yHatStar μ) μ)` rules out the trivial zero weight vector
whenever `gLamTilde 0` vanishes (`rem:eqp:props`). -/
theorem ne_zero_of_mem_eqpGradSet {Ne n Nμ : ℕ}
    {gLamHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nμ)}
    {gLamTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nμ)}
    {lamHatStar yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ}
    {μ : EuclideanSpace ℝ (Fin Nμ)}
    (hρ : ρ ∈ eqpGradSet gLamHat gLamTilde lamHatStar yHatStar Ξ δ)
    (hμ : μ ∈ Ξ)
    (htilde0 : gLamTilde 0 (lamHatStar μ) (yHatStar μ) μ = 0)
    (hδ : δ < linftyNorm (gLamHat (lamHatStar μ) (yHatStar μ) μ)) :
    ρ ≠ 0 := by
  rintro rfl
  have h := (mem_eqpGradSet_iff.mp hρ) μ hμ
  rw [htilde0, sub_zero] at h
  linarith

/-- Inclusion of a nontrivial quantity-of-interest constraint with tolerance strictly below
`|jHat (yHatStar μ, μ)|` rules out the trivial zero weight vector whenever `jTilde 0` vanishes
(`rem:eqp:props`). -/
theorem ne_zero_of_mem_eqpQoISet {Ne n Nμ : ℕ}
    {jHat : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {jTilde : (Fin Ne → ℝ) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin Nμ) → ℝ}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ} {ρ : Fin Ne → ℝ}
    {μ : EuclideanSpace ℝ (Fin Nμ)}
    (hρ : ρ ∈ eqpQoISet jHat jTilde yHatStar Ξ δ)
    (hμ : μ ∈ Ξ)
    (htilde0 : jTilde 0 (yHatStar μ, μ) = 0)
    (hδ : δ < |jHat (yHatStar μ, μ)|) :
    ρ ≠ 0 := by
  rintro rfl
  have h := (mem_eqpQoISet_iff.mp hρ) μ hμ
  rw [htilde0, sub_zero] at h
  linarith

/-- Degeneracy of the primal residual constraint when every element residual vanishes identically
at the ROM solution (e.g., exact DG recovery on `Ξ`, `hyperreduction.tex:409-419`): every weight
vector `ρ` belongs to `eqpPrimalResSet` whenever `0 ≤ δ`. -/
theorem eqpPrimalResSet_eq_univ_of_elem_eq_zero {Ne Nu Nμ n : ℕ} {NuElem NuNbr : Fin Ne → ℕ}
    {rElem : ∀ e : Fin Ne,
      EuclideanSpace ℝ (Fin (NuElem e)) × EuclideanSpace ℝ (Fin (NuNbr e)) ×
        EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (NuElem e))}
    {P : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuElem e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {P' : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (NuNbr e)) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {yHatStar : EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin n)}
    {Ξ : Set (EuclideanSpace ℝ (Fin Nμ))} {δ : ℝ}
    (hzero : ∀ μ ∈ Ξ, romResidual (hdmResidual rElem P P') Φ (yHatStar μ, μ) = 0)
    (helem : ∀ μ ∈ Ξ, ∀ e : Fin Ne,
      rElem e (((P e).adjoint.comp Φ) (yHatStar μ),
        ((P' e).adjoint.comp Φ) (yHatStar μ), μ) = 0)
    (hδ : 0 ≤ δ) :
    eqpPrimalResSet (romResidual (hdmResidual rElem P P') Φ)
      (eqpResidual rElem P P' Φ) yHatStar Ξ δ = Set.univ := by
  ext ρ
  simp only [Set.mem_univ, iff_true]
  rw [mem_eqpPrimalResSet_iff_of_zero hzero]
  intro μ hμ
  have hsum : eqpResidual rElem P P' Φ ρ (yHatStar μ, μ) = 0 := by
    rw [eqpResidual_apply]
    exact Finset.sum_eq_zero fun e _ ↦ by rw [helem μ hμ e, map_zero, smul_zero]
  rw [hsum, linftyNorm_zero]
  exact hδ

end EQPConstraints

/-! ## 2. Shape Optimization and Reduced Linear-Elasticity Mesh Motion -/

section MeshMotion

variable {Eo Ec Ee Hr : Type*}
  [NormedAddCommGroup Eo] [InnerProductSpace ℝ Eo] [CompleteSpace Eo]
  [NormedAddCommGroup Ec] [InnerProductSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Ee] [InnerProductSpace ℝ Ee] [CompleteSpace Ee]
  [NormedAddCommGroup Hr] [InnerProductSpace ℝ Hr] [CompleteSpace Hr]

/-- Exact element mesh-coordinate mapping operator
$A_e = Q_{\mathrm{o},e}^* - Q_{\mathrm{c},e}^* K_{\mathrm{cc}}^{-1} K_{\mathrm{co}}$. -/
noncomputable def fullMeshElemMatrix (Q_o : Ee →L[ℝ] Eo) (Q_c : Ee →L[ℝ] Ec)
    (K_ccInv : Ec →L[ℝ] Ec) (K_co : Eo →L[ℝ] Ec) : Eo →L[ℝ] Ee :=
  Q_o.adjoint - Q_c.adjoint.comp (K_ccInv.comp K_co)

/-- Definitional unfolding of `fullMeshElemMatrix`. -/
theorem fullMeshElemMatrix_def (Q_o : Ee →L[ℝ] Eo) (Q_c : Ee →L[ℝ] Ec)
    (K_ccInv : Ec →L[ℝ] Ec) (K_co : Eo →L[ℝ] Ec) :
    fullMeshElemMatrix Q_o Q_c K_ccInv K_co =
      Q_o.adjoint - Q_c.adjoint.comp (K_ccInv.comp K_co) := by
  rfl

/-- Application of `fullMeshElemMatrix` to optimized mesh coordinates. -/
@[simp]
theorem fullMeshElemMatrix_apply (Q_o : Ee →L[ℝ] Eo) (Q_c : Ee →L[ℝ] Ec)
    (K_ccInv : Ec →L[ℝ] Ec) (K_co : Eo →L[ℝ] Ec) (x_o : Eo) :
    fullMeshElemMatrix Q_o Q_c K_ccInv K_co x_o =
      Q_o.adjoint x_o - Q_c.adjoint (K_ccInv (K_co x_o)) := by
  rfl

/-- Reduced element mesh-coordinate mapping operator
$\hat{A}_e = Q_{\mathrm{o},e}^* -
  (Q_{\mathrm{c},e}^* \Psi) \hat{K}_{\mathrm{cc}}^{-1} (\Psi^* K_{\mathrm{co}})$. -/
noncomputable def reducedMeshElemMatrix (Q_o : Ee →L[ℝ] Eo) (Q_c : Ee →L[ℝ] Ec)
    (Ψ : Hr →L[ℝ] Ec) (K_hat_ccInv : Hr →L[ℝ] Hr) (K_co : Eo →L[ℝ] Ec) : Eo →L[ℝ] Ee :=
  Q_o.adjoint - (Q_c.adjoint.comp Ψ).comp (K_hat_ccInv.comp (Ψ.adjoint.comp K_co))

/-- Definitional unfolding of `reducedMeshElemMatrix`. -/
theorem reducedMeshElemMatrix_def (Q_o : Ee →L[ℝ] Eo) (Q_c : Ee →L[ℝ] Ec)
    (Ψ : Hr →L[ℝ] Ec) (K_hat_ccInv : Hr →L[ℝ] Hr) (K_co : Eo →L[ℝ] Ec) :
    reducedMeshElemMatrix Q_o Q_c Ψ K_hat_ccInv K_co =
      Q_o.adjoint - (Q_c.adjoint.comp Ψ).comp (K_hat_ccInv.comp (Ψ.adjoint.comp K_co)) := by
  rfl

/-- Application of `reducedMeshElemMatrix` to optimized mesh coordinates. -/
@[simp]
theorem reducedMeshElemMatrix_apply (Q_o : Ee →L[ℝ] Eo) (Q_c : Ee →L[ℝ] Ec)
    (Ψ : Hr →L[ℝ] Ec) (K_hat_ccInv : Hr →L[ℝ] Hr) (K_co : Eo →L[ℝ] Ec) (x_o : Eo) :
    reducedMeshElemMatrix Q_o Q_c Ψ K_hat_ccInv K_co x_o =
      Q_o.adjoint x_o - Q_c.adjoint (Ψ (K_hat_ccInv (Ψ.adjoint (K_co x_o)))) := by
  rfl

/-- Exact mesh recovery: if the exact constrained mesh displacement lies in the range of the
reduced mesh basis `Ψ` (that is, `K_cc (Ψ v) = - K_co x_o`), and `K_ccInv` and `K_hat_ccInv`
are left inverses of `K_cc` and `Ψ^* K_cc Ψ` respectively, then the reduced element mesh
operator reproduces the full element mesh operator at `x_o`. -/
theorem reducedMeshElemMatrix_eq_fullMeshElemMatrix_of_mem_range
    (Q_o : Ee →L[ℝ] Eo) (Q_c : Ee →L[ℝ] Ec) (Ψ : Hr →L[ℝ] Ec)
    (K_cc K_ccInv : Ec →L[ℝ] Ec) (K_hat_ccInv : Hr →L[ℝ] Hr) (K_co : Eo →L[ℝ] Ec)
    {x_o : Eo} {v : Hr}
    (hK_inv : K_ccInv.comp K_cc = ContinuousLinearMap.id ℝ Ec)
    (hK_hat_inv : K_hat_ccInv.comp (Ψ.adjoint.comp (K_cc.comp Ψ)) =
      ContinuousLinearMap.id ℝ Hr)
    (hsol : K_cc (Ψ v) = -K_co x_o) :
    reducedMeshElemMatrix Q_o Q_c Ψ K_hat_ccInv K_co x_o =
      fullMeshElemMatrix Q_o Q_c K_ccInv K_co x_o := by
  have hco : K_co x_o = -K_cc (Ψ v) := by
    rw [hsol, neg_neg]
  have hfull : K_ccInv (K_co x_o) = -Ψ v := by
    rw [hco, map_neg]
    have h1 := congrArg (fun L : Ec →L[ℝ] Ec ↦ L (Ψ v)) hK_inv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [h1]
  have hred : K_hat_ccInv (Ψ.adjoint (K_co x_o)) = -v := by
    rw [hco, map_neg, map_neg]
    have h2 := congrArg (fun L : Hr →L[ℝ] Hr ↦ L v) hK_hat_inv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
    rw [h2]
  simp only [reducedMeshElemMatrix_apply, fullMeshElemMatrix_apply, hred, hfull, map_neg]

end MeshMotion

end Papers.arxiv_2206_09942
