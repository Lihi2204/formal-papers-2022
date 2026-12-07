module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Sindlev Andersen, Marco Chiarandini,
   and Kristian Debrabant, "A Comparison of Different Approaches to Dynamic Origin-Destination
   Matrix Estimation in Urban Traffic", arXiv:2202.00099 (v2), https://arxiv.org/abs/2202.00099.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2202_00099.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Simultaneous Perturbation Stochastic Approximation (SPSA) for Assignment-Matrix-Free DODE

Formalization of the assignment-matrix-free Simultaneous Perturbation Stochastic Approximation
(SPSA) gradient estimator, Rademacher ($\pm 1$ Bernoulli) perturbation vectors, step-length
schedules, SUMO integer-input compatibility at unit perturbation step, uniform/product-measure
expectation on the canonical Rademacher hypercube $\iota \to \mathrm{Bool}$, exact finite-step
unbiasedness for affine and quadratic objectives, Spall asymptotic unbiasedness as $b \to 0$ for
Fréchet-differentiable objectives, and cubic $O(b^2)$ finite-step bias sharpness from Section 4.1.2
of Andersen, Chiarandini, and Debrabant, *"A Comparison of Different Approaches to Dynamic
Origin-Destination Matrix Estimation in Urban Traffic"*, `arXiv:2202.00099v2`.

## Main declarations

* **Rademacher perturbations, reciprocal vector, and step schedule**:
  `TrafficDODE.IsRademacherVec`, `TrafficDODE.isRademacherVec_def`,
  `TrafficDODE.isRademacherVec_iff`, `TrafficDODE.recipPerturbVec`,
  `TrafficDODE.recipPerturbVec_def`, `TrafficDODE.recipPerturbVec_apply`,
  `TrafficDODE.IsRademacherVec.ne_zero`, `TrafficDODE.IsRademacherVec.sq_eq_one`,
  `TrafficDODE.IsRademacherVec.mul_self_eq_one`, `TrafficDODE.IsRademacherVec.inv_eq_self`,
  `TrafficDODE.IsRademacherVec.recipPerturbVec_eq_self`, `TrafficDODE.IsRademacherVec.abs_eq_one`,
  `TrafficDODE.IsRademacherVec.neg`, `TrafficDODE.spsaStepSchedule`,
  `TrafficDODE.spsaStepSchedule_def`, `TrafficDODE.spsaFixedStep`,
  `TrafficDODE.spsaFixedStep_def`, `TrafficDODE.spsaStepSchedule_one_zero`,
  `TrafficDODE.spsaStepSchedule_pos`, `TrafficDODE.spsaStepSchedule_antitone`,
  `TrafficDODE.tendsto_spsaStepSchedule_atTop_nhds_zero`, `TrafficDODE.spsa_integer_perturbation`.
* **One-sided SPSA gradient estimator and DODE count-discrepancy specialization**:
  `TrafficDODE.spsaOneSidedGrad`, `TrafficDODE.spsaOneSidedGrad_def`,
  `TrafficDODE.spsaOneSidedGrad_apply`, `TrafficDODE.spsaOneSidedGrad_eq_smul_recipPerturbVec`,
  `TrafficDODE.spsaOneSidedGrad_eq_smul_of_isRademacherVec`, `TrafficDODE.spsaCountGrad`,
  `TrafficDODE.spsaCountGrad_def`, `TrafficDODE.spsaCountGrad_apply`,
  `TrafficDODE.spsaCountGrad_eq_smul_of_isRademacherVec`,
  `TrafficDODE.spsaCountGrad_dtaReal_apply`.
* **Canonical Rademacher hypercube, independent Bernoulli product measure, and moments**:
  `TrafficDODE.rademacherSign`, `TrafficDODE.rademacherSign_def`, `TrafficDODE.rademacherVec`,
  `TrafficDODE.rademacherVec_def`, `TrafficDODE.rademacherVec_apply`,
  `TrafficDODE.isRademacherVec_rademacherVec`,
  `TrafficDODE.existsUnique_rademacherVec_of_isRademacherVec`,
  `TrafficDODE.rademacherExpectation`, `TrafficDODE.rademacherExpectation_def`,
  `TrafficDODE.rademacherExpectation_eq_two_inv_pow_mul_sum`,
  `TrafficDODE.pi_uniformOn_bool_eq_uniformOn_univ`,
  `TrafficDODE.integral_uniformOn_univ_rademacherVec`,
  `TrafficDODE.integral_pi_uniformOn_bool_rademacherVec`,
  `TrafficDODE.rademacherExpectation_coord`, `TrafficDODE.rademacherExpectation_mul_coord`,
  `TrafficDODE.rademacherExpectation_mul_coord_self_or_zero`,
  `TrafficDODE.rademacherExpectation_triple_coord`,
  `TrafficDODE.rademacherExpectation_quad_recip_coord`,
  `TrafficDODE.rademacherExpectation_linearMap_mul_recip`.
* **Exact finite-step unbiasedness, Spall asymptotic unbiasedness, and unit-step sharpness**:
  `TrafficDODE.rademacherExpectation_spsaOneSidedGrad_affine`,
  `TrafficDODE.rademacherExpectation_spsaOneSidedGrad_quadratic`,
  `TrafficDODE.rademacherExpectation_spsaOneSidedGrad_quadratic_fixedStep`,
  `TrafficDODE.tendsto_rademacherExpectation_spsaOneSidedGrad_of_hasFDerivAt`,
  `TrafficDODE.tendsto_rademacherExpectation_spsaOneSidedGrad_of_differentiableAt`,
  `TrafficDODE.tendsto_rademacherExpectation_spsaCountGrad_of_hasFDerivAt`,
  `TrafficDODE.rademacherExpectation_spsaOneSidedGrad_cubic_zero`,
  `TrafficDODE.exists_cubic_bias_at_unit_step`.

## Source correspondence

`main.tex` (`arXiv:2202.00099v2`):
* Section 4.1.2 (An Assignment Matrix-free Approach), Eq. (14):
  `IsRademacherVec`, `recipPerturbVec`, `spsaStepSchedule`, `spsaFixedStep`,
  `spsa_integer_perturbation`, `spsaOneSidedGrad`, `spsaCountGrad`, `rademacherSign`,
  `rademacherVec`, `rademacherExpectation`, `pi_uniformOn_bool_eq_uniformOn_univ`,
  `integral_pi_uniformOn_bool_rademacherVec`,
  `rademacherExpectation_spsaOneSidedGrad_affine`,
  `rademacherExpectation_spsaOneSidedGrad_quadratic`,
  `tendsto_rademacherExpectation_spsaOneSidedGrad_of_hasFDerivAt`,
  `tendsto_rademacherExpectation_spsaCountGrad_of_hasFDerivAt`,
  `exists_cubic_bias_at_unit_step`.
-/

@[expose] public section

namespace Papers.arxiv_2202_00099.TrafficDODE

open scoped BigOperators ENNReal

section RademacherPerturbation

variable {ι : Type*}

/-- Predicate characterizing perturbation vectors `Δ : ι → ℝ` with entries in `{-1, 1}`, so each
coordinate satisfies `Δ i = 1` or `Δ i = -1`. -/
def IsRademacherVec (Δ : ι → ℝ) : Prop :=
  ∀ i, Δ i = 1 ∨ Δ i = -1

/-- Definitional expansion of `TrafficDODE.IsRademacherVec`. -/
theorem isRademacherVec_def (Δ : ι → ℝ) :
    IsRademacherVec Δ = (∀ i, Δ i = 1 ∨ Δ i = -1) := rfl

/-- Coordinatewise characterization of `TrafficDODE.IsRademacherVec`. -/
@[simp, grind =]
theorem isRademacherVec_iff (Δ : ι → ℝ) :
    IsRademacherVec Δ ↔ ∀ i, Δ i = 1 ∨ Δ i = -1 := Iff.rfl

/-- Coordinatewise reciprocal perturbation vector `fun i ↦ (Δ i)⁻¹`. -/
noncomputable def recipPerturbVec (Δ : ι → ℝ) : ι → ℝ :=
  fun i ↦ (Δ i)⁻¹

/-- Definitional expansion of `TrafficDODE.recipPerturbVec`. -/
theorem recipPerturbVec_def (Δ : ι → ℝ) :
    recipPerturbVec Δ = fun i ↦ (Δ i)⁻¹ := rfl

/-- Evaluating `recipPerturbVec Δ` at coordinate `i` gives `(Δ i)⁻¹`. -/
@[simp, grind =]
theorem recipPerturbVec_apply (Δ : ι → ℝ) (i : ι) :
    recipPerturbVec Δ i = (Δ i)⁻¹ := rfl

/-- Every coordinate of a Rademacher vector is nonzero. -/
theorem IsRademacherVec.ne_zero {Δ : ι → ℝ} (hΔ : IsRademacherVec Δ) (i : ι) :
    Δ i ≠ 0 := by
  rcases hΔ i with h | h <;> rw [h] <;> norm_num

/-- Every coordinate of a Rademacher vector squares to `1`. -/
theorem IsRademacherVec.sq_eq_one {Δ : ι → ℝ} (hΔ : IsRademacherVec Δ) (i : ι) :
    Δ i ^ 2 = 1 := by
  rcases hΔ i with h | h <;> rw [h] <;> norm_num

/-- Multiplying any coordinate of a Rademacher vector by itself gives `1`. -/
theorem IsRademacherVec.mul_self_eq_one {Δ : ι → ℝ} (hΔ : IsRademacherVec Δ) (i : ι) :
    Δ i * Δ i = 1 := by
  simpa [sq] using hΔ.sq_eq_one i

/-- Every coordinate of a Rademacher vector equals its own multiplicative inverse. -/
theorem IsRademacherVec.inv_eq_self {Δ : ι → ℝ} (hΔ : IsRademacherVec Δ) (i : ι) :
    (Δ i)⁻¹ = Δ i := by
  rcases hΔ i with h | h <;> rw [h] <;> norm_num

/-- For any Rademacher perturbation vector `Δ ∈ {-1, 1}^ι`, its coordinatewise reciprocal vector
`recipPerturbVec Δ` coincides identically with `Δ`. -/
theorem IsRademacherVec.recipPerturbVec_eq_self {Δ : ι → ℝ} (hΔ : IsRademacherVec Δ) :
    recipPerturbVec Δ = Δ := by
  ext i
  rw [recipPerturbVec_apply]
  exact hΔ.inv_eq_self i

/-- Every coordinate of a Rademacher vector has absolute value `1`. -/
theorem IsRademacherVec.abs_eq_one {Δ : ι → ℝ} (hΔ : IsRademacherVec Δ) (i : ι) :
    |Δ i| = 1 := by
  rcases hΔ i with h | h <;> rw [h] <;> norm_num

/-- Negating a Rademacher perturbation vector preserves `IsRademacherVec`. -/
theorem IsRademacherVec.neg {Δ : ι → ℝ} (hΔ : IsRademacherVec Δ) :
    IsRademacherVec (-Δ) := by
  intro i
  rcases hΔ i with h | h
  · right; simp [h]
  · left; simp [h]

end RademacherPerturbation

section StepSchedule

/-- Power-law SPSA perturbation step schedule `b_τ = b / τ^γ` for real parameters `b, γ` and
iteration index `τ : ℕ`. -/
noncomputable def spsaStepSchedule (b γ : ℝ) (τ : ℕ) : ℝ :=
  b / (τ : ℝ) ^ γ

/-- Definitional expansion of `TrafficDODE.spsaStepSchedule`. -/
theorem spsaStepSchedule_def (b γ : ℝ) (τ : ℕ) :
    spsaStepSchedule b γ τ = b / (τ : ℝ) ^ γ := rfl

/-- Fixed unit perturbation step `b_τ = 1` preserving integer demand vectors across iterations. -/
def spsaFixedStep : ℝ := 1

/-- Definitional expansion of `TrafficDODE.spsaFixedStep`. -/
theorem spsaFixedStep_def : spsaFixedStep = 1 := rfl

/-- Evaluating `spsaStepSchedule` at `b = 1` and `γ = 0` yields `spsaFixedStep` at every iteration
`τ`. -/
@[simp, grind =]
theorem spsaStepSchedule_one_zero (τ : ℕ) :
    spsaStepSchedule 1 0 τ = spsaFixedStep := by
  simp [spsaStepSchedule_def, spsaFixedStep_def]

/-- For `0 < b` and `1 ≤ τ`, the SPSA perturbation step `spsaStepSchedule b γ τ` is strictly
positive. -/
theorem spsaStepSchedule_pos {b : ℝ} (hb : 0 < b) (γ : ℝ) {τ : ℕ} (hτ : 1 ≤ τ) :
    0 < spsaStepSchedule b γ τ := by
  rw [spsaStepSchedule_def]
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hτ)
  exact div_pos hb (Real.rpow_pos_of_pos hτ_pos γ)

/-- For `0 ≤ b` and `0 ≤ γ`, the SPSA perturbation schedule is antitone on positive iteration
indices `1 ≤ τ₁ ≤ τ₂`. -/
theorem spsaStepSchedule_antitone {b γ : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (h12 : τ₁ ≤ τ₂) :
    spsaStepSchedule b γ τ₂ ≤ spsaStepSchedule b γ τ₁ := by
  rw [spsaStepSchedule_def, spsaStepSchedule_def]
  have hτ₁_pos : (0 : ℝ) < (τ₁ : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hτ₁)
  have hpow_pos : 0 < (τ₁ : ℝ) ^ γ := Real.rpow_pos_of_pos hτ₁_pos γ
  have hpow_le : (τ₁ : ℝ) ^ γ ≤ (τ₂ : ℝ) ^ γ :=
    Real.rpow_le_rpow hτ₁_pos.le (Nat.cast_le.mpr h12) hγ
  exact div_le_div_of_nonneg_left hb hpow_pos hpow_le

/-- For every `b : ℝ` and `0 < γ`, the power-law SPSA step schedule `b / τ^γ` converges to `0` as
`τ → ∞`. -/
theorem tendsto_spsaStepSchedule_atTop_nhds_zero (b : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (spsaStepSchedule b γ) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun τ : ℕ ↦ (τ : ℝ) ^ γ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun τ : ℕ ↦ ((τ : ℝ) ^ γ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hmul : Filter.Tendsto (fun τ : ℕ ↦ b * ((τ : ℝ) ^ γ)⁻¹) Filter.atTop (nhds (b * 0)) :=
    tendsto_const_nhds.mul hinv
  rw [mul_zero] at hmul
  refine hmul.congr fun τ ↦ ?_
  rw [spsaStepSchedule_def, div_eq_mul_inv]

/-- Integer-demand preservation under unit-step SPSA perturbation: for an integer demand vector
`x : ι → ℤ` and an integer `±1` perturbation `Δ : ι → ℤ`, the real cast of `Δ` satisfies
`IsRademacherVec`, the real perturbed input `x - spsaFixedStep • Δ` equals the integer cast of
`x - Δ`, and each coordinate of `x - Δ` differs from `x` by exactly `±1` trip. -/
theorem spsa_integer_perturbation {ι : Type*} (x Δ : ι → ℤ)
    (hΔ : ∀ i, Δ i = 1 ∨ Δ i = -1) :
    IsRademacherVec (fun i ↦ (Δ i : ℝ)) ∧
      ((fun i ↦ (x i : ℝ)) - spsaFixedStep • (fun i ↦ (Δ i : ℝ)) =
        fun i ↦ ((x - Δ) i : ℝ)) ∧
      ∀ i, ((x - Δ) i = x i - 1 ∨ (x - Δ) i = x i + 1) ∧ |(x - Δ) i - x i| = 1 := by
  refine ⟨fun i ↦ (hΔ i).imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h]),
    by ext i; simp [spsaFixedStep_def], fun i ↦ ?_⟩
  rcases hΔ i with h | h <;> simp [Pi.sub_apply, h, sub_neg_eq_add]

end StepSchedule

section OneSidedEstimator

/-- One-sided SPSA finite-difference gradient estimator
`fun i ↦ ((φ x - φ (x - b • Δ)) / b) * recipPerturbVec Δ i` for a scalar objective `φ : (ι → ℝ) → ℝ`
at iterate `x` with perturbation vector `Δ` and step parameter `b`. -/
noncomputable def spsaOneSidedGrad {ι : Type*} (φ : (ι → ℝ) → ℝ) (x Δ : ι → ℝ) (b : ℝ) :
    ι → ℝ :=
  fun i ↦ ((φ x - φ (x - b • Δ)) / b) * recipPerturbVec Δ i

/-- Definitional expansion of `TrafficDODE.spsaOneSidedGrad`. -/
theorem spsaOneSidedGrad_def {ι : Type*} (φ : (ι → ℝ) → ℝ) (x Δ : ι → ℝ) (b : ℝ) :
    spsaOneSidedGrad φ x Δ b =
      fun i ↦ ((φ x - φ (x - b • Δ)) / b) * recipPerturbVec Δ i := rfl

/-- Coordinatewise evaluation of `TrafficDODE.spsaOneSidedGrad`. -/
@[simp, grind =]
theorem spsaOneSidedGrad_apply {ι : Type*} (φ : (ι → ℝ) → ℝ) (x Δ : ι → ℝ) (b : ℝ) (i : ι) :
    spsaOneSidedGrad φ x Δ b i =
      ((φ x - φ (x - b • Δ)) / b) * recipPerturbVec Δ i := rfl

/-- Vector scalar-multiple representation of `spsaOneSidedGrad` in terms of `recipPerturbVec Δ`. -/
theorem spsaOneSidedGrad_eq_smul_recipPerturbVec {ι : Type*} (φ : (ι → ℝ) → ℝ)
    (x Δ : ι → ℝ) (b : ℝ) :
    spsaOneSidedGrad φ x Δ b = ((φ x - φ (x - b • Δ)) / b) • recipPerturbVec Δ := by
  ext i
  rw [spsaOneSidedGrad_apply, Pi.smul_apply, smul_eq_mul]

/-- For a Rademacher perturbation vector `Δ ∈ {-1, 1}^ι`, `recipPerturbVec Δ = Δ`, so the one-sided
SPSA gradient estimator simplifies to `((φ x - φ (x - b • Δ)) / b) • Δ`. -/
theorem spsaOneSidedGrad_eq_smul_of_isRademacherVec {ι : Type*} (φ : (ι → ℝ) → ℝ)
    (x : ι → ℝ) {Δ : ι → ℝ} (hΔ : IsRademacherVec Δ) (b : ℝ) :
    spsaOneSidedGrad φ x Δ b = ((φ x - φ (x - b • Δ)) / b) • Δ := by
  rw [spsaOneSidedGrad_eq_smul_recipPerturbVec, hΔ.recipPerturbVec_eq_self]

/-- Assignment-matrix-free one-sided SPSA gradient estimator for the DODE arc-count discrepancy term
`z ↦ countDiscrepancy (c z) cObs`. -/
noncomputable def spsaCountGrad {W Q S : Type*} [Fintype Q] [Fintype S]
    (c : (W × S → ℝ) → (Q × S → ℝ)) (cObs : Q × S → ℝ) (x Δ : W × S → ℝ) (b : ℝ) :
    W × S → ℝ :=
  spsaOneSidedGrad (fun z ↦ countDiscrepancy (c z) cObs) x Δ b

/-- Definitional expansion of `TrafficDODE.spsaCountGrad`. -/
theorem spsaCountGrad_def {W Q S : Type*} [Fintype Q] [Fintype S]
    (c : (W × S → ℝ) → (Q × S → ℝ)) (cObs : Q × S → ℝ) (x Δ : W × S → ℝ) (b : ℝ) :
    spsaCountGrad c cObs x Δ b =
      spsaOneSidedGrad (fun z ↦ countDiscrepancy (c z) cObs) x Δ b := rfl

/-- Coordinatewise evaluation of `TrafficDODE.spsaCountGrad`. -/
@[simp, grind =]
theorem spsaCountGrad_apply {W Q S : Type*} [Fintype Q] [Fintype S]
    (c : (W × S → ℝ) → (Q × S → ℝ)) (cObs : Q × S → ℝ) (x Δ : W × S → ℝ) (b : ℝ)
    (ws : W × S) :
    spsaCountGrad c cObs x Δ b ws =
      ((countDiscrepancy (c x) cObs - countDiscrepancy (c (x - b • Δ)) cObs) / b) *
        recipPerturbVec Δ ws := rfl

/-- Simplification of `spsaCountGrad` for a Rademacher perturbation vector `Δ`. -/
theorem spsaCountGrad_eq_smul_of_isRademacherVec {W Q S : Type*} [Fintype Q]
    [Fintype S] (c : (W × S → ℝ) → (Q × S → ℝ)) (cObs : Q × S → ℝ) (x : W × S → ℝ)
    {Δ : W × S → ℝ} (hΔ : IsRademacherVec Δ) (b : ℝ) :
    spsaCountGrad c cObs x Δ b =
      ((countDiscrepancy (c x) cObs - countDiscrepancy (c (x - b • Δ)) cObs) / b) • Δ := by
  rw [spsaCountGrad_def]
  exact spsaOneSidedGrad_eq_smul_of_isRademacherVec _ x hΔ b

/-- Specialization of `spsaCountGrad` to a discrete Dynamic Traffic Assignment map
`Γ : (W × S → ℝ) → (Q × S → ℕ)` via `dtaReal Γ`, evaluating the arc-count discrepancy at `Γ x` and
`Γ (x - b • Δ)`. -/
theorem spsaCountGrad_dtaReal_apply {W Q S : Type*} [Fintype Q] [Fintype S]
    (Γ : (W × S → ℝ) → (Q × S → ℕ)) (cObs : Q × S → ℝ) (x Δ : W × S → ℝ) (b : ℝ)
    (ws : W × S) :
    spsaCountGrad (dtaReal Γ) cObs x Δ b ws =
      ((countDiscrepancy (fun qs ↦ (Γ x qs : ℝ)) cObs -
          countDiscrepancy (fun qs ↦ (Γ (x - b • Δ) qs : ℝ)) cObs) / b) *
        recipPerturbVec Δ ws := by
  rw [spsaCountGrad_apply, dtaReal_def, dtaReal_def]

end OneSidedEstimator

section RademacherHypercube

/-- Canonical Rademacher sign map sending `true ↦ 1` and `false ↦ -1`. -/
def rademacherSign (ω : Bool) : ℝ :=
  if ω then 1 else -1

/-- Definitional expansion of `TrafficDODE.rademacherSign`. -/
theorem rademacherSign_def (ω : Bool) :
    rademacherSign ω = if ω then 1 else -1 := rfl

/-- Evaluation of `rademacherSign` at `true`. -/
@[simp, grind =]
theorem rademacherSign_true : rademacherSign true = 1 := rfl

/-- Evaluation of `rademacherSign` at `false`. -/
@[simp, grind =]
theorem rademacherSign_false : rademacherSign false = -1 := rfl

/-- Boolean negation negates `rademacherSign`. -/
@[simp, grind =]
theorem rademacherSign_not (ω : Bool) :
    rademacherSign (!ω) = -rademacherSign ω := by
  cases ω <;> norm_num [rademacherSign_def]

/-- Multiplying `rademacherSign ω` by itself gives `1`. -/
@[simp, grind =]
theorem rademacherSign_mul_self (ω : Bool) :
    rademacherSign ω * rademacherSign ω = 1 := by
  cases ω <;> norm_num [rademacherSign_def]

/-- Squaring `rademacherSign ω` gives `1`. -/
@[simp, grind =]
theorem rademacherSign_sq (ω : Bool) :
    rademacherSign ω ^ 2 = 1 := by
  cases ω <;> norm_num [rademacherSign_def]

/-- Multiplicative inverse of `rademacherSign ω` equals `rademacherSign ω`. -/
@[simp, grind =]
theorem rademacherSign_inv (ω : Bool) :
    (rademacherSign ω)⁻¹ = rademacherSign ω := by
  cases ω <;> norm_num [rademacherSign_def]

/-- Every value of `rademacherSign` is either `1` or `-1`. -/
theorem rademacherSign_eq_one_or_neg_one (ω : Bool) :
    rademacherSign ω = 1 ∨ rademacherSign ω = -1 := by
  cases ω <;> simp

/-- Canonical Rademacher vector on `ι` associated to a Boolean hypercube configuration
`ω : ι → Bool`. -/
def rademacherVec {ι : Type*} (ω : ι → Bool) : ι → ℝ :=
  fun i ↦ rademacherSign (ω i)

/-- Definitional expansion of `TrafficDODE.rademacherVec`. -/
theorem rademacherVec_def {ι : Type*} (ω : ι → Bool) :
    rademacherVec ω = fun i ↦ rademacherSign (ω i) := rfl

/-- Coordinatewise evaluation of `TrafficDODE.rademacherVec`. -/
@[simp, grind =]
theorem rademacherVec_apply {ι : Type*} (ω : ι → Bool) (i : ι) :
    rademacherVec ω i = rademacherSign (ω i) := rfl

/-- Every hypercube configuration `ω : ι → Bool` induces a valid Rademacher perturbation vector. -/
theorem isRademacherVec_rademacherVec {ι : Type*} (ω : ι → Bool) :
    IsRademacherVec (rademacherVec ω) :=
  fun i ↦ rademacherSign_eq_one_or_neg_one (ω i)

/-- Bijection property of `rademacherVec`: every Rademacher vector `Δ : ι → ℝ` is represented by a
unique Boolean hypercube configuration `ω : ι → Bool`. -/
theorem existsUnique_rademacherVec_of_isRademacherVec {ι : Type*} {Δ : ι → ℝ}
    (hΔ : IsRademacherVec Δ) :
    ∃! ω : ι → Bool, rademacherVec ω = Δ := by
  classical
  refine ⟨fun i ↦ decide (Δ i = 1), funext fun i ↦ ?_, fun ω' hω' ↦ funext fun i ↦ ?_⟩
  · rcases hΔ i with h | h <;> norm_num [rademacherVec_apply, rademacherSign_def, h]
  · have hi : rademacherSign (ω' i) = Δ i := congrFun hω' i
    rcases hΔ i with h | h <;> cases hbi : ω' i <;>
      rw [rademacherSign_def, h, hbi] at hi <;> rw [h] <;> norm_num at hi <;> norm_num

private lemma flipCoord_self {ι : Type*} [DecidableEq ι] (j : ι) (ω : ι → Bool) :
    Function.update (Function.update ω j (!ω j)) j (!Function.update ω j (!ω j) j) = ω := by
  ext k; by_cases hk : k = j <;> simp [hk]

private def flipAllEquiv {ι : Type*} : (ι → Bool) ≃ (ι → Bool) where
  toFun ω i := !ω i
  invFun ω i := !ω i
  left_inv ω := by ext i; simp
  right_inv ω := by ext i; simp

private lemma rademacherVec_flipAllEquiv {ι : Type*} (ω : ι → Bool) :
    rademacherVec (flipAllEquiv ω) = -rademacherVec ω := by
  ext i; simp [flipAllEquiv]

private def flipCoordEquiv {ι : Type*} [DecidableEq ι] (j : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun ω := Function.update ω j (!ω j)
  invFun ω := Function.update ω j (!ω j)
  left_inv := flipCoord_self j
  right_inv := flipCoord_self j

variable {ι : Type*} [Fintype ι]

/-- Uniform expectation `(∑ ω : ι → Bool, f (rademacherVec ω)) / Fintype.card (ι → Bool)` of a
real-valued functional `f : (ι → ℝ) → ℝ` under independent symmetric `±1` Bernoulli perturbations
on `ι`. -/
noncomputable def rademacherExpectation (f : (ι → ℝ) → ℝ) : ℝ := by
  classical
  exact (∑ ω : ι → Bool, f (rademacherVec ω)) / (Fintype.card (ι → Bool) : ℝ)

/-- Definitional expansion of `TrafficDODE.rademacherExpectation` as the uniform hypercube average
over `ω : ι → Bool`. -/
theorem rademacherExpectation_def [DecidableEq ι] (f : (ι → ℝ) → ℝ) :
    rademacherExpectation f =
      (∑ ω : ι → Bool, f (rademacherVec ω)) / (Fintype.card (ι → Bool) : ℝ) := by
  unfold rademacherExpectation
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    exact congrArg (@Finset.univ (ι → Bool)) (Subsingleton.elim _ _)
  · exact congrArg (fun inst : Fintype (ι → Bool) ↦ (@Fintype.card (ι → Bool) inst : ℝ))
      (Subsingleton.elim _ _)

private lemma card_bool_fun_eq_pow [DecidableEq ι] :
    Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  simp

private lemma card_bool_fun_pos [DecidableEq ι] :
    (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := ι → Bool)

/-- Dyadic-weight form `(2⁻¹) ^ Fintype.card ι * ∑ ω : ι → Bool, f (rademacherVec ω)` of
`rademacherExpectation`. -/
theorem rademacherExpectation_eq_two_inv_pow_mul_sum [DecidableEq ι] (f : (ι → ℝ) → ℝ) :
    rademacherExpectation f =
      (2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ ω : ι → Bool, f (rademacherVec ω) := by
  rw [rademacherExpectation_def, card_bool_fun_eq_pow, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_inv_mul, inv_pow]

/-- Measure-theoretic independence equivalence: the product measure of independent fair Bernoulli
coin flips `ProbabilityTheory.uniformOn Set.univ` across coordinates `i : ι` coincides with the
uniform probability measure `ProbabilityTheory.uniformOn Set.univ` on the hypercube `ι → Bool`. -/
theorem pi_uniformOn_bool_eq_uniformOn_univ :
    MeasureTheory.Measure.pi (fun _ : ι ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool)) =
      ProbabilityTheory.uniformOn (Set.univ : Set (ι → Bool)) := by
  classical
  refine MeasureTheory.Measure.ext_of_singleton fun ω ↦ ?_
  have hsing : ({ω} : Set (ι → Bool)) = Set.univ.pi (fun i ↦ {ω i}) := by
    ext ω'
    simp [funext_iff]
  have hbool (b : Bool) :
      ProbabilityTheory.uniformOn (Set.univ : Set Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ, MeasureTheory.Measure.count_singleton]
    simp
  rw [hsing, MeasureTheory.Measure.pi_pi, ← hsing, ProbabilityTheory.uniformOn_univ,
    MeasureTheory.Measure.count_singleton]
  simp only [hbool, Finset.prod_const, Finset.card_univ]
  rw [card_bool_fun_eq_pow, Nat.cast_pow, Nat.cast_ofNat, one_div, ENNReal.inv_pow]

/-- Bochner integral representation: integrating `ω ↦ f (rademacherVec ω)` against the uniform
probability measure on `ι → Bool` equals `rademacherExpectation f`. -/
theorem integral_uniformOn_univ_rademacherVec (f : (ι → ℝ) → ℝ) :
    (∫ ω : ι → Bool, f (rademacherVec ω) ∂ProbabilityTheory.uniformOn Set.univ) =
      rademacherExpectation f := by
  classical
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite,
    rademacherExpectation_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, MeasureTheory.measureReal_def, ProbabilityTheory.uniformOn_univ,
    MeasureTheory.Measure.count_singleton]
  simp

/-- Bochner integral representation under the product measure of independent fair coin flips on
`ι`: integrating `ω ↦ f (rademacherVec ω)` against
`Measure.pi (fun _ : ι ↦ ProbabilityTheory.uniformOn Set.univ)` equals
`rademacherExpectation f`. -/
theorem integral_pi_uniformOn_bool_rademacherVec (f : (ι → ℝ) → ℝ) :
    (∫ ω : ι → Bool, f (rademacherVec ω)
        ∂MeasureTheory.Measure.pi (fun _ : ι ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool))) =
      rademacherExpectation f := by
  rw [pi_uniformOn_bool_eq_uniformOn_univ, integral_uniformOn_univ_rademacherVec]

/-- Expectation of a constant functional on the Rademacher hypercube equals the constant. -/
@[simp]
theorem rademacherExpectation_const (c : ℝ) :
    rademacherExpectation (fun _ : ι → ℝ ↦ c) = c := by
  classical
  have hne : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := (card_bool_fun_pos (ι := ι)).ne'
  rw [rademacherExpectation_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ c hne]

/-- Additivity of `rademacherExpectation`. -/
theorem rademacherExpectation_add (f g : (ι → ℝ) → ℝ) :
    rademacherExpectation (fun Δ ↦ f Δ + g Δ) =
      rademacherExpectation f + rademacherExpectation g := by
  classical
  rw [rademacherExpectation_def, rademacherExpectation_def, rademacherExpectation_def,
    Finset.sum_add_distrib, add_div]

/-- Subtraction linearity of `rademacherExpectation`. -/
theorem rademacherExpectation_sub (f g : (ι → ℝ) → ℝ) :
    rademacherExpectation (fun Δ ↦ f Δ - g Δ) =
      rademacherExpectation f - rademacherExpectation g := by
  classical
  rw [rademacherExpectation_def, rademacherExpectation_def, rademacherExpectation_def,
    Finset.sum_sub_distrib, sub_div]

/-- Negation linearity of `rademacherExpectation`. -/
theorem rademacherExpectation_neg (f : (ι → ℝ) → ℝ) :
    rademacherExpectation (fun Δ ↦ -f Δ) = -rademacherExpectation f := by
  classical
  rw [rademacherExpectation_def, rademacherExpectation_def, Finset.sum_neg_distrib, neg_div]

/-- Left scalar homogeneity of `rademacherExpectation`. -/
theorem rademacherExpectation_const_mul (c : ℝ) (f : (ι → ℝ) → ℝ) :
    rademacherExpectation (fun Δ ↦ c * f Δ) = c * rademacherExpectation f := by
  classical
  rw [rademacherExpectation_def, rademacherExpectation_def, ← Finset.mul_sum, mul_div_assoc]

/-- Right scalar homogeneity of `rademacherExpectation`. -/
theorem rademacherExpectation_mul_const (f : (ι → ℝ) → ℝ) (c : ℝ) :
    rademacherExpectation (fun Δ ↦ f Δ * c) = rademacherExpectation f * c := by
  classical
  rw [rademacherExpectation_def, rademacherExpectation_def, ← Finset.sum_mul, div_mul_eq_mul_div]

/-- Finite-sum linearity of `rademacherExpectation`. -/
theorem rademacherExpectation_sum {α : Type*} (s : Finset α) (f : α → (ι → ℝ) → ℝ) :
    rademacherExpectation (fun Δ ↦ ∑ a ∈ s, f a Δ) =
      ∑ a ∈ s, rademacherExpectation (f a) := by
  classical
  simp only [rademacherExpectation_def]
  rw [Finset.sum_comm, Finset.sum_div]

/-- Global sign-flip invariance of `rademacherExpectation`: `Δ` and `-Δ` have identical law on the
Rademacher hypercube. -/
theorem rademacherExpectation_neg_comp (f : (ι → ℝ) → ℝ) :
    rademacherExpectation (fun Δ ↦ f (-Δ)) = rademacherExpectation f := by
  classical
  rw [rademacherExpectation_def, rademacherExpectation_def]
  congr 1
  rw [← Equiv.sum_comp flipAllEquiv (fun ω ↦ f (rademacherVec ω))]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [rademacherVec_flipAllEquiv]

/-- Any functional `f` that is odd on Rademacher vectors (`f (-Δ) = -f Δ`) has zero
`rademacherExpectation`. -/
theorem rademacherExpectation_eq_zero_of_odd {f : (ι → ℝ) → ℝ}
    (hodd : ∀ Δ, IsRademacherVec Δ → f (-Δ) = -f Δ) :
    rademacherExpectation f = 0 := by
  classical
  have h1 : rademacherExpectation (fun Δ ↦ f (-Δ)) = rademacherExpectation f :=
    rademacherExpectation_neg_comp f
  have h2 : rademacherExpectation (fun Δ ↦ f (-Δ)) = -rademacherExpectation f := by
    rw [← rademacherExpectation_neg, rademacherExpectation_def, rademacherExpectation_def]
    congr 1
    exact Finset.sum_congr rfl fun ω _ ↦ hodd (rademacherVec ω) (isRademacherVec_rademacherVec ω)
  linarith

/-- Mean-zero property of each Rademacher coordinate: `𝔼[Δ_i] = 0`. -/
@[simp]
theorem rademacherExpectation_coord (i : ι) :
    rademacherExpectation (fun Δ : ι → ℝ ↦ Δ i) = 0 :=
  rademacherExpectation_eq_zero_of_odd fun _ _ ↦ rfl

/-- Exact second-moment orthonormality between Rademacher coordinates and reciprocal coordinates:
`𝔼[Δ_i * (Δ_j)⁻¹] = 1` when `i = j` and `0` when `i ≠ j`. -/
theorem rademacherExpectation_mul_coord [DecidableEq ι] (i j : ι) :
    rademacherExpectation (fun Δ : ι → ℝ ↦ Δ i * recipPerturbVec Δ j) =
      if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    have hconst : (∑ ω : ι → Bool, rademacherVec ω i * recipPerturbVec (rademacherVec ω) i) =
        ∑ _ω : ι → Bool, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp
    rw [rademacherExpectation_def, hconst, ← rademacherExpectation_def (fun _ ↦ 1),
      rademacherExpectation_const]
  · rw [rademacherExpectation_def]
    suffices hsum :
        (∑ ω : ι → Bool, rademacherVec ω i * recipPerturbVec (rademacherVec ω) j) = 0 by
      rw [hsum, zero_div]
    have hflip :
        (∑ ω : ι → Bool, rademacherVec ω i * recipPerturbVec (rademacherVec ω) j) =
          -(∑ ω : ι → Bool, rademacherVec ω i * recipPerturbVec (rademacherVec ω) j) := by
      conv_lhs =>
        rw [← Equiv.sum_comp (flipCoordEquiv j)
          (fun ω ↦ rademacherVec ω i * recipPerturbVec (rademacherVec ω) j)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp [flipCoordEquiv, hij]
    linarith

/-- Covariance identity `𝔼[Δ_i * Δ_j] = δ_{ij}` on the Rademacher hypercube. -/
theorem rademacherExpectation_mul_coord_self_or_zero [DecidableEq ι] (i j : ι) :
    rademacherExpectation (fun Δ : ι → ℝ ↦ Δ i * Δ j) =
      if i = j then 1 else 0 := by
  rw [← rademacherExpectation_mul_coord i j, rademacherExpectation_def, rademacherExpectation_def]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [(isRademacherVec_rademacherVec ω).recipPerturbVec_eq_self]

/-- Vanishing third moments of Rademacher coordinates: `𝔼[Δ_i * Δ_j * Δ_k] = 0` for all
`i, j, k : ι`. -/
@[simp]
theorem rademacherExpectation_triple_coord (i j k : ι) :
    rademacherExpectation (fun Δ : ι → ℝ ↦ Δ i * Δ j * Δ k) = 0 := by
  refine rademacherExpectation_eq_zero_of_odd fun Δ _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- Vanishing expectation of any quadratic Rademacher monomial multiplied by a reciprocal
coordinate: `𝔼[Δ_j * Δ_k * (Δ_i)⁻¹] = 0` for all `i, j, k : ι`. -/
theorem rademacherExpectation_quad_recip_coord (i j k : ι) :
    rademacherExpectation (fun Δ : ι → ℝ ↦ Δ j * Δ k * recipPerturbVec Δ i) = 0 := by
  refine rademacherExpectation_eq_zero_of_odd fun Δ _ ↦ ?_
  simp only [Pi.neg_apply, recipPerturbVec_apply, inv_neg]
  ring

/-- Projection identity for linear functionals on the Rademacher hypercube: for any linear map
`L : (ι → ℝ) →ₗ[ℝ] ℝ` and coordinate `i : ι`, `𝔼[L(Δ) * (Δ_i)⁻¹] = L(e_i)`. -/
theorem rademacherExpectation_linearMap_mul_recip [DecidableEq ι]
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (i : ι) :
    rademacherExpectation (fun Δ ↦ L Δ * recipPerturbVec Δ i) = L (Pi.single i 1) := by
  have hexp (Δ : ι → ℝ) :
      L Δ * recipPerturbVec Δ i =
        ∑ j : ι, L (Pi.single j 1) * (Δ j * recipPerturbVec Δ i) := by
    have hΔ_eq : Δ = ∑ j : ι, Δ j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hL : L Δ = ∑ j : ι, Δ j * L (Pi.single j 1) := by
      conv_lhs => rw [hΔ_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [L.map_smul, smul_eq_mul]
    rw [hL, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [rademacherExpectation_sum]
  have hterm (j : ι) :
      rademacherExpectation (fun Δ ↦ L (Pi.single j 1) * (Δ j * recipPerturbVec Δ i)) =
        if j = i then L (Pi.single j 1) else 0 := by
    rw [rademacherExpectation_const_mul, rademacherExpectation_mul_coord]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

end RademacherHypercube

section TendstoSumHelper

private lemma tendsto_finset_sum_real {α β : Type*} (s : Finset α) {f : α → β → ℝ}
    {l : Filter β} {g : α → ℝ} (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (g a))) :
    Filter.Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | @insert a₀ t ha₀ ih =>
    have h1 : Filter.Tendsto (f a₀) l (nhds (g a₀)) := hf a₀ (Finset.mem_insert_self a₀ t)
    have h2 : Filter.Tendsto (fun b ↦ ∑ a ∈ t, f a b) l (nhds (∑ a ∈ t, g a)) :=
      ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    rw [Finset.sum_insert ha₀]
    refine (h1.add h2).congr fun b ↦ ?_
    rw [Finset.sum_insert ha₀]

end TendstoSumHelper

section UnbiasednessAndBias

variable {ι : Type*} [Fintype ι]

/-- Exact finite-step unbiasedness of one-sided SPSA on affine objectives: for
`φ(z) = c₀ + ∑ j, g_j * z_j` and any nonzero step `b ≠ 0`, the uniform Rademacher expectation of
the `i`-th SPSA gradient coordinate equals `g_i`. -/
theorem rademacherExpectation_spsaOneSidedGrad_affine (c₀ : ℝ) (g x : ι → ℝ)
    {b : ℝ} (hb : b ≠ 0) (i : ι) :
    rademacherExpectation
        (fun Δ ↦ spsaOneSidedGrad (fun z ↦ c₀ + ∑ j : ι, g j * z j) x Δ b i) =
      g i := by
  classical
  have hgrad (Δ : ι → ℝ) :
      spsaOneSidedGrad (fun z ↦ c₀ + ∑ j : ι, g j * z j) x Δ b i =
        ∑ j : ι, g j * (Δ j * recipPerturbVec Δ i) := by
    have hnum : (c₀ + ∑ j : ι, g j * x j) - (c₀ + ∑ j : ι, g j * (x - b • Δ) j) =
        b * ∑ j : ι, g j * Δ j := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [spsaOneSidedGrad_apply, hnum, mul_div_cancel_left₀ _ hb, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc (g j) (Δ j) (recipPerturbVec Δ i)
  simp_rw [hgrad]
  rw [rademacherExpectation_sum]
  have hterm (j : ι) : rademacherExpectation (fun Δ : ι → ℝ ↦ g j * (Δ j * recipPerturbVec Δ i)) =
      if j = i then g j else 0 := by
    rw [rademacherExpectation_const_mul, rademacherExpectation_mul_coord]; split_ifs <;> ring
  simp_rw [hterm]; simp

/-- Exact finite-step unbiasedness of one-sided SPSA on quadratic objectives: for
`φ(z) = c₀ + ∑ j, g_j * z_j + 2⁻¹ * ∑ j, ∑ k, H_{jk} * z_j * z_k` with symmetric Hessian `H` and
any nonzero step `b ≠ 0`, the third-moment quadratic perturbation terms vanish identically under the
Rademacher distribution, so `𝔼[spsaOneSidedGrad φ x Δ b i] = g_i + ∑ k, H_{ik} * x_k`. -/
theorem rademacherExpectation_spsaOneSidedGrad_quadratic (c₀ : ℝ) (g x : ι → ℝ)
    (H : ι → ι → ℝ) (hH : ∀ j k, H j k = H k j) {b : ℝ} (hb : b ≠ 0) (i : ι) :
    rademacherExpectation
        (fun Δ ↦ spsaOneSidedGrad
          (fun z ↦ c₀ + (∑ j : ι, g j * z j) + 2⁻¹ * ∑ j : ι, ∑ k : ι, H j k * z j * z k)
          x Δ b i) =
      g i + ∑ k : ι, H i k * x k := by
  classical
  set φ : (ι → ℝ) → ℝ :=
    fun z ↦ c₀ + (∑ j : ι, g j * z j) + 2⁻¹ * ∑ j : ι, ∑ k : ι, H j k * z j * z k
  have hquad_diff (Δ : ι → ℝ) :
      (∑ j : ι, ∑ k : ι, H j k * x j * x k) -
          (∑ j : ι, ∑ k : ι, H j k * (x - b • Δ) j * (x - b • Δ) k) =
        2 * b * (∑ j : ι, (∑ k : ι, H j k * x k) * Δ j) -
          b ^ 2 * ∑ j : ι, ∑ k : ι, H j k * (Δ j * Δ k) := by
    have hsymm : (∑ j : ι, ∑ k : ι, H j k * x j * Δ k) =
        ∑ j : ι, ∑ k : ι, H j k * Δ j * x k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hH k j]; ring
    have h1 : (∑ j : ι, ∑ k : ι, H j k * x j * x k) -
          (∑ j : ι, ∑ k : ι, H j k * (x - b • Δ) j * (x - b • Δ) k) =
        b * ((∑ j : ι, ∑ k : ι, H j k * x j * Δ k) + (∑ j : ι, ∑ k : ι, H j k * Δ j * x k)) -
          b ^ 2 * ∑ j : ι, ∑ k : ι, H j k * (Δ j * Δ k) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hfac : ∑ j : ι, ∑ k : ι, H j k * Δ j * x k = ∑ j : ι, (∑ k : ι, H j k * x k) * Δ j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, hsymm, hfac]; ring
  have hlin_diff (Δ : ι → ℝ) :
      (∑ j : ι, g j * x j) - (∑ j : ι, g j * (x - b • Δ) j) = b * ∑ j : ι, g j * Δ j := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hgrad (Δ : ι → ℝ) :
      spsaOneSidedGrad φ x Δ b i =
        (∑ j : ι, (g j + ∑ k : ι, H j k * x k) * (Δ j * recipPerturbVec Δ i)) -
          (2⁻¹ * b) * ∑ j : ι, ∑ k : ι, H j k * (Δ j * Δ k * recipPerturbVec Δ i) := by
    have hnum : φ x - φ (x - b • Δ) =
        b * ((∑ j : ι, (g j + ∑ k : ι, H j k * x k) * Δ j) -
          (2⁻¹ * b) * ∑ j : ι, ∑ k : ι, H j k * (Δ j * Δ k)) := by
      have hadd : (∑ j : ι, g j * Δ j) + (∑ j : ι, (∑ k : ι, H j k * x k) * Δ j) =
          ∑ j : ι, (g j + ∑ k : ι, H j k * x k) * Δ j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (add_mul _ _ _).symm
      calc φ x - φ (x - b • Δ)
          = ((∑ j : ι, g j * x j) - (∑ j : ι, g j * (x - b • Δ) j)) +
              2⁻¹ * ((∑ j : ι, ∑ k : ι, H j k * x j * x k) -
                (∑ j : ι, ∑ k : ι, H j k * (x - b • Δ) j * (x - b • Δ) k)) := by dsimp [φ]; ring
        _ = _ := by rw [hlin_diff Δ, hquad_diff Δ, ← hadd]; ring
    rw [spsaOneSidedGrad_apply, hnum, mul_div_cancel_left₀ _ hb, sub_mul, Finset.sum_mul,
      mul_assoc, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ (Δ j) (recipPerturbVec Δ i)
    · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  simp_rw [hgrad]
  rw [rademacherExpectation_sub, rademacherExpectation_const_mul, rademacherExpectation_sum,
    rademacherExpectation_sum]
  have hzero : (∑ j : ι, rademacherExpectation
      (fun Δ : ι → ℝ ↦ ∑ k : ι, H j k * (Δ j * Δ k * recipPerturbVec Δ i))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [rademacherExpectation_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [rademacherExpectation_const_mul, rademacherExpectation_quad_recip_coord, mul_zero]
  rw [hzero, mul_zero, sub_zero]
  have hterm (j : ι) : rademacherExpectation
      (fun Δ : ι → ℝ ↦ (g j + ∑ k : ι, H j k * x k) * (Δ j * recipPerturbVec Δ i)) =
      if j = i then g j + ∑ k : ι, H j k * x k else 0 := by
    rw [rademacherExpectation_const_mul, rademacherExpectation_mul_coord]; split_ifs <;> ring
  simp_rw [hterm]; simp

/-- At the fixed integer-compatible unit step `b = spsaFixedStep` (`= 1`), one-sided SPSA remains
unbiased for every quadratic objective with symmetric Hessian `H`. -/
theorem rademacherExpectation_spsaOneSidedGrad_quadratic_fixedStep (c₀ : ℝ) (g x : ι → ℝ)
    (H : ι → ι → ℝ) (hH : ∀ j k, H j k = H k j) (i : ι) :
    rademacherExpectation
        (fun Δ ↦ spsaOneSidedGrad
          (fun z ↦ c₀ + (∑ j : ι, g j * z j) + 2⁻¹ * ∑ j : ι, ∑ k : ι, H j k * z j * z k)
          x Δ spsaFixedStep i) =
      g i + ∑ k : ι, H i k * x k :=
  rademacherExpectation_spsaOneSidedGrad_quadratic c₀ g x H hH
    (by rw [spsaFixedStep_def]; exact one_ne_zero) i

/-- Spall asymptotic unbiasedness of one-sided SPSA: for any objective `φ : (ι → ℝ) → ℝ` with
Fréchet derivative `L` at `x`, as the perturbation step `b → 0` (`b ≠ 0`), the Rademacher
expectation of the `i`-th SPSA gradient coordinate converges to the exact `i`-th partial derivative
`L (Pi.single i 1)`. -/
theorem tendsto_rademacherExpectation_spsaOneSidedGrad_of_hasFDerivAt [DecidableEq ι]
    {φ : (ι → ℝ) → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ} {x : ι → ℝ} (hφ : HasFDerivAt φ L x) (i : ι) :
    Filter.Tendsto
      (fun b : ℝ ↦ rademacherExpectation (fun Δ ↦ spsaOneSidedGrad φ x Δ b i))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (L (Pi.single i 1))) := by
  have hpoint (Δ : ι → ℝ) :
      Filter.Tendsto
        (fun b : ℝ ↦ spsaOneSidedGrad φ x Δ b i)
        (nhdsWithin 0 {0}ᶜ)
        (nhds (L Δ * recipPerturbVec Δ i)) := by
    have hline0 : HasDerivAt (fun b : ℝ ↦ x - b • Δ) (0 - (1 : ℝ) • Δ) 0 :=
      (hasDerivAt_const (0 : ℝ) x).sub ((hasDerivAt_id (0 : ℝ)).smul_const Δ)
    rw [one_smul, zero_sub] at hline0
    have hφ0 : HasFDerivAt φ L (x - (0 : ℝ) • Δ) := by
      rwa [zero_smul, sub_zero]
    have hslice : HasDerivAt (fun b : ℝ ↦ φ (x - b • Δ)) (L (-Δ)) 0 :=
      hφ0.comp_hasDerivAt 0 hline0
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hslice).neg
    rw [map_neg, neg_neg] at hslope
    have hdiff :
        Filter.Tendsto (fun b : ℝ ↦ (φ x - φ (x - b • Δ)) / b)
          (nhdsWithin 0 {0}ᶜ) (nhds (L Δ)) := by
      refine hslope.congr fun b ↦ ?_
      simp only [zero_add, zero_smul, sub_zero, smul_eq_mul, div_eq_inv_mul]
      ring
    simpa only [spsaOneSidedGrad_apply] using hdiff.mul_const (recipPerturbVec Δ i)
  have hsum :
      Filter.Tendsto
        (fun b : ℝ ↦ ∑ ω : ι → Bool, spsaOneSidedGrad φ x (rademacherVec ω) b i)
        (nhdsWithin 0 {0}ᶜ)
        (nhds (∑ ω : ι → Bool, L (rademacherVec ω) * recipPerturbVec (rademacherVec ω) i)) :=
    tendsto_finset_sum_real Finset.univ fun ω _ ↦ hpoint (rademacherVec ω)
  have hexp :
      Filter.Tendsto
        (fun b : ℝ ↦ rademacherExpectation (fun Δ ↦ spsaOneSidedGrad φ x Δ b i))
        (nhdsWithin 0 {0}ᶜ)
        (nhds (rademacherExpectation (fun Δ ↦ L Δ * recipPerturbVec Δ i))) := by
    simpa only [rademacherExpectation_def] using hsum.div_const (Fintype.card (ι → Bool) : ℝ)
  have hlin :
      rademacherExpectation (fun Δ ↦ L Δ * recipPerturbVec Δ i) = L (Pi.single i 1) :=
    rademacherExpectation_linearMap_mul_recip L.toLinearMap i
  rwa [hlin] at hexp

/-- DifferentiableAt form of Spall asymptotic unbiasedness: if `φ` is Fréchet differentiable at `x`,
the expected one-sided SPSA gradient coordinate converges to `(fderiv ℝ φ x) (Pi.single i 1)` as
`b → 0` (`b ≠ 0`). -/
theorem tendsto_rademacherExpectation_spsaOneSidedGrad_of_differentiableAt [DecidableEq ι]
    {φ : (ι → ℝ) → ℝ} {x : ι → ℝ} (hφ : DifferentiableAt ℝ φ x) (i : ι) :
    Filter.Tendsto
      (fun b : ℝ ↦ rademacherExpectation (fun Δ ↦ spsaOneSidedGrad φ x Δ b i))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((fderiv ℝ φ x) (Pi.single i 1))) :=
  tendsto_rademacherExpectation_spsaOneSidedGrad_of_hasFDerivAt hφ.hasFDerivAt i

/-- Asymptotic unbiasedness of `spsaCountGrad` for the DODE arc-count discrepancy term: when the
assignment map `c` has Fréchet derivative `Lc` at `x` and `c x ≠ cObs`, as `b → 0` (`b ≠ 0`),
`𝔼[spsaCountGrad c cObs x Δ b ws]` converges to the exact analytical partial derivative of
`z ↦ countDiscrepancy (c z) cObs` at `x` in coordinate `ws`. -/
theorem tendsto_rademacherExpectation_spsaCountGrad_of_hasFDerivAt
    {W Q S : Type*} [Fintype W] [Fintype Q] [Fintype S] [DecidableEq W] [DecidableEq S]
    {c : (W × S → ℝ) → (Q × S → ℝ)} {Lc : (W × S → ℝ) →L[ℝ] (Q × S → ℝ)}
    {cObs : Q × S → ℝ} {x : W × S → ℝ}
    (hc : HasFDerivAt c Lc x) (hne : c x ≠ cObs) (ws : W × S) :
    Filter.Tendsto
      (fun b : ℝ ↦ rademacherExpectation (fun Δ ↦ spsaCountGrad c cObs x Δ b ws))
      (nhdsWithin 0 {0}ᶜ)
      (nhds
        ((∑ qs : Q × S, (c x qs - cObs qs) * Lc (Pi.single ws 1) qs) /
          (Real.sqrt (∑ qs : Q × S, (c x qs - cObs qs) ^ 2) *
            Real.sqrt (∑ qs : Q × S, (cObs qs) ^ 2)))) := by
  set S₀ : ℝ := ∑ qs : Q × S, (c x qs - cObs qs) ^ 2
  set P : Q × S → (W × S → ℝ) →L[ℝ] ℝ :=
    fun qs ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q × S ↦ ℝ) qs).comp Lc
  have hS₀_pos : 0 < S₀ := by
    have hex : ∃ qs, c x qs ≠ cObs qs := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨qs₀, hqs₀⟩
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨qs₀, Finset.mem_univ qs₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hqs₀)⟩
  have hsum_fderiv :
      HasFDerivAt (fun z : W × S → ℝ ↦ ∑ qs : Q × S, (c z qs - cObs qs) ^ 2)
        (∑ qs : Q × S, (2 * (c x qs - cObs qs)) • P qs) x := by
    have hcoord (qs : Q × S) : HasFDerivAt (fun z : W × S → ℝ ↦ (c z qs - cObs qs) ^ 2)
        ((2 * (c x qs - cObs qs)) • P qs) x := by
      have hsub : HasFDerivAt (fun z : W × S → ℝ ↦ c z qs - cObs qs) (P qs) x :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q × S ↦ ℝ) qs).hasFDerivAt).comp
          x hc).sub_const (cObs qs)
      have hpow := hsub.pow 2
      have hsmul : ((2 : ℕ) • (c x qs - cObs qs) ^ (2 - 1)) • P qs =
          (2 * (c x qs - cObs qs)) • P qs := by
        ext v
        simp only [Nat.reduceSub, pow_one, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      rwa [hsmul] at hpow
    have hsum0 := HasFDerivAt.sum fun qs (_ : qs ∈ (Finset.univ : Finset (Q × S))) ↦ hcoord qs
    rwa [show (∑ qs : Q × S, fun z : W × S → ℝ ↦ (c z qs - cObs qs) ^ 2) =
      fun z ↦ ∑ qs : Q × S, (c z qs - cObs qs) ^ 2 by ext z; simp [Finset.sum_apply]] at hsum0
  have hsqrt_fderiv :
      HasFDerivAt (fun z : W × S → ℝ ↦ Real.sqrt (∑ qs : Q × S, (c z qs - cObs qs) ^ 2))
        ((1 / (2 * Real.sqrt S₀)) • ∑ qs : Q × S, (2 * (c x qs - cObs qs)) • P qs) x :=
    (Real.hasDerivAt_sqrt hS₀_pos.ne').comp_hasFDerivAt x hsum_fderiv
  set Lcount : (W × S → ℝ) →L[ℝ] ℝ :=
    (Real.sqrt (∑ qs : Q × S, (cObs qs) ^ 2))⁻¹ •
      ((1 / (2 * Real.sqrt S₀)) • ∑ qs : Q × S, (2 * (c x qs - cObs qs)) • P qs)
  have hcount_fderiv : HasFDerivAt (fun z ↦ countDiscrepancy (c z) cObs) Lcount x := by
    rw [show (fun z : W × S → ℝ ↦ countDiscrepancy (c z) cObs) =
      fun z ↦ (Real.sqrt (∑ qs : Q × S, (cObs qs) ^ 2))⁻¹ *
        Real.sqrt (∑ qs : Q × S, (c z qs - cObs qs) ^ 2) by
      ext z; rw [countDiscrepancy_eq_sqrt_div, div_eq_inv_mul]]
    exact hsqrt_fderiv.const_mul (Real.sqrt (∑ qs : Q × S, (cObs qs) ^ 2))⁻¹
  have htend := tendsto_rademacherExpectation_spsaOneSidedGrad_of_hasFDerivAt hcount_fderiv ws
  have hval : Lcount (Pi.single ws 1) =
      (∑ qs : Q × S, (c x qs - cObs qs) * Lc (Pi.single ws 1) qs) /
        (Real.sqrt S₀ * Real.sqrt (∑ qs : Q × S, (cObs qs) ^ 2)) := by
    have hsqrt_ne : Real.sqrt S₀ ≠ 0 := (Real.sqrt_pos.mpr hS₀_pos).ne'
    simp only [Lcount, P, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [show ∑ qs : Q × S, 2 * (c x qs - cObs qs) * Lc (Pi.single ws 1) qs =
      2 * ∑ qs : Q × S, (c x qs - cObs qs) * Lc (Pi.single ws 1) qs by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    field_simp [hsqrt_ne]
  simpa only [spsaCountGrad_def, hval, S₀] using htend

/-- Exact `O(b^2)` finite-step bias formula on the univariate cubic `φ(z) = (z 0)^3` at `x = 0`:
for every `b ≠ 0`, `𝔼[spsaOneSidedGrad (fun z ↦ (z 0)^3) 0 Δ b 0] = b^2`. -/
theorem rademacherExpectation_spsaOneSidedGrad_cubic_zero {b : ℝ} (hb : b ≠ 0) :
    rademacherExpectation
        (fun Δ : Fin 1 → ℝ ↦ spsaOneSidedGrad (fun z ↦ (z 0) ^ 3) 0 Δ b 0) =
      b ^ 2 := by
  rw [rademacherExpectation_def]
  have hconst :
      (∑ ω : Fin 1 → Bool,
          spsaOneSidedGrad (fun z : Fin 1 → ℝ ↦ (z 0) ^ 3) 0 (rademacherVec ω) b 0) =
        ∑ _ω : Fin 1 → Bool, b ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hsq : rademacherSign (ω 0) ^ 4 = 1 := by
      cases ω 0 <;> norm_num
    rw [spsaOneSidedGrad_apply]
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_sub,
      recipPerturbVec_apply, rademacherVec_apply, rademacherSign_inv]
    have hnum : ((0 : ℝ) ^ 3 - (-(b * rademacherSign (ω 0))) ^ 3) / b * rademacherSign (ω 0) =
        b ^ 2 * rademacherSign (ω 0) ^ 4 := by
      field_simp [hb]
      ring
    rw [hnum, hsq, mul_one]
  rw [hconst, ← rademacherExpectation_def (fun _ ↦ b ^ 2), rademacherExpectation_const]

/-- Sharpness of the fixed unit step `b = spsaFixedStep` (`= 1`) for non-quadratic objectives:
there exists a smooth cubic objective `φ : (Fin 1 → ℝ) → ℝ` (`φ z = (z 0)^3`) at `x = 0` whose exact
partial derivative is `0`, whereas the expected one-sided SPSA gradient at `b = spsaFixedStep`
equals `1 ≠ 0`. -/
theorem exists_cubic_bias_at_unit_step :
    let φ : (Fin 1 → ℝ) → ℝ := fun z ↦ (z 0) ^ 3
    (fderiv ℝ φ 0) (Pi.single 0 1) = 0 ∧
      rademacherExpectation (fun Δ ↦ spsaOneSidedGrad φ 0 Δ spsaFixedStep 0) = 1 ∧
      rademacherExpectation (fun Δ ↦ spsaOneSidedGrad φ 0 Δ spsaFixedStep 0) ≠
        (fderiv ℝ φ 0) (Pi.single 0 1) := by
  intro φ
  have hfderiv : HasFDerivAt φ (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
    have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
    have hpow := hproj.pow 3
    have hzero :
        ((3 : ℕ) • ((0 : Fin 1 → ℝ) 0) ^ (3 - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) =
          (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) := by
      ext v
      simp
    rwa [hzero] at hpow
  have hd0 : (fderiv ℝ φ 0) (Pi.single 0 1) = 0 := by
    rw [hfderiv.fderiv, zero_apply]
  have hexp : rademacherExpectation (fun Δ ↦ spsaOneSidedGrad φ 0 Δ spsaFixedStep 0) = 1 := by
    have hb : spsaFixedStep ≠ 0 := by rw [spsaFixedStep_def]; exact one_ne_zero
    simpa [φ, spsaFixedStep_def] using rademacherExpectation_spsaOneSidedGrad_cubic_zero hb
  refine ⟨hd0, hexp, ?_⟩
  rw [hexp, hd0]
  exact one_ne_zero

end UnbiasednessAndBias

end Papers.arxiv_2202_00099.TrafficDODE
