module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Sevim and Leyla Goren-Sumer, "Consensus of Double Integrator Multiagent Systems under
Nonuniform Sampling and Changing Topology", arXiv:2212.02922 (2022-12-06),
https://arxiv.org/abs/2212.02922. Original paper copyright © 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_02922.DiscreteStability
public import PaperLib.Optimization.Control.Controllability.ContinuousSteering
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double Integrator Consensus Controller Bounds and Design Algorithm

This module formalizes Section 4 ("Main Results", `main.tex`
lines 1–132) and Section 5 ("Numerical Examples", `example.tex`
lines 1–43) of Ufuk Sevim and Leyla Goren-Sumer, *Consensus of Double Integrator Multiagent
Systems under Nonuniform Sampling and Changing Topology* (`arXiv:2212.02922v1`), proved under
standard Lean axioms.

## Main declarations

- **Double integrator continuous and sampled dynamics**: `doubleIntegratorA`,
  `doubleIntegratorB`, `doubleIntegratorF`, `doubleIntegratorG`, `doubleIntegratorS`,
  `doubleIntegratorA_sq`, `exp_smul_doubleIntegratorA`, `integral_exp_smul_doubleIntegratorA`,
  `integral_exp_smul_doubleIntegratorA_mul_B`, `doubleIntegratorB_rank`,
  `isContinuousStabilizable_doubleIntegrator`.
- **Similarity transformation and transformed closed-loop matrix**: `doubleIntegratorTransform`,
  `doubleIntegratorGain`, `doubleIntegratorGamma`, `doubleIntegratorSHat`,
  `doubleIntegratorTransform_eq_mul`, `isUnit_det_doubleIntegratorTransform`,
  `doubleIntegratorTransform_inv`, `doubleIntegratorGain_mul_transform`,
  `conj_doubleIntegratorS_eq_doubleIntegratorSHat`.
- **Sufficient controller inequalities and spectral contraction bound**:
  `SatisfiesDoubleIntegratorBounds`, `rowL1Norm_doubleIntegratorSHat_zero`,
  `rowL1Norm_doubleIntegratorSHat_one`, `colL1Norm_doubleIntegratorSHat_zero`,
  `colL1Norm_doubleIntegratorSHat_one`, `doubleIntegratorSHat_l2_opNorm_le_one_sub_mul`,
  `doubleIntegratorSHat_l2_opNorm_lt_one`, `s12_pos_feasible_counterexample`,
  `isGloballyAsymptoticallyStableDiscrete_doubleIntegratorS`.
- **Feasibility characterizations**: `ineqSystemConsistent_iff`,
  `doubleIntegratorIneqConsistent_iff`.
- **Controller design algorithm and numerical examples**: `designDoubleIntegratorParams`,
  `designDoubleIntegratorController`, `designDoubleIntegratorParams_satisfies_bounds`,
  `designDoubleIntegratorParams_satisfies_bounds_of_hbar_le_five`, `algorithm1_counterexample`,
  `designDoubleIntegratorParamsRepaired`, `designDoubleIntegratorParamsRepaired_satisfies_bounds`,
  `example1_algorithm1_controller_satisfies_bounds`,
  `example2_algorithm1_controller_satisfies_bounds`,
  `example1_rounded_caption_controller_violation`,
  `example2_rounded_caption_controller_violation`.

## Source correspondence

- `main.tex` (`arXiv:2212.02922v1`), Section 4:
  - Double integrator matrices `(A, B)`, rank and stabilizability of `(A, B)`, and sampled
    matrix `S(h, λ)` (lines 6–10): `doubleIntegratorA`, `doubleIntegratorB`, `doubleIntegratorF`,
    `doubleIntegratorG`, `doubleIntegratorS`, `exp_smul_doubleIntegratorA`,
    `integral_exp_smul_doubleIntegratorA_mul_B`, `doubleIntegratorB_rank`,
    `isContinuousStabilizable_doubleIntegrator`.
  - Similarity matrix `T` and transformed matrix `\hat{S}` (lines 13–20):
    `doubleIntegratorTransform`, `doubleIntegratorGain`, `doubleIntegratorGamma`,
    `doubleIntegratorSHat`, `doubleIntegratorTransform_eq_mul`,
    `isUnit_det_doubleIntegratorTransform`, `doubleIntegratorTransform_inv`,
    `conj_doubleIntegratorS_eq_doubleIntegratorSHat`.
  - Entry sign analysis, row/column `ℓ¹` norms, and sufficient linear-fractional inequalities
    (lines 22–67): `SatisfiesDoubleIntegratorBounds`, `rowL1Norm_doubleIntegratorSHat_zero`,
    `rowL1Norm_doubleIntegratorSHat_one`, `colL1Norm_doubleIntegratorSHat_zero`,
    `colL1Norm_doubleIntegratorSHat_one`, `doubleIntegratorSHat_l2_opNorm_le_one_sub_mul`,
    `doubleIntegratorSHat_l2_opNorm_lt_one`, `s12_pos_feasible_counterexample`,
    `isGloballyAsymptoticallyStableDiscrete_doubleIntegratorS`.
  - Lemma 6 (lines 70–87): `ineqSystemConsistent_iff`.
  - Corollary 4 (lines 89–120): `doubleIntegratorIneqConsistent_iff`.
- `example.tex` (`arXiv:2212.02922v1`), Section 5:
  - Algorithm 1 (lines 3–17): `designDoubleIntegratorParams`, `designDoubleIntegratorController`,
    `designDoubleIntegratorParams_satisfies_bounds`,
    `designDoubleIntegratorParams_satisfies_bounds_of_hbar_le_five`, `algorithm1_counterexample`,
    `designDoubleIntegratorParamsRepaired`,
    `designDoubleIntegratorParamsRepaired_satisfies_bounds`.
  - Example 1 (lines 19–32): `example1_algorithm1_controller_satisfies_bounds`,
    `example1_rounded_caption_controller_violation`.
  - Example 2 (lines 35–43): `example2_algorithm1_controller_satisfies_bounds`,
    `example2_rounded_caption_controller_violation`.

## Formalization Notes

- In `main.tex` (`arXiv:2212.02922v1`), line 45 asserts that choosing `s_{12} > 0` renders the
  entrywise `ℓ¹` contraction system (`main.tex` lines 22–23) inconsistent. In fact, at
  `μ₁ = 1`, `μ₂ = 5`, `k₁ = 1 / 5`, `k₂ = 1 / 2`, `λ = 1`, and `\bar{h} = 1`, every
  `h ∈ (0, 1)` satisfies `s_{12} = h (2 - h) / 16 > 0` together with `s_{11} > 0`, `s_{22} > 0`,
  `s_{21} < 0`, and `‖\hat{S}‖_∞, ‖\hat{S}‖_1 ≤ 1 - h / 40 < 1`
  (`s12_pos_feasible_counterexample`).
- In `example.tex` (`arXiv:2212.02922v1`), Algorithm 1 (lines 3–17) sets `Δk = 0.9 d` with fixed
  factor `0.9`. Because `a + d - c` can be smaller than `0.1 d` when `\bar{h}` is large,
  Algorithm 1 does not unconditionally satisfy the sufficient controller inequalities for all
  `\bar{h} > 0` and `0 < \lambda_2 \le \lambda_N`: at `\bar{h} = 10, \lambda_2 = \lambda_N = 1`,
  it outputs `k_1 = 473 / 6510 > 22 / 310 = a` (`algorithm1_counterexample`). Algorithm 1 succeeds
  whenever `c - (9 / 10) d < a` (in particular for all `0 < \bar{h} \le 5`,
  `designDoubleIntegratorParams_satisfies_bounds_of_hbar_le_five`), and choosing
  `Δk = d - \min\{a + d - c, d\} / 2` as in the proof of Lemma 6 restores unconditional validity
  for all `\bar{h} > 0` and `0 < \lambda_2 \le \lambda_N`
  (`designDoubleIntegratorParamsRepaired_satisfies_bounds`).
- In `example.tex` (`arXiv:2212.02922v1`), Figures 1 and 2 (lines 29 and 40) report 4-decimal
  rounded gain vectors `K = [0.0009, 0.1093]` and `K = [0.0013, 0.032]`. While the unrounded
  Algorithm 1 controllers satisfy the sufficient controller inequalities
  (`example1_algorithm1_controller_satisfies_bounds`,
  `example2_algorithm1_controller_satisfies_bounds`), rounding `K` to 4 decimal places slightly
  perturbs `k_1, k_2` outside the narrow sufficient box
  (`example1_rounded_caption_controller_violation`,
  `example2_rounded_caption_controller_violation`).
-/

@[expose] public section

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2212_02922

/-! ### 1. Double Integrator Dynamics and Discretization -/

section Dynamics

/-- Continuous-time double integrator state matrix `A = [[0, 1], [0, 0]]`, reusing
`PaperLib.Dynamics.doubleIntegratorA`. -/
abbrev doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ := PaperLib.Dynamics.doubleIntegratorA

/-- Definitional expansion of `doubleIntegratorA`. -/
theorem doubleIntegratorA_def :
    doubleIntegratorA = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 :=
  PaperLib.Dynamics.doubleIntegratorA_def

/-- Continuous-time double integrator input matrix `B = [[0], [1]]`, reusing
`PaperLib.Dynamics.doubleIntegratorB`. -/
abbrev doubleIntegratorB : Matrix (Fin 2) (Fin 1) ℝ := PaperLib.Dynamics.doubleIntegratorB

/-- Definitional expansion of `doubleIntegratorB`. -/
theorem doubleIntegratorB_def :
    doubleIntegratorB = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0 := by
  ext i j
  simp [PaperLib.Dynamics.doubleIntegratorB_def, Fin.eq_zero j]

/-- Sampled double integrator state transition matrix `F(h) = e^{A h} = [[1, h], [0, 1]]`. -/
def doubleIntegratorF (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, h], ![0, 1]]

/-- Definitional expansion of `doubleIntegratorF`. -/
theorem doubleIntegratorF_def (h : ℝ) :
    doubleIntegratorF h = Matrix.of ![![1, h], ![0, 1]] := rfl

@[simp, grind =]
theorem doubleIntegratorF_apply (h : ℝ) (i j : Fin 2) :
    doubleIntegratorF h i j = Matrix.of ![![(1 : ℝ), h], ![0, 1]] i j := rfl

/-- Sampled double integrator input matrix `G(h) = (∫_0^h e^{A τ} dτ) B = [[h² / 2], [h]]`. -/
noncomputable def doubleIntegratorG (h : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![h ^ 2 / 2], ![h]]

/-- Definitional expansion of `doubleIntegratorG`. -/
theorem doubleIntegratorG_def (h : ℝ) :
    doubleIntegratorG h = Matrix.of ![![h ^ 2 / 2], ![h]] := rfl

@[simp, grind =]
theorem doubleIntegratorG_apply (h : ℝ) (i : Fin 2) (j : Fin 1) :
    doubleIntegratorG h i j = Matrix.of ![![h ^ 2 / 2], ![h]] i j := rfl

/-- Closed-loop sampled double integrator mode matrix
`S(h, λ) = F(h) - λ G(h) K` for step size `h`, Laplacian eigenvalue `λ`, and gain `K`. -/
noncomputable def doubleIntegratorS (h lam : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  doubleIntegratorF h - lam • (doubleIntegratorG h * K)

/-- Definitional expansion of `doubleIntegratorS`. -/
theorem doubleIntegratorS_def (h lam : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    doubleIntegratorS h lam K = doubleIntegratorF h - lam • (doubleIntegratorG h * K) := rfl

@[simp, grind =]
theorem doubleIntegratorS_apply (h lam : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (i j : Fin 2) :
    doubleIntegratorS h lam K i j =
      (doubleIntegratorF h - lam • (doubleIntegratorG h * K)) i j := rfl

/-- Nilpotency of `doubleIntegratorA`: `A ^ 2 = 0`. -/
theorem doubleIntegratorA_sq : doubleIntegratorA ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubleIntegratorA_def, sq, Matrix.mul_apply]

/-- Closed-form matrix exponential `exp (h • A) = F(h)` for the double integrator. -/
theorem exp_smul_doubleIntegratorA (h : ℝ) :
    NormedSpace.exp (h • doubleIntegratorA) = doubleIntegratorF h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PaperLib.Dynamics.exp_doubleIntegratorA h]

private noncomputable def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i)

/-- Closed-form integral of the double integrator matrix exponential:
`∫ τ in 0..h, exp (τ • A) = [[h, h ^ 2 / 2], [0, h]]`. -/
theorem integral_exp_smul_doubleIntegratorA (h : ℝ) :
    (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • doubleIntegratorA)) =
      Matrix.of ![![h, h ^ 2 / 2], ![0, h]] := by
  simp_rw [exp_smul_doubleIntegratorA]
  have hcont : Continuous doubleIntegratorF := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [doubleIntegratorF_def] using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
    · have hid : Continuous (fun τ : ℝ ↦ τ) := continuous_id
      simpa [doubleIntegratorF_def] using hid
    · simpa [doubleIntegratorF_def] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    · simpa [doubleIntegratorF_def] using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
  ext i j
  have happly :
      (∫ τ in (0 : ℝ)..h, doubleIntegratorF τ) i j =
        ∫ τ in (0 : ℝ)..h, doubleIntegratorF τ i j :=
    (ContinuousLinearMap.intervalIntegral_comp_comm (entryCLM i j)
      (hcont.intervalIntegrable 0 h)).symm
  rw [happly]
  fin_cases i <;> fin_cases j
  · simp
  · have hrow01 : (fun τ : ℝ ↦ doubleIntegratorF τ 0 1) = fun τ : ℝ ↦ τ := by
      ext τ; simp
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) τ τ := by
      intro τ _
      convert ((hasDerivAt_id τ).mul (hasDerivAt_id τ)).div_const 2 using 1
      · ext t; simp [sq]
      · simp
    change (∫ τ in (0 : ℝ)..h, doubleIntegratorF τ 0 1) = h ^ 2 / 2
    rw [hrow01, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.intervalIntegrable 0 h)]
    ring
  · simp
  · simp

/-- Closed-form sampled input matrix `(∫ τ in 0..h, exp (τ • A)) * B = G(h)`. -/
theorem integral_exp_smul_doubleIntegratorA_mul_B (h : ℝ) :
    (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • doubleIntegratorA)) * doubleIntegratorB =
      doubleIntegratorG h := by
  rw [integral_exp_smul_doubleIntegratorA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubleIntegratorB_def, Matrix.mul_apply]

/-- The continuous-time double integrator input matrix `B = [[0], [1]]` has rank `1`. -/
theorem doubleIntegratorB_rank : doubleIntegratorB.rank = 1 := by
  refine le_antisymm (Matrix.rank_le_width doubleIntegratorB) ?_
  have hsub : doubleIntegratorB.submatrix (fun _ : Fin 1 ↦ (1 : Fin 2)) (id : Fin 1 → Fin 1) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [doubleIntegratorB_def]
  have hge :=
    Matrix.rank_submatrix_le doubleIntegratorB (fun _ : Fin 1 ↦ (1 : Fin 2)) (id : Fin 1 → Fin 1)
  rw [hsub, Matrix.rank_one, Fintype.card_fin] at hge
  exact hge

/-- The continuous-time double integrator pair `(A, B)` is continuously stabilizable,
witnessed by the feedback gain `K = [-1, -2]` (`A + B * K = [[0, 1], [-1, -2]]` is Hurwitz). -/
theorem isContinuousStabilizable_doubleIntegrator :
    Matrix.IsContinuousStabilizable doubleIntegratorA doubleIntegratorB := by
  rw [Matrix.isContinuousStabilizable_iff]
  refine ⟨Matrix.of ![![(-1 : ℝ), -2]], ?_⟩
  have hcl : doubleIntegratorA + doubleIntegratorB * Matrix.of ![![(-1 : ℝ), -2]] =
      Matrix.of ![![(0 : ℝ), 1], ![-1, -2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [doubleIntegratorA_def, doubleIntegratorB_def, Matrix.mul_apply]
  rw [hcl, Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by norm_num, by norm_num⟩

end Dynamics

/-! ### 2. Similarity Transformation and Transformed System Matrix -/

section SimilarityTransform

/-- Similarity transformation matrix `T = [[μ₂ - μ₁, -(μ₂ + μ₁)], [0, 2]]` parameterized by
`μ₁ < μ₂`. -/
def doubleIntegratorTransform (μ₁ μ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![μ₂ - μ₁, -(μ₂ + μ₁)], ![0, 2]]

/-- Definitional expansion of `doubleIntegratorTransform`. -/
theorem doubleIntegratorTransform_def (μ₁ μ₂ : ℝ) :
    doubleIntegratorTransform μ₁ μ₂ = Matrix.of ![![μ₂ - μ₁, -(μ₂ + μ₁)], ![0, 2]] := rfl

@[simp, grind =]
theorem doubleIntegratorTransform_apply (μ₁ μ₂ : ℝ) (i j : Fin 2) :
    doubleIntegratorTransform μ₁ μ₂ i j =
      Matrix.of ![![μ₂ - μ₁, -(μ₂ + μ₁)], ![0, 2]] i j := rfl

/-- Controller gain matrix `K = [k₁, k₂] * T⁻¹` associated with transformed parameters
`(k₁, k₂)` and similarity parameters `(μ₁, μ₂)`. -/
noncomputable def doubleIntegratorGain (μ₁ μ₂ k₁ k₂ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![k₁, k₂]] * (doubleIntegratorTransform μ₁ μ₂)⁻¹

/-- Definitional expansion of `doubleIntegratorGain`. -/
theorem doubleIntegratorGain_def (μ₁ μ₂ k₁ k₂ : ℝ) :
    doubleIntegratorGain μ₁ μ₂ k₁ k₂ =
      Matrix.of ![![k₁, k₂]] * (doubleIntegratorTransform μ₁ μ₂)⁻¹ := rfl

@[simp, grind =]
theorem doubleIntegratorGain_apply (μ₁ μ₂ k₁ k₂ : ℝ) (i : Fin 1) (j : Fin 2) :
    doubleIntegratorGain μ₁ μ₂ k₁ k₂ i j =
      (Matrix.of ![![k₁, k₂]] * (doubleIntegratorTransform μ₁ μ₂)⁻¹) i j := rfl

/-- Auxiliary ratio `γ = (μ₁ + μ₂ + h) / (μ₂ - μ₁)` appearing in `\hat{S}`. -/
noncomputable def doubleIntegratorGamma (μ₁ μ₂ h : ℝ) : ℝ :=
  (μ₁ + μ₂ + h) / (μ₂ - μ₁)

/-- Definitional expansion of `doubleIntegratorGamma`. -/
theorem doubleIntegratorGamma_def (μ₁ μ₂ h : ℝ) :
    doubleIntegratorGamma μ₁ μ₂ h = (μ₁ + μ₂ + h) / (μ₂ - μ₁) := rfl

@[simp, grind =]
theorem doubleIntegratorGamma_apply (μ₁ μ₂ h : ℝ) :
    doubleIntegratorGamma μ₁ μ₂ h = (μ₁ + μ₂ + h) / (μ₂ - μ₁) := rfl

/-- Similarity-transformed closed-loop mode matrix `\hat{S} = T⁻¹ S(h, λ) T`. -/
noncomputable def doubleIntegratorSHat (μ₁ μ₂ h lam k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - h * lam * doubleIntegratorGamma μ₁ μ₂ h * k₁ / 2,
      2 * h / (μ₂ - μ₁) - h * lam * doubleIntegratorGamma μ₁ μ₂ h * k₂ / 2],
    ![-(h * lam * k₁ / 2), 1 - h * lam * k₂ / 2]]

/-- Definitional expansion of `doubleIntegratorSHat`. -/
theorem doubleIntegratorSHat_def (μ₁ μ₂ h lam k₁ k₂ : ℝ) :
    doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂ =
      Matrix.of ![![1 - h * lam * doubleIntegratorGamma μ₁ μ₂ h * k₁ / 2,
          2 * h / (μ₂ - μ₁) - h * lam * doubleIntegratorGamma μ₁ μ₂ h * k₂ / 2],
        ![-(h * lam * k₁ / 2), 1 - h * lam * k₂ / 2]] := rfl

@[simp, grind =]
theorem doubleIntegratorSHat_apply (μ₁ μ₂ h lam k₁ k₂ : ℝ) (i j : Fin 2) :
    doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂ i j =
      Matrix.of ![![1 - h * lam * doubleIntegratorGamma μ₁ μ₂ h * k₁ / 2,
          2 * h / (μ₂ - μ₁) - h * lam * doubleIntegratorGamma μ₁ μ₂ h * k₂ / 2],
        ![-(h * lam * k₁ / 2), 1 - h * lam * k₂ / 2]] i j := rfl

/-- Matrix factorization `T = [[-μ₁, -μ₂], [1, 1]] * [[1, 1], [-1, 1]]` of
`doubleIntegratorTransform` (`main.tex` line 15). -/
theorem doubleIntegratorTransform_eq_mul (μ₁ μ₂ : ℝ) :
    Matrix.of ![![-μ₁, -μ₂], ![1, 1]] * Matrix.of ![![1, 1], ![-1, 1]] =
      doubleIntegratorTransform μ₁ μ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Whenever `μ₁ < μ₂`, `doubleIntegratorTransform μ₁ μ₂` has unit determinant `2 * (μ₂ - μ₁)`. -/
theorem isUnit_det_doubleIntegratorTransform {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂) :
    IsUnit (doubleIntegratorTransform μ₁ μ₂).det := by
  have hdet : (doubleIntegratorTransform μ₁ μ₂).det = 2 * (μ₂ - μ₁) := by
    simp [doubleIntegratorTransform_def, Matrix.det_fin_two]
    ring
  rw [hdet]
  exact IsUnit.mk0 _ (by linarith)

/-- Explicit inverse of `doubleIntegratorTransform μ₁ μ₂` for `μ₁ < μ₂`. -/
theorem doubleIntegratorTransform_inv {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂) :
    (doubleIntegratorTransform μ₁ μ₂)⁻¹ =
      Matrix.of ![![(μ₂ - μ₁)⁻¹, (μ₂ + μ₁) / (2 * (μ₂ - μ₁))], ![0, 2⁻¹]] := by
  have hne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hμ.ne'
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j
  · suffices (μ₂ - μ₁) * (μ₂ - μ₁)⁻¹ = 1 by
      simpa [doubleIntegratorTransform_def, Matrix.mul_apply, Fin.sum_univ_two]
    exact mul_inv_cancel₀ hne
  · have h01 :
        (doubleIntegratorTransform μ₁ μ₂ *
          Matrix.of ![![(μ₂ - μ₁)⁻¹, (μ₂ + μ₁) / (2 * (μ₂ - μ₁))], ![0, 2⁻¹]]) 0 1 = 0 := by
      simp [doubleIntegratorTransform_def, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hne]
      ring
    simpa using h01
  · simp [doubleIntegratorTransform_def, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [doubleIntegratorTransform_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Right-multiplying `doubleIntegratorGain μ₁ μ₂ k₁ k₂` by `doubleIntegratorTransform μ₁ μ₂`
recovers the transformed gain vector `[k₁, k₂]`. -/
theorem doubleIntegratorGain_mul_transform {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂) (k₁ k₂ : ℝ) :
    doubleIntegratorGain μ₁ μ₂ k₁ k₂ * doubleIntegratorTransform μ₁ μ₂ =
      Matrix.of ![![k₁, k₂]] := by
  rw [doubleIntegratorGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_doubleIntegratorTransform hμ), Matrix.mul_one]

/-- Similarity conjugation identity `T⁻¹ S(h, λ) T = \hat{S}` for `μ₁ < μ₂` and
`K = [k₁, k₂] * T⁻¹`. -/
theorem conj_doubleIntegratorS_eq_doubleIntegratorSHat {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂)
    (h lam k₁ k₂ : ℝ) :
    (doubleIntegratorTransform μ₁ μ₂)⁻¹ *
        doubleIntegratorS h lam (doubleIntegratorGain μ₁ μ₂ k₁ k₂) *
        doubleIntegratorTransform μ₁ μ₂ =
      doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂ := by
  have hne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hμ.ne'
  have hKT :
      doubleIntegratorGain μ₁ μ₂ k₁ k₂ * doubleIntegratorTransform μ₁ μ₂ =
        Matrix.of ![![k₁, k₂]] :=
    doubleIntegratorGain_mul_transform hμ k₁ k₂
  have hS :
      (doubleIntegratorTransform μ₁ μ₂)⁻¹ *
          doubleIntegratorS h lam (doubleIntegratorGain μ₁ μ₂ k₁ k₂) *
          doubleIntegratorTransform μ₁ μ₂ =
        (doubleIntegratorTransform μ₁ μ₂)⁻¹ * doubleIntegratorF h *
            doubleIntegratorTransform μ₁ μ₂ -
          lam • (((doubleIntegratorTransform μ₁ μ₂)⁻¹ * doubleIntegratorG h) *
            Matrix.of ![![k₁, k₂]]) := by
    rw [doubleIntegratorS_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    calc (doubleIntegratorTransform μ₁ μ₂)⁻¹ *
            (doubleIntegratorG h * doubleIntegratorGain μ₁ μ₂ k₁ k₂) *
            doubleIntegratorTransform μ₁ μ₂
        = (doubleIntegratorTransform μ₁ μ₂)⁻¹ * doubleIntegratorG h *
            (doubleIntegratorGain μ₁ μ₂ k₁ k₂ * doubleIntegratorTransform μ₁ μ₂) := by
          simp [Matrix.mul_assoc]
      _ = (doubleIntegratorTransform μ₁ μ₂)⁻¹ * doubleIntegratorG h *
            Matrix.of ![![k₁, k₂]] := by
          rw [hKT]
  rw [hS, doubleIntegratorTransform_inv hμ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubleIntegratorTransform_def, doubleIntegratorF_def, doubleIntegratorG_def] <;>
    field_simp [hne, two_ne_zero] <;> ring

end SimilarityTransform

/-! ### 3. Sufficient Controller Inequalities and Spectral Contraction Bound -/

section ContractionBounds

/-- Sufficient linear-fractional inequalities (`main.tex` lines 61–65) guaranteeing uniform
contraction of `\hat{S}(h, λ)` across all `h ∈ (0, \bar{h})` and
`λ ∈ [\lambda_2, \lambda_N]`. -/
def SatisfiesDoubleIntegratorBounds (hbar lam2 lamN μ₁ μ₂ k₁ k₂ : ℝ) : Prop :=
  (0 < k₁ ∧ k₁ < 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))) ∧
  (4 / (lam2 * (μ₁ + μ₂)) < k₂ ∧
    k₂ < min (2 / (hbar * lamN)) (4 / (lamN * (2 * μ₁ + hbar)))) ∧
  (0 < k₂ - k₁ ∧ k₂ - k₁ < 4 / (lamN * (μ₁ + μ₂ + hbar)))

/-- Definitional expansion of `SatisfiesDoubleIntegratorBounds`. -/
theorem satisfiesDoubleIntegratorBounds_def (hbar lam2 lamN μ₁ μ₂ k₁ k₂ : ℝ) :
    SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂ =
      ((0 < k₁ ∧ k₁ < 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))) ∧
       (4 / (lam2 * (μ₁ + μ₂)) < k₂ ∧
         k₂ < min (2 / (hbar * lamN)) (4 / (lamN * (2 * μ₁ + hbar)))) ∧
       (0 < k₂ - k₁ ∧ k₂ - k₁ < 4 / (lamN * (μ₁ + μ₂ + hbar)))) := rfl

@[simp, grind =]
theorem satisfiesDoubleIntegratorBounds_iff (hbar lam2 lamN μ₁ μ₂ k₁ k₂ : ℝ) :
    SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂ ↔
      (0 < k₁ ∧ k₁ < 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))) ∧
      (4 / (lam2 * (μ₁ + μ₂)) < k₂ ∧
        k₂ < min (2 / (hbar * lamN)) (4 / (lamN * (2 * μ₁ + hbar)))) ∧
      (0 < k₂ - k₁ ∧ k₂ - k₁ < 4 / (lamN * (μ₁ + μ₂ + hbar))) := Iff.rfl

private lemma doubleIntegratorSHat_zero_zero_pos {hbar lam2 lamN μ₁ μ₂ k₁ k₂ h lam : ℝ}
    (hh : h ∈ Set.Ioo 0 hbar) (hlam2 : 0 < lam2) (hlam : lam ∈ Set.Icc lam2 lamN)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    0 < doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂ 0 0 := by
  obtain ⟨h0, hhbar⟩ := hh
  obtain ⟨hl2, hlN⟩ := hlam
  obtain ⟨⟨hk1_pos, hk1_lt⟩, _, _⟩ := hk
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam2 hl2
  have hlamN_pos : 0 < lamN := lt_of_lt_of_le hlam_pos hlN
  have hhbar_pos : 0 < hbar := lt_trans h0 hhbar
  have hμ_diff : 0 < μ₂ - μ₁ := sub_pos.mpr hμ12
  have hsum_h : 0 < μ₁ + μ₂ + h := by linarith
  have hsum_hbar : 0 < μ₁ + μ₂ + hbar := by linarith
  have hden1 : 0 < hbar * lamN * (μ₁ + μ₂ + hbar) := by positivity
  have hnum_lt : h * lam * (μ₁ + μ₂ + h) < hbar * lamN * (μ₁ + μ₂ + hbar) := by
    have h1 : h * lam < hbar * lamN :=
      (mul_lt_mul_of_pos_right hhbar hlam_pos).trans_le
        (mul_le_mul_of_nonneg_left hlN hhbar_pos.le)
    exact mul_lt_mul'' h1 (by linarith) (by positivity) hsum_h.le
  have hk1_mul : hbar * lamN * (μ₁ + μ₂ + hbar) * k₁ < 2 * (μ₂ - μ₁) :=
    (lt_div_iff₀' hden1).mp hk1_lt
  have hprod : h * lam * (μ₁ + μ₂ + h) * k₁ < 2 * (μ₂ - μ₁) :=
    lt_trans (mul_lt_mul_of_pos_right hnum_lt hk1_pos) hk1_mul
  simp only [doubleIntegratorSHat_apply, doubleIntegratorGamma_apply, Matrix.of_apply,
    Matrix.cons_val_zero]
  rw [sub_pos, div_lt_one zero_lt_two]
  calc h * lam * ((μ₁ + μ₂ + h) / (μ₂ - μ₁)) * k₁
      = h * lam * (μ₁ + μ₂ + h) * k₁ / (μ₂ - μ₁) := by ring
    _ < 2 := (div_lt_iff₀ hμ_diff).mpr hprod

private lemma doubleIntegratorSHat_one_one_pos {hbar lam2 lamN μ₁ μ₂ k₁ k₂ h lam : ℝ}
    (hh : h ∈ Set.Ioo 0 hbar) (hlam2 : 0 < lam2) (hlam : lam ∈ Set.Icc lam2 lamN)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    0 < doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂ 1 1 := by
  obtain ⟨h0, hhbar⟩ := hh
  obtain ⟨hl2, hlN⟩ := hlam
  obtain ⟨_, ⟨hk2_gt, hk2_lt⟩, _⟩ := hk
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam2 hl2
  have hlamN_pos : 0 < lamN := lt_of_lt_of_le hlam_pos hlN
  have hhbar_pos : 0 < hbar := lt_trans h0 hhbar
  have hμ_sum : 0 < μ₁ + μ₂ := by linarith
  have hsum2 : 0 < lam2 * (μ₁ + μ₂) := mul_pos hlam2 hμ_sum
  have hk2_pos : 0 < k₂ := lt_trans (div_pos (by norm_num) hsum2) hk2_gt
  have hk2_lt1 : k₂ < 2 / (hbar * lamN) := (lt_min_iff.mp hk2_lt).1
  have hhl : h * lam < hbar * lamN :=
    (mul_lt_mul_of_pos_right hhbar hlam_pos).trans_le
      (mul_le_mul_of_nonneg_left hlN hhbar_pos.le)
  have hk2_mul : hbar * lamN * k₂ < 2 := (lt_div_iff₀' (by positivity)).mp hk2_lt1
  have hprod : h * lam * k₂ < 2 := lt_trans (mul_lt_mul_of_pos_right hhl hk2_pos) hk2_mul
  simp only [doubleIntegratorSHat_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  linarith

private lemma doubleIntegratorSHat_one_zero_neg {hbar lam2 lamN μ₁ μ₂ k₁ k₂ h lam : ℝ}
    (hh : h ∈ Set.Ioo 0 hbar) (hlam2 : 0 < lam2) (hlam : lam ∈ Set.Icc lam2 lamN)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂ 1 0 < 0 := by
  obtain ⟨h0, _⟩ := hh
  obtain ⟨hl2, _⟩ := hlam
  obtain ⟨⟨hk1_pos, _⟩, _, _⟩ := hk
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam2 hl2
  simp only [doubleIntegratorSHat_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  have hpos : 0 < h * lam * k₁ / 2 := by positivity
  linarith

private lemma doubleIntegratorSHat_zero_one_neg {hbar lam2 lamN μ₁ μ₂ k₁ k₂ h lam : ℝ}
    (hh : h ∈ Set.Ioo 0 hbar) (hlam2 : 0 < lam2) (hlam : lam ∈ Set.Icc lam2 lamN)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂ 0 1 < 0 := by
  obtain ⟨h0, _⟩ := hh
  obtain ⟨hl2, _⟩ := hlam
  obtain ⟨_, ⟨hk2_gt, _⟩, _⟩ := hk
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam2 hl2
  have hμ_diff : 0 < μ₂ - μ₁ := sub_pos.mpr hμ12
  have h2μ : 0 < 2 * (μ₂ - μ₁) := by linarith
  have hμ_sum : 0 < μ₁ + μ₂ := by linarith
  have hsum2 : 0 < lam2 * (μ₁ + μ₂) := mul_pos hlam2 hμ_sum
  have hk2_mul : 4 < lam2 * (μ₁ + μ₂) * k₂ := (div_lt_iff₀' hsum2).mp hk2_gt
  have hmon : lam2 * (μ₁ + μ₂) < lam * (μ₁ + μ₂ + h) :=
    (mul_le_mul_of_nonneg_right hl2 hμ_sum.le).trans_lt
      (mul_lt_mul_of_pos_left (by linarith) hlam_pos)
  have hk2_pos : 0 < k₂ := lt_trans (div_pos (by norm_num) hsum2) hk2_gt
  have hprod : 4 < lam * (μ₁ + μ₂ + h) * k₂ :=
    lt_trans hk2_mul (mul_lt_mul_of_pos_right hmon hk2_pos)
  simp only [doubleIntegratorSHat_apply, doubleIntegratorGamma_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sub_neg]
  have hrewrite :
      h * lam * ((μ₁ + μ₂ + h) / (μ₂ - μ₁)) * k₂ / 2 =
        h * (lam * (μ₁ + μ₂ + h) * k₂) / (2 * (μ₂ - μ₁)) := by
    field_simp [hμ_diff.ne']
  have hleft : 2 * h / (μ₂ - μ₁) = h * 4 / (2 * (μ₂ - μ₁)) := by
    field_simp [hμ_diff.ne']; norm_num
  rw [hrewrite, hleft]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hprod h0) h2μ

/-- Exact first-row `ℓ¹` norm of `doubleIntegratorSHat` in the admissible parameter regime. -/
theorem rowL1Norm_doubleIntegratorSHat_zero {hbar lam2 lamN μ₁ μ₂ k₁ k₂ h lam : ℝ}
    (hh : h ∈ Set.Ioo 0 hbar) (hlam2 : 0 < lam2) (hlam : lam ∈ Set.Icc lam2 lamN)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    Matrix.rowL1Norm (doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂) 0 =
      1 - h * (4 - lam * (μ₁ + μ₂ + h) * (k₂ - k₁)) / (2 * (μ₂ - μ₁)) := by
  have hs00 := doubleIntegratorSHat_zero_zero_pos hh hlam2 hlam hμ1 hμ12 hk
  have hs01 := doubleIntegratorSHat_zero_one_neg hh hlam2 hlam hμ1 hμ12 hk
  rw [Matrix.rowL1Norm_def, Fin.sum_univ_two, Real.norm_of_nonneg hs00.le,
    Real.norm_of_nonpos hs01.le]
  simp only [doubleIntegratorSHat_apply, doubleIntegratorGamma_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [sub_ne_zero.mpr hμ12.ne']
  ring

/-- Exact second-row `ℓ¹` norm of `doubleIntegratorSHat` in the admissible parameter regime. -/
theorem rowL1Norm_doubleIntegratorSHat_one {hbar lam2 lamN μ₁ μ₂ k₁ k₂ h lam : ℝ}
    (hh : h ∈ Set.Ioo 0 hbar) (hlam2 : 0 < lam2) (hlam : lam ∈ Set.Icc lam2 lamN)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    Matrix.rowL1Norm (doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂) 1 =
      1 - h * (lam * (k₂ - k₁) / 2) := by
  have hs10 := doubleIntegratorSHat_one_zero_neg hh hlam2 hlam hk
  have hs11 := doubleIntegratorSHat_one_one_pos hh hlam2 hlam hμ1 hμ12 hk
  rw [Matrix.rowL1Norm_def, Fin.sum_univ_two, Real.norm_of_nonpos hs10.le,
    Real.norm_of_nonneg hs11.le]
  simp only [doubleIntegratorSHat_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  ring

/-- Exact first-column `ℓ¹` norm of `doubleIntegratorSHat` in the admissible parameter regime. -/
theorem colL1Norm_doubleIntegratorSHat_zero {hbar lam2 lamN μ₁ μ₂ k₁ k₂ h lam : ℝ}
    (hh : h ∈ Set.Ioo 0 hbar) (hlam2 : 0 < lam2) (hlam : lam ∈ Set.Icc lam2 lamN)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    Matrix.colL1Norm (doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂) 0 =
      1 - h * (lam * (2 * μ₁ + h) * k₁ / (2 * (μ₂ - μ₁))) := by
  have hs00 := doubleIntegratorSHat_zero_zero_pos hh hlam2 hlam hμ1 hμ12 hk
  have hs10 := doubleIntegratorSHat_one_zero_neg hh hlam2 hlam hk
  rw [Matrix.colL1Norm_def, Fin.sum_univ_two, Real.norm_of_nonneg hs00.le,
    Real.norm_of_nonpos hs10.le]
  simp only [doubleIntegratorSHat_apply, doubleIntegratorGamma_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [sub_ne_zero.mpr hμ12.ne']
  ring

/-- Exact second-column `ℓ¹` norm of `doubleIntegratorSHat` in the admissible parameter regime. -/
theorem colL1Norm_doubleIntegratorSHat_one {hbar lam2 lamN μ₁ μ₂ k₁ k₂ h lam : ℝ}
    (hh : h ∈ Set.Ioo 0 hbar) (hlam2 : 0 < lam2) (hlam : lam ∈ Set.Icc lam2 lamN)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    Matrix.colL1Norm (doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂) 1 =
      1 - h * (4 - lam * (2 * μ₁ + h) * k₂) / (2 * (μ₂ - μ₁)) := by
  have hs01 := doubleIntegratorSHat_zero_one_neg hh hlam2 hlam hμ1 hμ12 hk
  have hs11 := doubleIntegratorSHat_one_one_pos hh hlam2 hlam hμ1 hμ12 hk
  rw [Matrix.colL1Norm_def, Fin.sum_univ_two, Real.norm_of_nonpos hs01.le,
    Real.norm_of_nonneg hs11.le]
  simp only [doubleIntegratorSHat_apply, doubleIntegratorGamma_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [sub_ne_zero.mpr hμ12.ne']
  ring

/-- Uniform linear spectral contraction bound (`main.tex` lines 22–67): under
`SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂`, there exists a uniform rate
`c > 0` such that `‖T⁻¹ S(h, λ) T‖ ≤ 1 - c * h` for every `h ∈ (0, \bar{h})` and every
`λ ∈ [\lambda_2, \lambda_N]`. -/
theorem doubleIntegratorSHat_l2_opNorm_le_one_sub_mul
    {hbar lam2 lamN μ₁ μ₂ k₁ k₂ : ℝ} (hhbar : 0 < hbar) (hlam2 : 0 < lam2)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    ∃ c > 0, ∀ h ∈ Set.Ioo 0 hbar, ∀ lam ∈ Set.Icc lam2 lamN,
      ‖(doubleIntegratorTransform μ₁ μ₂)⁻¹ *
          doubleIntegratorS h lam (doubleIntegratorGain μ₁ μ₂ k₁ k₂) *
          doubleIntegratorTransform μ₁ μ₂‖ ≤ 1 - c * h := by
  have ⟨⟨hk1_pos, hk1_lt⟩, ⟨hk2_gt, hk2_lt⟩, ⟨hdk_pos, hdk_lt⟩⟩ := hk
  have hμ_diff : 0 < μ₂ - μ₁ := sub_pos.mpr hμ12
  have h2μ : 0 < 2 * (μ₂ - μ₁) := by linarith
  have hμ_sum : 0 < μ₁ + μ₂ := by linarith
  have hsum2 : 0 < lam2 * (μ₁ + μ₂) := mul_pos hlam2 hμ_sum
  have hk2_pos : 0 < k₂ := lt_trans (div_pos (by norm_num) hsum2) hk2_gt
  have hlamN_pos : 0 < lamN := by
    by_contra hle
    push Not at hle
    have hneg : 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar)) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hhbar.le hle)
          (by linarith))
    linarith
  have hsum_hbar : 0 < μ₁ + μ₂ + hbar := by linarith
  have hsum_2μ1 : 0 < 2 * μ₁ + hbar := by linarith
  let c₁ : ℝ := (4 - lamN * (μ₁ + μ₂ + hbar) * (k₂ - k₁)) / (2 * (μ₂ - μ₁))
  let c₂ : ℝ := lam2 * (k₂ - k₁) / 2
  let c₃ : ℝ := lam2 * μ₁ * k₁ / (μ₂ - μ₁)
  let c₄ : ℝ := (4 - lamN * (2 * μ₁ + hbar) * k₂) / (2 * (μ₂ - μ₁))
  have hc₁ : 0 < c₁ := by
    have hmul : lamN * (μ₁ + μ₂ + hbar) * (k₂ - k₁) < 4 :=
      (lt_div_iff₀' (mul_pos hlamN_pos hsum_hbar)).mp hdk_lt
    exact div_pos (by linarith) h2μ
  have hc₂ : 0 < c₂ := by positivity
  have hc₃ : 0 < c₃ := by positivity
  have hc₄ : 0 < c₄ := by
    have hk2_lt2 : k₂ < 4 / (lamN * (2 * μ₁ + hbar)) := (lt_min_iff.mp hk2_lt).2
    have hmul : lamN * (2 * μ₁ + hbar) * k₂ < 4 :=
      (lt_div_iff₀' (mul_pos hlamN_pos hsum_2μ1)).mp hk2_lt2
    exact div_pos (by linarith) h2μ
  let c : ℝ := min (min c₁ c₂) (min c₃ c₄)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)
  refine ⟨c, hc, fun h hh lam hlam ↦ ?_⟩
  rw [conj_doubleIntegratorS_eq_doubleIntegratorSHat hμ12]
  have ⟨h0, hhbar_lt⟩ := hh
  have ⟨hl2, hlN⟩ := hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam2 hl2
  have hrow0 : Matrix.rowL1Norm (doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂) 0 ≤ 1 - c * h := by
    rw [rowL1Norm_doubleIntegratorSHat_zero hh hlam2 hlam hμ1 hμ12 hk, mul_div_assoc]
    have hmon : lam * (μ₁ + μ₂ + h) * (k₂ - k₁) ≤ lamN * (μ₁ + μ₂ + hbar) * (k₂ - k₁) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hlN (by linarith) (by linarith) hlamN_pos.le) hdk_pos.le
    have hrate : c₁ ≤ (4 - lam * (μ₁ + μ₂ + h) * (k₂ - k₁)) / (2 * (μ₂ - μ₁)) :=
      div_le_div_of_nonneg_right (by linarith) h2μ.le
    have hc_le : c ≤ (4 - lam * (μ₁ + μ₂ + h) * (k₂ - k₁)) / (2 * (μ₂ - μ₁)) :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans hrate
    nlinarith
  have hrow1 : Matrix.rowL1Norm (doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂) 1 ≤ 1 - c * h := by
    rw [rowL1Norm_doubleIntegratorSHat_one hh hlam2 hlam hμ1 hμ12 hk]
    have hrate : c₂ ≤ lam * (k₂ - k₁) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 hdk_pos.le) (by norm_num)
    have hc_le : c ≤ lam * (k₂ - k₁) / 2 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans hrate
    nlinarith
  have hcol0 : Matrix.colL1Norm (doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂) 0 ≤ 1 - c * h := by
    rw [colL1Norm_doubleIntegratorSHat_zero hh hlam2 hlam hμ1 hμ12 hk]
    have hmon : lam2 * (2 * μ₁) * k₁ ≤ lam * (2 * μ₁ + h) * k₁ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hl2 (by linarith) (by linarith) hlam_pos.le) hk1_pos.le
    have hrate : c₃ ≤ lam * (2 * μ₁ + h) * k₁ / (2 * (μ₂ - μ₁)) := by
      have hc3_eq : c₃ = lam2 * (2 * μ₁) * k₁ / (2 * (μ₂ - μ₁)) := by
        dsimp [c₃]; field_simp [hμ_diff.ne']
      rw [hc3_eq]
      exact div_le_div_of_nonneg_right hmon h2μ.le
    have hc_le : c ≤ lam * (2 * μ₁ + h) * k₁ / (2 * (μ₂ - μ₁)) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans hrate
    nlinarith
  have hcol1 : Matrix.colL1Norm (doubleIntegratorSHat μ₁ μ₂ h lam k₁ k₂) 1 ≤ 1 - c * h := by
    rw [colL1Norm_doubleIntegratorSHat_one hh hlam2 hlam hμ1 hμ12 hk, mul_div_assoc]
    have hmon : lam * (2 * μ₁ + h) * k₂ ≤ lamN * (2 * μ₁ + hbar) * k₂ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hlN (by linarith) (by linarith) hlamN_pos.le) hk2_pos.le
    have hrate : c₄ ≤ (4 - lam * (2 * μ₁ + h) * k₂) / (2 * (μ₂ - μ₁)) :=
      div_le_div_of_nonneg_right (by linarith) h2μ.le
    have hc_le : c ≤ (4 - lam * (2 * μ₁ + h) * k₂) / (2 * (μ₂ - μ₁)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans hrate
    nlinarith
  refine (l2_opNorm_le_max_rowL1_colL1 _).trans ?_
  rw [Finset.sup'_le_iff]
  intro i _
  fin_cases i
  · exact max_le hrow0 hcol0
  · exact max_le hrow1 hcol1

/-- Pointwise strict spectral contraction `‖T⁻¹ S(h, λ) T‖ < 1` for all `h ∈ (0, \bar{h})` and
`λ ∈ [\lambda_2, \lambda_N]`. -/
theorem doubleIntegratorSHat_l2_opNorm_lt_one
    {hbar lam2 lamN μ₁ μ₂ k₁ k₂ : ℝ} (hhbar : 0 < hbar) (hlam2 : 0 < lam2)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) :
    ∀ h ∈ Set.Ioo 0 hbar, ∀ lam ∈ Set.Icc lam2 lamN,
      ‖(doubleIntegratorTransform μ₁ μ₂)⁻¹ *
          doubleIntegratorS h lam (doubleIntegratorGain μ₁ μ₂ k₁ k₂) *
          doubleIntegratorTransform μ₁ μ₂‖ < 1 := by
  obtain ⟨c, hc, hbound⟩ := doubleIntegratorSHat_l2_opNorm_le_one_sub_mul hhbar hlam2 hμ1 hμ12 hk
  intro h hh lam hlam
  have hpos : 0 < c * h := mul_pos hc hh.1
  linarith [hbound h hh lam hlam]

/-- **Counterexample to the `s_{12} > 0` inconsistency claim (`main.tex`, line 45)**:
`main.tex` line 45 claims that choosing `s_{12} > 0` makes the entrywise `ℓ¹` contraction
system (`main.tex` lines 22–23) inconsistent. At `μ₁ = 1`, `μ₂ = 5`, `k₁ = 1 / 5`, `k₂ = 1 / 2`,
`λ = 1`, and `\bar{h} = 1`, for every `h ∈ (0, 1)` the entry `s_{12} = h (2 - h) / 16` is
strictly positive while `s_{11} > 0`, `s_{22} > 0`, `s_{21} < 0`, all four row and column `ℓ¹`
sums are bounded by `1 - h / 40 < 1`, and `‖\hat{S}‖ ≤ 1 - h / 40 < 1`. -/
theorem s12_pos_feasible_counterexample :
    ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      let S := doubleIntegratorSHat 1 5 h 1 (1 / 5) (1 / 2)
      0 < S 0 0 ∧ 0 < S 0 1 ∧ S 1 0 < 0 ∧ 0 < S 1 1 ∧
      (∀ i : Fin 2, Matrix.rowL1Norm S i ≤ 1 - h / 40) ∧
      (∀ j : Fin 2, Matrix.colL1Norm S j ≤ 1 - h / 20) ∧
      ‖S‖ ≤ 1 - h / 40 := by
  intro h hh
  obtain ⟨h0, h1⟩ := hh
  let S := doubleIntegratorSHat 1 5 h 1 (1 / 5) (1 / 2)
  have hs00 : S 0 0 = 1 - h * (6 + h) / 40 := by
    simp only [S, doubleIntegratorSHat_apply, doubleIntegratorGamma_apply, Matrix.of_apply,
      Matrix.cons_val_zero]
    ring
  have hs01 : S 0 1 = h * (2 - h) / 16 := by
    simp only [S, doubleIntegratorSHat_apply, doubleIntegratorGamma_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hs10 : S 1 0 = -(h / 10) := by
    simp only [S, doubleIntegratorSHat_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring
  have hs11 : S 1 1 = 1 - h / 4 := by
    simp only [S, doubleIntegratorSHat_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring
  have hpos00 : 0 < S 0 0 := by rw [hs00]; nlinarith
  have hpos01 : 0 < S 0 1 := by rw [hs01]; nlinarith
  have hneg10 : S 1 0 < 0 := by rw [hs10]; linarith
  have hpos11 : 0 < S 1 1 := by rw [hs11]; linarith
  have hrow : ∀ i : Fin 2, Matrix.rowL1Norm S i ≤ 1 - h / 40 := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [Matrix.rowL1Norm_def, Fin.sum_univ_two, Real.norm_of_nonneg hpos00.le,
        Real.norm_of_nonneg hpos01.le, hs00, hs01]
      nlinarith
    · rw [Matrix.rowL1Norm_def, Fin.sum_univ_two, Real.norm_of_nonpos hneg10.le,
        Real.norm_of_nonneg hpos11.le, hs10, hs11]
      linarith
  have hcol : ∀ j : Fin 2, Matrix.colL1Norm S j ≤ 1 - h / 20 := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [Matrix.colL1Norm_def, Fin.sum_univ_two, Real.norm_of_nonneg hpos00.le,
        Real.norm_of_nonpos hneg10.le, hs00, hs10]
      nlinarith
    · rw [Matrix.colL1Norm_def, Fin.sum_univ_two, Real.norm_of_nonneg hpos01.le,
        Real.norm_of_nonneg hpos11.le, hs01, hs11]
      nlinarith
  have hop : ‖S‖ ≤ 1 - h / 40 :=
    Matrix.l2_opNorm_le_of_rowL1_of_colL1 S (by linarith) hrow
      (fun j ↦ (hcol j).trans (by linarith))
  exact ⟨hpos00, hpos01, hneg10, hpos11, hrow, hcol, hop⟩

/-- Global asymptotic stability of the time-varying sampled double integrator mode
`k ↦ S(h_k, λ_k)` whenever `h_k ∈ (0, \bar{h})`, `λ_k ∈ [\lambda_2, \lambda_N]`,
`∑_{j < k} h_j → ∞`, and `(k₁, k₂)` satisfies `SatisfiesDoubleIntegratorBounds`. -/
theorem isGloballyAsymptoticallyStableDiscrete_doubleIntegratorS
    {hbar lam2 lamN μ₁ μ₂ k₁ k₂ : ℝ} (hhbar : 0 < hbar) (hlam2 : 0 < lam2)
    (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂)
    (hk : SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂)
    {h lam : ℕ → ℝ} (hh : ∀ n, h n ∈ Set.Ioo 0 hbar) (hlam : ∀ n, lam n ∈ Set.Icc lam2 lamN)
    (hsum : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, h j) atTop atTop) :
    IsGloballyAsymptoticallyStableDiscrete
      (fun n ↦ doubleIntegratorS (h n) (lam n) (doubleIntegratorGain μ₁ μ₂ k₁ k₂)) := by
  obtain ⟨c, hc, hbound⟩ := doubleIntegratorSHat_l2_opNorm_le_one_sub_mul hhbar hlam2 hμ1 hμ12 hk
  exact isGloballyAsymptoticallyStableDiscrete_of_linear_l2_opNorm_conj_le
    (isUnit_det_doubleIntegratorTransform hμ12) hc (fun n ↦ (hh n).1.le)
    (fun n ↦ hbound (h n) (hh n) (lam n) (hlam n)) hsum

end ContractionBounds

/-! ### 4. Feasibility Characterizations (Lemma 6 and Corollary 4) -/

section Feasibility

/-- **Lemma 6** (`main.tex` lines 70–87): for `a, b, c, d > 0`, the linear inequality system
`0 < k₁ < a`, `c < k₂ < b`, `0 < k₂ - k₁ < d` admits a real solution `(k₁, k₂)` if and only if
`b > c` and `a + d > c`. -/
theorem ineqSystemConsistent_iff {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∃ k₁ k₂ : ℝ, (0 < k₁ ∧ k₁ < a) ∧ (c < k₂ ∧ k₂ < b) ∧ (0 < k₂ - k₁ ∧ k₂ - k₁ < d)) ↔
      b > c ∧ a + d > c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k₁, k₂, ⟨_, hk1a⟩, ⟨hck2, hk2b⟩, ⟨_, hk21d⟩⟩
    exact ⟨lt_trans hck2 hk2b, by linarith⟩
  · rintro ⟨hbc, hadc⟩
    rcases le_or_gt c d with hcd | hdc
    · let α : ℝ := min a c / 2
      have hα0 : 0 < α := half_pos (lt_min ha hc)
      have hαa : α < a := by
        have hle : min a c ≤ a := min_le_left a c
        dsimp [α]; linarith
      have hαc : α < c := by
        have hle : min a c ≤ c := min_le_right a c
        dsimp [α]; linarith
      let k₂ : ℝ := (c + min (d + α) b) / 2
      have hmin_gt : c < min (d + α) b := lt_min (by linarith) hbc
      have hb_pos : 0 < min (d + α) b := lt_min (by linarith) hb
      refine ⟨α, k₂, ⟨hα0, hαa⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · dsimp [k₂]; linarith
      · have hle : min (d + α) b ≤ b := min_le_right _ _
        dsimp [k₂]; linarith
      · dsimp [k₂]; linarith
      · have hle : min (d + α) b ≤ d + α := min_le_left _ _
        dsimp [k₂]; linarith
    · let ε : ℝ := min (a + d - c) d / 2
      have hε0 : 0 < ε := half_pos (lt_min (by linarith) hd)
      have hε_adc : ε < a + d - c := by
        have hle : min (a + d - c) d ≤ a + d - c := min_le_left _ _
        dsimp [ε]; linarith
      have hε_d : ε < d := by
        have hle : min (a + d - c) d ≤ d := min_le_right _ _
        dsimp [ε]; linarith
      let k₁ : ℝ := (c - d + ε + min a (b - d + ε)) / 2
      have hlow_pos : 0 < c - d + ε := by linarith
      have hlow_lt : c - d + ε < min a (b - d + ε) := lt_min (by linarith) (by linarith)
      refine ⟨k₁, k₁ + d - ε, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · dsimp [k₁]; linarith
      · have hle : min a (b - d + ε) ≤ a := min_le_left _ _
        dsimp [k₁]; linarith
      · dsimp [k₁]; linarith
      · have hle : min a (b - d + ε) ≤ b - d + ε := min_le_right _ _
        dsimp [k₁]; linarith
      · linarith
      · linarith

/-- **Corollary 4** (`main.tex` lines 89–120): for `0 < \bar{h}`, `0 < \lambda_2`,
`0 < \lambda_N`, and `0 < \mu_1 < \mu_2`, the controller inequalities
`SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂` admit a solution `(k₁, k₂)` if and
only if `(μ₁ + μ₂) / (hbar + max hbar (2 * μ₁)) > lamN / lam2`. -/
theorem doubleIntegratorIneqConsistent_iff {hbar lam2 lamN μ₁ μ₂ : ℝ}
    (hh : 0 < hbar) (hl2 : 0 < lam2) (hlN : 0 < lamN) (hμ1 : 0 < μ₁) (hμ12 : μ₁ < μ₂) :
    (∃ k₁ k₂ : ℝ, SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) ↔
      (μ₁ + μ₂) / (hbar + max hbar (2 * μ₁)) > lamN / lam2 := by
  have hμ_diff : 0 < μ₂ - μ₁ := sub_pos.mpr hμ12
  have hμ_sum : 0 < μ₁ + μ₂ := by linarith
  have hsum_h : 0 < μ₁ + μ₂ + hbar := by linarith
  have hsum_max : 0 < hbar + max hbar (2 * μ₁) := by linarith [le_max_left hbar (2 * μ₁)]
  have hsum_2μ1 : 0 < 2 * μ₁ + hbar := by linarith
  have ha_pos : 0 < hbar * lamN * (μ₁ + μ₂ + hbar) := mul_pos (mul_pos hh hlN) hsum_h
  have hb_pos : 0 < lamN * (hbar + max hbar (2 * μ₁)) := mul_pos hlN hsum_max
  have hc_pos : 0 < lam2 * (μ₁ + μ₂) := mul_pos hl2 hμ_sum
  have hd_pos : 0 < lamN * (μ₁ + μ₂ + hbar) := mul_pos hlN hsum_h
  let a : ℝ := 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))
  let b : ℝ := 4 / (lamN * (hbar + max hbar (2 * μ₁)))
  let c : ℝ := 4 / (lam2 * (μ₁ + μ₂))
  let d : ℝ := 4 / (lamN * (μ₁ + μ₂ + hbar))
  have hb_eq : min (2 / (hbar * lamN)) (4 / (lamN * (2 * μ₁ + hbar))) = b := by
    rcases le_total (2 * μ₁) hbar with hle | hle
    · have hmax : max hbar (2 * μ₁) = hbar := max_eq_left hle
      have hmin_le : 2 / (hbar * lamN) ≤ 4 / (lamN * (2 * μ₁ + hbar)) := by
        rw [div_le_div_iff₀ (mul_pos hh hlN) (mul_pos hlN hsum_2μ1)]
        nlinarith
      rw [min_eq_left hmin_le]
      dsimp [b]
      rw [hmax]
      field_simp [hh.ne', hlN.ne']
      norm_num
    · have hmax : max hbar (2 * μ₁) = 2 * μ₁ := max_eq_right hle
      have hmin_le : 4 / (lamN * (2 * μ₁ + hbar)) ≤ 2 / (hbar * lamN) := by
        rw [div_le_div_iff₀ (mul_pos hlN hsum_2μ1) (mul_pos hh hlN)]
        nlinarith
      rw [min_eq_right hmin_le]
      dsimp [b]
      rw [hmax]
      ring_nf
  have heq :
      (∃ k₁ k₂ : ℝ, SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂) ↔
        ∃ k₁ k₂ : ℝ, (0 < k₁ ∧ k₁ < a) ∧ (c < k₂ ∧ k₂ < b) ∧ (0 < k₂ - k₁ ∧ k₂ - k₁ < d) := by
    simp only [satisfiesDoubleIntegratorBounds_iff, a, c, d, hb_eq]
  have ha : 0 < a := div_pos (by linarith) ha_pos
  have hb : 0 < b := div_pos (by norm_num) hb_pos
  have hc : 0 < c := div_pos (by norm_num) hc_pos
  have hd : 0 < d := div_pos (by norm_num) hd_pos
  rw [heq, ineqSystemConsistent_iff ha hb hc hd]
  have hbad : b ≤ a + d := by
    have had : a + d = (2 * (μ₂ - μ₁) + 4 * hbar) / (hbar * lamN * (μ₁ + μ₂ + hbar)) := by
      dsimp [a, d]
      field_simp [hh.ne', hlN.ne', hsum_h.ne']
    rw [had]
    dsimp [b]
    rw [div_le_div_iff₀ hb_pos ha_pos]
    rcases le_total (2 * μ₁) hbar with hle | hle
    · rw [max_eq_left hle]
      have hnn : 0 ≤ lamN * (4 * hbar * (hbar - 2 * μ₁)) := by positivity
      linarith [show (2 * (μ₂ - μ₁) + 4 * hbar) * (lamN * (hbar + hbar)) -
        4 * (hbar * lamN * (μ₁ + μ₂ + hbar)) = lamN * (4 * hbar * (hbar - 2 * μ₁)) by ring]
    · rw [max_eq_right hle]
      have hnn : 0 ≤ lamN * (2 * (μ₂ - μ₁) * (2 * μ₁ - hbar)) := by positivity
      linarith [show (2 * (μ₂ - μ₁) + 4 * hbar) * (lamN * (hbar + 2 * μ₁)) -
        4 * (hbar * lamN * (μ₁ + μ₂ + hbar)) =
          lamN * (2 * (μ₂ - μ₁) * (2 * μ₁ - hbar)) by ring]
  have hbc_equiv : b > c ↔ (μ₁ + μ₂) / (hbar + max hbar (2 * μ₁)) > lamN / lam2 := by
    dsimp [b, c]
    rw [gt_iff_lt, gt_iff_lt, div_lt_div_iff₀ hc_pos hb_pos, div_lt_div_iff₀ hl2 hsum_max]
    constructor <;> intro h <;> nlinarith
  refine ⟨fun ⟨hbc, _⟩ ↦ hbc_equiv.mp hbc, fun h ↦ ?_⟩
  have hbc := hbc_equiv.mpr h
  exact ⟨hbc, lt_of_lt_of_le hbc hbad⟩

end Feasibility

/-! ### 5. Controller Design Algorithm (Algorithm 1) and Numerical Examples -/

section AlgorithmAndExamples

/-- **Algorithm 1** (`example.tex` lines 3–17): computes `(μ₁, μ₂, k₁, k₂)` from
`(\bar{h}, \lambda_2, \lambda_N)` via `μ₁ = \bar{h} / 2`,
`μ₂ = -μ₁ + 2 \bar{h} \lambda_N / \lambda_2 + 1`, `Δk = (9 / 10) d`,
`k₁ = (\min\{a, b - Δk\} + \max\{0, c - Δk\}) / 2`, and `k₂ = k₁ + Δk`. -/
noncomputable def designDoubleIntegratorParams (hbar lam2 lamN : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let μ₁ := hbar / 2
  let μ₂ := -μ₁ + 2 * hbar * lamN / lam2 + 1
  let a := 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))
  let b := 4 / (lamN * (hbar + max hbar (2 * μ₁)))
  let c := 4 / (lam2 * (μ₁ + μ₂))
  let d := 4 / (lamN * (μ₁ + μ₂ + hbar))
  let Δk := (9 / 10 : ℝ) * d
  let k₁ := (min a (b - Δk) + max 0 (c - Δk)) / 2
  let k₂ := k₁ + Δk
  (μ₁, μ₂, k₁, k₂)

/-- Definitional expansion of `designDoubleIntegratorParams`. -/
theorem designDoubleIntegratorParams_def (hbar lam2 lamN : ℝ) :
    designDoubleIntegratorParams hbar lam2 lamN =
      let μ₁ := hbar / 2
      let μ₂ := -μ₁ + 2 * hbar * lamN / lam2 + 1
      let a := 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))
      let b := 4 / (lamN * (hbar + max hbar (2 * μ₁)))
      let c := 4 / (lam2 * (μ₁ + μ₂))
      let d := 4 / (lamN * (μ₁ + μ₂ + hbar))
      let Δk := (9 / 10 : ℝ) * d
      let k₁ := (min a (b - Δk) + max 0 (c - Δk)) / 2
      let k₂ := k₁ + Δk
      (μ₁, μ₂, k₁, k₂) := rfl

/-- Controller gain matrix `K = [k₁, k₂] * T⁻¹` produced by Algorithm 1. -/
noncomputable def designDoubleIntegratorController (hbar lam2 lamN : ℝ) :
    Matrix (Fin 1) (Fin 2) ℝ :=
  let p := designDoubleIntegratorParams hbar lam2 lamN
  doubleIntegratorGain p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Definitional expansion of `designDoubleIntegratorController`. -/
theorem designDoubleIntegratorController_def (hbar lam2 lamN : ℝ) :
    designDoubleIntegratorController hbar lam2 lamN =
      let p := designDoubleIntegratorParams hbar lam2 lamN
      doubleIntegratorGain p.1 p.2.1 p.2.2.1 p.2.2.2 := rfl

/-- Exact correctness criterion for Algorithm 1 (`example.tex` lines 3–17): for `0 < \bar{h}` and
`0 < \lambda_2 \le \lambda_N`, Algorithm 1 produces `0 < μ₁ < μ₂` and satisfies
`SatisfiesDoubleIntegratorBounds hbar lam2 lamN μ₁ μ₂ k₁ k₂` whenever `c - (9 / 10) d < a`. -/
theorem designDoubleIntegratorParams_satisfies_bounds {hbar lam2 lamN : ℝ}
    (hh : 0 < hbar) (hl2 : 0 < lam2) (hl2N : lam2 ≤ lamN)
    (hmargin :
      let μ₁ := hbar / 2
      let μ₂ := -μ₁ + 2 * hbar * lamN / lam2 + 1
      let a := 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))
      let c := 4 / (lam2 * (μ₁ + μ₂))
      let d := 4 / (lamN * (μ₁ + μ₂ + hbar))
      c - (9 / 10 : ℝ) * d < a) :
    let p := designDoubleIntegratorParams hbar lam2 lamN
    0 < p.1 ∧ p.1 < p.2.1 ∧
      SatisfiesDoubleIntegratorBounds hbar lam2 lamN p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  dsimp only [designDoubleIntegratorParams] at hmargin ⊢
  set μ₁ : ℝ := hbar / 2
  set μ₂ : ℝ := -μ₁ + 2 * hbar * lamN / lam2 + 1
  set a : ℝ := 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))
  set b : ℝ := 4 / (lamN * (hbar + max hbar (2 * μ₁)))
  set c : ℝ := 4 / (lam2 * (μ₁ + μ₂))
  set d : ℝ := 4 / (lamN * (μ₁ + μ₂ + hbar))
  set Δk : ℝ := (9 / 10 : ℝ) * d
  set k₁ : ℝ := (min a (b - Δk) + max 0 (c - Δk)) / 2
  have hlamN : 0 < lamN := lt_of_lt_of_le hl2 hl2N
  have hratio : 1 ≤ lamN / lam2 := (one_le_div hl2).mpr hl2N
  have hμ1 : 0 < μ₁ := half_pos hh
  have h2μ1 : 2 * μ₁ = hbar := by dsimp [μ₁]; ring
  have hμ12 : μ₁ < μ₂ := by
    have : hbar ≤ hbar * (lamN / lam2) := le_mul_of_one_le_right hh.le hratio
    dsimp [μ₂, μ₁] at *
    linarith [show 2 * hbar * lamN / lam2 = 2 * (hbar * (lamN / lam2)) by ring]
  have hsum_eq : μ₁ + μ₂ = 2 * hbar * lamN / lam2 + 1 := by dsimp [μ₂]; ring
  have hsum_pos : 0 < μ₁ + μ₂ := by rw [hsum_eq]; positivity
  have hsum_gt : 2 * hbar < μ₁ + μ₂ := by
    have : hbar ≤ hbar * (lamN / lam2) := le_mul_of_one_le_right hh.le hratio
    rw [hsum_eq]
    linarith [show 2 * hbar * lamN / lam2 = 2 * (hbar * (lamN / lam2)) by ring]
  have hb_simp : b = 2 / (hbar * lamN) := by
    dsimp [b]
    rw [h2μ1, max_self]
    field_simp [hh.ne', hlamN.ne']
    norm_num
  have hb_min : min (2 / (hbar * lamN)) (4 / (lamN * (2 * μ₁ + hbar))) = b := by
    rw [hb_simp, min_eq_left_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have ha : 0 < a := by dsimp [a]; have := sub_pos.mpr hμ12; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hΔk_pos : 0 < Δk := by dsimp [Δk]; positivity
  have hΔk_lt_d : Δk < d := by dsimp [Δk]; linarith
  have hd_lt_b : d < b := by
    rw [hb_simp]
    dsimp [d]
    have h4 : (2 : ℝ) / (hbar * lamN) = 4 / (lamN * (2 * hbar)) := by
      field_simp [hh.ne', hlamN.ne']; norm_num
    rw [h4]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  have hcb : c < b := by
    rw [hb_simp]
    dsimp [c]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : lam2 * (μ₁ + μ₂) = 2 * hbar * lamN + lam2 := by
      rw [hsum_eq]
      field_simp [hl2.ne']
    nlinarith
  have hlow_lt_high : max 0 (c - Δk) < min a (b - Δk) :=
    max_lt (lt_min ha (by linarith)) (lt_min hmargin (by linarith))
  have hk1_gt_low : max 0 (c - Δk) < k₁ := by dsimp [k₁]; linarith
  have hk1_lt_high : k₁ < min a (b - Δk) := by dsimp [k₁]; linarith
  refine ⟨hμ1, hμ12, ?_⟩
  rw [satisfiesDoubleIntegratorBounds_iff, hb_min]
  refine ⟨⟨(le_max_left 0 (c - Δk)).trans_lt hk1_gt_low,
      hk1_lt_high.trans_le (min_le_left a (b - Δk))⟩,
    ⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · have : c - Δk < k₁ := (le_max_right 0 (c - Δk)).trans_lt hk1_gt_low
    linarith
  · have : k₁ < b - Δk := hk1_lt_high.trans_le (min_le_right a (b - Δk))
    linarith

/-- Algorithm 1 unconditionally succeeds whenever `0 < \bar{h} \le 5` and
`0 < \lambda_2 \le \lambda_N`. -/
theorem designDoubleIntegratorParams_satisfies_bounds_of_hbar_le_five
    {hbar lam2 lamN : ℝ} (hh : 0 < hbar) (hh5 : hbar ≤ 5) (hl2 : 0 < lam2) (hl2N : lam2 ≤ lamN) :
    let p := designDoubleIntegratorParams hbar lam2 lamN
    0 < p.1 ∧ p.1 < p.2.1 ∧
      SatisfiesDoubleIntegratorBounds hbar lam2 lamN p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine designDoubleIntegratorParams_satisfies_bounds hh hl2 hl2N ?_
  dsimp only
  set μ₁ : ℝ := hbar / 2
  set μ₂ : ℝ := -μ₁ + 2 * hbar * lamN / lam2 + 1
  have hlamN : 0 < lamN := lt_of_lt_of_le hl2 hl2N
  have hsum : μ₁ + μ₂ = 2 * hbar * lamN / lam2 + 1 := by dsimp [μ₂]; ring
  have hdiff : μ₂ - μ₁ = 2 * hbar * lamN / lam2 + 1 - hbar := by dsimp [μ₂, μ₁]; ring
  have hsum_h : μ₁ + μ₂ + hbar = 2 * hbar * lamN / lam2 + 1 + hbar := by linarith
  have hsum_pos : 0 < μ₁ + μ₂ := by rw [hsum]; positivity
  have hsum_h_pos : 0 < μ₁ + μ₂ + hbar := by rw [hsum_h]; positivity
  rw [sub_lt_iff_lt_add]
  have hrhs :
      2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar)) +
          9 / 10 * (4 / (lamN * (μ₁ + μ₂ + hbar))) =
        (2 * (μ₂ - μ₁) + (18 / 5) * hbar) / (hbar * lamN * (μ₁ + μ₂ + hbar)) := by
    field_simp [hh.ne', hlamN.ne', hsum_h_pos.ne']
    ring
  rw [hrhs, div_lt_div_iff₀ (by positivity) (by positivity)]
  set X : ℝ := 2 * hbar * lamN / lam2 + 1
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hlamX : 2 * hbar * lamN = lam2 * (X - 1) := by
    dsimp [X]; field_simp [hl2.ne']; ring
  simp only [hsum, hdiff]
  change 4 * (hbar * lamN * (X + hbar)) <
    (2 * (X - hbar) + 18 / 5 * hbar) * (lam2 * X)
  have hleft_eq : 4 * (hbar * lamN * (X + hbar)) = 2 * lam2 * (X - 1) * (X + hbar) := by
    calc 4 * (hbar * lamN * (X + hbar)) = 2 * (2 * hbar * lamN) * (X + hbar) := by ring
      _ = 2 * (lam2 * (X - 1)) * (X + hbar) := by rw [hlamX]
      _ = 2 * lam2 * (X - 1) * (X + hbar) := by ring
  rw [hleft_eq]
  have hdiff_pos : 0 < lam2 * (2 * hbar + (2 - 2 / 5 * hbar) * X) := by
    have : 0 ≤ (2 - 2 / 5 * hbar) * X := mul_nonneg (by linarith) hX_pos.le
    positivity
  linarith [show (2 * (X - hbar) + 18 / 5 * hbar) * (lam2 * X) -
    2 * lam2 * (X - 1) * (X + hbar) = lam2 * (2 * hbar + (2 - 2 / 5 * hbar) * X) by ring]

/-- Counterexample showing that Algorithm 1 (`example.tex` lines 3–17) fails for large `\bar{h}`:
at `\bar{h} = 10, \lambda_2 = \lambda_N = 1`, `k_1 = 473 / 6510 > 22 / 310 = a`, violating
`SatisfiesDoubleIntegratorBounds`. -/
theorem algorithm1_counterexample :
    let p := designDoubleIntegratorParams 10 1 1
    ¬ SatisfiesDoubleIntegratorBounds 10 1 1 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  dsimp only [designDoubleIntegratorParams, satisfiesDoubleIntegratorBounds_iff]
  norm_num

/-- Repaired controller design algorithm replacing `Δk = 0.9 d` in Algorithm 1 by
`Δk = d - \min\{a + d - c, d\} / 2` (as in Lemma 6), valid unconditionally for all `\bar{h} > 0`
and `0 < \lambda_2 \le \lambda_N`. -/
noncomputable def designDoubleIntegratorParamsRepaired (hbar lam2 lamN : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let μ₁ := hbar / 2
  let μ₂ := -μ₁ + 2 * hbar * lamN / lam2 + 1
  let a := 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))
  let b := 4 / (lamN * (hbar + max hbar (2 * μ₁)))
  let c := 4 / (lam2 * (μ₁ + μ₂))
  let d := 4 / (lamN * (μ₁ + μ₂ + hbar))
  let Δk := d - min (a + d - c) d / 2
  let k₁ := (min a (b - Δk) + max 0 (c - Δk)) / 2
  let k₂ := k₁ + Δk
  (μ₁, μ₂, k₁, k₂)

/-- Definitional expansion of `designDoubleIntegratorParamsRepaired`. -/
theorem designDoubleIntegratorParamsRepaired_def (hbar lam2 lamN : ℝ) :
    designDoubleIntegratorParamsRepaired hbar lam2 lamN =
      let μ₁ := hbar / 2
      let μ₂ := -μ₁ + 2 * hbar * lamN / lam2 + 1
      let a := 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))
      let b := 4 / (lamN * (hbar + max hbar (2 * μ₁)))
      let c := 4 / (lam2 * (μ₁ + μ₂))
      let d := 4 / (lamN * (μ₁ + μ₂ + hbar))
      let Δk := d - min (a + d - c) d / 2
      let k₁ := (min a (b - Δk) + max 0 (c - Δk)) / 2
      let k₂ := k₁ + Δk
      (μ₁, μ₂, k₁, k₂) := rfl

/-- Unconditional validity of `designDoubleIntegratorParamsRepaired` for all `0 < \bar{h}` and
`0 < \lambda_2 \le \lambda_N`. -/
theorem designDoubleIntegratorParamsRepaired_satisfies_bounds
    {hbar lam2 lamN : ℝ} (hh : 0 < hbar) (hl2 : 0 < lam2) (hl2N : lam2 ≤ lamN) :
    let p := designDoubleIntegratorParamsRepaired hbar lam2 lamN
    0 < p.1 ∧ p.1 < p.2.1 ∧
      SatisfiesDoubleIntegratorBounds hbar lam2 lamN p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  dsimp only [designDoubleIntegratorParamsRepaired]
  set μ₁ : ℝ := hbar / 2
  set μ₂ : ℝ := -μ₁ + 2 * hbar * lamN / lam2 + 1
  set a : ℝ := 2 * (μ₂ - μ₁) / (hbar * lamN * (μ₁ + μ₂ + hbar))
  set b : ℝ := 4 / (lamN * (hbar + max hbar (2 * μ₁)))
  set c : ℝ := 4 / (lam2 * (μ₁ + μ₂))
  set d : ℝ := 4 / (lamN * (μ₁ + μ₂ + hbar))
  set ε : ℝ := min (a + d - c) d / 2
  set Δk : ℝ := d - ε
  set k₁ : ℝ := (min a (b - Δk) + max 0 (c - Δk)) / 2
  have hlamN : 0 < lamN := lt_of_lt_of_le hl2 hl2N
  have hratio : 1 ≤ lamN / lam2 := (one_le_div hl2).mpr hl2N
  have hμ1 : 0 < μ₁ := half_pos hh
  have h2μ1 : 2 * μ₁ = hbar := by dsimp [μ₁]; ring
  have hμ12 : μ₁ < μ₂ := by
    have : hbar ≤ hbar * (lamN / lam2) := le_mul_of_one_le_right hh.le hratio
    dsimp [μ₂, μ₁] at *
    linarith [show 2 * hbar * lamN / lam2 = 2 * (hbar * (lamN / lam2)) by ring]
  have hsum_eq : μ₁ + μ₂ = 2 * hbar * lamN / lam2 + 1 := by dsimp [μ₂]; ring
  have hsum_pos : 0 < μ₁ + μ₂ := by rw [hsum_eq]; positivity
  have hsum_gt : 2 * hbar < μ₁ + μ₂ := by
    have : hbar ≤ hbar * (lamN / lam2) := le_mul_of_one_le_right hh.le hratio
    rw [hsum_eq]
    linarith [show 2 * hbar * lamN / lam2 = 2 * (hbar * (lamN / lam2)) by ring]
  have hb_simp : b = 2 / (hbar * lamN) := by
    dsimp [b]
    rw [h2μ1, max_self]
    field_simp [hh.ne', hlamN.ne']
    norm_num
  have hb_min : min (2 / (hbar * lamN)) (4 / (lamN * (2 * μ₁ + hbar))) = b := by
    rw [hb_simp, min_eq_left_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have ha : 0 < a := by dsimp [a]; have := sub_pos.mpr hμ12; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hd_lt_b : d < b := by
    rw [hb_simp]
    dsimp [d]
    have h4 : (2 : ℝ) / (hbar * lamN) = 4 / (lamN * (2 * hbar)) := by
      field_simp [hh.ne', hlamN.ne']; norm_num
    rw [h4]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  have hcb : c < b := by
    rw [hb_simp]
    dsimp [c]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : lam2 * (μ₁ + μ₂) = 2 * hbar * lamN + lam2 := by
      rw [hsum_eq]
      field_simp [hl2.ne']
    nlinarith
  have hnec : (μ₁ + μ₂) / (hbar + max hbar (2 * μ₁)) > lamN / lam2 := by
    rw [h2μ1, max_self, gt_iff_lt, div_lt_div_iff₀ hl2 (by linarith)]
    have hmul : lam2 * (μ₁ + μ₂) = 2 * hbar * lamN + lam2 := by
      rw [hsum_eq]
      field_simp [hl2.ne']
    nlinarith
  obtain ⟨k₁', k₂', hk1', hk2', hdk'⟩ :=
    (doubleIntegratorIneqConsistent_iff hh hl2 hlamN hμ1 hμ12).mpr hnec
  rw [hb_min] at hk2'
  have hadc : c < a + d := by linarith [hk1'.2, hk2'.1, hdk'.2]
  have hε0 : 0 < ε := half_pos (lt_min (by linarith) hd)
  have hε_adc : ε < a + d - c := by
    have hle : min (a + d - c) d ≤ a + d - c := min_le_left _ _
    dsimp [ε]; linarith
  have hε_d : ε < d := by
    have hle : min (a + d - c) d ≤ d := min_le_right _ _
    dsimp [ε]; linarith
  have hlow_lt_high : max 0 (c - Δk) < min a (b - Δk) :=
    max_lt (lt_min ha (by dsimp [Δk]; linarith))
      (lt_min (by dsimp [Δk]; linarith) (by dsimp [Δk]; linarith))
  have hk1_gt_low : max 0 (c - Δk) < k₁ := by dsimp [k₁]; linarith
  have hk1_lt_high : k₁ < min a (b - Δk) := by dsimp [k₁]; linarith
  refine ⟨hμ1, hμ12, ?_⟩
  rw [satisfiesDoubleIntegratorBounds_iff, hb_min]
  refine ⟨⟨(le_max_left 0 (c - Δk)).trans_lt hk1_gt_low,
      hk1_lt_high.trans_le (min_le_left a (b - Δk))⟩,
    ⟨?_, ?_⟩, ⟨by dsimp [Δk]; linarith, by dsimp [Δk]; linarith⟩⟩
  · have : c - Δk < k₁ := (le_max_right 0 (c - Δk)).trans_lt hk1_gt_low
    linarith
  · have : k₁ < b - Δk := hk1_lt_high.trans_le (min_le_right a (b - Δk))
    linarith

/-- **Example 1** (`example.tex` lines 19–32): for `\bar{h} = 3`, `\lambda_2 = 0.3`,
`\lambda_N = 6`, Algorithm 1 yields `μ₁ = 3 / 2`, `μ₂ = 239 / 2`, and a gain matrix
`designDoubleIntegratorController 3 (3 / 10) 6` satisfying `SatisfiesDoubleIntegratorBounds`
and uniform linear contraction on `(0, 3) × [0.3, 6]`. -/
theorem example1_algorithm1_controller_satisfies_bounds :
    let p := designDoubleIntegratorParams 3 (3 / 10) 6
    p.1 = 3 / 2 ∧ p.2.1 = 239 / 2 ∧
    designDoubleIntegratorController 3 (3 / 10) 6 =
      doubleIntegratorGain (3 / 2) (239 / 2) p.2.2.1 p.2.2.2 ∧
    SatisfiesDoubleIntegratorBounds 3 (3 / 10) 6 (3 / 2) (239 / 2) p.2.2.1 p.2.2.2 ∧
    ∃ c > 0, ∀ h ∈ Set.Ioo (0 : ℝ) 3, ∀ lam ∈ Set.Icc (3 / 10 : ℝ) 6,
      ‖(doubleIntegratorTransform (3 / 2) (239 / 2))⁻¹ *
          doubleIntegratorS h lam (designDoubleIntegratorController 3 (3 / 10) 6) *
          doubleIntegratorTransform (3 / 2) (239 / 2)‖ ≤ 1 - c * h := by
  have h1 : (designDoubleIntegratorParams 3 (3 / 10) 6).1 = 3 / 2 := by
    dsimp only [designDoubleIntegratorParams]
  have h2 : (designDoubleIntegratorParams 3 (3 / 10) 6).2.1 = 239 / 2 := by
    dsimp only [designDoubleIntegratorParams]; norm_num
  obtain ⟨hμ1, hμ12, hb⟩ :=
    designDoubleIntegratorParams_satisfies_bounds_of_hbar_le_five
      (by norm_num : (0 : ℝ) < 3) (by norm_num) (by norm_num : (0 : ℝ) < 3 / 10)
      (by norm_num : (3 / 10 : ℝ) ≤ 6)
  rw [h1] at hμ1
  rw [h2] at hμ12 hb
  have hK : designDoubleIntegratorController 3 (3 / 10) 6 =
      doubleIntegratorGain (3 / 2) (239 / 2)
        (designDoubleIntegratorParams 3 (3 / 10) 6).2.2.1
        (designDoubleIntegratorParams 3 (3 / 10) 6).2.2.2 := by
    dsimp only [designDoubleIntegratorController]
    rw [h1, h2]
  refine ⟨h1, h2, hK, hb, ?_⟩
  rw [hK]
  exact doubleIntegratorSHat_l2_opNorm_le_one_sub_mul
    (by norm_num) (by norm_num) hμ1 hμ12 hb

/-- **Example 2** (`example.tex` lines 35–43): for `\bar{h} = 1`, `\lambda_2 = 5`,
`\lambda_N = 60`, Algorithm 1 yields `μ₁ = 1 / 2`, `μ₂ = 49 / 2`, and a gain matrix
`designDoubleIntegratorController 1 5 60` satisfying `SatisfiesDoubleIntegratorBounds`
and uniform linear contraction on `(0, 1) × [5, 60]`. -/
theorem example2_algorithm1_controller_satisfies_bounds :
    let p := designDoubleIntegratorParams 1 5 60
    p.1 = 1 / 2 ∧ p.2.1 = 49 / 2 ∧
    designDoubleIntegratorController 1 5 60 =
      doubleIntegratorGain (1 / 2) (49 / 2) p.2.2.1 p.2.2.2 ∧
    SatisfiesDoubleIntegratorBounds 1 5 60 (1 / 2) (49 / 2) p.2.2.1 p.2.2.2 ∧
    ∃ c > 0, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ lam ∈ Set.Icc (5 : ℝ) 60,
      ‖(doubleIntegratorTransform (1 / 2) (49 / 2))⁻¹ *
          doubleIntegratorS h lam (designDoubleIntegratorController 1 5 60) *
          doubleIntegratorTransform (1 / 2) (49 / 2)‖ ≤ 1 - c * h := by
  have h1 : (designDoubleIntegratorParams 1 5 60).1 = 1 / 2 := by
    dsimp only [designDoubleIntegratorParams]
  have h2 : (designDoubleIntegratorParams 1 5 60).2.1 = 49 / 2 := by
    dsimp only [designDoubleIntegratorParams]; norm_num
  obtain ⟨hμ1, hμ12, hb⟩ :=
    designDoubleIntegratorParams_satisfies_bounds_of_hbar_le_five
      (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (5 : ℝ) ≤ 60)
  rw [h1] at hμ1
  rw [h2] at hμ12 hb
  have hK : designDoubleIntegratorController 1 5 60 =
      doubleIntegratorGain (1 / 2) (49 / 2)
        (designDoubleIntegratorParams 1 5 60).2.2.1
        (designDoubleIntegratorParams 1 5 60).2.2.2 := by
    dsimp only [designDoubleIntegratorController]
    rw [h1, h2]
  refine ⟨h1, h2, hK, hb, ?_⟩
  rw [hK]
  exact doubleIntegratorSHat_l2_opNorm_le_one_sub_mul
    (by norm_num) (by norm_num) hμ1 hμ12 hb

/-- Rounding perturbation check for Figure 1 (`example.tex` line 29): the 4-decimal rounded
controller `K = [0.0009, 0.1093]` yields `K * T = [531 / 5000, 1097 / 10000]`, which slightly
exits `SatisfiesDoubleIntegratorBounds 3 (3 / 10) 6 (3 / 2) (239 / 2)`. -/
theorem example1_rounded_caption_controller_violation :
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(9 / 10000 : ℝ), 1093 / 10000]]
    let KT := K * doubleIntegratorTransform (3 / 2) (239 / 2)
    KT 0 0 = 531 / 5000 ∧ KT 0 1 = 1097 / 10000 ∧
    ¬ SatisfiesDoubleIntegratorBounds 3 (3 / 10) 6 (3 / 2) (239 / 2) (KT 0 0) (KT 0 1) := by
  dsimp only
  have h0 :
      (Matrix.of ![![(9 / 10000 : ℝ), 1093 / 10000]] *
          doubleIntegratorTransform (3 / 2) (239 / 2)) 0 0 =
        531 / 5000 := by
    simp [doubleIntegratorTransform_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have h1 :
      (Matrix.of ![![(9 / 10000 : ℝ), 1093 / 10000]] *
          doubleIntegratorTransform (3 / 2) (239 / 2)) 0 1 =
        1097 / 10000 := by
    simp [doubleIntegratorTransform_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1, satisfiesDoubleIntegratorBounds_iff]
  norm_num

/-- Rounding perturbation check for Figure 2 (`example.tex` line 40): the 4-decimal rounded
controller `K = [0.0013, 0.032]` yields `K * T = [39 / 1250, 63 / 2000]`, which slightly exits
`SatisfiesDoubleIntegratorBounds 1 5 60 (1 / 2) (49 / 2)`. -/
theorem example2_rounded_caption_controller_violation :
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(13 / 10000 : ℝ), 32 / 1000]]
    let KT := K * doubleIntegratorTransform (1 / 2) (49 / 2)
    KT 0 0 = 39 / 1250 ∧ KT 0 1 = 63 / 2000 ∧
    ¬ SatisfiesDoubleIntegratorBounds 1 5 60 (1 / 2) (49 / 2) (KT 0 0) (KT 0 1) := by
  dsimp only
  have h0 :
      (Matrix.of ![![(13 / 10000 : ℝ), 32 / 1000]] *
          doubleIntegratorTransform (1 / 2) (49 / 2)) 0 0 =
        39 / 1250 := by
    simp [doubleIntegratorTransform_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have h1 :
      (Matrix.of ![![(13 / 10000 : ℝ), 32 / 1000]] *
          doubleIntegratorTransform (1 / 2) (49 / 2)) 0 1 =
        63 / 2000 := by
    simp [doubleIntegratorTransform_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1, satisfiesDoubleIntegratorBounds_iff]
  norm_num

end AlgorithmAndExamples

end Papers.arxiv_2212_02922
