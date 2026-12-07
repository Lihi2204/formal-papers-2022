module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen,
   Jann-Long Chern, "Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic
   Time-Dependent Models", arXiv:2209.02880 (v1), https://arxiv.org/abs/2209.02880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.SpectralInstabilityExt
import Papers.arxiv_2209_02880.DeterministicModel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibrium and Stability Analysis of the Deterministic SAIVRD Model (`arXiv:2209.02880`)

Formalization of the reduced five-dimensional SAIVRD vector field, Jacobian matrix and
characteristic polynomial factorization (Eq. (2)), basic reproduction number `R_0` (Eq. (3)),
full disease-free equilibrium local asymptotic stability trichotomy (Theorem 2.2), and unique
endemic equilibrium existence and local asymptotic stability (Theorem 2.3) from Section 2 of
Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen, and Jann-Long Chern, *"Data Forecasts of the Epidemic
COVID-19 by Deterministic and Stochastic Time-Dependent Models"* (`arXiv:2209.02880v1`,
CC BY 4.0), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02880.saivrdR0` — basic reproduction number
  `R_0 = B \beta / (N_0 (v + \mu) (w + \mu))` (Eq. (3)).
- `Papers.arxiv_2209_02880.saivrdReducedField`,
  `Papers.arxiv_2209_02880.saivrdReducedFieldVec`, &
  `Papers.arxiv_2209_02880.exists_globalForwardODESol_saivrdReducedFieldVec_nonneg` —
  five-dimensional reduced SAIVRD vector field on `\mathbb{R}^5` and `Fin 5 → ℝ`, and global
  forward trajectory existence.
- `Papers.arxiv_2209_02880.saivrdReducedJacobian`,
  `Papers.arxiv_2209_02880.hasFDerivAt_saivrdReducedFieldVec`, &
  `Papers.arxiv_2209_02880.contDiff_saivrdReducedFieldVec` — reduced `5 \times 5` Jacobian
  matrix and `C^1` Fréchet differentiability.
- `Papers.arxiv_2209_02880.saivrdReducedJacobian_charpoly` — explicit factorization of the
  characteristic polynomial (Eq. (2)).
- `Papers.arxiv_2209_02880.dfePoint`, `Papers.arxiv_2209_02880.dfePointVec`,
  `Papers.arxiv_2209_02880.dfe_spectral_stability_iff`,
  `Papers.arxiv_2209_02880.dfe_isHurwitzStable_iff`,
  `Papers.arxiv_2209_02880.dfe_isLocallyAsymptoticallyStable_of_lt`,
  `Papers.arxiv_2209_02880.dfe_not_isLocallyAsymptoticallyStable_of_gt`,
  `Papers.arxiv_2209_02880.dfe_not_isLocallyAsymptoticallyStable_of_eq`, &
  `Papers.arxiv_2209_02880.dfe_isLocallyAsymptoticallyStable_iff` — complete DFE stability
  equivalence (Theorem 2.2).
- `Papers.arxiv_2209_02880.endemicPoint`, `Papers.arxiv_2209_02880.endemicPointVec`,
  `Papers.arxiv_2209_02880.endemicEquilibrium_iff`,
  `Papers.arxiv_2209_02880.endemicEquilibriumVec_iff`,
  `Papers.arxiv_2209_02880.endemicEquilibrium_spectral_stability`,
  `Papers.arxiv_2209_02880.endemicEquilibrium_isHurwitzStable`, &
  `Papers.arxiv_2209_02880.endemicEquilibrium_isLocallyAsymptoticallyStable` — endemic
  equilibrium existence, uniqueness, and local asymptotic stability for `R_0 > 1` (Theorem 2.3).
- `Papers.arxiv_2209_02880.erratum_charpoly_sign_counterexample` &
  `Papers.arxiv_2209_02880.erratum_endemic_I_star_counterexample` — counterexamples refuting
  the sign typo in Eq. (2) and the `I^*` denominator typo in Theorem 2.3.
- `Papers.arxiv_2209_02880.deterministicStability_witness` — strictly positive parameter
  non-vacuity witnesses for both `R_0 < 1` and `1 < R_0`.

## Source correspondence

- Section 2 (`main.tex:171-224`): reduced Jacobian and characteristic polynomial (Eq. (2)),
  basic reproduction number (Eq. (3)), DFE stability (Theorem 2.2), and endemic equilibrium
  (Theorem 2.3).
-/

public section

namespace Papers.arxiv_2209_02880

open Polynomial
open scoped Topology

/-- The basic reproduction number `R_0 = B \beta / (N_0 (v + \mu) (w + \mu))` of the deterministic
SAIVRD model (Eq. (3)). -/
noncomputable def saivrdR0 (B μ β v w N₀ : ℝ) : ℝ :=
  (B * β) / (N₀ * (v + μ) * (w + μ))

/-- Unfolding lemma for `saivrdR0`. -/
theorem saivrdR0_def (B μ β v w N₀ : ℝ) :
    saivrdR0 B μ β v w N₀ = (B * β) / (N₀ * (v + μ) * (w + μ)) := by
  rw [saivrdR0]

/-- Five-dimensional reduced SAIVRD vector field on `(S, A, I, V, R) \in \mathbb{R}^5`. -/
noncomputable def saivrdReducedField (B μ β v w ρ γ N₀ : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let (S, A, I, V, R) := x
  (B - v * S - (β / N₀) * A * S - μ * S,
   (β / N₀) * A * S - (w + μ) * A,
   w * A - (ρ + γ + μ) * I,
   v * S - μ * V,
   γ * I - μ * R)

/-- Unfolding lemma for `saivrdReducedField`. -/
theorem saivrdReducedField_def (B μ β v w ρ γ N₀ : ℝ) :
    saivrdReducedField B μ β v w ρ γ N₀ =
      fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        let (S, A, I, V, R) := x
        (B - v * S - (β / N₀) * A * S - μ * S,
         (β / N₀) * A * S - (w + μ) * A,
         w * A - (ρ + γ + μ) * I,
         v * S - μ * V,
         γ * I - μ * R) := by
  rfl

/-- Applied evaluation of `saivrdReducedField`. -/
@[simp]
theorem saivrdReducedField_apply (B μ β v w ρ γ N₀ S A I V R : ℝ) :
    saivrdReducedField B μ β v w ρ γ N₀ (S, A, I, V, R) =
      (B - v * S - (β / N₀) * A * S - μ * S,
       (β / N₀) * A * S - (w + μ) * A,
       w * A - (ρ + γ + μ) * I,
       v * S - μ * V,
       γ * I - μ * R) := by
  rw [saivrdReducedField]

/-- Canonical `Fin 5 → ℝ` vector field of the reduced five-dimensional SAIVRD system. -/
noncomputable def saivrdReducedFieldVec (B μ β v w ρ γ N₀ : ℝ)
    (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![B - v * x 0 - (β / N₀) * x 1 * x 0 - μ * x 0,
    (β / N₀) * x 1 * x 0 - (w + μ) * x 1,
    w * x 1 - (ρ + γ + μ) * x 2,
    v * x 0 - μ * x 3,
    γ * x 2 - μ * x 4]

/-- Unfolding lemma for `saivrdReducedFieldVec`. -/
theorem saivrdReducedFieldVec_def (B μ β v w ρ γ N₀ : ℝ) :
    saivrdReducedFieldVec B μ β v w ρ γ N₀ =
      fun x : Fin 5 → ℝ ↦
        ![B - v * x 0 - (β / N₀) * x 1 * x 0 - μ * x 0,
          (β / N₀) * x 1 * x 0 - (w + μ) * x 1,
          w * x 1 - (ρ + γ + μ) * x 2,
          v * x 0 - μ * x 3,
          γ * x 2 - μ * x 4] := by
  rfl

/-- Applied evaluation of `saivrdReducedFieldVec`. -/
@[simp]
theorem saivrdReducedFieldVec_apply (B μ β v w ρ γ N₀ : ℝ) (x : Fin 5 → ℝ) :
    saivrdReducedFieldVec B μ β v w ρ γ N₀ x =
      ![B - v * x 0 - (β / N₀) * x 1 * x 0 - μ * x 0,
        (β / N₀) * x 1 * x 0 - (w + μ) * x 1,
        w * x 1 - (ρ + γ + μ) * x 2,
        v * x 0 - μ * x 3,
        γ * x 2 - μ * x 4] := by
  rw [saivrdReducedFieldVec]

/-- The `5 \times 5` Jacobian matrix of the reduced SAIVRD vector field at `(S, A)`. -/
noncomputable def saivrdReducedJacobian (μ β v w ρ γ N₀ S A : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => -(v + (β / N₀) * A + μ)
    | 0, 1 => -(β / N₀) * S
    | 1, 0 => (β / N₀) * A
    | 1, 1 => (β / N₀) * S - (w + μ)
    | 2, 1 => w
    | 2, 2 => -(ρ + γ + μ)
    | 3, 0 => v
    | 3, 3 => -μ
    | 4, 2 => γ
    | 4, 4 => -μ
    | _, _ => 0

/-- Unfolding lemma for `saivrdReducedJacobian`. -/
theorem saivrdReducedJacobian_def (μ β v w ρ γ N₀ S A : ℝ) :
    saivrdReducedJacobian μ β v w ρ γ N₀ S A =
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => -(v + (β / N₀) * A + μ)
        | 0, 1 => -(β / N₀) * S
        | 1, 0 => (β / N₀) * A
        | 1, 1 => (β / N₀) * S - (w + μ)
        | 2, 1 => w
        | 2, 2 => -(ρ + γ + μ)
        | 3, 0 => v
        | 3, 3 => -μ
        | 4, 2 => γ
        | 4, 4 => -μ
        | _, _ => 0 := by
  rfl

/-- Global forward existence of non-negative trajectories for `saivrdReducedFieldVec`. -/
theorem exists_globalForwardODESol_saivrdReducedFieldVec_nonneg
    {B μ β v w ρ γ N₀ S₀ A₀ I₀ V₀ R₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀)
    (hS₀ : 0 ≤ S₀) (hA₀ : 0 ≤ A₀) (hI₀ : 0 ≤ I₀) (hV₀ : 0 ≤ V₀) (hR₀ : 0 ≤ R₀) :
    ∃ x : ℝ → Fin 5 → ℝ,
      ODE.IsGlobalForwardODESol (saivrdReducedFieldVec B μ β v w ρ γ N₀) Set.univ
        ![S₀, A₀, I₀, V₀, R₀] x := by
  obtain ⟨S, A, I, V, R, hS0, hA0, hI0, hV0, hR0, hode⟩ :=
    exists_saivrdReducedSolution hB hμ hβ hv hw hρ hγ hN₀ hS₀ hA₀ hI₀ hV₀ hR₀
  refine ⟨fun t ↦ ![S t, A t, I t, V t, R t], ?_, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [hS0, hA0, hI0, hV0, hR0]
  · have hvec : HasDerivAt (fun s ↦ ![S s, A s, I s, V s, R s])
        (saivrdReducedFieldVec B μ β v w ρ γ N₀ ![S t, A t, I t, V t, R t]) t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i <;> simp only [saivrdReducedFieldVec_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      · exact (hode t ht).1
      · exact (hode t ht).2.1
      · simpa using (hode t ht).2.2.1
      · simpa using (hode t ht).2.2.2.1
      · simpa using (hode t ht).2.2.2.2
    exact hvec.hasDerivWithinAt

/-- Fréchet derivative of `saivrdReducedFieldVec` at any `x : Fin 5 → ℝ`. -/
theorem hasFDerivAt_saivrdReducedFieldVec (B μ β v w ρ γ N₀ : ℝ) (x : Fin 5 → ℝ) :
    HasFDerivAt (saivrdReducedFieldVec B μ β v w ρ γ N₀)
      (LinearMap.toContinuousLinearMap
        (saivrdReducedJacobian μ β v w ρ γ N₀ (x 0) (x 1)).mulVecLin) x := by
  let pr (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  let L : Fin 5 → (Fin 5 → ℝ) →L[ℝ] ℝ := fun i ↦
    pr i ∘L LinearMap.toContinuousLinearMap
      (saivrdReducedJacobian μ β v w ρ γ N₀ (x 0) (x 1)).mulVecLin
  have hpi : ContinuousLinearMap.pi L =
      LinearMap.toContinuousLinearMap
        (saivrdReducedJacobian μ β v w ρ γ N₀ (x 0) (x 1)).mulVecLin := by
    ext h i
    simp [L, pr]
  rw [← hpi, hasFDerivAt_pi]
  intro i
  fin_cases i
  · have hd0 : HasFDerivAt
        (fun y : Fin 5 → ℝ ↦ B - v * y 0 - (β / N₀) * y 1 * y 0 - μ * y 0) _ x :=
      (((hasFDerivAt_const B x).sub ((pr 0).hasFDerivAt.const_mul v)).sub
        (((pr 1).hasFDerivAt.const_mul (β / N₀)).mul (pr 0).hasFDerivAt)).sub
        ((pr 0).hasFDerivAt.const_mul μ)
    refine hd0.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp [L, pr, Matrix.mulVec, dotProduct, Fin.sum_univ_five, saivrdReducedJacobian]
    ring
  · have hd1 : HasFDerivAt
        (fun y : Fin 5 → ℝ ↦ (β / N₀) * y 1 * y 0 - (w + μ) * y 1) _ x :=
      (((pr 1).hasFDerivAt.const_mul (β / N₀)).mul (pr 0).hasFDerivAt).sub
        ((pr 1).hasFDerivAt.const_mul (w + μ))
    refine hd1.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp [L, pr, Matrix.mulVec, dotProduct, Fin.sum_univ_five, saivrdReducedJacobian]
    ring
  · have hd2 : HasFDerivAt
        (fun y : Fin 5 → ℝ ↦ w * y 1 - (ρ + γ + μ) * y 2) _ x :=
      ((pr 1).hasFDerivAt.const_mul w).sub ((pr 2).hasFDerivAt.const_mul (ρ + γ + μ))
    refine hd2.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp [L, pr, Matrix.mulVec, dotProduct, Fin.sum_univ_five, saivrdReducedJacobian]
    ring
  · have hd3 : HasFDerivAt
        (fun y : Fin 5 → ℝ ↦ v * y 0 - μ * y 3) _ x :=
      ((pr 0).hasFDerivAt.const_mul v).sub ((pr 3).hasFDerivAt.const_mul μ)
    refine hd3.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp [L, pr, Matrix.mulVec, dotProduct, Fin.sum_univ_five, saivrdReducedJacobian]
    ring
  · have hd4 : HasFDerivAt
        (fun y : Fin 5 → ℝ ↦ γ * y 2 - μ * y 4) _ x :=
      ((pr 2).hasFDerivAt.const_mul γ).sub ((pr 4).hasFDerivAt.const_mul μ)
    refine hd4.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp [L, pr, Matrix.mulVec, dotProduct, Fin.sum_univ_five, saivrdReducedJacobian]
    ring

/-- Continuous differentiability (`C^1`) of `saivrdReducedFieldVec`. -/
theorem contDiff_saivrdReducedFieldVec (B μ β v w ρ γ N₀ : ℝ) :
    ContDiff ℝ 1 (saivrdReducedFieldVec B μ β v w ρ γ N₀) := by
  let pr (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (((contDiff_const.sub (contDiff_const.mul (pr 0).contDiff)).sub
      ((contDiff_const.mul (pr 1).contDiff).mul (pr 0).contDiff)).sub
      (contDiff_const.mul (pr 0).contDiff))
  · exact ((contDiff_const.mul (pr 1).contDiff).mul (pr 0).contDiff).sub
      (contDiff_const.mul (pr 1).contDiff)
  · exact (contDiff_const.mul (pr 1).contDiff).sub (contDiff_const.mul (pr 2).contDiff)
  · exact (contDiff_const.mul (pr 0).contDiff).sub (contDiff_const.mul (pr 3).contDiff)
  · exact (contDiff_const.mul (pr 2).contDiff).sub (contDiff_const.mul (pr 4).contDiff)

/-- Explicit factorization of the monic characteristic polynomial `\det(\lambda I - J)` of the
reduced `5 \times 5` SAIVRD Jacobian matrix at `(S, A)` (Eq. (2)). -/
theorem saivrdReducedJacobian_charpoly (μ β v w ρ γ N₀ S A : ℝ) :
    (saivrdReducedJacobian μ β v w ρ γ N₀ S A).charpoly =
      (X + C (ρ + γ + μ)) * (X + C μ) ^ 2 *
        (X ^ 2 + C (v + w + 2 * μ + (β / N₀) * (A - S)) * X +
          C ((v + μ) * (w + μ - (β / N₀) * S) + (β / N₀) * A * (w + μ))) := by
  rw [Matrix.charpoly]
  set M5 := (saivrdReducedJacobian μ β v w ρ γ N₀ S A).charmatrix
  rw [Matrix.det_succ_column M5 4, Fin.sum_univ_five]
  have h5_0 : M5 0 4 = 0 := by simp [M5, Matrix.charmatrix, saivrdReducedJacobian]
  have h5_1 : M5 1 4 = 0 := by simp [M5, Matrix.charmatrix, saivrdReducedJacobian]
  have h5_2 : M5 2 4 = 0 := by simp [M5, Matrix.charmatrix, saivrdReducedJacobian]
  have h5_3 : M5 3 4 = 0 := by simp [M5, Matrix.charmatrix, saivrdReducedJacobian]
  have h5_4 : M5 4 4 = X + C μ := by
    simp [M5, Matrix.charmatrix, saivrdReducedJacobian, sub_eq_add_neg]
  rw [h5_0, h5_1, h5_2, h5_3, h5_4]
  simp only [mul_zero, zero_mul, zero_add]
  have idx40 : (4 : Fin 5).succAbove 0 = 0 := by decide
  have idx41 : (4 : Fin 5).succAbove 1 = 1 := by decide
  have idx42 : (4 : Fin 5).succAbove 2 = 2 := by decide
  have idx43 : (4 : Fin 5).succAbove 3 = 3 := by decide
  have idx30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have idx31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have idx32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have idx20 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have idx21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  set M4 := M5.submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove
  rw [Matrix.det_succ_column M4 3, Fin.sum_univ_four]
  have h4_0 : M4 0 3 = 0 := by
    simp [M4, idx40, idx43, M5, Matrix.charmatrix, saivrdReducedJacobian]
  have h4_1 : M4 1 3 = 0 := by
    simp [M4, idx41, idx43, M5, Matrix.charmatrix, saivrdReducedJacobian]
  have h4_2 : M4 2 3 = 0 := by
    simp [M4, idx42, idx43, M5, Matrix.charmatrix, saivrdReducedJacobian]
  have h4_3 : M4 3 3 = X + C μ := by
    simp [M4, idx43, M5, Matrix.charmatrix, saivrdReducedJacobian, sub_eq_add_neg]
  rw [h4_0, h4_1, h4_2, h4_3]
  simp only [mul_zero, zero_mul, zero_add]
  set M3 := M4.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove
  rw [Matrix.det_succ_column M3 2, Fin.sum_univ_three]
  have h3_0 : M3 0 2 = 0 := by
    simp [M3, M4, idx30, idx32, idx40, idx42, M5, Matrix.charmatrix, saivrdReducedJacobian]
  have h3_1 : M3 1 2 = 0 := by
    simp [M3, M4, idx31, idx32, idx41, idx42, M5, Matrix.charmatrix, saivrdReducedJacobian]
  have h3_2 : M3 2 2 = X + C (ρ + γ + μ) := by
    simp [M3, M4, idx32, idx42, M5, Matrix.charmatrix, saivrdReducedJacobian, sub_eq_add_neg]
  rw [h3_0, h3_1, h3_2]
  simp only [mul_zero, zero_mul, zero_add]
  set M2 := M3.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove
  rw [Matrix.det_fin_two M2]
  have h2_00 : M2 0 0 = X + C (v + (β / N₀) * A + μ) := by
    simp [M2, M3, M4, idx20, idx30, idx40, M5, Matrix.charmatrix, saivrdReducedJacobian,
      sub_eq_add_neg]
  have h2_01 : M2 0 1 = C ((β / N₀) * S) := by
    simp [M2, M3, M4, idx20, idx21, idx30, idx31, idx40, idx41, M5, Matrix.charmatrix,
      saivrdReducedJacobian, sub_eq_add_neg]
  have h2_10 : M2 1 0 = C (-((β / N₀) * A)) := by
    simp [M2, M3, M4, idx20, idx21, idx30, idx31, idx40, idx41, M5, Matrix.charmatrix,
      saivrdReducedJacobian, sub_eq_add_neg]
  have h2_11 : M2 1 1 = X + C (w + μ - (β / N₀) * S) := by
    simp [M2, M3, M4, idx21, idx31, idx41, M5, Matrix.charmatrix, saivrdReducedJacobian,
      sub_eq_add_neg]
  rw [h2_00, h2_01, h2_10, h2_11]
  have hsign1 : (-1 : ℝ[X]) ^ ((4 : Fin 5) + (4 : Fin 5) : ℕ) = 1 := by norm_num
  have hsign2 : (-1 : ℝ[X]) ^ ((3 : Fin 4) + (3 : Fin 4) : ℕ) = 1 := by norm_num
  have hsign3 : (-1 : ℝ[X]) ^ ((2 : Fin 3) + (2 : Fin 3) : ℕ) = 1 := by norm_num
  rw [hsign1, hsign2, hsign3]
  simp only [one_mul, map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

/-- Counterexample refuting the minus sign in the linear `\lambda` term of Eq. (2):
at the disease-free equilibrium `(S^*, A^*, I^*, V^*, R^*) = (1/2, 0, 0, 1/2, 0)` for
`(B, \mu, \beta, v, w, \rho, \gamma, N_0) = (1, 1, 1, 1, 1, 1, 1, 1)`,
`\det(J - \lambda I) = -(J.\mathrm{charpoly}).\mathrm{eval}(\lambda)` evaluates to `-120` at
`\lambda = 1` (matching Eq. (2) with the corrected
`+(v + w + 2\mu + (\beta / N_0)(A^* - S^*))\lambda` term), whereas Eq. (2) as printed with
`-(v + w + 2\mu + (\beta / N_0)(A^* - S^*))\lambda` evaluates to `-8`. -/
theorem erratum_charpoly_sign_counterexample :
    let J := saivrdReducedJacobian 1 1 1 1 1 1 1 (1 / 2) 0
    saivrdReducedField 1 1 1 1 1 1 1 1 (1 / 2, 0, 0, 1 / 2, 0) = (0, 0, 0, 0, 0) ∧
      (J - (1 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)).det = -(J.charpoly).eval 1 ∧
      -(J.charpoly).eval 1 =
        (-(1 + 1 + 1) - 1) * (-1 - 1) ^ 2 *
          ((1 + 1) * (1 + 1 - (1 / 1) * (1 / 2)) + (1 / 1) * 0 * (1 + 1) +
            (1 + 1 + 2 * 1 + (1 / 1) * (0 - 1 / 2)) * 1 + 1 ^ 2) ∧
      -(J.charpoly).eval 1 ≠
        (-(1 + 1 + 1) - 1) * (-1 - 1) ^ 2 *
          ((1 + 1) * (1 + 1 - (1 / 1) * (1 / 2)) + (1 / 1) * 0 * (1 + 1) -
            (1 + 1 + 2 * 1 + (1 / 1) * (0 - 1 / 2)) * 1 + 1 ^ 2) := by
  intro J
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [saivrdReducedField]
    norm_num
  · have heval : (J.charpoly).eval 1 = ((1 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) - J).det := by
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    have hneg : J - (1 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) =
        -((1 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) - J) := by
      ext i j; simp
    rw [heval, hneg, Matrix.det_neg, Fintype.card_fin]
    norm_num
  · dsimp only [J]
    rw [saivrdReducedJacobian_charpoly]
    norm_num
  · dsimp only [J]
    rw [saivrdReducedJacobian_charpoly]
    norm_num

/-- Every complex root of a real quadratic `X^2 + b X + c` with `b > 0` and `c > 0` has
strictly negative real part. -/
theorem re_lt_zero_of_quadratic_root {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {z : ℂ}
    (hz : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : z.re < 0 := by
  have him := congrArg Complex.im hz
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_im, zero_mul, add_zero] at him
  have him_fac : (2 * z.re + b) * z.im = 0 := by linarith
  rcases mul_eq_zero.mp him_fac with hre | him0
  · linarith
  · have hre := congrArg Complex.re hz
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, him0, mul_zero, sub_zero] at hre
    by_contra hnonneg
    push Not at hnonneg
    nlinarith

/-- The disease-free equilibrium `(B / (v + \mu), 0, 0, (v / \mu)(B / (v + \mu)), 0)`. -/
noncomputable def dfePoint (B μ v : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (B / (v + μ), 0, 0, (v / μ) * (B / (v + μ)), 0)

/-- Unfolding lemma for `dfePoint`. -/
theorem dfePoint_def (B μ v : ℝ) :
    dfePoint B μ v = (B / (v + μ), 0, 0, (v / μ) * (B / (v + μ)), 0) := by
  rw [dfePoint]

/-- The disease-free equilibrium in `Fin 5 → ℝ`. -/
noncomputable def dfePointVec (B μ v : ℝ) : Fin 5 → ℝ :=
  ![B / (v + μ), 0, 0, (v / μ) * (B / (v + μ)), 0]

/-- Unfolding lemma for `dfePointVec`. -/
theorem dfePointVec_def (B μ v : ℝ) :
    dfePointVec B μ v = ![B / (v + μ), 0, 0, (v / μ) * (B / (v + μ)), 0] := by
  rw [dfePointVec]

@[simp]
theorem dfePointVec_apply_zero (B μ v : ℝ) : dfePointVec B μ v 0 = B / (v + μ) := by
  rw [dfePointVec]; rfl

@[simp]
theorem dfePointVec_apply_one (B μ v : ℝ) : dfePointVec B μ v 1 = 0 := by
  rw [dfePointVec]; rfl

@[simp]
theorem dfePointVec_apply_two (B μ v : ℝ) : dfePointVec B μ v 2 = 0 := by
  rw [dfePointVec]; rfl

@[simp]
theorem dfePointVec_apply_three (B μ v : ℝ) :
    dfePointVec B μ v 3 = (v / μ) * (B / (v + μ)) := by
  rw [dfePointVec]; rfl

@[simp]
theorem dfePointVec_apply_four (B μ v : ℝ) : dfePointVec B μ v 4 = 0 := by
  rw [dfePointVec]; rfl

/-- The disease-free equilibrium is a zero of `saivrdReducedField` whenever `\mu \neq 0` and
`v + \mu \neq 0`. -/
theorem dfe_isEquilibrium {B μ β v w ρ γ N₀ : ℝ} (hμ : μ ≠ 0) (hvμ : v + μ ≠ 0) :
    saivrdReducedField B μ β v w ρ γ N₀ (dfePoint B μ v) = (0, 0, 0, 0, 0) := by
  simp only [saivrdReducedField, dfePoint, mul_zero, zero_mul, sub_zero, sub_self,
    Prod.mk.injEq]
  refine ⟨?_, trivial, trivial, ?_, trivial⟩
  · field_simp [hvμ]
    ring
  · field_simp [hμ, hvμ]
    ring

/-- The disease-free equilibrium is a zero of `saivrdReducedFieldVec` whenever `\mu \neq 0` and
`v + \mu \neq 0`. -/
theorem dfePointVec_eq_zero {B μ β v w ρ γ N₀ : ℝ} (hμ : μ ≠ 0) (hvμ : v + μ ≠ 0) :
    saivrdReducedFieldVec B μ β v w ρ γ N₀ (dfePointVec B μ v) = 0 := by
  ext i
  fin_cases i <;> simp [dfePointVec]
  · field_simp [hvμ]
    ring
  · field_simp [hμ, hvμ]
    ring

private lemma dfe_charpoly_map_eq {B μ β v w ρ γ N₀ : ℝ} (hN₀ : N₀ ≠ 0) (hvμ : v + μ ≠ 0) :
    ((saivrdReducedJacobian μ β v w ρ γ N₀
        (dfePoint B μ v).1 (dfePoint B μ v).2.1).charpoly).map (algebraMap ℝ ℂ) =
      (X + C ((ρ + γ + μ : ℝ) : ℂ)) * (X + C (μ : ℂ)) ^ 2 *
        (X + C ((v + μ : ℝ) : ℂ)) *
        (X + C ((w + μ - (B * β) / (N₀ * (v + μ)) : ℝ) : ℂ)) := by
  rw [saivrdReducedJacobian_charpoly]
  simp only [dfePoint, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  have hb_eq : v + w + 2 * μ + β / N₀ * (0 - B / (v + μ)) =
      (v + μ) + (w + μ - (B * β) / (N₀ * (v + μ))) := by
    field_simp [hN₀, hvμ]
    ring
  have hc_eq : (v + μ) * (w + μ - β / N₀ * (B / (v + μ))) + β / N₀ * 0 * (w + μ) =
      (v + μ) * (w + μ - (B * β) / (N₀ * (v + μ))) := by
    field_simp [hN₀, hvμ]
    ring
  have hquad : X ^ 2 + C ((algebraMap ℝ ℂ) (v + w + 2 * μ + β / N₀ * (0 - B / (v + μ)))) * X +
      C ((algebraMap ℝ ℂ) ((v + μ) * (w + μ - β / N₀ * (B / (v + μ))) + β / N₀ * 0 * (w + μ))) =
      (X + C ((v + μ : ℝ) : ℂ)) *
        (X + C ((w + μ - (B * β) / (N₀ * (v + μ)) : ℝ) : ℂ)) := by
    rw [hb_eq, hc_eq]
    simp only [Complex.coe_algebraMap, Complex.ofReal_add, map_add, map_mul]
    ring
  rw [hquad]
  simp only [Complex.coe_algebraMap]
  ring

/-- The disease-free equilibrium is spectrally Hurwitz stable if and only if `R_0 < 1`. -/
theorem dfe_spectral_stability_iff {B μ β v w ρ γ N₀ : ℝ}
    (hμ : 0 < μ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀) :
    (∀ z : ℂ, (((saivrdReducedJacobian μ β v w ρ γ N₀
        (dfePoint B μ v).1 (dfePoint B μ v).2.1).charpoly).map (algebraMap ℝ ℂ)).eval z = 0 →
      z.re < 0) ↔
    saivrdR0 B μ β v w N₀ < 1 := by
  have hvμ : 0 < v + μ := by linarith
  have hwμ : 0 < w + μ := by linarith
  have hchar := dfe_charpoly_map_eq (B := B) (β := β) (w := w) (ρ := ρ) (γ := γ)
    hN₀.ne' hvμ.ne'
  have hR0_iff : saivrdR0 B μ β v w N₀ < 1 ↔
      0 < w + μ - (B * β) / (N₀ * (v + μ)) := by
    rw [saivrdR0_def, div_lt_one (mul_pos (mul_pos hN₀ hvμ) hwμ)]
    constructor
    · intro h
      have hdiv : (B * β) / (N₀ * (v + μ)) < w + μ := by
        rw [div_lt_iff₀ (mul_pos hN₀ hvμ)]
        linarith
      linarith
    · intro h
      have hdiv : (B * β) / (N₀ * (v + μ)) < w + μ := by linarith
      rw [div_lt_iff₀ (mul_pos hN₀ hvμ)] at hdiv
      linarith
  rw [hchar, hR0_iff]
  constructor
  · intro hstab
    set c : ℝ := w + μ - (B * β) / (N₀ * (v + μ))
    have hroot : ((X + C ((ρ + γ + μ : ℝ) : ℂ)) * (X + C (μ : ℂ)) ^ 2 *
        (X + C ((v + μ : ℝ) : ℂ)) * (X + C (c : ℂ))).eval (-(c : ℂ)) = 0 := by
      simp
    have hre := hstab (-(c : ℂ)) hroot
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith
  · intro hc z hz
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at hz
    rcases hz with (((h1 | h2) | h3) | h4)
    · have := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith
    · have := congrArg Complex.re h2
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith
    · have := congrArg Complex.re h3
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith
    · have := congrArg Complex.re h4
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith

/-- Hurwitz matrix characterization of disease-free equilibrium stability (`R_0 < 1`). -/
theorem dfe_isHurwitzStable_iff {B μ β v w ρ γ N₀ : ℝ}
    (hμ : 0 < μ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀) :
    (saivrdReducedJacobian μ β v w ρ γ N₀
      (dfePoint B μ v).1 (dfePoint B μ v).2.1).IsHurwitzStable ↔
    saivrdR0 B μ β v w N₀ < 1 := by
  rw [Matrix.isHurwitzStable_iff]
  simp only [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact dfe_spectral_stability_iff hμ hv hw hρ hγ hN₀

/-- Forward direction of Theorem 2.2: if `R_0 < 1`, the disease-free
equilibrium is locally asymptotically stable for the reduced SAIVRD ODE system. -/
theorem dfe_isLocallyAsymptoticallyStable_of_lt {B μ β v w ρ γ N₀ : ℝ}
    (hμ : 0 < μ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀)
    (hR0 : saivrdR0 B μ β v w N₀ < 1) :
    ODE.IsLocallyAsymptoticallyStable
      (saivrdReducedFieldVec B μ β v w ρ γ N₀) (dfePointVec B μ v) := by
  have hvμ : v + μ ≠ 0 := by linarith
  have hf0 : saivrdReducedFieldVec B μ β v w ρ γ N₀ (dfePointVec B μ v) = 0 :=
    dfePointVec_eq_zero hμ.ne' hvμ
  have hhurw : (saivrdReducedJacobian μ β v w ρ γ N₀
      (dfePointVec B μ v 0) (dfePointVec B μ v 1)).IsHurwitzStable :=
    (dfe_isHurwitzStable_iff hμ hv hw hρ hγ hN₀).mpr hR0
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_hurwitzStable hf0
    (hasFDerivAt_saivrdReducedFieldVec B μ β v w ρ γ N₀ (dfePointVec B μ v)) hhurw

/-- Supercritical instability (`R_0 > 1`) in Theorem 2.2: if `1 < R_0`, the
disease-free equilibrium is not locally asymptotically stable. -/
theorem dfe_not_isLocallyAsymptoticallyStable_of_gt {B μ β v w ρ γ N₀ : ℝ}
    (hμ : 0 < μ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hN₀ : 0 < N₀)
    (hR0 : 1 < saivrdR0 B μ β v w N₀) :
    ¬ ODE.IsLocallyAsymptoticallyStable
      (saivrdReducedFieldVec B μ β v w ρ γ N₀) (dfePointVec B μ v) := by
  have hvμ : 0 < v + μ := by linarith
  have hwμ : 0 < w + μ := by linarith
  have hf0 : saivrdReducedFieldVec B μ β v w ρ γ N₀ (dfePointVec B μ v) = 0 :=
    dfePointVec_eq_zero hμ.ne' hvμ.ne'
  have hc1 : ContDiffAt ℝ 1 (saivrdReducedFieldVec B μ β v w ρ γ N₀) (dfePointVec B μ v) :=
    (contDiff_saivrdReducedFieldVec B μ β v w ρ γ N₀).contDiffAt
  have hchar := dfe_charpoly_map_eq (B := B) (β := β) (w := w) (ρ := ρ) (γ := γ)
    hN₀.ne' hvμ.ne'
  set c : ℝ := w + μ - (B * β) / (N₀ * (v + μ))
  have hc_neg : c < 0 := by
    rw [saivrdR0_def, one_lt_div (mul_pos (mul_pos hN₀ hvμ) hwμ)] at hR0
    have hdiv : w + μ < (B * β) / (N₀ * (v + μ)) := by
      rw [lt_div_iff₀ (mul_pos hN₀ hvμ)]
      linarith
    dsimp [c]
    linarith
  have heig : ∃ z : ℂ, aeval z (saivrdReducedJacobian μ β v w ρ γ N₀
      (dfePointVec B μ v 0) (dfePointVec B μ v 1)).charpoly = 0 ∧ 0 < z.re := by
    refine ⟨-(c : ℂ), ?_, by simpa using hc_neg⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    change (((saivrdReducedJacobian μ β v w ρ γ N₀
      (dfePoint B μ v).1 (dfePoint B μ v).2.1).charpoly).map (algebraMap ℝ ℂ)).eval (-(c : ℂ)) = 0
    rw [hchar]
    simp [c]
  exact ODE.not_isLocallyAsymptoticallyStable_of_contDiffAt_matrix_exists_re_pos hf0 hc1
    (hasFDerivAt_saivrdReducedFieldVec B μ β v w ρ γ N₀ (dfePointVec B μ v)) heig

/-- Critical instability (`R_0 = 1`) in Theorem 2.2: when `R_0 = 1` (and
`B \ge 0, \beta \ge 0`, forcing `B > 0, \beta > 0`), trajectories starting at
`(B / (v + \mu), -\eta, 0, (v / \mu)(B / (v + \mu)), 0)` for small `\eta > 0` satisfy
`S(t) \ge B / (v + \mu)` and `A(t) \le -\eta` for all `t \ge 0`, refuting local asymptotic
stability. -/
theorem dfe_not_isLocallyAsymptoticallyStable_of_eq {B μ β v w ρ γ N₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 ≤ w) (hN₀ : 0 < N₀)
    (hR0 : saivrdR0 B μ β v w N₀ = 1) :
    ¬ ODE.IsLocallyAsymptoticallyStable
      (saivrdReducedFieldVec B μ β v w ρ γ N₀) (dfePointVec B μ v) := by
  intro hstab
  have hvμ : 0 < v + μ := by linarith
  have hwμ : 0 < w + μ := by linarith
  have hdenom : 0 < N₀ * (v + μ) * (w + μ) := mul_pos (mul_pos hN₀ hvμ) hwμ
  have hBβ_eq : B * β = N₀ * (v + μ) * (w + μ) := by
    rw [saivrdR0_def, div_eq_one_iff_eq hdenom.ne'] at hR0
    exact hR0
  have hBβ_pos : 0 < B * β := hBβ_eq ▸ hdenom
  have hB_pos : 0 < B := lt_of_le_of_ne hB (fun h ↦ by subst h; simp at hBβ_pos)
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ (fun h ↦ by subst h; simp at hBβ_pos)
  have hβN₀_pos : 0 < β / N₀ := div_pos hβ_pos hN₀
  set S_star : ℝ := B / (v + μ)
  have hS_star_pos : 0 < S_star := div_pos hB_pos hvμ
  have hS_star_mul : (v + μ) * S_star = B := mul_div_cancel₀ B hvμ.ne'
  have hβS_star : (β / N₀) * S_star = w + μ := by
    dsimp [S_star]
    rw [div_mul_div_comm, mul_comm β B, hBβ_eq]
    field_simp [hN₀.ne', hvμ.ne']
  set f := saivrdReducedFieldVec B μ β v w ρ γ N₀
  set x_star := dfePointVec B μ v
  obtain ⟨hlyap, δ_attr, hδ_attr_pos, hattr⟩ := ODE.isLocallyAsymptoticallyStable_iff.mp hstab
  set ε : ℝ := min (S_star / 2) (δ_attr / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hS_star_pos) (half_pos hδ_attr_pos)
  have hε_le_S : ε ≤ S_star / 2 := min_le_left _ _
  have hε_le_attr : ε ≤ δ_attr / 2 := min_le_right _ _
  obtain ⟨δ_stab, hδ_stab_pos, hδ_stab⟩ := (ODE.isLyapunovStable_iff.mp hlyap).2 ε hε_pos
  set η : ℝ := min (δ_stab / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_stab_pos) (half_pos hε_pos)
  have hη_lt_stab : η < δ_stab := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_stab_pos)
  have hη_le_ε : η ≤ ε := le_trans (min_le_right _ _) (half_le_self hε_pos.le)
  have hη_lt_attr : η < δ_attr :=
    lt_of_le_of_lt (le_trans hη_le_ε hε_le_attr) (half_lt_self hδ_attr_pos)
  let x₀ : Fin 5 → ℝ := ![S_star, -η, 0, (v / μ) * S_star, 0]
  have hx₀_norm : ‖x₀ - x_star‖ ≤ η := by
    rw [pi_norm_le_iff_of_nonneg hη_pos.le]
    intro i
    fin_cases i <;> simp [x₀, x_star, dfePointVec, S_star, abs_of_pos hη_pos, hη_pos.le]
  have hx₀_stab : ‖x₀ - x_star‖ < δ_stab := lt_of_le_of_lt hx₀_norm hη_lt_stab
  have hx₀_attr : ‖x₀ - x_star‖ < δ_attr := lt_of_le_of_lt hx₀_norm hη_lt_attr
  have hx₀_ball : x₀ ∈ Metric.closedBall x_star ε := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans hx₀_norm hη_le_ε
  have hf_lip : LocallyLipschitzOn Set.univ f := by
    intro z _
    rw [nhdsWithin_univ]
    exact (contDiff_saivrdReducedFieldVec B μ β v w ρ γ N₀).contDiffAt.exists_lipschitzOnWith
  have htrap : ∀ T ≥ 0, ∀ y : ℝ → Fin 5 → ℝ, ODE.IsLocalForwardODESol f Set.univ x₀ T y →
      ∀ t ∈ Set.Icc (0 : ℝ) T, y t ∈ Metric.closedBall x_star ε := by
    intro T hT y hy t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hy0 : ‖y 0 - x_star‖ < δ_stab := by simpa [hy.apply_zero] using hx₀_stab
    exact (hδ_stab T hT y (hy.apply_zero ▸ hy) hy0 t ht).le
  obtain ⟨x, hx_sol, hx_ball, _⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hf_lip (isCompact_closedBall x_star ε) (Set.subset_univ _) hx₀_ball htrap
  let S : ℝ → ℝ := fun t ↦ x t 0
  let A : ℝ → ℝ := fun t ↦ x t 1
  have hS0 : S 0 = S_star := by simp [S, hx_sol.apply_zero, x₀]
  have hA0 : A 0 = -η := by simp [A, hx_sol.apply_zero, x₀]
  have hS_cont : ContinuousOn S (Set.Ici 0) :=
    (continuous_apply (0 : Fin 5)).comp_continuousOn hx_sol.continuousOn
  have hA_cont : ContinuousOn A (Set.Ici 0) :=
    (continuous_apply (1 : Fin 5)).comp_continuousOn hx_sol.continuousOn
  have hS_sub_abs : ∀ t ∈ Set.Ici (0 : ℝ), |S t - S_star| ≤ ε := fun t ht ↦ by
    have hmem := hx_ball t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have h0 : ‖(x t - x_star) 0‖ ≤ ‖x t - x_star‖ := norm_le_pi_norm (x t - x_star) 0
    simpa [S, x_star, dfePointVec, S_star, Real.norm_eq_abs] using h0.trans hmem
  have hS_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < S t := fun t ht ↦ by
    have habs := (abs_le.mp (hS_sub_abs t ht)).1
    linarith
  have hS_sub_le : ∀ t ∈ Set.Ici (0 : ℝ), S t - S_star ≤ ε := fun t ht ↦
    (abs_le.mp (hS_sub_abs t ht)).2
  have hS_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt S (-(v + μ) * (S t - S_star) - (β / N₀) * A t * S t) (Set.Ici t) t :=
    fun t ht ↦ by
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hx_sol.hasDerivWithinAt_Ici ht)
    refine hd.congr_deriv ?_
    simp only [ContinuousLinearMap.proj_apply, f, saivrdReducedFieldVec_apply,
      Matrix.cons_val_zero, S, A]
    rw [← hS_star_mul]
    ring
  have hA_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt A ((β / N₀) * A t * (S t - S_star)) (Set.Ici t) t := fun t ht ↦ by
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hx_sol.hasDerivWithinAt_Ici ht)
    refine hd.congr_deriv ?_
    simp only [ContinuousLinearMap.proj_apply, f, saivrdReducedFieldVec_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, S, A]
    rw [← hβS_star]
    ring
  have hA_nonpos : ∀ t ∈ Set.Ici (0 : ℝ), A t ≤ 0 := by
    let c : ℝ := (β / N₀) * ε
    let g : ℝ → ℝ := fun t ↦ A t * Real.exp (-c * t)
    have hg_cont : ContinuousOn g (Set.Ici 0) :=
      hA_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g
        ((β / N₀) * A s * (S s - S_star - ε) * Real.exp (-c * s)) (Set.Ici s) s :=
      fun s hs ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (Real.exp (-c * s) * (-c)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-c)).exp
      refine ((hA_deriv s hs).mul hexp.hasDerivWithinAt).congr_deriv ?_
      dsimp [c]
      ring
    have hg_le : ∀ t ∈ Set.Ici (0 : ℝ), g t ≤ 0 :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hg_cont hg_deriv
        (by simp [g, hA0]; linarith) fun s hs hgs ↦ by
        have hexp_pos : 0 < Real.exp (-c * s) := Real.exp_pos _
        have hAs_pos : 0 < A s := pos_of_mul_pos_left hgs hexp_pos.le
        have hS_sub : S s - S_star - ε ≤ 0 := sub_nonpos.mpr (hS_sub_le s hs)
        have hprod1 : 0 ≤ (β / N₀) * A s := mul_nonneg hβN₀_pos.le hAs_pos.le
        have hprod2 : (β / N₀) * A s * (S s - S_star - ε) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hprod1 hS_sub
        exact mul_nonpos_of_nonpos_of_nonneg hprod2 hexp_pos.le
    intro t ht
    have hgt := hg_le t ht
    exact nonpos_of_mul_nonpos_left hgt (Real.exp_pos (-c * t))
  have hS_ge : ∀ t ∈ Set.Ici (0 : ℝ), S_star ≤ S t := by
    let y : ℝ → ℝ := fun t ↦ S_star - S t
    have hy_le : ∀ t ∈ Set.Ici (0 : ℝ), y t ≤ 0 :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (continuousOn_const.sub hS_cont)
        (fun s hs ↦ ((hasDerivWithinAt_const s (Set.Ici s) S_star).sub
          (hS_deriv s hs)).congr_deriv (by
            have hrew : 0 - (-(v + μ) * (S s - S_star) - (β / N₀) * A s * S s) =
                (v + μ) * (S s - S_star) + (β / N₀) * A s * S s := by ring
            exact hrew))
        (by simp [y, hS0]) fun s hs hys ↦ by
        have hS_lt : S s - S_star < 0 := by dsimp [y] at hys; linarith
        have hterm1 : (v + μ) * (S s - S_star) < 0 := mul_neg_of_pos_of_neg hvμ hS_lt
        have hterm2 : (β / N₀) * A s * S s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hβN₀_pos.le (hA_nonpos s hs)) (hS_pos s hs).le
        linarith
    intro t ht
    have := hy_le t ht
    dsimp [y] at this
    linarith
  have hA_le : ∀ t ∈ Set.Ici (0 : ℝ), A t ≤ -η :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hA_cont hA_deriv (by simp [hA0]) fun s hs _ ↦ by
      have h1 : (β / N₀) * A s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβN₀_pos.le (hA_nonpos s hs)
      exact mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.mpr (hS_ge s hs))
  have htend : Filter.Tendsto x Filter.atTop (𝓝 x_star) :=
    hattr x (hx_sol.apply_zero ▸ hx_sol) (by rwa [hx_sol.apply_zero])
  have htendA : Filter.Tendsto A Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto A Filter.atTop (𝓝 (x_star 1)) :=
      (continuous_apply (1 : Fin 5)).continuousAt.tendsto.comp htend
    simpa [x_star] using h1
  have hle0 : (0 : ℝ) ≤ -η :=
    le_of_tendsto htendA (Filter.eventually_atTop.mpr ⟨0, hA_le⟩)
  linarith

/-- Theorem 2.2: the disease-free equilibrium is locally asymptotically stable
for the reduced SAIVRD ODE system if and only if `R_0 < 1`. -/
theorem dfe_isLocallyAsymptoticallyStable_iff {B μ β v w ρ γ N₀ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀) :
    ODE.IsLocallyAsymptoticallyStable
      (saivrdReducedFieldVec B μ β v w ρ γ N₀) (dfePointVec B μ v) ↔
    saivrdR0 B μ β v w N₀ < 1 := by
  refine ⟨fun hstab ↦ ?_, dfe_isLocallyAsymptoticallyStable_of_lt hμ hv hw hρ hγ hN₀⟩
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hnot with heq | hgt
  · exact dfe_not_isLocallyAsymptoticallyStable_of_eq hB hμ hβ hv hw hN₀ heq.symm hstab
  · exact dfe_not_isLocallyAsymptoticallyStable_of_gt hμ hv hw hN₀ hgt hstab

/-- The unique endemic equilibrium `(S^*, A^*, I^*, V^*, R^*)` for `R_0 > 1`. -/
noncomputable def endemicPoint (B μ β v w ρ γ N₀ : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let S_star := ((w + μ) / β) * N₀
  let A_star := (B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)
  let I_star := (w / (ρ + γ + μ)) * A_star
  let V_star := (v / μ) * S_star
  let R_star := (γ / μ) * I_star
  (S_star, A_star, I_star, V_star, R_star)

/-- Unfolding lemma for `endemicPoint`. -/
theorem endemicPoint_def (B μ β v w ρ γ N₀ : ℝ) :
    endemicPoint B μ β v w ρ γ N₀ =
      (((w + μ) / β) * N₀,
       (B - (v + μ) * (w + μ) * N₀ / β) / (w + μ),
       (w / (ρ + γ + μ)) * ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)),
       (v / μ) * (((w + μ) / β) * N₀),
       (γ / μ) * ((w / (ρ + γ + μ)) * ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)))) := by
  rw [endemicPoint]

/-- The unique endemic equilibrium in `Fin 5 → ℝ` for `R_0 > 1`. -/
noncomputable def endemicPointVec (B μ β v w ρ γ N₀ : ℝ) : Fin 5 → ℝ :=
  let S_star := ((w + μ) / β) * N₀
  let A_star := (B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)
  let I_star := (w / (ρ + γ + μ)) * A_star
  let V_star := (v / μ) * S_star
  let R_star := (γ / μ) * I_star
  ![S_star, A_star, I_star, V_star, R_star]

/-- Unfolding lemma for `endemicPointVec`. -/
theorem endemicPointVec_def (B μ β v w ρ γ N₀ : ℝ) :
    endemicPointVec B μ β v w ρ γ N₀ =
      ![((w + μ) / β) * N₀,
        (B - (v + μ) * (w + μ) * N₀ / β) / (w + μ),
        (w / (ρ + γ + μ)) * ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)),
        (v / μ) * (((w + μ) / β) * N₀),
        (γ / μ) * ((w / (ρ + γ + μ)) * ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)))] := by
  rw [endemicPointVec]

@[simp]
theorem endemicPointVec_apply_zero (B μ β v w ρ γ N₀ : ℝ) :
    endemicPointVec B μ β v w ρ γ N₀ 0 = ((w + μ) / β) * N₀ := by
  rw [endemicPointVec]; rfl

@[simp]
theorem endemicPointVec_apply_one (B μ β v w ρ γ N₀ : ℝ) :
    endemicPointVec B μ β v w ρ γ N₀ 1 =
      (B - (v + μ) * (w + μ) * N₀ / β) / (w + μ) := by
  rw [endemicPointVec]; rfl

@[simp]
theorem endemicPointVec_apply_two (B μ β v w ρ γ N₀ : ℝ) :
    endemicPointVec B μ β v w ρ γ N₀ 2 =
      (w / (ρ + γ + μ)) * ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)) := by
  rw [endemicPointVec]; rfl

@[simp]
theorem endemicPointVec_apply_three (B μ β v w ρ γ N₀ : ℝ) :
    endemicPointVec B μ β v w ρ γ N₀ 3 = (v / μ) * (((w + μ) / β) * N₀) := by
  rw [endemicPointVec]; rfl

@[simp]
theorem endemicPointVec_apply_four (B μ β v w ρ γ N₀ : ℝ) :
    endemicPointVec B μ β v w ρ γ N₀ 4 =
      (γ / μ) * ((w / (ρ + γ + μ)) * ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ))) := by
  rw [endemicPointVec]; rfl

/-- Existence and uniqueness of the endemic equilibrium `(S^*, A^*, I^*, V^*, R^*)` with
`A^* > 0` and `I^* > 0` whenever `R_0 > 1` (Theorem 2.3). -/
theorem endemicEquilibrium_iff {B μ β v w ρ γ N₀ : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 < w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀)
    (x : ℝ × ℝ × ℝ × ℝ × ℝ) :
    (saivrdReducedField B μ β v w ρ γ N₀ x = (0, 0, 0, 0, 0) ∧ 0 < x.2.1 ∧ 0 < x.2.2.1) ↔
      (1 < saivrdR0 B μ β v w N₀ ∧ x = endemicPoint B μ β v w ρ γ N₀) := by
  have hvμ : 0 < v + μ := by linarith
  have hwμ : 0 < w + μ := by linarith
  have hργμ : 0 < ρ + γ + μ := by linarith
  have hR0_gt : 0 < β → (1 < saivrdR0 B μ β v w N₀ ↔ 0 < B - (v + μ) * (w + μ) * N₀ / β) :=
    fun hβ_pos ↦ by
      rw [saivrdR0_def, one_lt_div (mul_pos (mul_pos hN₀ hvμ) hwμ)]
      constructor
      · intro h
        have : (v + μ) * (w + μ) * N₀ / β < B := by
          rw [div_lt_iff₀ hβ_pos]
          linarith
        linarith
      · intro h
        have : (v + μ) * (w + μ) * N₀ / β < B := by linarith
        rw [div_lt_iff₀ hβ_pos] at this
        linarith
  rcases x with ⟨S, A, I, V, R⟩
  simp only [saivrdReducedField, endemicPoint, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hA, hI⟩
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · simp only [zero_div, zero_mul, zero_sub, neg_eq_zero] at h2
        linarith [mul_pos hwμ hA]
      · exact hβ_pos
    have hS_eq : S = ((w + μ) / β) * N₀ := by
      have hfac : (β / N₀) * A * S - (w + μ) * A = ((β / N₀) * S - (w + μ)) * A := by ring
      rw [hfac, mul_eq_zero] at h2
      rcases h2 with hS0 | hA0
      · field_simp [ne_of_gt hN₀, ne_of_gt hβ_pos] at hS0 ⊢
        linarith
      · linarith
    have hA_eq : A = (B - (v + μ) * (w + μ) * N₀ / β) / (w + μ) := by
      rw [hS_eq] at h1
      field_simp [ne_of_gt hN₀, ne_of_gt hβ_pos, ne_of_gt hwμ] at h1 ⊢
      linarith
    have hI_eq : I = (w / (ρ + γ + μ)) * ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)) := by
      rw [← hA_eq]
      field_simp [ne_of_gt hργμ] at h3 ⊢
      linarith
    have hV_eq : V = (v / μ) * (((w + μ) / β) * N₀) := by
      rw [hS_eq] at h4
      field_simp [ne_of_gt hμ] at h4 ⊢
      linarith
    have hR_eq : R = (γ / μ) *
        ((w / (ρ + γ + μ)) * ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ))) := by
      rw [← hI_eq]
      field_simp [ne_of_gt hμ] at h5 ⊢
      linarith
    have hnum_pos : 0 < B - (v + μ) * (w + μ) * N₀ / β := by
      rw [hA_eq, div_pos_iff_of_pos_right hwμ] at hA
      exact hA
    exact ⟨(hR0_gt hβ_pos).mpr hnum_pos, hS_eq, hA_eq, hI_eq, hV_eq, hR_eq⟩
  · rintro ⟨hR0, hS_eq, hA_eq, hI_eq, hV_eq, hR_eq⟩
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · rw [saivrdR0_def, mul_zero, zero_div] at hR0
        linarith
      · exact hβ_pos
    have hnum_pos : 0 < B - (v + μ) * (w + μ) * N₀ / β := (hR0_gt hβ_pos).mp hR0
    have hA_pos : 0 < A := by
      rw [hA_eq]
      exact div_pos hnum_pos hwμ
    have hI_pos : 0 < I := by
      rw [hI_eq]
      exact mul_pos (div_pos hw hργμ) (div_pos hnum_pos hwμ)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hA_pos, hI_pos⟩
    · rw [hS_eq, hA_eq]
      field_simp [ne_of_gt hN₀, ne_of_gt hβ_pos, ne_of_gt hwμ]
      ring
    · rw [hS_eq, hA_eq]
      field_simp [ne_of_gt hN₀, ne_of_gt hβ_pos, ne_of_gt hwμ]
      ring
    · rw [hA_eq, hI_eq]
      field_simp [ne_of_gt hργμ, ne_of_gt hwμ]
      ring
    · rw [hS_eq, hV_eq]
      field_simp [ne_of_gt hμ]
      ring
    · rw [hI_eq, hR_eq]
      field_simp [ne_of_gt hμ]
      ring

/-- Vector form (`Fin 5 → ℝ`) of existence and uniqueness of the endemic equilibrium
(Theorem 2.3). -/
theorem endemicEquilibriumVec_iff {B μ β v w ρ γ N₀ : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 < w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀)
    (x : Fin 5 → ℝ) :
    (saivrdReducedFieldVec B μ β v w ρ γ N₀ x = 0 ∧ 0 < x 1 ∧ 0 < x 2) ↔
      (1 < saivrdR0 B μ β v w N₀ ∧ x = endemicPointVec B μ β v w ρ γ N₀) := by
  have hiff := endemicEquilibrium_iff (B := B) hμ hβ hv hw hρ hγ hN₀ (x 0, x 1, x 2, x 3, x 4)
  have hfield : saivrdReducedFieldVec B μ β v w ρ γ N₀ x = 0 ↔
      saivrdReducedField B μ β v w ρ γ N₀ (x 0, x 1, x 2, x 3, x 4) = (0, 0, 0, 0, 0) := by
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      have h4 := congrFun h 4
      simp_all [saivrdReducedFieldVec_apply, saivrdReducedField, Prod.mk.injEq]
    · intro h
      funext i
      fin_cases i <;> simp_all [saivrdReducedFieldVec_apply, saivrdReducedField, Prod.mk.injEq]
  have hpt : x = endemicPointVec B μ β v w ρ γ N₀ ↔
      (x 0, x 1, x 2, x 3, x 4) = endemicPoint B μ β v w ρ γ N₀ := by
    constructor
    · intro h
      subst h
      simp [endemicPointVec, endemicPoint]
    · intro h
      funext i
      fin_cases i <;> simp_all [endemicPointVec, endemicPoint, Prod.mk.injEq]
  rw [hfield, hpt]
  exact hiff

/-- Counterexample refuting the endemic equilibrium formula for `I^*` in the proof of
Theorem 2.3: at `(B, \mu, \beta, v, w, \rho, \gamma, N_0) = (10, 1, 1, 1, 2, 1, 1, 1)` (where
`R_0 = 5/3 > 1`), the expression
`(B - (v + \mu)(w + \mu)N_0 / \beta) / ((1 + 1/w)(w + \mu)(\rho + \gamma + \mu))`
gives `8 / 27` instead of `8 / 9`, violating `w A^* - (\rho + \gamma + \mu) I^* = 0`. -/
theorem erratum_endemic_I_star_counterexample :
    let B : ℝ := 10
    let μ : ℝ := 1
    let β : ℝ := 1
    let v : ℝ := 1
    let w : ℝ := 2
    let ρ : ℝ := 1
    let γ : ℝ := 1
    let N₀ : ℝ := 1
    let A_star := (B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)
    let I_paper := (B - (v + μ) * (w + μ) * N₀ / β) / ((1 + 1 / w) * (w + μ) * (ρ + γ + μ))
    1 < saivrdR0 B μ β v w N₀ ∧ w * A_star - (ρ + γ + μ) * I_paper ≠ 0 := by
  dsimp only
  rw [saivrdR0_def]
  constructor <;> norm_num

/-- Counterexample showing `0 < w` is necessary in `endemicEquilibrium_iff` and Theorem 2.3:
at `(B, \mu, \beta, v, w, \rho, \gamma, N_0) = (4, 1, 4, 1, 0, 1, 1, 1)`, `R_0 = 8 > 1`, yet any
equilibrium of the reduced system has `I^* = 0`, so no endemic equilibrium with `A^* > 0` and
`I^* > 0` exists. -/
theorem endemicEquilibrium_w_zero_counterexample :
    1 < saivrdR0 4 1 4 1 0 1 ∧
    ¬ ∃ x : ℝ × ℝ × ℝ × ℝ × ℝ,
      saivrdReducedField 4 1 4 1 0 1 1 1 x = (0, 0, 0, 0, 0) ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 := by
  refine ⟨by rw [saivrdR0_def]; norm_num, ?_⟩
  rintro ⟨⟨S, A, I, V, R⟩, hfield, _, hI⟩
  simp only [saivrdReducedField_apply, Prod.mk.injEq] at hfield
  linarith [hfield.2.2.1]

/-- Whenever `R_0 > 1`, the unique endemic equilibrium is spectrally Hurwitz stable: every
complex eigenvalue of its reduced Jacobian matrix has strictly negative real part. -/
theorem endemicEquilibrium_spectral_stability {B μ β v w ρ γ N₀ : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 < w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀) (hR0 : 1 < saivrdR0 B μ β v w N₀) :
    ∀ z : ℂ, (((saivrdReducedJacobian μ β v w ρ γ N₀
        (endemicPoint B μ β v w ρ γ N₀).1
        (endemicPoint B μ β v w ρ γ N₀).2.1).charpoly).map (algebraMap ℝ ℂ)).eval z = 0 →
      z.re < 0 := by
  have hβ_pos : 0 < β := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · rw [saivrdR0_def, mul_zero, zero_div] at hR0
      linarith
    · exact hβ_pos
  have hvμ : 0 < v + μ := by linarith
  have hwμ : 0 < w + μ := by linarith
  set b : ℝ := (v + μ) * saivrdR0 B μ β v w N₀
  set c : ℝ := (v + μ) * (w + μ) * (saivrdR0 B μ β v w N₀ - 1)
  have hb_pos : 0 < b := mul_pos hvμ (by linarith)
  have hc_pos : 0 < c := mul_pos (mul_pos hvμ hwμ) (by linarith)
  have hchar : ((saivrdReducedJacobian μ β v w ρ γ N₀
      (endemicPoint B μ β v w ρ γ N₀).1
      (endemicPoint B μ β v w ρ γ N₀).2.1).charpoly).map (algebraMap ℝ ℂ) =
      (X + C ((ρ + γ + μ : ℝ) : ℂ)) * (X + C (μ : ℂ)) ^ 2 *
        (X ^ 2 + C (b : ℂ) * X + C (c : ℂ)) := by
    rw [saivrdReducedJacobian_charpoly]
    simp only [endemicPoint, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    have hb_eq : v + w + 2 * μ + β / N₀ *
        ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ) - (w + μ) / β * N₀) = b := by
      simp only [b, saivrdR0]
      field_simp [ne_of_gt hN₀, ne_of_gt hβ_pos, ne_of_gt hvμ, ne_of_gt hwμ]
      ring
    have hc_eq : (v + μ) * (w + μ - β / N₀ * ((w + μ) / β * N₀)) +
        β / N₀ * ((B - (v + μ) * (w + μ) * N₀ / β) / (w + μ)) * (w + μ) = c := by
      simp only [c, saivrdR0]
      field_simp [ne_of_gt hN₀, ne_of_gt hβ_pos, ne_of_gt hvμ, ne_of_gt hwμ]
      ring
    congr 1
    rw [hb_eq, hc_eq]
    simp only [Complex.coe_algebraMap]
  rw [hchar]
  intro z hz
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at hz
  rcases hz with ((h1 | h2) | hquad)
  · have := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  · have := congrArg Complex.re h2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  · exact re_lt_zero_of_quadratic_root hb_pos hc_pos (by simpa [sq] using hquad)

/-- Hurwitz matrix characterization of endemic equilibrium stability for `R_0 > 1`
(Theorem 2.3). -/
theorem endemicEquilibrium_isHurwitzStable {B μ β v w ρ γ N₀ : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 < w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀) (hR0 : 1 < saivrdR0 B μ β v w N₀) :
    (saivrdReducedJacobian μ β v w ρ γ N₀
      (endemicPoint B μ β v w ρ γ N₀).1
      (endemicPoint B μ β v w ρ γ N₀).2.1).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  simp only [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact endemicEquilibrium_spectral_stability hμ hβ hv hw hρ hγ hN₀ hR0

/-- Theorem 2.3: whenever `R_0 > 1`, the unique endemic equilibrium
`endemicPointVec B μ β v w ρ γ N₀` is locally asymptotically stable for the reduced SAIVRD
ODE system. -/
theorem endemicEquilibrium_isLocallyAsymptoticallyStable {B μ β v w ρ γ N₀ : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hw : 0 < w)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hN₀ : 0 < N₀) (hR0 : 1 < saivrdR0 B μ β v w N₀) :
    ODE.IsLocallyAsymptoticallyStable
      (saivrdReducedFieldVec B μ β v w ρ γ N₀)
      (endemicPointVec B μ β v w ρ γ N₀) := by
  have hf0 : saivrdReducedFieldVec B μ β v w ρ γ N₀
      (endemicPointVec B μ β v w ρ γ N₀) = 0 :=
    ((endemicEquilibriumVec_iff hμ hβ hv hw hρ hγ hN₀
      (endemicPointVec B μ β v w ρ γ N₀)).mpr ⟨hR0, rfl⟩).1
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_hurwitzStable hf0
    (hasFDerivAt_saivrdReducedFieldVec B μ β v w ρ γ N₀ (endemicPointVec B μ β v w ρ γ N₀))
    (endemicEquilibrium_isHurwitzStable hμ hβ hv hw hρ hγ hN₀ hR0)

/-- Strictly positive parameter non-vacuity witnesses for both subcritical (`R_0 < 1`, locally
asymptotically stable disease-free equilibrium) and supercritical (`1 < R_0`, locally
asymptotically stable endemic equilibrium) regimes. -/
theorem deterministicStability_witness :
    (saivrdR0 1 1 1 1 1 1 < 1 ∧
      ODE.IsLocallyAsymptoticallyStable
        (saivrdReducedFieldVec 1 1 1 1 1 1 1 1) (dfePointVec 1 1 1)) ∧
    (1 < saivrdR0 4 1 4 1 1 2 ∧
      ODE.IsLocallyAsymptoticallyStable
        (saivrdReducedFieldVec 4 1 4 1 1 1 1 2)
        (endemicPointVec 4 1 4 1 1 1 1 2)) := by
  have hR0_lt : saivrdR0 1 1 1 1 1 1 < 1 := by
    rw [saivrdR0_def]
    norm_num
  have hR0_gt : 1 < saivrdR0 4 1 4 1 1 2 := by
    rw [saivrdR0_def]
    norm_num
  refine ⟨⟨hR0_lt, ?_⟩, ⟨hR0_gt, ?_⟩⟩
  · exact dfe_isLocallyAsymptoticallyStable_of_lt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR0_lt
  · exact endemicEquilibrium_isLocallyAsymptoticallyStable
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hR0_gt

end Papers.arxiv_2209_02880
