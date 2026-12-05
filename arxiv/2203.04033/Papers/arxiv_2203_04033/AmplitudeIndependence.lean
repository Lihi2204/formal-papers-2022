module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, Daniel J. Ratliff,
   "Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water",
   arXiv:2203.04033 (v1), https://arxiv.org/abs/2203.04033. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04033.AveragedLagrangian
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Independence of the Mean-Flow and Wave Amplitude Parameters

Formalization of Section 4.1 (, lines 791–873) of
`r_W67_b_goode.tex` (`arXiv:2203.04033v1`), covering:

- the `2 × 2` linear system `amplitudeMatrix` and `amplitudeRHS` (`(\ref{a-b-eqn})`)
  combining the leading-order stationarity relations `(\ref{L-meanflow-derivs})` and
  `(\ref{omega-nonl})`, proved equivalent in `amplitudeMatrix_mulVec_iff`,
- exact determinants `amplitudeMatrix_det_classical` (matching line 821) and
  `amplitudeMatrix_det_printed`, positivity for `0 < T₁^2 ≤ 1`
  (`amplitudeMatrix_det_classical_pos`, `amplitudeMatrix_det_printed_pos`), and the
  counterexample `amplitudeMatrix_det_tex_erratum` documenting the printed `9 T₁^3` vs.
  classical `8 T₁^3` denominator in `(\ref{D0-def})`,
- unique inversion `(a^2, b)` via `solvedWaveEnergyFactor`, `solvedMeanWaveNumProd`,
  `solvedWaveAmpSq`, `solvedMeanAmp`, and `amplitude_system_existsUnique`
  (`(\ref{ba-parameters})`), together with the consistent `classicalAveragedLagrangian`,
  the amplitude-eliminated Lagrangian `eliminatedLagrangian`, their exact comparison with
  `averagedLagrangian` (`eliminatedLagrangian_eq_classicalAveragedLagrangian`,
  `eliminatedLagrangian_sub_averagedLagrangian`), exact stationarity
  `classicalAveragedLagrangian_stationary_at_solved`, and the concrete witness
  `eliminatedLagrangian_stokes_consistency_witness`, and
- Whitham's amplitude relation `whithamBARelation` (`(\ref{ba-relationship})`), the induced
  modulation-space hypersurface constraint `whithamConstraintF = 0`, and explicit witness
  `amplitude_independence_witness` showing genuine independence of `(a, b)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_04033

noncomputable section

open scoped Matrix

/-! ### Linear Amplitude System -/

/-- Coefficient matrix `[[D₀ / (2 T₁), (1 / T₁ - T₁) / 2], [(1 / T₁ - T₁) / 2, 2]]`
of the linear system for `((k a)^2, k b)` arising from the leading-order stationarity
equations of the coupled averaged Lagrangian. -/
def amplitudeMatrix (D₀ T₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![D₀ / (2 * T₁), (1 / T₁ - T₁) / 2], ![(1 / T₁ - T₁) / 2, 2]]

theorem amplitudeMatrix_def :
    amplitudeMatrix = fun D₀ T₁ ↦
      Matrix.of ![![D₀ / (2 * T₁), (1 / T₁ - T₁) / 2], ![(1 / T₁ - T₁) / 2, 2]] := by
  funext D₀ T₁; exact amplitudeMatrix.eq_1 D₀ T₁

@[simp]
theorem amplitudeMatrix_apply (D₀ T₁ : ℝ) :
    amplitudeMatrix D₀ T₁ =
      Matrix.of ![![D₀ / (2 * T₁), (1 / T₁ - T₁) / 2], ![(1 / T₁ - T₁) / 2, 2]] :=
  amplitudeMatrix.eq_1 D₀ T₁

/-- Right-hand side vector `[ω / ω₀ - 1 - u / c₀, 2 γ k / g - k u^2 / g]` of the
linear amplitude system for `((k a)^2, k b)`. -/
def amplitudeRHS (k ω ω₀ u c₀ γ g : ℝ) : Fin 2 → ℝ :=
  ![ω / ω₀ - 1 - u / c₀, 2 * γ * k / g - k * u ^ 2 / g]

theorem amplitudeRHS_def :
    amplitudeRHS = fun k ω ω₀ u c₀ γ g ↦
      ![ω / ω₀ - 1 - u / c₀, 2 * γ * k / g - k * u ^ 2 / g] := by
  funext k ω ω₀ u c₀ γ g; exact amplitudeRHS.eq_1 k ω ω₀ u c₀ γ g

@[simp]
theorem amplitudeRHS_apply (k ω ω₀ u c₀ γ g : ℝ) :
    amplitudeRHS k ω ω₀ u c₀ γ g =
      ![ω / ω₀ - 1 - u / c₀, 2 * γ * k / g - k * u ^ 2 / g] :=
  amplitudeRHS.eq_1 k ω ω₀ u c₀ γ g

/-- Equivalence between the matrix amplitude system for `((k a)^2, k b)` and the two
rearranged leading-order stationarity equations for `ω / ω₀` and `g b`. -/
theorem amplitudeMatrix_mulVec_iff {D₀ T₁ k ω ω₀ u c₀ γ g a b : ℝ}
    (hg : g ≠ 0) (hk : k ≠ 0) (hω₀ : ω₀ ≠ 0) (hT₁ : T₁ ≠ 0) (hc₀ : c₀ = ω₀ / k) :
    amplitudeMatrix D₀ T₁ *ᵥ ![(k * a) ^ 2, k * b] = amplitudeRHS k ω ω₀ u c₀ γ g ↔
      ω / ω₀ =
        1 + (D₀ / (2 * T₁)) * (k * a) ^ 2 + (1 / 2) * (1 / T₁ - T₁) * (k * b) +
          k * u / ω₀ ∧
        g * b + (g * k / 4) * (1 / T₁ - T₁) * a ^ 2 = γ - u ^ 2 / 2 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [amplitudeMatrix_apply, amplitudeRHS_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hc₀]
  constructor <;>
    · rintro ⟨h0, h1⟩
      exact ⟨by field_simp [hT₁, hω₀, hk] at h0 ⊢; linarith,
        by field_simp [hg, hk, hT₁] at h1 ⊢; linarith⟩

/-- Leading-order `b`-stationarity of `averagedLagrangian` matches the rearranged
mean-flow amplitude equation. -/
theorem averagedLagrangian_deriv_b_eq_zero_iff {a b ω k γ u g h₀ : ℝ}
    (hk : k ≠ 0) (hh₀ : h₀ ≠ 0) :
    deriv (fun b' ↦ averagedLagrangian a b' ω k γ u g h₀) b = 0 ↔
      g * b + (g * k / 4) * (1 / Real.tanh (k * h₀) - Real.tanh (k * h₀)) * a ^ 2 =
        γ - u ^ 2 / 2 := by
  set T₁ := Real.tanh (k * h₀)
  have hT₁ : T₁ ≠ 0 := by
    rw [show T₁ = Real.sinh (k * h₀) / Real.cosh (k * h₀) from Real.tanh_eq_sinh_div_cosh _]
    exact div_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero hk hh₀)) (Real.cosh_pos _).ne'
  have ht1 : HasDerivAt (fun b' : ℝ ↦ ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b'))
      ((1 / 2 : ℝ) * u ^ 2 - γ) b := by
    simpa using ((hasDerivAt_id b).const_add h₀).const_mul ((1 / 2 : ℝ) * u ^ 2 - γ)
  have ht2 : HasDerivAt (fun b' : ℝ ↦ (1 / 2 : ℝ) * g * b' ^ 2)
      ((1 / 2 : ℝ) * g * ((2 : ℕ) * b ^ (2 - 1) * 1)) b :=
    ((hasDerivAt_id b).fun_pow 2).const_mul ((1 / 2 : ℝ) * g)
  have ht3 : HasDerivAt
      (fun b' : ℝ ↦ (1 / 2 : ℝ) * k * waveEnergyDensity g a * ((1 - T₁ ^ 2) / T₁) * b')
      ((1 / 2 : ℝ) * k * waveEnergyDensity g a * ((1 - T₁ ^ 2) / T₁)) b := by
    simpa using (hasDerivAt_id b).const_mul
      ((1 / 2 : ℝ) * k * waveEnergyDensity g a * ((1 - T₁ ^ 2) / T₁))
  have htot : HasDerivAt (fun b' ↦ averagedLagrangian a b' ω k γ u g h₀)
      (((1 / 2 : ℝ) * u ^ 2 - γ) + (1 / 2 : ℝ) * g * ((2 : ℕ) * b ^ (2 - 1) * 1) +
        (1 / 2 : ℝ) * k * waveEnergyDensity g a * ((1 - T₁ ^ 2) / T₁) + 0 + 0) b := by
    have h4 : HasDerivAt (fun _ : ℝ ↦
        (1 / 2 : ℝ) * waveEnergyDensity g a * (1 - (ω - u * k) ^ 2 / (g * k * T₁))) 0 b :=
      hasDerivAt_const b _
    have h5 : HasDerivAt (fun _ : ℝ ↦
        (1 / 2 : ℝ) * waveEnergyDensity g a ^ 2 * (k ^ 2 * stokesD0 T₁ / (g * T₁))) 0 b :=
      hasDerivAt_const b _
    have hsum := (((ht1.fun_add ht2).fun_add ht3).fun_add h4).fun_add h5
    simpa only [averagedLagrangian_apply, T₁] using hsum
  rw [htot.deriv, waveEnergyDensity_apply]
  have hsimp :
      ((1 / 2 : ℝ) * u ^ 2 - γ) + (1 / 2 : ℝ) * g * ((2 : ℕ) * b ^ (2 - 1) * 1) +
        (1 / 2 : ℝ) * k * ((1 / 2 : ℝ) * g * a ^ 2) * ((1 - T₁ ^ 2) / T₁) + 0 + 0 =
        g * b + (g * k / 4) * (1 / T₁ - T₁) * a ^ 2 - (γ - u ^ 2 / 2) := by
    simp only [Nat.cast_ofNat, mul_one]
    field_simp [hT₁]
    ring
  rw [hsimp, sub_eq_zero]

/-! ### Determinant Formula, Positivity, and Printed-Coefficient Erratum -/

/-- General determinant formula for `amplitudeMatrix D₀ T₁`. -/
theorem amplitudeMatrix_det_eq (D₀ T₁ : ℝ) :
    (amplitudeMatrix D₀ T₁).det =
      D₀ / T₁ - ((1 / T₁ - T₁) / 2) ^ 2 := by
  simp only [amplitudeMatrix_apply, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- With the classical Whitham Stokes coefficient `stokesD0Stokes`, the determinant of
`amplitudeMatrix` equals `(9 - 12 T₁^2 + 13 T₁^4 - 2 T₁^6) / (8 T₁^4)`. -/
theorem amplitudeMatrix_det_classical {T₁ : ℝ} (hT₁ : T₁ ≠ 0) :
    (amplitudeMatrix (stokesD0Stokes T₁) T₁).det =
      (9 - 12 * T₁ ^ 2 + 13 * T₁ ^ 4 - 2 * T₁ ^ 6) / (8 * T₁ ^ 4) := by
  rw [amplitudeMatrix_det_eq, stokesD0Stokes_apply]; field_simp [hT₁]; ring

/-- With the printed Stokes coefficient `stokesD0`, the determinant of `amplitudeMatrix`
equals `(36 - 49 T₁^2 + 54 T₁^4 - 9 T₁^6) / (36 T₁^4)`. -/
theorem amplitudeMatrix_det_printed {T₁ : ℝ} (hT₁ : T₁ ≠ 0) :
    (amplitudeMatrix (stokesD0 T₁) T₁).det =
      (36 - 49 * T₁ ^ 2 + 54 * T₁ ^ 4 - 9 * T₁ ^ 6) / (36 * T₁ ^ 4) := by
  rw [amplitudeMatrix_det_eq, stokesD0_apply]; field_simp [hT₁]; ring

/-- Counterexample documenting the denominator discrepancy in `stokesD0`: at `T₁ = 1`
(deep water) and `T₁ = 1 / 2` (finite depth), `(amplitudeMatrix (stokesD0 T₁) T₁).det`
disagrees with `(9 - 12 T₁^2 + 13 T₁^4 - 2 T₁^6) / (8 T₁^4)` (`8 / 9 ≠ 1` at `T₁ = 1`,
and `1727 / 144 ≠ 217 / 16` at `T₁ = 1 / 2`), whereas `stokesD0Stokes` matches it. -/
theorem amplitudeMatrix_det_tex_erratum :
    let printedDet : ℝ → ℝ := fun T₁ ↦ (amplitudeMatrix (stokesD0 T₁) T₁).det
    let classicalDet : ℝ → ℝ := fun T₁ ↦ (amplitudeMatrix (stokesD0Stokes T₁) T₁).det
    let targetDet : ℝ → ℝ :=
      fun T₁ ↦ (9 - 12 * T₁ ^ 2 + 13 * T₁ ^ 4 - 2 * T₁ ^ 6) / (8 * T₁ ^ 4)
    printedDet 1 = 8 / 9 ∧ classicalDet 1 = targetDet 1 ∧ printedDet 1 ≠ targetDet 1 ∧
      printedDet (1 / 2) = 1727 / 144 ∧ classicalDet (1 / 2) = targetDet (1 / 2) ∧
      printedDet (1 / 2) ≠ targetDet (1 / 2) := by
  intro printedDet classicalDet targetDet
  simp only [printedDet, classicalDet, targetDet, amplitudeMatrix_det_eq, stokesD0_apply,
    stokesD0Stokes_apply]
  norm_num

/-- Strict positivity of the classical amplitude-matrix determinant for `0 < T₁^2 ≤ 1`. -/
theorem amplitudeMatrix_det_classical_pos {T₁ : ℝ}
    (hT₁_pos : 0 < T₁ ^ 2) (hT₁_le : T₁ ^ 2 ≤ 1) :
    0 < (amplitudeMatrix (stokesD0Stokes T₁) T₁).det := by
  have hT₁ : T₁ ≠ 0 := sq_pos_iff.mp hT₁_pos
  rw [amplitudeMatrix_det_classical hT₁]
  refine div_pos ?_ (by positivity)
  have hsq : 0 ≤ (3 - 2 * T₁ ^ 2) ^ 2 := sq_nonneg _
  have hrem : 0 < T₁ ^ 4 * (9 - 2 * T₁ ^ 2) := mul_pos (by positivity) (by linarith)
  linarith [show 9 - 12 * T₁ ^ 2 + 13 * T₁ ^ 4 - 2 * T₁ ^ 6 =
      (3 - 2 * T₁ ^ 2) ^ 2 + T₁ ^ 4 * (9 - 2 * T₁ ^ 2) by ring]

/-- Strict positivity of the printed amplitude-matrix determinant for `0 < T₁^2 ≤ 1`. -/
theorem amplitudeMatrix_det_printed_pos {T₁ : ℝ}
    (hT₁_pos : 0 < T₁ ^ 2) (hT₁_le : T₁ ^ 2 ≤ 1) :
    0 < (amplitudeMatrix (stokesD0 T₁) T₁).det := by
  have hT₁ : T₁ ≠ 0 := sq_pos_iff.mp hT₁_pos
  rw [amplitudeMatrix_det_printed hT₁]
  refine div_pos ?_ (by positivity)
  have hsq : 0 ≤ (6 - (49 / 12 : ℝ) * T₁ ^ 2) ^ 2 := sq_nonneg _
  have hpos : 0 < (4079 / 144 : ℝ) * T₁ ^ 4 := by positivity
  have hrem : 0 ≤ 9 * T₁ ^ 4 * (1 - T₁ ^ 2) := mul_nonneg (by positivity) (sub_nonneg.mpr hT₁_le)
  linarith [show 36 - 49 * T₁ ^ 2 + 54 * T₁ ^ 4 - 9 * T₁ ^ 6 =
      (6 - (49 / 12 : ℝ) * T₁ ^ 2) ^ 2 + (4079 / 144 : ℝ) * T₁ ^ 4 +
        9 * T₁ ^ 4 * (1 - T₁ ^ 2) by ring]

/-! ### Unique Inversion and Eliminated Lagrangian -/

/-- Explicit Cramer solution for `(k a)^2` from the `2 × 2` system
`amplitudeMatrix D₀ T₁ *ᵥ ![E_k, kb] = ![r₁, r₂]`. -/
def solvedWaveEnergyFactor (D₀ T₁ r₁ r₂ : ℝ) : ℝ :=
  (2 * r₁ - ((1 / T₁ - T₁) / 2) * r₂) / (amplitudeMatrix D₀ T₁).det

theorem solvedWaveEnergyFactor_def :
    solvedWaveEnergyFactor = fun D₀ T₁ r₁ r₂ ↦
      (2 * r₁ - ((1 / T₁ - T₁) / 2) * r₂) / (amplitudeMatrix D₀ T₁).det := by
  funext D₀ T₁ r₁ r₂; exact solvedWaveEnergyFactor.eq_1 D₀ T₁ r₁ r₂

@[simp]
theorem solvedWaveEnergyFactor_apply (D₀ T₁ r₁ r₂ : ℝ) :
    solvedWaveEnergyFactor D₀ T₁ r₁ r₂ =
      (2 * r₁ - ((1 / T₁ - T₁) / 2) * r₂) / (amplitudeMatrix D₀ T₁).det :=
  solvedWaveEnergyFactor.eq_1 D₀ T₁ r₁ r₂

/-- Explicit Cramer solution for `k b` from `amplitudeMatrix D₀ T₁ *ᵥ ![E_k, kb] = ![r₁, r₂]`. -/
def solvedMeanWaveNumProd (D₀ T₁ r₁ r₂ : ℝ) : ℝ :=
  ((D₀ / (2 * T₁)) * r₂ - ((1 / T₁ - T₁) / 2) * r₁) / (amplitudeMatrix D₀ T₁).det

theorem solvedMeanWaveNumProd_def :
    solvedMeanWaveNumProd = fun D₀ T₁ r₁ r₂ ↦
      ((D₀ / (2 * T₁)) * r₂ - ((1 / T₁ - T₁) / 2) * r₁) / (amplitudeMatrix D₀ T₁).det := by
  funext D₀ T₁ r₁ r₂; exact solvedMeanWaveNumProd.eq_1 D₀ T₁ r₁ r₂

@[simp]
theorem solvedMeanWaveNumProd_apply (D₀ T₁ r₁ r₂ : ℝ) :
    solvedMeanWaveNumProd D₀ T₁ r₁ r₂ =
      ((D₀ / (2 * T₁)) * r₂ - ((1 / T₁ - T₁) / 2) * r₁) / (amplitudeMatrix D₀ T₁).det :=
  solvedMeanWaveNumProd.eq_1 D₀ T₁ r₁ r₂

/-- Explicit squared wave amplitude `a^2(ω, k, γ, u)` solving the classical amplitude
system. -/
def solvedWaveAmpSq (T₁ k ω ω₀ u c₀ γ g : ℝ) : ℝ :=
  let r := amplitudeRHS k ω ω₀ u c₀ γ g
  solvedWaveEnergyFactor (stokesD0Stokes T₁) T₁ (r 0) (r 1) / k ^ 2

theorem solvedWaveAmpSq_def :
    solvedWaveAmpSq = fun T₁ k ω ω₀ u c₀ γ g ↦
      let r := amplitudeRHS k ω ω₀ u c₀ γ g
      solvedWaveEnergyFactor (stokesD0Stokes T₁) T₁ (r 0) (r 1) / k ^ 2 := by
  funext T₁ k ω ω₀ u c₀ γ g; exact solvedWaveAmpSq.eq_1 T₁ k ω ω₀ u c₀ γ g

@[simp]
theorem solvedWaveAmpSq_apply (T₁ k ω ω₀ u c₀ γ g : ℝ) :
    solvedWaveAmpSq T₁ k ω ω₀ u c₀ γ g =
      solvedWaveEnergyFactor (stokesD0Stokes T₁) T₁
        (amplitudeRHS k ω ω₀ u c₀ γ g 0) (amplitudeRHS k ω ω₀ u c₀ γ g 1) / k ^ 2 :=
  solvedWaveAmpSq.eq_1 T₁ k ω ω₀ u c₀ γ g

/-- Explicit mean-flow surface displacement `b(ω, k, γ, u)` solving the classical
amplitude system. -/
def solvedMeanAmp (T₁ k ω ω₀ u c₀ γ g : ℝ) : ℝ :=
  let r := amplitudeRHS k ω ω₀ u c₀ γ g
  solvedMeanWaveNumProd (stokesD0Stokes T₁) T₁ (r 0) (r 1) / k

theorem solvedMeanAmp_def :
    solvedMeanAmp = fun T₁ k ω ω₀ u c₀ γ g ↦
      let r := amplitudeRHS k ω ω₀ u c₀ γ g
      solvedMeanWaveNumProd (stokesD0Stokes T₁) T₁ (r 0) (r 1) / k := by
  funext T₁ k ω ω₀ u c₀ γ g; exact solvedMeanAmp.eq_1 T₁ k ω ω₀ u c₀ γ g

@[simp]
theorem solvedMeanAmp_apply (T₁ k ω ω₀ u c₀ γ g : ℝ) :
    solvedMeanAmp T₁ k ω ω₀ u c₀ γ g =
      solvedMeanWaveNumProd (stokesD0Stokes T₁) T₁
        (amplitudeRHS k ω ω₀ u c₀ γ g 0) (amplitudeRHS k ω ω₀ u c₀ γ g 1) / k :=
  solvedMeanAmp.eq_1 T₁ k ω ω₀ u c₀ γ g

/-- Explicit equivalence characterizing all solutions `(E_k, kb)` of `amplitudeMatrix` when
the determinant is nonzero. -/
theorem amplitude_system_solve_iff {D₀ T₁ r₁ r₂ E_k kb : ℝ}
    (hdet : (amplitudeMatrix D₀ T₁).det ≠ 0) :
    amplitudeMatrix D₀ T₁ *ᵥ ![E_k, kb] = ![r₁, r₂] ↔
      E_k = solvedWaveEnergyFactor D₀ T₁ r₁ r₂ ∧
        kb = solvedMeanWaveNumProd D₀ T₁ r₁ r₂ := by
  simp only [solvedWaveEnergyFactor_apply, solvedMeanWaveNumProd_apply]
  rw [amplitudeMatrix_det_eq] at hdet ⊢
  rw [funext_iff, Fin.forall_fin_two]
  simp only [amplitudeMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set det : ℝ := D₀ / T₁ - ((1 / T₁ - T₁) / 2) ^ 2
  set a00 : ℝ := D₀ / (2 * T₁)
  set a01 : ℝ := (1 / T₁ - T₁) / 2
  have hdet_eq : det = 2 * a00 - a01 ^ 2 := by simp only [det, a00, a01]; ring
  constructor
  · rintro ⟨h0, h1⟩
    have hm1 : E_k * det = 2 * r₁ - a01 * r₂ := by
      have hid : E_k * det = 2 * (a00 * E_k + a01 * kb) - a01 * (a01 * E_k + 2 * kb) := by
        rw [hdet_eq]; ring
      rw [hid, show a00 * E_k + a01 * kb = r₁ from h0, show a01 * E_k + 2 * kb = r₂ from h1]
    have hm2 : kb * det = a00 * r₂ - a01 * r₁ := by
      have hid : kb * det = a00 * (a01 * E_k + 2 * kb) - a01 * (a00 * E_k + a01 * kb) := by
        rw [hdet_eq]; ring
      rw [hid, show a00 * E_k + a01 * kb = r₁ from h0, show a01 * E_k + 2 * kb = r₂ from h1]
    exact ⟨eq_div_of_mul_eq hdet hm1, eq_div_of_mul_eq hdet hm2⟩
  · rintro ⟨hE, hkb⟩
    rw [hE, hkb]
    refine ⟨?_, ?_⟩
    · rw [show a00 * ((2 * r₁ - a01 * r₂) / det) + a01 * ((a00 * r₂ - a01 * r₁) / det) =
          (det * r₁) / det by rw [hdet_eq]; ring, mul_div_cancel_left₀ _ hdet]
    · rw [show a01 * ((2 * r₁ - a01 * r₂) / det) + 2 * ((a00 * r₂ - a01 * r₁) / det) =
          (det * r₂) / det by rw [hdet_eq]; ring, mul_div_cancel_left₀ _ hdet]

/-- Existence and uniqueness of the solution `(E_k, kb)` to the classical `2 × 2` amplitude
system for any right-hand side `(r₁, r₂)` whenever `0 < T₁^2 ≤ 1`. -/
theorem amplitude_system_existsUnique {T₁ : ℝ}
    (hT₁_pos : 0 < T₁ ^ 2) (hT₁_le : T₁ ^ 2 ≤ 1) (r₁ r₂ : ℝ) :
    ∃! p : ℝ × ℝ,
      amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![p.1, p.2] = ![r₁, r₂] := by
  have hdet : (amplitudeMatrix (stokesD0Stokes T₁) T₁).det ≠ 0 :=
    (amplitudeMatrix_det_classical_pos hT₁_pos hT₁_le).ne'
  refine ⟨(solvedWaveEnergyFactor (stokesD0Stokes T₁) T₁ r₁ r₂,
      solvedMeanWaveNumProd (stokesD0Stokes T₁) T₁ r₁ r₂), ?_, ?_⟩
  · exact (amplitude_system_solve_iff hdet).mpr ⟨rfl, rfl⟩
  · intro p hp
    have hsol := (amplitude_system_solve_iff hdet).mp hp
    exact Prod.ext hsol.1 hsol.2

/-- Explicit equivalence characterizing `(a^2, b)` solving the classical amplitude system
in terms of `solvedWaveAmpSq` and `solvedMeanAmp`. -/
theorem amplitude_system_amp_solve_iff {T₁ k ω ω₀ u c₀ γ g aSq b : ℝ}
    (hT₁_pos : 0 < T₁ ^ 2) (hT₁_le : T₁ ^ 2 ≤ 1) (hk : k ≠ 0) :
    amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![k ^ 2 * aSq, k * b] =
        amplitudeRHS k ω ω₀ u c₀ γ g ↔
      aSq = solvedWaveAmpSq T₁ k ω ω₀ u c₀ γ g ∧
        b = solvedMeanAmp T₁ k ω ω₀ u c₀ γ g := by
  have hdet : (amplitudeMatrix (stokesD0Stokes T₁) T₁).det ≠ 0 :=
    (amplitudeMatrix_det_classical_pos hT₁_pos hT₁_le).ne'
  have hr : amplitudeRHS k ω ω₀ u c₀ γ g =
      ![amplitudeRHS k ω ω₀ u c₀ γ g 0, amplitudeRHS k ω ω₀ u c₀ γ g 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hr, amplitude_system_solve_iff hdet]
  simp only [solvedWaveAmpSq_apply, solvedMeanAmp_apply]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(eq_div_iff hk2).mpr (by linarith), (eq_div_iff hk).mpr (by linarith)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨by field_simp [hk2], by field_simp [hk]⟩

/-- Existence and uniqueness of `(a^2, b)` solving the classical amplitude system whenever
`0 < T₁^2 ≤ 1` and `k ≠ 0`. -/
theorem amplitude_system_amp_existsUnique {T₁ k ω ω₀ u c₀ γ g : ℝ}
    (hT₁_pos : 0 < T₁ ^ 2) (hT₁_le : T₁ ^ 2 ≤ 1) (hk : k ≠ 0) :
    ∃! p : ℝ × ℝ,
      amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![k ^ 2 * p.1, k * p.2] =
        amplitudeRHS k ω ω₀ u c₀ γ g := by
  refine ⟨(solvedWaveAmpSq T₁ k ω ω₀ u c₀ γ g, solvedMeanAmp T₁ k ω ω₀ u c₀ γ g), ?_, ?_⟩
  · exact (amplitude_system_amp_solve_iff hT₁_pos hT₁_le hk).mpr ⟨rfl, rfl⟩
  · intro p hp
    have hsol := (amplitude_system_amp_solve_iff hT₁_pos hT₁_le hk).mp hp
    exact Prod.ext hsol.1 hsol.2

/-- Classical leading-order averaged Lagrangian matching `averagedLagrangian` with Whitham's (1967)
Stokes coefficient `stokesD0Stokes` (`8 T₁^3` denominator) in the quartic `E^2` term, consistent
with `amplitudeMatrix (stokesD0Stokes T₁) T₁`. -/
def classicalAveragedLagrangian (a b ω k γ u g h₀ : ℝ) : ℝ :=
  let E := waveEnergyDensity g a
  let T₁ := Real.tanh (k * h₀)
  ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b) + (1 / 2 : ℝ) * g * b ^ 2 +
    (1 / 2 : ℝ) * k * E * ((1 - T₁ ^ 2) / T₁) * b +
    (1 / 2 : ℝ) * E * (1 - (ω - u * k) ^ 2 / (g * k * T₁)) +
    (1 / 2 : ℝ) * E ^ 2 * (k ^ 2 * stokesD0Stokes T₁ / (g * T₁))

/-- Explicit expansion of `classicalAveragedLagrangian`. -/
theorem classicalAveragedLagrangian_apply (a b ω k γ u g h₀ : ℝ) :
    classicalAveragedLagrangian a b ω k γ u g h₀ =
      ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b) + (1 / 2 : ℝ) * g * b ^ 2 +
        (1 / 2 : ℝ) * k * waveEnergyDensity g a *
          ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) * b +
        (1 / 2 : ℝ) * waveEnergyDensity g a *
          (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * h₀))) +
        (1 / 2 : ℝ) * waveEnergyDensity g a ^ 2 *
          (k ^ 2 * stokesD0Stokes (Real.tanh (k * h₀)) / (g * Real.tanh (k * h₀))) :=
  classicalAveragedLagrangian.eq_1 a b ω k γ u g h₀

/-- Exact difference between `classicalAveragedLagrangian` and the printed-coefficient
`averagedLagrangian`. -/
theorem classicalAveragedLagrangian_eq_averagedLagrangian_add (a b ω k γ u g h₀ : ℝ) :
    classicalAveragedLagrangian a b ω k γ u g h₀ =
      averagedLagrangian a b ω k γ u g h₀ +
        (1 / 2 : ℝ) * waveEnergyDensity g a ^ 2 *
          (k ^ 2 *
            (stokesD0Stokes (Real.tanh (k * h₀)) - stokesD0 (Real.tanh (k * h₀))) /
            (g * Real.tanh (k * h₀))) := by
  rw [classicalAveragedLagrangian_apply, averagedLagrangian_apply]
  ring

/-- Amplitude-eliminated averaged Lagrangian `L(ω, k, γ, u)` obtained by substituting
`a^2 = solvedWaveAmpSq` and `b = solvedMeanAmp` (with `T₁ = tanh(k h₀)`, `ω₀ = √(g k T₁)`,
`c₀ = ω₀ / k`) into `classicalAveragedLagrangian` using the consistent classical Stokes
coefficient `stokesD0Stokes T₁`. -/
def eliminatedLagrangian (ω k γ u g h₀ : ℝ) : ℝ :=
  let T₁ := Real.tanh (k * h₀)
  let ω₀ := Real.sqrt (g * k * T₁)
  let aSq := solvedWaveAmpSq T₁ k ω ω₀ u (ω₀ / k) γ g
  let b := solvedMeanAmp T₁ k ω ω₀ u (ω₀ / k) γ g
  ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b) + (1 / 2 : ℝ) * g * b ^ 2 +
    (1 / 2 : ℝ) * k * ((1 / 2 : ℝ) * g * aSq) * ((1 - T₁ ^ 2) / T₁) * b +
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * g * aSq) * (1 - (ω - u * k) ^ 2 / (g * k * T₁)) +
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * g * aSq) ^ 2 * (k ^ 2 * stokesD0Stokes T₁ / (g * T₁))

theorem eliminatedLagrangian_def :
    eliminatedLagrangian = fun ω k γ u g h₀ ↦
      let T₁ := Real.tanh (k * h₀)
      let ω₀ := Real.sqrt (g * k * T₁)
      let aSq := solvedWaveAmpSq T₁ k ω ω₀ u (ω₀ / k) γ g
      let b := solvedMeanAmp T₁ k ω ω₀ u (ω₀ / k) γ g
      ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b) + (1 / 2 : ℝ) * g * b ^ 2 +
        (1 / 2 : ℝ) * k * ((1 / 2 : ℝ) * g * aSq) * ((1 - T₁ ^ 2) / T₁) * b +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * g * aSq) * (1 - (ω - u * k) ^ 2 / (g * k * T₁)) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * g * aSq) ^ 2 *
          (k ^ 2 * stokesD0Stokes T₁ / (g * T₁)) := by
  funext ω k γ u g h₀; exact eliminatedLagrangian.eq_1 ω k γ u g h₀

@[simp]
theorem eliminatedLagrangian_apply (ω k γ u g h₀ : ℝ) :
    eliminatedLagrangian ω k γ u g h₀ =
      let T₁ := Real.tanh (k * h₀)
      let ω₀ := Real.sqrt (g * k * T₁)
      let aSq := solvedWaveAmpSq T₁ k ω ω₀ u (ω₀ / k) γ g
      let b := solvedMeanAmp T₁ k ω ω₀ u (ω₀ / k) γ g
      ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b) + (1 / 2 : ℝ) * g * b ^ 2 +
        (1 / 2 : ℝ) * k * ((1 / 2 : ℝ) * g * aSq) * ((1 - T₁ ^ 2) / T₁) * b +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * g * aSq) * (1 - (ω - u * k) ^ 2 / (g * k * T₁)) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * g * aSq) ^ 2 *
          (k ^ 2 * stokesD0Stokes T₁ / (g * T₁)) :=
  eliminatedLagrangian.eq_1 ω k γ u g h₀

/-- The amplitude-eliminated Lagrangian agrees identically with
`classicalAveragedLagrangian` whenever `a^2 = solvedWaveAmpSq ...` and
`b = solvedMeanAmp ...`. -/
theorem eliminatedLagrangian_eq_classicalAveragedLagrangian {a b ω k γ u g h₀ : ℝ}
    (ha : a ^ 2 =
      solvedWaveAmpSq (Real.tanh (k * h₀)) k ω
        (Real.sqrt (g * k * Real.tanh (k * h₀))) u
        (Real.sqrt (g * k * Real.tanh (k * h₀)) / k) γ g)
    (hb : b =
      solvedMeanAmp (Real.tanh (k * h₀)) k ω
        (Real.sqrt (g * k * Real.tanh (k * h₀))) u
        (Real.sqrt (g * k * Real.tanh (k * h₀)) / k) γ g) :
    eliminatedLagrangian ω k γ u g h₀ = classicalAveragedLagrangian a b ω k γ u g h₀ := by
  rw [eliminatedLagrangian_apply, classicalAveragedLagrangian_apply, waveEnergyDensity_apply,
    ha, hb]

/-- Exact algebraic discrepancy between the classically consistent `eliminatedLagrangian`
and the printed-coefficient `averagedLagrangian` along any solution `(a^2, b)` of the
classical amplitude system. -/
theorem eliminatedLagrangian_sub_averagedLagrangian {a b ω k γ u g h₀ : ℝ}
    (ha : a ^ 2 =
      solvedWaveAmpSq (Real.tanh (k * h₀)) k ω
        (Real.sqrt (g * k * Real.tanh (k * h₀))) u
        (Real.sqrt (g * k * Real.tanh (k * h₀)) / k) γ g)
    (hb : b =
      solvedMeanAmp (Real.tanh (k * h₀)) k ω
        (Real.sqrt (g * k * Real.tanh (k * h₀))) u
        (Real.sqrt (g * k * Real.tanh (k * h₀)) / k) γ g) :
    eliminatedLagrangian ω k γ u g h₀ - averagedLagrangian a b ω k γ u g h₀ =
      (1 / 2 : ℝ) * waveEnergyDensity g a ^ 2 *
        (k ^ 2 * (stokesD0Stokes (Real.tanh (k * h₀)) - stokesD0 (Real.tanh (k * h₀))) /
          (g * Real.tanh (k * h₀))) := by
  rw [eliminatedLagrangian_eq_classicalAveragedLagrangian ha hb,
    classicalAveragedLagrangian_eq_averagedLagrangian_add]
  ring

/-- Whenever `(a^2, b)` solves the classical amplitude system, `classicalAveragedLagrangian`
satisfies exact `b`-stationarity `∂_b L_c = 0` and exact `O(a * δ^2)` `a`-stationarity
`∂_a L_c = -(1/2) g a ((ω - u k) / ω₀ - 1)^2` with zero leading-order `O(a^2)` residual. -/
theorem classicalAveragedLagrangian_stationary_at_solved
    {T₁ a b ω ω₀ k γ u g h₀ : ℝ}
    (hg : g ≠ 0) (hk : k ≠ 0) (hT₁ : T₁ = Real.tanh (k * h₀))
    (hT₁_ne : T₁ ≠ 0) (hω₀_ne : ω₀ ≠ 0) (hω₀_sq : ω₀ ^ 2 = g * k * T₁)
    (hsol : amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![(k * a) ^ 2, k * b] =
      amplitudeRHS k ω ω₀ u (ω₀ / k) γ g) :
    deriv (fun b' ↦ classicalAveragedLagrangian a b' ω k γ u g h₀) b = 0 ∧
      deriv (fun a' ↦ classicalAveragedLagrangian a' b ω k γ u g h₀) a =
        -(1 / 2 : ℝ) * g * a * ((ω - u * k) / ω₀ - 1) ^ 2 := by
  obtain ⟨hω_eq, hb_eq⟩ := (amplitudeMatrix_mulVec_iff hg hk hω₀_ne hT₁_ne rfl).mp hsol
  have hb_deriv :
      deriv (fun b' ↦ classicalAveragedLagrangian a b' ω k γ u g h₀) b = 0 := by
    have ht1 : HasDerivAt (fun b' : ℝ ↦ ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b'))
        ((1 / 2 : ℝ) * u ^ 2 - γ) b := by
      simpa using ((hasDerivAt_id b).const_add h₀).const_mul ((1 / 2 : ℝ) * u ^ 2 - γ)
    have ht2 : HasDerivAt (fun b' : ℝ ↦ (1 / 2 : ℝ) * g * b' ^ 2)
        ((1 / 2 : ℝ) * g * ((2 : ℕ) * b ^ (2 - 1) * 1)) b :=
      ((hasDerivAt_id b).fun_pow 2).const_mul ((1 / 2 : ℝ) * g)
    have ht3 : HasDerivAt
        (fun b' : ℝ ↦ (1 / 2 : ℝ) * k * waveEnergyDensity g a * ((1 - T₁ ^ 2) / T₁) * b')
        ((1 / 2 : ℝ) * k * waveEnergyDensity g a * ((1 - T₁ ^ 2) / T₁)) b := by
      simpa using (hasDerivAt_id b).const_mul
        ((1 / 2 : ℝ) * k * waveEnergyDensity g a * ((1 - T₁ ^ 2) / T₁))
    have h4 : HasDerivAt (fun _ : ℝ ↦
        (1 / 2 : ℝ) * waveEnergyDensity g a * (1 - (ω - u * k) ^ 2 / (g * k * T₁))) 0 b :=
      hasDerivAt_const b _
    have h5 : HasDerivAt (fun _ : ℝ ↦
        (1 / 2 : ℝ) * waveEnergyDensity g a ^ 2 * (k ^ 2 * stokesD0Stokes T₁ / (g * T₁)))
        0 b :=
      hasDerivAt_const b _
    have htot : HasDerivAt (fun b' ↦ classicalAveragedLagrangian a b' ω k γ u g h₀)
        (((1 / 2 : ℝ) * u ^ 2 - γ) + (1 / 2 : ℝ) * g * ((2 : ℕ) * b ^ (2 - 1) * 1) +
          (1 / 2 : ℝ) * k * waveEnergyDensity g a * ((1 - T₁ ^ 2) / T₁) + 0 + 0) b := by
      have hsum := (((ht1.fun_add ht2).fun_add ht3).fun_add h4).fun_add h5
      simpa only [classicalAveragedLagrangian_apply, ← hT₁] using hsum
    rw [htot.deriv, waveEnergyDensity_apply]
    have hsimp :
        ((1 / 2 : ℝ) * u ^ 2 - γ) + (1 / 2 : ℝ) * g * ((2 : ℕ) * b ^ (2 - 1) * 1) +
          (1 / 2 : ℝ) * k * ((1 / 2 : ℝ) * g * a ^ 2) * ((1 - T₁ ^ 2) / T₁) + 0 + 0 =
          g * b + (g * k / 4) * (1 / T₁ - T₁) * a ^ 2 - (γ - u ^ 2 / 2) := by
      simp only [Nat.cast_ofNat, mul_one]
      field_simp [hT₁_ne]
      ring
    rw [hsimp, hb_eq, sub_self]
  have ha_deriv :
      deriv (fun a' ↦ classicalAveragedLagrangian a' b ω k γ u g h₀) a =
        -(1 / 2 : ℝ) * g * a * ((ω - u * k) / ω₀ - 1) ^ 2 := by
    have hE : HasDerivAt (fun a' : ℝ ↦ waveEnergyDensity g a') (g * a) a := by
      have hfun :
          (fun a' : ℝ ↦ waveEnergyDensity g a') = fun a' : ℝ ↦ (1 / 2 : ℝ) * g * a' ^ 2 := by
        ext a'; exact waveEnergyDensity_apply g a'
      have hd : HasDerivAt (fun a' : ℝ ↦ (1 / 2 : ℝ) * g * a' ^ 2)
          ((1 / 2 : ℝ) * g * ((2 : ℕ) * a ^ (2 - 1))) a :=
        (hasDerivAt_pow 2 a).const_mul ((1 / 2 : ℝ) * g)
      have hderiv : (1 / 2 : ℝ) * g * ((2 : ℕ) * a ^ (2 - 1)) = g * a := by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring
      rw [hfun, ← hderiv]
      exact hd
    have ht1 : HasDerivAt (fun _ : ℝ ↦ ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b)) 0 a :=
      hasDerivAt_const a _
    have ht2 : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) * g * b ^ 2) 0 a :=
      hasDerivAt_const a _
    have ht3 : HasDerivAt
        (fun a' : ℝ ↦ (1 / 2 : ℝ) * k * waveEnergyDensity g a' * ((1 - T₁ ^ 2) / T₁) * b)
        ((1 / 2 : ℝ) * k * (g * a) * ((1 - T₁ ^ 2) / T₁) * b) a :=
      ((hE.const_mul ((1 / 2 : ℝ) * k)).mul_const ((1 - T₁ ^ 2) / T₁)).mul_const b
    have ht4 : HasDerivAt
        (fun a' : ℝ ↦ (1 / 2 : ℝ) * waveEnergyDensity g a' * (1 - (ω - u * k) ^ 2 / (g * k * T₁)))
        ((1 / 2 : ℝ) * (g * a) * (1 - (ω - u * k) ^ 2 / (g * k * T₁))) a :=
      (hE.const_mul (1 / 2 : ℝ)).mul_const (1 - (ω - u * k) ^ 2 / (g * k * T₁))
    have ht5 : HasDerivAt
        (fun a' : ℝ ↦ (1 / 2 : ℝ) * waveEnergyDensity g a' ^ 2 *
          (k ^ 2 * stokesD0Stokes T₁ / (g * T₁)))
        ((1 / 2 : ℝ) * ((2 : ℕ) * waveEnergyDensity g a ^ (2 - 1) * (g * a)) *
          (k ^ 2 * stokesD0Stokes T₁ / (g * T₁))) a :=
      ((hE.fun_pow 2).const_mul (1 / 2 : ℝ)).mul_const (k ^ 2 * stokesD0Stokes T₁ / (g * T₁))
    have htot : HasDerivAt (fun a' ↦ classicalAveragedLagrangian a' b ω k γ u g h₀)
        (0 + 0 + (1 / 2 : ℝ) * k * (g * a) * ((1 - T₁ ^ 2) / T₁) * b +
          (1 / 2 : ℝ) * (g * a) * (1 - (ω - u * k) ^ 2 / (g * k * T₁)) +
          (1 / 2 : ℝ) * ((2 : ℕ) * waveEnergyDensity g a ^ (2 - 1) * (g * a)) *
            (k ^ 2 * stokesD0Stokes T₁ / (g * T₁))) a := by
      have hsum := (((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_add ht5
      simpa only [classicalAveragedLagrangian_apply, ← hT₁] using hsum
    rw [htot.deriv, waveEnergyDensity_apply]
    have hlin :
        (ω - u * k) / ω₀ - 1 =
          stokesD0Stokes T₁ / (2 * T₁) * (k * a) ^ 2 +
            (1 / 2 : ℝ) * (1 / T₁ - T₁) * (k * b) := by
      field_simp [hω₀_ne] at hω_eq ⊢
      linarith
    have hdisp : (ω - u * k) ^ 2 / (g * k * T₁) = ((ω - u * k) / ω₀) ^ 2 := by
      rw [← hω₀_sq]
      ring
    have hcomb :
        0 + 0 + (1 / 2 : ℝ) * k * (g * a) * ((1 - T₁ ^ 2) / T₁) * b +
          (1 / 2 : ℝ) * (g * a) * (1 - (ω - u * k) ^ 2 / (g * k * T₁)) +
          (1 / 2 : ℝ) * ((2 : ℕ) * ((1 / 2 : ℝ) * g * a ^ 2) ^ (2 - 1) * (g * a)) *
            (k ^ 2 * stokesD0Stokes T₁ / (g * T₁)) =
          g * a * (stokesD0Stokes T₁ / (2 * T₁) * (k * a) ^ 2 +
            (1 / 2 : ℝ) * (1 / T₁ - T₁) * (k * b)) +
            (1 / 2 : ℝ) * (g * a) * (1 - ((ω - u * k) / ω₀) ^ 2) := by
      rw [hdisp]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hg, hT₁_ne]
      ring
    rw [hcomb, ← hlin]
    ring
  exact ⟨hb_deriv, ha_deriv⟩

/-! ### Whitham's Amplitude Constraint and Hypersurface -/

/-- Whitham's restrictive relation expressing the mean-flow amplitude `b` in terms of
`a^2` via the linear group and phase speeds `cg` and `c₀`. -/
def whithamBARelation (g k h₀ c₀ cg a b : ℝ) : Prop :=
  k * b =
    -(1 / (2 * k * h₀ * (1 - cg ^ 2 / (g * h₀)))) * (2 * cg / c₀ - 1 / 2) * k ^ 2 * a ^ 2

theorem whithamBARelation_def :
    whithamBARelation = fun g k h₀ c₀ cg a b ↦
      k * b =
        -(1 / (2 * k * h₀ * (1 - cg ^ 2 / (g * h₀)))) *
          (2 * cg / c₀ - 1 / 2) * k ^ 2 * a ^ 2 := by
  funext g k h₀ c₀ cg a b; exact whithamBARelation.eq_1 g k h₀ c₀ cg a b

@[simp]
theorem whithamBARelation_iff (g k h₀ c₀ cg a b : ℝ) :
    whithamBARelation g k h₀ c₀ cg a b ↔
      k * b =
        -(1 / (2 * k * h₀ * (1 - cg ^ 2 / (g * h₀)))) *
          (2 * cg / c₀ - 1 / 2) * k ^ 2 * a ^ 2 :=
  iff_of_eq (whithamBARelation.eq_1 g k h₀ c₀ cg a b)

/-- Coefficient of the first component `r₁` in the modulation-space constraint
`F(ω, k, γ, u) = L_coeff * r₁ + R_coeff * r₂`. -/
def whithamConstraintLCoeff (T₁ k h₀ g c₀ cg : ℝ) : ℝ :=
  (-(2 * k * h₀ * (g * h₀ - cg ^ 2)) * ((1 / T₁ - T₁) / 2) +
    2 * (g * h₀ * (2 * cg / c₀ - 1 / 2))) /
      (amplitudeMatrix (stokesD0Stokes T₁) T₁).det

theorem whithamConstraintLCoeff_def :
    whithamConstraintLCoeff = fun T₁ k h₀ g c₀ cg ↦
      (-(2 * k * h₀ * (g * h₀ - cg ^ 2)) * ((1 / T₁ - T₁) / 2) +
        2 * (g * h₀ * (2 * cg / c₀ - 1 / 2))) /
          (amplitudeMatrix (stokesD0Stokes T₁) T₁).det := by
  funext T₁ k h₀ g c₀ cg; exact whithamConstraintLCoeff.eq_1 T₁ k h₀ g c₀ cg

@[simp]
theorem whithamConstraintLCoeff_apply (T₁ k h₀ g c₀ cg : ℝ) :
    whithamConstraintLCoeff T₁ k h₀ g c₀ cg =
      (-(2 * k * h₀ * (g * h₀ - cg ^ 2)) * ((1 / T₁ - T₁) / 2) +
        2 * (g * h₀ * (2 * cg / c₀ - 1 / 2))) /
          (amplitudeMatrix (stokesD0Stokes T₁) T₁).det :=
  whithamConstraintLCoeff.eq_1 T₁ k h₀ g c₀ cg

/-- Coefficient of the second component `r₂` in the modulation-space constraint
`F(ω, k, γ, u) = L_coeff * r₁ + R_coeff * r₂`. -/
def whithamConstraintRCoeff (T₁ k h₀ g c₀ cg : ℝ) : ℝ :=
  ((2 * k * h₀ * (g * h₀ - cg ^ 2)) * (stokesD0Stokes T₁ / (2 * T₁)) -
    (g * h₀ * (2 * cg / c₀ - 1 / 2)) * ((1 / T₁ - T₁) / 2)) /
      (amplitudeMatrix (stokesD0Stokes T₁) T₁).det

theorem whithamConstraintRCoeff_def :
    whithamConstraintRCoeff = fun T₁ k h₀ g c₀ cg ↦
      ((2 * k * h₀ * (g * h₀ - cg ^ 2)) * (stokesD0Stokes T₁ / (2 * T₁)) -
        (g * h₀ * (2 * cg / c₀ - 1 / 2)) * ((1 / T₁ - T₁) / 2)) /
          (amplitudeMatrix (stokesD0Stokes T₁) T₁).det := by
  funext T₁ k h₀ g c₀ cg; exact whithamConstraintRCoeff.eq_1 T₁ k h₀ g c₀ cg

@[simp]
theorem whithamConstraintRCoeff_apply (T₁ k h₀ g c₀ cg : ℝ) :
    whithamConstraintRCoeff T₁ k h₀ g c₀ cg =
      ((2 * k * h₀ * (g * h₀ - cg ^ 2)) * (stokesD0Stokes T₁ / (2 * T₁)) -
        (g * h₀ * (2 * cg / c₀ - 1 / 2)) * ((1 / T₁ - T₁) / 2)) /
          (amplitudeMatrix (stokesD0Stokes T₁) T₁).det :=
  whithamConstraintRCoeff.eq_1 T₁ k h₀ g c₀ cg

/-- Induced modulation-space constraint function `F(ω, k, γ, u)` obtained by substituting
the unique amplitude inversion `(solvedWaveEnergyFactor, solvedMeanWaveNumProd)` into
Whitham's `b`-`a` relation. -/
def whithamConstraintF (T₁ k h₀ g ω ω₀ u c₀ cg γ : ℝ) : ℝ :=
  let r := amplitudeRHS k ω ω₀ u c₀ γ g
  whithamConstraintLCoeff T₁ k h₀ g c₀ cg * r 0 +
    whithamConstraintRCoeff T₁ k h₀ g c₀ cg * r 1

theorem whithamConstraintF_def :
    whithamConstraintF = fun T₁ k h₀ g ω ω₀ u c₀ cg γ ↦
      let r := amplitudeRHS k ω ω₀ u c₀ γ g
      whithamConstraintLCoeff T₁ k h₀ g c₀ cg * r 0 +
        whithamConstraintRCoeff T₁ k h₀ g c₀ cg * r 1 := by
  funext T₁ k h₀ g ω ω₀ u c₀ cg γ; exact whithamConstraintF.eq_1 T₁ k h₀ g ω ω₀ u c₀ cg γ

@[simp]
theorem whithamConstraintF_apply (T₁ k h₀ g ω ω₀ u c₀ cg γ : ℝ) :
    whithamConstraintF T₁ k h₀ g ω ω₀ u c₀ cg γ =
      whithamConstraintLCoeff T₁ k h₀ g c₀ cg * amplitudeRHS k ω ω₀ u c₀ γ g 0 +
        whithamConstraintRCoeff T₁ k h₀ g c₀ cg * amplitudeRHS k ω ω₀ u c₀ γ g 1 :=
  whithamConstraintF.eq_1 T₁ k h₀ g ω ω₀ u c₀ cg γ

/-- Algebraic expansion of `whithamConstraintF` in terms of the unique amplitude
inverses `solvedMeanWaveNumProd` and `solvedWaveEnergyFactor`. -/
theorem whithamConstraintF_eq_linear_comb (T₁ k h₀ g ω ω₀ u c₀ cg γ : ℝ) :
    let r := amplitudeRHS k ω ω₀ u c₀ γ g
    whithamConstraintF T₁ k h₀ g ω ω₀ u c₀ cg γ =
      2 * k * h₀ * (g * h₀ - cg ^ 2) *
          solvedMeanWaveNumProd (stokesD0Stokes T₁) T₁ (r 0) (r 1) +
        g * h₀ * (2 * cg / c₀ - 1 / 2) *
          solvedWaveEnergyFactor (stokesD0Stokes T₁) T₁ (r 0) (r 1) := by
  simp only [whithamConstraintF_apply, whithamConstraintLCoeff_apply,
    whithamConstraintRCoeff_apply, solvedMeanWaveNumProd_apply, solvedWaveEnergyFactor_apply]
  ring

/-- Along any solution `(a, b)` of the classical amplitude system under nondegeneracy
hypotheses, Whitham's `b`-`a` relation holds if and only if the modulation parameters lie
on the hypersurface `whithamConstraintF = 0`. -/
theorem whithamBARelation_iff_constraint_eq_zero {T₁ k h₀ g ω ω₀ u c₀ cg γ a b : ℝ}
    (hk : k ≠ 0) (hh₀ : h₀ ≠ 0) (hg : g ≠ 0) (hcrit : 1 - cg ^ 2 / (g * h₀) ≠ 0)
    (hT₁_pos : 0 < T₁ ^ 2) (hT₁_le : T₁ ^ 2 ≤ 1)
    (hsol : amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![(k * a) ^ 2, k * b] =
      amplitudeRHS k ω ω₀ u c₀ γ g) :
    whithamBARelation g k h₀ c₀ cg a b ↔
      whithamConstraintF T₁ k h₀ g ω ω₀ u c₀ cg γ = 0 := by
  have hdet : (amplitudeMatrix (stokesD0Stokes T₁) T₁).det ≠ 0 :=
    (amplitudeMatrix_det_classical_pos hT₁_pos hT₁_le).ne'
  have hr : amplitudeRHS k ω ω₀ u c₀ γ g =
      ![amplitudeRHS k ω ω₀ u c₀ γ g 0, amplitudeRHS k ω ω₀ u c₀ γ g 1] := by
    ext i; fin_cases i <;> rfl
  rw [hr] at hsol
  obtain ⟨hE, hkb⟩ := (amplitude_system_solve_iff hdet).mp hsol
  rw [whithamConstraintF_eq_linear_comb, ← hE, ← hkb, whithamBARelation_iff]
  have hgh₀ : g * h₀ ≠ 0 := mul_ne_zero hg hh₀
  have hdiff : g * h₀ - cg ^ 2 ≠ 0 := fun h0 ↦ by
    apply hcrit; field_simp [hgh₀]; rw [h0, mul_zero]
  have hdiff' : h₀ * g - cg ^ 2 ≠ 0 := by simpa [mul_comm] using hdiff
  set α : ℝ := 2 * cg / c₀ - 1 / 2
  constructor
  · intro h; rw [h]; field_simp [hk, hh₀, hg, hcrit, hdiff, hdiff']; ring
  · intro h
    field_simp [hk, hh₀, hg, hcrit, hdiff, hdiff']
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hk) hh₀) ?_
    have h1 : (k ^ 2 * h₀) * (b * 2 * (h₀ * g - cg ^ 2)) - (k ^ 2 * h₀) * -(g * α * a ^ 2) =
        2 * k * h₀ * (g * h₀ - cg ^ 2) * (k * b) + g * h₀ * α * (k * a) ^ 2 := by ring
    linarith

private theorem two_lt_sinh_two : 2 < Real.sinh 2 := by
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp2 : (7 : ℝ) < Real.exp 2 := by
    have hmul : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.exp_add 1 1
    nlinarith
  have hinv : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
  rw [Real.sinh_eq]; linarith

private theorem witness_unit_data :
    let T₁ := Real.tanh 1
    let ω₀ := Real.sqrt T₁
    let cg := ω₀ * (1 / 2 + 1 / Real.sinh 2)
    0 < T₁ ^ 2 ∧ T₁ ^ 2 ≤ 1 ∧ cg ^ 2 < 1 ∧ 0 < ω₀ ∧ 2 < Real.sinh 2 ∧
      ∀ a b : ℝ,
        let ω :=
          ω₀ * (1 + (stokesD0Stokes T₁ / (2 * T₁)) * (1 * a) ^ 2 +
            (1 / 2) * (1 / T₁ - T₁) * (1 * b) + 1 * 0 / ω₀)
        let γ := 1 * b + (1 * 1 / 4) * (1 / T₁ - T₁) * a ^ 2 + 0 ^ 2 / 2
        amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![(1 * a) ^ 2, 1 * b] =
          amplitudeRHS 1 ω ω₀ 0 (ω₀ / 1) γ 1 := by
  intro T₁ ω₀ cg
  have hT₁_pos0 : 0 < T₁ := by
    rw [show T₁ = Real.sinh 1 / Real.cosh 1 from Real.tanh_eq_sinh_div_cosh 1]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  have hT₁_lt1 : T₁ < 1 := by
    rw [show T₁ = Real.sinh 1 / Real.cosh 1 from Real.tanh_eq_sinh_div_cosh 1,
      div_lt_one (Real.cosh_pos 1)]
    have hsq : Real.sinh 1 ^ 2 < Real.cosh 1 ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq 1]
    have hpos : 0 ≤ Real.cosh 1 := (Real.cosh_pos 1).le
    nlinarith [Real.sinh_pos_iff.mpr zero_lt_one]
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr hT₁_pos0
  have hsinh2 : (2 : ℝ) < Real.sinh 2 := two_lt_sinh_two
  have hfac_pos : 0 < 1 / 2 + 1 / Real.sinh 2 := by positivity
  have hfac_lt : 1 / 2 + 1 / Real.sinh 2 < 1 := by
    linarith [one_div_lt_one_div_of_lt two_pos hsinh2]
  have hcg_sq : cg ^ 2 < 1 := by
    have hfac_sq : (1 / 2 + 1 / Real.sinh 2) ^ 2 < 1 := by nlinarith
    have hid : cg ^ 2 = T₁ * (1 / 2 + 1 / Real.sinh 2) ^ 2 := by
      calc cg ^ 2 = ω₀ ^ 2 * (1 / 2 + 1 / Real.sinh 2) ^ 2 := by ring
        _ = T₁ * (1 / 2 + 1 / Real.sinh 2) ^ 2 := by rw [Real.sq_sqrt hT₁_pos0.le]
    nlinarith
  refine ⟨sq_pos_of_pos hT₁_pos0, by nlinarith, hcg_sq, hω₀_pos, hsinh2, fun a b ↦ ?_⟩
  dsimp only
  refine (amplitudeMatrix_mulVec_iff one_ne_zero one_ne_zero hω₀_pos.ne' hT₁_pos0.ne' rfl).mpr ?_
  exact ⟨by field_simp [hω₀_pos.ne'], by ring⟩

/-- Explicit physical witness showing genuine independence of `(a, b)`: at `g = 1`, `h₀ = 1`,
`k = 1`, `u = 0`, `T₁ = tanh 1`, `ω₀ = √T₁`, `c₀ = ω₀`, and `cg = c₀ (1 / 2 + 1 / sinh 2)`,
both `(a₁, b₁) = (1, 0)` and `(a₂, b₂) = (1, 1)` solve the classical amplitude system for
valid modulation parameters `(ω₁, γ₁)` and `(ω₂, γ₂)`, while `(a₁, b₁)` violates Whitham's
`b`-`a` relation and lies off the constraint hypersurface (`whithamConstraintF ≠ 0`). -/
theorem amplitude_independence_witness :
    let g : ℝ := 1
    let h₀ : ℝ := 1
    let k : ℝ := 1
    let u : ℝ := 0
    let T₁ : ℝ := Real.tanh (k * h₀)
    let ω₀ : ℝ := Real.sqrt (g * k * T₁)
    let c₀ : ℝ := ω₀ / k
    let cg : ℝ := c₀ * (1 / 2 + 1 / Real.sinh (2 * (k * h₀)))
    let a₁ : ℝ := 1
    let b₁ : ℝ := 0
    let a₂ : ℝ := 1
    let b₂ : ℝ := 1
    let ω₁ : ℝ :=
      ω₀ * (1 + (stokesD0Stokes T₁ / (2 * T₁)) * (k * a₁) ^ 2 +
        (1 / 2) * (1 / T₁ - T₁) * (k * b₁) + k * u / ω₀)
    let γ₁ : ℝ := g * b₁ + (g * k / 4) * (1 / T₁ - T₁) * a₁ ^ 2 + u ^ 2 / 2
    let ω₂ : ℝ :=
      ω₀ * (1 + (stokesD0Stokes T₁ / (2 * T₁)) * (k * a₂) ^ 2 +
        (1 / 2) * (1 / T₁ - T₁) * (k * b₂) + k * u / ω₀)
    let γ₂ : ℝ := g * b₂ + (g * k / 4) * (1 / T₁ - T₁) * a₂ ^ 2 + u ^ 2 / 2
    0 < T₁ ^ 2 ∧ T₁ ^ 2 ≤ 1 ∧ 1 - cg ^ 2 / (g * h₀) ≠ 0 ∧ (a₁, b₁) ≠ (a₂, b₂) ∧
      amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![(k * a₁) ^ 2, k * b₁] =
        amplitudeRHS k ω₁ ω₀ u c₀ γ₁ g ∧
      amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![(k * a₂) ^ 2, k * b₂] =
        amplitudeRHS k ω₂ ω₀ u c₀ γ₂ g ∧
      ¬ whithamBARelation g k h₀ c₀ cg a₁ b₁ ∧
      whithamConstraintF T₁ k h₀ g ω₁ ω₀ u c₀ cg γ₁ ≠ 0 := by
  intro g h₀ k u T₁ ω₀ c₀ cg a₁ b₁ a₂ b₂ ω₁ γ₁ ω₂ γ₂
  obtain ⟨hT₁_pos, hT₁_le, hcg_sq, hω₀_pos, hsinh2, hsol⟩ := witness_unit_data
  have hT₁_eq : T₁ = Real.tanh 1 := by simp [T₁, k, h₀]
  have hω₀_eq : ω₀ = Real.sqrt (Real.tanh 1) := by simp [ω₀, g, k, hT₁_eq]
  have hcg_eq : cg = Real.sqrt (Real.tanh 1) * (1 / 2 + 1 / Real.sinh 2) := by
    simp [cg, c₀, k, h₀, hω₀_eq]
  have hT₁_pos' : 0 < T₁ ^ 2 := by rw [hT₁_eq]; exact hT₁_pos
  have hT₁_le' : T₁ ^ 2 ≤ 1 := by rw [hT₁_eq]; exact hT₁_le
  have hcrit : 1 - cg ^ 2 / (g * h₀) ≠ 0 := by
    rw [hcg_eq]; simp only [g, h₀, mul_one, div_one]; linarith
  have hsol1 :
      amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![(k * a₁) ^ 2, k * b₁] =
        amplitudeRHS k ω₁ ω₀ u c₀ γ₁ g := by
    simpa [T₁, ω₀, c₀, g, k, h₀, u, ω₁, γ₁] using hsol a₁ b₁
  have hsol2 :
      amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![(k * a₂) ^ 2, k * b₂] =
        amplitudeRHS k ω₂ ω₀ u c₀ γ₂ g := by
    simpa [T₁, ω₀, c₀, g, k, h₀, u, ω₂, γ₂] using hsol a₂ b₂
  have hnot : ¬ whithamBARelation g k h₀ c₀ cg a₁ b₁ := by
    rw [whithamBARelation_iff]
    have hlhs : k * b₁ = 0 := by simp [k, b₁]
    have hfactor : 2 * cg / c₀ - 1 / 2 = 1 / 2 + 2 / Real.sinh 2 := by
      rw [hcg_eq]; simp only [c₀, k, div_one, hω₀_eq]; field_simp [hω₀_pos.ne']; ring
    have hden_pos : 0 < 2 * k * h₀ * (1 - cg ^ 2 / (g * h₀)) := by
      rw [hcg_eq]; simp only [k, h₀, g, mul_one, div_one]; linarith
    have hnum_pos : 0 < (2 * cg / c₀ - 1 / 2) * k ^ 2 * a₁ ^ 2 := by
      rw [hfactor]; simp only [k, a₁]
      have hsinh_pos : 0 < Real.sinh 2 := by linarith
      positivity
    have hpos : 0 < 1 / (2 * k * h₀ * (1 - cg ^ 2 / (g * h₀))) *
        ((2 * cg / c₀ - 1 / 2) * k ^ 2 * a₁ ^ 2) := mul_pos (one_div_pos.mpr hden_pos) hnum_pos
    linarith
  have hF : whithamConstraintF T₁ k h₀ g ω₁ ω₀ u c₀ cg γ₁ ≠ 0 := fun h0 ↦
    hnot ((whithamBARelation_iff_constraint_eq_zero one_ne_zero one_ne_zero one_ne_zero
      hcrit hT₁_pos' hT₁_le' hsol1).mpr h0)
  refine ⟨hT₁_pos', hT₁_le', hcrit, ?_, hsol1, hsol2, hnot, hF⟩
  intro hpair
  exact absurd (congrArg Prod.snd hpair) (by norm_num [b₁, b₂])

/-- Concrete consistency witness at `g = 1`, `h₀ = 1`, `k = 1`, `u = 0`, `(a, b) = (1, 0)`:
verifying `solvedWaveAmpSq = 1`, `solvedMeanAmp = 0`, exact equality
`eliminatedLagrangian = classicalAveragedLagrangian`, strict discrepancy from `averagedLagrangian`,
exact `b`-stationarity `∂_b L_c = 0`, and exact higher-order `a`-stationarity
`∂_a L_c = -(1/2) (D₀^Stokes / (2 T₁))^2`. -/
theorem eliminatedLagrangian_stokes_consistency_witness :
    let g : ℝ := 1
    let h₀ : ℝ := 1
    let k : ℝ := 1
    let u : ℝ := 0
    let T₁ : ℝ := Real.tanh 1
    let ω₀ : ℝ := Real.sqrt T₁
    let ω : ℝ := ω₀ * (1 + stokesD0Stokes T₁ / (2 * T₁))
    let γ : ℝ := (1 / 4 : ℝ) * (1 / T₁ - T₁)
    solvedWaveAmpSq T₁ k ω ω₀ u (ω₀ / k) γ g = 1 ∧
      solvedMeanAmp T₁ k ω ω₀ u (ω₀ / k) γ g = 0 ∧
      eliminatedLagrangian ω k γ u g h₀ = classicalAveragedLagrangian 1 0 ω k γ u g h₀ ∧
      eliminatedLagrangian ω k γ u g h₀ ≠ averagedLagrangian 1 0 ω k γ u g h₀ ∧
      deriv (fun b' ↦ classicalAveragedLagrangian 1 b' ω k γ u g h₀) 0 = 0 ∧
      deriv (fun a' ↦ classicalAveragedLagrangian a' 0 ω k γ u g h₀) 1 =
        -(1 / 2 : ℝ) * (stokesD0Stokes T₁ / (2 * T₁)) ^ 2 := by
  intro g h₀ k u T₁ ω₀ ω γ
  obtain ⟨hT₁_pos, hT₁_le, _, hω₀_pos, _, hsol_all⟩ := witness_unit_data
  have hT₁_pos0 : 0 < T₁ := by
    rw [show T₁ = Real.sinh 1 / Real.cosh 1 from Real.tanh_eq_sinh_div_cosh 1]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  have hT₁_ne : T₁ ≠ 0 := hT₁_pos0.ne'
  have hω₀_ne : ω₀ ≠ 0 := hω₀_pos.ne'
  have hsol :
      amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![(k * 1) ^ 2, k * 0] =
        amplitudeRHS k ω ω₀ u (ω₀ / k) γ g := by
    simpa [g, h₀, k, u, T₁, ω₀, ω, γ] using hsol_all 1 0
  have hsol' :
      amplitudeMatrix (stokesD0Stokes T₁) T₁ *ᵥ ![k ^ 2 * 1, k * 0] =
        amplitudeRHS k ω ω₀ u (ω₀ / k) γ g := by
    simpa [k] using hsol
  obtain ⟨hamp1, hamp2⟩ :=
    (amplitude_system_amp_solve_iff hT₁_pos hT₁_le one_ne_zero).mp hsol'
  have hamp1_eq : solvedWaveAmpSq T₁ k ω ω₀ u (ω₀ / k) γ g = 1 := hamp1.symm
  have hamp2_eq : solvedMeanAmp T₁ k ω ω₀ u (ω₀ / k) γ g = 0 := hamp2.symm
  have hT₁_eq : T₁ = Real.tanh (k * h₀) := by simp [T₁, k, h₀]
  have hω₀_eq : ω₀ = Real.sqrt (g * k * Real.tanh (k * h₀)) := by
    simp [ω₀, g, k, h₀, T₁]
  have ha_sq :
      (1 : ℝ) ^ 2 =
        solvedWaveAmpSq (Real.tanh (k * h₀)) k ω
          (Real.sqrt (g * k * Real.tanh (k * h₀))) u
          (Real.sqrt (g * k * Real.tanh (k * h₀)) / k) γ g := by
    rw [← hω₀_eq, ← hT₁_eq, one_pow]
    exact hamp1
  have hb_eq :
      (0 : ℝ) =
        solvedMeanAmp (Real.tanh (k * h₀)) k ω
          (Real.sqrt (g * k * Real.tanh (k * h₀))) u
          (Real.sqrt (g * k * Real.tanh (k * h₀)) / k) γ g := by
    rw [← hω₀_eq, ← hT₁_eq]
    exact hamp2
  have heq :
      eliminatedLagrangian ω k γ u g h₀ = classicalAveragedLagrangian 1 0 ω k γ u g h₀ :=
    eliminatedLagrangian_eq_classicalAveragedLagrangian ha_sq hb_eq
  have hne :
      eliminatedLagrangian ω k γ u g h₀ ≠ averagedLagrangian 1 0 ω k γ u g h₀ := by
    intro hcontra
    have hsub := eliminatedLagrangian_sub_averagedLagrangian ha_sq hb_eq
    rw [hcontra, sub_self, ← hT₁_eq] at hsub
    have hD_ne : stokesD0Stokes T₁ - stokesD0 T₁ ≠ 0 :=
      sub_ne_zero.mpr (stokesD0_ne_stokesD0Stokes hT₁_ne).symm
    have hE_ne : waveEnergyDensity g 1 ≠ 0 := by
      rw [waveEnergyDensity_apply]; norm_num [g]
    have hnum_ne :
        (1 / 2 : ℝ) * waveEnergyDensity g 1 ^ 2 *
          (k ^ 2 * (stokesD0Stokes T₁ - stokesD0 T₁)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hE_ne)) ?_
      exact mul_ne_zero (pow_ne_zero 2 one_ne_zero) hD_ne
    have hden_ne : g * T₁ ≠ 0 := mul_ne_zero one_ne_zero hT₁_ne
    have hfrac_ne :
        (1 / 2 : ℝ) * waveEnergyDensity g 1 ^ 2 *
          (k ^ 2 * (stokesD0Stokes T₁ - stokesD0 T₁) / (g * T₁)) ≠ 0 := by
      rw [← mul_div_assoc]
      exact div_ne_zero hnum_ne hden_ne
    exact hfrac_ne hsub.symm
  have hω₀_sq : ω₀ ^ 2 = g * k * T₁ := by
    simp only [ω₀, g, k, one_mul, Real.sq_sqrt hT₁_pos0.le]
  obtain ⟨hderiv_b, hderiv_a⟩ :=
    classicalAveragedLagrangian_stationary_at_solved
      one_ne_zero one_ne_zero hT₁_eq hT₁_ne hω₀_ne hω₀_sq hsol
  have hderiv_a' :
      deriv (fun a' ↦ classicalAveragedLagrangian a' 0 ω k γ u g h₀) 1 =
        -(1 / 2 : ℝ) * (stokesD0Stokes T₁ / (2 * T₁)) ^ 2 := by
    rw [hderiv_a]
    have hδ : (ω - u * k) / ω₀ - 1 = stokesD0Stokes T₁ / (2 * T₁) := by
      simp only [ω, u, zero_mul, sub_zero]
      field_simp [hω₀_ne]
      ring
    rw [hδ]
    ring
  exact ⟨hamp1_eq, hamp2_eq, heq, hne, hderiv_b, hderiv_a'⟩

end

end Papers.arxiv_2203_04033
