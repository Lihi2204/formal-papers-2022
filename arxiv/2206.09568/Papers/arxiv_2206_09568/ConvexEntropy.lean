module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuan Anh Dao, Murtazo Nazarov, "Monolithic
   parabolic regularization of the MHD equations and entropy principles", arXiv:2206.09568,
   https://arxiv.org/abs/2206.09568, DOI: https://doi.org/10.1016/j.cma.2022.115269. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ThermodynamicEntropy
public import Papers.arxiv_2206_09568.Defs

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Convex Generalized Entropies and Harten–Guermond–Popov Theory (`arXiv:2206.09568`)

Formalization of the thermodynamic convexity equivalence, Harten generalized-entropy convexity
criterion, and Guermond–Popov parabolic error matrix analysis from *Monolithic parabolic
regularization of the MHD equations and entropy principles* by Tuan Anh Dao and Murtazo Nazarov
(`arXiv:2206.09568`, `manuscript.tex`).

## Main declarations

- **Appendix A (Specific-volume Hessian equivalence)**: `convexThermoInequalities_of_hessian_pos`,
  `convexThermoInequalities_iff_hessian_pos`.
- **Appendix B (Harten congruence & MHD Hessian formula)**: `mhdGeneralizedEntropy`,
  `mhdGeneralizedEntropy_def`, `hartenTangentMap`, `hartenTangentMap_def`, `hartenTangentCLE`,
  `hartenTangentCLE_apply`, `hartenTangentCLE_symm_apply`, `mhdGeneralizedEntropy_hessian_eq`,
  `mhdGeneralizedEntropy_hessian_congr`.
- **Theorem 3.4 (Generalized entropy convexity)**: `strictPosDef_hessian_mhdGeneralizedEntropy_iff`,
  `strictPosDef_hessian_mhdGeneralizedEntropy_constPressure_iff`, `mhdHessianMatrix`,
  `mhdHessianMatrix_def`, `mhdHessianMatrix_apply`, `mhdHessianMatrix_posDef_iff`,
  `mhdHessianMatrix_mhdGeneralizedEntropy_posDef_iff`, `strictConvexOn_mhdGeneralizedEntropy`,
  `strictConvexOn_mhdGeneralizedEntropy_admissible`.
- **Ideal-gas instantiations**: `idealGas_strictPosDef_hessian_id`,
  `idealGas_strictConvexOn_id`, `idealGas_strictPosDef_hessian_negExp`,
  `idealGas_strictConvexOn_negExp`, `idealGas_strictPosDef_hessian_via_constPressure`.
- **Lemma 4 (Rank-1 singularity & sharp repair)**: `gpErrorMatrix_paper_eq`,
  `not_posDef_neg_gpErrorMatrix_paper`, `monatomicIdealGas_gpErrorMatrix_counterexample`,
  `posSemidef_neg_gpErrorMatrix_repaired`, `gpErrorMatrix_quad_nonpos_repaired`.

## Source correspondence

- Appendix A (`\label{appendix:convexity_implication}`, `\eqref{eq:convex_entropy_assumption}`):
  `convexThermoInequalities_of_hessian_pos`, `convexThermoInequalities_iff_hessian_pos`.
- Theorem 3.4 (`\label{theorem:convex_entropy}`, `\eqref{eq:convex_entropy_inequalities}`) and
  Appendix B: `mhdGeneralizedEntropy`, `hartenTangentMap`,
  `hartenTangentCLE`, `mhdGeneralizedEntropy_hessian_congr`,
  `strictPosDef_hessian_mhdGeneralizedEntropy_iff`,
  `strictPosDef_hessian_mhdGeneralizedEntropy_constPressure_iff`,
  `mhdHessianMatrix_mhdGeneralizedEntropy_posDef_iff`, `strictConvexOn_mhdGeneralizedEntropy`.
- Lemma 4: `gpErrorMatrix_paper_eq`,
  `not_posDef_neg_gpErrorMatrix_paper`, `monatomicIdealGas_gpErrorMatrix_counterexample`,
  `posSemidef_neg_gpErrorMatrix_repaired`.

## Formalization Notes

- In `manuscript.tex` (Section 3.3), the displayed `2 × 2`
  matrix is stated to be negative definite. However, at every convex thermodynamic state its
  negation `-Thermodynamics.gpErrorMatrix s ρ e` has a nontrivial null vector
  `K_M⁻¹ ![s_ρ, s_e]` (recorded in `not_posDef_neg_gpErrorMatrix_paper` and illustrated for a
  monatomic ideal gas in `monatomicIdealGas_gpErrorMatrix_counterexample`). The sharp property
  needed for the entropy dissipation inequality is positive semidefiniteness of its negation
  (`posSemidef_neg_gpErrorMatrix_repaired`), i.e., negative semidefiniteness of the matrix.
- In `manuscript.tex` (Appendix B, display for `e_{UU}`), the `(1, 1)` entry writes `2 e / ρ³` in
  place of `2 E / ρ³`; the resulting congruence matrix `C` and Hessian `P S_{UU} Pᵀ` are
  unaffected.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_09568

open Filter Set
open scoped Matrix Topology InnerProductSpace

/-! ### Appendix A: Specific-volume Hessian equivalence -/

section AppendixA

/-- Strict convexity of `-s(τ⁻¹, e)` in `(τ, e)` at `(ρ⁻¹, e)` (`0 < ρ`) implies the three
thermodynamic convexity inequalities `A < 0`, `C < 0`, and `A C - B² > 0`. -/
theorem convexThermoInequalities_of_hessian_pos {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (hρ : 0 < ρ)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e))
    (hpos : ∀ v : ℝ × ℝ, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (Thermodynamics.negEntropyInvVol s)) (ρ⁻¹, e) v v) :
    Thermodynamics.entropyConvexA s ρ e < 0 ∧
      Thermodynamics.entropyConvexC s ρ e < 0 ∧
      0 < Thermodynamics.entropyConvexDet s ρ e := by
  have hinv_cd : ContDiffAt ℝ 2 (Function.uncurry s) ((ρ⁻¹)⁻¹, e) := by
    simpa only [inv_inv] using hs
  have h := (Thermodynamics.posDef_hessian_negEntropyInvVol_iff (inv_pos.mpr hρ) hinv_cd).mp hpos
  simpa only [inv_inv] using h

/-- Exact equivalence between strict positive definiteness of the Hessian of `-s(τ⁻¹, e)` at
`(ρ⁻¹, e)` (`0 < ρ`) and the thermodynamic convexity inequalities `A < 0`, `C < 0`,
`A C - B² > 0`. -/
theorem convexThermoInequalities_iff_hessian_pos {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (hρ : 0 < ρ)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    (∀ v : ℝ × ℝ, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (Thermodynamics.negEntropyInvVol s)) (ρ⁻¹, e) v v) ↔
      Thermodynamics.entropyConvexA s ρ e < 0 ∧
        Thermodynamics.entropyConvexC s ρ e < 0 ∧
        0 < Thermodynamics.entropyConvexDet s ρ e := by
  have hinv_cd : ContDiffAt ℝ 2 (Function.uncurry s) ((ρ⁻¹)⁻¹, e) := by
    simpa only [inv_inv] using hs
  simpa only [inv_inv] using
    Thermodynamics.posDef_hessian_negEntropyInvVol_iff (inv_pos.mpr hρ) hinv_cd

end AppendixA

/-! ### Generalized entropy, Harten congruence, and MHD Hessian formula (Appendix B) -/

section GeneralizedEntropyAndHartenCongruence

/-- Generalized MHD entropy `S(U) = -ρ f(s(ρ, e))` associated with specific entropy `s` and
scalar profile `f`. -/
def mhdGeneralizedEntropy {d : ℕ} (s : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (U : MhdState d) : ℝ :=
  -mhdDensity U * f (s (mhdDensity U) (mhdSpecificInternalEnergy U))

/-- Definitional unfolding of `mhdGeneralizedEntropy`. -/
theorem mhdGeneralizedEntropy_def {d : ℕ} (s : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (U : MhdState d) :
    mhdGeneralizedEntropy s f U =
      -mhdDensity U * f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) := rfl

private def mhdDensityCLM (d : ℕ) : MhdState d →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (Vec d × ℝ × Vec d)

private def mhdMomentumCLM (d : ℕ) : MhdState d →L[ℝ] Vec d :=
  (ContinuousLinearMap.fst ℝ (Vec d) (ℝ × Vec d)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Vec d × ℝ × Vec d))

private def mhdTotalEnergyCLM (d : ℕ) : MhdState d →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Vec d)).comp
    ((ContinuousLinearMap.snd ℝ (Vec d) (ℝ × Vec d)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Vec d × ℝ × Vec d)))

private def mhdMagneticCLM (d : ℕ) : MhdState d →L[ℝ] Vec d :=
  (ContinuousLinearMap.snd ℝ ℝ (Vec d)).comp
    ((ContinuousLinearMap.snd ℝ (Vec d) (ℝ × Vec d)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Vec d × ℝ × Vec d)))

private lemma mhdDensityCLM_apply {d : ℕ} (U : MhdState d) :
    mhdDensityCLM d U = mhdDensity U := by
  rw [mhdDensity_def]; rfl

private lemma mhdMomentumCLM_apply {d : ℕ} (U : MhdState d) :
    mhdMomentumCLM d U = mhdMomentum U := by
  rw [mhdMomentum_def]; rfl

private lemma mhdTotalEnergyCLM_apply {d : ℕ} (U : MhdState d) :
    mhdTotalEnergyCLM d U = mhdTotalEnergy U := by
  rw [mhdTotalEnergy_def]; rfl

private lemma mhdMagneticCLM_apply {d : ℕ} (U : MhdState d) :
    mhdMagneticCLM d U = mhdMagnetic U := by
  rw [mhdMagnetic_def]; rfl

/-- Transpose of Harten's change-of-variables matrix `Pᵀ` at `U : MhdState d`, mapping
`(w_ρ, w_m, w_E, w_B)` to
`(w_ρ, w_ρ u + ρ w_m, ((1/2)‖u‖² + e) w_ρ + ρ ⟪u, w_m⟫ + ρ w_E + ⟪B, w_B⟫, w_B)`. -/
def hartenTangentMap {d : ℕ} (U : MhdState d) : MhdState d →L[ℝ] MhdState d where
  toFun W :=
    (mhdDensity W,
      mhdDensity W • mhdVelocity U + mhdDensity U • mhdMomentum W,
      ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 + mhdSpecificInternalEnergy U) * mhdDensity W +
        mhdDensity U * ⟪mhdVelocity U, mhdMomentum W⟫_ℝ +
        mhdDensity U * mhdTotalEnergy W +
        ⟪mhdMagnetic U, mhdMagnetic W⟫_ℝ,
      mhdMagnetic W)
  map_add' W₁ W₂ := by
    apply mhdState_eq_iff.mpr
    simp only [mhdDensity_mk, mhdMomentum_mk, mhdTotalEnergy_mk, mhdMagnetic_mk,
      mhdDensity_add, mhdMomentum_add, mhdTotalEnergy_add, mhdMagnetic_add,
      inner_add_right]
    refine ⟨trivial, ?_, ?_, trivial⟩
    · module
    · ring
  map_smul' c W := by
    apply mhdState_eq_iff.mpr
    simp only [mhdDensity_mk, mhdMomentum_mk, mhdTotalEnergy_mk, mhdMagnetic_mk,
      mhdDensity_smul, mhdMomentum_smul, mhdTotalEnergy_smul, mhdMagnetic_smul,
      inner_smul_right, RingHom.id_apply]
    refine ⟨trivial, ?_, ?_, trivial⟩
    · module
    · ring
  cont := by
    simp only [← mhdDensityCLM_apply, ← mhdMomentumCLM_apply,
      ← mhdTotalEnergyCLM_apply, ← mhdMagneticCLM_apply]
    fun_prop

/-- Definitional evaluation formula for `hartenTangentMap`. -/
theorem hartenTangentMap_def {d : ℕ} (U W : MhdState d) :
    hartenTangentMap U W =
      (mhdDensity W,
        mhdDensity W • mhdVelocity U + mhdDensity U • mhdMomentum W,
        ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 + mhdSpecificInternalEnergy U) * mhdDensity W +
          mhdDensity U * ⟪mhdVelocity U, mhdMomentum W⟫_ℝ +
          mhdDensity U * mhdTotalEnergy W +
          ⟪mhdMagnetic U, mhdMagnetic W⟫_ℝ,
        mhdMagnetic W) := rfl

@[simp]
theorem mhdDensity_hartenTangentMap {d : ℕ} (U W : MhdState d) :
    mhdDensity (hartenTangentMap U W) = mhdDensity W := rfl

@[simp]
theorem mhdMomentum_hartenTangentMap {d : ℕ} (U W : MhdState d) :
    mhdMomentum (hartenTangentMap U W) =
      mhdDensity W • mhdVelocity U + mhdDensity U • mhdMomentum W := rfl

@[simp]
theorem mhdTotalEnergy_hartenTangentMap {d : ℕ} (U W : MhdState d) :
    mhdTotalEnergy (hartenTangentMap U W) =
      ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 + mhdSpecificInternalEnergy U) * mhdDensity W +
        mhdDensity U * ⟪mhdVelocity U, mhdMomentum W⟫_ℝ +
        mhdDensity U * mhdTotalEnergy W +
        ⟪mhdMagnetic U, mhdMagnetic W⟫_ℝ := rfl

@[simp]
theorem mhdMagnetic_hartenTangentMap {d : ℕ} (U W : MhdState d) :
    mhdMagnetic (hartenTangentMap U W) = mhdMagnetic W := rfl

/-- Harten's congruence linear equivalence `Pᵀ : MhdState d ≃L[ℝ] MhdState d` at any state `U`
with `mhdDensity U ≠ 0`. -/
def hartenTangentCLE {d : ℕ} (U : MhdState d) (hρ : mhdDensity U ≠ 0) :
    MhdState d ≃L[ℝ] MhdState d where
  toFun := hartenTangentMap U
  map_add' := (hartenTangentMap U).map_add'
  map_smul' := (hartenTangentMap U).map_smul'
  invFun V :=
    (mhdDensity V,
      (mhdDensity U)⁻¹ • (mhdMomentum V - mhdDensity V • mhdVelocity U),
      (mhdDensity U)⁻¹ *
        (mhdTotalEnergy V +
          ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 - mhdSpecificInternalEnergy U) * mhdDensity V -
          ⟪mhdVelocity U, mhdMomentum V⟫_ℝ - ⟪mhdMagnetic U, mhdMagnetic V⟫_ℝ),
      mhdMagnetic V)
  left_inv W := by
    apply mhdState_eq_iff.mpr
    dsimp only
    simp only [mhdDensity_hartenTangentMap, mhdMomentum_hartenTangentMap,
      mhdTotalEnergy_hartenTangentMap, mhdMagnetic_hartenTangentMap,
      mhdDensity_mk, mhdMomentum_mk, mhdTotalEnergy_mk, mhdMagnetic_mk]
    refine ⟨trivial, ?_, ?_, trivial⟩
    · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ, one_smul]
    · rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hnum :
          ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 + mhdSpecificInternalEnergy U) * mhdDensity W +
            mhdDensity U * ⟪mhdVelocity U, mhdMomentum W⟫_ℝ +
            mhdDensity U * mhdTotalEnergy W + ⟪mhdMagnetic U, mhdMagnetic W⟫_ℝ +
            ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 - mhdSpecificInternalEnergy U) * mhdDensity W -
            (mhdDensity W * ‖mhdVelocity U‖ ^ 2 + mhdDensity U * ⟪mhdVelocity U, mhdMomentum W⟫_ℝ) -
            ⟪mhdMagnetic U, mhdMagnetic W⟫_ℝ = mhdDensity U * mhdTotalEnergy W := by ring
      rw [hnum, inv_mul_cancel_left₀ hρ]
  right_inv V := by
    apply mhdState_eq_iff.mpr
    dsimp only
    simp only [mhdDensity_hartenTangentMap, mhdMomentum_hartenTangentMap,
      mhdTotalEnergy_hartenTangentMap, mhdMagnetic_hartenTangentMap,
      mhdDensity_mk, mhdMomentum_mk, mhdTotalEnergy_mk, mhdMagnetic_mk]
    refine ⟨trivial, ?_, ?_, trivial⟩
    · rw [smul_smul, mul_inv_cancel₀ hρ, one_smul, add_sub_cancel]
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        ← mul_assoc, mul_inv_cancel₀ hρ, one_mul, mul_inv_cancel_left₀ hρ]
      ring
  continuous_toFun := (hartenTangentMap U).continuous
  continuous_invFun := by
    simp only [← mhdDensityCLM_apply, ← mhdMomentumCLM_apply,
      ← mhdTotalEnergyCLM_apply, ← mhdMagneticCLM_apply]
    fun_prop

@[simp]
theorem hartenTangentCLE_apply {d : ℕ} (U : MhdState d) (hρ : mhdDensity U ≠ 0)
    (W : MhdState d) :
    hartenTangentCLE U hρ W = hartenTangentMap U W := rfl

@[simp]
theorem hartenTangentCLE_symm_apply {d : ℕ} (U : MhdState d) (hρ : mhdDensity U ≠ 0)
    (V : MhdState d) :
    (hartenTangentCLE U hρ).symm V =
      (mhdDensity V,
        (mhdDensity U)⁻¹ • (mhdMomentum V - mhdDensity V • mhdVelocity U),
        (mhdDensity U)⁻¹ *
          (mhdTotalEnergy V +
            ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 - mhdSpecificInternalEnergy U) * mhdDensity V -
            ⟪mhdVelocity U, mhdMomentum V⟫_ℝ - ⟪mhdMagnetic U, mhdMagnetic V⟫_ℝ),
        mhdMagnetic V) := rfl

private lemma mhdSpecificInternalEnergy_eq_inner {d : ℕ} (U : MhdState d) :
    mhdSpecificInternalEnergy U =
      mhdTotalEnergy U * (mhdDensity U)⁻¹ -
        (1 / 2 : ℝ) * ⟪(mhdDensity U)⁻¹ • mhdMomentum U, (mhdDensity U)⁻¹ • mhdMomentum U⟫_ℝ -
        (1 / 2 : ℝ) * ⟪mhdMagnetic U, mhdMagnetic U⟫_ℝ * (mhdDensity U)⁻¹ := by
  simp only [mhdSpecificInternalEnergy_def, mhdSpecificTotalEnergy_def,
    mhdSpecificKineticEnergy_def, mhdSpecificMagneticEnergy_def, mhdVelocity_def,
    real_inner_self_eq_norm_sq, div_eq_mul_inv]

private lemma contDiffAt_mhdSpecificInternalEnergy {d : ℕ} {U : MhdState d}
    (hρ : mhdDensity U ≠ 0) :
    ContDiffAt ℝ 2 (mhdSpecificInternalEnergy (d := d)) U := by
  have hEq : (mhdSpecificInternalEnergy (d := d)) = fun X : MhdState d ↦
      mhdTotalEnergyCLM d X * (mhdDensityCLM d X)⁻¹ -
        (1 / 2 : ℝ) * ⟪(mhdDensityCLM d X)⁻¹ • mhdMomentumCLM d X,
          (mhdDensityCLM d X)⁻¹ • mhdMomentumCLM d X⟫_ℝ -
        (1 / 2 : ℝ) * ⟪mhdMagneticCLM d X, mhdMagneticCLM d X⟫_ℝ * (mhdDensityCLM d X)⁻¹ := by
    ext X
    rw [mhdSpecificInternalEnergy_eq_inner, mhdDensityCLM_apply, mhdMomentumCLM_apply,
      mhdTotalEnergyCLM_apply, mhdMagneticCLM_apply]
  rw [hEq]
  have hρ_cd : ContDiffAt ℝ 2 (mhdDensityCLM d) U := (mhdDensityCLM d).contDiff.contDiffAt
  have hm_cd : ContDiffAt ℝ 2 (mhdMomentumCLM d) U := (mhdMomentumCLM d).contDiff.contDiffAt
  have hE_cd : ContDiffAt ℝ 2 (mhdTotalEnergyCLM d) U := (mhdTotalEnergyCLM d).contDiff.contDiffAt
  have hB_cd : ContDiffAt ℝ 2 (mhdMagneticCLM d) U := (mhdMagneticCLM d).contDiff.contDiffAt
  have hinv_cd : ContDiffAt ℝ 2 (fun X : MhdState d ↦ (mhdDensityCLM d X)⁻¹) U :=
    hρ_cd.inv (by rwa [mhdDensityCLM_apply])
  have hu_cd : ContDiffAt ℝ 2 (fun X : MhdState d ↦ (mhdDensityCLM d X)⁻¹ • mhdMomentumCLM d X) U :=
    hinv_cd.smul hm_cd
  exact ((hE_cd.mul hinv_cd).sub (contDiffAt_const.mul (hu_cd.inner ℝ hu_cd))).sub
    ((contDiffAt_const.mul (hB_cd.inner ℝ hB_cd)).mul hinv_cd)

private lemma contDiffAt_mhdGeneralizedEntropy {d : ℕ} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {U : MhdState d} (hρ : mhdDensity U ≠ 0)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (mhdDensity U, mhdSpecificInternalEnergy U))
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity U) (mhdSpecificInternalEnergy U))) :
    ContDiffAt ℝ 2 (mhdGeneralizedEntropy s f) U := by
  have hEq : mhdGeneralizedEntropy (d := d) s f = fun X : MhdState d ↦
      -mhdDensityCLM d X *
        f (Function.uncurry s (mhdDensityCLM d X, mhdSpecificInternalEnergy X)) := by
    ext X; rw [mhdGeneralizedEntropy_def, mhdDensityCLM_apply]; rfl
  rw [hEq]
  have hρ_cd : ContDiffAt ℝ 2 (mhdDensityCLM d) U := (mhdDensityCLM d).contDiff.contDiffAt
  have he_cd : ContDiffAt ℝ 2 (mhdSpecificInternalEnergy (d := d)) U :=
    contDiffAt_mhdSpecificInternalEnergy hρ
  have hs' : ContDiffAt ℝ 2 (Function.uncurry s)
      (mhdDensityCLM d U, mhdSpecificInternalEnergy U) := by
    simpa only [mhdDensityCLM_apply] using hs
  have hs_cd := hs'.comp U (hρ_cd.prodMk he_cd)
  have hf' : ContDiffAt ℝ 2 f
      (Function.uncurry s (mhdDensityCLM d U, mhdSpecificInternalEnergy U)) := by
    simpa only [Function.uncurry_apply_pair, mhdDensityCLM_apply] using hf
  have hf_cd := hf'.comp U hs_cd
  exact hρ_cd.neg.mul hf_cd

private lemma fderiv_fderiv_line_eq_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {U V : E} (hF : ContDiffAt ℝ 2 F U) :
    fderiv ℝ (fderiv ℝ F) U V V = deriv (deriv (fun t : ℝ ↦ F (U + t • V))) 0 := by
  let γ : ℝ → E := fun t ↦ U + t • V
  have hγ : ∀ t : ℝ, HasDerivAt γ V t := fun t ↦ by
    have h := ((hasDerivAt_id t).smul_const V).const_add U
    refine h.congr_deriv ?_
    simp
  have h0 : γ 0 = U := by simp [γ]
  have hev_F : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 F (γ t) :=
    (hγ 0).continuousAt.eventually (h0 ▸ hF.eventually (by simp))
  have h1 : deriv (fun t : ℝ ↦ F (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ F (γ t) V :=
    hev_F.mono fun t ht ↦ ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t (hγ t)).deriv
  have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (γ t) V) (fderiv ℝ (fderiv ℝ F) U V V) 0 := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ F) (γ 0) := by
      rw [h0]; exact (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ V).hasFDerivAt.comp_hasDerivAt 0
      (hfd.hasFDerivAt.comp_hasDerivAt 0 (hγ 0))
    simpa [Function.comp_def, h0] using hcomp
  rw [h1.deriv_eq, h2.deriv]

private def lineEnergySlope {d : ℕ} (U V : MhdState d) (t : ℝ) : ℝ :=
  let γ : ℝ → MhdState d := fun τ ↦ U + τ • V
  let ρt := mhdDensity (γ t)
  let mt := mhdMomentum (γ t)
  let Bt := mhdMagnetic (γ t)
  let et := mhdSpecificInternalEnergy (γ t)
  let Q' := mhdTotalEnergy V - ⟪mt, mhdMomentum V⟫_ℝ * ρt⁻¹ +
    (1 / 2 : ℝ) * ⟪mt, mt⟫_ℝ * (mhdDensity V / ρt ^ 2) - ⟪Bt, mhdMagnetic V⟫_ℝ
  (Q' - et * mhdDensity V) * ρt⁻¹

private lemma lineEnergySlope_derivs {d : ℕ} {U V : MhdState d} (hρ : mhdDensity U ≠ 0) :
    let γ : ℝ → MhdState d := fun t ↦ U + t • V
    let ρt : ℝ → ℝ := fun t ↦ mhdDensity (γ t)
    let et : ℝ → ℝ := fun t ↦ mhdSpecificInternalEnergy (γ t)
    let ρ := mhdDensity U
    let e := mhdSpecificInternalEnergy U
    let u := mhdVelocity U
    let vρ := mhdDensity V
    let ve := ρ⁻¹ * (mhdTotalEnergy V + ((1 / 2 : ℝ) * ‖u‖ ^ 2 - e) * vρ -
      ⟪u, mhdMomentum V⟫_ℝ - ⟪mhdMagnetic U, mhdMagnetic V⟫_ℝ)
    (∀ t : ℝ, ρt t ≠ 0 → HasDerivAt et (lineEnergySlope U V t) t) ∧
      lineEnergySlope U V 0 = ve ∧
      HasDerivAt (lineEnergySlope U V)
        ((-(ρ⁻¹ * ‖mhdMomentum V - vρ • u‖ ^ 2 + ‖mhdMagnetic V‖ ^ 2) - 2 * vρ * ve) * ρ⁻¹)
        0 := by
  intro γ ρt et ρ e u vρ ve
  let mt : ℝ → Vec d := fun t ↦ mhdMomentum (γ t)
  let Et : ℝ → ℝ := fun t ↦ mhdTotalEnergy (γ t)
  let Bt : ℝ → Vec d := fun t ↦ mhdMagnetic (γ t)
  let Qt : ℝ → ℝ := fun t ↦
    Et t - (1 / 2 : ℝ) * ⟪mt t, mt t⟫_ℝ * (ρt t)⁻¹ - (1 / 2 : ℝ) * ⟪Bt t, Bt t⟫_ℝ
  let Q' : ℝ → ℝ := fun t ↦
    mhdTotalEnergy V - ⟪mt t, mhdMomentum V⟫_ℝ * (ρt t)⁻¹ +
      (1 / 2 : ℝ) * ⟪mt t, mt t⟫_ℝ * (vρ / ρt t ^ 2) - ⟪Bt t, mhdMagnetic V⟫_ℝ
  have hρt_eq : ∀ t : ℝ, ρt t = ρ + t * vρ := fun t ↦ by simp [ρt, γ, ρ, vρ]
  have hmt_eq : ∀ t : ℝ, mt t = mhdMomentum U + t • mhdMomentum V := fun t ↦ by simp [mt, γ]
  have hEt_eq : ∀ t : ℝ, Et t = mhdTotalEnergy U + t * mhdTotalEnergy V := fun t ↦ by
    simp [Et, γ]
  have hBt_eq : ∀ t : ℝ, Bt t = mhdMagnetic U + t • mhdMagnetic V := fun t ↦ by simp [Bt, γ]
  have hρ_der : ∀ t : ℝ, HasDerivAt ρt vρ t := fun t ↦ by
    rw [show ρt = fun τ ↦ ρ + τ * vρ from funext hρt_eq]
    simpa using ((hasDerivAt_id t).mul_const vρ).const_add ρ
  have hm_der : ∀ t : ℝ, HasDerivAt mt (mhdMomentum V) t := fun t ↦ by
    rw [show mt = fun τ ↦ mhdMomentum U + τ • mhdMomentum V from funext hmt_eq]
    simpa using ((hasDerivAt_id t).smul_const (mhdMomentum V)).const_add (mhdMomentum U)
  have hE_der : ∀ t : ℝ, HasDerivAt Et (mhdTotalEnergy V) t := fun t ↦ by
    rw [show Et = fun τ ↦ mhdTotalEnergy U + τ * mhdTotalEnergy V from funext hEt_eq]
    simpa using ((hasDerivAt_id t).mul_const (mhdTotalEnergy V)).const_add (mhdTotalEnergy U)
  have hB_der : ∀ t : ℝ, HasDerivAt Bt (mhdMagnetic V) t := fun t ↦ by
    rw [show Bt = fun τ ↦ mhdMagnetic U + τ • mhdMagnetic V from funext hBt_eq]
    simpa using ((hasDerivAt_id t).smul_const (mhdMagnetic V)).const_add (mhdMagnetic U)
  have hQ_der : ∀ t : ℝ, ρt t ≠ 0 → HasDerivAt Qt (Q' t) t := fun t ht ↦ by
    have hmm : HasDerivAt (fun τ ↦ ⟪mt τ, mt τ⟫_ℝ) (2 * ⟪mt t, mhdMomentum V⟫_ℝ) t :=
      ((hm_der t).inner ℝ (hm_der t)).congr_deriv
        (by rw [real_inner_comm (mhdMomentum V) (mt t), two_mul])
    have hBB : HasDerivAt (fun τ ↦ ⟪Bt τ, Bt τ⟫_ℝ) (2 * ⟪Bt t, mhdMagnetic V⟫_ℝ) t :=
      ((hB_der t).inner ℝ (hB_der t)).congr_deriv
        (by rw [real_inner_comm (mhdMagnetic V) (Bt t), two_mul])
    have hinv := (hasDerivAt_inv ht).comp t (hρ_der t)
    have hraw := ((hE_der t).sub ((hmm.const_mul (1 / 2 : ℝ)).mul hinv)).sub
      (hBB.const_mul (1 / 2 : ℝ))
    refine hraw.congr_deriv ?_
    dsimp only [Q']; simp only [Function.comp_apply]; ring
  have het_eq_Q : ∀ t : ℝ, ρt t ≠ 0 → et t = Qt t * (ρt t)⁻¹ := fun t ht ↦ by
    have hmul := mhdDensity_mul_specificInternalEnergy_eq (U := γ t) ht
    change ρt t * et t = Et t - (1 / 2 : ℝ) * ‖mt t‖ ^ 2 / ρt t - (1 / 2 : ℝ) * ‖Bt t‖ ^ 2 at hmul
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, div_eq_mul_inv] at hmul
    change ρt t * et t = Qt t at hmul
    rw [← hmul, mul_comm, inv_mul_cancel_left₀ ht]
  have he_der : ∀ t : ℝ, ρt t ≠ 0 → HasDerivAt et (lineEnergySlope U V t) t := fun t ht ↦ by
    have hev : et =ᶠ[𝓝 t] fun τ ↦ Qt τ * (ρt τ)⁻¹ := by
      filter_upwards [(hρ_der t).continuousAt.eventually_ne ht] with τ hτ
      exact het_eq_Q τ hτ
    have hinv := (hasDerivAt_inv ht).comp t (hρ_der t)
    have hprod := ((hQ_der t ht).mul hinv).congr_of_eventuallyEq hev
    refine hprod.congr_deriv ?_
    dsimp only [lineEnergySlope]; simp only [Function.comp_apply]
    change _ = (Q' t - et t * vρ) * (ρt t)⁻¹
    rw [het_eq_Q t ht]; ring
  have hρ' : ρ ≠ 0 := hρ
  have hρ0 : ρt 0 = ρ := by simp [ρt, γ, ρ]
  have he0 : et 0 = e := by simp [et, γ, e]
  have hρ0_ne : ρt 0 ≠ 0 := hρ0 ▸ hρ'
  have hm0 : mt 0 = ρ • u := by
    simp [mt, γ, u, mhdVelocity_def, ρ, smul_smul, mul_inv_cancel₀ hρ']
  have hQ'_der : HasDerivAt Q'
      (-(ρ⁻¹ * ‖mhdMomentum V - vρ • u‖ ^ 2 + ‖mhdMagnetic V‖ ^ 2)) 0 := by
    have h1 := ((hm_der 0).inner ℝ (hasDerivAt_const 0 (mhdMomentum V))).mul
      ((hasDerivAt_inv hρ0_ne).comp 0 (hρ_der 0))
    have h2_sq : HasDerivAt (fun τ : ℝ ↦ (ρt τ) ^ 2) (2 * ρ * vρ) 0 := by
      have h := (hasDerivAt_pow 2 (ρt 0)).comp 0 (hρ_der 0)
      exact h.congr_deriv (by simp [hρ0])
    have h2_inv : HasDerivAt (fun τ : ℝ ↦ (ρt τ ^ 2)⁻¹)
        (-(2 * ρ * vρ) / (ρ ^ 2) ^ 2) 0 := by
      have h := (hasDerivAt_inv (pow_ne_zero 2 hρ0_ne)).comp 0 h2_sq
      exact h.congr_deriv (by rw [hρ0]; ring)
    have h2 := (((hm_der 0).inner ℝ (hm_der 0)).const_mul (1 / 2 : ℝ)).mul
      (h2_inv.const_mul vρ)
    have h3 := (hB_der 0).inner ℝ (hasDerivAt_const 0 (mhdMagnetic V))
    have hraw := (((hasDerivAt_const 0 (mhdTotalEnergy V)).sub h1).add h2).sub h3
    have hQ'eq : Q' = fun τ ↦
        mhdTotalEnergy V - ⟪mt τ, mhdMomentum V⟫_ℝ * (ρt τ)⁻¹ +
          (1 / 2 : ℝ) * ⟪mt τ, mt τ⟫_ℝ * (vρ * (ρt τ ^ 2)⁻¹) - ⟪Bt τ, mhdMagnetic V⟫_ℝ := by
      ext τ; dsimp only [Q']; ring
    rw [hQ'eq]
    refine hraw.congr_deriv ?_
    have hnorm_sub : ‖mhdMomentum V - vρ • u‖ ^ 2 =
        ‖mhdMomentum V‖ ^ 2 - 2 * vρ * ⟪u, mhdMomentum V⟫_ℝ + vρ ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm (mhdMomentum V) u]; ring
    rw [show mt 0 = ρ • u from hm0,
      real_inner_self_eq_norm_sq (mhdMomentum V), real_inner_self_eq_norm_sq (mhdMagnetic V),
      real_inner_self_eq_norm_sq (ρ • u), norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hnorm_sub]
    simp only [Function.comp_apply, hρ0, inner_zero_right, inner_smul_left, inner_smul_right,
      real_inner_comm (mhdMomentum V) u, conj_trivial]
    field_simp [hρ']; ring
  have he'0 : lineEnergySlope U V 0 = ve := by
    dsimp only [lineEnergySlope, ve]
    change (Q' 0 - et 0 * vρ) * (ρt 0)⁻¹ = _
    have hB0 : Bt 0 = mhdMagnetic U := by simp [Bt, γ]
    dsimp only [Q']
    rw [hρ0, hm0, hB0, he0, inner_smul_left, real_inner_self_eq_norm_sq (ρ • u), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [conj_trivial]
    field_simp [hρ']; ring
  have he_der0 : HasDerivAt et ve 0 := he'0 ▸ he_der 0 hρ0_ne
  have he'_der : HasDerivAt (lineEnergySlope U V)
      ((-(ρ⁻¹ * ‖mhdMomentum V - vρ • u‖ ^ 2 + ‖mhdMagnetic V‖ ^ 2) - 2 * vρ * ve) * ρ⁻¹) 0 := by
    have hslope_eq : lineEnergySlope U V = fun t ↦ (Q' t - et t * vρ) * (ρt t)⁻¹ := rfl
    rw [hslope_eq]
    have hraw := (hQ'_der.sub (he_der0.mul_const vρ)).mul
      ((hasDerivAt_inv hρ0_ne).comp 0 (hρ_der 0))
    refine hraw.congr_deriv ?_
    have hQ0 : Q' 0 - et 0 * vρ = ρ * ve := by
      have h : (Q' 0 - et 0 * vρ) * ρ⁻¹ = ve := by
        change (Q' 0 - et 0 * vρ) * (ρt 0)⁻¹ = ve at he'0
        rwa [hρ0] at he'0
      calc Q' 0 - et 0 * vρ = ρ * ((Q' 0 - et 0 * vρ) * ρ⁻¹) := by field_simp [hρ']
        _ = ρ * ve := by rw [h]
    simp only [Function.comp_apply, Pi.sub_apply, hρ0]
    change (-(ρ⁻¹ * ‖mhdMomentum V - vρ • u‖ ^ 2 + ‖mhdMagnetic V‖ ^ 2) - ve * vρ) * ρ⁻¹ +
      (Q' 0 - et 0 * vρ) * (-(ρ ^ 2)⁻¹ * vρ) = _
    rw [hQ0]
    field_simp [hρ']; ring
  exact ⟨he_der, he'0, he'_der⟩

/-- Exact second Fréchet derivative of `mhdGeneralizedEntropy s f` at any state `U` with
`mhdDensity U ≠ 0` along any tangent direction `V : MhdState d`. -/
theorem mhdGeneralizedEntropy_hessian_eq {d : ℕ} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {U : MhdState d} (hρ : mhdDensity U ≠ 0)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (mhdDensity U, mhdSpecificInternalEnergy U))
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity U) (mhdSpecificInternalEnergy U)))
    (V : MhdState d) :
    let ρ := mhdDensity U
    let e := mhdSpecificInternalEnergy U
    let u := mhdVelocity U
    let vρ := mhdDensity V
    let ve := ρ⁻¹ * (mhdTotalEnergy V + ((1 / 2 : ℝ) * ‖u‖ ^ 2 - e) * vρ -
      ⟪u, mhdMomentum V⟫_ℝ - ⟪mhdMagnetic U, mhdMagnetic V⟫_ℝ)
    fderiv ℝ (fderiv ℝ (mhdGeneralizedEntropy s f)) U V V =
      star ![vρ, ve] ⬝ᵥ
          (Thermodynamics.hartenBlockMat s ρ e (deriv f (s ρ e)) (deriv (deriv f) (s ρ e)) *ᵥ
            ![vρ, ve]) +
        deriv f (s ρ e) * Thermodynamics.sE s ρ e *
          (ρ⁻¹ * ‖mhdMomentum V - vρ • u‖ ^ 2 + ‖mhdMagnetic V‖ ^ 2) := by
  intro ρ e u vρ ve
  have hS_cd : ContDiffAt ℝ 2 (mhdGeneralizedEntropy s f) U :=
    contDiffAt_mhdGeneralizedEntropy hρ hs hf
  rw [fderiv_fderiv_line_eq_deriv2 hS_cd]
  let γ : ℝ → MhdState d := fun t ↦ U + t • V
  let ρt : ℝ → ℝ := fun t ↦ mhdDensity (γ t)
  let et : ℝ → ℝ := fun t ↦ mhdSpecificInternalEnergy (γ t)
  have hρ' : ρ ≠ 0 := hρ
  have hρ0 : ρt 0 = ρ := by simp [ρt, γ, ρ]
  have he0 : et 0 = e := by simp [et, γ, e]
  have hρ0_ne : ρt 0 ≠ 0 := hρ0 ▸ hρ'
  have hρt_eq : ∀ t : ℝ, ρt t = ρ + t * vρ := fun t ↦ by simp [ρt, γ, ρ, vρ]
  have hρ_der : ∀ t : ℝ, HasDerivAt ρt vρ t := fun t ↦ by
    rw [show ρt = fun τ ↦ ρ + τ * vρ from funext hρt_eq]
    simpa using ((hasDerivAt_id t).mul_const vρ).const_add ρ
  obtain ⟨he_der, he'0, he'_der⟩ := lineEnergySlope_derivs (U := U) (V := V) hρ
  have he_der0 : HasDerivAt et ve 0 := by
    convert he_der 0 hρ0_ne using 1
    exact he'0.symm
  have hev_nhds : ∀ᶠ t in 𝓝 (0 : ℝ),
      ρt t ≠ 0 ∧ ContDiffAt ℝ 2 (Function.uncurry s) (ρt t, et t) ∧
        ContDiffAt ℝ 2 f (s (ρt t) (et t)) := by
    have hpair_cont : ContinuousAt (fun t : ℝ ↦ (ρt t, et t)) 0 :=
      (hρ_der 0).continuousAt.prodMk he_der0.continuousAt
    have hs_at0 : ContDiffAt ℝ 2 (Function.uncurry s) (ρt 0, et 0) := by
      simpa [hρ0, he0] using hs
    have hs_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (Function.uncurry s) (ρt t, et t) :=
      hpair_cont.eventually (hs_at0.eventually (by simp))
    have hs_cont : ContinuousAt (fun t : ℝ ↦ Function.uncurry s (ρt t, et t)) 0 :=
      hs_at0.continuousAt.comp (f := fun t : ℝ ↦ (ρt t, et t)) hpair_cont
    have hf_at0 : ContDiffAt ℝ 2 f (Function.uncurry s (ρt 0, et 0)) := by
      simpa [hρ0, he0] using hf
    have hf_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (s (ρt t) (et t)) :=
      hs_cont.eventually (hf_at0.eventually (by simp))
    exact ((hρ_der 0).continuousAt.eventually_ne hρ0_ne).and (hs_ev.and hf_ev)
  let S' : ℝ → ℝ := fun t ↦
    -(vρ * f (s (ρt t) (et t)) +
      ρt t * deriv f (s (ρt t) (et t)) *
        (Thermodynamics.sRho s (ρt t) (et t) * vρ +
          Thermodynamics.sE s (ρt t) (et t) * lineEnergySlope U V t))
  have hS'_eq : deriv (fun t : ℝ ↦ mhdGeneralizedEntropy s f (γ t)) =ᶠ[𝓝 (0 : ℝ)] S' := by
    refine hev_nhds.mono fun t ht ↦ ?_
    rcases ht with ⟨htρ, hts, htf⟩
    have hs_t := Thermodynamics.hasDerivAt_comp_time (hts.differentiableAt (by norm_num))
      (hρ_der t) (he_der t htρ)
    have hf_t := (htf.differentiableAt (by norm_num)).hasDerivAt.comp t hs_t
    have hprod : deriv (fun τ ↦ -ρt τ * f (s (ρt τ) (et τ))) t =
        -vρ * f (s (ρt t) (et t)) +
          -ρt t * (deriv f (s (ρt t) (et t)) *
            (Thermodynamics.sRho s (ρt t) (et t) * vρ +
              Thermodynamics.sE s (ρt t) (et t) * lineEnergySlope U V t)) :=
      ((hρ_der t).neg.mul hf_t).deriv
    have heq : (fun τ ↦ mhdGeneralizedEntropy s f (γ τ)) =
        fun τ ↦ -ρt τ * f (s (ρt τ) (et τ)) := by
      ext τ; rw [mhdGeneralizedEntropy_def]
    rw [heq, hprod]
    dsimp only [S']; ring
  have hs_diff0 : DifferentiableAt ℝ (Function.uncurry s) (ρt 0, et 0) := by
    simpa [hρ0, he0] using hs.differentiableAt (by norm_num)
  have hs_der0 : HasDerivAt (fun t : ℝ ↦ s (ρt t) (et t))
      (Thermodynamics.sRho s ρ e * vρ + Thermodynamics.sE s ρ e * ve) 0 := by
    have hraw := Thermodynamics.hasDerivAt_comp_time hs_diff0 (hρ_der 0) he_der0
    simpa only [hρ0, he0] using hraw
  have hf_at0' : DifferentiableAt ℝ f (s (ρt 0) (et 0)) := by
    simpa [hρ0, he0] using hf.differentiableAt (by norm_num)
  have hf_der0 : HasDerivAt (fun t : ℝ ↦ f (s (ρt t) (et t)))
      (deriv f (s ρ e) * (Thermodynamics.sRho s ρ e * vρ + Thermodynamics.sE s ρ e * ve)) 0 :=
    (hf_at0'.hasDerivAt.comp 0 hs_der0).congr_deriv (by rw [hρ0, he0])
  have hdf_der0 : HasDerivAt (fun t : ℝ ↦ deriv f (s (ρt t) (et t)))
      (deriv (deriv f) (s ρ e) *
        (Thermodynamics.sRho s ρ e * vρ + Thermodynamics.sE s ρ e * ve)) 0 := by
    have hdf_eq : deriv f = fun y : ℝ ↦ fderiv ℝ f y 1 := rfl
    have hdf_diff : DifferentiableAt ℝ (deriv f) (s (ρt 0) (et 0)) := by
      rw [hdf_eq]
      have hfd : DifferentiableAt ℝ (fderiv ℝ f) (s ρ e) :=
        (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp _
        (by simpa [hρ0, he0] using hfd)
    exact (hdf_diff.hasDerivAt.comp 0 hs_der0).congr_deriv (by rw [hρ0, he0])
  have hpair_der0 : HasDerivAt (fun t : ℝ ↦ (ρt t, et t)) (vρ, ve) 0 :=
    HasDerivAt.prodMk (hρ_der 0) he_der0
  have hsRho_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Thermodynamics.sRho s q.1 q.2)
      (Thermodynamics.sRhoRho s ρ e • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Thermodynamics.sRhoE s ρ e • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρt 0, et 0) := by
    simpa [hρ0, he0] using Thermodynamics.hasFDerivAt_sRho hs
  have hsRho_der0 : HasDerivAt (fun t : ℝ ↦ Thermodynamics.sRho s (ρt t) (et t))
      (Thermodynamics.sRhoRho s ρ e * vρ + Thermodynamics.sRhoE s ρ e * ve) 0 := by
    have h := hsRho_fd.comp_hasDerivAt 0 hpair_der0
    exact h.congr_deriv (by simp [smul_eq_mul])
  have hsE_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ Thermodynamics.sE s q.1 q.2)
      (Thermodynamics.sRhoE s ρ e • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Thermodynamics.sEE s ρ e • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρt 0, et 0) := by
    simpa [hρ0, he0] using Thermodynamics.hasFDerivAt_sE hs
  have hsE_der0 : HasDerivAt (fun t : ℝ ↦ Thermodynamics.sE s (ρt t) (et t))
      (Thermodynamics.sRhoE s ρ e * vρ + Thermodynamics.sEE s ρ e * ve) 0 := by
    have h := hsE_fd.comp_hasDerivAt 0 hpair_der0
    exact h.congr_deriv (by simp [smul_eq_mul])
  have hS'_der0 : HasDerivAt S' _ 0 :=
    ((hf_der0.const_mul vρ).add
      (((hρ_der 0).mul hdf_der0).mul
        ((hsRho_der0.mul_const vρ).add (hsE_der0.mul he'_der)))).neg
  rw [hS'_eq.deriv_eq, hS'_der0.deriv]
  simp only [Pi.add_apply, Pi.mul_apply, hρ0, he0]
  rw [he'0]
  simp only [Thermodynamics.hartenBlockMat_def, Thermodynamics.thermoMetricMat_def,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.star_apply, star_trivial, smul_eq_mul,
    Thermodynamics.entropyConvexA_def, Thermodynamics.entropyConvexB_def,
    Thermodynamics.entropyConvexC_def]
  dsimp only [ρ, e, u, vρ, ve]
  field_simp [hρ']; ring

/-- Harten congruence identity for the second Fréchet derivative of `mhdGeneralizedEntropy s f` at
`U` (`mhdDensity U ≠ 0`) evaluated on `hartenTangentCLE U hρ W`. -/
theorem mhdGeneralizedEntropy_hessian_congr {d : ℕ} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {U : MhdState d} (hρ : mhdDensity U ≠ 0)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (mhdDensity U, mhdSpecificInternalEnergy U))
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity U) (mhdSpecificInternalEnergy U)))
    (W : MhdState d) :
    let ρ := mhdDensity U
    let e := mhdSpecificInternalEnergy U
    let wρ := mhdDensity W
    let wm := mhdMomentum W
    let wE := mhdTotalEnergy W
    let wB := mhdMagnetic W
    fderiv ℝ (fderiv ℝ (mhdGeneralizedEntropy s f)) U
        (hartenTangentCLE U hρ W) (hartenTangentCLE U hρ W) =
      star ![wρ, wE] ⬝ᵥ
          (Thermodynamics.hartenBlockMat s ρ e (deriv f (s ρ e)) (deriv (deriv f) (s ρ e)) *ᵥ
            ![wρ, wE]) +
        deriv f (s ρ e) * Thermodynamics.sE s ρ e * (ρ * ‖wm‖ ^ 2 + ‖wB‖ ^ 2) := by
  intro ρ e wρ wm wE wB
  have heq := mhdGeneralizedEntropy_hessian_eq hρ hs hf (hartenTangentCLE U hρ W)
  dsimp only [ρ, e] at heq
  have hve :
      (mhdDensity U)⁻¹ * (mhdTotalEnergy (hartenTangentCLE U hρ W) +
          ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 - mhdSpecificInternalEnergy U) *
            mhdDensity (hartenTangentCLE U hρ W) -
          ⟪mhdVelocity U, mhdMomentum (hartenTangentCLE U hρ W)⟫_ℝ -
          ⟪mhdMagnetic U, mhdMagnetic (hartenTangentCLE U hρ W)⟫_ℝ) = wE := by
    rw [hartenTangentCLE_apply, mhdDensity_hartenTangentMap, mhdMomentum_hartenTangentMap,
      mhdTotalEnergy_hartenTangentMap, mhdMagnetic_hartenTangentMap,
      inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnum :
        ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 + mhdSpecificInternalEnergy U) * mhdDensity W +
          mhdDensity U * ⟪mhdVelocity U, mhdMomentum W⟫_ℝ +
          mhdDensity U * mhdTotalEnergy W + ⟪mhdMagnetic U, mhdMagnetic W⟫_ℝ +
          ((1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 - mhdSpecificInternalEnergy U) * mhdDensity W -
          (mhdDensity W * ‖mhdVelocity U‖ ^ 2 + mhdDensity U * ⟪mhdVelocity U, mhdMomentum W⟫_ℝ) -
          ⟪mhdMagnetic U, mhdMagnetic W⟫_ℝ = mhdDensity U * mhdTotalEnergy W := by ring
    rw [hnum, inv_mul_cancel_left₀ hρ]
  have hm_sub :
      (mhdDensity U)⁻¹ * ‖mhdMomentum (hartenTangentCLE U hρ W) -
          mhdDensity (hartenTangentCLE U hρ W) • mhdVelocity U‖ ^ 2 +
        ‖mhdMagnetic (hartenTangentCLE U hρ W)‖ ^ 2 = ρ * ‖wm‖ ^ 2 + ‖wB‖ ^ 2 := by
    rw [hartenTangentCLE_apply, mhdDensity_hartenTangentMap, mhdMomentum_hartenTangentMap,
      mhdMagnetic_hartenTangentMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    dsimp only [ρ, wm, wB]
    field_simp [hρ]
  rw [heq, hve, hm_sub, hartenTangentCLE_apply, mhdDensity_hartenTangentMap]

end GeneralizedEntropyAndHartenCongruence

/-! ### Theorem 3.4: Characterization and strict convexity of generalized MHD entropies -/

section GeneralizedEntropyConvexity

private lemma hartenBlockMat_isHermitian (s : ℝ → ℝ → ℝ) (ρ e df d2f : ℝ) :
    (Thermodynamics.hartenBlockMat s ρ e df d2f).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, Thermodynamics.hartenBlockMat_def,
    Thermodynamics.thermoMetricMat_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  have hcase : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> decide
  rcases hcase i with rfl | rfl <;> rcases hcase j with rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Exact pointwise Hessian positive-definiteness criterion for `mhdGeneralizedEntropy s f` in
any spatial dimension `d : ℕ`. -/
theorem strictPosDef_hessian_mhdGeneralizedEntropy_iff {d : ℕ} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {U : MhdState d}
    (hs_thermo : Thermodynamics.IsConvexThermoState s (mhdDensity U)
      (mhdSpecificInternalEnergy U))
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity U) (mhdSpecificInternalEnergy U))) :
    (∀ V : MhdState d, V ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (mhdGeneralizedEntropy s f)) U V V) ↔
      0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) ∧
        0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) /
            Thermodynamics.specificHeatCp s (mhdDensity U) (mhdSpecificInternalEnergy U) -
          deriv (deriv f) (s (mhdDensity U) (mhdSpecificInternalEnergy U)) := by
  let ρ := mhdDensity U
  let e := mhdSpecificInternalEnergy U
  have hρ : 0 < ρ := hs_thermo.1
  have hs_cd : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e) := hs_thermo.2.1
  have hsE : 0 < Thermodynamics.sE s ρ e := hs_thermo.2.2.1
  let H := Thermodynamics.hartenBlockMat s ρ e (deriv f (s ρ e)) (deriv (deriv f) (s ρ e))
  rw [← Thermodynamics.hartenBlockMat_posDef_iff hs_thermo, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro hpos
    refine ⟨hartenBlockMat_isHermitian s ρ e _ _, fun x hx ↦ ?_⟩
    let W : MhdState d := (x 0, 0, x 1, 0)
    have hW_ne : W ≠ 0 := fun h0 ↦ by
      have h0' := mhdState_eq_iff.mp h0
      exact hx (funext fun i ↦ by
        fin_cases i
        · simpa [W] using h0'.1
        · simpa [W] using h0'.2.2.1)
    have hTW_ne : hartenTangentCLE U hρ.ne' W ≠ 0 :=
      fun h0 ↦ hW_ne ((hartenTangentCLE U hρ.ne').injective (by simpa using h0))
    have hcongr := mhdGeneralizedEntropy_hessian_congr hρ.ne' hs_cd hf W
    have hx_eq : ![mhdDensity W, mhdTotalEnergy W] = x := by
      ext i; fin_cases i <;> simp [W]
    have hm_zero : mhdMomentum W = 0 := by simp [W]
    have hB_zero : mhdMagnetic W = 0 := by simp [W]
    have hval := hpos (hartenTangentCLE U hρ.ne' W) hTW_ne
    rw [hcongr, hx_eq, hm_zero, hB_zero, norm_zero] at hval
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      using hval
  · rintro ⟨_, hH_pos⟩ V hV
    let W := (hartenTangentCLE U hρ.ne').symm V
    have hW_ne : W ≠ 0 := fun h0 ↦ hV (by
      calc V = hartenTangentCLE U hρ.ne' W := ((hartenTangentCLE U hρ.ne').apply_symm_apply V).symm
        _ = 0 := by simp [h0])
    have hcongr := mhdGeneralizedEntropy_hessian_congr hρ.ne' hs_cd hf W
    have hTV : hartenTangentCLE U hρ.ne' W = V := (hartenTangentCLE U hρ.ne').apply_symm_apply V
    rw [hTV] at hcongr
    rw [hcongr]
    have hH_pd : H.PosDef :=
      Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hartenBlockMat_isHermitian s ρ e _ _, hH_pos⟩
    have hdf : 0 < deriv f (s ρ e) :=
      ((Thermodynamics.hartenBlockMat_posDef_iff hs_thermo).mp hH_pd).1
    have hterm1 : 0 ≤ star ![mhdDensity W, mhdTotalEnergy W] ⬝ᵥ
        (H *ᵥ ![mhdDensity W, mhdTotalEnergy W]) :=
      hH_pd.posSemidef.dotProduct_mulVec_nonneg _
    have hterm2 : 0 ≤ deriv f (s ρ e) * Thermodynamics.sE s ρ e *
        (ρ * ‖mhdMomentum W‖ ^ 2 + ‖mhdMagnetic W‖ ^ 2) := by
      have : 0 ≤ ρ * ‖mhdMomentum W‖ ^ 2 + ‖mhdMagnetic W‖ ^ 2 := by positivity
      exact mul_nonneg (mul_pos hdf hsE).le this
    by_cases hw2 : ![mhdDensity W, mhdTotalEnergy W] = 0
    · have hwρ : mhdDensity W = 0 := by simpa using congrFun hw2 0
      have hwE : mhdTotalEnergy W = 0 := by simpa using congrFun hw2 1
      have hmB : mhdMomentum W ≠ 0 ∨ mhdMagnetic W ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hW_ne (mhdState_eq_iff.mpr ⟨hwρ, h0.1, hwE, h0.2⟩)
      have hpos2 : 0 < deriv f (s ρ e) * Thermodynamics.sE s ρ e *
          (ρ * ‖mhdMomentum W‖ ^ 2 + ‖mhdMagnetic W‖ ^ 2) := by
        refine mul_pos (mul_pos hdf hsE) ?_
        rcases hmB with hm_ne | hB_ne
        · exact add_pos_of_pos_of_nonneg
            (mul_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hm_ne))) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg hρ.le (sq_nonneg _)) (sq_pos_of_pos (norm_pos_iff.mpr hB_ne))
      linarith
    · have hpos1 : 0 < star ![mhdDensity W, mhdTotalEnergy W] ⬝ᵥ
          (H *ᵥ ![mhdDensity W, mhdTotalEnergy W]) := hH_pos hw2
      linarith

/-- Formulation of the generalized-entropy Hessian criterion using the constant-pressure
identity `c_p = T (∂s / ∂T)_p` for a local `(p, T)` representation `sPT`. -/
theorem strictPosDef_hessian_mhdGeneralizedEntropy_constPressure_iff {d : ℕ}
    {s : ℝ → ℝ → ℝ} {sPT : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {U : MhdState d}
    (hs_thermo : Thermodynamics.IsConvexThermoState s (mhdDensity U)
      (mhdSpecificInternalEnergy U))
    (hsPT_diff : DifferentiableAt ℝ sPT
      (Thermodynamics.pressureOfEntropy s (mhdDensity U) (mhdSpecificInternalEnergy U),
        Thermodynamics.tempOfEntropy s (mhdDensity U) (mhdSpecificInternalEnergy U)))
    (hsPT_eq : ∀ᶠ q in 𝓝 (mhdDensity U, mhdSpecificInternalEnergy U),
      sPT (Thermodynamics.pressureOfEntropy s q.1 q.2,
        Thermodynamics.tempOfEntropy s q.1 q.2) = s q.1 q.2)
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity U) (mhdSpecificInternalEnergy U))) :
    (∀ V : MhdState d, V ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (mhdGeneralizedEntropy s f)) U V V) ↔
      0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) ∧
        0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) /
            (Thermodynamics.tempOfEntropy s (mhdDensity U) (mhdSpecificInternalEnergy U) *
              fderiv ℝ sPT
                (Thermodynamics.pressureOfEntropy s (mhdDensity U) (mhdSpecificInternalEnergy U),
                  Thermodynamics.tempOfEntropy s (mhdDensity U) (mhdSpecificInternalEnergy U))
                (0, 1)) -
          deriv (deriv f) (s (mhdDensity U) (mhdSpecificInternalEnergy U)) := by
  rw [Thermodynamics.temp_mul_fderiv_constPressure_eq_specificHeatCp hs_thermo hsPT_diff hsPT_eq]
  exact strictPosDef_hessian_mhdGeneralizedEntropy_iff hs_thermo hf

/-- `(1 + d + 1 + d) × (1 + d + 1 + d)` Hessian matrix of a scalar functional `F : MhdState d → ℝ`
at `U` in the orthonormal coordinate frame `mhdToEuclideanCLE d`. -/
def mhdHessianMatrix {d : ℕ} (F : MhdState d → ℝ) (U : MhdState d) :
    Matrix (Fin (1 + d + 1 + d)) (Fin (1 + d + 1 + d)) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ F) U
      ((mhdToEuclideanCLE d).symm (EuclideanSpace.single i 1))
      ((mhdToEuclideanCLE d).symm (EuclideanSpace.single j 1))

/-- Definitional unfolding of `mhdHessianMatrix`. -/
theorem mhdHessianMatrix_def {d : ℕ} (F : MhdState d → ℝ) (U : MhdState d) :
    mhdHessianMatrix F U = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ F) U
        ((mhdToEuclideanCLE d).symm (EuclideanSpace.single i 1))
        ((mhdToEuclideanCLE d).symm (EuclideanSpace.single j 1)) := rfl

@[simp]
theorem mhdHessianMatrix_apply {d : ℕ} (F : MhdState d → ℝ) (U : MhdState d)
    (i j : Fin (1 + d + 1 + d)) :
    mhdHessianMatrix F U i j =
      fderiv ℝ (fderiv ℝ F) U
        ((mhdToEuclideanCLE d).symm (EuclideanSpace.single i 1))
        ((mhdToEuclideanCLE d).symm (EuclideanSpace.single j 1)) := rfl

/-- Symmetry (`IsHermitian`) of `mhdHessianMatrix F U` whenever `F` is `C²` at `U`. -/
theorem mhdHessianMatrix_isHermitian {d : ℕ} {F : MhdState d → ℝ} {U : MhdState d}
    (hF : ContDiffAt ℝ 2 F U) : (mhdHessianMatrix F U).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, mhdHessianMatrix_apply, mhdHessianMatrix_apply]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

/-- Quadratic form identity for `mhdHessianMatrix F U`. -/
theorem mhdHessianMatrix_quad {d : ℕ} (F : MhdState d → ℝ) (U : MhdState d)
    (x : Fin (1 + d + 1 + d) → ℝ) :
    star x ⬝ᵥ (mhdHessianMatrix F U *ᵥ x) =
      fderiv ℝ (fderiv ℝ F) U
        ((mhdToEuclideanCLE d).symm (WithLp.toLp 2 x))
        ((mhdToEuclideanCLE d).symm (WithLp.toLp 2 x)) := by
  let e : Fin (1 + d + 1 + d) → MhdState d :=
    fun i ↦ (mhdToEuclideanCLE d).symm (basisVec i)
  have hx_eq : WithLp.toLp 2 x = ∑ i : Fin (1 + d + 1 + d), x i • basisVec i := by
    simpa only [PiLp.toLp_apply] using (sum_smul_basisVec (WithLp.toLp 2 x)).symm
  have hV_eq : (mhdToEuclideanCLE d).symm (WithLp.toLp 2 x) = ∑ i, x i • e i := by
    rw [hx_eq, map_sum]
    simp only [map_smul, e]
  rw [hV_eq]
  have h1 : (fderiv ℝ (fderiv ℝ F) U) (∑ i : Fin (1 + d + 1 + d), x i • e i) =
      ∑ i : Fin (1 + d + 1 + d), x i • fderiv ℝ (fderiv ℝ F) U (e i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have h2 : (∑ i : Fin (1 + d + 1 + d), x i • fderiv ℝ (fderiv ℝ F) U (e i))
      (∑ j : Fin (1 + d + 1 + d), x j • e j) =
      ∑ i : Fin (1 + d + 1 + d), x i * ∑ j : Fin (1 + d + 1 + d),
        fderiv ℝ (fderiv ℝ F) U (e i) (e j) * x j := by
    let v : MhdState d := ∑ j : Fin (1 + d + 1 + d), x j • e j
    change (ContinuousLinearMap.apply ℝ ℝ v)
        (∑ i : Fin (1 + d + 1 + d), x i • fderiv ℝ (fderiv ℝ F) U (e i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ContinuousLinearMap.apply_apply, smul_eq_mul]
    have hj : (fderiv ℝ (fderiv ℝ F) U (e i)) v =
        ∑ j : Fin (1 + d + 1 + d), fderiv ℝ (fderiv ℝ F) U (e i) (e j) * x j := by
      dsimp only [v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hj]
  rw [h1, h2]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, mhdHessianMatrix_apply]
  rfl

/-- Equivalence between `Matrix.PosDef` of `mhdHessianMatrix F U` on `Fin (1 + d + 1 + d)` and
strict positivity of the coordinate-free second Fréchet derivative of `F` at `U`. -/
theorem mhdHessianMatrix_posDef_iff {d : ℕ} {F : MhdState d → ℝ} {U : MhdState d}
    (hF : ContDiffAt ℝ 2 F U) :
    (mhdHessianMatrix F U).PosDef ↔
      ∀ V : MhdState d, V ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) U V V := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ V hV ↦ ?_, fun hpos ↦ ⟨mhdHessianMatrix_isHermitian hF, fun x hx ↦ ?_⟩⟩
  · let y := mhdToEuclideanCLE d V
    let x : Fin (1 + d + 1 + d) → ℝ := y.ofLp
    have hx_ne : x ≠ 0 := fun h0 ↦ hV (by
      have hy0 : y = 0 := by ext i; exact congrFun h0 i
      exact (mhdToEuclideanCLE d).injective (by simpa [y] using hy0))
    have hV_eq : (mhdToEuclideanCLE d).symm (WithLp.toLp 2 x) = V := by
      have hy_eq : WithLp.toLp 2 x = y := rfl
      rw [hy_eq]
      exact (mhdToEuclideanCLE d).symm_apply_apply V
    simpa only [mhdHessianMatrix_quad, hV_eq] using hpos hx_ne
  · have hV_ne : (mhdToEuclideanCLE d).symm (WithLp.toLp 2 x) ≠ 0 := fun h0 ↦ hx (by
      have hlp : WithLp.toLp 2 x = 0 :=
        (mhdToEuclideanCLE d).symm.injective (by simpa using h0)
      ext i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin (1 + d + 1 + d)) ↦ v i) hlp)
    rw [mhdHessianMatrix_quad]
    exact hpos _ hV_ne

/-- Matrix positive-definiteness (`Matrix.PosDef`) formulation of the generalized-entropy Hessian
criterion for `mhdHessianMatrix (mhdGeneralizedEntropy s f) U` on `Fin (1 + d + 1 + d)` via
`mhdToEuclideanCLE d`. -/
theorem mhdHessianMatrix_mhdGeneralizedEntropy_posDef_iff {d : ℕ} {s : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ} {U : MhdState d}
    (hs_thermo : Thermodynamics.IsConvexThermoState s (mhdDensity U)
      (mhdSpecificInternalEnergy U))
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity U) (mhdSpecificInternalEnergy U))) :
    (mhdHessianMatrix (mhdGeneralizedEntropy s f) U).PosDef ↔
      0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) ∧
        0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) /
            Thermodynamics.specificHeatCp s (mhdDensity U) (mhdSpecificInternalEnergy U) -
          deriv (deriv f) (s (mhdDensity U) (mhdSpecificInternalEnergy U)) := by
  have hS_cd : ContDiffAt ℝ 2 (mhdGeneralizedEntropy s f) U :=
    contDiffAt_mhdGeneralizedEntropy hs_thermo.1.ne' hs_thermo.2.1 hf
  exact (mhdHessianMatrix_posDef_iff hS_cd).trans
    (strictPosDef_hessian_mhdGeneralizedEntropy_iff hs_thermo hf)

/-- Global strict convexity of `mhdGeneralizedEntropy s f` on any open convex subset
`Ω ⊆ mhdAdmissibleSet d` where `s` is a convex thermodynamic equation of state and
`f'(s) > 0`, `f'(s) / c_p - f''(s) > 0`. -/
theorem strictConvexOn_mhdGeneralizedEntropy {d : ℕ} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {Ω : Set (MhdState d)} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ mhdAdmissibleSet d)
    (hs_thermo : ∀ U ∈ Ω, Thermodynamics.IsConvexThermoState s (mhdDensity U)
      (mhdSpecificInternalEnergy U))
    (hf_cd : ∀ U ∈ Ω, ContDiffAt ℝ 2 f (s (mhdDensity U) (mhdSpecificInternalEnergy U)))
    (hf_pos : ∀ U ∈ Ω, 0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)))
    (hf_schur : ∀ U ∈ Ω,
      0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) /
          Thermodynamics.specificHeatCp s (mhdDensity U) (mhdSpecificInternalEnergy U) -
        deriv (deriv f) (s (mhdDensity U) (mhdSpecificInternalEnergy U))) :
    StrictConvexOn ℝ Ω (mhdGeneralizedEntropy s f) := by
  have hC2 : ContDiffOn ℝ 2 (mhdGeneralizedEntropy s f) Ω := fun U hU ↦
    (contDiffAt_mhdGeneralizedEntropy ((mem_mhdAdmissibleSet_iff.mp (hΩ_sub hU)).1.ne')
      (hs_thermo U hU).2.1 (hf_cd U hU)).contDiffWithinAt
  exact Convex.strictConvexOn_of_hessian_pos hΩ_open hΩ_conv hC2 fun U hU V hV ↦
    (strictPosDef_hessian_mhdGeneralizedEntropy_iff (hs_thermo U hU) (hf_cd U hU)).mpr
      ⟨hf_pos U hU, hf_schur U hU⟩ V hV

/-- Specialization of `strictConvexOn_mhdGeneralizedEntropy` to the full admissible domain
`mhdAdmissibleSet d`. -/
theorem strictConvexOn_mhdGeneralizedEntropy_admissible {d : ℕ} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hs_thermo : ∀ U ∈ mhdAdmissibleSet d, Thermodynamics.IsConvexThermoState s (mhdDensity U)
      (mhdSpecificInternalEnergy U))
    (hf_cd : ∀ U ∈ mhdAdmissibleSet d,
      ContDiffAt ℝ 2 f (s (mhdDensity U) (mhdSpecificInternalEnergy U)))
    (hf_pos : ∀ U ∈ mhdAdmissibleSet d,
      0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)))
    (hf_schur : ∀ U ∈ mhdAdmissibleSet d,
      0 < deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) /
          Thermodynamics.specificHeatCp s (mhdDensity U) (mhdSpecificInternalEnergy U) -
        deriv (deriv f) (s (mhdDensity U) (mhdSpecificInternalEnergy U))) :
    StrictConvexOn ℝ (mhdAdmissibleSet d) (mhdGeneralizedEntropy s f) :=
  strictConvexOn_mhdGeneralizedEntropy (isOpen_mhdAdmissibleSet d) (convex_mhdAdmissibleSet d)
    Subset.rfl hs_thermo hf_cd hf_pos hf_schur

end GeneralizedEntropyConvexity

/-! ### Concrete ideal-gas generalized entropies -/

section ConcreteIdealGas

/-- Pointwise Hessian positive definiteness of `-ρ s(ρ, e)` (`f = id`) for a polytropic ideal gas
with `0 < c_v`, `1 < γ` at any admissible MHD state `U ∈ mhdAdmissibleSet d`. -/
theorem idealGas_strictPosDef_hessian_id {d : ℕ} {c_v γ : ℝ} (hcv : 0 < c_v) (hγ : 1 < γ)
    {U : MhdState d} (hU : U ∈ mhdAdmissibleSet d) :
    ∀ V : MhdState d, V ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ
        (mhdGeneralizedEntropy (Thermodynamics.physicalIdealGasEntropy c_v γ) id)) U V V := by
  obtain ⟨hρ, he⟩ := (mem_mhdAdmissibleSet_iff (U := U)).mp hU
  have hs_thermo := Thermodynamics.isConvexThermoState_physicalIdealGasEntropy hcv hγ hρ he
  refine (strictPosDef_hessian_mhdGeneralizedEntropy_iff hs_thermo contDiffAt_id).mpr ?_
  have hcp := Thermodynamics.specificHeatCp_pos hs_thermo
  have hid1 : ∀ σ : ℝ, deriv id σ = 1 := fun σ ↦ (hasDerivAt_id σ).deriv
  have hid2 : deriv (deriv id) (Thermodynamics.physicalIdealGasEntropy c_v γ (mhdDensity U)
      (mhdSpecificInternalEnergy U)) = 0 := by
    rw [show deriv id = fun _ : ℝ ↦ (1 : ℝ) from funext hid1, deriv_const]
  rw [hid1, hid2, sub_zero]
  exact ⟨one_pos, one_div_pos.mpr hcp⟩

/-- Global strict convexity of `-ρ s(ρ, e)` (`f = id`) for a polytropic ideal gas (`0 < c_v`,
`1 < γ`) on `mhdAdmissibleSet d`. -/
theorem idealGas_strictConvexOn_id {d : ℕ} {c_v γ : ℝ} (hcv : 0 < c_v) (hγ : 1 < γ) :
    StrictConvexOn ℝ (mhdAdmissibleSet d)
      (mhdGeneralizedEntropy (Thermodynamics.physicalIdealGasEntropy c_v γ) id) :=
  Convex.strictConvexOn_of_hessian_pos (isOpen_mhdAdmissibleSet d) (convex_mhdAdmissibleSet d)
    (fun U hU ↦ by
      obtain ⟨hρ, he⟩ := (mem_mhdAdmissibleSet_iff (U := U)).mp hU
      have hs := Thermodynamics.isConvexThermoState_physicalIdealGasEntropy hcv hγ hρ he
      exact (contDiffAt_mhdGeneralizedEntropy hρ.ne' hs.2.1 contDiffAt_id).contDiffWithinAt)
    (fun _ hU V hV ↦ idealGas_strictPosDef_hessian_id hcv hγ hU V hV)

private lemma negExp_deriv_eq (α σ : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ -Real.exp (-α * t)) σ ∧
      deriv (fun t : ℝ ↦ -Real.exp (-α * t)) σ = α * Real.exp (-α * σ) ∧
      deriv (deriv (fun t : ℝ ↦ -Real.exp (-α * t))) σ = -α ^ 2 * Real.exp (-α * σ) := by
  have hcd : ContDiffAt ℝ 2 (fun t : ℝ ↦ -Real.exp (-α * t)) σ :=
    (contDiffAt_const.mul contDiffAt_id).exp.neg
  have hd1 : ∀ t : ℝ, deriv (fun r : ℝ ↦ -Real.exp (-α * r)) t = α * Real.exp (-α * t) :=
    fun t ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -α * r) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      have hexp := hlin.exp.fun_neg
      rw [hexp.deriv]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ α * Real.exp (-α * t)) (-α ^ 2 * Real.exp (-α * σ)) σ := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -α * r) (-α) σ := by
      simpa using (hasDerivAt_id σ).const_mul (-α)
    refine (hlin.exp.const_mul α).congr_deriv ?_
    ring
  rw [show deriv (fun t : ℝ ↦ -Real.exp (-α * t)) = fun t ↦ α * Real.exp (-α * t) from
    funext hd1]
  exact ⟨hcd, rfl, hd2.deriv⟩

/-- Pointwise Hessian positive definiteness of `ρ exp(-α s)` (`f(s) = -exp(-α s)`, `0 < α`) for a
polytropic ideal gas (`0 < c_v`, `1 < γ`) at any `U ∈ mhdAdmissibleSet d`. -/
theorem idealGas_strictPosDef_hessian_negExp {d : ℕ} {c_v γ α : ℝ} (hcv : 0 < c_v) (hγ : 1 < γ)
    (hα : 0 < α) {U : MhdState d} (hU : U ∈ mhdAdmissibleSet d) :
    ∀ V : MhdState d, V ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ
        (mhdGeneralizedEntropy (Thermodynamics.physicalIdealGasEntropy c_v γ)
          (fun σ ↦ -Real.exp (-α * σ)))) U V V := by
  obtain ⟨hρ, he⟩ := (mem_mhdAdmissibleSet_iff (U := U)).mp hU
  have hs_thermo := Thermodynamics.isConvexThermoState_physicalIdealGasEntropy hcv hγ hρ he
  let σ := Thermodynamics.physicalIdealGasEntropy c_v γ (mhdDensity U)
    (mhdSpecificInternalEnergy U)
  obtain ⟨hcd, hd1, hd2⟩ := negExp_deriv_eq α σ
  refine (strictPosDef_hessian_mhdGeneralizedEntropy_iff hs_thermo hcd).mpr ?_
  have hcp := Thermodynamics.specificHeatCp_pos hs_thermo
  rw [hd1, hd2]
  have hexp : 0 < Real.exp (-α * σ) := Real.exp_pos _
  refine ⟨mul_pos hα hexp, ?_⟩
  rw [show α * Real.exp (-α * σ) /
      Thermodynamics.specificHeatCp (Thermodynamics.physicalIdealGasEntropy c_v γ)
        (mhdDensity U) (mhdSpecificInternalEnergy U) - -α ^ 2 * Real.exp (-α * σ) =
      (α / Thermodynamics.specificHeatCp (Thermodynamics.physicalIdealGasEntropy c_v γ)
        (mhdDensity U) (mhdSpecificInternalEnergy U) + α ^ 2) * Real.exp (-α * σ) by ring]
  exact mul_pos (add_pos (div_pos hα hcp) (sq_pos_of_pos hα)) hexp

/-- Global strict convexity of `ρ exp(-α s)` (`f(s) = -exp(-α s)`, `0 < α`) for a polytropic
ideal gas (`0 < c_v`, `1 < γ`) on `mhdAdmissibleSet d`. -/
theorem idealGas_strictConvexOn_negExp {d : ℕ} {c_v γ α : ℝ} (hcv : 0 < c_v) (hγ : 1 < γ)
    (hα : 0 < α) :
    StrictConvexOn ℝ (mhdAdmissibleSet d)
      (mhdGeneralizedEntropy (Thermodynamics.physicalIdealGasEntropy c_v γ)
        (fun σ ↦ -Real.exp (-α * σ))) :=
  Convex.strictConvexOn_of_hessian_pos (isOpen_mhdAdmissibleSet d) (convex_mhdAdmissibleSet d)
    (fun U hU ↦ by
      obtain ⟨hρ, he⟩ := (mem_mhdAdmissibleSet_iff (U := U)).mp hU
      have hs := Thermodynamics.isConvexThermoState_physicalIdealGasEntropy hcv hγ hρ he
      exact (contDiffAt_mhdGeneralizedEntropy hρ.ne' hs.2.1
        (negExp_deriv_eq α _).1).contDiffWithinAt)
    (fun _ hU V hV ↦ idealGas_strictPosDef_hessian_negExp hcv hγ hα hU V hV)

/-- Generalized-entropy Hessian positive-definiteness criterion for `physicalIdealGasEntropy`
expressed via the `(p, T)` constant-pressure formula `c_p = T (∂s / ∂T)_p = γ c_v`. -/
theorem idealGas_strictPosDef_hessian_via_constPressure {d : ℕ} {c_v γ : ℝ} (f : ℝ → ℝ)
    (hcv : 0 < c_v) (hγ : 1 < γ) {U : MhdState d} (hU : U ∈ mhdAdmissibleSet d)
    (hf : ContDiffAt ℝ 2 f
      (Thermodynamics.physicalIdealGasEntropy c_v γ (mhdDensity U)
        (mhdSpecificInternalEnergy U))) :
    (∀ V : MhdState d, V ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ
        (mhdGeneralizedEntropy (Thermodynamics.physicalIdealGasEntropy c_v γ) f)) U V V) ↔
      0 < deriv f (Thermodynamics.physicalIdealGasEntropy c_v γ (mhdDensity U)
          (mhdSpecificInternalEnergy U)) ∧
        0 < deriv f (Thermodynamics.physicalIdealGasEntropy c_v γ (mhdDensity U)
              (mhdSpecificInternalEnergy U)) /
            (Thermodynamics.tempOfEntropy (Thermodynamics.physicalIdealGasEntropy c_v γ)
                (mhdDensity U) (mhdSpecificInternalEnergy U) *
              fderiv ℝ (Thermodynamics.idealGasEntropyPT c_v γ)
                (Thermodynamics.pressureOfEntropy (Thermodynamics.physicalIdealGasEntropy c_v γ)
                    (mhdDensity U) (mhdSpecificInternalEnergy U),
                  Thermodynamics.tempOfEntropy (Thermodynamics.physicalIdealGasEntropy c_v γ)
                    (mhdDensity U) (mhdSpecificInternalEnergy U))
                (0, 1)) -
          deriv (deriv f) (Thermodynamics.physicalIdealGasEntropy c_v γ (mhdDensity U)
            (mhdSpecificInternalEnergy U)) := by
  obtain ⟨hρ, he⟩ := (mem_mhdAdmissibleSet_iff (U := U)).mp hU
  have hs_thermo := Thermodynamics.isConvexThermoState_physicalIdealGasEntropy hcv hγ hρ he
  have hpt := Thermodynamics.idealGasEntropyPT_comp hcv hγ hρ he
  rw [hpt.2, ← Thermodynamics.idealGas_specificHeatCp hcv hγ hρ he]
  exact strictPosDef_hessian_mhdGeneralizedEntropy_iff hs_thermo hf

end ConcreteIdealGas

/-! ### Lemma 4: Rank-1 singularity of the Guermond–Popov error matrix and repaired statement -/

section LemmaMNegativeDefinite

/-- Entry-for-entry agreement of `Thermodynamics.gpErrorMatrix s ρ e` with the `2 × 2` parabolic
dissipation error matrix `(c_p⁻¹ ρ s_ρ² + ρ⁻¹ ∂_ρ(ρ² s_ρ), c_p⁻¹ s_ρ ρ s_e + ρ s_{ρe}; ...)`
from the entropy dissipation inequality. -/
theorem gpErrorMatrix_paper_eq {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    Thermodynamics.gpErrorMatrix s ρ e =
      Matrix.of
        ![![(Thermodynamics.specificHeatCp s ρ e)⁻¹ * ρ * Thermodynamics.sRho s ρ e ^ 2 +
              ρ⁻¹ * deriv (fun r : ℝ ↦ r ^ 2 * Thermodynamics.sRho s r e) ρ,
            (Thermodynamics.specificHeatCp s ρ e)⁻¹ * Thermodynamics.sRho s ρ e * ρ *
              Thermodynamics.sE s ρ e + ρ * Thermodynamics.sRhoE s ρ e],
          ![(Thermodynamics.specificHeatCp s ρ e)⁻¹ * ρ * Thermodynamics.sRho s ρ e *
              Thermodynamics.sE s ρ e + ρ * Thermodynamics.sRhoE s ρ e,
            (Thermodynamics.specificHeatCp s ρ e)⁻¹ * ρ * Thermodynamics.sE s ρ e ^ 2 +
              ρ * Thermodynamics.sEE s ρ e]] := by
  rw [Thermodynamics.gpErrorMatrix_apply hs]
  ext i j
  have hcase : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> decide
  rcases hcase i with rfl | rfl <;> rcases hcase j with rfl | rfl <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Disproof of negative definiteness of the `2 × 2` parabolic dissipation error matrix: at every
convex thermodynamic state, `-Thermodynamics.gpErrorMatrix s ρ e` is not positive definite, and in
fact vanishes on the nonzero vector `K_M⁻¹ ![s_ρ, s_e]`. -/
theorem not_posDef_neg_gpErrorMatrix_paper {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : Thermodynamics.IsConvexThermoState s ρ e) :
    ¬ (-Thermodynamics.gpErrorMatrix s ρ e).PosDef ∧
      ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ (-Thermodynamics.gpErrorMatrix s ρ e) *ᵥ w = 0 :=
  ⟨Thermodynamics.not_posDef_neg_gpErrorMatrix hs,
    (Thermodynamics.thermoMetricMat s ρ e)⁻¹ *ᵥ
      ![Thermodynamics.sRho s ρ e, Thermodynamics.sE s ρ e],
    Thermodynamics.gpErrorMatrix_mulVec_null hs⟩

/-- Explicit monatomic ideal-gas counterexample (`c_v = 1`, `γ = 5/3`, `ρ = 1`, `e = 1`) showing
that `-Thermodynamics.gpErrorMatrix` equals `(2/5) ![![1, 1], ![1, 1]]`, annihilates the nonzero
vector `![1, -1]`, and therefore is not positive definite. -/
theorem monatomicIdealGas_gpErrorMatrix_counterexample :
    Thermodynamics.IsConvexThermoState (Thermodynamics.physicalIdealGasEntropy 1 (5 / 3)) 1 1 ∧
      -Thermodynamics.gpErrorMatrix (Thermodynamics.physicalIdealGasEntropy 1 (5 / 3)) 1 1 =
        (2 / 5 : ℝ) • Matrix.of ![![1, 1], ![1, 1]] ∧
      (![1, -1] : Fin 2 → ℝ) ≠ 0 ∧
      (-Thermodynamics.gpErrorMatrix (Thermodynamics.physicalIdealGasEntropy 1 (5 / 3)) 1 1) *ᵥ
        (![1, -1] : Fin 2 → ℝ) = 0 ∧
      ¬ (-Thermodynamics.gpErrorMatrix (Thermodynamics.physicalIdealGasEntropy 1 (5 / 3))
          1 1).PosDef := by
  obtain ⟨hconv, hmat, hnull, hne⟩ := Thermodynamics.idealGas_gpErrorMatrix_null_witness
  exact ⟨hconv, hmat, hne, hnull, Thermodynamics.not_posDef_neg_gpErrorMatrix hconv⟩

/-- Sharp negative-semidefinite repair of the `2 × 2` parabolic dissipation error matrix: at every
convex thermodynamic state, `-Thermodynamics.gpErrorMatrix s ρ e` is positive semidefinite. -/
theorem posSemidef_neg_gpErrorMatrix_repaired {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : Thermodynamics.IsConvexThermoState s ρ e) :
    (-Thermodynamics.gpErrorMatrix s ρ e).PosSemidef :=
  Thermodynamics.posSemidef_neg_gpErrorMatrix hs

/-- Nonpositivity of the `gpErrorMatrix` quadratic form at every convex thermodynamic state,
matching the dissipation step `J_2 ≤ 0` of the generalized entropy inequality. -/
theorem gpErrorMatrix_quad_nonpos_repaired {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : Thermodynamics.IsConvexThermoState s ρ e) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (Thermodynamics.gpErrorMatrix s ρ e *ᵥ x) ≤ 0 := by
  have hpsd := (posSemidef_neg_gpErrorMatrix_repaired hs).dotProduct_mulVec_nonneg x
  simp only [Matrix.neg_mulVec, dotProduct_neg] at hpsd
  linarith

end LemmaMNegativeDefinite

end Papers.arxiv_2206_09568
