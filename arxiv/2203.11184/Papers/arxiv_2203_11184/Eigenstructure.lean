module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2203_11184.Defs
public import Papers.arxiv_2203_11184.HyperbolicSystem

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1 (Eigenstructure): Right Eigenvectors and Hyperbolic Eigenbasis

Formalization of the full hyperbolic eigenstructure for the nonconservative multicomponent flow
matrix `hyperbolicMatrix u n` from Section 2.1 of Abgrall, Rai, Renac (`arXiv:2203.11184`,
eq. (5)):
- Explicit right eigenvectors `rMinus`, `rContact`, `rShear`, `rGamma`, `rPi`, `rPlus`.
- Verification of every eigenvalue-eigenvector relation `hyperbolicMatrix u n *ᵥ r = λ • r`.
- Linear independence of the full family (`linearIndependent_eigenvectors`) and existence of a
  complete basis of `d + 4` right eigenvectors (`exists_hyperbolic_eigenbasis`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix

/-! ### Explicit Eigenvectors and Component Accessors -/

/-- Left-moving acoustic eigenvector `r_1 = (1, v - c n, H - c (v · n), 0, 0)ᵀ`. -/
def rMinus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  mkState 1 (velocity u - soundSpeed u • n)
    ((totalEnergy u + pressure u) / density u - soundSpeed u * (velocity u ⬝ᵥ n)) 0 0

/-- Right-moving acoustic eigenvector `r_{d+4} = (1, v + c n, H + c (v · n), 0, 0)ᵀ`. -/
def rPlus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  mkState 1 (velocity u + soundSpeed u • n)
    ((totalEnergy u + pressure u) / density u + soundSpeed u * (velocity u ⬝ᵥ n)) 0 0

/-- Entropy/contact eigenvector `r_2 = (1, v, ‖v‖² / 2, 0, 0)ᵀ`. -/
def rContact {d : ℕ} (u : Fin (d + 4) → ℝ) : Fin (d + 4) → ℝ :=
  mkState 1 (velocity u) ((velocity u ⬝ᵥ velocity u) / 2) 0 0

/-- Shear contact eigenvector `r_{shear}(t) = (0, t, v · t, 0, 0)ᵀ` for `t ⟂ n`. -/
def rShear {d : ℕ} (u : Fin (d + 4) → ℝ) (t : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  mkState 0 t (velocity u ⬝ᵥ t) 0 0

/-- EOS `Γ`-contact eigenvector `r_Γ = (0, 0, p, 1, 0)ᵀ`. -/
def rGamma {d : ℕ} (u : Fin (d + 4) → ℝ) : Fin (d + 4) → ℝ :=
  mkState 0 0 (pressure u) 1 0

/-- EOS `Π`-contact eigenvector `r_Π = (0, 0, 1, 0, 1)ᵀ`. -/
def rPi (d : ℕ) : Fin (d + 4) → ℝ :=
  mkState 0 0 1 0 1

lemma rMinus_def {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    rMinus u n = mkState 1 (velocity u - soundSpeed u • n)
      ((totalEnergy u + pressure u) / density u - soundSpeed u * (velocity u ⬝ᵥ n)) 0 0 := by rfl

lemma rPlus_def {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    rPlus u n = mkState 1 (velocity u + soundSpeed u • n)
      ((totalEnergy u + pressure u) / density u + soundSpeed u * (velocity u ⬝ᵥ n)) 0 0 := by rfl

lemma rContact_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    rContact u = mkState 1 (velocity u) ((velocity u ⬝ᵥ velocity u) / 2) 0 0 := by rfl

lemma rShear_def {d : ℕ} (u : Fin (d + 4) → ℝ) (t : Fin d → ℝ) :
    rShear u t = mkState 0 t (velocity u ⬝ᵥ t) 0 0 := by rfl

lemma rGamma_def {d : ℕ} (u : Fin (d + 4) → ℝ) :
    rGamma u = mkState 0 0 (pressure u) 1 0 := by rfl

lemma rPi_def (d : ℕ) :
    rPi d = mkState 0 0 1 0 1 := by rfl

@[simp] lemma density_rMinus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    density (rMinus u n) = 1 := by rw [rMinus_def, density_mkState]

@[simp] lemma momentum_rMinus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    momentum (rMinus u n) = velocity u - soundSpeed u • n := by
  ext i; rw [rMinus_def, momentum_mkState]

@[simp] lemma totalEnergy_rMinus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    totalEnergy (rMinus u n) =
      (totalEnergy u + pressure u) / density u - soundSpeed u * (velocity u ⬝ᵥ n) := by
  rw [rMinus_def, totalEnergy_mkState]

@[simp] lemma gammaParam_rMinus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    gammaParam (rMinus u n) = 0 := by rw [rMinus_def, gammaParam_mkState]

@[simp] lemma piParam_rMinus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    piParam (rMinus u n) = 0 := by rw [rMinus_def, piParam_mkState]

@[simp] lemma density_rPlus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    density (rPlus u n) = 1 := by rw [rPlus_def, density_mkState]

@[simp] lemma momentum_rPlus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    momentum (rPlus u n) = velocity u + soundSpeed u • n := by
  ext i; rw [rPlus_def, momentum_mkState]

@[simp] lemma totalEnergy_rPlus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    totalEnergy (rPlus u n) =
      (totalEnergy u + pressure u) / density u + soundSpeed u * (velocity u ⬝ᵥ n) := by
  rw [rPlus_def, totalEnergy_mkState]

@[simp] lemma gammaParam_rPlus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    gammaParam (rPlus u n) = 0 := by rw [rPlus_def, gammaParam_mkState]

@[simp] lemma piParam_rPlus {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    piParam (rPlus u n) = 0 := by rw [rPlus_def, piParam_mkState]

@[simp] lemma density_rContact {d : ℕ} (u : Fin (d + 4) → ℝ) :
    density (rContact u) = 1 := by rw [rContact_def, density_mkState]

@[simp] lemma momentum_rContact {d : ℕ} (u : Fin (d + 4) → ℝ) :
    momentum (rContact u) = velocity u := by
  ext i; rw [rContact_def, momentum_mkState]

@[simp] lemma totalEnergy_rContact {d : ℕ} (u : Fin (d + 4) → ℝ) :
    totalEnergy (rContact u) = (velocity u ⬝ᵥ velocity u) / 2 := by
  rw [rContact_def, totalEnergy_mkState]

@[simp] lemma gammaParam_rContact {d : ℕ} (u : Fin (d + 4) → ℝ) :
    gammaParam (rContact u) = 0 := by rw [rContact_def, gammaParam_mkState]

@[simp] lemma piParam_rContact {d : ℕ} (u : Fin (d + 4) → ℝ) :
    piParam (rContact u) = 0 := by rw [rContact_def, piParam_mkState]

@[simp] lemma density_rShear {d : ℕ} (u : Fin (d + 4) → ℝ) (t : Fin d → ℝ) :
    density (rShear u t) = 0 := by rw [rShear_def, density_mkState]

@[simp] lemma momentum_rShear {d : ℕ} (u : Fin (d + 4) → ℝ) (t : Fin d → ℝ) :
    momentum (rShear u t) = t := by
  ext i; rw [rShear_def, momentum_mkState]

@[simp] lemma totalEnergy_rShear {d : ℕ} (u : Fin (d + 4) → ℝ) (t : Fin d → ℝ) :
    totalEnergy (rShear u t) = velocity u ⬝ᵥ t := by
  rw [rShear_def, totalEnergy_mkState]

@[simp] lemma gammaParam_rShear {d : ℕ} (u : Fin (d + 4) → ℝ) (t : Fin d → ℝ) :
    gammaParam (rShear u t) = 0 := by rw [rShear_def, gammaParam_mkState]

@[simp] lemma piParam_rShear {d : ℕ} (u : Fin (d + 4) → ℝ) (t : Fin d → ℝ) :
    piParam (rShear u t) = 0 := by rw [rShear_def, piParam_mkState]

@[simp] lemma density_rGamma {d : ℕ} (u : Fin (d + 4) → ℝ) :
    density (rGamma u) = 0 := by rw [rGamma_def, density_mkState]

@[simp] lemma momentum_rGamma {d : ℕ} (u : Fin (d + 4) → ℝ) :
    momentum (rGamma u) = 0 := by
  ext i; rw [rGamma_def, momentum_mkState, Pi.zero_apply]

@[simp] lemma totalEnergy_rGamma {d : ℕ} (u : Fin (d + 4) → ℝ) :
    totalEnergy (rGamma u) = pressure u := by
  rw [rGamma_def, totalEnergy_mkState]

@[simp] lemma gammaParam_rGamma {d : ℕ} (u : Fin (d + 4) → ℝ) :
    gammaParam (rGamma u) = 1 := by rw [rGamma_def, gammaParam_mkState]

@[simp] lemma piParam_rGamma {d : ℕ} (u : Fin (d + 4) → ℝ) :
    piParam (rGamma u) = 0 := by rw [rGamma_def, piParam_mkState]

@[simp] lemma density_rPi (d : ℕ) :
    density (rPi d) = 0 := by rw [rPi_def, density_mkState]

@[simp] lemma momentum_rPi (d : ℕ) :
    momentum (rPi d) = 0 := by
  ext i; rw [rPi_def, momentum_mkState, Pi.zero_apply]

@[simp] lemma totalEnergy_rPi (d : ℕ) :
    totalEnergy (rPi d) = 1 := by rw [rPi_def, totalEnergy_mkState]

@[simp] lemma gammaParam_rPi (d : ℕ) :
    gammaParam (rPi d) = 0 := by rw [rPi_def, gammaParam_mkState]

@[simp] lemma piParam_rPi (d : ℕ) :
    piParam (rPi d) = 1 := by rw [rPi_def, piParam_mkState]

/-! ### Eigenvector Relations and Full Eigenbasis Completeness -/

private lemma soundSpeed_sq_eq {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u) :
    soundSpeed u ^ 2 = gamma u * (pressure u + pInf u) / density u := by
  rw [soundSpeed_eq_sqrt_pressure hu.gammaParam_ne_zero hu.gammaParam_add_one_pos.ne']
  exact Real.sq_sqrt (div_pos (mul_pos (by linarith [hu.gamma_gt_one]) hu.pressure_add_pInf_pos)
    hu.density_pos).le

private lemma enthalpy_sub_kinetic_eq {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u) :
    (totalEnergy u + pressure u) / density u - (1 / 2 : ℝ) * (velocity u ⬝ᵥ velocity u) =
      gammaParam u * (soundSpeed u ^ 2) := by
  have hρ := hu.density_ne_zero
  have hΓ := hu.gammaParam_ne_zero
  have hΓ1 := hu.gammaParam_add_one_pos.ne'
  rw [totalEnergy_eq_internal_add_kinetic hρ, internalEnergyDensity_eq_pressure_mul_gammaParam hΓ,
    soundSpeed_sq_eq hu, gamma_eq_add_one_div hΓ, pInf_def, pInfOfParams_def]
  field_simp [hρ, hΓ, hΓ1]
  ring

private lemma acoustic_eigenvector_mulVec {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u)
    {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    let v := mkState 1 (velocity u + (sgn * soundSpeed u) • n)
      ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n)) 0 0
    hyperbolicMatrix u n *ᵥ v = (velocity u ⬝ᵥ n + sgn * soundSpeed u) • v := by
  dsimp only
  rw [hyperbolicMatrix_mulVec, physFluxDotFDeriv_apply, nonconsMatrix_mulVec]
  have hΓ := hu.gammaParam_ne_zero
  have hH := enthalpy_sub_kinetic_eq hu
  have hmom : momentum (mkState 1 (velocity u + (sgn * soundSpeed u) • n)
      ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n)) 0 0) ⬝ᵥ
      n = velocity u ⬝ᵥ n + sgn * soundSpeed u := by
    have hm : momentum (mkState 1 (velocity u + (sgn * soundSpeed u) • n)
        ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n))
        0 0) = velocity u + (sgn * soundSpeed u) • n := by
      ext i; simp
    rw [hm, add_dotProduct, smul_dotProduct, hn, smul_eq_mul, mul_one]
  have hdp :
      ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n) -
          velocity u ⬝ᵥ (velocity u + (sgn * soundSpeed u) • n) +
          1 / 2 * (velocity u ⬝ᵥ velocity u) * 1 - pressure u * 0 - 0) / gammaParam u =
        soundSpeed u ^ 2 := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc
      ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n) -
          (velocity u ⬝ᵥ velocity u + sgn * soundSpeed u * (velocity u ⬝ᵥ n)) +
          1 / 2 * (velocity u ⬝ᵥ velocity u) * 1 - pressure u * 0 - 0) / gammaParam u
        = ((totalEnergy u + pressure u) / density u - 1 / 2 * (velocity u ⬝ᵥ velocity u)) /
            gammaParam u := by ring
      _ = (gammaParam u * soundSpeed u ^ 2) / gammaParam u := by rw [hH]
      _ = soundSpeed u ^ 2 := mul_div_cancel_left₀ _ hΓ
  apply state_ext
  · simp only [density_add, density_mkState, density_smul]
    rw [hmom]
    ring
  · ext i
    simp only [momentum_add, momentum_mkState, momentum_smul, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, add_zero, density_mkState, totalEnergy_mkState,
      gammaParam_mkState, piParam_mkState]
    rw [hmom]
    have hdp' : (totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n) -
        velocity u ⬝ᵥ
          momentum (mkState 1 (velocity u + (sgn * soundSpeed u) • n)
            ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n))
            0 0) +
        1 / 2 * (velocity u ⬝ᵥ velocity u) * 1 - pressure u * 0 - 0 =
        soundSpeed u ^ 2 * gammaParam u := by
      have hm2 : momentum (mkState 1 (velocity u + (sgn * soundSpeed u) • n)
          ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n))
          0 0) = velocity u + (sgn * soundSpeed u) • n := by
        ext k; simp
      rw [hm2]
      have := congrArg (· * gammaParam u) hdp
      rwa [div_mul_cancel₀ _ hΓ] at this
    rw [(div_eq_iff hΓ).mpr hdp']
    calc
      (velocity u ⬝ᵥ n) * (velocity u i + sgn * soundSpeed u * n i) +
          velocity u i * (velocity u ⬝ᵥ n + sgn * soundSpeed u) -
          velocity u i * (velocity u ⬝ᵥ n) * 1 + soundSpeed u ^ 2 * n i
        = (velocity u ⬝ᵥ n) * velocity u i + sgn * soundSpeed u * (velocity u ⬝ᵥ n) * n i +
            sgn * soundSpeed u * velocity u i + sgn ^ 2 * soundSpeed u ^ 2 * n i := by
            rw [hsgn]; ring
      _ = (velocity u ⬝ᵥ n + sgn * soundSpeed u) * (velocity u i + sgn * soundSpeed u * n i) := by
            ring
  · simp only [totalEnergy_add, totalEnergy_mkState, totalEnergy_smul, density_mkState,
      gammaParam_mkState, piParam_mkState, add_zero]
    rw [hmom]
    have hdp' : (totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n) -
        velocity u ⬝ᵥ
          momentum (mkState 1 (velocity u + (sgn * soundSpeed u) • n)
            ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n))
            0 0) +
        1 / 2 * (velocity u ⬝ᵥ velocity u) * 1 - pressure u * 0 - 0 =
        soundSpeed u ^ 2 * gammaParam u := by
      have hm2 : momentum (mkState 1 (velocity u + (sgn * soundSpeed u) • n)
          ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n))
          0 0) = velocity u + (sgn * soundSpeed u) • n := by
        ext k; simp
      rw [hm2]
      have := congrArg (· * gammaParam u) hdp
      rwa [div_mul_cancel₀ _ hΓ] at this
    rw [(div_eq_iff hΓ).mpr hdp']
    calc
      (velocity u ⬝ᵥ n) *
          ((totalEnergy u + pressure u) / density u + sgn * soundSpeed u * (velocity u ⬝ᵥ n) +
            soundSpeed u ^ 2) +
          (totalEnergy u + pressure u) / density u *
            (velocity u ⬝ᵥ n + sgn * soundSpeed u - (velocity u ⬝ᵥ n) * 1)
        = (velocity u ⬝ᵥ n) * ((totalEnergy u + pressure u) / density u) +
            sgn * soundSpeed u * (velocity u ⬝ᵥ n) ^ 2 +
            sgn ^ 2 * (velocity u ⬝ᵥ n) * soundSpeed u ^ 2 +
            sgn * soundSpeed u * ((totalEnergy u + pressure u) / density u) := by
            rw [hsgn]; ring
      _ = (velocity u ⬝ᵥ n + sgn * soundSpeed u) *
            ((totalEnergy u + pressure u) / density u +
              sgn * soundSpeed u * (velocity u ⬝ᵥ n)) := by
            ring
  · simp
  · simp

theorem hyperbolicMatrix_mulVec_rMinus {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u)
    {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    hyperbolicMatrix u n *ᵥ rMinus u n = minWaveSpeed u n • rMinus u n := by
  have hr : rMinus u n =
      mkState 1 (velocity u + ((-1 : ℝ) * soundSpeed u) • n)
        ((totalEnergy u + pressure u) / density u + (-1 : ℝ) * soundSpeed u * (velocity u ⬝ᵥ n))
        0 0 := by
    rw [rMinus]
    congr 1 <;> [simp [sub_eq_add_neg]; ring]
  rw [hr]
  simpa [minWaveSpeed_def, sub_eq_add_neg] using
    acoustic_eigenvector_mulVec hu hn (-1) (by norm_num)

theorem hyperbolicMatrix_mulVec_rPlus {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u)
    {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    hyperbolicMatrix u n *ᵥ rPlus u n = maxWaveSpeed u n • rPlus u n := by
  have hr : rPlus u n =
      mkState 1 (velocity u + ((1 : ℝ) * soundSpeed u) • n)
        ((totalEnergy u + pressure u) / density u + (1 : ℝ) * soundSpeed u * (velocity u ⬝ᵥ n))
        0 0 := by
    rw [rPlus]
    congr 1 <;> [simp; ring]
  rw [hr]
  simpa [maxWaveSpeed_def] using acoustic_eigenvector_mulVec hu hn 1 (by norm_num)

theorem hyperbolicMatrix_mulVec_rContact {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hΓ : gammaParam u ≠ 0) (n : Fin d → ℝ) :
    hyperbolicMatrix u n *ᵥ rContact u = contactWaveSpeed u n • rContact u := by
  rw [hyperbolicMatrix_mulVec, physFluxDotFDeriv_apply, nonconsMatrix_mulVec]
  dsimp only
  have hdp : (totalEnergy (rContact u) - velocity u ⬝ᵥ momentum (rContact u) +
      1 / 2 * (velocity u ⬝ᵥ velocity u) * density (rContact u) -
      pressure u * gammaParam (rContact u) - piParam (rContact u)) / gammaParam u = 0 := by
    simp only [totalEnergy_rContact, momentum_rContact, density_rContact, gammaParam_rContact,
      piParam_rContact]
    have hm : velocity u ⬝ᵥ velocity u = 2 * (1 / 2 * (velocity u ⬝ᵥ velocity u)) := by ring
    simp [hΓ]; ring
  rw [hdp]
  apply state_ext
  · simp [contactWaveSpeed_def]
  · ext i; simp [contactWaveSpeed_def]
  · simp [contactWaveSpeed_def]
  · simp
  · simp

theorem hyperbolicMatrix_mulVec_rShear {d : ℕ} (u : Fin (d + 4) → ℝ)
    {n t : Fin d → ℝ} (ht : t ⬝ᵥ n = 0) :
    hyperbolicMatrix u n *ᵥ rShear u t = contactWaveSpeed u n • rShear u t := by
  rw [hyperbolicMatrix_mulVec, physFluxDotFDeriv_apply, nonconsMatrix_mulVec]
  apply state_ext
  · simp [ht]
  · ext i; simp [ht, contactWaveSpeed_def]
  · simp [ht, contactWaveSpeed_def]
  · simp
  · simp

theorem hyperbolicMatrix_mulVec_rGamma {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    hyperbolicMatrix u n *ᵥ rGamma u = contactWaveSpeed u n • rGamma u := by
  rw [hyperbolicMatrix_mulVec, physFluxDotFDeriv_apply, nonconsMatrix_mulVec]
  apply state_ext
  · simp
  · ext i; simp
  · simp [contactWaveSpeed_def]
  · simp [contactWaveSpeed_def]
  · simp

theorem hyperbolicMatrix_mulVec_rPi {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    hyperbolicMatrix u n *ᵥ rPi d = contactWaveSpeed u n • rPi d := by
  rw [hyperbolicMatrix_mulVec, physFluxDotFDeriv_apply, nonconsMatrix_mulVec]
  apply state_ext
  · simp
  · ext i; simp
  · simp [contactWaveSpeed_def]
  · simp
  · simp [contactWaveSpeed_def]

/-- Linear independence of the acoustic, entropy, EOS, and shear right eigenvectors whenever
`Admissible u`, `n ⬝ᵥ n = 1`, and `t` is linearly independent in `nᗮ`. -/
theorem linearIndependent_eigenvectors {d m : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u)
    {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1)
    {t : Fin m → Fin d → ℝ} (ht_indep : LinearIndependent ℝ t) (ht_orth : ∀ k, t k ⬝ᵥ n = 0) :
    let vec : Fin 5 ⊕ Fin m → Fin (d + 4) → ℝ := fun
      | Sum.inl 0 => rMinus u n
      | Sum.inl 1 => rContact u
      | Sum.inl 2 => rGamma u
      | Sum.inl 3 => rPi d
      | Sum.inl 4 => rPlus u n
      | Sum.inr k => rShear u (t k)
    LinearIndependent ℝ vec := by
  intro vec
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hΓv : gammaParam (∑ idx, g idx • vec idx) = 0 := by rw [hg, gammaParam_zero]
  have hΓ_val : g (Sum.inl 2) = 0 := by
    have hsum : gammaParam (∑ idx, g idx • vec idx) = ∑ idx, g idx * gammaParam (vec idx) := by
      simp [gammaParam_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_five] at hΓv
    have hr : (∑ k : Fin m, g (Sum.inr k) * gammaParam (vec (Sum.inr k))) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [vec]
    rw [hr, add_zero] at hΓv
    simpa [vec] using hΓv
  have hPiv : piParam (∑ idx, g idx • vec idx) = 0 := by rw [hg, piParam_zero]
  have hPi_val : g (Sum.inl 3) = 0 := by
    have hsum : piParam (∑ idx, g idx • vec idx) = ∑ idx, g idx * piParam (vec idx) := by
      simp [piParam_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_five] at hPiv
    have hr : (∑ k : Fin m, g (Sum.inr k) * piParam (vec (Sum.inr k))) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [vec]
    rw [hr, add_zero] at hPiv
    simpa [vec] using hPiv
  let Φ : (Fin (d + 4) → ℝ) → ℝ := fun w =>
    totalEnergy w - (velocity u ⬝ᵥ momentum w) +
      (1 / 2 : ℝ) * (velocity u ⬝ᵥ velocity u) * density w
  have hΦ_lin : Φ (∑ idx, g idx • vec idx) = ∑ idx, g idx * Φ (vec idx) := by
    have hE : totalEnergy (∑ idx, g idx • vec idx) = ∑ idx, g idx * totalEnergy (vec idx) := by
      simp [totalEnergy_def, Finset.sum_apply]
    have hρ : density (∑ idx, g idx • vec idx) = ∑ idx, g idx * density (vec idx) := by
      simp [density_def, Finset.sum_apply]
    have hm : momentum (∑ idx, g idx • vec idx) = ∑ idx, g idx • momentum (vec idx) := by
      ext i; simp [momentum_def, Finset.sum_apply]
    dsimp only [Φ]
    rw [hE, hρ, hm, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => by ring
  have hΦ_zero : Φ (∑ idx, g idx • vec idx) = 0 := by
    rw [hg]
    simp [Φ, dotProduct]
  have hH := enthalpy_sub_kinetic_eq hu
  have hcpos := hu.soundSpeed_pos
  have hΓpos := hu.gammaParam_pos
  have hΦ_plus_minus : g (Sum.inl 0) + g (Sum.inl 4) = 0 := by
    have hr_minus : Φ (rMinus u n) = gammaParam u * soundSpeed u ^ 2 := by
      dsimp only [Φ]
      rw [totalEnergy_rMinus, momentum_rMinus, density_rMinus, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      linarith
    have hr_plus : Φ (rPlus u n) = gammaParam u * soundSpeed u ^ 2 := by
      dsimp only [Φ]
      rw [totalEnergy_rPlus, momentum_rPlus, density_rPlus, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      linarith
    have hr_contact : Φ (rContact u) = 0 := by
      dsimp only [Φ]
      rw [totalEnergy_rContact, momentum_rContact, density_rContact]
      ring
    have hr_shear : ∀ k, Φ (rShear u (t k)) = 0 := by
      intro k
      dsimp only [Φ]
      rw [totalEnergy_rShear, momentum_rShear, density_rShear]
      ring
    rw [hΦ_lin, Fintype.sum_sum_type, Fin.sum_univ_five] at hΦ_zero
    have hsum_inr : (∑ k : Fin m, g (Sum.inr k) * Φ (vec (Sum.inr k))) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [vec, hr_shear k]
    rw [hsum_inr, add_zero] at hΦ_zero
    simp only [vec, hΓ_val, hPi_val, zero_mul, add_zero, hr_minus, hr_contact, hr_plus] at hΦ_zero
    have hprod : (g (Sum.inl 0) + g (Sum.inl 4)) * (gammaParam u * soundSpeed u ^ 2) = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod).resolve_right (mul_pos hΓpos (sq_pos_of_pos hcpos)).ne'
  let Ψ : (Fin (d + 4) → ℝ) → ℝ := fun w =>
    momentum w ⬝ᵥ n - (velocity u ⬝ᵥ n) * density w
  have hΨ_lin : Ψ (∑ idx, g idx • vec idx) = ∑ idx, g idx * Ψ (vec idx) := by
    have hρ : density (∑ idx, g idx • vec idx) = ∑ idx, g idx * density (vec idx) := by
      simp [density_def, Finset.sum_apply]
    have hm : momentum (∑ idx, g idx • vec idx) = ∑ idx, g idx • momentum (vec idx) := by
      ext i; simp [momentum_def, Finset.sum_apply]
    dsimp only [Ψ]
    rw [hρ, hm, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ => by ring
  have hΨ_zero : Ψ (∑ idx, g idx • vec idx) = 0 := by
    rw [hg]
    simp [Ψ, dotProduct]
  have hΨ_sub : -g (Sum.inl 0) + g (Sum.inl 4) = 0 := by
    have hm_minus : Ψ (rMinus u n) = -soundSpeed u := by
      dsimp only [Ψ]
      rw [momentum_rMinus, density_rMinus, sub_dotProduct, smul_dotProduct, hn, smul_eq_mul]
      ring
    have hm_plus : Ψ (rPlus u n) = soundSpeed u := by
      dsimp only [Ψ]
      rw [momentum_rPlus, density_rPlus, add_dotProduct, smul_dotProduct, hn, smul_eq_mul]
      ring
    have hm_contact : Ψ (rContact u) = 0 := by
      dsimp only [Ψ]
      rw [momentum_rContact, density_rContact]
      ring
    have hm_shear : ∀ k, Ψ (rShear u (t k)) = 0 := by
      intro k
      dsimp only [Ψ]
      rw [momentum_rShear, density_rShear, ht_orth k]
      ring
    rw [hΨ_lin, Fintype.sum_sum_type, Fin.sum_univ_five] at hΨ_zero
    have hsum_inr : (∑ k : Fin m, g (Sum.inr k) * Ψ (vec (Sum.inr k))) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [vec, hm_shear k]
    rw [hsum_inr, add_zero] at hΨ_zero
    simp only [vec, hΓ_val, hPi_val, zero_mul, add_zero, hm_minus, hm_contact, hm_plus] at hΨ_zero
    have hprod : (-g (Sum.inl 0) + g (Sum.inl 4)) * soundSpeed u = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hcpos.ne'
  have h0_val : g (Sum.inl 0) = 0 := by linarith
  have h4_val : g (Sum.inl 4) = 0 := by linarith
  have hρv : density (∑ idx, g idx • vec idx) = 0 := by rw [hg, density_zero]
  have h1_val : g (Sum.inl 1) = 0 := by
    have hsum : density (∑ idx, g idx • vec idx) = ∑ idx, g idx * density (vec idx) := by
      simp [density_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_five] at hρv
    have hr : (∑ k : Fin m, g (Sum.inr k) * density (vec (Sum.inr k))) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [vec]
    simpa [vec, h0_val, hΓ_val, hPi_val, h4_val, hr] using hρv
  have hmom_sum : (∑ k : Fin m, g (Sum.inr k) • t k) = 0 := by
    ext i
    have hi : momentum (∑ idx, g idx • vec idx) i = 0 := by rw [hg, momentum_zero]
    have hsum : momentum (∑ idx, g idx • vec idx) i =
        ∑ idx, g idx * momentum (vec idx) i := by
      simp [momentum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_five] at hi
    simp only [vec, h0_val, h1_val, hΓ_val, hPi_val, h4_val, zero_mul, add_zero, zero_add] at hi
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hshear_val : ∀ k : Fin m, g (Sum.inr k) = 0 :=
    (Fintype.linearIndependent_iff.mp ht_indep) (fun k => g (Sum.inr k)) hmom_sum
  rintro (j | k)
  · fin_cases j <;> simp [h0_val, h1_val, hΓ_val, hPi_val, h4_val]
  · exact hshear_val k

/-- Existence of a full basis of `d + 4` right eigenvectors of `hyperbolicMatrix u n`
corresponding entrywise to the eigenvalues `eigenvalues u n` (Section 2.1, eq. (5)). -/
theorem exists_hyperbolic_eigenbasis {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u)
    {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    ∃ v : Fin (d + 4) → (Fin (d + 4) → ℝ),
      LinearIndependent ℝ v ∧
      ∀ k : Fin (d + 4), hyperbolicMatrix u n *ᵥ v k = eigenvalues u n k • v k := by
  have hd_pos : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    simp [dotProduct] at hn
  have hd_ne : d ≠ 0 := by omega
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun t => t ⬝ᵥ n
      map_add' := fun t₁ t₂ => add_dotProduct t₁ t₂ n
      map_smul' := fun c t => by simp [smul_dotProduct] }
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • n, ?_⟩
    simp [φ, hn]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = d - 1 := by omega
  let b : Module.Basis (Fin (d - 1)) ℝ (LinearMap.ker φ) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.ker φ) hker_dim
  let t : Fin (d - 1) → (Fin d → ℝ) := fun k => (b k : Fin d → ℝ)
  have ht_indep : LinearIndependent ℝ t :=
    b.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _)
  have ht_orth : ∀ k, t k ⬝ᵥ n = 0 := fun k => (b k).2
  let vec5 : Fin 5 ⊕ Fin (d - 1) → (Fin (d + 4) → ℝ) := fun
    | Sum.inl 0 => rMinus u n
    | Sum.inl 1 => rContact u
    | Sum.inl 2 => rGamma u
    | Sum.inl 3 => rPi d
    | Sum.inl 4 => rPlus u n
    | Sum.inr k => rShear u (t k)
  have hlin5 : LinearIndependent ℝ vec5 := by
    convert linearIndependent_eigenvectors hu hn ht_indep ht_orth using 1
    funext x
    rcases x with j | k
    · fin_cases j <;> rfl
    · rfl
  let toF : Fin (d + 4) → Fin 5 ⊕ Fin (d - 1) := fun k =>
    if h0 : k.1 = 0 then Sum.inl 0
    else if hlt : k.1 < d then Sum.inr ⟨k.1 - 1, by omega⟩
    else if hd1 : k.1 = d then Sum.inl 1
    else if hd2 : k.1 = d + 1 then Sum.inl 2
    else if hd3 : k.1 = d + 2 then Sum.inl 3
    else Sum.inl 4
  let invF : Fin 5 ⊕ Fin (d - 1) → Fin (d + 4) := fun
    | Sum.inl 0 => ⟨0, by omega⟩
    | Sum.inl 1 => ⟨d, by omega⟩
    | Sum.inl 2 => ⟨d + 1, by omega⟩
    | Sum.inl 3 => ⟨d + 2, by omega⟩
    | Sum.inl 4 => ⟨d + 3, by omega⟩
    | Sum.inr k => ⟨k.1 + 1, by omega⟩
  let e : Fin (d + 4) ≃ Fin 5 ⊕ Fin (d - 1) :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨k, hk⟩ => by
        dsimp only [toF, invF]
        by_cases h0 : k = 0
        · subst h0; simp
        · by_cases hlt : k < d
          · simp only [h0, ↓reduceDIte, hlt]
            ext; simp; omega
          · by_cases hd1 : k = d
            · subst hd1; simp [hd_ne]
            · by_cases hd2 : k = d + 1
              · subst hd2; simp [show ¬(d + 1 < d) from by omega]
              · by_cases hd3 : k = d + 2
                · subst hd3; simp [show ¬(d + 2 < d) from by omega]
                · have hk4 : k = d + 3 := by omega
                  subst hk4; simp [show ¬(d + 3 < d) from by omega]
      right_inv := fun x => by
        rcases x with j | k
        · fin_cases j
          · simp [toF, invF]
          · simp [toF, invF, hd_ne]
          · simp [toF, invF, show ¬(d + 1 < d) from by omega]
          · simp [toF, invF, show ¬(d + 2 < d) from by omega]
          · simp [toF, invF, show ¬(d + 3 < d) from by omega]
        · have hk_lt : k.1 < d - 1 := k.isLt
          have h2 : k.1 + 1 < d := by omega
          simp [toF, invF, h2] }
  refine ⟨vec5 ∘ e, hlin5.comp e e.injective, fun ⟨k, hk⟩ => ?_⟩
  by_cases h0 : k = 0
  · subst h0
    have he0 : e ⟨0, hk⟩ = Sum.inl 0 := e.apply_symm_apply (Sum.inl 0)
    rw [Function.comp_apply, he0]
    have heig : eigenvalues u n ⟨0, hk⟩ = minWaveSpeed u n := eigenvalues_zero u n
    rw [heig]
    exact hyperbolicMatrix_mulVec_rMinus hu hn
  · by_cases hlt : k < d
    · have hek : e ⟨k, hk⟩ = Sum.inr ⟨k - 1, by omega⟩ := by
        rw [show (⟨k, hk⟩ : Fin (d + 4)) = e.symm (Sum.inr ⟨k - 1, by omega⟩) from by
          ext; change k = k - 1 + 1; omega]
        exact e.apply_symm_apply _
      rw [Function.comp_apply, hek, eigenvalues_interior u n (by omega) (by omega)]
      exact hyperbolicMatrix_mulVec_rShear u (ht_orth _)
    · by_cases hd1 : k = d
      · rcases hd1 with rfl
        have hed : e ⟨k, hk⟩ = Sum.inl 1 := e.apply_symm_apply (Sum.inl 1)
        rw [Function.comp_apply, hed, eigenvalues_interior u n (by omega) (by omega)]
        exact hyperbolicMatrix_mulVec_rContact hu.gammaParam_ne_zero n
      · by_cases hd2 : k = d + 1
        · rcases hd2 with rfl
          have hed : e ⟨d + 1, hk⟩ = Sum.inl 2 := e.apply_symm_apply (Sum.inl 2)
          rw [Function.comp_apply, hed, eigenvalues_interior u n (by omega) (by omega)]
          exact hyperbolicMatrix_mulVec_rGamma u n
        · by_cases hd3 : k = d + 2
          · rcases hd3 with rfl
            have hed : e ⟨d + 2, hk⟩ = Sum.inl 3 := e.apply_symm_apply (Sum.inl 3)
            rw [Function.comp_apply, hed, eigenvalues_interior u n (by omega) (by omega)]
            exact hyperbolicMatrix_mulVec_rPi u n
          · have hk4 : k = d + 3 := by omega
            rcases hk4 with rfl
            have hed : e ⟨d + 3, hk⟩ = Sum.inl 4 := e.apply_symm_apply (Sum.inl 4)
            rw [Function.comp_apply, hed, eigenvalues_last]
            exact hyperbolicMatrix_mulVec_rPlus hu hn

end

end Papers.arxiv_2203_11184
