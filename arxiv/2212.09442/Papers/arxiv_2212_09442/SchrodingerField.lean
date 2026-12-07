module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etera R. Livine, "Quantum Uncertainty as an
   Intrinsic Clock", arXiv:2212.09442 (v3), https://arxiv.org/abs/2212.09442, DOI:
   https://doi.org/10.1088/1751-8121/ad06fc. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09442.GaussianDynamics

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Schrödinger Field Symplectic Structure, Effective Action, and Operator Integrals

Formalization of the first half of Section 5 (*Ermakov Invariant as Uncertainty*,
`QuantumUncertainty-reboot.tex:765-821`) of Etera R. Livine, *"Quantum Uncertainty as an
Intrinsic Clock"* (`arXiv:2212.09442v3`), including Errata 3 and 4.

## Main declarations

* `schrodingerSymplecticForm`: canonical `TauCeti.SymplecticForm 𝓢(ℝ, ℂ)` realizing
  `i ħ {ψ(x), ψ̄(y)} = δ(x - y)`.
* `IsSchrodingerHamVFAt`, `schrodingerHamVF`, `schrodingerPoisson`: variational Hamiltonian vector
  fields and field Poisson brackets on `𝓢(ℝ, ℂ)`.
* `isSchrodingerHamVFAt_normSqIntegral`, `isSchrodingerHamVFAt_expX`,
  `isSchrodingerHamVFAt_expP`, `isSchrodingerHamVFAt_expX2`, `isSchrodingerHamVFAt_expP2`,
  `isSchrodingerHamVFAt_expD`, `isSchrodingerHamVFAt_schrodingerFieldHam`,
  `isSchrodingerSolOn_iff_hamVF`: Hamiltonian PDE equivalence.
* `expP2_eq_neg_hbar_sq_integral`, `expD_eq_symmetrized_integral`,
  `erratum_expD_integral_counterexample` (Erratum 4, `L820`).
* `schrodingerFieldHam_eq_exp`, `schrodingerFieldHam_gaussianWavepacket`,
  `schrodingerFieldLag_gaussianWavepacket`, `complex_kinetic_integral_gaussianWavepacket`,
  `complex_kinetic_integral_gaussianWavepacket_eq_ofReal_re`,
  `schrodingerFieldLag_gaussianWavepacket_complex`, `schrodingerFieldAction_gaussianWavepacket`,
  `erratum_effective_action_boundary_counterexample` (Erratum 3, `L789-803`).
-/

public section

namespace Papers.arxiv_2212_09442

open MeasureTheory Filter
open scoped SchwartzMap Topology

/-! ### 1. Integrability and Integration-by-Parts Helpers on `𝓢(ℝ, ℂ)` -/

private lemma conj_mul_self_real (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', Complex.ofReal_pow]

private lemma conj_schwartz_int (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) * g x) :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ)
    (f.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)) g).integrable

private lemma schwartz_normSq_int (ψ : 𝓢(ℝ, ℂ)) : Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) := by
  rw [show (fun x : ℝ ↦ ‖ψ x‖ ^ 2) = fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * ψ x).re from
    funext fun x ↦ by rw [conj_mul_self_real, Complex.ofReal_re]]
  exact (conj_schwartz_int ψ ψ).re

private lemma xMul_tg : Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal

private lemma xSq_tg : Function.HasTemperateGrowth (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal.comp (Function.HasTemperateGrowth.id'.pow 2)

private noncomputable def xMulS (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) ψ

private noncomputable def xSqS (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) ψ

private lemma xMulS_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : xMulS ψ x = (x : ℂ) * ψ x :=
  SchwartzMap.smulLeftCLM_apply_apply xMul_tg ψ x

private lemma xSqS_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : xSqS ψ x = ((x ^ 2 : ℝ) : ℂ) * ψ x :=
  SchwartzMap.smulLeftCLM_apply_apply xSq_tg ψ x

private lemma deriv_xMulS (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (xMulS ψ) x = ψ x + (x : ℂ) * deriv ψ x := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ψ t) (1 * ψ x + (x : ℂ) * deriv ψ x) x := by
    convert ((hasDerivAt_id' x).ofReal_comp).mul (ψ.hasDerivAt x) using 1
  rw [show ⇑(xMulS ψ) = fun t : ℝ ↦ (t : ℂ) * ψ t from funext (xMulS_apply ψ), hd.deriv,
    one_mul]

private lemma xMul_normSq_int (ψ : 𝓢(ℝ, ℂ)) : Integrable (fun x : ℝ ↦ x * ‖ψ x‖ ^ 2) := by
  rw [show (fun x : ℝ ↦ x * ‖ψ x‖ ^ 2) = fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * xMulS ψ x).re from
    funext fun x ↦ by rw [xMulS_apply, mul_left_comm, conj_mul_self_real, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]]
  exact (conj_schwartz_int ψ (xMulS ψ)).re

private lemma xSq_normSq_int (ψ : 𝓢(ℝ, ℂ)) : Integrable (fun x : ℝ ↦ x ^ 2 * ‖ψ x‖ ^ 2) := by
  rw [show (fun x : ℝ ↦ x ^ 2 * ‖ψ x‖ ^ 2) = fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * xSqS ψ x).re from
    funext fun x ↦ by rw [xSqS_apply, mul_left_comm, conj_mul_self_real, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]]
  exact (conj_schwartz_int ψ (xSqS ψ)).re

private lemma conj_x_deriv_int (u v : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * (starRingEnd ℂ (u x) * deriv v x)) :=
  (conj_schwartz_int u (xMulS (SchwartzMap.derivCLM ℂ ℂ v))).congr
    (ae_of_all _ fun x ↦ by
      dsimp only; rw [xMulS_apply, SchwartzMap.derivCLM_apply ℂ v x]; ring)

private lemma x_conj_deriv_int (u v : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * (starRingEnd ℂ (deriv u x) * v x)) :=
  (conj_schwartz_int (SchwartzMap.derivCLM ℂ ℂ u) (xMulS v)).congr
    (ae_of_all _ fun x ↦ by
      dsimp only; rw [xMulS_apply, SchwartzMap.derivCLM_apply ℂ u x]; ring)

private lemma conj_ibp (f g : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, starRingEnd ℂ (deriv f x) * g x = -∫ x : ℝ, starRingEnd ℂ (f x) * deriv g x := by
  let fbar : 𝓢(ℝ, ℂ) := f.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hfbar (x : ℝ) : fbar x = starRingEnd ℂ (f x) := by
    simp [fbar, SchwartzMap.postcompCLM_apply]
  have hdfbar (x : ℝ) : deriv fbar x = starRingEnd ℂ (deriv f x) := by
    rw [show (⇑fbar) = ⇑Complex.conjCLE ∘ ⇑f from funext hfbar,
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (f.hasDerivAt x)).deriv]; rfl
  have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul fbar g
  simp_rw [hfbar, hdfbar] at h; rw [h, neg_neg]

private lemma re_conj_ibp (f g : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, (starRingEnd ℂ (deriv f x) * g x).re =
      -∫ x : ℝ, (starRingEnd ℂ (f x) * deriv g x).re := by
  have hi1 : Integrable (fun x : ℝ ↦ starRingEnd ℂ (deriv f x) * g x) :=
    (conj_schwartz_int (SchwartzMap.derivCLM ℂ ℂ f) g).congr
      (ae_of_all _ fun x ↦ by simp only [SchwartzMap.derivCLM_apply])
  have hi2 : Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) * deriv g x) :=
    (conj_schwartz_int f (SchwartzMap.derivCLM ℂ ℂ g)).congr
      (ae_of_all _ fun x ↦ by simp only [SchwartzMap.derivCLM_apply])
  have h := congrArg Complex.re (conj_ibp f g)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi1, Complex.neg_re,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi2] at h
  exact h

private lemma integral_re_mul_const (c : ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    (c * ∫ x : ℝ, f x).re = ∫ x : ℝ, (c * f x).re := by
  rw [← MeasureTheory.integral_const_mul c f, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (hf.const_mul c)]; rfl

/-! ### 2. Canonical Symplectic Form and Hamiltonian Vector Fields on `𝓢(ℝ, ℂ)` -/

/-- Canonical Schrödinger field symplectic form on `𝓢(ℝ, ℂ)`:
`Ω(ψ, φ) = 2 * ħ * ∫ x, (starRingEnd ℂ (ψ x) * φ x).im`. -/
noncomputable def schrodingerSymplecticForm (ħ : ℝ) (hħ : ħ ≠ 0) :
    TauCeti.SymplecticForm 𝓢(ℝ, ℂ) where
  toBilinForm :=
    { toFun := fun ψ ↦
        { toFun := fun φ ↦ 2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * φ x).im
          map_add' := fun φ₁ φ₂ ↦ by
            have heq : (fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * (φ₁ x + φ₂ x)).im) = fun x : ℝ ↦
                (starRingEnd ℂ (ψ x) * φ₁ x).im + (starRingEnd ℂ (ψ x) * φ₂ x).im :=
              funext fun x ↦ by rw [mul_add, Complex.add_im]
            have h1 : Integrable (fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * φ₁ x).im) := by
              simpa only [RCLike.im_to_complex] using (conj_schwartz_int ψ φ₁).im
            have h2 : Integrable (fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * φ₂ x).im) := by
              simpa only [RCLike.im_to_complex] using (conj_schwartz_int ψ φ₂).im
            change 2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * (φ₁ x + φ₂ x)).im = _
            rw [heq, integral_add h1 h2, mul_add]
          map_smul' := fun r φ ↦ by
            have heq : (fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * (r • φ) x).im) = fun x : ℝ ↦
                r * (starRingEnd ℂ (ψ x) * φ x).im := funext fun x ↦ by
              change (starRingEnd ℂ (ψ x) * ((r : ℂ) * φ x)).im = _
              rw [mul_left_comm, Complex.im_ofReal_mul]
            change 2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * (r • φ) x).im =
              r * (2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * φ x).im)
            rw [heq, MeasureTheory.integral_const_mul]; ring }
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext φ
        have heq : (fun x : ℝ ↦ (starRingEnd ℂ ((ψ₁ + ψ₂) x) * φ x).im) = fun x : ℝ ↦
            (starRingEnd ℂ (ψ₁ x) * φ x).im + (starRingEnd ℂ (ψ₂ x) * φ x).im :=
          funext fun x ↦ by
            change (starRingEnd ℂ (ψ₁ x + ψ₂ x) * φ x).im = _
            rw [map_add, add_mul, Complex.add_im]
        have h1 : Integrable (fun x : ℝ ↦ (starRingEnd ℂ (ψ₁ x) * φ x).im) := by
          simpa only [RCLike.im_to_complex] using (conj_schwartz_int ψ₁ φ).im
        have h2 : Integrable (fun x : ℝ ↦ (starRingEnd ℂ (ψ₂ x) * φ x).im) := by
          simpa only [RCLike.im_to_complex] using (conj_schwartz_int ψ₂ φ).im
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [heq, integral_add h1 h2, mul_add]
      map_smul' := fun r ψ ↦ by
        ext φ
        have heq : (fun x : ℝ ↦ (starRingEnd ℂ ((r • ψ) x) * φ x).im) = fun x : ℝ ↦
            r * (starRingEnd ℂ (ψ x) * φ x).im := funext fun x ↦ by
          change (starRingEnd ℂ ((r : ℂ) * ψ x) * φ x).im = _
          rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        rw [heq, MeasureTheory.integral_const_mul]; simp only [RingHom.id_apply]; ring }
  isAlt ψ := by
    change 2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * ψ x).im = 0
    simp_rw [conj_mul_self_real, Complex.ofReal_im, MeasureTheory.integral_zero, mul_zero]
  nondegenerate := by
    have hsep : ∀ ψ : 𝓢(ℝ, ℂ), (∀ φ : 𝓢(ℝ, ℂ),
        2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * φ x).im = 0) → ψ = 0 := by
      intro ψ h
      have hI := h (Complex.I • ψ)
      have heq : (fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * (Complex.I • ψ) x).im) =
          fun x : ℝ ↦ ‖ψ x‖ ^ 2 := funext fun x ↦ by
        change (starRingEnd ℂ (ψ x) * (Complex.I * ψ x)).im = ‖ψ x‖ ^ 2
        rw [mul_left_comm, conj_mul_self_real, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [heq, mul_eq_zero] at hI
      have hint : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 0 := hI.resolve_left (mul_ne_zero two_ne_zero hħ)
      have hae : (fun x : ℝ ↦ ‖ψ x‖ ^ 2) =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          (schwartz_normSq_int ψ)).mp hint
      have hcont : Continuous (fun x : ℝ ↦ ‖ψ x‖ ^ 2) := (ψ.continuous.norm).pow 2
      rw [hcont.ae_eq_iff_eq volume continuous_const] at hae
      exact SchwartzMap.ext fun x ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hae x))
    refine ⟨fun ψ h ↦ hsep ψ fun φ ↦ h φ, fun φ h ↦ hsep φ fun ψ ↦ ?_⟩
    have hswap := h ψ
    change 2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * φ x).im = 0 at hswap
    have hpt (x : ℝ) : (starRingEnd ℂ (φ x) * ψ x).im = -((starRingEnd ℂ (ψ x) * φ x).im) := by
      rw [← Complex.conj_im (starRingEnd ℂ (ψ x) * φ x), map_mul, Complex.conj_conj, mul_comm]
    change 2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (φ x) * ψ x).im = 0
    simp_rw [hpt, MeasureTheory.integral_neg, mul_neg, neg_eq_zero]
    exact hswap

/-- Definitional unfolding of `schrodingerSymplecticForm`. -/
theorem schrodingerSymplecticForm_def (ħ : ℝ) (hħ : ħ ≠ 0) (ψ φ : 𝓢(ℝ, ℂ)) :
    schrodingerSymplecticForm ħ hħ ψ φ =
      2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * φ x).im := by rfl

/-- Evaluation formula for `schrodingerSymplecticForm`. -/
@[simp] theorem schrodingerSymplecticForm_apply (ħ : ℝ) (hħ : ħ ≠ 0) (ψ φ : 𝓢(ℝ, ℂ)) :
    schrodingerSymplecticForm ħ hħ ψ φ =
      2 * ħ * ∫ x : ℝ, (starRingEnd ℂ (ψ x) * φ x).im := by rfl

/-- Alternative real-part pairing `2 * ∫ Re(i ħ conj(φ) ψ)` for `schrodingerSymplecticForm`. -/
theorem schrodingerSymplecticForm_eq_re (ħ : ℝ) (hħ : ħ ≠ 0) (u φ : 𝓢(ℝ, ℂ)) :
    schrodingerSymplecticForm ħ hħ u φ =
      2 * ∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) * u x).re := by
  rw [schrodingerSymplecticForm_apply, mul_assoc, ← MeasureTheory.integral_const_mul ħ]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have h : Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) * u x =
      (ħ : ℂ) * (Complex.I * starRingEnd ℂ (starRingEnd ℂ (u x) * φ x)) := by
    simp only [map_mul, Complex.conj_conj]; ring
  rw [h, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_im]
  ring

private lemma schrodingerSymplecticForm_add_left {ħ : ℝ} (hħ : ħ ≠ 0) (u₁ u₂ φ : 𝓢(ℝ, ℂ)) :
    schrodingerSymplecticForm ħ hħ (u₁ + u₂) φ =
      schrodingerSymplecticForm ħ hħ u₁ φ + schrodingerSymplecticForm ħ hħ u₂ φ := by
  change (schrodingerSymplecticForm ħ hħ).toBilinForm (u₁ + u₂) φ = _
  rw [map_add, LinearMap.add_apply]

private lemma schrodingerSymplecticForm_sub_left {ħ : ℝ} (hħ : ħ ≠ 0) (u₁ u₂ φ : 𝓢(ℝ, ℂ)) :
    schrodingerSymplecticForm ħ hħ (u₁ - u₂) φ =
      schrodingerSymplecticForm ħ hħ u₁ φ - schrodingerSymplecticForm ħ hħ u₂ φ := by
  change (schrodingerSymplecticForm ħ hħ).toBilinForm (u₁ - u₂) φ = _
  rw [map_sub, LinearMap.sub_apply]

private lemma schrodingerSymplecticForm_neg_left {ħ : ℝ} (hħ : ħ ≠ 0) (u φ : 𝓢(ℝ, ℂ)) :
    schrodingerSymplecticForm ħ hħ (-u) φ = -schrodingerSymplecticForm ħ hħ u φ := by
  change (schrodingerSymplecticForm ħ hħ).toBilinForm (-u) φ = _
  rw [map_neg, LinearMap.neg_apply]

private lemma schrodingerSymplecticForm_smul_left {ħ : ℝ} (hħ : ħ ≠ 0) (c : ℝ) (u φ : 𝓢(ℝ, ℂ)) :
    schrodingerSymplecticForm ħ hħ (c • u) φ = c * schrodingerSymplecticForm ħ hħ u φ := by
  change (schrodingerSymplecticForm ħ hħ).toBilinForm (c • u) φ = _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- `X : 𝓢(ℝ, ℂ)` is the Hamiltonian vector field value of `F : 𝓢(ℝ, ℂ) → ℝ` at `ψ` when
`d/dε|_{0} F(ψ + ε φ) = Ω(X, φ)` for all test variations `φ : 𝓢(ℝ, ℂ)`. -/
def IsSchrodingerHamVFAt (ħ : ℝ) (hħ : ħ ≠ 0) (F : 𝓢(ℝ, ℂ) → ℝ)
    (X ψ : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ φ : 𝓢(ℝ, ℂ), HasDerivAt (fun ε : ℝ ↦ F (ψ + ε • φ)) (schrodingerSymplecticForm ħ hħ X φ) 0

/-- Definitional unfolding of `IsSchrodingerHamVFAt`. -/
theorem isSchrodingerHamVFAt_def (ħ : ℝ) (hħ : ħ ≠ 0) (F : 𝓢(ℝ, ℂ) → ℝ)
    (X ψ : 𝓢(ℝ, ℂ)) :
    IsSchrodingerHamVFAt ħ hħ F X ψ =
      ∀ φ : 𝓢(ℝ, ℂ),
        HasDerivAt (fun ε : ℝ ↦ F (ψ + ε • φ)) (schrodingerSymplecticForm ħ hħ X φ) 0 := by rfl

/-- Characterization of `IsSchrodingerHamVFAt`. -/
@[simp] theorem isSchrodingerHamVFAt_iff {ħ : ℝ} (hħ : ħ ≠ 0) {F : 𝓢(ℝ, ℂ) → ℝ}
    {X ψ : 𝓢(ℝ, ℂ)} :
    IsSchrodingerHamVFAt ħ hħ F X ψ ↔
      ∀ φ : 𝓢(ℝ, ℂ),
        HasDerivAt (fun ε : ℝ ↦ F (ψ + ε • φ)) (schrodingerSymplecticForm ħ hħ X φ) 0 := by rfl

/-- Uniqueness of the Hamiltonian vector field value at `ψ` by nondegeneracy of
`schrodingerSymplecticForm`. -/
theorem IsSchrodingerHamVFAt.unique {ħ : ℝ} (hħ : ħ ≠ 0) {F : 𝓢(ℝ, ℂ) → ℝ}
    {X₁ X₂ ψ : 𝓢(ℝ, ℂ)} (h₁ : IsSchrodingerHamVFAt ħ hħ F X₁ ψ)
    (h₂ : IsSchrodingerHamVFAt ħ hħ F X₂ ψ) : X₁ = X₂ := by
  have hzero : ∀ φ : 𝓢(ℝ, ℂ), (schrodingerSymplecticForm ħ hħ).toBilinForm (X₁ - X₂) φ = 0 := by
    intro φ; rw [map_sub, LinearMap.sub_apply]
    exact sub_eq_zero.mpr ((h₁ φ).unique (h₂ φ))
  exact sub_eq_zero.mp ((schrodingerSymplecticForm ħ hħ).nondegenerate.1 (X₁ - X₂) hzero)

/-- Scalar multiplication rule for `IsSchrodingerHamVFAt`. -/
theorem IsSchrodingerHamVFAt.const_mul {ħ : ℝ} (hħ : ħ ≠ 0) (c : ℝ) {F : 𝓢(ℝ, ℂ) → ℝ}
    {X ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ) :
    IsSchrodingerHamVFAt ħ hħ (fun η ↦ c * F η) (c • X) ψ := fun φ ↦ by
  rw [schrodingerSymplecticForm_smul_left]; exact (hF φ).const_mul c

/-- Addition rule for `IsSchrodingerHamVFAt`. -/
theorem IsSchrodingerHamVFAt.add {ħ : ℝ} (hħ : ħ ≠ 0) {F G : 𝓢(ℝ, ℂ) → ℝ}
    {X Y ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    IsSchrodingerHamVFAt ħ hħ (fun η ↦ F η + G η) (X + Y) ψ := fun φ ↦ by
  rw [schrodingerSymplecticForm_add_left]; exact (hF φ).fun_add (hG φ)

/-- Negation rule for `IsSchrodingerHamVFAt`. -/
theorem IsSchrodingerHamVFAt.neg {ħ : ℝ} (hħ : ħ ≠ 0) {F : 𝓢(ℝ, ℂ) → ℝ}
    {X ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ) :
    IsSchrodingerHamVFAt ħ hħ (fun η ↦ -F η) (-X) ψ := fun φ ↦ by
  rw [schrodingerSymplecticForm_neg_left]; exact (hF φ).fun_neg

/-- Subtraction rule for `IsSchrodingerHamVFAt`. -/
theorem IsSchrodingerHamVFAt.sub {ħ : ℝ} (hħ : ħ ≠ 0) {F G : 𝓢(ℝ, ℂ) → ℝ}
    {X Y ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    IsSchrodingerHamVFAt ħ hħ (fun η ↦ F η - G η) (X - Y) ψ := fun φ ↦ by
  rw [schrodingerSymplecticForm_sub_left]; exact (hF φ).fun_sub (hG φ)

/-- Product rule for `IsSchrodingerHamVFAt`. -/
theorem IsSchrodingerHamVFAt.mul {ħ : ℝ} (hħ : ħ ≠ 0) {F G : 𝓢(ℝ, ℂ) → ℝ}
    {X Y ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    IsSchrodingerHamVFAt ħ hħ (fun η ↦ F η * G η) (F ψ • Y + G ψ • X) ψ := fun φ ↦ by
  have hd := (hF φ).fun_mul (hG φ); simp only [zero_smul, add_zero] at hd
  rw [schrodingerSymplecticForm_add_left, schrodingerSymplecticForm_smul_left,
    schrodingerSymplecticForm_smul_left]
  convert hd using 1; ring

/-- Chain rule for `IsSchrodingerHamVFAt` under composition with `g : ℝ → ℝ`. -/
theorem IsSchrodingerHamVFAt.comp_real {ħ : ℝ} (hħ : ħ ≠ 0) {g : ℝ → ℝ} {g' : ℝ}
    {F : 𝓢(ℝ, ℂ) → ℝ} {X ψ : 𝓢(ℝ, ℂ)} (hg : HasDerivAt g g' (F ψ))
    (hF : IsSchrodingerHamVFAt ħ hħ F X ψ) :
    IsSchrodingerHamVFAt ħ hħ (fun η ↦ g (F η)) (g' • X) ψ := fun φ ↦ by
  have h0 : F (ψ + (0 : ℝ) • φ) = F ψ := by simp
  have hg' : HasDerivAt g g' (F (ψ + (0 : ℝ) • φ)) := h0 ▸ hg
  have hd := hg'.comp (0 : ℝ) (hF φ)
  rw [schrodingerSymplecticForm_smul_left]; exact hd

/-- Canonical Schrödinger Hamiltonian vector field value `X_F(ψ) ∈ 𝓢(ℝ, ℂ)` (zero when
non-differentiable). -/
noncomputable def schrodingerHamVF (ħ : ℝ) (hħ : ħ ≠ 0) (F : 𝓢(ℝ, ℂ) → ℝ)
    (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := by
  classical
  exact if h : ∃ X : 𝓢(ℝ, ℂ), IsSchrodingerHamVFAt ħ hħ F X ψ then h.choose else 0

/-- Evaluation of `schrodingerHamVF` when an explicit `IsSchrodingerHamVFAt` witness is given. -/
theorem schrodingerHamVF_eq {ħ : ℝ} (hħ : ħ ≠ 0) {F : 𝓢(ℝ, ℂ) → ℝ} {X ψ : 𝓢(ℝ, ℂ)}
    (hF : IsSchrodingerHamVFAt ħ hħ F X ψ) : schrodingerHamVF ħ hħ F ψ = X := by
  classical
  rw [schrodingerHamVF]
  split_ifs with hex
  · exact IsSchrodingerHamVFAt.unique hħ hex.choose_spec hF
  · exact (hex ⟨X, hF⟩).elim

/-- Schrödinger field Poisson bracket `{F, G}[ψ] = Ω(X_F(ψ), X_G(ψ))` induced by
`schrodingerSymplecticForm`. -/
noncomputable def schrodingerPoisson (ħ : ℝ) (hħ : ħ ≠ 0) (F G : 𝓢(ℝ, ℂ) → ℝ)
    (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ F ψ) (schrodingerHamVF ħ hħ G ψ)

/-- Definitional unfolding of `schrodingerPoisson`. -/
theorem schrodingerPoisson_def (ħ : ℝ) (hħ : ħ ≠ 0) (F G : 𝓢(ℝ, ℂ) → ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ F G ψ =
      schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ F ψ) (schrodingerHamVF ħ hħ G ψ) := by
  rfl

/-- Evaluation of `schrodingerPoisson` from explicit `IsSchrodingerHamVFAt` witnesses. -/
theorem schrodingerPoisson_eq_of_isHamVF {ħ : ℝ} (hħ : ħ ≠ 0) {F G : 𝓢(ℝ, ℂ) → ℝ}
    {X Y ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    schrodingerPoisson ħ hħ F G ψ = schrodingerSymplecticForm ħ hħ X Y := by
  rw [schrodingerPoisson_def, schrodingerHamVF_eq hħ hF, schrodingerHamVF_eq hħ hG]

/-- Directional-derivative evaluation `{F, G}[ψ] = d/dε|_{0} F(ψ + ε X_G(ψ))`. -/
theorem schrodingerPoisson_eq_deriv_of_isHamVF {ħ : ℝ} (hħ : ħ ≠ 0) {F G : 𝓢(ℝ, ℂ) → ℝ}
    {X Y ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    schrodingerPoisson ħ hħ F G ψ = deriv (fun ε : ℝ ↦ F (ψ + ε • Y)) 0 := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ hF hG, (hF Y).deriv]

/-- Antisymmetry of `schrodingerPoisson`. -/
theorem schrodingerPoisson_neg_symm {ħ : ℝ} (hħ : ħ ≠ 0) (F G : 𝓢(ℝ, ℂ) → ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    -schrodingerPoisson ħ hħ G F ψ = schrodingerPoisson ħ hħ F G ψ :=
  (schrodingerSymplecticForm ħ hħ).neg_eq _ _

/-- Self-bracket vanishing `{F, F}[ψ] = 0`. -/
theorem schrodingerPoisson_self {ħ : ℝ} (hħ : ħ ≠ 0) (F : 𝓢(ℝ, ℂ) → ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ F F ψ = 0 :=
  (schrodingerSymplecticForm ħ hħ).self_eq_zero _

/-- Left scalar linearity of `schrodingerPoisson`. -/
theorem schrodingerPoisson_const_mul_left {ħ : ℝ} (hħ : ħ ≠ 0) (c : ℝ) {F G : 𝓢(ℝ, ℂ) → ℝ}
    {X Y ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    schrodingerPoisson ħ hħ (fun η ↦ c * F η) G ψ = c * schrodingerPoisson ħ hħ F G ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (hF.const_mul hħ c) hG,
    schrodingerPoisson_eq_of_isHamVF hħ hF hG, schrodingerSymplecticForm_smul_left]

/-- Right scalar linearity of `schrodingerPoisson`. -/
theorem schrodingerPoisson_const_mul_right {ħ : ℝ} (hħ : ħ ≠ 0) (c : ℝ) {F G : 𝓢(ℝ, ℂ) → ℝ}
    {X Y ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    schrodingerPoisson ħ hħ F (fun η ↦ c * G η) ψ = c * schrodingerPoisson ħ hħ F G ψ := by
  rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_const_mul_left hħ c hG hF,
    ← schrodingerPoisson_neg_symm]; ring

/-- Left additivity of `schrodingerPoisson`. -/
theorem schrodingerPoisson_add_left {ħ : ℝ} (hħ : ħ ≠ 0) {F₁ F₂ G : 𝓢(ℝ, ℂ) → ℝ}
    {X₁ X₂ Y ψ : 𝓢(ℝ, ℂ)} (h₁ : IsSchrodingerHamVFAt ħ hħ F₁ X₁ ψ)
    (h₂ : IsSchrodingerHamVFAt ħ hħ F₂ X₂ ψ) (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    schrodingerPoisson ħ hħ (fun η ↦ F₁ η + F₂ η) G ψ =
      schrodingerPoisson ħ hħ F₁ G ψ + schrodingerPoisson ħ hħ F₂ G ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (h₁.add hħ h₂) hG,
    schrodingerPoisson_eq_of_isHamVF hħ h₁ hG, schrodingerPoisson_eq_of_isHamVF hħ h₂ hG,
    schrodingerSymplecticForm_add_left]

/-- Right additivity of `schrodingerPoisson`. -/
theorem schrodingerPoisson_add_right {ħ : ℝ} (hħ : ħ ≠ 0) {F G₁ G₂ : 𝓢(ℝ, ℂ) → ℝ}
    {X Y₁ Y₂ ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (h₁ : IsSchrodingerHamVFAt ħ hħ G₁ Y₁ ψ) (h₂ : IsSchrodingerHamVFAt ħ hħ G₂ Y₂ ψ) :
    schrodingerPoisson ħ hħ F (fun η ↦ G₁ η + G₂ η) ψ =
      schrodingerPoisson ħ hħ F G₁ ψ + schrodingerPoisson ħ hħ F G₂ ψ := by
  rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_add_left hħ h₁ h₂ hF,
    neg_add, schrodingerPoisson_neg_symm, schrodingerPoisson_neg_symm]

/-- Left subtraction rule for `schrodingerPoisson`. -/
theorem schrodingerPoisson_sub_left {ħ : ℝ} (hħ : ħ ≠ 0) {F₁ F₂ G : 𝓢(ℝ, ℂ) → ℝ}
    {X₁ X₂ Y ψ : 𝓢(ℝ, ℂ)} (h₁ : IsSchrodingerHamVFAt ħ hħ F₁ X₁ ψ)
    (h₂ : IsSchrodingerHamVFAt ħ hħ F₂ X₂ ψ) (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    schrodingerPoisson ħ hħ (fun η ↦ F₁ η - F₂ η) G ψ =
      schrodingerPoisson ħ hħ F₁ G ψ - schrodingerPoisson ħ hħ F₂ G ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (h₁.sub hħ h₂) hG,
    schrodingerPoisson_eq_of_isHamVF hħ h₁ hG, schrodingerPoisson_eq_of_isHamVF hħ h₂ hG,
    schrodingerSymplecticForm_sub_left]

/-- Right subtraction rule for `schrodingerPoisson`. -/
theorem schrodingerPoisson_sub_right {ħ : ℝ} (hħ : ħ ≠ 0) {F G₁ G₂ : 𝓢(ℝ, ℂ) → ℝ}
    {X Y₁ Y₂ ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (h₁ : IsSchrodingerHamVFAt ħ hħ G₁ Y₁ ψ) (h₂ : IsSchrodingerHamVFAt ħ hħ G₂ Y₂ ψ) :
    schrodingerPoisson ħ hħ F (fun η ↦ G₁ η - G₂ η) ψ =
      schrodingerPoisson ħ hħ F G₁ ψ - schrodingerPoisson ħ hħ F G₂ ψ := by
  rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_sub_left hħ h₁ h₂ hF,
    ← schrodingerPoisson_neg_symm (F := F), ← schrodingerPoisson_neg_symm (F := F)]; ring

/-- Left Leibniz rule for `schrodingerPoisson`. -/
theorem schrodingerPoisson_mul_left {ħ : ℝ} (hħ : ħ ≠ 0) {F₁ F₂ G : 𝓢(ℝ, ℂ) → ℝ}
    {X₁ X₂ Y ψ : 𝓢(ℝ, ℂ)} (h₁ : IsSchrodingerHamVFAt ħ hħ F₁ X₁ ψ)
    (h₂ : IsSchrodingerHamVFAt ħ hħ F₂ X₂ ψ) (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    schrodingerPoisson ħ hħ (fun η ↦ F₁ η * F₂ η) G ψ =
      F₁ ψ * schrodingerPoisson ħ hħ F₂ G ψ + F₂ ψ * schrodingerPoisson ħ hħ F₁ G ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (h₁.mul hħ h₂) hG,
    schrodingerPoisson_eq_of_isHamVF hħ h₁ hG, schrodingerPoisson_eq_of_isHamVF hħ h₂ hG,
    schrodingerSymplecticForm_add_left, schrodingerSymplecticForm_smul_left,
    schrodingerSymplecticForm_smul_left]

/-- Right Leibniz rule for `schrodingerPoisson`. -/
theorem schrodingerPoisson_mul_right {ħ : ℝ} (hħ : ħ ≠ 0) {F G₁ G₂ : 𝓢(ℝ, ℂ) → ℝ}
    {X Y₁ Y₂ ψ : 𝓢(ℝ, ℂ)} (hF : IsSchrodingerHamVFAt ħ hħ F X ψ)
    (h₁ : IsSchrodingerHamVFAt ħ hħ G₁ Y₁ ψ) (h₂ : IsSchrodingerHamVFAt ħ hħ G₂ Y₂ ψ) :
    schrodingerPoisson ħ hħ F (fun η ↦ G₁ η * G₂ η) ψ =
      G₁ ψ * schrodingerPoisson ħ hħ F G₂ ψ + G₂ ψ * schrodingerPoisson ħ hħ F G₁ ψ := by
  rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_mul_left hħ h₁ h₂ hF, neg_add,
    ← mul_neg, ← mul_neg, schrodingerPoisson_neg_symm, schrodingerPoisson_neg_symm]

/-- Left chain rule for `schrodingerPoisson`. -/
theorem schrodingerPoisson_comp_left {ħ : ℝ} (hħ : ħ ≠ 0) {g : ℝ → ℝ} {g' : ℝ}
    {F G : 𝓢(ℝ, ℂ) → ℝ} {X Y ψ : 𝓢(ℝ, ℂ)} (hg : HasDerivAt g g' (F ψ))
    (hF : IsSchrodingerHamVFAt ħ hħ F X ψ) (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    schrodingerPoisson ħ hħ (fun η ↦ g (F η)) G ψ = g' * schrodingerPoisson ħ hħ F G ψ := by
  rw [schrodingerPoisson_eq_of_isHamVF hħ (hF.comp_real hħ hg) hG,
    schrodingerPoisson_eq_of_isHamVF hħ hF hG, schrodingerSymplecticForm_smul_left]

/-- Right chain rule for `schrodingerPoisson`. -/
theorem schrodingerPoisson_comp_right {ħ : ℝ} (hħ : ħ ≠ 0) {g : ℝ → ℝ} {g' : ℝ}
    {F G : 𝓢(ℝ, ℂ) → ℝ} {X Y ψ : 𝓢(ℝ, ℂ)} (hg : HasDerivAt g g' (G ψ))
    (hF : IsSchrodingerHamVFAt ħ hħ F X ψ) (hG : IsSchrodingerHamVFAt ħ hħ G Y ψ) :
    schrodingerPoisson ħ hħ F (fun η ↦ g (G η)) ψ = g' * schrodingerPoisson ħ hħ F G ψ := by
  rw [← schrodingerPoisson_neg_symm, schrodingerPoisson_comp_left hħ hg hG hF, ← mul_neg,
    schrodingerPoisson_neg_symm]

/-! ### 3. Operator Integral Identities, Erratum 4 (`L820`), and Field Hamiltonian Flow -/

/-- Quadratic momentum expectation equals `(-ħ^2 ∫ conj(ψ) ∂_x^2 ψ).re`. -/
theorem expP2_eq_neg_hbar_sq_integral (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    expP2 ħ ψ =
      (-(ħ : ℂ) ^ 2 * ∫ x : ℝ, starRingEnd ℂ (ψ x) * deriv (deriv ψ) x).re := by
  have hibp := conj_ibp ψ (SchwartzMap.derivCLM ℂ ℂ ψ)
  have hnd : Integrable (fun x : ℝ ↦ ‖deriv ψ x‖ ^ 2) :=
    (schwartz_normSq_int (SchwartzMap.derivCLM ℂ ℂ ψ)).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply ℂ ψ x])
  have hre : (∫ x : ℝ, starRingEnd ℂ (deriv ψ x) * deriv ψ x) =
      ((∫ x : ℝ, ‖deriv ψ x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [conj_mul_self_real]
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hnd
  have hd : (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * deriv (deriv ψ) x) =
      fun x : ℝ ↦ starRingEnd ℂ (ψ x) * deriv (SchwartzMap.derivCLM ℂ ℂ ψ) x := by
    rw [show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from funext (SchwartzMap.derivCLM_apply ℂ ψ)]
  have hd_left : (fun x : ℝ ↦ starRingEnd ℂ (deriv ψ x) * (SchwartzMap.derivCLM ℂ ℂ ψ) x) =
      fun x : ℝ ↦ starRingEnd ℂ (deriv ψ x) * deriv ψ x :=
    funext fun x ↦ by rw [SchwartzMap.derivCLM_apply ℂ ψ x]
  rw [hd_left] at hibp
  have hibp' : ∫ x : ℝ, starRingEnd ℂ (ψ x) * deriv (SchwartzMap.derivCLM ℂ ℂ ψ) x =
      -∫ x : ℝ, starRingEnd ℂ (deriv ψ x) * deriv ψ x := by
    rw [hibp, neg_neg]
  rw [hd, hibp', hre, expP2_apply]
  rw [show -((ħ : ℂ) ^ 2) * -((∫ x : ℝ, ‖deriv ψ x‖ ^ 2 : ℝ) : ℂ) =
      ((ħ ^ 2 * ∫ x : ℝ, ‖deriv ψ x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

/-- Symmetrized dilation expectation matches `(-i ħ / 2) ∫ conj(ψ) (x ∂_x ψ + ∂_x (x ψ))`. -/
theorem expD_eq_symmetrized_integral (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    expD ħ ψ = ((-Complex.I * (ħ : ℂ) / 2) *
      ∫ x : ℝ, starRingEnd ℂ (ψ x) *
        ((x : ℂ) * deriv ψ x + deriv (fun y : ℝ ↦ (y : ℂ) * ψ y) x)).re := by
  rw [expD_apply]; congr 2
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hd : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * ψ y) (1 * ψ x + (x : ℂ) * deriv ψ x) x := by
    convert ((hasDerivAt_id' x).ofReal_comp).mul (ψ.hasDerivAt x) using 1
  rw [hd.deriv, one_mul]; ring

/-- Erratum 4 (`QuantumUncertainty-reboot.tex:820`): omitting the factor `1 / 2` in
`-i ħ ∫ ψ̄ (x ∂_x + ∂_x x) ψ` doubles the dilation expectation `expD ħ ψ` on a normalized
Gaussian wavepacket (`ħ = 1, q = 1, p = 1, α = 1, β = 0`). -/
theorem erratum_expD_integral_counterexample :
    let ψ := gaussianWavepacket 1 (gaussianNormFactor 1) 0 1 1 1 0 one_pos
    (-Complex.I * (1 : ℂ) *
        ∫ x : ℝ, starRingEnd ℂ (ψ x) *
          ((x : ℂ) * deriv ψ x + deriv (fun y : ℝ ↦ (y : ℂ) * ψ y) x)).re = 2 ∧
      expD 1 ψ = 1 ∧
      (-Complex.I * (1 : ℂ) *
        ∫ x : ℝ, starRingEnd ℂ (ψ x) *
          ((x : ℂ) * deriv ψ x + deriv (fun y : ℝ ↦ (y : ℂ) * ψ y) x)).re ≠ expD 1 ψ := by
  intro ψ
  have hexp : expD 1 ψ = 1 := by
    simpa [ψ] using expD_gaussianWavepacket one_ne_zero 0 1 1 one_pos 0
  have h2 : (-Complex.I * (1 : ℂ) *
      ∫ x : ℝ, starRingEnd ℂ (ψ x) *
        ((x : ℂ) * deriv ψ x + deriv (fun y : ℝ ↦ (y : ℂ) * ψ y) x)).re = 2 := by
    have hmul : -Complex.I * (1 : ℂ) *
        ∫ x : ℝ, starRingEnd ℂ (ψ x) *
          ((x : ℂ) * deriv ψ x + deriv (fun y : ℝ ↦ (y : ℂ) * ψ y) x) =
        ((2 : ℝ) : ℂ) * ((-Complex.I * ((1 : ℝ) : ℂ) / 2) *
          ∫ x : ℝ, starRingEnd ℂ (ψ x) *
            ((x : ℂ) * deriv ψ x + deriv (fun y : ℝ ↦ (y : ℂ) * ψ y) x)) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, ← expD_eq_symmetrized_integral, hexp]; norm_num
  exact ⟨h2, hexp, by rw [h2, hexp]; norm_num⟩

/-- Expression of the Schrödinger field Hamiltonian in terms of `expP2` and `expX2`. -/
theorem schrodingerFieldHam_eq_exp (ħ m ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerFieldHam ħ m ω_t ψ =
      expP2 ħ ψ / (2 * m) + (1 / 2 : ℝ) * m * ω_t ^ 2 * expX2 ψ := by
  rw [schrodingerFieldHam_apply, expP2_apply, expX2_apply]; ring

private lemma isSchrodingerHamVFAt_of_symm_bilin {ħ : ℝ} (hħ : ħ ≠ 0)
    (T₁ T₂ : 𝓢(ℝ, ℂ) →ₗ[ℝ] 𝓢(ℝ, ℂ)) (F : 𝓢(ℝ, ℂ) → ℝ) (X ψ : 𝓢(ℝ, ℂ))
    (hF : ∀ η : 𝓢(ℝ, ℂ), F η = ∫ x : ℝ, (starRingEnd ℂ (T₁ η x) * T₂ η x).re)
    (hsym : ∀ a b : 𝓢(ℝ, ℂ),
      ∫ x : ℝ, (starRingEnd ℂ (T₁ a x) * T₂ b x).re =
        ∫ x : ℝ, (starRingEnd ℂ (T₁ b x) * T₂ a x).re)
    (hΩ : ∀ φ : 𝓢(ℝ, ℂ), 2 * ∫ x : ℝ, (starRingEnd ℂ (T₁ φ x) * T₂ ψ x).re =
      schrodingerSymplecticForm ħ hħ X φ) :
    IsSchrodingerHamVFAt ħ hħ F X ψ := by
  intro φ
  have hint (a b : 𝓢(ℝ, ℂ)) : Integrable (fun x : ℝ ↦ (starRingEnd ℂ (T₁ a x) * T₂ b x).re) := by
    simpa only [RCLike.re_to_complex] using (conj_schwartz_int (T₁ a) (T₂ b)).re
  have heq : (fun ε : ℝ ↦ F (ψ + ε • φ)) = fun ε : ℝ ↦
      F ψ + ε * schrodingerSymplecticForm ħ hħ X φ + ε ^ 2 * F φ := by
    ext ε; rw [hF (ψ + ε • φ), hF ψ, hF φ]
    have hpt (x : ℝ) : (starRingEnd ℂ (T₁ (ψ + ε • φ) x) * T₂ (ψ + ε • φ) x).re =
        (starRingEnd ℂ (T₁ ψ x) * T₂ ψ x).re +
        ε * ((starRingEnd ℂ (T₁ ψ x) * T₂ φ x).re + (starRingEnd ℂ (T₁ φ x) * T₂ ψ x).re) +
        ε ^ 2 * (starRingEnd ℂ (T₁ φ x) * T₂ φ x).re := by
      have h1 : T₁ (ψ + ε • φ) x = T₁ ψ x + (ε : ℂ) * T₁ φ x := by
        rw [map_add, map_smul]; rfl
      have h2 : T₂ (ψ + ε • φ) x = T₂ ψ x + (ε : ℂ) * T₂ φ x := by
        rw [map_add, map_smul]; rfl
      rw [h1, h2, map_add, map_mul, Complex.conj_ofReal]
      have hid : (starRingEnd ℂ (T₁ ψ x) + (ε : ℂ) * starRingEnd ℂ (T₁ φ x)) *
          (T₂ ψ x + (ε : ℂ) * T₂ φ x) =
          (starRingEnd ℂ (T₁ ψ x) * T₂ ψ x) +
          (ε : ℂ) * (starRingEnd ℂ (T₁ ψ x) * T₂ φ x + starRingEnd ℂ (T₁ φ x) * T₂ ψ x) +
          ((ε ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (T₁ φ x) * T₂ φ x) := by push_cast; ring
      rw [hid, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.add_re]
    simp_rw [hpt]
    rw [integral_add ((hint ψ ψ).fun_add (((hint ψ φ).fun_add (hint φ ψ)).const_mul _))
        ((hint φ φ).const_mul _),
      integral_add (hint ψ ψ) (((hint ψ φ).fun_add (hint φ ψ)).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_add (hint ψ φ) (hint φ ψ), hsym ψ φ, ← two_mul, hΩ φ]
  rw [heq]
  have hd : HasDerivAt (fun ε : ℝ ↦
      F ψ + ε * schrodingerSymplecticForm ħ hħ X φ + ε ^ 2 * F φ)
      (0 + 1 * schrodingerSymplecticForm ħ hħ X φ +
        (2 * (0 : ℝ) ^ 1) * F φ) 0 :=
    ((hasDerivAt_const (0 : ℝ) (F ψ)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const _)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
  simpa using hd

private noncomputable def mulL (f : ℝ → ℂ) (_hf : Function.HasTemperateGrowth f) :
    𝓢(ℝ, ℂ) →ₗ[ℝ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ f).toLinearMap.restrictScalars ℝ

private noncomputable def derivL : 𝓢(ℝ, ℂ) →ₗ[ℝ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.derivCLM ℂ ℂ).toLinearMap.restrictScalars ℝ

private lemma mulL_apply {f : ℝ → ℂ} (hf : Function.HasTemperateGrowth f) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    mulL f hf ψ x = f x * ψ x := SchwartzMap.smulLeftCLM_apply_apply hf ψ x

private lemma derivL_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : derivL ψ x = deriv ψ x :=
  SchwartzMap.derivCLM_apply ℂ ψ x

/-- Hamiltonian vector field of `normSqIntegral` at `ψ` is `-(i / ħ) • ψ`. -/
theorem isSchrodingerHamVFAt_normSqIntegral {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    IsSchrodingerHamVFAt ħ hħ normSqIntegral ((-(Complex.I / (ħ : ℂ))) • ψ) ψ := by
  refine isSchrodingerHamVFAt_of_symm_bilin hħ LinearMap.id LinearMap.id normSqIntegral _ ψ
    (fun η ↦ by simp only [normSqIntegral_apply, LinearMap.id_apply, conj_mul_self_real,
      Complex.ofReal_re])
    (fun a b ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [LinearMap.id_apply]
      rw [← Complex.conj_re (starRingEnd ℂ (a x) * b x), map_mul, Complex.conj_conj, mul_comm]))
    (fun φ ↦ ?_)
  rw [schrodingerSymplecticForm_eq_re]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [LinearMap.id_apply]
  change (starRingEnd ℂ (φ x) * ψ x).re =
    (Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) * (-(Complex.I / (ħ : ℂ)) * ψ x)).re
  have hid : Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) * (-(Complex.I / (ħ : ℂ)) * ψ x) =
      starRingEnd ℂ (φ x) * ψ x := by
    calc Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) * (-(Complex.I / (ħ : ℂ)) * ψ x)
        = -(Complex.I * Complex.I) * ((ħ : ℂ) / (ħ : ℂ)) * (starRingEnd ℂ (φ x) * ψ x) := by
          ring
      _ = starRingEnd ℂ (φ x) * ψ x := by
          rw [Complex.I_mul_I, div_self (Complex.ofReal_ne_zero.mpr hħ)]; ring
  rw [hid]

/-- Hamiltonian vector field of `expX` at `ψ` is `-(i / ħ) • (x ψ)`. -/
theorem isSchrodingerHamVFAt_expX {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    IsSchrodingerHamVFAt ħ hħ expX
      ((-(Complex.I / (ħ : ℂ))) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) ψ) ψ := by
  refine isSchrodingerHamVFAt_of_symm_bilin hħ LinearMap.id (mulL _ xMul_tg) expX _ ψ
    (fun η ↦ by
      rw [expX_apply]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [LinearMap.id_apply]; rw [mulL_apply xMul_tg η x, mul_left_comm,
        conj_mul_self_real, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm])
    (fun a b ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [LinearMap.id_apply]; rw [mulL_apply xMul_tg b x, mulL_apply xMul_tg a x]
      rw [← Complex.conj_re (starRingEnd ℂ (a x) * ((x : ℂ) * b x)), map_mul, map_mul,
        Complex.conj_conj, Complex.conj_ofReal]; congr 1; ring))
    (fun φ ↦ ?_)
  rw [schrodingerSymplecticForm_eq_re]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [LinearMap.id_apply]
  rw [mulL_apply xMul_tg ψ x]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply xMul_tg, smul_eq_mul]
  have hid : Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) * (-(Complex.I / (ħ : ℂ)) *
      ((x : ℂ) * ψ x)) = starRingEnd ℂ (φ x) * ((x : ℂ) * ψ x) := by
    calc Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) *
          (-(Complex.I / (ħ : ℂ)) * ((x : ℂ) * ψ x))
        = -(Complex.I * Complex.I) * ((ħ : ℂ) / (ħ : ℂ)) *
            (starRingEnd ℂ (φ x) * ((x : ℂ) * ψ x)) := by ring
      _ = starRingEnd ℂ (φ x) * ((x : ℂ) * ψ x) := by
          rw [Complex.I_mul_I, div_self (Complex.ofReal_ne_zero.mpr hħ)]; ring
  rw [hid]

/-- Hamiltonian vector field of `expX2` at `ψ` is `-(i / ħ) • (x^2 ψ)`. -/
theorem isSchrodingerHamVFAt_expX2 {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    IsSchrodingerHamVFAt ħ hħ expX2
      ((-(Complex.I / (ħ : ℂ))) • SchwartzMap.smulLeftCLM ℂ
        (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) ψ) ψ := by
  refine isSchrodingerHamVFAt_of_symm_bilin hħ LinearMap.id (mulL _ xSq_tg) expX2 _ ψ
    (fun η ↦ by
      rw [expX2_apply]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [LinearMap.id_apply]; rw [mulL_apply xSq_tg η x, mul_left_comm,
        conj_mul_self_real, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm])
    (fun a b ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [LinearMap.id_apply]; rw [mulL_apply xSq_tg b x, mulL_apply xSq_tg a x]
      rw [← Complex.conj_re (starRingEnd ℂ (a x) * (((x ^ 2 : ℝ) : ℂ) * b x)), map_mul, map_mul,
        Complex.conj_conj, Complex.conj_ofReal]; congr 1; ring))
    (fun φ ↦ ?_)
  rw [schrodingerSymplecticForm_eq_re]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [LinearMap.id_apply]
  rw [mulL_apply xSq_tg ψ x]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply xSq_tg, smul_eq_mul]
  have hid : Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) * (-(Complex.I / (ħ : ℂ)) *
      (((x ^ 2 : ℝ) : ℂ) * ψ x)) = starRingEnd ℂ (φ x) * (((x ^ 2 : ℝ) : ℂ) * ψ x) := by
    calc Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) *
          (-(Complex.I / (ħ : ℂ)) * (((x ^ 2 : ℝ) : ℂ) * ψ x))
        = -(Complex.I * Complex.I) * ((ħ : ℂ) / (ħ : ℂ)) *
            (starRingEnd ℂ (φ x) * (((x ^ 2 : ℝ) : ℂ) * ψ x)) := by ring
      _ = starRingEnd ℂ (φ x) * (((x ^ 2 : ℝ) : ℂ) * ψ x) := by
          rw [Complex.I_mul_I, div_self (Complex.ofReal_ne_zero.mpr hħ)]; ring
  rw [hid]

/-- Hamiltonian vector field of `expP ħ` at `ψ` is `-∂_x ψ`. -/
theorem isSchrodingerHamVFAt_expP {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    IsSchrodingerHamVFAt ħ hħ (expP ħ) (-SchwartzMap.derivCLM ℂ ℂ ψ) ψ := by
  let T₂ : 𝓢(ℝ, ℂ) →ₗ[ℝ] 𝓢(ℝ, ℂ) := (-Complex.I * (ħ : ℂ)) • derivL
  refine isSchrodingerHamVFAt_of_symm_bilin hħ LinearMap.id T₂ (expP ħ) _ ψ
    (fun η ↦ by
      have hi : Integrable (fun x : ℝ ↦ starRingEnd ℂ (η x) * deriv η x) :=
        (conj_schwartz_int η (SchwartzMap.derivCLM ℂ ℂ η)).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply ℂ η x])
      rw [expP_apply, integral_re_mul_const _ hi]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [LinearMap.id_apply, T₂, LinearMap.smul_apply]
      rw [smul_apply, smul_eq_mul, derivL_apply]; congr 1; ring)
    (fun a b ↦ by
      have ha_int : Integrable (fun x : ℝ ↦ starRingEnd ℂ (a x) * deriv b x) :=
        (conj_schwartz_int a (SchwartzMap.derivCLM ℂ ℂ b)).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply ℂ b x])
      have hb_int : Integrable (fun x : ℝ ↦ starRingEnd ℂ (deriv a x) * b x) :=
        (conj_schwartz_int (SchwartzMap.derivCLM ℂ ℂ a) b).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply ℂ a x])
      have hba_int : Integrable (fun x : ℝ ↦ starRingEnd ℂ (b x) * deriv a x) :=
        (conj_schwartz_int b (SchwartzMap.derivCLM ℂ ℂ a)).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply ℂ a x])
      have hibp' : -Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (a x) * deriv b x =
          Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (deriv a x) * b x := by
        calc -Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (a x) * deriv b x
            = Complex.I * (ħ : ℂ) * (-∫ x : ℝ, starRingEnd ℂ (a x) * deriv b x) := by ring
          _ = Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (deriv a x) * b x := by
            rw [← conj_ibp a b]
      have hlhs : ∫ x : ℝ, (starRingEnd ℂ (a x) * T₂ b x).re =
          (-Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (a x) * deriv b x).re := by
        rw [integral_re_mul_const _ ha_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [T₂, LinearMap.smul_apply]
        rw [smul_apply, smul_eq_mul, derivL_apply]; congr 1; ring
      have hrhs : ∫ x : ℝ, (starRingEnd ℂ (b x) * T₂ a x).re =
          (-Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (b x) * deriv a x).re := by
        rw [integral_re_mul_const _ hba_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [T₂, LinearMap.smul_apply]
        rw [smul_apply, smul_eq_mul, derivL_apply]; congr 1; ring
      dsimp only [LinearMap.id_apply]
      rw [hlhs, hrhs, hibp', integral_re_mul_const _ hb_int, integral_re_mul_const _ hba_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Complex.conj_re (Complex.I * (ħ : ℂ) * (starRingEnd ℂ (deriv a x) * b x)),
        map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_mul, Complex.conj_conj]
      congr 1; ring)
    (fun φ ↦ by
      rw [schrodingerSymplecticForm_eq_re]; congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [LinearMap.id_apply, T₂, LinearMap.smul_apply]
      rw [smul_apply, smul_eq_mul, derivL_apply]
      change (starRingEnd ℂ (φ x) * ((-Complex.I * (ħ : ℂ)) * deriv ψ x)).re =
        (Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) * -(SchwartzMap.derivCLM ℂ ℂ ψ x)).re
      rw [SchwartzMap.derivCLM_apply ℂ ψ x]; congr 1; ring)

/-- Hamiltonian vector field of `expP2 ħ` at `ψ` is `(i ħ) • ∂_x^2 ψ`. -/
theorem isSchrodingerHamVFAt_expP2 {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    IsSchrodingerHamVFAt ħ hħ (expP2 ħ)
      ((Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ)) ψ := by
  let T : 𝓢(ℝ, ℂ) →ₗ[ℝ] 𝓢(ℝ, ℂ) := (ħ : ℂ) • derivL
  refine isSchrodingerHamVFAt_of_symm_bilin hħ T T (expP2 ħ) _ ψ
    (fun η ↦ by
      rw [expP2_apply, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [T, LinearMap.smul_apply]
      change ħ ^ 2 * ‖deriv η x‖ ^ 2 =
        (starRingEnd ℂ ((ħ : ℂ) * derivL η x) * ((ħ : ℂ) * derivL η x)).re
      rw [derivL_apply, conj_mul_self_real, Complex.ofReal_re, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs])
    (fun a b ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [T, LinearMap.smul_apply]
      change (starRingEnd ℂ ((ħ : ℂ) * derivL a x) * ((ħ : ℂ) * derivL b x)).re =
        (starRingEnd ℂ ((ħ : ℂ) * derivL b x) * ((ħ : ℂ) * derivL a x)).re
      rw [← Complex.conj_re (starRingEnd ℂ ((ħ : ℂ) * derivL a x) * ((ħ : ℂ) * derivL b x)),
        map_mul, Complex.conj_conj, mul_comm]))
    (fun φ ↦ by
      rw [schrodingerSymplecticForm_eq_re]
      have hibp := re_conj_ibp φ (SchwartzMap.derivCLM ℂ ℂ ψ)
      have h1 : (∫ x : ℝ, (starRingEnd ℂ (T φ x) * T ψ x).re) =
          ħ ^ 2 * ∫ x : ℝ, (starRingEnd ℂ (deriv φ x) * deriv ψ x).re := by
        rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [T, LinearMap.smul_apply]
        change (starRingEnd ℂ ((ħ : ℂ) * derivL φ x) * ((ħ : ℂ) * derivL ψ x)).re = _
        rw [derivL_apply, derivL_apply, map_mul, Complex.conj_ofReal,
          show (ħ : ℂ) * starRingEnd ℂ (deriv φ x) * ((ħ : ℂ) * deriv ψ x) =
            ((ħ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (deriv φ x) * deriv ψ x) by push_cast; ring,
          Complex.re_ofReal_mul]
      have h2 : (∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) *
          (Complex.I * (ħ : ℂ) * deriv (deriv ψ) x)).re) =
          -(ħ ^ 2) * ∫ x : ℝ, (starRingEnd ℂ (φ x) * deriv (deriv ψ) x).re := by
        rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have hm : Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) *
            (Complex.I * (ħ : ℂ) * deriv (deriv ψ) x) =
            ((-(ħ ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ (φ x) * deriv (deriv ψ) x) := by
          calc Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) *
                (Complex.I * (ħ : ℂ) * deriv (deriv ψ) x)
              = (Complex.I * Complex.I) * (ħ : ℂ) ^ 2 *
                  (starRingEnd ℂ (φ x) * deriv (deriv ψ) x) := by ring
            _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
        rw [hm, Complex.re_ofReal_mul]
      have hd : (fun x : ℝ ↦ (starRingEnd ℂ (φ x) * deriv (SchwartzMap.derivCLM ℂ ℂ ψ) x).re) =
          fun x : ℝ ↦ (starRingEnd ℂ (φ x) * deriv (deriv ψ) x).re := by
        rw [show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from
          funext (SchwartzMap.derivCLM_apply ℂ ψ)]
      have hl : (fun x : ℝ ↦ (starRingEnd ℂ (deriv φ x) * (SchwartzMap.derivCLM ℂ ℂ ψ) x).re) =
          fun x : ℝ ↦ (starRingEnd ℂ (deriv φ x) * deriv ψ x).re :=
        funext fun x ↦ by rw [SchwartzMap.derivCLM_apply ℂ ψ x]
      rw [hd, hl] at hibp
      have hrhs : (∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) *
          ((Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ
            (SchwartzMap.derivCLM ℂ ℂ ψ)) x).re) =
          ∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) *
            (Complex.I * (ħ : ℂ) * deriv (deriv ψ) x)).re := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
        change (Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) *
          ((Complex.I * (ħ : ℂ)) * (SchwartzMap.derivCLM ℂ ℂ
            (SchwartzMap.derivCLM ℂ ℂ ψ) x))).re = _
        rw [SchwartzMap.derivCLM_apply ℂ _ x,
          show ⇑(SchwartzMap.derivCLM ℂ ℂ ψ) = deriv ψ from
            funext (SchwartzMap.derivCLM_apply ℂ ψ)]
      rw [hrhs, h1, hibp, h2]; ring)

/-- Hamiltonian vector field of `expD ħ` at `ψ` is `-(x ∂_x ψ + (1 / 2) ψ)`. -/
theorem isSchrodingerHamVFAt_expD {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    IsSchrodingerHamVFAt ħ hħ (expD ħ)
      (-(SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) (SchwartzMap.derivCLM ℂ ℂ ψ) +
        (1 / 2 : ℝ) • ψ)) ψ := by
  let T₂ : 𝓢(ℝ, ℂ) →ₗ[ℝ] 𝓢(ℝ, ℂ) :=
    (-Complex.I * (ħ : ℂ) / 2) • ((2 : ℝ) • ((mulL _ xMul_tg).comp derivL) + LinearMap.id)
  have hT₂ (η : 𝓢(ℝ, ℂ)) (x : ℝ) :
      T₂ η x = (-Complex.I * (ħ : ℂ) / 2) * (2 * (x : ℂ) * deriv η x + η x) := by
    change (-Complex.I * (ħ : ℂ) / 2) *
      (((2 : ℝ) : ℂ) * mulL _ xMul_tg (derivL η) x + η x) = _
    rw [mulL_apply xMul_tg, derivL_apply]; push_cast; ring
  have hi_op (u v : 𝓢(ℝ, ℂ)) :
      Integrable (fun x : ℝ ↦ starRingEnd ℂ (u x) * (2 * (x : ℂ) * deriv v x + v x)) := by
    have heq : (fun x : ℝ ↦ starRingEnd ℂ (u x) * (2 * (x : ℂ) * deriv v x + v x)) = fun x : ℝ ↦
        (2 : ℂ) * ((x : ℂ) * (starRingEnd ℂ (u x) * deriv v x)) + starRingEnd ℂ (u x) * v x :=
      funext fun x ↦ by ring
    rw [heq]
    exact ((conj_x_deriv_int u v).const_mul (2 : ℂ)).fun_add (conj_schwartz_int u v)
  refine isSchrodingerHamVFAt_of_symm_bilin hħ LinearMap.id T₂ (expD ħ) _ ψ
    (fun η ↦ by
      rw [expD_apply, integral_re_mul_const _ (hi_op η η)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [LinearMap.id_apply]; rw [hT₂ η x]; congr 1; ring)
    (fun a b ↦ by
      have h_ibp := conj_ibp (xMulS a) b
      have heq1 : (fun x : ℝ ↦ starRingEnd ℂ (deriv (xMulS a) x) * b x) = fun x : ℝ ↦
          starRingEnd ℂ (a x) * b x + (x : ℂ) * (starRingEnd ℂ (deriv a x) * b x) :=
        funext fun x ↦ by rw [deriv_xMulS, map_add, map_mul, Complex.conj_ofReal]; ring
      have heq2 : (fun x : ℝ ↦ starRingEnd ℂ (xMulS a x) * deriv b x) = fun x : ℝ ↦
          (x : ℂ) * (starRingEnd ℂ (a x) * deriv b x) :=
        funext fun x ↦ by rw [xMulS_apply, map_mul, Complex.conj_ofReal]; ring
      let I0 : ℂ := ∫ x : ℝ, starRingEnd ℂ (a x) * b x
      let I1 : ℂ := ∫ x : ℝ, (x : ℂ) * (starRingEnd ℂ (deriv a x) * b x)
      let I2 : ℂ := ∫ x : ℝ, (x : ℂ) * (starRingEnd ℂ (a x) * deriv b x)
      rw [heq1, heq2, integral_add (conj_schwartz_int a b) (x_conj_deriv_int a b)] at h_ibp
      have h_ibp' : I0 + I1 = -I2 := h_ibp
      have hskew : (-Complex.I * (ħ : ℂ) / 2) *
          ∫ x : ℝ, starRingEnd ℂ (a x) * (2 * (x : ℂ) * deriv b x + b x) =
          (Complex.I * (ħ : ℂ) / 2) *
            ∫ x : ℝ, (2 * (x : ℂ) * starRingEnd ℂ (deriv a x) + starRingEnd ℂ (a x)) * b x := by
        have hs1 : ∫ x : ℝ, starRingEnd ℂ (a x) * (2 * (x : ℂ) * deriv b x + b x) =
            (2 : ℂ) * I2 + I0 := by
          rw [show (fun x : ℝ ↦ starRingEnd ℂ (a x) * (2 * (x : ℂ) * deriv b x + b x)) =
              fun x : ℝ ↦ (2 : ℂ) * ((x : ℂ) * (starRingEnd ℂ (a x) * deriv b x)) +
                starRingEnd ℂ (a x) * b x from funext fun x ↦ by ring,
            integral_add ((conj_x_deriv_int a b).const_mul (2 : ℂ)) (conj_schwartz_int a b),
            MeasureTheory.integral_const_mul]
        have hs2 : ∫ x : ℝ, (2 * (x : ℂ) * starRingEnd ℂ (deriv a x) + starRingEnd ℂ (a x)) * b x =
            (2 : ℂ) * I1 + I0 := by
          rw [show (fun x : ℝ ↦ (2 * (x : ℂ) * starRingEnd ℂ (deriv a x) +
                starRingEnd ℂ (a x)) * b x) = fun x : ℝ ↦
              (2 : ℂ) * ((x : ℂ) * (starRingEnd ℂ (deriv a x) * b x)) +
                starRingEnd ℂ (a x) * b x from funext fun x ↦ by ring,
            integral_add ((x_conj_deriv_int a b).const_mul (2 : ℂ)) (conj_schwartz_int a b),
            MeasureTheory.integral_const_mul]
        rw [hs1, hs2]
        linear_combination -(Complex.I * (ħ : ℂ)) * h_ibp'
      have hi3 : Integrable (fun x : ℝ ↦
          (2 * (x : ℂ) * starRingEnd ℂ (deriv a x) + starRingEnd ℂ (a x)) * b x) := by
        rw [show (fun x : ℝ ↦ (2 * (x : ℂ) * starRingEnd ℂ (deriv a x) +
              starRingEnd ℂ (a x)) * b x) = fun x : ℝ ↦
            (2 : ℂ) * ((x : ℂ) * (starRingEnd ℂ (deriv a x) * b x)) +
              starRingEnd ℂ (a x) * b x from funext fun x ↦ by ring]
        exact ((x_conj_deriv_int a b).const_mul (2 : ℂ)).fun_add (conj_schwartz_int a b)
      have hlhs : ∫ x : ℝ, (starRingEnd ℂ (a x) * T₂ b x).re =
          ((-Complex.I * (ħ : ℂ) / 2) *
            ∫ x : ℝ, starRingEnd ℂ (a x) * (2 * (x : ℂ) * deriv b x + b x)).re := by
        rw [integral_re_mul_const _ (hi_op a b)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [hT₂ b x]; congr 1; ring
      have hrhs : ∫ x : ℝ, (starRingEnd ℂ (b x) * T₂ a x).re =
          ((-Complex.I * (ħ : ℂ) / 2) *
            ∫ x : ℝ, starRingEnd ℂ (b x) * (2 * (x : ℂ) * deriv a x + a x)).re := by
        rw [integral_re_mul_const _ (hi_op b a)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [hT₂ a x]; congr 1; ring
      dsimp only [LinearMap.id_apply]
      rw [hlhs, hrhs, hskew, integral_re_mul_const _ hi3, integral_re_mul_const _ (hi_op b a)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
      rw [← Complex.conj_re ((Complex.I * (ħ : ℂ) / 2) *
        ((2 * (x : ℂ) * starRingEnd ℂ (deriv a x) + starRingEnd ℂ (a x)) * b x))]
      simp only [map_div₀, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_conj, map_ofNat]
      congr 1; ring)
    (fun φ ↦ by
      rw [schrodingerSymplecticForm_eq_re]; congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [LinearMap.id_apply]; rw [hT₂ ψ x]
      change (starRingEnd ℂ (φ x) * ((-Complex.I * (ħ : ℂ) / 2) *
        (2 * (x : ℂ) * deriv ψ x + ψ x))).re =
        (Complex.I * (ħ : ℂ) * starRingEnd ℂ (φ x) *
          (-(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) (SchwartzMap.derivCLM ℂ ℂ ψ) x +
            ((1 / 2 : ℝ) : ℂ) * ψ x))).re
      rw [SchwartzMap.smulLeftCLM_apply_apply xMul_tg, SchwartzMap.derivCLM_apply ℂ ψ x,
        smul_eq_mul]
      congr 1; push_cast; ring)

/-- Hamiltonian vector field of `schrodingerFieldHam ħ m ω_t` at `ψ` is
`(i ħ / (2 m)) ∂_x^2 ψ - i ((1 / 2) m ω_t^2 / ħ) x^2 ψ`. -/
theorem isSchrodingerHamVFAt_schrodingerFieldHam {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    IsSchrodingerHamVFAt ħ hħ (schrodingerFieldHam ħ m ω_t)
      ((Complex.I * ((ħ : ℂ) / (2 * (m : ℂ)))) •
          SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) -
        (Complex.I * (((1 / 2 : ℝ) * m * ω_t ^ 2 / ħ : ℝ) : ℂ)) •
          SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) ψ) ψ := by
  have hham := ((isSchrodingerHamVFAt_expP2 hħ ψ).const_mul hħ (1 / (2 * m))).add hħ
    ((isSchrodingerHamVFAt_expX2 hħ ψ).const_mul hħ ((1 / 2 : ℝ) * m * ω_t ^ 2))
  have hfun : (fun η : 𝓢(ℝ, ℂ) ↦
      (1 / (2 * m) : ℝ) * expP2 ħ η + (1 / 2 : ℝ) * m * ω_t ^ 2 * expX2 η) =
      schrodingerFieldHam ħ m ω_t := funext fun η ↦ by
    rw [schrodingerFieldHam_eq_exp]; ring
  have hvec : (1 / (2 * m) : ℝ) • ((Complex.I * (ħ : ℂ)) •
        SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ)) +
      ((1 / 2 : ℝ) * m * ω_t ^ 2) • (-(Complex.I / (ħ : ℂ)) •
        SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) ψ) =
      (Complex.I * ((ħ : ℂ) / (2 * (m : ℂ)))) •
        SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ) -
      (Complex.I * (((1 / 2 : ℝ) * m * ω_t ^ 2 / ħ : ℝ) : ℂ)) •
        SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) ψ := by
    ext x
    change ((1 / (2 * m) : ℝ) : ℂ) * ((Complex.I * (ħ : ℂ)) *
        (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ)) x) +
      (((1 / 2 : ℝ) * m * ω_t ^ 2 : ℝ) : ℂ) * (-(Complex.I / (ħ : ℂ)) *
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ) x) =
      (Complex.I * ((ħ : ℂ) / (2 * (m : ℂ)))) *
        (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ)) x -
      (Complex.I * (((1 / 2 : ℝ) * m * ω_t ^ 2 / ħ : ℝ) : ℂ)) *
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) ψ) x
    push_cast; field_simp [hħ, hm]; ring
  rw [hfun, hvec] at hham
  exact hham

/-- A time-dependent Schwartz curve `ψ : ℝ → 𝓢(ℝ, ℂ)` with time-derivative curve
`ψ_dot : ℝ → 𝓢(ℝ, ℂ)` solves the 1D harmonic Schrödinger PDE on `I` if and only if `ψ_dot t`
equals the Hamiltonian vector field of `schrodingerFieldHam ħ m (ω t)` at `ψ t` for all `t ∈ I`.
-/
theorem isSchrodingerSolOn_iff_hamVF {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (ω : ℝ → ℝ)
    (ψ ψ_dot : ℝ → 𝓢(ℝ, ℂ)) (I : Set ℝ)
    (hderiv : ∀ t ∈ I, ∀ x : ℝ, HasDerivAt (fun s ↦ ψ s x) (ψ_dot t x) t) :
    IsSchrodingerSolOn ħ m ω (fun t x ↦ ψ t x) I ↔
      ∀ t ∈ I, ψ_dot t =
        schrodingerHamVF ħ hħ (schrodingerFieldHam ħ m (ω t)) (ψ t) := by
  rw [isSchrodingerSolOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hvf := schrodingerHamVF_eq hħ (isSchrodingerHamVFAt_schrodingerFieldHam hħ hm (ω t) (ψ t))
  rw [hvf]
  have hx_diff (x : ℝ) : DifferentiableAt ℝ (ψ t) x := (ψ t).differentiableAt
  have hdx_diff (x : ℝ) : DifferentiableAt ℝ (deriv (ψ t)) x := by
    rw [show deriv (ψ t) = ⇑(SchwartzMap.derivCLM ℂ ℂ (ψ t)) from
      funext (fun y ↦ (SchwartzMap.derivCLM_apply ℂ (ψ t) y).symm)]
    exact (SchwartzMap.derivCLM ℂ ℂ (ψ t)).differentiableAt
  have hX (x : ℝ) :
      ((Complex.I * ((ħ : ℂ) / (2 * (m : ℂ)))) •
          SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (ψ t)) -
        (Complex.I * (((1 / 2 : ℝ) * m * (ω t) ^ 2 / ħ : ℝ) : ℂ)) •
          SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) (ψ t)) x =
      (Complex.I * ((ħ : ℂ) / (2 * (m : ℂ)))) * deriv (deriv (ψ t)) x -
        (Complex.I * (((1 / 2 : ℝ) * m * (ω t) ^ 2 / ħ : ℝ) : ℂ)) *
          ((x ^ 2 : ℝ) : ℂ) * ψ t x := by
    change (Complex.I * ((ħ : ℂ) / (2 * (m : ℂ)))) *
        (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (ψ t)) x) -
      (Complex.I * (((1 / 2 : ℝ) * m * (ω t) ^ 2 / ħ : ℝ) : ℂ)) *
        (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) (ψ t) x) = _
    rw [SchwartzMap.derivCLM_apply ℂ _ x,
      show ⇑(SchwartzMap.derivCLM ℂ ℂ (ψ t)) = deriv (ψ t) from
        funext (SchwartzMap.derivCLM_apply ℂ (ψ t)),
      SchwartzMap.smulLeftCLM_apply_apply xSq_tg, smul_eq_mul]; push_cast; ring
  constructor
  · intro h; ext x; obtain ⟨_, _, _, hpde⟩ := h x
    rw [(hderiv t ht x).deriv] at hpde; rw [hX x]
    have hc : Complex.I * (ħ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ)
    apply mul_left_cancel₀ hc; rw [hpde]; push_cast
    calc -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv (ψ t)) x +
          1 / 2 * (m : ℂ) * (ω t : ℂ) ^ 2 * (x : ℂ) ^ 2 * ψ t x
        = Complex.I * Complex.I * ((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv (ψ t)) x -
            Complex.I * Complex.I * (1 / 2 * (m : ℂ) * (ω t : ℂ) ^ 2) * (x : ℂ) ^ 2 * ψ t x := by
          rw [Complex.I_mul_I]; ring
      _ = Complex.I * (ħ : ℂ) *
            (Complex.I * ((ħ : ℂ) / (2 * (m : ℂ))) * deriv (deriv (ψ t)) x -
              Complex.I * (1 / 2 * (m : ℂ) * (ω t : ℂ) ^ 2 / (ħ : ℂ)) * (x : ℂ) ^ 2 * ψ t x) := by
          field_simp [hħ, hm]
  · intro heq x
    have hx := DFunLike.congr_fun heq x
    rw [hX x] at hx
    refine ⟨(hderiv t ht x).differentiableAt, hx_diff x, hdx_diff x, ?_⟩
    rw [(hderiv t ht x).deriv, hx]; push_cast
    calc Complex.I * (ħ : ℂ) *
          (Complex.I * ((ħ : ℂ) / (2 * (m : ℂ))) * deriv (deriv (ψ t)) x -
            Complex.I * (1 / 2 * (m : ℂ) * (ω t : ℂ) ^ 2 / (ħ : ℂ)) * (x : ℂ) ^ 2 * ψ t x)
        = (Complex.I * Complex.I) * ((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv (ψ t)) x -
            (Complex.I * Complex.I) * (1 / 2 * (m : ℂ) * (ω t : ℂ) ^ 2 * ((ħ : ℂ) / (ħ : ℂ))) *
              (x : ℂ) ^ 2 * ψ t x := by ring
      _ = _ := by
          rw [Complex.I_mul_I, div_self (Complex.ofReal_ne_zero.mpr hħ)]; ring

/-! ### 4. Gaussian Effective Action, Boundary Term, and Erratum 3 (`L789-803`) -/

/-- On a normalized Gaussian wavepacket, `schrodingerFieldHam` equals `doubledEffHam`. -/
theorem schrodingerFieldHam_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (m ω_t γ q p : ℝ)
    {α : ℝ} (hα : 0 < α) (β : ℝ) :
    schrodingerFieldHam ħ m ω_t
        (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) =
      doubledEffHam ħ m ω_t ((q, p), (α, β)) := by
  rw [schrodingerFieldHam_eq_exp, expP2_gaussianWavepacket hħ, expX2_gaussianWavepacket,
    doubledEffHam_apply, classicalHarmonicHam_apply, effQuantumHam_apply]
  have h8 : ħ ^ 2 / (4 * α ^ 2) / (2 * m) = ħ ^ 2 / (8 * m * α ^ 2) := by
    rw [div_div]; ring_nf
  linear_combination h8

private lemma gaussian_time_coeff_deriv {ħ : ℝ} (hħ : ħ ≠ 0) {q p α β γ : ℝ → ℝ} {t : ℝ}
    (hα : ∀ s : ℝ, 0 < α s) (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t)
    (hαd : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (x : ℝ) :
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s) (hα s)
    let y : ℝ := x - q t
    let dA : ℂ := ((-deriv α t / (2 * (α t) ^ 3) : ℝ) : ℂ) -
      Complex.I * (((deriv β t * α t - β t * deriv α t) / (2 * ħ * (α t) ^ 2) : ℝ) : ℂ)
    let coeff : ℂ := ((-deriv α t / (2 * α t) : ℝ) : ℂ) + Complex.I * ((deriv γ t : ℝ) : ℂ) +
      Complex.I * (((y : ℂ) + (q t : ℂ)) * ((deriv p t : ℝ) : ℂ) / (ħ : ℂ)) -
      dA * (y : ℂ) ^ 2 + 2 * gaussianWidthA ħ (α t) (β t) * ((deriv q t : ℝ) : ℂ) * (y : ℂ)
    HasDerivAt (fun s ↦ ψ s x) (coeff * ψ t x) t := by
  intro ψ y dA coeff
  have hu : 0 < α t * Real.sqrt (2 * Real.pi) :=
    mul_pos (hα t) (Real.sqrt_pos.mpr (by positivity))
  have hdN : HasDerivAt (fun s ↦ gaussianNormFactor (α s))
      (-(deriv α t / (2 * α t)) * gaussianNormFactor (α t)) t := by
    rw [show (fun s ↦ gaussianNormFactor (α s)) = fun s ↦ (Real.sqrt (α s * Real.sqrt
        (2 * Real.pi)))⁻¹ from funext fun s ↦ by rw [gaussianNormFactor_apply, one_div]]
    refine (((Real.hasDerivAt_sqrt hu.ne').comp t (hαd.hasDerivAt.mul_const _)).inv
      (Real.sqrt_ne_zero'.mpr hu)).congr_deriv ?_
    dsimp only [Function.comp_def]; rw [gaussianNormFactor_apply, Real.sq_sqrt hu.le]
    field_simp [(hα t).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      Real.sqrt_ne_zero'.mpr hu]
  have hdA_re : HasDerivAt (fun s ↦ 1 / (4 * (α s) ^ 2))
      (-deriv α t / (2 * (α t) ^ 3)) t := by
    rw [show (fun s ↦ 1 / (4 * (α s) ^ 2)) = fun s ↦ (4 * (α s) ^ 2)⁻¹ by ext s; rw [one_div]]
    have hd4 : HasDerivAt (fun s ↦ 4 * (α s) ^ 2) (8 * α t * deriv α t) t :=
      ((hαd.hasDerivAt.fun_pow 2).const_mul 4).congr_deriv (by simp [Nat.cast_ofNat]; ring)
    exact (hd4.inv (by have := hα t; positivity)).congr_deriv (by field_simp [(hα t).ne']; ring)
  have hdA_im : HasDerivAt (fun s ↦ β s / (2 * ħ * α s))
      ((deriv β t * α t - β t * deriv α t) / (2 * ħ * (α t) ^ 2)) t :=
    (hβ.hasDerivAt.div (hαd.hasDerivAt.const_mul (2 * ħ))
      (mul_ne_zero (mul_ne_zero two_ne_zero hħ) (hα t).ne')).congr_deriv
        (by field_simp [hħ, (hα t).ne'])
  have hdA : HasDerivAt (fun s ↦ gaussianWidthA ħ (α s) (β s)) dA t := by
    rw [show (fun s ↦ gaussianWidthA ħ (α s) (β s)) = fun s ↦ ((1 / (4 * (α s) ^ 2) : ℝ) : ℂ) -
        Complex.I * ((β s / (2 * ħ * α s) : ℝ) : ℂ) from funext fun s ↦ by
      rw [gaussianWidthA_def]; push_cast; field_simp [hħ, (hα s).ne']; ring]
    exact hdA_re.ofReal_comp.sub (hdA_im.ofReal_comp.const_mul Complex.I)
  have hdq : HasDerivAt (fun s ↦ ((x : ℂ) - (q s : ℂ)) ^ 2)
      (-2 * ((deriv q t : ℝ) : ℂ) * ((x : ℂ) - (q t : ℂ))) t :=
    (((hasDerivAt_const t (x : ℂ)).sub hq.hasDerivAt.ofReal_comp).pow 2).congr_deriv
      (by simp only [Pi.sub_apply]; push_cast; ring)
  have hexp_t : HasDerivAt
      (fun s ↦ Complex.exp (-gaussianWidthA ħ (α s) (β s) * ((x : ℂ) - (q s : ℂ)) ^ 2))
      ((-dA * ((x : ℂ) - (q t : ℂ)) ^ 2 -
        gaussianWidthA ħ (α t) (β t) * (-2 * ((deriv q t : ℝ) : ℂ) * ((x : ℂ) - (q t : ℂ)))) *
        Complex.exp (-gaussianWidthA ħ (α t) (β t) * ((x : ℂ) - (q t : ℂ)) ^ 2)) t := by
    refine ((hdA.neg.mul hdq).cexp).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.mul_apply]; ring
  have hfun : (fun s ↦ ψ s x) = fun s ↦ (gaussianNormFactor (α s) : ℂ) *
      Complex.exp (Complex.I * (γ s : ℂ)) *
      Complex.exp (Complex.I * ((x : ℂ) * (p s : ℂ) / (ħ : ℂ))) *
      Complex.exp (-gaussianWidthA ħ (α s) (β s) * ((x : ℂ) - (q s : ℂ)) ^ 2) :=
    funext fun s ↦ by rw [gaussianWavepacket_apply]
  rw [hfun]
  refine ((((hdN.ofReal_comp.mul (hγ.hasDerivAt.ofReal_comp.const_mul Complex.I).cexp).mul
    (((hp.hasDerivAt.ofReal_comp.const_mul (x : ℂ)).div_const (ħ : ℂ)).const_mul
      Complex.I).cexp).mul hexp_t)).congr_deriv ?_
  dsimp only [Pi.mul_apply, coeff, y, dA, ψ]
  rw [gaussianWavepacket_apply]; push_cast; ring

/-- Exact Lagrangian reduction along a time-dependent Gaussian wavepacket:
`L_field[ψ_G, ∂_t ψ_G] = p q̇ + β α̇ - H_eff((q, p), (α, β)) - d/dt (p q + (1 / 2) α β + ħ γ)`.
-/
theorem schrodingerFieldLag_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (m : ℝ) {ω q p α β γ : ℝ → ℝ}
    {t : ℝ} (hα : ∀ s : ℝ, 0 < α s) (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t)
    (hαd : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t) :
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s) (hα s)
    schrodingerFieldLag ħ m (ω t) (ψ t) (fun x ↦ deriv (fun s ↦ ψ s x) t) =
      p t * deriv q t + β t * deriv α t - doubledEffHam ħ m (ω t) ((q t, p t), (α t, β t)) -
        deriv (fun s ↦ p s * q s + (1 / 2 : ℝ) * α s * β s + ħ * γ s) t := by
  intro ψ
  let c₀ : ℝ := -ħ * deriv γ t - q t * deriv p t
  let c₁ : ℝ := -deriv p t + (β t / α t) * deriv q t
  let c₂ : ℝ := -((deriv β t * α t - β t * deriv α t) / (2 * α t ^ 2))
  let im₀ : ℝ := -ħ * deriv α t / (2 * α t)
  let im₁ : ℝ := ħ * deriv q t / (2 * α t ^ 2)
  let im₂ : ℝ := ħ * deriv α t / (2 * α t ^ 3)
  have hpt (x : ℝ) : (Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) *
      deriv (fun s ↦ ψ s x) t).re = (c₀ + c₁ * (x - q t) + c₂ * (x - q t) ^ 2) *
        ‖ψ t x‖ ^ 2 := by
    let dA : ℂ := ((-deriv α t / (2 * (α t) ^ 3) : ℝ) : ℂ) -
      Complex.I * (((deriv β t * α t - β t * deriv α t) / (2 * ħ * (α t) ^ 2) : ℝ) : ℂ)
    let coeff : ℂ := ((-deriv α t / (2 * α t) : ℝ) : ℂ) + Complex.I * ((deriv γ t : ℝ) : ℂ) +
      Complex.I * ((((x - q t : ℝ) : ℂ) + (q t : ℂ)) * ((deriv p t : ℝ) : ℂ) / (ħ : ℂ)) -
      dA * ((x - q t : ℝ) : ℂ) ^ 2 +
      2 * gaussianWidthA ħ (α t) (β t) * ((deriv q t : ℝ) : ℂ) * ((x - q t : ℝ) : ℂ)
    have hd : HasDerivAt (fun s ↦ ψ s x) (coeff * ψ t x) t :=
      gaussian_time_coeff_deriv hħ hα hq hp hαd hβ hγ x
    rw [hd.deriv, show Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) * (coeff * ψ t x) =
        (Complex.I * (ħ : ℂ) * coeff) * (starRingEnd ℂ (ψ t x) * ψ t x) by ring,
      conj_mul_self_real, Complex.re_mul_ofReal]
    congr 1
    have hsplit : Complex.I * (ħ : ℂ) * coeff =
        ((c₀ + c₁ * (x - q t) + c₂ * (x - q t) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((im₀ + im₁ * (x - q t) + im₂ * (x - q t) ^ 2 : ℝ) : ℂ) := by
      dsimp only [coeff, dA]; rw [gaussianWidthA_def]
      dsimp only [c₀, c₁, c₂, im₀, im₁, im₂]
      push_cast; field_simp [hħ, (hα t).ne']; ring_nf; rw [Complex.I_sq]; ring
    rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  let a₀ : ℝ := c₀ - c₁ * q t + c₂ * q t ^ 2
  let a₁ : ℝ := c₁ - 2 * c₂ * q t
  let a₂ : ℝ := c₂
  have hpoly (x : ℝ) : (c₀ + c₁ * (x - q t) + c₂ * (x - q t) ^ 2) * ‖ψ t x‖ ^ 2 =
      a₀ * ‖ψ t x‖ ^ 2 + a₁ * (x * ‖ψ t x‖ ^ 2) + a₂ * (x ^ 2 * ‖ψ t x‖ ^ 2) := by
    dsimp only [a₀, a₁, a₂]; ring
  have hi0 := (schwartz_normSq_int (ψ t)).const_mul a₀
  have hi1 := (xMul_normSq_int (ψ t)).const_mul a₁
  have hi2 := (xSq_normSq_int (ψ t)).const_mul a₂
  have hkin : (∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) *
      deriv (fun s ↦ ψ s x) t).re) = c₀ + c₂ * α t ^ 2 := by
    simp_rw [hpt, hpoly]
    rw [integral_add (hi0.fun_add hi1) hi2, integral_add hi0 hi1,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, ← normSqIntegral_apply, ← expX_apply, ← expX2_apply,
      normSqIntegral_gaussianWavepacket_normalized, expX_gaussianWavepacket,
      expX2_gaussianWavepacket]
    dsimp only [a₀, a₁, a₂]; ring
  have hdB : HasDerivAt (fun s ↦ p s * q s + (1 / 2 : ℝ) * α s * β s + ħ * γ s)
      (deriv p t * q t + p t * deriv q t + (1 / 2 : ℝ) * (deriv α t * β t + α t * deriv β t) +
        ħ * deriv γ t) t := by
    refine (((hp.hasDerivAt.mul hq.hasDerivAt).fun_add
      (((hαd.hasDerivAt.const_mul (1 / 2 : ℝ)).mul hβ.hasDerivAt))).fun_add
      (hγ.hasDerivAt.const_mul ħ)).congr_deriv (by ring)
  rw [schrodingerFieldLag_apply, hkin, schrodingerFieldHam_gaussianWavepacket hħ, hdB.deriv]
  dsimp only [c₀, c₂]; field_simp [(hα t).ne']; ring

/-- Along a normalized Gaussian wavepacket trajectory, the imaginary part of the complex kinetic
integral `∫ x, i ħ conj(ψ) ∂_t ψ` vanishes identically, so the complex kinetic action term
(`QuantumUncertainty-reboot.tex:770`) equals its real part in `schrodingerFieldLag`. -/
theorem complex_kinetic_integral_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0)
    {q p α β γ : ℝ → ℝ} {t : ℝ} (hα : ∀ s : ℝ, 0 < α s)
    (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t)
    (hαd : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t) :
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s) (hα s)
    (∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) *
        deriv (fun s ↦ ψ s x) t).im) = 0 := by
  intro ψ
  let c₀ : ℝ := -ħ * deriv γ t - q t * deriv p t
  let c₁ : ℝ := -deriv p t + (β t / α t) * deriv q t
  let c₂ : ℝ := -((deriv β t * α t - β t * deriv α t) / (2 * α t ^ 2))
  let im₀ : ℝ := -ħ * deriv α t / (2 * α t)
  let im₁ : ℝ := ħ * deriv q t / (2 * α t ^ 2)
  let im₂ : ℝ := ħ * deriv α t / (2 * α t ^ 3)
  have hpt (x : ℝ) : (Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) *
      deriv (fun s ↦ ψ s x) t).im = (im₀ + im₁ * (x - q t) + im₂ * (x - q t) ^ 2) *
        ‖ψ t x‖ ^ 2 := by
    let dA : ℂ := ((-deriv α t / (2 * (α t) ^ 3) : ℝ) : ℂ) -
      Complex.I * (((deriv β t * α t - β t * deriv α t) / (2 * ħ * (α t) ^ 2) : ℝ) : ℂ)
    let coeff : ℂ := ((-deriv α t / (2 * α t) : ℝ) : ℂ) + Complex.I * ((deriv γ t : ℝ) : ℂ) +
      Complex.I * ((((x - q t : ℝ) : ℂ) + (q t : ℂ)) * ((deriv p t : ℝ) : ℂ) / (ħ : ℂ)) -
      dA * ((x - q t : ℝ) : ℂ) ^ 2 +
      2 * gaussianWidthA ħ (α t) (β t) * ((deriv q t : ℝ) : ℂ) * ((x - q t : ℝ) : ℂ)
    have hd : HasDerivAt (fun s ↦ ψ s x) (coeff * ψ t x) t :=
      gaussian_time_coeff_deriv hħ hα hq hp hαd hβ hγ x
    rw [hd.deriv, show Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) * (coeff * ψ t x) =
        (Complex.I * (ħ : ℂ) * coeff) * (starRingEnd ℂ (ψ t x) * ψ t x) by ring,
      conj_mul_self_real, Complex.im_mul_ofReal]
    congr 1
    have hsplit : Complex.I * (ħ : ℂ) * coeff =
        ((c₀ + c₁ * (x - q t) + c₂ * (x - q t) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((im₀ + im₁ * (x - q t) + im₂ * (x - q t) ^ 2 : ℝ) : ℂ) := by
      dsimp only [coeff, dA]; rw [gaussianWidthA_def]
      dsimp only [c₀, c₁, c₂, im₀, im₁, im₂]
      push_cast; field_simp [hħ, (hα t).ne']; ring_nf; rw [Complex.I_sq]; ring
    rw [hsplit, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  let b₀ : ℝ := im₀ - im₁ * q t + im₂ * q t ^ 2
  let b₁ : ℝ := im₁ - 2 * im₂ * q t
  let b₂ : ℝ := im₂
  have hpoly (x : ℝ) : (im₀ + im₁ * (x - q t) + im₂ * (x - q t) ^ 2) * ‖ψ t x‖ ^ 2 =
      b₀ * ‖ψ t x‖ ^ 2 + b₁ * (x * ‖ψ t x‖ ^ 2) + b₂ * (x ^ 2 * ‖ψ t x‖ ^ 2) := by
    dsimp only [b₀, b₁, b₂]; ring
  have hi0 := (schwartz_normSq_int (ψ t)).const_mul b₀
  have hi1 := (xMul_normSq_int (ψ t)).const_mul b₁
  have hi2 := (xSq_normSq_int (ψ t)).const_mul b₂
  simp_rw [hpt, hpoly]
  rw [integral_add (hi0.fun_add hi1) hi2, integral_add hi0 hi1,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, ← normSqIntegral_apply, ← expX_apply, ← expX2_apply,
    normSqIntegral_gaussianWavepacket_normalized, expX_gaussianWavepacket,
    expX2_gaussianWavepacket]
  dsimp only [b₀, b₁, b₂, im₀, im₂]; field_simp [(hα t).ne']; ring

/-- Along a normalized Gaussian wavepacket trajectory, the complex Bochner kinetic integral
`∫ x, i ħ conj(ψ) ∂_t ψ` equals the complex coercion of its real part. -/
theorem complex_kinetic_integral_gaussianWavepacket_eq_ofReal_re {ħ : ℝ} (hħ : ħ ≠ 0)
    {q p α β γ : ℝ → ℝ} {t : ℝ} (hα : ∀ s : ℝ, 0 < α s)
    (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t)
    (hαd : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t) :
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s) (hα s)
    (∫ x : ℝ, Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) * deriv (fun s ↦ ψ s x) t) =
      ((∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) *
        deriv (fun s ↦ ψ s x) t).re : ℝ) : ℂ) := by
  intro ψ
  let dA : ℂ := ((-deriv α t / (2 * (α t) ^ 3) : ℝ) : ℂ) -
    Complex.I * (((deriv β t * α t - β t * deriv α t) / (2 * ħ * (α t) ^ 2) : ℝ) : ℂ)
  let A : ℂ := gaussianWidthA ħ (α t) (β t)
  let k₀ : ℂ := ((-deriv α t / (2 * α t) : ℝ) : ℂ) + Complex.I * ((deriv γ t : ℝ) : ℂ) -
    dA * (q t : ℂ) ^ 2 - 2 * A * ((deriv q t : ℝ) : ℂ) * (q t : ℂ)
  let k₁ : ℂ := Complex.I * ((deriv p t : ℝ) : ℂ) / (ħ : ℂ) + 2 * dA * (q t : ℂ) +
    2 * A * ((deriv q t : ℝ) : ℂ)
  let k₂ : ℂ := -dA
  have hfun : (fun x : ℝ ↦ Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) *
      deriv (fun s ↦ ψ s x) t) = fun x : ℝ ↦
        (Complex.I * (ħ : ℂ) * k₀) * (starRingEnd ℂ (ψ t x) * ψ t x) +
        (Complex.I * (ħ : ℂ) * k₁) * (starRingEnd ℂ (ψ t x) * xMulS (ψ t) x) +
        (Complex.I * (ħ : ℂ) * k₂) * (starRingEnd ℂ (ψ t x) * xSqS (ψ t) x) := by
    funext x
    have hd := gaussian_time_coeff_deriv hħ hα hq hp hαd hβ hγ x
    rw [hd.deriv, xMulS_apply, xSqS_apply]
    dsimp only [k₀, k₁, k₂, dA, A]
    push_cast
    ring
  have hint : Integrable (fun x : ℝ ↦ Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) *
      deriv (fun s ↦ ψ s x) t) := by
    rw [hfun]
    exact (((conj_schwartz_int (ψ t) (ψ t)).const_mul _).fun_add
      ((conj_schwartz_int (ψ t) (xMulS (ψ t))).const_mul _)).fun_add
      ((conj_schwartz_int (ψ t) (xSqS (ψ t))).const_mul _)
  apply Complex.ext
  · rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    rfl
  · rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    exact complex_kinetic_integral_gaussianWavepacket hħ hα hq hp hαd hβ hγ

/-- Along a normalized Gaussian wavepacket trajectory, the complex Schrödinger field Lagrangian
agrees with the real-valued `schrodingerFieldLag`. -/
theorem schrodingerFieldLag_gaussianWavepacket_complex {ħ : ℝ} (hħ : ħ ≠ 0) (m : ℝ)
    {ω q p α β γ : ℝ → ℝ} {t : ℝ} (hα : ∀ s : ℝ, 0 < α s)
    (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t)
    (hαd : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t) :
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s) (hα s)
    (∫ x : ℝ, Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ t x) * deriv (fun s ↦ ψ s x) t) -
        ((schrodingerFieldHam ħ m (ω t) (ψ t) : ℝ) : ℂ) =
      ((schrodingerFieldLag ħ m (ω t) (ψ t) (fun x ↦ deriv (fun s ↦ ψ s x) t) : ℝ) : ℂ) := by
  intro ψ
  rw [complex_kinetic_integral_gaussianWavepacket_eq_ofReal_re hħ hα hq hp hαd hβ hγ,
    schrodingerFieldLag_apply, Complex.ofReal_sub]

/-- Effective action identity for a `C¹` curve of Gaussian wavepackets over `t₀..t₁`:
the Schrödinger field action equals the doubled phase-space action minus the boundary difference
`(p q + (1 / 2) α β + ħ γ)|_{t₀}^{t₁}`. -/
theorem schrodingerFieldAction_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (m : ℝ) {ω q p α β γ : ℝ → ℝ}
    {t₀ t₁ : ℝ}
    (hq : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ q t)
    (hp : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ p t)
    (hαd : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ α t)
    (hβ : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ β t)
    (hγ : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ γ t)
    (hdq : ContinuousOn (deriv q) (Set.uIcc t₀ t₁))
    (hdp : ContinuousOn (deriv p) (Set.uIcc t₀ t₁))
    (hdα : ContinuousOn (deriv α) (Set.uIcc t₀ t₁))
    (hdβ : ContinuousOn (deriv β) (Set.uIcc t₀ t₁))
    (hdγ : ContinuousOn (deriv γ) (Set.uIcc t₀ t₁))
    (hω : ContinuousOn ω (Set.uIcc t₀ t₁))
    (hα : ∀ s : ℝ, 0 < α s) :
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s) (hα s)
    let B : ℝ → ℝ := fun s ↦ p s * q s + (1 / 2 : ℝ) * α s * β s + ħ * γ s
    ∫ t in t₀..t₁,
        schrodingerFieldLag ħ m (ω t) (ψ t) (fun x ↦ deriv (fun s ↦ ψ s x) t) =
      (∫ t in t₀..t₁, p t * deriv q t + β t * deriv α t -
        doubledEffHam ħ m (ω t) ((q t, p t), (α t, β t))) - (B t₁ - B t₀) := by
  intro ψ B
  have hqc : ContinuousOn q (Set.uIcc t₀ t₁) := fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Set.uIcc t₀ t₁) := fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  have hαc : ContinuousOn α (Set.uIcc t₀ t₁) :=
    fun t ht ↦ (hαd t ht).continuousAt.continuousWithinAt
  have hβc : ContinuousOn β (Set.uIcc t₀ t₁) := fun t ht ↦ (hβ t ht).continuousAt.continuousWithinAt
  let B' : ℝ → ℝ := fun t ↦
    deriv p t * q t + p t * deriv q t +
      (1 / 2 : ℝ) * (deriv α t * β t + α t * deriv β t) + ħ * deriv γ t
  have hB_deriv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt B (B' t) t := fun t ht ↦ by
    refine ((((hp t ht).hasDerivAt.mul (hq t ht).hasDerivAt).fun_add
      (((hαd t ht).hasDerivAt.const_mul (1 / 2 : ℝ)).mul (hβ t ht).hasDerivAt)).fun_add
      ((hγ t ht).hasDerivAt.const_mul ħ)).congr_deriv (by simp only [B']; ring)
  have hB'_eq : ∀ t ∈ Set.uIcc t₀ t₁, deriv B t = B' t :=
    fun t ht ↦ (hB_deriv t ht).deriv
  have hB'_cont : ContinuousOn B' (Set.uIcc t₀ t₁) := by
    dsimp only [B']
    exact (((hdp.mul hqc).add (hpc.mul hdq)).add
      (continuousOn_const.mul ((hdα.mul hβc).add (hαc.mul hdβ)))).add
      (continuousOn_const.mul hdγ)
  have hLeff_cont : ContinuousOn (fun t ↦ p t * deriv q t + β t * deriv α t -
      doubledEffHam ħ m (ω t) ((q t, p t), (α t, β t))) (Set.uIcc t₀ t₁) := by
    simp only [doubledEffHam_apply, classicalHarmonicHam_apply, effQuantumHam_apply]
    have hq_term : ContinuousOn (fun t ↦ p t ^ 2 / (2 * m) +
        1 / 2 * m * ω t ^ 2 * q t ^ 2) (Set.uIcc t₀ t₁) :=
      ((hpc.fun_pow 2).div_const (2 * m)).fun_add
        (((continuousOn_const (c := (1 / 2 : ℝ) * m)).fun_mul (hω.fun_pow 2)).fun_mul
          (hqc.fun_pow 2))
    have hinv_a : ContinuousOn (fun t ↦ ħ ^ 2 / (8 * m * α t ^ 2)) (Set.uIcc t₀ t₁) :=
      ((continuousOn_const (c := ħ ^ 2 / (8 * m))).fun_mul
        ((hαc.fun_pow 2).inv₀ fun t _ ↦ pow_ne_zero 2 (hα t).ne')).congr fun t _ ↦ by
          by_cases hm : m = 0
          · simp [hm]
          · simp only [Pi.inv_apply]; field_simp [hm]
    have hα_term : ContinuousOn (fun t ↦ β t ^ 2 / (2 * m) +
        1 / 2 * m * ω t ^ 2 * α t ^ 2 + ħ ^ 2 / (8 * m * α t ^ 2)) (Set.uIcc t₀ t₁) :=
      (((hβc.fun_pow 2).div_const (2 * m)).fun_add
        (((continuousOn_const (c := (1 / 2 : ℝ) * m)).fun_mul (hω.fun_pow 2)).fun_mul
          (hαc.fun_pow 2))).fun_add hinv_a
    exact ((hpc.fun_mul hdq).fun_add (hβc.fun_mul hdα)).fun_sub (hq_term.fun_add hα_term)
  have hint : ∀ t ∈ Set.uIcc t₀ t₁,
      schrodingerFieldLag ħ m (ω t) (ψ t) (fun x ↦ deriv (fun s ↦ ψ s x) t) =
        (p t * deriv q t + β t * deriv α t -
          doubledEffHam ħ m (ω t) ((q t, p t), (α t, β t))) - B' t := fun t ht ↦ by
    rw [schrodingerFieldLag_gaussianWavepacket hħ m hα (hq t ht) (hp t ht) (hαd t ht) (hβ t ht)
      (hγ t ht), hB'_eq t ht]
  rw [intervalIntegral.integral_congr hint,
    intervalIntegral.integral_sub hLeff_cont.intervalIntegrable hB'_cont.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hB'_cont.intervalIntegrable]

/-- Erratum 3 (`QuantumUncertainty-reboot.tex:789-803`): the reduced effective Lagrangian
differs from `p q̇ + β α̇ - H_eff` by `-∂_t(p q + (1 / 2) α β + ħ γ)`, not
`±∂_t((1 / 2) α β - ħ γ)`. -/
theorem erratum_effective_action_boundary_counterexample :
    let q : ℝ → ℝ := id; let p : ℝ → ℝ := id; let α : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ → ℝ := fun _ ↦ 0; let γ : ℝ → ℝ := fun _ ↦ 0; let ω : ℝ → ℝ := fun _ ↦ 0
    let hα : ∀ s : ℝ, 0 < α s := fun _ ↦ one_pos
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket 1 (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s) (hα s)
    let diff := (∫ t in (0 : ℝ)..1,
        schrodingerFieldLag 1 1 (ω t) (ψ t) (fun x ↦ deriv (fun s ↦ ψ s x) t)) -
      ∫ t in (0 : ℝ)..1, p t * deriv q t + β t * deriv α t -
        doubledEffHam 1 1 (ω t) ((q t, p t), (α t, β t))
    diff = -1 ∧
      diff ≠ ((1 / 2 : ℝ) * α 1 * β 1 - 1 * γ 1) - ((1 / 2 : ℝ) * α 0 * β 0 - 1 * γ 0) ∧
      diff ≠ -(((1 / 2 : ℝ) * α 1 * β 1 - 1 * γ 1) - ((1 / 2 : ℝ) * α 0 * β 0 - 1 * γ 0)) := by
  intro q p α β γ ω hα ψ diff
  have hact := schrodingerFieldAction_gaussianWavepacket one_ne_zero 1
    (ω := ω) (q := q) (p := p) (α := α) (β := β) (γ := γ) (t₀ := 0) (t₁ := 1)
    (fun _ _ ↦ differentiableAt_id) (fun _ _ ↦ differentiableAt_id)
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ differentiableAt_const _)
    (by simpa [q, deriv_id''] using continuousOn_const)
    (by simpa [p, deriv_id''] using continuousOn_const)
    (by simpa [α, deriv_const'] using continuousOn_const)
    (by simpa [β, deriv_const'] using continuousOn_const)
    (by simpa [γ, deriv_const'] using continuousOn_const)
    continuousOn_const hα
  have hdiff : diff = -1 := by
    dsimp only at hact; dsimp only [diff, ψ]; rw [hact]; simp [q, p, α, β, γ]
  refine ⟨hdiff, ?_, ?_⟩ <;> · rw [hdiff]; simp [α, β, γ]

end Papers.arxiv_2212_09442
