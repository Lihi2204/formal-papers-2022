module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thavamani Govindaraj, Jukka-Pekka Humaloja,
   Lassi Paunonen, "Robust Controllers for a Flexible Satellite Model", arXiv:2204.03292,
   https://arxiv.org/abs/2204.03292, DOI: https://doi.org/10.3934/mcrf.2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Spectral
public import Papers.arxiv_2204_03292.SatelliteSystem

import PaperLib.Analysis.Semigroups.DampedSecondOrder
import PaperLib.Analysis.Semigroups.GearhartPruss
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

/-!
# Exponential Stability and Imaginary-Axis Resolvent Bounds for the Solar-Panel Beams

Formalization of Lemma 3.2 of Govindaraj, Humaloja, and Paunonen
(`arXiv:2204.03292`) under standard Lean axioms via unitary conjugation of
`(rightClampedOp p).complexifyL2` to `dampedWaveGenerator`, `beamReflectionEquiv`, and product
resolvents.

## Main declarations

* `imag_mem_resolventSet_rightClampedOp`, `exists_bound_resolvent_rightClampedOp`,
  `rightBeamSemigroup_isUniformlyExponentiallyStable`, `imag_mem_resolventSet_leftClampedOp`,
  `exists_bound_resolvent_leftClampedOp`, `leftBeamSemigroup_isUniformlyExponentiallyStable`,
  `imag_mem_resolventSet_beamClampedOp`, `exists_bound_resolvent_beamClampedOp`,
  `beamSemigroup_isUniformlyExponentiallyStable`.

## Source correspondence

* `GovHum22-updated.tex`: Section 3, Lemma 3.2 (lines 529–592).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory OperatorSemigroup Set TauCeti TauCeti.Semigroups TopologicalSpace WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2204_03292

/-! ### 1. Resolvent Transport and Scalar Helpers -/

private lemma resolvent_transport_of_linearIsometryEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {A₁ : E₁ →ₗ.[ℂ] E₁} {A₂ : E₂ →ₗ.[ℂ] E₂} (Φ : E₁ ≃ₗᵢ[ℂ] E₂)
    (hdom : ∀ x : E₁, Φ x ∈ A₂.domain ↔ x ∈ A₁.domain)
    (happ : ∀ x : A₁.domain, Φ (A₁ x) = A₂ ⟨Φ x.1, (hdom x.1).mpr x.2⟩)
    {z : ℂ} (hz : z ∈ A₂.resolventSet) :
    z ∈ A₁.resolventSet ∧ ‖A₁.resolvent z‖ ≤ ‖A₂.resolvent z‖ := by
  let R₁ : E₁ →L[ℂ] E₁ := Φ.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((A₂.resolvent z).comp Φ.toLinearIsometry.toContinuousLinearMap)
  have hmem : ∀ y : E₁, R₁ y ∈ A₁.domain := fun y ↦ (hdom _).mp (by
    change Φ (Φ.symm (A₂.resolvent z (Φ y))) ∈ A₂.domain
    rw [Φ.apply_symm_apply]; exact LinearPMap.resolvent_mem_domain hz (Φ y))
  have hright : ∀ y : E₁, z • R₁ y - A₁ ⟨R₁ y, hmem y⟩ = y := fun y ↦ by
    apply Φ.injective; rw [map_sub, map_smul, happ ⟨R₁ y, hmem y⟩]
    have h1 : Φ (R₁ y) = A₂.resolvent z (Φ y) := Φ.apply_symm_apply _
    rw [show (⟨Φ (R₁ y), (hdom _).mpr (hmem y)⟩ : A₂.domain) =
      ⟨A₂.resolvent z (Φ y), LinearPMap.resolvent_mem_domain hz (Φ y)⟩ from Subtype.ext h1, h1]
    exact LinearPMap.smul_sub_apply_resolvent hz (Φ y)
  have hleft : ∀ x : A₁.domain, R₁ (z • (x : E₁) - A₁ x) = (x : E₁) := fun x ↦ by
    change Φ.symm (A₂.resolvent z (Φ (z • (x : E₁) - A₁ x))) = (x : E₁)
    rw [map_sub, map_smul, happ x,
      LinearPMap.resolvent_smul_sub_apply hz ⟨Φ x.1, (hdom x.1).mpr x.2⟩, Φ.symm_apply_apply]
  have hiso : A₁.IsResolventAt z R₁ := ⟨hmem, hright, hleft⟩
  refine ⟨hiso.mem_resolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hiso]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  change ‖Φ.symm (A₂.resolvent z (Φ y))‖ ≤ ‖A₂.resolvent z‖ * ‖y‖
  rw [Φ.symm.norm_map, ← Φ.norm_map y]; exact (A₂.resolvent z).le_opNorm (Φ y)

private lemma sqrt_div_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_pos ha hb).le, div_mul_div_cancel₀ hb.ne', div_self ha.ne',
    Real.sqrt_one]

private lemma inv_sqrt_mul_self {a : ℝ} (ha : 0 < a) : (Real.sqrt a)⁻¹ * a = Real.sqrt a := by
  nth_rw 2 [← Real.mul_self_sqrt ha.le]
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_mul]

private lemma sqrt_mul_inv_self {a : ℝ} (ha : 0 < a) : Real.sqrt a * a⁻¹ = (Real.sqrt a)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [mul_assoc, mul_left_comm (Real.sqrt a), Real.mul_self_sqrt ha.le, inv_mul_cancel₀ ha.ne']

private lemma value_add {Ω : Opens ℝ} (u v : Wkp volume Ω 2 2) :
    Wkp.value 2 (u + v) = Wkp.value 2 u + Wkp.value 2 v := by
  rw [← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply]

private lemma value_smul {Ω : Opens ℝ} (c : ℝ) (u : Wkp volume Ω 2 2) :
    Wkp.value 2 (c • u) = c • Wkp.value 2 u := by
  rw [← Wkp.valueL_apply, map_smul, Wkp.valueL_apply]

/-! ### 2. Damped Second-Order Reduction on `(0, 1)` -/

private abbrev RightComplexLp : Type := WithLp 2 (Complexification RightIntervalLp)

private def rightBeamToProdFun (p : SatelliteConstants)
    (z : WithLp 2 (Complexification (RightBeamSpace p))) :
    WithLp 2 (RightComplexLp × RightComplexLp) :=
  WithLp.toLp 2
    (WithLp.toLp 2 ⟨Real.sqrt p.EI • z.ofLp.re.curv, Real.sqrt p.EI • z.ofLp.im.curv⟩,
     WithLp.toLp 2 ⟨(Real.sqrt p.ρa)⁻¹ • z.ofLp.re.mom, (Real.sqrt p.ρa)⁻¹ • z.ofLp.im.mom⟩)

private lemma norm_rightBeamToProdFun (p : SatelliteConstants)
    (z : WithLp 2 (Complexification (RightBeamSpace p))) :
    ‖rightBeamToProdFun p z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), rightBeamToProdFun, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(WithLp.toLp 2 ⟨Real.sqrt p.EI • z.ofLp.re.curv,
        Real.sqrt p.EI • z.ofLp.im.curv⟩ : RightComplexLp)‖ ^ 2 +
      ‖(WithLp.toLp 2 ⟨(Real.sqrt p.ρa)⁻¹ • z.ofLp.re.mom,
        (Real.sqrt p.ρa)⁻¹ • z.ofLp.im.mom⟩ : RightComplexLp)‖ ^ 2 = ‖z‖ ^ 2
  rw [WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq,
    WithLp.complexification_norm_sq_eq, BeamStateSpace.norm_sq_eq, BeamStateSpace.norm_sq_eq]
  dsimp only
  rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, mul_pow, mul_pow,
    mul_pow, inv_pow, Real.sq_sqrt p.EI_pos.le, Real.sq_sqrt p.ρa_pos.le]
  ring

private def rightBeamComplexEquiv (p : SatelliteConstants) :
    WithLp 2 (Complexification (RightBeamSpace p)) ≃ₗᵢ[ℂ]
      WithLp 2 (RightComplexLp × RightComplexLp) where
  toFun := rightBeamToProdFun p
  invFun w := WithLp.toLp 2
    ⟨⟨Real.sqrt p.ρa • w.snd.ofLp.re, (Real.sqrt p.EI)⁻¹ • w.fst.ofLp.re⟩,
     ⟨Real.sqrt p.ρa • w.snd.ofLp.im, (Real.sqrt p.EI)⁻¹ • w.fst.ofLp.im⟩⟩
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;>
      apply Complexification.ext <;> dsimp only [rightBeamToProdFun] <;>
      simp only [WithLp.ofLp_add, Complexification.add_re, Complexification.add_im,
        BeamStateSpace.add_curv, BeamStateSpace.add_mom, smul_add] <;> rfl
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;>
      apply Complexification.ext <;> dsimp only [rightBeamToProdFun] <;>
      simp only [RingHom.id_apply, WithLp.ofLp_smul, Complexification.smul_re,
        Complexification.smul_im, BeamStateSpace.sub_curv, BeamStateSpace.add_curv,
        BeamStateSpace.sub_mom, BeamStateSpace.add_mom, BeamStateSpace.smul_curv,
        BeamStateSpace.smul_mom, smul_sub, smul_add, smul_comm (Real.sqrt p.EI),
        smul_comm (Real.sqrt p.ρa)⁻¹] <;> rfl
  left_inv _ := by
    apply WithLp.ofLp_injective 2; apply Complexification.ext <;> apply BeamStateSpace.ext <;>
      dsimp only [rightBeamToProdFun] <;> simp only [WithLp.toLp_fst, WithLp.toLp_snd, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr p.ρa_pos).ne',
        inv_mul_cancel₀ (Real.sqrt_pos.mpr p.EI_pos).ne', one_smul]
  right_inv _ := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;>
      apply Complexification.ext <;> dsimp only [rightBeamToProdFun] <;>
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr p.EI_pos).ne',
        inv_mul_cancel₀ (Real.sqrt_pos.mpr p.ρa_pos).ne', one_smul]
  norm_map' := norm_rightBeamToProdFun p

private lemma rightH2_at0_smul (c : ℝ) (f : RightIntervalLp) :
    rightH2OfSecondDerivAt0 0 0 (c • f) = c • rightH2OfSecondDerivAt0 0 0 f :=
  sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0
    (by rw [map_sub, map_smul, secondDerivLp_rightH2OfSecondDerivAt0,
      secondDerivLp_rightH2OfSecondDerivAt0, sub_self])
    (by rw [map_sub, map_smul, valAt0_rightH2OfSecondDerivAt0,
      valAt0_rightH2OfSecondDerivAt0, smul_zero, sub_self])
    (by rw [map_sub, map_smul, derivAt0_rightH2OfSecondDerivAt0,
      derivAt0_rightH2OfSecondDerivAt0, smul_zero, sub_self]))

private def rightCauchyJReal (p : SatelliteConstants) : RightIntervalLp →L[ℝ] RightIntervalLp :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Real.sqrt (p.ρa / p.EI) • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 f)
      map_add' := fun f₁ f₂ ↦ by
        have hadd : rightH2OfSecondDerivAt0 0 0 (f₁ + f₂) =
            rightH2OfSecondDerivAt0 0 0 f₁ + rightH2OfSecondDerivAt0 0 0 f₂ :=
          sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0
            (by rw [map_sub, map_add, secondDerivLp_rightH2OfSecondDerivAt0,
              secondDerivLp_rightH2OfSecondDerivAt0, secondDerivLp_rightH2OfSecondDerivAt0,
              sub_self])
            (by rw [map_sub, map_add, valAt0_rightH2OfSecondDerivAt0,
              valAt0_rightH2OfSecondDerivAt0, valAt0_rightH2OfSecondDerivAt0, add_zero, sub_self])
            (by rw [map_sub, map_add, derivAt0_rightH2OfSecondDerivAt0,
              derivAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfSecondDerivAt0,
              add_zero, sub_self]))
        rw [hadd, value_add, smul_add]
      map_smul' := fun c f ↦ by rw [RingHom.id_apply, rightH2_at0_smul, value_smul, smul_comm] }
    (Real.sqrt (p.ρa / p.EI)) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by simpa only [abs_zero, zero_add] using
        norm_value_rightH2OfSecondDerivAt0_le 0 0 f) (Real.sqrt_nonneg _)

private lemma rightCauchyJReal_apply (p : SatelliteConstants) (f : RightIntervalLp) :
    rightCauchyJReal p f = Real.sqrt (p.ρa / p.EI) • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 f) :=
  rfl

private lemma rightCauchyJReal_injective (p : SatelliteConstants) :
    Function.Injective (rightCauchyJReal p) := fun f₁ f₂ h ↦ by
  have hne : Real.sqrt (p.ρa / p.EI) ≠ 0 := (Real.sqrt_pos.mpr (div_pos p.ρa_pos p.EI_pos)).ne'
  have hd := congrArg secondDerivLp (rightH2_value_injective (smul_right_injective _ hne h))
  rwa [secondDerivLp_rightH2OfSecondDerivAt0, secondDerivLp_rightH2OfSecondDerivAt0] at hd

private def rightCauchyJ (p : SatelliteConstants) : RightComplexLp →L[ℂ] RightComplexLp :=
  (rightCauchyJReal p).complexifyL2

private lemma rightCauchyJ_apply_re (p : SatelliteConstants) (v : RightComplexLp) :
    (rightCauchyJ p v).ofLp.re = rightCauchyJReal p v.ofLp.re := by
  rw [rightCauchyJ, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

private lemma rightCauchyJ_apply_im (p : SatelliteConstants) (v : RightComplexLp) :
    (rightCauchyJ p v).ofLp.im = rightCauchyJReal p v.ofLp.im := by
  rw [rightCauchyJ, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

private lemma rightCauchyJ_injective (p : SatelliteConstants) :
    Function.Injective (rightCauchyJ p) := fun _ _ h ↦
  WithLp.ofLp_injective 2 (Complexification.ext
    (rightCauchyJReal_injective p (by
      simpa only [rightCauchyJ_apply_re] using congrArg (fun z : RightComplexLp ↦ z.ofLp.re) h))
    (rightCauchyJReal_injective p (by
      simpa only [rightCauchyJ_apply_im] using congrArg (fun z : RightComplexLp ↦ z.ofLp.im) h)))

private lemma rightCauchyJ_coercive (p : SatelliteConstants) (u : RightComplexLp) :
    Real.sqrt (p.EI / p.ρa) * ‖rightCauchyJ p u‖ ≤ ‖u‖ := by
  have hJ : ‖rightCauchyJ p‖ ≤ Real.sqrt (p.ρa / p.EI) := by
    rw [rightCauchyJ, ContinuousLinearMap.norm_complexifyL2]
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  calc Real.sqrt (p.EI / p.ρa) * ‖rightCauchyJ p u‖
      ≤ Real.sqrt (p.EI / p.ρa) * (Real.sqrt (p.ρa / p.EI) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (((rightCauchyJ p).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right hJ (norm_nonneg u))) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (p.EI / p.ρa) * Real.sqrt (p.ρa / p.EI)) * ‖u‖ := by ring
    _ = ‖u‖ := by rw [sqrt_div_mul_sqrt_div p.EI_pos p.ρa_pos, one_mul]

private def rightStiffnessRealDomain : Submodule ℝ RightIntervalLp where
  carrier :=
    {w : RightIntervalLp | ∃ h : RightH2, w = Wkp.value 2 h ∧ valAt1 h = 0 ∧ derivAt1 h = 0}
  zero_mem' := ⟨0, by rw [← Wkp.valueL_apply, map_zero], map_zero valAt1, map_zero derivAt1⟩
  add_mem' := by
    rintro _ _ ⟨h₁, rfl, ha1, hda1⟩ ⟨h₂, rfl, hb1, hdb1⟩
    exact ⟨h₁ + h₂, (value_add h₁ h₂).symm, by simp [ha1, hb1], by simp [hda1, hdb1]⟩
  smul_mem' := by
    rintro c _ ⟨h, rfl, h1, hd1⟩
    exact ⟨c • h, (value_smul c h).symm, by simp [h1], by simp [hd1]⟩

private def rightStiffnessH2 (u : rightStiffnessRealDomain) : RightH2 := u.2.choose

private lemma value_rightStiffnessH2 (u : rightStiffnessRealDomain) :
    Wkp.value 2 (rightStiffnessH2 u) = (u : RightIntervalLp) := u.2.choose_spec.1.symm

private lemma rightStiffnessH2_eq_of_value {u : rightStiffnessRealDomain} {h : RightH2}
    (hh : (u : RightIntervalLp) = Wkp.value 2 h) : rightStiffnessH2 u = h :=
  rightH2_value_injective ((value_rightStiffnessH2 u).trans hh)

private def rightStiffnessReal (p : SatelliteConstants) :
    RightIntervalLp →ₗ.[ℝ] RightIntervalLp where
  domain := rightStiffnessRealDomain
  toFun :=
    { toFun := fun u ↦ Real.sqrt (p.EI / p.ρa) • secondDerivLp (rightStiffnessH2 u)
      map_add' := fun u₁ u₂ ↦ by
        rw [rightStiffnessH2_eq_of_value (by
          change (u₁ : RightIntervalLp) + (u₂ : RightIntervalLp) = _
          rw [← value_rightStiffnessH2 u₁, ← value_rightStiffnessH2 u₂, value_add]),
          map_add, smul_add]
      map_smul' := fun c u ↦ by
        rw [rightStiffnessH2_eq_of_value (by
          change c • (u : RightIntervalLp) = _
          rw [← value_rightStiffnessH2 u, value_smul]), map_smul, smul_comm]; rfl }

private lemma rightStiffnessReal_apply_of_h2 (p : SatelliteConstants) (h : RightH2)
    (h1 : valAt1 h = 0) (hd1 : derivAt1 h = 0) :
    rightStiffnessReal p ⟨Wkp.value 2 h, ⟨h, rfl, h1, hd1⟩⟩ =
      Real.sqrt (p.EI / p.ρa) • secondDerivLp h :=
  congrArg (fun x : RightH2 ↦ Real.sqrt (p.EI / p.ρa) • secondDerivLp x)
    (rightStiffnessH2_eq_of_value (u := ⟨Wkp.value 2 h, ⟨h, rfl, h1, hd1⟩⟩) rfl)

private lemma rightStiffnessReal_symm (p : SatelliteConstants)
    (u : (rightStiffnessReal p).domain) (w : RightIntervalLp) :
    ⟪rightCauchyJReal p w, rightStiffnessReal p u⟫_ℝ = ⟪w, (u : RightIntervalLp)⟫_ℝ := by
  let hu := rightStiffnessH2 u
  have h1 : valAt1 hu = 0 := u.2.choose_spec.2.1
  have hd1 : derivAt1 hu = 0 := u.2.choose_spec.2.2
  have hgreen := rightH2_green_secondDeriv (rightH2OfSecondDerivAt0 0 0 w) hu
  rw [valAt0_rightH2OfSecondDerivAt0, derivAt0_rightH2OfSecondDerivAt0, h1, hd1,
    secondDerivLp_rightH2OfSecondDerivAt0, value_rightStiffnessH2 u] at hgreen
  change ⟪Real.sqrt (p.ρa / p.EI) • Wkp.value 2 (rightH2OfSecondDerivAt0 0 0 w),
      Real.sqrt (p.EI / p.ρa) • secondDerivLp hu⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    sqrt_div_mul_sqrt_div p.ρa_pos p.EI_pos, one_mul]
  linarith

private lemma rightStiffnessReal_surj (p : SatelliteConstants) :
    Function.Surjective (rightStiffnessReal p) := fun y ↦ by
  let h := rightH2OfSecondDerivAt1 0 0 (Real.sqrt (p.ρa / p.EI) • y)
  refine ⟨⟨Wkp.value 2 h, ⟨h, rfl, valAt1_rightH2OfSecondDerivAt1 _ _ _,
    derivAt1_rightH2OfSecondDerivAt1 _ _ _⟩⟩, ?_⟩
  rw [rightStiffnessReal_apply_of_h2 p h (valAt1_rightH2OfSecondDerivAt1 _ _ _)
      (derivAt1_rightH2OfSecondDerivAt1 _ _ _), secondDerivLp_rightH2OfSecondDerivAt1, smul_smul,
    sqrt_div_mul_sqrt_div p.EI_pos p.ρa_pos, one_smul]

private def rightStiffnessOp (p : SatelliteConstants) : RightComplexLp →ₗ.[ℂ] RightComplexLp :=
  (rightStiffnessReal p).complexifyL2

private lemma rightStiffnessOp_symm (p : SatelliteConstants) (u : (rightStiffnessOp p).domain)
    (w : RightComplexLp) :
    ⟪rightCauchyJ p w, rightStiffnessOp p u⟫_ℂ = ⟪w, (u : RightComplexLp)⟫_ℂ := by
  have hu_mem := ((rightStiffnessReal p).mem_complexifyL2_domain u.1).1 u.2
  have hre : (rightStiffnessOp p u).ofLp.re = rightStiffnessReal p ⟨u.1.ofLp.re, hu_mem.1⟩ :=
    (rightStiffnessReal p).complexifyL2_apply_re ⟨u.1, u.2⟩
  have him : (rightStiffnessOp p u).ofLp.im = rightStiffnessReal p ⟨u.1.ofLp.im, hu_mem.2⟩ :=
    (rightStiffnessReal p).complexifyL2_apply_im ⟨u.1, u.2⟩
  apply Complex.ext
  · rw [WithLp.complexification_re_inner, WithLp.complexification_re_inner, rightCauchyJ_apply_re,
      rightCauchyJ_apply_im, hre, him, rightStiffnessReal_symm p ⟨_, hu_mem.1⟩,
      rightStiffnessReal_symm p ⟨_, hu_mem.2⟩]
  · rw [WithLp.complexification_im_inner, WithLp.complexification_im_inner, rightCauchyJ_apply_re,
      rightCauchyJ_apply_im, hre, him, rightStiffnessReal_symm p ⟨_, hu_mem.2⟩,
      rightStiffnessReal_symm p ⟨_, hu_mem.1⟩]

private lemma rightStiffnessOp_surj (p : SatelliteConstants) :
    Function.Surjective (rightStiffnessOp p) := fun y ↦ by
  obtain ⟨u_re, hu_re⟩ := rightStiffnessReal_surj p y.ofLp.re
  obtain ⟨u_im, hu_im⟩ := rightStiffnessReal_surj p y.ofLp.im
  let u_dom : (rightStiffnessReal p).complexifyL2.domain := ⟨WithLp.toLp 2 ⟨u_re.1, u_im.1⟩,
    ((rightStiffnessReal p).mem_complexifyL2_domain _).2 ⟨u_re.2, u_im.2⟩⟩
  refine ⟨⟨u_dom.1, u_dom.2⟩, WithLp.ofLp_injective 2 (Complexification.ext ?_ ?_)⟩
  · change ((rightStiffnessReal p).complexifyL2 u_dom).ofLp.re = y.ofLp.re
    rw [(rightStiffnessReal p).complexifyL2_apply_re u_dom]; exact hu_re
  · change ((rightStiffnessReal p).complexifyL2 u_dom).ofLp.im = y.ofLp.im
    rw [(rightStiffnessReal p).complexifyL2_apply_im u_dom]; exact hu_im

private def rightDampingOp (p : SatelliteConstants) : RightComplexLp →L[ℂ] RightComplexLp :=
  ((p.γ * (p.ρa)⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ RightComplexLp

private lemma rightDampingOp_apply_re (p : SatelliteConstants) (v : RightComplexLp) :
    (rightDampingOp p v).ofLp.re = (p.γ * (p.ρa)⁻¹) • v.ofLp.re := by
  change (((p.γ * (p.ρa)⁻¹ : ℝ) : ℂ) • v).ofLp.re = _; simp [Complexification.smul_re]

private lemma rightDampingOp_apply_im (p : SatelliteConstants) (v : RightComplexLp) :
    (rightDampingOp p v).ofLp.im = (p.γ * (p.ρa)⁻¹) • v.ofLp.im := by
  change (((p.γ * (p.ρa)⁻¹ : ℝ) : ℂ) • v).ofLp.im = _; simp [Complexification.smul_im]

private lemma re_inner_rightDampingOp (p : SatelliteConstants) (v : RightComplexLp) :
    (⟪v, rightDampingOp p v⟫_ℂ).re = p.γ * (p.ρa)⁻¹ * ‖v‖ ^ 2 := by
  change (⟪v, ((p.γ * (p.ρa)⁻¹ : ℝ) : ℂ) • v⟫_ℂ).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul, WithLp.complexification_re_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, WithLp.complexification_norm_sq_eq]

private lemma dampedWave_resolvent_imag (p : SatelliteConstants) :
    (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ (dampedWaveGenerator (rightCauchyJ_injective p)
        (rightStiffnessOp p) (rightDampingOp p)).resolventSet) ∧
      ∃ K : ℝ, ∀ ω : ℝ, ‖(dampedWaveGenerator (rightCauchyJ_injective p)
        (rightStiffnessOp p) (rightDampingOp p)).resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := by
  have hM_B : 0 < p.γ * (p.ρa)⁻¹ := mul_pos p.γ_pos (inv_pos.mpr p.ρa_pos)
  have hc₀ : 0 < Real.sqrt (p.EI / p.ρa) := Real.sqrt_pos.mpr (div_pos p.EI_pos p.ρa_pos)
  refine (resolvent_bounded_imag_iff_observability (rightCauchyJ_injective p)
    (rightStiffnessOp_symm p) (rightStiffnessOp_surj p)
    (fun v ↦ by rw [re_inner_rightDampingOp]; positivity) hM_B.le
    (fun v ↦ by
      change ‖((p.γ * (p.ρa)⁻¹ : ℝ) : ℂ) • v‖ ^ 2 ≤ _
      rw [re_inner_rightDampingOp, norm_smul, Complex.norm_real, Real.norm_of_nonneg hM_B.le,
        mul_pow]; ring_nf; exact le_rfl)
    hc₀ (rightCauchyJ_coercive p)).mpr ?_
  rw [observability_norm_iff_observability_mul_norm (rightStiffnessOp_symm p)
    (rightDampingOp p) hc₀ (rightCauchyJ_coercive p)]
  refine ⟨Real.sqrt (p.γ * (p.ρa)⁻¹), Real.sqrt_pos.mpr hM_B, fun ω u ↦ ?_⟩
  rw [re_inner_rightDampingOp, Real.sqrt_mul hM_B.le, Real.sqrt_sq (norm_nonneg _),
    mul_assoc (Real.sqrt _), mul_left_comm (Real.sqrt _)]
  exact le_add_of_nonneg_left
    (norm_nonneg (rightStiffnessOp p u - ((ω ^ 2 : ℝ) : ℂ) • rightCauchyJ p u.1))

/-! ### 3. Intertwining `(rightClampedOp p).complexifyL2` with `dampedWaveGenerator` -/

private lemma rightH2_at0_secondDeriv_eq {w : RightH2} (h0 : valAt0 w = 0)
    (hd0 : derivAt0 w = 0) : rightH2OfSecondDerivAt0 0 0 (secondDerivLp w) = w :=
  sub_eq_zero.mp (eq_zero_of_secondDerivLp_at0
    (by rw [map_sub, secondDerivLp_rightH2OfSecondDerivAt0, sub_self])
    (by rw [map_sub, valAt0_rightH2OfSecondDerivAt0, h0, sub_self])
    (by rw [map_sub, derivAt0_rightH2OfSecondDerivAt0, hd0, sub_self]))

private lemma rightCauchyJReal_secondDeriv_eq (p : SatelliteConstants) {w : RightH2}
    {m : RightIntervalLp} (hm : (p.ρa)⁻¹ • m = Wkp.value 2 w)
    (h0 : valAt0 w = 0) (hd0 : derivAt0 w = 0) :
    rightCauchyJReal p (Real.sqrt p.EI • secondDerivLp w) = (Real.sqrt p.ρa)⁻¹ • m := by
  rw [rightCauchyJReal_apply, rightH2_at0_smul, rightH2_at0_secondDeriv_eq h0 hd0, value_smul,
    ← hm, smul_smul, smul_smul, Real.sqrt_div p.ρa_pos.le,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr p.EI_pos).ne', sqrt_mul_inv_self p.ρa_pos]

private lemma mem_rightClamped_real_iff (p : SatelliteConstants) (x : RightBeamSpace p) :
    (Real.sqrt p.EI • x.curv ∈ rightStiffnessRealDomain ∧
      (Real.sqrt p.ρa)⁻¹ • x.mom ∈ LinearMap.range (rightCauchyJReal p).toLinearMap) ↔
      x ∈ (rightClampedOp p).domain := by
  have hcurv_iff : Real.sqrt p.EI • x.curv ∈ rightStiffnessRealDomain ↔
      ∃ w₂ : RightH2, p.EI • x.curv = Wkp.value 2 w₂ ∧ valAt1 w₂ = 0 ∧ derivAt1 w₂ = 0 :=
    ⟨fun ⟨h, hh, h1, hd1⟩ ↦ ⟨Real.sqrt p.EI • h,
        by rw [value_smul, ← hh, smul_smul, Real.mul_self_sqrt p.EI_pos.le],
        by simp [h1], by simp [hd1]⟩,
     fun ⟨w₂, hw₂, h1, hd1⟩ ↦ ⟨(Real.sqrt p.EI)⁻¹ • w₂,
        by rw [value_smul, ← hw₂, smul_smul, inv_sqrt_mul_self p.EI_pos],
        by simp [h1], by simp [hd1]⟩⟩
  have hmom_iff : (Real.sqrt p.ρa)⁻¹ • x.mom ∈ LinearMap.range (rightCauchyJReal p).toLinearMap ↔
      ∃ w₁ : RightH2, (p.ρa)⁻¹ • x.mom = Wkp.value 2 w₁ ∧ valAt0 w₁ = 0 ∧ derivAt0 w₁ = 0 := by
    refine ⟨fun ⟨f, hf⟩ ↦ ?_,
      fun ⟨w₁, hw₁, h0, hd0⟩ ↦ ⟨_, rightCauchyJReal_secondDeriv_eq p hw₁ h0 hd0⟩⟩
    refine ⟨(Real.sqrt p.EI)⁻¹ • rightH2OfSecondDerivAt0 0 0 f, ?_,
      by rw [map_smul, valAt0_rightH2OfSecondDerivAt0, smul_zero],
      by rw [map_smul, derivAt0_rightH2OfSecondDerivAt0, smul_zero]⟩
    have hs := congrArg ((Real.sqrt p.ρa)⁻¹ • ·) hf
    change (Real.sqrt p.ρa)⁻¹ • rightCauchyJReal p f = (Real.sqrt p.ρa)⁻¹ • _ at hs
    rw [rightCauchyJReal_apply, smul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt p.ρa_pos.le,
      Real.sqrt_div p.ρa_pos.le, ← mul_div_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr p.ρa_pos).ne', one_div] at hs
    rw [value_smul, hs]
  rw [hcurv_iff, hmom_iff, mem_rightClampedOp_domain_iff]
  refine ⟨fun ⟨hcurv, w₁, hw₁, hv0, hdv0⟩ ↦
      ⟨(mem_rightSysOp_domain_iff x).mpr ((mem_rightSysDomain_iff x).mpr ⟨⟨w₁, hw₁⟩, hcurv⟩), ?_⟩,
    fun ⟨hx, hbdry⟩ ↦ ?_⟩
  · rw [rightBdryOp_apply, rightMomH2_eq_of_value hw₁, hv0, hdv0]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
  · let x' : rightSysDomain p := ⟨x, (mem_rightSysOp_domain_iff x).mp hx⟩
    exact ⟨((mem_rightSysDomain_iff x).mp x'.2).2, rightMomH2 x', (value_rightMomH2 x').symm,
      by simpa [rightBdryOp_apply] using congrArg (fun u : ControlSpace ↦ u.ofLp 0) hbdry,
      by simpa [rightBdryOp_apply] using congrArg (fun u : ControlSpace ↦ u.ofLp 1) hbdry⟩

private lemma rightBeamComplexEquiv_mem_domain_iff (p : SatelliteConstants)
    (z : WithLp 2 (Complexification (RightBeamSpace p))) :
    rightBeamComplexEquiv p z ∈ (dampedWaveGenerator (rightCauchyJ_injective p)
        (rightStiffnessOp p) (rightDampingOp p)).domain ↔
      z ∈ (rightClampedOp p).complexifyL2.domain := by
  rw [mem_dampedWaveGenerator_domain_iff, LinearPMap.mem_complexifyL2_domain]
  change (WithLp.toLp 2 ⟨Real.sqrt p.EI • z.ofLp.re.curv, Real.sqrt p.EI • z.ofLp.im.curv⟩ ∈
      (rightStiffnessReal p).complexifyL2.domain ∧
      WithLp.toLp 2 ⟨(Real.sqrt p.ρa)⁻¹ • z.ofLp.re.mom, (Real.sqrt p.ρa)⁻¹ • z.ofLp.im.mom⟩ ∈
      LinearMap.range (rightCauchyJ p).toLinearMap) ↔ _
  rw [(rightStiffnessReal p).mem_complexifyL2_domain _]
  change (Real.sqrt p.EI • z.ofLp.re.curv ∈ rightStiffnessRealDomain ∧
      Real.sqrt p.EI • z.ofLp.im.curv ∈ rightStiffnessRealDomain) ∧ _ ↔ _
  have hr : (WithLp.toLp 2 ⟨(Real.sqrt p.ρa)⁻¹ • z.ofLp.re.mom,
        (Real.sqrt p.ρa)⁻¹ • z.ofLp.im.mom⟩ ∈ LinearMap.range (rightCauchyJ p).toLinearMap) ↔
      ((Real.sqrt p.ρa)⁻¹ • z.ofLp.re.mom ∈ LinearMap.range (rightCauchyJReal p).toLinearMap ∧
        (Real.sqrt p.ρa)⁻¹ • z.ofLp.im.mom ∈ LinearMap.range (rightCauchyJReal p).toLinearMap) :=
    ⟨fun ⟨v, hv⟩ ↦ by
        change rightCauchyJ p v = _ at hv
        exact ⟨⟨v.ofLp.re, (rightCauchyJ_apply_re p v).symm.trans
            (congrArg (fun w : RightComplexLp ↦ w.ofLp.re) hv)⟩,
          ⟨v.ofLp.im, (rightCauchyJ_apply_im p v).symm.trans
            (congrArg (fun w : RightComplexLp ↦ w.ofLp.im) hv)⟩⟩,
     fun ⟨⟨vr, hre⟩, ⟨vi, him⟩⟩ ↦
        ⟨WithLp.toLp 2 ⟨vr, vi⟩, WithLp.ofLp_injective 2 (Complexification.ext
          (by change (rightCauchyJ p _).ofLp.re = _; rw [rightCauchyJ_apply_re]; exact hre)
          (by change (rightCauchyJ p _).ofLp.im = _; rw [rightCauchyJ_apply_im]; exact him))⟩⟩
  rw [hr, ← mem_rightClamped_real_iff p z.ofLp.re, ← mem_rightClamped_real_iff p z.ofLp.im]
  tauto

private lemma rightClamped_component_data {p : SatelliteConstants} {x : RightBeamSpace p}
    (hx : x ∈ (rightClampedOp p).domain) :
    let hx' : x ∈ rightSysDomain p := (mem_rightSysOp_domain_iff x).mp
      ((mem_rightClampedOp_domain_iff x).mp hx).1
    (∃ hmem : Real.sqrt p.EI • x.curv ∈ (rightStiffnessReal p).domain,
      rightStiffnessReal p ⟨Real.sqrt p.EI • x.curv, hmem⟩ =
        (Real.sqrt p.ρa)⁻¹ • secondDerivLp (rightCurvH2 ⟨x, hx'⟩)) ∧
      rightCauchyJReal p (Real.sqrt p.EI • secondDerivLp (rightMomH2 ⟨x, hx'⟩)) =
        (Real.sqrt p.ρa)⁻¹ • x.mom := by
  intro hx'
  let h₂ : RightH2 := (Real.sqrt p.EI)⁻¹ • rightCurvH2 ⟨x, hx'⟩
  have hcurv : Real.sqrt p.EI • x.curv = Wkp.value 2 h₂ := by
    rw [value_smul, value_rightCurvH2, smul_smul, inv_sqrt_mul_self p.EI_pos]
  have h1 : valAt1 h₂ = 0 := by rw [map_smul, valAt1_rightCurvH2, smul_zero]
  have hd1 : derivAt1 h₂ = 0 := by rw [map_smul, derivAt1_rightCurvH2, smul_zero]
  have hbd := ((mem_rightClampedOp_domain_iff x).mp hx).2
  refine ⟨⟨⟨h₂, hcurv, h1, hd1⟩, ?_⟩, rightCauchyJReal_secondDeriv_eq p
    (value_rightMomH2 ⟨x, hx'⟩).symm
    (by simpa [rightBdryOp_apply] using congrArg (fun u : ControlSpace ↦ u.ofLp 0) hbd)
    (by simpa [rightBdryOp_apply] using congrArg (fun u : ControlSpace ↦ u.ofLp 1) hbd)⟩
  rw [show (⟨Real.sqrt p.EI • x.curv, ⟨h₂, hcurv, h1, hd1⟩⟩ : (rightStiffnessReal p).domain) =
      ⟨Wkp.value 2 h₂, ⟨h₂, rfl, h1, hd1⟩⟩ from Subtype.ext hcurv,
    rightStiffnessReal_apply_of_h2 p h₂ h1 hd1, map_smul, smul_smul,
    Real.sqrt_div p.EI_pos.le, div_mul_eq_mul_div,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr p.EI_pos).ne', one_div]

private lemma rightClamped_mom_alg (p : SatelliteConstants) (m d : RightIntervalLp) :
    (Real.sqrt p.ρa)⁻¹ • ((-p.γ) • ((p.ρa)⁻¹ • m) - d) =
      -((Real.sqrt p.ρa)⁻¹ • d) - (p.γ * (p.ρa)⁻¹) • ((Real.sqrt p.ρa)⁻¹ • m) := by
  rw [smul_sub, smul_smul, smul_smul,
    show (Real.sqrt p.ρa)⁻¹ * (-p.γ) * (p.ρa)⁻¹ = -(p.γ * (p.ρa)⁻¹ * (Real.sqrt p.ρa)⁻¹) by ring,
    neg_smul, smul_smul]
  abel

private lemma rightBeamComplexEquiv_intertwines (p : SatelliteConstants)
    (z : (rightClampedOp p).complexifyL2.domain) :
    rightBeamComplexEquiv p ((rightClampedOp p).complexifyL2 z) =
      dampedWaveGenerator (rightCauchyJ_injective p) (rightStiffnessOp p) (rightDampingOp p)
        ⟨rightBeamComplexEquiv p z.1,
          (rightBeamComplexEquiv_mem_domain_iff p z.1).mpr z.2⟩ := by
  have hz_mem := ((rightClampedOp p).mem_complexifyL2_domain z.1).1 z.2
  obtain ⟨⟨hmem_re, hL_re⟩, hjv_re⟩ := rightClamped_component_data hz_mem.1
  obtain ⟨⟨hmem_im, hL_im⟩, hjv_im⟩ := rightClamped_component_data hz_mem.2
  let hx_re := (mem_rightSysOp_domain_iff _).mp ((mem_rightClampedOp_domain_iff _).mp hz_mem.1).1
  let hx_im := (mem_rightSysOp_domain_iff _).mp ((mem_rightClampedOp_domain_iff _).mp hz_mem.2).1
  let u : (rightStiffnessOp p).domain :=
    ⟨WithLp.toLp 2 ⟨Real.sqrt p.EI • z.1.ofLp.re.curv, Real.sqrt p.EI • z.1.ofLp.im.curv⟩,
      ((rightStiffnessReal p).mem_complexifyL2_domain _).2 ⟨hmem_re, hmem_im⟩⟩
  let v : RightComplexLp :=
    WithLp.toLp 2 ⟨Real.sqrt p.EI • secondDerivLp (rightMomH2 ⟨z.1.ofLp.re, hx_re⟩),
      Real.sqrt p.EI • secondDerivLp (rightMomH2 ⟨z.1.ofLp.im, hx_im⟩)⟩
  have hjv : rightCauchyJ p v = WithLp.toLp 2
      ⟨(Real.sqrt p.ρa)⁻¹ • z.1.ofLp.re.mom, (Real.sqrt p.ρa)⁻¹ • z.1.ofLp.im.mom⟩ :=
    WithLp.ofLp_injective 2 (Complexification.ext
      (by rw [rightCauchyJ_apply_re]; exact hjv_re) (by rw [rightCauchyJ_apply_im]; exact hjv_im))
  rw [show (⟨rightBeamComplexEquiv p z.1,
      (rightBeamComplexEquiv_mem_domain_iff p z.1).mpr z.2⟩ :
      (dampedWaveGenerator (rightCauchyJ_injective p) (rightStiffnessOp p)
        (rightDampingOp p)).domain) =
      ⟨WithLp.toLp 2 ((u : RightComplexLp), rightCauchyJ p v),
        toLp_mem_dampedWaveGenerator_domain (rightCauchyJ_injective p) (rightStiffnessOp p)
          (rightDampingOp p) u v⟩ from
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl hjv.symm)), dampedWaveGenerator_apply_toLp]
  have hLu_re : (rightStiffnessOp p u).ofLp.re =
      (Real.sqrt p.ρa)⁻¹ • secondDerivLp (rightCurvH2 ⟨z.1.ofLp.re, hx_re⟩) := by
    change ((rightStiffnessReal p).complexifyL2 ⟨u.1, u.2⟩).ofLp.re = _
    rw [(rightStiffnessReal p).complexifyL2_apply_re ⟨u.1, u.2⟩]; exact hL_re
  have hLu_im : (rightStiffnessOp p u).ofLp.im =
      (Real.sqrt p.ρa)⁻¹ • secondDerivLp (rightCurvH2 ⟨z.1.ofLp.im, hx_im⟩) := by
    change ((rightStiffnessReal p).complexifyL2 ⟨u.1, u.2⟩).ofLp.im = _
    rw [(rightStiffnessReal p).complexifyL2_apply_im ⟨u.1, u.2⟩]; exact hL_im
  apply WithLp.ofLp_injective 2; apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;>
    apply Complexification.ext
  · change Real.sqrt p.EI • ((rightClampedOp p).complexifyL2 z).ofLp.re.curv = _
    rw [LinearPMap.complexifyL2_apply_re, rightClampedOp_apply, rightSysOp_apply_curv]
  · change Real.sqrt p.EI • ((rightClampedOp p).complexifyL2 z).ofLp.im.curv = _
    rw [LinearPMap.complexifyL2_apply_im, rightClampedOp_apply, rightSysOp_apply_curv]
  · change (Real.sqrt p.ρa)⁻¹ • ((rightClampedOp p).complexifyL2 z).ofLp.re.mom =
      -(rightStiffnessOp p u).ofLp.re - (rightDampingOp p (rightCauchyJ p v)).ofLp.re
    rw [LinearPMap.complexifyL2_apply_re, rightClampedOp_apply, rightSysOp_apply_mom,
      hLu_re, hjv, rightDampingOp_apply_re]; exact rightClamped_mom_alg p _ _
  · change (Real.sqrt p.ρa)⁻¹ • ((rightClampedOp p).complexifyL2 z).ofLp.im.mom =
      -(rightStiffnessOp p u).ofLp.im - (rightDampingOp p (rightCauchyJ p v)).ofLp.im
    rw [LinearPMap.complexifyL2_apply_im, rightClampedOp_apply, rightSysOp_apply_mom,
      hLu_im, hjv, rightDampingOp_apply_im]; exact rightClamped_mom_alg p _ _

/-! ### 4. Reflection Equivalence for `leftClampedOp` and Product Resolvent for `beamClampedOp` -/

private def leftBeamComplexEquiv (p : SatelliteConstants) :
    WithLp 2 (Complexification (LeftBeamSpace p)) ≃ₗᵢ[ℂ]
      WithLp 2 (Complexification (RightBeamSpace p)) where
  toFun z := WithLp.toLp 2 ⟨(beamReflectionEquiv p).symm z.ofLp.re,
    (beamReflectionEquiv p).symm z.ofLp.im⟩
  invFun w := WithLp.toLp 2 ⟨beamReflectionEquiv p w.ofLp.re, beamReflectionEquiv p w.ofLp.im⟩
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2; apply Complexification.ext <;>
      simp [Complexification.add_re, Complexification.add_im, map_add]
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2; apply Complexification.ext <;>
      simp [Complexification.smul_re, Complexification.smul_im, map_sub, map_add, map_smul]
  left_inv _ := by apply WithLp.ofLp_injective 2; apply Complexification.ext <;> simp
  right_inv _ := by apply WithLp.ofLp_injective 2; apply Complexification.ext <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq]
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; simp

private lemma leftBeamComplexEquiv_mem_domain_iff (p : SatelliteConstants)
    (z : WithLp 2 (Complexification (LeftBeamSpace p))) :
    leftBeamComplexEquiv p z ∈ (rightClampedOp p).complexifyL2.domain ↔
      z ∈ (leftClampedOp p).complexifyL2.domain := by
  rw [LinearPMap.mem_complexifyL2_domain, LinearPMap.mem_complexifyL2_domain,
    mem_leftClampedOp_domain_iff_refl, mem_leftClampedOp_domain_iff_refl]; rfl

private lemma leftClampedOp_refl (p : SatelliteConstants) (x : (leftClampedOp p).domain) :
    (beamReflectionEquiv p).symm (leftClampedOp p x) =
      rightClampedOp p ⟨(beamReflectionEquiv p).symm x.1,
        (mem_leftClampedOp_domain_iff_refl _).mp x.2⟩ := by
  have hsys := ((mem_rightClampedOp_domain_iff _).mp
    ((mem_leftClampedOp_domain_iff_refl _).mp x.2)).1
  have hrefl := leftSysOp_apply_refl ⟨(beamReflectionEquiv p).symm x.1, hsys⟩
  rw [show (⟨beamReflectionEquiv p ((beamReflectionEquiv p).symm x.1),
      (mem_leftSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
        ((mem_rightSysOp_domain_iff _).mp hsys))⟩ : (leftSysOp p).domain) =
      ⟨x.1, ((mem_leftClampedOp_domain_iff _).mp x.2).1⟩ from
    Subtype.ext ((beamReflectionEquiv p).apply_symm_apply _)] at hrefl
  rw [leftClampedOp_apply, rightClampedOp_apply, hrefl, (beamReflectionEquiv p).symm_apply_apply]

private lemma leftBeamComplexEquiv_intertwines (p : SatelliteConstants)
    (z : (leftClampedOp p).complexifyL2.domain) :
    leftBeamComplexEquiv p ((leftClampedOp p).complexifyL2 z) =
      (rightClampedOp p).complexifyL2
        ⟨leftBeamComplexEquiv p z.1, (leftBeamComplexEquiv_mem_domain_iff p z.1).mpr z.2⟩ := by
  have hz_mem := ((leftClampedOp p).mem_complexifyL2_domain z.1).1 z.2
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · change (beamReflectionEquiv p).symm (((leftClampedOp p).complexifyL2 z).ofLp.re) = _
    rw [LinearPMap.complexifyL2_apply_re, LinearPMap.complexifyL2_apply_re,
      leftClampedOp_refl p ⟨_, hz_mem.1⟩]; rfl
  · change (beamReflectionEquiv p).symm (((leftClampedOp p).complexifyL2 z).ofLp.im) = _
    rw [LinearPMap.complexifyL2_apply_im, LinearPMap.complexifyL2_apply_im,
      leftClampedOp_refl p ⟨_, hz_mem.2⟩]; rfl

private def beamComplexProdEquiv (p : SatelliteConstants) :
    WithLp 2 (Complexification (BeamSpace p)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (Complexification (LeftBeamSpace p)) ×
        WithLp 2 (Complexification (RightBeamSpace p))) where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 ⟨z.ofLp.re.fst, z.ofLp.im.fst⟩,
    WithLp.toLp 2 ⟨z.ofLp.re.snd, z.ofLp.im.snd⟩)
  invFun w := WithLp.toLp 2 ⟨WithLp.toLp 2 (w.fst.ofLp.re, w.snd.ofLp.re),
    WithLp.toLp 2 (w.fst.ofLp.im, w.snd.ofLp.im)⟩
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;>
      apply Complexification.ext <;> rfl
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;>
      apply Complexification.ext <;> rfl
  left_inv _ := by
    apply WithLp.ofLp_injective 2; apply Complexification.ext <;> apply WithLp.ofLp_injective 2 <;>
      apply Prod.ext <;> rfl
  right_inv _ := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;>
      apply Complexification.ext <;> rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq, beamSpace_norm_sq, beamSpace_norm_sq]
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd]; ring

private lemma beamComplexProdEquiv_fst_re (p : SatelliteConstants)
    (w : WithLp 2 (Complexification (BeamSpace p))) :
    (beamComplexProdEquiv p w).fst.ofLp.re = w.ofLp.re.fst := rfl
private lemma beamComplexProdEquiv_fst_im (p : SatelliteConstants)
    (w : WithLp 2 (Complexification (BeamSpace p))) :
    (beamComplexProdEquiv p w).fst.ofLp.im = w.ofLp.im.fst := rfl
private lemma beamComplexProdEquiv_snd_re (p : SatelliteConstants)
    (w : WithLp 2 (Complexification (BeamSpace p))) :
    (beamComplexProdEquiv p w).snd.ofLp.re = w.ofLp.re.snd := rfl
private lemma beamComplexProdEquiv_snd_im (p : SatelliteConstants)
    (w : WithLp 2 (Complexification (BeamSpace p))) :
    (beamComplexProdEquiv p w).snd.ofLp.im = w.ofLp.im.snd := rfl

private lemma beamComplexProdEquiv_clampedOp_fst_re (p : SatelliteConstants)
    (x : (beamClampedOp p).complexifyL2.domain)
    (hxl : (beamComplexProdEquiv p x.1).fst ∈ (leftClampedOp p).complexifyL2.domain) :
    (beamComplexProdEquiv p ((beamClampedOp p).complexifyL2 x)).fst.ofLp.re =
      ((leftClampedOp p).complexifyL2 ⟨(beamComplexProdEquiv p x.1).fst, hxl⟩).ofLp.re := by
  rw [beamComplexProdEquiv_fst_re, LinearPMap.complexifyL2_apply_re, beamClampedOp_apply,
    beamSysOp_apply_fst, LinearPMap.complexifyL2_apply_re, leftClampedOp_apply]
  exact congrArg (leftSysOp p) (Subtype.ext (beamComplexProdEquiv_fst_re p x.1).symm)

private lemma beamComplexProdEquiv_clampedOp_fst_im (p : SatelliteConstants)
    (x : (beamClampedOp p).complexifyL2.domain)
    (hxl : (beamComplexProdEquiv p x.1).fst ∈ (leftClampedOp p).complexifyL2.domain) :
    (beamComplexProdEquiv p ((beamClampedOp p).complexifyL2 x)).fst.ofLp.im =
      ((leftClampedOp p).complexifyL2 ⟨(beamComplexProdEquiv p x.1).fst, hxl⟩).ofLp.im := by
  rw [beamComplexProdEquiv_fst_im, LinearPMap.complexifyL2_apply_im, beamClampedOp_apply,
    beamSysOp_apply_fst, LinearPMap.complexifyL2_apply_im, leftClampedOp_apply]
  exact congrArg (leftSysOp p) (Subtype.ext (beamComplexProdEquiv_fst_im p x.1).symm)

private lemma beamComplexProdEquiv_clampedOp_snd_re (p : SatelliteConstants)
    (x : (beamClampedOp p).complexifyL2.domain)
    (hxr : (beamComplexProdEquiv p x.1).snd ∈ (rightClampedOp p).complexifyL2.domain) :
    (beamComplexProdEquiv p ((beamClampedOp p).complexifyL2 x)).snd.ofLp.re =
      ((rightClampedOp p).complexifyL2 ⟨(beamComplexProdEquiv p x.1).snd, hxr⟩).ofLp.re := by
  rw [beamComplexProdEquiv_snd_re, LinearPMap.complexifyL2_apply_re, beamClampedOp_apply,
    beamSysOp_apply_snd, LinearPMap.complexifyL2_apply_re, rightClampedOp_apply]
  exact congrArg (rightSysOp p) (Subtype.ext (beamComplexProdEquiv_snd_re p x.1).symm)

private lemma beamComplexProdEquiv_clampedOp_snd_im (p : SatelliteConstants)
    (x : (beamClampedOp p).complexifyL2.domain)
    (hxr : (beamComplexProdEquiv p x.1).snd ∈ (rightClampedOp p).complexifyL2.domain) :
    (beamComplexProdEquiv p ((beamClampedOp p).complexifyL2 x)).snd.ofLp.im =
      ((rightClampedOp p).complexifyL2 ⟨(beamComplexProdEquiv p x.1).snd, hxr⟩).ofLp.im := by
  rw [beamComplexProdEquiv_snd_im, LinearPMap.complexifyL2_apply_im, beamClampedOp_apply,
    beamSysOp_apply_snd, LinearPMap.complexifyL2_apply_im, rightClampedOp_apply]
  exact congrArg (rightSysOp p) (Subtype.ext (beamComplexProdEquiv_snd_im p x.1).symm)

private lemma beamComplexProdEquiv_clampedOp (p : SatelliteConstants)
    (x : (beamClampedOp p).complexifyL2.domain) :
    let hx_mem := ((beamClampedOp p).mem_complexifyL2_domain x.1).1 x.2
    have hxl : (beamComplexProdEquiv p x.1).fst ∈ (leftClampedOp p).complexifyL2.domain :=
      ((leftClampedOp p).mem_complexifyL2_domain _).2
        ⟨((mem_beamClampedOp_domain_iff_prod _).mp hx_mem.1).1,
         ((mem_beamClampedOp_domain_iff_prod _).mp hx_mem.2).1⟩
    have hxr : (beamComplexProdEquiv p x.1).snd ∈ (rightClampedOp p).complexifyL2.domain :=
      ((rightClampedOp p).mem_complexifyL2_domain _).2
        ⟨((mem_beamClampedOp_domain_iff_prod _).mp hx_mem.1).2,
         ((mem_beamClampedOp_domain_iff_prod _).mp hx_mem.2).2⟩
    beamComplexProdEquiv p ((beamClampedOp p).complexifyL2 x) =
      WithLp.toLp 2 ((leftClampedOp p).complexifyL2 ⟨(beamComplexProdEquiv p x.1).fst, hxl⟩,
        (rightClampedOp p).complexifyL2 ⟨(beamComplexProdEquiv p x.1).snd, hxr⟩) := by
  intro hx_mem hxl hxr
  apply WithLp.ofLp_injective 2; apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;>
    apply Complexification.ext
  · exact beamComplexProdEquiv_clampedOp_fst_re p x hxl
  · exact beamComplexProdEquiv_clampedOp_fst_im p x hxl
  · exact beamComplexProdEquiv_clampedOp_snd_re p x hxr
  · exact beamComplexProdEquiv_clampedOp_snd_im p x hxr

private lemma beamClampedOp_resolvent_of_components (p : SatelliteConstants) {z : ℂ}
    (hzl : z ∈ (leftClampedOp p).complexifyL2.resolventSet)
    (hzr : z ∈ (rightClampedOp p).complexifyL2.resolventSet) :
    z ∈ (beamClampedOp p).complexifyL2.resolventSet ∧
      ‖(beamClampedOp p).complexifyL2.resolvent z‖ ≤
        max ‖(leftClampedOp p).complexifyL2.resolvent z‖
          ‖(rightClampedOp p).complexifyL2.resolvent z‖ := by
  let Rl := (leftClampedOp p).complexifyL2.resolvent z
  let Rr := (rightClampedOp p).complexifyL2.resolvent z
  let e := beamComplexProdEquiv p
  let eP := WithLp.prodContinuousLinearEquiv 2 ℂ
    (WithLp 2 (Complexification (LeftBeamSpace p)))
    (WithLp 2 (Complexification (RightBeamSpace p)))
  let Rb : WithLp 2 (Complexification (BeamSpace p)) →L[ℂ]
      WithLp 2 (Complexification (BeamSpace p)) :=
    e.symm.toLinearIsometry.toContinuousLinearMap.comp
      (eP.symm.toContinuousLinearMap.comp ((Rl.prodMap Rr).comp
        (eP.toContinuousLinearMap.comp e.toLinearIsometry.toContinuousLinearMap)))
  have he_Rb : ∀ y, e (Rb y) = WithLp.toLp 2 (Rl (e y).fst, Rr (e y).snd) := fun y ↦ by
    change e (e.symm (WithLp.toLp 2 (Rl (e y).fst, Rr (e y).snd))) = _; rw [e.apply_symm_apply]
  have hmem : ∀ y, Rb y ∈ (beamClampedOp p).complexifyL2.domain := fun y ↦ by
    rw [LinearPMap.mem_complexifyL2_domain, mem_beamClampedOp_domain_iff_prod,
      mem_beamClampedOp_domain_iff_prod]
    have hl := ((leftClampedOp p).mem_complexifyL2_domain _).1
      (LinearPMap.resolvent_mem_domain hzl (e y).fst)
    have hr := ((rightClampedOp p).mem_complexifyL2_domain _).1
      (LinearPMap.resolvent_mem_domain hzr (e y).snd)
    have h1 : (Rb y).ofLp.re.fst = (Rl (e y).fst).ofLp.re :=
      congrArg (fun u ↦ u.fst.ofLp.re) (he_Rb y)
    have h2 : (Rb y).ofLp.re.snd = (Rr (e y).snd).ofLp.re :=
      congrArg (fun u ↦ u.snd.ofLp.re) (he_Rb y)
    have h3 : (Rb y).ofLp.im.fst = (Rl (e y).fst).ofLp.im :=
      congrArg (fun u ↦ u.fst.ofLp.im) (he_Rb y)
    have h4 : (Rb y).ofLp.im.snd = (Rr (e y).snd).ofLp.im :=
      congrArg (fun u ↦ u.snd.ofLp.im) (he_Rb y)
    rw [h1, h2, h3, h4]; exact ⟨⟨hl.1, hr.1⟩, ⟨hl.2, hr.2⟩⟩
  have hright : ∀ y, z • Rb y - (beamClampedOp p).complexifyL2 ⟨Rb y, hmem y⟩ = y := fun y ↦ by
    have hfst : (e (Rb y)).fst = Rl (e y).fst := congrArg (fun u ↦ u.fst) (he_Rb y)
    have hsnd : (e (Rb y)).snd = Rr (e y).snd := congrArg (fun u ↦ u.snd) (he_Rb y)
    apply e.injective
    rw [map_sub, map_smul, he_Rb, beamComplexProdEquiv_clampedOp p ⟨Rb y, hmem y⟩]
    apply WithLp.ofLp_injective 2; apply Prod.ext <;>
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
        WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    · have hsub : ∀ h, (⟨(e (Rb y)).fst, h⟩ : (leftClampedOp p).complexifyL2.domain) =
          ⟨Rl (e y).fst, LinearPMap.resolvent_mem_domain hzl (e y).fst⟩ := fun _ ↦ Subtype.ext hfst
      rw [hsub]; exact LinearPMap.smul_sub_apply_resolvent hzl (e y).fst
    · have hsub : ∀ h, (⟨(e (Rb y)).snd, h⟩ : (rightClampedOp p).complexifyL2.domain) =
          ⟨Rr (e y).snd, LinearPMap.resolvent_mem_domain hzr (e y).snd⟩ := fun _ ↦ Subtype.ext hsnd
      rw [hsub]; exact LinearPMap.smul_sub_apply_resolvent hzr (e y).snd
  have hleft : ∀ x : (beamClampedOp p).complexifyL2.domain,
      Rb (z • x.1 - (beamClampedOp p).complexifyL2 x) = x.1 := fun x ↦ by
    apply e.injective; rw [he_Rb, map_sub, map_smul, beamComplexProdEquiv_clampedOp p x]
    apply WithLp.ofLp_injective 2; apply Prod.ext <;>
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
        WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    · exact LinearPMap.resolvent_smul_sub_apply hzl ⟨(e x.1).fst, _⟩
    · exact LinearPMap.resolvent_smul_sub_apply hzr ⟨(e x.1).snd, _⟩
  have hiso : (beamClampedOp p).complexifyL2.IsResolventAt z Rb := ⟨hmem, hright, hleft⟩
  refine ⟨hiso.mem_resolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hiso]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hy : ‖y‖ ^ 2 = ‖(e y).fst‖ ^ 2 + ‖(e y).snd‖ ^ 2 := by
    rw [← e.norm_map y, WithLp.prod_norm_sq_eq_of_L2]
  calc ‖Rb y‖ ^ 2 = ‖Rl (e y).fst‖ ^ 2 + ‖Rr (e y).snd‖ ^ 2 := by
        rw [← e.norm_map (Rb y), he_Rb, WithLp.prod_norm_sq_eq_of_L2]; rfl
    _ ≤ (max ‖Rl‖ ‖Rr‖ * ‖(e y).fst‖) ^ 2 + (max ‖Rl‖ ‖Rr‖ * ‖(e y).snd‖) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((Rl.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2)
          (pow_le_pow_left₀ (norm_nonneg _) ((Rr.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2)
    _ = (max ‖Rl‖ ‖Rr‖ * ‖y‖) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, hy]; ring

/-! ### 5. Lemma 3.2: Exponential Stability and Resolvent Bounds -/

private lemma rightClampedOp_resolvent_imag_and_bound (p : SatelliteConstants) :
    (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ (rightClampedOp p).complexifyL2.resolventSet) ∧
      ∃ K : ℝ, ∀ ω : ℝ,
        ‖(rightClampedOp p).complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨hmem, K, hK⟩ := dampedWave_resolvent_imag p
  exact ⟨fun ω ↦ (resolvent_transport_of_linearIsometryEquiv (rightBeamComplexEquiv p)
      (rightBeamComplexEquiv_mem_domain_iff p) (rightBeamComplexEquiv_intertwines p) (hmem ω)).1,
    K, fun ω ↦ (resolvent_transport_of_linearIsometryEquiv (rightBeamComplexEquiv p)
      (rightBeamComplexEquiv_mem_domain_iff p) (rightBeamComplexEquiv_intertwines p)
      (hmem ω)).2.trans (hK ω)⟩

/-- For every `ω : ℝ`, `iω` belongs to `ρ(A_r)` of the clamped right solar-panel generator. -/
theorem imag_mem_resolventSet_rightClampedOp (p : SatelliteConstants) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ (rightClampedOp p).complexifyL2.resolventSet :=
  (rightClampedOp_resolvent_imag_and_bound p).1 ω

/-- The complex resolvent `R(iω, A_r)` is uniformly bounded on the imaginary axis `i ℝ`. -/
theorem exists_bound_resolvent_rightClampedOp (p : SatelliteConstants) :
    ∃ K > 0, ∀ ω : ℝ,
      ‖(rightClampedOp p).complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨K, hK⟩ := (rightClampedOp_resolvent_imag_and_bound p).2
  exact ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1),
    fun ω ↦ (hK ω).trans (le_max_left K 1)⟩

/-- The clamped right solar-panel semigroup `T_r(t)` is uniformly exponentially stable. -/
theorem rightBeamSemigroup_isUniformlyExponentiallyStable (p : SatelliteConstants) :
    (rightBeamSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  rw [OperatorSemigroup.contraction_isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
    (rightBeamSemigroup p), rightBeamSemigroup_generator p]
  obtain ⟨K, -, hK⟩ := exists_bound_resolvent_rightClampedOp p
  exact ⟨imag_mem_resolventSet_rightClampedOp p, K, hK⟩

/-- For every `ω : ℝ`, `iω` belongs to `ρ(A_l)` of the clamped left solar-panel generator. -/
theorem imag_mem_resolventSet_leftClampedOp (p : SatelliteConstants) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ (leftClampedOp p).complexifyL2.resolventSet :=
  (resolvent_transport_of_linearIsometryEquiv (leftBeamComplexEquiv p)
    (leftBeamComplexEquiv_mem_domain_iff p) (leftBeamComplexEquiv_intertwines p)
    (imag_mem_resolventSet_rightClampedOp p ω)).1

/-- The complex resolvent `R(iω, A_l)` is uniformly bounded on the imaginary axis `i ℝ`. -/
theorem exists_bound_resolvent_leftClampedOp (p : SatelliteConstants) :
    ∃ K > 0, ∀ ω : ℝ,
      ‖(leftClampedOp p).complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨K, hKpos, hK⟩ := exists_bound_resolvent_rightClampedOp p
  exact ⟨K, hKpos, fun ω ↦ (resolvent_transport_of_linearIsometryEquiv (leftBeamComplexEquiv p)
    (leftBeamComplexEquiv_mem_domain_iff p) (leftBeamComplexEquiv_intertwines p)
    (imag_mem_resolventSet_rightClampedOp p ω)).2.trans (hK ω)⟩

/-- The clamped left solar-panel semigroup `T_l(t)` is uniformly exponentially stable. -/
theorem leftBeamSemigroup_isUniformlyExponentiallyStable (p : SatelliteConstants) :
    (leftBeamSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  rw [OperatorSemigroup.contraction_isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
    (leftBeamSemigroup p), leftBeamSemigroup_generator p]
  obtain ⟨K, -, hK⟩ := exists_bound_resolvent_leftClampedOp p
  exact ⟨imag_mem_resolventSet_leftClampedOp p, K, hK⟩

/-- **Lemma 3.2**: `i ℝ ⊆ ρ(A_b)` for `A_b`. -/
theorem imag_mem_resolventSet_beamClampedOp (p : SatelliteConstants) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ (beamClampedOp p).complexifyL2.resolventSet :=
  (beamClampedOp_resolvent_of_components p (imag_mem_resolventSet_leftClampedOp p ω)
    (imag_mem_resolventSet_rightClampedOp p ω)).1

/-- **Lemma 3.2**: `sup_{ω ∈ ℝ} ‖R(iω, A_b)‖ < ∞`. -/
theorem exists_bound_resolvent_beamClampedOp (p : SatelliteConstants) :
    ∃ K > 0, ∀ ω : ℝ,
      ‖(beamClampedOp p).complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨Kl, hKl_pos, hKl⟩ := exists_bound_resolvent_leftClampedOp p
  obtain ⟨Kr, -, hKr⟩ := exists_bound_resolvent_rightClampedOp p
  exact ⟨max Kl Kr, lt_of_lt_of_le hKl_pos (le_max_left _ _), fun ω ↦
    (beamClampedOp_resolvent_of_components p (imag_mem_resolventSet_leftClampedOp p ω)
      (imag_mem_resolventSet_rightClampedOp p ω)).2.trans (max_le_max (hKl ω) (hKr ω))⟩

/-- The combined two-beam semigroup `T_b(t) = \mathrm{diag}(T_l(t), T_r(t))` is uniformly
exponentially stable. -/
theorem beamSemigroup_isUniformlyExponentiallyStable (p : SatelliteConstants) :
    (beamSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  rw [OperatorSemigroup.contraction_isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
    (beamSemigroup p), beamSemigroup_generator p]
  obtain ⟨K, -, hK⟩ := exists_bound_resolvent_beamClampedOp p
  exact ⟨imag_mem_resolventSet_beamClampedOp p, K, hK⟩

end Papers.arxiv_2204_03292
end
