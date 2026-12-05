module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.HomogeneousAsymptotics

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod

/-!
# Characteristic Decay and the Klein–Gordon–Fock Cauchy Problem

Formalizes Section 7 (`main.tex` lines 992–1048) of
M. N. Demchenko (`arXiv:2210.17413`): `characteristicRay`,
`homogeneousSolution_characteristic_decay(_atBot)`, `kgfUnscaledDensity(_cauchy_counterexample)`,
`spatialInvFourierTransform_spatialFourierTransform`, `kgfCauchyDensity`,
`isSchwartzOnMassShell_kgfCauchyDensity`, `contDiff_kgfCauchy`, `ultrahyperbolicOp_kgfCauchy`,
`kgfCauchy_initial_value`, `kgfCauchy_initial_deriv`, `kgfCauchy_timelike_asymp`,
`kgfCauchy_characteristic_decay(_atBot)`, `exists_nonvacuous_kgf_cauchy_and_characteristic_decay`.
Formalization notes: `main.tex:1009,1012` prints $M = -1$ (sharp $M = 2$); `main.tex:1021` prints
$u|_{t=0} = u_1$ for $\partial_t u|_{t=0} = u_1$; `main.tex:1027` omits $2\pi$ vs $(2\pi)^{-d-1}$.
-/

public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Gradient InnerProductSpace RealInnerProductSpace SchwartzMap

section CharacteristicDecay

/-- Characteristic ray $((s + q)\theta, s w)$ for unit $(\theta, w)$. -/
@[expose] def characteristicRay {d n : ℕ} (θ : sphere (0 : SpaceVec d) 1)
    (w : sphere (0 : TimeVec n) 1) (q s : ℝ) : SpacetimeVec d n :=
  ((s + q) • (θ : SpaceVec d), s • (w : TimeVec n))

lemma characteristicRay_def {d n : ℕ} (θ : sphere (0 : SpaceVec d) 1)
    (w : sphere (0 : TimeVec n) 1) (q s : ℝ) :
    characteristicRay θ w q s = ((s + q) • (θ : SpaceVec d), s • (w : TimeVec n)) := rfl

private abbrev CharLp (d n : ℕ) (u : sphere (0 : TimeVec n) 1) :=
  WithLp 2 (SpaceVec d × SphereTangent n u)
private instance instIsFiniteMeasureUnitSphereChar (n : ℕ) :
    IsFiniteMeasure (unitSphereMeasure n) := by rw [unitSphereMeasure_def]; infer_instance
private lemma norm_cexp_I (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma continuous_cexp_I_ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) : Continuous (fun a ↦ Complex.exp (Complex.I * ((f a : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hf))
private noncomputable def charLpFst (d n : ℕ) (u : sphere (0 : TimeVec n) 1) :
    CharLp d n u →L[ℝ] SpaceVec d :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap
private noncomputable def charLpSnd (d n : ℕ) (u : sphere (0 : TimeVec n) 1) :
    CharLp d n u →L[ℝ] SphereTangent n u :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap
private noncomputable def charBump : ContDiffBump (0 : ℝ) :=
  ⟨49 / 64, 55 / 64, by norm_num, by norm_num⟩
private noncomputable def charRadCap {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : ℝ := charBump (‖γ‖ ^ 2) * Real.sqrt (1 - ‖γ‖ ^ 2)
private lemma hasTemperateGrowth_charRadCap {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    (charRadCap u).HasTemperateGrowth := by
  have hb0 (γ : SphereTangent n u) (hγ : (55 / 64 : ℝ) < ‖γ‖ ^ 2) : charBump (‖γ‖ ^ 2) = 0 :=
    charBump.zero_of_le_dist <| by
      rw [Real.dist_eq, le_abs]; left; change (55 / 64 : ℝ) ≤ ‖γ‖ ^ 2 - 0; linarith
  refine ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ 1) fun γ hγ ↦
    mem_closedBall_zero_iff.mpr <| not_lt.mp fun _ ↦ hγ <| mul_eq_zero_of_left
      (hb0 γ (by nlinarith [norm_nonneg γ])) _).toSchwartzMap
    (contDiff_iff_contDiffAt.mpr fun γ₀ ↦ ?_)).hasTemperateGrowth
  by_cases hγ₀ : ‖γ₀‖ < 15 / 16
  · exact (charBump.contDiff.comp (contDiff_norm_sq ℝ)).contDiffAt.mul (((contDiff_const
      (c := (1 : ℝ))).sub (contDiff_norm_sq ℝ)).contDiffAt.sqrt (by nlinarith [norm_nonneg γ₀]))
  · push Not at hγ₀; refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds ((by norm_num :
      (55 / 64 : ℝ) < (15 / 16) ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hγ₀ 2))] with
      γ hγ using mul_eq_zero_of_left (hb0 γ hγ) _
private noncomputable def charSphereGraph {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : TimeVec n := (γ : TimeVec n) + charRadCap u γ • (u : TimeVec n)
private lemma charSphereGraph_eq_of_le {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ 7 / 8) : charSphereGraph u γ = sphereGraph u γ := by
  rw [charSphereGraph, charRadCap, sphereGraph_def, charBump.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    change ‖γ‖ ^ 2 ≤ (49 / 64 : ℝ); nlinarith [norm_nonneg γ]), one_mul]
private lemma hasTemperateGrowth_charSphereGraph {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    (charSphereGraph u).HasTemperateGrowth :=
  (SphereTangent n u).subtypeL.hasTemperateGrowth.add
    ((hasTemperateGrowth_charRadCap u).smul (.const (u : TimeVec n)))
private noncomputable def charPhaseLp {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (p : CharLp d n u) : ℝ :=
  ⟪θ, p.ofLp.1⟫_ℝ - ⟪(w : TimeVec n), charSphereGraph u p.ofLp.2⟫_ℝ * energyFactor m p.ofLp.1
private lemma hasPolyDerivativeBound_charPhaseLp {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1) :
    HasPolyDerivativeBound (charPhaseLp m θ w u) :=
  hasPolyDerivativeBound_of_hasTemperateGrowth (((innerSL ℝ θ).comp (charLpFst d n u)
    ).hasTemperateGrowth.sub (((innerSL ℝ (w : TimeVec n)).hasTemperateGrowth.comp
      ((hasTemperateGrowth_charSphereGraph u).comp (charLpSnd d n u).hasTemperateGrowth)).mul
      ((hasTemperateGrowth_energyFactor hm).comp (charLpFst d n u).hasTemperateGrowth)))
private noncomputable abbrev charJacS {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) : 𝓢(SphereTangent n u, ℝ) :=
  (hasCompactSupport_chartJacobianCut u hχ_supp).toSchwartzMap
    (contDiff_chartJacobianCut u hχ_cd hχ_supp)
private noncomputable def charChartAmp {d n : ℕ} (A : 𝓢(SpacetimeVec d n, ℂ))
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) : 𝓢(CharLp d n u, ℂ) :=
  let g : CharLp d n u → SpacetimeVec d n := fun p ↦ (p.ofLp.1, charSphereGraph u p.ofLp.2)
  have hg_tg : g.HasTemperateGrowth := by
    let inl := ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n)
    let inr := ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n)
    rw [show g = (inl.comp (charLpFst d n u) : CharLp d n u → SpacetimeVec d n) +
        fun p ↦ inr (charSphereGraph u (charLpSnd d n u p)) by
      ext p <;> simp [g, inl, inr, charLpFst, charLpSnd]]
    exact (inl.comp (charLpFst d n u)).hasTemperateGrowth.add
      (inr.hasTemperateGrowth.comp
        ((hasTemperateGrowth_charSphereGraph u).comp (charLpSnd d n u).hasTemperateGrowth))
  have hg_up : ∃ (k : ℕ) (C : ℝ), ∀ p : CharLp d n u, ‖p‖ ≤ C * (1 + ‖g p‖) ^ k :=
    ⟨1, 2, fun p ↦ by
      have h2sq : ‖p.ofLp.2‖ ^ 2 ≤ ‖charSphereGraph u p.ofLp.2‖ ^ 2 := by
        rw [charSphereGraph, norm_add_sq_real, inner_smul_right, real_inner_comm,
          inner_unit_sphereTangent, mul_zero, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_eq_abs, sq_abs, Submodule.norm_coe]
        linarith [sq_nonneg (charRadCap u p.ofLp.2)]
      have hg1 : ‖p.ofLp.1‖ ^ 2 ≤ ‖g p‖ ^ 2 := by gcongr; exact le_max_left _ _
      have hg2 : ‖charSphereGraph u p.ofLp.2‖ ^ 2 ≤ ‖g p‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
      have hsq : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
      rw [pow_one]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        (by nlinarith [norm_nonneg (g p)])⟩
  SchwartzMap.smulLeftCLM ℂ (fun p : CharLp d n u ↦
    ((charJacS u hχ_cd hχ_supp p.ofLp.2 : ℝ) : ℂ)) (A.compCLM ℂ hg_tg hg_up)
private lemma charChartAmp_apply {d n : ℕ} (A : 𝓢(SpacetimeVec d n, ℂ))
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) (p : CharLp d n u) :
    charChartAmp A u hχ_cd hχ_supp p =
      ((chartJacobianCut u χ p.ofLp.2 : ℝ) : ℂ) * A (p.ofLp.1, charSphereGraph u p.ofLp.2) := by
  have hc_tg : (fun p : CharLp d n u ↦ ((charJacS u hχ_cd hχ_supp p.ofLp.2 : ℝ) : ℂ)
      ).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp
    ((charJacS u hχ_cd hχ_supp).hasTemperateGrowth.comp (charLpSnd d n u).hasTemperateGrowth)
  dsimp only [charChartAmp]
  rw [SchwartzMap.smulLeftCLM_apply_apply hc_tg, SchwartzMap.compCLM_apply]; rfl
private lemma charPhase_grad_lower_bound {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (A : 𝓢(SpacetimeVec d n, ℂ)) (θ : sphere (0 : SpaceVec d) 1) (w u : sphere (0 : TimeVec n) 1)
    {χ : SphereTangent n u → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (p : CharLp d n u) (hp : p ∈ tsupport (charChartAmp A u hχ_cd hχ_supp : CharLp d n u → ℂ)) :
    (m ^ 2 / ((1 + m) * (2 + m))) * (1 + ‖p‖) ^ (-((2 : ℕ) : ℝ)) ≤
      ‖∇ (charPhaseLp m (θ : SpaceVec d) w u) p‖ := by
  have hγ_lt : ‖p.ofLp.2‖ < 7 / 8 := mem_ball_zero_iff.mp <| hχ_supp <|
    closure_minimal (t := (charLpSnd d n u) ⁻¹' tsupport χ) (fun q hq ↦
      tsupport_chartJacobianCut_subset u χ <| subset_tsupport _ fun h0 ↦ by
        change chartJacobianCut u χ q.ofLp.2 = 0 at h0
        exact (Function.mem_support.mp hq) <| by rw [charChartAmp_apply, h0]; simp)
      (isClosed_closure.preimage (charLpSnd d n u).continuous) hp
  let ξ := p.ofLp.1; let γ := p.ofLp.2; let θ₀ := (θ : SpaceVec d)
  let R := Real.sqrt (‖ξ‖ ^ 2 + m ^ 2); let Φ := charPhaseLp m θ₀ w u
  have hrad_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hθ : ‖θ₀‖ = 1 := norm_eq_of_mem_sphere θ
  let c : ℝ := ⟪(w : TimeVec n), sphereGraph u γ⟫_ℝ
  have hc_le : |c| ≤ 1 := by
    have hsg := norm_eq_of_mem_sphere ⟨sphereGraph u γ, sphereGraph_mem_sphere u (by linarith)⟩
    simpa [c, norm_eq_of_mem_sphere w, hsg] using abs_real_inner_le_norm w.1 (sphereGraph u γ)
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d)
    (SphereTangent n u)).toContinuousLinearMap
  let v : CharLp d n u := WithLp.toLp 2 (θ₀, 0)
  have hv_norm : ‖v‖ = 1 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2 v]; simp [v, hθ]
    nlinarith [norm_nonneg v]
  have hev : Φ =ᶠ[𝓝 p] chartPhase m θ₀ w u ∘ L := by
    filter_upwards [(isOpen_lt (continuous_norm.comp (charLpSnd d n u).continuous)
      continuous_const).mem_nhds hγ_lt] with q (hq : ‖q.ofLp.2‖ < 7 / 8)
    dsimp only [Φ, charPhaseLp, chartPhase_def, energyFactor_def, Function.comp_apply, L]
    rw [charSphereGraph_eq_of_le u hq.le]; rfl
  have hfd : fderiv ℝ Φ p v = 1 - c * ⟪ξ, θ₀⟫_ℝ / R := by
    have hdiff := (hasFDerivAt_chartPhase hm θ₀ w u ξ (by linarith)).differentiableAt
    rw [hev.fderiv_eq, (hdiff.hasFDerivAt.comp p L.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    change fderiv ℝ (chartPhase m θ₀ w u) (ξ, γ) (θ₀, 0) = _
    rw [fderiv_chartPhase_fst hm θ₀ w u ξ (by linarith), inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hθ, one_pow, starRingEnd_apply, star_trivial]
    dsimp only [R, c]; field_simp [hrad_pos.ne']
  have hge : 1 - ‖ξ‖ / R ≤ ‖∇ Φ p‖ := by
    have h1 : |1 - c * ⟪ξ, θ₀⟫_ℝ / R| ≤ ‖∇ Φ p‖ := by
      rw [← hfd, ← Real.norm_eq_abs]; exact ((fderiv ℝ Φ p).le_opNorm v).trans_eq
        (by rw [← toDual_gradient, LinearIsometryEquiv.norm_map, hv_norm, mul_one])
    have h2 : |c * ⟪ξ, θ₀⟫_ℝ / R| ≤ ‖ξ‖ / R := by
      rw [abs_div, abs_mul, abs_of_pos hrad_pos]; exact (div_le_div_of_nonneg_right (mul_le_mul
        hc_le ((abs_real_inner_le_norm ξ θ₀).trans_eq (by rw [hθ, mul_one])) (abs_nonneg _)
        zero_le_one) hrad_pos.le).trans_eq (by ring)
    linarith [le_abs_self (1 - c * ⟪ξ, θ₀⟫_ℝ / R), (abs_le.mp h2).2]
  have hξ_le : ‖ξ‖ ≤ ‖p‖ := (sq_le_sq₀ (norm_nonneg ξ) (norm_nonneg p)).mp
    (by rw [WithLp.prod_norm_sq_eq_of_L2 p]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hrad_ub : R ≤ ‖ξ‖ + m := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg ξ]⟩
  have hsq : R ^ 2 = ‖ξ‖ ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hden : R * (R + ‖ξ‖) ≤ (1 + m) * (2 + m) * (1 + ‖p‖) ^ 2 := (mul_le_mul (show R ≤
    (1 + m) * (1 + ‖p‖) by nlinarith [norm_nonneg p]) (show R + ‖ξ‖ ≤ (2 + m) * (1 + ‖p‖) by
      nlinarith [norm_nonneg p]) (by positivity) (by positivity)).trans_eq (by ring)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, div_div]
  exact ((div_le_div_of_nonneg_left (sq_nonneg m) (by positivity) hden).trans_eq
    (by field_simp [hrad_pos.ne', (by positivity : R + ‖ξ‖ ≠ 0)]; linarith)).trans hge
private lemma continuous_of_chart_cutoff_char {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (φ : sphere (0 : TimeVec n) 1 → ℝ) (hφ_cd : ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦
      sphereChartCutoff u γ * φ (sphereGraphPt u γ))) (hφ_supp : tsupport φ ⊆
      {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ}) :
    Continuous φ := by
  rw [continuous_iff_continuousAt]; intro σ₀; let u₀ := (u : TimeVec n)
  by_cases hσ₀ : 1 / 2 < ⟪u₀, (σ₀ : TimeVec n)⟫_ℝ
  · let proj_u : sphere (0 : TimeVec n) 1 → SphereTangent n u := fun σ ↦
      ⟨(σ : TimeVec n) - ⟪u₀, (σ : TimeVec n)⟫_ℝ • u₀, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        simp [inner_sub_left, inner_smul_left, u₀, norm_eq_of_mem_sphere, real_inner_comm]⟩
    have hproj : Continuous proj_u := Continuous.subtype_mk (continuous_subtype_val.sub
      (((innerSL ℝ u₀).continuous.comp continuous_subtype_val).smul continuous_const)) _
    refine (hφ_cd.continuous.comp hproj).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const ((innerSL ℝ u₀).continuous.comp
      continuous_subtype_val)).mem_nhds hσ₀] with σ (hσ : 1 / 2 < ⟪u₀, (σ : TimeVec n)⟫_ℝ)
    have hle1 : ⟪u₀, (σ : TimeVec n)⟫_ℝ ≤ 1 := by
      simpa [u₀, norm_eq_of_mem_sphere] using real_inner_le_norm u₀ (σ : TimeVec n)
    have hsq : ‖proj_u σ‖ ^ 2 = 1 - ⟪u₀, (σ : TimeVec n)⟫_ℝ ^ 2 := by
      dsimp [proj_u]; rw [norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere σ,
        show ‖u₀‖ = 1 from norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right, real_inner_comm (σ : TimeVec n)]; ring
    have hγ_le : ‖proj_u σ‖ ≤ Real.sqrt 3 / 2 := (sq_le_sq₀ (norm_nonneg _)
      (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith)
    have hsg_eq : sphereGraphPt u (proj_u σ) = σ := by
      ext j; rw [sphereGraphPt_coe_of_le u ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
        (by nlinarith)), sphereGraph_def, show 1 - ‖proj_u σ‖ ^ 2 = ⟪u₀, (σ : TimeVec n)⟫_ℝ ^ 2
        by linarith, Real.sqrt_sq (by linarith)]; simp [proj_u, u₀]
    simp [sphereChartCutoff_eq_one_of_norm_le u hγ_le, hsg_eq]
  · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun hm' ↦ hσ₀ (hφ_supp hm'))
private lemma norm_cexp_mul_schwartz_le {d n : ℕ} (A : 𝓢(SpacetimeVec d n, ℂ)) (x : ℝ)
    (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) :
    ‖Complex.exp (Complex.I * ((x : ℝ) : ℂ)) * A (ξ, (σ : TimeVec n))‖ ≤
      schwartzFunctional 0 (Module.finrank ℝ (SpaceVec d) + 1) A *
        (1 + ‖ξ‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) := by
  rw [norm_mul, norm_cexp_I, one_mul, mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div,
    le_div_iff₀' (by positivity), Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_right (by gcongr; exact le_max_left _ _) (norm_nonneg _)).trans
    (norm_apply_le_schwartzFunctional A 0 _ (ξ, (σ : TimeVec n)))
private lemma continuous_shellPhase_mul {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w : sphere (0 : TimeVec n) 1) (s : ℝ) : Continuous (fun r : SpaceVec d ×
      sphere (0 : TimeVec n) 1 ↦ s * shellPhase m θ w r.1 r.2) := by
  simp_rw [shellPhase_def]; fun_prop
private lemma integrable_cexp_mul_schwartz_prod_sphere {d n : ℕ}
    {φ : SpaceVec d × sphere (0 : TimeVec n) 1 → ℝ} (hφ : Continuous φ)
    (A : 𝓢(SpacetimeVec d n, ℂ)) : Integrable (fun r : SpaceVec d × sphere (0 : TimeVec n) 1 ↦
      Complex.exp (Complex.I * ((φ r : ℝ) : ℂ)) * A (r.1, (r.2 : TimeVec n)))
      ((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)) :=
  (((integrable_one_add_norm_rpow_neg (SpaceVec d)).const_mul _).mul_prod (integrable_const 1)
    ).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun r ↦ by simpa only [mul_one] using norm_cexp_mul_schwartz_le A (φ r) r.1 r.2)
private lemma continuous_shell_integral {d n : ℕ} {m : ℝ} (A : 𝓢(SpacetimeVec d n, ℂ))
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) (s : ℝ) : Continuous (fun σ :
      sphere (0 : TimeVec n) 1 ↦ ∫ ξ : SpaceVec d, Complex.exp (Complex.I *
        ((s * shellPhase m θ w ξ σ : ℝ) : ℂ)) * A (ξ, (σ : TimeVec n))) :=
  continuous_of_dominated (fun _ ↦ ((continuous_cexp_I_ofReal ((continuous_shellPhase_mul m θ w
    s).comp (continuous_id.prodMk continuous_const))).mul (A.continuous.comp
    (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    (fun σ ↦ ae_of_all _ fun ξ ↦ norm_cexp_mul_schwartz_le A _ ξ σ)
    ((integrable_one_add_norm_rpow_neg (SpaceVec d)).const_mul _)
    (ae_of_all _ fun _ ↦ (continuous_cexp_I_ofReal ((continuous_shellPhase_mul m θ w s).comp
      (continuous_const.prodMk continuous_id))).mul (A.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)))
private lemma char_chart_decay {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (A : 𝓢(SpacetimeVec d n, ℂ)) (θ : sphere (0 : SpaceVec d) 1)
    (w u : sphere (0 : TimeVec n) 1) (φ : sphere (0 : TimeVec n) 1 → ℝ)
    (hφ_cd : ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦ sphereChartCutoff u γ *
      φ (sphereGraphPt u γ))) (hφ_supp : tsupport φ ⊆ {σ : sphere (0 : TimeVec n) 1 | 1 / 2 <
      ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ}) (N : ℕ) :
    (fun s : ℝ ↦ ∫ σ : sphere (0 : TimeVec n) 1, ((φ σ : ℝ) : ℂ) * (∫ ξ : SpaceVec d,
      Complex.exp (Complex.I * ((s * shellPhase m (θ : SpaceVec d) w ξ σ : ℝ) : ℂ)) *
        A (ξ, (σ : TimeVec n))) ∂(unitSphereMeasure n)) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  let χ : SphereTangent n u → ℝ := fun γ ↦ sphereChartCutoff u γ * φ (sphereGraphPt u γ)
  have hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8) :=
    tsupport_mul_subset_left.trans (tsupport_sphereChartCutoff_subset u)
  refine (nonstationaryPhase_schwartz_decay (charChartAmp A u hφ_cd hχ_supp)
    (hasPolyDerivativeBound_charPhaseLp hm (θ : SpaceVec d) w u) (by positivity) (M := 2)
    (fun p hp ↦ charPhase_grad_lower_bound hm A θ w u hφ_cd hχ_supp p hp) N).congr'
    (Eventually.of_forall fun s ↦ Eq.symm ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; let J (σ : sphere (0 : TimeVec n) 1) : ℂ := ∫ ξ : SpaceVec d,
    Complex.exp (Complex.I * ((s * shellPhase m (θ : SpaceVec d) w ξ σ : ℝ) : ℂ)) *
      A (ξ, (σ : TimeVec n))
  have hstep1 : (∫ σ : sphere (0 : TimeVec n) 1, ((φ σ : ℝ) : ℂ) * J σ ∂(unitSphereMeasure n)) =
      ∫ γ : SphereTangent n u, ((chartJacobianCut u χ γ : ℝ) : ℂ) * J (sphereGraphPt u γ) := by
    by_cases hn2 : 2 ≤ n
    · rw [integral_sphere_chart_of_tsupport_subset (g := fun σ ↦ ((φ σ : ℝ) : ℂ) * J σ) hn2 u
        ((Complex.continuous_ofReal.comp (continuous_of_chart_cutoff_char u φ hφ_cd hφ_supp)).mul
          (continuous_shell_integral A (θ : SpaceVec d) w s))
        fun σ hσ ↦ hφ_supp <| closure_minimal (fun τ hτ ↦ subset_tsupport φ fun h0 ↦ by
          simp [h0] at hτ) isClosed_closure hσ]
      refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_); dsimp only
      by_cases hγ : ‖γ‖ ≤ 7 / 8
      · rw [chartJacobianCut_eq_of_le u χ hγ]; dsimp only [χ]; push_cast; ring
      · push Not at hγ; have hc0 : sphereChartCutoff u γ = 0 := image_eq_zero_of_notMem_tsupport
          fun hm' ↦ absurd (mem_ball_zero_iff.mp (tsupport_sphereChartCutoff_subset u hm'))
            (by linarith)
        rw [chartJacobianCut_def]; split_ifs <;> simp [χ, hc0]
    · obtain rfl : n = 1 := by omega
      rw [integral_sphere_one_dim u]
      have hneg0 : φ (-u) = 0 := image_eq_zero_of_notMem_tsupport fun hm' ↦ by
        have hlt : (1 / 2 : ℝ) < ⟪(u : TimeVec 1), -(u : TimeVec 1)⟫_ℝ := hφ_supp hm'
        rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at hlt
        linarith
      have := Module.finrank_zero_iff.mp (finrank_sphereTangent u)
      have hvol1 : (volume : Measure (SphereTangent 1 u)) univ = 1 := by
        have h0 := finrank_sphereTangent u
        rw [← (stdOrthonormalBasis ℝ (SphereTangent 1 u)
          ).measurePreserving_repr_symm.measure_preimage MeasurableSet.univ.nullMeasurableSet,
          preimage_univ]
        generalize Module.finrank ℝ (SphereTangent 1 u) = k0 at h0; subst h0
        rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
          MeasurableSet.univ.nullMeasurableSet, preimage_univ,
          show (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
          Measure.pi_univ]; simp
      simp only [hneg0, Complex.ofReal_zero, zero_mul, add_zero]
      rw [show (fun γ ↦ ((chartJacobianCut u χ γ : ℝ) : ℂ) * J (sphereGraphPt u γ)) =
        fun _ ↦ _ from funext fun γ ↦ by rw [Subsingleton.elim γ 0], integral_const,
        chartJacobianCut_eq_of_le u χ (γ := 0) (by norm_num)]
      simp [Measure.real, hvol1, χ, sphereChartCutoff_zero, sphereGraphPt_zero]
  let F_lp : CharLp d n u → ℂ := fun p ↦ charChartAmp A u hφ_cd hχ_supp p *
    Complex.exp (Complex.I * ((s * charPhaseLp m (θ : SpaceVec d) w u p : ℝ) : ℂ))
  have hF_lp_int : Integrable F_lp volume :=
    (charChartAmp A u hφ_cd hχ_supp).integrable.norm.mono'
      ((charChartAmp A u hφ_cd hχ_supp).continuous.mul (continuous_cexp_I_ofReal
        (continuous_const.mul (hasPolyDerivativeBound_charPhaseLp hm _ w u).1.continuous))
      ).aestronglyMeasurable (ae_of_all _ fun p ↦ by rw [norm_mul, norm_cexp_I, mul_one])
  rw [hstep1, ((WithLp.volume_preserving_toLp (SpaceVec d) (SphereTangent n u)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding F_lp).symm, Measure.volume_eq_prod,
    integral_prod_symm _ (by simpa [Function.comp_def, Measure.volume_eq_prod] using
      ((WithLp.volume_preserving_toLp (SpaceVec d) (SphereTangent n u)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr hF_lp_int)]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  dsimp only [J]; rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [F_lp]; rw [charChartAmp_apply]
  by_cases hγ : ‖γ‖ ≤ 7 / 8
  · rw [shellPhase_def, charPhaseLp, WithLp.ofLp_toLp, sphereGraphPt_coe_of_le u (by linarith),
      charSphereGraph_eq_of_le u hγ, energyFactor_def]; dsimp only [WithLp.ofLp_toLp]; ring
  · push Not at hγ; have hχ0 : χ γ = 0 := image_eq_zero_of_notMem_tsupport fun hm' ↦
      absurd (mem_ball_zero_iff.mp (hχ_supp hm')) (by linarith)
    rw [chartJacobianCut_def]; split_ifs <;> simp [hχ0]

/-- Rapid $O(|s|^{-N})$ decay along $((s+q)\theta, s w)$ as $s \to +\infty$. -/
theorem homogeneousSolution_characteristic_decay {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a)
    (θ : sphere (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1) (q : ℝ) (N : ℕ) :
    (fun s : ℝ ↦ homogeneousSolution m a (characteristicRay θ w q s)) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  obtain ⟨A, hA⟩ := ha
  let A_q := cexpPhaseMulSchwartz (hasPolyDerivativeBound_of_hasTemperateGrowth
    ((innerSL ℝ (θ : SpaceVec d)).comp
      (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))).hasTemperateGrowth) q A
  obtain ⟨χp, χm, k, u_away, ψ, hχp_cd, hχm_cd, hψ_cd, hsum, _, _, hχp_s, hχm_s, hψ_s⟩ :=
    exists_sphere_chart_partition w (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  have hχp_supp : tsupport χp ⊆ {σ | 1 / 2 < ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ} :=
    fun _ hσ ↦ lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1 - 1 / 8) (hχp_s hσ)
  have hχm_supp : tsupport χm ⊆
      {σ | 1 / 2 < ⟪((-w : sphere (0 : TimeVec n) 1) : TimeVec n), (σ : TimeVec n)⟫_ℝ} :=
    fun _ hσ ↦ lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1 - 1 / 8) (hχm_s hσ)
  let J (s : ℝ) (σ : sphere (0 : TimeVec n) 1) : ℂ := ∫ ξ : SpaceVec d, Complex.exp (Complex.I *
    ((s * shellPhase m (θ : SpaceVec d) w ξ σ : ℝ) : ℂ)) * A_q (ξ, (σ : TimeVec n))
  let T (φ : sphere (0 : TimeVec n) 1 → ℝ) (s : ℝ) : ℂ :=
    ∫ σ : sphere (0 : TimeVec n) 1, ((φ σ : ℝ) : ℂ) * J s σ ∂(unitSphereMeasure n)
  have hint (s : ℝ) (u) (φ : sphere (0 : TimeVec n) 1 → ℝ) (hφ_cd : ContDiff ℝ ∞ fun γ :
      SphereTangent n u ↦ sphereChartCutoff u γ * φ (sphereGraphPt u γ)) (hφ_supp : tsupport φ ⊆
      {σ | 1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ}) :
      Integrable (fun σ ↦ ((φ σ : ℝ) : ℂ) * J s σ) (unitSphereMeasure n) :=
    ((Complex.continuous_ofReal.comp (continuous_of_chart_cutoff_char u φ hφ_cd hφ_supp)).mul
      (continuous_shell_integral A_q (θ : SpaceVec d) w s)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdec : (fun s : ℝ ↦ (T χp s + T χm s) + ∑ i : Fin k, T (ψ i) s) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
    refine ((char_chart_decay hn hm A_q θ w w χp hχp_cd hχp_supp N).add
      (char_chart_decay hn hm A_q θ w (-w) χm hχm_cd hχm_supp N)).add ?_
    rw [show (fun s ↦ ∑ i : Fin k, T (ψ i) s) = ∑ i ∈ Finset.univ, T (ψ i) by ext; simp]
    exact Asymptotics.IsBigO.sum fun i _ ↦
      char_chart_decay hn hm A_q θ w (u_away i) (ψ i) (hψ_cd i) (fun σ hσ ↦ (hψ_s i hσ).1) N
  refine (hdec.const_mul_left (((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))))).congr'
    (Eventually.of_forall fun s ↦ Eq.symm ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [homogeneousSolution_def, characteristicRay_def]; congr 1
  trans (∫ σ : sphere (0 : TimeVec n) 1, J s σ ∂(unitSphereMeasure n))
  · rw [← integral_prod_symm _ (integrable_cexp_mul_schwartz_prod_sphere
      (continuous_shellPhase_mul m (θ : SpaceVec d) w s) A_q)]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    change _ = Complex.exp (Complex.I * ((s * shellPhase m (θ : SpaceVec d) w r.1 r.2 : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((q * ⟪(θ : SpaceVec d), r.1⟫_ℝ : ℝ) : ℂ)) * A (r.1, r.2))
    dsimp only; rw [hA r.1 r.2, shellPhase_def, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · have hpt (σ : sphere (0 : TimeVec n) 1) : J s σ = ((χp σ : ℝ) : ℂ) * J s σ +
        ((χm σ : ℝ) : ℂ) * J s σ + ∑ i : Fin k, ((ψ i σ : ℝ) : ℂ) * J s σ := by
      simpa [add_mul, Finset.sum_mul] using
        (congrArg (fun r : ℝ ↦ (r : ℂ) * J s σ) (hsum σ)).symm
    have h1 := hint s w χp hχp_cd hχp_supp; have h2 := hint s (-w) χm hχm_cd hχm_supp
    have h12 : Integrable (fun σ ↦ ((χp σ : ℝ) : ℂ) * J s σ + ((χm σ : ℝ) : ℂ) * J s σ)
        (unitSphereMeasure n) := h1.add h2
    have h3 : ∀ i ∈ Finset.univ, Integrable (fun σ ↦ ((ψ i σ : ℝ) : ℂ) * J s σ)
        (unitSphereMeasure n) := fun i _ ↦ hint s _ _ (hψ_cd i) fun _ hσ ↦ (hψ_s i hσ).1
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add h12 (integrable_finsetSum Finset.univ
      h3), integral_add h1 h2, integral_finset_sum_sphere Finset.univ _ h3]

/-- Rapid $O(|s|^{-N})$ decay along $((s+q)\theta, s w)$ as $s \to -\infty$. -/
theorem homogeneousSolution_characteristic_decay_atBot {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a)
    (θ : sphere (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1) (q : ℝ) (N : ℕ) :
    (fun s : ℝ ↦ homogeneousSolution m a (characteristicRay θ w q s)) =O[atBot]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) :=
  ((homogeneousSolution_characteristic_decay hn hm ha (-θ) (-w) (-q) N).comp_tendsto
    tendsto_neg_atBot_atTop).congr' (Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_apply]; congr 1
      ext <;> simp [characteristicRay_def, smul_neg, neg_smul]; ring)
    (Eventually.of_forall fun s ↦ by simp)

end CharacteristicDecay

section KleinGordonFockCauchy

private noncomputable def spatialFourierTransformSchwartz {d : ℕ} (v : 𝓢(SpaceVec d, ℂ)) :
    𝓢(SpaceVec d, ℂ) :=
  let s : SpaceVec d →L[ℝ] SpaceVec d := (2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ _
  (𝓕 v).compCLM ℂ s.hasTemperateGrowth ⟨1, 2 * Real.pi, fun ξ ↦ by
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [pow_one, mul_add, mul_one, show s ξ = (2 * Real.pi)⁻¹ • ξ from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpi.le), mul_inv_cancel_left₀ hpi.ne']; linarith⟩
private lemma spatialFourierTransformSchwartz_apply {d : ℕ} (v : 𝓢(SpaceVec d, ℂ))
    (ξ : SpaceVec d) : spatialFourierTransformSchwartz v ξ = spatialFourierTransform v ξ := by
  change (𝓕 (v : SpaceVec d → ℂ)) ((2 * Real.pi)⁻¹ • ξ) = _
  have hpi : 2 * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
  rw [spatialFourierTransform_def, Real.fourier_eq']; refine integral_congr_ae (ae_of_all _ ?_)
  intro y; dsimp only; rw [inner_smul_right, smul_eq_mul]; congr 2; push_cast; field_simp [hpi]
private lemma two_pi_zpow_succ (d : ℕ) : ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + 1 : ℤ))) *
    (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) ^ (-(d : ℤ)) := by
  have hne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
  rw [show -((d + 1 : ℤ)) = -(d : ℤ) + (-1 : ℤ) by ring, Complex.ofReal_mul, Complex.ofReal_ofNat,
    zpow_add₀ hne, zpow_neg_one, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Spatial Fourier inversion $(2\pi)^{-d} \int_{\mathbb{R}^d} e^{i\langle x, \xi \rangle}
\hat{v}(\xi)\,d\xi = v(x)$ for $v \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$. -/
theorem spatialInvFourierTransform_spatialFourierTransform {d : ℕ} (v : 𝓢(SpaceVec d, ℂ))
    (x : SpaceVec d) : ((2 * Real.pi : ℝ) : ℂ) ^ (-(d : ℤ)) * ∫ ξ : SpaceVec d,
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * spatialFourierTransform v ξ = v x := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : 2 * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi_pos.ne'
  have hrew : (fun ξ : SpaceVec d ↦ Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
      spatialFourierTransform v ξ) = fun ξ ↦ Complex.exp (((2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹
        • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * (𝓕 (v : SpaceVec d → ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
    ext ξ; rw [← spatialFourierTransformSchwartz_apply, inner_smul_right]; congr 2; push_cast
    field_simp [hpi_ne]
  have hscale := (volume : Measure (SpaceVec d)).integral_comp_smul_of_nonneg (fun η : SpaceVec d
    ↦ Complex.exp (((2 * Real.pi * ⟪x, η⟫_ℝ : ℝ) : ℂ) * Complex.I) * (𝓕 (v : SpaceVec d → ℂ)) η)
    (2 * Real.pi)⁻¹ (hR := inv_nonneg.mpr hpi_pos.le)
  have hinv_eq : (∫ η : SpaceVec d, Complex.exp (((2 * Real.pi * ⟪x, η⟫_ℝ : ℝ) : ℂ) *
      Complex.I) * (𝓕 (v : SpaceVec d → ℂ)) η) = (𝓕⁻ (𝓕 (v : SpaceVec d → ℂ))) x := by
    rw [Real.fourierInv_eq']; exact integral_congr_ae (ae_of_all _ fun η ↦ by
      dsimp only; rw [real_inner_comm x η, smul_eq_mul])
  rw [hrew, hscale, finrank_euclideanSpace_fin, Complex.real_smul, hinv_eq,
    v.continuous.fourierInv_fourier_eq v.integrable (𝓕 v).integrable]
  push_cast; norm_cast; rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]; field_simp [hpi_ne]

/-- Unscaled literal KGF mass-shell density without the $2\pi$ factor. -/
@[expose] noncomputable def kgfUnscaledDensity {d : ℕ} (m : ℝ) (u₀ u₁ : 𝓢(SpaceVec d, ℂ))
    (q : SpacetimeVec d 1) : ℂ :=
  ((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * spatialFourierTransform u₀ q.1 +
    ((q.2 0 / Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ) * Complex.I * spatialFourierTransform u₁ q.1

lemma kgfUnscaledDensity_def {d : ℕ} (m : ℝ) (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) (q : SpacetimeVec d 1) :
    kgfUnscaledDensity m u₀ u₁ q = ((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      spatialFourierTransform u₀ q.1 + ((q.2 0 / Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ) *
      Complex.I * spatialFourierTransform u₁ q.1 := rfl

/-- Repaired $n = 1$ Klein–Gordon–Fock Cauchy mass-shell density (`2π * kgfUnscaledDensity`). -/
@[expose] noncomputable def kgfCauchyDensity {d : ℕ} (m : ℝ) (u₀ u₁ : 𝓢(SpaceVec d, ℂ))
    (q : SpacetimeVec d 1) : ℂ := (2 * Real.pi : ℂ) * kgfUnscaledDensity m u₀ u₁ q

lemma kgfCauchyDensity_def {d : ℕ} (m : ℝ) (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) (q : SpacetimeVec d 1) :
    kgfCauchyDensity m u₀ u₁ q = (2 * Real.pi : ℂ) * kgfUnscaledDensity m u₀ u₁ q := rfl

lemma sphericalDensity_kgfCauchyDensity {d : ℕ} {m : ℝ} (hm : 0 < m)
    (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) (ξ : SpaceVec d) (σ : sphere (0 : TimeVec 1) 1) :
    sphericalDensity m (kgfCauchyDensity m u₀ u₁) ξ σ =
      (Real.pi : ℂ) * spatialFourierTransform u₀ ξ + (Real.pi : ℂ) * Complex.I *
        (((σ : TimeVec 1) 0 : ℝ) : ℂ) * (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) *
        spatialFourierTransform u₁ ξ := by
  have hpos : 0 < ‖ξ‖ ^ 2 + m ^ 2 := by positivity
  have hpow : ((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
      ((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]; norm_num
  rw [sphericalDensity_def, kgfCauchyDensity_def, kgfUnscaledDensity_def, shellPoint_def]
  simp only [Nat.cast_one, PiLp.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hpos).ne', mul_add,
    show (1 : ℂ) / 2 - 1 = (-1 / 2 : ℂ) by ring]
  linear_combination ((Real.pi : ℂ) * spatialFourierTransform u₀ ξ) * hpow

private noncomputable def kgfF0 {d : ℕ} (u₀ : 𝓢(SpaceVec d, ℂ)) : 𝓢(SpaceVec d, ℂ) :=
  (Real.pi : ℂ) • spatialFourierTransformSchwartz u₀
private lemma kgfF0_apply {d : ℕ} (u₀ : 𝓢(SpaceVec d, ℂ)) (ξ : SpaceVec d) :
    kgfF0 u₀ ξ = (Real.pi : ℂ) * spatialFourierTransform u₀ ξ := by
  change (Real.pi : ℂ) * spatialFourierTransformSchwartz u₀ ξ = _
  rw [spatialFourierTransformSchwartz_apply]
private noncomputable def kgfF1 {d : ℕ} (m : ℝ) (u₁ : 𝓢(SpaceVec d, ℂ)) : 𝓢(SpaceVec d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (Real.pi : ℂ) * Complex.I *
    (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ))) (spatialFourierTransformSchwartz u₁)
private lemma kgfF1_apply {d : ℕ} {m : ℝ} (hm : 0 < m) (u₁ : 𝓢(SpaceVec d, ℂ)) (ξ : SpaceVec d) :
    kgfF1 m u₁ ξ = (Real.pi : ℂ) * Complex.I * (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) *
      spatialFourierTransform u₁ ξ := by
  have htg : (fun ξ : SpaceVec d ↦ (Real.pi : ℂ) * Complex.I * (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^
      (-1 / 2 : ℂ))).HasTemperateGrowth := by
    simp_rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num]
    exact (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_energyFactor_cpow hm _)
  change SchwartzMap.smulLeftCLM ℂ _ (spatialFourierTransformSchwartz u₁) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, spatialFourierTransformSchwartz_apply, smul_eq_mul]

/-- The repaired Klein–Gordon–Fock Cauchy density belongs to $\mathcal{S}(\Sigma_m)$. -/
theorem isSchwartzOnMassShell_kgfCauchyDensity {d : ℕ} {m : ℝ} (hm : 0 < m)
    (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) : IsSchwartzOnMassShell m (kgfCauchyDensity m u₀ u₁) := by
  let b : ContDiffBump (0 : TimeVec 1) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let g₀ : 𝓢(TimeVec 1, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  let g₁ : 𝓢(TimeVec 1, ℝ) := SchwartzMap.smulLeftCLM ℝ (EuclideanSpace.proj (0 : Fin 1)) g₀
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ
    (SpaceVec d) (TimeVec 1)) (g₀.prodSMul (kgfF0 u₀) + g₁.prodSMul (kgfF1 m u₁)), fun ξ σ ↦ ?_⟩
  have hg₀ : g₀ (σ : TimeVec 1) = 1 :=
    b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (norm_eq_of_mem_sphere σ).le)
  have hg₁ : g₁ (σ : TimeVec 1) = (σ : TimeVec 1) 0 := by
    change SchwartzMap.smulLeftCLM ℝ (EuclideanSpace.proj (0 : Fin 1)) g₀ (σ : TimeVec 1) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (EuclideanSpace.proj (0 : Fin 1) :
      TimeVec 1 →L[ℝ] ℝ).hasTemperateGrowth, smul_eq_mul, hg₀, mul_one]; rfl
  change (g₀.prodSMul (kgfF0 u₀) + g₁.prodSMul (kgfF1 m u₁)) ((σ : TimeVec 1), ξ) = _
  simp only [add_apply, SchwartzMap.prodSMul_apply, Complex.real_smul, hg₀, hg₁,
    Complex.ofReal_one, kgfF0_apply, kgfF1_apply hm, sphericalDensity_kgfCauchyDensity hm]; ring

/-- Infinite differentiability (`ContDiff ℝ ∞`) of the Klein–Gordon–Fock Cauchy solution. -/
theorem contDiff_kgfCauchy {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 0 < m) (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) :
    ContDiff ℝ ∞ (homogeneousSolution m (kgfCauchyDensity m u₀ u₁)) :=
  contDiff_homogeneousSolution hd le_rfl hm (isSchwartzOnMassShell_kgfCauchyDensity hm u₀ u₁)

/-- The Klein–Gordon–Fock Cauchy solution satisfies $(\partial_t^2 - \Delta_x + m^2) u = 0$. -/
theorem ultrahyperbolicOp_kgfCauchy {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 0 < m)
    (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) (p : SpacetimeVec d 1) :
    ultrahyperbolicOp m (homogeneousSolution m (kgfCauchyDensity m u₀ u₁)) p = 0 :=
  ultrahyperbolicOp_homogeneousSolution hd le_rfl hm
    (isSchwartzOnMassShell_kgfCauchyDensity hm u₀ u₁) p

private noncomputable def kgfSpherePlus : sphere (0 : TimeVec 1) 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 1), by simp [EuclideanSpace.norm_eq]⟩
private lemma kgfCauchy_slice_repr {d : ℕ} {m : ℝ} (hm : 0 < m) (u₀ u₁ : 𝓢(SpaceVec d, ℂ))
    (x : SpaceVec d) (t : ℝ) :
    homogeneousSolution m (kgfCauchyDensity m u₀ u₁) (x, WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + 1 : ℤ))) * ∫ ξ : SpaceVec d,
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * (Complex.exp (-Complex.I *
            ((t * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) * (kgfF0 u₀ ξ + kgfF1 m u₁ ξ) +
          Complex.exp (Complex.I * ((t * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
            (kgfF0 u₀ ξ - kgfF1 m u₁ ξ)) := by
  obtain ⟨A, hA⟩ := isSchwartzOnMassShell_kgfCauchyDensity hm u₀ u₁
  let S_p := kgfF0 u₀ + kgfF1 m u₁; let S_m := kgfF0 u₀ - kgfF1 m u₁
  let v_t : TimeVec 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have hcont : Continuous (fun q : SpaceVec d × sphere (0 : TimeVec 1) 1 ↦
      ⟪x, q.1⟫_ℝ - ⟪v_t, (q.2 : TimeVec 1)⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) := by fun_prop
  have hint_prod := integrable_cexp_mul_schwartz_prod_sphere hcont A
  simp_rw [hA] at hint_prod
  let F (sgn : ℝ) (S : 𝓢(SpaceVec d, ℂ)) (ξ : SpaceVec d) : ℂ := Complex.exp (Complex.I *
    ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) * (Complex.exp (Complex.I * (((-sgn) * (t * Real.sqrt (‖ξ‖ ^ 2 +
      m ^ 2)) : ℝ) : ℂ)) * S ξ)
  have hslice (σ : sphere (0 : TimeVec 1) 1) (sgn : ℝ) (hσ : ⟪v_t, (σ : TimeVec 1)⟫_ℝ = sgn * t)
      (S : 𝓢(SpaceVec d, ℂ)) (hS : ∀ ξ, S ξ = sphericalDensity m (kgfCauchyDensity m u₀ u₁) ξ σ) :
      (∫ ξ : SpaceVec d, Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ - ⟪v_t, (σ : TimeVec 1)⟫_ℝ *
        Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) * sphericalDensity m (kgfCauchyDensity m u₀ u₁) ξ
        σ) = (∫ ξ : SpaceVec d, F sgn S ξ) ∧ Integrable (F sgn S) volume :=
    ⟨integral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only [F]; rw [← hS ξ, hσ, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring),
     S.integrable.norm.mono' (by dsimp only [F]; fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        dsimp only [F]; rw [norm_mul, norm_mul, norm_cexp_I, norm_cexp_I, one_mul, one_mul])⟩
  have hp := hslice kgfSpherePlus 1 (by simp [v_t, PiLp.inner_apply, kgfSpherePlus]) S_p
    fun ξ ↦ by
      change kgfF0 u₀ ξ + kgfF1 m u₁ ξ = _; rw [sphericalDensity_kgfCauchyDensity hm,
        show ((kgfSpherePlus : TimeVec 1) 0 : ℝ) = 1 from rfl, Complex.ofReal_one, mul_one,
        kgfF1_apply hm, kgfF0_apply]
  have hm_sl := hslice (-kgfSpherePlus) (-1) (by simp [v_t, PiLp.inner_apply, kgfSpherePlus]) S_m
    fun ξ ↦ by change kgfF0 u₀ ξ - kgfF1 m u₁ ξ = _; rw [sphericalDensity_kgfCauchyDensity hm,
      show (((-kgfSpherePlus : sphere (0 : TimeVec 1) 1) : TimeVec 1) 0 : ℝ) = -1 from rfl,
      Complex.ofReal_neg, Complex.ofReal_one, kgfF1_apply hm, kgfF0_apply]; ring
  rw [homogeneousSolution_def, integral_prod_symm _ hint_prod, integral_sphere_one_dim
    kgfSpherePlus, hp.1, hm_sl.1, ← integral_add hp.2 hm_sl.2]; congr 1
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
    simp only [F, S_p, S_m, add_apply, sub_apply, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_one, neg_neg, one_mul, neg_mul]; ring)

/-- Initial position $u(x, 0) = u_0(x)$ for the Klein–Gordon–Fock Cauchy mass-shell solution. -/
theorem kgfCauchy_initial_value {d : ℕ} {m : ℝ} (hm : 0 < m)
    (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) (x : SpaceVec d) :
    homogeneousSolution m (kgfCauchyDensity m u₀ u₁) (x, 0) = u₀ x := by
  rw [show (0 : TimeVec 1) = WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) by ext; simp,
    kgfCauchy_slice_repr hm u₀ u₁ x 0]
  simp_rw [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, show ∀ a b : ℂ,
    (a + b) + (a - b) = 2 * a from fun _ _ ↦ by ring, kgfF0_apply, show ∀ e u : ℂ, e * (2 *
    ((Real.pi : ℂ) * u)) = (2 * Real.pi : ℂ) * (e * u) from fun _ _ ↦ by ring]
  rw [integral_const_mul, ← mul_assoc, two_pi_zpow_succ,
    spatialInvFourierTransform_spatialFourierTransform]

/-- Initial velocity $\partial_t u(x, 0) = u_1(x)$ for the Klein–Gordon–Fock Cauchy solution. -/
theorem kgfCauchy_initial_deriv {d : ℕ} {m : ℝ} (hm : 0 < m)
    (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) (x : SpaceVec d) :
    deriv (fun t : ℝ ↦ homogeneousSolution m (kgfCauchyDensity m u₀ u₁)
      (x, WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) 0 = u₁ x := by
  let S_p := kgfF0 u₀ + kgfF1 m u₁; let S_m := kgfF0 u₀ - kgfF1 m u₁
  let ω₀ (ξ : SpaceVec d) : ℝ := Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)
  let e (ξ : SpaceVec d) : ℂ := Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))
  let F (t : ℝ) (ξ : SpaceVec d) : ℂ := e ξ * (Complex.exp (-Complex.I * ((t * ω₀ ξ : ℝ) : ℂ)) *
    S_p ξ + Complex.exp (Complex.I * ((t * ω₀ ξ : ℝ) : ℂ)) * S_m ξ)
  let F' (t : ℝ) (ξ : SpaceVec d) : ℂ := e ξ * ((-Complex.I * (ω₀ ξ : ℂ)) * Complex.exp
    (-Complex.I * ((t * ω₀ ξ : ℝ) : ℂ)) * S_p ξ + (Complex.I * (ω₀ ξ : ℂ)) * Complex.exp
      (Complex.I * ((t * ω₀ ξ : ℝ) : ℂ)) * S_m ξ)
  have hE : (fun ξ : SpaceVec d ↦ (energyFactor m ξ : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_energyFactor hm)
  let E (S : 𝓢(SpaceVec d, ℂ)) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ : SpaceVec d ↦ (energyFactor m ξ : ℂ)) S
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    (by dsimp only [F, e, ω₀]; fun_prop : Continuous _).aestronglyMeasurable
  have hF'0_eq : F' 0 = fun ξ ↦ (2 * Real.pi : ℂ) * (e ξ * spatialFourierTransform u₁ ξ) := by
    ext ξ; dsimp only [F', S_p, S_m]; have hpos : 0 < ‖ξ‖ ^ 2 + m ^ 2 := by positivity
    have hsq : (ω₀ ξ : ℂ) * (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) = 1 := by
      dsimp only [ω₀]; rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpos.le,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]; norm_num
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, add_apply,
      sub_apply, kgfF1_apply hm]
    linear_combination (-2 * Complex.I ^ 2 * (Real.pi : ℂ) * e ξ *
      spatialFourierTransform u₁ ξ) * hsq + (-2 * (Real.pi : ℂ) * e ξ *
      spatialFourierTransform u₁ ξ) * Complex.I_sq
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') univ_mem
    (Eventually.of_forall hF_meas) ((S_p.integrable.norm.add S_m.integrable.norm).mono'
      (hF_meas 0) (ae_of_all _ fun ξ ↦ by
        dsimp only [F, e]; rw [norm_mul, norm_cexp_I, one_mul]
        exact (norm_add_le _ _).trans (by simp)))
    (by rw [hF'0_eq]; simp_rw [← spatialFourierTransformSchwartz_apply]
        exact (by dsimp only [e]; fun_prop : Continuous _).aestronglyMeasurable)
    (by filter_upwards with ξ t _; dsimp only [F', ω₀, e]; rw [norm_mul, norm_cexp_I, one_mul]
        have hEn (S : 𝓢(SpaceVec d, ℂ)) : Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) * ‖S ξ‖ = ‖E S ξ‖ := by
          dsimp only [E]; rw [SchwartzMap.smulLeftCLM_apply_apply hE, smul_eq_mul, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (energyFactor_pos hm ξ).le, energyFactor_def]
        refine (norm_add_le _ _).trans ?_
        rw [show -Complex.I * ((t * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) : ℝ) : ℂ) = Complex.I *
          ((-(t * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) : ℝ) : ℂ) by push_cast; ring]
        simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, norm_cexp_I,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, Pi.add_apply, hEn]; linarith)
    ((E S_p).integrable.norm.add (E S_m).integrable.norm)
    (by filter_upwards with ξ t _
        have hdc (c : ℂ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * ((s * ω₀ ξ : ℝ) : ℂ)))
            ((c * (ω₀ ξ : ℂ)) * Complex.exp (c * ((t * ω₀ ξ : ℝ) : ℂ))) t := by
          simpa [mul_comm, mul_assoc] using ((((hasDerivAt_id t).mul_const
            (ω₀ ξ)).ofReal_comp).const_mul c).cexp
        exact ((((hdc (-Complex.I)).mul_const (S_p ξ)).add ((hdc Complex.I).mul_const
          (S_m ξ))).const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))).2
  simp_rw [kgfCauchy_slice_repr hm u₀ u₁ x]
  change deriv (fun t ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + 1 : ℤ))) * ∫ ξ, F t ξ) 0 = u₁ x
  rw [(hder.const_mul (((2 * Real.pi : ℝ) : ℂ) ^ (-((d + 1 : ℤ))))).deriv, hF'0_eq,
    integral_const_mul, ← mul_assoc, two_pi_zpow_succ,
    spatialInvFourierTransform_spatialFourierTransform]

/-- Case 1 counterexample: `kgfUnscaledDensity` fails $u(0,0) = u_0(0)$ by $(2\pi)^{-1}$. -/
theorem kgfUnscaledDensity_cauchy_counterexample {d : ℕ} {m : ℝ} (hm : 0 < m) :
    ∃ u₀ u₁ : 𝓢(SpaceVec d, ℂ),
      homogeneousSolution m (kgfUnscaledDensity m u₀ u₁) (0, 0) ≠ u₀ 0 := by
  let u₀ : 𝓢(SpaceVec d, ℂ) := SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  refine ⟨u₀, 0, fun h ↦ ?_⟩; have hu0 : u₀ 0 = 1 := by simp [u₀]
  have hrel : homogeneousSolution m (kgfCauchyDensity m u₀ 0) (0, 0) =
      (2 * Real.pi : ℂ) * homogeneousSolution m (kgfUnscaledDensity m u₀ 0) (0, 0) := by
    rw [homogeneousSolution_def, homogeneousSolution_def, mul_left_comm (2 * Real.pi : ℂ)]
    congr 1; rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only; rw [sphericalDensity_def, sphericalDensity_def, kgfCauchyDensity_def]; ring
  rw [kgfCauchy_initial_value hm u₀ 0 0, hu0, h, hu0, mul_one] at hrel
  linarith [Real.pi_gt_three, Complex.ofReal_injective (by simpa using hrel.symm :
    ((2 * Real.pi : ℝ) : ℂ) = ((1 : ℝ) : ℂ))]

/-- Timelike asymptotic expansion for the $n = 1$ Klein–Gordon–Fock Cauchy solution, expressing
$U_\pm(\theta, w)$ via $\hat{u}_0, \hat{u}_1$. -/
theorem kgfCauchy_timelike_asymp {d : ℕ} {m : ℝ} (hm : 0 < m) (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) :
    HasTimelikeAsymptotics m (homogeneousSolution m (kgfCauchyDensity m u₀ u₁))
      (fun q ↦ Complex.exp (Complex.I * ((Real.pi * (d : ℝ) / 4 : ℝ) : ℂ)) *
        (((m / (2 * Real.pi * Real.sqrt (1 - ‖q.1‖ ^ 2)) : ℝ) : ℂ) ^ ((d : ℂ) / 2)) *
        (spatialFourierTransform u₀ ((-m / Real.sqrt (1 - ‖q.1‖ ^ 2)) • q.1) /
            ((2 * Real.sqrt (1 - ‖q.1‖ ^ 2) : ℝ) : ℂ) -
          (((q.2 : TimeVec 1) 0 : ℝ) : ℂ) * Complex.I / ((2 * m : ℝ) : ℂ) *
            spatialFourierTransform u₁ ((-m / Real.sqrt (1 - ‖q.1‖ ^ 2)) • q.1)))
      (fun q ↦ Complex.exp (-Complex.I * ((Real.pi * (d : ℝ) / 4 : ℝ) : ℂ)) *
        (((m / (2 * Real.pi * Real.sqrt (1 - ‖q.1‖ ^ 2)) : ℝ) : ℂ) ^ ((d : ℂ) / 2)) *
        (spatialFourierTransform u₀ ((m / Real.sqrt (1 - ‖q.1‖ ^ 2)) • q.1) /
            ((2 * Real.sqrt (1 - ‖q.1‖ ^ 2) : ℝ) : ℂ) +
          (((q.2 : TimeVec 1) 0 : ℝ) : ℂ) * Complex.I / ((2 * m : ℝ) : ℂ) *
            spatialFourierTransform u₁ ((m / Real.sqrt (1 - ‖q.1‖ ^ 2)) • q.1))) := by
  have hasymp := homogeneousSolution_timelike_asymp le_rfl hm
    (isSchwartzOnMassShell_kgfCauchyDensity hm u₀ u₁)
  rw [hasTimelikeAsymptotics_iff] at hasymp ⊢; intro θ w
  have hα : 0 < 1 - ‖θ.1‖ ^ 2 := by nlinarith [norm_nonneg θ.1, mem_ball_zero_iff.mp θ.2]
  let r := Real.sqrt (1 - ‖θ.1‖ ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr hα
  have hcoeff (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      kgfCauchyDensity m u₀ u₁ ((sgn * m / r) • θ.1, (sgn * m / r) • (w : TimeVec 1)) /
          ((4 * Real.pi * m : ℝ) : ℂ) = spatialFourierTransform u₀ ((sgn * m / r) • θ.1) /
          ((2 * r : ℝ) : ℂ) + (sgn : ℂ) * (((w : TimeVec 1) 0 : ℝ) : ℂ) * Complex.I /
          ((2 * m : ℝ) : ℂ) * spatialFourierTransform u₁ ((sgn * m / r) • θ.1) := by
    have hsq : Real.sqrt (‖(sgn * m / r) • θ.1‖ ^ 2 + m ^ 2) = m / r := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ m / r)]; congr 1
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt hα.le]
      dsimp only [r]; rw [hsgn, div_pow, Real.sq_sqrt hα.le]; field_simp [hα.ne']; ring
    rw [kgfCauchyDensity_def, kgfUnscaledDensity_def]; dsimp only
    rw [show ((‖(sgn * m / r) • θ.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((m / r : ℝ) : ℂ) by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, hsq],
      show ((((sgn * m / r) • (w : TimeVec 1)) 0 / Real.sqrt (‖(sgn * m / r) • θ.1‖ ^ 2 + m ^ 2) :
        ℝ) : ℂ) = (sgn : ℂ) * (((w : TimeVec 1) 0 : ℝ) : ℂ) by
        rw [hsq, PiLp.smul_apply, smul_eq_mul]; push_cast; field_simp [hm.ne', hr_pos.ne']]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hr_pos.ne']; ring
  refine (hasymp θ w).congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  have hdiv : ∀ a b c d : ℂ, a / d * b * c = a * b * (c / d) := fun _ _ _ _ ↦ by ring
  dsimp only; refine congrArg (_ - _ * ·) (congrArg₂ (· + ·) (congrArg (· * _) ?_)
    (congrArg (· * _) ?_))
  · simp only [asymptoticCoeffPlus_def, paperFourierTransform_def, zero_apply, mul_zero,
      integral_zero, sub_zero, Nat.cast_one, sub_add_cancel, add_sub_cancel_right]
    have hp := hcoeff (-1) (by norm_num)
    simp only [neg_one_mul, Complex.ofReal_neg, Complex.ofReal_one, r] at hp
    rw [hdiv, hp]; ring
  · simp only [asymptoticCoeffMinus_def, paperFourierTransform_def, zero_apply, mul_zero,
      integral_zero, add_zero, Nat.cast_one, sub_add_cancel, add_sub_cancel_right]
    have hm' := hcoeff 1 (by norm_num); simp only [one_mul, Complex.ofReal_one, r] at hm'
    rw [hdiv, hm']

/-- Characteristic rapid decay as $s \to +\infty$ for the $n = 1$ KGF Cauchy solution. -/
theorem kgfCauchy_characteristic_decay {d : ℕ} {m : ℝ} (hm : 0 < m) (u₀ u₁ : 𝓢(SpaceVec d, ℂ))
    (θ : sphere (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec 1) 1) (q : ℝ) (N : ℕ) :
    (fun s : ℝ ↦ homogeneousSolution m (kgfCauchyDensity m u₀ u₁) (characteristicRay θ w q s))
      =O[atTop] (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) :=
  homogeneousSolution_characteristic_decay le_rfl hm
    (isSchwartzOnMassShell_kgfCauchyDensity hm u₀ u₁) θ w q N

/-- Characteristic rapid decay as $s \to -\infty$ for the $n = 1$ KGF Cauchy solution. -/
theorem kgfCauchy_characteristic_decay_atBot {d : ℕ} {m : ℝ} (hm : 0 < m)
    (u₀ u₁ : 𝓢(SpaceVec d, ℂ)) (θ : sphere (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec 1) 1)
    (q : ℝ) (N : ℕ) :
    (fun s : ℝ ↦ homogeneousSolution m (kgfCauchyDensity m u₀ u₁) (characteristicRay θ w q s))
      =O[atBot] (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) :=
  homogeneousSolution_characteristic_decay_atBot le_rfl hm
    (isSchwartzOnMassShell_kgfCauchyDensity hm u₀ u₁) θ w q N

/-- Joint intended-domain non-vacuity witness for $d = 1, m = 1$ with Gaussian Cauchy data. -/
theorem exists_nonvacuous_kgf_cauchy_and_characteristic_decay :
    ∃ (u₀ u₁ : 𝓢(SpaceVec 1, ℂ)) (θ : sphere (0 : SpaceVec 1) 1) (w : sphere (0 : TimeVec 1) 1),
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ IsSchwartzOnMassShell 1 (kgfCauchyDensity 1 u₀ u₁) ∧
      (∀ p : SpacetimeVec 1 1,
        ultrahyperbolicOp 1 (homogeneousSolution 1 (kgfCauchyDensity 1 u₀ u₁)) p = 0) ∧
      (∀ x : SpaceVec 1, homogeneousSolution 1 (kgfCauchyDensity 1 u₀ u₁) (x, 0) = u₀ x) ∧
      (∀ x : SpaceVec 1, deriv (fun t : ℝ ↦ homogeneousSolution 1
        (kgfCauchyDensity 1 u₀ u₁) (x, WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) 0 = u₁ x) ∧
      (∃ U_plus U_minus : SpaceVec 1 × sphere (0 : TimeVec 1) 1 → ℂ, HasTimelikeAsymptotics 1
        (homogeneousSolution 1 (kgfCauchyDensity 1 u₀ u₁)) U_plus U_minus ∧ U_plus (0, w) ≠ 0) ∧
      (∀ N : ℕ, (fun s : ℝ ↦ homogeneousSolution 1 (kgfCauchyDensity 1 u₀ u₁)
          (characteristicRay θ w 1 s)) =O[atTop] (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) ∧
        (fun s : ℝ ↦ homogeneousSolution 1 (kgfCauchyDensity 1 u₀ u₁)
          (characteristicRay θ w 1 s)) =O[atBot] (fun s : ℝ ↦ |s| ^ (-(N : ℝ)))) := by
  let u₀ : 𝓢(SpaceVec 1, ℂ) := SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  let θ : sphere (0 : SpaceVec 1) 1 := kgfSpherePlus; let w : sphere (0 : TimeVec 1) 1 := θ
  have hu0_ne : u₀ ≠ 0 := fun h ↦ by simpa [u₀] using DFunLike.congr_fun h 0
  refine ⟨u₀, u₀, θ, w, hu0_ne, hu0_ne, isSchwartzOnMassShell_kgfCauchyDensity zero_lt_one u₀ u₀,
    ultrahyperbolicOp_kgfCauchy le_rfl zero_lt_one u₀ u₀,
    kgfCauchy_initial_value zero_lt_one u₀ u₀, kgfCauchy_initial_deriv zero_lt_one u₀ u₀,
    ⟨_, _, kgfCauchy_timelike_asymp zero_lt_one u₀ u₀, ?_⟩, fun N ↦
      ⟨kgfCauchy_characteristic_decay zero_lt_one u₀ u₀ θ w 1 N,
       kgfCauchy_characteristic_decay_atBot zero_lt_one u₀ u₀ θ w 1 N⟩⟩
  have hft0 : spatialFourierTransform u₀ 0 = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [spatialFourierTransform_def]; simpa [u₀, finrank_euclideanSpace_fin] using
      GaussianFourier.integral_cexp_neg_mul_sq_norm (V := SpaceVec 1) (b := 1) (by norm_num)
  have hft_ne : spatialFourierTransform u₀ 0 ≠ 0 := hft0 ▸
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  dsimp only; simp only [smul_zero, norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one,
    mul_one, show ((w : TimeVec 1) 0 : ℝ) = 1 from rfl, Complex.ofReal_one, Complex.ofReal_ofNat,
    one_mul]
  refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by simp)) ?_
  rw [show ∀ z : ℂ, z / 2 - Complex.I / 2 * z = ((1 - Complex.I) / 2) * z from fun _ ↦ by ring]
  exact mul_ne_zero (fun h ↦ by have := congrArg Complex.re h; norm_num at this) hft_ne

end KleinGordonFockCauchy

end Papers.arxiv_2210_17413
