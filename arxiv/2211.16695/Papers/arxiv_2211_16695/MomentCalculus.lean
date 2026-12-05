module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojiang Zhang, Peng Song, Yi Shi, Min
   Tang, "A fully asymptotic preserving decomposed multi-group method for the
   frequency-dependent radiative transfer equations", arXiv:2211.16695 (v1),
   https://arxiv.org/abs/2211.16695, DOI: https://doi.org/10.1016/j.jcp.2023.112368. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16695.FreqCalculus

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Spherical Moments, Divergence, and Regularity Calculus (`arXiv:2211.16695v1`)

Reusable spherical angular-moment, divergence, gradient, and parametric differentiation helpers
shared across Sections 2–5 of Zhang, Song, Shi, and Tang (`arXiv:2211.16695v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter KineticTransport TauCeti.PDE
open scoped InnerProductSpace Topology

/-! ### 1. Spherical vector-valued averages and moment identities -/

/-- Vector-valued normalized spherical angular average `⟨v⟩ = (4π)⁻¹ ∫_{S²} v(Ω) dΩ`. -/
noncomputable def angAvgVec (v : Sphere3 → Space3) : Space3 :=
  (4 * Real.pi)⁻¹ • ∫ Ω, v Ω ∂sphereMeasure 3

/-- Unfolding lemma for `angAvgVec`. -/
theorem angAvgVec_def (v : Sphere3 → Space3) :
    angAvgVec v = (4 * Real.pi)⁻¹ • ∫ Ω, v Ω ∂sphereMeasure 3 := by rw [angAvgVec]

/-- Relating `4π * ⟨f⟩` to the spherical integral `∫_{S²} f dΩ`. -/
theorem four_pi_mul_angAvg (f : Sphere3 → ℝ) :
    4 * Real.pi * angAvg f = ∫ Ω, f Ω ∂sphereMeasure 3 := by
  rw [angAvg_def]
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- Linearity of `angAvg` for `Ω ↦ c * (d - f Ω)`. -/
theorem angAvg_const_mul_sub (c d : ℝ) {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3)) :
    angAvg (fun Ω ↦ c * (d - f Ω)) = c * (d - angAvg f) := by
  rw [angAvg_const_mul, angAvg_sub (integrable_const d) hf, angAvg_const]

/-- Exact vanishing of `∫_{S²} (⟨f⟩ - f(Ω)) dΩ`. -/
theorem integral_sphere_angAvg_sub_eq_zero {f : Sphere3 → ℝ}
    (hf : Integrable f (sphereMeasure 3)) :
    ∫ Ω, (angAvg f - f Ω) ∂sphereMeasure 3 = 0 := by
  rw [integral_sub (integrable_const _) hf, integral_const, smul_eq_mul,
    ← sphereArea_def, sphereArea_three, four_pi_mul_angAvg, sub_self]

/-- Continuity on compact `S²` implies `sphereMeasure 3`-integrability. -/
theorem integrable_of_continuous_sphere3 {E : Type*} [NormedAddCommGroup E]
    {f : Sphere3 → E} (hf : Continuous f) : Integrable f (sphereMeasure 3) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrability of `Ω ↦ f Ω * ⟪Ω, ξ⟫` from integrability of `f` on `S²`. -/
theorem integrable_mul_inner_sphere {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (ξ : Space3) : Integrable (fun Ω : Sphere3 ↦ f Ω * ⟪Ω.1, ξ⟫_ℝ) (sphereMeasure 3) :=
  (hf.norm.const_mul ‖ξ‖).mono'
    (hf.aestronglyMeasurable.mul
      (continuous_subtype_val.inner continuous_const).aestronglyMeasurable)
    (ae_of_all _ fun Ω ↦ by
      rw [norm_mul, mul_comm ‖ξ‖]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (by rw [mem_sphere_zero_iff_norm.mp Ω.2, one_mul])) (norm_nonneg _))

/-- Integrability of `Ω ↦ ⟪Ω, w⟫` on `S²`. -/
theorem integrable_sphere_inner (w : Space3) :
    Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, w⟫_ℝ) (sphereMeasure 3) :=
  integrable_of_continuous_sphere3 (continuous_subtype_val.inner continuous_const)

/-- Coordinate projection of `angAvgVec v`. -/
theorem angAvgVec_ofLp {v : Sphere3 → Space3} (hv : Integrable v (sphereMeasure 3))
    (i : Fin 3) : (angAvgVec v).ofLp i = angAvg (fun Ω ↦ (v Ω).ofLp i) := by
  rw [angAvgVec_def, PiLp.smul_apply, smul_eq_mul, angAvg_def]
  congr 1; exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hv).symm

/-- Isotropic second-moment vector identity `⟨(Ω · w) Ω⟩ = (1/3) w` on `S²`. -/
theorem angAvgVec_inner_smul_self (w : Space3) :
    angAvgVec (fun Ω ↦ ⟪Ω.1, w⟫_ℝ • Ω.1) = (1 / 3 : ℝ) • w := by
  have hint := integrable_of_continuous_sphere3 (f := fun Ω : Sphere3 ↦ ⟪Ω.1, w⟫_ℝ • Ω.1)
    (by fun_prop)
  ext i; rw [angAvgVec_ofLp hint i, PiLp.smul_apply, smul_eq_mul]
  rw [show (fun Ω : Sphere3 ↦ (⟪Ω.1, w⟫_ℝ • Ω.1).ofLp i) = fun Ω ↦ ⟪Ω.1, w⟫_ℝ *
    ⟪Ω.1, EuclideanSpace.single i (1 : ℝ)⟫_ℝ from funext fun Ω ↦ by
      simp [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right],
    angAvg_inner_mul_inner, EuclideanSpace.inner_single_right]; simp

/-- Vanishing of `⟨f Ω • Ω⟩` when each component average `⟨Ω_i f⟩` vanishes. -/
theorem angAvgVec_smul_sphere_eq_zero {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (h0 : ∀ i : Fin 3, angAvg (fun Ω ↦ Ω.1.ofLp i * f Ω) = 0) :
    angAvgVec (fun Ω ↦ f Ω • Ω.1) = 0 := by
  have hint : Integrable (fun Ω : Sphere3 ↦ f Ω • Ω.1) (sphereMeasure 3) :=
    hf.norm.mono' (hf.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
      (ae_of_all _ fun Ω ↦ by rw [norm_smul, mem_sphere_zero_iff_norm.mp Ω.2, mul_one])
  ext i; rw [angAvgVec_ofLp hint i, PiLp.zero_apply]
  simpa [PiLp.smul_apply, smul_eq_mul, mul_comm] using h0 i

/-- First moment `angR` of any constant spherical function vanishes. -/
theorem angR_const (c : ℝ) : angR (fun _ ↦ c) = 0 := by
  apply ext_inner_right ℝ; intro ξ
  rw [inner_angR (integrable_const c) ξ, angAvg_const_mul, angAvg_inner, mul_zero, mul_zero,
    inner_zero_left]

/-- Scalar homogeneity of `angR`. -/
theorem angR_const_mul (c : ℝ) {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3)) :
    angR (fun Ω ↦ c * f Ω) = c • angR f := by
  apply ext_inner_right ℝ; intro ξ
  rw [inner_angR (hf.const_mul c) ξ, inner_smul_left, starRingEnd_apply, star_trivial,
    inner_angR hf ξ]
  simp_rw [mul_assoc]; rw [angAvg_const_mul]; ring

/-- Additivity of `angR`. -/
theorem angR_add {f g : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) :
    angR (fun Ω ↦ f Ω + g Ω) = angR f + angR g := by
  apply ext_inner_right ℝ; intro ξ
  have hadd : Integrable (fun Ω : Sphere3 ↦ f Ω + g Ω) (sphereMeasure 3) := hf.add hg
  rw [inner_angR hadd ξ, inner_add_left, inner_angR hf ξ, inner_angR hg ξ]
  simp_rw [add_mul]
  rw [angAvg_add (integrable_mul_inner_sphere hf ξ) (integrable_mul_inner_sphere hg ξ)]; ring

/-- Subtraction linearity of `angR`. -/
theorem angR_sub {f g : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) :
    angR (fun Ω ↦ f Ω - g Ω) = angR f - angR g := by
  have heq : (fun Ω : Sphere3 ↦ f Ω - g Ω) = fun Ω ↦ f Ω + (-1 : ℝ) * g Ω :=
    funext fun _ ↦ by ring
  rw [heq, angR_add hf (hg.const_mul (-1)), angR_const_mul (-1) hg]; module

/-- Self-reproduction `angR (Ω ↦ ⟪Ω, w⟫) = w`. -/
theorem angR_inner_self (w : Space3) : angR (fun Ω ↦ ⟪Ω.1, w⟫_ℝ) = w := by
  apply ext_inner_right ℝ; intro ξ
  rw [inner_angR (integrable_sphere_inner w) ξ, angAvg_inner_mul_inner]; ring

/-- Coordinate formula `(angR f)_i = 3 ⟨Ω_i f⟩`. -/
theorem angR_ofLp {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3)) (i : Fin 3) :
    (angR f).ofLp i = 3 * angAvg (fun Ω ↦ Ω.1.ofLp i * f Ω) := by
  have h : ⟪angR f, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = (angR f).ofLp i := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [← h, inner_angR hf]
  congr 1; exact congrArg angAvg (funext fun Ω ↦ by
    rw [EuclideanSpace.inner_single_right]; simp [mul_comm])

/-- Vanishing of `⟨c • Ω⟩`. -/
theorem angAvgVec_const_smul_sphere (c : ℝ) : angAvgVec (fun Ω ↦ c • Ω.1) = 0 :=
  angAvgVec_smul_sphere_eq_zero (integrable_const c) fun i ↦ by
    rw [show (fun Ω : Sphere3 ↦ Ω.1.ofLp i * c) = fun Ω ↦
      c * ⟪Ω.1, EuclideanSpace.single i (1 : ℝ)⟫_ℝ from
        funext fun Ω ↦ by simp [EuclideanSpace.inner_single_right, mul_comm],
      angAvg_const_mul, angAvg_inner, mul_zero]

/-- Vanishing of `⟨Q(Ω) • Ω⟩` for `angQ f`. -/
theorem angAvgVec_angQ_smul_sphere {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3)) :
    angAvgVec (fun Ω ↦ angQ f Ω • Ω.1) = 0 := by
  refine angAvgVec_smul_sphere_eq_zero ?_ (angAvg_coord_mul_angQ_eq_zero hf)
  rw [show angQ f = fun Ω ↦ f Ω - angRho f - ⟪Ω.1, angR f⟫_ℝ from funext (angQ_eq f)]
  exact (hf.sub (integrable_const _)).sub (integrable_sphere_inner _)

/-! ### 2. Spatial divergence, gradient, and second-moment divergence helpers -/

private noncomputable def traceCLM : (Space3 →L[ℝ] Space3) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
    (ContinuousLinearMap.apply ℝ Space3 (EuclideanSpace.single i (1 : ℝ)))

private lemma pointwiseDiv_eq_traceCLM (F : Space3 → Space3) (x : Space3) :
    pointwiseDiv F x = traceCLM (fderiv ℝ F x) := by
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [traceCLM, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    EuclideanSpace.basisFun_apply]

/-- Additivity of `pointwiseDiv` for differentiable vector fields. -/
theorem pointwiseDiv_add {F₁ F₂ : Space3 → Space3} {x : Space3}
    (h₁ : DifferentiableAt ℝ F₁ x) (h₂ : DifferentiableAt ℝ F₂ x) :
    pointwiseDiv (fun y ↦ F₁ y + F₂ y) x = pointwiseDiv F₁ x + pointwiseDiv F₂ x := by
  simp_rw [pointwiseDiv_eq_traceCLM]; rw [fderiv_fun_add h₁ h₂, map_add]

/-- Scalar homogeneity of `pointwiseDiv` for differentiable vector fields. -/
theorem pointwiseDiv_const_smul (c : ℝ) {F : Space3 → Space3} {x : Space3}
    (hF : DifferentiableAt ℝ F x) :
    pointwiseDiv (fun y ↦ c • F y) x = c * pointwiseDiv F x := by
  simp_rw [pointwiseDiv_eq_traceCLM]; rw [fderiv_fun_const_smul hF c, map_smul, smul_eq_mul]

/-- Finite-sum linearity of `pointwiseDiv`. -/
theorem pointwiseDiv_sum {ι : Type*} (s : Finset ι) {F : ι → Space3 → Space3} {x : Space3}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pointwiseDiv (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, pointwiseDiv (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [pointwiseDiv_add (hF a (Finset.mem_insert_self a s))
        (DifferentiableAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Interchange of `pointwiseDiv` with a dominated parametric set integral over `ℝ`. -/
theorem pointwiseDiv_setIntegral {S : Set ℝ} {F : Space3 → ℝ → Space3}
    {bdF : ℝ → ℝ} {x : Space3} {r : ℝ} (hr : 0 < r)
    (hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict S))
    (hF_int : Integrable (F x) (volume.restrict S))
    (hdF_meas : AEStronglyMeasurable (fun ν : ℝ ↦ fderiv ℝ (fun y ↦ F y ν) x)
      (volume.restrict S))
    (hbdF_int : Integrable bdF (volume.restrict S))
    (hF_reg : ∀ᵐ ν ∂volume.restrict S, ∀ y ∈ Metric.ball x r,
      DifferentiableAt ℝ (fun z ↦ F z ν) y ∧ ‖fderiv ℝ (fun z ↦ F z ν) y‖ ≤ bdF ν) :
    ∫ ν in S, pointwiseDiv (fun y ↦ F y ν) x = pointwiseDiv (fun y ↦ ∫ ν in S, F y ν) x := by
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y ν ↦ fderiv ℝ (fun z ↦ F z ν) y)
    (Metric.ball_mem_nhds x hr) hF_meas hF_int hdF_meas
    (hF_reg.mono fun ν h y hy ↦ (h y hy).2) hbdF_int
    (hF_reg.mono fun ν h y hy ↦ (h y hy).1.hasFDerivAt)
  have hfderiv_int : Integrable (fun ν : ℝ ↦ fderiv ℝ (fun y ↦ F y ν) x) (volume.restrict S) :=
    hbdF_int.mono' hdF_meas (hF_reg.mono fun ν h ↦ (h x hx).2)
  rw [pointwiseDiv_eq_traceCLM, hderiv.fderiv,
    ← ContinuousLinearMap.integral_comp_comm traceCLM hfderiv_int]
  exact integral_congr_ae (ae_of_all _ fun ν ↦ pointwiseDiv_eq_traceCLM _ _)

/-- Interchange of `pointwiseDiv` and limits along uniformly convergent derivative filters. -/
theorem hasFDerivAt_and_tendsto_pointwiseDiv_of_tendstoUniformlyOnFilter {ι : Type*}
    {l : Filter ι} [NeBot l] {F : ι → Space3 → Space3}
    {F' : ι → Space3 → Space3 →L[ℝ] Space3} {G : Space3 → Space3}
    {G' : Space3 → Space3 →L[ℝ] Space3} {x : Space3}
    (hF' : TendstoUniformlyOnFilter F' G' l (𝓝 x))
    (hF : ∀ᶠ p : ι × Space3 in l ×ˢ 𝓝 x, HasFDerivAt (F p.1) (F' p.1 p.2) p.2)
    (hFG : ∀ᶠ y in 𝓝 x, Tendsto (fun a ↦ F a y) l (𝓝 (G y))) :
    HasFDerivAt G (G' x) x ∧ Tendsto (fun a ↦ pointwiseDiv (F a) x) l (𝓝 (pointwiseDiv G x)) := by
  obtain ⟨hG, hlim⟩ := hasFDerivAt_and_tendsto_fderiv_of_tendstoUniformlyOnFilter hF' hF hFG
  refine ⟨hG, ?_⟩; simp_rw [pointwiseDiv_eq_traceCLM]
  exact traceCLM.continuous.continuousAt.tendsto.comp hlim

/-- Scaling rule `∇ (y ↦ f (c • y)) x = c • ∇ f (c • x)`. -/
theorem gradient_comp_smul_apply (f : Space3 → ℝ) (c : ℝ) (x : Space3) :
    gradient (fun y ↦ f (c • y)) x = c • gradient f (c • x) := by
  change (InnerProductSpace.toDual ℝ Space3).symm (fderiv ℝ (f <| c • ·) x) =
    c • (InnerProductSpace.toDual ℝ Space3).symm (fderiv ℝ f (c • x))
  rw [fderiv_comp_smul c, map_smul]

/-- Coordinate component `(∇ f x)_i = Df(x)(e_i)`. -/
theorem gradient_apply_ofLp {f : Space3 → ℝ} {x : Space3} (i : Fin 3) :
    (gradient f x).ofLp i = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [← show ⟪EuclideanSpace.single i (1 : ℝ), gradient f x⟫_ℝ = (gradient f x).ofLp i from by
    rw [EuclideanSpace.inner_single_left]; simp,
    real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

/-- Adjoint formula `∇(y ↦ ⟪Ω, R y⟫) x = (DR(x))^* Ω`. -/
theorem gradient_inner_adjoint {R : Space3 → Space3} {x : Space3}
    (hR : DifferentiableAt ℝ R x) (Ω : Sphere3) :
    gradient (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x = (fderiv ℝ R x).adjoint Ω.1 := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (innerSL ℝ Ω.1).hasFDerivAt.comp x hR.hasFDerivAt
  refine h1.congr_fderiv ?_
  ext u; simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Chain rule for `∇ (z ↦ dimensionlessPlanck ν (T0 z)) y`. -/
theorem gradient_planck_comp {T0 : Space3 → ℝ} {y : Space3} {ν : ℝ}
    (hν : 0 < ν) (hT0 : 0 < T0 y) (hdiff : DifferentiableAt ℝ T0 y) :
    gradient (fun z ↦ dimensionlessPlanck ν (T0 z)) y =
      dimensionlessPlanckDerivT ν (T0 y) • gradient T0 y :=
  ((hasDerivAt_dimensionlessPlanck_temp hν hT0).comp_hasGradientAt
    hdiff.hasFDerivAt.hasGradientAt).gradient

/-- Chain rule for `∇ (z ↦ (T0 z)^4) y`. -/
theorem gradient_pow4_comp {T0 : Space3 → ℝ} {y : Space3}
    (hdiff : DifferentiableAt ℝ T0 y) :
    gradient (fun z ↦ (T0 z) ^ 4) y = (4 * (T0 y) ^ 3) • gradient T0 y :=
  ((by simpa using hasDerivAt_pow 4 (T0 y) :
    HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * (T0 y) ^ 3) (T0 y)).comp_hasGradientAt
    hdiff.hasFDerivAt.hasGradientAt).gradient

/-- Linearity of directional gradients for `(f - g) / ε`. -/
theorem gradient_sub_div_const {f g : Space3 → ℝ} {x : Space3} (ε : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (Ω : Sphere3) :
    ⟪Ω.1, gradient (fun y ↦ (f y - g y) / ε) x⟫_ℝ =
      ε⁻¹ * ⟪Ω.1, gradient f x⟫_ℝ - ε⁻¹ * ⟪Ω.1, gradient g x⟫_ℝ := by
  have hfun : (fun y ↦ (f y - g y) / ε) = ε⁻¹ • (f - g) := funext fun y ↦ div_eq_inv_mul _ _
  rw [hfun, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
    TauCeti.gradient_sub hf hg, inner_smul_right, inner_sub_right, mul_sub]

/-- Coordinate sum expansion `⟪Ω, ∇ f x⟫ = ∑ i, Ω_i Df(x)(e_i)`. -/
theorem inner_gradient_eq_sum {f : Space3 → ℝ} {x : Space3} (Ω : Sphere3) :
    ⟪Ω.1, gradient f x⟫_ℝ =
      ∑ i : Fin 3, Ω.1.ofLp i * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [star_trivial, gradient_apply_ofLp i, mul_comm]

/-- Spherical integrability of `Ω ↦ ⟪Ω, ∇ (y ↦ ⟪Ω, R y⟫) x⟫`. -/
theorem integrable_directional_grad_inner {R : Space3 → Space3} {x : Space3}
    (hR : DifferentiableAt ℝ R x) :
    Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x⟫_ℝ)
      (sphereMeasure 3) := by
  have heq : (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x⟫_ℝ) =
      fun Ω ↦ ⟪Ω.1, (fderiv ℝ R x).adjoint Ω.1⟫_ℝ :=
    funext fun Ω ↦ by rw [gradient_inner_adjoint hR Ω]
  rw [heq]
  exact integrable_of_continuous_sphere3
    (continuous_subtype_val.inner ((fderiv ℝ R x).adjoint.continuous.comp continuous_subtype_val))

/-- Differentiability of `y ↦ dimensionlessPlanck ν (T0 y)` when `T0 x > 0`. -/
theorem differentiableAt_planck_comp {T0 : Space3 → ℝ} {x : Space3} {ν : ℝ}
    (hν : 0 < ν) (hTx : 0 < T0 x) (hdx : DifferentiableAt ℝ T0 x) :
    DifferentiableAt ℝ (fun y ↦ dimensionlessPlanck ν (T0 y)) x :=
  (hasDerivAt_dimensionlessPlanck_temp hν hTx).differentiableAt.comp x hdx

/-- Differentiability of `y ↦ dimensionlessPlanckDerivT ν (T0 y)` when `T0 x > 0`. -/
theorem differentiableAt_planckDerivT_comp {T0 : Space3 → ℝ} {x : Space3} {ν : ℝ}
    (hν : 0 < ν) (hTx : 0 < T0 x) (hdx : DifferentiableAt ℝ T0 x) :
    DifferentiableAt ℝ (fun y ↦ dimensionlessPlanckDerivT ν (T0 y)) x := by
  have hden : T0 x ^ 2 * (Real.exp (ν / T0 x) - 1) ^ 2 ≠ 0 := by
    have : 0 < Real.exp (ν / T0 x) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hTx))
    positivity
  have heq : (fun s ↦ dimensionlessPlanckDerivT ν s) = fun s ↦ 15 / (4 * Real.pi ^ 5) *
      (ν ^ 4 * Real.exp (ν / s) / (s ^ 2 * (Real.exp (ν / s) - 1) ^ 2)) :=
    funext fun s ↦ dimensionlessPlanckDerivT_def ν s
  have hd_exp := ((differentiableAt_const ν).div differentiableAt_id hTx.ne').exp
  have hd_B1 : DifferentiableAt ℝ (fun s ↦ dimensionlessPlanckDerivT ν s) (T0 x) := by
    rw [heq]
    exact (((differentiableAt_const (ν ^ 4)).mul hd_exp).div
      ((differentiableAt_id.pow 2).mul ((hd_exp.sub_const 1).pow 2)) hden).const_mul _
  exact hd_B1.comp x hdx

/-- Additivity of `angAvg` over `Fin 3` sums. -/
theorem angAvg_sum_three {f : Fin 3 → Sphere3 → ℝ}
    (hf : ∀ i, Integrable (f i) (sphereMeasure 3)) :
    angAvg (fun Ω ↦ ∑ i : Fin 3, f i Ω) = ∑ i : Fin 3, angAvg (f i) := by
  simp only [Fin.sum_univ_three]
  rw [angAvg_add (f := fun Ω ↦ f 0 Ω + f 1 Ω) ((hf 0).add (hf 1)) (hf 2),
    angAvg_add (hf 0) (hf 1)]

/-! ### 3. Parametric differentiation under spherical integrals and second-moment divergence -/

/-- Local continuous-time-derivative regularity on a ball around `t` uniformly in `Ω ∈ S²`. -/
def SphereTimeReg (F : ℝ → Sphere3 → ℝ) (t : ℝ) : Prop :=
  ∃ r > 0, (∀ s ∈ Metric.ball t r, Continuous (F s)) ∧
    (∀ s ∈ Metric.ball t r, ∀ Ω, DifferentiableAt ℝ (fun u ↦ F u Ω) s) ∧
    ContinuousOn (fun p : ℝ × Sphere3 ↦ deriv (fun u ↦ F u p.2) p.1)
      (Metric.ball t r ×ˢ Set.univ)

/-- Unfolding lemma for `SphereTimeReg`. -/
@[simp] theorem sphereTimeReg_iff (F : ℝ → Sphere3 → ℝ) (t : ℝ) :
    SphereTimeReg F t ↔
      ∃ r > 0, (∀ s ∈ Metric.ball t r, Continuous (F s)) ∧
        (∀ s ∈ Metric.ball t r, ∀ Ω, DifferentiableAt ℝ (fun u ↦ F u Ω) s) ∧
        ContinuousOn (fun p : ℝ × Sphere3 ↦ deriv (fun u ↦ F u p.2) p.1)
          (Metric.ball t r ×ˢ Set.univ) :=
  Iff.rfl

/-- Local continuous-spatial-gradient regularity on a ball around `x` uniformly in `Ω ∈ S²`. -/
def SphereSpaceReg (G : Space3 → Sphere3 → ℝ) (x : Space3) : Prop :=
  ∃ r > 0, (∀ y ∈ Metric.ball x r, Continuous (G y)) ∧
    (∀ y ∈ Metric.ball x r, ∀ Ω, DifferentiableAt ℝ (fun z ↦ G z Ω) y) ∧
    ContinuousOn (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun z ↦ G z p.2) p.1)
      (Metric.ball x r ×ˢ Set.univ)

/-- Unfolding lemma for `SphereSpaceReg`. -/
@[simp] theorem sphereSpaceReg_iff (G : Space3 → Sphere3 → ℝ) (x : Space3) :
    SphereSpaceReg G x ↔
      ∃ r > 0, (∀ y ∈ Metric.ball x r, Continuous (G y)) ∧
        (∀ y ∈ Metric.ball x r, ∀ Ω, DifferentiableAt ℝ (fun z ↦ G z Ω) y) ∧
        ContinuousOn (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun z ↦ G z p.2) p.1)
          (Metric.ball x r ×ˢ Set.univ) :=
  Iff.rfl

/-- Continuity on `S²` of `Ω ↦ ⟪Ω, ∇_y G(y, Ω)⟫` under joint spatial gradient regularity. -/
theorem continuous_inner_gradient_of_reg {G : Space3 → Sphere3 → ℝ} {y x : Space3} {r : ℝ}
    (hy : y ∈ Metric.ball x r)
    (hdcont : ContinuousOn (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun z ↦ G z p.2) p.1)
      (Metric.ball x r ×ˢ Set.univ)) :
    Continuous (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun z ↦ G z Ω) y⟫_ℝ) := by
  have hfd : Continuous (fun Ω : Sphere3 ↦ fderiv ℝ (fun z ↦ G z Ω) y) :=
    hdcont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hy, trivial⟩
  have hterm : ∀ i : Fin 3, Continuous (fun Ω : Sphere3 ↦
      Ω.1.ofLp i * fderiv ℝ (fun z ↦ G z Ω) y (EuclideanSpace.single i (1 : ℝ))) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
      (hfd.clm_apply continuous_const)
  rw [show (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun z ↦ G z Ω) y⟫_ℝ) = fun Ω ↦
      (Ω.1.ofLp 0 * fderiv ℝ (fun z ↦ G z Ω) y (EuclideanSpace.single 0 (1 : ℝ)) +
       Ω.1.ofLp 1 * fderiv ℝ (fun z ↦ G z Ω) y (EuclideanSpace.single 1 (1 : ℝ))) +
       Ω.1.ofLp 2 * fderiv ℝ (fun z ↦ G z Ω) y (EuclideanSpace.single 2 (1 : ℝ)) from
    funext fun Ω ↦ by rw [inner_gradient_eq_sum (f := fun z ↦ G z Ω) Ω, Fin.sum_univ_three]]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

/-- Integrability on `S²` of `Ω ↦ ⟪Ω, ∇_y G(y, Ω)⟫` under `SphereSpaceReg`. -/
theorem integrable_inner_gradient_of_reg {G : Space3 → Sphere3 → ℝ} {x : Space3}
    (hx : SphereSpaceReg G x) :
    Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun z ↦ G z Ω) x⟫_ℝ) (sphereMeasure 3) := by
  obtain ⟨r, hr, _, _, hdcont⟩ := hx
  exact integrable_of_continuous_sphere3
    (continuous_inner_gradient_of_reg (Metric.mem_ball_self hr) hdcont)

/-- Time differentiation under any `Sphere3` Bochner integral. -/
theorem hasDerivAt_integral_sphere3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℝ → Sphere3 → E} {t : ℝ}
    (ht : ∃ r > 0, (∀ s ∈ Metric.ball t r, Continuous (V s)) ∧
      (∀ s ∈ Metric.ball t r, ∀ Ω, DifferentiableAt ℝ (fun u ↦ V u Ω) s) ∧
      ContinuousOn (fun p : ℝ × Sphere3 ↦ deriv (fun u ↦ V u p.2) p.1)
        (Metric.ball t r ×ˢ Set.univ)) :
    HasDerivAt (fun s ↦ ∫ Ω, V s Ω ∂sphereMeasure 3)
      (∫ Ω, deriv (fun u ↦ V u Ω) t ∂sphereMeasure 3) t := by
  obtain ⟨r, hr, hcont, hdiff, hdcont⟩ := ht
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall t (r / 2)).prod isCompact_univ).exists_bound_of_continuousOn
      (hdcont.mono (Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) Subset.rfl))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t (half_pos hr))
    (by filter_upwards [Metric.ball_mem_nhds t hr] with s hs
        exact (hcont s hs).aestronglyMeasurable)
    (integrable_of_continuous_sphere3 (hcont t (Metric.mem_ball_self hr)))
    (hdcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨Metric.mem_ball_self hr, trivial⟩).aestronglyMeasurable
    (ae_of_all _ fun Ω s hs ↦ (hM (s, Ω) ⟨Metric.ball_subset_closedBall hs, trivial⟩).trans
      (le_max_left _ _))
    (integrable_const (max M 0))
    (ae_of_all _ fun Ω s hs ↦ (hdiff s (Metric.ball_subset_ball (by linarith) hs) Ω).hasDerivAt)).2

/-- Differentiating `s ↦ angAvg (F s)` under `SphereTimeReg`. -/
theorem hasDerivAt_angAvg {F : ℝ → Sphere3 → ℝ} {t : ℝ} (ht : SphereTimeReg F t) :
    HasDerivAt (fun s ↦ angAvg (F s)) (angAvg (fun Ω ↦ deriv (fun u ↦ F u Ω) t)) t := by
  rw [sphereTimeReg_iff] at ht
  simpa only [angAvg_def] using (hasDerivAt_integral_sphere3 ht).const_mul (4 * Real.pi)⁻¹

/-- Differentiating `s ↦ angR (F s)` under `SphereTimeReg`. -/
theorem hasDerivAt_angR {F : ℝ → Sphere3 → ℝ} {t : ℝ} (ht : SphereTimeReg F t) :
    HasDerivAt (fun s ↦ angR (F s))
      ((3 : ℝ) • angAvgVec (fun Ω ↦ deriv (fun u ↦ F u Ω) t • Ω.1)) t := by
  rw [sphereTimeReg_iff] at ht
  obtain ⟨r, hr, hcont, hdiff, hdcont⟩ := ht
  let V : ℝ → Sphere3 → Space3 := fun s Ω ↦ F s Ω • Ω.1
  have hVd : ∀ s ∈ Metric.ball t r, ∀ Ω : Sphere3,
      deriv (fun u ↦ V u Ω) s = deriv (fun u ↦ F u Ω) s • Ω.1 := fun s hs Ω ↦
    ((hdiff s hs Ω).hasDerivAt.smul_const Ω.1).deriv
  have hres := (hasDerivAt_integral_sphere3 (V := V)
    ⟨r, hr, fun s hs ↦ (hcont s hs).smul continuous_subtype_val,
      fun s hs Ω ↦ (hdiff s hs Ω).smul_const Ω.1,
      (hdcont.smul (continuous_subtype_val.comp continuous_snd).continuousOn).congr
        fun ⟨s, Ω⟩ ⟨hs, _⟩ ↦ hVd s hs Ω⟩).const_smul (3 * (4 * Real.pi)⁻¹)
  change HasDerivAt (fun s ↦ (3 * (4 * Real.pi)⁻¹) • ∫ Ω, V s Ω ∂sphereMeasure 3) _ t at hres
  have hf : (fun s ↦ (3 * (4 * Real.pi)⁻¹) • ∫ Ω, V s Ω ∂sphereMeasure 3) =
      fun s ↦ angR (F s) :=
    funext fun s ↦ by rw [angR_def, sphereFirstMoment_def]
  have hd : (3 * (4 * Real.pi)⁻¹) • ∫ Ω, deriv (fun u ↦ V u Ω) t ∂sphereMeasure 3 =
      (3 : ℝ) • angAvgVec (fun Ω ↦ deriv (fun u ↦ F u Ω) t • Ω.1) := by
    rw [angAvgVec_def, smul_smul]; congr 1
    exact integral_congr_ae (ae_of_all _ fun Ω ↦ hVd t (Metric.mem_ball_self hr) Ω)
  rwa [hf, hd] at hres

/-- Spatial Fréchet derivative of `y ↦ angAvg (G y)` under `SphereSpaceReg`. -/
theorem hasFDerivAt_angAvg {G : Space3 → Sphere3 → ℝ} {x : Space3}
    (hx : SphereSpaceReg G x) :
    HasFDerivAt (fun y ↦ angAvg (G y))
      ((4 * Real.pi)⁻¹ • ∫ Ω, fderiv ℝ (fun z ↦ G z Ω) x ∂sphereMeasure 3) x := by
  rw [sphereSpaceReg_iff] at hx
  obtain ⟨r, hr, hcont, hdiff, hdcont⟩ := hx
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall x (r / 2)).prod isCompact_univ).exists_bound_of_continuousOn
      (hdcont.mono (Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) Subset.rfl))
  have hres := (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x (half_pos hr))
    (by filter_upwards [Metric.ball_mem_nhds x hr] with y hy
        exact (hcont y hy).aestronglyMeasurable)
    (integrable_of_continuous_sphere3 (hcont x (Metric.mem_ball_self hr)))
    (hdcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨Metric.mem_ball_self hr, trivial⟩).aestronglyMeasurable
    (ae_of_all _ fun Ω y hy ↦ (hM (y, Ω) ⟨Metric.ball_subset_closedBall hy, trivial⟩).trans
      (le_max_left _ _))
    (integrable_const (max M 0))
    (ae_of_all _ fun Ω y hy ↦ (hdiff y (Metric.ball_subset_ball (by linarith) hy) Ω).hasFDerivAt)
    ).const_smul (4 * Real.pi)⁻¹
  have heq : (4 * Real.pi)⁻¹ • (fun y ↦ ∫ Ω, G y Ω ∂sphereMeasure 3) = fun y ↦ angAvg (G y) :=
    funext fun y ↦ by simp [angAvg_def, smul_eq_mul]
  rwa [heq] at hres

/-- Stability of `SphereSpaceReg` under multiplication by a continuous `S²`-function `φ Ω`. -/
theorem spaceReg_mul_sphereFun {G : Space3 → Sphere3 → ℝ} {x : Space3} (φ : Sphere3 → ℝ)
    (hφ : Continuous φ) (hx : SphereSpaceReg G x) :
    SphereSpaceReg (fun y Ω ↦ φ Ω * G y Ω) x := by
  rw [sphereSpaceReg_iff] at hx ⊢
  obtain ⟨r, hr, hcont, hdiff, hdcont⟩ := hx
  exact ⟨r, hr, fun y hy ↦ hφ.mul (hcont y hy), fun y hy Ω ↦ (hdiff y hy Ω).const_mul (φ Ω),
    ((hφ.comp continuous_snd).continuousOn.smul hdcont).congr fun ⟨y, Ω⟩ ⟨hy, _⟩ ↦
      fderiv_const_mul (hdiff y hy Ω) (φ Ω)⟩

/-- Directional spatial derivative of `y ↦ angAvg (G y)` under `SphereSpaceReg`. -/
theorem fderiv_angAvg_apply {G : Space3 → Sphere3 → ℝ} {x : Space3} (hx : SphereSpaceReg G x)
    (v : Space3) :
    fderiv ℝ (fun y ↦ angAvg (G y)) x v =
      angAvg (fun Ω ↦ fderiv ℝ (fun z ↦ G z Ω) x v) := by
  have hx' := hx
  rw [sphereSpaceReg_iff] at hx
  obtain ⟨r, hr, _, _, hdcont⟩ := hx
  rw [(hasFDerivAt_angAvg hx').fderiv, smul_apply, smul_eq_mul, angAvg_def]
  have hint := integrable_of_continuous_sphere3 (hdcont.comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨Metric.mem_ball_self hr, trivial⟩)
  congr 1; exact ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint).symm

/-- Directional spatial derivative of `y ↦ ⟨φ(Ω) G(y, Ω)⟩` under `SphereSpaceReg`. -/
theorem fderiv_angAvg_mul {G : Space3 → Sphere3 → ℝ} {x : Space3} (hx : SphereSpaceReg G x)
    (φ : Sphere3 → ℝ) (hφ : Continuous φ) (v : Space3) :
    fderiv ℝ (fun y ↦ angAvg (fun Ω ↦ φ Ω * G y Ω)) x v =
      angAvg (fun Ω ↦ φ Ω * fderiv ℝ (fun y ↦ G y Ω) x v) := by
  rw [fderiv_angAvg_apply (spaceReg_mul_sphereFun φ hφ hx) v]
  rw [sphereSpaceReg_iff] at hx
  obtain ⟨r, hr, _, hdiff, _⟩ := hx
  congr 1; funext Ω
  rw [fderiv_const_mul (hdiff x (Metric.mem_ball_self hr) Ω) (φ Ω), smul_apply, smul_eq_mul]

/-- Differentiability of `y ↦ angR (G y)` under `SphereSpaceReg`. -/
theorem differentiableAt_angR_of_spaceReg {G : Space3 → Sphere3 → ℝ} {x : Space3}
    (hx : SphereSpaceReg G x) : DifferentiableAt ℝ (fun y ↦ angR (G y)) x := by
  have hx' := hx
  rw [sphereSpaceReg_iff] at hx'
  obtain ⟨r, hr, hcont, _, _⟩ := hx'
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt.comp x (differentiableAt_pi.mpr
    fun i ↦ ?_)
  have hφ : Continuous (fun Ω : Sphere3 ↦ Ω.1.ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  exact ((hasFDerivAt_angAvg (spaceReg_mul_sphereFun _ hφ hx)).differentiableAt.const_mul 3
    ).congr_of_eventuallyEq (Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦
      angR_ofLp (integrable_of_continuous_sphere3 (hcont y hy)) i)

/-- Zeroth-moment transport identity `⟨Ω · ∇G⟩ = (1/3) ∇ · R(G)`. -/
theorem angAvg_inner_gradient_ang_decomp {G : Space3 → Sphere3 → ℝ} {x : Space3}
    (hx : SphereSpaceReg G x) :
    angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ G y Ω) x⟫_ℝ) =
      (1 / 3 : ℝ) * pointwiseDiv (fun y ↦ angR (G y)) x := by
  have hx' := hx
  rw [sphereSpaceReg_iff] at hx'
  obtain ⟨r, hr, hcont, _, hdcont⟩ := hx'
  have hfd_cont : Continuous (fun Ω : Sphere3 ↦ fderiv ℝ (fun y ↦ G y Ω) x) :=
    hdcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨Metric.mem_ball_self hr, trivial⟩
  have hsum_int : ∀ i : Fin 3, Integrable (fun Ω : Sphere3 ↦
      Ω.1.ofLp i * fderiv ℝ (fun y ↦ G y Ω) x (EuclideanSpace.single i 1)) (sphereMeasure 3) :=
    fun i ↦ integrable_of_continuous_sphere3
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
        (hfd_cont.clm_apply continuous_const))
  rw [show (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ G y Ω) x⟫_ℝ) = fun Ω ↦ ∑ i : Fin 3,
      Ω.1.ofLp i * fderiv ℝ (fun y ↦ G y Ω) x (EuclideanSpace.single i 1) from
    funext fun Ω ↦ inner_gradient_eq_sum (f := fun y ↦ G y Ω) Ω,
    pointwiseDiv_eq_sum (differentiableAt_angR_of_spaceReg hx), angAvg_sum_three hsum_int,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hφ : Continuous (fun Ω : Sphere3 ↦ Ω.1.ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  have hev : (fun y ↦ (angR (G y)).ofLp i) =ᶠ[𝓝 x]
      fun y ↦ 3 * angAvg (fun Ω ↦ Ω.1.ofLp i * G y Ω) :=
    Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦
      angR_ofLp (integrable_of_continuous_sphere3 (hcont y hy)) i
  rw [hev.fderiv_eq, fderiv_const_mul (hasFDerivAt_angAvg (spaceReg_mul_sphereFun _ hφ hx)
    ).differentiableAt, smul_apply, smul_eq_mul, fderiv_angAvg_mul hx _ hφ]; ring

/-- Scaled form `∇ · ((1/3) R(G)) = ⟨Ω · ∇G⟩`. -/
theorem pointwiseDiv_third_angR {G : Space3 → Sphere3 → ℝ} {x : Space3}
    (hx : SphereSpaceReg G x) :
    pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (G y)) x =
      angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ G y Ω) x⟫_ℝ) := by
  rw [pointwiseDiv_const_smul (1 / 3 : ℝ) (differentiableAt_angR_of_spaceReg hx),
    angAvg_inner_gradient_ang_decomp hx]

/-- Second-moment tensor formula `K_{Q(y)} = ⟨Ω ⊗ Ω G(y)⟩ - (1/3) δ_{ij} ρ(y)` near `x`. -/
theorem angSecondMoment_angQ_eventuallyEq {G : Space3 → Sphere3 → ℝ} {x : Space3}
    (hx : SphereSpaceReg G x) (i j : Fin 3) :
    (fun y ↦ angSecondMoment (angQ (G y)) i j) =ᶠ[𝓝 x]
      fun y ↦ angAvg (fun Ω ↦ (Ω.1.ofLp i * Ω.1.ofLp j) * G y Ω) -
        (if i = j then (1 / 3 : ℝ) else 0) * angRho (G y) := by
  rw [sphereSpaceReg_iff] at hx
  obtain ⟨r, hr, hcont, _, _⟩ := hx
  let φ : Sphere3 → ℝ := fun Ω ↦ Ω.1.ofLp i * Ω.1.ofLp j
  have hφ : Continuous φ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  rw [angSecondMoment_def]
  have h1 : Integrable (fun Ω : Sphere3 ↦ φ Ω * G y Ω) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (hφ.mul (hcont y hy))
  have h2a : Integrable (fun Ω : Sphere3 ↦ φ Ω * angRho (G y)) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (hφ.mul continuous_const)
  have h2b : Integrable (fun Ω : Sphere3 ↦ φ Ω * ⟪Ω.1, angR (G y)⟫_ℝ) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (hφ.mul (continuous_subtype_val.inner continuous_const))
  have h3 : angAvg (fun Ω ↦ φ Ω * ⟪Ω.1, angR (G y)⟫_ℝ) = 0 := by
    simpa [φ, EuclideanSpace.inner_single_right] using angAvg_triple_inner_eq_zero
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) (angR (G y))
  have h4 : angAvg (fun Ω ↦ φ Ω * angRho (G y)) =
      (if i = j then (1 / 3 : ℝ) else 0) * angRho (G y) := by
    rw [show (fun Ω : Sphere3 ↦ φ Ω * angRho (G y)) = fun Ω ↦ angRho (G y) * φ Ω from
      funext fun _ ↦ mul_comm _ _, angAvg_const_mul, angAvg_coord_mul_coord, mul_comm]
  have h2 : Integrable (fun Ω : Sphere3 ↦ φ Ω * angRho (G y) + φ Ω * ⟪Ω.1, angR (G y)⟫_ℝ)
      (sphereMeasure 3) := h2a.add h2b
  rw [show (fun Ω : Sphere3 ↦ Ω.1.ofLp i * Ω.1.ofLp j * angQ (G y) Ω) = fun Ω ↦
      φ Ω * G y Ω - (φ Ω * angRho (G y) + φ Ω * ⟪Ω.1, angR (G y)⟫_ℝ) from funext fun Ω ↦ by
      rw [angQ_eq]; simp only [φ]; ring,
    angAvg_sub h1 h2, angAvg_add h2a h2b, h3, h4, add_zero]

/-- Divergence vector of the second-moment tensor:
`(divSecondMoment Q x)_i = ∑ j, ∂_j (angSecondMoment (Q ·) i j)(x)`. -/
noncomputable def divSecondMoment (Q : Space3 → Sphere3 → ℝ) (x : Space3) : Space3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i ↦
    ∑ j : Fin 3, fderiv ℝ (fun y ↦ angSecondMoment (Q y) i j) x (EuclideanSpace.single j 1))

/-- Coordinate formula for `divSecondMoment`. -/
@[simp] theorem divSecondMoment_ofLp (Q : Space3 → Sphere3 → ℝ) (x : Space3) (i : Fin 3) :
    (divSecondMoment Q x).ofLp i =
      ∑ j : Fin 3, fderiv ℝ (fun y ↦ angSecondMoment (Q y) i j) x (EuclideanSpace.single j 1) := by
  rw [divSecondMoment]; rfl

/-- First-moment transport identity `⟨(Ω · ∇G) Ω⟩ = (1/3) ∇ρ + ∇ · K_Q`. -/
theorem angAvgVec_inner_gradient_ang_decomp {G : Space3 → Sphere3 → ℝ} {x : Space3}
    (hx : SphereSpaceReg G x) :
    angAvgVec (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ G y Ω) x⟫_ℝ • Ω.1) =
      (1 / 3 : ℝ) • gradient (fun y ↦ angRho (G y)) x + divSecondMoment (fun y ↦ angQ (G y)) x := by
  have hx' := hx
  rw [sphereSpaceReg_iff] at hx'
  obtain ⟨r, hr, _, _, hdcont⟩ := hx'
  have hfd_cont : Continuous (fun Ω : Sphere3 ↦ fderiv ℝ (fun y ↦ G y Ω) x) :=
    hdcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨Metric.mem_ball_self hr, trivial⟩
  have hvec_cont : Continuous (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ G y Ω) x⟫_ℝ • Ω.1) :=
    (continuous_inner_gradient_of_reg (Metric.mem_ball_self hr) hdcont).smul continuous_subtype_val
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, divSecondMoment_ofLp,
    angAvgVec_ofLp (integrable_of_continuous_sphere3 hvec_cont) i]
  have hterm_int : ∀ j : Fin 3, Integrable (fun Ω : Sphere3 ↦
      (Ω.1.ofLp i * Ω.1.ofLp j) * fderiv ℝ (fun y ↦ G y Ω) x (EuclideanSpace.single j 1))
      (sphereMeasure 3) := fun j ↦ integrable_of_continuous_sphere3
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val)).mul
      (hfd_cont.clm_apply continuous_const))
  rw [show (fun Ω : Sphere3 ↦ (⟪Ω.1, gradient (fun y ↦ G y Ω) x⟫_ℝ • Ω.1).ofLp i) = fun Ω ↦
      ∑ j : Fin 3, (Ω.1.ofLp i * Ω.1.ofLp j) * fderiv ℝ (fun y ↦ G y Ω) x
        (EuclideanSpace.single j 1) from funext fun Ω ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, inner_gradient_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring,
    angAvg_sum_three hterm_int,
    show (1 / 3 : ℝ) * (gradient (fun y ↦ angRho (G y)) x).ofLp i = ∑ j : Fin 3,
      (if i = j then (1 / 3 : ℝ) else 0) * fderiv ℝ (fun y ↦ angRho (G y)) x
        (EuclideanSpace.single j 1) from by simp [Finset.sum_ite_eq, gradient_apply_ofLp i],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let φ : Sphere3 → ℝ := fun Ω ↦ Ω.1.ofLp i * Ω.1.ofLp j
  have hφ : Continuous φ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val)
  have hrho_diff : DifferentiableAt ℝ (fun y ↦ angRho (G y)) x := by
    simp_rw [angRho_def]; exact (hasFDerivAt_angAvg hx).differentiableAt
  rw [← fderiv_angAvg_mul hx φ hφ (EuclideanSpace.single j 1),
    (angSecondMoment_angQ_eventuallyEq hx i j).fderiv_eq,
    fderiv_fun_sub (hasFDerivAt_angAvg (spaceReg_mul_sphereFun φ hφ hx)).differentiableAt
      (hrho_diff.const_mul _),
    fderiv_const_mul hrho_diff, sub_apply, smul_apply, smul_eq_mul]; ring

/-- Vanishing of `⟨Ω · ∇_y g(y, Ω)⟩` when `g(y, Ω) = h(y)` near `x`. -/
theorem angAvg_grad_indep_eq_zero {r : ℝ} {x : Space3} {g : Space3 → Sphere3 → ℝ}
    {h : Space3 → ℝ} (hr : 0 < r) (hg : ∀ y ∈ Metric.ball x r, ∀ Ω : Sphere3, g y Ω = h y) :
    angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ g y Ω) x⟫_ℝ) = 0 := by
  have heq : (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ g y Ω) x⟫_ℝ) =
      fun Ω ↦ ⟪Ω.1, gradient h x⟫_ℝ := funext fun Ω ↦ by
    rw [Filter.EventuallyEq.gradient_eq (Filter.Eventually.mono (Metric.ball_mem_nhds x hr)
      fun y hy ↦ hg y hy Ω)]
  rw [heq, angAvg_inner]

/-- Angular average `⟨Ω · ∇_y (B₁ - Ω · R)⟩ = -(1/3) ∇ · R`. -/
theorem angAvg_grad_sub_inner_eq_neg_third_div {r : ℝ} {x : Space3}
    {I1 : Space3 → Sphere3 → ℝ} {B1 : Space3 → ℝ} {R : Space3 → Space3}
    (hr : 0 < r) (hB1 : DifferentiableAt ℝ B1 x) (hR : DifferentiableAt ℝ R x)
    (hI1 : ∀ y ∈ Metric.ball x r, ∀ Ω : Sphere3, I1 y Ω = B1 y - ⟪Ω.1, R y⟫_ℝ) :
    angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ I1 y Ω) x⟫_ℝ) = -(1 / 3 : ℝ) * pointwiseDiv R x := by
  have hgrad : ∀ Ω : Sphere3, gradient (fun y ↦ I1 y Ω) x =
      gradient B1 x - gradient (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x := fun Ω ↦ by
    have hev : (fun y ↦ I1 y Ω) =ᶠ[𝓝 x] B1 - fun y ↦ ⟪Ω.1, R y⟫_ℝ :=
      Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦ hI1 y hy Ω
    rw [hev.gradient_eq]
    exact TauCeti.gradient_sub hB1 ((innerSL ℝ Ω.1).differentiableAt.comp x hR)
  have heq : (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I1 y Ω) x⟫_ℝ) =
      fun Ω ↦ ⟪Ω.1, gradient B1 x⟫_ℝ - ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x⟫_ℝ :=
    funext fun Ω ↦ by rw [hgrad Ω, inner_sub_right]
  rw [heq, angAvg_sub (integrable_sphere_inner _) (integrable_directional_grad_inner hR),
    angAvg_inner, zero_sub, angAvg_directional_grad_inner_eq_div hR]; ring

/-- Almost-everywhere positivity of frequency coordinate on `S² × (0, ∞)`. -/
theorem ae_snd_mem_Ioi :
    ∀ᵐ p : Sphere3 × ℝ ∂((sphereMeasure 3).prod (volume.restrict (Ioi (0 : ℝ)))),
      p.2 ∈ Ioi (0 : ℝ) :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).mpr
    (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioi)

end Papers.arxiv_2211_16695

end
