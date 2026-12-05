module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2212_01530.Defs
public import Papers.arxiv_2212_01530.DomainGeometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Boundary Integrals, Smooth Jump Approximations, and Uniform Lipschitz Estimates

Defines the vector-valued and directional spherical boundary integrals `sphereNormalVec`,
`sphereNormalIntegral`, and `signedSphereNormalIntegral`, constructs smooth step and radial
profile approximations (`IsJumpStepApprox`, `IsJumpSmoothProfileApprox`) for compact jump-kernel
problems, and proves uniform Lipschitz continuity of `lam ↦ sphereNormalVec Ω x lam` and
`lam ↦ sphereNormalIntegral Ω x e lam` under the uniform $C^1$-graph boundary hypothesis
`HasUniformC1GraphBoundary Ω r`.

## Main declarations

- `sphereNormalVec`, `sphereNormalIntegral`, `signedSphereNormalIntegral`,
  `inner_sphereNormalVec_eq`, `signedSphereNormalIntegral_eq_neg_two_mul`
- `IsJumpStepApprox`, `IsJumpStepApprox.eq_one_of_le`, `IsJumpStepApprox.eq_zero_of_ge`,
  `IsJumpStepApprox.mem_Icc`, `exists_jumpStepApprox`
- `IsJumpSmoothProfileApprox`, `exists_jumpSmoothProfileApprox`
- `exists_lipschitz_sphereNormalVec_Icc_of_uniformC1Graph`,
  `exists_lipschitz_sphereNormalVec_Ioc_of_uniformC1Graph`,
  `exists_lipschitz_sphereNormalVec_of_uniformC1Graph`
- `exists_lipschitz_sphereNormalIntegral_Icc_of_uniformC1Graph`,
  `exists_lipschitz_sphereNormalIntegral_Ioc_of_uniformC1Graph`,
  `exists_lipschitz_sphereNormalIntegral_of_uniformC1Graph`

## Source correspondence

Corresponds to the spherical boundary integral $F(x, e, \lambda)$, the smooth cutoff and radial
profile approximations $(g_\varepsilon, \phi_\varepsilon)$, and the uniform continuity / Lipschitz
estimate in $\lambda$ used in Section 4 (`lem:C1differentiability`, `lem:C1differentiability_2`,
`lem:Figalli 2.1 with jump`) of `arXiv:2212.01530`. All proofs rely exclusively on standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal Topology

/-! ### 1. Sphere normal integrals and antipodal symmetry -/

section SphereNormal

variable {n : ℕ}

/-- Vector-valued spherical boundary integral
`-(lam ^ (n - 1)) • ∫ θ ∈ S^{n-1}, χ_Ω(x + lam • θ) • θ dσ(θ)`. -/
def sphereNormalVec (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : EuclideanSpace ℝ (Fin n) :=
  -(lam ^ (n - 1)) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : EuclideanSpace ℝ (Fin n))) •
      (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere

theorem sphereNormalVec_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    sphereNormalVec Ω x lam =
      -(lam ^ (n - 1)) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : EuclideanSpace ℝ (Fin n))) •
          (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere := by
  rw [sphereNormalVec]

/-- Directional spherical boundary integral
$F(x, e, \lambda) = \int_{\Omega \cap \partial B_\lambda(x)} \langle e, e_y \rangle \, d\sigma(y)$
in spherical coordinates $y = x + \lambda \theta$, $e_y = -\theta$. -/
def sphereNormalIntegral (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  -(lam ^ (n - 1)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : EuclideanSpace ℝ (Fin n))) *
      inner ℝ e (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere

theorem sphereNormalIntegral_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    sphereNormalIntegral Ω x e lam =
      -(lam ^ (n - 1)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : EuclideanSpace ℝ (Fin n))) *
          inner ℝ e (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere := by
  rw [sphereNormalIntegral]

/-- Signed directional spherical boundary integral
$F_{\mathrm{signed}}(x, e, \lambda) = \int_{\partial B_\lambda(x)} \tau_\Omega(y)
\langle e, e_y \rangle \, d\sigma(y)$. -/
def signedSphereNormalIntegral (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  -(lam ^ (n - 1)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    signedIndicator Ω (x + lam • (θ : EuclideanSpace ℝ (Fin n))) *
      inner ℝ e (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere

theorem signedSphereNormalIntegral_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    signedSphereNormalIntegral Ω x e lam =
      -(lam ^ (n - 1)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        signedIndicator Ω (x + lam • (θ : EuclideanSpace ℝ (Fin n))) *
          inner ℝ e (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere := by
  rw [signedSphereNormalIntegral]

private lemma integrable_sphere_indicator_smul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : EuclideanSpace ℝ (Fin n))) •
        (θ : EuclideanSpace ℝ (Fin n))) volume.toSphere := by
  have hcont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      x + lam • (θ : EuclideanSpace ℝ (Fin n))) :=
    continuous_const.add (continuous_subtype_val.const_smul lam)
  have hmeas_ind : Measurable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : EuclideanSpace ℝ (Fin n)))) :=
    (measurable_const.indicator hΩ).comp hcont.measurable
  refine Integrable.of_bound
    (hmeas_ind.smul continuous_subtype_val.measurable).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
  by_cases hmem : x + lam • (θ : EuclideanSpace ℝ (Fin n)) ∈ Ω <;> simp [hmem]

private lemma integrable_sphere_indicator_inner {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (x e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : EuclideanSpace ℝ (Fin n))) *
        inner ℝ e (θ : EuclideanSpace ℝ (Fin n))) volume.toSphere := by
  have h := (innerSL ℝ e).integrable_comp (integrable_sphere_indicator_smul hΩ x lam)
  simpa [innerSL_apply_apply, real_inner_smul_right] using h

/-- The inner product of `sphereNormalVec Ω x lam` with `e` equals
`sphereNormalIntegral Ω x e lam`. -/
theorem inner_sphereNormalVec_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (x e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    inner ℝ (sphereNormalVec Ω x lam) e = sphereNormalIntegral Ω x e lam := by
  rw [sphereNormalVec_def, sphereNormalIntegral_def, real_inner_comm, real_inner_smul_right]
  congr 1
  have h := (innerSL ℝ e).integral_comp_comm (integrable_sphere_indicator_smul hΩ x lam)
  simpa [innerSL_apply_apply, real_inner_smul_right] using h.symm

private lemma integral_sphere_self_eq_zero :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere = 0 := by
  let negIso : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.neg ℝ
  let negSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    { toFun := Subtype.map negIso fun x hx ↦ by simpa using hx
      invFun := Subtype.map negIso fun x hx ↦ by simpa using hx
      left_inv := fun θ ↦ Subtype.ext (by simp [negIso])
      right_inv := fun θ ↦ Subtype.ext (by simp [negIso])
      measurable_toFun :=
        (negIso.continuous.comp continuous_subtype_val).measurable.subtype_mk
      measurable_invFun :=
        (negIso.continuous.comp continuous_subtype_val).measurable.subtype_mk }
  have hmp : MeasurePreserving negSphere volume.toSphere volume.toSphere := by
    refine ⟨negSphere.measurable, ?_⟩
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).map negIso = volume :=
      negIso.measurePreserving.map_eq
    have hmap := LinearIsometryEquiv.map_toSphere negIso
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
    rw [hvol] at hmap
    exact hmap
  have hneg :
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere =
      -(∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere) := by
    conv_lhs =>
      rw [← hmp.integral_comp'
        (g := fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (θ : EuclideanSpace ℝ (Fin n))) (f := negSphere)]
    have hfun : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (negSphere θ : EuclideanSpace ℝ (Fin n))) =
        fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          -(θ : EuclideanSpace ℝ (Fin n)) :=
      funext fun θ ↦ by simp [negSphere, negIso, Subtype.map]
    rw [hfun, integral_neg]
  have h2 : (2 : ℝ) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere = 0 := by
    rw [two_smul]
    conv_lhs => arg 2; rw [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma integral_sphere_inner_eq_zero (e : EuclideanSpace ℝ (Fin n)) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      inner ℝ e (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere = 0 := by
  have hint : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (θ : EuclideanSpace ℝ (Fin n))) volume.toSphere :=
    continuous_subtype_val.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := (innerSL ℝ e).integral_comp_comm hint
  simpa [innerSL_apply_apply, integral_sphere_self_eq_zero] using h

/-- Relation `signedSphereNormalIntegral Ω x e lam = -2 * sphereNormalIntegral Ω x e lam`
from `signedIndicator Ω = 1 - 2 * χ_Ω` and antipodal symmetry on the unit sphere. -/
theorem signedSphereNormalIntegral_eq_neg_two_mul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (x e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    signedSphereNormalIntegral Ω x e lam = -2 * sphereNormalIntegral Ω x e lam := by
  rw [signedSphereNormalIntegral_def, sphereNormalIntegral_def]
  have heq :
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        signedIndicator Ω (x + lam • (θ : EuclideanSpace ℝ (Fin n))) *
          inner ℝ e (θ : EuclideanSpace ℝ (Fin n))) =
      fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        inner ℝ e (θ : EuclideanSpace ℝ (Fin n)) -
          2 * (Ω.indicator (fun _ ↦ (1 : ℝ)) (x + lam • (θ : EuclideanSpace ℝ (Fin n))) *
            inner ℝ e (θ : EuclideanSpace ℝ (Fin n))) := by
    ext θ
    rw [signedIndicator_eq_one_sub_two_indicator]
    ring
  have hint1 : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      inner ℝ e (θ : EuclideanSpace ℝ (Fin n))) volume.toSphere :=
    (continuous_const.inner continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 := (integrable_sphere_indicator_inner hΩ x e lam).const_mul 2
  rw [heq, integral_sub hint1 hint2, integral_sphere_inner_eq_zero, integral_const_mul]
  ring

end SphereNormal

/-! ### 2. Smooth step and radial profile approximations -/

section Approximations

/-- Smooth radial cutoff family approximating the step function `χ_{[0, r]}` via a compactly
supported negative bump `Tau` on `(-r/2, r/2)` with total integral `-1`. -/
def IsJumpStepApprox (r : ℝ) (Tau : ℝ → ℝ) (g_eps : ℝ → ℝ → ℝ) : Prop :=
  0 < r ∧
    ContDiff ℝ ∞ Tau ∧ (∀ t, Tau t ≤ 0) ∧ (∀ t, r / 2 ≤ |t| → Tau t = 0) ∧
    (∫ t : ℝ, Tau t = -1) ∧
    ∀ ε > 0, ContDiff ℝ ∞ (g_eps ε) ∧ g_eps ε 0 = 1 ∧
      ∀ t, deriv (g_eps ε) t = ε⁻¹ * Tau ((t - r) / ε)

theorem isJumpStepApprox_def (r : ℝ) (Tau : ℝ → ℝ) (g_eps : ℝ → ℝ → ℝ) :
    IsJumpStepApprox r Tau g_eps =
      (0 < r ∧
        ContDiff ℝ ∞ Tau ∧ (∀ t, Tau t ≤ 0) ∧ (∀ t, r / 2 ≤ |t| → Tau t = 0) ∧
        (∫ t : ℝ, Tau t = -1) ∧
        ∀ ε > 0, ContDiff ℝ ∞ (g_eps ε) ∧ g_eps ε 0 = 1 ∧
          ∀ t, deriv (g_eps ε) t = ε⁻¹ * Tau ((t - r) / ε)) := by
  rw [IsJumpStepApprox]

/-- For `0 < ε ≤ 2` and `t ≤ r - ε * r / 2`, any jump-step approximant satisfies `g_eps ε t = 1`. -/
theorem IsJumpStepApprox.eq_one_of_le {r : ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (h : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    {t : ℝ} (ht : t ≤ r - ε * r / 2) : g_eps ε t = 1 := by
  obtain ⟨hr, hTau_cd, _, hTau_supp, _, hg⟩ := h
  obtain ⟨hgd, hg0, hgderiv⟩ := hg ε hε
  have hzero : ∀ s ∈ Set.uIcc (0 : ℝ) t, deriv (g_eps ε) s = 0 := by
    intro s hs
    rw [hgderiv s]
    have hs_le : s ≤ r - ε * r / 2 := by
      have h0le : (0 : ℝ) ≤ r - ε * r / 2 := by nlinarith
      exact hs.2.trans (max_le h0le ht)
    have hdiv : (s - r) / ε ≤ -(r / 2) := by
      rw [div_le_iff₀ hε]; linarith
    have habs : r / 2 ≤ |(s - r) / ε| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    rw [hTau_supp _ habs, mul_zero]
  have hftc : ∫ s in (0 : ℝ)..t, deriv (g_eps ε) s = g_eps ε t - g_eps ε 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun s _ ↦ (hgd.differentiable (by simp)).differentiableAt)
      ((hgd.continuous_deriv (by simp)).intervalIntegrable 0 t)
  have hint0 : ∫ s in (0 : ℝ)..t, deriv (g_eps ε) s = 0 := by
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  linarith [hftc, hint0, hg0]

/-- For `0 < ε ≤ 2` and `t ≥ r + ε * r / 2`, any jump-step approximant satisfies `g_eps ε t = 0`. -/
theorem IsJumpStepApprox.eq_zero_of_ge {r : ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (h : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    {t : ℝ} (ht : r + ε * r / 2 ≤ t) : g_eps ε t = 0 := by
  obtain ⟨hr, hTau_cd, _, hTau_supp, hTau_int, hg⟩ := h
  obtain ⟨hgd, hg0, hgderiv⟩ := hg ε hε
  have hftc : ∫ s in (0 : ℝ)..t, deriv (g_eps ε) s = g_eps ε t - g_eps ε 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun s _ ↦ (hgd.differentiable (by simp)).differentiableAt)
      ((hgd.continuous_deriv (by simp)).intervalIntegrable 0 t)
  have hsub : ∫ s in (0 : ℝ)..t, deriv (g_eps ε) s = ∫ u in (-r / ε)..((t - r) / ε), Tau u := by
    have hfun : ∀ s, deriv (g_eps ε) s = ε⁻¹ * Tau (s / ε - r / ε) := fun s ↦ by
      rw [hgderiv s, sub_div]
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.inv_mul_integral_comp_div_sub (a := 0) (b := t) (c := ε) (d := r / ε)]
    simp [sub_div, neg_div]
  have ha : -r / ε ≤ -(r / 2) := by
    rw [div_le_iff₀ hε]; nlinarith
  have hb : r / 2 ≤ (t - r) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hTau_cont : Continuous Tau := hTau_cd.continuous
  have hsupp_sub : Function.support Tau ⊆ Set.Ioc (-r / ε) ((t - r) / ε) := by
    intro u hu
    by_contra hnot
    apply hu
    refine hTau_supp u ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
    rcases hnot with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hcomp_supp : HasCompactSupport Tau := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(r / 2)) (b := r / 2)) fun u hu ↦ ?_
    by_contra hnot
    apply hu
    refine hTau_supp u ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hTau_intable : Integrable Tau volume :=
    hTau_cont.integrable_of_hasCompactSupport hcomp_supp
  have hint_eq : ∫ u in (-r / ε)..((t - r) / ε), Tau u = ∫ u : ℝ, Tau u := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    ext u
    by_cases hu : u ∈ Set.Ioc (-r / ε) ((t - r) / ε)
    · simp [hu]
    · simp only [Set.indicator_of_notMem hu]
      by_contra hne
      exact hu (hsupp_sub (Ne.symm hne))
  linarith [hftc, hsub, hint_eq, hTau_int, hg0]

/-- For `0 < ε ≤ 2`, any jump-step approximant satisfies `0 ≤ g_eps ε t ≤ 1` for all `t`. -/
theorem IsJumpStepApprox.mem_Icc {r : ℝ} {Tau : ℝ → ℝ} {g_eps : ℝ → ℝ → ℝ}
    (h : IsJumpStepApprox r Tau g_eps) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) (t : ℝ) :
    g_eps ε t ∈ Set.Icc (0 : ℝ) 1 := by
  have hzero : ∀ {s : ℝ}, r + ε * r / 2 ≤ s → g_eps ε s = 0 :=
    fun hs ↦ h.eq_zero_of_ge hε hε2 hs
  have hone : ∀ {s : ℝ}, s ≤ r - ε * r / 2 → g_eps ε s = 1 :=
    fun hs ↦ h.eq_one_of_le hε hε2 hs
  obtain ⟨_, _, hTau_le, _, _, hg⟩ := h
  obtain ⟨hgd, _, hgderiv⟩ := hg ε hε
  have hanti : Antitone (g_eps ε) := by
    refine antitone_of_deriv_nonpos (hgd.differentiable (by simp)) fun s ↦ ?_
    rw [hgderiv s]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε.le) (hTau_le _)
  constructor
  · by_cases ht : t ≤ r + ε * r / 2
    · rw [← hzero le_rfl]
      exact hanti ht
    · push Not at ht
      rw [hzero ht.le]
  · by_cases ht : r - ε * r / 2 ≤ t
    · rw [← hone le_rfl]
      exact hanti ht
    · push Not at ht
      rw [hone ht.le]

/-- Existence of a smooth jump-step approximating family `(Tau, g_eps)` for any `r > 0`. -/
theorem exists_jumpStepApprox {r : ℝ} (hr : 0 < r) :
    ∃ (Tau : ℝ → ℝ) (g_eps : ℝ → ℝ → ℝ), IsJumpStepApprox r Tau g_eps := by
  let ψ : ℝ → ℝ := fun s ↦ 1 - Real.smoothTransition ((s + r / 2) / r)
  let Tau : ℝ → ℝ := deriv ψ
  let g_eps : ℝ → ℝ → ℝ := fun ε t ↦ ψ ((t - r) / ε) + (1 - ψ (-r / ε))
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const r))
  have hψ_one : ∀ s ≤ -(r / 2), ψ s = 1 := fun s hs ↦ by
    have hle : (s + r / 2) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    simp [ψ, Real.smoothTransition.zero_of_nonpos hle]
  have hψ_zero : ∀ s ≥ r / 2, ψ s = 0 := fun s hs ↦ by
    have hge : 1 ≤ (s + r / 2) / r := by rw [one_le_div hr]; linarith
    simp [ψ, Real.smoothTransition.one_of_one_le hge]
  have hψ_anti : Antitone ψ := fun a b hab ↦ by
    have hle : (a + r / 2) / r ≤ (b + r / 2) / r := div_le_div_of_nonneg_right (by linarith) hr.le
    have hm := Real.smoothTransition.monotone hle
    dsimp only [ψ]
    linarith
  have hTau_cd : ContDiff ℝ ∞ Tau := (contDiff_infty_iff_deriv.mp hψ_cd).2
  have hTau_le : ∀ s, Tau s ≤ 0 := fun s ↦ by
    have hd : HasDerivAt ψ (Tau s) s :=
      ((hψ_cd.differentiable (by simp)).differentiableAt).hasDerivAt
    have hIoi : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (ψ (s + h) - ψ s)) (𝓝[>] 0) (𝓝 (Tau s)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 hIoi)
      simpa [smul_eq_mul] using h1
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le)
      (sub_nonpos.mpr (hψ_anti (by linarith)))
  have hTau_supp : ∀ s, r / 2 ≤ |s| → Tau s = 0 := fun s hs ↦ by
    have hderiv_const : ∀ {a : ℝ}, (∀ᶠ u in 𝓝[>] a, ψ u = ψ a) ∨ (∀ᶠ u in 𝓝[<] a, ψ u = ψ a) →
        Tau a = 0 := by
      intro a hside
      have hd : HasDerivAt ψ (Tau a) a :=
        ((hψ_cd.differentiable (by simp)).differentiableAt).hasDerivAt
      rcases hside with hrside | hlside
      · have hd' : HasDerivWithinAt ψ 0 (Set.Ioi a) a :=
          (hasDerivWithinAt_const a (Set.Ioi a) (ψ a)).congr_of_eventuallyEq hrside rfl
        exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi a)).symm.trans
          (hd'.derivWithin (uniqueDiffWithinAt_Ioi a))
      · have hd' : HasDerivWithinAt ψ 0 (Set.Iio a) a :=
          (hasDerivWithinAt_const a (Set.Iio a) (ψ a)).congr_of_eventuallyEq hlside rfl
        exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio a)).symm.trans
          (hd'.derivWithin (uniqueDiffWithinAt_Iio a))
    rcases le_abs.mp hs with hpos | hneg
    · refine hderiv_const (Or.inl ?_)
      filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
      rw [hψ_zero u (by linarith), hψ_zero s hpos]
    · refine hderiv_const (Or.inr ?_)
      filter_upwards [self_mem_nhdsWithin] with u (hu : u < s)
      rw [hψ_one u (by linarith), hψ_one s (by linarith)]
  have hTau_int : ∫ s : ℝ, Tau s = -1 := by
    have hftc : ∫ s in (-(r / 2))..(r / 2), Tau s = ψ (r / 2) - ψ (-(r / 2)) :=
      intervalIntegral.integral_deriv_eq_sub
        (fun s _ ↦ (hψ_cd.differentiable (by simp)).differentiableAt)
        (hTau_cd.continuous.intervalIntegrable _ _)
    rw [hψ_zero (r / 2) le_rfl, hψ_one (-(r / 2)) le_rfl] at hftc
    have hsupp_sub : Function.support Tau ⊆ Set.Ioc (-(r / 2)) (r / 2) := by
      intro u hu
      by_contra hnot
      apply hu
      refine hTau_supp u ?_
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rcases hnot with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hint_eq : ∫ u in (-(r / 2))..(r / 2), Tau u = ∫ u : ℝ, Tau u := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      congr 1
      ext u
      by_cases hu : u ∈ Set.Ioc (-(r / 2)) (r / 2)
      · simp [hu]
      · simp only [Set.indicator_of_notMem hu]
        by_contra hne
        exact hu (hsupp_sub (Ne.symm hne))
    linarith [hftc, hint_eq]
  refine ⟨Tau, g_eps, hr, hTau_cd, hTau_le, hTau_supp, hTau_int, fun ε hε ↦ ?_⟩
  refine ⟨(hψ_cd.comp ((contDiff_id.sub contDiff_const).div_const ε)).add contDiff_const,
    by simp [g_eps], fun t ↦ ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - r) / ε) ε⁻¹ t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const r).div_const ε
  have h2 : HasDerivAt ψ (Tau ((t - r) / ε)) ((t - r) / ε) :=
    ((hψ_cd.differentiable (by simp)).differentiableAt).hasDerivAt
  have h3 : HasDerivAt (g_eps ε) (Tau ((t - r) / ε) * ε⁻¹) t := by
    simpa [g_eps] using (h2.comp t h1).add_const (1 - ψ (-r / ε))
  rw [h3.deriv, mul_comm]

/-- Smooth radial profile family approximating a jump-kernel profile `φ` on `(0, ∞)` by matching
`φ` on `(ε, ∞)` with uniform singular power bounds on `(0, 2 * r)`. -/
def IsJumpSmoothProfileApprox (n : ℕ) (r α : ℝ) (φ : ℝ → ℝ) (φ_eps : ℝ → ℝ → ℝ) : Prop :=
  0 < r ∧ 0 < α ∧
    (∀ ε > 0, ContDiffOn ℝ ∞ (φ_eps ε) (Set.Ici 0)) ∧
    (∀ ε > 0, ∀ t ≥ 0, 0 ≤ φ_eps ε t) ∧
    (∀ ε > 0, ∀ t ∈ Set.Ico 0 r, deriv (φ_eps ε) t ≤ 0) ∧
    (∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo 0 (2 * r),
      φ_eps ε t ≤ C / t ^ ((n : ℝ) - α) ∧
      |deriv (φ_eps ε) t| ≤ C / t ^ ((n : ℝ) + 1 - α)) ∧
    (∀ t > 0, Tendsto (fun ε ↦ deriv (φ_eps ε) t) (𝓝[>] 0) (𝓝 (deriv φ t))) ∧
    (∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)

theorem isJumpSmoothProfileApprox_def (n : ℕ) (r α : ℝ) (φ : ℝ → ℝ) (φ_eps : ℝ → ℝ → ℝ) :
    IsJumpSmoothProfileApprox n r α φ φ_eps =
      (0 < r ∧ 0 < α ∧
        (∀ ε > 0, ContDiffOn ℝ ∞ (φ_eps ε) (Set.Ici 0)) ∧
        (∀ ε > 0, ∀ t ≥ 0, 0 ≤ φ_eps ε t) ∧
        (∀ ε > 0, ∀ t ∈ Set.Ico 0 r, deriv (φ_eps ε) t ≤ 0) ∧
        (∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo 0 (2 * r),
          φ_eps ε t ≤ C / t ^ ((n : ℝ) - α) ∧
          |deriv (φ_eps ε) t| ≤ C / t ^ ((n : ℝ) + 1 - α)) ∧
        (∀ t > 0, Tendsto (fun ε ↦ deriv (φ_eps ε) t) (𝓝[>] 0) (𝓝 (deriv φ t))) ∧
        (∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)) := by
  rw [IsJumpSmoothProfileApprox]

/-- Every compact jump-decreasing kernel profile automatically satisfies `α ≤ n`. -/
private lemma IsCompactJumpDecreasingKernel.alpha_le_dim {n : ℕ} {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ) : α ≤ (n : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hanti := hφ.strictAntiOn
  rw [isCompactJumpDecreasingKernel_def] at hφ
  obtain ⟨hr, _, _, _, _, hφr, C, hC, hbd⟩ := hφ
  set p : ℝ := α - (n : ℝ)
  have hp : 0 < p := sub_pos.mpr hlt
  have hlim : Tendsto (fun t : ℝ ↦ C * t ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p)) :=
      (Real.continuous_rpow_const hp.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hp.ne'] at h1
    simpa using h1.const_mul C
  have hlt_r : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
  have hlt_φ : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ p < φ r := hlim.eventually (gt_mem_nhds hφr)
  obtain ⟨t, ⟨htr, hCt⟩, ht0⟩ := ((hlt_r.and hlt_φ).and self_mem_nhdsWithin).exists
  have hgt : φ r < φ t := hanti ⟨ht0, htr.le⟩ ⟨hr, le_rfl⟩ htr
  have hle : φ t ≤ C / t ^ ((n : ℝ) - α) := (hbd t ⟨ht0, htr⟩).1
  have hrw : C / t ^ ((n : ℝ) - α) = C * t ^ p := by
    rw [show (n : ℝ) - α = -p by ring, Real.rpow_neg ht0.le, div_inv_eq_mul]
  linarith

/-- Existence of a smooth approximating family `φ_eps` for any `IsCompactJumpDecreasingKernel`. -/
theorem exists_jumpSmoothProfileApprox {n : ℕ} {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ) :
    ∃ φ_eps : ℝ → ℝ → ℝ, IsJumpSmoothProfileApprox n r α φ φ_eps := by
  have hα_le : α ≤ (n : ℝ) := hφ.alpha_le_dim
  rw [isCompactJumpDecreasingKernel_def] at hφ
  obtain ⟨hr, hα, hφ_cd, hφ_nn, hφ_neg, _, C, hC, hφ_bd⟩ := hφ
  have hφ_cd_inf : ContDiffOn ℝ ∞ φ (Set.Ioi 0) := hφ_cd
  let q : ℝ → ℝ := fun u ↦ Real.smoothTransition (4 * u - 1)
  have hq_cd : ContDiff ℝ ∞ q :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hq_nn : ∀ u, 0 ≤ q u := fun u ↦ Real.smoothTransition.nonneg _
  have hq_le1 : ∀ u, q u ≤ 1 := fun u ↦ Real.smoothTransition.le_one _
  have hq_zero : ∀ u ≤ 1 / 4, q u = 0 := fun u hu ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hq_one : ∀ u ≥ 1 / 2, q u = 1 := fun u hu ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  let ρ : ℝ → ℝ := fun s ↦ 1 + ∫ u in (1 : ℝ)..s, q u
  have hρ_deriv : ∀ s, HasDerivAt ρ (q s) s := fun s ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right (a := (1 : ℝ))
      (hq_cd.continuous.intervalIntegrable 1 s)
      (hq_cd.continuous.stronglyMeasurableAtFilter _ _) hq_cd.continuous.continuousAt
    simpa [ρ] using h1.const_add (1 : ℝ)
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hρ_deriv s).differentiableAt, by
      have : deriv ρ = q := funext fun s ↦ (hρ_deriv s).deriv
      rwa [this]⟩
  have hρ_eq_id : ∀ s ≥ 1 / 2, ρ s = s := fun s hs ↦ by
    have hcongr : Set.EqOn q (fun _ ↦ (1 : ℝ)) (Set.uIcc 1 s) := fun u hu ↦
      hq_one u (le_trans (le_min (by norm_num) hs) hu.1)
    simp only [ρ, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    ring
  have hρ_ge_self : ∀ s, s ≤ ρ s := fun s ↦ by
    by_cases hs : 1 ≤ s
    · rw [hρ_eq_id s (by linarith)]
    · push Not at hs
      have hle : ∫ u in s..(1 : ℝ), q u ≤ ∫ u in s..(1 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hs.le (hq_cd.continuous.intervalIntegrable _ _)
          intervalIntegrable_const fun u _ ↦ hq_le1 u
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
      have hsymm : ∫ u in (1 : ℝ)..s, q u = -(∫ u in s..(1 : ℝ), q u) :=
        intervalIntegral.integral_symm s 1
      dsimp only [ρ]
      linarith
  have hρ_mono : Monotone ρ := monotone_of_deriv_nonneg
    (fun u ↦ (hρ_deriv u).differentiableAt) fun u ↦ by rw [(hρ_deriv u).deriv]; exact hq_nn u
  have hρ_ge_quarter : ∀ s, 1 / 4 ≤ ρ s := fun s ↦ by
    have hconst : ∀ u ≤ 1 / 4, ρ u = ρ (1 / 4) := fun u hu ↦ by
      have h0 : ∫ v in u..(1 / 4 : ℝ), q v = 0 := by
        rw [intervalIntegral.integral_congr fun v hv ↦ hq_zero v (hv.2.trans (max_le hu le_rfl)),
          intervalIntegral.integral_zero]
      have hftc : ∫ v in u..(1 / 4 : ℝ), q v = ρ (1 / 4) - ρ u :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hρ_deriv v)
          (hq_cd.continuous.intervalIntegrable _ _)
      linarith
    have hq14 : 1 / 4 ≤ ρ (1 / 4) := by linarith [hρ_ge_self (1 / 4)]
    by_cases hs : s ≤ 1 / 4
    · rw [hconst s hs]; exact hq14
    · push Not at hs; exact hq14.trans (hρ_mono hs.le)
  have hρ_le_one : ∀ s ≤ 1, ρ s ≤ 1 := fun s hs ↦ by
    simpa [hρ_eq_id 1 (by norm_num)] using hρ_mono hs
  let δ : ℝ → ℝ := fun ε ↦ min ε (r / 2)
  let φ_eps : ℝ → ℝ → ℝ := fun ε t ↦ φ (δ ε * ρ (t / δ ε))
  have hδ_pos : ∀ ε > 0, 0 < δ ε := fun ε hε ↦ lt_min hε (half_pos hr)
  have harg_pos : ∀ ε > 0, ∀ t, 0 < δ ε * ρ (t / δ ε) := fun ε hε t ↦
    mul_pos (hδ_pos ε hε) (lt_of_lt_of_le (by norm_num) (hρ_ge_quarter _))
  have hφ_eps_deriv : ∀ ε > 0, ∀ t,
      HasDerivAt (φ_eps ε) (deriv φ (δ ε * ρ (t / δ ε)) * q (t / δ ε)) t := by
    intro ε hε t
    have hδp := hδ_pos ε hε
    have hu : HasDerivAt (fun s ↦ δ ε * ρ (s / δ ε)) (q (t / δ ε)) t := by
      have h1 : HasDerivAt (fun s ↦ s / δ ε) (δ ε)⁻¹ t := by
        simpa [one_div] using (hasDerivAt_id t).div_const (δ ε)
      have h2 := ((hρ_deriv (t / δ ε)).comp t h1).const_mul (δ ε)
      rwa [show δ ε * (q (t / δ ε) * (δ ε)⁻¹) = q (t / δ ε) by field_simp [hδp.ne']] at h2
    have hφd : HasDerivAt φ (deriv φ (δ ε * ρ (t / δ ε))) (δ ε * ρ (t / δ ε)) :=
      ((hφ_cd_inf.differentiableOn (by simp) _ (harg_pos ε hε t)).differentiableAt
        (isOpen_Ioi.mem_nhds (harg_pos ε hε t))).hasDerivAt
    exact hφd.comp t hu
  have hφ_eps_eq : ∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t := fun ε hε t ht ↦ by
    have hδp := hδ_pos ε hε
    have hδle : δ ε ≤ ε := min_le_left _ _
    have hge : 1 / 2 ≤ t / δ ε := by rw [le_div_iff₀ hδp]; linarith
    simp only [φ_eps, hρ_eq_id _ hge, mul_div_cancel₀ t hδp.ne']
  have hφ_cont_Icc : ContinuousOn φ (Set.Icc (r / 2) (2 * r)) :=
    hφ_cd_inf.continuousOn.mono fun t ht ↦ lt_of_lt_of_le (half_pos hr) ht.1
  have hdφ_cont_Icc : ContinuousOn (deriv φ) (Set.Icc (r / 2) (2 * r)) := by
    have h1 : ContinuousOn (derivWithin φ (Set.Ioi 0)) (Set.Ioi 0) :=
      hφ_cd_inf.continuousOn_derivWithin (uniqueDiffOn_Ioi 0) (by simp)
    have hsub : Set.Icc (r / 2) (2 * r) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦
      lt_of_lt_of_le (half_pos hr) ht.1
    refine (h1.mono hsub).congr fun t ht ↦ ?_
    exact (derivWithin_of_isOpen isOpen_Ioi (hsub ht)).symm
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := r / 2) (b := 2 * r)).exists_bound_of_continuousOn
    hφ_cont_Icc
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := r / 2) (b := 2 * r)).exists_bound_of_continuousOn
    hdφ_cont_Icc
  set C' : ℝ := max C (max (max M₁ 0 * (2 * r) ^ ((n : ℝ) - α))
    (max M₂ 0 * (2 * r) ^ ((n : ℝ) + 1 - α)))
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨φ_eps, hr, hα, ?_, ?_, ?_, ⟨C', hC', ?_⟩, ?_, hφ_eps_eq⟩
  · intro ε hε
    have hinner : ContDiff ℝ ∞ (fun t ↦ δ ε * ρ (t / δ ε)) :=
      contDiff_const.mul (hρ_cd.comp (contDiff_id.div_const (δ ε)))
    exact hφ_cd_inf.comp hinner.contDiffOn fun t _ ↦ harg_pos ε hε t
  · intro ε hε t _
    exact hφ_nn _ (harg_pos ε hε t)
  · intro ε hε t ht
    rw [(hφ_eps_deriv ε hε t).deriv]
    have hδp := hδ_pos ε hε
    have hδle : δ ε ≤ r / 2 := min_le_right _ _
    have hu_lt : δ ε * ρ (t / δ ε) < r := by
      by_cases hle : t ≤ δ ε
      · have h1 : ρ (t / δ ε) ≤ 1 := hρ_le_one _ ((div_le_one hδp).mpr hle)
        nlinarith
      · push Not at hle
        have h1 : 1 / 2 ≤ t / δ ε := by rw [le_div_iff₀ hδp]; linarith
        rw [hρ_eq_id _ h1, mul_div_cancel₀ t hδp.ne']
        exact ht.2
    exact mul_nonpos_of_nonpos_of_nonneg
      (hφ_neg _ ⟨harg_pos ε hε t, hu_lt⟩).le (hq_nn _)
  · intro ε hε t ht
    have hδp := hδ_pos ε hε.1
    have hδle : δ ε ≤ r / 2 := min_le_right _ _
    have hna_nn : 0 ≤ (n : ℝ) - α := sub_nonneg.mpr hα_le
    have hna1_nn : 0 ≤ (n : ℝ) + 1 - α := by linarith
    by_cases htr : t < r
    · have hu_ge : t ≤ δ ε * ρ (t / δ ε) := by
        have hmul := mul_le_mul_of_nonneg_left (hρ_ge_self (t / δ ε)) hδp.le
        rwa [mul_div_cancel₀ t hδp.ne'] at hmul
      have hu_lt : δ ε * ρ (t / δ ε) < r := by
        by_cases hle : t ≤ δ ε
        · have h1 : ρ (t / δ ε) ≤ 1 := hρ_le_one _ ((div_le_one hδp).mpr hle)
          nlinarith
        · push Not at hle
          have h1 : 1 / 2 ≤ t / δ ε := by rw [le_div_iff₀ hδp]; linarith
          rw [hρ_eq_id _ h1, mul_div_cancel₀ t hδp.ne']
          exact htr
      have hbd_u := hφ_bd _ ⟨harg_pos ε hε.1 t, hu_lt⟩
      have hpow1 := Real.rpow_le_rpow ht.1.le hu_ge hna_nn
      have hpow2 := Real.rpow_le_rpow ht.1.le hu_ge hna1_nn
      constructor
      · exact hbd_u.1.trans ((div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos ht.1 _)
          hpow1).trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1.le _)))
      · rw [(hφ_eps_deriv ε hε.1 t).deriv, abs_mul, abs_of_nonneg (hq_nn _)]
        calc |deriv φ (δ ε * ρ (t / δ ε))| * q (t / δ ε)
            ≤ |deriv φ (δ ε * ρ (t / δ ε))| * 1 := by gcongr; exact hq_le1 _
          _ = |deriv φ (δ ε * ρ (t / δ ε))| := mul_one _
          _ ≤ C / (δ ε * ρ (t / δ ε)) ^ ((n : ℝ) + 1 - α) := hbd_u.2
          _ ≤ C / t ^ ((n : ℝ) + 1 - α) :=
            div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos ht.1 _) hpow2
          _ ≤ C' / t ^ ((n : ℝ) + 1 - α) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1.le _)
    · push Not at htr
      have ht_ge_d : 1 / 2 ≤ t / δ ε := by rw [le_div_iff₀ hδp]; linarith
      have hu_eq : δ ε * ρ (t / δ ε) = t := by
        rw [hρ_eq_id _ ht_ge_d, mul_div_cancel₀ t hδp.ne']
      have htIcc : t ∈ Set.Icc (r / 2) (2 * r) := ⟨by linarith, ht.2.le⟩
      have h1 : φ t ≤ max M₁ 0 :=
        (le_abs_self (φ t)).trans ((Real.norm_eq_abs _ ▸ hM₁ t htIcc).trans (le_max_left _ _))
      have h2 : |deriv φ t| ≤ max M₂ 0 :=
        (Real.norm_eq_abs _ ▸ hM₂ t htIcc).trans (le_max_left _ _)
      have hpow1 := Real.rpow_le_rpow ht.1.le ht.2.le hna_nn
      have hpow2 := Real.rpow_le_rpow ht.1.le ht.2.le hna1_nn
      constructor
      · simp only [φ_eps, hu_eq]
        rw [le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)]
        exact (mul_le_mul h1 hpow1 (Real.rpow_nonneg ht.1.le _) (le_max_right _ _)).trans
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · rw [(hφ_eps_deriv ε hε.1 t).deriv, hu_eq, hq_one _ ht_ge_d, mul_one,
          le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)]
        exact (mul_le_mul h2 hpow2 (Real.rpow_nonneg ht.1.le _) (le_max_right _ _)).trans
          (le_trans (le_max_right _ _) (le_max_right _ _))
  · intro t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht)] with ε hε hεt
    have hEq : φ_eps ε =ᶠ[𝓝 t] φ := by
      filter_upwards [Ioi_mem_nhds hεt] with s hs
      exact hφ_eps_eq ε hε s hs
    exact hEq.deriv_eq.symm

end Approximations

/-! ### 3. Uniform Lipschitz continuity of spherical boundary integrals -/

section SphereLipschitz

/-- Householder orthogonal linear isometry mapping a unit vector `ν` in `ℝ^{m+1}` to `e₀`. -/
private lemma exists_linearIsometryEquiv_map_unit_eq_single {m : ℕ}
    {ν : EuclideanSpace ℝ (Fin (m + 1))} (hν : ‖ν‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      U ν = EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_cases h : ν = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [h]⟩
  · set d := ν - e₀
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    set a := ‖d‖⁻¹ • d
    have ha : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    refine ⟨reflectLinearEquiv a ha, ?_⟩
    rw [reflectLinearEquiv_apply, reflectLinear_def]
    have hdsq : ‖d‖ ^ 2 = 2 * (1 - inner ℝ ν e₀) := by
      dsimp only [d]; rw [norm_sub_sq_real, hν, he₀]; ring
    have hinner_d : inner ℝ ν d = 1 - inner ℝ ν e₀ := by
      dsimp only [d]; rw [inner_sub_right, real_inner_self_eq_norm_sq, hν, one_pow]
    have hcoeff : (2 * inner ℝ ν a) * ‖d‖⁻¹ = 1 := by
      dsimp only [a]; rw [real_inner_smul_right, hinner_d]
      have hne : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
      calc 2 * (‖d‖⁻¹ * (1 - inner ℝ ν e₀)) * ‖d‖⁻¹ = 2 * (1 - inner ℝ ν e₀) / ‖d‖ ^ 2 := by ring
        _ = ‖d‖ ^ 2 / ‖d‖ ^ 2 := by rw [← hdsq]
        _ = 1 := div_self hne
    have hsmul : (2 * inner ℝ ν a) • a = d := by
      dsimp only [a]; rw [smul_smul, hcoeff, one_smul]
    rw [hsmul]; simp [d]

/-- A $C^1$ function on an open ball with gradient norm bounded by `M` is `M`-Lipschitz there. -/
private lemma abs_sub_le_of_norm_gradient_le_ball {n : ℕ} {R M : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfcd : ContDiffOn ℝ 1 f (Metric.ball 0 R))
    (hgrad : ∀ w ∈ Metric.ball 0 R, ‖gradient f w‖ ≤ M)
    {w₁ w₂ : EuclideanSpace ℝ (Fin n)} (hw₁ : w₁ ∈ Metric.ball 0 R)
    (hw₂ : w₂ ∈ Metric.ball 0 R) : |f w₂ - f w₁| ≤ M * ‖w₂ - w₁‖ := by
  have hdiff : ∀ w ∈ Metric.ball 0 R, DifferentiableAt ℝ f w := fun w hw ↦
    (hfcd.differentiableOn one_ne_zero w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
  have hnorm : ∀ w ∈ Metric.ball 0 R, ‖fderiv ℝ f w‖ ≤ M := fun w hw ↦ by
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f w)) w :=
      hasGradientAt_iff_hasFDerivAt.mp (hdiff w hw).hasGradientAt
    rw [hfd.fderiv, LinearIsometryEquiv.norm_map]; exact hgrad w hw
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm (convex_ball 0 R) hw₁ hw₂

private lemma projTan_smul {n : ℕ} (ν w : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    projTan ν (t • w) = t • projTan ν w := by
  simp [projTan_def, real_inner_smul_left, smul_sub, smul_smul]

private lemma measurableSet_symmDiff_sphere {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (x : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    MeasurableSet {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      (x + a • (θ : EuclideanSpace ℝ (Fin n)) ∈ Ω) ≠
        (x + b • (θ : EuclideanSpace ℝ (Fin n)) ∈ Ω)} := by
  let A₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {θ | x + a • (θ : EuclideanSpace ℝ (Fin n)) ∈ Ω}
  let A₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {θ | x + b • (θ : EuclideanSpace ℝ (Fin n)) ∈ Ω}
  have hA₁ : MeasurableSet A₁ :=
    (hΩ_open.preimage (continuous_const.add (continuous_subtype_val.const_smul a))).measurableSet
  have hA₂ : MeasurableSet A₂ :=
    (hΩ_open.preimage (continuous_const.add (continuous_subtype_val.const_smul b))).measurableSet
  have hEq : {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      (x + a • (θ : EuclideanSpace ℝ (Fin n)) ∈ Ω) ≠
        (x + b • (θ : EuclideanSpace ℝ (Fin n)) ∈ Ω)} = symmDiff A₁ A₂ := by
    ext θ; simp only [A₁, A₂, mem_symmDiff, mem_ofPred_eq]; tauto
  rw [hEq]; exact hA₁.symmDiff hA₂

/-- For a unit direction `θ` where the ray `x + t • θ` changes membership in `Ω` between `lam₁`
and `lam₂`, the normal component `s = ⟨θ, ν⟩` satisfies `|s| ≤ M ‖projTan ν θ‖` and
`|s - f(lam₁ • projTan ν θ) / lam₁| ≤ 2 (lam₂ - lam₁) / lam₁`. -/
private lemma sphere_symmDiff_cone_estimates {n : ℕ} {r δ M lam₁ lam₂ : ℝ} (hδ : 0 < δ)
    (hM0 : 0 ≤ M) (hM1 : M < 1) (hlam1 : 0 < lam₁) (hlam12 : lam₁ ≤ lam₂)
    (hlam2 : lam₂ ≤ r + δ / 2) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfcd : ContDiffOn ℝ 1 f (Metric.ball 0 (r + δ))) (hf0 : f 0 = 0)
    (hfproj : ∀ w, f (projTan ν w) = f w)
    (hfgrad : ∀ w ∈ Metric.ball 0 (r + δ), ‖gradient f w‖ ≤ M)
    (hmemΩ : ∀ y ∈ Metric.ball x (r + δ), y ∈ Ω ↔ inner ℝ (y - x) ν < f (y - x))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1)
    (hdiff : (x + lam₁ • θ ∈ Ω) ≠ (x + lam₂ • θ ∈ Ω)) :
    |inner ℝ θ ν| ≤ M * ‖projTan ν θ‖ ∧
      |inner ℝ θ ν - f (lam₁ • projTan ν θ) / lam₁| ≤ 2 * (lam₂ - lam₁) / lam₁ := by
  set s := inner ℝ θ ν
  set w' := projTan ν θ
  have hw'_le : ‖w'‖ ≤ 1 := by simpa [w', hθ] using norm_projTan_le hν θ
  have hmem_ball_w' : ∀ t ∈ Set.Icc lam₁ lam₂,
      t • w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r + δ) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hlam1 ht.1
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    calc t * ‖w'‖ ≤ t * 1 := by gcongr
      _ = t := mul_one t
      _ ≤ lam₂ := ht.2
      _ < r + δ := by linarith
  have hmem_ball_x : ∀ t ∈ Set.Icc lam₁ lam₂, x + t • θ ∈ Metric.ball x (r + δ) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hlam1 ht.1
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, hθ, mul_one]
    linarith [ht.2]
  have hray_iff : ∀ t ∈ Set.Icc lam₁ lam₂, x + t • θ ∈ Ω ↔ t * s < f (t • w') := fun t ht ↦ by
    rw [hmemΩ _ (hmem_ball_x t ht), add_sub_cancel_left, real_inner_smul_left, ← hfproj (t • θ),
      projTan_smul]
  have hcont : ContinuousOn (fun t : ℝ ↦ t * s - f (t • w')) (Set.Icc lam₁ lam₂) :=
    (continuous_id.mul continuous_const).continuousOn.sub
      (hfcd.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hmem_ball_w')
  have hroot : ∃ t₀ ∈ Set.Icc lam₁ lam₂, t₀ * s = f (t₀ • w') := by
    have h1_iff := hray_iff lam₁ ⟨le_rfl, hlam12⟩
    have h2_iff := hray_iff lam₂ ⟨hlam12, le_rfl⟩
    by_cases h1 : x + lam₁ • θ ∈ Ω
    · have h2 : x + lam₂ • θ ∉ Ω := fun h2 ↦ hdiff (propext ⟨fun _ ↦ h2, fun _ ↦ h1⟩)
      obtain ⟨t₀, ht₀, hzero⟩ := intermediate_value_Icc hlam12 hcont
        ⟨(sub_lt_zero.mpr (h1_iff.mp h1)).le, sub_nonneg.mpr (not_lt.mp (mt h2_iff.mpr h2))⟩
      exact ⟨t₀, ht₀, sub_eq_zero.mp hzero⟩
    · have h2 : x + lam₂ • θ ∈ Ω := by
        by_contra h2; exact hdiff (propext ⟨fun hh ↦ (h1 hh).elim, fun hh ↦ (h2 hh).elim⟩)
      obtain ⟨t₀, ht₀, hzero⟩ := intermediate_value_Icc' hlam12 hcont
        ⟨(sub_lt_zero.mpr (h2_iff.mp h2)).le, sub_nonneg.mpr (not_lt.mp (mt h1_iff.mpr h1))⟩
      exact ⟨t₀, ht₀, sub_eq_zero.mp hzero⟩
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := hroot
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hlam1 ht₀.1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r + δ) := Metric.mem_ball_self (by linarith)
  have hs_le : |s| ≤ M * ‖w'‖ := by
    have hlip := abs_sub_le_of_norm_gradient_le_ball hfcd hfgrad h0_mem (hmem_ball_w' t₀ ht₀)
    rw [hf0, sub_zero, sub_zero, ← ht₀_eq, abs_mul, abs_of_pos ht₀_pos, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht₀_pos] at hlip
    exact le_of_mul_le_mul_left (by linarith : t₀ * |s| ≤ t₀ * (M * ‖w'‖)) ht₀_pos
  have hres : |lam₁ * s - f (lam₁ • w')| ≤ 2 * (lam₂ - lam₁) := by
    have hlip := abs_sub_le_of_norm_gradient_le_ball hfcd hfgrad
      (hmem_ball_w' t₀ ht₀) (hmem_ball_w' lam₁ ⟨le_rfl, hlam12⟩)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht₀.1),
      neg_sub] at hlip
    have hrew : lam₁ * s - f (lam₁ • w') = (lam₁ - t₀) * s - (f (lam₁ • w') - f (t₀ • w')) := by
      rw [← ht₀_eq]; ring
    calc |lam₁ * s - f (lam₁ • w')|
        = |(lam₁ - t₀) * s - (f (lam₁ • w') - f (t₀ • w'))| := by rw [hrew]
      _ ≤ |(lam₁ - t₀) * s| + |f (lam₁ • w') - f (t₀ • w')| := abs_sub _ _
      _ = (t₀ - lam₁) * |s| + |f (lam₁ • w') - f (t₀ • w')| := by
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr ht₀.1), neg_sub]
      _ ≤ (t₀ - lam₁) * (M * ‖w'‖) + M * ((t₀ - lam₁) * ‖w'‖) := by
        gcongr; exact sub_nonneg.mpr ht₀.1
      _ = (t₀ - lam₁) * (2 * M * ‖w'‖) := by ring
      _ ≤ (lam₂ - lam₁) * 2 := by
        have h1 : t₀ - lam₁ ≤ lam₂ - lam₁ := sub_le_sub_right ht₀.2 lam₁
        have h2 : 2 * M * ‖w'‖ ≤ 2 := by nlinarith [norm_nonneg w']
        have h3 : 0 ≤ 2 * M * ‖w'‖ := by positivity
        nlinarith [sub_nonneg.mpr ht₀.1]
      _ = 2 * (lam₂ - lam₁) := by ring
  refine ⟨hs_le, ?_⟩
  rw [show s - f (lam₁ • w') / lam₁ = (lam₁ * s - f (lam₁ • w')) / lam₁ by field_simp [hlam1.ne'],
    abs_div, abs_of_pos hlam1]
  exact div_le_div_of_nonneg_right hres hlam1.le

/-- Pure algebraic lower bound separating two heights `t₁ ≤ t₂` on the same vertical slice of the
radial annulus cone `1 < √(a² + t²) < 2` under `|tᵢ| ≤ M a` (`0 ≤ M < 1`). -/
private lemma algebraic_slice_separation {a M t₁ t₂ : ℝ} (ha : 0 < a) (hM0 : 0 ≤ M) (hM1 : M < 1)
    (ht12 : t₁ ≤ t₂) (ht1 : |t₁| ≤ M * a) (ht2 : |t₂| ≤ M * a)
    (hR1 : Real.sqrt (a ^ 2 + t₁ ^ 2) < 2) (hR2 : Real.sqrt (a ^ 2 + t₂ ^ 2) < 2) :
    ((1 - M ^ 2) / (2 * (1 + M ^ 2))) * (t₂ - t₁) ≤
      (t₂ / Real.sqrt (a ^ 2 + t₂ ^ 2) - t₁ / Real.sqrt (a ^ 2 + t₁ ^ 2)) -
        M * |a / Real.sqrt (a ^ 2 + t₂ ^ 2) - a / Real.sqrt (a ^ 2 + t₁ ^ 2)| := by
  set R₁ := Real.sqrt (a ^ 2 + t₁ ^ 2)
  set R₂ := Real.sqrt (a ^ 2 + t₂ ^ 2)
  have hR₁_pos : 0 < R₁ := Real.sqrt_pos.mpr (by positivity)
  have hR₂_pos : 0 < R₂ := Real.sqrt_pos.mpr (by positivity)
  have hR₁_sq : R₁ ^ 2 = a ^ 2 + t₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hR₂_sq : R₂ ^ 2 = a ^ 2 + t₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hRsum_pos : 0 < R₁ + R₂ := add_pos hR₁_pos hR₂_pos
  have hD_pos : 0 < R₁ * R₂ * (R₁ + R₂) := by positivity
  have hCS : a ^ 2 + t₁ * t₂ ≤ R₁ * R₂ := by
    have hsq : (a ^ 2 + t₁ * t₂) ^ 2 ≤ (R₁ * R₂) ^ 2 := by
      have hid : (R₁ * R₂) ^ 2 - (a ^ 2 + t₁ * t₂) ^ 2 = a ^ 2 * (t₁ - t₂) ^ 2 := by
        linear_combination (a ^ 2 + t₂ ^ 2) * hR₁_sq + R₁ ^ 2 * hR₂_sq
      nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (t₁ - t₂))]
    nlinarith [mul_pos hR₁_pos hR₂_pos]
  have ht1_sq : t₁ ^ 2 ≤ (M * a) ^ 2 := by rw [← sq_abs t₁]; nlinarith [abs_nonneg t₁]
  have ht2_sq : t₂ ^ 2 ≤ (M * a) ^ 2 := by rw [← sq_abs t₂]; nlinarith [abs_nonneg t₂]
  have hR₁R₂_le : R₁ * R₂ ≤ (1 + M ^ 2) * a ^ 2 := by
    have hsq : (R₁ * R₂) ^ 2 ≤ ((1 + M ^ 2) * a ^ 2) ^ 2 := by
      have h1 : a ^ 2 + t₁ ^ 2 ≤ (1 + M ^ 2) * a ^ 2 := by nlinarith
      have h2 : a ^ 2 + t₂ ^ 2 ≤ (1 + M ^ 2) * a ^ 2 := by nlinarith
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      rw [mul_pow, hR₁_sq, hR₂_sq]; simpa only [sq] using hmul
    nlinarith [mul_pos hR₁_pos hR₂_pos, sq_nonneg a, sq_nonneg M]
  have hD_le : R₁ * R₂ * (R₁ + R₂) ≤ 4 * (1 + M ^ 2) * a ^ 2 := by
    nlinarith [mul_pos hR₁_pos hR₂_pos]
  have hdiff1 : t₂ / R₂ - t₁ / R₁ =
      (t₂ - t₁) * (a ^ 2 + R₁ * R₂ - t₁ * t₂) / (R₁ * R₂ * (R₁ + R₂)) := by
    field_simp [hR₁_pos.ne', hR₂_pos.ne', hRsum_pos.ne']
    linear_combination t₂ * hR₁_sq - t₁ * hR₂_sq
  have hdiff2_raw : a / R₂ - a / R₁ =
      -(t₂ - t₁) * (a * (t₁ + t₂)) / (R₁ * R₂ * (R₁ + R₂)) := by
    field_simp [hR₁_pos.ne', hR₂_pos.ne', hRsum_pos.ne']
    linear_combination hR₁_sq - hR₂_sq
  have hdiff2 : |a / R₂ - a / R₁| =
      (t₂ - t₁) * (a * |t₁ + t₂|) / (R₁ * R₂ * (R₁ + R₂)) := by
    rw [hdiff2_raw, abs_div, abs_mul, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht12),
      abs_of_pos ha, abs_of_pos hD_pos]
  have habs_sum : |t₁ + t₂| ≤ 2 * M * a := (abs_add_le t₁ t₂).trans (by linarith)
  have hnum : 2 * (1 - M ^ 2) * a ^ 2 ≤
      (a ^ 2 + R₁ * R₂ - t₁ * t₂) - M * (a * |t₁ + t₂|) := by
    have hM_term : M * (a * |t₁ + t₂|) ≤ 2 * M ^ 2 * a ^ 2 := by
      have h1 : a * |t₁ + t₂| ≤ a * (2 * M * a) := mul_le_mul_of_nonneg_left habs_sum ha.le
      nlinarith
    linarith [hCS, hM_term]
  have h1M2_pos : 0 < 1 - M ^ 2 := by nlinarith
  have h2M2_pos : 0 < 2 * (1 + M ^ 2) := by positivity
  rw [hdiff1, hdiff2, mul_div_assoc', ← sub_div,
    show (t₂ - t₁) * (a ^ 2 + R₁ * R₂ - t₁ * t₂) - M * ((t₂ - t₁) * (a * |t₁ + t₂|)) =
      (t₂ - t₁) * ((a ^ 2 + R₁ * R₂ - t₁ * t₂) - M * (a * |t₁ + t₂|)) by ring,
    div_mul_eq_mul_div, div_le_div_iff₀ h2M2_pos hD_pos]
  have hstep : (1 - M ^ 2) * (R₁ * R₂ * (R₁ + R₂)) ≤
      ((a ^ 2 + R₁ * R₂ - t₁ * t₂) - M * (a * |t₁ + t₂|)) * (2 * (1 + M ^ 2)) := by
    calc (1 - M ^ 2) * (R₁ * R₂ * (R₁ + R₂))
        ≤ (1 - M ^ 2) * (4 * (1 + M ^ 2) * a ^ 2) := by gcongr
      _ = (2 * (1 - M ^ 2) * a ^ 2) * (2 * (1 + M ^ 2)) := by ring
      _ ≤ ((a ^ 2 + R₁ * R₂ - t₁ * t₂) - M * (a * |t₁ + t₂|)) * (2 * (1 + M ^ 2)) := by gcongr
  linarith [mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr ht12)]

/-- Any subset of `ℝ` with pairwise differences bounded by `L ≥ 0` has measure at most `L`. -/
private lemma volume_le_of_diam_bound {S : Set ℝ} {L : ℝ}
    (hbound : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₂ - t₁ ≤ L) : volume S ≤ ENNReal.ofReal L := by
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have hbdd : BddBelow S := ⟨t₀ - L, fun t ht ↦ by linarith [hbound t ht t₀ ht₀]⟩
    have hsub : S ⊆ Set.Icc (sInf S) (sInf S + L) := fun t ht ↦
      ⟨csInf_le hbdd ht, by
        have hle : t - L ≤ sInf S := le_csInf ⟨t₀, ht₀⟩ fun s hs ↦ by linarith [hbound s hs t ht]
        linarith⟩
    calc volume S ≤ volume (Set.Icc (sInf S) (sInf S + L)) := measure_mono hsub
      _ = ENNReal.ofReal (sInf S + L - sInf S) := Real.volume_Icc
      _ = ENNReal.ofReal L := by ring_nf
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le

/-- Surface-measure bound on the symmetric-difference set on `S^m` between radii `lam₁ ≤ lam₂`,
proved by lifting to the radial annulus cone `1 < ‖u‖ < 2`, rotating `ν` to `e₀`, and applying
Fubini with the algebraic vertical-slice separation estimate. -/
private lemma toSphere_symmDiff_le_of_uniformC1Graph {m : ℕ} {r δ M lam₁ lam₂ : ℝ} (hδ : 0 < δ)
    (hM0 : 0 ≤ M) (hM1 : M < 1) (hlam1 : 0 < lam₁) (hlam12 : lam₁ ≤ lam₂)
    (hlam2 : lam₂ ≤ r + δ / 2) {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x ν : EuclideanSpace ℝ (Fin (m + 1))} (hν : ‖ν‖ = 1)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hfcd : ContDiffOn ℝ 1 f (Metric.ball 0 (r + δ))) (hf0 : f 0 = 0)
    (hfproj : ∀ w, f (projTan ν w) = f w)
    (hfgrad : ∀ w ∈ Metric.ball 0 (r + δ), ‖gradient f w‖ ≤ M)
    (hmemΩ : ∀ y ∈ Metric.ball x (r + δ), y ∈ Ω ↔ inner ℝ (y - x) ν < f (y - x)) :
    volume.toSphere.real
      {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        (x + lam₁ • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ω) ≠
          (x + lam₂ • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ω)} ≤
      (4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2)) * ((lam₂ - lam₁) / lam₁) := by
  let E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    {θ | (x + lam₁ • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ω) ≠
      (x + lam₂ • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ω)}
  let K : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {u | 1 < ‖u‖ ∧ ‖u‖ < 2 ∧
      ((x + (lam₁ / ‖u‖) • u ∈ Ω) ≠ (x + (lam₂ / ‖u‖) • u ∈ Ω))}
  have hK_meas : MeasurableSet K := by
    have hB : ∀ c : ℝ, MeasurableSet {u : EuclideanSpace ℝ (Fin (m + 1)) | x + (c / ‖u‖) • u ∈ Ω} :=
      fun c ↦ hΩ_open.measurableSet.preimage
        (measurable_const.add ((measurable_const.div measurable_norm).smul measurable_id))
    have hK_eq : K = ({u | (1 : ℝ) < ‖u‖} ∩ {u | ‖u‖ < (2 : ℝ)}) ∩
        symmDiff {u | x + (lam₁ / ‖u‖) • u ∈ Ω} {u | x + (lam₂ / ‖u‖) • u ∈ Ω} := by
      ext u; simp only [K, mem_inter_iff, mem_symmDiff, mem_ofPred_eq]; tauto
    rw [hK_eq]
    exact ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet).inter
      ((hB lam₁).symmDiff (hB lam₂))
  have hE_meas : MeasurableSet E := measurableSet_symmDiff_sphere hΩ_open x lam₁ lam₂
  -- Step 1: `volume.toSphere E ≤ volume K` via polar coordinates on `1 < ρ < 2`.
  have hSphere_le_K : volume.toSphere E ≤ volume K := by
    have hpolar := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))
      (f := K.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hK_meas)
    rw [lintegral_indicator hK_meas, setLIntegral_one] at hpolar
    rw [hpolar, ← setLIntegral_one (μ := volume.toSphere) E, ← lintegral_indicator hE_meas]
    refine lintegral_mono fun θ ↦ ?_
    by_cases hθE : θ ∈ E
    · rw [Set.indicator_of_mem hθE]
      have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun ρ hρ ↦ lt_trans zero_lt_one hρ.1
      calc (1 : ℝ≥0∞) = volume (Set.Ioo (1 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
        _ = ∫⁻ _ in Set.Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) := (setLIntegral_one _).symm
        _ ≤ ∫⁻ ρ in Set.Ioo (1 : ℝ) 2,
              ENNReal.ofReal (ρ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1)) *
                K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ρ • (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
          refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ ↦ ?_
          have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ.1
          have hnorm_ρθ : ‖ρ • (θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = ρ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, norm_eq_of_mem_sphere θ, mul_one]
          have hmemK : ρ • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ K := by
            refine ⟨by rw [hnorm_ρθ]; exact hρ.1, by rw [hnorm_ρθ]; exact hρ.2, ?_⟩
            rw [hnorm_ρθ, smul_smul, div_mul_cancel₀ _ hρ_pos.ne', smul_smul,
              div_mul_cancel₀ _ hρ_pos.ne']
            exact hθE
          rw [Set.indicator_of_mem hmemK, mul_one]
          simpa using ENNReal.ofReal_le_ofReal
            (one_le_pow₀ hρ.1.le :
              (1 : ℝ) ≤ ρ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1))
        _ ≤ ∫⁻ ρ in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (ρ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1)) *
                K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ρ • (θ : EuclideanSpace ℝ (Fin (m + 1)))) :=
          lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    · rw [Set.indicator_of_notMem hθE]; exact zero_le
  -- Step 2: Rotate `ν` to `e₀` and split coordinates `ℝ^{m+1} ≃ᵐ ℝ × (Fin m → ℝ)`.
  obtain ⟨U, hUν⟩ := exists_linearIsometryEquiv_map_unit_eq_single hν
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hUsymm_e₀ : U.symm e₀ = ν := by rw [← hUν, LinearIsometryEquiv.symm_apply_apply]
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
    (U.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).comp
        U.measurePreserving)
  let u₀ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y' ↦ U.symm (WithLp.toLp 2 (Fin.cons 0 y'))
  have hΦ_symm : ∀ (t : ℝ) (y' : Fin m → ℝ), Φ.symm (t, y') = u₀ y' + t • ν := fun t y' ↦ by
    change U.symm (WithLp.toLp 2 (Fin.insertNth (0 : Fin (m + 1)) t y')) = u₀ y' + t • ν
    rw [← hUsymm_e₀, ← map_smul, ← map_add]
    congr 1; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e₀]
  have hu₀_orth : ∀ y' : Fin m → ℝ, inner ℝ (u₀ y') ν = 0 := fun y' ↦ by
    rw [← hUsymm_e₀, LinearIsometryEquiv.inner_map_map]
    dsimp only [e₀]; rw [EuclideanSpace.inner_single_right]; simp
  have hu₀_norm_sq : ∀ y' : Fin m → ℝ, ‖u₀ y'‖ ^ 2 = ∑ j : Fin m, (y' j) ^ 2 := fun y' ↦ by
    dsimp only [u₀]; rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp
  have hu_norm : ∀ (y' : Fin m → ℝ) (t : ℝ),
      ‖u₀ y' + t • ν‖ = Real.sqrt (‖u₀ y'‖ ^ 2 + t ^ 2) := fun y' t ↦ by
    have hsq : ‖u₀ y' + t • ν‖ ^ 2 = ‖u₀ y'‖ ^ 2 + t ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, hu₀_orth y', mul_zero,
        norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (u₀ y' + t • ν)), hsq]
  -- Step 3: Slice diameter bound for each fixed `y' : Fin m → ℝ`.
  set L : ℝ := (8 * (1 + M ^ 2) / (1 - M ^ 2)) * ((lam₂ - lam₁) / lam₁)
  have h1M2_pos : 0 < 1 - M ^ 2 := by nlinarith
  have hL_nonneg : 0 ≤ L := by have : 0 ≤ lam₂ - lam₁ := sub_nonneg.mpr hlam12; positivity
  let Q : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc (-2 : ℝ) 2
  have hslice_bound : ∀ y' : Fin m → ℝ,
      volume {t : ℝ | Φ.symm (t, y') ∈ K} ≤ Q.indicator (fun _ ↦ ENNReal.ofReal L) y' := by
    intro y'
    set a := ‖u₀ y'‖
    have hmem_props : ∀ t : ℝ, Φ.symm (t, y') ∈ K →
        1 < Real.sqrt (a ^ 2 + t ^ 2) ∧ Real.sqrt (a ^ 2 + t ^ 2) < 2 ∧ |t| ≤ M * a ∧
        |t / Real.sqrt (a ^ 2 + t ^ 2) -
          f ((lam₁ / Real.sqrt (a ^ 2 + t ^ 2)) • u₀ y') / lam₁| ≤
          2 * (lam₂ - lam₁) / lam₁ := by
      intro t ht; rw [hΦ_symm t y'] at ht; rcases ht with ⟨hgt1, hlt2, hne⟩
      set R := Real.sqrt (a ^ 2 + t ^ 2)
      have hnorm_u : ‖u₀ y' + t • ν‖ = R := hu_norm y' t
      rw [hnorm_u] at hgt1 hlt2 hne
      have hR_pos : 0 < R := lt_trans zero_lt_one hgt1
      set θ := R⁻¹ • (u₀ y' + t • ν)
      have hθ : ‖θ‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hnorm_u,
          inv_mul_cancel₀ hR_pos.ne']
      have hdiff_θ : (x + lam₁ • θ ∈ Ω) ≠ (x + lam₂ • θ ∈ Ω) := by
        simpa only [θ, smul_smul, ← div_eq_mul_inv] using hne
      have hest := sphere_symmDiff_cone_estimates hδ hM0 hM1 hlam1 hlam12 hlam2 hν hfcd hf0 hfproj
        hfgrad hmemΩ hθ hdiff_θ
      have hinner_θ : inner ℝ θ ν = t / R := by
        dsimp only [θ]; rw [real_inner_smul_left, inner_add_left, hu₀_orth y', zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one, div_eq_inv_mul]
      have hproj_θ : projTan ν θ = R⁻¹ • u₀ y' := by
        dsimp only [θ]; rw [projTan_smul, projTan_def, inner_add_left, hu₀_orth y', zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
          add_sub_cancel_right]
      have hnorm_proj : ‖projTan ν θ‖ = a / R := by
        rw [hproj_θ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), div_eq_inv_mul]
      have hlam_proj : lam₁ • projTan ν θ = (lam₁ / R) • u₀ y' := by
        rw [hproj_θ, smul_smul, div_eq_mul_inv]
      rw [hinner_θ, hnorm_proj, hlam_proj] at hest
      have ht_le : |t| ≤ M * a := by
        have h1 := hest.1
        rwa [abs_div, abs_of_pos hR_pos, mul_div_assoc',
          div_le_div_iff_of_pos_right hR_pos] at h1
      exact ⟨hgt1, hlt2, ht_le, hest.2⟩
    by_cases hy'Q : y' ∈ Q
    · rw [Set.indicator_of_mem hy'Q]
      refine volume_le_of_diam_bound fun t₁ ht₁ t₂ ht₂ ↦ ?_
      by_cases h12 : t₁ ≤ t₂
      · obtain ⟨hR1_gt, hR1_lt, ht1_le, hres1⟩ := hmem_props t₁ ht₁
        obtain ⟨hR2_gt, hR2_lt, ht2_le, hres2⟩ := hmem_props t₂ ht₂
        have ha_pos : 0 < a := by
          refine lt_of_le_of_ne (norm_nonneg _) fun ha0 ↦ ?_
          have ht1_0 : t₁ = 0 := abs_nonpos_iff.mp (by rw [← ha0, mul_zero] at ht1_le; exact ht1_le)
          rw [← ha0, ht1_0] at hR1_gt; norm_num at hR1_gt
        set R₁ := Real.sqrt (a ^ 2 + t₁ ^ 2)
        set R₂ := Real.sqrt (a ^ 2 + t₂ ^ 2)
        have hmem_ball : ∀ t : ℝ, (lam₁ / Real.sqrt (a ^ 2 + t ^ 2)) • u₀ y' ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r + δ) := fun t ↦ by
          have hRt_pos : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have ha_le : a ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
            conv_lhs => rw [← Real.sqrt_sq ha_pos.le]
            exact Real.sqrt_le_sqrt (by nlinarith)
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hlam1 hRt_pos)]
          have : lam₁ / Real.sqrt (a ^ 2 + t ^ 2) * a ≤ lam₁ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hRt_pos]
            exact mul_le_mul_of_nonneg_left ha_le hlam1.le
          linarith
        have hflip : |f ((lam₁ / R₂) • u₀ y') / lam₁ - f ((lam₁ / R₁) • u₀ y') / lam₁| ≤
            M * |a / R₂ - a / R₁| := by
          have hlip := abs_sub_le_of_norm_gradient_le_ball hfcd hfgrad
            (hmem_ball t₁) (hmem_ball t₂)
          have hnorm_diff : ‖(lam₁ / R₂) • u₀ y' - (lam₁ / R₁) • u₀ y'‖ =
              lam₁ * |a / R₂ - a / R₁| := by
            rw [← sub_smul, norm_smul, Real.norm_eq_abs]
            calc |lam₁ / R₂ - lam₁ / R₁| * a = |(lam₁ / R₂ - lam₁ / R₁) * a| := by
                  rw [abs_mul, abs_of_pos ha_pos]
              _ = |lam₁ * (a / R₂ - a / R₁)| := by ring_nf
              _ = lam₁ * |a / R₂ - a / R₁| := by rw [abs_mul, abs_of_pos hlam1]
          rw [hnorm_diff] at hlip
          rw [← sub_div, abs_div, abs_of_pos hlam1, div_le_iff₀ hlam1]; linarith
        have halg : ((1 - M ^ 2) / (2 * (1 + M ^ 2))) * (t₂ - t₁) ≤
            (t₂ / R₂ - t₁ / R₁) - M * |a / R₂ - a / R₁| :=
          algebraic_slice_separation ha_pos hM0 hM1 h12 ht1_le ht2_le hR1_lt hR2_lt
        have hchain : ((1 - M ^ 2) / (2 * (1 + M ^ 2))) * (t₂ - t₁) ≤
            4 * (lam₂ - lam₁) / lam₁ := by
          set h1 := t₁ / R₁ - f ((lam₁ / R₁) • u₀ y') / lam₁
          set h2 := t₂ / R₂ - f ((lam₁ / R₂) • u₀ y') / lam₁
          have h12_eq : (t₂ / R₂ - t₁ / R₁) -
              (f ((lam₁ / R₂) • u₀ y') / lam₁ - f ((lam₁ / R₁) • u₀ y') / lam₁) = h2 - h1 := by
            dsimp only [h1, h2]; ring
          have hdiff_le : h2 - h1 ≤ |h2| + |h1| := by linarith [le_abs_self h2, neg_abs_le h1]
          have h12_bound : (t₂ / R₂ - t₁ / R₁) - M * |a / R₂ - a / R₁| ≤ h2 - h1 := by
            linarith [le_abs_self (f ((lam₁ / R₂) • u₀ y') / lam₁ -
              f ((lam₁ / R₁) • u₀ y') / lam₁), hflip, h12_eq]
          have hsum4 : 2 * (lam₂ - lam₁) / lam₁ + 2 * (lam₂ - lam₁) / lam₁ =
              4 * (lam₂ - lam₁) / lam₁ := by ring
          linarith [halg, h12_bound, hdiff_le, hres1, hres2, hsum4]
        have hc_pos : 0 < (1 - M ^ 2) / (2 * (1 + M ^ 2)) := by positivity
        have hL_eq : L = (4 * (lam₂ - lam₁) / lam₁) / ((1 - M ^ 2) / (2 * (1 + M ^ 2))) := by
          dsimp only [L]
          field_simp [h1M2_pos.ne', (by positivity : (1 + M ^ 2 : ℝ) ≠ 0), hlam1.ne']; ring
        rw [hL_eq, le_div_iff₀ hc_pos]; linarith
      · linarith
    · rw [Set.indicator_of_notMem hy'Q]
      have hempty : {t : ℝ | Φ.symm (t, y') ∈ K} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ht; apply hy'Q
        obtain ⟨_, hR_lt, _, _⟩ := hmem_props t ht
        have ha_lt2 : a ^ 2 < 4 := by
          have hsq : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 < 2 ^ 2 := by
            nlinarith [Real.sqrt_nonneg (a ^ 2 + t ^ 2)]
          rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith
        intro j _
        have hj_sq : (y' j) ^ 2 ≤ a ^ 2 := by
          dsimp only [a]; rw [hu₀_norm_sq y']
          exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (y' k)) (Finset.mem_univ j)
        exact abs_le.mp (by nlinarith [sq_abs (y' j), abs_nonneg (y' j)] : |y' j| ≤ 2)
      rw [hempty, measure_empty]
  -- Step 4: Integrate the slice bound over `y' : Fin m → ℝ` by Fubini.
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ_vol : volume Q = ENNReal.ofReal ((4 : ℝ) ^ m) := by
    dsimp only [Q]
    rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ : Fin m ↦ volume from rfl,
      Measure.pi_pi]
    have h4 : (volume : Measure ℝ) (Set.Icc (-2 : ℝ) 2) = ENNReal.ofReal 4 := by
      rw [Real.volume_Icc]; norm_num
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h4,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4)]
  have hK_vol_le : volume K ≤ ENNReal.ofReal ((4 : ℝ) ^ m * L) := by
    have hpre_meas : MeasurableSet (Φ.symm ⁻¹' K) := Φ.symm.measurable hK_meas
    have hK_eq : volume K = volume (Φ.symm ⁻¹' K) :=
      ((hΦ_mp.symm Φ).measure_preimage hK_meas.nullMeasurableSet).symm
    rw [hK_eq, show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl,
      MeasureTheory.Measure.prod_apply_symm hpre_meas]
    calc ∫⁻ y' : Fin m → ℝ, volume {t : ℝ | Φ.symm (t, y') ∈ K} ∂volume
        ≤ ∫⁻ y' : Fin m → ℝ, Q.indicator (fun _ ↦ ENNReal.ofReal L) y' ∂volume :=
          lintegral_mono hslice_bound
      _ = ENNReal.ofReal L * volume Q := by rw [lintegral_indicator hQ_meas, setLIntegral_const]
      _ = ENNReal.ofReal ((4 : ℝ) ^ m * L) := by
          rw [hQ_vol, ← ENNReal.ofReal_mul hL_nonneg, mul_comm]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSphere_le_K.trans hK_vol_le)
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  change (volume.toSphere E).toReal ≤ _
  linarith [hreal, show (4 : ℝ) ^ m * L =
    (4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2)) * ((lam₂ - lam₁) / lam₁) by dsimp only [L]; ring]

/-- In dimension `n = 1`, `sphereNormalVec Ω x lam` is constant for `lam ∈ (0, r + δ)` under
`HasUniformC1GraphBoundary Ω r`. -/
private lemma sphereNormalVec_eq_of_dim_one {r δ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} {x ν : EuclideanSpace ℝ (Fin 1)} (hν : ‖ν‖ = 1)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf0 : f 0 = 0) (hfproj : ∀ w, f (projTan ν w) = f w)
    (hmemΩ : ∀ y ∈ Metric.ball x (r + δ), y ∈ Ω ↔ inner ℝ (y - x) ν < f (y - x))
    {lam₁ lam₂ : ℝ} (h1 : lam₁ ∈ Set.Ioo 0 (r + δ)) (h2 : lam₂ ∈ Set.Ioo 0 (r + δ)) :
    sphereNormalVec Ω x lam₂ = sphereNormalVec Ω x lam₁ := by
  have hproj0 : ∀ w : EuclideanSpace ℝ (Fin 1), projTan ν w = 0 := fun w ↦ by
    have hν0_sq : (ν 0) ^ 2 = 1 := by
      have hsq : ‖ν‖ ^ 2 = ∑ i : Fin 1, ‖ν i‖ ^ 2 := EuclideanSpace.norm_sq_eq ν
      rw [hν, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq; exact hsq.symm
    ext i; fin_cases i
    simp only [projTan_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      Fin.mk_zero]
    linear_combination -w.ofLp 0 * hν0_sq
  have hf_zero : ∀ w : EuclideanSpace ℝ (Fin 1), f w = 0 := fun w ↦ by
    rw [← hfproj w, hproj0 w, hf0]
  have hmem_iff : ∀ {lam : ℝ}, lam ∈ Set.Ioo 0 (r + δ) →
      ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        x + lam • (θ : EuclideanSpace ℝ (Fin 1)) ∈ Ω ↔
          inner ℝ (θ : EuclideanSpace ℝ (Fin 1)) ν < 0 := fun {lam} hlam θ ↦ by
    have hball : x + lam • (θ : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball x (r + δ) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hlam.1, norm_eq_of_mem_sphere θ, mul_one]
      exact hlam.2
    rw [hmemΩ _ hball, add_sub_cancel_left, hf_zero, real_inner_smul_left, mul_neg_iff]
    exact ⟨fun h ↦ h.elim (fun h ↦ h.2) (fun h ↦ by linarith [hlam.1]), fun h ↦ Or.inl ⟨hlam.1, h⟩⟩
  rw [sphereNormalVec_def, sphereNormalVec_def]; simp only [Nat.sub_self, pow_zero]
  congr 2; ext θ
  have hiff : (x + lam₂ • (θ : EuclideanSpace ℝ (Fin 1)) ∈ Ω) ↔
      (x + lam₁ • (θ : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :=
    (hmem_iff h2 θ).trans (hmem_iff h1 θ).symm
  by_cases hmem : x + lam₁ • (θ : EuclideanSpace ℝ (Fin 1)) ∈ Ω
  · simp [hmem, hiff.mpr hmem]
  · simp [hmem, mt hiff.mp hmem]

/-- Elementary power-difference bound: for `0 ≤ a ≤ b ≤ R` and `1 ≤ k`,
`b ^ k - a ^ k ≤ k * R ^ (k - 1) * (b - a)`. -/
private lemma pow_sub_pow_le {a b R : ℝ} {k : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
    b ^ k - a ^ k ≤ (k : ℝ) * R ^ (k - 1) * (b - a) := by
  have hR : 0 ≤ R := ha.trans (hab.trans hbR)
  have hbd : ∀ t ∈ Set.Icc a b, ‖(k : ℝ) * t ^ (k - 1)‖ ≤ (k : ℝ) * R ^ (k - 1) := fun t ht ↦ by
    have ht0 : 0 ≤ t := ha.trans ht.1
    have htR : t ≤ R := ht.2.trans hbR
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_pow k t).hasDerivWithinAt) hbd (convex_Icc a b) ⟨le_rfl, hab⟩
    ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab k))] at hmv
  exact hmv

private lemma norm_integral_sphere_indicator_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Ω.indicator (fun _ ↦ (1 : ℝ)) (x + t • (θ : EuclideanSpace ℝ (Fin n))) •
        (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere‖ ≤
      volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖Ω.indicator (fun _ ↦ (1 : ℝ)) (x + t • (θ : EuclideanSpace ℝ (Fin n))) •
            (θ : EuclideanSpace ℝ (Fin n))‖ ∂volume.toSphere
      ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (1 : ℝ) ∂volume.toSphere := by
        refine integral_mono (integrable_sphere_indicator_smul hΩ x t).norm
          (integrable_const (1 : ℝ)) fun θ ↦ ?_
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
        by_cases hmem : x + t • (θ : EuclideanSpace ℝ (Fin n)) ∈ Ω <;> simp [hmem]
    _ = volume.toSphere.real Set.univ := by simp

private lemma abs_sphereNormalIntegral_sub_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (x e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ ≤ 1) (lam₁ lam₂ : ℝ) :
    |sphereNormalIntegral Ω x e lam₂ - sphereNormalIntegral Ω x e lam₁| ≤
      ‖sphereNormalVec Ω x lam₂ - sphereNormalVec Ω x lam₁‖ := by
  rw [← inner_sphereNormalVec_eq hΩ, ← inner_sphereNormalVec_eq hΩ, ← inner_sub_left]
  calc |inner ℝ (sphereNormalVec Ω x lam₂ - sphereNormalVec Ω x lam₁) e|
      ≤ ‖sphereNormalVec Ω x lam₂ - sphereNormalVec Ω x lam₁‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖sphereNormalVec Ω x lam₂ - sphereNormalVec Ω x lam₁‖ * 1 := by gcongr
    _ = ‖sphereNormalVec Ω x lam₂ - sphereNormalVec Ω x lam₁‖ := mul_one _

/-- For `n ≥ 2` and `HasUniformC1GraphBoundary Ω r` (`r > 0`), the vector-valued spherical
boundary integral `lam ↦ sphereNormalVec Ω x lam` is uniformly Lipschitz on `[0, r + δ / 2]` with
a constant independent of `x ∈ frontier Ω`. -/
theorem exists_lipschitz_sphereNormalVec_Icc_of_uniformC1Graph {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 < r) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ x ∈ frontier Ω, ∀ lam₁ ∈ Set.Icc (0 : ℝ) (r + δ / 2),
        ∀ lam₂ ∈ Set.Icc (0 : ℝ) (r + δ / 2),
          ‖sphereNormalVec Ω x lam₂ - sphereNormalVec Ω x lam₁‖ ≤ C * |lam₂ - lam₁| := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  rw [hasUniformC1GraphBoundary_def] at hΩ
  obtain ⟨hopen, _, _, δ, hδ, M, hM0, hM1, hgraph⟩ := hΩ
  set R : ℝ := r + δ / 2
  have hR_pos : 0 < R := by positivity
  have h1M2_pos : 0 < 1 - M ^ 2 := by nlinarith
  set S_vol : ℝ := volume.toSphere.real
    (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
  set C : ℝ := R ^ (m - 1) *
    ((m : ℝ) * S_vol + (4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2)))
  have hS_vol_nn : 0 ≤ S_vol := ENNReal.toReal_nonneg
  refine ⟨δ, C, hδ, by positivity, fun x hx lam₁ hlam₁ lam₂ hlam₂ ↦ ?_⟩
  have hordered : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) R → b ∈ Set.Icc (0 : ℝ) R → a ≤ b →
      ‖sphereNormalVec Ω x b - sphereNormalVec Ω x a‖ ≤ C * (b - a) := by
    intro a b ha hb hab
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : sphereNormalVec Ω x 0 = 0 := by
        rw [sphereNormalVec_def, Nat.add_sub_cancel, zero_pow (by omega), neg_zero, zero_smul]
      rw [h0, sub_zero, sub_zero, sphereNormalVec_def, Nat.add_sub_cancel, norm_smul, norm_neg,
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hb.1 _)]
      have hpow_b : b ^ m ≤ R ^ (m - 1) * b := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 (m - 1)) hb.1
      have hS_le_C : R ^ (m - 1) * S_vol ≤ C := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h2 : 0 ≤ (4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2)) := by positivity
        have h3 : S_vol ≤ (m : ℝ) * S_vol + (4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2)) := by
          nlinarith
        exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hR_pos.le (m - 1))
      calc b ^ m * _ ≤ b ^ m * S_vol := mul_le_mul_of_nonneg_left
            (norm_integral_sphere_indicator_le hopen.measurableSet x b) (pow_nonneg hb.1 m)
        _ ≤ (R ^ (m - 1) * b) * S_vol := mul_le_mul_of_nonneg_right hpow_b hS_vol_nn
        _ = (R ^ (m - 1) * S_vol) * b := by ring
        _ ≤ C * b := mul_le_mul_of_nonneg_right hS_le_C hb.1
    · have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
      obtain ⟨ν, hν, f, hfcd, hf0, _, hfproj, hfgrad, hmemΩ, _⟩ := hgraph x hx
      set Ib := ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        Ω.indicator (fun _ ↦ (1 : ℝ)) (x + b • (θ : EuclideanSpace ℝ (Fin (m + 1)))) •
          (θ : EuclideanSpace ℝ (Fin (m + 1))) ∂volume.toSphere
      set Ia := ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        Ω.indicator (fun _ ↦ (1 : ℝ)) (x + a • (θ : EuclideanSpace ℝ (Fin (m + 1)))) •
          (θ : EuclideanSpace ℝ (Fin (m + 1))) ∂volume.toSphere
      have hdecomp : sphereNormalVec Ω x b - sphereNormalVec Ω x a =
          -((b ^ m - a ^ m) • Ib + a ^ m • (Ib - Ia)) := by
        rw [sphereNormalVec_def, sphereNormalVec_def]; simp only [Nat.add_sub_cancel]; module
      have htri : ‖sphereNormalVec Ω x b - sphereNormalVec Ω x a‖ ≤
          (b ^ m - a ^ m) * ‖Ib‖ + a ^ m * ‖Ib - Ia‖ := by
        rw [hdecomp, norm_neg]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha.1 hab m)),
          abs_of_nonneg (pow_nonneg ha.1 m)]
      have hterm1 : (b ^ m - a ^ m) * ‖Ib‖ ≤ R ^ (m - 1) * ((m : ℝ) * S_vol) * (b - a) := by
        calc (b ^ m - a ^ m) * ‖Ib‖
            ≤ ((m : ℝ) * R ^ (m - 1) * (b - a)) * S_vol :=
              mul_le_mul (pow_sub_pow_le ha.1 hab hb.2)
                (norm_integral_sphere_indicator_le hopen.measurableSet x b) (norm_nonneg _)
                (by positivity)
          _ = R ^ (m - 1) * ((m : ℝ) * S_vol) * (b - a) := by ring
      let E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
        {θ | (x + a • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ω) ≠
          (x + b • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ω)}
      have hE_meas : MeasurableSet E := measurableSet_symmDiff_sphere hopen x a b
      have hIdiff : ‖Ib - Ia‖ ≤ volume.toSphere.real E := by
        rw [show Ib - Ia = ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            (Ω.indicator (fun _ ↦ (1 : ℝ)) (x + b • (θ : EuclideanSpace ℝ (Fin (m + 1)))) •
              (θ : EuclideanSpace ℝ (Fin (m + 1))) -
            Ω.indicator (fun _ ↦ (1 : ℝ)) (x + a • (θ : EuclideanSpace ℝ (Fin (m + 1)))) •
              (θ : EuclideanSpace ℝ (Fin (m + 1)))) ∂volume.toSphere from
          (integral_sub (integrable_sphere_indicator_smul hopen.measurableSet x b)
            (integrable_sphere_indicator_smul hopen.measurableSet x a)).symm]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc _ ≤ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
                E.indicator (fun _ ↦ (1 : ℝ)) θ ∂volume.toSphere := by
              refine integral_mono
                ((integrable_sphere_indicator_smul hopen.measurableSet x b).sub
                  (integrable_sphere_indicator_smul hopen.measurableSet x a)).norm
                ((integrable_const (1 : ℝ)).indicator hE_meas) fun θ ↦ ?_
              rw [← sub_smul, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
              by_cases h1 : x + a • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ω <;>
                by_cases h2 : x + b • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ω
              · simp [h1, h2, Set.indicator_nonneg]
              · have hθE : θ ∈ E := fun heq ↦ h2 (heq ▸ h1)
                simp [h1, h2, hθE]
              · have hθE : θ ∈ E := fun heq ↦ h1 (heq.symm ▸ h2)
                simp [h1, h2, hθE]
              · simp [h1, h2, Set.indicator_nonneg]
          _ = volume.toSphere.real E := by
              rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hsymm := toSphere_symmDiff_le_of_uniformC1Graph hδ hM0 hM1 ha_pos hab hb.2 hopen hν
        hfcd hf0 hfproj hfgrad hmemΩ
      have hterm2 : a ^ m * ‖Ib - Ia‖ ≤
          R ^ (m - 1) * ((4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2))) * (b - a) := by
        have ham_eq : a ^ m * ((b - a) / a) = a ^ (m - 1) * (b - a) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          field_simp [ha_pos.ne']
        have hapow_le : a ^ (m - 1) ≤ R ^ (m - 1) := pow_le_pow_left₀ ha.1 ha.2 (m - 1)
        calc a ^ m * ‖Ib - Ia‖
            ≤ a ^ m * ((4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2)) * ((b - a) / a)) :=
              mul_le_mul_of_nonneg_left (hIdiff.trans hsymm) (pow_nonneg ha.1 m)
          _ = ((4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2))) * (a ^ (m - 1) * (b - a)) := by
              rw [← ham_eq]; ring
          _ ≤ ((4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2))) * (R ^ (m - 1) * (b - a)) := by
              gcongr
          _ = R ^ (m - 1) * ((4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2))) * (b - a) := by ring
      linarith [htri, hterm1, hterm2, show R ^ (m - 1) * ((m : ℝ) * S_vol) * (b - a) +
        R ^ (m - 1) * ((4 : ℝ) ^ m * (8 * (1 + M ^ 2) / (1 - M ^ 2))) * (b - a) = C * (b - a) by
        dsimp only [C]; ring]
  rcases le_total lam₁ lam₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]; exact hordered hlam₁ hlam₂ h12
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hordered hlam₂ hlam₁ h21

/-- Under `HasUniformC1GraphBoundary Ω r` (`r > 0`, `n ≥ 1`), the vector-valued spherical boundary
integral `lam ↦ sphereNormalVec Ω x lam` is uniformly Lipschitz on `(0, r + δ / 2]` with a
constant independent of `x ∈ frontier Ω`. -/
theorem exists_lipschitz_sphereNormalVec_Ioc_of_uniformC1Graph {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ x ∈ frontier Ω, ∀ lam₁ ∈ Set.Ioc (0 : ℝ) (r + δ / 2),
        ∀ lam₂ ∈ Set.Ioc (0 : ℝ) (r + δ / 2),
          ‖sphereNormalVec Ω x lam₂ - sphereNormalVec Ω x lam₁‖ ≤ C * |lam₂ - lam₁| := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [hasUniformC1GraphBoundary_def] at hΩ
    obtain ⟨_, _, _, δ, hδ, _, _, _, hgraph⟩ := hΩ
    refine ⟨δ, 0, hδ, le_rfl, fun x hx lam₁ h1 lam₂ h2 ↦ ?_⟩
    obtain ⟨ν, hν, f, _, hf0, _, hfproj, _, hmemΩ, _⟩ := hgraph x hx
    have heq := sphereNormalVec_eq_of_dim_one hν hf0 hfproj hmemΩ
      ⟨h1.1, by linarith [h1.2]⟩ ⟨h2.1, by linarith [h2.2]⟩
    simp [heq]
  · obtain ⟨δ, C, hδ, hC, hlip⟩ :=
      exists_lipschitz_sphereNormalVec_Icc_of_uniformC1Graph (by omega : 2 ≤ n) hr hΩ
    exact ⟨δ, C, hδ, hC, fun x hx lam₁ h1 lam₂ h2 ↦
      hlip x hx lam₁ ⟨h1.1.le, h1.2⟩ lam₂ ⟨h2.1.le, h2.2⟩⟩

/-- Under `HasUniformC1GraphBoundary Ω r` (`r > 0`, `n ≥ 1`), the vector-valued spherical boundary
integral `lam ↦ sphereNormalVec Ω x lam` is uniformly Lipschitz on `[r / 2, r + δ / 2]` with a
constant independent of `x ∈ frontier Ω`. -/
theorem exists_lipschitz_sphereNormalVec_of_uniformC1Graph {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ x ∈ frontier Ω, ∀ lam₁ ∈ Set.Icc (r / 2) (r + δ / 2),
        ∀ lam₂ ∈ Set.Icc (r / 2) (r + δ / 2),
          ‖sphereNormalVec Ω x lam₂ - sphereNormalVec Ω x lam₁‖ ≤ C * |lam₂ - lam₁| := by
  obtain ⟨δ, C, hδ, hC, hlip⟩ :=
    exists_lipschitz_sphereNormalVec_Ioc_of_uniformC1Graph hn hr hΩ
  exact ⟨δ, C, hδ, hC, fun x hx lam₁ h1 lam₂ h2 ↦
    hlip x hx lam₁ ⟨lt_of_lt_of_le (half_pos hr) h1.1, h1.2⟩
      lam₂ ⟨lt_of_lt_of_le (half_pos hr) h2.1, h2.2⟩⟩

/-- For `n ≥ 2` and `HasUniformC1GraphBoundary Ω r` (`r > 0`), the scalar spherical boundary
integral `lam ↦ sphereNormalIntegral Ω x e lam` is uniformly Lipschitz on `[0, r + δ / 2]` with a
constant independent of `x ∈ frontier Ω` and `e` with `‖e‖ ≤ 1`. -/
theorem exists_lipschitz_sphereNormalIntegral_Icc_of_uniformC1Graph {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 < r) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ x ∈ frontier Ω, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ 1 →
        ∀ lam₁ ∈ Set.Icc (0 : ℝ) (r + δ / 2), ∀ lam₂ ∈ Set.Icc (0 : ℝ) (r + δ / 2),
          |sphereNormalIntegral Ω x e lam₂ - sphereNormalIntegral Ω x e lam₁| ≤
            C * |lam₂ - lam₁| := by
  have hmeas : MeasurableSet Ω := ((hasUniformC1GraphBoundary_def Ω r).mp hΩ).1.measurableSet
  obtain ⟨δ, C, hδ, hC, hlip⟩ :=
    exists_lipschitz_sphereNormalVec_Icc_of_uniformC1Graph hn hr hΩ
  exact ⟨δ, C, hδ, hC, fun x hx e he lam₁ h1 lam₂ h2 ↦
    (abs_sphereNormalIntegral_sub_le hmeas x e he lam₁ lam₂).trans (hlip x hx lam₁ h1 lam₂ h2)⟩

/-- Under `HasUniformC1GraphBoundary Ω r` (`r > 0`, `n ≥ 1`), the scalar spherical boundary
integral `lam ↦ sphereNormalIntegral Ω x e lam` is uniformly Lipschitz on `(0, r + δ / 2]` with a
constant independent of `x ∈ frontier Ω` and `e` with `‖e‖ ≤ 1`. -/
theorem exists_lipschitz_sphereNormalIntegral_Ioc_of_uniformC1Graph {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ x ∈ frontier Ω, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ 1 →
        ∀ lam₁ ∈ Set.Ioc (0 : ℝ) (r + δ / 2), ∀ lam₂ ∈ Set.Ioc (0 : ℝ) (r + δ / 2),
          |sphereNormalIntegral Ω x e lam₂ - sphereNormalIntegral Ω x e lam₁| ≤
            C * |lam₂ - lam₁| := by
  have hmeas : MeasurableSet Ω := ((hasUniformC1GraphBoundary_def Ω r).mp hΩ).1.measurableSet
  obtain ⟨δ, C, hδ, hC, hlip⟩ :=
    exists_lipschitz_sphereNormalVec_Ioc_of_uniformC1Graph hn hr hΩ
  exact ⟨δ, C, hδ, hC, fun x hx e he lam₁ h1 lam₂ h2 ↦
    (abs_sphereNormalIntegral_sub_le hmeas x e he lam₁ lam₂).trans (hlip x hx lam₁ h1 lam₂ h2)⟩

/-- Under `HasUniformC1GraphBoundary Ω r` (`r > 0`, `n ≥ 1`), the scalar spherical boundary
integral `lam ↦ sphereNormalIntegral Ω x e lam` is uniformly Lipschitz on `[r / 2, r + δ / 2]` with
a constant independent of `x ∈ frontier Ω` and `e` with `‖e‖ ≤ 1`. -/
theorem exists_lipschitz_sphereNormalIntegral_of_uniformC1Graph {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ x ∈ frontier Ω, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ 1 →
        ∀ lam₁ ∈ Set.Icc (r / 2) (r + δ / 2), ∀ lam₂ ∈ Set.Icc (r / 2) (r + δ / 2),
          |sphereNormalIntegral Ω x e lam₂ - sphereNormalIntegral Ω x e lam₁| ≤
            C * |lam₂ - lam₁| := by
  obtain ⟨δ, C, hδ, hC, hlip⟩ :=
    exists_lipschitz_sphereNormalIntegral_Ioc_of_uniformC1Graph hn hr hΩ
  exact ⟨δ, C, hδ, hC, fun x hx e he lam₁ h1 lam₂ h2 ↦
    hlip x hx e he lam₁ ⟨lt_of_lt_of_le (half_pos hr) h1.1, h1.2⟩
      lam₂ ⟨lt_of_lt_of_le (half_pos hr) h2.1, h2.2⟩⟩

end SphereLipschitz

end Papers.arxiv_2212_01530
