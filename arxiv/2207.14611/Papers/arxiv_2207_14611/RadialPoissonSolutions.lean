module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, R. Gallego
   Torrome, S. Gavasso, J. M. Isidro, "On the cosmological constant as a quantum operator",
   arXiv:2207.14611 (v1), https://arxiv.org/abs/2207.14611v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2207_14611.Defs
public import Papers.arxiv_2207_14611.FLRWSpacetime

import PaperLib.Geometry.Euclidean.CircleProjection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2207_14611.FlatAsymptotics
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Radial Poisson Solutions Across Flat, Spherical, and Hyperbolic FLRW Spaces

This module formalizes Sections 3.1--3.3, Section 4, and the spectral eigenvalue remark in the
Abstract of *On the cosmological constant as a quantum operator* (`arXiv:2207.14611v1`) under
standard Lean axioms: radial Laplacians, ODE/PDE/shell Laplace--Beltrami verification, complete
$C^2$ radial classifications, zero-$\Lambda$ harmonicity and logarithmic-correction
characterizations, the $R_0 \to \infty$ unification theorem, $L^2$ spectral non-eigenvalues, and
concrete parameter witnesses.

## Main declarations

* Flat (Sec. 3.1): `laplacian_radial_vec3_of_ne_zero`, `flatPotential_solves_ode`,
  `flatPotential_solves_poisson_vec3`, `flatPotential_solves_laplaceBeltrami_flatShell`,
  `flat_poisson_radial_classification`.
* Spherical (Sec. 3.2): `sphericalPotential_solves_ode`,
  `sphericalPotential_solves_laplaceBeltrami_shell`, `spherical_poisson_radial_classification`.
* Hyperbolic (Sec. 3.3): `hyperbolicPotential_solves_ode`,
  `hyperbolicPotential_solves_laplaceBeltrami_shell`, `hyperbolic_poisson_radial_classification`.
* Synthesis & Spectral (Sec. 4, Abstract L26): `flatPotential_harmonic_of_zero_cosmo`,
  `sphericalPotential_harmonic_of_zero_cosmo`, `hyperbolicPotential_harmonic_of_zero_cosmo`,
  `flatPotential_logCorrection_eq_zero_iff`, `sphericalPotential_logCorrection_eq_zero_iff`,
  `hyperbolicPotential_logCorrection_eq_zero_iff`, `flrw_radial_poisson_unification`,
  `flatLambda_attain_pos`, `flatLambda_mul_eq_smul_ae_forces_zero`,
  `nonvacuity_flatPotential_witness`, `nonvacuity_flrw_curved_witnesses`.

## Source correspondence

* `main.tex` (L26, L89--191): Abstract (`flatLambda_attain_pos`,
  `flatLambda_mul_eq_smul_ae_forces_zero`), Sec. 3.1,
  Sec. 3.2, Sec. 3.3, and Sec. 4 (`flrw_radial_poisson_unification` and witnesses).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_14611

open IncompressibleNavierStokes Filter MeasureTheory Metric Set Topology
open TauCeti (WithMetric)
open scoped ContDiff Gradient Laplacian Manifold RealInnerProductSpace

/-! ### Local Smooth Extension and Calculus Helpers -/

section LocalHelpers

private lemma finrank_vec3_eq_three : Module.finrank ℝ Vec3 = 3 :=
  finrank_euclideanSpace_fin

private lemma differentiableAt_deriv_of_contDiffAt {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) : DifferentiableAt ℝ (deriv u) t := by
  have hf : DifferentiableAt ℝ (fderiv ℝ u) t :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have happ : deriv u = fun s ↦ (fderiv ℝ u s) (1 : ℝ) := by
    ext s
    exact (fderiv_apply_one_eq_deriv (f := u) (x := s)).symm
  rw [happ]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt).comp t hf

private lemma exists_contDiff_two_eventuallyEq_Icc {a b a' b' : ℝ}
    (ha' : a' < a) (hb' : b < b') {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc a' b')) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn g f (Icc a b) ∧
      ∀ t ∈ Set.Icc a b, deriv g t = deriv f t ∧ deriv (deriv g) t = deriv (deriv f) t := by
  obtain ⟨g, hg_inf, hgeq⟩ := TauCeti.exists_smooth_extension_Icc f hf
  have hIoo : ∀ s ∈ Ioo a' b', g =ᶠ[𝓝 s] f := fun s hs ↦ by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact hgeq ⟨hy.1.le, hy.2.le⟩
  refine ⟨g, hg_inf.of_le (by simp), fun t ht ↦ hgeq ⟨ha'.le.trans ht.1, ht.2.trans hb'.le⟩,
    fun t ht ↦ ?_⟩
  have hderiv : deriv g =ᶠ[𝓝 t] deriv f := by
    filter_upwards [Ioo_mem_nhds (ha'.trans_le ht.1) (ht.2.trans_lt hb')] with s hs
    exact (hIoo s hs).deriv_eq
  exact ⟨(hIoo t ⟨ha'.trans_le ht.1, ht.2.trans_lt hb'⟩).deriv_eq, hderiv.deriv_eq⟩

private lemma exists_vec3_of_norm_eq {r : ℝ} (hr : 0 < r) : ∃ x : Vec3, x ≠ 0 ∧ ‖x‖ = r := by
  let e₀ : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm : ‖r • e₀‖ = r := by rw [norm_smul, he₀, Real.norm_of_nonneg hr.le, mul_one]
  exact ⟨r • e₀, fun h0 ↦ hr.ne' (by rw [← hnorm, h0, norm_zero]), hnorm⟩

private lemma cot_pi_div_four_eq_one : Real.cot (Real.pi / 4) = 1 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self (by positivity)]

end LocalHelpers

/-! ### 1. Flat Space Poisson Equation and Radial Classification (Sec. 3.1) -/

section FlatRadialPoisson

/-- For a radial function `y ↦ u ‖y‖` on `Vec3` with `u` `C²` at `‖x‖` and `x ≠ 0`, both
Mathlib's Euclidean Laplacian and `TauCeti.Manifold.laplaceBeltrami` evaluate to
`u''(‖x‖) + 2 u'(‖x‖) / ‖x‖`. -/
theorem laplacian_radial_vec3_of_ne_zero {u : ℝ → ℝ} {x : Vec3}
    (hu : ContDiffAt ℝ 2 u ‖x‖) (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ u ‖y‖) x = deriv (deriv u) ‖x‖ + 2 * deriv u ‖x‖ / ‖x‖ ∧
      TauCeti.Manifold.laplaceBeltrami (modelWithCornersSelf ℝ Vec3)
        (fun y : Vec3 ↦ u ‖y‖) x = Δ (fun y : Vec3 ↦ u ‖y‖) x := by
  have hrad : ContDiffAt ℝ 2 (fun y : Vec3 ↦ u ‖y‖) x := hu.comp x (contDiffAt_norm ℝ hx)
  have hgrad : DifferentiableAt ℝ (∇ (fun y : Vec3 ↦ u ‖y‖)) x :=
    (hrad.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hΔ := hu.laplacian_comp_norm hx
  rw [finrank_vec3_eq_three] at hΔ
  norm_num at hΔ
  exact ⟨hΔ, TauCeti.Manifold.laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient hgrad⟩

/-- For `r₁ > 0` and `r > 0`, `flatPotential C₀ r₁ r₂` is `C^∞`-smooth at `r`. -/
theorem contDiffAt_flatPotential (C₀ r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr : 0 < r) {n : ℕ∞ω} :
    ContDiffAt ℝ n (flatPotential C₀ r₁ r₂) r := by
  rw [funext (flatPotential_def C₀ r₁ r₂)]
  exact (contDiffAt_const.mul ((Real.contDiffAt_log.mpr (div_pos hr hr₁).ne').comp r
    (contDiffAt_id.div_const r₁))).add (contDiffAt_const.div contDiffAt_id hr.ne')

/-- First derivative of the flat radial potential:
`d/dr (C₀ ln(r / r₁) + r₂ / r) = C₀ / r - r₂ / r²` for `r₁ > 0, r > 0`. -/
theorem hasDerivAt_flatPotential (C₀ r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr : 0 < r) :
    HasDerivAt (flatPotential C₀ r₁ r₂) (C₀ / r - r₂ / r ^ 2) r := by
  rw [funext (flatPotential_def C₀ r₁ r₂)]
  have hlog : HasDerivAt (fun s ↦ Real.log (s / r₁)) (1 / r) r := by
    convert ((hasDerivAt_id' r).div_const r₁).log (div_pos hr hr₁).ne' using 1
    field_simp [hr.ne', hr₁.ne']
  have hinv : HasDerivAt (fun s ↦ r₂ / s) (-r₂ / r ^ 2) r := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id' r).inv hr.ne').const_mul r₂
  convert (hlog.const_mul C₀).add hinv using 1
  ring

/-- Flux derivative of the flat radial potential: `(r² U₀'(r))' = C₀` for `r₁ > 0, r > 0`. -/
theorem hasDerivAt_flatFlux (C₀ r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr : 0 < r) :
    HasDerivAt (fun t ↦ t ^ 2 * deriv (flatPotential C₀ r₁ r₂) t) C₀ r := by
  have hev : (fun t ↦ t ^ 2 * deriv (flatPotential C₀ r₁ r₂) t) =ᶠ[𝓝 r]
      fun t ↦ C₀ * t - r₂ := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [(hasDerivAt_flatPotential C₀ r₁ r₂ t hr₁ ht).deriv]
    field_simp [ht.ne']
  exact (by simpa using ((hasDerivAt_id' r).const_mul C₀).sub_const r₂ :
    HasDerivAt (fun t : ℝ ↦ C₀ * t - r₂) C₀ r).congr_of_eventuallyEq hev

/-- Second derivative of `flatPotential` for `r₁ > 0, r > 0`. -/
theorem deriv_deriv_flatPotential (C₀ r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr : 0 < r) :
    deriv (deriv (flatPotential C₀ r₁ r₂)) r = -C₀ / r ^ 2 + 2 * r₂ / r ^ 3 := by
  have hev : deriv (flatPotential C₀ r₁ r₂) =ᶠ[𝓝 r] fun t ↦ C₀ / t - r₂ / t ^ 2 := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (hasDerivAt_flatPotential C₀ r₁ r₂ t hr₁ ht).deriv
  have hd1 : HasDerivAt (fun t : ℝ ↦ C₀ / t) (-C₀ / r ^ 2) r := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id' r).inv hr.ne').const_mul C₀
  have hd2 : HasDerivAt (fun t : ℝ ↦ r₂ / t ^ 2) (-2 * r₂ / r ^ 3) r := by
    convert ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul r₂ using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp [hr.ne']; ring
  have hd := (hd1.sub hd2).congr_of_eventuallyEq hev
  rw [hd.deriv]
  ring

/-- `flatPotential` satisfies the flat radial Poisson ODE `U₀''(r) + (2 / r) U₀'(r) = C₀ / r²`
for all `r₁ > 0, r > 0`. -/
theorem flatPotential_solves_ode (C₀ r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr : 0 < r) :
    deriv (deriv (flatPotential C₀ r₁ r₂)) r + (2 / r) * deriv (flatPotential C₀ r₁ r₂) r =
      flatLambda C₀ r := by
  rw [deriv_deriv_flatPotential C₀ r₁ r₂ r hr₁ hr,
    (hasDerivAt_flatPotential C₀ r₁ r₂ r hr₁ hr).deriv, flatLambda_apply]
  field_simp [hr.ne']
  ring

/-- `flatPotential C₀ r₁ r₂ ‖x‖` solves the flat 3D Poisson equation `Δ U = Λ₀` on
`ℝ³ \ {0}` (`main.tex`, Eqs. (9)--(10)). -/
theorem flatPotential_solves_poisson_vec3 (C₀ r₁ r₂ : ℝ) (hr₁ : 0 < r₁) :
    IsPoissonEquationOn {x : Vec3 | x ≠ 0}
      (fun x ↦ flatPotential C₀ r₁ r₂ ‖x‖) (fun x ↦ flatLambda C₀ ‖x‖) := by
  rw [isPoissonEquationOn_iff]
  intro x hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ContDiffAt ℝ 2 (flatPotential C₀ r₁ r₂) ‖x‖ :=
    contDiffAt_flatPotential C₀ r₁ r₂ ‖x‖ hr₁ hnorm
  refine ⟨hu.comp x (contDiffAt_norm ℝ hx), ?_⟩
  rw [(laplacian_radial_vec3_of_ne_zero hu hx).1, ← div_mul_eq_mul_div]
  exact flatPotential_solves_ode C₀ r₁ r₂ ‖x‖ hr₁ hnorm

/-- `flatPotential` solves the Laplace--Beltrami Poisson equation on the warped flat FLRW spatial
shell `WithMetric (flatShellMetric a b ha)` (`0 < a < b`). -/
theorem flatPotential_solves_laplaceBeltrami_flatShell (C₀ r₁ r₂ : ℝ) (hr₁ : 0 < r₁)
    (a b : ℝ) [hab : Fact (a < b)] (ha : 0 < a) (p : WithMetric (flatShellMetric a b ha)) :
    TauCeti.Manifold.laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
        (fun q : WithMetric (flatShellMetric a b ha) ↦
          flatPotential C₀ r₁ r₂ (TauCeti.Manifold.flatIccCoord a b q.ofWithMetric.1)) p =
      flatLambda C₀ (TauCeti.Manifold.flatIccCoord a b p.ofWithMetric.1) := by
  have hf : ContDiffOn ℝ ∞ (flatPotential C₀ r₁ r₂) (Icc (a / 2) (b + 1)) := fun t ht ↦
    (contDiffAt_flatPotential C₀ r₁ r₂ t hr₁
      (lt_of_lt_of_le (half_pos ha) ht.1)).contDiffWithinAt
  obtain ⟨g, hg2, hgeq, hgderiv⟩ :=
    exists_contDiff_two_eventuallyEq_Icc (half_lt_self ha) (lt_add_one b) hf
  have hfun : (fun q : WithMetric (flatShellMetric a b ha) ↦
      flatPotential C₀ r₁ r₂ (TauCeti.Manifold.flatIccCoord a b q.ofWithMetric.1)) =
      fun q : WithMetric (flatShellMetric a b ha) ↦
        g (TauCeti.Manifold.flatIccCoord a b q.ofWithMetric.1) := by
    ext q; rw [TauCeti.Manifold.flatIccCoord_def]
    exact (hgeq q.ofWithMetric.1.ofWithMetric.property).symm
  rw [hfun, laplaceBeltrami_radial_flatShell a b ha hg2 p]
  have hp_mem : TauCeti.Manifold.flatIccCoord a b p.ofWithMetric.1 ∈ Icc a b := by
    rw [TauCeti.Manifold.flatIccCoord_def]; exact p.ofWithMetric.1.ofWithMetric.property
  rw [(hgderiv _ hp_mem).1, (hgderiv _ hp_mem).2]
  exact flatPotential_solves_ode C₀ r₁ r₂ _ hr₁ (lt_of_lt_of_le ha hp_mem.1)

/-- Complete $C^2$ radial classification for the flat Poisson equation
`Δ (u ∘ ‖·‖) = C₀ / ‖·‖²` on `ℝ³ \ {0}`: every solution on `(0, ∞)` has the unique form
`u(r) = C₀ ln r + r₂ / r + c`, and for `C₀ ≠ 0` equals `flatPotential C₀ (exp (-c / C₀)) r₂ r`.
-/
theorem flat_poisson_radial_classification (C₀ : ℝ) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioi 0))
    (hpois : ∀ x : Vec3, x ≠ 0 → Δ (fun y : Vec3 ↦ u ‖y‖) x = flatLambda C₀ ‖x‖) :
    ∃! p : ℝ × ℝ,
      (∀ r ∈ Ioi 0, u r = C₀ * Real.log r + p.1 / r + p.2) ∧
      (C₀ ≠ 0 → 0 < Real.exp (-p.2 / C₀) ∧
        ∀ r ∈ Ioi 0, u r = flatPotential C₀ (Real.exp (-p.2 / C₀)) p.1 r) := by
  have hode : ∀ r ∈ Ioi 0, deriv (deriv u) r + 2 * deriv u r / r = C₀ / r ^ 2 := fun r hr ↦ by
    obtain ⟨x, hx0, hxn⟩ := exists_vec3_of_norm_eq hr
    have hu_at : ContDiffAt ℝ 2 u ‖x‖ := hu.contDiffAt (Ioi_mem_nhds (hxn ▸ hr))
    have hΔ := (laplacian_radial_vec3_of_ne_zero hu_at hx0).1
    rw [hpois x hx0, flatLambda_apply, hxn] at hΔ; exact hΔ.symm
  let F : ℝ → ℝ := fun r ↦ r ^ 2 * deriv u r - C₀ * r
  have hF_diff : DifferentiableOn ℝ F (Ioi 0) := fun r hr ↦
    (((differentiableAt_id.pow 2).mul (differentiableAt_deriv_of_contDiffAt
      (hu.contDiffAt (Ioi_mem_nhds hr)))).sub
      (differentiableAt_id.const_mul C₀)).differentiableWithinAt
  have hF_deriv : (Ioi (0 : ℝ)).EqOn (deriv F) 0 := by
    intro r hr
    have hdu := differentiableAt_deriv_of_contDiffAt (hu.contDiffAt (Ioi_mem_nhds hr))
    have hd : HasDerivAt F (2 * r * deriv u r + r ^ 2 * deriv (deriv u) r - C₀) r := by
      convert ((hasDerivAt_pow 2 r).fun_mul hdu.hasDerivAt).fun_sub
        ((hasDerivAt_id' r).const_mul C₀) using 1; ring
    rw [Pi.zero_apply, hd.deriv]
    have h_eq := hode r hr
    calc 2 * r * deriv u r + r ^ 2 * deriv (deriv u) r - C₀
        = r ^ 2 * (deriv (deriv u) r + 2 * deriv u r / r - C₀ / r ^ 2) := by
          field_simp [hr.ne']; ring
      _ = 0 := by rw [h_eq, sub_self, mul_zero]
  obtain ⟨A, hFA⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hF_diff hF_deriv
  let r₂ : ℝ := -A
  let G : ℝ → ℝ := fun r ↦ u r - (C₀ * Real.log r + r₂ / r)
  have hG_diff : DifferentiableOn ℝ G (Ioi 0) := fun r hr ↦
    (((hu.contDiffAt (Ioi_mem_nhds hr)).differentiableAt two_ne_zero).sub
      (((Real.hasDerivAt_log hr.ne').const_mul C₀).differentiableAt.add
        ((differentiableAt_const r₂).div differentiableAt_id hr.ne'))).differentiableWithinAt
  have hG_deriv : (Ioi (0 : ℝ)).EqOn (deriv G) 0 := by
    intro r hr
    have hu_d := ((hu.contDiffAt (Ioi_mem_nhds hr)).differentiableAt two_ne_zero).hasDerivAt
    have hlog_d : HasDerivAt (fun t : ℝ ↦ C₀ * Real.log t) (C₀ / r) r := by
      convert (Real.hasDerivAt_log hr.ne').const_mul C₀ using 1
      ring
    have hinv_d : HasDerivAt (fun t : ℝ ↦ r₂ / t) (-r₂ / r ^ 2) r := by
      simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id' r).inv hr.ne').const_mul r₂
    rw [Pi.zero_apply, (hu_d.fun_sub (hlog_d.fun_add hinv_d)).deriv]
    have hFr : r ^ 2 * deriv u r - C₀ * r = -r₂ := by simpa [F, r₂] using hFA r hr
    have hdu : deriv u r = C₀ / r - r₂ / r ^ 2 := by field_simp [hr.ne']; linarith
    rw [hdu]; ring
  obtain ⟨c, hGc⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hG_diff hG_deriv
  have hrep : ∀ r ∈ Ioi 0, u r = C₀ * Real.log r + r₂ / r + c := fun r hr ↦ by
    have := hGc r hr; dsimp [G] at this; linarith
  have hpot : C₀ ≠ 0 → ∀ r ∈ Ioi 0, u r = flatPotential C₀ (Real.exp (-c / C₀)) r₂ r := by
    intro hC₀ r hr
    rw [hrep r hr, flatPotential_apply, Real.log_div hr.ne' (Real.exp_ne_zero _), Real.log_exp]
    field_simp [hC₀]; ring
  refine ⟨⟨r₂, c⟩, ⟨hrep, fun hC₀ ↦ ⟨Real.exp_pos _, hpot hC₀⟩⟩, ?_⟩
  rintro ⟨r₂', c'⟩ ⟨hrep', _⟩
  have h1 := (hrep 1 one_pos).symm.trans (hrep' 1 one_pos)
  have h2 := (hrep 2 two_pos).symm.trans (hrep' 2 two_pos)
  exact Prod.ext (by linarith) (by linarith)

end FlatRadialPoisson

/-! ### 2. Spherical Space Poisson Equation and Radial Classification (Sec. 3.2) -/

section SphericalRadialPoisson

/-- For `χ ∈ (0, π)`, `sphericalPotential C_plus χ₁ χ₂` is `C^∞`-smooth at `χ`. -/
theorem contDiffAt_sphericalPotential (C_plus χ₁ χ₂ χ : ℝ) (hχ : χ ∈ Ioo 0 Real.pi)
    {n : ℕ∞ω} : ContDiffAt ℝ n (sphericalPotential C_plus χ₁ χ₂) χ := by
  have hfun : sphericalPotential C_plus χ₁ χ₂ =
      fun t ↦ C_plus * (Real.log (Real.sin t) - t * (Real.cos t / Real.sin t)) +
        χ₁ * (Real.cos t / Real.sin t) + χ₂ := by
    ext t; rw [sphericalPotential_apply, Real.cot_eq_cos_div_sin]
  rw [hfun]
  have hsin_ne : Real.sin χ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
  have hlog : ContDiffAt ℝ n (fun t ↦ Real.log (Real.sin t)) χ :=
    (Real.contDiffAt_log.mpr hsin_ne).comp χ Real.contDiff_sin.contDiffAt
  have hcot : ContDiffAt ℝ n (fun t ↦ Real.cos t / Real.sin t) χ :=
    Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt hsin_ne
  exact ((contDiffAt_const.mul (hlog.sub (contDiffAt_id.mul hcot))).add
    (contDiffAt_const.mul hcot)).add contDiffAt_const

/-- First derivative of the spherical radial potential:
`d/dχ U_+(χ) = (C_+ χ - χ₁) / sin² χ` on `(0, π)`. -/
theorem hasDerivAt_sphericalPotential (C_plus χ₁ χ₂ χ : ℝ) (hχ : χ ∈ Ioo 0 Real.pi) :
    HasDerivAt (sphericalPotential C_plus χ₁ χ₂)
      ((C_plus * χ - χ₁) / Real.sin χ ^ 2) χ := by
  have hsin_ne : Real.sin χ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
  rw [funext (sphericalPotential_def C_plus χ₁ χ₂)]
  have hlog : HasDerivAt (fun t ↦ Real.log (Real.sin t)) (Real.cot χ) χ := by
    convert (Real.hasDerivAt_sin χ).log hsin_ne using 1; rw [Real.cot_eq_cos_div_sin]
  have hcot : HasDerivAt Real.cot (-(1 / Real.sin χ ^ 2)) χ := Real.hasDerivAt_cot hsin_ne
  have htcot : HasDerivAt (fun t ↦ t * Real.cot t)
      (1 * Real.cot χ + χ * -(1 / Real.sin χ ^ 2)) χ :=
    (hasDerivAt_id' χ).mul hcot
  convert ((hlog.sub htcot).const_mul C_plus).add (hcot.const_mul χ₁) |>.add_const χ₂ using 1
  ring

/-- Flux derivative of `sphericalPotential`: `(sin² χ * U_+'(χ))' = C_+` on `(0, π)`. -/
theorem hasDerivAt_sphericalFlux (C_plus χ₁ χ₂ χ : ℝ) (hχ : χ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun t ↦ Real.sin t ^ 2 * deriv (sphericalPotential C_plus χ₁ χ₂) t)
      C_plus χ := by
  have hev : (fun t ↦ Real.sin t ^ 2 * deriv (sphericalPotential C_plus χ₁ χ₂) t) =ᶠ[𝓝 χ]
      fun t ↦ C_plus * t - χ₁ := by
    filter_upwards [Ioo_mem_nhds hχ.1 hχ.2] with t ht
    rw [(hasDerivAt_sphericalPotential C_plus χ₁ χ₂ t ht).deriv]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']
  exact (by simpa using ((hasDerivAt_id' χ).const_mul C_plus).sub_const χ₁ :
    HasDerivAt (fun t : ℝ ↦ C_plus * t - χ₁) C_plus χ).congr_of_eventuallyEq hev

private lemma spherical_ode_iff_flux_deriv {u : ℝ → ℝ} {C_plus R₀ χ : ℝ}
    (hR₀ : R₀ ≠ 0) (hχ : χ ∈ Ioo 0 Real.pi) (hu : ContDiffAt ℝ 2 u χ) :
    (R₀ ^ 2)⁻¹ * (deriv (deriv u) χ + 2 * Real.cot χ * deriv u χ) =
        sphericalLambda C_plus R₀ χ ↔
      deriv (fun t ↦ Real.sin t ^ 2 * deriv u t) χ = C_plus := by
  have hsin_ne : Real.sin χ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
  have hflux : HasDerivAt (fun t ↦ Real.sin t ^ 2 * deriv u t)
      (2 * Real.sin χ ^ (2 - 1) * Real.cos χ * deriv u χ +
        Real.sin χ ^ 2 * deriv (deriv u) χ) χ :=
    ((Real.hasDerivAt_sin χ).fun_pow 2).fun_mul
      (differentiableAt_deriv_of_contDiffAt hu).hasDerivAt
  rw [hflux.deriv, sphericalLambda_apply, Real.cot_eq_cos_div_sin]
  have hmul : 2 * Real.sin χ ^ (2 - 1) * Real.cos χ * deriv u χ +
      Real.sin χ ^ 2 * deriv (deriv u) χ = (R₀ ^ 2 * Real.sin χ ^ 2) *
      ((R₀ ^ 2)⁻¹ * (deriv (deriv u) χ + 2 * (Real.cos χ / Real.sin χ) * deriv u χ)) := by
    field_simp [hR₀, hsin_ne]; ring
  rw [hmul, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hR₀) (pow_ne_zero 2 hsin_ne)), mul_comm]

/-- `sphericalPotential` solves the spherical radial Poisson ODE on `(0, π)` for `R₀ > 0`
(`main.tex`, Eqs. (13)--(14)). -/
theorem sphericalPotential_solves_ode (C_plus χ₁ χ₂ R₀ χ : ℝ)
    (hR₀ : 0 < R₀) (hχ : χ ∈ Ioo 0 Real.pi) :
    (R₀ ^ 2)⁻¹ * (deriv (deriv (sphericalPotential C_plus χ₁ χ₂)) χ +
        2 * Real.cot χ * deriv (sphericalPotential C_plus χ₁ χ₂) χ) =
      sphericalLambda C_plus R₀ χ :=
  (spherical_ode_iff_flux_deriv hR₀.ne' hχ
    (contDiffAt_sphericalPotential C_plus χ₁ χ₂ χ hχ)).mpr
    (hasDerivAt_sphericalFlux C_plus χ₁ χ₂ χ hχ).deriv

/-- `sphericalPotential` solves the Laplace--Beltrami Poisson equation on the warped spherical
FLRW spatial shell `WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb)`. -/
theorem sphericalPotential_solves_laplaceBeltrami_shell (C_plus χ₁ χ₂ R₀ : ℝ)
    (hR₀ : 0 < R₀) (a b : ℝ) (ha : 0 < a) (hb : b < Real.pi)
    [hab : Fact (R₀ * a < R₀ * b)]
    (p : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb)) :
    TauCeti.Manifold.laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
        (fun q : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb) ↦
          sphericalPotential C_plus χ₁ χ₂
            (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
      sphericalLambda C_plus R₀
        (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) := by
  have hf : ContDiffOn ℝ ∞ (sphericalPotential C_plus χ₁ χ₂)
      (Icc (a / 2) ((b + Real.pi) / 2)) := fun t ht ↦
    (contDiffAt_sphericalPotential C_plus χ₁ χ₂ t
      ⟨lt_of_lt_of_le (half_pos ha) ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩).contDiffWithinAt
  obtain ⟨g, hg2, hgeq, hgderiv⟩ :=
    exists_contDiff_two_eventuallyEq_Icc (half_lt_self ha)
      (by linarith : b < (b + Real.pi) / 2) hf
  have coord_mem : ∀ q : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb),
      TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀ ∈ Icc a b :=
    fun q ↦ by
      rw [TauCeti.Manifold.flatIccCoord_def]
      have hq := q.ofWithMetric.1.ofWithMetric.property
      exact ⟨(le_div_iff₀ hR₀).mpr (by linarith [hq.1]),
        (div_le_iff₀ hR₀).mpr (by linarith [hq.2])⟩
  have hfun : (fun q : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb) ↦
      sphericalPotential C_plus χ₁ χ₂
        (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) =
      fun q : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb) ↦
        g (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀) := by
    ext q; exact (hgeq (coord_mem q)).symm
  rw [hfun, laplaceBeltrami_radial_sphericalShell R₀ hR₀ a b ha hb hg2 p]
  have hp_mem := coord_mem p
  rw [(hgderiv _ hp_mem).1, (hgderiv _ hp_mem).2]
  exact sphericalPotential_solves_ode C_plus χ₁ χ₂ R₀ _ hR₀
    ⟨lt_of_lt_of_le ha hp_mem.1, lt_of_le_of_lt hp_mem.2 hb⟩

/-- Complete $C^2$ radial classification for the spherical Poisson equation on `(0, π)`:
every solution equals `sphericalPotential C_plus χ₁ χ₂` on `(0, π)` for unique `(χ₁, χ₂)`. -/
theorem spherical_poisson_radial_classification (C_plus R₀ : ℝ) (hR₀ : 0 < R₀)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ioo 0 Real.pi))
    (hode : ∀ χ ∈ Ioo 0 Real.pi,
      (R₀ ^ 2)⁻¹ * (deriv (deriv u) χ + 2 * Real.cot χ * deriv u χ) =
        sphericalLambda C_plus R₀ χ) :
    ∃! p : ℝ × ℝ, ∀ χ ∈ Ioo 0 Real.pi, u χ = sphericalPotential C_plus p.1 p.2 χ := by
  let F : ℝ → ℝ := fun χ ↦ Real.sin χ ^ 2 * deriv u χ - C_plus * χ
  have hF_diff : DifferentiableOn ℝ F (Ioo 0 Real.pi) := fun χ hχ ↦
    (((Real.differentiableAt_sin.pow 2).mul (differentiableAt_deriv_of_contDiffAt
      (hu.contDiffAt (Ioo_mem_nhds hχ.1 hχ.2)))).sub
      (differentiableAt_id.const_mul C_plus)).differentiableWithinAt
  have hF_deriv : (Ioo 0 Real.pi).EqOn (deriv F) 0 := by
    intro χ hχ
    have hu_at := hu.contDiffAt (Ioo_mem_nhds hχ.1 hχ.2)
    have hflux_diff : DifferentiableAt ℝ (fun t ↦ Real.sin t ^ 2 * deriv u t) χ :=
      (Real.differentiableAt_sin.pow 2).mul (differentiableAt_deriv_of_contDiffAt hu_at)
    have hd : HasDerivAt F (deriv (fun t ↦ Real.sin t ^ 2 * deriv u t) χ - C_plus) χ := by
      convert hflux_diff.hasDerivAt.fun_sub ((hasDerivAt_id' χ).const_mul C_plus) using 1; ring
    rw [Pi.zero_apply, hd.deriv, (spherical_ode_iff_flux_deriv hR₀.ne' hχ hu_at).mp (hode χ hχ),
      sub_self]
  obtain ⟨A, hFA⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hF_diff hF_deriv
  let χ₁ : ℝ := -A
  let G : ℝ → ℝ := fun χ ↦ u χ - sphericalPotential C_plus χ₁ 0 χ
  have hG_diff : DifferentiableOn ℝ G (Ioo 0 Real.pi) := fun χ hχ ↦
    (((hu.contDiffAt (Ioo_mem_nhds hχ.1 hχ.2)).differentiableAt two_ne_zero).sub
      (hasDerivAt_sphericalPotential C_plus χ₁ 0 χ hχ).differentiableAt).differentiableWithinAt
  have hG_deriv : (Ioo 0 Real.pi).EqOn (deriv G) 0 := by
    intro χ hχ
    have hu_d :=
      ((hu.contDiffAt (Ioo_mem_nhds hχ.1 hχ.2)).differentiableAt two_ne_zero).hasDerivAt
    rw [Pi.zero_apply, (hu_d.fun_sub (hasDerivAt_sphericalPotential C_plus χ₁ 0 χ hχ)).deriv]
    have hsin_ne : Real.sin χ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
    have hFχ : Real.sin χ ^ 2 * deriv u χ - C_plus * χ = -χ₁ := by simpa [F, χ₁] using hFA χ hχ
    have hdu : deriv u χ = (C_plus * χ - χ₁) / Real.sin χ ^ 2 := by
      field_simp [hsin_ne]; linarith
    rw [hdu, sub_self]
  obtain ⟨χ₂, hGc⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hG_diff hG_deriv
  have hrep : ∀ χ ∈ Ioo 0 Real.pi, u χ = sphericalPotential C_plus χ₁ χ₂ χ := fun χ hχ ↦ by
    have := hGc χ hχ; dsimp [G] at this; rw [sphericalPotential_apply] at this ⊢; linarith
  refine ⟨⟨χ₁, χ₂⟩, hrep, ?_⟩
  rintro ⟨χ₁', χ₂'⟩ hrep'
  have hpi2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, half_lt_self Real.pi_pos⟩
  have hpi4 : Real.pi / 4 ∈ Ioo 0 Real.pi :=
    ⟨by positivity, div_lt_self Real.pi_pos (by norm_num)⟩
  have hcot2 : Real.cot (Real.pi / 2) = 0 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  have h_eq2 := (hrep _ hpi2).symm.trans (hrep' _ hpi2)
  have h_eq4 := (hrep _ hpi4).symm.trans (hrep' _ hpi4)
  rw [sphericalPotential_apply, sphericalPotential_apply, hcot2] at h_eq2
  rw [sphericalPotential_apply, sphericalPotential_apply, cot_pi_div_four_eq_one] at h_eq4
  exact Prod.ext (by linarith) (by linarith)

end SphericalRadialPoisson

/-! ### 3. Hyperbolic Space Poisson Equation and Radial Classification (Sec. 3.3) -/

section HyperbolicRadialPoisson

/-- For `χ > 0`, `hyperbolicPotential C_minus χ₁ χ₂` is `C^∞`-smooth at `χ`. -/
theorem contDiffAt_hyperbolicPotential (C_minus χ₁ χ₂ χ : ℝ) (hχ : 0 < χ) {n : ℕ∞ω} :
    ContDiffAt ℝ n (hyperbolicPotential C_minus χ₁ χ₂) χ := by
  have hfun : hyperbolicPotential C_minus χ₁ χ₂ =
      fun t ↦ C_minus * (Real.log (Real.sinh t) - t * (Real.cosh t / Real.sinh t)) +
        χ₁ * (Real.cosh t / Real.sinh t) + χ₂ := by
    ext t; rw [hyperbolicPotential_apply, Real.coth_def]
  rw [hfun]
  have hsh_ne : Real.sinh χ ≠ 0 := (Real.sinh_pos_iff.mpr hχ).ne'
  have hlog : ContDiffAt ℝ n (fun t ↦ Real.log (Real.sinh t)) χ :=
    (Real.contDiffAt_log.mpr hsh_ne).comp χ Real.contDiff_sinh.contDiffAt
  have hcoth : ContDiffAt ℝ n (fun t ↦ Real.cosh t / Real.sinh t) χ :=
    Real.contDiff_cosh.contDiffAt.div Real.contDiff_sinh.contDiffAt hsh_ne
  exact ((contDiffAt_const.mul (hlog.sub (contDiffAt_id.mul hcoth))).add
    (contDiffAt_const.mul hcoth)).add contDiffAt_const

/-- First derivative of the hyperbolic radial potential:
`d/dχ U_-(χ) = (C_- χ - χ₁) / sinh² χ` for `χ > 0`. -/
theorem hasDerivAt_hyperbolicPotential (C_minus χ₁ χ₂ χ : ℝ) (hχ : 0 < χ) :
    HasDerivAt (hyperbolicPotential C_minus χ₁ χ₂)
      ((C_minus * χ - χ₁) / Real.sinh χ ^ 2) χ := by
  have hsh_ne : Real.sinh χ ≠ 0 := (Real.sinh_pos_iff.mpr hχ).ne'
  rw [funext (hyperbolicPotential_def C_minus χ₁ χ₂)]
  have hlog : HasDerivAt (fun t ↦ Real.log (Real.sinh t)) (Real.coth χ) χ := by
    convert (Real.hasDerivAt_sinh χ).log hsh_ne using 1; rw [Real.coth_def]
  have hcoth : HasDerivAt Real.coth (-1 / Real.sinh χ ^ 2) χ := Real.hasDerivAt_coth hχ.ne'
  have htcoth : HasDerivAt (fun t ↦ t * Real.coth t)
      (1 * Real.coth χ + χ * (-1 / Real.sinh χ ^ 2)) χ :=
    (hasDerivAt_id' χ).mul hcoth
  convert ((hlog.sub htcoth).const_mul C_minus).add (hcoth.const_mul χ₁) |>.add_const χ₂ using 1
  ring

/-- Flux derivative of `hyperbolicPotential`: `(sinh² χ * U_-'(χ))' = C_-` for `χ > 0`. -/
theorem hasDerivAt_hyperbolicFlux (C_minus χ₁ χ₂ χ : ℝ) (hχ : 0 < χ) :
    HasDerivAt (fun t ↦ Real.sinh t ^ 2 * deriv (hyperbolicPotential C_minus χ₁ χ₂) t)
      C_minus χ := by
  have hev : (fun t ↦ Real.sinh t ^ 2 * deriv (hyperbolicPotential C_minus χ₁ χ₂) t) =ᶠ[𝓝 χ]
      fun t ↦ C_minus * t - χ₁ := by
    filter_upwards [Ioi_mem_nhds hχ] with t ht
    rw [(hasDerivAt_hyperbolicPotential C_minus χ₁ χ₂ t ht).deriv]
    field_simp [(Real.sinh_pos_iff.mpr ht).ne']
  exact (by simpa using ((hasDerivAt_id' χ).const_mul C_minus).sub_const χ₁ :
    HasDerivAt (fun t : ℝ ↦ C_minus * t - χ₁) C_minus χ).congr_of_eventuallyEq hev

private lemma hyperbolic_ode_iff_flux_deriv {u : ℝ → ℝ} {C_minus R₀ χ : ℝ}
    (hR₀ : R₀ ≠ 0) (hχ : 0 < χ) (hu : ContDiffAt ℝ 2 u χ) :
    (R₀ ^ 2)⁻¹ * (deriv (deriv u) χ + 2 * Real.coth χ * deriv u χ) =
        hyperbolicLambda C_minus R₀ χ ↔
      deriv (fun t ↦ Real.sinh t ^ 2 * deriv u t) χ = C_minus := by
  have hsh_ne : Real.sinh χ ≠ 0 := (Real.sinh_pos_iff.mpr hχ).ne'
  have hflux : HasDerivAt (fun t ↦ Real.sinh t ^ 2 * deriv u t)
      (2 * Real.sinh χ ^ (2 - 1) * Real.cosh χ * deriv u χ +
        Real.sinh χ ^ 2 * deriv (deriv u) χ) χ :=
    ((Real.hasDerivAt_sinh χ).fun_pow 2).fun_mul
      (differentiableAt_deriv_of_contDiffAt hu).hasDerivAt
  rw [hflux.deriv, hyperbolicLambda_apply, Real.coth_def]
  have hmul : 2 * Real.sinh χ ^ (2 - 1) * Real.cosh χ * deriv u χ +
      Real.sinh χ ^ 2 * deriv (deriv u) χ = (R₀ ^ 2 * Real.sinh χ ^ 2) *
      ((R₀ ^ 2)⁻¹ * (deriv (deriv u) χ + 2 * (Real.cosh χ / Real.sinh χ) * deriv u χ)) := by
    field_simp [hR₀, hsh_ne]; ring
  rw [hmul, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hR₀) (pow_ne_zero 2 hsh_ne)), mul_comm]

/-- `hyperbolicPotential` solves the hyperbolic radial Poisson ODE on `(0, ∞)` for `R₀ > 0`
(`main.tex`, Eqs. (17)--(18)). -/
theorem hyperbolicPotential_solves_ode (C_minus χ₁ χ₂ R₀ χ : ℝ)
    (hR₀ : 0 < R₀) (hχ : 0 < χ) :
    (R₀ ^ 2)⁻¹ * (deriv (deriv (hyperbolicPotential C_minus χ₁ χ₂)) χ +
        2 * Real.coth χ * deriv (hyperbolicPotential C_minus χ₁ χ₂) χ) =
      hyperbolicLambda C_minus R₀ χ :=
  (hyperbolic_ode_iff_flux_deriv hR₀.ne' hχ
    (contDiffAt_hyperbolicPotential C_minus χ₁ χ₂ χ hχ)).mpr
    (hasDerivAt_hyperbolicFlux C_minus χ₁ χ₂ χ hχ).deriv

/-- `hyperbolicPotential` solves the Laplace--Beltrami Poisson equation on the warped hyperbolic
FLRW spatial shell `WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha)`. -/
theorem hyperbolicPotential_solves_laplaceBeltrami_shell (C_minus χ₁ χ₂ R₀ : ℝ)
    (hR₀ : 0 < R₀) (a b : ℝ) (ha : 0 < a) [hab : Fact (R₀ * a < R₀ * b)]
    (p : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha)) :
    TauCeti.Manifold.laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
        (fun q : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha) ↦
          hyperbolicPotential C_minus χ₁ χ₂
            (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
      hyperbolicLambda C_minus R₀
        (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀) := by
  have hf : ContDiffOn ℝ ∞ (hyperbolicPotential C_minus χ₁ χ₂) (Icc (a / 2) (b + 1)) := fun t ht ↦
    (contDiffAt_hyperbolicPotential C_minus χ₁ χ₂ t
      (lt_of_lt_of_le (half_pos ha) ht.1)).contDiffWithinAt
  obtain ⟨g, hg2, hgeq, hgderiv⟩ :=
    exists_contDiff_two_eventuallyEq_Icc (half_lt_self ha) (lt_add_one b) hf
  have coord_mem : ∀ q : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha),
      TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀ ∈ Icc a b :=
    fun q ↦ by
      rw [TauCeti.Manifold.flatIccCoord_def]
      have hq := q.ofWithMetric.1.ofWithMetric.property
      exact ⟨(le_div_iff₀ hR₀).mpr (by linarith [hq.1]),
        (div_le_iff₀ hR₀).mpr (by linarith [hq.2])⟩
  have hfun : (fun q : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha) ↦
      hyperbolicPotential C_minus χ₁ χ₂
        (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) =
      fun q : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha) ↦
        g (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀) := by
    ext q; exact (hgeq (coord_mem q)).symm
  rw [hfun, laplaceBeltrami_radial_hyperbolicShell R₀ hR₀ a b ha hg2 p]
  have hp_mem := coord_mem p
  rw [(hgderiv _ hp_mem).1, (hgderiv _ hp_mem).2]
  exact hyperbolicPotential_solves_ode C_minus χ₁ χ₂ R₀ _ hR₀ (lt_of_lt_of_le ha hp_mem.1)

/-- Complete $C^2$ radial classification for the hyperbolic Poisson equation on `(0, ∞)`:
every solution equals `hyperbolicPotential C_minus χ₁ χ₂` on `(0, ∞)` for unique `(χ₁, χ₂)`. -/
theorem hyperbolic_poisson_radial_classification (C_minus R₀ : ℝ) (hR₀ : 0 < R₀)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ioi 0))
    (hode : ∀ χ ∈ Ioi 0,
      (R₀ ^ 2)⁻¹ * (deriv (deriv u) χ + 2 * Real.coth χ * deriv u χ) =
        hyperbolicLambda C_minus R₀ χ) :
    ∃! p : ℝ × ℝ, ∀ χ ∈ Ioi 0, u χ = hyperbolicPotential C_minus p.1 p.2 χ := by
  let F : ℝ → ℝ := fun χ ↦ Real.sinh χ ^ 2 * deriv u χ - C_minus * χ
  have hF_diff : DifferentiableOn ℝ F (Ioi 0) := fun χ hχ ↦
    (((Real.differentiableAt_sinh.pow 2).mul (differentiableAt_deriv_of_contDiffAt
      (hu.contDiffAt (Ioi_mem_nhds hχ)))).sub
      (differentiableAt_id.const_mul C_minus)).differentiableWithinAt
  have hF_deriv : (Ioi (0 : ℝ)).EqOn (deriv F) 0 := by
    intro χ hχ
    have hu_at := hu.contDiffAt (Ioi_mem_nhds hχ)
    have hflux_diff : DifferentiableAt ℝ (fun t ↦ Real.sinh t ^ 2 * deriv u t) χ :=
      (Real.differentiableAt_sinh.pow 2).mul (differentiableAt_deriv_of_contDiffAt hu_at)
    have hd : HasDerivAt F (deriv (fun t ↦ Real.sinh t ^ 2 * deriv u t) χ - C_minus) χ := by
      convert hflux_diff.hasDerivAt.fun_sub ((hasDerivAt_id' χ).const_mul C_minus) using 1; ring
    rw [Pi.zero_apply, hd.deriv, (hyperbolic_ode_iff_flux_deriv hR₀.ne' hχ hu_at).mp (hode χ hχ),
      sub_self]
  obtain ⟨A, hFA⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hF_diff hF_deriv
  let χ₁ : ℝ := -A
  let G : ℝ → ℝ := fun χ ↦ u χ - hyperbolicPotential C_minus χ₁ 0 χ
  have hG_diff : DifferentiableOn ℝ G (Ioi 0) := fun χ hχ ↦
    (((hu.contDiffAt (Ioi_mem_nhds hχ)).differentiableAt two_ne_zero).sub
      (hasDerivAt_hyperbolicPotential C_minus χ₁ 0 χ hχ).differentiableAt).differentiableWithinAt
  have hG_deriv : (Ioi (0 : ℝ)).EqOn (deriv G) 0 := by
    intro χ hχ
    have hu_d := ((hu.contDiffAt (Ioi_mem_nhds hχ)).differentiableAt two_ne_zero).hasDerivAt
    rw [Pi.zero_apply, (hu_d.fun_sub (hasDerivAt_hyperbolicPotential C_minus χ₁ 0 χ hχ)).deriv]
    have hsh_ne : Real.sinh χ ≠ 0 := (Real.sinh_pos_iff.mpr hχ).ne'
    have hFχ : Real.sinh χ ^ 2 * deriv u χ - C_minus * χ = -χ₁ := by simpa [F, χ₁] using hFA χ hχ
    have hdu : deriv u χ = (C_minus * χ - χ₁) / Real.sinh χ ^ 2 := by
      field_simp [hsh_ne]; linarith
    rw [hdu, sub_self]
  obtain ⟨χ₂, hGc⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hG_diff hG_deriv
  have hrep : ∀ χ ∈ Ioi 0, u χ = hyperbolicPotential C_minus χ₁ χ₂ χ := fun χ hχ ↦ by
    have := hGc χ hχ; dsimp [G] at this; rw [hyperbolicPotential_apply] at this ⊢; linarith
  refine ⟨⟨χ₁, χ₂⟩, hrep, ?_⟩
  rintro ⟨χ₁', χ₂'⟩ hrep'
  have h_eq1 := (hrep 1 one_pos).symm.trans (hrep' 1 one_pos)
  have h_eq2 := (hrep 2 two_pos).symm.trans (hrep' 2 two_pos)
  rw [hyperbolicPotential_apply, hyperbolicPotential_apply] at h_eq1 h_eq2
  have hsub : (χ₁' - χ₁) * (Real.coth 1 - Real.coth 2) = 0 := by linarith
  have hcoth_ne : Real.coth 1 - Real.coth 2 ≠ 0 := by
    have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
    have hinv := one_div_lt_one_div_of_lt (pow_pos hs1 2)
      (pow_lt_pow_left₀ (Real.sinh_strictMono one_lt_two) hs1.le two_ne_zero)
    have hsq : Real.coth 2 ^ 2 < Real.coth 1 ^ 2 := by
      linarith [Real.coth_sq_sub_one one_ne_zero, Real.coth_sq_sub_one two_ne_zero]
    intro h0; rw [sub_eq_zero.mp h0] at hsq; exact lt_irrefl _ hsq
  have hχ₁ : χ₁' = χ₁ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hcoth_ne)
  exact Prod.ext hχ₁ (by rw [hχ₁] at h_eq1; linarith)

end HyperbolicRadialPoisson

/-! ### 4. Section 4 Synthesis, Spectral Remark, and Non-Vacuity Witnesses -/

section SynthesisAndDiscussion

/-- Setting `C₀ = 0` reduces `flatPotential 0 r₁ r₂ ‖x‖` to the harmonic Newtonian potential
`r₂ / ‖x‖` solving Laplace's equation `Δ U = 0` on `ℝ³ \ {0}`. -/
theorem flatPotential_harmonic_of_zero_cosmo (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) :
    (∀ r ∈ Ioi (0 : ℝ), flatPotential 0 r₁ r₂ r = r₂ / r) ∧
      IsPoissonEquationOn {x : Vec3 | x ≠ 0} (fun x ↦ flatPotential 0 r₁ r₂ ‖x‖) 0 := by
  refine ⟨fun r _ ↦ by simp, ?_⟩
  simpa [flatLambda_apply] using flatPotential_solves_poisson_vec3 0 r₁ r₂ hr₁

/-- Setting `C_+ = 0` reduces `sphericalPotential 0 χ₁ χ₂` to the harmonic spherical Newtonian
potential `χ₁ cot χ + χ₂`, whose radial ODE and shell Laplace--Beltrami vanish. -/
theorem sphericalPotential_harmonic_of_zero_cosmo (χ₁ χ₂ R₀ : ℝ) (hR₀ : 0 < R₀) :
    (∀ χ ∈ Ioo 0 Real.pi, sphericalPotential 0 χ₁ χ₂ χ = χ₁ * Real.cot χ + χ₂) ∧
      (∀ χ ∈ Ioo 0 Real.pi, (R₀ ^ 2)⁻¹ * (deriv (deriv (sphericalPotential 0 χ₁ χ₂)) χ +
        2 * Real.cot χ * deriv (sphericalPotential 0 χ₁ χ₂) χ) = 0) ∧
      (∀ (a b : ℝ) (ha : 0 < a) (hb : b < Real.pi) [Fact (R₀ * a < R₀ * b)]
          (p : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb)),
        TauCeti.Manifold.laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
          (fun q : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb) ↦
            sphericalPotential 0 χ₁ χ₂
              (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
          0) := by
  refine ⟨fun χ _ ↦ by simp, fun χ hχ ↦ ?_, fun a b ha hb _ p ↦ ?_⟩
  · simpa [sphericalLambda_apply] using sphericalPotential_solves_ode 0 χ₁ χ₂ R₀ χ hR₀ hχ
  · simpa [sphericalLambda_apply] using
      sphericalPotential_solves_laplaceBeltrami_shell 0 χ₁ χ₂ R₀ hR₀ a b ha hb p

/-- Setting `C_- = 0` reduces `hyperbolicPotential 0 χ₁ χ₂` to the harmonic hyperbolic Newtonian
potential `χ₁ coth χ + χ₂`, whose radial ODE and shell Laplace--Beltrami vanish. -/
theorem hyperbolicPotential_harmonic_of_zero_cosmo (χ₁ χ₂ R₀ : ℝ) (hR₀ : 0 < R₀) :
    (∀ χ ∈ Ioi (0 : ℝ), hyperbolicPotential 0 χ₁ χ₂ χ = χ₁ * Real.coth χ + χ₂) ∧
      (∀ χ ∈ Ioi 0, (R₀ ^ 2)⁻¹ * (deriv (deriv (hyperbolicPotential 0 χ₁ χ₂)) χ +
        2 * Real.coth χ * deriv (hyperbolicPotential 0 χ₁ χ₂) χ) = 0) ∧
      (∀ (a b : ℝ) (ha : 0 < a) [Fact (R₀ * a < R₀ * b)]
          (p : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha)),
        TauCeti.Manifold.laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
          (fun q : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha) ↦
            hyperbolicPotential 0 χ₁ χ₂
              (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
          0) := by
  refine ⟨fun χ _ ↦ by simp, fun χ hχ ↦ ?_, fun a b ha _ p ↦ ?_⟩
  · simpa [hyperbolicLambda_apply] using hyperbolicPotential_solves_ode 0 χ₁ χ₂ R₀ χ hR₀ hχ
  · simpa [hyperbolicLambda_apply] using
      hyperbolicPotential_solves_laplaceBeltrami_shell 0 χ₁ χ₂ R₀ hR₀ a b ha p

/-- In flat space, the logarithmic cosmological correction `U₀(r) - r₂ / r` vanishes on `(0, ∞)`
iff `C₀ = 0`. -/
theorem flatPotential_logCorrection_eq_zero_iff (C₀ r₁ r₂ : ℝ) (hr₁ : 0 < r₁) :
    (∀ r ∈ Ioi 0, flatPotential C₀ r₁ r₂ r - r₂ / r = 0) ↔ C₀ = 0 := by
  constructor
  · intro h
    have hval := h (2 * r₁) (mul_pos two_pos hr₁)
    rw [flatPotential_apply, mul_div_cancel_right₀ _ hr₁.ne'] at hval
    have heq : C₀ * Real.log 2 = 0 := by linarith
    exact (mul_eq_zero.mp heq).resolve_right (Real.log_pos one_lt_two).ne'
  · rintro rfl r _; simp

private lemma spherical_log_factor_lt_zero :
    Real.log (Real.sin (Real.pi / 4)) - (Real.pi / 4) * Real.cot (Real.pi / 4) < 0 := by
  have hpi4 : Real.pi / 4 ∈ Ioo 0 Real.pi :=
    ⟨by positivity, div_lt_self Real.pi_pos (by norm_num)⟩
  have hsqrt2_lt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hlog_neg : Real.log (Real.sin (Real.pi / 4)) < 0 :=
    Real.log_neg (Real.sin_pos_of_pos_of_lt_pi hpi4.1 hpi4.2)
      (by rw [Real.sin_pi_div_four]; linarith)
  rw [cot_pi_div_four_eq_one, mul_one]; linarith [Real.pi_pos]

private lemma hyperbolic_log_factor_lt_zero :
    Real.log (Real.sinh 1) - 1 * Real.coth 1 < 0 := by
  have hsh_lt : Real.sinh 1 < Real.exp 1 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos 1, Real.exp_pos (-1)]
  have hlog_lt : Real.log (Real.sinh 1) < 1 :=
    (Real.log_lt_log (Real.sinh_pos_iff.mpr one_pos) hsh_lt).trans_eq (Real.log_exp 1)
  linarith [Real.one_lt_coth_of_pos one_pos]

/-- In spherical space, the cosmological correction `U_+(χ) - (χ₁ cot χ + χ₂)` vanishes on
`(0, π)` iff `C_+ = 0`. -/
theorem sphericalPotential_logCorrection_eq_zero_iff (C_plus χ₁ χ₂ : ℝ) :
    (∀ χ ∈ Ioo 0 Real.pi,
      sphericalPotential C_plus χ₁ χ₂ χ - (χ₁ * Real.cot χ + χ₂) = 0) ↔ C_plus = 0 := by
  constructor
  · intro h
    have hval := h (Real.pi / 4) ⟨by positivity, div_lt_self Real.pi_pos (by norm_num)⟩
    rw [sphericalPotential_apply] at hval
    have heq : C_plus * (Real.log (Real.sin (Real.pi / 4)) -
        (Real.pi / 4) * Real.cot (Real.pi / 4)) = 0 := by linarith
    exact (mul_eq_zero.mp heq).resolve_right spherical_log_factor_lt_zero.ne
  · rintro rfl χ _; simp

/-- In hyperbolic space, the cosmological correction `U_-(χ) - (χ₁ coth χ + χ₂)` vanishes on
`(0, ∞)` iff `C_- = 0`. -/
theorem hyperbolicPotential_logCorrection_eq_zero_iff (C_minus χ₁ χ₂ : ℝ) :
    (∀ χ ∈ Ioi 0,
      hyperbolicPotential C_minus χ₁ χ₂ χ - (χ₁ * Real.coth χ + χ₂) = 0) ↔ C_minus = 0 := by
  constructor
  · intro h
    have hval := h 1 one_pos
    rw [hyperbolicPotential_apply] at hval
    have heq : C_minus * (Real.log (Real.sinh 1) - 1 * Real.coth 1) = 0 := by linarith
    exact (mul_eq_zero.mp heq).resolve_right hyperbolic_log_factor_lt_zero.ne
  · rintro rfl χ _; simp

/-- Unified FLRW radial Poisson theorem (Section 4): for any `C₀`, `r₁ > 0`, `r₂`, the flat,
spherical, and hyperbolic potentials solve their respective Poisson / Laplace--Beltrami equations,
and the curved potentials converge pointwise and uniformly on compact radial intervals
`[r_a, r_b] ⊂ (0, ∞)` to `flatPotential` as `R₀ → ∞` along `r = R₀ sin χ` and `r = R₀ sinh χ`. -/
theorem flrw_radial_poisson_unification (C₀ r₁ r₂ : ℝ) (hr₁ : 0 < r₁) :
    IsPoissonEquationOn {x : Vec3 | x ≠ 0}
        (fun x ↦ flatPotential C₀ r₁ r₂ ‖x‖) (fun x ↦ flatLambda C₀ ‖x‖) ∧
      (∀ (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ) (ha : 0 < a) (hb : b < Real.pi)
          [Fact (R₀ * a < R₀ * b)] (p : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb)),
        TauCeti.Manifold.laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
          (fun q : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb) ↦
            sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
              (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
          sphericalLambda C₀ R₀
            (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀)) ∧
      (∀ (R₀ : ℝ) (hR₀ : 0 < R₀) (a b : ℝ) (ha : 0 < a) [Fact (R₀ * a < R₀ * b)]
          (p : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha)),
        TauCeti.Manifold.laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
          (fun q : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha) ↦
            hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
              (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / R₀)) p =
          hyperbolicLambda C₀ R₀
            (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / R₀)) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun R₀ ↦ sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
            (Real.arcsin (r / R₀))) atTop (𝓝 (flatPotential C₀ r₁ r₂ r)) ∧
        Tendsto (fun R₀ ↦ hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
            (Real.arsinh (r / R₀))) atTop (𝓝 (flatPotential C₀ r₁ r₂ r))) ∧
      (∀ r_a r_b : ℝ, 0 < r_a →
        TendstoUniformlyOn
          (fun R₀ r ↦ sphericalPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
            (Real.arcsin (r / R₀)))
          (flatPotential C₀ r₁ r₂) atTop (Icc r_a r_b) ∧
        TendstoUniformlyOn
          (fun R₀ r ↦ hyperbolicPotential C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁)))
            (Real.arsinh (r / R₀)))
          (flatPotential C₀ r₁ r₂) atTop (Icc r_a r_b)) := by
  refine ⟨flatPotential_solves_poisson_vec3 C₀ r₁ r₂ hr₁,
    fun R₀ hR₀ a b ha hb _ p ↦ sphericalPotential_solves_laplaceBeltrami_shell
      C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁))) R₀ hR₀ a b ha hb p,
    fun R₀ hR₀ a b ha _ p ↦ hyperbolicPotential_solves_laplaceBeltrami_shell
      C₀ (r₂ / R₀) (C₀ * (1 + Real.log (R₀ / r₁))) R₀ hR₀ a b ha p,
    fun r hr ↦ ⟨tendsto_sphericalPotential_atTop C₀ r₁ r₂ r hr₁ hr,
      tendsto_hyperbolicPotential_atTop C₀ r₁ r₂ r hr₁ hr⟩,
    fun r_a r_b hra ↦ ⟨tendstoUniformlyOn_sphericalPotential_atTop C₀ r₁ r₂ r_a r_b hr₁ hra,
      tendstoUniformlyOn_hyperbolicPotential_atTop C₀ r₁ r₂ r_a r_b hr₁ hra⟩⟩

/-- Pointwise value attainment (Abstract L26): for `C₀ > 0` and any positive measured
cosmological constant `Λ₀ > 0`, `flatLambda C₀ r = Λ₀` is attained at `r = √(C₀ / Λ₀) > 0`. -/
theorem flatLambda_attain_pos {C₀ Λ₀ : ℝ} (hC₀ : 0 < C₀) (hΛ₀ : 0 < Λ₀) :
    0 < Real.sqrt (C₀ / Λ₀) ∧ flatLambda C₀ (Real.sqrt (C₀ / Λ₀)) = Λ₀ := by
  have hr : 0 < C₀ / Λ₀ := div_pos hC₀ hΛ₀
  refine ⟨Real.sqrt_pos.mpr hr, ?_⟩
  rw [flatLambda_apply, Real.sq_sqrt hr.le]
  field_simp [hC₀.ne', hΛ₀.ne']

/-- Spectral non-eigenvalue remark (Abstract L26): although `flatLambda C₀` attains every
positive `Λ₀` pointwise on `(0, ∞)`, as a multiplication operator on `Lp ℂ 2 volume` over
`Vec3` it has no $L^2$ point eigenvalues for `Λ₀ ≠ 0`: `(C₀ / ‖x‖²) • ψ x = Λ₀ • ψ x` a.e.
forces `ψ = 0` in `L²` and `ψ = 0` a.e. -/
theorem flatLambda_mul_eq_smul_ae_forces_zero (C₀ : ℝ) {Λ₀ : ℝ} (hΛ₀ : Λ₀ ≠ 0)
    (ψ : MeasureTheory.Lp ℂ 2 (volume : Measure Vec3))
    (heig : ∀ᵐ x ∂(volume : Measure Vec3), flatLambda C₀ ‖x‖ • ψ x = Λ₀ • ψ x) :
    ψ = 0 ∧ (ψ : Vec3 → ℂ) =ᵐ[(volume : Measure Vec3)] 0 := by
  let R : ℝ := Real.sqrt (C₀ / Λ₀)
  have hS0 : ∀ᵐ x ∂(volume : Measure Vec3), x ∉ Metric.sphere (0 : Vec3) 0 :=
    MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.Measure.addHaar_sphere volume 0 0)
  have hSR : ∀ᵐ x ∂(volume : Measure Vec3), x ∉ Metric.sphere (0 : Vec3) R :=
    MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.Measure.addHaar_sphere volume 0 R)
  have hae : (ψ : Vec3 → ℂ) =ᵐ[(volume : Measure Vec3)] 0 := by
    filter_upwards [heig, hS0, hSR] with x hx hx0 hxR
    rw [Metric.mem_sphere, dist_zero_right] at hx0 hxR
    have hnorm : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hne : flatLambda C₀ ‖x‖ ≠ Λ₀ := by
      intro heq
      rw [flatLambda_apply, div_eq_iff (pow_ne_zero 2 hnorm.ne')] at heq
      have hsq : ‖x‖ ^ 2 = C₀ / Λ₀ := by rw [heq, mul_div_cancel_left₀ _ hΛ₀]
      exact hxR (by rw [← Real.sqrt_sq (norm_nonneg x), hsq])
    have hsub : (flatLambda C₀ ‖x‖ - Λ₀) • ψ x = 0 := by rw [sub_smul, hx, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨MeasureTheory.Lp.eq_zero_iff_ae_eq_zero.mpr hae, hae⟩

/-- Concrete flat non-vacuity witness at `C₀ = 1, r₁ = 1, r₂ = 1`: solves the Poisson equation on
`ℝ³ \ {0}`, attains `Λ₀ = 1` at `r = 1`, is non-constant (`U₀(1) = 1 < U₀(2)`), and separates the
logarithmic correction (`ln 2 ≠ 0`) from the Newtonian term `1 / r`. -/
theorem nonvacuity_flatPotential_witness :
    IsPoissonEquationOn {x : Vec3 | x ≠ 0}
        (fun x ↦ flatPotential 1 1 1 ‖x‖) (fun x ↦ flatLambda 1 ‖x‖) ∧
      flatLambda 1 1 = 1 ∧ flatPotential 1 1 1 1 = 1 ∧
      flatPotential 1 1 1 1 < flatPotential 1 1 1 2 ∧
      flatPotential 1 1 1 2 ≠ flatPotential 0 1 1 2 := by
  refine ⟨flatPotential_solves_poisson_vec3 1 1 1 one_pos, by simp, by simp, ?_, ?_⟩
  · rw [flatPotential_apply, flatPotential_apply]
    have hlog := Real.lt_log_one_add_of_pos one_pos
    norm_num at hlog ⊢; linarith
  · rw [flatPotential_apply, flatPotential_apply]
    simp [(Real.log_pos one_lt_two).ne']

/-- Concrete curved FLRW non-vacuity witnesses at `C₀ = 1, r₁ = 1, r₂ = 1, R₀ = 10`:
both spherical and hyperbolic shells solve their Laplace--Beltrami Poisson equations, have
nonvanishing derivatives (non-constant potentials), separate the logarithmic correction from
`C = 0` Newtonian terms, and satisfy explicit `O(R₀⁻²)` flat-limit bounds at `r = 1`. -/
theorem nonvacuity_flrw_curved_witnesses :
    let χ₁ := (1 / 10 : ℝ)
    let χ₂ := 1 + Real.log 10
    ((0 : ℝ) < 10 ∧ (0 : ℝ) < Real.pi / 6 ∧ Real.pi / 2 < Real.pi ∧
      10 * (Real.pi / 6) < 10 * (Real.pi / 2) ∧ (0 : ℝ) < 1 ∧ (10 : ℝ) * 1 < 10 * 2) ∧
    (∀ (R₀ a b : ℝ) (hR₀ : 0 < R₀) (ha : 0 < a) (hb : b < Real.pi) [Fact (R₀ * a < R₀ * b)],
      R₀ = 10 → a = Real.pi / 6 → b = Real.pi / 2 →
      Nonempty (WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb)) ∧
      ∀ (p : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb)),
        TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / 10 ∈
            Icc (Real.pi / 6) (Real.pi / 2) ∧
          TauCeti.Manifold.laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
            (fun q : WithMetric (sphericalShellMetric R₀ hR₀ a b ha hb) ↦
              sphericalPotential 1 χ₁ χ₂
                (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / 10)) p =
            sphericalLambda 1 10
              (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / 10)) ∧
    (∀ (R₀ a b : ℝ) (hR₀ : 0 < R₀) (ha : 0 < a) [Fact (R₀ * a < R₀ * b)],
      R₀ = 10 → a = 1 → b = 2 →
      Nonempty (WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha)) ∧
      ∀ (p : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha)),
        TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / 10 ∈ Icc 1 2 ∧
          TauCeti.Manifold.laplaceBeltrami ((𝓡∂ 1).prod (𝓡 2))
            (fun q : WithMetric (hyperbolicShellMetric R₀ hR₀ a b ha) ↦
              hyperbolicPotential 1 χ₁ χ₂
                (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) q.ofWithMetric.1 / 10)) p =
            hyperbolicLambda 1 10
              (TauCeti.Manifold.flatIccCoord (R₀ * a) (R₀ * b) p.ofWithMetric.1 / 10)) ∧
    deriv (sphericalPotential 1 χ₁ χ₂) (Real.pi / 2) ≠ 0 ∧
    deriv (hyperbolicPotential 1 χ₁ χ₂) 1 ≠ 0 ∧
    sphericalPotential 1 χ₁ χ₂ (Real.pi / 4) ≠ sphericalPotential 0 χ₁ χ₂ (Real.pi / 4) ∧
    hyperbolicPotential 1 χ₁ χ₂ 1 ≠ hyperbolicPotential 0 χ₁ χ₂ 1 ∧
    |sphericalPotential 1 χ₁ χ₂ (Real.arcsin (1 / 10)) - flatPotential 1 1 1 1| ≤ 2 / 100 ∧
    |hyperbolicPotential 1 χ₁ χ₂ (Real.arsinh (1 / 10)) - flatPotential 1 1 1 1| ≤ 1 / 100 := by
  intro χ₁ χ₂
  refine ⟨⟨by norm_num, by positivity, half_lt_self Real.pi_pos, by nlinarith [Real.pi_pos],
      one_pos, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro R₀ a b hR₀ ha hb hab rfl rfl rfl
    refine ⟨⟨(TauCeti.WithMetric.equiv _).symm
        ((TauCeti.WithMetric.equiv _).symm ⟨10 * (Real.pi / 6), ⟨le_rfl, hab.out.le⟩⟩,
          ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩)⟩, fun p ↦ ⟨?_, ?_⟩⟩
    · have hp := p.ofWithMetric.1.ofWithMetric.property
      rw [TauCeti.Manifold.flatIccCoord_def]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · exact sphericalPotential_solves_laplaceBeltrami_shell 1 χ₁ χ₂ 10 hR₀
        (Real.pi / 6) (Real.pi / 2) ha hb p
  · rintro R₀ a b hR₀ ha hab rfl rfl rfl
    refine ⟨⟨(TauCeti.WithMetric.equiv _).symm
        ((TauCeti.WithMetric.equiv _).symm ⟨10 * 1, ⟨le_rfl, hab.out.le⟩⟩,
          ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩)⟩, fun p ↦ ⟨?_, ?_⟩⟩
    · have hp := p.ofWithMetric.1.ofWithMetric.property
      rw [TauCeti.Manifold.flatIccCoord_def]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · exact hyperbolicPotential_solves_laplaceBeltrami_shell 1 χ₁ χ₂ 10 hR₀ 1 2 ha p
  · have hpi2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, half_lt_self Real.pi_pos⟩
    rw [(hasDerivAt_sphericalPotential 1 χ₁ χ₂ (Real.pi / 2) hpi2).deriv, Real.sin_pi_div_two]
    have hgt : (0 : ℝ) < 1 * (Real.pi / 2) - χ₁ := by dsimp [χ₁]; linarith [Real.two_le_pi]
    simpa using hgt.ne'
  · rw [(hasDerivAt_hyperbolicPotential 1 χ₁ χ₂ 1 one_pos).deriv]
    exact div_ne_zero (by dsimp [χ₁]; norm_num)
      (pow_ne_zero 2 (Real.sinh_pos_iff.mpr one_pos).ne')
  · intro h
    have h0 : sphericalPotential 1 χ₁ χ₂ (Real.pi / 4) -
        (χ₁ * Real.cot (Real.pi / 4) + χ₂) = 0 := by rw [h, sphericalPotential_apply]; ring
    rw [sphericalPotential_apply] at h0
    linarith [spherical_log_factor_lt_zero]
  · intro h
    have h0 : hyperbolicPotential 1 χ₁ χ₂ 1 - (χ₁ * Real.coth 1 + χ₂) = 0 := by
      rw [h, hyperbolicPotential_apply]; ring
    rw [hyperbolicPotential_apply] at h0
    linarith [hyperbolic_log_factor_lt_zero]
  · have hbd := abs_sphericalPotential_sub_flatPotential_le
      1 1 1 1 10 one_pos one_pos (by norm_num)
    simpa [χ₁, χ₂] using hbd.trans (by norm_num)
  · have hbd := abs_hyperbolicPotential_sub_flatPotential_le
      1 1 1 1 10 one_pos one_pos (by norm_num)
    simpa [χ₁, χ₂] using hbd.trans (by norm_num)

end SynthesisAndDiscussion

end Papers.arxiv_2207_14611
