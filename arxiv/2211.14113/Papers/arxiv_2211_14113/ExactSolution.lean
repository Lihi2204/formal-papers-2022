module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Pijnenburg, Giulia Cusin, Cyril
   Pitrou, Jean-Philippe Uzan, "Rutherford scattering of quantum and classical fields",
   arXiv:2211.14113 (v1), https://arxiv.org/abs/2211.14113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2211_14113.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ImaginaryAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exact Parabolic Coulomb Solution, Plane-Wave Matching, and Forward Paraboloid Regime

Formalization of the exact three-dimensional Coulomb scattering solution in parabolic coordinates,
free-limit boundedness and plane-wave matching, Coulomb pole cusp non-differentiability,
small-angle expansion, and forward paraboloid damping from Pijnenburg, Cusin, Pitrou, and Uzan,
*Rutherford scattering of quantum and classical fields* (`arXiv:2211.14113v1`), proved under
standard Lean axioms.

## Main declarations
- Separation & exact solution: `parabolicXi_eq_norm_mul_one_add_cos`,
  `parabolicZeta_eq_norm_mul_angularVar`, `gradient_parabolicPlus`, `gradient_parabolicMinus`,
  `inner_gradient_parabolicPlus_parabolicMinus`, `norm_gradient_parabolicPlus_sq`,
  `norm_gradient_parabolicMinus_sq`, `laplacian_parabolicPlus`, `laplacian_parabolicMinus`,
  `laplacian_parabolic_mul`, `parabolic_helmholtz_separation`, `parabolic_gauge_ode`,
  `kummerM_imag_scaled_ode`, `parabolicFactorX_ode`, `parabolicFactorZ_ode`,
  `continuous_generalSeparatedWavefunction`, `generalSeparatedWavefunction_helmholtz`,
  `isBounded_range_generalSeparatedWavefunction_zero_iff`,
  `generalSeparatedWavefunction_zero_eq_planeWave_iff`,
  `generalSeparatedWavefunction_one_eq_exactWavefunction`, `exactNormConst_ne_zero`,
  `continuous_exactWavefunction`, `contDiffOn_exactWavefunction`, `exactWavefunction_helmholtz`,
  `not_differentiableAt_exactWavefunction_zero`, `exactWavefunction_zero_gamma`,
  `exactWavefunction_unitZ_zero_gamma`, `exactWavefunction_eq_spherical`
- Small-angle & paraboloid regime: `isBigO_kummerM_imag_sub_quadratic`,
  `exactWavefunctionSpherical_zero_angle`, `exactWavefunction_forward_axis`,
  `isBigO_exactWavefunctionSpherical_sub_linear_angularVar`,
  `isBigO_exactWavefunctionSpherical_sub_linear`, `exists_radius_lt_rho_mul_angularVar`,
  `paraboloid_boundary_iff`, `paraboloid_interior_iff`, `norm_exactNormConst_sq`,
  `norm_exactNormConst_lt_one`, `tendsto_norm_exactNormConst_atTop`,
  `tendsto_exactWavefunction_slice_sub_atTop`, `tendsto_norm_exactWavefunction_slice_atTop`,
  `tendsto_norm_exactWavefunction_slice_atBot`

## Source correspondence
- `DraftRutherford.tex` (`arXiv:2211.14113v1`): Sec. 1 (lines 95–99),
  Sec. 3.1 (lines 275–299), Secs. 3.3–3.4 (lines 386–443), Appendix A (lines 812–890).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_14113

open Asymptotics Bornology Complex Filter InnerProductSpace Metric Real Set
open scoped ContDiff Laplacian Nat Real Topology

/-! ### 1. Parabolic Coordinates and 3D Separation of Variables -/

/-- Spherical representation $\xi(x) = \|x\|(1 + \cos\theta)$ when $x_3 = \|x\|\cos\theta$. -/
theorem parabolicXi_eq_norm_mul_one_add_cos {x : Vec3} {θ : ℝ} (hx2 : x 2 = ‖x‖ * Real.cos θ) :
    parabolicXi x = ‖x‖ * (1 + Real.cos θ) := by rw [parabolicXi_def, hx2]; ring
/-- Spherical representation $\zeta(x) = \|x\|\,s(\theta)$ when $x_3 = \|x\|\cos\theta$. -/
theorem parabolicZeta_eq_norm_mul_angularVar {x : Vec3} {θ : ℝ} (hx2 : x 2 = ‖x‖ * Real.cos θ) :
    parabolicZeta x = ‖x‖ * angularVar θ := by rw [parabolicZeta_def, angularVar_def, hx2]; ring
private noncomputable abbrev paraPlus (kVec y : Vec3) : ℝ := ‖kVec‖ * ‖y‖ + inner ℝ kVec y
private noncomputable abbrev paraMinus (kVec y : Vec3) : ℝ := ‖kVec‖ * ‖y‖ - inner ℝ kVec y
private lemma contDiffAt_paraPlus (kVec : Vec3) {x : Vec3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (paraPlus kVec) x := (contDiffAt_const.mul
  (ContDiffAt.norm ℝ contDiffAt_id hx)).add (innerSL ℝ kVec).contDiff.contDiffAt
private lemma contDiffAt_paraMinus (kVec : Vec3) {x : Vec3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (paraMinus kVec) x := (contDiffAt_const.mul
  (ContDiffAt.norm ℝ contDiffAt_id hx)).sub (innerSL ℝ kVec).contDiff.contDiffAt
private lemma one_add_nat_ne_zero (n : ℕ) : (1 : ℂ) + n ≠ 0 := fun h ↦ by
  have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
private lemma contDiff_kummerM_one (a : ℂ) : ContDiff ℝ ∞ (kummerM a 1) :=
  (Complex.analyticOnNhd_kummerM a one_add_nat_ne_zero).contDiff.restrict_scalars ℝ
private lemma hasFDerivAt_norm_vec3 {x : Vec3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Vec3 ↦ ‖y‖) (innerSL ℝ (radialUnit x)) x := by
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show Real.sqrt ∘ (fun y : Vec3 ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ from funext fun y ↦
    Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x)] at hcomp
  exact hcomp.congr_fderiv (by ext v; simp [radialUnit_def]; field_simp)
private lemma laplacian_norm_vec3 {x : Vec3} (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ ‖y‖) x = 2 / ‖x‖ := by
  have hn : ContDiffAt ℝ 2 (fun y : Vec3 ↦ ‖y‖) x := ContDiffAt.norm ℝ contDiffAt_id hx
  have hgrad : gradient (fun y : Vec3 ↦ ‖y‖) x = radialUnit x := (hasGradientAt_iff_hasFDerivAt.mpr
    ((hasFDerivAt_norm_vec3 hx).congr_fderiv (by ext v; simp))).gradient
  have hΔsq := TauCeti.laplacian_norm_sq (E := Vec3) x
  rw [finrank_euclideanSpace_fin, show (fun y : Vec3 ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ * ‖y‖ from funext
    fun y ↦ sq ‖y‖, ContDiffAt.laplacian_fun_mul hn hn, hgrad, real_inner_self_eq_norm_sq,
    norm_radialUnit hx] at hΔsq; norm_num at hΔsq; field_simp [norm_ne_zero_iff.mpr hx]; linarith
private lemma gradient_norm_mul_add_inner (c : ℝ) (v : Vec3) {x : Vec3} (hx : x ≠ 0) :
    gradient (fun y : Vec3 ↦ c * ‖y‖ + inner ℝ v y) x = c • radialUnit x + v :=
  (hasGradientAt_iff_hasFDerivAt.mpr ((((hasFDerivAt_norm_vec3 hx).const_mul c).add
    (innerSL ℝ v).hasFDerivAt).congr_fderiv (by ext w; simp))).gradient
/-- Gradient of $y \mapsto \|\mathbf{k}\|\,\|y\| + \langle \mathbf{k}, y \rangle$ for $x \neq 0$. -/
theorem gradient_parabolicPlus (kVec : Vec3) {x : Vec3} (hx : x ≠ 0) :
    gradient (fun y : Vec3 ↦ ‖kVec‖ * ‖y‖ + inner ℝ kVec y) x = ‖kVec‖ • radialUnit x + kVec :=
  gradient_norm_mul_add_inner ‖kVec‖ kVec hx
/-- Gradient of $y \mapsto \|\mathbf{k}\|\,\|y\| - \langle \mathbf{k}, y \rangle$ for $x \neq 0$. -/
theorem gradient_parabolicMinus (kVec : Vec3) {x : Vec3} (hx : x ≠ 0) :
    gradient (fun y : Vec3 ↦ ‖kVec‖ * ‖y‖ - inner ℝ kVec y) x = ‖kVec‖ • radialUnit x - kVec := by
  simpa [sub_eq_add_neg, inner_neg_left] using gradient_norm_mul_add_inner ‖kVec‖ (-kVec) hx
/-- Orthogonality of $\nabla(\|\mathbf{k}\|\|y\| \pm \langle \mathbf{k}, y\rangle)$ on $\{0\}^c$. -/
theorem inner_gradient_parabolicPlus_parabolicMinus (kVec : Vec3) {x : Vec3} (hx : x ≠ 0) :
    inner ℝ (gradient (fun y : Vec3 ↦ ‖kVec‖ * ‖y‖ + inner ℝ kVec y) x)
      (gradient (fun y : Vec3 ↦ ‖kVec‖ * ‖y‖ - inner ℝ kVec y) x) = 0 := by
  rw [gradient_parabolicPlus kVec hx, gradient_parabolicMinus kVec hx, inner_add_left,
    inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_radialUnit hx,
    real_inner_self_eq_norm_sq, real_inner_comm kVec (radialUnit x)]; ring
/-- Squared gradient norm of $\|\mathbf{k}\|\|y\| + \langle \mathbf{k}, y \rangle$ ($x \neq 0$). -/
theorem norm_gradient_parabolicPlus_sq (kVec : Vec3) {x : Vec3} (hx : x ≠ 0) :
    ‖gradient (fun y : Vec3 ↦ ‖kVec‖ * ‖y‖ + inner ℝ kVec y) x‖ ^ 2 =
      (2 * ‖kVec‖ / ‖x‖) * (‖kVec‖ * ‖x‖ + inner ℝ kVec x) := by
  rw [gradient_parabolicPlus kVec hx, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_radialUnit hx,
    real_inner_self_eq_norm_sq, radialUnit_def, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x kVec]; field_simp [norm_ne_zero_iff.mpr hx]; ring
/-- Squared gradient norm of $\|\mathbf{k}\|\|y\| - \langle \mathbf{k}, y \rangle$ ($x \neq 0$). -/
theorem norm_gradient_parabolicMinus_sq (kVec : Vec3) {x : Vec3} (hx : x ≠ 0) :
    ‖gradient (fun y : Vec3 ↦ ‖kVec‖ * ‖y‖ - inner ℝ kVec y) x‖ ^ 2 =
      (2 * ‖kVec‖ / ‖x‖) * (‖kVec‖ * ‖x‖ - inner ℝ kVec x) := by
  simpa [sub_eq_add_neg, inner_neg_left] using norm_gradient_parabolicPlus_sq (-kVec) hx
private lemma laplacian_norm_mul_add_inner (c : ℝ) (v : Vec3) {x : Vec3} (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ c * ‖y‖ + inner ℝ v y) x = 2 * c / ‖x‖ := by
  have hn : ContDiffAt ℝ 2 (fun y : Vec3 ↦ ‖y‖) x := ContDiffAt.norm ℝ contDiffAt_id hx
  have hlin : Δ (fun y : Vec3 ↦ inner ℝ v y) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun y : Vec3 ↦ inner ℝ v y) =
      fun _ ↦ innerSL ℝ v from funext fun _ ↦ (innerSL ℝ v).hasFDerivAt.fderiv,
      (hasFDerivAt_const (innerSL ℝ v) x).fderiv, map_zero]
  have h1 : ContDiffAt ℝ 2 (c • fun y : Vec3 ↦ ‖y‖) x := (contDiffAt_const (c := c)).smul hn
  have h2 : ContDiffAt ℝ 2 (fun y : Vec3 ↦ inner ℝ v y) x := (innerSL ℝ v).contDiff.contDiffAt
  change Δ ((c • fun y : Vec3 ↦ ‖y‖) + fun y : Vec3 ↦ inner ℝ v y) x = _
  rw [ContDiffAt.laplacian_add h1 h2, InnerProductSpace.laplacian_smul c hn,
    laplacian_norm_vec3 hx, hlin, smul_eq_mul, add_zero]; ring
/-- Laplacian of $y \mapsto \|\mathbf{k}\|\,\|y\| + \langle \mathbf{k}, y \rangle$ ($x \neq 0$). -/
theorem laplacian_parabolicPlus (kVec : Vec3) {x : Vec3} (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ ‖kVec‖ * ‖y‖ + inner ℝ kVec y) x = 2 * ‖kVec‖ / ‖x‖ :=
  laplacian_norm_mul_add_inner ‖kVec‖ kVec hx
/-- Laplacian of $y \mapsto \|\mathbf{k}\|\,\|y\| - \langle \mathbf{k}, y \rangle$ ($x \neq 0$). -/
theorem laplacian_parabolicMinus (kVec : Vec3) {x : Vec3} (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ ‖kVec‖ * ‖y‖ - inner ℝ kVec y) x = 2 * ‖kVec‖ / ‖x‖ := by
  simpa [sub_eq_add_neg, inner_neg_left] using laplacian_norm_mul_add_inner ‖kVec‖ (-kVec) hx
private lemma gradient_comp_real {F : ℝ → ℝ} {q : Vec3 → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (q x)) (hq : DifferentiableAt ℝ q x) :
    gradient (F ∘ q) x = deriv F (q x) • gradient q x :=
  (hasGradientAt_iff_hasFDerivAt.mpr ((hF.hasDerivAt.comp_hasFDerivAt x
    (hasGradientAt_iff_hasFDerivAt.mp hq.hasGradientAt)).congr_fderiv (by ext v; simp))).gradient
private lemma laplacian_parabolic_real_mul (kVec : Vec3) {F G : ℝ → ℝ} {x : Vec3} (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 2 F (paraPlus kVec x)) (hG : ContDiffAt ℝ 2 G (paraMinus kVec x)) :
    Δ (fun y ↦ (F ∘ paraPlus kVec) y * (G ∘ paraMinus kVec) y) x = (2 * ‖kVec‖ / ‖x‖) *
      (G (paraMinus kVec x) * (paraPlus kVec x * deriv (deriv F) (paraPlus kVec x) +
        deriv F (paraPlus kVec x)) + F (paraPlus kVec x) *
        (paraMinus kVec x * deriv (deriv G) (paraMinus kVec x) + deriv G (paraMinus kVec x))) := by
  have hu₁ := contDiffAt_paraPlus kVec hx; have hu₂ := contDiffAt_paraMinus kVec hx
  rw [ContDiffAt.laplacian_fun_mul (hF.comp x hu₁) (hG.comp x hu₂),
    ContDiffAt.laplacian_comp hF hu₁, ContDiffAt.laplacian_comp hG hu₂,
    gradient_comp_real (hF.differentiableAt (by norm_num)) (hu₁.differentiableAt (by norm_num)),
    gradient_comp_real (hG.differentiableAt (by norm_num)) (hu₂.differentiableAt (by norm_num)),
    real_inner_smul_left, real_inner_smul_right, Function.comp_apply, Function.comp_apply,
    inner_gradient_parabolicPlus_parabolicMinus kVec hx, norm_gradient_parabolicPlus_sq kVec hx,
    norm_gradient_parabolicMinus_sq kVec hx, laplacian_parabolicPlus kVec hx,
    laplacian_parabolicMinus kVec hx]; ring
private lemma clm_deriv_two {l : ℂ →L[ℝ] ℝ} {v : ℝ → ℂ} {t : ℝ} (hv : ContDiffAt ℝ 2 v t) :
    deriv (l ∘ v) t = l (deriv v t) ∧ deriv (deriv (l ∘ v)) t = l (deriv (deriv v) t) := by
  have hdv : DifferentiableAt ℝ (deriv v) t := ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff
    |>.contDiffAt.comp t (hv.fderiv_right (by norm_num))).differentiableAt one_ne_zero
  have hev : ∀ᶠ s in 𝓝 t, deriv (l ∘ v) s = l (deriv v s) := by
    filter_upwards [hv.eventually (by simp)] with s hs
    exact (l.hasFDerivAt.comp_hasDerivAt s (hs.differentiableAt (by norm_num)).hasDerivAt).deriv
  exact ⟨hev.self_of_nhds, (Filter.EventuallyEq.deriv_eq hev).trans
    (l.hasFDerivAt.comp_hasDerivAt t hdv.hasDerivAt).deriv⟩
private lemma laplacian_clm_mul (kVec : Vec3) (l₁ l₂ : ℂ →L[ℝ] ℝ) {X Z : ℝ → ℂ} {x : Vec3}
    (hx : x ≠ 0) (hX : ContDiffAt ℝ 2 X (paraPlus kVec x))
    (hZ : ContDiffAt ℝ 2 Z (paraMinus kVec x)) :
    ContDiffAt ℝ 2 (fun y ↦ ((l₁ ∘ X) ∘ paraPlus kVec) y * ((l₂ ∘ Z) ∘ paraMinus kVec) y) x ∧
      Δ (fun y ↦ ((l₁ ∘ X) ∘ paraPlus kVec) y * ((l₂ ∘ Z) ∘ paraMinus kVec) y) x =
        (2 * ‖kVec‖ / ‖x‖) * (l₂ (Z (paraMinus kVec x)) *
            (paraPlus kVec x * l₁ (deriv (deriv X) (paraPlus kVec x)) +
              l₁ (deriv X (paraPlus kVec x))) +
          l₁ (X (paraPlus kVec x)) * (paraMinus kVec x *
            l₂ (deriv (deriv Z) (paraMinus kVec x)) + l₂ (deriv Z (paraMinus kVec x)))) := by
  have hlX := l₁.contDiff.contDiffAt.comp (paraPlus kVec x) hX
  have hlZ := l₂.contDiff.contDiffAt.comp (paraMinus kVec x) hZ
  obtain ⟨hdX1, hdX2⟩ := clm_deriv_two (l := l₁) hX
  obtain ⟨hdZ1, hdZ2⟩ := clm_deriv_two (l := l₂) hZ
  refine ⟨(hlX.comp x (contDiffAt_paraPlus kVec hx)).mul
    (hlZ.comp x (contDiffAt_paraMinus kVec hx)), ?_⟩
  rw [laplacian_parabolic_real_mul kVec hx hlX hlZ, hdX1, hdX2, hdZ1, hdZ2]; rfl
private lemma laplacian_parabolic_complex_mul (kVec : Vec3) {X Z : ℝ → ℂ} {x : Vec3} (hx : x ≠ 0)
    (hX : ContDiffAt ℝ 2 X (paraPlus kVec x)) (hZ : ContDiffAt ℝ 2 Z (paraMinus kVec x)) :
    Δ (fun y : Vec3 ↦ X (paraPlus kVec y) * Z (paraMinus kVec y)) x = ((2 * ‖kVec‖ / ‖x‖ : ℝ) : ℂ) *
      (Z (paraMinus kVec x) * ((paraPlus kVec x : ℂ) * deriv (deriv X) (paraPlus kVec x) +
        deriv X (paraPlus kVec x)) + X (paraPlus kVec x) * ((paraMinus kVec x : ℂ) *
          deriv (deriv Z) (paraMinus kVec x) + deriv Z (paraMinus kVec x))) := by
  let u₁ := paraPlus kVec; let u₂ := paraMinus kVec; let Ψ := fun y ↦ X (u₁ y) * Z (u₂ y)
  have hΨ : ContDiffAt ℝ 2 Ψ x :=
    (hX.comp x (contDiffAt_paraPlus kVec hx)).mul (hZ.comp x (contDiffAt_paraMinus kVec hx))
  obtain ⟨hrr_cd, hrr⟩ := laplacian_clm_mul kVec reCLM reCLM hx hX hZ
  obtain ⟨hii_cd, hii⟩ := laplacian_clm_mul kVec imCLM imCLM hx hX hZ
  obtain ⟨hri_cd, hri⟩ := laplacian_clm_mul kVec reCLM imCLM hx hX hZ
  obtain ⟨hir_cd, hir⟩ := laplacian_clm_mul kVec imCLM reCLM hx hX hZ
  change Δ Ψ x = _; apply Complex.ext
  · change (reCLM ∘ Δ Ψ) x = _; rw [← ContDiffAt.laplacian_CLM_comp_left hΨ,
      show reCLM ∘ Ψ = (fun y ↦ ((reCLM ∘ X) ∘ u₁) y * ((reCLM ∘ Z) ∘ u₂) y) -
        fun y ↦ ((imCLM ∘ X) ∘ u₁) y * ((imCLM ∘ Z) ∘ u₂) y by ext y; simp [Ψ, mul_re],
      ContDiffAt.laplacian_sub hrr_cd hii_cd, hrr, hii]; simp [mul_re, mul_im]; ring
  · change (imCLM ∘ Δ Ψ) x = _; rw [← ContDiffAt.laplacian_CLM_comp_left hΨ,
      show imCLM ∘ Ψ = (fun y ↦ ((reCLM ∘ X) ∘ u₁) y * ((imCLM ∘ Z) ∘ u₂) y) +
        fun y ↦ ((imCLM ∘ X) ∘ u₁) y * ((reCLM ∘ Z) ∘ u₂) y by ext y; simp [Ψ, mul_im],
      ContDiffAt.laplacian_add hri_cd hir_cd, hri, hir]; simp [mul_re, mul_im]; ring
/-- Parabolic 3D Laplacian of $y \mapsto X(\xi(y))Z(\zeta(y))$ on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem laplacian_parabolic_mul {X Z : ℝ → ℂ} {x : Vec3} (hx : x ≠ 0)
    (hX : ContDiff ℝ 2 X) (hZ : ContDiff ℝ 2 Z) :
    Δ (fun y : Vec3 ↦ X (parabolicXi y) * Z (parabolicZeta y)) x =
      ((4 / (parabolicXi x + parabolicZeta x) : ℝ) : ℂ) * (Z (parabolicZeta x) *
          ((parabolicXi x : ℂ) * deriv (deriv X) (parabolicXi x) + deriv X (parabolicXi x)) +
        X (parabolicXi x) * ((parabolicZeta x : ℂ) * deriv (deriv Z) (parabolicZeta x) +
          deriv Z (parabolicZeta x))) := by
  have hxi (y : Vec3) : paraPlus unitZ y = parabolicXi y := by simp [paraPlus, parabolicXi_def]
  have hzeta (y : Vec3) : paraMinus unitZ y = parabolicZeta y := by
    simp [paraMinus, parabolicZeta_def]
  have hΔ := laplacian_parabolic_complex_mul unitZ hx
    (by rw [hxi x]; exact hX.contDiffAt) (by rw [hzeta x]; exact hZ.contDiffAt)
  simp only [hxi, hzeta, norm_unitZ, mul_one] at hΔ
  rw [hΔ, parabolicXi_add_parabolicZeta]; congr 1; push_cast
  field_simp [norm_ne_zero_iff.mpr hx]; ring
/-- Separation of variables for $(\Delta + k^2 - 2\gamma k / \|x\|)(X(\xi)Z(\zeta))$ with
arbitrary complex separation constant $\alpha \in \mathbb{C}$. -/
theorem parabolic_helmholtz_separation {X Z : ℝ → ℂ} {x : Vec3} (hx : x ≠ 0)
    (hX : ContDiff ℝ 2 X) (hZ : ContDiff ℝ 2 Z) (k γ : ℝ) (α : ℂ) :
    Δ (fun y : Vec3 ↦ X (parabolicXi y) * Z (parabolicZeta y)) x +
      ((k ^ 2 - 2 * γ * k / ‖x‖ : ℝ) : ℂ) * (X (parabolicXi x) * Z (parabolicZeta x)) =
      ((2 / ‖x‖ : ℝ) : ℂ) * (Z (parabolicZeta x) *
          ((parabolicXi x : ℂ) * deriv (deriv X) (parabolicXi x) + deriv X (parabolicXi x) +
            ((k : ℂ) ^ 2 / 4) * (parabolicXi x : ℂ) * X (parabolicXi x) - α * X (parabolicXi x)) +
        X (parabolicXi x) * ((parabolicZeta x : ℂ) * deriv (deriv Z) (parabolicZeta x) +
          deriv Z (parabolicZeta x) + ((k : ℂ) ^ 2 / 4) * (parabolicZeta x : ℂ) *
            Z (parabolicZeta x) - ((k : ℂ) * (γ : ℂ) - α) * Z (parabolicZeta x))) := by
  have hsum : (parabolicXi x : ℂ) + (parabolicZeta x : ℂ) = 2 * (‖x‖ : ℂ) := by
    exact_mod_cast parabolicXi_add_parabolicZeta x
  rw [laplacian_parabolic_mul hx hX hZ, parabolicXi_add_parabolicZeta]; push_cast
  field_simp [ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)]
  rw [show (parabolicXi x : ℂ) = 2 * (‖x‖ : ℂ) - (parabolicZeta x : ℂ) by linear_combination hsum]
  ring
private lemma hasDerivAt_const_mul_ofReal (c : ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c s := by
  simpa [Function.comp_def] using ((hasDerivAt_id (s : ℂ)).const_mul c).comp_ofReal
/-- Gauge transformation $W(t) = e^{-i k t / 2}\widetilde{W}(t)$ to the Kummer operator. -/
theorem parabolic_gauge_ode {Wtilde : ℝ → ℂ} (hW : ContDiff ℝ 2 Wtilde) (k : ℝ) (α : ℂ) (t : ℝ) :
    let W : ℝ → ℂ := fun s ↦ Complex.exp (-I * (k : ℂ) * (s : ℂ) / 2) * Wtilde s
    (t : ℂ) * deriv (deriv W) t + deriv W t + ((k : ℂ) ^ 2 / 4) * (t : ℂ) * W t - α * W t =
      Complex.exp (-I * (k : ℂ) * (t : ℂ) / 2) *
        ((t : ℂ) * deriv (deriv Wtilde) t + (1 - I * (k : ℂ) * (t : ℂ)) * deriv Wtilde t -
          (I * (k : ℂ) / 2 + α) * Wtilde t) := by
  intro W; let c : ℂ := -I * (k : ℂ) / 2; let E : ℝ → ℂ := fun s ↦ Complex.exp (c * (s : ℂ))
  have hW_eq : W = E * Wtilde := by ext (s : ℝ); dsimp only [W, E, c, Pi.mul_apply]; congr 2; ring
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (c * E s) s := fun s ↦ ((Complex.hasDerivAt_exp
    (c * (s : ℂ))).scomp s (hasDerivAt_const_mul_ofReal c s)).congr_deriv (by simp [E, mul_comm])
  have hdWt : ∀ s : ℝ, HasDerivAt Wtilde (deriv Wtilde s) s := fun s ↦
    (hW.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hdW_fun : deriv W = E * ((fun s ↦ c * Wtilde s) + deriv Wtilde) := by
    ext s; rw [hW_eq, ((hE_deriv s).mul (hdWt s)).deriv]; simp [Pi.mul_apply, Pi.add_apply]; ring
  have hd2Wt : HasDerivAt (deriv Wtilde) (deriv (deriv Wtilde) t) t :=
    (((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp t
      (hW.contDiffAt.fderiv_right (by norm_num))).differentiableAt one_ne_zero).hasDerivAt
  have hd2W : deriv (deriv W) t =
      E t * (c ^ 2 * Wtilde t + 2 * c * deriv Wtilde t + deriv (deriv Wtilde) t) := by
    rw [hdW_fun, ((hE_deriv t).mul (((hdWt t).const_mul c).add hd2Wt)).deriv]; simp; ring
  have hc2 : c ^ 2 = -((k : ℂ) ^ 2 / 4) := by
    dsimp only [c]; rw [show (-I * (k : ℂ) / 2) ^ 2 = (I * I) * ((k : ℂ) ^ 2 / 4) by ring,
      Complex.I_mul_I]; ring
  rw [hd2W, congr_fun hdW_fun t, congr_fun hW_eq t, hc2]; simp only [E, c, Pi.mul_apply,
    Pi.add_apply, show -I * (k : ℂ) / 2 * (t : ℂ) = -I * (k : ℂ) * (t : ℂ) / 2 by ring]; ring
/-- Scaled imaginary-argument Kummer ODE satisfied by $t \mapsto {}_1F_1(a, 1; i k t)$. -/
theorem kummerM_imag_scaled_ode (a : ℂ) (k t : ℝ) :
    (t : ℂ) * deriv (deriv (fun s : ℝ ↦ kummerM a 1 (I * (k : ℂ) * (s : ℂ)))) t +
      (1 - I * (k : ℂ) * (t : ℂ)) * deriv (fun s : ℝ ↦ kummerM a 1 (I * (k : ℂ) * (s : ℂ))) t -
      I * (k : ℂ) * a * kummerM a 1 (I * (k : ℂ) * (t : ℂ)) = 0 := by
  let c : ℂ := I * (k : ℂ); let F : ℂ → ℂ := kummerM a 1
  have hF_an : AnalyticOnNhd ℂ F univ := Complex.analyticOnNhd_kummerM a one_add_nat_ne_zero
  have hdF_an : AnalyticOnNhd ℂ (deriv F) univ := by
    rw [funext (Complex.deriv_kummerM a one_add_nat_ne_zero)]
    exact analyticOnNhd_const.mul (Complex.analyticOnNhd_kummerM (a + 1) fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using one_add_nat_ne_zero (n + 1))
  have hd1_fun : deriv (fun s : ℝ ↦ F (c * (s : ℂ))) = fun s : ℝ ↦ c * deriv F (c * (s : ℂ)) :=
    funext fun s ↦ (((hF_an (c * (s : ℂ)) (mem_univ _)).differentiableAt.hasDerivAt.scomp s
      (hasDerivAt_const_mul_ofReal c s)).congr_deriv (by simp [smul_eq_mul])).deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ F (c * (s : ℂ)))) t =
      c ^ 2 * deriv (deriv F) (c * (t : ℂ)) := by
    rw [hd1_fun]; simpa [Function.comp_def, smul_eq_mul, sq, mul_assoc] using
      (((hdF_an (c * (t : ℂ)) (mem_univ _)).differentiableAt.hasDerivAt.scomp t
        (hasDerivAt_const_mul_ofReal c t)).const_mul c).deriv
  change (t : ℂ) * deriv (deriv (fun s : ℝ ↦ F (c * (s : ℂ)))) t +
    (1 - c * (t : ℂ)) * deriv (fun s : ℝ ↦ F (c * (s : ℂ))) t - c * a * F (c * (t : ℂ)) = 0
  rw [hd2, congr_fun hd1_fun t]
  linear_combination c * Complex.kummerM_ode a one_add_nat_ne_zero (c * (t : ℂ))
private lemma contDiff_kummerM_imag_scaled (a : ℂ) (k : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ kummerM a 1 (I * (k : ℂ) * (s : ℂ))) :=
  ((contDiff_kummerM_one a).of_le (by simp)).comp (contDiff_const.mul ofRealCLM.contDiff)
private noncomputable def paraFactor (C α : ℂ) (k s : ℝ) : ℂ :=
  C * Complex.exp (-I * (k : ℂ) * (s : ℂ) / 2) *
    kummerM (1 / 2 - I * α / (k : ℂ)) 1 (I * (k : ℂ) * (s : ℂ))
private lemma contDiff_paraFactor (C α : ℂ) (k : ℝ) : ContDiff ℝ 2 (paraFactor C α k) :=
  (contDiff_const.mul (Complex.contDiff_exp.comp
    ((contDiff_const.mul ofRealCLM.contDiff).div_const 2))).mul (contDiff_kummerM_imag_scaled _ k)
private lemma paraFactor_ode (C₁ α : ℂ) {k : ℝ} (hk : k ≠ 0) (ξ : ℝ) :
    (ξ : ℂ) * deriv (deriv (paraFactor C₁ α k)) ξ + deriv (paraFactor C₁ α k) ξ +
      ((k : ℂ) ^ 2 / 4) * (ξ : ℂ) * paraFactor C₁ α k ξ - α * paraFactor C₁ α k ξ = 0 := by
  let a : ℂ := 1 / 2 - I * α / (k : ℂ)
  let K : ℝ → ℂ := fun s ↦ kummerM a 1 (I * (k : ℂ) * (s : ℂ))
  let Wtilde : ℝ → ℂ := fun s ↦ C₁ * K s
  have hK : ContDiff ℝ 2 K := contDiff_kummerM_imag_scaled a k
  have hX_eq : paraFactor C₁ α k = fun s : ℝ ↦ Complex.exp (-I * (k : ℂ) * (s : ℂ) / 2) *
      Wtilde s := by ext (s : ℝ); dsimp only [paraFactor, Wtilde, K, a]; ring
  rw [hX_eq]; have hgauge := parabolic_gauge_ode (Wtilde := Wtilde) (contDiff_const.mul hK) k α ξ
  dsimp only [Wtilde] at hgauge; rw [hgauge]
  have ha : I * (k : ℂ) / 2 + α = I * (k : ℂ) * a := by
    dsimp only [a]; field_simp [ofReal_ne_zero.mpr hk]
    rw [show I * ((k : ℂ) - I * 2 * α) = I * (k : ℂ) - (I * I) * (2 * α) by ring,
      Complex.I_mul_I]; ring
  have hdK_diff : DifferentiableAt ℝ (deriv K) ξ :=
    (((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp ξ
      (hK.contDiffAt.fderiv_right (by norm_num))).differentiableAt one_ne_zero)
  have hd1 : deriv Wtilde = fun s : ℝ ↦ C₁ * deriv K s :=
    funext fun s ↦ deriv_const_mul C₁ (hK.contDiffAt.differentiableAt (by norm_num))
  rw [show deriv (deriv Wtilde) ξ = C₁ * deriv (deriv K) ξ by
    rw [hd1, (hdK_diff.hasDerivAt.const_mul C₁).deriv], congr_fun hd1 ξ, ha]
  linear_combination Complex.exp (-I * (k : ℂ) * (ξ : ℂ) / 2) * C₁ * kummerM_imag_scaled_ode a k ξ
/-- Explicit Kummer solution $X(\xi)$ of the separated $\xi$-equation for $k \neq 0$. -/
theorem parabolicFactorX_ode (C₁ α : ℂ) {k : ℝ} (hk : k ≠ 0) (ξ : ℝ) :
    let X : ℝ → ℂ := fun s ↦ C₁ * Complex.exp (-I * (k : ℂ) * (s : ℂ) / 2) *
      kummerM (1 / 2 - I * α / (k : ℂ)) 1 (I * (k : ℂ) * (s : ℂ))
    (ξ : ℂ) * deriv (deriv X) ξ + deriv X ξ +
      ((k : ℂ) ^ 2 / 4) * (ξ : ℂ) * X ξ - α * X ξ = 0 := paraFactor_ode C₁ α hk ξ
/-- Explicit Kummer solution $Z(\zeta)$ of the separated $\zeta$-equation for $k \neq 0$. -/
theorem parabolicFactorZ_ode (C₂ α : ℂ) {k : ℝ} (hk : k ≠ 0) (γ ζ : ℝ) :
    let Z : ℝ → ℂ := fun s ↦ C₂ * Complex.exp (-I * (k : ℂ) * (s : ℂ) / 2) *
      kummerM (1 / 2 - I * (γ : ℂ) + I * α / (k : ℂ)) 1 (I * (k : ℂ) * (s : ℂ))
    (ζ : ℂ) * deriv (deriv Z) ζ + deriv Z ζ +
      ((k : ℂ) ^ 2 / 4) * (ζ : ℂ) * Z ζ - ((k : ℂ) * (γ : ℂ) - α) * Z ζ = 0 := by
  have h := parabolicFactorX_ode C₂ ((k : ℂ) * (γ : ℂ) - α) hk ζ; dsimp only at h
  rw [show (1 : ℂ) / 2 - I * ((k : ℂ) * (γ : ℂ) - α) / (k : ℂ) =
    1 / 2 - I * (γ : ℂ) + I * α / (k : ℂ) by field_simp [ofReal_ne_zero.mpr hk]; ring] at h; exact h
/-- Continuity of `generalSeparatedWavefunction C β kVec γ` across all of $\mathbb{R}^3$. -/
theorem continuous_generalSeparatedWavefunction (C β : ℂ) (kVec : Vec3) (γ : ℝ) :
    Continuous (generalSeparatedWavefunction C β kVec γ) := by
  rw [funext (generalSeparatedWavefunction_def C β kVec γ)]
  have := (innerSL ℝ kVec).continuous; have := (contDiff_kummerM_one β).continuous
  have := (contDiff_kummerM_one (1 - β - I * (γ : ℂ))).continuous; fun_prop
/-- Coulomb Helmholtz PDE satisfied by `generalSeparatedWavefunction C β kVec γ` for $x \neq 0$. -/
theorem generalSeparatedWavefunction_helmholtz (C β : ℂ) (kVec : Vec3) (γ : ℝ)
    {x : Vec3} (hx : x ≠ 0) :
    Δ (generalSeparatedWavefunction C β kVec γ) x +
      ((‖kVec‖ ^ 2 - 2 * γ * ‖kVec‖ / ‖x‖ : ℝ) : ℂ) *
        generalSeparatedWavefunction C β kVec γ x = 0 := by
  let α₀ : ℂ := I * (β - 1 / 2)
  have ha₁ : (1 : ℂ) / 2 - I * α₀ / ((1 : ℝ) : ℂ) = β := by
    dsimp only [α₀]; push_cast; rw [div_one,
      show I * (I * (β - 1 / 2)) = (I * I) * (β - 1 / 2) by ring, Complex.I_mul_I]; ring
  have ha₂ : (1 : ℂ) / 2 - I * ((γ : ℂ) - α₀) / ((1 : ℝ) : ℂ) = 1 - β - I * (γ : ℂ) := by
    push_cast at ha₁ ⊢; linear_combination -ha₁
  have hprod : generalSeparatedWavefunction C β kVec γ = fun y : Vec3 ↦
      paraFactor C α₀ 1 (paraPlus kVec y) * paraFactor 1 ((γ : ℂ) - α₀) 1 (paraMinus kVec y) := by
    ext y; rw [generalSeparatedWavefunction_def]; dsimp only [paraFactor]; rw [ha₁, ha₂]
    have hexp : Complex.exp (-I * ((1 : ℝ) : ℂ) * (paraPlus kVec y : ℂ) / 2) *
        Complex.exp (-I * ((1 : ℝ) : ℂ) * (paraMinus kVec y : ℂ) / 2) =
        Complex.exp (-I * ((‖kVec‖ * ‖y‖ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    push_cast at hexp ⊢; simp only [one_mul, mul_one, ← hexp]; ring
  have hodeX := paraFactor_ode C α₀ (k := 1) one_ne_zero (paraPlus kVec x)
  have hodeZ := paraFactor_ode 1 ((γ : ℂ) - α₀) (k := 1) one_ne_zero (paraMinus kVec x)
  rw [hprod, laplacian_parabolic_complex_mul kVec hx (contDiff_paraFactor C α₀ 1).contDiffAt
    (contDiff_paraFactor 1 ((γ : ℂ) - α₀) 1).contDiffAt]
  change _ + ((‖kVec‖ ^ 2 - 2 * γ * ‖kVec‖ / ‖x‖ : ℝ) : ℂ) *
    (paraFactor C α₀ 1 (paraPlus kVec x) * paraFactor 1 ((γ : ℂ) - α₀) 1 (paraMinus kVec x)) = 0
  push_cast at hodeX hodeZ ⊢; field_simp [ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)]
  linear_combination 2 * (‖kVec‖ : ℂ) * paraFactor 1 ((γ : ℂ) - α₀) 1 (paraMinus kVec x) * hodeX +
    2 * (‖kVec‖ : ℂ) * paraFactor C α₀ 1 (paraPlus kVec x) * hodeZ
/-! ### 2. Free-Limit Boundedness, Plane-Wave Matching, and Exact Solution -/
private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (I * (r : ℂ)).re = 0 by simp, Real.exp_zero]
private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (-I * (r : ℂ)).re = 0 by simp, Real.exp_zero]
private lemma eq_of_hasDerivWithinAt {f : ℝ → ℂ} {a b : ℂ} {s : Set ℝ} {x : ℝ}
    (hs : UniqueDiffWithinAt ℝ s x) (ha : HasDerivWithinAt f a s x)
    (hb : HasDerivWithinAt f b s x) : a = b := by
  simpa using congr_arg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) (hs.eq ha.hasFDerivWithinAt hb.hasFDerivWithinAt)
private lemma generalSeparatedWavefunction_zero_pos_ray (C β : ℂ) {kVec : Vec3} (hk : kVec ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) :
    let x : Vec3 := (u / (2 * ‖kVec‖ ^ 2)) • kVec
    generalSeparatedWavefunction C β kVec 0 x = C * Complex.exp (-I * ((u / 2 : ℝ) : ℂ)) *
      kummerM β 1 (I * (u : ℂ)) ∧ inner ℝ kVec x = u / 2 := by
  intro x; have hkn2 : 0 < 2 * ‖kVec‖ ^ 2 := by positivity [norm_pos_iff.mpr hk]
  have hx_prod : ‖kVec‖ * ‖x‖ = u / 2 := by
    simp only [x, norm_smul, Real.norm_of_nonneg (div_nonneg hu hkn2.le)]; field_simp [hkn2.ne']
  have hx_in : inner ℝ kVec x = u / 2 := by
    simp only [x, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hkn2.ne']
  refine ⟨?_, hx_in⟩
  rw [generalSeparatedWavefunction_def, hx_prod, hx_in, show u / 2 + u / 2 = u by ring,
    sub_self, ofReal_zero, mul_zero, Complex.kummerM_zero_right, mul_one]
/-- Free-limit ($\gamma = 0$) global boundedness criterion $0 \le \mathrm{Re}(\beta) \le 1$. -/
theorem isBounded_range_generalSeparatedWavefunction_zero_iff {C β : ℂ} {kVec : Vec3}
    (hC : C ≠ 0) (hk : kVec ≠ 0) :
    Bornology.IsBounded (range (generalSeparatedWavefunction C β kVec 0)) ↔
      0 ≤ β.re ∧ β.re ≤ 1 := by
  refine ⟨fun hbd ↦ ?_, fun ⟨hβ0, hβ1⟩ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := (isBounded_iff_subset_closedBall 0).mp hbd
    refine (Complex.isBounded_kummerM_one_mul_I_Ici_iff β).mp
      ((isBounded_iff_subset_closedBall 0).mpr ⟨B / ‖C‖, fun w ⟨u, (hu : 0 ≤ u), hwu⟩ ↦ ?_⟩)
    subst hwu; obtain ⟨hval, _⟩ := generalSeparatedWavefunction_zero_pos_ray C β hk hu
    have hBx := hB ⟨(u / (2 * ‖kVec‖ ^ 2)) • kVec, rfl⟩
    rw [mem_closedBall, dist_zero_right, hval, norm_mul, norm_mul, norm_exp_neg_I_mul_ofReal,
      mul_one] at hBx
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ (norm_pos_iff.mpr hC), mul_comm]; exact hBx
  · obtain ⟨M₁, hM₁⟩ := (isBounded_iff_subset_closedBall 0).mp
      (Complex.isBounded_kummerM_one_mul_I_Ici hβ0 hβ1)
    obtain ⟨M₂, hM₂⟩ := (isBounded_iff_subset_closedBall 0).mp
      (Complex.isBounded_kummerM_one_mul_I_Ici (a := 1 - β) (by simp; linarith) (by simp; linarith))
    have hM₁0 : 0 ≤ M₁ := by
      have h0 := hM₁ ⟨0, le_rfl, rfl⟩
      rw [mem_closedBall, dist_zero_right] at h0; exact (norm_nonneg _).trans h0
    refine (isBounded_iff_subset_closedBall 0).mpr ⟨‖C‖ * M₁ * M₂, fun w ⟨x, hwx⟩ ↦ ?_⟩; subst hwx
    have hp_nn : 0 ≤ paraPlus kVec x := by
      rw [paraPlus]; linarith [(abs_le.mp (abs_real_inner_le_norm kVec x)).1]
    have hm_nn : 0 ≤ paraMinus kVec x := by
      rw [paraMinus]; linarith [(abs_le.mp (abs_real_inner_le_norm kVec x)).2]
    have hb₁ := hM₁ ⟨paraPlus kVec x, hp_nn, rfl⟩; have hb₂ := hM₂ ⟨paraMinus kVec x, hm_nn, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hb₁ hb₂ ⊢
    rw [generalSeparatedWavefunction_def, ofReal_zero, mul_zero, sub_zero, norm_mul, norm_mul,
      norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (norm_nonneg C)) hb₂ (norm_nonneg _)
      (mul_nonneg (norm_nonneg C) hM₁0)
/-- Free-limit ($\gamma = 0$) plane-wave matching uniqueness: $\psi = C e^{i\langle\mathbf{k}, x
\rangle}$ everywhere iff $\beta = 1$. -/
theorem generalSeparatedWavefunction_zero_eq_planeWave_iff {C β : ℂ} {kVec : Vec3}
    (hC : C ≠ 0) (hk : kVec ≠ 0) :
    (∀ x : Vec3, generalSeparatedWavefunction C β kVec 0 x =
      C * Complex.exp (I * (inner ℝ kVec x : ℂ))) ↔ β = 1 := by
  refine ⟨fun hpw ↦ ?_, fun hβ x ↦ ?_⟩
  · have hray : ∀ u : ℝ, 0 ≤ u → kummerM β 1 (I * (u : ℂ)) = Complex.exp (I * (u : ℂ)) := by
      intro u hu; obtain ⟨hval, hin⟩ := generalSeparatedWavefunction_zero_pos_ray C β hk hu
      have hx_eq := hpw ((u / (2 * ‖kVec‖ ^ 2)) • kVec); rw [hval, hin] at hx_eq
      have hmul := congr_arg (· * Complex.exp (I * ((u / 2 : ℝ) : ℂ))) hx_eq
      have hexp1 : Complex.exp (-I * ((u / 2 : ℝ) : ℂ)) * Complex.exp (I * ((u / 2 : ℝ) : ℂ)) =
          1 := by rw [← Complex.exp_add]; simp
      have hexp2 : Complex.exp (I * ((u / 2 : ℝ) : ℂ)) * Complex.exp (I * ((u / 2 : ℝ) : ℂ)) =
          Complex.exp (I * (u : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
      refine mul_left_cancel₀ hC ?_
      linear_combination hmul - C * kummerM β 1 (I * (u : ℂ)) * hexp1 + C * hexp2
    have hlin := hasDerivAt_const_mul_ofReal I 0
    have hdK : HasDerivWithinAt (fun u : ℝ ↦ kummerM β 1 (I * (u : ℂ))) (I * β) (Ici 0) 0 := by
      simpa [Function.comp_def, smul_eq_mul] using ((Complex.hasDerivAt_kummerM β
        one_add_nat_ne_zero (I * ((0 : ℝ) : ℂ))).scomp (0 : ℝ) hlin).hasDerivWithinAt
    have hdE : HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (I * (u : ℂ))) I (Ici 0) 0 := by
      simpa [Function.comp_def, smul_eq_mul] using
        ((Complex.hasDerivAt_exp (I * ((0 : ℝ) : ℂ))).scomp (0 : ℝ) hlin).hasDerivWithinAt
    have hIβ := eq_of_hasDerivWithinAt (uniqueDiffWithinAt_Ici 0) hdK
      (hdE.congr (fun u hu ↦ hray u hu) (hray 0 le_rfl))
    exact mul_left_cancel₀ Complex.I_ne_zero (by simpa using hIβ)
  · subst hβ; rw [generalSeparatedWavefunction_def, ofReal_zero, mul_zero, sub_zero, sub_self,
      Complex.kummerM_one_one, Complex.kummerM_zero_left, mul_one, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
/-- Reduction of `generalSeparatedWavefunction` at $\beta = 1$ to `exactWavefunction`. -/
theorem generalSeparatedWavefunction_one_eq_exactWavefunction (kVec : Vec3) (γ : ℝ) (x : Vec3) :
    generalSeparatedWavefunction (exactNormConst γ) 1 kVec γ x = exactWavefunction kVec γ x := by
  rw [generalSeparatedWavefunction_def, exactWavefunction_def, sub_self, zero_sub,
    Complex.kummerM_one_one, show -(I * (γ : ℂ)) = -I * (γ : ℂ) by ring]
  have hexp : Complex.exp (-I * ((‖kVec‖ * ‖x‖ : ℝ) : ℂ)) *
      Complex.exp (I * (paraPlus kVec x : ℂ)) = Complex.exp (I * (inner ℝ kVec x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination exactNormConst γ * kummerM (-I * (γ : ℂ)) 1 (I * (paraMinus kVec x : ℂ)) * hexp
/-- Nonvanishing of $e^{-\pi\gamma/2}\Gamma(1 + i\gamma)$ for all $\gamma \in \mathbb{R}$. -/
theorem exactNormConst_ne_zero (γ : ℝ) : exactNormConst γ ≠ 0 := by
  rw [exactNormConst_def]; exact mul_ne_zero (Complex.exp_ne_zero _)
    (by simpa using Gamma_nat_add_one_add_I_mul_ne_zero 0 γ)
/-- Continuity of `exactWavefunction kVec γ` across all of $\mathbb{R}^3$. -/
theorem continuous_exactWavefunction (kVec : Vec3) (γ : ℝ) :
    Continuous (exactWavefunction kVec γ) := by
  rw [← funext (generalSeparatedWavefunction_one_eq_exactWavefunction kVec γ)]
  exact continuous_generalSeparatedWavefunction (exactNormConst γ) 1 kVec γ
/-- Smoothness (`ContDiffOn ℝ ∞`) of `exactWavefunction kVec γ` on $\{0\}^c$. -/
theorem contDiffOn_exactWavefunction (kVec : Vec3) (γ : ℝ) :
    ContDiffOn ℝ ∞ (exactWavefunction kVec γ) ({0}ᶜ : Set Vec3) := by
  intro x (hx : x ≠ 0); refine ContDiffAt.contDiffWithinAt ?_
  rw [funext (exactWavefunction_def kVec γ)]
  have hnorm : ContDiffAt ℝ ∞ (fun y : Vec3 ↦ ‖y‖) x := ContDiffAt.norm ℝ contDiffAt_id hx
  have hinner : ContDiffAt ℝ ∞ (fun y : Vec3 ↦ inner ℝ kVec y) x :=
    (innerSL ℝ kVec).contDiff.contDiffAt
  exact ((Complex.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul
    (ofRealCLM.contDiff.contDiffAt.comp x hinner))).mul contDiffAt_const).mul
    ((contDiff_kummerM_one _).contDiffAt.comp x (contDiffAt_const.mul
      (ofRealCLM.contDiff.contDiffAt.comp x ((contDiffAt_const.mul hnorm).sub hinner))))
/-- Exact Coulomb Helmholtz PDE satisfied by `exactWavefunction kVec γ` at every $x \neq 0$. -/
theorem exactWavefunction_helmholtz (kVec : Vec3) (γ : ℝ) {x : Vec3} (hx : x ≠ 0) :
    Δ (exactWavefunction kVec γ) x +
      ((‖kVec‖ ^ 2 - 2 * γ * ‖kVec‖ / ‖x‖ : ℝ) : ℂ) * exactWavefunction kVec γ x = 0 := by
  rw [← funext (generalSeparatedWavefunction_one_eq_exactWavefunction kVec γ)]
  exact generalSeparatedWavefunction_helmholtz (exactNormConst γ) 1 kVec γ hx
/-- Kato cusp non-differentiability of `exactWavefunction kVec γ` at $x = 0$ ($\mathbf{k}, \gamma
\neq 0$). -/
theorem not_differentiableAt_exactWavefunction_zero {kVec : Vec3} {γ : ℝ}
    (hk : kVec ≠ 0) (hγ : γ ≠ 0) :
    ¬ DifferentiableAt ℝ (exactWavefunction kVec γ) 0 := by
  intro hdiff; let q : ℝ := ‖kVec‖ ^ 2
  let f : ℝ → ℂ := fun t ↦
    Complex.exp (-I * ((t * q : ℝ) : ℂ)) * exactWavefunction kVec γ (t • kVec)
  have hf_diff : DifferentiableAt ℝ f 0 :=
    (by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ Complex.exp (-I * ((t * q : ℝ) : ℂ))) 0).mul
      ((by simpa using hdiff : DifferentiableAt ℝ (exactWavefunction kVec γ)
        ((0 : ℝ) • kVec)).hasFDerivAt.comp_hasDerivAt 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const kVec)).differentiableAt
  have hf_pos : ∀ t ∈ Ici (0 : ℝ), f t = exactNormConst γ := fun t (ht : 0 ≤ t) ↦ by
    dsimp only [f, q]; rw [exactWavefunction_def, norm_smul, Real.norm_of_nonneg ht,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖kVec‖ * (t * ‖kVec‖) - t * ‖kVec‖ ^ 2 = 0 by ring, ofReal_zero, mul_zero,
      Complex.kummerM_zero_right, mul_one, ← mul_assoc, ← Complex.exp_add]; simp
  have hf_neg : ∀ t ∈ Iic (0 : ℝ),
      f t = exactNormConst γ * kummerM (-I * (γ : ℂ)) 1 ((-2 * I * (q : ℂ)) * (t : ℂ)) :=
    fun t (ht : t ≤ 0) ↦ by
      dsimp only [f, q]; rw [exactWavefunction_def, norm_smul, Real.norm_eq_abs, abs_of_nonpos ht,
        real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc, ← mul_assoc,
        ← Complex.exp_add, show -I * ((t * ‖kVec‖ ^ 2 : ℝ) : ℂ) +
          I * ((t * ‖kVec‖ ^ 2 : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
      congr 2; push_cast; ring
  have hkummer_d : HasDerivAt (fun t : ℝ ↦ kummerM (-I * (γ : ℂ)) 1 ((-2 * I * (q : ℂ)) * (t : ℂ)))
      (-2 * (γ : ℂ) * (q : ℂ)) 0 := by
    refine ((Complex.hasDerivAt_kummerM (-I * (γ : ℂ)) one_add_nat_ne_zero
      ((-2 * I * (q : ℂ)) * ((0 : ℝ) : ℂ))).scomp (0 : ℝ)
      (hasDerivAt_const_mul_ofReal (-2 * I * (q : ℂ)) 0)).congr_deriv ?_
    simp only [neg_mul, div_one, ofReal_zero, mul_zero, Complex.kummerM_zero_right, mul_one,
      smul_eq_mul, mul_neg, neg_neg]
    rw [show 2 * I * (q : ℂ) * (I * (γ : ℂ)) = 2 * (I * I) * (γ : ℂ) * (q : ℂ) by ring,
      Complex.I_mul_I]; ring
  have heq1 := eq_of_hasDerivWithinAt (uniqueDiffWithinAt_Ici 0) hf_diff.hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const 0 (Ici 0) (exactNormConst γ)).congr hf_pos (hf_pos 0 le_rfl))
  have heq2 := eq_of_hasDerivWithinAt (uniqueDiffWithinAt_Iic 0) hf_diff.hasDerivAt.hasDerivWithinAt
    (((hkummer_d.const_mul (exactNormConst γ)).hasDerivWithinAt (s := Iic 0)).congr
      hf_neg (hf_neg 0 le_rfl))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hγ))
    (ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)))) (exactNormConst_ne_zero γ)
    (by linear_combination heq2 - heq1)
/-- At $\gamma = 0$, `exactWavefunction kVec 0` reduces to $e^{i\langle \mathbf{k}, x\rangle}$. -/
@[simp] theorem exactWavefunction_zero_gamma (kVec : Vec3) (x : Vec3) :
    exactWavefunction kVec 0 x = Complex.exp (I * (inner ℝ kVec x : ℂ)) := by
  simp [exactWavefunction_def]
/-- At $\gamma = 0$ along $k\mathbf{e}_z$, `exactWavefunction` is `incidentPlaneWave3D k`. -/
theorem exactWavefunction_unitZ_zero_gamma (k : ℝ) (x : Vec3) :
    exactWavefunction (k • unitZ) 0 x = incidentPlaneWave3D k x := by
  simp [incidentPlaneWave3D_def, real_inner_smul_left]
/-- Spherical form of `exactWavefunction (k • unitZ) γ x` ($k \ge 0$, $x_3 = \|x\|\cos\theta$). -/
theorem exactWavefunction_eq_spherical {k : ℝ} (hk : 0 ≤ k) (γ : ℝ) {x : Vec3} {θ : ℝ}
    (hx2 : x 2 = ‖x‖ * Real.cos θ) :
    exactWavefunction (k • unitZ) γ x = exactWavefunctionSpherical γ (k * ‖x‖) θ := by
  rw [exactWavefunction_def, exactWavefunctionSpherical_def, angularVar_def, norm_smul,
    Real.norm_of_nonneg hk, norm_unitZ, mul_one, real_inner_smul_left, inner_unitZ_left, hx2,
    show k * ‖x‖ * (1 - (1 - Real.cos θ)) = k * (‖x‖ * Real.cos θ) by ring,
    show k * ‖x‖ - k * (‖x‖ * Real.cos θ) = k * ‖x‖ * (1 - Real.cos θ) by ring]
/-! ### 3. Small-Angle Expansion and Forward Paraboloid Regime -/
private lemma isBigO_kummerM_imag_sub_partialSum (γ : ℝ) (N : ℕ) :
    (fun u : ℝ ↦ kummerM (-I * (γ : ℂ)) 1 (I * (u : ℂ)) - ∑ k ∈ Finset.range N,
      (ascPochhammer ℂ k).eval (-I * (γ : ℂ)) / ((ascPochhammer ℂ k).eval 1 * (k ! : ℂ)) *
        (I * (u : ℂ)) ^ k) =O[𝓝 0] fun u : ℝ ↦ u ^ N := by
  let a : ℂ := -I * (γ : ℂ)
  let c : ℕ → ℂ := fun n ↦ (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval 1 * (n ! : ℂ))
  have hc_tendsto : Tendsto (fun n : ℕ ↦ ‖c n * (2 : ℂ) ^ n‖) atTop (𝓝 0) := tendsto_norm_zero.comp
    (Complex.hasSum_kummerM a one_add_nat_ne_zero 2).summable.tendsto_atTop_zero
  have hc_summable : Summable (fun n : ℕ ↦ ‖c n‖) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
      summable_geometric_two ?_
    filter_upwards [hc_tendsto.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [norm_mul, norm_pow, Complex.norm_ofNat] at hn; rw [Real.norm_of_nonneg (norm_nonneg _),
      div_pow, one_pow, le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)]; exact hn.le
  have htail_sum : Summable (fun m : ℕ ↦ ‖c (m + N)‖) :=
    hc_summable.comp_injective (add_left_injective N)
  refine IsBigO.of_bound (∑' m : ℕ, ‖c (m + N)‖) ?_
  filter_upwards [ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
  let z : ℂ := I * (u : ℂ); have hz_norm : ‖z‖ = |u| := by simp [z]
  have hrem_sum : HasSum (fun m : ℕ ↦ c (m + N) * z ^ (m + N))
      (kummerM a 1 z - ∑ k ∈ Finset.range N, c k * z ^ k) :=
    (hasSum_nat_add_iff' (f := fun k : ℕ ↦ c k * z ^ k) N).mpr
      (Complex.hasSum_kummerM a one_add_nat_ne_zero z)
  have hterm_le : ∀ m : ℕ, ‖c (m + N) * z ^ (m + N)‖ ≤ ‖c (m + N)‖ * |u| ^ N := fun m ↦ by
    rw [norm_mul, norm_pow, hz_norm, add_comm m N, pow_add, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (n := m) (abs_nonneg u) hu.le)
  have hdom := (htail_sum.mul_right (|u| ^ N)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  change ‖kummerM a 1 z - ∑ k ∈ Finset.range N, c k * z ^ k‖ ≤ _; rw [← hrem_sum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hdom).trans ((hdom.tsum_le_tsum hterm_le
    (htail_sum.mul_right _)).trans_eq (by rw [tsum_mul_right, Real.norm_eq_abs, abs_pow]))
/-- Quadratic Taylor expansion ${}_1F_1(-i\gamma, 1; iu) = 1 + \gamma u + \frac{\gamma u^2}{4}
(i + \gamma) + \mathcal{O}(u^3)$ as $u \to 0$. -/
theorem isBigO_kummerM_imag_sub_quadratic (γ : ℝ) :
    (fun u : ℝ ↦ kummerM (-I * (γ : ℂ)) 1 (I * (u : ℂ)) -
      (1 + ((γ * u : ℝ) : ℂ) + (((γ : ℂ) * (u : ℂ) ^ 2 / 4) * (I + (γ : ℂ)))))
      =O[𝓝 0] fun u : ℝ ↦ u ^ 3 := by
  refine (isBigO_kummerM_imag_sub_partialSum γ 3).congr'
    (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [Finset.sum_range_succ (n := 2), Finset.sum_range_succ (n := 1),
    Finset.sum_range_one]
  simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one, pow_zero, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, pow_one,
    ascPochhammer_succ_eval, Nat.factorial_two, Nat.cast_ofNat]; push_cast; congr 1
  rw [show (-I * (γ : ℂ)) * (I * (u : ℂ)) = -(I * I) * (γ : ℂ) * (u : ℂ) by ring,
    show (-I * (γ : ℂ) * (-I * (γ : ℂ) + 1) / (1 * (1 + 1) * 2)) * (I * (u : ℂ)) ^ 2 =
      ((I * I) * (γ : ℂ) * ((I * I) * (γ : ℂ) - I) / 4) * (u : ℂ) ^ 2 by ring,
    Complex.I_mul_I]; ring
/-- Exact forward evaluation $\psi(\rho, 0) = e^{i\rho} e^{-\pi\gamma/2}\Gamma(1 + i\gamma)$. -/
@[simp] theorem exactWavefunctionSpherical_zero_angle (γ ρ : ℝ) :
    exactWavefunctionSpherical γ ρ 0 = Complex.exp (I * (ρ : ℂ)) * exactNormConst γ := by
  simp [exactWavefunctionSpherical_def]
/-- Forward-axis evaluation of `exactWavefunction (k • unitZ) γ` on $x_1 = x_2 = 0, x_3 \ge 0$. -/
theorem exactWavefunction_forward_axis {k : ℝ} (hk : 0 ≤ k) (γ : ℝ) {x : Vec3}
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) (hx2 : 0 ≤ x 2) :
    exactWavefunction (k • unitZ) γ x = incidentPlaneWave3D k x * exactNormConst γ := by
  have hx_norm : ‖x‖ = x 2 := by
    have hsq := norm_sq_eq_cylindricalRadius_sq_add x
    rw [sq_cylindricalRadius, hx0, hx1] at hsq; nlinarith [norm_nonneg x]
  rw [exactWavefunction_def, incidentPlaneWave3D_def, norm_smul, Real.norm_of_nonneg hk,
    norm_unitZ, mul_one, real_inner_smul_left, inner_unitZ_left, hx_norm, sub_self, ofReal_zero,
    mul_zero, Complex.kummerM_zero_right, mul_one]
/-- Small-$s$ approximation error $\mathcal{O}(s(\theta)^2)$ for `exactWavefunctionSpherical`. -/
theorem isBigO_exactWavefunctionSpherical_sub_linear_angularVar (γ ρ : ℝ) :
    (fun θ : ℝ ↦ exactWavefunctionSpherical γ ρ θ -
      Complex.exp (I * ((ρ * (1 - angularVar θ) : ℝ) : ℂ)) * exactNormConst γ *
        (1 + ((γ * ρ * angularVar θ : ℝ) : ℂ))) =O[𝓝 0] fun θ : ℝ ↦ angularVar θ ^ 2 := by
  have h1' : (fun u : ℝ ↦ kummerM (-I * (γ : ℂ)) 1 (I * (u : ℂ)) - (1 + ((γ * u : ℝ) : ℂ)))
      =O[𝓝 0] fun u : ℝ ↦ u ^ 2 := by
    refine (isBigO_kummerM_imag_sub_partialSum γ 2).congr' (Eventually.of_forall fun u ↦ ?_)
      EventuallyEq.rfl
    dsimp only; rw [Finset.sum_range_succ (n := 1), Finset.sum_range_one]
    simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one, pow_zero, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, pow_one,
      ofReal_mul]; congr 1
    rw [show (-I * (γ : ℂ)) * (I * (u : ℂ)) = -(I * I) * ((γ : ℂ) * (u : ℂ)) by ring,
      Complex.I_mul_I]; ring
  have hcont : Continuous (fun θ : ℝ ↦ ρ * angularVar θ) := by rw [funext angularVar_def]; fun_prop
  obtain ⟨C, hC⟩ := (h1'.comp_tendsto (by simpa using hcont.tendsto 0 :
    Tendsto (fun θ : ℝ ↦ ρ * angularVar θ) (𝓝 0) (𝓝 0))).bound
  refine IsBigO.of_bound (‖exactNormConst γ‖ * C * ρ ^ 2) ?_
  filter_upwards [hC] with θ hθ; dsimp only [Function.comp_apply] at hθ
  rw [exactWavefunctionSpherical_def, ← mul_sub, norm_mul, norm_mul, norm_exp_I_mul_ofReal,
    one_mul, show γ * ρ * angularVar θ = γ * (ρ * angularVar θ) by ring, Real.norm_eq_abs, abs_sq]
  rw [Real.norm_eq_abs, abs_sq] at hθ
  exact (mul_le_mul_of_nonneg_left hθ (norm_nonneg _)).trans_eq (by ring)
/-- Small-angle approximation error $\mathcal{O}(\theta^4)$ for `exactWavefunctionSpherical`. -/
theorem isBigO_exactWavefunctionSpherical_sub_linear (γ ρ : ℝ) :
    (fun θ : ℝ ↦ exactWavefunctionSpherical γ ρ θ -
      Complex.exp (I * ((ρ * (1 - angularVar θ) : ℝ) : ℂ)) * exactNormConst γ *
        (1 + ((γ * ρ * angularVar θ : ℝ) : ℂ))) =O[𝓝 0] fun θ : ℝ ↦ θ ^ 4 := by
  refine (isBigO_exactWavefunctionSpherical_sub_linear_angularVar γ ρ).trans
    (IsBigO.of_bound (1 / 4 : ℝ) (Eventually.of_forall fun θ ↦ ?_))
  have hs_le : angularVar θ ≤ θ ^ 2 / 2 := by
    rw [angularVar_eq_two_mul_sin_sq]
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs, ← sq_abs (θ / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    linarith
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  linarith [pow_le_pow_left₀ (angularVar_nonneg θ) hs_le 2]
/-- For $\cos\theta \neq 1$ and $k > 0$, $(k r)s(\theta)$ exceeds any bound $M$ at large $r$. -/
theorem exists_radius_lt_rho_mul_angularVar {θ k : ℝ} (hθ : Real.cos θ ≠ 1) (hk : 0 < k)
    (M : ℝ) : ∃ r > 0, M < (k * r) * angularVar θ := by
  have hks : 0 < k * angularVar θ := mul_pos hk (angularVar_pos_of_cos_ne_one hθ)
  refine ⟨max 1 ((M + 1) / (k * angularVar θ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (le_max_right 1 ((M + 1) / (k * angularVar θ))) hks.le
  rw [div_mul_cancel₀ _ hks.ne'] at hmul; linarith
private lemma parabolic_rhs_pos {k x₀ x₁ x₂ : ℝ} (hk : 0 < k)
    (h : (1 / 2) * k ^ 2 * (x₀ ^ 2 + x₁ ^ 2) ≤ k * (x₂ + 1 / (2 * k))) : 0 < x₂ + 1 / k := by
  have h1 : 0 ≤ x₂ + 1 / (2 * k) := nonneg_of_mul_nonneg_right
    ((show 0 ≤ (1 / 2) * k ^ 2 * (x₀ ^ 2 + x₁ ^ 2) by positivity).trans h) hk
  linarith [show 0 < 1 / (2 * k) by positivity,
    show x₂ + 1 / k = (x₂ + 1 / (2 * k)) + 1 / (2 * k) by field_simp [hk.ne']; ring]
private lemma paraboloid_sq_sub {k : ℝ} (hk : k ≠ 0) (x : Vec3) :
    (x 2 + 1 / k) ^ 2 - ‖x‖ ^ 2 =
      (2 / k ^ 2) * (k * (x 2 + 1 / (2 * k)) - (1 / 2) * k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) := by
  rw [norm_sq_eq_cylindricalRadius_sq_add, sq_cylindricalRadius]; field_simp [hk]; ring
/-- Cartesian equation of the transition paraboloid $k(\|x\| - x_3) = 1$ ($k > 0$). -/
theorem paraboloid_boundary_iff {k : ℝ} (hk : 0 < k) (x : Vec3) :
    k * (‖x‖ - x 2) = 1 ↔ k * (x 2 + 1 / (2 * k)) = (1 / 2) * k ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr : ‖x‖ = x 2 + 1 / k := by field_simp [hk.ne'] at h ⊢; linarith
    have h0 := paraboloid_sq_sub hk.ne' x; rw [← hr, sub_self] at h0
    rcases mul_eq_zero.mp h0.symm with hc | hsub
    · exfalso; linarith [show 0 < 2 / k ^ 2 by positivity]
    · linarith
  · have hz_pos := parabolic_rhs_pos hk h.symm.le
    have h0 := paraboloid_sq_sub hk.ne' x; rw [h, sub_self, mul_zero] at h0
    have hr : ‖x‖ = x 2 + 1 / k := by nlinarith [norm_nonneg x]
    rw [hr]; field_simp [hk.ne']; ring
/-- Cartesian characterization of the paraboloid interior $k(\|x\| - x_3) \le 1$ ($k > 0$). -/
theorem paraboloid_interior_iff {k : ℝ} (hk : 0 < k) (x : Vec3) :
    k * (‖x‖ - x 2) ≤ 1 ↔ (1 / 2) * k ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ k * (x 2 + 1 / (2 * k)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg x)
      (show ‖x‖ ≤ x 2 + 1 / k by linarith [(le_div_iff₀' hk).mpr h]) 2
    have h0 : 0 ≤ (2 / k ^ 2) *
        (k * (x 2 + 1 / (2 * k)) - (1 / 2) * k ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) := by
      linarith [paraboloid_sq_sub hk.ne' x]
    linarith [nonneg_of_mul_nonneg_right h0 (show 0 < 2 / k ^ 2 by positivity)]
  · have hz_pos := parabolic_rhs_pos hk h
    have h0 : 0 ≤ (x 2 + 1 / k) ^ 2 - ‖x‖ ^ 2 := by
      rw [paraboloid_sq_sub hk.ne']; exact mul_nonneg (by positivity) (by linarith)
    have hr : ‖x‖ ≤ x 2 + 1 / k := by nlinarith [norm_nonneg x]
    exact (le_div_iff₀' hk).mp (by linarith)
/-- Squared modulus $|e^{-\pi\gamma/2}\Gamma(1 + i\gamma)|^2 = \frac{2\pi\gamma}{e^{2\pi\gamma}-1}$
for $\gamma \neq 0$. -/
theorem norm_exactNormConst_sq {γ : ℝ} (hγ : γ ≠ 0) :
    ‖exactNormConst γ‖ ^ 2 = 2 * π * γ / (Real.exp (2 * π * γ) - 1) := by
  rw [exactNormConst_def, norm_mul, mul_pow]
  have hexp_norm : ‖Complex.exp (-(π * (γ : ℂ) / 2))‖ ^ 2 = Real.exp (-(π * γ)) := by
    rw [Complex.norm_exp, show (-(π * (γ : ℂ) / 2)).re = -(π * γ / 2) by simp, sq, ← Real.exp_add]
    congr 1; ring
  have hG_sq : ((‖Complex.Gamma (1 + I * (γ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ((π * γ / Real.sinh (π * γ) : ℝ) : ℂ) := by
    rw [← normSq_eq_norm_sq, ← mul_conj, ← Complex.Gamma_conj,
      show starRingEnd ℂ (1 + I * (γ : ℂ)) = 1 - I * (γ : ℂ) by simp [sub_eq_add_neg],
      show (1 : ℂ) + I * (γ : ℂ) = I * (γ : ℂ) + 1 by ring,
      Complex.Gamma_add_one _ (mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr hγ)), mul_assoc,
      Complex.Gamma_mul_Gamma_one_sub,
      show (π : ℂ) * (I * (γ : ℂ)) = ((π * γ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sin_mul_I, ← ofReal_sinh]; push_cast; field_simp [Complex.I_ne_zero]
  have hexp_ne : Real.exp (2 * π * γ) - 1 ≠ 0 := sub_ne_zero.mpr (by
    rw [← Real.exp_zero]
    exact Real.exp_injective.ne (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hγ))
  rw [hexp_norm, ofReal_injective hG_sq, Real.sinh_eq, Real.exp_neg]
  field_simp [(Real.exp_pos (π * γ)).ne', hexp_ne]
  rw [show π * γ * 2 = π * γ + π * γ by ring, Real.exp_add]; ring
private lemma two_pi_add_sq_le_exp_sub_one {γ : ℝ} (hγ : 0 ≤ γ) :
    2 * π * γ + (2 * π * γ) ^ 2 / 2 ≤ Real.exp (2 * π * γ) - 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * π * γ) 3
  rw [Finset.sum_range_succ (n := 2), Finset.sum_range_succ (n := 1), Finset.sum_range_one] at hsum
  simp [pow_zero, pow_one] at hsum; linarith
/-- For repulsive Coulomb scattering ($\gamma > 0$), $|e^{-\pi\gamma/2}\Gamma(1 + i\gamma)| < 1$. -/
theorem norm_exactNormConst_lt_one {γ : ℝ} (hγ : 0 < γ) : ‖exactNormConst γ‖ < 1 := by
  have ht_pos : 0 < 2 * π * γ := by positivity
  have hden : 2 * π * γ < Real.exp (2 * π * γ) - 1 := by
    linarith [two_pi_add_sq_le_exp_sub_one hγ.le, show 0 < (2 * π * γ) ^ 2 / 2 by positivity]
  have hsq_lt : ‖exactNormConst γ‖ ^ 2 < 1 := by
    rw [norm_exactNormConst_sq hγ.ne']; exact (div_lt_one (lt_trans ht_pos hden)).mpr hden
  nlinarith [norm_nonneg (exactNormConst γ)]
/-- Strong-coupling damping: $|e^{-\pi\gamma/2}\Gamma(1+i\gamma)| \to 0$ as $\gamma \to \infty$. -/
theorem tendsto_norm_exactNormConst_atTop :
    Tendsto (fun γ : ℝ ↦ ‖exactNormConst γ‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun γ : ℝ ↦ ‖exactNormConst γ‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ((tendsto_const_nhds
      (x := (1 : ℝ))).div_atTop (Tendsto.const_mul_atTop Real.pi_pos tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have ht_pos : 0 < 2 * π * γ := by positivity
    rw [norm_exactNormConst_sq hγ.ne']
    exact (div_le_div_of_nonneg_left ht_pos.le (show 0 < (2 * π * γ) ^ 2 / 2 by positivity)
      (by linarith [two_pi_add_sq_le_exp_sub_one hγ.le])).trans_eq
      (by dsimp only [id]; field_simp [Real.pi_ne_zero, hγ.ne'])
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq; rw [Real.sqrt_zero] at hrt
  exact hrt.congr fun γ ↦ Real.sqrt_sq (norm_nonneg _)
private lemma norm_sliceVec (b₁ b₂ z : ℝ) :
    ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm ![b₁, b₂, z]‖ = Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + z ^ 2) := by
  have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm ![b₁, b₂, z]‖ ^ 2 =
      b₁ ^ 2 + b₂ ^ 2 + z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
private lemma tendsto_norm_of_sub_zero {α : Type*} {l : Filter α} {f g : α → ℂ} {c : ℝ}
    (h : Tendsto (fun z ↦ ‖f z - g z‖) l (𝓝 0)) (hg : ∀ z, ‖g z‖ = c) :
    Tendsto (fun z ↦ ‖f z‖) l (𝓝 c) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [h.eventually (ball_mem_nhds 0 hε)] with z hz
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hz; rw [Real.dist_eq, ← hg z]
  exact (abs_norm_sub_norm_le (f z) (g z)).trans_lt hz
/-- Downstream slice convergence ($z \to +\infty$) inside the paraboloid to the damped plane wave
$e^{i k z} e^{-\pi\gamma/2}\Gamma(1 + i\gamma)$ for $k > 0$. -/
theorem tendsto_exactWavefunction_slice_sub_atTop {k : ℝ} (hk : 0 < k) (γ b₁ b₂ : ℝ) :
    Tendsto (fun z : ℝ ↦
      ‖exactWavefunction (k • unitZ) γ ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![b₁, b₂, z]) -
        Complex.exp (I * ((k * z : ℝ) : ℂ)) * exactNormConst γ‖) atTop (𝓝 0) := by
  let u : ℝ → ℝ := fun z ↦ k * (Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + z ^ 2) - z)
  have hdiff : ∀ z > 0, u z = k * (b₁ ^ 2 + b₂ ^ 2) / (Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + z ^ 2) + z) :=
    fun z hz ↦ (eq_div_iff (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hz).ne').mpr (by
      dsimp only [u]; rw [mul_assoc, mul_comm (_ - z), ← sq_sub_sq, Real.sq_sqrt (by positivity)]
      ring)
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := k * (b₁ ^ 2 + b₂ ^ 2))).div_atTop
      tendsto_id)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; rw [hdiff z hz]; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; rw [hdiff z hz]
      exact div_le_div_of_nonneg_left (mul_nonneg hk.le (add_nonneg (sq_nonneg b₁) (sq_nonneg b₂)))
        hz (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hK_cont : Continuous (fun s : ℝ ↦
      ‖exactNormConst γ‖ * ‖kummerM (-I * (γ : ℂ)) 1 (I * (s : ℂ)) - 1‖) :=
    continuous_const.mul (continuous_norm.comp (((contDiff_kummerM_one _).continuous.comp
      (continuous_const.mul continuous_ofReal)).sub continuous_const))
  have hlim := (hK_cont.tendsto 0).comp hu_tendsto
  simp only [Function.comp_def, ofReal_zero, mul_zero, Complex.kummerM_zero_right, sub_self,
    norm_zero, mul_zero] at hlim
  refine hlim.congr fun z ↦ ?_; let p : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![b₁, b₂, z]
  change _ = ‖exactWavefunction (k • unitZ) γ p -
    Complex.exp (I * ((k * z : ℝ) : ℂ)) * exactNormConst γ‖
  rw [exactWavefunction_def, norm_smul, Real.norm_of_nonneg hk.le, norm_unitZ, mul_one,
    real_inner_smul_left, inner_unitZ_left, show p 2 = z by simp [p], norm_sliceVec,
    ← one_mul (‖kummerM (-I * (γ : ℂ)) 1 (I * ((u z : ℝ) : ℂ)) - 1‖),
    ← norm_exp_I_mul_ofReal (k * z), ← norm_mul, mul_assoc, ← norm_mul,
    show u z = k * Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + z ^ 2) - k * z by dsimp [u]; ring]
  congr 2; ring
/-- Downstream slice modulus limit $\|\psi(b_1, b_2, z)\| \to |e^{-\pi\gamma/2}\Gamma(1+i\gamma)|$
as $z \to +\infty$ for $k > 0$. -/
theorem tendsto_norm_exactWavefunction_slice_atTop {k : ℝ} (hk : 0 < k) (γ b₁ b₂ : ℝ) :
    Tendsto (fun z : ℝ ↦ ‖exactWavefunction (k • unitZ) γ
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![b₁, b₂, z])‖) atTop (𝓝 ‖exactNormConst γ‖) :=
  tendsto_norm_of_sub_zero (tendsto_exactWavefunction_slice_sub_atTop hk γ b₁ b₂) fun z ↦ by
    rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
private lemma tendsto_norm_exactNormConst_mul_kummerM_atTop (γ : ℝ) :
    Tendsto (fun x : ℝ ↦ ‖exactNormConst γ * kummerM (-I * (γ : ℂ)) 1 (I * (x : ℂ))‖)
      atTop (𝓝 1) := by
  let a : ℂ := -I * (γ : ℂ)
  have hrem := Complex.isBigO_kummerM_mul_I_sub_asymptoticSum a one_add_nat_ne_zero 1
  rw [show max (a.re - (1 : ℂ).re) (-a.re) - ((1 : ℕ) : ℝ) = -1 by simp [a]] at hrem
  have hs_pos : (fun x : ℝ ↦ Complex.kummerAsymptoticSumPos a 1 1 (I * (x : ℂ)))
      =O[atTop] fun x : ℝ ↦ x ^ (-1 : ℝ) := by
    refine IsBigO.of_bound (‖(Complex.Gamma a)⁻¹‖ * Real.exp (π * |γ|)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Complex.kummerAsymptoticSumPos_one, Complex.Gamma_one, one_mul,
      Complex.I_mul_ofReal_cpow hx (a - 1), norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), show (a - 1).re = -1 by simp [a]]
    have hre2 : (I * (↑π / 2) * (a - 1)).re ≤ π * |γ| := by
      have h : I * (↑π / 2) * (a - 1) = ((π * γ / 2 : ℝ) : ℂ) - I * ((π / 2 : ℝ) : ℂ) := by
        dsimp only [a]; push_cast; rw [show I * ((π : ℂ) / 2) * (-I * (γ : ℂ) - 1) =
          -(I * I) * ((π : ℂ) * (γ : ℂ) / 2) - I * ((π : ℂ) / 2) by ring, Complex.I_mul_I]; ring
      rw [h]; simp; linarith [mul_le_mul_of_nonneg_left (le_abs_self γ) Real.pi_pos.le,
        mul_nonneg Real.pi_pos.le (abs_nonneg γ)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hre2) (Real.rpow_nonneg hx.le _)) (norm_nonneg _)).trans_eq (by ring)
  have hdiff : (fun x : ℝ ↦ exactNormConst γ * kummerM a 1 (I * (x : ℂ)) -
      Complex.exp (I * ((γ * Real.log x : ℝ) : ℂ))) =O[atTop] fun x : ℝ ↦ x ^ (-1 : ℝ) := by
    refine ((hrem.add hs_pos).const_mul_left (exactNormConst γ)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hneg : exactNormConst γ * Complex.kummerAsymptoticSumNegUpper a 1 1 (I * (x : ℂ)) =
        Complex.exp (I * ((γ * Real.log x : ℝ) : ℂ)) := by
      rw [Complex.kummerAsymptoticSumNegUpper_one, Complex.Gamma_one, one_mul, exactNormConst_def,
        show I * (π : ℂ) * a = (π : ℂ) * (γ : ℂ) by dsimp [a]; rw [show I * (π : ℂ) *
          (-I * (γ : ℂ)) = -(I * I) * ((π : ℂ) * (γ : ℂ)) by ring, Complex.I_mul_I]; ring,
        show 1 - a = 1 + I * (γ : ℂ) by dsimp [a]; ring,
        show -a = -I * (-(γ : ℂ)) by dsimp [a]; ring,
        Complex.I_mul_ofReal_cpow_neg_I_mul hx (-(γ : ℂ)), mul_assoc,
        show Complex.Gamma (1 + I * (γ : ℂ)) * ((Complex.Gamma (1 + I * (γ : ℂ)))⁻¹ *
          Complex.exp ((π : ℂ) * (γ : ℂ)) * (Complex.exp ((π : ℂ) * -(γ : ℂ) / 2) *
          Complex.exp (-I * -(γ : ℂ) * (Real.log x : ℂ)))) =
          (Complex.Gamma (1 + I * (γ : ℂ)) * (Complex.Gamma (1 + I * (γ : ℂ)))⁻¹) *
            (Complex.exp ((π : ℂ) * (γ : ℂ)) * Complex.exp ((π : ℂ) * -(γ : ℂ) / 2) *
              Complex.exp (-I * -(γ : ℂ) * (Real.log x : ℂ))) by ring,
        mul_inv_cancel₀ (by simpa using Gamma_nat_add_one_add_I_mul_ne_zero 0 γ), one_mul,
        ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    linear_combination -hneg
  exact tendsto_norm_of_sub_zero (tendsto_norm_zero.comp (hdiff.trans_tendsto
    (tendsto_rpow_neg_atTop one_pos))) fun x ↦ norm_exp_I_mul_ofReal (γ * Real.log x)
/-- Upstream slice modulus limit $\|\psi(b_1, b_2, z)\| \to 1$ as $z \to -\infty$ for $k > 0$. -/
theorem tendsto_norm_exactWavefunction_slice_atBot {k : ℝ} (hk : 0 < k) (γ b₁ b₂ : ℝ) :
    Tendsto (fun z : ℝ ↦ ‖exactWavefunction (k • unitZ) γ
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![b₁, b₂, z])‖) atBot (𝓝 1) := by
  let u : ℝ → ℝ := fun z ↦ k * (Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + z ^ 2) - z)
  have hu_atTop : Tendsto u atBot atTop := by
    refine tendsto_atTop_mono' atBot ?_ (Tendsto.const_mul_atTop hk tendsto_neg_atBot_atTop)
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with z _
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.sqrt_nonneg (b₁ ^ 2 + b₂ ^ 2 + z ^ 2)]) hk.le
  refine ((tendsto_norm_exactNormConst_mul_kummerM_atTop γ).comp hu_atTop).congr fun z ↦ ?_
  let p : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![b₁, b₂, z]
  dsimp only [Function.comp_apply]
  change ‖exactNormConst γ * kummerM (-I * (γ : ℂ)) 1 (I * ((u z : ℝ) : ℂ))‖ =
    ‖exactWavefunction (k • unitZ) γ p‖
  rw [exactWavefunction_def, mul_assoc, norm_mul, norm_mul, norm_mul, real_inner_smul_left,
    inner_unitZ_left, show p 2 = z by simp [p], norm_exp_I_mul_ofReal, one_mul, norm_smul,
    Real.norm_of_nonneg hk.le, norm_unitZ, mul_one, norm_sliceVec,
    show u z = k * Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + z ^ 2) - k * z by dsimp [u]; ring]
end Papers.arxiv_2211_14113
