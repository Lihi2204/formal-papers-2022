module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v2),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.HelmholtzBIE
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Benchmark Problems, Rigid-Scattering BIE, and Sphere Chord-Normal Analysis

This module formalizes the analytical benchmark problems, error functionals, rigid-scattering
boundary integral equation, and sphere chord-normal geometry of Section 5 of `arXiv:2204.03940v2`
under standard Lean axioms:

1. **Error functionals**: on-surface $L^2(\Gamma)$ relative error (`relL2Error`) with respect to
   `μHE[2]` and pointwise exterior acoustic pressure modulus relative error (`modulusRelError`),
   with nonnegativity and exact-recovery characterizations.
2. **Pulsating unit sphere exterior benchmark**: exact radial potential `pulsatingSphereSol`,
   bridge to `helmholtzGreen κ · 0`, homogeneous 3D Helmholtz PDE on
   $\{\mathbf{x} \in \mathbb{R}^3 \mid 1 < \|\mathbf{x}\|_2\}$, outgoing Sommerfeld radiation
   condition, and unit-sphere Dirichlet and outward radial Neumann traces.
3. **Rigid-obstacle plane-wave scattering and sphere chord-normal analysis**: incident acoustic
   plane wave `planeWave` solving $\Delta p_{\mathrm{inc}} + \kappa^2 p_{\mathrm{inc}} = 0$ on
   $\mathbb{R}^3$ for unit propagation directions, rigid-wall representation reduction
   (`rigidScattering_rep_eq`) and boundary integral equation
   $(K_\kappa + \frac{1}{2} I) p_{\mathrm{tot}} = p_{\mathrm{inc}}$ (`rigidScattering_bie`), and
   exact sphere chord-normal identities for outward (`sphere_chord_normal_outward`) and inward
   center-pointing (`sphere_chord_normal_inward`) unit normals together with a concrete unit-sphere
   counterexample (`sphere_chord_normal_inward_counterexample`).
4. **Interior torus separable benchmark**: separable 3D potential `torusEigenmode` solving
   $\Delta \phi + \kappa^2 \phi = 0$ on all of $\mathbb{R}^3$.

## Main declarations

* `Papers.arxiv_2204_03940.relL2Error`,
  `Papers.arxiv_2204_03940.relL2Error_nonneg`,
  `Papers.arxiv_2204_03940.relL2Error_eq_zero_of_eqOn`
* `Papers.arxiv_2204_03940.pulsatingSphereSol`,
  `Papers.arxiv_2204_03940.isHelmholtzSolution_pulsatingSphereSol`,
  `Papers.arxiv_2204_03940.satisfiesSommerfeld_pulsatingSphereSol`,
  `Papers.arxiv_2204_03940.pulsatingSphereSol_of_norm_eq_one`,
  `Papers.arxiv_2204_03940.radialDeriv_pulsatingSphereSol_of_norm_eq_one`
* `Papers.arxiv_2204_03940.planeWave`,
  `Papers.arxiv_2204_03940.isHelmholtzSolution_planeWave`,
  `Papers.arxiv_2204_03940.rigidScattering_rep_eq`,
  `Papers.arxiv_2204_03940.rigidScattering_bie`
* `Papers.arxiv_2204_03940.modulusRelError`,
  `Papers.arxiv_2204_03940.modulusRelError_nonneg`,
  `Papers.arxiv_2204_03940.modulusRelError_eq_zero_iff`
* `Papers.arxiv_2204_03940.sphere_chord_normal_outward`,
  `Papers.arxiv_2204_03940.sphere_chord_normal_inward`,
  `Papers.arxiv_2204_03940.sphere_chord_normal_inward_counterexample`
* `Papers.arxiv_2204_03940.torusEigenmode`,
  `Papers.arxiv_2204_03940.isHelmholtzSolution_torusEigenmode`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v2`), Section 5
(, lines 659–858):
* On-surface $L^2(\Gamma)$ relative error $e_{L^2}$ (line 688): `relL2Error`.
* Section 5.1 pulsating unit sphere benchmark (lines 699–703): `pulsatingSphereSol`,
  `isHelmholtzSolution_pulsatingSphereSol`, `satisfiesSommerfeld_pulsatingSphereSol`,
  `pulsatingSphereSol_of_norm_eq_one`, `radialDeriv_pulsatingSphereSol_of_norm_eq_one`.
* Section 5.2 rigid scattering on a sphere (lines 735–826, ,
  ): `planeWave`, `isHelmholtzSolution_planeWave`, `rigidScattering_rep_eq`,
  `rigidScattering_bie`, `modulusRelError`, `sphere_chord_normal_outward`,
  `sphere_chord_normal_inward`, `sphere_chord_normal_inward_counterexample`.
* Section 5.3 interior torus benchmark (lines 852–858): `torusEigenmode`,
  `isHelmholtzSolution_torusEigenmode`.

## Formalization notes

* Section 5.2, lines 790–793 (`arXiv:2204.03940v2`): with $\mathbf{r} = \mathbf{x} - \mathbf{y}$
  (line 226) on a sphere of radius $R > 0$ centered at $\mathbf{O}$, the identity
  $(\mathbf{r} \cdot \mathbf{n}_{\mathbf{y}}) / r^2 = -1 / (2R)$ holds for the outward unit normal
  $\mathbf{n}_{\mathbf{y}} = R^{-1}(\mathbf{y} - \mathbf{O})$ (`sphere_chord_normal_outward`),
  whereas for the inward normal $\mathbf{n}_{\mathbf{y}} = -R^{-1}(\mathbf{y} - \mathbf{O})$
  pointing toward $\mathbf{O}$ (as described on line 793) the quotient equals $+1 / (2R)$
  (`sphere_chord_normal_inward`, `sphere_chord_normal_inward_counterexample`). See
  `Papers/arxiv_2204_03940/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_03940

open Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-! ### 1. On-Surface $L^2(\Gamma)$ and Exterior Modulus Relative Error Functionals -/

/-- On-surface relative $L^2(\Gamma)$ error functional
$e_{L^2} = \|u_h - u^{\mathrm{ex}}\|_{L^2(\Gamma)} / \|u^{\mathrm{ex}}\|_{L^2(\Gamma)}$ measured
with respect to $2$-dimensional Hausdorff measure `μHE[2]`. -/
def relL2Error (Γ : Set ℝ³) (u_h u_ex : ℝ³ → ℂ) : ℝ :=
  Real.sqrt (∫ x in Γ, ‖u_h x - u_ex x‖ ^ 2 ∂μHE[2]) /
    Real.sqrt (∫ x in Γ, ‖u_ex x‖ ^ 2 ∂μHE[2])

theorem relL2Error_def (Γ : Set ℝ³) :
    relL2Error Γ = fun u_h u_ex ↦
      Real.sqrt (∫ x in Γ, ‖u_h x - u_ex x‖ ^ 2 ∂μHE[2]) /
        Real.sqrt (∫ x in Γ, ‖u_ex x‖ ^ 2 ∂μHE[2]) := by rfl

@[simp]
theorem relL2Error_apply (Γ : Set ℝ³) (u_h u_ex : ℝ³ → ℂ) :
    relL2Error Γ u_h u_ex =
      Real.sqrt (∫ x in Γ, ‖u_h x - u_ex x‖ ^ 2 ∂μHE[2]) /
        Real.sqrt (∫ x in Γ, ‖u_ex x‖ ^ 2 ∂μHE[2]) := by rfl

/-- The on-surface $L^2(\Gamma)$ relative error is always nonnegative. -/
theorem relL2Error_nonneg (Γ : Set ℝ³) (u_h u_ex : ℝ³ → ℂ) :
    0 ≤ relL2Error Γ u_h u_ex := by
  rw [relL2Error_apply]; exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact on-surface agreement `EqOn u_h u_ex Γ` yields zero $L^2(\Gamma)$ relative error. -/
theorem relL2Error_eq_zero_of_eqOn {Γ : Set ℝ³} {u_h u_ex : ℝ³ → ℂ} (h : EqOn u_h u_ex Γ) :
    relL2Error Γ u_h u_ex = 0 := by
  rw [relL2Error_apply]
  have hint0 : (∫ x in Γ, ‖u_h x - u_ex x‖ ^ 2 ∂μHE[2]) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [h hx]
  simp [hint0]

/-- Pointwise relative error of the acoustic pressure modulus
$e_P(\mathbf{x}) = \bigl|\|u_h(\mathbf{x})\| - \|u^{\mathrm{ex}}(\mathbf{x})\|\bigr| /
\|u^{\mathrm{ex}}(\mathbf{x})\|$. -/
def modulusRelError (u_h u_ex : ℝ³ → ℂ) (x : ℝ³) : ℝ := |‖u_h x‖ - ‖u_ex x‖| / ‖u_ex x‖

theorem modulusRelError_def (u_h u_ex : ℝ³ → ℂ) :
    modulusRelError u_h u_ex = fun x ↦ |‖u_h x‖ - ‖u_ex x‖| / ‖u_ex x‖ := by rfl

@[simp]
theorem modulusRelError_apply (u_h u_ex : ℝ³ → ℂ) (x : ℝ³) :
    modulusRelError u_h u_ex x = |‖u_h x‖ - ‖u_ex x‖| / ‖u_ex x‖ := by rfl

/-- The pointwise modulus relative error is always nonnegative. -/
theorem modulusRelError_nonneg (u_h u_ex : ℝ³ → ℂ) (x : ℝ³) :
    0 ≤ modulusRelError u_h u_ex x := by
  rw [modulusRelError_apply]; exact div_nonneg (abs_nonneg _) (norm_nonneg _)

/-- Exact pointwise recovery `u_h x = u_ex x` yields zero modulus relative error. -/
theorem modulusRelError_eq_zero_of_eq {u_h u_ex : ℝ³ → ℂ} {x : ℝ³} (h : u_h x = u_ex x) :
    modulusRelError u_h u_ex x = 0 := by simp [modulusRelError_apply, h]

/-- At any point where the exact field is nonzero (`u_ex x ≠ 0`), `modulusRelError u_h u_ex x`
vanishes if and only if `‖u_h x‖ = ‖u_ex x‖`. -/
theorem modulusRelError_eq_zero_iff {u_h u_ex : ℝ³ → ℂ} {x : ℝ³} (hx : u_ex x ≠ 0) :
    modulusRelError u_h u_ex x = 0 ↔ ‖u_h x‖ = ‖u_ex x‖ := by
  rw [modulusRelError_apply, div_eq_zero_iff]
  simp [norm_ne_zero_iff.mpr hx, sub_eq_zero]

/-! ### 2. Pulsating Unit Sphere Exterior Benchmark -/

/-- Exact exterior acoustic potential $u(\mathbf{x}) = e^{i\kappa \|\mathbf{x}\|_2} /
(4\pi \|\mathbf{x}\|_2)$ for the pulsating unit sphere benchmark. -/
def pulsatingSphereSol (κ : ℝ) (x : ℝ³) : ℂ :=
  Complex.exp (Complex.I * (κ : ℂ) * (‖x‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x‖ : ℂ))

theorem pulsatingSphereSol_def (κ : ℝ) :
    pulsatingSphereSol κ = fun x ↦
      Complex.exp (Complex.I * (κ : ℂ) * (‖x‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x‖ : ℂ)) := by rfl

@[simp]
theorem pulsatingSphereSol_apply (κ : ℝ) (x : ℝ³) :
    pulsatingSphereSol κ x =
      Complex.exp (Complex.I * (κ : ℂ) * (‖x‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x‖ : ℂ)) := by rfl

/-- `pulsatingSphereSol κ` coincides everywhere with the fundamental solution centered at the
origin `helmholtzGreen κ · 0`. -/
theorem pulsatingSphereSol_eq_helmholtzGreen (κ : ℝ) (x : ℝ³) :
    pulsatingSphereSol κ x = helmholtzGreen κ x 0 := by
  rw [pulsatingSphereSol_apply, helmholtzGreen_def, sub_zero]

/-- `pulsatingSphereSol κ` solves the homogeneous 3D Helmholtz equation on the exterior of the
unit ball $\{\mathbf{x} \in \mathbb{R}^3 \mid 1 < \|\mathbf{x}\|_2\}$. -/
theorem isHelmholtzSolution_pulsatingSphereSol (κ : ℝ) :
    IsHelmholtzSolution κ {x : ℝ³ | 1 < ‖x‖} (pulsatingSphereSol κ) := by
  have heq : pulsatingSphereSol κ = fun x : ℝ³ ↦ helmholtzGreen κ x 0 :=
    funext (pulsatingSphereSol_eq_helmholtzGreen κ)
  rw [heq, isHelmholtzSolution_iff]
  intro x hx
  have hx0 : x ∈ ({0}ᶜ : Set ℝ³) := by
    rw [mem_compl_singleton_iff]; rintro rfl
    change 1 < ‖(0 : ℝ³)‖ at hx; rw [norm_zero] at hx; linarith
  exact (isHelmholtzSolution_iff _ _ _).mp (isHelmholtzSolution_helmholtzGreen κ 0) x hx0

/-- `pulsatingSphereSol κ` satisfies the outgoing 3D Sommerfeld radiation condition. -/
theorem satisfiesSommerfeld_pulsatingSphereSol (κ : ℝ) :
    SatisfiesSommerfeld κ (pulsatingSphereSol κ) := by
  have heq : pulsatingSphereSol κ = fun x : ℝ³ ↦ helmholtzGreen κ x 0 :=
    funext (pulsatingSphereSol_eq_helmholtzGreen κ)
  rw [heq]; exact satisfiesSommerfeld_helmholtzGreen κ 0

/-- Dirichlet boundary trace of `pulsatingSphereSol κ` on the unit sphere $\|\mathbf{x}\|_2 = 1$:
$u(\mathbf{x}) = e^{i\kappa} / (4\pi)$. -/
theorem pulsatingSphereSol_of_norm_eq_one (κ : ℝ) {x : ℝ³} (hx : ‖x‖ = 1) :
    pulsatingSphereSol κ x = Complex.exp (Complex.I * (κ : ℂ)) / (4 * (Real.pi : ℂ)) := by
  simp [pulsatingSphereSol_apply, hx]

/-- Outward normal (radial) derivative of `pulsatingSphereSol κ` on the unit sphere
$\|\mathbf{x}\|_2 = 1$: $\partial_r u(\mathbf{x}) = e^{i\kappa} (i\kappa - 1) / (4\pi)$. -/
theorem radialDeriv_pulsatingSphereSol_of_norm_eq_one (κ : ℝ) {x : ℝ³} (hx : ‖x‖ = 1) :
    radialDeriv (pulsatingSphereSol κ) x =
      Complex.exp (Complex.I * (κ : ℂ)) * (Complex.I * (κ : ℂ) - 1) / (4 * (Real.pi : ℂ)) := by
  have hx0 : x ≠ (0 : ℝ³) := by rintro rfl; simp at hx
  have heq : pulsatingSphereSol κ = fun z : ℝ³ ↦ helmholtzGreen κ z 0 :=
    funext (pulsatingSphereSol_eq_helmholtzGreen κ)
  rw [radialDeriv_apply, heq, fderiv_helmholtzGreen_left_apply κ hx0]
  have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [← pulsatingSphereSol_eq_helmholtzGreen, pulsatingSphereSol_of_norm_eq_one κ hx]
  simp only [sub_zero, hx, inv_one, one_smul, hxx, Complex.ofReal_one, div_one]; ring

/-! ### 3. Rigid Scattering, Incident Plane Waves, and Sphere Chord-Normal Geometry -/

private lemma deriv_deriv_cos_mul (κ : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.cos (κ * t))) = fun t : ℝ ↦ -(κ ^ 2 * Real.cos (κ * t)) := by
  have hd1 : deriv (fun t : ℝ ↦ Real.cos (κ * t)) = fun t : ℝ ↦ -(κ * Real.sin (κ * t)) := by
    ext t
    have h : HasDerivAt (fun s : ℝ ↦ Real.cos (κ * s)) (-Real.sin (κ * t) * (κ * 1)) t :=
      ((Real.hasDerivAt_cos (κ * t)).comp t
        ((hasDerivAt_id t).const_mul κ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [h.deriv]; ring
  rw [hd1]; ext t
  have h : HasDerivAt (fun s : ℝ ↦ -(κ * Real.sin (κ * s)))
      (-κ * (Real.cos (κ * t) * (κ * 1))) t :=
    (((Real.hasDerivAt_sin (κ * t)).comp t
      ((hasDerivAt_id t).const_mul κ)).const_mul (-κ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp; ring)
  rw [h.deriv]; ring

private lemma deriv_deriv_sin_mul (κ : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.sin (κ * t))) = fun t : ℝ ↦ -(κ ^ 2 * Real.sin (κ * t)) := by
  have hd1 : deriv (fun t : ℝ ↦ Real.sin (κ * t)) = fun t : ℝ ↦ κ * Real.cos (κ * t) := by
    ext t
    have h : HasDerivAt (fun s : ℝ ↦ Real.sin (κ * s)) (Real.cos (κ * t) * (κ * 1)) t :=
      ((Real.hasDerivAt_sin (κ * t)).comp t
        ((hasDerivAt_id t).const_mul κ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [h.deriv]; ring
  rw [hd1]; ext t
  have h : HasDerivAt (fun s : ℝ ↦ κ * Real.cos (κ * s))
      (κ * (-Real.sin (κ * t) * (κ * 1))) t :=
    (((Real.hasDerivAt_cos (κ * t)).comp t
      ((hasDerivAt_id t).const_mul κ)).const_mul κ).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  rw [h.deriv]; ring

/-- Incident acoustic plane wave $p_{\mathrm{inc}}(\mathbf{x}) = A e^{i\kappa (\mathbf{v} \cdot
\mathbf{x})}$ of complex amplitude $A$ and propagation direction $\mathbf{v} \in \mathbb{R}^3$. -/
def planeWave (A : ℂ) (κ : ℝ) (v x : ℝ³) : ℂ :=
  A * Complex.exp (Complex.I * (κ : ℂ) * (inner ℝ v x : ℂ))

theorem planeWave_def (A : ℂ) (κ : ℝ) (v : ℝ³) :
    planeWave A κ v = fun x ↦ A * Complex.exp (Complex.I * (κ : ℂ) * (inner ℝ v x : ℂ)) := by rfl

@[simp]
theorem planeWave_apply (A : ℂ) (κ : ℝ) (v x : ℝ³) :
    planeWave A κ v x = A * Complex.exp (Complex.I * (κ : ℂ) * (inner ℝ v x : ℂ)) := by rfl

private lemma hasGradientAt_inner_const (v x : ℝ³) :
    HasGradientAt (fun y : ℝ³ ↦ inner ℝ v y) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ ℝ³ v = innerSL ℝ v := by ext w; rfl
  rw [hdual]; exact (innerSL ℝ v).hasFDerivAt

private lemma laplacian_comp_inner {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (v x : ℝ³) :
    Δ (fun y : ℝ³ ↦ F (inner ℝ v y)) x = deriv (deriv F) (inner ℝ v x) * ‖v‖ ^ 2 := by
  let q : ℝ³ → ℝ := fun y ↦ inner ℝ v y
  have hq : ContDiff ℝ ∞ q := (innerSL ℝ v).contDiff
  have hcomp := ContDiffAt.laplacian_comp (F := F) (q := q) (x := x)
    (hF.contDiffAt.of_le (m := 2) (by simp)) (hq.contDiffAt.of_le (m := 2) (by simp))
  have hgrad : gradient q x = v := (hasGradientAt_inner_const v x).gradient
  have hfderiv_q : fderiv ℝ q = fun _ : ℝ³ ↦ innerSL ℝ v :=
    funext fun _ ↦ (innerSL ℝ v).hasFDerivAt.fderiv
  have hlap_q : Δ q x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, hfderiv_q, fderiv_const_apply, map_zero]
  change Δ (F ∘ q) x = _; rw [hcomp, hgrad, hlap_q, mul_zero, add_zero]

/-- For every unit wave direction $\mathbf{v} \in S^2$ (`‖v‖ = 1`), the incident plane wave
`planeWave A κ v` solves $\Delta p_{\mathrm{inc}} + \kappa^2 p_{\mathrm{inc}} = 0$ on all of
$\mathbb{R}^3$. -/
theorem isHelmholtzSolution_planeWave (A : ℂ) (κ : ℝ) {v : ℝ³} (hv : ‖v‖ = 1) :
    IsHelmholtzSolution κ Set.univ (planeWave A κ v) := by
  rw [isHelmholtzSolution_iff]; intro x _
  let fRe : ℝ³ → ℝ := fun y ↦ Real.cos (κ * inner ℝ v y)
  let fIm : ℝ³ → ℝ := fun y ↦ Real.sin (κ * inner ℝ v y)
  have hRe_cd : ContDiff ℝ ∞ fRe :=
    Real.contDiff_cos.comp (contDiff_const.mul (innerSL ℝ v).contDiff)
  have hIm_cd : ContDiff ℝ ∞ fIm :=
    Real.contDiff_sin.comp (contDiff_const.mul (innerSL ℝ v).contDiff)
  have hlapRe : Δ fRe x = -(κ ^ 2 * fRe x) := by
    have h := laplacian_comp_inner (F := fun s : ℝ ↦ Real.cos (κ * s))
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) v x
    rw [deriv_deriv_cos_mul, hv, one_pow, mul_one] at h; exact h
  have hlapIm : Δ fIm x = -(κ ^ 2 * fIm x) := by
    have h := laplacian_comp_inner (F := fun s : ℝ ↦ Real.sin (κ * s))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)) v x
    rw [deriv_deriv_sin_mul, hv, one_pow, mul_one] at h; exact h
  have hfun : planeWave A κ v =
      A • ((Complex.ofRealCLM ∘ fRe) + Complex.I • (Complex.ofRealCLM ∘ fIm)) := by
    ext y; rw [planeWave_apply]
    have hexp : Complex.exp (Complex.I * (κ : ℂ) * (inner ℝ v y : ℂ)) =
        (fRe y : ℂ) + Complex.I * (fIm y : ℂ) := by
      have harg : Complex.I * (κ : ℂ) * (inner ℝ v y : ℂ) =
          ((κ * inner ℝ v y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [fRe, fIm, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
    rw [hexp]; simp [smul_eq_mul]
  have hcRe : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ fRe) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hRe_cd.contDiffAt.of_le (m := 2) (by simp))
  have hcIm : ContDiffAt ℝ 2 (Complex.ofRealCLM ∘ fIm) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hIm_cd.contDiffAt.of_le (m := 2) (by simp))
  have hcImI : ContDiffAt ℝ 2 (Complex.I • (Complex.ofRealCLM ∘ fIm)) x :=
    hcIm.const_smul Complex.I
  have hcSum :
      ContDiffAt ℝ 2 ((Complex.ofRealCLM ∘ fRe) + Complex.I • (Complex.ofRealCLM ∘ fIm)) x :=
    hcRe.add hcImI
  rw [hfun, InnerProductSpace.laplacian_smul _ hcSum,
    ContDiffAt.laplacian_add hcRe hcImI, InnerProductSpace.laplacian_smul _ hcIm,
    ContDiffAt.laplacian_CLM_comp_left (hRe_cd.contDiffAt.of_le (m := 2) (by simp)),
    ContDiffAt.laplacian_CLM_comp_left (hIm_cd.contDiffAt.of_le (m := 2) (by simp))]
  dsimp [Function.comp, Pi.add_apply, Pi.smul_apply]; rw [hlapRe, hlapIm]; push_cast; ring

/-- Under the rigid-body homogeneous Neumann condition $\partial_{\mathbf{n}} p_{\mathrm{tot}} = 0$
on $\Gamma$, the exterior total-pressure representation $p_{\mathrm{inc}}(\mathbf{x}) +
V_\kappa (\partial_{\mathbf{n}} p_{\mathrm{tot}})(\mathbf{x}) -
K_\kappa p_{\mathrm{tot}}(\mathbf{x})$ reduces to
$p_{\mathrm{inc}}(\mathbf{x}) - K_\kappa p_{\mathrm{tot}}(\mathbf{x})$. -/
theorem rigidScattering_rep_eq (κ : ℝ) {Γ : Set ℝ³} (n : ℝ³ → ℝ³)
    (p_inc p_tot dudn_tot : ℝ³ → ℂ) (hdudn : EqOn dudn_tot 0 Γ) (x : ℝ³) :
    p_inc x + singleLayerOp κ Γ dudn_tot x - doubleLayerOp κ Γ n p_tot x =
      p_inc x - doubleLayerOp κ Γ n p_tot x := by
  rw [singleLayerOp_eq_zero_of_eqOn_zero κ hdudn x, add_zero]

/-- Rigid-scattering boundary integral equation on a smooth rigid obstacle boundary $\Gamma$:
combining the total-field decomposition $p_{\mathrm{tot}} = p_{\mathrm{scat}} + p_{\mathrm{inc}}$
and $\partial_{\mathbf{n}} p_{\mathrm{tot}} = \partial_{\mathbf{n}} p_{\mathrm{scat}} +
\partial_{\mathbf{n}} p_{\mathrm{inc}}$, the exterior scattered-field CBIE, the interior incident
Green relation with inward-pointing normal $\mathbf{n}$, and the rigid-wall condition
$\partial_{\mathbf{n}} p_{\mathrm{tot}} = 0$ on $\Gamma$ yields
$(K_\kappa + \frac{1}{2} I) p_{\mathrm{tot}}(\mathbf{x}) = p_{\mathrm{inc}}(\mathbf{x})$. -/
theorem rigidScattering_bie (κ : ℝ) {Γ : Set ℝ³} {n : ℝ³ → ℝ³}
    {p_tot p_scat p_inc dudn_tot dudn_scat dudn_inc : ℝ³ → ℂ} {x : ℝ³}
    (hp_tot : p_tot = p_scat + p_inc) (hdudn_tot : dudn_tot = dudn_scat + dudn_inc)
    (hscat : singleLayerOp κ Γ dudn_scat x =
      (1 / 2 : ℂ) * p_scat x + doubleLayerOp κ Γ n p_scat x)
    (hinc : singleLayerOp κ Γ dudn_inc x - doubleLayerOp κ Γ n p_inc x = -(1 / 2 : ℂ) * p_inc x)
    (hrigid : EqOn dudn_tot 0 Γ)
    (hint_v_scat : IntegrableOn (fun y : ℝ³ ↦ helmholtzGreen κ x y * dudn_scat y) Γ μHE[2])
    (hint_v_inc : IntegrableOn (fun y : ℝ³ ↦ helmholtzGreen κ x y * dudn_inc y) Γ μHE[2])
    (hint_k_scat :
      IntegrableOn (fun y : ℝ³ ↦ helmholtzNormalGreen κ x y (n y) * p_scat y) Γ μHE[2])
    (hint_k_inc :
      IntegrableOn (fun y : ℝ³ ↦ helmholtzNormalGreen κ x y (n y) * p_inc y) Γ μHE[2]) :
    doubleLayerOp κ Γ n p_tot x + (1 / 2 : ℂ) * p_tot x = p_inc x := by
  have hv0 : singleLayerOp κ Γ dudn_scat x + singleLayerOp κ Γ dudn_inc x = 0 := by
    rw [← singleLayerOp_add κ hint_v_scat hint_v_inc, ← hdudn_tot]
    exact singleLayerOp_eq_zero_of_eqOn_zero κ hrigid x
  have hk : doubleLayerOp κ Γ n p_tot x =
      doubleLayerOp κ Γ n p_scat x + doubleLayerOp κ Γ n p_inc x := by
    rw [hp_tot, doubleLayerOp_add κ hint_k_scat hint_k_inc]
  have hp_x : p_tot x = p_scat x + p_inc x := congr_fun hp_tot x
  linear_combination hk + (1 / 2 : ℂ) * hp_x - hscat - hinc + hv0

private lemma norm_sub_ne_zero_of_ne {x y : ℝ³} (hxy : x ≠ y) : ‖x - y‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)

/-- Exact sphere chord-normal identity for the **outward** unit normal
$\mathbf{n}_{\mathrm{out}}(\mathbf{y}) = R^{-1} (\mathbf{y} - \mathbf{O})$ on a sphere of radius
$R > 0$ centered at $\mathbf{O}$: for distinct $\mathbf{x}, \mathbf{y}$ on the sphere,
$((\mathbf{x} - \mathbf{y}) \cdot \mathbf{n}_{\mathrm{out}}(\mathbf{y})) /
\|\mathbf{x} - \mathbf{y}\|_2^2 = -1 / (2R)$. -/
theorem sphere_chord_normal_outward {O x y : ℝ³} {R : ℝ} (hR : 0 < R) (hx : ‖x - O‖ = R)
    (hy : ‖y - O‖ = R) (hxy : x ≠ y) :
    inner ℝ (x - y) (R⁻¹ • (y - O)) / ‖x - y‖ ^ 2 = -(1 / (2 * R)) := by
  have hd : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_ne_zero_of_ne hxy)
  have hsub : x - y = (x - O) - (y - O) := by abel
  have hsq : ‖x - y‖ ^ 2 = 2 * R ^ 2 - 2 * inner ℝ (x - O) (y - O) := by
    rw [hsub, norm_sub_sq_real, hx, hy]; ring
  have hin : inner ℝ (x - y) (y - O) = -(1 / 2) * ‖x - y‖ ^ 2 := by
    calc inner ℝ (x - y) (y - O)
        = inner ℝ (x - O) (y - O) - R ^ 2 := by
            rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq, hy]
      _ = -(1 / 2) * ‖x - y‖ ^ 2 := by rw [hsq]; ring
  rw [real_inner_smul_right, hin]
  calc (R⁻¹ * (-(1 / 2) * ‖x - y‖ ^ 2)) / ‖x - y‖ ^ 2
      = R⁻¹ * (-(1 / 2)) * (‖x - y‖ ^ 2 / ‖x - y‖ ^ 2) := by ring
    _ = R⁻¹ * (-(1 / 2)) * 1 := by rw [div_self hd]
    _ = -(1 / (2 * R)) := by field_simp [hR.ne']

/-- Exact sphere chord-normal identity for the **inward** unit normal
$\mathbf{n}_{\mathrm{in}}(\mathbf{y}) = -R^{-1} (\mathbf{y} - \mathbf{O})$ pointing toward the
sphere center $\mathbf{O}$: for distinct $\mathbf{x}, \mathbf{y}$ on the sphere,
$((\mathbf{x} - \mathbf{y}) \cdot \mathbf{n}_{\mathrm{in}}(\mathbf{y})) /
\|\mathbf{x} - \mathbf{y}\|_2^2 = +1 / (2R)$. -/
theorem sphere_chord_normal_inward {O x y : ℝ³} {R : ℝ} (hR : 0 < R) (hx : ‖x - O‖ = R)
    (hy : ‖y - O‖ = R) (hxy : x ≠ y) :
    inner ℝ (x - y) (-(R⁻¹ • (y - O))) / ‖x - y‖ ^ 2 = 1 / (2 * R) := by
  rw [inner_neg_right, neg_div, sphere_chord_normal_outward hR hx hy hxy, neg_neg]

/-- Concrete counterexample on the unit sphere ($R = 1$, $\mathbf{O} = 0$,
$\mathbf{x} = \mathbf{e}_1$, $\mathbf{y} = \mathbf{e}_2$) refuting the negative sign $-1 / (2R)$
when $\mathbf{n}_{\mathbf{y}}$ points toward the center $\mathbf{O}$. -/
theorem sphere_chord_normal_inward_counterexample :
    let O : ℝ³ := 0
    let R : ℝ := 1
    let x : ℝ³ := EuclideanSpace.single 0 1
    let y : ℝ³ := EuclideanSpace.single 1 1
    0 < R ∧ ‖x - O‖ = R ∧ ‖y - O‖ = R ∧ x ≠ y ∧
      inner ℝ (x - y) (-(R⁻¹ • (y - O))) / ‖x - y‖ ^ 2 ≠ -(1 / (2 * R)) := by
  dsimp only
  have hx : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - (0 : ℝ³)‖ = 1 := by simp
  have hy : ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ) - (0 : ℝ³)‖ = 1 := by simp
  have hxy : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    intro h; have h0 := congr_arg (fun z : ℝ³ ↦ z 0) h; simp at h0
  refine ⟨zero_lt_one, hx, hy, hxy, ?_⟩
  rw [sphere_chord_normal_inward zero_lt_one hx hy hxy]; norm_num

/-! ### 4. Interior Torus Separable Benchmark -/

/-- Separable 3D acoustic potential $\phi(\mathbf{x}) = \sin(\kappa x_1 / \sqrt{3})
\sin(\kappa x_2 / \sqrt{3}) \sin(\kappa x_3 / \sqrt{3})$ for the interior torus benchmark. -/
def torusEigenmode (κ : ℝ) (x : ℝ³) : ℂ :=
  ((Real.sin (κ * x 0 / Real.sqrt 3) * Real.sin (κ * x 1 / Real.sqrt 3) *
      Real.sin (κ * x 2 / Real.sqrt 3) : ℝ) : ℂ)

theorem torusEigenmode_def (κ : ℝ) :
    torusEigenmode κ = fun x ↦
      ((Real.sin (κ * x 0 / Real.sqrt 3) * Real.sin (κ * x 1 / Real.sqrt 3) *
          Real.sin (κ * x 2 / Real.sqrt 3) : ℝ) : ℂ) := by rfl

@[simp]
theorem torusEigenmode_apply (κ : ℝ) (x : ℝ³) :
    torusEigenmode κ x =
      ((Real.sin (κ * x 0 / Real.sqrt 3) * Real.sin (κ * x 1 / Real.sqrt 3) *
          Real.sin (κ * x 2 / Real.sqrt 3) : ℝ) : ℂ) := by rfl

private lemma coord_eq_inner_single (i : Fin 3) (x : ℝ³) :
    x i = inner ℝ (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [EuclideanSpace.inner_single_left]; simp

private lemma hasGradientAt_sin_coord (α : ℝ) (i : Fin 3) (x : ℝ³) :
    HasGradientAt (fun y : ℝ³ ↦ Real.sin (α * y i))
      ((α * Real.cos (α * x i)) • EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin (α * t)) (α * Real.cos (α * x i)) (x i) := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (α * x i)).comp (x i) ((hasDerivAt_id (x i)).const_mul α)
  have hd2 : HasFDerivAt (fun y : ℝ³ ↦ y i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x :=
    ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ coord_eq_inner_single i y)
  refine ((hd1.hasFDerivAt.comp x hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext w; simp [ContinuousLinearMap.toSpanSingleton_apply, coord_eq_inner_single, mul_comm]

/-- The separable potential `torusEigenmode κ` solves $\Delta \phi + \kappa^2 \phi = 0$ on all of
$\mathbb{R}^3$. -/
theorem isHelmholtzSolution_torusEigenmode (κ : ℝ) :
    IsHelmholtzSolution κ Set.univ (torusEigenmode κ) := by
  rw [isHelmholtzSolution_iff]; intro x _
  set α := κ / Real.sqrt 3
  let s : Fin 3 → ℝ³ → ℝ := fun i y ↦ Real.sin (α * y i)
  have hs_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (s i) := fun i ↦
    Real.contDiff_sin.comp (contDiff_const.mul (EuclideanSpace.proj i : StrongDual ℝ ℝ³).contDiff)
  have hs_lap : ∀ (i : Fin 3) (y : ℝ³), Δ (s i) y = -(α ^ 2 * s i y) := by
    intro i y
    have hfn : s i = fun z : ℝ³ ↦ Real.sin (α * inner ℝ (EuclideanSpace.single i (1 : ℝ)) z) :=
      funext fun z ↦ by simp [s, ← coord_eq_inner_single]
    rw [hfn, laplacian_comp_inner (F := fun t : ℝ ↦ Real.sin (α * t))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)), deriv_deriv_sin_mul]
    have hn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    rw [hn, one_pow, mul_one]
  have hs_grad : ∀ (i : Fin 3) (y : ℝ³),
      gradient (s i) y = (α * Real.cos (α * y i)) • EuclideanSpace.single i (1 : ℝ) :=
    fun i y ↦ (hasGradientAt_sin_coord α i y).gradient
  have horth01 : ∀ y : ℝ³, inner ℝ (gradient (s 0) y) (gradient (s 1) y) = 0 := by
    intro y; rw [hs_grad, hs_grad, real_inner_smul_left, real_inner_smul_right]
    simp [EuclideanSpace.inner_single_left]
  have hlap01 : ∀ y : ℝ³, Δ (fun z : ℝ³ ↦ s 0 z * s 1 z) y = -(2 * α ^ 2 * (s 0 y * s 1 y)) := by
    intro y
    rw [ContDiffAt.laplacian_fun_mul ((hs_cd 0).contDiffAt.of_le (m := 2) (by simp))
      ((hs_cd 1).contDiffAt.of_le (m := 2) (by simp)), hs_lap 0 y, hs_lap 1 y, horth01 y]; ring
  have hgrad01 : HasGradientAt (fun z : ℝ³ ↦ s 0 z * s 1 z)
      (s 0 x • gradient (s 1) x + s 1 x • gradient (s 0) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h0 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_sin_coord α 0 x)
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_sin_coord α 1 x)
    rw [← hs_grad 0 x] at h0; rw [← hs_grad 1 x] at h1
    refine (h0.mul h1).congr_fderiv ?_
    ext w; simp [s, add_comm]
  have horth012 : inner ℝ (gradient (fun z : ℝ³ ↦ s 0 z * s 1 z) x) (gradient (s 2) x) = 0 := by
    rw [hgrad01.gradient, hs_grad 0 x, hs_grad 1 x, hs_grad 2 x]
    simp [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left]
  have hlap012 : Δ (fun z : ℝ³ ↦ (s 0 z * s 1 z) * s 2 z) x =
      -(3 * α ^ 2 * (s 0 x * s 1 x * s 2 x)) := by
    rw [ContDiffAt.laplacian_fun_mul (((hs_cd 0).mul (hs_cd 1)).contDiffAt.of_le (m := 2) (by simp))
      ((hs_cd 2).contDiffAt.of_le (m := 2) (by simp)), hlap01 x, hs_lap 2 x, horth012]; ring
  have hα3 : 3 * α ^ 2 = κ ^ 2 := by
    simp only [α, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hfun : torusEigenmode κ =
      Complex.ofRealCLM ∘ fun z : ℝ³ ↦ (s 0 z * s 1 z) * s 2 z := by
    ext z; simp [torusEigenmode_apply, s, α, mul_div_right_comm]
  rw [hfun, ContDiffAt.laplacian_CLM_comp_left
    ((((hs_cd 0).mul (hs_cd 1)).mul (hs_cd 2)).contDiffAt.of_le (m := 2) (by simp))]
  dsimp [Function.comp]; rw [hlap012, hα3]; push_cast; ring

end

end Papers.arxiv_2204_03940
