module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Planar Winding Numbers and Closed-vs.-Exact Angle Forms

Formalization of Section 2 (`Winding numbers of paths`) of S. A. R. Horsley, *Tutorial: Topology,
waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `im_log_planarComplexEquiv_eq_arg`, `hasFDerivAt_im_log_planarComplexEquiv`,
  `coordDeriv_im_log_planarComplexEquiv`, `coordDeriv_arg_planarComplexEquiv`.
* `contDiffOn_angleOneForm`, `angleOneForm_curl_eq_zero`, `integral_angleOneForm_circle`,
  `not_exists_potential_angleOneForm`.
* `angleComplexOneForm`, `angleComplexOneForm_eq_angleOneForm`,
  `angleComplexOneForm_planarComplexEquiv`, `contDiffAt_angleComplexOneForm`,
  `contDiffOn_angleComplexOneForm`, `extDeriv_angleComplexOneForm_eq_zero`,
  `integral_angleComplexOneForm_circle`, `integral_angleComplexOneForm_annulus_eq`,
  `windingNumber_angleComplexOneForm_annulus`,
  `integral_angleComplexOneForm_closedBall_eq_zero`,
  `integral_angleOneForm_rect_boundary_eq_zero`,
  `integral2_angleComplexOneForm_rect_eq_zero`.
* `windingNumber_planarComplexEquiv_eq_integral_angleOneForm`,
  `re_windingNumber_planarComplexEquiv_eq_integral_angleOneForm`,
  `windingNumber_planarCircle_center`, `windingNumber_planarCircle_inside`,
  `windingNumber_planarCircle_outside`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section 2 (, lines 49–80):
* : `im_log_planarComplexEquiv_eq_arg`,
  `coordDeriv_arg_planarComplexEquiv`, `windingNumber_planarComplexEquiv_eq_integral_angleOneForm`,
  `re_windingNumber_planarComplexEquiv_eq_integral_angleOneForm`.
* , : `contDiffOn_angleOneForm`,
  `angleOneForm_curl_eq_zero`, `integral_angleOneForm_circle`,
  `not_exists_potential_angleOneForm`, `angleComplexOneForm`,
  `contDiffAt_angleComplexOneForm`, `extDeriv_angleComplexOneForm_eq_zero`,
  `integral_angleComplexOneForm_circle`, `integral_angleComplexOneForm_annulus_eq`,
  `windingNumber_angleComplexOneForm_annulus`,
  `integral_angleComplexOneForm_closedBall_eq_zero`,
  `integral_angleOneForm_rect_boundary_eq_zero`,
  `integral2_angleComplexOneForm_rect_eq_zero`, `windingNumber_planarCircle_center`,
  `windingNumber_planarCircle_inside`, `windingNumber_planarCircle_outside`.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Filter MeasureTheory Topology
open scoped ContDiff Real Topology

private lemma vec2_sum_sq_ne_zero {x : Vec2R} (hx : x ≠ 0) : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
  intro h0; apply hx; ext i; fin_cases i
  · change x 0 = 0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · change x 1 = 0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The imaginary part of $\log(x + i y)$ equals the principal polar angle $\mathrm{arg}(x + i y)$
at every planar point. -/
theorem im_log_planarComplexEquiv_eq_arg (x : Vec2R) :
    (Complex.log (planarComplexEquiv x)).im = Complex.arg (planarComplexEquiv x) :=
  Complex.log_im (planarComplexEquiv x)

/-- Off the negative real branch cut ($x_0 > 0$ or $x_1 \neq 0$), the polar angle function
$x \mapsto \mathrm{Im}\,\log(x_0 + i x_1)$ is real-differentiable and its coordinate gradient is
`angleOneForm`. -/
theorem hasFDerivAt_im_log_planarComplexEquiv {x : Vec2R} (hx : 0 < x 0 ∨ x 1 ≠ 0) :
    HasFDerivAt (fun y : Vec2R ↦ (Complex.log (planarComplexEquiv y)).im)
      (angleOneForm x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        angleOneForm x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
  have hslit : planarComplexEquiv x ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]
    rcases hx with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  have hr2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := vec2_sum_sq_ne_zero fun h ↦ by
    subst h; rcases hx with h0 | h1
    · exact lt_irrefl 0 h0
    · exact h1 rfl
  let p0 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let equivCLM : Vec2R →L[ℝ] ℂ := p0.smulRight (1 : ℂ) + p1.smulRight Complex.I
  have hequiv : HasFDerivAt planarComplexEquiv equivCLM x := by
    have hfun : (planarComplexEquiv : Vec2R → ℂ) = fun y ↦ equivCLM y := by
      ext y; simp [equivCLM, p0, p1, Complex.real_smul]
    rw [hfun]; exact equivCLM.hasFDerivAt
  have hlog := (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ
  refine (Complex.imCLM.hasFDerivAt.comp x (hlog.comp x hequiv)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, equivCLM, p0, p1,
    Complex.real_smul, mul_one, planarComplexEquiv_apply, angleOneForm_zero, angleOneForm_one,
    smul_eq_mul]
  have hinv : ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)⁻¹ =
      (((x 0 / (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) -
        ((x 1 / (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) * Complex.I) := by
    apply inv_eq_of_mul_eq_one_right
    have hr2C : (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hr2
    push_cast; field_simp [hr2C]; ring_nf; rw [Complex.I_sq]; ring
  rw [hinv]
  simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Off the negative real branch cut, the partial derivatives of
$x \mapsto \mathrm{Im}\,\log(x_0 + i x_1)$ equal the components of `angleOneForm`. -/
theorem coordDeriv_im_log_planarComplexEquiv {x : Vec2R} (hx : 0 < x 0 ∨ x 1 ≠ 0) (j : Fin 2) :
    coordDeriv j (fun y : Vec2R ↦ (Complex.log (planarComplexEquiv y)).im) x =
      angleOneForm x j := by
  rw [coordDeriv_apply, (hasFDerivAt_im_log_planarComplexEquiv hx).fderiv]
  fin_cases j <;> simp [stdBasis_apply]

/-- Off the negative real branch cut, the partial derivatives of
$x \mapsto \mathrm{arg}(x_0 + i x_1)$ equal the components of `angleOneForm`. -/
theorem coordDeriv_arg_planarComplexEquiv {x : Vec2R} (hx : 0 < x 0 ∨ x 1 ≠ 0) (j : Fin 2) :
    coordDeriv j (fun y : Vec2R ↦ Complex.arg (planarComplexEquiv y)) x = angleOneForm x j := by
  have hfun : (fun y : Vec2R ↦ Complex.arg (planarComplexEquiv y)) =
      fun y ↦ (Complex.log (planarComplexEquiv y)).im :=
    funext fun y ↦ (im_log_planarComplexEquiv_eq_arg y).symm
  rw [hfun]; exact coordDeriv_im_log_planarComplexEquiv hx j

/-- The planar winding vector potential `angleOneForm` is smooth ($C^\infty$) on the punctured
plane $\mathbb{R}^2 \setminus \{0\}$. -/
theorem contDiffOn_angleOneForm : ContDiffOn ℝ (⊤ : ℕ∞) angleOneForm {x : Vec2R | x ≠ 0} := by
  intro x hx; refine (contDiffAt_pi.mpr fun j ↦ ?_).contDiffWithinAt
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Vec2R ↦ y 0) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
      (n := (⊤ : ℕ∞))).contDiffAt
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Vec2R ↦ y 1) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
      (n := (⊤ : ℕ∞))).contDiffAt
  have hden := (h0.pow 2).add (h1.pow 2)
  have hne := vec2_sum_sq_ne_zero hx
  fin_cases j
  · exact (h1.neg.div hden hne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [angleOneForm_zero])
  · exact (h0.div hden hne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [angleOneForm_one])

/-- Away from the origin, `angleOneForm` is closed: its planar curl
$\partial_0 A_1 - \partial_1 A_0$ vanishes everywhere on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem angleOneForm_curl_eq_zero {x : Vec2R} (hx : x ≠ 0) :
    coordDeriv 0 (fun y ↦ angleOneForm y 1) x - coordDeriv 1 (fun y ↦ angleOneForm y 0) x = 0 := by
  have hr2 := vec2_sum_sq_ne_zero hx
  have hcd := (contDiffOn_angleOneForm x hx).contDiffAt (isOpen_ne.mem_nhds hx)
  have hd (j : Fin 2) : DifferentiableAt ℝ (fun y : Vec2R ↦ angleOneForm y j) x :=
    ((contDiffAt_pi.mp hcd) j).differentiableAt (by simp)
  have hc0 : coordDeriv 0 (fun y ↦ angleOneForm y 1) x =
      (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    refine coordDeriv_eq_of_hasDerivAt_line (hd 1) 0 ?_
    have hfun : (fun t : ℝ ↦ angleOneForm (x + t • stdBasis 0) 1) =
        fun t ↦ (x 0 + t) / ((x 0 + t) ^ 2 + x 1 ^ 2) := by
      ext t; simp [angleOneForm_one, stdBasis_apply]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hden : HasDerivAt (fun t : ℝ ↦ (x 0 + t) ^ 2 + x 1 ^ 2) (2 * x 0) 0 := by
      simpa using (hlin.pow 2).add_const (x 1 ^ 2)
    refine (hlin.div hden (by simpa using hr2)).congr_deriv ?_; simp; ring
  have hc1 : coordDeriv 1 (fun y ↦ angleOneForm y 0) x =
      (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    refine coordDeriv_eq_of_hasDerivAt_line (hd 0) 1 ?_
    have hfun : (fun t : ℝ ↦ angleOneForm (x + t • stdBasis 1) 0) =
        fun t ↦ -(x 1 + t) / (x 0 ^ 2 + (x 1 + t) ^ 2) := by
      ext t; simp [angleOneForm_zero, stdBasis_apply]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hden : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + (x 1 + t) ^ 2) (2 * x 1) 0 := by
      simpa using (hlin.pow 2).const_add (x 0 ^ 2)
    refine (hlin.neg.div hden (by simpa using hr2)).congr_deriv ?_; simp; ring
  rw [hc0, hc1, sub_self]

/-- The normalized line integral of `angleOneForm` around any circle of nonzero radius $r$
centered at the origin equals $1$. -/
theorem integral_angleOneForm_circle {r : ℝ} (hr : r ≠ 0) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      angleOneForm ![r * Real.cos θ, r * Real.sin θ] ⬝ᵥ
        deriv (fun t : ℝ ↦ ![r * Real.cos t, r * Real.sin t]) θ) = 1 := by
  have hint (θ : ℝ) : angleOneForm ![r * Real.cos θ, r * Real.sin θ] ⬝ᵥ
      deriv (fun t : ℝ ↦ ![r * Real.cos t, r * Real.sin t]) θ = 1 := by
    have hd : deriv (fun t : ℝ ↦ ![r * Real.cos t, r * Real.sin t]) θ =
        ![-r * Real.sin θ, r * Real.cos θ] := by
      have hc : ∀ j : Fin 2, HasDerivAt (fun t : ℝ ↦ (![r * Real.cos t, r * Real.sin t] : Vec2R) j)
          ((![-r * Real.sin θ, r * Real.cos θ] : Vec2R) j) θ := fun j ↦ by
        fin_cases j
        · simpa [neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
        · simpa using (Real.hasDerivAt_sin θ).const_mul r
      have hfd := (hasFDerivAt_pi.mpr fun j ↦ (hc j).hasFDerivAt).hasDerivAt
      have hfun : (fun x : ℝ ↦ fun i : Fin 2 ↦ (![r * Real.cos x, r * Real.sin x] : Vec2R) i) =
          fun x ↦ ![r * Real.cos x, r * Real.sin x] := rfl
      rw [hfun] at hfd
      exact (hfd.congr_deriv (by ext j; fin_cases j <;> simp)).deriv
    rw [hd]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, angleOneForm_zero, angleOneForm_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hden : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hden]
    calc -(r * Real.sin θ) / r ^ 2 * (-r * Real.sin θ) + r * Real.cos θ / r ^ 2 * (r * Real.cos θ)
        = (r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2)) / r ^ 2 := by ring
      _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, div_self (pow_ne_zero 2 hr)]
  simp only [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)

/-- Although `angleOneForm` has vanishing curl on $\mathbb{R}^2 \setminus \{0\}$, it is not exact
on $\mathbb{R}^2 \setminus \{0\}$: no single-valued differentiable function on the punctured plane
has gradient equal to `angleOneForm`. -/
theorem not_exists_potential_angleOneForm :
    ¬ ∃ f : Vec2R → ℝ, ∀ x ≠ 0, DifferentiableAt ℝ f x ∧
      ∀ j : Fin 2, coordDeriv j f x = angleOneForm x j := by
  rintro ⟨f, hf⟩
  let γ : ℝ → Vec2R := fun θ ↦ ![Real.cos θ, Real.sin θ]
  have hγ_ne (θ : ℝ) : γ θ ≠ 0 := fun h0 ↦ by
    have h1 := Real.cos_sq_add_sin_sq θ
    have hc0 : γ θ 0 = 0 := congr_fun h0 0
    have hc1 : γ θ 1 = 0 := congr_fun h0 1
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    rw [hc0, hc1] at h1; norm_num at h1
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (f ∘ γ) 1 θ := fun θ _ ↦ by
    obtain ⟨hf_diff, hf_grad⟩ := hf (γ θ) (hγ_ne θ)
    have hγ_has : HasDerivAt γ ![-Real.sin θ, Real.cos θ] θ := by
      have hc : ∀ j : Fin 2, HasDerivAt (fun t ↦ γ t j) ((![-Real.sin θ, Real.cos θ] : Vec2R) j)
          θ := fun j ↦ by
        fin_cases j
        · exact Real.hasDerivAt_cos θ
        · exact Real.hasDerivAt_sin θ
      have hfd := (hasFDerivAt_pi.mpr fun j ↦ (hc j).hasFDerivAt).hasDerivAt
      have hfun : (fun x : ℝ ↦ fun i : Fin 2 ↦ γ x i) = γ := rfl
      rw [hfun] at hfd
      exact hfd.congr_deriv (by ext j; fin_cases j <;> simp)
    refine (hf_diff.hasFDerivAt.comp_hasDerivAt θ hγ_has).congr_deriv ?_
    have hv : (![-Real.sin θ, Real.cos θ] : Vec2R) =
        (-Real.sin θ) • stdBasis 0 + Real.cos θ • stdBasis 1 := by
      ext j; fin_cases j <;> simp [stdBasis_apply]
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← coordDeriv_apply,
      ← coordDeriv_apply, hf_grad 0, hf_grad 1]
    simp only [γ, angleOneForm_zero, angleOneForm_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_sq_add_sin_sq, div_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  have hper : γ (2 * Real.pi) = γ 0 := by ext j; fin_cases j <;> simp [γ]
  rw [Function.comp_apply, Function.comp_apply, hper, sub_self] at hint
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint
  linarith [Real.pi_pos]

/-- For any differentiable closed planar curve $\gamma : [a, b] \to \mathbb{R}^2 \setminus \{0\}$
with integrable derivative, the contour winding number `TauCeti.Contour.windingNumber` of
$t \mapsto \gamma_0(t) + i \gamma_1(t)$ around $0$ equals the normalized line integral of
`angleOneForm`. -/
theorem windingNumber_planarComplexEquiv_eq_integral_angleOneForm
    {γ : ℝ → Vec2R} {a b : ℝ} (hγ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ γ t)
    (hderiv_int : IntervalIntegrable (deriv γ) volume a b) (hclosed : γ a = γ b)
    (havoid : ∀ t ∈ Set.uIcc a b, γ t ≠ 0) :
    TauCeti.Contour.windingNumber (fun t ↦ planarComplexEquiv (γ t)) a b 0 =
      (((2 * Real.pi)⁻¹ * ∫ t in a..b, angleOneForm (γ t) ⬝ᵥ deriv γ t : ℝ) : ℂ) := by
  let γC : ℝ → ℂ := fun t ↦ planarComplexEquiv (γ t)
  let equivCLM : Vec2R →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight (1 : ℂ) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight Complex.I
  have hequiv (v : Vec2R) : equivCLM v = planarComplexEquiv v := by
    simp [equivCLM, planarComplexEquiv_apply, Complex.real_smul]
  have hγC_eq : γC = equivCLM ∘ γ := funext fun t ↦ (hequiv (γ t)).symm
  have hγC_cont : ContinuousOn γC (Set.uIcc a b) :=
    hγC_eq ▸ equivCLM.continuous.comp_continuousOn fun t ht ↦
      (hγ t ht).continuousAt.continuousWithinAt
  have hγC_avoid : ∀ t ∈ Set.uIcc a b, γC t ≠ 0 := fun t ht h0 ↦
    havoid t ht (planarComplexEquiv.injective (by simpa [γC] using h0))
  have hγC_deriv : ∀ t ∈ Set.uIcc a b, deriv γC t = planarComplexEquiv (deriv γ t) := fun t ht ↦ by
    rw [hγC_eq, (equivCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht).hasDerivAt).deriv, hequiv]
  have hγC_deriv_int : IntervalIntegrable (fun t ↦ deriv γC t) volume a b :=
    (intervalIntegrable_comp_clm equivCLM hderiv_int).congr fun t ht ↦
      (hequiv (deriv γ t)).trans (hγC_deriv t (Set.uIoc_subset_uIcc ht)).symm
  have hf_int := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγC_cont hγC_avoid
    hγC_deriv_int
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγC_cont hγC_avoid hf_int]
  let rad : ℝ → ℝ := fun t ↦ (γ t 0 * deriv γ t 0 + γ t 1 * deriv γ t 1) / (γ t 0 ^ 2 + γ t 1 ^ 2)
  let ang : ℝ → ℝ := fun t ↦ angleOneForm (γ t) ⬝ᵥ deriv γ t
  have hsplit : Set.EqOn (fun t ↦ (γC t - 0)⁻¹ * deriv γC t)
      (fun t ↦ (rad t : ℂ) + (ang t : ℂ) * Complex.I) (Set.uIcc a b) := by
    intro t ht; dsimp only
    have hr2C : (γ t 0 : ℂ) ^ 2 + (γ t 1 : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast vec2_sum_sq_ne_zero (havoid t ht)
    rw [sub_zero, hγC_deriv t ht]
    simp only [γC, planarComplexEquiv_apply, rad, ang, dotProduct, Fin.sum_univ_two, Fin.isValue,
      angleOneForm_zero, angleOneForm_one]
    have hinv : ((γ t 0 : ℂ) + (γ t 1 : ℂ) * Complex.I)⁻¹ =
        ((γ t 0 : ℂ) - (γ t 1 : ℂ) * Complex.I) / ((γ t 0 : ℂ) ^ 2 + (γ t 1 : ℂ) ^ 2) := by
      apply inv_eq_of_mul_eq_one_right
      field_simp [hr2C]; ring_nf; rw [Complex.I_sq]; ring
    rw [hinv]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hf_int_eq := hf_int.congr fun t ht ↦ hsplit (Set.uIoc_subset_uIcc ht)
  have hrad_int : IntervalIntegrable rad volume a b :=
    (intervalIntegrable_comp_clm Complex.reCLM hf_int_eq).congr fun t _ ↦ by simp
  have hang_int : IntervalIntegrable ang volume a b :=
    (intervalIntegrable_comp_clm Complex.imCLM hf_int_eq).congr fun t _ ↦ by simp
  have hrad_zero : ∫ t in a..b, rad t = 0 := by
    have hg_deriv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s ↦ (2 : ℝ)⁻¹ * Real.log (γ s 0 ^ 2 + γ s 1 ^ 2)) (rad t) t := by
      intro t ht
      have hp (j : Fin 2) : HasDerivAt (fun s ↦ γ s j) (deriv γ t j) t :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
          t (hγ t ht).hasDerivAt
      have hsq : HasDerivAt (fun s ↦ γ s 0 ^ 2 + γ s 1 ^ 2)
          (2 * γ t 0 * deriv γ t 0 + 2 * γ t 1 * deriv γ t 1) t := by
        refine (((hp 0).pow 2).add ((hp 1).pow 2)).congr_deriv ?_; norm_num
      refine ((hsq.log (vec2_sum_sq_ne_zero (havoid t ht))).const_mul (2 : ℝ)⁻¹).congr_deriv ?_
      simp only [rad]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hrad_int]; simp [hclosed]
  have hradC : IntervalIntegrable (fun t ↦ (rad t : ℂ)) volume a b :=
    intervalIntegrable_comp_clm Complex.ofRealCLM hrad_int
  have hangC : IntervalIntegrable (fun t ↦ (ang t : ℂ) * Complex.I) volume a b :=
    (intervalIntegrable_comp_clm Complex.ofRealCLM hang_int).mul_const Complex.I
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add hradC hangC,
    intervalIntegral.integral_ofReal, hrad_zero, ofReal_zero, zero_add,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp [hpi, Complex.I_ne_zero]; rfl

/-- Real-part form of `windingNumber_planarComplexEquiv_eq_integral_angleOneForm`. -/
theorem re_windingNumber_planarComplexEquiv_eq_integral_angleOneForm
    {γ : ℝ → Vec2R} {a b : ℝ} (hγ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ γ t)
    (hderiv_int : IntervalIntegrable (deriv γ) volume a b) (hclosed : γ a = γ b)
    (havoid : ∀ t ∈ Set.uIcc a b, γ t ≠ 0) :
    (TauCeti.Contour.windingNumber (fun t ↦ planarComplexEquiv (γ t)) a b 0).re =
      (2 * Real.pi)⁻¹ * ∫ t in a..b, angleOneForm (γ t) ⬝ᵥ deriv γ t := by
  rw [windingNumber_planarComplexEquiv_eq_integral_angleOneForm hγ hderiv_int hclosed havoid,
    Complex.ofReal_re]

private lemma planarComplexEquiv_circle_eq_circleMap (c : Vec2R) (R : ℝ) :
    (fun θ ↦ planarComplexEquiv ![c 0 + R * Real.cos θ, c 1 + R * Real.sin θ]) =
      circleMap (planarComplexEquiv c) R := by
  ext θ; rw [circleMap, Complex.exp_mul_I]
  simp only [planarComplexEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

/-- Instantiation of `TauCeti.Contour.windingNumber_circleMap_center_eq_one` for a planar circle
of nonzero radius $R$ centered at $c \in \mathbb{R}^2$. -/
theorem windingNumber_planarCircle_center (c : Vec2R) {R : ℝ} (hR : R ≠ 0) :
    TauCeti.Contour.windingNumber
      (fun θ ↦ planarComplexEquiv ![c 0 + R * Real.cos θ, c 1 + R * Real.sin θ])
      0 (2 * Real.pi) (planarComplexEquiv c) = 1 := by
  rw [planarComplexEquiv_circle_eq_circleMap]
  exact TauCeti.Contour.windingNumber_circleMap_center_eq_one hR

/-- Instantiation of `TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt`: a planar circle
winds once around any obstacle point strictly inside its disc. -/
theorem windingNumber_planarCircle_inside (c w : Vec2R) {R : ℝ}
    (hw : dist (planarComplexEquiv w) (planarComplexEquiv c) < R) :
    TauCeti.Contour.windingNumber
      (fun θ ↦ planarComplexEquiv ![c 0 + R * Real.cos θ, c 1 + R * Real.sin θ])
      0 (2 * Real.pi) (planarComplexEquiv w) = 1 := by
  rw [planarComplexEquiv_circle_eq_circleMap]
  exact TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hw

/-- Instantiation of `TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist`: a planar circle
has winding number $0$ around any obstacle point strictly outside its disc. -/
theorem windingNumber_planarCircle_outside (c w : Vec2R) {R : ℝ} (hR : 0 ≤ R)
    (hw : R < dist (planarComplexEquiv w) (planarComplexEquiv c)) :
    TauCeti.Contour.windingNumber
      (fun θ ↦ planarComplexEquiv ![c 0 + R * Real.cos θ, c 1 + R * Real.sin θ])
      0 (2 * Real.pi) (planarComplexEquiv w) = 0 := by
  rw [planarComplexEquiv_circle_eq_circleMap]
  exact TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hR hw

/-! ### Complex-Plane Angle 1-Form and Stokes' Theorem -/

/-- Complex-plane differential $1$-form
$\omega(z) = \frac{-y\,\mathrm{d}x + x\,\mathrm{d}y}{x^2 + y^2}$ ($z = x + i y$) corresponding to
`angleOneForm` on $\mathbb{C} \setminus \{0\}$. -/
noncomputable def angleComplexOneForm (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
    ((-z.im / Complex.normSq z) • Complex.reCLM + (z.re / Complex.normSq z) • Complex.imCLM)

theorem angleComplexOneForm_def :
    angleComplexOneForm = fun z : ℂ ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
        ((-z.im / Complex.normSq z) • Complex.reCLM +
          (z.re / Complex.normSq z) • Complex.imCLM) := by rfl

@[simp, grind =]
theorem angleComplexOneForm_apply (z : ℂ) (v : Fin 1 → ℂ) :
    angleComplexOneForm z v = (-z.im * (v 0).re + z.re * (v 0).im) / Complex.normSq z := by
  simp [angleComplexOneForm]; ring

/-- Evaluation of `angleComplexOneForm` at $z \in \mathbb{C}$ on tangent vector $w \in \mathbb{C}$
equals the Euclidean pairing of `angleOneForm` under `planarComplexEquiv`. -/
theorem angleComplexOneForm_eq_angleOneForm (z w : ℂ) :
    angleComplexOneForm z (fun _ ↦ w) =
      angleOneForm (planarComplexEquiv.symm z) ⬝ᵥ planarComplexEquiv.symm w := by
  simp only [angleComplexOneForm_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
    angleOneForm_zero, angleOneForm_one, planarComplexEquiv_symm_apply_zero,
    planarComplexEquiv_symm_apply_one, Complex.normSq_apply]
  ring

/-- Pullback of `angleComplexOneForm` along `planarComplexEquiv` equals `angleOneForm`. -/
theorem angleComplexOneForm_planarComplexEquiv (x v : Vec2R) :
    angleComplexOneForm (planarComplexEquiv x) (fun _ ↦ planarComplexEquiv v) =
      angleOneForm x ⬝ᵥ v := by
  rw [angleComplexOneForm_eq_angleOneForm, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- Away from the origin, `angleComplexOneForm` is $C^n$-smooth for every
$n \in \mathbb{N}^\infty_\omega$ (in particular $C^1$ and $C^\infty$). -/
theorem contDiffAt_angleComplexOneForm {n : WithTop ℕ∞} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ n angleComplexOneForm z := by
  have hdecomp : angleComplexOneForm = fun y : ℂ ↦
      (-y.im / Complex.normSq y) •
        ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM +
      (y.re / Complex.normSq y) •
        ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM := by
    ext y v
    simp only [angleComplexOneForm_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hreV :
        (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM) v =
          (v 0).re := rfl
    have himV :
        (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM) v =
          (v 0).im := rfl
    rw [hreV, himV]
    ring
  rw [hdecomp]
  have hre : ContDiffAt ℝ n (fun y : ℂ ↦ y.re) z := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ n (fun y : ℂ ↦ y.im) z := Complex.imCLM.contDiff.contDiffAt
  have hns : ContDiffAt ℝ n Complex.normSq z := by
    have hfun : Complex.normSq = fun y : ℂ ↦ y.re * y.re + y.im * y.im := by
      ext y; simp [Complex.normSq_apply]
    rw [hfun]
    exact (hre.mul hre).add (him.mul him)
  have hne : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  exact ((him.neg.div hns hne).smul contDiffAt_const).add
    ((hre.div hns hne).smul contDiffAt_const)

/-- `angleComplexOneForm` is $C^n$-smooth on the punctured complex plane
$\mathbb{C} \setminus \{0\}$. -/
theorem contDiffOn_angleComplexOneForm {n : WithTop ℕ∞} :
    ContDiffOn ℝ n angleComplexOneForm {z : ℂ | z ≠ 0} :=
  fun _ hz ↦ (contDiffAt_angleComplexOneForm hz).contDiffWithinAt

/-- On $\mathbb{C} \setminus \{0\}$, `angleComplexOneForm` is closed: its exterior derivative
vanishes identically (`extDeriv angleComplexOneForm z = 0` for all $z \neq 0$). -/
theorem extDeriv_angleComplexOneForm_eq_zero {z : ℂ} (hz : z ≠ 0) :
    extDeriv angleComplexOneForm z = 0 := by
  have hdiff : DifferentiableAt ℝ angleComplexOneForm z :=
    (contDiffAt_angleComplexOneForm (n := 1) hz).differentiableAt one_ne_zero
  have hre : ContDiffAt ℝ 1 (fun y : ℂ ↦ y.re) z := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ 1 (fun y : ℂ ↦ y.im) z := Complex.imCLM.contDiff.contDiffAt
  have hns : ContDiffAt ℝ 1 Complex.normSq z := by
    have hfun : Complex.normSq = fun y : ℂ ↦ y.re * y.re + y.im * y.im := by
      ext y; simp [Complex.normSq_apply]
    rw [hfun]
    exact (hre.mul hre).add (him.mul him)
  have hne : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  let f₀ : ℂ → ℝ := fun y ↦ -y.im / Complex.normSq y
  let f₁ : ℂ → ℝ := fun y ↦ y.re / Complex.normSq y
  have hf₀ : DifferentiableAt ℝ f₀ z := (him.neg.div hns hne).differentiableAt one_ne_zero
  have hf₁ : DifferentiableAt ℝ f₁ z := (hre.div hns hne).differentiableAt one_ne_zero
  have hr2 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    simpa [Complex.normSq_apply, sq] using hne
  have hd1 : fderiv ℝ f₁ z 1 = (z.im ^ 2 - z.re ^ 2) / (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • (1 : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add z
    have hf₁' : HasFDerivAt f₁ (fderiv ℝ f₁ z) (z + (0 : ℝ) • (1 : ℂ)) := by
      simpa using hf₁.hasFDerivAt
    have hcomp : HasDerivAt (f₁ ∘ fun t : ℝ ↦ z + t • (1 : ℂ)) (fderiv ℝ f₁ z 1) 0 := by
      simpa using hf₁'.comp_hasDerivAt 0 hline
    have hval : HasDerivAt (f₁ ∘ fun t : ℝ ↦ z + t • (1 : ℂ))
        ((z.im ^ 2 - z.re ^ 2) / (z.re ^ 2 + z.im ^ 2) ^ 2) 0 := by
      have hfun : (f₁ ∘ fun t : ℝ ↦ z + t • (1 : ℂ)) =
          fun t ↦ (z.re + t) / ((z.re + t) ^ 2 + z.im ^ 2) := by
        ext t
        simp [f₁, Complex.normSq_apply, Complex.real_smul, sq]
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ ↦ z.re + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add z.re
      have hden : HasDerivAt (fun t : ℝ ↦ (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) 0 := by
        simpa using (hlin.pow 2).add_const (z.im ^ 2)
      refine (hlin.div hden (by simpa using hr2)).congr_deriv ?_
      simp; ring
    exact hcomp.unique hval
  have hdI : fderiv ℝ f₀ z Complex.I = (z.im ^ 2 - z.re ^ 2) / (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add z
    have hf₀' : HasFDerivAt f₀ (fderiv ℝ f₀ z) (z + (0 : ℝ) • Complex.I) := by
      simpa using hf₀.hasFDerivAt
    have hcomp : HasDerivAt (f₀ ∘ fun t : ℝ ↦ z + t • Complex.I) (fderiv ℝ f₀ z Complex.I) 0 := by
      simpa using hf₀'.comp_hasDerivAt 0 hline
    have hval : HasDerivAt (f₀ ∘ fun t : ℝ ↦ z + t • Complex.I)
        ((z.im ^ 2 - z.re ^ 2) / (z.re ^ 2 + z.im ^ 2) ^ 2) 0 := by
      have hfun : (f₀ ∘ fun t : ℝ ↦ z + t • Complex.I) =
          fun t ↦ -(z.im + t) / (z.re ^ 2 + (z.im + t) ^ 2) := by
        ext t
        simp [f₀, Complex.normSq_apply, Complex.real_smul, sq]
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ ↦ z.im + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add z.im
      have hden : HasDerivAt (fun t : ℝ ↦ z.re ^ 2 + (z.im + t) ^ 2) (2 * z.im) 0 := by
        simpa using (hlin.pow 2).const_add (z.re ^ 2)
      refine (hlin.neg.div hden (by simpa using hr2)).congr_deriv ?_
      simp; ring
    exact hcomp.unique hval
  have heval (w u : ℂ) :
      fderiv ℝ (fun y ↦ angleComplexOneForm y (fun _ ↦ w)) z u =
        w.re * fderiv ℝ f₀ z u + w.im * fderiv ℝ f₁ z u := by
    have hfun : (fun y ↦ angleComplexOneForm y (fun _ ↦ w)) = w.re • f₀ + w.im • f₁ := by
      ext y; simp [angleComplexOneForm_apply, f₀, f₁]; ring
    rw [hfun, fderiv_add (hf₀.const_smul w.re) (hf₁.const_smul w.im),
      fderiv_const_smul hf₀ w.re, fderiv_const_smul hf₁ w.im]
    simp [smul_eq_mul]
  have hf₀_arg (u : ℂ) :
      fderiv ℝ f₀ z u = u.re * fderiv ℝ f₀ z 1 + u.im * fderiv ℝ f₀ z Complex.I := by
    have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    have h := congrArg (fderiv ℝ f₀ z) hu
    rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  have hf₁_arg (u : ℂ) :
      fderiv ℝ f₁ z u = u.re * fderiv ℝ f₁ z 1 + u.im * fderiv ℝ f₁ z Complex.I := by
    have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    have h := congrArg (fderiv ℝ f₁ z) hu
    rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, TauCeti.extDeriv_apply_pair_of_differentiableAt hdiff (v 0) (v 1),
    heval (v 1) (v 0), heval (v 0) (v 1), hf₀_arg (v 0), hf₁_arg (v 0),
    hf₀_arg (v 1), hf₁_arg (v 1)]
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  linear_combination ((v 0).re * (v 1).im - (v 0).im * (v 1).re) * (hd1 - hdI)

private lemma circleMap_zero_eq (r θ : ℝ) :
    circleMap 0 r θ = planarComplexEquiv ![r * Real.cos θ, r * Real.sin θ] := by
  rw [circleMap, Complex.exp_mul_I]
  simp only [zero_add, planarComplexEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

private lemma circleMap_zero_mul_I_eq (r θ : ℝ) :
    circleMap 0 r θ * Complex.I = planarComplexEquiv ![-r * Real.sin θ, r * Real.cos θ] := by
  rw [circleMap_zero_eq]
  simp only [planarComplexEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Around any circle centered at the origin of nonzero radius $r$, the line integral of
`angleComplexOneForm` equals $2\pi$ (winding number $1$). -/
theorem integral_angleComplexOneForm_circle {r : ℝ} (hr : r ≠ 0) :
    (2 * Real.pi)⁻¹ *
      (∫ θ in -Real.pi..Real.pi,
        angleComplexOneForm (circleMap 0 r θ) (fun _ ↦ circleMap 0 r θ * Complex.I)) = 1 := by
  have hint (θ : ℝ) :
      angleComplexOneForm (circleMap 0 r θ) (fun _ ↦ circleMap 0 r θ * Complex.I) = 1 := by
    rw [circleMap_zero_mul_I_eq, circleMap_zero_eq, angleComplexOneForm_planarComplexEquiv]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, angleOneForm_zero, angleOneForm_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hden : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hden]
    calc -(r * Real.sin θ) / r ^ 2 * (-r * Real.sin θ) + r * Real.cos θ / r ^ 2 * (r * Real.cos θ)
        = (r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2)) / r ^ 2 := by ring
      _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, div_self (pow_ne_zero 2 hr)]
  simp only [hint, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul,
    mul_one]
  exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)

/-- Radial deformation / homotopy invariance: by Stokes' theorem on
the annulus (`TauCeti.integral_extDeriv_annulus`), for any $0 < a \le b$ the circle integral of
`angleComplexOneForm` around $|z| = b$ equals its integral around $|z| = a$. -/
theorem integral_angleComplexOneForm_annulus_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ θ in -Real.pi..Real.pi,
        angleComplexOneForm (circleMap 0 b θ) (fun _ ↦ circleMap 0 b θ * Complex.I)) =
      ∫ θ in -Real.pi..Real.pi,
        angleComplexOneForm (circleMap 0 a θ) (fun _ ↦ circleMap 0 a θ * Complex.I) := by
  have hne : ∀ z ∈ {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}, z ≠ 0 := by
    intro z hz
    simp only [Set.mem_ofPred_eq, sub_zero] at hz
    exact norm_pos_iff.mp (ha.trans_le hz.1)
  have hstokes :
      (∫ z in {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b},
          extDeriv angleComplexOneForm z ![1, Complex.I]) =
        (∫ θ in -Real.pi..Real.pi,
          angleComplexOneForm (circleMap 0 b θ) (fun _ ↦ circleMap 0 b θ * Complex.I)) -
          ∫ θ in -Real.pi..Real.pi,
            angleComplexOneForm (circleMap 0 a θ) (fun _ ↦ circleMap 0 a θ * Complex.I) :=
    TauCeti.integral_extDeriv_annulus 0 ha.le hab fun z hz ↦
      contDiffAt_angleComplexOneForm (hne z hz)
  have hzero :
      (∫ z in {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b},
        extDeriv angleComplexOneForm z ![1, Complex.I]) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [extDeriv_angleComplexOneForm_eq_zero (hne z hz)]
  rw [hzero] at hstokes
  exact sub_eq_zero.mp hstokes.symm

/-- Combined annulus deformation invariance and normalized winding number $1$ for
`angleComplexOneForm` over any annulus $0 < a \le b$ around the origin. -/
theorem windingNumber_angleComplexOneForm_annulus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (2 * Real.pi)⁻¹ *
        (∫ θ in -Real.pi..Real.pi,
          angleComplexOneForm (circleMap 0 b θ) (fun _ ↦ circleMap 0 b θ * Complex.I)) = 1 ∧
      (2 * Real.pi)⁻¹ *
        (∫ θ in -Real.pi..Real.pi,
          angleComplexOneForm (circleMap 0 a θ) (fun _ ↦ circleMap 0 a θ * Complex.I)) = 1 := by
  refine ⟨?_, integral_angleComplexOneForm_circle ha.ne'⟩
  rw [integral_angleComplexOneForm_annulus_eq ha hab]
  exact integral_angleComplexOneForm_circle ha.ne'

/-- When a closed disc $\overline{B}(z_0, r)$ contains no critical point ($0 \notin
\overline{B}(z_0, r)$), both the $2\mathrm{D}$ curl integral over the disc and the boundary
circle integral of `angleComplexOneForm` vanish. -/
theorem integral_angleComplexOneForm_closedBall_eq_zero {z₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : (0 : ℂ) ∉ Metric.closedBall z₀ r) :
    (∫ z in Metric.closedBall z₀ r, extDeriv angleComplexOneForm z ![1, Complex.I]) = 0 ∧
      (∫ θ in -Real.pi..Real.pi,
        angleComplexOneForm (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * Complex.I)) = 0 := by
  have hne : ∀ z ∈ Metric.closedBall z₀ r, z ≠ 0 := fun z hz hzx ↦ h0 (hzx ▸ hz)
  have hzero :
      (∫ z in Metric.closedBall z₀ r, extDeriv angleComplexOneForm z ![1, Complex.I]) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [extDeriv_angleComplexOneForm_eq_zero (hne z hz)]
  have hstokes :
      (∫ z in Metric.closedBall z₀ r, extDeriv angleComplexOneForm z ![1, Complex.I]) =
        ∫ θ in -Real.pi..Real.pi,
          angleComplexOneForm (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * Complex.I) :=
    TauCeti.integral_extDeriv_closedBall hr fun z hz ↦
      contDiffAt_angleComplexOneForm (hne z hz)
  exact ⟨hzero, hstokes.symm.trans hzero⟩

/-- Rectangular Green/Stokes theorem ( via
`TauCeti.integral_fderiv_sub_fderiv_Icc`): on any closed rectangle $[a_1, b_1] \times [a_2, b_2]$
avoiding the critical point $(0, 0)$, both the $2\mathrm{D}$ curl integral and the oriented
rectangular boundary integral of `angleOneForm` vanish. -/
theorem integral_angleOneForm_rect_boundary_eq_zero {a b : ℝ × ℝ} (hab : a ≤ b)
    (h0 : (0 : ℝ × ℝ) ∉ Set.Icc a b) :
    (∫ z in Set.Icc a b,
        (fderiv ℝ (fun p : ℝ × ℝ ↦ angleOneForm ![p.1, p.2] 1) z (1, 0) -
          fderiv ℝ (fun p : ℝ × ℝ ↦ angleOneForm ![p.1, p.2] 0) z (0, 1))) = 0 ∧
      (∫ s in a.1..b.1, angleOneForm ![s, a.2] 0) +
        (∫ t in a.2..b.2, angleOneForm ![b.1, t] 1) -
        (∫ s in a.1..b.1, angleOneForm ![s, b.2] 0) -
        (∫ t in a.2..b.2, angleOneForm ![a.1, t] 1) = 0 := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ≠ 0}
  let fs : ℝ × ℝ → ℝ := fun p ↦ angleOneForm ![p.1, p.2] 0
  let ft : ℝ × ℝ → ℝ := fun p ↦ angleOneForm ![p.1, p.2] 1
  have hU : IsOpen U := isOpen_ne
  have habU : Set.Icc a b ⊆ U := fun z hz hzx ↦ h0 (hzx ▸ hz)
  have hden_ne {p : ℝ × ℝ} (hp : p ∈ U) : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro hsum
    apply hp
    ext
    · change p.1 = 0; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    · change p.2 = 0; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hfs : ContDiffOn ℝ 1 fs U := fun p hp ↦ by
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ q.1) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ q.2) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt
    have hfun : fs = fun q : ℝ × ℝ ↦ -q.2 / (q.1 ^ 2 + q.2 ^ 2) := by
      ext q; simp [fs, angleOneForm_zero]
    rw [hfun]
    exact (h2.neg.div ((h1.pow 2).add (h2.pow 2)) (hden_ne hp)).contDiffWithinAt
  have hft : ContDiffOn ℝ 1 ft U := fun p hp ↦ by
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ q.1) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ q.2) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt
    have hfun : ft = fun q : ℝ × ℝ ↦ q.1 / (q.1 ^ 2 + q.2 ^ 2) := by
      ext q; simp [ft, angleOneForm_one]
    rw [hfun]
    exact (h1.div ((h1.pow 2).add (h2.pow 2)) (hden_ne hp)).contDiffWithinAt
  have hcurl : ∀ z ∈ Set.Icc a b, fderiv ℝ ft z (1, 0) - fderiv ℝ fs z (0, 1) = 0 := by
    intro z hz
    have hne := hden_ne (habU hz)
    have hftd : DifferentiableAt ℝ ft z :=
      ((hft z (habU hz)).differentiableWithinAt one_ne_zero).differentiableAt
        (hU.mem_nhds (habU hz))
    have hfsd : DifferentiableAt ℝ fs z :=
      ((hfs z (habU hz)).differentiableWithinAt one_ne_zero).differentiableAt
        (hU.mem_nhds (habU hz))
    have h1 : fderiv ℝ ft z (1, 0) = (z.2 ^ 2 - z.1 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2 := by
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • (1, 0)) (1, 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ))).const_add z
      have hftd' : HasFDerivAt ft (fderiv ℝ ft z) (z + (0 : ℝ) • ((1 : ℝ), (0 : ℝ))) := by
        simpa using hftd.hasFDerivAt
      have hcomp := hftd'.comp_hasDerivAt 0 hline
      have hval : HasDerivAt (fun t : ℝ ↦ ft (z + t • (1, 0)))
          ((z.2 ^ 2 - z.1 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2) 0 := by
        have hfun : (fun t : ℝ ↦ ft (z + t • (1, 0))) =
            fun t ↦ (z.1 + t) / ((z.1 + t) ^ 2 + z.2 ^ 2) := by
          ext t; simp [ft, angleOneForm_one]
        rw [hfun]
        have hlin : HasDerivAt (fun t : ℝ ↦ z.1 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add z.1
        have hden : HasDerivAt (fun t : ℝ ↦ (z.1 + t) ^ 2 + z.2 ^ 2) (2 * z.1) 0 := by
          simpa using (hlin.pow 2).add_const (z.2 ^ 2)
        refine (hlin.div hden (by simpa using hne)).congr_deriv ?_; simp; ring
      exact hcomp.unique hval
    have h0' : fderiv ℝ fs z (0, 1) = (z.2 ^ 2 - z.1 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2 := by
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • (0, 1)) (0, 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (1 : ℝ))).const_add z
      have hfsd' : HasFDerivAt fs (fderiv ℝ fs z) (z + (0 : ℝ) • ((0 : ℝ), (1 : ℝ))) := by
        simpa using hfsd.hasFDerivAt
      have hcomp := hfsd'.comp_hasDerivAt 0 hline
      have hval : HasDerivAt (fun t : ℝ ↦ fs (z + t • (0, 1)))
          ((z.2 ^ 2 - z.1 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2) 0 := by
        have hfun : (fun t : ℝ ↦ fs (z + t • (0, 1))) =
            fun t ↦ -(z.2 + t) / (z.1 ^ 2 + (z.2 + t) ^ 2) := by
          ext t; simp [fs, angleOneForm_zero]
        rw [hfun]
        have hlin : HasDerivAt (fun t : ℝ ↦ z.2 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add z.2
        have hden : HasDerivAt (fun t : ℝ ↦ z.1 ^ 2 + (z.2 + t) ^ 2) (2 * z.2) 0 := by
          simpa using (hlin.pow 2).const_add (z.1 ^ 2)
        refine (hlin.neg.div hden (by simpa using hne)).congr_deriv ?_; simp; ring
      exact hcomp.unique hval
    rw [h1, h0', sub_self]
  have hzero : (∫ z in Set.Icc a b, (fderiv ℝ ft z (1, 0) - fderiv ℝ fs z (0, 1))) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hcurl
  have hgreen := TauCeti.integral_fderiv_sub_fderiv_Icc hU hfs hft hab habU
  exact ⟨hzero, hgreen.symm.trans hzero⟩

/-- Iterated rectangular Stokes theorem ( via
`TauCeti.integral2_extDeriv`): on any rectangle $\mathrm{uIcc}\,a_1\,b_1 \times
\mathrm{uIcc}\,a_2\,b_2$ avoiding $(0, 0)$, both the $2\mathrm{D}$ exterior-derivative curl
integral and the four-edge boundary integral of the pullback of `angleComplexOneForm` vanish. -/
theorem integral2_angleComplexOneForm_rect_eq_zero {a₁ a₂ b₁ b₂ : ℝ}
    (h0 : (0 : ℝ × ℝ) ∉ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) :
    let P : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
    let ωR : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun p ↦
      (angleComplexOneForm (P p)).compContinuousLinearMap P
    (∫ s in a₁..b₁, ∫ t in a₂..b₂, extDeriv ωR (s, t) ![(1, 0), (0, 1)]) = 0 ∧
      ((∫ t in a₂..b₂, ωR (b₁, t) (fun _ ↦ (0, 1))) -
        ∫ t in a₂..b₂, ωR (a₁, t) (fun _ ↦ (0, 1))) -
      ((∫ s in a₁..b₁, ωR (s, b₂) (fun _ ↦ (1, 0))) -
        ∫ s in a₁..b₁, ωR (s, a₂) (fun _ ↦ (1, 0))) = 0 := by
  intro P ωR
  have hp_ne : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, P p ≠ 0 := by
    intro p hp hPp
    apply h0
    have hp0 : p = 0 := Complex.equivRealProdCLM.symm.injective (by simpa [P] using hPp)
    exact hp0 ▸ hp
  have hωR_cd : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, ContDiffAt ℝ 1 ωR p := by
    intro p hp
    have hP2 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 1) P p := P.contDiff.contDiffAt
    have hpull := ContDiffAt.differentialForm_pullback (r := (1 : WithTop ℕ∞)) hP2
      (contDiffAt_angleComplexOneForm (hp_ne p hp))
    have hfderiv : fderiv ℝ P = fun _ ↦ P := funext fun _ ↦ P.fderiv
    simpa [ωR, hfderiv] using hpull
  have hωR_curl : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂,
      extDeriv ωR p ![(1, 0), (0, 1)] = 0 := by
    intro p hp
    have hdiff : DifferentiableAt ℝ angleComplexOneForm (P p) :=
      (contDiffAt_angleComplexOneForm (n := 1) (hp_ne p hp)).differentiableAt one_ne_zero
    have hpb := P.extDeriv_pullback hdiff (x := p)
    rw [hpb, extDeriv_angleComplexOneForm_eq_zero (hp_ne p hp)]
    simp
  have hzero : (∫ s in a₁..b₁, ∫ t in a₂..b₂, extDeriv ωR (s, t) ![(1, 0), (0, 1)]) = 0 := by
    have hinner : ∀ s ∈ Set.uIcc a₁ b₁,
        (∫ t in a₂..b₂, extDeriv ωR (s, t) ![(1, 0), (0, 1)]) = 0 := by
      intro s hs
      rw [intervalIntegral.integral_congr fun t ht ↦ hωR_curl (s, t) ⟨hs, ht⟩]
      exact intervalIntegral.integral_zero
    rw [intervalIntegral.integral_congr hinner]
    exact intervalIntegral.integral_zero
  have hstokes := TauCeti.integral2_extDeriv hωR_cd
  exact ⟨hzero, hstokes.symm.trans hzero⟩

end Papers.arxiv_2202_08643
