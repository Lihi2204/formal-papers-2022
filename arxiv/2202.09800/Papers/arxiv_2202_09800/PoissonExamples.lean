module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hojoo Lee, "Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three Weierstrass
representations", arXiv:2202.09800 (v1), https://arxiv.org/abs/2202.09800. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.PseudoRiemannian.SpacelikeSurface
public import PaperLib.Analysis.Complex.WirtingerPoincare
public import Papers.arxiv_2202_09800.IntegrableSystems
public import Papers.arxiv_2202_09800.WeierstrassRepresentations
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Poisson Basis and Explicit Marginally Trapped Surface Examples in $\mathbb{L}^4$

Linear Poisson basis `(M_1, N_1), (M_2, N_2)` for `h(z) = e^{iz}`, the one-parameter family
`X_\theta` in `\langle x, x \rangle = -\cos(2\theta)`, the catenoid and light-cone
specializations, the two-parameter deformation `X_{(\alpha,\beta)}` of the hyperbolic catenoid
cousin, and counterexamples to three Section 6 printed formula discrepancies.

## Main declarations
- `exampleH`, `exampleM1`, `exampleN1`, `exampleM2`, `exampleN2`,
  `poissonBasis_linear_independent`: `e^{iz}` and independent Poisson basis solutions.
- `exampleFamilyM`, `exampleFamilyN`, `exampleDomain`,
  `isWeierstrassSecondKind_exampleFamily_exampleDomain`, `erratum_exampleFamily_zzbar_factor_two`,
  `erratum_exampleFamily_beta_typo`, `not_isWeierstrassSecondKind_exampleFamily_printed`:
  second-kind family and Section 6.1 formula-discrepancy counterexamples.
- `exampleX0`, `exampleXPiHalf`, `exampleFamilyX`, `euclideanCatenoidX`, `hyperbolicCatenoidX`,
  `exampleX0_hyperbolicCatenoidCousin`, `exampleXPiHalf_deSitterCatenoidCousin`,
  `exampleFamilyX_pi_div_four_lightCone`: quadric patches and catenoid/light-cone remarks.
- `twoParamM`, `twoParamN`, `twoParamX`, `erratum_twoParam_nondegenerate_half_factor`,
  `isWeierstrassSecondKind_twoParam`, `isMarginallyTrappedOn_twoParamX`,
  `surfaceMeanCurvatureVec_twoParamX`, `twoParam_nonvacuity`: Example 6.2 two-parameter family.

## Source correspondence
- `main.tex` (`arXiv:2202.09800v1`, Section 6): --
  ,  (--),
   (--),
   (--).

## Formalization Notes
-  (`main.tex:1314`): the printed formula for `\mathcal{N}_\theta` writes
  `\beta` in place of `\sin\theta`. The corrected formula with `\sin\theta` is formalized in
  `exampleFamilyN`, while the printed expression with an arbitrary parameter `\beta` is
  witnessed to fail the second-kind Poisson PDE for `\beta \ne 1` at `\theta = \pi/2` in
  `erratum_exampleFamily_beta_typo` and directly negated as a universal second-kind claim in
  `not_isWeierstrassSecondKind_exampleFamily_printed`.
-  (`main.tex:1319--1320`): the printed expressions for `4 \mathcal{N}_{z\bar z}`
  and `4 \mathcal{M}_{z\bar z}` omit a factor of `2` on the `\sin\theta \cos v` term; the
  discrepancy at `\theta = \pi/2, z = 0` is recorded in `erratum_exampleFamily_zzbar_factor_two`.
-  (`main.tex:1445`): the printed formula for
  `\mathcal{M}_z - (\mathrm{Re}\, h) \mathcal{N}_z` omits an overall factor of `1 / 2`; the
  discrepancy at `\alpha = \beta = 0, z = 0` is recorded in
  `erratum_twoParam_nondegenerate_half_factor`.
-/

public section
namespace Papers.arxiv_2202_09800
open scoped ComplexConjugate Topology
open Complex PseudoEuclidean Set

/-! ### 1. Separable Calculus Helpers and the Linear Poisson Basis -/
section PoissonBasis

private abbrev C2Calc {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] (φ d1 dI lap : ℂ → α) :
    Prop := ContDiff ℝ 2 φ ∧ (∀ z, fderiv ℝ φ z 1 = d1 z) ∧ (∀ z, fderiv ℝ φ z I = dI z) ∧
  (∀ z, fderiv ℝ (fun w ↦ fderiv ℝ φ w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ φ w I) z I = lap z)
private lemma sep_fderiv {f g : ℝ → ℝ} {z : ℂ} {f' g' : ℝ} (hf : HasDerivAt f f' z.re)
    (hg : HasDerivAt g g' z.im) : HasFDerivAt (fun w : ℂ ↦ f w.re * g w.im)
      ((f' * g z.im) • reCLM + (f z.re * g') • imCLM) z := ((hf.comp_hasFDerivAt z
  reCLM.hasFDerivAt).fun_mul (hg.comp_hasFDerivAt z imCLM.hasFDerivAt)).congr_fderiv
  (by ext v; simp [reCLM_apply, imCLM_apply]; ring)
private lemma sep_calc (φ : ℂ → ℝ) {f f' f'' g g' g'' : ℝ → ℝ} (hφ : ∀ z, φ z = f z.re * g z.im)
    (hf2 : ContDiff ℝ 2 f) (hg2 : ContDiff ℝ 2 g) (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf' : ∀ u, HasDerivAt f' (f'' u) u) (hg : ∀ v, HasDerivAt g (g' v) v)
    (hg' : ∀ v, HasDerivAt g' (g'' v) v) : C2Calc φ (fun z ↦ f' z.re * g z.im)
      (fun z ↦ f z.re * g' z.im) (fun z ↦ f'' z.re * g z.im + f z.re * g'' z.im) := by
  have hfn : φ = fun w ↦ f w.re * g w.im := funext hφ
  have h1 z : fderiv ℝ φ z 1 = f' z.re * g z.im := by
    rw [hfn, (sep_fderiv (hf z.re) (hg z.im)).fderiv]; simp [reCLM_apply, imCLM_apply]
  have hI z : fderiv ℝ φ z I = f z.re * g' z.im := by
    rw [hfn, (sep_fderiv (hf z.re) (hg z.im)).fderiv]; simp [reCLM_apply, imCLM_apply]
  refine ⟨hfn ▸ (hf2.comp reCLM.contDiff).mul (hg2.comp imCLM.contDiff), h1, hI, fun z ↦ ?_⟩
  simp [h1, hI, (sep_fderiv (hf' z.re) (hg z.im)).fderiv,
    (sep_fderiv (hf z.re) (hg' z.im)).fderiv, reCLM_apply, imCLM_apply]
private lemma re_calc (φ : ℂ → ℝ) {f f' f'' : ℝ → ℝ} (hφ : ∀ z, φ z = f z.re)
    (hf2 : ContDiff ℝ 2 f) (hf : ∀ u, HasDerivAt f (f' u) u) (hf' : ∀ u, HasDerivAt f' (f'' u) u) :
    C2Calc φ (fun z ↦ f' z.re) (fun _ ↦ 0) (fun z ↦ f'' z.re) := by
  simpa only [mul_one, mul_zero, add_zero] using sep_calc φ (fun z ↦ by rw [hφ z, mul_one]) hf2
    contDiff_const hf hf' (fun v ↦ hasDerivAt_const v 1) (fun v ↦ hasDerivAt_const v 0)
private lemma im_calc (φ : ℂ → ℝ) {g g' g'' : ℝ → ℝ} (hφ : ∀ z, φ z = g z.im)
    (hg2 : ContDiff ℝ 2 g) (hg : ∀ v, HasDerivAt g (g' v) v) (hg' : ∀ v, HasDerivAt g' (g'' v) v) :
    C2Calc φ (fun _ ↦ 0) (fun z ↦ g' z.im) (fun z ↦ g'' z.im) := by
  simpa only [one_mul, zero_mul, zero_add] using sep_calc φ (fun z ↦ by rw [hφ z, one_mul])
    contDiff_const hg2 (fun u ↦ hasDerivAt_const u 1) (fun u ↦ hasDerivAt_const u 0) hg hg'
private lemma const_calc (φ : ℂ → ℝ) (c : ℝ) (hφ : ∀ z, φ z = c) :
    C2Calc φ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [show φ = fun _ ↦ c from funext hφ]; exact ⟨contDiff_const, by simp, by simp, by simp⟩
private lemma fderiv_pi_apply {Y : ℂ → Fin 4 → ℝ} (hY : ∀ z, DifferentiableAt ℝ Y z)
    (z v : ℂ) (i : Fin 4) : fderiv ℝ Y z v i = fderiv ℝ (fun w ↦ Y w i) z v := by
  change ContinuousLinearMap.proj (R := ℝ) i (fderiv ℝ Y z v) =
    fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) i ∘ Y) z v
  rw [((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp z (hY z).hasFDerivAt).fderiv]; rfl
private lemma fin4_calc {X : ℂ → Fin 4 → ℝ} {a0 a1 a2 a3 b0 b1 b2 b3 l0 l1 l2 l3 : ℂ → ℝ}
    (h0 : C2Calc (fun z ↦ X z 0) a0 b0 l0) (h1 : C2Calc (fun z ↦ X z 1) a1 b1 l1)
    (h2 : C2Calc (fun z ↦ X z 2) a2 b2 l2) (h3 : C2Calc (fun z ↦ X z 3) a3 b3 l3) :
    C2Calc X (fun z ↦ ![a0 z, a1 z, a2 z, a3 z]) (fun z ↦ ![b0 z, b1 z, b2 z, b3 z])
      (fun z ↦ ![l0 z, l1 z, l2 z, l3 z]) := by
  have hCD : ContDiff ℝ 2 X := contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> [exact h0.1; exact h1.1; exact h2.1; exact h3.1]
  have hXd z := hCD.differentiable (by decide) z
  have hdd v z : DifferentiableAt ℝ (fun w ↦ fderiv ℝ X w v) z := ((hCD.contDiffAt.fderiv_right
    (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hf v i : (fun w ↦ fderiv ℝ X w v i) = fun w ↦ fderiv ℝ (fun y ↦ X y i) w v :=
    funext fun w ↦ fderiv_pi_apply hXd w v i
  refine ⟨hCD, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩ <;> ext i
  · rw [fderiv_pi_apply hXd]; fin_cases i <;>
      [exact h0.2.1 z; exact h1.2.1 z; exact h2.2.1 z; exact h3.2.1 z]
  · rw [fderiv_pi_apply hXd]; fin_cases i <;>
      [exact h0.2.2.1 z; exact h1.2.2.1 z; exact h2.2.2.1 z; exact h3.2.2.1 z]
  · rw [Pi.add_apply, fderiv_pi_apply (hdd 1), fderiv_pi_apply (hdd I), hf 1, hf I]
    fin_cases i <;> [exact h0.2.2.2 z; exact h1.2.2.2 z; exact h2.2.2.2 z; exact h3.2.2.2 z]
private lemma re_prod_calc (φ : ℂ → ℝ) {f f' g g' : ℝ → ℝ} (hφ : ∀ z, φ z = f z.re * g z.re)
    (hf2 : ContDiff ℝ 2 f) (hg2 : ContDiff ℝ 2 g) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (-g t) t) : C2Calc φ (fun z ↦ f' z.re * g z.re + f z.re * g' z.re)
      (fun _ ↦ 0) (fun z ↦ 2 * f' z.re * g' z.re) := re_calc φ hφ (hf2.mul hg2)
  (fun t ↦ (hf t).fun_mul (hg t)) (f'' := fun t ↦ 2 * f' t * g' t)
  fun t ↦ (((hf' t).fun_mul (hg t)).fun_add ((hf t).fun_mul (hg' t))).congr_deriv (by ring)
private lemma im_prod_calc (φ : ℂ → ℝ) {f f' g g' : ℝ → ℝ} (hφ : ∀ z, φ z = f z.im * g z.im)
    (hf2 : ContDiff ℝ 2 f) (hg2 : ContDiff ℝ 2 g) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (-g t) t) : C2Calc φ (fun _ ↦ 0)
      (fun z ↦ f' z.im * g z.im + f z.im * g' z.im) (fun z ↦ 2 * f' z.im * g' z.im) :=
  im_calc φ hφ (hf2.mul hg2) (fun t ↦ (hf t).fun_mul (hg t)) (g'' := fun t ↦ 2 * f' t * g' t)
    fun t ↦ (((hf' t).fun_mul (hg t)).fun_add ((hf t).fun_mul (hg' t))).congr_deriv (by ring)
private lemma hd_ncos (u : ℝ) : HasDerivAt (fun x ↦ -Real.cos x) (Real.sin u) u := by
  simpa using (Real.hasDerivAt_cos u).fun_neg
private lemma hd_nsin (u : ℝ) : HasDerivAt (fun x ↦ -Real.sin x) (-Real.cos u) u :=
  (Real.hasDerivAt_sin u).fun_neg

/-- Normalized holomorphic function `h(z) = e^{iz}` for the explicit Poisson examples. -/
noncomputable def exampleH (z : ℂ) : ℂ := Complex.exp (I * z)
lemma exampleH_def : exampleH = fun z ↦ Complex.exp (I * z) := by rfl
@[simp, grind =] lemma exampleH_apply (z : ℂ) : exampleH z = Complex.exp (I * z) := by rfl
/-- Nowhere vanishing of `exampleH` on `ℂ`. -/
theorem exampleH_ne_zero (z : ℂ) : exampleH z ≠ 0 := Complex.exp_ne_zero _
/-- Holomorphicity of `exampleH` on `ℂ`. -/
theorem differentiable_exampleH : Differentiable ℂ exampleH := (differentiable_id.const_mul I).cexp
/-- Vanishing of `h_{\bar z} = 0` for `exampleH`. -/
theorem wirtingerBarZ_exampleH (z : ℂ) : wirtingerBarZ exampleH z = 0 :=
  wirtingerBarZ_eq_zero_of_differentiableAt (differentiable_exampleH z)
/-- Real part `(exampleH z).re = e^{-Im z} cos(Re z)`. -/
theorem exampleH_re (z : ℂ) : (exampleH z).re = Real.exp (-z.im) * Real.cos z.re := by
  rw [exampleH_apply, Complex.exp_re]; simp
/-- Imaginary part `(exampleH z).im = e^{-Im z} sin(Re z)`. -/
theorem exampleH_im (z : ℂ) : (exampleH z).im = Real.exp (-z.im) * Real.sin z.re := by
  rw [exampleH_apply, Complex.exp_im]; simp

/-- First basis potential `M_1(u, v) = sinh u sin u`. -/
noncomputable def exampleM1 (z : ℂ) : ℝ := Real.sinh z.re * Real.sin z.re
/-- First basis potential `N_1(u, v) = e^v cosh u`. -/
noncomputable def exampleN1 (z : ℂ) : ℝ := Real.exp z.im * Real.cosh z.re
/-- Second basis potential `M_2(u, v) = -cos u cos v`. -/
noncomputable def exampleM2 (z : ℂ) : ℝ := -Real.cos z.re * Real.cos z.im
/-- Second basis potential `N_2(u, v) = e^v sin v`. -/
noncomputable def exampleN2 (z : ℂ) : ℝ := Real.exp z.im * Real.sin z.im
lemma exampleM1_def : exampleM1 = fun z ↦ Real.sinh z.re * Real.sin z.re := by rfl
lemma exampleN1_def : exampleN1 = fun z ↦ Real.exp z.im * Real.cosh z.re := by rfl
lemma exampleM2_def : exampleM2 = fun z ↦ -Real.cos z.re * Real.cos z.im := by rfl
lemma exampleN2_def : exampleN2 = fun z ↦ Real.exp z.im * Real.sin z.im := by rfl
@[simp, grind =] lemma exampleM1_apply (z : ℂ) :
    exampleM1 z = Real.sinh z.re * Real.sin z.re := by rfl
@[simp, grind =] lemma exampleN1_apply (z : ℂ) :
    exampleN1 z = Real.exp z.im * Real.cosh z.re := by rfl
@[simp, grind =] lemma exampleM2_apply (z : ℂ) :
    exampleM2 z = -Real.cos z.re * Real.cos z.im := by rfl
@[simp, grind =] lemma exampleN2_apply (z : ℂ) :
    exampleN2 z = Real.exp z.im * Real.sin z.im := by rfl
private lemma exampleM1_calc : C2Calc exampleM1
    (fun z ↦ Real.cosh z.re * Real.sin z.re + Real.sinh z.re * Real.cos z.re) (fun _ ↦ 0)
    (fun z ↦ 2 * Real.cosh z.re * Real.cos z.re) :=
  re_prod_calc exampleM1 (fun _ ↦ rfl) Real.contDiff_sinh Real.contDiff_sin
    Real.hasDerivAt_sinh Real.hasDerivAt_cosh Real.hasDerivAt_sin Real.hasDerivAt_cos
private lemma exampleN1_calc : C2Calc exampleN1 (fun z ↦ Real.sinh z.re * Real.exp z.im)
    (fun z ↦ Real.cosh z.re * Real.exp z.im)
    (fun z ↦ Real.cosh z.re * Real.exp z.im + Real.cosh z.re * Real.exp z.im) :=
  sep_calc exampleN1 (fun _ ↦ mul_comm _ _) Real.contDiff_cosh Real.contDiff_exp
    Real.hasDerivAt_cosh Real.hasDerivAt_sinh Real.hasDerivAt_exp Real.hasDerivAt_exp
private lemma exampleM2_calc : C2Calc exampleM2 (fun z ↦ Real.sin z.re * Real.cos z.im)
    (fun z ↦ -Real.cos z.re * -Real.sin z.im)
    (fun z ↦ Real.cos z.re * Real.cos z.im + -Real.cos z.re * -Real.cos z.im) :=
  sep_calc exampleM2 (fun _ ↦ rfl) Real.contDiff_cos.neg Real.contDiff_cos
    hd_ncos Real.hasDerivAt_sin Real.hasDerivAt_cos hd_nsin
private lemma exampleN2_calc : C2Calc exampleN2 (fun _ ↦ 0)
    (fun z ↦ Real.exp z.im * Real.sin z.im + Real.exp z.im * Real.cos z.im)
    (fun z ↦ 2 * Real.exp z.im * Real.cos z.im) :=
  im_prod_calc exampleN2 (fun _ ↦ rfl) Real.contDiff_exp Real.contDiff_sin
    Real.hasDerivAt_exp Real.hasDerivAt_exp Real.hasDerivAt_sin Real.hasDerivAt_cos
/-- Smoothness (`C^2`) of `exampleM1`. -/
theorem contDiff_exampleM1 : ContDiff ℝ 2 exampleM1 := exampleM1_calc.1
/-- Smoothness (`C^2`) of `exampleN1`. -/
theorem contDiff_exampleN1 : ContDiff ℝ 2 exampleN1 := exampleN1_calc.1
/-- Smoothness (`C^2`) of `exampleM2`. -/
theorem contDiff_exampleM2 : ContDiff ℝ 2 exampleM2 := exampleM2_calc.1
/-- Smoothness (`C^2`) of `exampleN2`. -/
theorem contDiff_exampleN2 : ContDiff ℝ 2 exampleN2 := exampleN2_calc.1
/-- Holomorphic Wirtinger derivative `(M_1)_z = (\cosh u \sin u + \sinh u \cos u) / 2`. -/
theorem realWirtingerZ_exampleM1 (z : ℂ) : realWirtingerZ exampleM1 z =
    ((Real.cosh z.re * Real.sin z.re + Real.sinh z.re * Real.cos z.re : ℝ) : ℂ) / 2 := by
  rw [realWirtingerZ_eq_fderiv, exampleM1_calc.2.1, exampleM1_calc.2.2.1]; simp
/-- Holomorphic Wirtinger derivative `(N_1)_z = e^v (\sinh u - i \cosh u) / 2`. -/
theorem realWirtingerZ_exampleN1 (z : ℂ) : realWirtingerZ exampleN1 z = ((Real.exp z.im *
    Real.sinh z.re : ℝ) : ℂ) / 2 - I * ((Real.exp z.im * Real.cosh z.re : ℝ) : ℂ) / 2 := by
  rw [realWirtingerZ_eq_fderiv, exampleN1_calc.2.1, exampleN1_calc.2.2.1]; push_cast; ring
/-- Holomorphic Wirtinger derivative `(M_2)_z = (\sin u \cos v - i \cos u \sin v) / 2`. -/
theorem realWirtingerZ_exampleM2 (z : ℂ) : realWirtingerZ exampleM2 z = ((Real.sin z.re *
    Real.cos z.im : ℝ) : ℂ) / 2 - I * ((Real.cos z.re * Real.sin z.im : ℝ) : ℂ) / 2 := by
  rw [realWirtingerZ_eq_fderiv, exampleM2_calc.2.1, exampleM2_calc.2.2.1]; push_cast; ring
/-- Holomorphic Wirtinger derivative `(N_2)_z = -i e^v (\sin v + \cos v) / 2`. -/
theorem realWirtingerZ_exampleN2 (z : ℂ) : realWirtingerZ exampleN2 z =
    -I * ((Real.exp z.im * (Real.sin z.im + Real.cos z.im) : ℝ) : ℂ) / 2 := by
  rw [realWirtingerZ_eq_fderiv, exampleN2_calc.2.1, exampleN2_calc.2.2.1]; push_cast; ring
private lemma zzbar_of_four {φ d1 dI lap : ℂ → ℝ} (h : C2Calc φ d1 dI lap) (z : ℂ) {r : ℝ}
    (hlap : lap z = 2 * r) : realWirtingerZZBar φ z = (r : ℂ) / 2 := by
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [four_mul_realWirtingerZZBar h.1.contDiffAt, h.2.2.2, hlap]; push_cast; ring
/-- Mixed second Wirtinger derivative `(M_1)_{z\bar z} = (\cosh u \cos u) / 2`. -/
theorem realWirtingerZZBar_exampleM1 (z : ℂ) : realWirtingerZZBar exampleM1 z =
    ((Real.cosh z.re * Real.cos z.re : ℝ) : ℂ) / 2 := zzbar_of_four exampleM1_calc z (by ring)
/-- Mixed second Wirtinger derivative `(N_1)_{z\bar z} = (e^v \cosh u) / 2`. -/
theorem realWirtingerZZBar_exampleN1 (z : ℂ) : realWirtingerZZBar exampleN1 z =
    ((Real.exp z.im * Real.cosh z.re : ℝ) : ℂ) / 2 := zzbar_of_four exampleN1_calc z (by ring)
/-- Mixed second Wirtinger derivative `(M_2)_{z\bar z} = (\cos u \cos v) / 2`. -/
theorem realWirtingerZZBar_exampleM2 (z : ℂ) : realWirtingerZZBar exampleM2 z =
    ((Real.cos z.re * Real.cos z.im : ℝ) : ℂ) / 2 := zzbar_of_four exampleM2_calc z (by ring)
/-- Mixed second Wirtinger derivative `(N_2)_{z\bar z} = (e^v \cos v) / 2`. -/
theorem realWirtingerZZBar_exampleN2 (z : ℂ) : realWirtingerZZBar exampleN2 z =
    ((Real.exp z.im * Real.cos z.im : ℝ) : ℂ) / 2 := zzbar_of_four exampleN2_calc z (by ring)
private lemma cexp_neg_mul_cexp (v : ℝ) : Complex.exp (-(v : ℂ)) * Complex.exp (v : ℂ) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
/-- Complex Poisson identity `(M_1)_{z\bar z} = (\mathrm{Re}\, h) (N_1)_{z\bar z}`. -/
theorem realWirtingerZZBar_exampleM1_eq (z : ℂ) :
    realWirtingerZZBar exampleM1 z = ((exampleH z).re : ℂ) * realWirtingerZZBar exampleN1 z := by
  rw [realWirtingerZZBar_exampleM1, realWirtingerZZBar_exampleN1, exampleH_re]; push_cast
  linear_combination (-Complex.cos z.re * Complex.cosh z.re / 2) * cexp_neg_mul_cexp z.im
/-- Complex Poisson identity `(M_2)_{z\bar z} = (\mathrm{Re}\, h) (N_2)_{z\bar z}`. -/
theorem realWirtingerZZBar_exampleM2_eq (z : ℂ) :
    realWirtingerZZBar exampleM2 z = ((exampleH z).re : ℂ) * realWirtingerZZBar exampleN2 z := by
  rw [realWirtingerZZBar_exampleM2, realWirtingerZZBar_exampleN2, exampleH_re]; push_cast
  linear_combination (-Complex.cos z.re * Complex.cos z.im / 2) * cexp_neg_mul_cexp z.im
/-- Real Poisson equation `(M_1)_{uu} + (M_1)_{vv} = (\mathrm{Re}\, h)((N_1)_{uu} + (N_1)_{vv})`. -/
theorem laplacian_exampleM1_eq (z : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ exampleM1 w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ exampleM1 w I) z I = (exampleH z).re *
    (fderiv ℝ (fun w ↦ fderiv ℝ exampleN1 w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ exampleN1 w I) z I) :=
  (realWirtingerZZBar_eq_re_mul_iff_laplacian contDiff_exampleM1.contDiffAt
    contDiff_exampleN1.contDiffAt).mp (realWirtingerZZBar_exampleM1_eq z)
/-- Real Poisson equation `(M_2)_{uu} + (M_2)_{vv} = (\mathrm{Re}\, h)((N_2)_{uu} + (N_2)_{vv})`. -/
theorem laplacian_exampleM2_eq (z : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ exampleM2 w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ exampleM2 w I) z I = (exampleH z).re *
    (fderiv ℝ (fun w ↦ fderiv ℝ exampleN2 w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ exampleN2 w I) z I) :=
  (realWirtingerZZBar_eq_re_mul_iff_laplacian contDiff_exampleM2.contDiffAt
    contDiff_exampleN2.contDiffAt).mp (realWirtingerZZBar_exampleM2_eq z)
/-- Linear independence over `ℝ` of the two Poisson basis solutions `(M_1, N_1)` and `(M_2,
N_2)`. -/
theorem poissonBasis_linear_independent {c₁ c₂ : ℝ}
    (hM : ∀ z : ℂ, c₁ * exampleM1 z + c₂ * exampleM2 z = 0)
    (hN : ∀ z : ℂ, c₁ * exampleN1 z + c₂ * exampleN2 z = 0) : c₁ = 0 ∧ c₂ = 0 :=
  ⟨by simpa using hN 0, by simpa using hM 0⟩
end PoissonBasis

/-! ### 2. One-Parameter Second-Kind Family, Domains, and Discrepancy Counterexamples -/
section ExampleFamilyData

/-- One-parameter potential `M_\theta(z) = \cos\theta M_1(z) + \sin\theta M_2(z)`. -/
noncomputable def exampleFamilyM (θ : ℝ) (z : ℂ) : ℝ :=
  Real.cos θ * exampleM1 z + Real.sin θ * exampleM2 z
/-- One-parameter potential `N_\theta(z) = \cos\theta N_1(z) + \sin\theta N_2(z)` (correcting
unbound `\beta` in the source formula to `\sin\theta`). -/
noncomputable def exampleFamilyN (θ : ℝ) (z : ℂ) : ℝ :=
  Real.cos θ * exampleN1 z + Real.sin θ * exampleN2 z
lemma exampleFamilyM_def (θ : ℝ) :
    exampleFamilyM θ = fun z ↦ Real.cos θ * exampleM1 z + Real.sin θ * exampleM2 z := by rfl
lemma exampleFamilyN_def (θ : ℝ) :
    exampleFamilyN θ = fun z ↦ Real.cos θ * exampleN1 z + Real.sin θ * exampleN2 z := by rfl
@[simp, grind =] lemma exampleFamilyM_apply (θ : ℝ) (z : ℂ) :
    exampleFamilyM θ z = Real.cos θ * exampleM1 z + Real.sin θ * exampleM2 z := by rfl
@[simp, grind =] lemma exampleFamilyN_apply (θ : ℝ) (z : ℂ) :
    exampleFamilyN θ z = Real.cos θ * exampleN1 z + Real.sin θ * exampleN2 z := by rfl
/-- Smoothness (`C^2`) of `exampleFamilyM θ`. -/
theorem contDiff_exampleFamilyM (θ : ℝ) : ContDiff ℝ 2 (exampleFamilyM θ) :=
  (contDiff_const.mul contDiff_exampleM1).add (contDiff_const.mul contDiff_exampleM2)
/-- Smoothness (`C^2`) of `exampleFamilyN θ`. -/
theorem contDiff_exampleFamilyN (θ : ℝ) : ContDiff ℝ 2 (exampleFamilyN θ) :=
  (contDiff_const.mul contDiff_exampleN1).add (contDiff_const.mul contDiff_exampleN2)

/-- Piecewise simply connected open domain `\Omega_\theta \subseteq \mathbb{C}`. -/
noncomputable def exampleDomain (θ : ℝ) : Set ℂ :=
  if θ ∈ Set.Ico 0 (Real.pi / 4) then Set.univ
  else if θ = Real.pi / 4 then {z : ℂ | 0 < z.re ∧ z.im ∈ Set.Ioo (-Real.pi) Real.pi}
  else {z : ℂ | z.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)}
lemma exampleDomain_def (θ : ℝ) : exampleDomain θ = if θ ∈ Set.Ico 0 (Real.pi / 4) then Set.univ
    else if θ = Real.pi / 4 then {z : ℂ | 0 < z.re ∧ z.im ∈ Set.Ioo (-Real.pi) Real.pi}
    else {z : ℂ | z.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by rfl
lemma exampleDomain_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 4)) :
    exampleDomain θ = Set.univ := by rw [exampleDomain, ite_eq_left_iff.mpr (absurd hθ)]
lemma exampleDomain_pi_div_four :
    exampleDomain (Real.pi / 4) = {z : ℂ | 0 < z.re ∧ z.im ∈ Set.Ioo (-Real.pi) Real.pi} := by
  rw [exampleDomain, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl _),
    ite_eq_left_iff.mpr (absurd rfl)]
lemma exampleDomain_of_gt_pi_div_four {θ : ℝ} (hθ : Real.pi / 4 < θ) :
    exampleDomain θ = {z : ℂ | z.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by
  rw [exampleDomain, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_gt hθ),
    ite_eq_right_iff.mpr (absurd · hθ.ne')]
/-- Every `exampleDomain θ` is open in `ℂ`. -/
theorem isOpen_exampleDomain (θ : ℝ) : IsOpen (exampleDomain θ) := by
  rw [exampleDomain]; split_ifs
  exacts [isOpen_univ, (isOpen_Ioi.preimage continuous_re).inter
    (isOpen_Ioo.preimage continuous_im), isOpen_Ioo.preimage continuous_im]
/-- Every `exampleDomain θ` is simply connected in `ℂ`. -/
theorem isSimplyConnected_exampleDomain (θ : ℝ) : IsSimplyConnected (exampleDomain θ) := by
  have cvx (s : Set ℂ) (hs : Convex ℝ s) (hne : s.Nonempty) : IsSimplyConnected s :=
    have := hs.contractibleSpace hne; SimplyConnectedSpace.ofContractible s
  rw [exampleDomain]; split_ifs
  exacts [cvx _ convex_univ Set.univ_nonempty,
    cvx _ (((convex_Ioi 0).linear_preimage reCLM.toLinearMap).inter ((convex_Ioo (-Real.pi)
      Real.pi).linear_preimage imCLM.toLinearMap)) ⟨1, by simp [Real.pi_pos]⟩,
    cvx _ ((convex_Ioo (-(Real.pi / 2)) (Real.pi / 2)).linear_preimage imCLM.toLinearMap)
      ⟨0, by simp [Real.pi_pos]⟩]

/-- Strict positivity `\cos\theta \cosh u + \sin\theta \cos v > 0` on `exampleDomain θ` for
`\theta \in [0, \pi/2]`. -/
theorem exampleFamilyFactor_pos_of_mem_exampleDomain {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) {z : ℂ} (hz : z ∈ exampleDomain θ) :
    0 < Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im := by
  rcases lt_trichotomy θ (Real.pi / 4) with hlt | rfl | hgt
  · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hlt, Real.pi_pos])
    have hlt' : Real.sin θ < Real.cos θ := by
      rw [← Real.cos_pi_div_two_sub θ]; exact Real.strictAntiOn_cos ⟨hθ.1, by
        linarith [hlt, Real.pi_pos]⟩ ⟨by linarith [hlt, Real.pi_pos], by
        linarith [hθ.1, Real.pi_pos]⟩ (by linarith [hlt])
    nlinarith [Real.one_le_cosh z.re, Real.neg_one_le_cos z.im]
  · rw [exampleDomain_pi_div_four] at hz
    have hch : 1 < Real.cosh z.re := by
      simpa only [Real.cosh_zero] using Real.cosh_strictMonoOn le_rfl hz.1.le hz.1
    nlinarith [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.neg_one_le_cos z.im,
      Real.sqrt_pos.mpr two_pos]
  · rw [exampleDomain_of_gt_pi_div_four hgt] at hz
    nlinarith [mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hgt, Real.pi_pos], hθ.2⟩)
        (Real.cosh_pos z.re).le, mul_pos (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hgt, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo hz)]
/-- Nonvanishing `\cos\theta \cosh u + \sin\theta \cos v \ne 0` on `exampleDomain θ`. -/
theorem exampleFamilyFactor_ne_zero_of_mem_exampleDomain {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) {z : ℂ} (hz : z ∈ exampleDomain θ) :
    Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im ≠ 0 :=
  (exampleFamilyFactor_pos_of_mem_exampleDomain hθ hz).ne'

private lemma four_mul_zzbar_lincomb {f₁ f₂ : ℂ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) (a b : ℝ) (z : ℂ) : 4 * realWirtingerZZBar (fun w ↦ a * f₁ w +
      b * f₂ w) z = (a : ℂ) * (4 * realWirtingerZZBar f₁ z) + (b : ℂ) *
      (4 * realWirtingerZZBar f₂ z) := by
  rw [realWirtingerZZBar_add (contDiffAt_const.mul hf₁.contDiffAt)
    (contDiffAt_const.mul hf₂.contDiffAt), realWirtingerZZBar_const_mul,
    realWirtingerZZBar_const_mul]
  ring
/-- Exact `4 (N_\theta)_{z\bar z} = 2 e^v (\cos\theta \cosh u + \sin\theta \cos v)`. -/
theorem four_mul_realWirtingerZZBar_exampleFamilyN (θ : ℝ) (z : ℂ) :
    4 * realWirtingerZZBar (exampleFamilyN θ) z =
      (2 * Real.exp z.im * (Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im) : ℂ) := by
  rw [exampleFamilyN_def, four_mul_zzbar_lincomb contDiff_exampleN1 contDiff_exampleN2,
    realWirtingerZZBar_exampleN1, realWirtingerZZBar_exampleN2]; push_cast; ring
/-- Exact `4 (M_\theta)_{z\bar z} = 2 \cos u (\cos\theta \cosh u + \sin\theta \cos v)`. -/
theorem four_mul_realWirtingerZZBar_exampleFamilyM (θ : ℝ) (z : ℂ) :
    4 * realWirtingerZZBar (exampleFamilyM θ) z =
      (2 * Real.cos z.re * (Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im) : ℂ) := by
  rw [exampleFamilyM_def, four_mul_zzbar_lincomb contDiff_exampleM1 contDiff_exampleM2,
    realWirtingerZZBar_exampleM1, realWirtingerZZBar_exampleM2]; push_cast; ring
private lemma realWirtingerZ_lincomb {f₁ f₂ : ℂ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) (a b : ℝ) (z : ℂ) : realWirtingerZ (fun w ↦ a * f₁ w + b * f₂ w) z =
      (a : ℂ) * realWirtingerZ f₁ z + (b : ℂ) * realWirtingerZ f₂ z := by
  rw [realWirtingerZ_add (hf₁.differentiable (by decide) z |>.const_mul _)
    (hf₂.differentiable (by decide) z |>.const_mul _), realWirtingerZ_const_mul,
    realWirtingerZ_const_mul]
/-- Exact `(M_\theta)_z - (\mathrm{Re}\, h)(N_\theta)_z =
(i/2) e^{-iu}(\cos\theta \cosh u + \sin\theta \cos v)`. -/
theorem exampleFamily_nondegenerate_expr (θ : ℝ) (z : ℂ) : realWirtingerZ (exampleFamilyM θ) z -
    ((exampleH z).re : ℂ) * realWirtingerZ (exampleFamilyN θ) z = (I / 2) *
      Complex.exp (-I * (z.re : ℂ)) * ((Real.cos θ * Real.cosh z.re + Real.sin θ *
      Real.cos z.im : ℝ) : ℂ) := by
  have hexp : Complex.exp (-I * (z.re : ℂ)) = (Real.cos z.re : ℂ) - I * (Real.sin z.re : ℂ) := by
    rw [show -I * (z.re : ℂ) = ((-z.re : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]; ring
  rw [exampleFamilyM_def, exampleFamilyN_def, realWirtingerZ_lincomb contDiff_exampleM1
    contDiff_exampleM2, realWirtingerZ_lincomb contDiff_exampleN1 contDiff_exampleN2,
    realWirtingerZ_exampleM1, realWirtingerZ_exampleM2, realWirtingerZ_exampleN1,
    realWirtingerZ_exampleN2, exampleH_re, hexp]; push_cast
  linear_combination (-(Complex.cos θ * Complex.cos z.re * (Complex.sinh z.re -
    I * Complex.cosh z.re) / 2) + Complex.sin θ * Complex.cos z.re * I * (Complex.sin z.im +
    Complex.cos z.im) / 2) * cexp_neg_mul_cexp z.im + (Complex.cos θ * Complex.cosh z.re +
    Complex.sin θ * Complex.cos z.im) * Complex.sin z.re / 2 * I_sq
/-- Weierstrass data of the second kind on any `Ω` where
`\cos\theta \cosh u + \sin\theta \cos v \ne 0`. -/
theorem isWeierstrassSecondKind_exampleFamily {Ω : Set ℂ} {θ : ℝ}
    (hfac : ∀ z ∈ Ω, Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im ≠ 0) :
    IsWeierstrassSecondKind Ω exampleH (exampleFamilyM θ) (exampleFamilyN θ) := by
  refine isWeierstrassSecondKind_iff.mpr ⟨differentiable_exampleH.differentiableOn,
    fun z _ ↦ exampleH_ne_zero z, (contDiff_exampleFamilyM θ).contDiffOn,
    (contDiff_exampleFamilyN θ).contDiffOn, fun z _ ↦ ?_, fun z hz ↦ ?_⟩
  · apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
    rw [four_mul_realWirtingerZZBar_exampleFamilyM, mul_left_comm 4,
      four_mul_realWirtingerZZBar_exampleFamilyN, exampleH_re]; push_cast
    linear_combination -2 * Complex.cos z.re * (Complex.cos θ * Complex.cosh z.re +
      Complex.sin θ * Complex.cos z.im) * cexp_neg_mul_cexp z.im
  · rw [exampleFamily_nondegenerate_expr]; exact mul_ne_zero (mul_ne_zero
      (div_ne_zero I_ne_zero two_ne_zero) (Complex.exp_ne_zero _)) (ofReal_ne_zero.mpr (hfac z hz))
/-- Specialization of `isWeierstrassSecondKind_exampleFamily` to `exampleDomain θ`. -/
theorem isWeierstrassSecondKind_exampleFamily_exampleDomain {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    IsWeierstrassSecondKind (exampleDomain θ) exampleH (exampleFamilyM θ) (exampleFamilyN θ) :=
  isWeierstrassSecondKind_exampleFamily fun _ hz ↦
    exampleFamilyFactor_ne_zero_of_mem_exampleDomain hθ hz
/-- At `\theta = \pi/2` and `z = 0 \in \Omega_{\pi/2}`, `4 (N_{\pi/2})_{z\bar z}(0) = 2 \ne 1`
and `4 (M_{\pi/2})_{z\bar z}(0) = 2 \ne 1`, refuting the omitted factor `2` on `\sin\theta \cos v`
in  (lines 1319--1320). -/
theorem erratum_exampleFamily_zzbar_factor_two : (0 : ℂ) ∈ exampleDomain (Real.pi / 2) ∧
    4 * realWirtingerZZBar (exampleFamilyN (Real.pi / 2)) 0 = 2 ∧ (Real.exp 0 *
      (2 * Real.cos (Real.pi / 2) * Real.cosh 0 + Real.sin (Real.pi / 2) * Real.cos 0) : ℂ) = 1 ∧
    4 * realWirtingerZZBar (exampleFamilyN (Real.pi / 2)) 0 ≠ (Real.exp 0 *
      (2 * Real.cos (Real.pi / 2) * Real.cosh 0 + Real.sin (Real.pi / 2) * Real.cos 0) : ℂ) ∧
    4 * realWirtingerZZBar (exampleFamilyM (Real.pi / 2)) 0 = 2 ∧ (Real.cos 0 *
      (2 * Real.cos (Real.pi / 2) * Real.cosh 0 + Real.sin (Real.pi / 2) * Real.cos 0) : ℂ) = 1 ∧
    4 * realWirtingerZZBar (exampleFamilyM (Real.pi / 2)) 0 ≠ (Real.cos 0 * (2 *
      Real.cos (Real.pi / 2) * Real.cosh 0 + Real.sin (Real.pi / 2) * Real.cos 0) : ℂ) := by
  have hN : 4 * realWirtingerZZBar (exampleFamilyN (Real.pi / 2)) 0 = 2 := by
    rw [four_mul_realWirtingerZZBar_exampleFamilyN]; simp
  have hM : 4 * realWirtingerZZBar (exampleFamilyM (Real.pi / 2)) 0 = 2 := by
    rw [four_mul_realWirtingerZZBar_exampleFamilyM]; simp
  exact ⟨by rw [exampleDomain_of_gt_pi_div_four (by linarith [Real.pi_pos])]; simp [Real.pi_pos],
    hN, by simp, by rw [hN]; norm_num, hM, by simp, by rw [hM]; norm_num⟩
/-- At `\theta = \pi/2`, replacing `\sin\theta` by any `\beta \ne \sin(\pi/2) = 1` in
`N_\theta(z) = e^v(\cos\theta \cosh u + \beta \sin v)` fails the Poisson PDE at
`z = 0 \in \Omega_{\pi/2}` (, line 1314). -/
theorem erratum_exampleFamily_beta_typo {β : ℝ} (hβ : β ≠ Real.sin (Real.pi / 2)) :
    let N_err : ℂ → ℝ := fun z ↦
      Real.exp z.im * (Real.cos (Real.pi / 2) * Real.cosh z.re + β * Real.sin z.im)
    (0 : ℂ) ∈ exampleDomain (Real.pi / 2) ∧ ContDiff ℝ 2 N_err ∧
      realWirtingerZZBar (exampleFamilyM (Real.pi / 2)) 0 ≠
        ((exampleH 0).re : ℂ) * realWirtingerZZBar N_err 0 := by
  intro N_err
  have hNeq : N_err = fun z ↦ β * exampleN2 z := by
    ext z; dsimp only [N_err]; simp only [exampleN2_apply, Real.cos_pi_div_two, zero_mul, zero_add]
    ring
  have hCD : ContDiff ℝ 2 N_err := hNeq ▸ contDiff_const.mul contDiff_exampleN2
  refine ⟨by rw [exampleDomain_of_gt_pi_div_four (by linarith [Real.pi_pos])]; simp [Real.pi_pos],
    hCD, fun heq ↦ hβ ?_⟩
  have h4 := congrArg (4 * ·) heq
  rw [four_mul_realWirtingerZZBar_exampleFamilyM, mul_left_comm 4, hNeq,
    realWirtingerZZBar_const_mul, mul_left_comm 4, realWirtingerZZBar_exampleN2, exampleH_re] at h4
  simp only [Real.cos_pi_div_two, Real.cosh_zero, Real.sin_pi_div_two, Real.cos_zero, zero_re,
    zero_im, neg_zero, Real.exp_zero, mul_one] at h4
  have hre := congrArg Complex.re h4
  norm_num at hre
  linarith [Real.sin_pi_div_two]
/-- Direct negation of the printed second-kind claim  (`main.tex:1314`) when
`\beta` is an arbitrary real parameter (instantiated at `\theta = \pi / 2`, `\beta = 0`). -/
theorem not_isWeierstrassSecondKind_exampleFamily_printed :
    ¬ (∀ θ ∈ Set.Icc 0 (Real.pi / 2), ∀ β : ℝ,
      IsWeierstrassSecondKind (exampleDomain θ) exampleH (exampleFamilyM θ)
        (fun z ↦ Real.exp z.im * (Real.cos θ * Real.cosh z.re + β * Real.sin z.im))) := by
  intro h
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have hw := h (Real.pi / 2) hpi2 0
  obtain ⟨hz0, -, hne⟩ := erratum_exampleFamily_beta_typo (β := 0) (by simp)
  exact hne (hw.zzbar_eq hz0)
end ExampleFamilyData

/-! ### 3. Explicit Conformal Marginally Trapped Patches `X_\theta` in Quadrics -/
section ExampleFamilySurface

/-- Conformal marginally trapped patch `X_0` in `\mathbb{H}^3 \subset \mathbb{L}^4`. -/
noncomputable def exampleX0 (z : ℂ) : Fin 4 → ℝ := ![Real.sinh z.re * Real.sin z.re,
  Real.sinh z.re * Real.cos z.re, Real.cosh z.re * Real.sinh z.im, Real.cosh z.re * Real.cosh z.im]
/-- Conformal marginally trapped patch `X_{\pi/2}` in `\mathbb{S}_1^3 \subset \mathbb{L}^4`. -/
noncomputable def exampleXPiHalf (z : ℂ) : Fin 4 → ℝ := ![-Real.cos z.re * Real.cos z.im,
  Real.sin z.re * Real.cos z.im, Real.cosh z.im * Real.sin z.im, Real.sinh z.im * Real.sin z.im]
/-- One-parameter family `X_\theta(z) = \cos\theta X_0(z) + \sin\theta X_{\pi/2}(z)`. -/
noncomputable def exampleFamilyX (θ : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  Real.cos θ • exampleX0 z + Real.sin θ • exampleXPiHalf z
lemma exampleX0_def : exampleX0 = fun z ↦ ![Real.sinh z.re * Real.sin z.re,
    Real.sinh z.re * Real.cos z.re, Real.cosh z.re * Real.sinh z.im,
    Real.cosh z.re * Real.cosh z.im] := by rfl
lemma exampleXPiHalf_def : exampleXPiHalf = fun z ↦ ![-Real.cos z.re * Real.cos z.im,
    Real.sin z.re * Real.cos z.im, Real.cosh z.im * Real.sin z.im,
    Real.sinh z.im * Real.sin z.im] := by rfl
lemma exampleFamilyX_def (θ : ℝ) : exampleFamilyX θ =
    fun z ↦ Real.cos θ • exampleX0 z + Real.sin θ • exampleXPiHalf z := by rfl
@[simp, grind =] lemma exampleX0_apply (z : ℂ) : exampleX0 z = ![Real.sinh z.re * Real.sin z.re,
    Real.sinh z.re * Real.cos z.re, Real.cosh z.re * Real.sinh z.im,
    Real.cosh z.re * Real.cosh z.im] := by rfl
@[simp, grind =] lemma exampleXPiHalf_apply (z : ℂ) : exampleXPiHalf z =
    ![-Real.cos z.re * Real.cos z.im, Real.sin z.re * Real.cos z.im,
      Real.cosh z.im * Real.sin z.im, Real.sinh z.im * Real.sin z.im] := by rfl
@[simp, grind =] lemma exampleFamilyX_apply (θ : ℝ) (z : ℂ) :
    exampleFamilyX θ z = Real.cos θ • exampleX0 z + Real.sin θ • exampleXPiHalf z := by rfl
lemma exampleFamilyX_zero : exampleFamilyX 0 = exampleX0 := by ext z i; simp
lemma exampleFamilyX_pi_div_two : exampleFamilyX (Real.pi / 2) = exampleXPiHalf := by ext z i; simp
private lemma minkowski31Inner_vec (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    minkowski31Inner ![a0, a1, a2, a3] ![b0, b1, b2, b3] =
      a0 * b0 + a1 * b1 + a2 * b2 - a3 * b3 := by simp [minkowski31Inner_apply]
private lemma minkowski31Quad_vec (a0 a1 a2 a3 : ℝ) :
    minkowski31Quad ![a0, a1, a2, a3] = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 - a3 ^ 2 := by
  simp [minkowski31Quad_apply]
private lemma exampleX0_calc : C2Calc exampleX0
    (fun z ↦ ![Real.cosh z.re * Real.sin z.re + Real.sinh z.re * Real.cos z.re,
      Real.cosh z.re * Real.cos z.re + Real.sinh z.re * -Real.sin z.re,
      Real.sinh z.re * Real.sinh z.im, Real.sinh z.re * Real.cosh z.im])
    (fun z ↦ ![0, 0, Real.cosh z.re * Real.cosh z.im, Real.cosh z.re * Real.sinh z.im])
    (fun z ↦ ![2 * Real.cosh z.re * Real.cos z.re, 2 * Real.cosh z.re * -Real.sin z.re,
      Real.cosh z.re * Real.sinh z.im + Real.cosh z.re * Real.sinh z.im,
      Real.cosh z.re * Real.cosh z.im + Real.cosh z.re * Real.cosh z.im]) :=
  fin4_calc exampleM1_calc
    (re_prod_calc (fun w ↦ exampleX0 w 1) (fun _ ↦ rfl) Real.contDiff_sinh Real.contDiff_cos
      Real.hasDerivAt_sinh Real.hasDerivAt_cosh Real.hasDerivAt_cos hd_nsin)
    (sep_calc (fun w ↦ exampleX0 w 2) (fun _ ↦ rfl) Real.contDiff_cosh Real.contDiff_sinh
      Real.hasDerivAt_cosh Real.hasDerivAt_sinh Real.hasDerivAt_sinh Real.hasDerivAt_cosh)
    (sep_calc (fun w ↦ exampleX0 w 3) (fun _ ↦ rfl) Real.contDiff_cosh Real.contDiff_cosh
      Real.hasDerivAt_cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh)
private lemma exampleXPiHalf_calc : C2Calc exampleXPiHalf
    (fun z ↦ ![Real.sin z.re * Real.cos z.im, Real.cos z.re * Real.cos z.im, 0, 0])
    (fun z ↦ ![-Real.cos z.re * -Real.sin z.im, Real.sin z.re * -Real.sin z.im,
      Real.sinh z.im * Real.sin z.im + Real.cosh z.im * Real.cos z.im,
      Real.cosh z.im * Real.sin z.im + Real.sinh z.im * Real.cos z.im])
    (fun z ↦ ![Real.cos z.re * Real.cos z.im + -Real.cos z.re * -Real.cos z.im,
      -Real.sin z.re * Real.cos z.im + Real.sin z.re * -Real.cos z.im,
      2 * Real.sinh z.im * Real.cos z.im, 2 * Real.cosh z.im * Real.cos z.im]) :=
  fin4_calc exampleM2_calc
    (sep_calc (fun w ↦ exampleXPiHalf w 1) (fun _ ↦ rfl) Real.contDiff_sin Real.contDiff_cos
      Real.hasDerivAt_sin Real.hasDerivAt_cos Real.hasDerivAt_cos hd_nsin)
    (im_prod_calc (fun w ↦ exampleXPiHalf w 2) (fun _ ↦ rfl) Real.contDiff_cosh Real.contDiff_sin
      Real.hasDerivAt_cosh Real.hasDerivAt_sinh Real.hasDerivAt_sin Real.hasDerivAt_cos)
    (im_prod_calc (fun w ↦ exampleXPiHalf w 3) (fun _ ↦ rfl) Real.contDiff_sinh Real.contDiff_sin
      Real.hasDerivAt_sinh Real.hasDerivAt_cosh Real.hasDerivAt_sin Real.hasDerivAt_cos)
/-- Smoothness (`C^2`) of `exampleFamilyX θ`. -/
theorem contDiff_exampleFamilyX (θ : ℝ) : ContDiff ℝ 2 (exampleFamilyX θ) :=
  (exampleX0_calc.1.const_smul (Real.cos θ)).add (exampleXPiHalf_calc.1.const_smul (Real.sin θ))
private lemma fderiv_exampleFamilyX (θ : ℝ) (z v : ℂ) : fderiv ℝ (exampleFamilyX θ) z v =
    Real.cos θ • fderiv ℝ exampleX0 z v + Real.sin θ • fderiv ℝ exampleXPiHalf z v := by
  rw [show exampleFamilyX θ = Real.cos θ • exampleX0 + Real.sin θ • exampleXPiHalf from rfl,
    (((exampleX0_calc.1.differentiable (by decide) z).hasFDerivAt.const_smul _).add
      ((exampleXPiHalf_calc.1.differentiable (by decide) z).hasFDerivAt.const_smul _)).fderiv]
  rfl
private lemma wirtingerDeriv_pi_ofReal {X : ℂ → Fin 4 → ℝ} {z : ℂ} (hX : DifferentiableAt ℝ X z)
    (i : Fin 4) : TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i =
      (((fderiv ℝ X z 1 i : ℝ) : ℂ) - I * ((fderiv ℝ X z I i : ℝ) : ℂ)) / 2 := by
  have hpi : DifferentiableAt ℝ (fun w j ↦ (X w j : ℂ)) z := differentiableAt_pi.mpr fun j ↦
    Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hX j)
  have hfp (v : ℂ) : fderiv ℝ (fun w ↦ X w i) z v = fderiv ℝ X z v i := by
    change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) i ∘ X) z v =
      ContinuousLinearMap.proj (R := ℝ) i (fderiv ℝ X z v)
    rw [((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp z hX.hasFDerivAt).fderiv]; rfl
  rw [← wirtingerZ_def, wirtingerZ_pi_apply hpi i, wirtingerZ_ofReal, realWirtingerZ_eq_fderiv,
    hfp 1, hfp I]

/-- Complex Wirtinger equation `(X_\theta)_z = (M_\theta)_z V_1(h) + (N_\theta)_z V_2(h)`. -/
theorem wirtingerDeriv_exampleFamilyX (θ : ℝ) (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w j ↦ (exampleFamilyX θ w j : ℂ)) z 1 =
      realWirtingerZ (exampleFamilyM θ) z • secondKindV1 (exampleH z) +
        realWirtingerZ (exampleFamilyN θ) z • secondKindV2 (exampleH z) := by
  have hX0d := exampleX0_calc.1.differentiable (by decide) z
  have hXpid := exampleXPiHalf_calc.1.differentiable (by decide) z
  have hH : exampleH z = (Real.exp (-z.im) : ℂ) *
      ((Real.cos z.re : ℂ) + I * (Real.sin z.re : ℂ)) := by
    rw [← re_add_im (exampleH z), exampleH_re, exampleH_im]; push_cast; ring
  have hcomp : (∀ i : Fin 4, TauCeti.wirtingerDeriv (fun w j ↦ (exampleX0 w j : ℂ)) z 1 i =
      (realWirtingerZ exampleM1 z • secondKindV1 (exampleH z) +
        realWirtingerZ exampleN1 z • secondKindV2 (exampleH z)) i) ∧
      (∀ i : Fin 4, TauCeti.wirtingerDeriv (fun w j ↦ (exampleXPiHalf w j : ℂ)) z 1 i =
        (realWirtingerZ exampleM2 z • secondKindV1 (exampleH z) +
          realWirtingerZ exampleN2 z • secondKindV2 (exampleH z)) i) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
      first | rw [wirtingerDeriv_pi_ofReal hX0d, Complex.ext_iff]
            | rw [wirtingerDeriv_pi_ofReal hXpid, Complex.ext_iff]
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, exampleX0_calc.2.1 z, exampleX0_calc.2.2.1 z,
        exampleXPiHalf_calc.2.1 z, exampleXPiHalf_calc.2.2.1 z, realWirtingerZ_exampleM1,
        realWirtingerZ_exampleN1, realWirtingerZ_exampleM2, realWirtingerZ_exampleN2, hH,
        secondKindV1_apply, secondKindV2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        div_eq_mul_inv, mul_re, mul_im, add_re, add_im, sub_re, sub_im, neg_re, neg_im, ofReal_re,
        ofReal_im, I_re, I_im, one_re, one_im, zero_re, zero_im, re_ofNat, im_ofNat, inv_re,
        inv_im, normSq_ofNat, sq] <;>
        (try simp only [Real.sinh_eq z.im, Real.cosh_eq z.im, Real.exp_neg z.im]) <;>
        constructor <;> field_simp [Real.exp_ne_zero z.im] <;> ring_nf <;>
        simp only [Real.sin_sq] <;> ring
  ext i; rw [wirtingerDeriv_pi_ofReal ((contDiff_exampleFamilyX θ).differentiable (by decide) z),
    fderiv_exampleFamilyX, fderiv_exampleFamilyX, exampleFamilyM_def, exampleFamilyN_def,
    realWirtingerZ_lincomb contDiff_exampleM1 contDiff_exampleM2,
    realWirtingerZ_lincomb contDiff_exampleN1 contDiff_exampleN2]
  have h0 := hcomp.1 i; have h1 := hcomp.2 i
  rw [wirtingerDeriv_pi_ofReal hX0d] at h0; rw [wirtingerDeriv_pi_ofReal hXpid] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul] at h0 h1 ⊢
  linear_combination (Real.cos θ : ℂ) * h0 + (Real.sin θ : ℂ) * h1

private lemma exampleFamilyX_metric_all (θ : ℝ) (z : ℂ) :
    surfaceMetricE minkowski31Sign (exampleFamilyX θ) z =
        (Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im) ^ 2 ∧
      surfaceMetricG minkowski31Sign (exampleFamilyX θ) z =
        (Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im) ^ 2 ∧
      surfaceMetricF minkowski31Sign (exampleFamilyX θ) z = 0 := by
  simp only [surfaceMetricE_apply, surfaceMetricG_apply, surfaceMetricF_apply,
    ← minkowski31Inner_def, minkowski31Inner_apply, fderiv_exampleFamilyX, exampleX0_calc.2.1 z,
    exampleX0_calc.2.2.1 z, exampleXPiHalf_calc.2.1 z, exampleXPiHalf_calc.2.2.1 z, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨by linear_combination (Real.cos θ ^ 2 * (Real.cosh z.re ^ 2 + Real.sinh z.re ^ 2) +
        2 * Real.cos θ * Real.sin θ * Real.cosh z.re * Real.cos z.im +
        Real.sin θ ^ 2 * Real.cos z.im ^ 2) * Real.cos_sq_add_sin_sq z.re -
      (Real.cos θ ^ 2 * Real.sinh z.re ^ 2) * Real.cosh_sq_sub_sinh_sq z.im,
    by linear_combination (Real.sin θ ^ 2 * Real.sin z.im ^ 2) * Real.cos_sq_add_sin_sq z.re +
      (Real.cos θ ^ 2 * Real.cosh z.re ^ 2 + 2 * Real.cos θ * Real.sin θ * Real.cosh z.re *
        Real.cos z.im + Real.sin θ ^ 2 * (Real.cos z.im ^ 2 - Real.sin z.im ^ 2)) *
        Real.cosh_sq_sub_sinh_sq z.im,
    by linear_combination (Real.cos θ * Real.sin θ * Real.sinh z.re * Real.sin z.im) *
      (Real.cos_sq_add_sin_sq z.re - Real.cosh_sq_sub_sinh_sq z.im)⟩
/-- Induced metric coefficient `E(X_\theta) = (\cos\theta \cosh u + \sin\theta \cos v)^2`. -/
theorem surfaceMetricE_exampleFamilyX (θ : ℝ) (z : ℂ) : surfaceMetricE minkowski31Sign
    (exampleFamilyX θ) z = (Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im) ^ 2 :=
  (exampleFamilyX_metric_all θ z).1
/-- Induced metric coefficient `G(X_\theta) = (\cos\theta \cosh u + \sin\theta \cos v)^2`. -/
theorem surfaceMetricG_exampleFamilyX (θ : ℝ) (z : ℂ) : surfaceMetricG minkowski31Sign
    (exampleFamilyX θ) z = (Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im) ^ 2 :=
  (exampleFamilyX_metric_all θ z).2.1
/-- Vanishing mixed metric coefficient `F(X_\theta) = 0`. -/
theorem surfaceMetricF_exampleFamilyX (θ : ℝ) (z : ℂ) :
    surfaceMetricF minkowski31Sign (exampleFamilyX θ) z = 0 := (exampleFamilyX_metric_all θ z).2.2

/-- Euclidean Laplacian `(X_\theta)_{uu} + (X_\theta)_{vv}` in `ℝ_1^4`. -/
theorem laplacian_exampleFamilyX (θ : ℝ) (z : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (exampleFamilyX θ) w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ (exampleFamilyX θ) w I) z I =
      (2 * (Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im)) •
        ![Real.cos z.re, -Real.sin z.re, Real.sinh z.im, Real.cosh z.im] := by
  have hd (v : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ (exampleFamilyX θ) w v) z v =
      Real.cos θ • fderiv ℝ (fun w ↦ fderiv ℝ exampleX0 w v) z v +
        Real.sin θ • fderiv ℝ (fun w ↦ fderiv ℝ exampleXPiHalf w v) z v := by
    rw [show (fun w ↦ fderiv ℝ (exampleFamilyX θ) w v) =
      Real.cos θ • (fun w ↦ fderiv ℝ exampleX0 w v) +
      Real.sin θ • (fun w ↦ fderiv ℝ exampleXPiHalf w v)
      from funext fun w ↦ fderiv_exampleFamilyX θ w v,
      ((((exampleX0_calc.1.contDiffAt (x := z)).hasFDerivAt_fderiv_apply
          le_rfl v).differentiableAt.hasFDerivAt.const_smul _).add
        (((exampleXPiHalf_calc.1.contDiffAt (x := z)).hasFDerivAt_fderiv_apply
          le_rfl v).differentiableAt.hasFDerivAt.const_smul _)).fderiv]; rfl
  rw [hd 1, hd I, add_add_add_comm, ← smul_add, ← smul_add,
    exampleX0_calc.2.2.2 z, exampleXPiHalf_calc.2.2.2 z]
  ext i; fin_cases i <;> simp <;> ring
/-- Nullity of `(\cos u, -\sin u, \sinh v, \cosh v)` in `ℝ_1^4`. -/
theorem minkowski31Quad_laplacianDir_eq_zero (z : ℂ) :
    minkowski31Quad ![Real.cos z.re, -Real.sin z.re, Real.sinh z.im, Real.cosh z.im] = 0 := by
  rw [minkowski31Quad_vec]; linarith [Real.cos_sq_add_sin_sq z.re, Real.cosh_sq_sub_sinh_sq z.im]
/-- Nonvanishing of `(\cos u, -\sin u, \sinh v, \cosh v)` at every `z : ℂ`. -/
theorem laplacianDir_ne_zero (z : ℂ) :
    ![Real.cos z.re, -Real.sin z.re, Real.sinh z.im, Real.cosh z.im] ≠ 0 := fun h0 ↦
  (Real.cosh_pos z.im).ne' (by simpa using congrFun h0 3)

/-- `exampleFamilyX θ` is a `C^2` conformal spacelike immersion on any `Ω` where
`\cos\theta \cosh u + \sin\theta \cos v \ne 0`. -/
theorem isConformalSpacelikeOn_exampleFamilyX {Ω : Set ℂ} {θ : ℝ}
    (hfac : ∀ z ∈ Ω, Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im ≠ 0) :
    IsConformalSpacelikeOn minkowski31Sign Ω (exampleFamilyX θ) :=
  isConformalSpacelikeOn_iff.mpr ⟨(contDiff_exampleFamilyX θ).contDiffOn, fun z hz ↦
    ⟨isConformalPatchAt_iff.mpr ⟨(contDiff_exampleFamilyX θ).differentiable (by decide) z,
      by rw [surfaceMetricE_exampleFamilyX, surfaceMetricG_exampleFamilyX],
      surfaceMetricF_exampleFamilyX θ z⟩,
      by rw [surfaceMetricE_exampleFamilyX]; exact sq_pos_of_ne_zero (hfac z hz)⟩⟩
/-- `exampleFamilyX θ` is marginally trapped on any open `Ω` where
`\cos\theta \cosh u + \sin\theta \cos v \ne 0`. -/
theorem isMarginallyTrappedOn_exampleFamilyX {Ω : Set ℂ} (hΩ : IsOpen Ω) {θ : ℝ}
    (hfac : ∀ z ∈ Ω, Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im ≠ 0) :
    IsMarginallyTrappedOn minkowski31Sign Ω (exampleFamilyX θ) :=
  (isMarginallyTrappedOn_iff_of_isConformalSpacelikeOn hΩ
    (isConformalSpacelikeOn_exampleFamilyX hfac)).mpr fun z _ ↦ by
    rw [laplacian_exampleFamilyX, signedInner_smul_left, signedInner_smul_right,
      ← minkowski31Inner_def, ← minkowski31Quad_def, minkowski31Quad_laplacianDir_eq_zero,
      mul_zero, mul_zero]
/-- Mean curvature vector formula and nonvanishing on any open `Ω` where
`\cos\theta \cosh u + \sin\theta \cos v \ne 0`. -/
theorem surfaceMeanCurvatureVec_exampleFamilyX {Ω : Set ℂ} (hΩ : IsOpen Ω) {θ : ℝ}
    (hfac : ∀ z ∈ Ω, Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im ≠ 0)
    {z : ℂ} (hz : z ∈ Ω) : surfaceMeanCurvatureVec minkowski31Sign (exampleFamilyX θ) z =
      (Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im)⁻¹ •
        ![Real.cos z.re, -Real.sin z.re, Real.sinh z.im, Real.cosh z.im] ∧
      surfaceMeanCurvatureVec minkowski31Sign (exampleFamilyX θ) z ≠ 0 := by
  have hc := isConformalSpacelikeOn_iff.mp (isConformalSpacelikeOn_exampleFamilyX hfac)
  have hτ := surfaceTensionVec_eq_inv_smul_laplacian_of_conformal hΩ hc.1 (fun _ h ↦ (hc.2 _ h).1)
    hz (hc.2 z hz).2
  rw [surfaceMetricE_exampleFamilyX, laplacian_exampleFamilyX, smul_smul] at hτ
  have hH : surfaceMeanCurvatureVec minkowski31Sign (exampleFamilyX θ) z =
      (Real.cos θ * Real.cosh z.re + Real.sin θ * Real.cos z.im)⁻¹ •
        ![Real.cos z.re, -Real.sin z.re, Real.sinh z.im, Real.cosh z.im] := by
    rw [surfaceMeanCurvatureVec_def, hτ, smul_smul]; congr 1; field_simp [hfac z hz]
  exact ⟨hH, hH ▸ smul_ne_zero (inv_ne_zero (hfac z hz)) (laplacianDir_ne_zero z)⟩
/-- Conformality, marginal trappedness, and nonzero mean curvature on `exampleDomain θ`. -/
theorem exampleFamilyX_on_exampleDomain {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    IsConformalSpacelikeOn minkowski31Sign (exampleDomain θ) (exampleFamilyX θ) ∧
      IsMarginallyTrappedOn minkowski31Sign (exampleDomain θ) (exampleFamilyX θ) ∧
      ∀ z ∈ exampleDomain θ, surfaceMeanCurvatureVec minkowski31Sign (exampleFamilyX θ) z ≠ 0 :=
  have hfac := fun _ hz ↦ exampleFamilyFactor_ne_zero_of_mem_exampleDomain hθ hz
  ⟨isConformalSpacelikeOn_exampleFamilyX hfac, isMarginallyTrappedOn_exampleFamilyX
    (isOpen_exampleDomain θ) hfac, fun _ hz ↦ (surfaceMeanCurvatureVec_exampleFamilyX
    (isOpen_exampleDomain θ) hfac hz).2⟩
/-- Uniqueness up to translation: any `ℝ`-differentiable patch on `exampleDomain θ` solving the
second-kind Wirtinger equation for `(exampleH, exampleFamilyM θ, exampleFamilyN θ)` differs
from `exampleFamilyX θ` by a constant vector. -/
theorem exampleFamilyX_eq_secondKind_add_const (θ : ℝ) {Y : ℂ → Fin 4 → ℝ}
    (hY : DifferentiableOn ℝ Y (exampleDomain θ))
    (hYz : ∀ z ∈ exampleDomain θ, TauCeti.wirtingerDeriv (fun w j ↦ (Y w j : ℂ)) z 1 =
      realWirtingerZ (exampleFamilyM θ) z • secondKindV1 (exampleH z) +
        realWirtingerZ (exampleFamilyN θ) z • secondKindV2 (exampleH z)) :
    ∃ c : Fin 4 → ℝ, ∀ z ∈ exampleDomain θ, Y z = exampleFamilyX θ z + c := by
  refine eq_add_const_pi_of_realWirtingerZ_eq (isOpen_exampleDomain θ)
    (isSimplyConnected_exampleDomain θ).isPathConnected.isConnected.isPreconnected
    hY ((contDiff_exampleFamilyX θ).contDiffOn.differentiableOn (by decide)) fun z hz i ↦ ?_
  have hfp {Z : ℂ → Fin 4 → ℝ} (hZ : DifferentiableAt ℝ Z z) :
      TauCeti.wirtingerDeriv (fun w j ↦ (Z w j : ℂ)) z 1 i =
        realWirtingerZ (fun w ↦ Z w i) z := by
    have hpi : DifferentiableAt ℝ (fun w j ↦ (Z w j : ℂ)) z := differentiableAt_pi.mpr fun j ↦
      Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hZ j)
    rw [← wirtingerZ_def, wirtingerZ_pi_apply hpi i, wirtingerZ_ofReal]
  rw [← hfp (hY.differentiableAt ((isOpen_exampleDomain θ).mem_nhds hz)),
    ← hfp ((contDiff_exampleFamilyX θ).differentiable (by decide) z),
    hYz z hz, wirtingerDeriv_exampleFamilyX]

/-- Quadric identity `\langle X_0, X_0 \rangle = -1`. -/
theorem minkowski31Quad_exampleX0 (z : ℂ) : minkowski31Quad (exampleX0 z) = -1 := by
  rw [exampleX0_apply, minkowski31Quad_vec]; linear_combination Real.sinh z.re ^ 2 *
    Real.cos_sq_add_sin_sq z.re - Real.cosh z.re ^ 2 * Real.cosh_sq_sub_sinh_sq z.im -
    Real.cosh_sq_sub_sinh_sq z.re
/-- Minkowski orthogonality `\langle X_0, X_{\pi/2} \rangle = 0`. -/
theorem minkowski31Inner_exampleX0_exampleXPiHalf (z : ℂ) :
    minkowski31Inner (exampleX0 z) (exampleXPiHalf z) = 0 := by
  rw [exampleX0_apply, exampleXPiHalf_apply, minkowski31Inner_vec]; ring
/-- Quadric identity `\langle X_{\pi/2}, X_{\pi/2} \rangle = 1`. -/
theorem minkowski31Quad_exampleXPiHalf (z : ℂ) : minkowski31Quad (exampleXPiHalf z) = 1 := by
  rw [exampleXPiHalf_apply, minkowski31Quad_vec]; linear_combination Real.cos z.im ^ 2 *
    Real.cos_sq_add_sin_sq z.re + Real.sin z.im ^ 2 * Real.cosh_sq_sub_sinh_sq z.im +
    Real.cos_sq_add_sin_sq z.im
/-- Quadric hypersurface containment `\langle X_\theta, X_\theta \rangle = -\cos(2\theta)`. -/
theorem minkowski31Quad_exampleFamilyX (θ : ℝ) (z : ℂ) :
    minkowski31Quad (exampleFamilyX θ z) = -Real.cos (2 * θ) := by
  rw [exampleFamilyX_apply, minkowski31Quad_add, minkowski31Quad_smul, minkowski31Quad_smul,
    minkowski31Quad_exampleX0, minkowski31Quad_exampleXPiHalf, minkowski31Inner_def,
    signedInner_smul_left, signedInner_smul_right, ← minkowski31Inner_def,
    minkowski31Inner_exampleX0_exampleXPiHalf, Real.cos_two_mul']; ring
end ExampleFamilySurface

/-! ### 4. Catenoid Cousins and Light-Cone Specialization -/
section CatenoidRemarks

/-- Euclidean catenoid patch `X_{\mathrm{cat}}(u, v) = (\cosh u \sin v, \cosh u \cos v, u, 0)`. -/
noncomputable def euclideanCatenoidX (z : ℂ) : Fin 4 → ℝ :=
  ![Real.cosh z.re * Real.sin z.im, Real.cosh z.re * Real.cos z.im, z.re, 0]
/-- Hyperbolic catenoid patch `X_{\mathrm{hcat}}(u, v) = (0, v, \cos v \sinh u, \cos v \cosh u)`. -/
noncomputable def hyperbolicCatenoidX (z : ℂ) : Fin 4 → ℝ :=
  ![0, z.im, Real.cos z.im * Real.sinh z.re, Real.cos z.im * Real.cosh z.re]
lemma euclideanCatenoidX_def : euclideanCatenoidX = fun z ↦
    ![Real.cosh z.re * Real.sin z.im, Real.cosh z.re * Real.cos z.im, z.re, 0] := by rfl
lemma hyperbolicCatenoidX_def : hyperbolicCatenoidX = fun z ↦
    ![0, z.im, Real.cos z.im * Real.sinh z.re, Real.cos z.im * Real.cosh z.re] := by rfl
@[simp, grind =] lemma euclideanCatenoidX_apply (z : ℂ) : euclideanCatenoidX z =
    ![Real.cosh z.re * Real.sin z.im, Real.cosh z.re * Real.cos z.im, z.re, 0] := by rfl
@[simp, grind =] lemma hyperbolicCatenoidX_apply (z : ℂ) : hyperbolicCatenoidX z =
    ![0, z.im, Real.cos z.im * Real.sinh z.re, Real.cos z.im * Real.cosh z.re] := by rfl
private lemma euclideanCatenoidX_calc : C2Calc euclideanCatenoidX
    (fun z ↦ ![Real.sinh z.re * Real.sin z.im, Real.sinh z.re * Real.cos z.im, 1, 0])
    (fun z ↦ ![Real.cosh z.re * Real.cos z.im, Real.cosh z.re * -Real.sin z.im, 0, 0])
    (fun _ ↦ 0) := by
  have h := fin4_calc
    (sep_calc (fun w ↦ euclideanCatenoidX w 0) (fun _ ↦ rfl) Real.contDiff_cosh Real.contDiff_sin
      Real.hasDerivAt_cosh Real.hasDerivAt_sinh Real.hasDerivAt_sin Real.hasDerivAt_cos)
    (sep_calc (fun w ↦ euclideanCatenoidX w 1) (fun _ ↦ rfl) Real.contDiff_cosh Real.contDiff_cos
      Real.hasDerivAt_cosh Real.hasDerivAt_sinh Real.hasDerivAt_cos hd_nsin)
    (re_calc (fun w ↦ euclideanCatenoidX w 2) (fun _ ↦ rfl) contDiff_id hasDerivAt_id
      (fun u ↦ hasDerivAt_const u 1))
    (const_calc (fun w ↦ euclideanCatenoidX w 3) 0 (fun _ ↦ rfl))
  exact ⟨h.1, h.2.1, h.2.2.1, fun z ↦ by rw [h.2.2.2 z]; ext i; fin_cases i <;> simp⟩
private lemma hyperbolicCatenoidX_calc : C2Calc hyperbolicCatenoidX
    (fun z ↦ ![0, 0, Real.cosh z.re * Real.cos z.im, Real.sinh z.re * Real.cos z.im])
    (fun z ↦ ![0, 1, Real.sinh z.re * -Real.sin z.im, Real.cosh z.re * -Real.sin z.im])
    (fun _ ↦ 0) := by
  have h := fin4_calc (const_calc (fun w ↦ hyperbolicCatenoidX w 0) 0 (fun _ ↦ rfl))
    (im_calc (fun w ↦ hyperbolicCatenoidX w 1) (fun _ ↦ rfl) contDiff_id hasDerivAt_id
      (fun v ↦ hasDerivAt_const v 1))
    (sep_calc (fun w ↦ hyperbolicCatenoidX w 2) (fun _ ↦ mul_comm _ _) Real.contDiff_sinh
      Real.contDiff_cos Real.hasDerivAt_sinh Real.hasDerivAt_cosh Real.hasDerivAt_cos hd_nsin)
    (sep_calc (fun w ↦ hyperbolicCatenoidX w 3) (fun _ ↦ mul_comm _ _) Real.contDiff_cosh
      Real.contDiff_cos Real.hasDerivAt_cosh Real.hasDerivAt_sinh Real.hasDerivAt_cos hd_nsin)
  exact ⟨h.1, h.2.1, h.2.2.1, fun z ↦ by rw [h.2.2.2 z]; ext i; fin_cases i <;> simp⟩
private lemma euclideanCatenoidX_metric (z : ℂ) :
    surfaceMetricE minkowski31Sign euclideanCatenoidX z = Real.cosh z.re ^ 2 ∧
      surfaceMetricG minkowski31Sign euclideanCatenoidX z = Real.cosh z.re ^ 2 ∧
      surfaceMetricF minkowski31Sign euclideanCatenoidX z = 0 := by
  simp only [surfaceMetricE_apply, surfaceMetricG_apply, surfaceMetricF_apply,
    ← minkowski31Inner_def, euclideanCatenoidX_calc.2.1 z, euclideanCatenoidX_calc.2.2.1 z,
    minkowski31Inner_vec]
  exact ⟨by linear_combination Real.sinh z.re ^ 2 * Real.cos_sq_add_sin_sq z.im -
      Real.cosh_sq_sub_sinh_sq z.re,
    by linear_combination Real.cosh z.re ^ 2 * Real.cos_sq_add_sin_sq z.im, by ring⟩
private lemma hyperbolicCatenoidX_metric (z : ℂ) :
    surfaceMetricE minkowski31Sign hyperbolicCatenoidX z = Real.cos z.im ^ 2 ∧
      surfaceMetricG minkowski31Sign hyperbolicCatenoidX z = Real.cos z.im ^ 2 ∧
      surfaceMetricF minkowski31Sign hyperbolicCatenoidX z = 0 := by
  simp only [surfaceMetricE_apply, surfaceMetricG_apply, surfaceMetricF_apply,
    ← minkowski31Inner_def, hyperbolicCatenoidX_calc.2.1 z, hyperbolicCatenoidX_calc.2.2.1 z,
    minkowski31Inner_vec]
  exact ⟨by linear_combination Real.cos z.im ^ 2 * Real.cosh_sq_sub_sinh_sq z.re,
    by linear_combination -Real.sin z.im ^ 2 * Real.cosh_sq_sub_sinh_sq z.re -
      Real.cos_sq_add_sin_sq z.im, by ring⟩
private lemma catenoid_minimal_aux {Ω : Set ℂ} (hΩ : IsOpen Ω) {X : ℂ → Fin 4 → ℝ}
    (hCD : ContDiff ℝ 2 X) {f : ℂ → ℝ} (hf : ∀ z ∈ Ω, 0 < f z)
    (hmet : ∀ z, surfaceMetricE minkowski31Sign X z = f z ∧
      surfaceMetricG minkowski31Sign X z = f z ∧ surfaceMetricF minkowski31Sign X z = 0)
    (hlap : ∀ z, fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I = 0) : IsConformalSpacelikeOn minkowski31Sign Ω X ∧
      ∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z = 0 ∧
        surfaceMeanCurvatureVec minkowski31Sign X z = 0 := by
  have hc : IsConformalSpacelikeOn minkowski31Sign Ω X := isConformalSpacelikeOn_iff.mpr
    ⟨hCD.contDiffOn, fun z hz ↦ ⟨isConformalPatchAt_iff.mpr ⟨hCD.differentiable (by decide) z,
      (hmet z).1.trans (hmet z).2.1.symm, (hmet z).2.2⟩, by rw [(hmet z).1]; exact hf z hz⟩⟩
  refine ⟨hc, fun z hz ↦ ?_⟩
  have hτ : surfaceTensionVec minkowski31Sign X z = 0 := by
    obtain ⟨hcCD, hcpt⟩ := isConformalSpacelikeOn_iff.mp hc
    rw [surfaceTensionVec_eq_inv_smul_laplacian_of_conformal hΩ hcCD (fun _ hw ↦ (hcpt _ hw).1)
      hz (hcpt z hz).2, hlap z, smul_zero]
  exact ⟨hτ, by rw [surfaceMeanCurvatureVec_def, hτ, smul_zero]⟩
private lemma quadric_cmc1_of_mt {Ω : Set ℂ} (hΩ : IsOpen Ω) (κ : ℝ) (hκ : κ ^ 2 = 1)
    {X : ℂ → Fin 4 → ℝ} (hc : IsConformalSpacelikeOn minkowski31Sign Ω X)
    (hm : IsMarginallyTrappedOn minkowski31Sign Ω X) (hquad : ∀ z, minkowski31Quad (X z) = κ)
    {z : ℂ} (hz : z ∈ Ω) :
    minkowski31Quad (surfaceQuadricMeanCurvatureVec minkowski31Sign κ X z) = -κ := by
  have hCD := (isConformalSpacelikeOn_iff.mp hc).1
  have hq := isMarginallyTrappedAt_iff_quadric hΩ hCD hκ (fun w _ ↦ by
    rw [← minkowski31Inner_def, ← minkowski31Quad_def, hquad]) hz
    ((isSpacelikeImmersionOn_iff.mp hc.isSpacelikeImmersionOn).2 z hz)
  rw [minkowski31Quad_def, minkowski31Inner_def]
  linarith [hq.mp ((isMarginallyTrappedOn_iff.mp hm).2 z hz)]

/-- Properties of `euclideanCatenoidX`: containment in `{x_4 = 0}`, metric `\cosh^2 u`, minimal. -/
theorem euclideanCatenoidX_props : ContDiff ℝ 2 euclideanCatenoidX ∧
      (∀ z : ℂ, euclideanCatenoidX z 3 = 0) ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ euclideanCatenoidX ∧
      (∀ z : ℂ, surfaceMetricE minkowski31Sign euclideanCatenoidX z = Real.cosh z.re ^ 2 ∧
        surfaceMetricG minkowski31Sign euclideanCatenoidX z = Real.cosh z.re ^ 2 ∧
        surfaceMetricF minkowski31Sign euclideanCatenoidX z = 0) ∧
      (∀ z : ℂ, surfaceTensionVec minkowski31Sign euclideanCatenoidX z = 0 ∧
        surfaceMeanCurvatureVec minkowski31Sign euclideanCatenoidX z = 0) :=
  have hm := catenoid_minimal_aux isOpen_univ euclideanCatenoidX_calc.1 (fun z _ ↦
    sq_pos_of_pos (Real.cosh_pos z.re)) euclideanCatenoidX_metric euclideanCatenoidX_calc.2.2.2
  ⟨euclideanCatenoidX_calc.1, fun _ ↦ by simp, hm.1, euclideanCatenoidX_metric,
    fun z ↦ hm.2 z (mem_univ z)⟩
/-- At `\theta = 0`, `exampleX0` is CMC-1 in `\mathbb{H}^3` isometric to `euclideanCatenoidX`. -/
theorem exampleX0_hyperbolicCatenoidCousin :
    exampleFamilyX 0 = exampleX0 ∧ exampleDomain 0 = Set.univ ∧
      (∀ z : ℂ, minkowski31Quad (exampleX0 z) = -1) ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ exampleX0 ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ exampleX0 ∧
      (∀ z : ℂ, surfaceMeanCurvatureVec minkowski31Sign exampleX0 z ≠ 0) ∧
      (∀ z : ℂ,
        minkowski31Quad (surfaceQuadricMeanCurvatureVec minkowski31Sign (-1) exampleX0 z) = 1) ∧
      (∀ z v w : ℂ, surfaceInducedMetric minkowski31Sign exampleX0 z v w =
        surfaceInducedMetric minkowski31Sign euclideanCatenoidX z v w) := by
  have hdom : exampleDomain 0 = Set.univ := exampleDomain_of_mem_Ico ⟨le_rfl, by positivity⟩
  obtain ⟨hc, hm, hH⟩ := exampleFamilyX_on_exampleDomain (θ := 0) ⟨le_rfl, by positivity⟩
  rw [exampleFamilyX_zero, hdom] at hc hm hH
  refine ⟨exampleFamilyX_zero, hdom, minkowski31Quad_exampleX0, hc, hm, fun z ↦ hH z (mem_univ z),
    fun z ↦ by
      have hq := quadric_cmc1_of_mt isOpen_univ (-1) (by norm_num) hc hm
        minkowski31Quad_exampleX0 (mem_univ z)
      simpa using hq,
    fun z v w ↦ ?_⟩
  rw [surfaceInducedMetric_eq, surfaceInducedMetric_eq, ← exampleFamilyX_zero,
    surfaceMetricE_exampleFamilyX, surfaceMetricG_exampleFamilyX, surfaceMetricF_exampleFamilyX,
    (euclideanCatenoidX_metric z).1, (euclideanCatenoidX_metric z).2.1,
    (euclideanCatenoidX_metric z).2.2]; simp
/-- Properties of `hyperbolicCatenoidX`: containment in `{x_1 = 0}`, metric `\cos^2 v`, minimal. -/
theorem hyperbolicCatenoidX_props :
    let Ω := {z : ℂ | z.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)}
    ContDiff ℝ 2 hyperbolicCatenoidX ∧ (∀ z : ℂ, hyperbolicCatenoidX z 0 = 0) ∧
      IsConformalSpacelikeOn minkowski31Sign Ω hyperbolicCatenoidX ∧
      (∀ z ∈ Ω, surfaceMetricE minkowski31Sign hyperbolicCatenoidX z = Real.cos z.im ^ 2 ∧
        surfaceMetricG minkowski31Sign hyperbolicCatenoidX z = Real.cos z.im ^ 2 ∧
        surfaceMetricF minkowski31Sign hyperbolicCatenoidX z = 0) ∧
      (∀ z ∈ Ω, surfaceTensionVec minkowski31Sign hyperbolicCatenoidX z = 0 ∧
        surfaceMeanCurvatureVec minkowski31Sign hyperbolicCatenoidX z = 0) := by
  intro Ω; have hm := catenoid_minimal_aux (isOpen_Ioo.preimage continuous_im)
    hyperbolicCatenoidX_calc.1 (fun _ hz ↦ sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hz))
    hyperbolicCatenoidX_metric hyperbolicCatenoidX_calc.2.2.2
  exact ⟨hyperbolicCatenoidX_calc.1, fun _ ↦ by simp, hm.1,
    fun z _ ↦ hyperbolicCatenoidX_metric z, hm.2⟩
/-- At `\theta = \pi/2`, `exampleXPiHalf` is CMC-1 in `\mathbb{S}_1^3` sharing
`hyperbolicCatenoidX`'s metric. -/
theorem exampleXPiHalf_deSitterCatenoidCousin :
    let Ω := {z : ℂ | z.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)}
    exampleFamilyX (Real.pi / 2) = exampleXPiHalf ∧ exampleDomain (Real.pi / 2) = Ω ∧
      (∀ z : ℂ, minkowski31Quad (exampleXPiHalf z) = 1) ∧
      IsConformalSpacelikeOn minkowski31Sign Ω exampleXPiHalf ∧
      IsMarginallyTrappedOn minkowski31Sign Ω exampleXPiHalf ∧
      (∀ z ∈ Ω, surfaceMeanCurvatureVec minkowski31Sign exampleXPiHalf z ≠ 0) ∧
      (∀ z ∈ Ω,
        minkowski31Quad (surfaceQuadricMeanCurvatureVec minkowski31Sign 1 exampleXPiHalf z) = -1) ∧
      (∀ z v w : ℂ, surfaceInducedMetric minkowski31Sign exampleXPiHalf z v w =
        surfaceInducedMetric minkowski31Sign hyperbolicCatenoidX z v w) := by
  intro Ω; have hdom : exampleDomain (Real.pi / 2) = Ω :=
    exampleDomain_of_gt_pi_div_four (by linarith [Real.pi_pos])
  obtain ⟨hc, hm, hH⟩ := exampleFamilyX_on_exampleDomain (θ := Real.pi / 2) ⟨by positivity, le_rfl⟩
  rw [exampleFamilyX_pi_div_two, hdom] at hc hm hH
  refine ⟨exampleFamilyX_pi_div_two, hdom, minkowski31Quad_exampleXPiHalf, hc, hm, hH,
    fun z hz ↦ quadric_cmc1_of_mt (isOpen_Ioo.preimage continuous_im) 1 (by norm_num) hc hm
      minkowski31Quad_exampleXPiHalf hz, fun z v w ↦ ?_⟩
  rw [surfaceInducedMetric_eq, surfaceInducedMetric_eq, ← exampleFamilyX_pi_div_two,
    surfaceMetricE_exampleFamilyX, surfaceMetricG_exampleFamilyX, surfaceMetricF_exampleFamilyX,
    (hyperbolicCatenoidX_metric z).1, (hyperbolicCatenoidX_metric z).2.1,
    (hyperbolicCatenoidX_metric z).2.2]; simp
/-- At `\theta = \pi/4`, `exampleFamilyX (Real.pi / 4)` lies in the light cone and is marginally
trapped with nowhere-vanishing mean curvature on `\mathbb{R} \times (-\pi/2, \pi/2)` and on
`exampleDomain (Real.pi / 4)`. -/
theorem exampleFamilyX_pi_div_four_lightCone :
    let Ω := {z : ℂ | z.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)}
    (∀ z : ℂ, minkowski31Quad (exampleFamilyX (Real.pi / 4) z) = 0) ∧
      IsConformalSpacelikeOn minkowski31Sign Ω (exampleFamilyX (Real.pi / 4)) ∧
      IsMarginallyTrappedOn minkowski31Sign Ω (exampleFamilyX (Real.pi / 4)) ∧
      (∀ z ∈ Ω, surfaceMeanCurvatureVec minkowski31Sign (exampleFamilyX (Real.pi / 4)) z ≠ 0) ∧
      IsConformalSpacelikeOn minkowski31Sign (exampleDomain (Real.pi / 4))
        (exampleFamilyX (Real.pi / 4)) ∧
      IsMarginallyTrappedOn minkowski31Sign (exampleDomain (Real.pi / 4))
        (exampleFamilyX (Real.pi / 4)) ∧
      (∀ z ∈ exampleDomain (Real.pi / 4),
        surfaceMeanCurvatureVec minkowski31Sign (exampleFamilyX (Real.pi / 4)) z ≠ 0) := by
  intro Ω; obtain ⟨h1, h2, h3⟩ :=
    exampleFamilyX_on_exampleDomain (θ := Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hfac : ∀ z ∈ Ω, Real.cos (Real.pi / 4) * Real.cosh z.re +
      Real.sin (Real.pi / 4) * Real.cos z.im ≠ 0 := fun z hz ↦ (add_pos
    (mul_pos (by rw [Real.cos_pi_div_four]; positivity) (Real.cosh_pos z.re))
    (mul_pos (by rw [Real.sin_pi_div_four]; positivity) (Real.cos_pos_of_mem_Ioo hz))).ne'
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage continuous_im
  exact ⟨fun z ↦ by rw [minkowski31Quad_exampleFamilyX, show 2 * (Real.pi / 4) = Real.pi / 2 by
      ring, Real.cos_pi_div_two, neg_zero], isConformalSpacelikeOn_exampleFamilyX hfac,
    isMarginallyTrappedOn_exampleFamilyX hΩ hfac,
    fun z hz ↦ (surfaceMeanCurvatureVec_exampleFamilyX hΩ hfac hz).2, h1, h2, h3⟩

end CatenoidRemarks

/-! ### 5. Two-Parameter Deformations of the Hyperbolic Catenoid Cousin -/
section TwoParamExample

/-- Two-parameter potential `M_{(\alpha,\beta)}(u, v) = \alpha u + \beta v + \sinh u \sin u`. -/
noncomputable def twoParamM (α β : ℝ) (z : ℂ) : ℝ := α * z.re + β * z.im + exampleM1 z
/-- Two-parameter potential `N_{(\alpha,\beta)}(u, v) = e^v \cosh u = N_1(u, v)`. -/
noncomputable def twoParamN (z : ℂ) : ℝ := exampleN1 z
/-- Two-parameter conformal patch `X_{(\alpha,\beta)} : \mathbb{C} \to \mathbb{R}_1^4`. -/
noncomputable def twoParamX (α β : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  α • ![z.re, z.im, -Real.exp (-z.im) * Real.sin z.re, Real.exp (-z.im) * Real.sin z.re] +
    β • ![z.im, -z.re, Real.exp (-z.im) * Real.cos z.re, -Real.exp (-z.im) * Real.cos z.re] +
    exampleX0 z
lemma twoParamM_def (α β : ℝ) :
    twoParamM α β = fun z ↦ α * z.re + β * z.im + exampleM1 z := by rfl
lemma twoParamN_def : twoParamN = exampleN1 := by rfl
lemma twoParamX_def (α β : ℝ) : twoParamX α β = fun z ↦
    α • ![z.re, z.im, -Real.exp (-z.im) * Real.sin z.re, Real.exp (-z.im) * Real.sin z.re] +
      β • ![z.im, -z.re, Real.exp (-z.im) * Real.cos z.re, -Real.exp (-z.im) * Real.cos z.re] +
      exampleX0 z := by rfl
@[simp, grind =] lemma twoParamM_apply (α β : ℝ) (z : ℂ) :
    twoParamM α β z = α * z.re + β * z.im + exampleM1 z := by rfl
@[simp, grind =] lemma twoParamN_apply (z : ℂ) : twoParamN z = exampleN1 z := by rfl
@[simp, grind =] lemma twoParamX_apply (α β : ℝ) (z : ℂ) : twoParamX α β z =
    α • ![z.re, z.im, -Real.exp (-z.im) * Real.sin z.re, Real.exp (-z.im) * Real.sin z.re] +
      β • ![z.im, -z.re, Real.exp (-z.im) * Real.cos z.re, -Real.exp (-z.im) * Real.cos z.re] +
      exampleX0 z := by rfl

private lemma c2Calc_add {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {φ₁ φ₂ d1₁ d1₂ dI₁ dI₂ lap₁ lap₂ : ℂ → α}
    (h₁ : C2Calc φ₁ d1₁ dI₁ lap₁) (h₂ : C2Calc φ₂ d1₂ dI₂ lap₂) :
    C2Calc (fun z ↦ φ₁ z + φ₂ z) (fun z ↦ d1₁ z + d1₂ z) (fun z ↦ dI₁ z + dI₂ z)
      (fun z ↦ lap₁ z + lap₂ z) := by
  have hd1 := h₁.1.differentiable (by decide)
  have hd2 := h₂.1.differentiable (by decide)
  have hdd1 (v z : ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ₁ w v) z :=
    ((h₁.1.contDiffAt.fderiv_right (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hdd2 (v z : ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ₂ w v) z :=
    ((h₂.1.contDiffAt.fderiv_right (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hf (v : ℂ) : (fun w ↦ fderiv ℝ (fun y ↦ φ₁ y + φ₂ y) w v) =
      fun w ↦ fderiv ℝ φ₁ w v + fderiv ℝ φ₂ w v := funext fun w ↦ by
    rw [((hd1 w).hasFDerivAt.fun_add (hd2 w).hasFDerivAt).fderiv]; rfl
  refine ⟨h₁.1.add h₂.1, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [congrFun (hf 1) z, h₁.2.1 z, h₂.2.1 z]
  · rw [congrFun (hf I) z, h₁.2.2.1 z, h₂.2.2.1 z]
  · rw [hf 1, hf I, ((hdd1 1 z).hasFDerivAt.fun_add (hdd2 1 z).hasFDerivAt).fderiv,
      ((hdd1 I z).hasFDerivAt.fun_add (hdd2 I z).hasFDerivAt).fderiv]
    simp only [add_apply]
    rw [← h₁.2.2.2 z, ← h₂.2.2.2 z]; abel
private lemma c2Calc_smul {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] (c : ℝ)
    {φ d1 dI lap : ℂ → α} (h : C2Calc φ d1 dI lap) :
    C2Calc (fun z ↦ c • φ z) (fun z ↦ c • d1 z) (fun z ↦ c • dI z) (fun z ↦ c • lap z) := by
  have hd := h.1.differentiable (by decide)
  have hdd (v z : ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w v) z :=
    ((h.1.contDiffAt.fderiv_right (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hf (v : ℂ) : (fun w ↦ fderiv ℝ (fun y ↦ c • φ y) w v) =
      fun w ↦ c • fderiv ℝ φ w v := funext fun w ↦ by
    rw [((hd w).hasFDerivAt.fun_const_smul c).fderiv]; rfl
  refine ⟨h.1.const_smul c, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [congrFun (hf 1) z, h.2.1 z]
  · rw [congrFun (hf I) z, h.2.2.1 z]
  · rw [hf 1, hf I, ((hdd 1 z).hasFDerivAt.fun_const_smul c).fderiv,
      ((hdd I z).hasFDerivAt.fun_const_smul c).fderiv]
    simp only [smul_apply, ← h.2.2.2 z, smul_add]
private lemma hd_exp_neg (v : ℝ) : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-v)) v :=
  (hasDerivAt_id' v).fun_neg.exp.congr_deriv (by ring)
private lemma hd_neg_exp_neg (v : ℝ) :
    HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-v)) v :=
  (hd_exp_neg v).fun_neg.congr_deriv (by ring)
private lemma twoParamM_calc (α β : ℝ) : C2Calc (twoParamM α β)
    (fun z ↦ α + (Real.cosh z.re * Real.sin z.re + Real.sinh z.re * Real.cos z.re))
    (fun _ ↦ β) (fun z ↦ 2 * Real.cosh z.re * Real.cos z.re) := by
  have hα : C2Calc (fun z : ℂ ↦ α * z.re) (fun _ ↦ α) (fun _ ↦ 0) (fun _ ↦ 0) :=
    re_calc (fun z ↦ α * z.re) (fun _ ↦ rfl) (contDiff_const.mul contDiff_id)
      (fun u ↦ (hasDerivAt_id u).const_mul α |>.congr_deriv (by ring))
      (fun u ↦ hasDerivAt_const u α)
  have hβ : C2Calc (fun z : ℂ ↦ β * z.im) (fun _ ↦ 0) (fun _ ↦ β) (fun _ ↦ 0) :=
    im_calc (fun z ↦ β * z.im) (fun _ ↦ rfl) (contDiff_const.mul contDiff_id)
      (fun v ↦ (hasDerivAt_id v).const_mul β |>.congr_deriv (by ring))
      (fun v ↦ hasDerivAt_const v β)
  have h := c2Calc_add (c2Calc_add hα hβ) exampleM1_calc
  refine ⟨h.1, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [twoParamM_def, h.2.1 z]; ring
  · rw [twoParamM_def, h.2.2.1 z]; ring
  · rw [twoParamM_def, h.2.2.2 z]; ring
private noncomputable def twoParamA (z : ℂ) : Fin 4 → ℝ :=
  ![z.re, z.im, -Real.exp (-z.im) * Real.sin z.re, Real.exp (-z.im) * Real.sin z.re]
private noncomputable def twoParamB (z : ℂ) : Fin 4 → ℝ :=
  ![z.im, -z.re, Real.exp (-z.im) * Real.cos z.re, -Real.exp (-z.im) * Real.cos z.re]
private lemma twoParamA_calc : C2Calc twoParamA
    (fun z ↦ ![1, 0, -Real.cos z.re * Real.exp (-z.im), Real.cos z.re * Real.exp (-z.im)])
    (fun z ↦ ![0, 1, -Real.sin z.re * -Real.exp (-z.im), Real.sin z.re * -Real.exp (-z.im)])
    (fun _ ↦ 0) := by
  have hCD : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-t)) := Real.contDiff_exp.comp contDiff_id.neg
  have h := fin4_calc
    (re_calc (fun w ↦ twoParamA w 0) (fun _ ↦ rfl) contDiff_id hasDerivAt_id
      (fun u ↦ hasDerivAt_const u 1))
    (im_calc (fun w ↦ twoParamA w 1) (fun _ ↦ rfl) contDiff_id hasDerivAt_id
      (fun v ↦ hasDerivAt_const v 1))
    (sep_calc (fun w ↦ twoParamA w 2) (fun z ↦ by simp [twoParamA]; ring)
      Real.contDiff_sin.neg hCD hd_nsin hd_ncos hd_exp_neg hd_neg_exp_neg)
    (sep_calc (fun w ↦ twoParamA w 3) (fun z ↦ by simp [twoParamA, mul_comm])
      Real.contDiff_sin hCD Real.hasDerivAt_sin Real.hasDerivAt_cos hd_exp_neg hd_neg_exp_neg)
  exact ⟨h.1, h.2.1, h.2.2.1, fun z ↦ by rw [h.2.2.2 z]; ext i; fin_cases i <;> simp⟩
private lemma twoParamB_calc : C2Calc twoParamB
    (fun z ↦ ![0, -1, -Real.sin z.re * Real.exp (-z.im), Real.sin z.re * Real.exp (-z.im)])
    (fun z ↦ ![1, 0, Real.cos z.re * -Real.exp (-z.im), -Real.cos z.re * -Real.exp (-z.im)])
    (fun _ ↦ 0) := by
  have hCD : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-t)) := Real.contDiff_exp.comp contDiff_id.neg
  have h := fin4_calc
    (im_calc (fun w ↦ twoParamB w 0) (fun _ ↦ rfl) contDiff_id hasDerivAt_id
      (fun v ↦ hasDerivAt_const v 1))
    (re_calc (fun w ↦ twoParamB w 1) (fun _ ↦ rfl) contDiff_id.neg
      (fun u ↦ (hasDerivAt_id u).fun_neg) (fun u ↦ hasDerivAt_const u (-1)))
    (sep_calc (fun w ↦ twoParamB w 2) (fun z ↦ by simp [twoParamB, mul_comm])
      Real.contDiff_cos hCD Real.hasDerivAt_cos hd_nsin hd_exp_neg hd_neg_exp_neg)
    (sep_calc (fun w ↦ twoParamB w 3) (fun z ↦ by simp [twoParamB]; ring)
      Real.contDiff_cos.neg hCD hd_ncos Real.hasDerivAt_sin hd_exp_neg hd_neg_exp_neg)
  exact ⟨h.1, h.2.1, h.2.2.1, fun z ↦ by rw [h.2.2.2 z]; ext i; fin_cases i <;> simp⟩
private lemma twoParamX_calc (α β : ℝ) : C2Calc (twoParamX α β)
    (fun z ↦ ![α + Real.cosh z.re * Real.sin z.re + Real.sinh z.re * Real.cos z.re,
      -β + Real.cosh z.re * Real.cos z.re - Real.sinh z.re * Real.sin z.re,
      -(α * Real.cos z.re + β * Real.sin z.re) * Real.exp (-z.im) + Real.sinh z.re * Real.sinh z.im,
      (α * Real.cos z.re + β * Real.sin z.re) * Real.exp (-z.im) + Real.sinh z.re * Real.cosh z.im])
    (fun z ↦ ![β, α,
      (α * Real.sin z.re - β * Real.cos z.re) * Real.exp (-z.im) + Real.cosh z.re * Real.cosh z.im,
      -(α * Real.sin z.re - β * Real.cos z.re) * Real.exp (-z.im) +
        Real.cosh z.re * Real.sinh z.im])
    (fun z ↦ (2 * Real.cosh z.re) •
      ![Real.cos z.re, -Real.sin z.re, Real.sinh z.im, Real.cosh z.im]) := by
  have h := c2Calc_add (c2Calc_add (c2Calc_smul α twoParamA_calc)
    (c2Calc_smul β twoParamB_calc)) exampleX0_calc
  have hfn : twoParamX α β = fun z ↦ α • twoParamA z + β • twoParamB z + exampleX0 z := rfl
  refine ⟨h.1, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hfn, h.2.1 z]; ext i; fin_cases i <;> simp <;> ring
  · rw [hfn, h.2.2.1 z]; ext i; fin_cases i <;> simp <;> ring
  · rw [hfn, h.2.2.2 z]; ext i; fin_cases i <;> simp <;> ring

/-- Smoothness (`C^2`) of `twoParamM α β`. -/
theorem contDiff_twoParamM (α β : ℝ) : ContDiff ℝ 2 (twoParamM α β) := (twoParamM_calc α β).1
/-- Smoothness (`C^2`) of `twoParamN`. -/
theorem contDiff_twoParamN : ContDiff ℝ 2 twoParamN := contDiff_exampleN1
/-- Smoothness (`C^2`) of `twoParamX α β`. -/
theorem contDiff_twoParamX (α β : ℝ) : ContDiff ℝ 2 (twoParamX α β) := (twoParamX_calc α β).1
/-- Holomorphic Wirtinger derivative `(M_{(\alpha,\beta)})_z`. -/
theorem realWirtingerZ_twoParamM (α β : ℝ) (z : ℂ) : realWirtingerZ (twoParamM α β) z =
    ((α + Real.cosh z.re * Real.sin z.re + Real.sinh z.re * Real.cos z.re : ℝ) : ℂ) / 2 -
      I * (β : ℂ) / 2 := by
  rw [realWirtingerZ_eq_fderiv, (twoParamM_calc α β).2.1, (twoParamM_calc α β).2.2.1]
  push_cast; ring
/-- Holomorphic Wirtinger derivative `(N_{(\alpha,\beta)})_z = (N_1)_z`. -/
theorem realWirtingerZ_twoParamN (z : ℂ) : realWirtingerZ twoParamN z = ((Real.exp z.im *
    Real.sinh z.re : ℝ) : ℂ) / 2 - I * ((Real.exp z.im * Real.cosh z.re : ℝ) : ℂ) / 2 :=
  realWirtingerZ_exampleN1 z
/-- Mixed second Wirtinger derivative `4 (M_{(\alpha,\beta)})_{z\bar z} = 2 \cos u \cosh u`. -/
theorem four_mul_realWirtingerZZBar_twoParamM (α β : ℝ) (z : ℂ) :
    4 * realWirtingerZZBar (twoParamM α β) z = (2 * Real.cos z.re * Real.cosh z.re : ℂ) := by
  rw [four_mul_realWirtingerZZBar (contDiff_twoParamM α β).contDiffAt, (twoParamM_calc α β).2.2.2]
  push_cast; ring
/-- Mixed second Wirtinger derivative `4 (N_{(\alpha,\beta)})_{z\bar z} = 2 e^v \cosh u`. -/
theorem four_mul_realWirtingerZZBar_twoParamN (z : ℂ) :
    4 * realWirtingerZZBar twoParamN z = (2 * Real.exp z.im * Real.cosh z.re : ℂ) := by
  rw [twoParamN_def, realWirtingerZZBar_exampleN1]; push_cast; ring
/-- Complex Poisson identity `(M_{(\alpha,\beta)})_{z\bar z} =
(\mathrm{Re}\, h) (N_{(\alpha,\beta)})_{z\bar z}`. -/
theorem realWirtingerZZBar_twoParamM_eq (α β : ℝ) (z : ℂ) :
    realWirtingerZZBar (twoParamM α β) z =
      ((exampleH z).re : ℂ) * realWirtingerZZBar twoParamN z := by
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [four_mul_realWirtingerZZBar_twoParamM, mul_left_comm 4, four_mul_realWirtingerZZBar_twoParamN,
    exampleH_re]
  push_cast
  linear_combination -2 * Complex.cos z.re * Complex.cosh z.re * cexp_neg_mul_cexp z.im
/-- Exact nondegeneracy expression `(M_{(\alpha,\beta)})_z - (\mathrm{Re}\, h) N_z =
((\alpha + \cosh u \sin u) + i(-\beta + \cosh u \cos u)) / 2` (repairing omitted `/ 2` in
, line 1445). -/
theorem twoParam_nondegenerate_expr (α β : ℝ) (z : ℂ) : realWirtingerZ (twoParamM α β) z -
    ((exampleH z).re : ℂ) * realWirtingerZ twoParamN z =
      (((α + Real.cosh z.re * Real.sin z.re : ℝ) : ℂ) +
        I * ((-β + Real.cosh z.re * Real.cos z.re : ℝ) : ℂ)) / 2 := by
  rw [realWirtingerZ_twoParamM, realWirtingerZ_twoParamN, exampleH_re]; push_cast
  linear_combination (-Complex.cos z.re * (Complex.sinh z.re - I * Complex.cosh z.re) / 2) *
    cexp_neg_mul_cexp z.im
/-- At `\alpha = \beta = 0` and `z = 0`, `M_z - (\mathrm{Re}\, h) N_z = i / 2 \ne i`,
disproving the source formula omitting the `1 / 2` factor (, line 1445). -/
theorem erratum_twoParam_nondegenerate_half_factor :
    realWirtingerZ (twoParamM 0 0) 0 - ((exampleH 0).re : ℂ) * realWirtingerZ twoParamN 0 =
      I / 2 ∧
    (((0 + Real.cosh (0 : ℂ).re * Real.sin (0 : ℂ).re : ℝ) : ℂ) +
      I * ((-0 + Real.cosh (0 : ℂ).re * Real.cos (0 : ℂ).re : ℝ) : ℂ)) = I ∧
    realWirtingerZ (twoParamM 0 0) 0 - ((exampleH 0).re : ℂ) * realWirtingerZ twoParamN 0 ≠
      (((0 + Real.cosh (0 : ℂ).re * Real.sin (0 : ℂ).re : ℝ) : ℂ) +
        I * ((-0 + Real.cosh (0 : ℂ).re * Real.cos (0 : ℂ).re : ℝ) : ℂ)) := by
  have h0 : realWirtingerZ (twoParamM 0 0) 0 -
      ((exampleH 0).re : ℂ) * realWirtingerZ twoParamN 0 = I / 2 := by
    rw [twoParam_nondegenerate_expr]; simp
  refine ⟨h0, by simp, fun h ↦ ?_⟩
  rw [h0] at h
  have him := congrArg Complex.im h
  simp only [zero_re, Real.cosh_zero, Real.sin_zero, mul_zero, add_zero, ofReal_zero, neg_zero,
    Real.cos_zero, mul_one, zero_add, ofReal_one, div_ofNat_im, I_im] at him
  norm_num at him
/-- Nonvanishing `(M_{(\alpha,\beta)})_z - (\mathrm{Re}\, h) N_z \ne 0` on `\mathbb{C}` when
`\alpha^2 + \beta^2 < 1` (--). -/
theorem twoParam_nondegenerate_ne_zero {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 < 1) (z : ℂ) :
    realWirtingerZ (twoParamM α β) z - ((exampleH z).re : ℂ) * realWirtingerZ twoParamN z ≠ 0 := by
  rw [twoParam_nondegenerate_expr]; intro h0
  have h1 : (((α + Real.cosh z.re * Real.sin z.re : ℝ) : ℂ) +
      I * ((-β + Real.cosh z.re * Real.cos z.re : ℝ) : ℂ)) = 0 := by
    have := mul_eq_zero_of_left h0 2; simpa using this
  have hre : α + Real.cosh z.re * Real.sin z.re = 0 := by
    have h := congrArg Complex.re h1
    simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
      mul_zero, zero_re] at h
    linarith
  have him : -β + Real.cosh z.re * Real.cos z.re = 0 := by
    have h := congrArg Complex.im h1
    simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_im] at h
    linarith
  have hsq : α ^ 2 + β ^ 2 = Real.cosh z.re ^ 2 := by
    calc α ^ 2 + β ^ 2
        = (Real.cosh z.re * Real.sin z.re) ^ 2 + (Real.cosh z.re * Real.cos z.re) ^ 2 := by
            rw [show α = -(Real.cosh z.re * Real.sin z.re) by linarith,
              show β = Real.cosh z.re * Real.cos z.re by linarith]; ring
      _ = Real.cosh z.re ^ 2 * (Real.sin z.re ^ 2 + Real.cos z.re ^ 2) := by ring
      _ = Real.cosh z.re ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hch : 1 ≤ Real.cosh z.re ^ 2 := by nlinarith [Real.one_le_cosh z.re]
  linarith
/-- Strict positivity of `\Lambda_{(\alpha,\beta)}(z) = (\alpha + \cosh u \sin u)^2 +
(-\beta + \cosh u \cos u)^2` when `\alpha^2 + \beta^2 < 1`. -/
theorem twoParam_metricFactor_pos {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 < 1) (z : ℂ) :
    0 < (α + Real.cosh z.re * Real.sin z.re) ^ 2 + (-β + Real.cosh z.re * Real.cos z.re) ^ 2 := by
  have hne : realWirtingerZ (twoParamM α β) z -
      ((exampleH z).re : ℂ) * realWirtingerZ twoParamN z ≠ 0 :=
    twoParam_nondegenerate_ne_zero hαβ z
  rw [twoParam_nondegenerate_expr] at hne
  have hns := Complex.normSq_pos.mpr hne
  have hns_eq : Complex.normSq ((((α + Real.cosh z.re * Real.sin z.re : ℝ) : ℂ) +
      I * ((-β + Real.cosh z.re * Real.cos z.re : ℝ) : ℂ)) / 2) =
      ((α + Real.cosh z.re * Real.sin z.re) ^ 2 +
        (-β + Real.cosh z.re * Real.cos z.re) ^ 2) / 4 := by
    simp only [map_div₀, Complex.normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]; norm_num; ring
  rw [hns_eq] at hns; linarith
/-- Global Weierstrass data of the second kind `(h, M_{(\alpha,\beta)}, N)` on `\mathbb{C}` when
`\alpha^2 + \beta^2 < 1`. -/
theorem isWeierstrassSecondKind_twoParam {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 < 1) :
    IsWeierstrassSecondKind Set.univ exampleH (twoParamM α β) twoParamN :=
  isWeierstrassSecondKind_iff.mpr ⟨differentiable_exampleH.differentiableOn,
    fun z _ ↦ exampleH_ne_zero z, (contDiff_twoParamM α β).contDiffOn,
    contDiff_twoParamN.contDiffOn, fun z _ ↦ realWirtingerZZBar_twoParamM_eq α β z,
    fun z _ ↦ twoParam_nondegenerate_ne_zero hαβ z⟩
/-- Complex Wirtinger equation `(X_{(\alpha,\beta)})_z =
(M_{(\alpha,\beta)})_z V_1(h) + N_z V_2(h)`. -/
theorem wirtingerDeriv_twoParamX (α β : ℝ) (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w j ↦ (twoParamX α β w j : ℂ)) z 1 =
      realWirtingerZ (twoParamM α β) z • secondKindV1 (exampleH z) +
        realWirtingerZ twoParamN z • secondKindV2 (exampleH z) := by
  have h0 := wirtingerDeriv_exampleFamilyX 0 z
  have hm0 : exampleFamilyM 0 = exampleM1 := by ext w; simp [exampleFamilyM_apply]
  have hn0 : exampleFamilyN 0 = exampleN1 := by ext w; simp [exampleFamilyN_apply]
  rw [exampleFamilyX_zero, hm0, hn0] at h0
  have hH : exampleH z = (Real.exp (-z.im) : ℂ) *
      ((Real.cos z.re : ℂ) + I * (Real.sin z.re : ℂ)) := by
    rw [← re_add_im (exampleH z), exampleH_re, exampleH_im]; push_cast; ring
  have hex : ∀ i : Fin 4, TauCeti.wirtingerDeriv (fun w j ↦ (twoParamX α β w j : ℂ)) z 1 i =
      TauCeti.wirtingerDeriv (fun w j ↦ (exampleX0 w j : ℂ)) z 1 i +
        ((α : ℂ) / 2 - I * (β : ℂ) / 2) * secondKindV1 (exampleH z) i := fun i ↦ by
    rw [wirtingerDeriv_pi_ofReal ((contDiff_twoParamX α β).differentiable (by decide) z),
      wirtingerDeriv_pi_ofReal (exampleX0_calc.1.differentiable (by decide) z),
      (twoParamX_calc α β).2.1 z, (twoParamX_calc α β).2.2.1 z,
      exampleX0_calc.2.1 z, exampleX0_calc.2.2.1 z]
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, secondKindV1_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hH] <;> push_cast <;> ring_nf <;>
      simp only [Complex.I_sq] <;> ring
  have hMz : realWirtingerZ (twoParamM α β) z =
      ((α : ℂ) / 2 - I * (β : ℂ) / 2) + realWirtingerZ exampleM1 z := by
    rw [realWirtingerZ_twoParamM, realWirtingerZ_exampleM1]; push_cast; ring
  ext i; rw [hex i, h0, twoParamN_def, hMz]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma twoParamX_metric_all (α β : ℝ) (z : ℂ) :
    surfaceMetricE minkowski31Sign (twoParamX α β) z =
        (α + Real.cosh z.re * Real.sin z.re) ^ 2 + (-β + Real.cosh z.re * Real.cos z.re) ^ 2 ∧
      surfaceMetricG minkowski31Sign (twoParamX α β) z =
        (α + Real.cosh z.re * Real.sin z.re) ^ 2 + (-β + Real.cosh z.re * Real.cos z.re) ^ 2 ∧
      surfaceMetricF minkowski31Sign (twoParamX α β) z = 0 := by
  have hconf : IsConformalPatchAt minkowski31Sign (twoParamX α β) z := by
    refine isConformalPatchAt_minkowski31Sign_iff_wirtingerDeriv.mpr
      ⟨(contDiff_twoParamX α β).differentiable (by decide) z, ?_⟩
    rw [wirtingerDeriv_twoParamX, ← firstKindCombo_inv_eq_secondKindCombo (exampleH_ne_zero z)]
    exact complexMinkowski31Quad_firstKindCombo (inv_ne_zero (exampleH_ne_zero z)) _ _
  have hexp_ch : Real.exp (-z.im) * (Real.cosh z.im + Real.sinh z.im) = 1 := by
    rw [Real.cosh_add_sinh, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hE : surfaceMetricE minkowski31Sign (twoParamX α β) z =
      (α + Real.cosh z.re * Real.sin z.re) ^ 2 + (-β + Real.cosh z.re * Real.cos z.re) ^ 2 := by
    simp only [surfaceMetricE_apply, ← minkowski31Inner_def, minkowski31Inner_apply,
      (twoParamX_calc α β).2.1 z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    linear_combination Real.sinh z.re ^ 2 * Real.cos_sq_add_sin_sq z.re -
      Real.sinh z.re ^ 2 * Real.cosh_sq_sub_sinh_sq z.im -
      2 * Real.sinh z.re * (α * Real.cos z.re + β * Real.sin z.re) * hexp_ch
  exact ⟨hE, (isConformalPatchAt_iff.mp hconf).2.1.symm.trans hE,
    (isConformalPatchAt_iff.mp hconf).2.2⟩
/-- Induced metric coefficient `E(X_{(\alpha,\beta)}) =
(\alpha + \cosh u \sin u)^2 + (-\beta + \cosh u \cos u)^2`. -/
theorem surfaceMetricE_twoParamX (α β : ℝ) (z : ℂ) :
    surfaceMetricE minkowski31Sign (twoParamX α β) z =
      (α + Real.cosh z.re * Real.sin z.re) ^ 2 + (-β + Real.cosh z.re * Real.cos z.re) ^ 2 :=
  (twoParamX_metric_all α β z).1
/-- Induced metric coefficient `G(X_{(\alpha,\beta)}) = E(X_{(\alpha,\beta)})`. -/
theorem surfaceMetricG_twoParamX (α β : ℝ) (z : ℂ) :
    surfaceMetricG minkowski31Sign (twoParamX α β) z =
      (α + Real.cosh z.re * Real.sin z.re) ^ 2 + (-β + Real.cosh z.re * Real.cos z.re) ^ 2 :=
  (twoParamX_metric_all α β z).2.1
/-- Vanishing mixed metric coefficient `F(X_{(\alpha,\beta)}) = 0`. -/
theorem surfaceMetricF_twoParamX (α β : ℝ) (z : ℂ) :
    surfaceMetricF minkowski31Sign (twoParamX α β) z = 0 := (twoParamX_metric_all α β z).2.2
/-- Euclidean Laplacian `(X_{(\alpha,\beta)})_{uu} + (X_{(\alpha,\beta)})_{vv}` in
`\mathbb{L}^4`. -/
theorem laplacian_twoParamX (α β : ℝ) (z : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (twoParamX α β) w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ (twoParamX α β) w I) z I =
      (2 * Real.cosh z.re) • ![Real.cos z.re, -Real.sin z.re, Real.sinh z.im, Real.cosh z.im] :=
  (twoParamX_calc α β).2.2.2 z
/-- `twoParamX α β` is a `C^2` conformal spacelike immersion on `\mathbb{C}` when
`\alpha^2 + \beta^2 < 1`. -/
theorem isConformalSpacelikeOn_twoParamX {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 < 1) :
    IsConformalSpacelikeOn minkowski31Sign Set.univ (twoParamX α β) :=
  isConformalSpacelikeOn_iff.mpr ⟨(contDiff_twoParamX α β).contDiffOn, fun z _ ↦
    ⟨isConformalPatchAt_iff.mpr ⟨(contDiff_twoParamX α β).differentiable (by decide) z,
      (surfaceMetricE_twoParamX α β z).trans (surfaceMetricG_twoParamX α β z).symm,
      surfaceMetricF_twoParamX α β z⟩,
      by rw [surfaceMetricE_twoParamX]; exact twoParam_metricFactor_pos hαβ z⟩⟩
/-- `twoParamX α β` is globally marginally trapped on `\mathbb{C}` when
`\alpha^2 + \beta^2 < 1`. -/
theorem isMarginallyTrappedOn_twoParamX {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 < 1) :
    IsMarginallyTrappedOn minkowski31Sign Set.univ (twoParamX α β) :=
  (isMarginallyTrappedOn_iff_of_isConformalSpacelikeOn isOpen_univ
    (isConformalSpacelikeOn_twoParamX hαβ)).mpr fun z _ ↦ by
    rw [laplacian_twoParamX, signedInner_smul_left, signedInner_smul_right,
      ← minkowski31Inner_def, ← minkowski31Quad_def, minkowski31Quad_laplacianDir_eq_zero,
      mul_zero, mul_zero]
/-- Mean curvature vector formula and nowhere-vanishing property of `twoParamX α β` when
`\alpha^2 + \beta^2 < 1` (--). -/
theorem surfaceMeanCurvatureVec_twoParamX {α β : ℝ} (hαβ : α ^ 2 + β ^ 2 < 1) (z : ℂ) :
    surfaceMeanCurvatureVec minkowski31Sign (twoParamX α β) z =
      (Real.cosh z.re / ((α + Real.cosh z.re * Real.sin z.re) ^ 2 +
        (-β + Real.cosh z.re * Real.cos z.re) ^ 2)) •
        ![Real.cos z.re, -Real.sin z.re, Real.sinh z.im, Real.cosh z.im] ∧
      surfaceMeanCurvatureVec minkowski31Sign (twoParamX α β) z ≠ 0 := by
  have hc := isConformalSpacelikeOn_iff.mp (isConformalSpacelikeOn_twoParamX hαβ)
  have hτ := surfaceTensionVec_eq_inv_smul_laplacian_of_conformal isOpen_univ hc.1
    (fun _ h ↦ (hc.2 _ h).1) (mem_univ z) (hc.2 z (mem_univ z)).2
  rw [surfaceMetricE_twoParamX, laplacian_twoParamX, smul_smul] at hτ
  have hpos := twoParam_metricFactor_pos hαβ z
  have hH : surfaceMeanCurvatureVec minkowski31Sign (twoParamX α β) z =
      (Real.cosh z.re / ((α + Real.cosh z.re * Real.sin z.re) ^ 2 +
        (-β + Real.cosh z.re * Real.cos z.re) ^ 2)) •
        ![Real.cos z.re, -Real.sin z.re, Real.sinh z.im, Real.cosh z.im] := by
    rw [surfaceMeanCurvatureVec_def, hτ, smul_smul]; congr 1; field_simp [hpos.ne']
  exact ⟨hH, hH ▸ smul_ne_zero (div_ne_zero (Real.cosh_pos z.re).ne' hpos.ne')
    (laplacianDir_ne_zero z)⟩
/-- Uniqueness up to translation: any `ℝ`-differentiable patch solving the second-kind Wirtinger
equation for `(exampleH, twoParamM α β, twoParamN)` differs from `twoParamX α β` by a constant
vector. -/
theorem twoParamX_eq_secondKind_add_const (α β : ℝ) {Y : ℂ → Fin 4 → ℝ}
    (hY : Differentiable ℝ Y) (hYz : ∀ z : ℂ,
      TauCeti.wirtingerDeriv (fun w j ↦ (Y w j : ℂ)) z 1 =
        realWirtingerZ (twoParamM α β) z • secondKindV1 (exampleH z) +
          realWirtingerZ twoParamN z • secondKindV2 (exampleH z)) :
    ∃ c : Fin 4 → ℝ, ∀ z : ℂ, Y z = twoParamX α β z + c := by
  obtain ⟨c, hc⟩ := eq_add_const_pi_of_realWirtingerZ_eq isOpen_univ isPreconnected_univ
    hY.differentiableOn ((contDiff_twoParamX α β).contDiffOn.differentiableOn (by decide))
    fun z _ i ↦ by
      have hfp {Z : ℂ → Fin 4 → ℝ} (hZ : DifferentiableAt ℝ Z z) :
          TauCeti.wirtingerDeriv (fun w j ↦ (Z w j : ℂ)) z 1 i =
            realWirtingerZ (fun w ↦ Z w i) z := by
        have hpi : DifferentiableAt ℝ (fun w j ↦ (Z w j : ℂ)) z := differentiableAt_pi.mpr
          fun j ↦ Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hZ j)
        rw [← wirtingerZ_def, wirtingerZ_pi_apply hpi i, wirtingerZ_ofReal]
      rw [← hfp (hY z), ← hfp ((contDiff_twoParamX α β).differentiable (by decide) z),
        hYz z, wirtingerDeriv_twoParamX]
  exact ⟨c, fun z ↦ hc z (mem_univ z)⟩
/-- Non-vacuity witness at `(\alpha, \beta) = (1 / 2, 1 / 2)` for Example . -/
theorem twoParam_nonvacuity : (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 < 1 ∧
    IsWeierstrassSecondKind Set.univ exampleH (twoParamM (1 / 2) (1 / 2)) twoParamN ∧
    IsMarginallyTrappedOn minkowski31Sign Set.univ (twoParamX (1 / 2) (1 / 2)) ∧
    ∀ z : ℂ, surfaceMeanCurvatureVec minkowski31Sign (twoParamX (1 / 2) (1 / 2)) z ≠ 0 := by
  have hlt : (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  exact ⟨hlt, isWeierstrassSecondKind_twoParam hlt, isMarginallyTrappedOn_twoParamX hlt,
    fun z ↦ (surfaceMeanCurvatureVec_twoParamX hlt z).2⟩

end TwoParamExample
end Papers.arxiv_2202_09800
