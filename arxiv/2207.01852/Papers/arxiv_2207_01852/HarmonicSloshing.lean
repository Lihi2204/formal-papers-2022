module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Niu, Hui Zhang, Youzhou Zhou,
   "Confluent Vandermonde with Arnoldi", arXiv:2207.01852, https://arxiv.org/abs/2207.01852v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous Identities, Dirichlet-to-Neumann Map, and Planar Steklov Problem

Continuous analytic and PDE identities underlying Sections 4--6 of Qiang Niu, Hui Zhang, and
Youzhou Zhou, *Confluent Vandermonde with Arnoldi* (`arXiv:2207.01852v1`), identifying
$\mathbb{R}^2 \cong \mathbb{C}$ via $(x, y) \leftrightarrow z = x + \mathrm{i} y$:
- **Section 4 (Example 3, `vand.tex` lines 276--290)**: Unit-circle node `fourierExtNode`,
  truncated series `fourierExtSeries` and scaled derivatives, and target `fourierExtTargetFun`.
- **Section 5 (Example 4, `vand.tex` lines 322--355)**: Harmonicity and $-\Delta(\mathrm{Re}\,h)
  = 0$ (`neg_laplacian_re_eq_zero_of_contDiffAt_complex`,
  `neg_laplacian_re_eq_zero_of_analyticOnNhd`) for complex-$C^2$, analytic, and polynomial
  functions, Cauchy--Riemann partial derivative formulas (`fderiv_re_apply_one`,
  `fderiv_re_apply_I`, `deriv_eq_partial_sub_I_mul_partial`), `normalDeriv`, polynomial
  expansions, star-shaped curve `dtnStarCurve`, normal `dtnStarNormal`, slit-plane inclusion on
  `dtnStarClosedDomain`, harmonicity of `dtnLogDirichlet`, and boundary normal derivative.
- **Section 6 (Example 5, `vand.tex` lines 360--377)**: Holomorphic basis real-imaginary block
  expansions and continuous Steklov eigenpairs `IsPlanarSteklovEigenpair`.
-/

public section

open scoped Polynomial Topology

namespace Papers.arxiv_2207_01852

/-! ### Section 4 (Example 3): Hermite Fourier extension continuous identities -/

/-- Complex unit-circle node $z(x) = \mathrm{e}^{\mathrm{i}\pi x / 2}$ on $[-2, 2]$. -/
noncomputable def fourierExtNode (x : ℝ) : ℂ := Complex.exp (Complex.I * Real.pi * x / 2)

/-- Unfolding lemma for `fourierExtNode`. -/
theorem fourierExtNode_def (x : ℝ) :
    fourierExtNode x = Complex.exp (Complex.I * Real.pi * x / 2) := by rfl

private lemma fourierExtNode_arg_eq (x : ℝ) :
    Complex.I * (Real.pi : ℂ) * (x : ℂ) / 2 =
      ((Real.pi * x / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring

/-- At $x = 0$, the Fourier extension node equals $1$. -/
@[simp, grind =]
theorem fourierExtNode_zero : fourierExtNode 0 = 1 := by simp [fourierExtNode]

/-- At $x = 2$, the Fourier extension node equals $-1$. -/
@[simp, grind =]
theorem fourierExtNode_two : fourierExtNode 2 = -1 := by
  rw [fourierExtNode, show Complex.I * (Real.pi : ℂ) * (2 : ℝ) / 2 = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- Every Fourier extension node lies on the complex unit circle. -/
@[simp, grind =]
theorem norm_fourierExtNode (x : ℝ) : ‖fourierExtNode x‖ = 1 := by
  rw [fourierExtNode, fourierExtNode_arg_eq]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi * x / 2)

/-- Conjugating `fourierExtNode x` equals evaluating at $-x$. -/
theorem conj_fourierExtNode (x : ℝ) :
    starRingEnd ℂ (fourierExtNode x) = fourierExtNode (-x) := by
  rw [fourierExtNode, fourierExtNode, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- The product of the conjugate of `fourierExtNode x` with `fourierExtNode x` is $1$. -/
@[grind =]
theorem conj_fourierExtNode_mul_self (x : ℝ) :
    starRingEnd ℂ (fourierExtNode x) * fourierExtNode x = 1 := by
  rw [conj_fourierExtNode, fourierExtNode, fourierExtNode, ← Complex.exp_add]
  have h0 : Complex.I * (Real.pi : ℂ) * ((-x : ℝ) : ℂ) / 2 +
      Complex.I * (Real.pi : ℂ) * (x : ℂ) / 2 = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero]

/-- The product of `fourierExtNode x` with its complex conjugate is $1$. -/
@[grind =]
theorem mul_conj_fourierExtNode_self (x : ℝ) :
    fourierExtNode x * starRingEnd ℂ (fourierExtNode x) = 1 := by
      rw [mul_comm, conj_fourierExtNode_mul_self]

/-- The Fourier extension node never vanishes. -/
@[simp]
theorem fourierExtNode_ne_zero (x : ℝ) : fourierExtNode x ≠ 0 := Complex.exp_ne_zero _

/-- Natural powers of `fourierExtNode x` evaluate to $\mathrm{e}^{\mathrm{i} k \pi x / 2}$. -/
theorem fourierExtNode_pow (x : ℝ) (k : ℕ) :
    fourierExtNode x ^ k = Complex.exp (Complex.I * (k : ℂ) * Real.pi * x / 2) := by
  rw [fourierExtNode, ← Complex.exp_nat_mul]; congr 1; ring

/-- Real part of `fourierExtNode x ^ k` as $\cos(k \pi x / 2)$. -/
theorem fourierExtNode_pow_re (x : ℝ) (k : ℕ) :
    (fourierExtNode x ^ k).re = Real.cos ((k : ℝ) * Real.pi * x / 2) := by
  rw [fourierExtNode_pow, show Complex.I * (k : ℂ) * (Real.pi : ℂ) * (x : ℂ) / 2 =
    (((k : ℝ) * Real.pi * x / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- Imaginary part of `fourierExtNode x ^ k` as $\sin(k \pi x / 2)$. -/
theorem fourierExtNode_pow_im (x : ℝ) (k : ℕ) :
    (fourierExtNode x ^ k).im = Real.sin ((k : ℝ) * Real.pi * x / 2) := by
  rw [fourierExtNode_pow, show Complex.I * (k : ℂ) * (Real.pi : ℂ) * (x : ℂ) / 2 =
    (((k : ℝ) * Real.pi * x / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

/-- Derivative $\frac{\mathrm{d}}{\mathrm{d}x}\mathrm{e}^{\mathrm{i}\pi x/2} =
\mathrm{i}\frac{\pi}{2}\mathrm{e}^{\mathrm{i}\pi x/2}$. -/
theorem hasDerivAt_fourierExtNode (x : ℝ) :
    HasDerivAt fourierExtNode (Complex.I * (Real.pi / 2) * fourierExtNode x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (Real.pi : ℂ) * (y : ℂ) / 2)
      (Complex.I * (Real.pi / 2)) x := by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℝ) x := (hasDerivAt_id x).ofReal_comp
    convert hid.const_mul (Complex.I * ((Real.pi : ℂ) / 2)) using 1
    · ext y; ring
    · push_cast; ring
  refine hlin.cexp.congr_deriv ?_; rw [fourierExtNode_def]; ring

/-- Pointwise `deriv` formula for `fourierExtNode`. -/
theorem deriv_fourierExtNode (x : ℝ) :
    deriv fourierExtNode x = Complex.I * (Real.pi / 2) * fourierExtNode x :=
      (hasDerivAt_fourierExtNode x).deriv

/-- Truncated real-part Fourier extension series
$x \mapsto \mathrm{Re}\!\left(\sum_{k=0}^n \mathrm{e}^{\mathrm{i}k\pi x/2} c_k\right)$. -/
noncomputable def fourierExtSeries {n : ℕ} (c : Fin (n + 1) → ℂ) (x : ℝ) : ℝ :=
  (∑ k : Fin (n + 1), fourierExtNode x ^ (k : ℕ) * c k).re

/-- Unfolding lemma for `fourierExtSeries`. -/
theorem fourierExtSeries_def {n : ℕ} (c : Fin (n + 1) → ℂ) (x : ℝ) :
    fourierExtSeries c x = (∑ k : Fin (n + 1), fourierExtNode x ^ (k : ℕ) * c k).re := by rfl

/-- Evaluation simp lemma for `fourierExtSeries`. -/
@[simp, grind =]
theorem fourierExtSeries_apply {n : ℕ} (c : Fin (n + 1) → ℂ) (x : ℝ) :
    fourierExtSeries c x = (∑ k : Fin (n + 1), fourierExtNode x ^ (k : ℕ) * c k).re := by rfl

private lemma hasDerivAt_fourierExtNode_pow_mul (x : ℝ) (k : ℕ) (ck : ℂ) :
    HasDerivAt (fun y : ℝ ↦ fourierExtNode y ^ k * ck)
      (Complex.I * (Real.pi / 2) * ((k : ℂ) * fourierExtNode x ^ k * ck)) x := by
  convert ((hasDerivAt_fourierExtNode x).pow k).mul_const ck using 1
  cases k with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

/-- Exact derivative of `fourierExtSeries`:
$\frac{\mathrm{d}}{\mathrm{d}x}\mathrm{Re}\!\left(\sum_{k=0}^n z(x)^k c_k\right) =
-\frac{\pi}{2}\,\mathrm{Im}\!\left(\sum_{k=0}^n k z(x)^k c_k\right)$. -/
theorem hasDerivAt_fourierExtSeries {n : ℕ} (c : Fin (n + 1) → ℂ) (x : ℝ) :
    HasDerivAt (fourierExtSeries c)
      (-(Real.pi / 2) * (∑ k : Fin (n + 1), (k : ℂ) * fourierExtNode x ^ (k : ℕ) * c k).im) x := by
  have hsum : HasDerivAt (fun y : ℝ ↦ ∑ k : Fin (n + 1), fourierExtNode y ^ (k : ℕ) * c k) _ x :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_fourierExtNode_pow_mul x (k : ℕ) (c k)
  have hre : HasDerivAt (fourierExtSeries c) _ x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hsum
  convert hre using 1
  rw [← Finset.mul_sum]
  set S : ℂ := ∑ k : Fin (n + 1), (k : ℂ) * fourierExtNode x ^ (k : ℕ) * c k
  have hI : Complex.I * ((Real.pi : ℂ) / 2) * S = ((Real.pi / 2 : ℝ) : ℂ) * (Complex.I * S) := by
    push_cast; ring
  rw [Complex.reCLM_apply, hI, Complex.re_ofReal_mul, Complex.I_mul_re]; ring

/-- Differentiability of `fourierExtSeries c` on $\mathbb{R}$. -/
theorem differentiable_fourierExtSeries {n : ℕ} (c : Fin (n + 1) → ℂ) :
    Differentiable ℝ (fourierExtSeries c) :=
      fun x ↦ (hasDerivAt_fourierExtSeries c x).differentiableAt

/-- Scaled derivative identity $-\frac{2}{\pi} f'(x) =
\mathrm{Im}\!\left(\sum_{k=0}^n k \mathrm{e}^{\mathrm{i}k\pi x/2} c_k\right)$. -/
theorem scaled_deriv_fourierExtSeries {n : ℕ} (c : Fin (n + 1) → ℂ) (x : ℝ) :
    -(2 / Real.pi) * deriv (fourierExtSeries c) x =
      (∑ k : Fin (n + 1), (k : ℂ) * fourierExtNode x ^ (k : ℕ) * c k).im := by
  rw [(hasDerivAt_fourierExtSeries c x).deriv]; have hpi := Real.pi_ne_zero; field_simp

/-- Real-coefficient expansion $\mathrm{Re}\!\left(\sum_{k=0}^n z^k (a_k + \mathrm{i} b_k)\right)
= \sum_{k=0}^n (\mathrm{Re}(z^k) a_k - \mathrm{Im}(z^k) b_k)$. -/
theorem fourierExtSeries_eq_re_im_sum {n : ℕ} (a b : Fin (n + 1) → ℝ) (x : ℝ) :
    fourierExtSeries (fun k ↦ (a k : ℂ) + Complex.I * (b k : ℂ)) x =
      ∑ k : Fin (n + 1),
        ((fourierExtNode x ^ (k : ℕ)).re * a k - (fourierExtNode x ^ (k : ℕ)).im * b k) := by
  rw [fourierExtSeries_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]; ring

/-- Real-coefficient expansion $-\frac{2}{\pi} f'(x) =
\sum_{k=0}^n (\mathrm{Im}(k z^k) a_k + \mathrm{Re}(k z^k) b_k)$. -/
theorem scaled_deriv_fourierExtSeries_eq_re_im_sum {n : ℕ} (a b : Fin (n + 1) → ℝ) (x : ℝ) :
    -(2 / Real.pi) * deriv (fourierExtSeries (fun k ↦ (a k : ℂ) + Complex.I * (b k : ℂ))) x =
      ∑ k : Fin (n + 1),
        (((k : ℂ) * fourierExtNode x ^ (k : ℕ)).im * a k +
          ((k : ℂ) * fourierExtNode x ^ (k : ℕ)).re * b k) := by
  rw [scaled_deriv_fourierExtSeries, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]; ring

/-- Example 3 target function $f(x) = 1 / (10 - 9x)$ on $[-1, 1]$ (`vand.tex` line 278). -/
noncomputable def fourierExtTargetFun (x : ℝ) : ℝ := 1 / (10 - 9 * x)

/-- Unfolding lemma for `fourierExtTargetFun`. -/
theorem fourierExtTargetFun_def (x : ℝ) : fourierExtTargetFun x = 1 / (10 - 9 * x) := by rfl

/-- Evaluation simp lemma for `fourierExtTargetFun`. -/
@[simp, grind =]
theorem fourierExtTargetFun_apply (x : ℝ) : fourierExtTargetFun x = 1 / (10 - 9 * x) := by rfl

/-- Exact derivative $f'(x) = 9 / (10 - 9x)^2$ of `fourierExtTargetFun` on $[-1, 1]$. -/
theorem hasDerivAt_fourierExtTargetFun {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt fourierExtTargetFun (9 / (10 - 9 * x) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 10 - 9 * y) (-9) x := by
    convert (hasDerivAt_const x (10 : ℝ)).sub ((hasDerivAt_id x).const_mul (9 : ℝ)) using 1
    · ext y; simp
    · ring
  have hne : 10 - 9 * x ≠ 0 := by linarith [hx.2]
  convert hlin.inv hne using 1
  · ext y; simp [fourierExtTargetFun, one_div]
  · ring

/-- Scaled derivative $-\frac{2}{\pi} f'(x) = -\frac{18}{\pi (10 - 9x)^2}$ on $[-1, 1]$. -/
theorem scaled_deriv_fourierExtTargetFun {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    -(2 / Real.pi) * deriv fourierExtTargetFun x = -18 / (Real.pi * (10 - 9 * x) ^ 2) := by
  rw [(hasDerivAt_fourierExtTargetFun hx).deriv]
  have hpi := Real.pi_ne_zero
  have hne : 10 - 9 * x ≠ 0 := by linarith [hx.2]
  field_simp; ring

/-! ### Section 5 (Example 4): Planar Laplace equation and Dirichlet-to-Neumann map -/

/-- Any complex-$C^2$ function $h : \mathbb{C} \to \mathbb{C}$ is harmonic at $z$. -/
theorem harmonicAt_of_contDiffAt_complex {h : ℂ → ℂ} {z : ℂ} (hh : ContDiffAt ℂ 2 h z) :
    InnerProductSpace.HarmonicAt h z := hh.harmonicAt

/-- Any complex-$C^2$ function $h : \mathbb{C} \to \mathbb{C}$ has vanishing Laplacian at $z$. -/
theorem laplacian_eq_zero_of_contDiffAt_complex {h : ℂ → ℂ} {z : ℂ} (hh : ContDiffAt ℂ 2 h z) :
    Laplacian.laplacian h z = 0 := hh.harmonicAt.2.self_of_nhds

/-- The real part $u = \mathrm{Re}\,h$ of a complex-$C^2$ function $h$ is harmonic at $z$. -/
theorem harmonicAt_re_of_contDiffAt_complex {h : ℂ → ℂ} {z : ℂ} (hh : ContDiffAt ℂ 2 h z) :
    InnerProductSpace.HarmonicAt (fun w ↦ (h w).re) z := hh.harmonicAt.comp_CLM Complex.reCLM

/-- The planar Laplacian of $u = \mathrm{Re}\,h$ vanishes where $h$ is complex-$C^2$. -/
theorem laplacian_re_eq_zero_of_contDiffAt_complex {h : ℂ → ℂ} {z : ℂ} (hh : ContDiffAt ℂ 2 h z) :
    Laplacian.laplacian (fun w ↦ (h w).re) z = 0 :=
  (harmonicAt_re_of_contDiffAt_complex hh).2.self_of_nhds

/-- Automatic satisfaction of $-\Delta(\mathrm{Re}\,h) = 0$ where $h$ is complex-$C^2$. -/
theorem neg_laplacian_re_eq_zero_of_contDiffAt_complex {h : ℂ → ℂ} {z : ℂ}
    (hh : ContDiffAt ℂ 2 h z) :
    -Laplacian.laplacian (fun w ↦ (h w).re) z = 0 := by
  simp [laplacian_re_eq_zero_of_contDiffAt_complex hh]

/-- Any complex-analytic function $h : \mathbb{C} \to \mathbb{C}$ at $z$ is harmonic at $z$. -/
theorem harmonicAt_of_analyticAt_complex {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) :
    InnerProductSpace.HarmonicAt h z := hh.harmonicAt

/-- Any complex-analytic function $h : \mathbb{C} \to \mathbb{C}$ has vanishing Laplacian at
$z$. -/
theorem laplacian_eq_zero_of_analyticAt_complex {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) :
    Laplacian.laplacian h z = 0 := laplacian_eq_zero_of_contDiffAt_complex hh.contDiffAt

/-- The real part of a complex-analytic function at $z$ is harmonic at $z$. -/
theorem harmonicAt_re_of_analyticAt_complex {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) :
    InnerProductSpace.HarmonicAt (fun w ↦ (h w).re) z := hh.harmonicAt_re

/-- Automatic satisfaction of $-\Delta(\mathrm{Re}\,h) = 0$ at $z$ for analytic $h$. -/
theorem neg_laplacian_re_eq_zero_of_analyticAt_complex {h : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) :
    -Laplacian.laplacian (fun w ↦ (h w).re) z = 0 :=
  neg_laplacian_re_eq_zero_of_contDiffAt_complex hh.contDiffAt

/-- If $h$ is complex-analytic on a neighborhood of $\Omega$, then $\mathrm{Re}\,h$ is harmonic
on a neighborhood of $\Omega$. -/
theorem harmonicOnNhd_re_of_analyticOnNhd {h : ℂ → ℂ} {Ω : Set ℂ} (hh : AnalyticOnNhd ℂ h Ω) :
    InnerProductSpace.HarmonicOnNhd (fun w ↦ (h w).re) Ω := fun z hz ↦ (hh z hz).harmonicAt_re

/-- Pointwise Laplace equation $-\Delta(\mathrm{Re}\,h) = 0$ on $\Omega$ for analytic $h$. -/
theorem neg_laplacian_re_eq_zero_of_analyticOnNhd {h : ℂ → ℂ} {Ω : Set ℂ}
    (hh : AnalyticOnNhd ℂ h Ω) {z : ℂ} (hz : z ∈ Ω) :
    -Laplacian.laplacian (fun w ↦ (h w).re) z = 0 :=
  neg_laplacian_re_eq_zero_of_analyticAt_complex (hh z hz)

private lemma analyticAt_eval_poly (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ p.eval w) z := by
  have heq : (fun u : ℂ ↦ p.eval u) = fun u : ℂ ↦ ∑ e ∈ p.support, p.coeff e * u ^ e := by
    ext u; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heq]; fun_prop

/-- For any complex polynomial $p \in \mathbb{C}[X]$, $z \mapsto \mathrm{Re}(p(z))$ is harmonic
on a neighborhood of any $\Omega \subseteq \mathbb{C}$. -/
theorem harmonicOnNhd_re_eval_poly (p : ℂ[X]) (Ω : Set ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (p.eval z).re) Ω :=
  fun z _ ↦ harmonicAt_re_of_analyticAt_complex (analyticAt_eval_poly p z)

/-- Every real-part harmonic polynomial $w \mapsto \mathrm{Re}(p(w))$ satisfies $-\Delta u = 0$
everywhere on $\mathbb{C}$. -/
theorem neg_laplacian_re_eval_poly (p : ℂ[X]) (z : ℂ) :
    -Laplacian.laplacian (fun w ↦ (p.eval w).re) z = 0 :=
  neg_laplacian_re_eq_zero_of_analyticAt_complex (analyticAt_eval_poly p z)

/-- Planar directional/normal derivative $\partial_{\boldsymbol\nu} u(z) = \mathrm{d}u_z(\nu)$ of
$u : \mathbb{C} \to \mathbb{R}$ at $z$ in direction $\nu \in \mathbb{C}$. -/
noncomputable def normalDeriv (u : ℂ → ℝ) (ν z : ℂ) : ℝ := fderiv ℝ u z ν

/-- Unfolding lemma for `normalDeriv`. -/
theorem normalDeriv_def (u : ℂ → ℝ) (ν z : ℂ) : normalDeriv u ν z = fderiv ℝ u z ν := by rfl

/-- Evaluation simp lemma for `normalDeriv`. -/
@[simp, grind =]
theorem normalDeriv_apply (u : ℂ → ℝ) (ν z : ℂ) : normalDeriv u ν z = fderiv ℝ u z ν := by rfl

/-- Additivity of `normalDeriv` in the direction vector $\nu$. -/
theorem normalDeriv_add_dir (u : ℂ → ℝ) (ν₁ ν₂ z : ℂ) :
    normalDeriv u (ν₁ + ν₂) z = normalDeriv u ν₁ z + normalDeriv u ν₂ z :=
  map_add (fderiv ℝ u z) ν₁ ν₂

/-- Negation invariance of `normalDeriv` in the direction vector $\nu$. -/
theorem normalDeriv_neg_dir (u : ℂ → ℝ) (ν z : ℂ) :
    normalDeriv u (-ν) z = -normalDeriv u ν z := map_neg (fderiv ℝ u z) ν

/-- Real-scalar homogeneity of `normalDeriv` in the direction vector $\nu$. -/
theorem normalDeriv_smul_dir (u : ℂ → ℝ) (c : ℝ) (ν z : ℂ) :
    normalDeriv u (c • ν) z = c * normalDeriv u ν z := by
  simpa [normalDeriv_def] using (fderiv ℝ u z).map_smul c ν

/-- Additivity of `normalDeriv` in the function argument at differentiable points. -/
theorem normalDeriv_add {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (hu₁ : DifferentiableAt ℝ u₁ z) (hu₂ : DifferentiableAt ℝ u₂ z) (ν : ℂ) :
    normalDeriv (u₁ + u₂) ν z = normalDeriv u₁ ν z + normalDeriv u₂ ν z := by
  simp [normalDeriv, fderiv_add hu₁ hu₂]

/-- Real-scalar linearity of `normalDeriv` in the function argument at differentiable points. -/
theorem normalDeriv_const_smul (c : ℝ) {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (ν : ℂ) :
    normalDeriv (c • u) ν z = c * normalDeriv u ν z := by simp [normalDeriv, fderiv_const_smul hu]

private lemma hasFDerivAt_re_of_differentiableAt_complex {h : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) :
    HasFDerivAt (fun w ↦ (h w).re) (Complex.reCLM.comp (deriv h z • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.reCLM.hasFDerivAt.comp z hh.hasDerivAt.complexToReal_fderiv

private lemma hasFDerivAt_im_of_differentiableAt_complex {h : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) :
    HasFDerivAt (fun w ↦ (h w).im) (Complex.imCLM.comp (deriv h z • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.imCLM.hasFDerivAt.comp z hh.hasDerivAt.complexToReal_fderiv

/-- Directional derivative $\partial_{\boldsymbol\nu}(\mathrm{Re}\,h)(z) =
\mathrm{Re}(\nu h'(z))$. -/
theorem normalDeriv_re_eq {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z) (ν : ℂ) :
    normalDeriv (fun w ↦ (h w).re) ν z = (ν * deriv h z).re := by
  rw [normalDeriv_def, (hasFDerivAt_re_of_differentiableAt_complex hh).fderiv]; simp [mul_comm]

/-- Directional derivative $\partial_{\boldsymbol\nu}(\mathrm{Im}\,h)(z) =
\mathrm{Im}(\nu h'(z))$. -/
theorem normalDeriv_im_eq {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z) (ν : ℂ) :
    normalDeriv (fun w ↦ (h w).im) ν z = (ν * deriv h z).im := by
  rw [normalDeriv_def, (hasFDerivAt_im_of_differentiableAt_complex hh).fderiv]; simp [mul_comm]

/-- Coordinate expansion of $\partial_{\boldsymbol\nu}(\mathrm{Re}\,h)(z)$ for
$\nu = \nu_1 + \mathrm{i}\nu_2$. -/
theorem normalDeriv_re_ofReal_add_I_mul {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z)
    (ν₁ ν₂ : ℝ) :
    normalDeriv (fun w ↦ (h w).re) ((ν₁ : ℂ) + Complex.I * (ν₂ : ℂ)) z =
      ν₁ * (deriv h z).re - ν₂ * (deriv h z).im := by
  rw [normalDeriv_re_eq hh]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_im]; ring

/-- Horizontal partial derivative $\partial_x u(z) = \mathrm{Re}(h'(z))$ for
$u = \mathrm{Re}\,h$. -/
theorem fderiv_re_apply_one {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z) :
    fderiv ℝ (fun w ↦ (h w).re) z 1 = (deriv h z).re := by simpa using normalDeriv_re_eq hh 1

/-- Vertical partial derivative $\partial_y u(z) = -\mathrm{Im}(h'(z))$ for
$u = \mathrm{Re}\,h$. -/
theorem fderiv_re_apply_I {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z) :
    fderiv ℝ (fun w ↦ (h w).re) z Complex.I = -(deriv h z).im := by
  simpa using normalDeriv_re_eq hh Complex.I

/-- Cauchy--Riemann formula $h'(z) = \partial_x u(z) - \mathrm{i}\partial_y u(z)$ for
$u = \mathrm{Re}\,h$. -/
theorem deriv_eq_partial_sub_I_mul_partial {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z) :
    deriv h z =
      (fderiv ℝ (fun w ↦ (h w).re) z 1 : ℂ) -
        Complex.I * (fderiv ℝ (fun w ↦ (h w).re) z Complex.I : ℂ) := by
  rw [fderiv_re_apply_one hh, fderiv_re_apply_I hh]; apply Complex.ext <;> simp

/-- Real part of a complex polynomial $\sum_{k=0}^n (a_k + \mathrm{i} b_k) z^k$. -/
noncomputable def harmonicPolyVal {n : ℕ} (a b : Fin (n + 1) → ℝ) (z : ℂ) : ℝ :=
  ((∑ k : Fin (n + 1),
    Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) * Polynomial.X ^ (k : ℕ)).eval z).re

/-- Unfolding lemma for `harmonicPolyVal`. -/
theorem harmonicPolyVal_def {n : ℕ} (a b : Fin (n + 1) → ℝ) (z : ℂ) :
    harmonicPolyVal a b z = ((∑ k : Fin (n + 1),
      Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) *
        Polynomial.X ^ (k : ℕ)).eval z).re := by rfl

/-- Evaluation simp lemma for `harmonicPolyVal`. -/
@[simp, grind =]
theorem harmonicPolyVal_apply {n : ℕ} (a b : Fin (n + 1) → ℝ) (z : ℂ) :
    harmonicPolyVal a b z = ((∑ k : Fin (n + 1),
      Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) *
        Polynomial.X ^ (k : ℕ)).eval z).re := by rfl

/-- `harmonicPolyVal a b` is harmonic on a neighborhood of any $\Omega \subseteq \mathbb{C}$. -/
theorem harmonicOnNhd_harmonicPolyVal {n : ℕ} (a b : Fin (n + 1) → ℝ) (Ω : Set ℂ) :
    InnerProductSpace.HarmonicOnNhd (harmonicPolyVal a b) Ω := harmonicOnNhd_re_eval_poly _ Ω

/-- `harmonicPolyVal a b` satisfies $-\Delta u = 0$ everywhere on $\mathbb{C}$. -/
theorem neg_laplacian_harmonicPolyVal {n : ℕ} (a b : Fin (n + 1) → ℝ) (z : ℂ) :
    -Laplacian.laplacian (harmonicPolyVal a b) z = 0 := neg_laplacian_re_eval_poly _ z

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) (z : ℂ) :
    (∑ j ∈ s, p j).eval z = ∑ j ∈ s, (p j).eval z := map_sum (Polynomial.evalRingHom z) p s

/-- Dirichlet expansion $u(z) = \sum_{k=0}^n (\mathrm{Re}(z^k) a_k - \mathrm{Im}(z^k) b_k)$. -/
theorem harmonicPolyVal_eq_sum {n : ℕ} (a b : Fin (n + 1) → ℝ) (z : ℂ) :
    harmonicPolyVal a b z =
      ∑ k : Fin (n + 1), ((z ^ (k : ℕ)).re * a k - (z ^ (k : ℕ)).im * b k) := by
  rw [harmonicPolyVal_def, eval_finset_sum_poly, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_im]; ring

/-- Splitting `harmonicPolyVal a b z` into $a_0$ plus positive-degree terms $k = 1, \dots, n$. -/
theorem harmonicPolyVal_eq_a_zero_add_sum {n : ℕ} (a b : Fin (n + 1) → ℝ) (z : ℂ) :
    harmonicPolyVal a b z =
      a 0 + ∑ k : Fin n,
        ((z ^ ((k : ℕ) + 1)).re * a k.succ - (z ^ ((k : ℕ) + 1)).im * b k.succ) := by
  rw [harmonicPolyVal_eq_sum, Fin.sum_univ_succ]; simp

private lemma hasDerivAt_harmonicPolyComplex {n : ℕ} (a b : Fin (n + 1) → ℝ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ (∑ k : Fin (n + 1),
        Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) * Polynomial.X ^ (k : ℕ)).eval w)
      (∑ k : Fin n, ((a k.succ : ℂ) + Complex.I * (b k.succ : ℂ)) *
        ((((k : ℕ) + 1 : ℕ) : ℂ) * z ^ (k : ℕ))) z := by
  have heq : (fun w : ℂ ↦ (∑ k : Fin (n + 1),
      Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) * Polynomial.X ^ (k : ℕ)).eval w) =
      fun w : ℂ ↦ ∑ k : Fin (n + 1), ((a k : ℂ) + Complex.I * (b k : ℂ)) * w ^ (k : ℕ) := by
    ext w; rw [eval_finset_sum_poly]; simp
  rw [heq]
  have hsum : HasDerivAt
      (fun w : ℂ ↦ ∑ k : Fin (n + 1), ((a k : ℂ) + Complex.I * (b k : ℂ)) * w ^ (k : ℕ)) _ z :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_pow (k : ℕ) z).const_mul ((a k : ℂ) + Complex.I * (b k : ℂ))
  refine hsum.congr_deriv ?_; rw [Fin.sum_univ_succ]; simp

/-- Dirichlet-to-Neumann normal derivative expansion of `harmonicPolyVal`:
$\partial_{\boldsymbol\nu} u(z) =
\sum_{k=1}^n (\nu_1 \mathrm{Re}(z^{k-1}) k - \nu_2 \mathrm{Im}(z^{k-1}) k) a_k -
\sum_{k=1}^n (\nu_2 \mathrm{Re}(z^{k-1}) k + \nu_1 \mathrm{Im}(z^{k-1}) k) b_k$. -/
theorem normalDeriv_harmonicPolyVal_eq_sum {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (ν₁ ν₂ : ℝ) (z : ℂ) :
    normalDeriv (harmonicPolyVal a b) ((ν₁ : ℂ) + Complex.I * (ν₂ : ℂ)) z =
      (∑ k : Fin n,
        (ν₁ * (z ^ (k : ℕ)).re * (((k : ℕ) + 1 : ℕ) : ℝ) -
          ν₂ * (z ^ (k : ℕ)).im * (((k : ℕ) + 1 : ℕ) : ℝ)) * a k.succ) -
      (∑ k : Fin n,
        (ν₂ * (z ^ (k : ℕ)).re * (((k : ℕ) + 1 : ℕ) : ℝ) +
          ν₁ * (z ^ (k : ℕ)).im * (((k : ℕ) + 1 : ℕ) : ℝ)) * b k.succ) := by
  have hd := hasDerivAt_harmonicPolyComplex a b z
  change normalDeriv (fun w ↦ (∑ k : Fin (n + 1),
      Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) * Polynomial.X ^ (k : ℕ)).eval w |>.re)
      ((ν₁ : ℂ) + Complex.I * (ν₂ : ℂ)) z = _
  rw [normalDeriv_re_eq hd.differentiableAt, hd.deriv, Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.natCast_re, Complex.natCast_im]; ring

/-- Radial profile $r(t) = \frac{7}{10} + \frac{1}{4}\cos(4t - 2) + \frac{1}{20}\cos(8t - 4)$ of
Example 4's star-shaped domain (`vand.tex` line 353). -/
noncomputable def dtnStarRadius (t : ℝ) : ℝ :=
  7 / 10 + (1 / 4) * Real.cos (4 * t - 2) + (1 / 20) * Real.cos (8 * t - 4)

/-- Unfolding lemma for `dtnStarRadius`. -/
theorem dtnStarRadius_def (t : ℝ) :
    dtnStarRadius t =
      7 / 10 + (1 / 4) * Real.cos (4 * t - 2) + (1 / 20) * Real.cos (8 * t - 4) := by rfl

/-- Evaluation simp lemma for `dtnStarRadius`. -/
@[simp, grind =]
theorem dtnStarRadius_apply (t : ℝ) :
    dtnStarRadius t =
      7 / 10 + (1 / 4) * Real.cos (4 * t - 2) + (1 / 20) * Real.cos (8 * t - 4) := by rfl

/-- Uniform lower bound $2/5 \le r(t)$ for `dtnStarRadius`. -/
theorem two_fifths_le_dtnStarRadius (t : ℝ) : (2 / 5 : ℝ) ≤ dtnStarRadius t := by
  rw [dtnStarRadius_def]
  linarith [Real.neg_one_le_cos (4 * t - 2), Real.neg_one_le_cos (8 * t - 4)]

/-- Uniform upper bound $r(t) \le 1$ for `dtnStarRadius`. -/
theorem dtnStarRadius_le_one (t : ℝ) : dtnStarRadius t ≤ 1 := by
  rw [dtnStarRadius_def]; linarith [Real.cos_le_one (4 * t - 2), Real.cos_le_one (8 * t - 4)]

/-- Boundary curve $\gamma(t) = \mathrm{e}^{\mathrm{i} t} r(t)$ of Example 4's star-shaped
domain (`vand.tex` line 353). -/
noncomputable def dtnStarCurve (t : ℝ) : ℂ := Complex.exp (Complex.I * t) * (dtnStarRadius t : ℂ)

/-- Unfolding lemma for `dtnStarCurve`. -/
theorem dtnStarCurve_def (t : ℝ) :
    dtnStarCurve t = Complex.exp (Complex.I * t) * (dtnStarRadius t : ℂ) := by rfl

/-- Evaluation simp lemma for `dtnStarCurve`. -/
@[simp, grind =]
theorem dtnStarCurve_apply (t : ℝ) :
    dtnStarCurve t = Complex.exp (Complex.I * t) * (dtnStarRadius t : ℂ) := by rfl

private lemma hasDerivAt_dtnStarRadius (t : ℝ) :
    HasDerivAt dtnStarRadius (-Real.sin (4 * t - 2) - (2 / 5 : ℝ) * Real.sin (8 * t - 4)) t := by
  have ha : HasDerivAt (fun x : ℝ ↦ 4 * x - 2) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const (2 : ℝ)
  have hb : HasDerivAt (fun x : ℝ ↦ 8 * x - 4) 8 t := by
    simpa using ((hasDerivAt_id t).const_mul (8 : ℝ)).sub_const (4 : ℝ)
  convert ((hasDerivAt_const t (7 / 10 : ℝ)).add (ha.cos.const_mul (1 / 4 : ℝ))).add
      (hb.cos.const_mul (1 / 20 : ℝ)) using 1
  · ext x; simp [dtnStarRadius]
  · ring

/-- Complex tangent derivative $\gamma'(t)$ of `dtnStarCurve`. -/
theorem hasDerivAt_dtnStarCurve (t : ℝ) :
    HasDerivAt dtnStarCurve
      (Complex.exp (Complex.I * t) *
        (((-Real.sin (4 * t - 2) - (2 / 5 : ℝ) * Real.sin (8 * t - 4) : ℝ) : ℂ) +
          Complex.I * (dtnStarRadius t : ℂ))) t := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).cexp
  convert hexp.mul (hasDerivAt_dtnStarRadius t).ofReal_comp using 1
  · ext x; simp [dtnStarCurve]
  · push_cast; ring

/-- Non-vanishing of the tangent velocity $\gamma'(t) \neq 0$ along `dtnStarCurve`. -/
theorem deriv_dtnStarCurve_ne_zero (t : ℝ) : deriv dtnStarCurve t ≠ 0 := by
  rw [(hasDerivAt_dtnStarCurve t).deriv]
  refine mul_ne_zero (Complex.exp_ne_zero _) fun h ↦ ?_
  have him := congr_arg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, Complex.zero_im] at him
  linarith [two_fifths_le_dtnStarRadius t]

/-- Outward unit normal $\nu(t) = -\mathrm{i} \gamma'(t) / \|\gamma'(t)\|$ on `dtnStarCurve`. -/
noncomputable def dtnStarNormal (t : ℝ) : ℂ :=
  (-Complex.I * deriv dtnStarCurve t) / (‖deriv dtnStarCurve t‖ : ℂ)

/-- Unfolding lemma for `dtnStarNormal`. -/
theorem dtnStarNormal_def (t : ℝ) :
    dtnStarNormal t =
      (-Complex.I * deriv dtnStarCurve t) / (‖deriv dtnStarCurve t‖ : ℂ) := by rfl

/-- `dtnStarNormal t` has unit Euclidean norm for every $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem norm_dtnStarNormal (t : ℝ) : ‖dtnStarNormal t‖ = 1 := by
  rw [dtnStarNormal_def, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (deriv_dtnStarCurve_ne_zero t))

/-- Orthogonality of `dtnStarNormal t` and `deriv dtnStarCurve t` in
$\mathbb{R}^2 \cong \mathbb{C}$. -/
theorem inner_dtnStarNormal_deriv_dtnStarCurve (t : ℝ) :
    inner ℝ (dtnStarNormal t) (deriv dtnStarCurve t) = 0 := by
  rw [dtnStarNormal_def, Complex.inner]
  set w : ℂ := deriv dtnStarCurve t
  have hmul : w * starRingEnd ℂ ((-Complex.I * w) / (‖w‖ : ℂ)) =
      Complex.I * ((Complex.normSq w / ‖w‖ : ℝ) : ℂ) := by
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [Complex.ofReal_div, ← Complex.mul_conj]; ring
  rw [hmul, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Closed star-shaped domain $\overline{\Omega} = \{s \gamma(t) : s \in [0, 1], t \in \mathbb{R}\}$
for Example 4 (`vand.tex` lines 351--355). -/
def dtnStarClosedDomain : Set ℂ :=
  {z : ℂ | ∃ (s : ℝ) (t : ℝ), s ∈ Set.Icc 0 1 ∧ z = (s : ℂ) * dtnStarCurve t}

/-- Unfolding lemma for `dtnStarClosedDomain`. -/
theorem dtnStarClosedDomain_def :
    dtnStarClosedDomain =
      {z : ℂ | ∃ (s : ℝ) (t : ℝ), s ∈ Set.Icc 0 1 ∧ z = (s : ℂ) * dtnStarCurve t} := by rfl

private lemma dtnStarRadius_lt_seven_tenths_of_sin_zero {t : ℝ} (hsin : Real.sin t = 0) :
    dtnStarRadius t < 7 / 10 := by
  obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.mp hsin
  have h42 : Real.cos (4 * ((k : ℝ) * Real.pi) - 2) = Real.cos 2 := by
    rw [← Real.cos_neg, show -(4 * ((k : ℝ) * Real.pi) - 2) =
      2 - ((2 * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_sub_int_mul_two_pi]
  have h84 : Real.cos (8 * ((k : ℝ) * Real.pi) - 4) = Real.cos 4 := by
    rw [← Real.cos_neg, show -(8 * ((k : ℝ) * Real.pi) - 4) =
      4 - ((4 * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_sub_int_mul_two_pi]
  have hneg2 : Real.cos 2 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])
  have hneg4 : Real.cos 4 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])
  rw [dtnStarRadius_def, h42, h84]; linarith

/-- For every $z \in \overline{\Omega}$, the shifted point $4/5 + z$ lies in `Complex.slitPlane`,
ensuring analyticity of $\log(4/5 + z)$ on $\overline{\Omega}$. -/
theorem four_fifths_add_mem_slitPlane_of_mem_dtnStarClosedDomain {z : ℂ}
    (hz : z ∈ dtnStarClosedDomain) : (4 / 5 : ℂ) + z ∈ Complex.slitPlane := by
  rcases hz with ⟨s, t, hs, rfl⟩
  have hexp : Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    simpa [mul_comm Complex.I] using Complex.exp_ofReal_mul_I t
  have hw : (4 / 5 : ℂ) + (s : ℂ) * dtnStarCurve t =
      ((4 / 5 + s * dtnStarRadius t * Real.cos t : ℝ) : ℂ) +
        ((s * dtnStarRadius t * Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [dtnStarCurve_def, hexp]; push_cast; ring
  rw [hw, Complex.slitPlane_eq_union, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_im]
  simp only [mul_zero, sub_zero, mul_one, zero_add, add_zero]
  by_cases him : s * dtnStarRadius t * Real.sin t = 0
  · refine Or.inl ?_
    have hr_pos : 0 < dtnStarRadius t :=
      lt_of_lt_of_le (by norm_num) (two_fifths_le_dtnStarRadius t)
    rcases mul_eq_zero.mp him with hsr | hsin
    · rcases mul_eq_zero.mp hsr with hs0 | hr0
      · rw [hs0]; norm_num
      · linarith
    · by_cases hcos : 0 ≤ Real.cos t
      · linarith [mul_nonneg (mul_nonneg hs.1 hr_pos.le) hcos]
      · push Not at hcos
        have hr_lt := dtnStarRadius_lt_seven_tenths_of_sin_zero hsin
        have hsr_lt : s * dtnStarRadius t < 7 / 10 :=
          (mul_le_mul_of_nonneg_right hs.2 hr_pos.le).trans_lt (by linarith)
        nlinarith [hs.1, hr_pos, Real.neg_one_le_cos t]
  · exact Or.inr him

/-- Example 4 Dirichlet data $f(z) = \mathrm{Re}(\log(4/5 + z)^2)$ (`vand.tex` line 351). -/
noncomputable def dtnLogDirichlet (z : ℂ) : ℝ := (Complex.log ((4 / 5 : ℂ) + z) ^ 2).re

/-- Unfolding lemma for `dtnLogDirichlet`. -/
theorem dtnLogDirichlet_def (z : ℂ) :
    dtnLogDirichlet z = (Complex.log ((4 / 5 : ℂ) + z) ^ 2).re := by rfl

/-- `dtnLogDirichlet` is harmonic on a neighborhood of `dtnStarClosedDomain`. -/
theorem harmonicOnNhd_dtnLogDirichlet :
    InnerProductSpace.HarmonicOnNhd dtnLogDirichlet dtnStarClosedDomain := by
  refine harmonicOnNhd_re_of_analyticOnNhd fun z hz ↦ ?_
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ (4 / 5 : ℂ) + w) z := by fun_prop
  exact (hlin.clog (four_fifths_add_mem_slitPlane_of_mem_dtnStarClosedDomain hz)).pow 2

/-- Exact outward normal derivative of `dtnLogDirichlet` along `dtnStarCurve`:
$\partial_{\boldsymbol\nu} u(\gamma(t)) =
\mathrm{Re}\!\left(\nu(t) \frac{2 \log(4/5 + \gamma(t))}{4/5 + \gamma(t)}\right)$. -/
theorem normalDeriv_dtnLogDirichlet (t : ℝ) :
    normalDeriv dtnLogDirichlet (dtnStarNormal t) (dtnStarCurve t) =
      (dtnStarNormal t *
        (2 * Complex.log ((4 / 5 : ℂ) + dtnStarCurve t) /
          ((4 / 5 : ℂ) + dtnStarCurve t))).re := by
  have hslit : (4 / 5 : ℂ) + dtnStarCurve t ∈ Complex.slitPlane :=
    four_fifths_add_mem_slitPlane_of_mem_dtnStarClosedDomain ⟨1, t, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hlin : HasDerivAt (fun w : ℂ ↦ (4 / 5 : ℂ) + w) 1 (dtnStarCurve t) := by
    convert (hasDerivAt_id (dtnStarCurve t)).const_add (4 / 5 : ℂ) using 1; ext w; simp
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log ((4 / 5 : ℂ) + w) ^ 2)
      (2 * Complex.log ((4 / 5 : ℂ) + dtnStarCurve t) / ((4 / 5 : ℂ) + dtnStarCurve t))
      (dtnStarCurve t) := by convert (hlin.clog hslit).pow 2 using 1; ring
  have hnd := normalDeriv_re_eq hlog.differentiableAt (dtnStarNormal t)
  rw [hlog.deriv] at hnd; exact hnd

/-! ### Section 6 (Example 5): Continuous Steklov formulation and holomorphic basis expansion -/

/-- Real-part expansion $\mathrm{Re}(\sum_k (a_k + \mathrm{i} b_k) q_k(z)) =
\sum_k \mathrm{Re}(q_k(z)) a_k - \sum_k \mathrm{Im}(q_k(z)) b_k$. -/
theorem re_sum_complex_basis {ι : Type*} [Fintype ι] (q : ι → ℂ → ℂ) (a b : ι → ℝ) (z : ℂ) :
    (∑ k : ι, ((a k : ℂ) + Complex.I * (b k : ℂ)) * q k z).re =
      (∑ k : ι, (q k z).re * a k) - (∑ k : ι, (q k z).im * b k) := by
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_im]; ring

/-- Directional/normal derivative expansion of $\mathrm{Re}(\sum_k (a_k + \mathrm{i} b_k) q_k(z))$
for complex-differentiable basis functions $q_k : \mathbb{C} \to \mathbb{C}$. -/
theorem normalDeriv_re_sum_complex_basis {ι : Type*} [Fintype ι] (q : ι → ℂ → ℂ)
    (a b : ι → ℝ) {z : ℂ} (hq : ∀ k : ι, DifferentiableAt ℂ (q k) z) (ν₁ ν₂ : ℝ) :
    normalDeriv (fun w ↦ (∑ k : ι, ((a k : ℂ) + Complex.I * (b k : ℂ)) * q k w).re)
        ((ν₁ : ℂ) + Complex.I * (ν₂ : ℂ)) z =
      (∑ k : ι, (ν₁ * (deriv (q k) z).re - ν₂ * (deriv (q k) z).im) * a k) -
      (∑ k : ι, (ν₁ * (deriv (q k) z).im + ν₂ * (deriv (q k) z).re) * b k) := by
  have hd : HasDerivAt (fun w ↦ ∑ k : ι, ((a k : ℂ) + Complex.I * (b k : ℂ)) * q k w)
      (∑ k : ι, ((a k : ℂ) + Complex.I * (b k : ℂ)) * deriv (q k) z) z :=
    HasDerivAt.fun_sum fun k _ ↦ (hq k).hasDerivAt.const_mul ((a k : ℂ) + Complex.I * (b k : ℂ))
  rw [normalDeriv_re_eq hd.differentiableAt, hd.deriv, Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Continuous planar Laplace--Steklov eigenpair $(u, \lambda)$ on domain $\Omega \subseteq
\mathbb{C}$ with boundary $\Gamma \subseteq \mathbb{C}$ and outward normal $\nu$. -/
def IsPlanarSteklovEigenpair (Ω Γ : Set ℂ) (ν : ℂ → ℂ) (u : ℂ → ℝ) (lam : ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd u Ω ∧ (∃ z ∈ Ω, u z ≠ 0) ∧
    ∀ z ∈ Γ, normalDeriv u (ν z) z = lam * u z

/-- Unfolding lemma for `IsPlanarSteklovEigenpair`. -/
theorem isPlanarSteklovEigenpair_def (Ω Γ : Set ℂ) (ν : ℂ → ℂ) (u : ℂ → ℝ) (lam : ℝ) :
    IsPlanarSteklovEigenpair Ω Γ ν u lam = (InnerProductSpace.HarmonicOnNhd u Ω ∧
      (∃ z ∈ Ω, u z ≠ 0) ∧ ∀ z ∈ Γ, normalDeriv u (ν z) z = lam * u z) := by rfl

/-- Characterization of `IsPlanarSteklovEigenpair`. -/
@[simp, grind =]
theorem isPlanarSteklovEigenpair_iff (Ω Γ : Set ℂ) (ν : ℂ → ℂ) (u : ℂ → ℝ) (lam : ℝ) :
    IsPlanarSteklovEigenpair Ω Γ ν u lam ↔ InnerProductSpace.HarmonicOnNhd u Ω ∧
      (∃ z ∈ Ω, u z ≠ 0) ∧ ∀ z ∈ Γ, normalDeriv u (ν z) z = lam * u z := by rfl

/-- Every nonzero constant function $u \equiv c$ ($c \neq 0$) on a nonempty domain $\Omega$ is a
Steklov eigenfunction with eigenvalue $\lambda = 0$. -/
theorem isPlanarSteklovEigenpair_const_zero {Ω : Set ℂ} (hΩ : Ω.Nonempty) (Γ : Set ℂ)
    (ν : ℂ → ℂ) {c : ℝ} (hc : c ≠ 0) :
    IsPlanarSteklovEigenpair Ω Γ ν (fun _ ↦ c) 0 := by
  obtain ⟨z₀, hz₀⟩ := hΩ
  exact ⟨InnerProductSpace.harmonicOnNhd_const c, ⟨z₀, hz₀, hc⟩, fun z _ ↦ by simp⟩

end Papers.arxiv_2207_01852
