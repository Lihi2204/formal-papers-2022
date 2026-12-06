module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11696.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Basic Extremum Seeking Loop Model, High-Pass Filter ODEs, and Bernoulli Solution

This module formalizes the basic quadratic extremum seeking (ES) loop with ideal and first-order
high-pass filters, its Riccati and first-order Bernoulli differential equations, and the Floquet
decomposition of the closed-form first-order trajectory from Metsch, Neuhauser, Jouffroy,
Laleg-Kirati, and Reger, *Accelerating Extremum Seeking Convergence by Richardson Extrapolation
Methods* (`arXiv:2203.11696v1`), proved under standard Lean axioms. Exact three-point and
four-point parameter extraction laws are proved in `Papers.arxiv_2203_11696.BasicExactExtraction`,
and the small-$\epsilon$ Riccati perturbation expansion is proved in
`Papers.arxiv_2203_11696.BasicAsymptotics`.

## Main declarations

- `Papers.arxiv_2203_11696.quadObjective_dither_sub_const`,
  `basic_riccati_ode_of_quad_loop`, `basic_error_ode_of_ideal_highpass_loop`,
  `basic_error_ode_of_firstOrderHighPass_loop`, `isBasicRiccatiSolOn_of_ideal_highpass_loop`,
  `basic_riccati_ode_of_integral_loop`, and `basic_noiseless_riccati_ode_of_integral_loop`:
  differentiation of the Fig. \ref{noiseloop} high-pass filter integral loop equations for
  $f(x) = a + b(x - L)^2$ to the noisy and noiseless Riccati ODEs.
- `Papers.arxiv_2203_11696.supplemma1`, `supplemma1_explicit`,
  `basicFirstOrderSol_solves_bernoulli`, `basicDenom_pos_of_large_C`, and
  `basicTildeC_pos_of_large_C`: closed-form solution $x(t) = L + x_0(t)/\varphi(t)$ of the
  first-order Bernoulli ODE and global positivity criteria.
- `Papers.arxiv_2203_11696.basicFirstOrderSol_shift`, `tendsto_basicFirstOrderSol_shift`,
  `basicFirstOrderSol_shift_of_tildeC_eq_zero`, `suppdiff_eq`, `suppdiff_ne_zero`,
  `basicFirstOrderSol_diff_eq`, and `basicFirstOrderSol_diff_ne_zero`: Floquet decomposition
  $\varphi(t) = \tilde{C} + X(t)$, shifted rational model, and non-vanishing forward differences.

## Source correspondence
- Section II.A & Section III.A, Equations (6)–(9) and Section IV.A–B, Equation (21):
  `quadObjective_dither_sub_const`, `basic_riccati_ode_of_quad_loop`,
  `basic_error_ode_of_ideal_highpass_loop`, `basic_error_ode_of_firstOrderHighPass_loop`,
  `basic_riccati_ode_of_integral_loop`, `basic_noiseless_riccati_ode_of_integral_loop`,
  `basicFirstOrderSol_shift`.
- Appendix B and Supplementary Section F, Equation (30)
  and Lemma F.3: `supplemma1`, `supplemma1_explicit`,
  `basicFirstOrderSol_solves_bernoulli`.
- Supplementary Section G, Equations (32)–(33): `suppdiff_eq`, `suppdiff_ne_zero`,
  `basicFirstOrderSol_diff_eq`,
  `basicFirstOrderSol_diff_ne_zero`.

## Formalization notes
- In Fig. \ref{noiseloop} (`PaperUndSupp.tex:202`), the high-pass filter block is depicted with
  transfer function $\frac{s}{s+h}$, whereas Eq. (7) (`PaperUndSupp.tex:241–242`) and the
  Mathematica listings (`inputSupp.tex:689–691`) treat $\mathcal{F}$ as ideal DC-offset removal
  $\mathcal{F}[u](t) = u(t) - a$ (the $h = 0, \eta_0 = a$ limit of `firstOrderHighPass h η₀`).
  Both the general $h$-dependent filter identity (`basic_error_ode_of_firstOrderHighPass_loop`)
  and the ideal DC-blocking loop (`isBasicRiccatiSolOn_of_ideal_highpass_loop`) are formalized.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Part 1: Quadratic Objective, High-Pass Filter Loop Equations, and Riccati ODEs -/

/-- High-pass filtering the dithered quadratic objective $f(x + \epsilon\sin(\omega t))$ by
removing the constant offset $a$ yields $b(x - L + \epsilon\sin(\omega t))^2$. -/
theorem quadObjective_dither_sub_const (a b L x ε ω t : ℝ) :
    quadObjective a b L (x + ε * Real.sin (ω * t)) - a =
      b * (x - L + ε * Real.sin (ω * t)) ^ 2 := by
  rw [quadObjective_def]; ring

private theorem hasDerivAt_firstOrderHighPass_quad_loop {a b L ε ω h η₀ : ℝ}
    {x ν : ℝ → ℝ} (hx : Continuous x) (hν : Continuous ν)
    (hloop : ∀ t : ℝ, x t = x 0 -
      ∫ s in (0 : ℝ)..t,
        firstOrderHighPass h η₀
          (fun u ↦ quadObjective a b L (x u + ε * Real.sin (ω * u)) + ν u) s *
          Real.sin (ω * s))
    (t : ℝ) :
    HasDerivAt (fun s ↦ x s - L)
      (-((b * (x t - L + ε * Real.sin (ω * t)) ^ 2 + ν t) * Real.sin (ω * t)) +
        (Real.exp (-h * t) * η₀ - a +
          h * ∫ τ in (0 : ℝ)..t, Real.exp (-h * (t - τ)) *
            (quadObjective a b L (x τ + ε * Real.sin (ω * τ)) + ν τ)) *
          Real.sin (ω * t)) t := by
  let u : ℝ → ℝ := fun τ ↦ quadObjective a b L (x τ + ε * Real.sin (ω * τ)) + ν τ
  have hu_cont : Continuous u := by
    rw [show u = fun τ ↦ a + b * (x τ + ε * Real.sin (ω * τ) - L) ^ 2 + ν τ by
      ext τ; dsimp [u]; rw [quadObjective_def]]
    fun_prop
  let g : ℝ → ℝ := fun τ ↦ Real.exp (h * τ) * u τ
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hG_cont : Continuous (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, g τ) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
        hg_cont.continuousAt).continuousAt
  have hint_eq : ∀ s : ℝ,
      (∫ τ in (0 : ℝ)..s, Real.exp (-h * (s - τ)) * u τ) =
        Real.exp (-h * s) * ∫ τ in (0 : ℝ)..s, g τ := fun s ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp [g]; rw [← mul_assoc, ← Real.exp_add, show -h * (s - τ) = -h * s + h * τ by ring]
  have hhp_cont : Continuous (fun s ↦ firstOrderHighPass h η₀ u s) := by
    rw [show (fun s ↦ firstOrderHighPass h η₀ u s) = fun s ↦
      u s - (Real.exp (-h * s) * η₀ + h * (Real.exp (-h * s) * ∫ τ in (0 : ℝ)..s, g τ)) by
      ext s; rw [firstOrderHighPass_def, hint_eq]]
    fun_prop
  let F : ℝ → ℝ := fun s ↦ firstOrderHighPass h η₀ u s * Real.sin (ω * s)
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hI_deriv : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, F s) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
      (hF_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hF_cont.continuousAt
  have hx_deriv : HasDerivAt x (-F t) t := by
    rw [funext hloop]
    have hsub := (hasDerivAt_const t (x 0)).sub hI_deriv
    rw [zero_sub] at hsub; exact hsub
  convert hx_deriv.sub_const L using 1
  dsimp [F, u]; rw [firstOrderHighPass_def, quadObjective_def]; ring

/-- Connecting the Fig. \ref{noiseloop} high-pass filter (`firstOrderHighPass 0 a`, equivalently
`idealHighPass a`) and quadratic objective `quadObjective a b L` with additive noise $\nu$ to the
noisy Riccati ODE (Eq. (21), ). -/
theorem basic_riccati_ode_of_quad_loop {a b L ε ω : ℝ} {x ν y : ℝ → ℝ}
    (hx : Continuous x) (hν : Continuous ν)
    (hloop : ∀ t : ℝ, x t = x 0 -
      ∫ s in (0 : ℝ)..t,
        firstOrderHighPass 0 a
          (fun u ↦ quadObjective a b L (x u + ε * Real.sin (ω * u)) + ν u) s *
          Real.sin (ω * s))
    (hy : ∀ t : ℝ, y t = x t - L) (t : ℝ) :
    HasDerivAt y (-((b * (y t + ε * Real.sin (ω * t)) ^ 2 + ν t) * Real.sin (ω * t))) t ∧
    deriv y t + ε * b * (1 - Real.cos (2 * ω * t)) * y t + b * y t ^ 2 * Real.sin (ω * t) =
      -b * ε ^ 2 * Real.sin (ω * t) ^ 3 - ν t * Real.sin (ω * t) := by
  have hd := hasDerivAt_firstOrderHighPass_quad_loop hx hν hloop t
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, sub_self, add_zero] at hd
  have hy_deriv : HasDerivAt y
      (-((b * (y t + ε * Real.sin (ω * t)) ^ 2 + ν t) * Real.sin (ω * t))) t := by
    have hy' : y = fun s ↦ x s - L := funext hy
    rw [hy t]; rw [hy']; exact hd
  refine ⟨hy_deriv, ?_⟩
  rw [hy_deriv.deriv]
  have hcos : Real.cos (2 * ω * t) = 1 - 2 * Real.sin (ω * t) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (ω * t)
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul']; linarith
  rw [hcos]; ring

/-- Differentiating the noiseless Fig. \ref{noiseloop} integral loop equation with the ideal
DC-blocking high-pass filter `idealHighPass a` applied to `quadObjective a b L` yields the error
ODE $\dot{e}(t) = -b(e(t) + \epsilon\sin(\omega t))^2 \sin(\omega t)$ for $e(t) = x(t) - L$. -/
theorem basic_error_ode_of_ideal_highpass_loop {a b L ε ω : ℝ} {x : ℝ → ℝ}
    (hx : Continuous x)
    (hloop : ∀ t : ℝ, x t = x 0 -
      ∫ s in (0 : ℝ)..t,
        idealHighPass a (fun u ↦ quadObjective a b L (x u + ε * Real.sin (ω * u))) s *
          Real.sin (ω * s))
    (t : ℝ) :
    deriv (fun s ↦ x s - L) t =
      -(b * (x t - L + ε * Real.sin (ω * t)) ^ 2 * Real.sin (ω * t)) := by
  have hd := hasDerivAt_firstOrderHighPass_quad_loop (a := a) (b := b) (L := L) (ε := ε) (ω := ω)
    (h := 0) (η₀ := a) (ν := fun _ ↦ 0) hx continuous_const (fun r ↦ by
      simp only [firstOrderHighPass_zero, add_zero]; exact hloop r) t
  simpa using hd.deriv

/-- Differentiating the noiseless Fig. \ref{noiseloop} integral loop equation with the first-order
high-pass filter `firstOrderHighPass h η₀` applied to `quadObjective a b L` yields the error ODE
with filter-transient remainder, reducing to
$\dot{e}(t) = -b(e(t) + \epsilon\sin(\omega t))^2 \sin(\omega t)$ when $h = 0$ and $\eta_0 = a$. -/
theorem basic_error_ode_of_firstOrderHighPass_loop {a b L ε ω h η₀ : ℝ} {x : ℝ → ℝ}
    (hx : Continuous x)
    (hloop : ∀ t : ℝ, x t = x 0 -
      ∫ s in (0 : ℝ)..t,
        firstOrderHighPass h η₀ (fun u ↦ quadObjective a b L (x u + ε * Real.sin (ω * u))) s *
          Real.sin (ω * s))
    (t : ℝ) :
    deriv (fun s ↦ x s - L) t =
      -(b * (x t - L + ε * Real.sin (ω * t)) ^ 2 * Real.sin (ω * t)) +
        (Real.exp (-h * t) * η₀ - a +
          h * ∫ τ in (0 : ℝ)..t,
            Real.exp (-h * (t - τ)) * quadObjective a b L (x τ + ε * Real.sin (ω * τ))) *
          Real.sin (ω * t) ∧
    (h = 0 → η₀ = a →
      deriv (fun s ↦ x s - L) t =
        -(b * (x t - L + ε * Real.sin (ω * t)) ^ 2 * Real.sin (ω * t))) := by
  have hdrv := hasDerivAt_firstOrderHighPass_quad_loop (a := a) (b := b) (L := L) (ε := ε) (ω := ω)
    (h := h) (η₀ := η₀) (ν := fun _ ↦ 0) hx continuous_const (fun r ↦ by
      simp only [add_zero]; exact hloop r) t
  have hd : deriv (fun s ↦ x s - L) t =
      -(b * (x t - L + ε * Real.sin (ω * t)) ^ 2 * Real.sin (ω * t)) +
        (Real.exp (-h * t) * η₀ - a +
          h * ∫ τ in (0 : ℝ)..t,
            Real.exp (-h * (t - τ)) * quadObjective a b L (x τ + ε * Real.sin (ω * τ))) *
          Real.sin (ω * t) := by
    simpa using hdrv.deriv
  exact ⟨hd, fun hh hη ↦ by rw [hd, hh, hη]; simp⟩

/-- Any continuous solution $x$ of the noiseless Fig. \ref{noiseloop} integral loop equation with
`idealHighPass a` and `quadObjective a b L` solves `IsBasicRiccatiSolOn b L ε ω Tmax x` for
every $T_{\max} \in \mathbb{R}$. -/
theorem isBasicRiccatiSolOn_of_ideal_highpass_loop {a b L ε ω Tmax : ℝ} {x : ℝ → ℝ}
    (hx : Continuous x)
    (hloop : ∀ t : ℝ, x t = x 0 -
      ∫ s in (0 : ℝ)..t,
        idealHighPass a (fun u ↦ quadObjective a b L (x u + ε * Real.sin (ω * u))) s *
          Real.sin (ω * s)) :
    IsBasicRiccatiSolOn b L ε ω Tmax x := by
  refine ⟨hx.continuousOn, fun s _ ↦ ?_⟩
  have hd := hasDerivAt_firstOrderHighPass_quad_loop (a := a) (b := b) (L := L) (ε := ε) (ω := ω)
    (h := 0) (η₀ := a) (ν := fun _ ↦ 0) hx continuous_const (fun r ↦ by
      simp only [firstOrderHighPass_zero, add_zero]; exact hloop r) s
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_zero] at hd
  have hx_deriv : HasDerivAt x
      (-(b * (x s - L + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s))) s := by
    simpa using hd.add_const L
  exact hx_deriv.hasDerivWithinAt

/-- Differentiating the noisy integral loop equation
$x(t) = x(0) - \int_0^t \left(b(x(\tau) - L + \epsilon\sin(\omega\tau))^2 + \nu(\tau)\right)
\sin(\omega\tau)\,d\tau$ for $y(t) = x(t) - L$ yields the noisy Riccati ODE
$\dot{y}(t) + \epsilon b(1 - \cos(2\omega t))y(t) + b y(t)^2\sin(\omega t) =
-b\epsilon^2\sin^3(\omega t) - \nu(t)\sin(\omega t)$. -/
theorem basic_riccati_ode_of_integral_loop {b L ε ω : ℝ} {x ν y : ℝ → ℝ}
    (hx : Continuous x) (hν : Continuous ν)
    (hloop : ∀ t : ℝ, x t = x 0 -
      ∫ τ in (0 : ℝ)..t, (b * (x τ - L + ε * Real.sin (ω * τ)) ^ 2 + ν τ) * Real.sin (ω * τ))
    (hy : ∀ t : ℝ, y t = x t - L) (t : ℝ) :
    HasDerivAt y (-((b * (y t + ε * Real.sin (ω * t)) ^ 2 + ν t) * Real.sin (ω * t))) t ∧
    deriv y t + ε * b * (1 - Real.cos (2 * ω * t)) * y t + b * y t ^ 2 * Real.sin (ω * t) =
      -b * ε ^ 2 * Real.sin (ω * t) ^ 3 - ν t * Real.sin (ω * t) := by
  refine basic_riccati_ode_of_quad_loop (a := 0) hx hν (fun r ↦ ?_) hy t
  rw [hloop r]; congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [firstOrderHighPass_zero, idealHighPass_def, quadObjective_def]; ring

/-- Differentiating the noiseless integral loop equation
$x(t) = x(0) - \int_0^t b(x(\tau) - L + \epsilon\sin(\omega\tau))^2 \sin(\omega\tau)\,d\tau$
for $y(t) = x(t) - L$ yields the noiseless Riccati ODE
$\dot{y}(t) + \epsilon b(1 - \cos(2\omega t))y(t) + b y(t)^2\sin(\omega t) =
-b\epsilon^2\sin^3(\omega t)$. -/
theorem basic_noiseless_riccati_ode_of_integral_loop {b L ε ω : ℝ} {x y : ℝ → ℝ}
    (hx : Continuous x)
    (hloop : ∀ t : ℝ, x t = x 0 -
      ∫ τ in (0 : ℝ)..t, b * (x τ - L + ε * Real.sin (ω * τ)) ^ 2 * Real.sin (ω * τ))
    (hy : ∀ t : ℝ, y t = x t - L) (t : ℝ) :
    deriv y t + ε * b * (1 - Real.cos (2 * ω * t)) * y t + b * y t ^ 2 * Real.sin (ω * t) =
      -b * ε ^ 2 * Real.sin (ω * t) ^ 3 := by
  have h := (basic_riccati_ode_of_integral_loop (ν := fun _ ↦ 0) hx continuous_const
    (fun u ↦ by simpa using hloop u) hy t).2
  linarith

/-! ### Part 2: First-Order Bernoulli ODE, Integrating Factor, and Closed-Form Solution -/

/-- For $\omega \neq 0$, the integrating factor $x_0(t)$ satisfies
$\dot{x}_0(t) = -\epsilon b(1 - \cos(2\omega t)) x_0(t)$. -/
theorem hasDerivAt_basicIntFactor (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (basicIntFactor ε b ω)
      (-ε * b * (1 - Real.cos (2 * ω * t)) * basicIntFactor ε b ω t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -ε * b * s) (-ε * b) t := by
    simpa using (hasDerivAt_id t).const_mul (-ε * b)
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * ω)
  have h3 := (Real.hasDerivAt_sin (2 * ω * t)).comp t h2
  have h4 : HasDerivAt (fun s : ℝ ↦ -ε * b * s + ε * b / (2 * ω) * Real.sin (2 * ω * s))
      (-ε * b + ε * b / (2 * ω) * (Real.cos (2 * ω * t) * (2 * ω))) t :=
    h1.add (h3.const_mul (ε * b / (2 * ω)))
  have hfun : basicIntFactor ε b ω =
      fun s ↦ Real.exp (-ε * b * s + ε * b / (2 * ω) * Real.sin (2 * ω * s)) :=
    funext (basicIntFactor_def ε b ω)
  have h5 : HasDerivAt (basicIntFactor ε b ω)
      (basicIntFactor ε b ω t *
        (-ε * b + ε * b / (2 * ω) * (Real.cos (2 * ω * t) * (2 * ω)))) t := by
    rw [hfun]; exact h4.exp
  have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  have hval : basicIntFactor ε b ω t *
      (-ε * b + ε * b / (2 * ω) * (Real.cos (2 * ω * t) * (2 * ω))) =
      -ε * b * (1 - Real.cos (2 * ω * t)) * basicIntFactor ε b ω t := by field_simp; ring
  rwa [hval] at h5

/-- Whenever $\frac{\epsilon b}{\omega} > 0$, the decay multiplier satisfies $\theta < 1$. -/
theorem basicTheta_lt_one {ε b ω : ℝ} (h : 0 < ε * b / ω) : basicTheta ε b ω < 1 := by
  rw [basicTheta_def, Real.exp_lt_one_iff]
  have hprod : 0 < (ε * b / ω) * (2 * Real.pi) := mul_pos h (mul_pos zero_lt_two Real.pi_pos)
  linarith [show -ε * b * (2 * Real.pi / ω) = -((ε * b / ω) * (2 * Real.pi)) by ring]

/-- Whenever $\epsilon b \neq 0$ and $\omega \neq 0$, the decay multiplier satisfies
$\theta \neq 1$. -/
theorem basicTheta_ne_one {ε b ω : ℝ} (hεb : ε * b ≠ 0) (hω : ω ≠ 0) :
    basicTheta ε b ω ≠ 1 := by
  rw [basicTheta_def, Ne, Real.exp_eq_one_iff]
  have hT : 2 * Real.pi / ω ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  exact mul_ne_zero (fun h ↦ hεb (by linarith)) hT

/-- Shifting $x_0(t)$ by one period $T = \frac{2\pi}{\omega}$ scales it by $\theta$:
$x_0\left(t + \frac{2\pi}{\omega}\right) = \theta x_0(t)$. -/
theorem basicIntFactor_add_period (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    basicIntFactor ε b ω (t + 2 * Real.pi / ω) =
      basicTheta ε b ω * basicIntFactor ε b ω t := by
  rw [basicIntFactor_def, basicIntFactor_def, basicTheta_def]
  have hsin : Real.sin (2 * ω * (t + 2 * Real.pi / ω)) = Real.sin (2 * ω * t) := by
    have harg : 2 * ω * (t + 2 * Real.pi / ω) = (2 * ω * t + 2 * Real.pi) + 2 * Real.pi := by
      field_simp; ring
    rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi]
  rw [hsin, ← Real.exp_add]; congr 1; ring

/-- Shifting $x_0(t)$ by $n$ periods scales it by $\theta^n$:
$x_0\left(t + n\frac{2\pi}{\omega}\right) = \theta^n x_0(t)$. -/
theorem basicIntFactor_add_nat_mul_period (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) (n : ℕ) :
    basicIntFactor ε b ω (t + (n : ℝ) * (2 * Real.pi / ω)) =
      (basicTheta ε b ω) ^ n * basicIntFactor ε b ω t := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hshift : t + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / ω) =
        (t + (k : ℝ) * (2 * Real.pi / ω)) + 2 * Real.pi / ω := by push_cast; ring
    rw [hshift, basicIntFactor_add_period ε b hω, ih, pow_succ']; ring

/-- Derivative of the denominator function: $\dot{\varphi}(t) = b\sin(\omega t) x_0(t)$. -/
theorem hasDerivAt_basicDenom (ε b ω C t : ℝ) :
    HasDerivAt (basicDenom ε b ω C) (b * Real.sin (ω * t) * basicIntFactor ε b ω t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.sin (ω * s) * basicIntFactor ε b ω s
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hI : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hg_cont.continuousAt
  have hfun : basicDenom ε b ω C = fun u ↦ C + b * ∫ s in (0 : ℝ)..u, g s :=
    funext (basicDenom_def ε b ω C)
  have hmul : HasDerivAt (basicDenom ε b ω C) (b * g t) t := by
    rw [hfun]; exact (hI.const_mul b).const_add C
  have hval : b * g t = b * Real.sin (ω * t) * basicIntFactor ε b ω t := by dsimp [g]; ring
  rwa [hval] at hmul

/-- Pointwise `deriv` formula for `basicDenom`. -/
theorem deriv_basicDenom (ε b ω C t : ℝ) :
    deriv (basicDenom ε b ω C) t = b * Real.sin (ω * t) * basicIntFactor ε b ω t :=
  (hasDerivAt_basicDenom ε b ω C t).deriv

/-- The denominator function $\varphi(t)$ is $C^1$ on $\mathbb{R}$. -/
theorem contDiff_basicDenom (ε b ω C : ℝ) : ContDiff ℝ 1 (basicDenom ε b ω C) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_basicDenom ε b ω C t).differentiableAt, ?_⟩
  rw [funext (deriv_basicDenom ε b ω C)]; fun_prop

/-- Shifting $\dot{\varphi}(t)$ by one period $T = \frac{2\pi}{\omega}$ scales it by $\theta$:
$\dot{\varphi}\left(t + \frac{2\pi}{\omega}\right) = \theta \dot{\varphi}(t)$. -/
theorem deriv_basicDenom_add_period (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (C t : ℝ) :
    deriv (basicDenom ε b ω C) (t + 2 * Real.pi / ω) =
      basicTheta ε b ω * deriv (basicDenom ε b ω C) t := by
  rw [deriv_basicDenom, deriv_basicDenom, basicIntFactor_add_period ε b hω t]
  have hsin : Real.sin (ω * (t + 2 * Real.pi / ω)) = Real.sin (ω * t) := by
    have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp
    rw [harg, Real.sin_add_two_pi]
  rw [hsin]; ring

/-- If $y : \mathbb{R} \to \mathbb{R}$ is differentiable, nowhere vanishing, and solves the
first-order Bernoulli ODE
$\dot{y}(t) + \epsilon b(1 - \cos(2\omega t))y(t) + b y(t)^2\sin(\omega t) = 0$
with $\omega \neq 0$, then $z(t) = y(t)^{-1}$ satisfies
$\frac{d}{dt}(z(t) x_0(t)) = b\sin(\omega t) x_0(t)$. -/
theorem hasDerivAt_inv_mul_basicIntFactor_of_bernoulli {ε b ω : ℝ} (hω : ω ≠ 0)
    {y : ℝ → ℝ} (hy : Differentiable ℝ y) (hy0 : ∀ t : ℝ, y t ≠ 0)
    (hode : ∀ t : ℝ,
      deriv y t + ε * b * (1 - Real.cos (2 * ω * t)) * y t +
        b * y t ^ 2 * Real.sin (ω * t) = 0)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (y s)⁻¹ * basicIntFactor ε b ω s)
      (b * Real.sin (ω * t) * basicIntFactor ε b ω t) t := by
  have hinv : HasDerivAt (fun s : ℝ ↦ (y s)⁻¹) (-deriv y t / (y t) ^ 2) t :=
    (hy t).hasDerivAt.inv (hy0 t)
  have hprod := hinv.mul (hasDerivAt_basicIntFactor ε b hω t)
  convert hprod using 1
  have hyt : y t ≠ 0 := hy0 t
  have hdy : deriv y t =
      -ε * b * (1 - Real.cos (2 * ω * t)) * y t - b * y t ^ 2 * Real.sin (ω * t) := by
    linarith [hode t]
  rw [hdy]; field_simp; ring

/-- Explicit form of the Bernoulli solution lemma with $C = y(0)^{-1}$: any nowhere-vanishing
differentiable solution $y$ of
$\dot{y}(t) + \epsilon b(1 - \cos(2\omega t))y(t) + b y(t)^2\sin(\omega t) = 0$ ($\omega \neq 0$)
satisfies $\varphi(t) \neq 0$ and $y(t) = x_0(t) / \varphi(t)$ for $C = y(0)^{-1}$. -/
theorem supplemma1_explicit {ε b ω : ℝ} (hω : ω ≠ 0) {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy0 : ∀ t : ℝ, y t ≠ 0)
    (hode : ∀ t : ℝ,
      deriv y t + ε * b * (1 - Real.cos (2 * ω * t)) * y t +
        b * y t ^ 2 * Real.sin (ω * t) = 0) :
    (∀ t : ℝ, basicDenom ε b ω (y 0)⁻¹ t ≠ 0) ∧
      ∀ t : ℝ, y t = basicIntFactor ε b ω t / basicDenom ε b ω (y 0)⁻¹ t := by
  let g : ℝ → ℝ := fun t ↦ (y t)⁻¹ * basicIntFactor ε b ω t - basicDenom ε b ω (y 0)⁻¹ t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have h3 := (hasDerivAt_inv_mul_basicIntFactor_of_bernoulli hω hy hy0 hode t).sub
      (hasDerivAt_basicDenom ε b ω (y 0)⁻¹ t)
    rw [sub_self] at h3; exact h3
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 0 := by simp [g]
  have hrel : ∀ t : ℝ, (y t)⁻¹ * basicIntFactor ε b ω t = basicDenom ε b ω (y 0)⁻¹ t := fun t ↦ by
    have ht := hg_const t; rw [hg0] at ht; dsimp [g] at ht; linarith
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← hrel t]; exact mul_ne_zero (inv_ne_zero (hy0 t)) (basicIntFactor_ne_zero ε b ω t)
  · rw [← hrel t]; have hyt := hy0 t; have hx0 := basicIntFactor_ne_zero ε b ω t; field_simp

/-- Any nowhere-vanishing differentiable solution $y$ of the first-order Bernoulli ODE
$\dot{y}(t) + \epsilon b(1 - \cos(2\omega t))y(t) + b y(t)^2\sin(\omega t) = 0$
with $\omega \neq 0$ is given by
$y(t) = \frac{x_0(t)}{C + b\int_0^t \sin(\omega s) x_0(s)\,ds}$ for some constant
$C \in \mathbb{R}$ with non-vanishing denominator. -/
theorem supplemma1 {ε b ω : ℝ} (hω : ω ≠ 0) {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy0 : ∀ t : ℝ, y t ≠ 0)
    (hode : ∀ t : ℝ,
      deriv y t + ε * b * (1 - Real.cos (2 * ω * t)) * y t +
        b * y t ^ 2 * Real.sin (ω * t) = 0) :
    ∃ C : ℝ, (∀ t : ℝ, basicDenom ε b ω C t ≠ 0) ∧
      ∀ t : ℝ, y t = basicIntFactor ε b ω t / basicDenom ε b ω C t :=
  ⟨(y 0)⁻¹, supplemma1_explicit hω hy hy0 hode⟩

/-- At any $t \in \mathbb{R}$ where $\varphi(t) \neq 0$ (and $\omega \neq 0$), the shifted
first-order trajectory $y(t) = x(t) - L$ is non-zero and satisfies the Bernoulli ODE
$\dot{y}(t) + \epsilon b(1 - \cos(2\omega t))y(t) + b y(t)^2\sin(\omega t) = 0$. -/
theorem basicFirstOrderSol_solves_bernoulli (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (L C : ℝ)
    {t : ℝ} (hφ : basicDenom ε b ω C t ≠ 0) :
    let y : ℝ → ℝ := fun s ↦ basicFirstOrderSol ε b ω L C s - L
    y t ≠ 0 ∧
      deriv y t + ε * b * (1 - Real.cos (2 * ω * t)) * y t +
        b * y t ^ 2 * Real.sin (ω * t) = 0 := by
  intro y
  have hy_eq : y = fun s : ℝ ↦ basicIntFactor ε b ω s / basicDenom ε b ω C s := by
    ext s; dsimp [y]; rw [basicFirstOrderSol_def]; ring
  have hyt_ne : y t ≠ 0 := by rw [hy_eq]; exact div_ne_zero (basicIntFactor_ne_zero ε b ω t) hφ
  have hquot : HasDerivAt y
      (((-ε * b * (1 - Real.cos (2 * ω * t)) * basicIntFactor ε b ω t) * basicDenom ε b ω C t -
        basicIntFactor ε b ω t * (b * Real.sin (ω * t) * basicIntFactor ε b ω t)) /
        (basicDenom ε b ω C t) ^ 2) t := by
    rw [hy_eq]
    exact (hasDerivAt_basicIntFactor ε b hω t).div (hasDerivAt_basicDenom ε b ω C t) hφ
  refine ⟨hyt_ne, ?_⟩
  rw [hquot.deriv]; dsimp [y]; rw [basicFirstOrderSol_def]; field_simp; ring

private theorem integral_sin_mul_basicIntFactor_ge {ε b ω : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hω : 0 < ω) {t : ℝ} (ht : 0 ≤ t) :
    -(Real.exp (ε * b / (2 * ω)) * ((1 - Real.exp (-ε * b * t)) / (ε * b))) ≤
      ∫ s in (0 : ℝ)..t, Real.sin (ω * s) * basicIntFactor ε b ω s := by
  have hεb : 0 < ε * b := mul_pos hε hb
  have hratio : 0 < ε * b / (2 * ω) := div_pos hεb (mul_pos zero_lt_two hω)
  let f : ℝ → ℝ := fun s ↦ -Real.exp (ε * b / (2 * ω)) * Real.exp (-ε * b * s)
  let g : ℝ → ℝ := fun s ↦ Real.sin (ω * s) * basicIntFactor ε b ω s
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hmono : ∫ s in (0 : ℝ)..t, f s ≤ ∫ s in (0 : ℝ)..t, g s := by
    refine intervalIntegral.integral_mono_on ht
      (hf_cont.intervalIntegrable 0 t) (hg_cont.intervalIntegrable 0 t) (fun s _ ↦ ?_)
    dsimp [f, g]; rw [basicIntFactor_def]
    have hsin2 : Real.sin (2 * ω * s) ≤ 1 := Real.sin_le_one _
    have hexp_le :
        Real.exp (-ε * b * s + ε * b / (2 * ω) * Real.sin (2 * ω * s)) ≤
          Real.exp (ε * b / (2 * ω)) * Real.exp (-ε * b * s) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
    nlinarith [Real.neg_one_le_sin (ω * s),
      Real.exp_nonneg (-ε * b * s + ε * b / (2 * ω) * Real.sin (2 * ω * s))]
  let F : ℝ → ℝ := fun s ↦ Real.exp (ε * b / (2 * ω)) * (Real.exp (-ε * b * s) / (ε * b))
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (f s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -ε * b * u) (-ε * b) s := by
      simpa using (hasDerivAt_id s).const_mul (-ε * b)
    have h2 := (h1.exp.div_const (ε * b)).const_mul (Real.exp (ε * b / (2 * ω)))
    convert h2 using 1; dsimp [f]; have hεb_ne : ε * b ≠ 0 := hεb.ne'; field_simp
  have hftc : ∫ s in (0 : ℝ)..t, f s = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hf_cont.intervalIntegrable 0 t)
  have hF_val : F t - F 0 =
      -(Real.exp (ε * b / (2 * ω)) * ((1 - Real.exp (-ε * b * t)) / (ε * b))) := by
    dsimp [F]; rw [mul_zero, Real.exp_zero]; ring
  linarith

/-- Sufficient condition for global positivity of the denominator $\varphi(t)$ on $[0, \infty)$:
if $\epsilon, b, \omega > 0$ and $C > \frac{1}{\epsilon} e^{\frac{\epsilon b}{2\omega}}$, then
$\varphi(t) > C - \frac{1}{\epsilon} e^{\frac{\epsilon b}{2\omega}} > 0$ for all $t \ge 0$. -/
theorem basicDenom_pos_of_large_C {ε b ω C : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hω : 0 < ω)
    (hC : 1 / ε * Real.exp (ε * b / (2 * ω)) < C) {t : ℝ} (ht : 0 ≤ t) :
    0 < basicDenom ε b ω C t := by
  have hmul := mul_le_mul_of_nonneg_left (integral_sin_mul_basicIntFactor_ge hε hb hω ht) hb.le
  have hsimp :
      b * -(Real.exp (ε * b / (2 * ω)) * ((1 - Real.exp (-ε * b * t)) / (ε * b))) =
        -(1 / ε * Real.exp (ε * b / (2 * ω))) * (1 - Real.exp (-ε * b * t)) := by
    have hε_ne : ε ≠ 0 := hε.ne'; have hb_ne : b ≠ 0 := hb.ne'; field_simp
  rw [hsimp] at hmul
  have hexp_pos : 0 < Real.exp (-ε * b * t) := Real.exp_pos _
  have hcoeff_pos : 0 < 1 / ε * Real.exp (ε * b / (2 * ω)) := by positivity
  rw [basicDenom_def]; nlinarith

/-! ### Part 3: Floquet Decomposition, System (9), and Non-Vanishing Differences -/

/-- Decomposition $\varphi(t) = \tilde{C} + X(t)$ of the denominator function. -/
theorem basicDenom_decomp (ε b ω C t : ℝ) :
    basicDenom ε b ω C t = basicTildeC ε b ω C + basicScaledPart ε b ω C t := by
  rw [basicScaledPart_def]; ring

/-- The component $X(t)$ is $C^1$ on $\mathbb{R}$. -/
theorem contDiff_basicScaledPart (ε b ω C : ℝ) : ContDiff ℝ 1 (basicScaledPart ε b ω C) := by
  have hfun : basicScaledPart ε b ω C = fun t ↦ basicDenom ε b ω C t - basicTildeC ε b ω C :=
    funext (basicScaledPart_def ε b ω C)
  rw [hfun]
  exact (contDiff_basicDenom ε b ω C).sub contDiff_const

/-- For $\omega \neq 0$, the combination $\varphi(t + T) - \theta \varphi(t)$ is independent of
$t$ and equals $(1 - \theta)C + b\int_0^T \sin(\omega s) x_0(s)\,ds$. -/
theorem basicDenom_shift_sub (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (C t : ℝ) :
    basicDenom ε b ω C (t + 2 * Real.pi / ω) - basicTheta ε b ω * basicDenom ε b ω C t =
      (1 - basicTheta ε b ω) * C +
        b * ∫ s in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (ω * s) * basicIntFactor ε b ω s := by
  let T : ℝ := 2 * Real.pi / ω
  let g : ℝ → ℝ := fun u ↦
    basicDenom ε b ω C (u + T) - basicTheta ε b ω * basicDenom ε b ω C u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ basicDenom ε b ω C (s + T))
        (deriv (basicDenom ε b ω C) (u + T) * 1) u := by
      rw [deriv_basicDenom]
      exact HasDerivAt.comp (h₂ := basicDenom ε b ω C) (h := fun s : ℝ ↦ s + T) u
        (hasDerivAt_basicDenom ε b ω C (u + T)) ((hasDerivAt_id u).add_const T)
    have h2 : HasDerivAt (fun s : ℝ ↦ basicTheta ε b ω * basicDenom ε b ω C s)
        (basicTheta ε b ω * deriv (basicDenom ε b ω C) u) u := by
      rw [deriv_basicDenom]
      exact (hasDerivAt_basicDenom ε b ω C u).const_mul (basicTheta ε b ω)
    have h3 := h1.sub h2
    rw [mul_one, deriv_basicDenom_add_period ε b hω C u, sub_self] at h3; exact h3
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hg_deriv u).differentiableAt)
      (fun u ↦ (hg_deriv u).deriv) t 0
  have hg0 : g 0 = (1 - basicTheta ε b ω) * C +
      b * ∫ s in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (ω * s) * basicIntFactor ε b ω s := by
    dsimp [g, T]; rw [zero_add, basicDenom_zero, basicDenom_def]; ring
  exact hg_const.trans hg0

/-- Period-scaling identity $X\left(t + \frac{2\pi}{\omega}\right) = \theta X(t)$ for
$\omega \neq 0$ and $\theta \neq 1$. -/
theorem basicScaledPart_add_period (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (hθ : basicTheta ε b ω ≠ 1) (C t : ℝ) :
    basicScaledPart ε b ω C (t + 2 * Real.pi / ω) =
      basicTheta ε b ω * basicScaledPart ε b ω C t := by
  have hsub : 1 - basicTheta ε b ω ≠ 0 := sub_ne_zero.mpr hθ.symm
  have hshift := basicDenom_shift_sub ε b hω C t
  rw [basicScaledPart_def, basicScaledPart_def, basicTildeC_def]
  have hlin :
      basicDenom ε b ω C (t + 2 * Real.pi / ω) =
        basicTheta ε b ω * basicDenom ε b ω C t +
          ((1 - basicTheta ε b ω) * C +
            b * ∫ s in (0 : ℝ)..(2 * Real.pi / ω),
              Real.sin (ω * s) * basicIntFactor ε b ω s) := by linarith
  rw [hlin]; field_simp; ring

/-- Multi-period scaling identity $X\left(t + n\frac{2\pi}{\omega}\right) = \theta^n X(t)$. -/
theorem basicScaledPart_add_nat_mul_period (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (hθ : basicTheta ε b ω ≠ 1) (C t : ℝ) (n : ℕ) :
    basicScaledPart ε b ω C (t + (n : ℝ) * (2 * Real.pi / ω)) =
      (basicTheta ε b ω) ^ n * basicScaledPart ε b ω C t := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hshift : t + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / ω) =
        (t + (k : ℝ) * (2 * Real.pi / ω)) + 2 * Real.pi / ω := by push_cast; ring
    rw [hshift, basicScaledPart_add_period ε b hω hθ, ih, pow_succ']; ring

/-- Multi-period representation of the denominator function:
$\varphi\left(t + n\frac{2\pi}{\omega}\right) = \tilde{C} + \theta^n X(t)$. -/
theorem basicDenom_add_nat_mul_period (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (hθ : basicTheta ε b ω ≠ 1) (C t : ℝ) (n : ℕ) :
    basicDenom ε b ω C (t + (n : ℝ) * (2 * Real.pi / ω)) =
      basicTildeC ε b ω C + (basicTheta ε b ω) ^ n * basicScaledPart ε b ω C t := by
  rw [basicDenom_decomp ε b ω C (t + (n : ℝ) * (2 * Real.pi / ω)),
    basicScaledPart_add_nat_mul_period ε b hω hθ C t n]

/-- If $\epsilon, b, \omega > 0$ and $C > \frac{1}{\epsilon} e^{\frac{\epsilon b}{2\omega}}$, then
the asymptotic constant $\tilde{C}$ satisfies
$\tilde{C} \ge C - \frac{1}{\epsilon} e^{\frac{\epsilon b}{2\omega}} > 0$. -/
theorem basicTildeC_pos_of_large_C {ε b ω C : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hω : 0 < ω)
    (hC : 1 / ε * Real.exp (ε * b / (2 * ω)) < C) :
    0 < basicTildeC ε b ω C := by
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  have hint := integral_sin_mul_basicIntFactor_ge hε hb hω hT
  have h1θ : 0 < 1 - basicTheta ε b ω :=
    sub_pos.mpr (basicTheta_lt_one (div_pos (mul_pos hε hb) hω))
  have hmul := mul_le_mul_of_nonneg_left hint (div_nonneg hb.le h1θ.le)
  have hsimp :
      b / (1 - basicTheta ε b ω) *
        -(Real.exp (ε * b / (2 * ω)) *
          ((1 - Real.exp (-ε * b * (2 * Real.pi / ω))) / (ε * b))) =
        -(1 / ε * Real.exp (ε * b / (2 * ω))) := by
    have hε_ne : ε ≠ 0 := hε.ne'; have hb_ne : b ≠ 0 := hb.ne'; have h1θ_ne := h1θ.ne'
    rw [← basicTheta_def]; field_simp
  rw [hsimp] at hmul; rw [basicTildeC_def]; linarith

/-- Period-shifted representation of the first-order extremum seeking trajectory:
$x\left(t + n\frac{2\pi}{\omega}\right) = L + \frac{\theta^n x_0(t)}{\tilde{C} + \theta^n X(t)}$. -/
theorem basicFirstOrderSol_shift (ε b ω L C t : ℝ)
    (hω : ω ≠ 0) (hθ : basicTheta ε b ω ≠ 1) (n : ℕ) :
    basicFirstOrderSol ε b ω L C (t + (n : ℝ) * (2 * Real.pi / ω)) =
      L + (basicTheta ε b ω) ^ n * basicIntFactor ε b ω t /
        (basicTildeC ε b ω C + (basicTheta ε b ω) ^ n * basicScaledPart ε b ω C t) := by
  rw [basicFirstOrderSol_def, basicIntFactor_add_nat_mul_period ε b hω t n,
    basicDenom_add_nat_mul_period ε b hω hθ C t n]

/-- When $\theta \in (0, 1)$ and $\tilde{C} \neq 0$, the period-sampled trajectory
$x\left(t + n\frac{2\pi}{\omega}\right)$ converges to the extremum $L$ as $n \to \infty$. -/
theorem tendsto_basicFirstOrderSol_shift {ε b ω : ℝ} (L C t : ℝ)
    (hω : ω ≠ 0) (hθ1 : basicTheta ε b ω < 1) (hC : basicTildeC ε b ω C ≠ 0) :
    Filter.Tendsto
      (fun n : ℕ ↦ basicFirstOrderSol ε b ω L C (t + (n : ℝ) * (2 * Real.pi / ω)))
      Filter.atTop (nhds L) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (basicTheta ε b ω) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (basicTheta_pos ε b ω).le hθ1
  have hnum : Filter.Tendsto (fun n : ℕ ↦ (basicTheta ε b ω) ^ n * basicIntFactor ε b ω t)
      Filter.atTop (nhds 0) := by simpa using hpow.mul tendsto_const_nhds
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ basicTildeC ε b ω C + (basicTheta ε b ω) ^ n * basicScaledPart ε b ω C t)
      Filter.atTop (nhds (basicTildeC ε b ω C)) := by
    simpa using tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
  have hquot : Filter.Tendsto
      (fun n : ℕ ↦ L + (basicTheta ε b ω) ^ n * basicIntFactor ε b ω t /
        (basicTildeC ε b ω C + (basicTheta ε b ω) ^ n * basicScaledPart ε b ω C t))
      Filter.atTop (nhds L) := by
    simpa [hC] using tendsto_const_nhds.add (hnum.div hden hC)
  rwa [funext (basicFirstOrderSol_shift ε b ω L C t hω hθ1.ne)]

/-- Degenerate case $\tilde{C} = 0$: if $\tilde{C} = 0$ and $X(t) \neq 0$, then
$x\left(t + n\frac{2\pi}{\omega}\right) = L + \frac{x_0(t)}{X(t)} \neq L$ is independent of $n$
and does not converge to $L$. -/
theorem basicFirstOrderSol_shift_of_tildeC_eq_zero {ε b ω L C t : ℝ}
    (hω : ω ≠ 0) (hθ : basicTheta ε b ω ≠ 1)
    (hC0 : basicTildeC ε b ω C = 0) (hX : basicScaledPart ε b ω C t ≠ 0) :
    (∀ n : ℕ, basicFirstOrderSol ε b ω L C (t + (n : ℝ) * (2 * Real.pi / ω)) =
      L + basicIntFactor ε b ω t / basicScaledPart ε b ω C t) ∧
      L + basicIntFactor ε b ω t / basicScaledPart ε b ω C t ≠ L := by
  refine ⟨fun n ↦ ?_, by simp [div_ne_zero (basicIntFactor_ne_zero ε b ω t) hX]⟩
  rw [basicFirstOrderSol_shift ε b ω L C t hω hθ n, hC0, zero_add]
  exact congrArg (L + ·) (mul_div_mul_left _ _ (pow_ne_zero n (basicTheta_ne_zero ε b ω)))

/-- Exact difference identity for the rational shift model
$x_n = L + \frac{\theta^n a}{c + \theta^n X}$:
$x_{n+k} - x_n =
\frac{\theta^n a}{c + \theta^n X} \cdot \frac{c(\theta^k - 1)}{c + \theta^{n+k} X}$. -/
theorem suppdiff_eq (L θ a c X : ℝ) (n k : ℕ)
    (h1 : c + θ ^ n * X ≠ 0) (h2 : c + θ ^ (n + k) * X ≠ 0) :
    (L + θ ^ (n + k) * a / (c + θ ^ (n + k) * X)) - (L + θ ^ n * a / (c + θ ^ n * X)) =
      (θ ^ n * a / (c + θ ^ n * X)) * (c * (θ ^ k - 1) / (c + θ ^ (n + k) * X)) := by
  rw [pow_add] at h2 ⊢; grind

/-- Non-vanishing of forward differences in the rational shift model: if $a \neq 0$, $c \neq 0$,
$\theta \in (0, 1)$, and the denominators at $n$ and $n + k$ are non-zero, then
$x_{n+k} - x_n \neq 0$ for all $k \ge 1$. -/
theorem suppdiff_ne_zero (L : ℝ) {θ a c X : ℝ} {n k : ℕ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hk : 1 ≤ k)
    (h1 : c + θ ^ n * X ≠ 0) (h2 : c + θ ^ (n + k) * X ≠ 0) :
    (L + θ ^ (n + k) * a / (c + θ ^ (n + k) * X)) - (L + θ ^ n * a / (c + θ ^ n * X)) ≠ 0 := by
  rw [suppdiff_eq L θ a c X n k h1 h2]
  have hθn : θ ^ n ≠ 0 := pow_ne_zero n hθ0.ne'
  have hθk_sub : θ ^ k - 1 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hθ0.le hθ1 (Nat.one_le_iff_ne_zero.mp hk)).ne
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hθn ha) h1)
    (div_ne_zero (mul_ne_zero hc hθk_sub) h2)

/-- Exact difference identity for period-shifted samples of `basicFirstOrderSol`. -/
theorem basicFirstOrderSol_diff_eq (ε b ω L C t : ℝ) (hω : ω ≠ 0) (hθ : basicTheta ε b ω ≠ 1)
    (n k : ℕ)
    (h1 : basicDenom ε b ω C (t + (n : ℝ) * (2 * Real.pi / ω)) ≠ 0)
    (h2 : basicDenom ε b ω C (t + ((n + k : ℕ) : ℝ) * (2 * Real.pi / ω)) ≠ 0) :
    basicFirstOrderSol ε b ω L C (t + ((n + k : ℕ) : ℝ) * (2 * Real.pi / ω)) -
        basicFirstOrderSol ε b ω L C (t + (n : ℝ) * (2 * Real.pi / ω)) =
      ((basicTheta ε b ω) ^ n * basicIntFactor ε b ω t /
          (basicTildeC ε b ω C + (basicTheta ε b ω) ^ n * basicScaledPart ε b ω C t)) *
        (basicTildeC ε b ω C * ((basicTheta ε b ω) ^ k - 1) /
          (basicTildeC ε b ω C +
            (basicTheta ε b ω) ^ (n + k) * basicScaledPart ε b ω C t)) := by
  rw [basicDenom_add_nat_mul_period ε b hω hθ C t n] at h1
  rw [basicDenom_add_nat_mul_period ε b hω hθ C t (n + k)] at h2
  rw [basicFirstOrderSol_shift ε b ω L C t hω hθ (n + k),
    basicFirstOrderSol_shift ε b ω L C t hω hθ n]
  exact suppdiff_eq L (basicTheta ε b ω) (basicIntFactor ε b ω t)
    (basicTildeC ε b ω C) (basicScaledPart ε b ω C t) n k h1 h2

/-- Period-shifted samples of `basicFirstOrderSol` satisfy $x(t + (n+k)T) \neq x(t + nT)$ for all
$k \ge 1$ whenever $\omega \neq 0$, $\theta < 1$, $\tilde{C} \neq 0$, and the denominators at
$n$ and $n + k$ are non-zero. -/
theorem basicFirstOrderSol_diff_ne_zero {ε b ω : ℝ} (L C t : ℝ)
    (hω : ω ≠ 0) (hθ1 : basicTheta ε b ω < 1) (hC : basicTildeC ε b ω C ≠ 0)
    {n k : ℕ} (hk : 1 ≤ k)
    (h1 : basicDenom ε b ω C (t + (n : ℝ) * (2 * Real.pi / ω)) ≠ 0)
    (h2 : basicDenom ε b ω C (t + ((n + k : ℕ) : ℝ) * (2 * Real.pi / ω)) ≠ 0) :
    basicFirstOrderSol ε b ω L C (t + ((n + k : ℕ) : ℝ) * (2 * Real.pi / ω)) -
      basicFirstOrderSol ε b ω L C (t + (n : ℝ) * (2 * Real.pi / ω)) ≠ 0 := by
  rw [basicDenom_add_nat_mul_period ε b hω hθ1.ne C t n] at h1
  rw [basicDenom_add_nat_mul_period ε b hω hθ1.ne C t (n + k)] at h2
  rw [basicFirstOrderSol_shift ε b ω L C t hω hθ1.ne (n + k),
    basicFirstOrderSol_shift ε b ω L C t hω hθ1.ne n]
  exact suppdiff_ne_zero L (basicIntFactor_ne_zero ε b ω t) hC
    (basicTheta_pos ε b ω) hθ1 hk h1 h2

end Papers.arxiv_2203_11696
