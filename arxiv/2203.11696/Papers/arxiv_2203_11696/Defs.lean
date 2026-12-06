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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Shared Definitions: Basel Richardson Extrapolation, Linear Dither, and Basic Loop

Defines the Basel partial sums, Richardson extrapolation operator, sinusoidal-dither integrating
factors, variation-of-parameters solver, and basic quadratic extremum seeking model from Metsch,
Neuhauser, Jouffroy, Laleg-Kirati, and Reger (`arXiv:2203.11696v1`).
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Part 1: Basel Series and Richardson Extrapolation -/

/-- The partial sum $S_n = \sum_{j=1}^n \frac{1}{j^2}$ of the Basel series. -/
noncomputable def harmonicSqSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2

theorem harmonicSqSum_def (n : ℕ) :
    harmonicSqSum n = ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 := by rfl

/-- The Basel series limit $L = \frac{\pi^2}{6}$. -/
noncomputable def zetaTwoLimit : ℝ := Real.pi ^ 2 / 6

theorem zetaTwoLimit_def : zetaTwoLimit = Real.pi ^ 2 / 6 := by rfl

@[simp]
theorem harmonicSqSum_zero : harmonicSqSum 0 = 0 := by simp [harmonicSqSum]

@[simp]
theorem harmonicSqSum_succ (n : ℕ) :
    harmonicSqSum (n + 1) = harmonicSqSum n + 1 / ((n : ℝ) + 1) ^ 2 := by
  unfold harmonicSqSum
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
  push_cast; rfl

/-- Second-order Richardson extrapolation
$\tilde{S}_n = \frac{1}{2}((n+2)^2 S_{n+2} - 2(n+1)^2 S_{n+1} + n^2 S_n)$. -/
noncomputable def richardsonSeq (S : ℕ → ℝ) (n : ℕ) : ℝ :=
  (((n : ℝ) + 2) ^ 2 * S (n + 2) - 2 * ((n : ℝ) + 1) ^ 2 * S (n + 1) + (n : ℝ) ^ 2 * S n) / 2

theorem richardsonSeq_def (S : ℕ → ℝ) (n : ℕ) :
    richardsonSeq S n =
      (((n : ℝ) + 2) ^ 2 * S (n + 2) - 2 * ((n : ℝ) + 1) ^ 2 * S (n + 1) +
        (n : ℝ) ^ 2 * S n) / 2 := by rfl

/-! ### Part 2: Linear Dither Factors and Variation of Parameters -/

/-- Fundamental factor $e^{\epsilon t - \frac{\epsilon \sin(2\omega t)}{2\omega}}$ for
$\dot{\xi} - 2\epsilon\sin^2(\omega t)\xi = 0$. -/
noncomputable def linearDitherFactor (ε ω t : ℝ) : ℝ :=
  Real.exp (ε * t - ε * Real.sin (2 * ω * t) / (2 * ω))

theorem linearDitherFactor_def (ε ω t : ℝ) :
    linearDitherFactor ε ω t = Real.exp (ε * t - ε * Real.sin (2 * ω * t) / (2 * ω)) := by rfl

@[simp]
theorem linearDitherFactor_zero (ε ω : ℝ) : linearDitherFactor ε ω 0 = 1 := by
  simp [linearDitherFactor]

theorem linearDitherFactor_pos (ε ω t : ℝ) : 0 < linearDitherFactor ε ω t := Real.exp_pos _

@[fun_prop]
theorem continuous_linearDitherFactor (ε ω : ℝ) : Continuous (linearDitherFactor ε ω) := by
  unfold linearDitherFactor; fun_prop

/-- Variation-of-parameters solution for
$\dot{\xi}(t) - 2\epsilon\sin^2(\omega t)\xi(t) = R(t)$ with $\xi(0) = \xi_0$. -/
noncomputable def linearDitherSolution (ε ω ξ₀ : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  linearDitherFactor ε ω t *
    (ξ₀ + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s)

theorem linearDitherSolution_def (ε ω ξ₀ : ℝ) (R : ℝ → ℝ) (t : ℝ) :
    linearDitherSolution ε ω ξ₀ R t =
      linearDitherFactor ε ω t *
        (ξ₀ + ∫ s in (0 : ℝ)..t, (linearDitherFactor ε ω s)⁻¹ * R s) := by rfl

@[simp]
theorem linearDitherSolution_zero (ε ω ξ₀ : ℝ) (R : ℝ → ℝ) :
    linearDitherSolution ε ω ξ₀ R 0 = ξ₀ := by simp [linearDitherSolution]

/-! ### Part 3: Basic Extremum Seeking Loop Model and Extraction Operators -/

/-- Quadratic objective function $f(x) = a + b(x - L)^2$. -/
noncomputable def quadObjective (a b L x : ℝ) : ℝ := a + b * (x - L) ^ 2

theorem quadObjective_def (a b L x : ℝ) : quadObjective a b L x = a + b * (x - L) ^ 2 := by rfl

@[simp]
theorem quadObjective_at_limit (a b L : ℝ) : quadObjective a b L L = a := by
  unfold quadObjective; ring

/-- Ideal DC-blocking high-pass filter $\mathcal{F}[u](t) = u(t) - a$ removing the constant
equilibrium offset $a = f(L)$. -/
def idealHighPass (a : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := u t - a

theorem idealHighPass_def (a : ℝ) (u : ℝ → ℝ) (t : ℝ) : idealHighPass a u t = u t - a := by rfl

/-- First-order linear high-pass filter $\mathcal{F}_h[u](t) = u(t) - e^{-ht}\eta_0 -
h \int_0^t e^{-h(t - \tau)} u(\tau)\,d\tau$ corresponding to transfer function $\frac{s}{s + h}$
in Fig. \ref{noiseloop}. At $h = 0$ with initial filter state $\eta_0 = a$, this reduces to
`idealHighPass a u t = u t - a`. -/
noncomputable def firstOrderHighPass (h η₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t - (Real.exp (-h * t) * η₀ + h * ∫ τ in (0 : ℝ)..t, Real.exp (-h * (t - τ)) * u τ)

theorem firstOrderHighPass_def (h η₀ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    firstOrderHighPass h η₀ u t =
      u t - (Real.exp (-h * t) * η₀ + h * ∫ τ in (0 : ℝ)..t, Real.exp (-h * (t - τ)) * u τ) := by
  rfl

@[simp]
theorem firstOrderHighPass_zero (a : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    firstOrderHighPass 0 a u t = idealHighPass a u t := by
  simp [firstOrderHighPass, idealHighPass]

/-- Solution predicate for the noiseless basic extremum seeking Riccati ODE
(Eq. (7), ) on $[0, T_{\max}]$. -/
structure IsBasicRiccatiSolOn (b L ε ω Tmax : ℝ) (x : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn x (Set.Icc 0 Tmax)
  hasDerivWithinAt : ∀ s ∈ Set.Icc 0 Tmax,
    HasDerivWithinAt x
      (-(b * (x s - L + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)))
      (Set.Icc 0 Tmax) s

/-- Right-derivative solution predicate for the noisy basic extremum seeking Riccati ODE
(Eq. (21), ) on $[0, T_{\max}]$ with right-continuous/piecewise-constant
measurement noise $\nu : \mathbb{R} \to \mathbb{R}$. -/
structure IsBasicNoisyRiccatiSolOn (b L ε ω Tmax : ℝ) (ν x : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn x (Set.Icc 0 Tmax)
  hasDerivWithinAt : ∀ s ∈ Set.Ico 0 Tmax,
    HasDerivWithinAt x
      (-((b * (x s - L + ε * Real.sin (ω * s)) ^ 2 + ν s) * Real.sin (ω * s)))
      (Set.Ici s) s

/-- Piecewise-constant noise signal $\nu(t) = \sum_{i=0}^{N-1} R_i \mathbf{1}_{[i\,\Delta t,
(i+1)\,\Delta t)}(t)$ taking constant values $R_i$ on intervals of length $\Delta t > 0$
(Section IV.B and Supplementary Section H). -/
noncomputable def piecewiseConstNoise (R : ℕ → ℝ) (dt : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, if (i : ℝ) * dt ≤ t ∧ t < ((i + 1 : ℕ) : ℝ) * dt then R i else 0

theorem piecewiseConstNoise_def (R : ℕ → ℝ) (dt : ℝ) (N : ℕ) (t : ℝ) :
    piecewiseConstNoise R dt N t =
      ∑ i ∈ Finset.range N, if (i : ℝ) * dt ≤ t ∧ t < ((i + 1 : ℕ) : ℝ) * dt then R i else 0 := by
  rfl

/-- Integrating factor
$x_0(t) = \exp(-\epsilon b t + \frac{\epsilon b}{2\omega}\sin(2\omega t))$. -/
noncomputable def basicIntFactor (ε b ω t : ℝ) : ℝ :=
  Real.exp (-ε * b * t + ε * b / (2 * ω) * Real.sin (2 * ω * t))

theorem basicIntFactor_def (ε b ω t : ℝ) :
    basicIntFactor ε b ω t =
      Real.exp (-ε * b * t + ε * b / (2 * ω) * Real.sin (2 * ω * t)) := by rfl

@[simp]
theorem basicIntFactor_zero (ε b ω : ℝ) : basicIntFactor ε b ω 0 = 1 := by simp [basicIntFactor]

theorem basicIntFactor_pos (ε b ω t : ℝ) : 0 < basicIntFactor ε b ω t := Real.exp_pos _

theorem basicIntFactor_ne_zero (ε b ω t : ℝ) : basicIntFactor ε b ω t ≠ 0 :=
  (basicIntFactor_pos ε b ω t).ne'

@[fun_prop]
theorem continuous_basicIntFactor (ε b ω : ℝ) : Continuous (basicIntFactor ε b ω) := by
  unfold basicIntFactor; fun_prop

/-- One-period decay multiplier $\theta = \exp(-\epsilon b \frac{2\pi}{\omega})$. -/
noncomputable def basicTheta (ε b ω : ℝ) : ℝ := Real.exp (-ε * b * (2 * Real.pi / ω))

theorem basicTheta_def (ε b ω : ℝ) :
    basicTheta ε b ω = Real.exp (-ε * b * (2 * Real.pi / ω)) := by rfl

theorem basicTheta_pos (ε b ω : ℝ) : 0 < basicTheta ε b ω := Real.exp_pos _

theorem basicTheta_ne_zero (ε b ω : ℝ) : basicTheta ε b ω ≠ 0 := (basicTheta_pos ε b ω).ne'

/-- Denominator function $\varphi(t) = C + b \int_0^t \sin(\omega s) x_0(s)\,ds$. -/
noncomputable def basicDenom (ε b ω C t : ℝ) : ℝ :=
  C + b * ∫ s in (0 : ℝ)..t, Real.sin (ω * s) * basicIntFactor ε b ω s

theorem basicDenom_def (ε b ω C t : ℝ) :
    basicDenom ε b ω C t =
      C + b * ∫ s in (0 : ℝ)..t, Real.sin (ω * s) * basicIntFactor ε b ω s := by rfl

@[simp]
theorem basicDenom_zero (ε b ω C : ℝ) : basicDenom ε b ω C 0 = C := by simp [basicDenom]

/-- Closed-form first-order Bernoulli trajectory $x(t) = L + \frac{x_0(t)}{\varphi(t)}$. -/
noncomputable def basicFirstOrderSol (ε b ω L C t : ℝ) : ℝ :=
  L + basicIntFactor ε b ω t / basicDenom ε b ω C t

theorem basicFirstOrderSol_def (ε b ω L C t : ℝ) :
    basicFirstOrderSol ε b ω L C t =
      L + basicIntFactor ε b ω t / basicDenom ε b ω C t := by rfl

theorem basicFirstOrderSol_zero (ε b ω L C : ℝ) :
    basicFirstOrderSol ε b ω L C 0 = L + 1 / C := by simp [basicFirstOrderSol]

/-- Asymptotic constant
$\tilde{C} = C + \frac{b}{1 - \theta}\int_0^{2\pi/\omega} \sin(\omega s) x_0(s)\,ds$. -/
noncomputable def basicTildeC (ε b ω C : ℝ) : ℝ :=
  C + b / (1 - basicTheta ε b ω) *
    ∫ s in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (ω * s) * basicIntFactor ε b ω s

theorem basicTildeC_def (ε b ω C : ℝ) :
    basicTildeC ε b ω C =
      C + b / (1 - basicTheta ε b ω) *
        ∫ s in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (ω * s) * basicIntFactor ε b ω s := by rfl

/-- Decaying oscillatory component $X(t) = \varphi(t) - \tilde{C}$. -/
noncomputable def basicScaledPart (ε b ω C t : ℝ) : ℝ :=
  basicDenom ε b ω C t - basicTildeC ε b ω C

theorem basicScaledPart_def (ε b ω C t : ℝ) :
    basicScaledPart ε b ω C t = basicDenom ε b ω C t - basicTildeC ε b ω C := by rfl

/-- Three-point extraction formula $\hat{L}(\theta, x_0, x_1, x_2)$. -/
noncomputable def basicExtractL (θ x₀ x₁ x₂ : ℝ) : ℝ :=
  ((x₀ - x₁) * x₂ + θ * x₀ * (x₂ - x₁)) / (x₀ - (1 + θ) * x₁ + θ * x₂)

theorem basicExtractL_def (θ x₀ x₁ x₂ : ℝ) :
    basicExtractL θ x₀ x₁ x₂ =
      ((x₀ - x₁) * x₂ + θ * x₀ * (x₂ - x₁)) / (x₀ - (1 + θ) * x₁ + θ * x₂) := by rfl

/-- Four-point cross-ratio $g(x_0, x_1, x_2, x_3)$. -/
noncomputable def basicRatioG (x₀ x₁ x₂ x₃ : ℝ) : ℝ :=
  ((x₀ - x₁) * (x₂ - x₃)) / ((x₁ - x₂) * (x₀ - x₃))

theorem basicRatioG_def (x₀ x₁ x₂ x₃ : ℝ) :
    basicRatioG x₀ x₁ x₂ x₃ =
      ((x₀ - x₁) * (x₂ - x₃)) / ((x₁ - x₂) * (x₀ - x₃)) := by rfl

/-- Four-point extraction formula $\hat{\theta}(g)$ for the decay multiplier. -/
noncomputable def basicExtractTheta (g : ℝ) : ℝ :=
  (1 - g) / (2 * g) - 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)

theorem basicExtractTheta_def (g : ℝ) :
    basicExtractTheta g =
      (1 - g) / (2 * g) - 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) := by rfl

end Papers.arxiv_2203_11696
