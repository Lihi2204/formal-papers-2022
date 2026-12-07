module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim Saad, Gaurav Gupta, Shima Alizadeh,
   Danielle C. Maddix, "Guiding continuous operator learning through Physics-based boundary
   constraints", arXiv:2212.07477 (v2), https://arxiv.org/abs/2212.07477. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07477.BoundaryOperators
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Analytical Neumann and Periodic PDE Benchmarks for BOON

Formalization under standard Lean axioms of the Neumann and periodic PDE benchmarks and
one-sided finite-difference stencils from Sections 4.2–4.3 (`src/experiments.tex`) and Appendices
C.1.1, D.2.2, D.4, and D.5 (`src/appendix.tex`) of Saad, Gupta, Alizadeh, and Maddix
(`arXiv:2212.07477v2`).

## Main declarations

- **1D Heat Equation with Neumann BC**: `heatSource`, `heatFourierCoeff`, `heatParticular`,
  `heatHomogMode`, `heatExact`, `norm_heatHomogMode_le_uniform`,
  `summable_heatHomogMode_majorant`, `summable_heatHomogMode`, `heatExact_pde`,
  `heatExact_neumann_left`, `heatExact_neumann_right`, `heatExact_ic`, `heatExact_ic_nat`,
  `heatExact_satisfiesNeumannBC`.
- **One-Sided Neumann Stencils**: `neumannStencilApply`, `neumannStencilOrder1`,
  `neumannStencilOrder2`, `neumannStencilApply_eq_discreteNeumannOp`,
  `neumannStencilApply_exact_quadratic`, `neumannStencilApply_exact_affine`,
  `neumannStencilOrder1_exact_affine`, `neumannStencilOrder1_quadratic_error`,
  `neumannStencilOrder1_uniformGrid_affine`, `neumannStencilOrder2_exact_quadratic`,
  `neumannStencilOrder2_cubic_error`, `neumannStencilOrder2_uniformGrid_quadratic`,
  `neumann_kernel_discretization`, `discreteNeumannOp_kernel_discretization`.
- **2D Wave Equation & Periodic Burgers' BC**: `waveExact`, `waveExact_ic_val`,
  `waveExact_ic_deriv`, `waveExact_neumann_bc`, `waveExact_satisfiesNeumannBC`, `waveExact_pde`,
  `mem_periodicSubmodule_of_periodic_shift`, `mem_periodicSubmodule_of_periodic_one`.

## Source correspondence

- Sec. 4.2.1 and App. D.4 (1D inhomogeneous heat equation with Neumann BCs).
- App. C.1.1 (Lemma 2 one-sided Neumann stencils), Sec. 4.2.2 and App. D.5 (2D wave equation
  with Neumann BCs).
- Sec. 4.3 (`src/experiments.tex:199-219`) and App. D.2.2 (periodic Burgers' equation).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07477

open Filter Real Set
open scoped Topology

private lemma iteratedDeriv_two_apply (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_const_mul_id (c x : ℝ) : HasDerivAt (fun t ↦ c * t) c x := by
  simpa using (hasDerivAt_id x).const_mul c

private lemma hasDerivAt_const_mul_cos (A ω s : ℝ) :
    HasDerivAt (fun τ ↦ A * Real.cos (ω * τ)) (-A * ω * Real.sin (ω * s)) s := by
  convert (hasDerivAt_const_mul_id ω s).cos.const_mul A using 1
  ring

private lemma iteratedDeriv_two_const_mul_cos (A ω s : ℝ) :
    iteratedDeriv 2 (fun τ ↦ A * Real.cos (ω * τ)) s = -ω ^ 2 * (A * Real.cos (ω * s)) := by
  rw [iteratedDeriv_two_apply]
  have hd1 : deriv (fun τ ↦ A * Real.cos (ω * τ)) = fun τ ↦ -A * ω * Real.sin (ω * τ) :=
    funext fun τ ↦ (hasDerivAt_const_mul_cos A ω τ).deriv
  rw [hd1]
  convert ((hasDerivAt_const_mul_id ω s).sin.const_mul (-A * ω)).deriv using 1
  ring

/-! ### 1. 1D Inhomogeneous Heat Equation with Neumann BC -/

/-- Heat source $f(x, t) = U \pi (x^2 / 2) \cos(\pi t)$ for the 1D inhomogeneous heat problem. -/
def heatSource (U x t : ℝ) : ℝ := U * Real.pi * (x ^ 2 / 2) * Real.cos (Real.pi * t)

/-- Unfolding lemma for `heatSource`. -/
theorem heatSource_def (U x t : ℝ) :
    heatSource U x t = U * Real.pi * (x ^ 2 / 2) * Real.cos (Real.pi * t) := by rfl

/-- Cosine Fourier coefficient $a_n$ of the initial condition $u_0(x) = \cos(\omega \pi x)$ on
$[0, 1]$. -/
def heatFourierCoeff (ω : ℝ) (n : ℕ) : ℝ :=
  if ω = (n : ℝ) ∨ ω = -(n : ℝ) then 1
  else Real.sin ((ω + n) * Real.pi) / ((ω + n) * Real.pi) +
    Real.sin ((ω - n) * Real.pi) / ((ω - n) * Real.pi)

/-- Unfolding lemma for `heatFourierCoeff`. -/
theorem heatFourierCoeff_def (ω : ℝ) (n : ℕ) :
    heatFourierCoeff ω n = if ω = (n : ℝ) ∨ ω = -(n : ℝ) then 1
      else Real.sin ((ω + n) * Real.pi) / ((ω + n) * Real.pi) +
        Real.sin ((ω - n) * Real.pi) / ((ω - n) * Real.pi) := by rfl

/-- Particular inhomogeneous term matching the right Neumann boundary flux and heat source. -/
def heatParticular (U k x t : ℝ) : ℝ :=
  U * (x ^ 2 / 2) * Real.sin (Real.pi * t) - (U * k / Real.pi) * (Real.cos (Real.pi * t) - 1)

/-- Unfolding lemma for `heatParticular`. -/
theorem heatParticular_def (U k x t : ℝ) :
    heatParticular U k x t = U * (x ^ 2 / 2) * Real.sin (Real.pi * t) -
      (U * k / Real.pi) * (Real.cos (Real.pi * t) - 1) := by rfl

/-- $(n + 1)$-st homogeneous cosine eigenmode of the 1D Neumann heat problem. -/
def heatHomogMode (ω k : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  heatFourierCoeff ω (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
    Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t)

/-- Unfolding lemma for `heatHomogMode`. -/
theorem heatHomogMode_def (ω k : ℝ) (n : ℕ) (x t : ℝ) :
    heatHomogMode ω k n x t =
      heatFourierCoeff ω (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
        Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t) := by rfl

/-- Exact analytical series solution $u_{\mathrm{exact}}(x, t)$ to the 1D inhomogeneous heat
equation with Neumann boundary conditions. -/
def heatExact (U k ω x t : ℝ) : ℝ :=
  heatParticular U k x t + (if ω = 0 then 1 else Real.sin (ω * Real.pi) / (ω * Real.pi)) +
    ∑' n : ℕ, heatHomogMode ω k n x t

/-- Unfolding lemma for `heatExact`. -/
theorem heatExact_def (U k ω x t : ℝ) :
    heatExact U k ω x t = heatParticular U k x t +
      (if ω = 0 then 1 else Real.sin (ω * Real.pi) / (ω * Real.pi)) +
        ∑' n : ℕ, heatHomogMode ω k n x t := by rfl

private lemma abs_sin_div_le_one (z : ℝ) : |Real.sin z / z| ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [abs_div, div_le_one (abs_pos.mpr hz)]; exact Real.abs_sin_le_abs

private lemma abs_heatFourierCoeff_le_two (ω : ℝ) (n : ℕ) : |heatFourierCoeff ω n| ≤ 2 := by
  rw [heatFourierCoeff_def]; split_ifs
  · norm_num
  · exact (abs_add_le _ _).trans
      (by linarith [abs_sin_div_le_one ((ω + n) * Real.pi),
        abs_sin_div_le_one ((ω - n) * Real.pi)])

/-- Uniform exponential majorant $|m_n(x, t)| \le 2 e^{-n k \pi^2 t_0}$ for the homogeneous heat
modes on $t \ge t_0 > 0$, independent of $x \in \mathbb{R}$. -/
theorem norm_heatHomogMode_le_uniform {ω k t₀ t : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (n : ℕ) (x : ℝ) :
    ‖heatHomogMode ω k n x t‖ ≤ 2 * (Real.exp (-k * Real.pi ^ 2 * t₀)) ^ n := by
  rw [Real.norm_eq_abs, heatHomogMode_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have ha := abs_heatFourierCoeff_le_two ω (n + 1)
  have hc := Real.abs_cos_le_one (((n + 1 : ℕ) : ℝ) * Real.pi * x)
  have he : Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t) ≤
      (Real.exp (-k * Real.pi ^ 2 * t₀)) ^ n := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hle : (n : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    have hn1 : (n : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1 (sq_nonneg Real.pi)) hk.le
    have h2 := mul_le_mul h1 ht ht₀.le (by positivity)
    rw [show (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 = (((n + 1 : ℕ) : ℝ)) ^ 2 * Real.pi ^ 2 by ring]
    linarith
  calc |heatFourierCoeff ω (n + 1)| * |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)| *
        Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t)
      ≤ 2 * 1 * (Real.exp (-k * Real.pi ^ 2 * t₀)) ^ n := by gcongr
    _ = 2 * (Real.exp (-k * Real.pi ^ 2 * t₀)) ^ n := by ring

/-- Summability of the uniform exponential majorant for the homogeneous heat series on
$t \ge t_0 > 0$. -/
theorem summable_heatHomogMode_majorant {k t₀ : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀) :
    Summable (fun n : ℕ ↦ 2 * (Real.exp (-k * Real.pi ^ 2 * t₀)) ^ n) := by
  have hpos : 0 < k * Real.pi ^ 2 * t₀ := by positivity
  have hlt : Real.exp (-k * Real.pi ^ 2 * t₀) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt).mul_left 2

/-- Summability of the homogeneous cosine series in `heatExact` for $k > 0$ and $t > 0$. -/
theorem summable_heatHomogMode (ω k x t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    Summable (fun n : ℕ ↦ heatHomogMode ω k n x t) :=
  Summable.of_norm_bounded (summable_heatHomogMode_majorant hk ht)
    (fun n ↦ norm_heatHomogMode_le_uniform hk ht le_rfl n x)

private lemma exp_decay_le_inv_pow_four {k t₀ t : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (n : ℕ) :
    Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t) ≤
      (4 / (k * Real.pi ^ 2 * t₀) ^ 2) / ((n : ℝ) + 1) ^ 4 := by
  let u := k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t
  have hu_ge : k * Real.pi ^ 2 * t₀ * ((n : ℝ) + 1) ^ 2 ≤ u := by
    have h1 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ k * Real.pi ^ 2)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((n : ℝ) + 1))
    have hsq : (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 = ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
      push_cast; ring
    dsimp only [u]; rw [hsq]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hexp : (u / 2) ^ 2 ≤ Real.exp u := by
    have h := pow_le_pow_left₀ (by linarith)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (u / 2))) 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by ring] at h
  have hu2_ge : (k * Real.pi ^ 2 * t₀) ^ 2 * ((n : ℝ) + 1) ^ 4 ≤ u ^ 2 := by
    rw [show (k * Real.pi ^ 2 * t₀) ^ 2 * ((n : ℝ) + 1) ^ 4 =
      (k * Real.pi ^ 2 * t₀ * ((n : ℝ) + 1) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hu_ge 2
  rw [show -k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t = -u by dsimp only [u]; ring,
    Real.exp_neg, inv_eq_one_div]
  calc 1 / Real.exp u ≤ 4 / u ^ 2 := by
        rw [show (4 : ℝ) / u ^ 2 = 1 / (u ^ 2 / 4) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    _ ≤ (4 / (k * Real.pi ^ 2 * t₀) ^ 2) / ((n : ℝ) + 1) ^ 4 := by
        rw [div_div]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hu2_ge

private lemma summable_inv_nat_add_one_sq :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  have hs := Real.summable_one_div_nat_pow.mpr one_lt_two
  rw [← summable_nat_add_iff 1] at hs; simpa [Nat.cast_add, Nat.cast_one] using hs

private lemma hasDerivAt_heatHomogMode_x (ω k : ℝ) (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun ξ ↦ heatHomogMode ω k n ξ t)
      (-heatFourierCoeff ω (n + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
        Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t)) x := by
  set lam : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  convert ((hasDerivAt_const_mul_id lam x).cos.const_mul (heatFourierCoeff ω (n + 1))).mul_const
    (Real.exp (-k * lam ^ 2 * t)) using 1
  · ext ξ; simp [heatHomogMode_def, lam]
  · ring

private lemma hasDerivAt_heatHomogMode_xx (ω k : ℝ) (n : ℕ) (t x : ℝ) :
    HasDerivAt
      (fun ξ ↦ -heatFourierCoeff ω (n + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * ξ) *
        Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t))
      (-(((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x t) x := by
  set lam : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  convert ((hasDerivAt_const_mul_id lam x).sin.const_mul
    (-heatFourierCoeff ω (n + 1) * lam)).mul_const (Real.exp (-k * lam ^ 2 * t)) using 1
  simp [heatHomogMode_def, lam]; ring

private lemma hasDerivAt_heatHomogMode_t (ω k x : ℝ) (n : ℕ) (τ : ℝ) :
    HasDerivAt (fun s ↦ heatHomogMode ω k n x s)
      (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x τ) τ := by
  set lam : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  convert (hasDerivAt_const_mul_id (-k * lam ^ 2) τ).exp.const_mul
    (heatFourierCoeff ω (n + 1) * Real.cos (lam * x)) using 1
  · ext s; simp [heatHomogMode_def, lam]
  · simp [heatHomogMode_def, lam]; ring

private lemma norm_heatHomogMode_dx_le {ω k t : ℝ} (hk : 0 < k) (ht : 0 < t) (n : ℕ) (ξ : ℝ) :
    ‖-heatFourierCoeff ω (n + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * ξ) *
        Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t)‖ ≤
      (8 * Real.pi / (k * Real.pi ^ 2 * t) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have ha := abs_heatFourierCoeff_le_two ω (n + 1)
  have hlam : |(((n + 1 : ℕ) : ℝ) * Real.pi)| = ((n : ℝ) + 1) * Real.pi := by
    rw [abs_of_pos (by positivity)]; push_cast; ring
  have hs := Real.abs_sin_le_one (((n + 1 : ℕ) : ℝ) * Real.pi * ξ)
  have he := exp_decay_le_inv_pow_four hk ht le_rfl n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hn3 : ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 4 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hpos 4) (sq_pos_of_pos hpos)]
    calc ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 = 1 * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by gcongr
      _ = 1 * ((n : ℝ) + 1) ^ 4 := by ring
  calc |heatFourierCoeff ω (n + 1)| * |(((n + 1 : ℕ) : ℝ) * Real.pi)| *
        |Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * ξ)| *
        Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t)
      ≤ 2 * (((n : ℝ) + 1) * Real.pi) * 1 *
          ((4 / (k * Real.pi ^ 2 * t) ^ 2) / ((n : ℝ) + 1) ^ 4) := by rw [← hlam]; gcongr
    _ = (8 * Real.pi / (k * Real.pi ^ 2 * t) ^ 2) * (((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 4) := by ring
    _ ≤ (8 * Real.pi / (k * Real.pi ^ 2 * t) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by gcongr

private lemma norm_heatHomogMode_dxx_le {ω k t₀ τ : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀) (hτ : t₀ ≤ τ)
    (n : ℕ) (ξ : ℝ) :
    ‖-(((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n ξ τ‖ ≤
      (8 * Real.pi ^ 2 / (k * Real.pi ^ 2 * t₀) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
  rw [Real.norm_eq_abs, heatHomogMode_def, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
  have ha := abs_heatFourierCoeff_le_two ω (n + 1)
  have hc := Real.abs_cos_le_one (((n + 1 : ℕ) : ℝ) * Real.pi * ξ)
  have he := exp_decay_le_inv_pow_four hk ht₀ hτ n
  have hsq : (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 = ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
    push_cast; ring
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  calc (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 *
        (|heatFourierCoeff ω (n + 1)| * |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * ξ)| *
          Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * τ))
      ≤ (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 *
          (2 * 1 * ((4 / (k * Real.pi ^ 2 * t₀) ^ 2) / ((n : ℝ) + 1) ^ 4)) := by gcongr
    _ = (8 * Real.pi ^ 2 / (k * Real.pi ^ 2 * t₀) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
        rw [hsq]; field_simp; ring

private lemma hasDerivAt_heatSeries_x (ω k x t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ ∑' n : ℕ, heatHomogMode ω k n ξ t)
      (∑' n : ℕ, -heatFourierCoeff ω (n + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
        Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t)) x :=
  hasDerivAt_tsum (summable_inv_nat_add_one_sq.mul_left _)
    (fun n ξ ↦ hasDerivAt_heatHomogMode_x ω k n t ξ)
    (fun n ξ ↦ norm_heatHomogMode_dx_le hk ht n ξ)
    (summable_heatHomogMode ω k 0 t hk ht) x

private lemma hasDerivAt_heatSeries_t (ω k x t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∑' n : ℕ, heatHomogMode ω k n x τ)
      (∑' n : ℕ, -k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x t) t := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hu : Summable (fun n : ℕ ↦
      k * ((8 * Real.pi ^ 2 / (k * Real.pi ^ 2 * (t / 2)) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))) :=
    (summable_inv_nat_add_one_sq.mul_left _).mul_left k
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (t / 2)) hu isOpen_Ioi
    isPreconnected_Ioi (fun n τ _hτ ↦ hasDerivAt_heatHomogMode_t ω k x n τ)
    (fun n τ hτ ↦ ?_) (mem_Ioi.mpr (by linarith))
    (summable_heatHomogMode ω k x t hk ht) (mem_Ioi.mpr (by linarith))
  have hb := norm_heatHomogMode_dxx_le (ω := ω) hk ht2 (le_of_lt hτ) n x
  rw [Real.norm_eq_abs, show -k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x τ =
      k * (-(((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x τ) by ring,
    abs_mul, abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hb) hk.le

private lemma hasDerivAt_heatParticular_t (U k x t : ℝ) :
    HasDerivAt (fun τ ↦ heatParticular U k x τ)
      (heatSource U x t + U * k * Real.sin (Real.pi * t)) t := by
  have harg := hasDerivAt_const_mul_id Real.pi t
  have h := (harg.sin.const_mul (U * (x ^ 2 / 2))).fun_sub
    ((harg.cos.fun_sub (hasDerivAt_const t 1)).const_mul (U * k / Real.pi))
  refine (h.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp [heatParticular_def])).congr_deriv ?_
  rw [heatSource_def]; have hpi := Real.pi_ne_zero; field_simp; ring

private lemma hasDerivAt_heatParticular_x (U k t x : ℝ) :
    HasDerivAt (fun ξ ↦ heatParticular U k ξ t) (U * x * Real.sin (Real.pi * t)) x := by
  have h := ((((hasDerivAt_pow 2 x).div_const 2).const_mul U).mul_const
    (Real.sin (Real.pi * t))).fun_sub
    (hasDerivAt_const x ((U * k / Real.pi) * (Real.cos (Real.pi * t) - 1)))
  exact (h.congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ by simp [heatParticular_def])).congr_deriv (by ring)

private lemma hasDerivAt_heatExact_x (U k ω t x : ℝ) (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ heatExact U k ω ξ t)
      (U * x * Real.sin (Real.pi * t) +
        ∑' n : ℕ, -heatFourierCoeff ω (n + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) *
          Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t)) x := by
  set c0 : ℝ := if ω = 0 then 1 else Real.sin (ω * Real.pi) / (ω * Real.pi)
  have h := ((hasDerivAt_heatParticular_x U k t x).fun_add (hasDerivAt_const x c0)).fun_add
    (hasDerivAt_heatSeries_x ω k x t hk ht)
  exact (h.congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ by simp [heatExact_def, c0])).congr_deriv (by ring)

/-- The series `heatExact` satisfies the 1D inhomogeneous heat PDE $u_t - k u_{xx} = f(x, t)$
for every $k > 0$ and $t > 0$. -/
theorem heatExact_pde (U k ω x t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    deriv (fun τ ↦ heatExact U k ω x τ) t -
      k * iteratedDeriv 2 (fun ξ ↦ heatExact U k ω ξ t) x = heatSource U x t := by
  set c0 : ℝ := if ω = 0 then 1 else Real.sin (ω * Real.pi) / (ω * Real.pi)
  have hdt : deriv (fun τ ↦ heatExact U k ω x τ) t =
      heatSource U x t + U * k * Real.sin (Real.pi * t) +
        ∑' n : ℕ, -k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x t :=
    ((((hasDerivAt_heatParticular_t U k x t).fun_add (hasDerivAt_const t c0)).fun_add
      (hasDerivAt_heatSeries_t ω k x t hk ht)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [heatExact_def, c0])).congr_deriv (by ring) |>.deriv
  have hdxx : iteratedDeriv 2 (fun ξ ↦ heatExact U k ω ξ t) x =
      U * Real.sin (Real.pi * t) +
        ∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x t := by
    have hd1 : deriv (fun ξ ↦ heatExact U k ω ξ t) = fun ξ ↦
        U * ξ * Real.sin (Real.pi * t) +
          ∑' n : ℕ, -heatFourierCoeff ω (n + 1) * (((n + 1 : ℕ) : ℝ) * Real.pi) *
            Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * ξ) *
            Real.exp (-k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * t) :=
      funext fun ξ ↦ (hasDerivAt_heatExact_x U k ω t ξ hk ht).deriv
    have ha := (hasDerivAt_const_mul_id (U * Real.sin (Real.pi * t)) x).fun_add
      (hasDerivAt_tsum (y₀ := (0 : ℝ)) (summable_inv_nat_add_one_sq.mul_left _)
        (fun n ξ ↦ hasDerivAt_heatHomogMode_xx ω k n t ξ)
        (fun n ξ ↦ norm_heatHomogMode_dxx_le hk ht le_rfl n ξ) (by simp) x)
    rw [iteratedDeriv_two_apply, hd1]
    exact (ha.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ by dsimp only; ring)).deriv
  have htsum_eq :
      (∑' n : ℕ, -k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x t) =
        k * ∑' n : ℕ, -(((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x t := by
    simp_rw [show ∀ n : ℕ, -k * (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x t =
        k * (-(((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * heatHomogMode ω k n x t) from fun _ ↦ by ring,
      tsum_mul_left]
  rw [hdt, hdxx, htsum_eq]; ring

/-- Left insulated Neumann boundary condition $u_x(0, t) = 0$ for `heatExact` when $k, t > 0$. -/
theorem heatExact_neumann_left (U k ω t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    deriv (fun ξ ↦ heatExact U k ω ξ t) 0 = 0 := by
  rw [(hasDerivAt_heatExact_x U k ω t 0 hk ht).deriv]; simp

/-- Right heater-flux Neumann boundary condition $u_x(1, t) = U \sin(\pi t)$ for `heatExact`
when $k, t > 0$. -/
theorem heatExact_neumann_right (U k ω t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    deriv (fun ξ ↦ heatExact U k ω ξ t) 1 = U * Real.sin (Real.pi * t) := by
  rw [(hasDerivAt_heatExact_x U k ω t 1 hk ht).deriv]
  have hsin : ∀ n : ℕ, Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * 1) = 0 := fun n ↦ by
    rw [mul_one]; exact Real.sin_nat_mul_pi (n + 1)
  simp_rw [hsin, mul_zero, zero_mul, tsum_zero]; ring

private lemma heatFourierCoeff_nat (m j : ℕ) :
    heatFourierCoeff (m : ℝ) j = if m = j then 1 else 0 := by
  rw [heatFourierCoeff_def]
  by_cases hmj : m = j
  · subst hmj; simp
  · have hcast : (m : ℝ) ≠ (j : ℝ) := Nat.cast_injective.ne hmj
    have hcast_neg : (m : ℝ) ≠ -(j : ℝ) := fun heq ↦
      hcast (by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j])
    have h1 : Real.sin (((m : ℝ) + (j : ℝ)) * Real.pi) = 0 := by
      rw [← Nat.cast_add]; exact Real.sin_nat_mul_pi (m + j)
    have h2 : Real.sin (((m : ℝ) - (j : ℝ)) * Real.pi) = 0 := by
      rw [show ((m : ℝ) - (j : ℝ)) * Real.pi = (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.sin_int_mul_pi ((m : ℤ) - (j : ℤ))
    simp [hcast, hcast_neg, hmj, h1, h2]

private def sincPi (r : ℝ) : ℝ :=
  if r = 0 then 1 else Real.sin (r * Real.pi) / (r * Real.pi)

private lemma sincPi_neg (r : ℝ) : sincPi (-r) = sincPi r := by
  simp only [sincPi, neg_eq_zero]
  split_ifs
  · rfl
  · rw [neg_mul, Real.sin_neg, neg_div_neg_eq]

private lemma heatFourierCoeff_succ_eq_sincPi (ω : ℝ) (n : ℕ) :
    heatFourierCoeff ω (n + 1) =
      sincPi (ω + ((n + 1 : ℕ) : ℝ)) + sincPi (ω - ((n + 1 : ℕ) : ℝ)) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  by_cases hp : ω = ((n + 1 : ℕ) : ℝ)
  · have hlhs : heatFourierCoeff ω (n + 1) = 1 := by
      rw [heatFourierCoeff_def]
      split_ifs with h
      · rfl
      · exact absurd (Or.inl hp) h
    have h1 : ω + ((n + 1 : ℕ) : ℝ) ≠ 0 := by rw [hp]; positivity
    have hr1 : sincPi (ω + ((n + 1 : ℕ) : ℝ)) = 0 := by
      rw [sincPi]
      split_ifs with ha
      · exact absurd ha h1
      · have hsin : Real.sin ((ω + ((n + 1 : ℕ) : ℝ)) * Real.pi) = 0 := by
          rw [hp, show (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * Real.pi =
            ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring]
          exact Real.sin_nat_mul_pi (2 * (n + 1))
        rw [hsin, zero_div]
    have hr2 : sincPi (ω - ((n + 1 : ℕ) : ℝ)) = 1 := by
      rw [sincPi]
      split_ifs with hb
      · rfl
      · exact absurd (sub_eq_zero.mpr hp) hb
    rw [hlhs, hr1, hr2, zero_add]
  · by_cases hm : ω = -((n + 1 : ℕ) : ℝ)
    · have hlhs : heatFourierCoeff ω (n + 1) = 1 := by
        rw [heatFourierCoeff_def]
        split_ifs with h
        · rfl
        · exact absurd (Or.inr hm) h
      have hr1 : sincPi (ω + ((n + 1 : ℕ) : ℝ)) = 1 := by
        rw [sincPi]
        split_ifs with ha
        · rfl
        · exact absurd (by rw [hm, neg_add_cancel]) ha
      have h2 : ω - ((n + 1 : ℕ) : ℝ) ≠ 0 := by rw [hm]; linarith
      have hr2 : sincPi (ω - ((n + 1 : ℕ) : ℝ)) = 0 := by
        rw [sincPi]
        split_ifs with hb
        · exact absurd hb h2
        · have hsin : Real.sin ((ω - ((n + 1 : ℕ) : ℝ)) * Real.pi) = 0 := by
            rw [hm, show (-((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * Real.pi =
              -(((2 * (n + 1) : ℕ) : ℝ) * Real.pi) by push_cast; ring,
              Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
          rw [hsin, zero_div]
      rw [hlhs, hr1, hr2, add_zero]
    · have hlhs : heatFourierCoeff ω (n + 1) =
          Real.sin ((ω + ((n + 1 : ℕ) : ℝ)) * Real.pi) / ((ω + ((n + 1 : ℕ) : ℝ)) * Real.pi) +
            Real.sin ((ω - ((n + 1 : ℕ) : ℝ)) * Real.pi) /
              ((ω - ((n + 1 : ℕ) : ℝ)) * Real.pi) := by
        rw [heatFourierCoeff_def]
        split_ifs with h
        · exact absurd h (not_or.mpr ⟨hp, hm⟩)
        · rfl
      have h1 : ω + ((n + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦ hm (eq_neg_of_add_eq_zero_left h)
      have h2 : ω - ((n + 1 : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr hp
      have hr1 : sincPi (ω + ((n + 1 : ℕ) : ℝ)) =
          Real.sin ((ω + ((n + 1 : ℕ) : ℝ)) * Real.pi) /
            ((ω + ((n + 1 : ℕ) : ℝ)) * Real.pi) := by
        rw [sincPi]; split_ifs with ha <;> [exact absurd ha h1; rfl]
      have hr2 : sincPi (ω - ((n + 1 : ℕ) : ℝ)) =
          Real.sin ((ω - ((n + 1 : ℕ) : ℝ)) * Real.pi) /
            ((ω - ((n + 1 : ℕ) : ℝ)) * Real.pi) := by
        rw [sincPi]; split_ifs with hb <;> [exact absurd hb h2; rfl]
      rw [hlhs, hr1, hr2]

private lemma integral_cexp_pi_mul_I (r : ℝ) :
    (∫ t in (-1 : ℝ)..1, Complex.exp ((r * Real.pi : ℂ) * Complex.I * (t : ℂ))) =
      (2 : ℂ) * (sincPi r : ℂ) := by
  by_cases hr : r = 0
  · subst hr
    rw [sincPi]
    split_ifs with h0
    · simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.ofReal_one, mul_one]
      norm_num
    · exact absurd rfl h0
  · set c : ℂ := (r * Real.pi : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      simp [c, hr, Real.pi_ne_zero, Complex.I_ne_zero]
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun z : ℂ ↦ c * z) c (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul c
      convert (hlin.cexp.div_const c).comp_ofReal using 1
      field_simp [hc]
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        MeasureTheory.volume (-1) 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsub : Complex.exp (c * ((1 : ℝ) : ℂ)) - Complex.exp (c * ((-1 : ℝ) : ℂ)) =
        2 * Complex.I * (Real.sin (r * Real.pi) : ℂ) := by
      rw [Complex.ofReal_one, mul_one, Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one,
        Complex.ofReal_sin,
        show c = ((r * Real.pi : ℝ) : ℂ) * Complex.I by dsimp [c]; push_cast; rfl,
        show -(((r * Real.pi : ℝ) : ℂ) * Complex.I) =
          (-((r * Real.pi : ℝ) : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    have hr_if : sincPi r = Real.sin (r * Real.pi) / (r * Real.pi) := by
      rw [sincPi]; split_ifs; rfl
    rw [← sub_div, hsub, hr_if]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    dsimp [c]
    field_simp [hr_c, hpi, Complex.I_ne_zero]

private local instance instFactTwoPos : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private noncomputable def heatFourierTarget (ω : ℝ) :
    C(AddCircle (2 : ℝ), ℂ) where
  toFun := AddCircle.liftIoc (2 : ℝ) (-1 : ℝ) (fun t : ℝ ↦ (Real.cos (ω * Real.pi * t) : ℂ))
  continuous_toFun := by
    refine AddCircle.liftIoc_continuous (p := (2 : ℝ)) (a := (-1 : ℝ)) ?_ ?_
    · norm_num [Real.cos_neg]
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn

private lemma fourierCoeff_heatFourierTarget (ω : ℝ) (n : ℤ) :
    fourierCoeff (T := 2) (heatFourierTarget ω) n =
      (((1 / 2 : ℝ) * (sincPi (ω - (n : ℝ)) + sincPi (ω + (n : ℝ)))) : ℂ) := by
  change fourierCoeff (AddCircle.liftIoc (2 : ℝ) (-1 : ℝ)
    (fun t : ℝ ↦ (Real.cos (ω * Real.pi * t) : ℂ))) n = _
  rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  have heq1 : (-1 : ℝ) + 2 = 1 := by norm_num
  have heq2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  rw [heq1, heq2]
  have hintegrand : ∀ t : ℝ,
      fourier (T := 2) (-n) (t : AddCircle (2 : ℝ)) • (Real.cos (ω * Real.pi * t) : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp (((ω - (n : ℝ)) * Real.pi : ℂ) * Complex.I * (t : ℂ)) +
          Complex.exp (((-(ω + (n : ℝ))) * Real.pi : ℂ) * Complex.I * (t : ℂ))) := fun t ↦ by
    rw [smul_eq_mul, fourier_coe_apply, Complex.ofReal_cos]
    have hcos : Complex.cos ((ω * Real.pi * t : ℝ) : ℂ) =
        (Complex.exp (((ω * Real.pi * t : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((ω * Real.pi * t : ℝ) : ℂ) * Complex.I))) / 2 := by
      rw [show -(((ω * Real.pi * t : ℝ) : ℂ) * Complex.I) =
          (-((ω * Real.pi * t : ℝ) : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hcos]
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have he1 : Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) / (2 : ℝ)) *
        Complex.exp (((ω * Real.pi * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((ω - (n : ℝ)) * Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [h2ne]; ring
    have he2 : Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) / (2 : ℝ)) *
        Complex.exp (-(((ω * Real.pi * t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((-(ω + (n : ℝ))) * Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [h2ne]; ring
    calc Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) / (2 : ℝ)) *
          ((Complex.exp (((ω * Real.pi * t : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-(((ω * Real.pi * t : ℝ) : ℂ) * Complex.I))) / 2)
        = (1 / 2 : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) / (2 : ℝ)) *
              Complex.exp (((ω * Real.pi * t : ℝ) : ℂ) * Complex.I) +
            Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) / (2 : ℝ)) *
              Complex.exp (-(((ω * Real.pi * t : ℝ) : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [he1, he2]
  simp_rw [hintegrand, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (((ω - (n : ℝ)) * Real.pi : ℂ) * Complex.I * (t : ℂ)))
      MeasureTheory.volume (-1) 1 :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (((-(ω + (n : ℝ))) * Real.pi : ℂ) * Complex.I * (t : ℂ)))
      MeasureTheory.volume (-1) 1 :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  have hce1 := integral_cexp_pi_mul_I (ω - (n : ℝ))
  have hce2 := integral_cexp_pi_mul_I (-(ω + (n : ℝ)))
  simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_add] at hce1 hce2
  rw [intervalIntegral.integral_add hint1 hint2, hce1, hce2, sincPi_neg, Complex.real_smul]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private lemma summable_heatFourierCoeff_succ (ω : ℝ) :
    Summable (fun m : ℕ ↦ heatFourierCoeff ω (m + 1)) := by
  let M : ℕ := Nat.ceil (2 * |ω|) + 1
  rw [← summable_nat_add_iff M]
  refine Summable.of_norm_bounded
    ((summable_nat_add_iff M).mpr (summable_inv_nat_add_one_sq.mul_left (4 * |ω| / Real.pi)))
    fun k ↦ ?_
  set m : ℕ := k + M
  have hM : 2 * |ω| ≤ (M : ℝ) := (Nat.le_ceil (2 * |ω|)).trans (by norm_cast; omega)
  have hm_ge : 2 * |ω| + 1 ≤ ((m : ℝ) + 1) := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm_cast : (m : ℝ) = (k : ℝ) + (M : ℝ) := by push_cast [m]; rfl
    linarith
  have hω_lt : |ω| < ((m : ℝ) + 1) := by linarith [abs_nonneg ω]
  have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hp : ω ≠ ((m + 1 : ℕ) : ℝ) := by
    intro h; rw [h, abs_of_pos (by positivity)] at hω_lt; push_cast at hω_lt; linarith
  have hm_ne : ω ≠ -((m + 1 : ℕ) : ℝ) := by
    intro h; rw [h, abs_neg, abs_of_pos (by positivity)] at hω_lt; push_cast at hω_lt; linarith
  have hden1 : ω + ((m : ℝ) + 1) ≠ 0 := by
    intro h; apply hm_ne; push_cast; linarith
  have hden2 : ω - ((m : ℝ) + 1) ≠ 0 := by
    intro h; apply hp; push_cast; linarith
  have hsin1 : Real.sin ((ω + ((m + 1 : ℕ) : ℝ)) * Real.pi) =
      Real.sin (ω * Real.pi) * (-1 : ℝ) ^ (m + 1) := by
    rw [add_mul, Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have hsin2 : Real.sin ((ω - ((m + 1 : ℕ) : ℝ)) * Real.pi) =
      Real.sin (ω * Real.pi) * (-1 : ℝ) ^ (m + 1) := by
    rw [sub_mul, Real.sin_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have hcoeff : heatFourierCoeff ω (m + 1) =
      (2 * ω * Real.sin (ω * Real.pi) * (-1 : ℝ) ^ (m + 1)) /
        (Real.pi * (ω ^ 2 - ((m : ℝ) + 1) ^ 2)) := by
    rw [heatFourierCoeff_def]
    have hif : (if ω = ((m + 1 : ℕ) : ℝ) ∨ ω = -((m + 1 : ℕ) : ℝ) then (1 : ℝ)
        else Real.sin ((ω + ((m + 1 : ℕ) : ℝ)) * Real.pi) /
            ((ω + ((m + 1 : ℕ) : ℝ)) * Real.pi) +
          Real.sin ((ω - ((m + 1 : ℕ) : ℝ)) * Real.pi) /
            ((ω - ((m + 1 : ℕ) : ℝ)) * Real.pi)) =
        Real.sin ((ω + ((m + 1 : ℕ) : ℝ)) * Real.pi) / ((ω + ((m + 1 : ℕ) : ℝ)) * Real.pi) +
          Real.sin ((ω - ((m + 1 : ℕ) : ℝ)) * Real.pi) /
            ((ω - ((m + 1 : ℕ) : ℝ)) * Real.pi) := by
      split_ifs with hor
      · exact absurd hor (not_or.mpr ⟨hp, hm_ne⟩)
      · rfl
    rw [hif, hsin1, hsin2]
    have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hcast1]
    have hsq_ne : ω ^ 2 - ((m : ℝ) + 1) ^ 2 ≠ 0 := by
      rw [show ω ^ 2 - ((m : ℝ) + 1) ^ 2 = (ω + ((m : ℝ) + 1)) * (ω - ((m : ℝ) + 1)) by ring]
      exact mul_ne_zero hden1 hden2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hden1, hden2, hsq_ne]; ring
  rw [Real.norm_eq_abs, hcoeff, abs_div, abs_mul (Real.pi), abs_of_pos Real.pi_pos]
  have h2ω : 2 * |ω| ≤ (m : ℝ) + 1 := by linarith
  have h4ω2 : 4 * ω ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
    calc 4 * ω ^ 2 = (2 * |ω|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h2ω 2
  have hgap : (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ |ω ^ 2 - ((m : ℝ) + 1) ^ 2| := by
    have hneg : ω ^ 2 - ((m : ℝ) + 1) ^ 2 < 0 := by nlinarith
    rw [abs_of_neg hneg]; nlinarith
  have hnum : |2 * ω * Real.sin (ω * Real.pi) * (-1 : ℝ) ^ (m + 1)| ≤ 2 * |ω| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hden_pos : (0 : ℝ) < Real.pi * ((1 / 2 : ℝ) * ((m : ℝ) + 1) ^ 2) := by positivity
  calc |2 * ω * Real.sin (ω * Real.pi) * (-1 : ℝ) ^ (m + 1)| /
        (Real.pi * |ω ^ 2 - ((m : ℝ) + 1) ^ 2|)
      ≤ (2 * |ω|) / (Real.pi * ((1 / 2 : ℝ) * ((m : ℝ) + 1) ^ 2)) :=
        div_le_div₀ (by positivity) hnum hden_pos
          (mul_le_mul_of_nonneg_left hgap Real.pi_pos.le)
    _ = (4 * |ω| / Real.pi) * (1 / (((k + M : ℕ) : ℝ) + 1) ^ 2) := by
        push_cast [m]; field_simp [Real.pi_ne_zero]; ring

/-- At $t = 0$ and for every frequency $\omega \in \mathbb{R}$ and $x \in [0, 1]$, `heatExact`
recovers the initial datum $\cos(\omega \pi x)$. -/
theorem heatExact_ic (U k ω x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    heatExact U k ω x 0 = Real.cos (ω * Real.pi * x) := by
  have hs_real : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * heatFourierCoeff ω (m + 1)) :=
    (summable_heatFourierCoeff_succ ω).mul_left (1 / 2)
  have hpos_sum : HasSum (fun m : ℕ ↦ fourierCoeff (heatFourierTarget ω) ((m + 1 : ℕ) : ℤ))
      ((∑' m : ℕ, (1 / 2 : ℝ) * heatFourierCoeff ω (m + 1) : ℝ) : ℂ) := by
    have hs := Complex.ofRealCLM.hasSum hs_real.hasSum
    rw [Complex.ofRealCLM_apply] at hs
    convert hs using 1
    ext m
    rw [fourierCoeff_heatFourierTarget, heatFourierCoeff_succ_eq_sincPi, add_comm (sincPi _)]
    simp [Complex.ofRealCLM_apply]
  have hneg_sum : HasSum (fun m : ℕ ↦ fourierCoeff (heatFourierTarget ω) (-((m + 1 : ℕ) : ℤ)))
      ((∑' m : ℕ, (1 / 2 : ℝ) * heatFourierCoeff ω (m + 1) : ℝ) : ℂ) := by
    have hs := Complex.ofRealCLM.hasSum hs_real.hasSum
    rw [Complex.ofRealCLM_apply] at hs
    convert hs using 1
    ext m
    rw [fourierCoeff_heatFourierTarget, heatFourierCoeff_succ_eq_sincPi]
    simp [Complex.ofRealCLM_apply, sub_eq_add_neg, add_comm]
  have hsum : Summable (fourierCoeff (heatFourierTarget ω)) :=
    Summable.of_add_one_of_neg_add_one hpos_sum.summable hneg_sum.summable
  have hpt : HasSum (fun i : ℤ ↦
      fourierCoeff (heatFourierTarget ω) i • fourier (T := 2) i (x : AddCircle (2 : ℝ)))
      (heatFourierTarget ω (x : AddCircle (2 : ℝ))) :=
    has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (2 : ℝ))
  have hx_mem : x ∈ Set.Ioc (-1 : ℝ) (-1 + 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hval : heatFourierTarget ω (x : AddCircle (2 : ℝ)) = (Real.cos (ω * Real.pi * x) : ℂ) := by
    dsimp [heatFourierTarget]
    exact AddCircle.liftIoc_coe_apply hx_mem
  rw [hval] at hpt
  have hre := Complex.reCLM.hasSum hpt
  rw [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hterm : ∀ i : ℤ,
      (fourierCoeff (heatFourierTarget ω) i • fourier (T := 2) i (x : AddCircle (2 : ℝ))).re =
        ((1 / 2 : ℝ) * (sincPi (ω - (i : ℝ)) + sincPi (ω + (i : ℝ)))) *
          Real.cos ((i : ℝ) * Real.pi * x) := fun i ↦ by
    rw [fourierCoeff_heatFourierTarget, smul_eq_mul,
      show (↑(1 / 2 : ℝ) * (↑(sincPi (ω - (i : ℝ))) + ↑(sincPi (ω + (i : ℝ)))) : ℂ) =
        (((1 / 2 : ℝ) * (sincPi (ω - (i : ℝ)) + sincPi (ω + (i : ℝ))) : ℝ) : ℂ) by
        push_cast; rfl,
      Complex.re_ofReal_mul, fourier_coe_apply]
    have harg : (2 * Real.pi * Complex.I * (i : ℂ) * (x : ℂ) / (2 : ℝ)) =
        (((i : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      push_cast; field_simp [h2ne]
    rw [harg, Complex.exp_ofReal_mul_I_re]
  change HasSum (fun i : ℤ ↦
      (fourierCoeff (heatFourierTarget ω) i • fourier (T := 2) i (x : AddCircle (2 : ℝ))).re)
      (Real.cos (ω * Real.pi * x)) at hre
  simp_rw [hterm] at hre
  have hs_re_pos : Summable (fun m : ℕ ↦
      ((1 / 2 : ℝ) * heatFourierCoeff ω (m + 1)) * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x)) :=
    Summable.of_norm_bounded hs_real.abs fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hs_re_neg : Summable (fun m : ℕ ↦
      ((1 / 2 : ℝ) * (sincPi (ω - ((-((m : ℤ) + 1) : ℤ) : ℝ)) +
        sincPi (ω + ((-((m : ℤ) + 1) : ℤ) : ℝ)))) *
        Real.cos (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * x)) := by
    have heq : (fun m : ℕ ↦ ((1 / 2 : ℝ) *
          (sincPi (ω - ((-((m : ℤ) + 1) : ℤ) : ℝ)) +
            sincPi (ω + ((-((m : ℤ) + 1) : ℤ) : ℝ)))) *
          Real.cos (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * x)) =
        fun m : ℕ ↦ ((1 / 2 : ℝ) * heatFourierCoeff ω (m + 1)) *
          Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x) := by
      ext m
      rw [heatFourierCoeff_succ_eq_sincPi]
      have hcos : Real.cos (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * x) =
          Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x) := by
        rw [show (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * x) =
          -(((m + 1 : ℕ) : ℝ) * Real.pi * x) by push_cast; ring, Real.cos_neg]
      rw [hcos]
      push_cast
      simp [sub_eq_add_neg, add_comm]
    rw [heq]; exact hs_re_pos
  have htsum_int : (∑' i : ℤ, ((1 / 2 : ℝ) * (sincPi (ω - (i : ℝ)) + sincPi (ω + (i : ℝ)))) *
      Real.cos ((i : ℝ) * Real.pi * x)) = Real.cos (ω * Real.pi * x) := hre.tsum_eq
  have hsplit := tsum_of_add_one_of_neg_add_one
    (f := fun i : ℤ ↦ ((1 / 2 : ℝ) * (sincPi (ω - (i : ℝ)) + sincPi (ω + (i : ℝ)))) *
      Real.cos ((i : ℝ) * Real.pi * x))
    (by
      have heq : (fun m : ℕ ↦ ((1 / 2 : ℝ) *
            (sincPi (ω - (((m : ℤ) + 1 : ℤ) : ℝ)) + sincPi (ω + (((m : ℤ) + 1 : ℤ) : ℝ)))) *
            Real.cos ((((m : ℤ) + 1 : ℤ) : ℝ) * Real.pi * x)) =
          fun m : ℕ ↦ ((1 / 2 : ℝ) * heatFourierCoeff ω (m + 1)) *
            Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x) := by
        ext m; rw [heatFourierCoeff_succ_eq_sincPi]; push_cast; simp [add_comm]
      rw [heq]; exact hs_re_pos)
    hs_re_neg
  rw [hsplit] at htsum_int
  have h0 : ((1 / 2 : ℝ) * (sincPi (ω - ((0 : ℤ) : ℝ)) + sincPi (ω + ((0 : ℤ) : ℝ)))) *
      Real.cos (((0 : ℤ) : ℝ) * Real.pi * x) = sincPi ω := by
    simp [sincPi]; ring
  have hp_eq : (fun m : ℕ ↦ ((1 / 2 : ℝ) *
        (sincPi (ω - (((m : ℤ) + 1 : ℤ) : ℝ)) + sincPi (ω + (((m : ℤ) + 1 : ℤ) : ℝ)))) *
        Real.cos ((((m : ℤ) + 1 : ℤ) : ℝ) * Real.pi * x)) =
      fun m : ℕ ↦ (1 / 2 : ℝ) * heatHomogMode ω k m x 0 := by
    ext m
    rw [heatHomogMode_def, heatFourierCoeff_succ_eq_sincPi]
    simp [add_comm, mul_assoc]
  have hm_eq : (fun m : ℕ ↦ ((1 / 2 : ℝ) *
        (sincPi (ω - ((-((m : ℤ) + 1) : ℤ) : ℝ)) + sincPi (ω + ((-((m : ℤ) + 1) : ℤ) : ℝ)))) *
        Real.cos (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * x)) =
      fun m : ℕ ↦ (1 / 2 : ℝ) * heatHomogMode ω k m x 0 := by
    ext m
    rw [heatHomogMode_def, heatFourierCoeff_succ_eq_sincPi]
    have hcos : Real.cos (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * x) =
        Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x) := by
      rw [show (((-((m : ℤ) + 1) : ℤ) : ℝ) * Real.pi * x) =
        -(((m + 1 : ℕ) : ℝ) * Real.pi * x) by push_cast; ring, Real.cos_neg]
    rw [hcos]
    push_cast
    simp [sub_eq_add_neg, add_comm, mul_assoc]
  rw [h0, hp_eq, hm_eq] at htsum_int
  have hhalf_sum : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * heatHomogMode ω k m x 0) := by
    simpa [heatHomogMode_def, mul_assoc] using hs_re_pos
  have hcombine : (∑' m : ℕ, (1 / 2 : ℝ) * heatHomogMode ω k m x 0) + sincPi ω +
      (∑' m : ℕ, (1 / 2 : ℝ) * heatHomogMode ω k m x 0) =
      sincPi ω + ∑' m : ℕ, heatHomogMode ω k m x 0 := by
    rw [add_comm _ (sincPi ω), add_assoc, ← hhalf_sum.tsum_add hhalf_sum]
    congr 1
    exact tsum_congr fun m ↦ by ring
  rw [hcombine] at htsum_int
  rw [heatExact_def, heatParticular_def]
  have hpart : U * (x ^ 2 / 2) * Real.sin (Real.pi * 0) -
      (U * k / Real.pi) * (Real.cos (Real.pi * 0) - 1) = 0 := by simp
  rw [hpart, zero_add]
  simpa [sincPi] using htsum_int

/-- At $t = 0$ and natural frequency $\omega = m \in \mathbb{N}$, `heatExact` recovers the initial
datum $\cos(m \pi x)$. -/
theorem heatExact_ic_nat (U k : ℝ) (m : ℕ) (x : ℝ) :
    heatExact U k m x 0 = Real.cos ((m : ℝ) * Real.pi * x) := by
  rw [heatExact_def, heatParticular_def]
  have hpart : U * (x ^ 2 / 2) * Real.sin (Real.pi * 0) -
      (U * k / Real.pi) * (Real.cos (Real.pi * 0) - 1) = 0 := by simp
  rw [hpart, zero_add]
  cases m with
  | zero =>
    have hmode : ∀ n : ℕ, heatHomogMode ((0 : ℕ) : ℝ) k n x 0 = 0 := fun n ↦ by
      rw [heatHomogMode_def, heatFourierCoeff_nat 0 (n + 1)]; simp
    rw [Nat.cast_zero] at hmode ⊢; simp [hmode]
  | succ m' =>
    have hc0 : (if ((m' + 1 : ℕ) : ℝ) = 0 then (1 : ℝ) else
        Real.sin (((m' + 1 : ℕ) : ℝ) * Real.pi) / (((m' + 1 : ℕ) : ℝ) * Real.pi)) = 0 := by
      split_ifs with h0
      · have hpos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        exact absurd h0 hpos.ne'
      · rw [Real.sin_nat_mul_pi (m' + 1), zero_div]
    have hsum : (∑' n : ℕ, heatHomogMode ((m' + 1 : ℕ) : ℝ) k n x 0) =
        heatHomogMode ((m' + 1 : ℕ) : ℝ) k m' x 0 := by
      refine tsum_eq_single m' fun n hn ↦ ?_
      rw [heatHomogMode_def, heatFourierCoeff_nat (m' + 1) (n + 1)]; simp [hn.symm]
    rw [hc0, zero_add, hsum, heatHomogMode_def, heatFourierCoeff_nat (m' + 1) (m' + 1)]; simp

/-- `heatExact` satisfies the Neumann boundary residual `neumannResidual` on $\{0, 1\}$ for all
$k > 0$ and positive times $t > 0$. -/
theorem heatExact_satisfiesNeumannBC (U k ω : ℝ) (hk : 0 < k) :
    ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, 0 < t →
      neumannResidual (fun x t ↦ if x = 0 then 0 else U * Real.sin (Real.pi * t))
        (heatExact U k ω) x t = 0 := by
  intro x hx t ht
  rw [neumannResidual_eq_zero_iff]
  rcases hx with rfl | rfl
  · simp [heatExact_neumann_left U k ω t hk ht]
  · simp [heatExact_neumann_right U k ω t hk ht]

/-! ### 2. One-Sided Finite-Difference Neumann Stencils -/

/-- Evaluation of a one-sided boundary finite-difference stencil $\sum_{j=0}^{N-1} c_j u_j$. -/
def neumannStencilApply (c : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range N, c j * u j

/-- Unfolding lemma for `neumannStencilApply`. -/
theorem neumannStencilApply_def (c : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) :
    neumannStencilApply c N u = ∑ j ∈ Finset.range N, c j * u j := by rfl

/-- First-order $\mathcal{O}(h)$ one-sided forward-difference stencil weights
$c_0 = -1/h$, $c_1 = 1/h$, $c_j = 0$ ($j \ge 2$). -/
def neumannStencilOrder1 (h : ℝ) : ℕ → ℝ
  | 0 => -1 / h | 1 => 1 / h | _ => 0

/-- Unfolding lemma for `neumannStencilOrder1`. -/
theorem neumannStencilOrder1_def (h : ℝ) (k : ℕ) :
    neumannStencilOrder1 h k = match k with | 0 => -1 / h | 1 => 1 / h | _ => 0 := by
  cases k <;> rfl

/-- Second-order $\mathcal{O}(h^2)$ one-sided forward-difference stencil weights
$c_0 = -3/(2h)$, $c_1 = 2/h$, $c_2 = -1/(2h)$, $c_j = 0$ ($j \ge 3$). -/
def neumannStencilOrder2 (h : ℝ) : ℕ → ℝ
  | 0 => -3 / (2 * h) | 1 => 2 / h | 2 => -1 / (2 * h) | _ => 0

/-- Unfolding lemma for `neumannStencilOrder2`. -/
theorem neumannStencilOrder2_def (h : ℝ) (k : ℕ) :
    neumannStencilOrder2 h k =
      match k with | 0 => -3 / (2 * h) | 1 => 2 / h | 2 => -1 / (2 * h) | _ => 0 := by
  cases k <;> rfl

/-- Compatibility between `neumannStencilApply` and `discreteNeumannOp` on length-$N$ vectors. -/
theorem neumannStencilApply_eq_discreteNeumannOp (c : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) :
    neumannStencilApply c N u =
      discreteNeumannOp (fun j : Fin N ↦ c j) (fun j : Fin N ↦ u j) := by
  rw [neumannStencilApply_def, discreteNeumannOp_apply,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ c j * u j) N]

private lemma sum_range_eq_take {f : ℕ → ℝ} {m N : ℕ} (hm : m ≤ N) (hf : ∀ k, m ≤ k → f k = 0) :
    ∑ k ∈ Finset.range N, f k = ∑ k ∈ Finset.range m, f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ, Finset.sum_range_succ, ih (Nat.le_add_right m d),
      hf (m + d) (Nat.le_add_right m d), add_zero]

private lemma deriv_quadratic (a₀ a₁ a₂ x₀ : ℝ) :
    deriv (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2) x₀ = a₁ + 2 * a₂ * x₀ := by
  have ha := ((hasDerivAt_const x₀ a₀).fun_add (hasDerivAt_const_mul_id a₁ x₀)).fun_add
    ((hasDerivAt_pow 2 x₀).const_mul a₂)
  rw [ha.deriv]; ring

private lemma neumannStencilOrder1_eq_zero {h : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    neumannStencilOrder1 h k = 0 := by
  rw [neumannStencilOrder1_def]; rcases k with _ | _ | k <;> [omega; omega; rfl]

private lemma neumannStencilOrder2_eq_zero {h : ℝ} {k : ℕ} (hk : 3 ≤ k) :
    neumannStencilOrder2 h k = 0 := by
  rw [neumannStencilOrder2_def]; rcases k with _ | _ | _ | k <;> [omega; omega; omega; rfl]

/-- Exactness of any one-sided finite-difference stencil `c` on quadratic profiles
$u(x) = a_0 + a_1 x + a_2 x^2$ under the zeroth-, first-, and second-moment conditions. -/
theorem neumannStencilApply_exact_quadratic (c : ℕ → ℝ) (N : ℕ) (x₀ h a₀ a₁ a₂ : ℝ)
    (hm0 : ∑ j ∈ Finset.range N, c j = 0) (hm1 : ∑ j ∈ Finset.range N, (j : ℝ) * c j = 1 / h)
    (hm2 : ∑ j ∈ Finset.range N, (j : ℝ) ^ 2 * c j = 0) (hh : h ≠ 0) :
    neumannStencilApply c N
        (fun j ↦ a₀ + a₁ * (x₀ + (j : ℝ) * h) + a₂ * (x₀ + (j : ℝ) * h) ^ 2) =
      deriv (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2) x₀ := by
  rw [deriv_quadratic, neumannStencilApply_def]
  have hsplit : ∑ j ∈ Finset.range N,
      c j * (a₀ + a₁ * (x₀ + (j : ℝ) * h) + a₂ * (x₀ + (j : ℝ) * h) ^ 2) =
      (a₀ + a₁ * x₀ + a₂ * x₀ ^ 2) * (∑ j ∈ Finset.range N, c j) +
        ((a₁ + 2 * a₂ * x₀) * h) * (∑ j ∈ Finset.range N, (j : ℝ) * c j) +
        (a₂ * h ^ 2) * (∑ j ∈ Finset.range N, (j : ℝ) ^ 2 * c j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hm0, hm1, hm2]; field_simp; ring

/-- Exactness of any one-sided finite-difference stencil `c` on affine profiles
$u(x) = a_0 + a_1 x$ under the zeroth- and first-moment conditions. -/
theorem neumannStencilApply_exact_affine (c : ℕ → ℝ) (N : ℕ) (x₀ h a₀ a₁ : ℝ)
    (hm0 : ∑ j ∈ Finset.range N, c j = 0) (hm1 : ∑ j ∈ Finset.range N, (j : ℝ) * c j = 1 / h)
    (hh : h ≠ 0) :
    neumannStencilApply c N (fun j ↦ a₀ + a₁ * (x₀ + (j : ℝ) * h)) =
      deriv (fun x ↦ a₀ + a₁ * x) x₀ := by
  have hd : deriv (fun x ↦ a₀ + a₁ * x) x₀ = a₁ := by
    rw [((hasDerivAt_const x₀ a₀).fun_add (hasDerivAt_const_mul_id a₁ x₀)).deriv, zero_add]
  have hsplit : ∑ j ∈ Finset.range N, c j * (a₀ + a₁ * (x₀ + (j : ℝ) * h)) =
      (a₀ + a₁ * x₀) * (∑ j ∈ Finset.range N, c j) +
        (a₁ * h) * (∑ j ∈ Finset.range N, (j : ℝ) * c j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [neumannStencilApply_def, hd, hsplit, hm0, hm1]; field_simp; ring

/-- The first-order $\mathcal{O}(h)$ one-sided Neumann stencil is exact on all affine profiles. -/
theorem neumannStencilOrder1_exact_affine (N : ℕ) (hN : 2 ≤ N) (x₀ h a₀ a₁ : ℝ) (hh : h ≠ 0) :
    neumannStencilApply (neumannStencilOrder1 h) N (fun j ↦ a₀ + a₁ * (x₀ + (j : ℝ) * h)) =
      deriv (fun x ↦ a₀ + a₁ * x) x₀ := by
  refine neumannStencilApply_exact_affine (neumannStencilOrder1 h) N x₀ h a₀ a₁ ?_ ?_ hh
  · rw [sum_range_eq_take hN (fun _ hk ↦ neumannStencilOrder1_eq_zero hk)]
    simp [Finset.sum_range_succ, neumannStencilOrder1_def]; ring
  · rw [sum_range_eq_take hN (fun _ hk ↦ by rw [neumannStencilOrder1_eq_zero hk, mul_zero])]
    simp [Finset.sum_range_succ, neumannStencilOrder1_def]

/-- Truncation error of the first-order $\mathcal{O}(h)$ one-sided Neumann stencil on quadratic
profiles $u(x) = a_0 + a_1 x + a_2 x^2$: equals $a_2 h = \frac{h}{2} u''(x_0)$. -/
theorem neumannStencilOrder1_quadratic_error (N : ℕ) (hN : 2 ≤ N) (x₀ h a₀ a₁ a₂ : ℝ)
    (hh : h ≠ 0) :
    neumannStencilApply (neumannStencilOrder1 h) N
        (fun j ↦ a₀ + a₁ * (x₀ + (j : ℝ) * h) + a₂ * (x₀ + (j : ℝ) * h) ^ 2) -
      deriv (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2) x₀ = a₂ * h := by
  rw [deriv_quadratic, neumannStencilApply_def,
    sum_range_eq_take hN (fun _ hk ↦ by rw [neumannStencilOrder1_eq_zero hk, zero_mul])]
  simp [Finset.sum_range_succ, neumannStencilOrder1_def]; field_simp; ring

/-- The second-order $\mathcal{O}(h^2)$ one-sided Neumann stencil is exact on all quadratic
profiles $u(x) = a_0 + a_1 x + a_2 x^2$. -/
theorem neumannStencilOrder2_exact_quadratic (N : ℕ) (hN : 3 ≤ N) (x₀ h a₀ a₁ a₂ : ℝ)
    (hh : h ≠ 0) :
    neumannStencilApply (neumannStencilOrder2 h) N
        (fun j ↦ a₀ + a₁ * (x₀ + (j : ℝ) * h) + a₂ * (x₀ + (j : ℝ) * h) ^ 2) =
      deriv (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2) x₀ := by
  refine neumannStencilApply_exact_quadratic (neumannStencilOrder2 h) N x₀ h a₀ a₁ a₂ ?_ ?_ ?_ hh
  · rw [sum_range_eq_take hN (fun _ hk ↦ neumannStencilOrder2_eq_zero hk)]
    simp [Finset.sum_range_succ, neumannStencilOrder2_def]; ring
  · rw [sum_range_eq_take hN (fun _ hk ↦ by rw [neumannStencilOrder2_eq_zero hk, mul_zero])]
    simp [Finset.sum_range_succ, neumannStencilOrder2_def]; field_simp; ring
  · rw [sum_range_eq_take hN (fun _ hk ↦ by rw [neumannStencilOrder2_eq_zero hk, mul_zero])]
    simp [Finset.sum_range_succ, neumannStencilOrder2_def]; ring

/-- Truncation error of the second-order $\mathcal{O}(h^2)$ one-sided Neumann stencil on cubic
profiles $u(x) = a_0 + a_1 x + a_2 x^2 + a_3 x^3$: equals
$-2 a_3 h^2 = -\frac{h^2}{3} u'''(x_0)$. -/
theorem neumannStencilOrder2_cubic_error (N : ℕ) (hN : 3 ≤ N) (x₀ h a₀ a₁ a₂ a₃ : ℝ)
    (hh : h ≠ 0) :
    neumannStencilApply (neumannStencilOrder2 h) N
        (fun j ↦ a₀ + a₁ * (x₀ + (j : ℝ) * h) + a₂ * (x₀ + (j : ℝ) * h) ^ 2 +
          a₃ * (x₀ + (j : ℝ) * h) ^ 3) -
      deriv (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) x₀ = -2 * a₃ * h ^ 2 := by
  have hd : deriv (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) x₀ =
      a₁ + 2 * a₂ * x₀ + 3 * a₃ * x₀ ^ 2 := by
    have ha := (((hasDerivAt_const x₀ a₀).fun_add (hasDerivAt_const_mul_id a₁ x₀)).fun_add
      ((hasDerivAt_pow 2 x₀).const_mul a₂)).fun_add ((hasDerivAt_pow 3 x₀).const_mul a₃)
    rw [ha.deriv]; ring
  rw [hd, neumannStencilApply_def,
    sum_range_eq_take hN (fun _ hk ↦ by rw [neumannStencilOrder2_eq_zero hk, zero_mul])]
  simp [Finset.sum_range_succ, neumannStencilOrder2_def]; field_simp; ring

/-- Kernel discretization sufficiency for the discretized Neumann boundary condition: if the first
row of $K$ satisfies the BOON Neumann kernel relation with $c_0 \ne 0$ and $u_0[0] \ne 0$, then
the discrete output $u = K u_0$ satisfies $\sum_{k=0}^{N-1} c_k u[k] = \alpha_N$. -/
theorem neumann_kernel_discretization (N : ℕ) (hN : 1 ≤ N) (c u₀ : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (αN : ℝ) (hc0 : c 0 ≠ 0) (hu0 : u₀ 0 ≠ 0)
    (hK : ∀ j ∈ Finset.range N,
      K 0 j = -(∑ k ∈ Finset.Ico 1 N, (c k / c 0) * K k j) +
        if j = 0 then αN / (c 0 * u₀ 0) else 0) :
    neumannStencilApply c N (fun k ↦ ∑ j ∈ Finset.range N, K k j * u₀ j) = αN := by
  rw [neumannStencilApply_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN,
    ← Finset.range_eq_Ico]
  have hrow0 : ∀ j ∈ Finset.range N,
      c 0 * (K 0 j * u₀ j) =
        -(∑ k ∈ Finset.Ico 1 N, c k * (K k j * u₀ j)) +
          if j = 0 then (αN / u₀ 0) * u₀ j else 0 := fun j hj ↦ by
    rw [hK j hj, add_mul, neg_mul, mul_add, mul_neg]
    congr 1
    · rw [Finset.sum_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp
    · split_ifs <;> [field_simp; simp]
  have h0N : 0 < N := hN
  have h0 : c 0 * ∑ j ∈ Finset.range N, K 0 j * u₀ j =
      -(∑ k ∈ Finset.Ico 1 N, c k * ∑ j ∈ Finset.range N, K k j * u₀ j) + αN := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hrow0, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_comm, Finset.sum_ite_eq']
    simp [h0N, div_mul_cancel₀ _ hu0, Finset.mul_sum]
  linarith

/-- `discreteNeumannOp` and `bdyResidual` formulation of `neumann_kernel_discretization` for the
discretized operator `discreteKernelOp`. -/
theorem discreteNeumannOp_kernel_discretization (N : ℕ) [NeZero N] (c u₀ : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ) (α₀ αN : ℝ) (hc0 : c 0 ≠ 0) (hu0 : u₀ 0 ≠ 0)
    (hK : ∀ j ∈ Finset.range N,
      K 0 j = -(∑ k ∈ Finset.Ico 1 N, (c k / c 0) * K k j) +
        if j = 0 then αN / (c 0 * u₀ 0) else 0) :
    let Kmat : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j ↦ K k j
    let uVec : Fin N → ℝ := discreteKernelOp Kmat (fun j : Fin N ↦ u₀ j)
    discreteNeumannOp (fun k : Fin N ↦ c k) uVec = αN ∧
      bdyResidual (.neumann α₀ αN (fun k : Fin N ↦ c k)) uVec = 0 := by
  intro Kmat uVec
  have hval : discreteNeumannOp (fun k : Fin N ↦ c k) uVec = αN := by
    have heq : discreteNeumannOp (fun k : Fin N ↦ c k) uVec =
        neumannStencilApply c N (fun k ↦ ∑ j ∈ Finset.range N, K k j * u₀ j) := by
      rw [neumannStencilApply_eq_discreteNeumannOp, discreteNeumannOp_apply,
        discreteNeumannOp_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [uVec, Kmat, Fin.sum_univ_eq_sum_range (fun j ↦ K (k : ℕ) j * u₀ j) N]
    rw [heq]; exact neumann_kernel_discretization N NeZero.one_le c u₀ K αN hc0 hu0 hK
  exact ⟨hval, (bdyResidual_eq_zero_iff _ _).mpr (by simpa using hval)⟩

/-- First-order $\mathcal{O}(h)$ one-sided Neumann stencil via `discreteNeumannOp` evaluated on
`uniformGrid 0 1 N` (grid step $h = 1 / N$) recovers the exact derivative of any affine function
at $x = 0$. -/
theorem neumannStencilOrder1_uniformGrid_affine (N : ℕ) [NeZero N] (hN : 2 ≤ N) (a₀ a₁ : ℝ) :
    discreteNeumannOp (fun j : Fin N ↦ neumannStencilOrder1 (1 / (N : ℝ)) j)
        (fun j : Fin N ↦ a₀ + a₁ * uniformGrid 0 1 N j) =
      deriv (fun x ↦ a₀ + a₁ * x) 0 := by
  have hh : (1 / (N : ℝ)) ≠ 0 := by
    have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    exact one_div_ne_zero hpos.ne'
  have hgrid : ∀ j : Fin N, a₀ + a₁ * uniformGrid 0 1 N j =
      a₀ + a₁ * (0 + (j : ℝ) * (1 / (N : ℝ))) := fun j ↦ by
    rw [uniformGrid_def, sub_zero, zero_add]
  have hcast :
      discreteNeumannOp (fun j : Fin N ↦ neumannStencilOrder1 (1 / (N : ℝ)) j)
          (fun j : Fin N ↦ a₀ + a₁ * uniformGrid 0 1 N j) =
        neumannStencilApply (neumannStencilOrder1 (1 / (N : ℝ))) N
          (fun j : ℕ ↦ a₀ + a₁ * (0 + (j : ℝ) * (1 / (N : ℝ)))) := by
    rw [neumannStencilApply_eq_discreteNeumannOp, discreteNeumannOp_apply,
      discreteNeumannOp_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrid j]
  rw [hcast]
  exact neumannStencilOrder1_exact_affine N hN 0 (1 / (N : ℝ)) a₀ a₁ hh

/-- Second-order $\mathcal{O}(h^2)$ one-sided Neumann stencil via `discreteNeumannOp` evaluated on
`uniformGrid 0 1 N` (grid step $h = 1 / N$) recovers the exact derivative of any quadratic
function at $x = 0$. -/
theorem neumannStencilOrder2_uniformGrid_quadratic (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (a₀ a₁ a₂ : ℝ) :
    discreteNeumannOp (fun j : Fin N ↦ neumannStencilOrder2 (1 / (N : ℝ)) j)
        (fun j : Fin N ↦ a₀ + a₁ * uniformGrid 0 1 N j + a₂ * uniformGrid 0 1 N j ^ 2) =
      deriv (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2) 0 := by
  have hh : (1 / (N : ℝ)) ≠ 0 := by
    have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    exact one_div_ne_zero hpos.ne'
  have hgrid : ∀ j : Fin N,
      a₀ + a₁ * uniformGrid 0 1 N j + a₂ * uniformGrid 0 1 N j ^ 2 =
        a₀ + a₁ * (0 + (j : ℝ) * (1 / (N : ℝ))) + a₂ * (0 + (j : ℝ) * (1 / (N : ℝ))) ^ 2 :=
    fun j ↦ by rw [uniformGrid_def, sub_zero, zero_add]
  have hcast :
      discreteNeumannOp (fun j : Fin N ↦ neumannStencilOrder2 (1 / (N : ℝ)) j)
          (fun j : Fin N ↦ a₀ + a₁ * uniformGrid 0 1 N j + a₂ * uniformGrid 0 1 N j ^ 2) =
        neumannStencilApply (neumannStencilOrder2 (1 / (N : ℝ))) N
          (fun j : ℕ ↦ a₀ + a₁ * (0 + (j : ℝ) * (1 / (N : ℝ))) +
            a₂ * (0 + (j : ℝ) * (1 / (N : ℝ))) ^ 2) := by
    rw [neumannStencilApply_eq_discreteNeumannOp, discreteNeumannOp_apply,
      discreteNeumannOp_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrid j]
  rw [hcast]
  exact neumannStencilOrder2_exact_quadratic N hN 0 (1 / (N : ℝ)) a₀ a₁ a₂ hh

/-! ### 3. 2D Wave Equation with Neumann BC -/

/-- Standing cosine mode solution
$u_{\mathrm{exact}}(x, y, t) = k \cos(\pi x) \cos(\pi y) \cos(c \sqrt{2} \pi t)$ to the 2D wave
equation with homogeneous Neumann boundary conditions. -/
def waveExact (c k x y t : ℝ) : ℝ :=
  k * Real.cos (Real.pi * x) * Real.cos (Real.pi * y) *
    Real.cos (c * Real.sqrt 2 * Real.pi * t)

/-- Unfolding lemma for `waveExact`. -/
theorem waveExact_def (c k x y t : ℝ) :
    waveExact c k x y t =
      k * Real.cos (Real.pi * x) * Real.cos (Real.pi * y) *
        Real.cos (c * Real.sqrt 2 * Real.pi * t) := by rfl

/-- Initial displacement $u(x, y, 0) = k \cos(\pi x) \cos(\pi y)$ for the 2D wave equation. -/
theorem waveExact_ic_val (c k x y : ℝ) :
    waveExact c k x y 0 = k * Real.cos (Real.pi * x) * Real.cos (Real.pi * y) := by
  simp [waveExact_def]

private lemma waveExact_eq_t (c k x y : ℝ) :
    (fun τ ↦ waveExact c k x y τ) = fun τ ↦
      (k * Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) *
        Real.cos ((c * Real.sqrt 2 * Real.pi) * τ) := by ext τ; simp [waveExact_def, mul_assoc]

private lemma waveExact_eq_x (c k y t : ℝ) :
    (fun ξ ↦ waveExact c k ξ y t) = fun ξ ↦
      (k * Real.cos (Real.pi * y) * Real.cos (c * Real.sqrt 2 * Real.pi * t)) *
        Real.cos (Real.pi * ξ) := by ext ξ; simp [waveExact_def]; ring

private lemma waveExact_eq_y (c k x t : ℝ) :
    (fun η ↦ waveExact c k x η t) = fun η ↦
      (k * Real.cos (Real.pi * x) * Real.cos (c * Real.sqrt 2 * Real.pi * t)) *
        Real.cos (Real.pi * η) := by ext η; simp [waveExact_def]; ring

/-- Zero initial velocity $u_t(x, y, 0) = 0$ for the 2D wave equation. -/
theorem waveExact_ic_deriv (c k x y : ℝ) :
    deriv (fun τ ↦ waveExact c k x y τ) 0 = 0 := by
  rw [waveExact_eq_t, (hasDerivAt_const_mul_cos _ _ 0).deriv]; simp

/-- Homogeneous Neumann boundary conditions $u_x(0, y, t) = u_x(1, y, t) = u_y(x, 0, t) =
u_y(x, 1, t) = 0$ on the four edges of $[0, 1]^2$. -/
theorem waveExact_neumann_bc (c k x y t : ℝ) :
    deriv (fun ξ ↦ waveExact c k ξ y t) 0 = 0 ∧
      deriv (fun ξ ↦ waveExact c k ξ y t) 1 = 0 ∧
      deriv (fun η ↦ waveExact c k x η t) 0 = 0 ∧
      deriv (fun η ↦ waveExact c k x η t) 1 = 0 := by
  have hx : ∀ x₀, deriv (fun ξ ↦ waveExact c k ξ y t) x₀ =
      -(k * Real.cos (Real.pi * y) * Real.cos (c * Real.sqrt 2 * Real.pi * t)) *
        Real.pi * Real.sin (Real.pi * x₀) := fun x₀ ↦ by
    rw [waveExact_eq_x, (hasDerivAt_const_mul_cos _ Real.pi x₀).deriv]
  have hy : ∀ y₀, deriv (fun η ↦ waveExact c k x η t) y₀ =
      -(k * Real.cos (Real.pi * x) * Real.cos (c * Real.sqrt 2 * Real.pi * t)) *
        Real.pi * Real.sin (Real.pi * y₀) := fun y₀ ↦ by
    rw [waveExact_eq_y, (hasDerivAt_const_mul_cos _ Real.pi y₀).deriv]
  rw [hx 0, hx 1, hy 0, hy 1]; simp

/-- Slice formulation of the homogeneous Neumann boundary conditions for `waveExact` on the
$x$-edges and $y$-edges of $[0, 1]^2$ for all $t \ge 0$, expressed via `SatisfiesNeumannBC`. -/
theorem waveExact_satisfiesNeumannBC (c k : ℝ) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1,
      SatisfiesNeumannBC {0, 1} 0 (fun x t ↦ waveExact c k x y t)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      SatisfiesNeumannBC {0, 1} 0 (fun y t ↦ waveExact c k x y t)) := by
  refine ⟨fun y _ ↦ ?_, fun x _ ↦ ?_⟩ <;> rw [satisfiesNeumannBC_iff] <;> rintro z hz t _ <;>
    rcases hz with rfl | rfl
  · simpa using (waveExact_neumann_bc c k 0 y t).1
  · simpa using (waveExact_neumann_bc c k 0 y t).2.1
  · simpa using (waveExact_neumann_bc c k x 0 t).2.2.1
  · simpa using (waveExact_neumann_bc c k x 0 t).2.2.2

/-- The standing cosine mode solves the 2D wave equation $u_{tt} = c^2 (u_{xx} + u_{yy})$. -/
theorem waveExact_pde (c k x y t : ℝ) :
    iteratedDeriv 2 (fun τ ↦ waveExact c k x y τ) t =
      c ^ 2 * (iteratedDeriv 2 (fun ξ ↦ waveExact c k ξ y t) x +
        iteratedDeriv 2 (fun η ↦ waveExact c k x η t) y) := by
  rw [waveExact_eq_t, iteratedDeriv_two_const_mul_cos,
    waveExact_eq_x, iteratedDeriv_two_const_mul_cos,
    waveExact_eq_y, iteratedDeriv_two_const_mul_cos]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (c * Real.sqrt 2 * Real.pi) ^ 2 = c ^ 2 * Real.sqrt 2 ^ 2 * Real.pi ^ 2 by ring, hsq2]
  ring

/-! ### 4. Periodic Burgers' Boundary Condition Compatibility -/

/-- Any spatially $(x_1 - x_0)$-periodic space-time function satisfies
`SatisfiesPeriodicBC x₀ x₁` and belongs to `periodicSubmodule x₀ x₁`. -/
theorem mem_periodicSubmodule_of_periodic_shift (x₀ x₁ : ℝ) (u : ℝ → ℝ → ℝ)
    (hu : ∀ x t : ℝ, u (x + (x₁ - x₀)) t = u x t) :
    u ∈ periodicSubmodule x₀ x₁ ∧ SatisfiesPeriodicBC x₀ x₁ u := by
  have hbc : SatisfiesPeriodicBC x₀ x₁ u := by
    rw [satisfiesPeriodicBC_iff]; intro t _; simpa [add_sub_cancel] using (hu x₀ t).symm
  exact ⟨(mem_periodicSubmodule_iff x₀ x₁ u).mpr hbc, hbc⟩

/-- Any spatially $1$-periodic space-time function $u$ satisfying $u(x + 1, t) = u(x, t)$
satisfies `SatisfiesPeriodicBC 0 1 u` and belongs to `periodicSubmodule 0 1`. -/
theorem mem_periodicSubmodule_of_periodic_one (u : ℝ → ℝ → ℝ)
    (hu : ∀ x t : ℝ, u (x + 1) t = u x t) :
    u ∈ periodicSubmodule 0 1 ∧ SatisfiesPeriodicBC 0 1 u :=
  mem_periodicSubmodule_of_periodic_shift 0 1 u (by simpa [sub_zero] using hu)

end Papers.arxiv_2212_07477
