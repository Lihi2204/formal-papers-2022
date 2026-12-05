module

public import PaperLib.Analysis.SpecialFunctions.BesselIntegral
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros
public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2210_09736.DiscreteHankel
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Error Analysis, Computational Complexity, and Laplacian Spectral Propagator

Formalization of Sections 2.3 and 2.4 (`\label{sec:error_and_runtime}`, `\label{sec:laplacian}`)
of Rundong Zhou and Nicolas Grisouard, *Spectral solver for Cauchy problems in polar coordinates
using discrete Hankel transforms* (`arXiv:2210.09736v4`).

## Main declarations

* `dhtForward_partialSum_eq_sum_residual`: unconditional finite-`N` identity expressing the
  forward DHT of an `N`-term Fourier–Bessel partial sum in terms of `dhtOrthogonalityResidual`
  (`\label{eq:equality}`, `\label{sec:proof}`).
* `fftRadialStep`, `cubicSplineErrorBound`, `cubicSplineErrorBound_eq`: cubic spline radial
  interpolation error bound `(5 / 384) M_4 h^4 = (5 / 6144) M_4 / N^4` (`\label{sec:error}`,
  `\label{eq:numerical}`).
* `fourierBesselTailError`, `sup_abs_besselJ_zero_eq_one`, `fourierBesselTailError_zero_le`,
  `besselPeakConst`, `fourierBesselTailError_pos_le`, `VanishesToOrderAtOne`,
  `fourierBesselTailError_zero_decay_le`, `fourierBesselTailError_pos_decay_le`,
  `fourierBesselTailError_exp_decay_le`: truncation error bounds for `q = 0` and `q ≥ 1`,
  algebraic tail decay `O(N^{-2p - 3/2})` under boundary vanishing to order `p`, and exponential
  tail decay (`\label{sec:cardinal_error}`, `\label{eq:error}`, `\label{eq:total_error}`,
  `\label{eq:p}`).
* `fftOps`, `splineInterpOps`, `dhtMatVecOps`, `cardinalInterpOps`, `forwardTransformOps`,
  `backwardTransformOps`, `backwardTransformOps_eq`, `forwardTransformOps_le`,
  `backwardTransformOps_le`: operation counts and `O(N^3)` complexity bounds for the forward
  and backward hybrid FFT–DHT transforms (`\label{sec:complexity}`).
* `diskEigenmode`, `diskEigenmode_polar`, `diskEigenmode_unit_circle`, `contDiff_diskEigenmode`,
  `laplacian_diskEigenmode`, `psiInt`, `psiInt_unit_circle`, `hasDerivAt_psiInt_eq_laplacian`:
  globally `C^∞` complex Fourier–Bessel eigenmodes on `ℂ`, Dirichlet vanishing on the unit circle,
  Laplacian eigenvalue action `Δ Φ_{q, j} = -k_{q, j}^2 Φ_{q, j}`, and the exact exponential
  spectral propagator `ψ_int` (`\label{sec:laplacian}`, `\label{eq:time_scheme}`).

## Source correspondence

* `sections/method.tex` (`\label{sec:error_and_runtime}`,
  `\label{sec:error}`, `\label{eq:numerical}`, `\label{sec:cardinal_error}`, `\label{eq:error}`,
  `\label{eq:total_error}`, `\label{eq:equality}`, `\label{eq:p}`, `\label{sec:complexity}`,
  `\label{sec:laplacian}`, `\label{eq:time_scheme}`).

## Axioms

All declarations are proved from standard Lean axioms.
-/

public section
noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Laplacian InnerProductSpace

namespace Papers.arxiv_2210_09736

/-! ### 1. Unconditional Finite-`N` DHT Partial Sum Identity -/

/-- Unconditional finite-`N` identity expressing `dhtForward q N (fourierBesselPartialSum q N a) j`
as a linear combination of `dhtOrthogonalityResidual q N j m` (`\label{eq:equality}`,
`\label{sec:proof}`). -/
theorem dhtForward_partialSum_eq_sum_residual (q N : ℕ) (a : ℕ → ℝ) (j : Fin N) :
    dhtForward q N (fourierBesselPartialSum q N a) j =
      (Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (j.1 + 1)) ^ 2 / 2) *
        ∑ m : Fin N, a (m.1 + 1) * dhtOrthogonalityResidual q N j m := by
  rw [dhtForward_apply, dhtInner_apply]
  have hsum_fin : ∀ r : ℝ, fourierBesselPartialSum q N a r =
      ∑ m : Fin N, a (m.1 + 1) *
        Real.besselJ (q : ℝ) (Real.besselJNatZero q (m.1 + 1) * r) := by
    intro r
    rw [fourierBesselPartialSum_apply]
    refine Finset.sum_bij (fun (m : ℕ) (hm : m ∈ Finset.Icc 1 N) ↦
        (⟨m - 1, by
          have h := Finset.mem_Icc.mp hm
          omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ h
      have h1 := (Finset.mem_Icc.mp hm₁).1
      have h2 := (Finset.mem_Icc.mp hm₂).1
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · intro m _
      refine ⟨m.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, m.2⟩, ?_⟩
      ext; simp
    · intro m hm
      have h1 := (Finset.mem_Icc.mp hm).1
      rw [Nat.sub_add_cancel h1]
  have hrewrite : ∑ i : Fin N,
      dhtWeight q N i * fourierBesselPartialSum q N a (dhtGridPoint q N i) *
        Real.besselJ (q : ℝ) (Real.besselJNatZero q (j.1 + 1) * dhtGridPoint q N i) =
      ∑ m : Fin N, a (m.1 + 1) *
        dhtInner q N
          (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (j.1 + 1) * r))
          (fun r ↦ Real.besselJ (q : ℝ) (Real.besselJNatZero q (m.1 + 1) * r)) := by
    simp_rw [hsum_fin, dhtInner_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrewrite, Finset.mul_sum]
  have hj_ne : Real.besselJ ((q : ℝ) + 1) (Real.besselJNatZero q (j.1 + 1)) ≠ 0 :=
    Real.besselJ_succ_besselJNatZero_ne_zero q (Nat.succ_pos _)
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dhtOrthogonalityResidual_apply]
  field_simp [hj_ne]

/-! ### 2. Cubic Spline Numerical Interpolation Error -/

/-- Radial step size `h = (2 N)^{-1}` of the evenly sampled FFT grid (`\label{sec:error}`). -/
@[expose] def fftRadialStep (N : ℕ) : ℝ :=
  1 / (2 * (N : ℝ))

/-- Unapplied definition of `fftRadialStep`. -/
theorem fftRadialStep_def :
    fftRadialStep = fun (N : ℕ) ↦ 1 / (2 * (N : ℝ)) :=
  rfl

/-- Evaluation of `fftRadialStep`. -/
@[simp]
theorem fftRadialStep_apply (N : ℕ) :
    fftRadialStep N = 1 / (2 * (N : ℝ)) :=
  rfl

/-- Hall–Meyer cubic spline global interpolation error bound `(5 / 384) M_4 h^4`
(`\label{sec:error}`). -/
@[expose] def cubicSplineErrorBound (M₄ : ℝ) (N : ℕ) : ℝ :=
  (5 / 384) * M₄ * fftRadialStep N ^ 4

/-- Unapplied definition of `cubicSplineErrorBound`. -/
theorem cubicSplineErrorBound_def :
    cubicSplineErrorBound = fun (M₄ : ℝ) (N : ℕ) ↦ (5 / 384) * M₄ * fftRadialStep N ^ 4 :=
  rfl

/-- Evaluation of `cubicSplineErrorBound`. -/
@[simp]
theorem cubicSplineErrorBound_apply (M₄ : ℝ) (N : ℕ) :
    cubicSplineErrorBound M₄ N = (5 / 384) * M₄ * fftRadialStep N ^ 4 :=
  rfl

/-- Explicit `O(N^{-4})` scaling `(5 / 6144) M_4 / N^4` of the cubic spline interpolation error
(`\label{eq:numerical}`). -/
theorem cubicSplineErrorBound_eq (M₄ : ℝ) (N : ℕ) :
    cubicSplineErrorBound M₄ N = (5 / 6144) * M₄ / (N : ℝ) ^ 4 := by
  rw [cubicSplineErrorBound_apply, fftRadialStep_apply]
  ring

/-! ### 3. Fourier–Bessel Truncation Error and Boundary-Dependent Decay Bounds -/

/-- Truncation tail error `|∑_{j = N + 1}^∞ a_j J_q(k_{q, j} r)|` of an `N`-term
Fourier–Bessel expansion (`\label{sec:cardinal_error}`). -/
@[expose] def fourierBesselTailError (q N : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  |∑' j : ℕ, a (N + 1 + j) * Real.besselJ (q : ℝ) (Real.besselJNatZero q (N + 1 + j) * r)|

/-- Unapplied definition of `fourierBesselTailError`. -/
theorem fourierBesselTailError_def :
    fourierBesselTailError = fun (q N : ℕ) (a : ℕ → ℝ) (r : ℝ) ↦
      |∑' j : ℕ, a (N + 1 + j) * Real.besselJ (q : ℝ) (Real.besselJNatZero q (N + 1 + j) * r)| :=
  rfl

/-- Evaluation of `fourierBesselTailError`. -/
@[simp]
theorem fourierBesselTailError_apply (q N : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    fourierBesselTailError q N a r =
      |∑' j : ℕ, a (N + 1 + j) * Real.besselJ (q : ℝ) (Real.besselJNatZero q (N + 1 + j) * r)| :=
  rfl

/-- Global supremum `sup_{x ∈ ℝ} |J_0(x)| = 1` (`\label{sec:cardinal_error}`). -/
theorem sup_abs_besselJ_zero_eq_one :
    (⨆ x : ℝ, |Real.besselJ 0 x|) = 1 :=
  Real.iSup_abs_besselJ_zero_eq_one

/-- Order-`0` truncation error bound `E_T(0, N) ≤ ∑_{j = N + 1}^∞ |a_j|`
(`\label{sec:cardinal_error}`). -/
theorem fourierBesselTailError_zero_le {N : ℕ} {a : ℕ → ℝ}
    (ha : Summable fun j : ℕ ↦ |a (N + 1 + j)|) (r : ℝ) :
    fourierBesselTailError 0 N a r ≤ ∑' j : ℕ, |a (N + 1 + j)| := by
  rw [fourierBesselTailError_apply]
  have hle : ∀ j : ℕ,
      ‖a (N + 1 + j) * Real.besselJ ((0 : ℕ) : ℝ) (Real.besselJNatZero 0 (N + 1 + j) * r)‖ ≤
        |a (N + 1 + j)| := fun j ↦ by
    rw [Real.norm_eq_abs, abs_mul, Nat.cast_zero]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_besselJ_zero_le_one _)
  have hsum_norm : Summable fun j : ℕ ↦
      ‖a (N + 1 + j) * Real.besselJ ((0 : ℕ) : ℝ) (Real.besselJNatZero 0 (N + 1 + j) * r)‖ :=
    ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hle ha)

/-- Landau-type normalized Bessel peak constant `b_q = q^{1/3} sup_x |J_q(x)|`
(`\label{sec:cardinal_error}`). -/
@[expose] def besselPeakConst (q : ℕ) : ℝ :=
  (q : ℝ) ^ ((1 : ℝ) / 3) * |Real.besselJ (q : ℝ) (Real.besselJDerivNatZero q 0)|

/-- Unapplied definition of `besselPeakConst`. -/
theorem besselPeakConst_def :
    besselPeakConst = fun (q : ℕ) ↦
      (q : ℝ) ^ ((1 : ℝ) / 3) * |Real.besselJ (q : ℝ) (Real.besselJDerivNatZero q 0)| :=
  rfl

/-- Evaluation of `besselPeakConst`. -/
@[simp]
theorem besselPeakConst_apply (q : ℕ) :
    besselPeakConst q =
      (q : ℝ) ^ ((1 : ℝ) / 3) * |Real.besselJ (q : ℝ) (Real.besselJDerivNatZero q 0)| :=
  rfl

private lemma besselPeakConst_mul_rpow_neg_third {q : ℕ} (hq : 1 ≤ q) :
    besselPeakConst q * (q : ℝ) ^ (-(1 : ℝ) / 3) =
      |Real.besselJ (q : ℝ) (Real.besselJDerivNatZero q 0)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [besselPeakConst_apply]
  calc
    (q : ℝ) ^ ((1 : ℝ) / 3) * |Real.besselJ (q : ℝ) (Real.besselJDerivNatZero q 0)| *
        (q : ℝ) ^ (-(1 : ℝ) / 3) =
      |Real.besselJ (q : ℝ) (Real.besselJDerivNatZero q 0)| *
        ((q : ℝ) ^ ((1 : ℝ) / 3) * (q : ℝ) ^ (-(1 : ℝ) / 3)) := by ring
    _ = |Real.besselJ (q : ℝ) (Real.besselJDerivNatZero q 0)| *
        (q : ℝ) ^ ((1 : ℝ) / 3 + -(1 : ℝ) / 3) := by
      rw [← Real.rpow_add hq_pos]
    _ = |Real.besselJ (q : ℝ) (Real.besselJDerivNatZero q 0)| := by
      rw [show (1 : ℝ) / 3 + -(1 : ℝ) / 3 = 0 by ring, Real.rpow_zero, mul_one]

/-- Positive-order truncation error bound `E_T(q, N) ≤ b_q q^{-1/3} ∑_{j = N + 1}^∞ |a_j|`
for `1 ≤ q` (`\label{sec:cardinal_error}`). -/
theorem fourierBesselTailError_pos_le {q N : ℕ} (hq : 1 ≤ q) {a : ℕ → ℝ}
    (ha : Summable fun j : ℕ ↦ |a (N + 1 + j)|) (r : ℝ) :
    fourierBesselTailError q N a r ≤
      besselPeakConst q * (q : ℝ) ^ (-(1 : ℝ) / 3) * ∑' j : ℕ, |a (N + 1 + j)| := by
  rw [fourierBesselTailError_apply, besselPeakConst_mul_rpow_neg_third hq]
  set M : ℝ := |Real.besselJ (q : ℝ) (Real.besselJDerivNatZero q 0)|
  have hle : ∀ j : ℕ,
      ‖a (N + 1 + j) * Real.besselJ (q : ℝ) (Real.besselJNatZero q (N + 1 + j) * r)‖ ≤
        M * |a (N + 1 + j)| := fun j ↦ by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.abs_besselJ_le_abs_besselJ_first_deriv_zero hq _) (abs_nonneg _)
  have hsum_norm : Summable fun j : ℕ ↦
      ‖a (N + 1 + j) * Real.besselJ (q : ℝ) (Real.besselJNatZero q (N + 1 + j) * r)‖ :=
    (ha.mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hle (ha.mul_left M)).trans_eq (tsum_mul_left))

/-- Boundary vanishing condition `f(1) = f'(1) = ⋯ = f^{(p)}(1) = 0` at `r = 1`
(`\label{eq:p}`). -/
@[expose] def VanishesToOrderAtOne (p : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ m ≤ p, iteratedDeriv m f 1 = 0

/-- Unapplied definition of `VanishesToOrderAtOne`. -/
theorem VanishesToOrderAtOne_def :
    VanishesToOrderAtOne = fun (p : ℕ) (f : ℝ → ℝ) ↦ ∀ m ≤ p, iteratedDeriv m f 1 = 0 :=
  rfl

/-- Characterization of `VanishesToOrderAtOne`. -/
@[simp]
theorem VanishesToOrderAtOne_iff (p : ℕ) (f : ℝ → ℝ) :
    VanishesToOrderAtOne p f ↔ ∀ m ≤ p, iteratedDeriv m f 1 = 0 :=
  Iff.rfl

private lemma summable_and_tsum_rpow_tail_le {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    Summable (fun j : ℕ ↦ ((N + 1 + j : ℕ) : ℝ) ^ (-s - 1)) ∧
      (∑' j : ℕ, ((N + 1 + j : ℕ) : ℝ) ^ (-s - 1)) ≤ (1 / s) * (N : ℝ) ^ (-s) := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((m + 1 : ℕ) : ℝ) ^ (-s - 1) ≤ (1 / s) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hle_m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    let F : ℝ → ℝ := fun t ↦ -(1 / s) * t ^ (-s)
    have hderiv : ∀ x ∈ uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ), HasDerivAt F (x ^ (-s - 1)) x := by
      intro x hx
      rw [uIcc_of_le hle_m] at hx
      have hx_pos : 0 < x := hm_pos.trans_le hx.1
      refine ((Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).const_mul (-(1 / s))).congr_deriv ?_
      have hcoef : -(1 / s) * (-s) = 1 := by field_simp [hs.ne']
      rw [← mul_assoc, hcoef, one_mul]
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-s - 1)) (uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      rw [uIcc_of_le hle_m]
      exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hm_pos.trans_le hx.1).ne'
    have hint_eq : ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-s - 1) =
        (1 / s) * ((m : ℝ) ^ (-s) - ((m + 1 : ℕ) : ℝ) ^ (-s)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp only [F]
      ring
    have hmono : ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ) ^ (-s - 1) ≤
        ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-s - 1) := by
      refine intervalIntegral.integral_mono_on hle_m
        intervalIntegrable_const hcont.intervalIntegrable fun x hx ↦ ?_
      have hx_pos : 0 < x := hm_pos.trans_le hx.1
      have hexp_neg : -s - 1 < 0 := by linarith
      rcases hx.2.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (Real.rpow_lt_rpow_of_neg hx_pos hlt hexp_neg).le
    rw [intervalIntegral.integral_const, smul_eq_mul, hint_eq] at hmono
    have hlen : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hlen, one_mul] at hmono
    exact hmono
  have hpartial : ∀ K : ℕ,
      ∑ j ∈ Finset.range K, ((N + 1 + j : ℕ) : ℝ) ^ (-s - 1) ≤ (1 / s) * (N : ℝ) ^ (-s) := by
    intro K
    have hsum_le : ∑ j ∈ Finset.range K, ((N + 1 + j : ℕ) : ℝ) ^ (-s - 1) ≤
        ∑ j ∈ Finset.range K,
          (1 / s) * (((N + j : ℕ) : ℝ) ^ (-s) - ((N + (j + 1) : ℕ) : ℝ) ^ (-s)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have heq1 : N + 1 + j = (N + j) + 1 := by omega
      have heq2 : N + (j + 1) = (N + j) + 1 := by omega
      rw [heq1, heq2]
      exact hstep (N + j) (by omega)
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ ↦ ((N + k : ℕ) : ℝ) ^ (-s)) K,
      Nat.add_zero] at hsum_le
    have hnonneg : 0 ≤ ((N + K : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hs_nonneg : 0 ≤ 1 / s := by positivity
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hnonneg) hs_nonneg)
  have hnonneg_term : ∀ j : ℕ, 0 ≤ ((N + 1 + j : ℕ) : ℝ) ^ (-s - 1) := fun _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨summable_of_sum_range_le hnonneg_term hpartial,
    Real.tsum_le_of_sum_range_le hnonneg_term hpartial⟩

private lemma summable_and_tsum_abs_decay_le {N p : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C)
    {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, N + 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ (-(2 * (p : ℝ) + 5 / 2))) :
    Summable (fun j : ℕ ↦ |a (N + 1 + j)|) ∧
      (∑' j : ℕ, |a (N + 1 + j)|) ≤
        (C / (2 * (p : ℝ) + 3 / 2)) * (N : ℝ) ^ (-(2 * (p : ℝ) + 3 / 2)) := by
  set s : ℝ := 2 * (p : ℝ) + 3 / 2
  have hs : 0 < s := by positivity
  have hexp : -(2 * (p : ℝ) + 5 / 2) = -s - 1 := by dsimp only [s]; ring
  obtain ⟨hsumm_pow, htsum_pow⟩ := summable_and_tsum_rpow_tail_le hN hs
  have hle : ∀ j : ℕ, |a (N + 1 + j)| ≤ C * ((N + 1 + j : ℕ) : ℝ) ^ (-s - 1) := fun j ↦ by
    rw [← hexp]
    exact ha (N + 1 + j) (by omega)
  have hsumm_abs : Summable fun j : ℕ ↦ |a (N + 1 + j)| :=
    (hsumm_pow.mul_left C).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle
  refine ⟨hsumm_abs, ?_⟩
  calc
    (∑' j : ℕ, |a (N + 1 + j)|) ≤ ∑' j : ℕ, C * ((N + 1 + j : ℕ) : ℝ) ^ (-s - 1) :=
      hsumm_abs.tsum_le_tsum hle (hsumm_pow.mul_left C)
    _ = C * ∑' j : ℕ, ((N + 1 + j : ℕ) : ℝ) ^ (-s - 1) := tsum_mul_left
    _ ≤ C * ((1 / s) * (N : ℝ) ^ (-s)) := mul_le_mul_of_nonneg_left htsum_pow hC
    _ = (C / (2 * (p : ℝ) + 3 / 2)) * (N : ℝ) ^ (-(2 * (p : ℝ) + 3 / 2)) := by
      dsimp only [s]; ring

/-- Algebraic tail decay bound `E_T(0, N) ≤ (C / (2p + 3/2)) N^{-(2p + 3/2)}` for `q = 0`
(`\label{eq:total_error}`, `\label{eq:p}`). -/
theorem fourierBesselTailError_zero_decay_le {N p : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C)
    {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, N + 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ (-(2 * (p : ℝ) + 5 / 2))) (r : ℝ) :
    fourierBesselTailError 0 N a r ≤
      (C / (2 * (p : ℝ) + 3 / 2)) * (N : ℝ) ^ (-(2 * (p : ℝ) + 3 / 2)) := by
  obtain ⟨hsumm, htsum⟩ := summable_and_tsum_abs_decay_le hN hC ha
  exact (fourierBesselTailError_zero_le hsumm r).trans htsum

/-- Algebraic tail decay bound `E_T(q, N) ≤ b_q q^{-1/3} (C / (2p + 3/2)) N^{-(2p + 3/2)}`
for `1 ≤ q` (`\label{eq:total_error}`, `\label{eq:p}`). -/
theorem fourierBesselTailError_pos_decay_le {q N p : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {C : ℝ} (hC : 0 ≤ C) {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, N + 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ (-(2 * (p : ℝ) + 5 / 2))) (r : ℝ) :
    fourierBesselTailError q N a r ≤
      besselPeakConst q * (q : ℝ) ^ (-(1 : ℝ) / 3) *
        (C / (2 * (p : ℝ) + 3 / 2)) * (N : ℝ) ^ (-(2 * (p : ℝ) + 3 / 2)) := by
  obtain ⟨hsumm, htsum⟩ := summable_and_tsum_abs_decay_le hN hC ha
  have hpref_nonneg : 0 ≤ besselPeakConst q * (q : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [besselPeakConst_mul_rpow_neg_third hq]
    exact abs_nonneg _
  calc
    fourierBesselTailError q N a r ≤
        besselPeakConst q * (q : ℝ) ^ (-(1 : ℝ) / 3) * ∑' j : ℕ, |a (N + 1 + j)| :=
      fourierBesselTailError_pos_le hq hsumm r
    _ ≤ besselPeakConst q * (q : ℝ) ^ (-(1 : ℝ) / 3) *
        ((C / (2 * (p : ℝ) + 3 / 2)) * (N : ℝ) ^ (-(2 * (p : ℝ) + 3 / 2))) :=
      mul_le_mul_of_nonneg_left htsum hpref_nonneg
    _ = besselPeakConst q * (q : ℝ) ^ (-(1 : ℝ) / 3) *
        (C / (2 * (p : ℝ) + 3 / 2)) * (N : ℝ) ^ (-(2 * (p : ℝ) + 3 / 2)) := by ring

/-- Exponential tail decay bound `E_T(q, N) ≤ C e^{-c (N + 1)} / (1 - e^{-c})` (`p = ∞` case
of `\label{sec:cardinal_error}`). -/
theorem fourierBesselTailError_exp_decay_le (q N : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    {a : ℕ → ℝ} (ha : ∀ m : ℕ, N + 1 ≤ m → |a m| ≤ C * Real.exp (-c * (m : ℝ))) (r : ℝ) :
    fourierBesselTailError q N a r ≤
      C * Real.exp (-c * ((N + 1 : ℕ) : ℝ)) / (1 - Real.exp (-c)) := by
  rw [fourierBesselTailError_apply]
  set A : ℝ := C * Real.exp (-c * ((N + 1 : ℕ) : ℝ))
  set ρ : ℝ := Real.exp (-c)
  have hρ_nonneg : 0 ≤ ρ := Real.exp_nonneg _
  have hρ_lt_one : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hA_nonneg : 0 ≤ A := mul_nonneg hC (Real.exp_nonneg _)
  have hgeom : HasSum (fun j : ℕ ↦ A * ρ ^ j) (A * (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left A
  have hterm : ∀ j : ℕ,
      ‖a (N + 1 + j) * Real.besselJ (q : ℝ) (Real.besselJNatZero q (N + 1 + j) * r)‖ ≤
        A * ρ ^ j := fun j ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |a (N + 1 + j)| *
        |Real.besselJ (q : ℝ) (Real.besselJNatZero q (N + 1 + j) * r)| ≤ |a (N + 1 + j)| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_besselJ_natCast_le_one q _)
    have h2 : |a (N + 1 + j)| ≤ A * ρ ^ j := by
      refine (ha (N + 1 + j) (by omega)).trans_eq ?_
      dsimp only [A, ρ]
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    exact h1.trans h2
  have hsum_norm : Summable fun j : ℕ ↦
      ‖a (N + 1 + j) * Real.besselJ (q : ℝ) (Real.besselJNatZero q (N + 1 + j) * r)‖ :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm hgeom.summable).trans_eq
      (hgeom.tsum_eq.trans (div_eq_mul_inv A (1 - ρ)).symm))

/-! ### 4. Computational Complexity Bounds -/

/-- Operation count `4 N^2 log(2 N)` of the azimuthal FFTs across `2 N` radial samples
(`\label{sec:complexity}`). -/
@[expose] def fftOps (N : ℕ) : ℝ :=
  4 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ))

/-- Unapplied definition of `fftOps`. -/
theorem fftOps_def :
    fftOps = fun (N : ℕ) ↦ 4 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) :=
  rfl

/-- Evaluation of `fftOps`. -/
@[simp]
theorem fftOps_apply (N : ℕ) :
    fftOps N = 4 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) :=
  rfl

/-- Operation count `2 N^2` of cubic spline radial interpolation across `2 N + 1` angular modes
(`\label{sec:complexity}`). -/
@[expose] def splineInterpOps (N : ℕ) : ℕ :=
  2 * N ^ 2

/-- Unapplied definition of `splineInterpOps`. -/
theorem splineInterpOps_def :
    splineInterpOps = fun (N : ℕ) ↦ 2 * N ^ 2 :=
  rfl

/-- Evaluation of `splineInterpOps`. -/
@[simp]
theorem splineInterpOps_apply (N : ℕ) :
    splineInterpOps N = 2 * N ^ 2 :=
  rfl

/-- Operation count `2 N^3` of the dense `N × N` DHT matrix-vector multiplications
(`\label{sec:complexity}`). -/
@[expose] def dhtMatVecOps (N : ℕ) : ℕ :=
  2 * N ^ 3

/-- Unapplied definition of `dhtMatVecOps`. -/
theorem dhtMatVecOps_def :
    dhtMatVecOps = fun (N : ℕ) ↦ 2 * N ^ 3 :=
  rfl

/-- Evaluation of `dhtMatVecOps`. -/
@[simp]
theorem dhtMatVecOps_apply (N : ℕ) :
    dhtMatVecOps N = 2 * N ^ 3 :=
  rfl

/-- Operation count `2 N^3` of cardinal interpolation from `N` grid points to `2 N` radial points
across `O(N)` angular modes (`\label{sec:complexity}`). -/
@[expose] def cardinalInterpOps (N : ℕ) : ℕ :=
  2 * N ^ 3

/-- Unapplied definition of `cardinalInterpOps`. -/
theorem cardinalInterpOps_def :
    cardinalInterpOps = fun (N : ℕ) ↦ 2 * N ^ 3 :=
  rfl

/-- Evaluation of `cardinalInterpOps`. -/
@[simp]
theorem cardinalInterpOps_apply (N : ℕ) :
    cardinalInterpOps N = 2 * N ^ 3 :=
  rfl

/-- Total operation count `4 N^2 log(2 N) + 2 N^2 + 2 N^3` of the forward transform
(`\label{sec:complexity}`). -/
@[expose] def forwardTransformOps (N : ℕ) : ℝ :=
  fftOps N + splineInterpOps N + dhtMatVecOps N

/-- Unapplied definition of `forwardTransformOps`. -/
theorem forwardTransformOps_def :
    forwardTransformOps = fun (N : ℕ) ↦ fftOps N + splineInterpOps N + dhtMatVecOps N :=
  rfl

/-- Evaluation of `forwardTransformOps`. -/
@[simp]
theorem forwardTransformOps_apply (N : ℕ) :
    forwardTransformOps N = fftOps N + splineInterpOps N + dhtMatVecOps N :=
  rfl

/-- Total operation count `2 N^3 + 2 N^3 + 4 N^2 log(2 N)` of the backward transform
(`\label{sec:complexity}`). -/
@[expose] def backwardTransformOps (N : ℕ) : ℝ :=
  dhtMatVecOps N + cardinalInterpOps N + fftOps N

/-- Unapplied definition of `backwardTransformOps`. -/
theorem backwardTransformOps_def :
    backwardTransformOps = fun (N : ℕ) ↦ dhtMatVecOps N + cardinalInterpOps N + fftOps N :=
  rfl

/-- Evaluation of `backwardTransformOps`. -/
@[simp]
theorem backwardTransformOps_apply (N : ℕ) :
    backwardTransformOps N = dhtMatVecOps N + cardinalInterpOps N + fftOps N :=
  rfl

/-- Simplified polynomial-logarithmic expression for `backwardTransformOps`
(`\label{sec:complexity}`). -/
theorem backwardTransformOps_eq (N : ℕ) :
    backwardTransformOps N =
      4 * (N : ℝ) ^ 3 + 4 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) := by
  rw [backwardTransformOps_apply, dhtMatVecOps_apply, cardinalInterpOps_apply, fftOps_apply]
  push_cast
  ring

private lemma log_two_le_694_div_999 : Real.log 2 ≤ 694 / 999 := by
  have hpow : (2 : ℝ) ≤ ((1000 : ℝ) / 999) ^ (694 : ℕ) := by
    have hsplit : ((1000 : ℝ) / 999) ^ (694 : ℕ) =
        (((1000 : ℝ) / 999) ^ (32 : ℕ)) ^ (21 : ℕ) * ((1000 : ℝ) / 999) ^ (22 : ℕ) := by
      rw [← pow_mul, ← pow_add]
    rw [hsplit]
    norm_num
  have hlog : Real.log 2 ≤ Real.log (((1000 : ℝ) / 999) ^ (694 : ℕ)) :=
    Real.log_le_log zero_lt_two hpow
  rw [Real.log_pow] at hlog
  have h1 : Real.log ((1000 : ℝ) / 999) ≤ 1 / 999 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000 / 999)]
  push_cast at hlog
  linarith

private lemma log_three_div_two_le_406_div_999 : Real.log ((3 : ℝ) / 2) ≤ 406 / 999 := by
  have hpow : ((3 : ℝ) / 2) ≤ ((1000 : ℝ) / 999) ^ (406 : ℕ) := by
    have hsplit : ((1000 : ℝ) / 999) ^ (406 : ℕ) =
        (((1000 : ℝ) / 999) ^ (32 : ℕ)) ^ (12 : ℕ) * ((1000 : ℝ) / 999) ^ (22 : ℕ) := by
      rw [← pow_mul, ← pow_add]
    rw [hsplit]
    norm_num
  have hlog : Real.log ((3 : ℝ) / 2) ≤ Real.log (((1000 : ℝ) / 999) ^ (406 : ℕ)) :=
    Real.log_le_log (by norm_num) hpow
  rw [Real.log_pow] at hlog
  have h1 : Real.log ((1000 : ℝ) / 999) ≤ 1 / 999 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000 / 999)]
  push_cast at hlog
  linarith

private lemma log_five_div_four_le_quarter : Real.log ((5 : ℝ) / 4) ≤ 1 / 4 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]

/-- Sharp `O(N^3)` upper bound `forwardTransformOps N ≤ 4 N^3` for all `6 ≤ N`
(`\label{sec:complexity}`). -/
theorem forwardTransformOps_le {N : ℕ} (hN : 6 ≤ N) :
    forwardTransformOps N ≤ 4 * (N : ℝ) ^ 3 := by
  have hx : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have hlog12 : Real.log 12 ≤ 2488 / 999 := by
    have h12 : (12 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * ((3 : ℝ) / 2) := by norm_num
    rw [h12, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith [log_two_le_694_div_999, log_three_div_two_le_406_div_999]
  have hlog : Real.log (2 * (N : ℝ)) ≤ (N : ℝ) / 6 + 1489 / 999 := by
    have hprod : 2 * (N : ℝ) = 12 * ((N : ℝ) / 6) := by ring
    rw [hprod, Real.log_mul (by positivity) (by positivity)]
    have hsub : Real.log ((N : ℝ) / 6) ≤ (N : ℝ) / 6 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  calc
    forwardTransformOps N =
        4 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) + 2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) ^ 3 := by
      rw [forwardTransformOps_apply, fftOps_apply, splineInterpOps_apply, dhtMatVecOps_apply]
      push_cast
      ring
    _ ≤ 4 * (N : ℝ) ^ 2 * ((N : ℝ) / 6 + 1489 / 999) + 2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) ^ 3 := by
      gcongr
    _ = (8 / 3 : ℝ) * (N : ℝ) ^ 3 + (7954 / 999 : ℝ) * (N : ℝ) ^ 2 := by ring
    _ ≤ (8 / 3 : ℝ) * (N : ℝ) ^ 3 + (3977 / 2997 : ℝ) * (N : ℝ) ^ 3 := by nlinarith
    _ ≤ 4 * (N : ℝ) ^ 3 := by linarith

/-- Sharp `O(N^3)` upper bound `backwardTransformOps N ≤ 6 N^3` for all `5 ≤ N`
(`\label{sec:complexity}`). -/
theorem backwardTransformOps_le {N : ℕ} (hN : 5 ≤ N) :
    backwardTransformOps N ≤ 6 * (N : ℝ) ^ 3 := by
  have hx : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have hlog10 : Real.log 10 ≤ 9327 / 3996 := by
    have h10 : (10 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * ((5 : ℝ) / 4) := by norm_num
    rw [h10, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith [log_two_le_694_div_999, log_five_div_four_le_quarter]
  have hlog : Real.log (2 * (N : ℝ)) ≤ (N : ℝ) / 5 + 5331 / 3996 := by
    have hprod : 2 * (N : ℝ) = 10 * ((N : ℝ) / 5) := by ring
    rw [hprod, Real.log_mul (by positivity) (by positivity)]
    have hsub : Real.log ((N : ℝ) / 5) ≤ (N : ℝ) / 5 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  calc
    backwardTransformOps N =
        4 * (N : ℝ) ^ 3 + 4 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) := backwardTransformOps_eq N
    _ ≤ 4 * (N : ℝ) ^ 3 + 4 * (N : ℝ) ^ 2 * ((N : ℝ) / 5 + 5331 / 3996) := by gcongr
    _ = (24 / 5 : ℝ) * (N : ℝ) ^ 3 + (5331 / 999 : ℝ) * (N : ℝ) ^ 2 := by ring
    _ ≤ (24 / 5 : ℝ) * (N : ℝ) ^ 3 + (5331 / 4995 : ℝ) * (N : ℝ) ^ 3 := by nlinarith
    _ ≤ 6 * (N : ℝ) ^ 3 := by linarith

/-- Universal `O(N^3)` upper bound `forwardTransformOps N ≤ 12 N^3` for all `1 ≤ N`. -/
theorem forwardTransformOps_le_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    forwardTransformOps N ≤ 12 * (N : ℝ) ^ 3 := by
  have hx : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [forwardTransformOps_apply, fftOps_apply, splineInterpOps_apply, dhtMatVecOps_apply]
  push_cast
  have h1 : 4 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) ≤ 4 * (N : ℝ) ^ 2 * (2 * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  nlinarith

/-- Universal `O(N^3)` upper bound `backwardTransformOps N ≤ 12 N^3` for all `1 ≤ N`. -/
theorem backwardTransformOps_le_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    backwardTransformOps N ≤ 12 * (N : ℝ) ^ 3 := by
  have hx : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [backwardTransformOps_eq]
  have h1 : 4 * (N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) ≤ 4 * (N : ℝ) ^ 2 * (2 * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  nlinarith

/-! ### 5. Smooth Complex Fourier–Bessel Eigenmodes, Laplacian, and Spectral Propagator -/

/-- Globally smooth 2-D complex Fourier–Bessel eigenmode `Φ_{q, j}(z)` on `ℂ`, agreeing in polar
coordinates `z = r e^{i θ}` with `J_q(k_{q, j} r) e^{i q θ}` (`\label{sec:laplacian}`). -/
@[expose] def diskEigenmode (q : ℤ) (j : ℕ) (z : ℂ) : ℂ :=
  if 0 ≤ q then
    ((besselZeroAbs q j : ℂ) ^ q.natAbs) * (z ^ q.natAbs) *
      (Real.besselJRadial (q.natAbs : ℝ) (besselZeroAbs q j * ‖z‖) : ℂ)
  else
    ((-1 : ℂ) ^ q.natAbs) * ((besselZeroAbs q j : ℂ) ^ q.natAbs) *
      ((starRingEnd ℂ z) ^ q.natAbs) *
      (Real.besselJRadial (q.natAbs : ℝ) (besselZeroAbs q j * ‖z‖) : ℂ)

/-- Unapplied definition of `diskEigenmode`. -/
theorem diskEigenmode_def :
    diskEigenmode = fun (q : ℤ) (j : ℕ) (z : ℂ) ↦
      if 0 ≤ q then
        ((besselZeroAbs q j : ℂ) ^ q.natAbs) * (z ^ q.natAbs) *
          (Real.besselJRadial (q.natAbs : ℝ) (besselZeroAbs q j * ‖z‖) : ℂ)
      else
        ((-1 : ℂ) ^ q.natAbs) * ((besselZeroAbs q j : ℂ) ^ q.natAbs) *
          ((starRingEnd ℂ z) ^ q.natAbs) *
          (Real.besselJRadial (q.natAbs : ℝ) (besselZeroAbs q j * ‖z‖) : ℂ) :=
  rfl

/-- Evaluation of `diskEigenmode`. -/
@[simp]
theorem diskEigenmode_apply (q : ℤ) (j : ℕ) (z : ℂ) :
    diskEigenmode q j z =
      if 0 ≤ q then
        ((besselZeroAbs q j : ℂ) ^ q.natAbs) * (z ^ q.natAbs) *
          (Real.besselJRadial (q.natAbs : ℝ) (besselZeroAbs q j * ‖z‖) : ℂ)
      else
        ((-1 : ℂ) ^ q.natAbs) * ((besselZeroAbs q j : ℂ) ^ q.natAbs) *
          ((starRingEnd ℂ z) ^ q.natAbs) *
          (Real.besselJRadial (q.natAbs : ℝ) (besselZeroAbs q j * ‖z‖) : ℂ) :=
  rfl

private lemma norm_ofReal_mul_exp_I_mul {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma besselZero_pow_mul_rpow_mul_besselJRadial (n : ℕ) {k r : ℝ}
    (hk : 0 < k) (hr : 0 < r) :
    ((k : ℂ) ^ n) * ((r : ℂ) ^ n) * (Real.besselJRadial (n : ℝ) (k * r) : ℂ) =
      (Real.besselJ (n : ℝ) (k * r) : ℂ) := by
  have hkr : 0 < k * r := mul_pos hk hr
  rw [Real.besselJRadial_eq_rpow_neg_mul_besselJ (n : ℝ) hkr]
  push_cast
  have hreal : k ^ n * r ^ n * (k * r) ^ (-(n : ℝ)) = 1 := by
    calc
      k ^ n * r ^ n * (k * r) ^ (-(n : ℝ)) =
          (k * r) ^ (n : ℝ) * (k * r) ^ (-(n : ℝ)) := by
        rw [← mul_pow, Real.rpow_natCast]
      _ = (k * r) ^ ((n : ℝ) + -(n : ℝ)) := (Real.rpow_add hkr _ _).symm
      _ = 1 := by rw [add_neg_cancel, Real.rpow_zero]
  have hc : ((k : ℂ) ^ n) * ((r : ℂ) ^ n) * (((k * r) ^ (-(n : ℝ)) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hreal
  rw [← mul_assoc, hc, one_mul]

private lemma besselJ_intCast_zero_of_ne_zero {q : ℤ} (hq0 : q ≠ 0) :
    Real.besselJ (q : ℝ) 0 = 0 := by
  obtain ⟨n, rfl | rfl⟩ := q.eq_nat_or_neg
  · have hn : n ≠ 0 := Nat.cast_ne_zero.mp hq0
    simp [Real.besselJ_zero, hn]
  · have hn : n ≠ 0 := Nat.cast_ne_zero.mp (neg_ne_zero.mp hq0)
    rw [Real.besselJ_neg_int (n : ℤ) 0]
    simp [Real.besselJ_zero, hn]

/-- Polar-coordinate representation `diskEigenmode q j (r e^{i θ}) = J_q(k_{q, j} r) e^{i q θ}`
for `r ≥ 0` (`\label{sec:laplacian}`). -/
theorem diskEigenmode_polar (q : ℤ) (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    diskEigenmode q j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (Real.besselJ (q : ℝ) (besselZeroAbs q j * r) : ℂ) *
        Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · by_cases hq0 : q = 0
    · subst hq0
      simp [diskEigenmode_apply, Real.besselJRadial_zero]
    · have hnat_ne : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq0
      rw [diskEigenmode_apply]
      simp only [besselZeroAbs_apply, Real.besselJNatZero_zero, Complex.ofReal_zero,
        zero_pow hnat_ne, zero_mul, mul_zero, besselJ_intCast_zero_of_ne_zero hq0]
      split_ifs <;> simp
  · rcases hr.eq_or_lt with rfl | hr_pos
    · by_cases hq0 : q = 0
      · subst hq0
        simp [diskEigenmode_apply, Real.besselJRadial_zero]
      · have hnat_ne : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq0
        rw [diskEigenmode_apply]
        split_ifs <;> simp [zero_pow hnat_ne, besselJ_intCast_zero_of_ne_zero hq0]
    · set k : ℝ := besselZeroAbs q j
      have hk_pos : 0 < k := Real.besselJNatZero_pos q.natAbs (Nat.pos_of_ne_zero hj0)
      have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r :=
        norm_ofReal_mul_exp_I_mul hr_pos.le θ
      rw [diskEigenmode_apply, hnorm]
      split_ifs with hq
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
        simp only [Int.natAbs_natCast, Int.cast_natCast]
        rw [mul_pow, ← Complex.exp_nat_mul,
          show (n : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (n : ℂ) * (θ : ℂ) by ring]
        calc
          (k : ℂ) ^ n * ((r : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) *
              (Real.besselJRadial (n : ℝ) (k * r) : ℂ) =
            ((k : ℂ) ^ n * (r : ℂ) ^ n * (Real.besselJRadial (n : ℝ) (k * r) : ℂ)) *
              Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by ring
          _ = (Real.besselJ (n : ℝ) (k * r) : ℂ) *
              Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
            rw [besselZero_pow_mul_rpow_mul_besselJRadial n hk_pos hr_pos]
      · push Not at hq
        obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hq
        have hconj : starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
            (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal]
        rw [hconj, mul_pow, ← Complex.exp_nat_mul, Int.natAbs_negSucc,
          show ((n + 1 : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)) =
            Complex.I * ((-(n + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) by push_cast; ring]
        have hJ_neg : Real.besselJ ((-(n + 1 : ℕ) : ℤ) : ℝ) (k * r) =
            (-1 : ℝ) ^ (n + 1) * Real.besselJ ((n + 1 : ℕ) : ℝ) (k * r) := by
          have h := Real.besselJ_neg_int ((n + 1 : ℕ) : ℤ) (k * r)
          rw [zpow_natCast] at h
          exact h
        calc
          (-1 : ℂ) ^ (n + 1) * (k : ℂ) ^ (n + 1) *
              ((r : ℂ) ^ (n + 1) *
                Complex.exp (Complex.I * ((-(n + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ))) *
              (Real.besselJRadial ((n + 1 : ℕ) : ℝ) (k * r) : ℂ) =
            (-1 : ℂ) ^ (n + 1) *
              ((k : ℂ) ^ (n + 1) * (r : ℂ) ^ (n + 1) *
                (Real.besselJRadial ((n + 1 : ℕ) : ℝ) (k * r) : ℂ)) *
              Complex.exp (Complex.I * ((-(n + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) := by ring
          _ = (-1 : ℂ) ^ (n + 1) * (Real.besselJ ((n + 1 : ℕ) : ℝ) (k * r) : ℂ) *
              Complex.exp (Complex.I * ((-(n + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) := by
            rw [besselZero_pow_mul_rpow_mul_besselJRadial (n + 1) hk_pos hr_pos]
          _ = (Real.besselJ ((-(n + 1 : ℕ) : ℤ) : ℝ) (k * r) : ℂ) *
              Complex.exp (Complex.I * ((-(n + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) := by
            rw [hJ_neg]; push_cast; rfl

/-- Homogeneous Dirichlet boundary condition `diskEigenmode q j z = 0` on the unit circle `‖z‖ = 1`
for `1 ≤ j` (`\label{sec:laplacian}`). -/
theorem diskEigenmode_unit_circle (q : ℤ) {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : ‖z‖ = 1) :
    diskEigenmode q j z = 0 := by
  set n : ℕ := q.natAbs
  have hk_pos : 0 < Real.besselJNatZero n j := Real.besselJNatZero_pos n hj
  have hrad_zero : Real.besselJRadial (n : ℝ) (besselZeroAbs q j * ‖z‖) = 0 := by
    rw [hz, mul_one, besselZeroAbs_apply,
      Real.besselJRadial_eq_rpow_neg_mul_besselJ (n : ℝ) hk_pos,
      Real.besselJ_besselJNatZero n hj, mul_zero]
  rw [diskEigenmode_apply, hrad_zero, Complex.ofReal_zero]
  split_ifs <;> ring

private lemma besselJRadial_natCast_mul_norm_eq (n : ℕ) (k : ℝ) (z : ℂ) :
    Real.besselJRadial (n : ℝ) (k * ‖z‖) =
      (2 : ℝ) ^ (-(n : ℝ)) * Real.besselJReduced n (k ^ 2 * ‖z‖ ^ 2) := by
  rw [Real.besselJRadial_def, Real.besselJOrderReduced_natCast, mul_pow]

private lemma contDiff_besselJRadial_mul_norm (n : ℕ) (k : ℝ) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ Real.besselJRadial (n : ℝ) (k * ‖z‖)) := by
  rw [show (fun z : ℂ ↦ Real.besselJRadial (n : ℝ) (k * ‖z‖)) =
      fun z : ℂ ↦ (2 : ℝ) ^ (-(n : ℝ)) * Real.besselJReduced n (k ^ 2 * ‖z‖ ^ 2) from
    funext (besselJRadial_natCast_mul_norm_eq n k)]
  exact contDiff_const.mul
    ((Real.contDiff_besselJReduced n).comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- Global `C^∞` smoothness of `diskEigenmode q j` on `ℂ` (including across the origin `z = 0`). -/
@[fun_prop]
theorem contDiff_diskEigenmode (q : ℤ) (j : ℕ) :
    ContDiff ℝ ∞ (diskEigenmode q j) := by
  have hrad : ContDiff ℝ ∞
      (fun z : ℂ ↦ (Real.besselJRadial (q.natAbs : ℝ) (besselZeroAbs q j * ‖z‖) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_besselJRadial_mul_norm q.natAbs (besselZeroAbs q j))
  have hzpow : ContDiff ℝ ∞ (fun z : ℂ ↦ z ^ q.natAbs) :=
    (contDiff_id.pow q.natAbs : ContDiff ℂ ∞ _).restrict_scalars ℝ
  have hconjpow : ContDiff ℝ ∞ (fun z : ℂ ↦ (starRingEnd ℂ z) ^ q.natAbs) :=
    hzpow.comp Complex.conjCLE.toContinuousLinearMap.contDiff
  rw [diskEigenmode_def]
  dsimp only
  split_ifs
  · exact (contDiff_const.mul hzpow).mul hrad
  · exact ((contDiff_const.mul contDiff_const).mul hconjpow).mul hrad

private lemma laplacian_zpow (n : ℕ) (z : ℂ) :
    Δ (fun w : ℂ ↦ w ^ n) z = 0 := by
  have hcd : ContDiff ℝ ∞ (fun w : ℂ ↦ w ^ n) :=
    (contDiff_id.pow n : ContDiff ℂ ∞ _).restrict_scalars ℝ
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
    ((hcd.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) z)]
  have hf1 : ∀ w : ℂ, fderiv ℝ (fun u : ℂ ↦ u ^ n) w 1 = (n : ℂ) * w ^ (n - 1) := by
    intro w
    rw [((hasDerivAt_pow n w).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hfI : ∀ w : ℂ, fderiv ℝ (fun u : ℂ ↦ u ^ n) w Complex.I =
      (n : ℂ) * w ^ (n - 1) * Complex.I := by
    intro w
    rw [((hasDerivAt_pow n w).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [mul_comm]
  simp_rw [hf1, hfI]
  have hd2 : ∀ (c : ℂ) (v : ℂ),
      fderiv ℝ (fun w : ℂ ↦ c * w ^ (n - 1)) z v = c * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * v := by
    intro c v
    rw [(((hasDerivAt_pow (n - 1) z).const_mul c).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub]
    ring
  rw [hd2 ((n : ℂ)) 1,
    show (fun w : ℂ ↦ (n : ℂ) * w ^ (n - 1) * Complex.I) =
      fun w : ℂ ↦ ((n : ℂ) * Complex.I) * w ^ (n - 1) from funext fun _ ↦ by ring,
    hd2 ((n : ℂ) * Complex.I) Complex.I]
  calc
    (n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * 1 +
        (n : ℂ) * Complex.I * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * Complex.I =
      (n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * (1 + Complex.I * Complex.I) := by ring
    _ = 0 := by rw [Complex.I_mul_I, add_neg_cancel, mul_zero]

private lemma laplacian_conj_zpow (n : ℕ) (z : ℂ) :
    Δ (fun w : ℂ ↦ (starRingEnd ℂ w) ^ n) z = 0 := by
  let σ : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE
  have hcomp : (fun w : ℂ ↦ (starRingEnd ℂ w) ^ n) = (fun u : ℂ ↦ u ^ n) ∘ σ :=
    funext fun _ ↦ rfl
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply, laplacian_zpow]

private lemma fderiv_homog_of_scale {H : ℂ → ℂ} (hH : ContDiff ℝ ∞ H) (n : ℕ)
    (hscale : ∀ (t : ℝ) (w : ℂ), H (t • w) = (t ^ n) • H w) (z : ℂ) :
    fderiv ℝ H z z = (n : ℝ) • H z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ H (t • z)) (fderiv ℝ H z z) 1 :=
    (hH.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 1
      (by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const z) (one_smul ℝ z).symm
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ n) • H z) ((n : ℝ) • H z) 1 := by
    simpa using (hasDerivAt_pow n (1 : ℝ)).smul_const (H z)
  have heq : (fun t : ℝ ↦ H (t • z)) = fun t : ℝ ↦ (t ^ n) • H z :=
    funext fun t ↦ hscale t z
  exact h1.unique (heq ▸ h2)

private lemma laplacian_harmonic_mul_radial (n : ℕ) (k : ℝ) {H : ℂ → ℂ}
    (hH_cd : ContDiff ℝ ∞ H)
    (hH_harm : ∀ w : ℂ, Δ H w = 0)
    (hH_hom : ∀ w : ℂ, fderiv ℝ H w w = (n : ℝ) • H w) (z : ℂ) :
    Δ (fun w : ℂ ↦ H w * (Real.besselJRadial (n : ℝ) (k * ‖w‖) : ℂ)) z =
      -((k : ℂ) ^ 2) * (H z * (Real.besselJRadial (n : ℝ) (k * ‖z‖) : ℂ)) := by
  let ρ : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-(n : ℝ)) * Real.besselJReduced n (k ^ 2 * t)
  let R : ℂ → ℝ := fun w ↦ ρ (‖w‖ ^ 2)
  have hReq : ∀ w : ℂ, R w = Real.besselJRadial (n : ℝ) (k * ‖w‖) := fun w ↦
    (besselJRadial_natCast_mul_norm_eq n k w).symm
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    contDiff_const.mul ((Real.contDiff_besselJReduced n).comp (contDiff_const.mul contDiff_id))
  have hR_cd : ContDiff ℝ ∞ R := hρ_cd.comp (contDiff_norm_sq ℝ)
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  have hprod_eq : (fun w : ℂ ↦ H w * (Real.besselJRadial (n : ℝ) (k * ‖w‖) : ℂ)) =
      fun w : ℂ ↦ R w • H w :=
    funext fun w ↦ by rw [← hReq w, mul_comm, Complex.real_smul]
  rw [hprod_eq, (hR_cd.contDiffAt.of_le h2le).laplacian_fun_smul (hH_cd.contDiffAt.of_le h2le),
    hH_harm z, smul_zero, zero_add]
  have hΔR : Δ R z = 4 * ‖z‖ ^ 2 * deriv (deriv ρ) (‖z‖ ^ 2) + 4 * deriv ρ (‖z‖ ^ 2) := by
    have h0 := (hρ_cd.of_le h2le).laplacian_comp_norm_sq z
    rw [Complex.finrank_real_complex] at h0
    simpa [R] using by linear_combination h0
  have hgradR : gradient R z = (2 * deriv ρ (‖z‖ ^ 2)) • z := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((((hρ_cd.differentiable (by simp) (‖z‖ ^ 2)).hasDerivAt).comp_hasFDerivAt z
        (hasStrictFDerivAt_norm_sq z).hasFDerivAt).congr_fderiv ?_)).gradient
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hρ1 (t : ℝ) : deriv ρ t =
      (2 : ℝ) ^ (-(n : ℝ)) * k ^ 2 * deriv (Real.besselJReduced n) (k ^ 2 * t) := by
    have hd := ((Real.contDiff_besselJReduced n).differentiable (by simp) (k ^ 2 * t)).hasDerivAt
    have hcomp := hd.comp t (by simpa using (hasDerivAt_id' t).const_mul (k ^ 2))
    have hd0 := (hcomp.const_mul ((2 : ℝ) ^ (-(n : ℝ)))).deriv
    dsimp only [Function.comp_def] at hd0
    dsimp only [ρ]
    rw [hd0]
    ring
  have hρ2 : deriv (deriv ρ) (‖z‖ ^ 2) =
      (2 : ℝ) ^ (-(n : ℝ)) * k ^ 4 * deriv (deriv (Real.besselJReduced n)) (k ^ 2 * ‖z‖ ^ 2) := by
    rw [funext hρ1]
    have hd :=
      ((Real.analyticAt_besselJReduced n (k ^ 2 * ‖z‖ ^ 2)).deriv.differentiableAt).hasDerivAt
    have hcomp := hd.comp (‖z‖ ^ 2)
      (by simpa using (hasDerivAt_id' (‖z‖ ^ 2)).const_mul (k ^ 2))
    have hd0 := (hcomp.const_mul ((2 : ℝ) ^ (-(n : ℝ)) * k ^ 2)).deriv
    dsimp only [Function.comp_def] at hd0
    rw [hd0]
    ring
  have hode := Real.besselJReduced_ode n (k ^ 2 * ‖z‖ ^ 2)
  have hcoef : 4 * ‖z‖ ^ 2 * deriv (deriv ρ) (‖z‖ ^ 2) +
      4 * ((n : ℝ) + 1) * deriv ρ (‖z‖ ^ 2) = -(k ^ 2 * R z) := by
    rw [hρ2, hρ1]
    dsimp only [R, ρ]
    linear_combination (2 : ℝ) ^ (-(n : ℝ)) * k ^ 2 * hode
  rw [hΔR, hgradR, map_smul, hH_hom z, smul_smul, smul_smul, ← add_smul,
    show 2 * (2 * deriv ρ (‖z‖ ^ 2)) * (n : ℝ) +
      (4 * ‖z‖ ^ 2 * deriv (deriv ρ) (‖z‖ ^ 2) + 4 * deriv ρ (‖z‖ ^ 2)) =
      4 * ‖z‖ ^ 2 * deriv (deriv ρ) (‖z‖ ^ 2) +
        4 * ((n : ℝ) + 1) * deriv ρ (‖z‖ ^ 2) by ring,
    hcoef, Complex.real_smul, hReq z]
  push_cast
  ring

/-- Laplacian eigenfunction identity `Δ (diskEigenmode q j) z = -k_{q, j}^2 diskEigenmode q j z`
on `ℂ` (`\label{sec:laplacian}`). -/
theorem laplacian_diskEigenmode (q : ℤ) (j : ℕ) (z : ℂ) :
    Δ (diskEigenmode q j) z = -((besselZeroAbs q j : ℂ) ^ 2) * diskEigenmode q j z := by
  set n : ℕ := q.natAbs
  set k : ℝ := besselZeroAbs q j
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  rw [diskEigenmode_def]
  dsimp only
  split_ifs with hq
  · let H : ℂ → ℂ := fun w ↦ w ^ n
    have hH_cd : ContDiff ℝ ∞ H :=
      (contDiff_id.pow n : ContDiff ℂ ∞ _).restrict_scalars ℝ
    have hH_hom : ∀ w : ℂ, fderiv ℝ H w w = (n : ℝ) • H w :=
      fderiv_homog_of_scale hH_cd n fun t w ↦ by
        dsimp only [H]
        rw [Complex.real_smul, mul_pow, ← Complex.ofReal_pow, ← Complex.real_smul]
    have hprod_cd :
        ContDiff ℝ ∞ (fun w : ℂ ↦ H w * (Real.besselJRadial (n : ℝ) (k * ‖w‖) : ℂ)) :=
      hH_cd.mul (Complex.ofRealCLM.contDiff.comp (contDiff_besselJRadial_mul_norm n k))
    have hrewrite :
        (fun w : ℂ ↦ (k : ℂ) ^ n * w ^ n * (Real.besselJRadial (n : ℝ) (k * ‖w‖) : ℂ)) =
          ((k : ℂ) ^ n) • fun w : ℂ ↦ H w * (Real.besselJRadial (n : ℝ) (k * ‖w‖) : ℂ) :=
      funext fun w ↦ by simp [H, mul_assoc]
    rw [hrewrite, InnerProductSpace.laplacian_smul _ (hprod_cd.contDiffAt.of_le h2le),
      laplacian_harmonic_mul_radial n k hH_cd (laplacian_zpow n) hH_hom z]
    simp only [smul_eq_mul, H]
    ring
  · let H : ℂ → ℂ := fun w ↦ (starRingEnd ℂ w) ^ n
    have hH_cd : ContDiff ℝ ∞ H :=
      ((contDiff_id.pow n : ContDiff ℂ ∞ _).restrict_scalars ℝ).comp
        Complex.conjCLE.toContinuousLinearMap.contDiff
    have hH_hom : ∀ w : ℂ, fderiv ℝ H w w = (n : ℝ) • H w :=
      fderiv_homog_of_scale hH_cd n fun t w ↦ by
        dsimp only [H]
        rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_pow, ← Complex.ofReal_pow,
          ← Complex.real_smul]
    have hprod_cd :
        ContDiff ℝ ∞ (fun w : ℂ ↦ H w * (Real.besselJRadial (n : ℝ) (k * ‖w‖) : ℂ)) :=
      hH_cd.mul (Complex.ofRealCLM.contDiff.comp (contDiff_besselJRadial_mul_norm n k))
    have hrewrite :
        (fun w : ℂ ↦ (-1 : ℂ) ^ n * (k : ℂ) ^ n * (starRingEnd ℂ w) ^ n *
          (Real.besselJRadial (n : ℝ) (k * ‖w‖) : ℂ)) =
        ((-1 : ℂ) ^ n * (k : ℂ) ^ n) •
          fun w : ℂ ↦ H w * (Real.besselJRadial (n : ℝ) (k * ‖w‖) : ℂ) :=
      funext fun w ↦ by simp [H, mul_assoc]
    rw [hrewrite, InnerProductSpace.laplacian_smul _ (hprod_cd.contDiffAt.of_le h2le),
      laplacian_harmonic_mul_radial n k hH_cd (laplacian_conj_zpow n) hH_hom z]
    simp only [smul_eq_mul, H]
    ring

/-- Exact spectral time-stepping intermediate state
`ψ_int(z) = ∑_{q = -N}^N ∑_{j = 1}^N a_{q, j} e^{-c k_{q, j}^2 Δt} Φ_{q, j}(z)`
(`\label{eq:time_scheme}`). -/
@[expose] def psiInt (N : ℕ) (a : ℤ → ℕ → ℂ) (c dt : ℝ) (z : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    ∑ j ∈ Finset.Icc 1 N,
      a q j * Complex.exp (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (dt : ℂ))) *
        diskEigenmode q j z

/-- Unapplied definition of `psiInt`. -/
theorem psiInt_def :
    psiInt = fun (N : ℕ) (a : ℤ → ℕ → ℂ) (c dt : ℝ) (z : ℂ) ↦
      ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          a q j * Complex.exp (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (dt : ℂ))) *
            diskEigenmode q j z :=
  rfl

/-- Evaluation of `psiInt`. -/
@[simp]
theorem psiInt_apply (N : ℕ) (a : ℤ → ℕ → ℂ) (c dt : ℝ) (z : ℂ) :
    psiInt N a c dt z =
      ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          a q j * Complex.exp (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (dt : ℂ))) *
            diskEigenmode q j z :=
  rfl

/-- Homogeneous Dirichlet boundary condition `psiInt N a c dt z = 0` on the unit circle `‖z‖ = 1`
(`\label{sec:laplacian}`). -/
theorem psiInt_unit_circle (N : ℕ) (a : ℤ → ℕ → ℂ) (c dt : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    psiInt N a c dt z = 0 := by
  rw [psiInt_apply]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  rw [diskEigenmode_unit_circle q (Finset.mem_Icc.mp hj).1 hz, mul_zero]

private lemma contDiff_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Global `C^∞` smoothness of `psiInt N a c dt` on `ℂ`. -/
@[fun_prop]
theorem contDiff_psiInt (N : ℕ) (a : ℤ → ℕ → ℂ) (c dt : ℝ) :
    ContDiff ℝ ∞ (psiInt N a c dt) := by
  rw [psiInt_def]
  refine contDiff_finset_sum_complex _ _ fun q _ ↦ contDiff_finset_sum_complex _ _ fun j _ ↦ ?_
  exact contDiff_const.mul (contDiff_diskEigenmode q j)

private lemma laplacian_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (z : ℂ) :
    Δ (fun w : ℂ ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, Δ (f i) z := by
  classical
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun InnerProductSpace.laplacian_const z
  | @insert i s hi ih =>
    have hrew : (fun w : ℂ ↦ ∑ k ∈ insert i s, f k w) = f i + fun w : ℂ ↦ ∑ k ∈ s, f k w :=
      funext fun w ↦ Finset.sum_insert hi
    have hsum_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ ∑ k ∈ s, f k w) :=
      contDiff_finset_sum_complex s f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [hrew, (hf i (Finset.mem_insert_self i s)).contDiffAt.of_le h2le |>.laplacian_add
      (hsum_cd.contDiffAt.of_le h2le), ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk),
      Finset.sum_insert hi]

/-- Exact Laplacian action on `psiInt N a c dt` (`\label{sec:laplacian}`). -/
theorem laplacian_psiInt (N : ℕ) (a : ℤ → ℕ → ℂ) (c dt : ℝ) (z : ℂ) :
    Δ (psiInt N a c dt) z =
      ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          a q j * Complex.exp (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (dt : ℂ))) *
            (-((besselZeroAbs q j : ℂ) ^ 2) * diskEigenmode q j z) := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  rw [psiInt_def, laplacian_finset_sum_complex _ _
    (fun q _ ↦ contDiff_finset_sum_complex _ _ fun j _ ↦
      contDiff_const.mul (contDiff_diskEigenmode q j)) z]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [laplacian_finset_sum_complex _ _
    (fun j _ ↦ contDiff_const.mul (contDiff_diskEigenmode q j)) z]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : (fun w : ℂ ↦
        a q j * Complex.exp (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (dt : ℂ))) *
          diskEigenmode q j w) =
      (a q j * Complex.exp (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (dt : ℂ)))) •
        diskEigenmode q j :=
    funext fun w ↦ rfl
  rw [hsmul,
    InnerProductSpace.laplacian_smul _ ((contDiff_diskEigenmode q j).contDiffAt.of_le h2le),
    laplacian_diskEigenmode]
  rfl

private lemma hasDerivAt_finset_sum_real_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (f' : ι → ℂ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u : ℝ ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℂ)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Exact spectral time-evolution identity `∂_t ψ_int = c Δ ψ_int` (`\label{eq:time_scheme}`). -/
theorem hasDerivAt_psiInt_eq_laplacian (N : ℕ) (a : ℤ → ℕ → ℂ) (c dt : ℝ) (z : ℂ) :
    HasDerivAt (fun t ↦ psiInt N a c t z) ((c : ℂ) * Δ (psiInt N a c dt) z) dt := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          a q j * Complex.exp (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (t : ℂ))) *
            diskEigenmode q j z)
      (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          a q j *
            (Complex.exp (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (dt : ℂ))) *
              (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2)))) *
            diskEigenmode q j z) dt := by
    refine hasDerivAt_finset_sum_real_complex _ _ _ dt fun q _ ↦ ?_
    refine hasDerivAt_finset_sum_real_complex _ _ _ dt fun j _ ↦ ?_
    have hlin : HasDerivAt
        (fun t : ℝ ↦ -((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (t : ℂ)))
        (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2))) dt := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 dt := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul ((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2))).neg
      convert h2 using 1
      ring
    exact ((Complex.hasDerivAt_exp _).comp dt hlin).const_mul (a q j) |>.mul_const
      (diskEigenmode q j z)
  have hrew : (fun t : ℝ ↦ psiInt N a c t z) =
      fun t : ℝ ↦ ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          a q j * Complex.exp (-((c : ℂ) * ((besselZeroAbs q j : ℂ) ^ 2) * (t : ℂ))) *
            diskEigenmode q j z :=
    funext fun t ↦ psiInt_apply N a c t z
  rw [hrew]
  refine hsum.congr_deriv ?_
  rw [laplacian_psiInt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end Papers.arxiv_2210_09736

end
