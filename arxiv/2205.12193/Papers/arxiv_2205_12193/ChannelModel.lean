module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Bounds for Optical WDM Channels with Peak Power
   Constraints", arXiv:2205.12193 (v1), https://arxiv.org/abs/2205.12193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Probability.Distributions.ComplexGaussianFading
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Optical WDM Interference Channel Model and Operational Capacity Region

This module formalizes the discrete-time multi-user wavelength-division multiplexing (WDM) optical
fiber interference channel model, circularly symmetric complex Gaussian amplifier noise, per-user
peak-power block codes, operational capacity region, single-user capacity, and closed-form capacity
bound expressions under standard Lean axioms.

## Main declarations

- **First-order perturbative WDM fiber model and pulse-collision overlap coefficients**:
  `perturbativeCoeff`, `perturbativeCoeff_diag_eq_ofReal`, `im_perturbativeCoeff_diag_zero`,
  `re_perturbativeCoeff_diag_nonneg`, `xpmCouplingFromFiber`, `xpmCouplingFromFiber_uniformSign`,
  `fullPerturbativeNLI`, `fullPerturbativeOutput`.
- **Finite-memory cross-phase modulation (XPM) approximation and peak power constraints**:
  `zeroPadWord`, `IsPeakPowerBounded`, `isPeakPowerBounded_iff_sup'`, `xpmPhase`, `maxXPMPhaseSum`,
  `xpmPhase_eq_maxXPMPhaseSum_of_interior`, `sq_xpmPhase_le_sq_maxXPMPhaseSum`, `xpmGain`,
  `norm_sq_xpmGain`, `wdmApproxOutput`, `fullPerturbativeOutput_eq_wdmApproxOutput`.
- **Circularly symmetric complex Gaussian noise (`InformationTheory.complexGaussian1D`) and WDM
  channel transition law**:
  `norm_sq_eq_re_sq_add_im_sq`, `complexGaussian1D_map_add_left`,
  `complexGaussian1D_zero_eq_withDensity`, `wdmNoiseMeasure`, `wdmChannelLaw`,
  `map_wdmApproxOutput_wdmNoiseMeasure`.
- **Multi-user peak-power block codes, operational capacity region, and closed-form bounds**:
  `WDMBlockCode`, `uniformFinMeasure`, `wdmMsgMeasure`, `wdmCodeSampleMeasure`,
  `wdmCodeUserOutput`, `jointAvgError`, `userAvgError`, `userAvgError_le_jointAvgError`,
  `jointAvgError_eq_userAvgError_of_other_eq_one`, `IsAchievableWDMRateTuple`,
  `isAchievableWDMRateTuple_zero`, `capacityRegion`, `singleUserCapacity`,
  `wdmCapacityLowerBound`, `wdmCapacityUpperBound`,
  `wdmCapacityLowerBound_le_wdmCapacityUpperBound`.

## Source correspondence

In `SPPCom_2pages.tex` (Section 2) and
`fig_channel_model.tikz`:
-  (`fig_channel_model.tikz`): `WDMBlockCode`, `wdmChannelLaw`,
  `wdmCodeSampleMeasure`, `wdmCodeUserOutput`.
- : `perturbativeCoeff`, `fullPerturbativeNLI`, `fullPerturbativeOutput`,
  `IsPeakPowerBounded`.
- : `xpmCouplingFromFiber`, `zeroPadWord`, `xpmPhase`, `maxXPMPhaseSum`,
  `xpmGain`, `wdmApproxOutput`, `fullPerturbativeOutput_eq_wdmApproxOutput`.
-  and : `IsAchievableWDMRateTuple`, `capacityRegion`,
  `singleUserCapacity`, `wdmCapacityLowerBound`, `wdmCapacityUpperBound`.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_12193

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### First-order perturbative WDM fiber model and XPM overlap coefficients -/

section PerturbativeModel

/-- First-order regular perturbative four-pulse overlap coefficient for a fiber span of length `L`,
attenuation `α`, symbol period `T`, and dispersed pulse waveforms `g k z τ`. -/
def perturbativeCoeff {K : ℕ} (L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ) (k w : Fin K) (l m t : ℤ) : ℂ :=
  ((2 : ℝ) : ℂ) * ∫ z in Set.Icc 0 L, ((Real.exp (-α * z) : ℝ) : ℂ) *
    ∫ τ : ℝ, starRingEnd ℂ (g k z τ) * g k z (τ + (t : ℝ) * T) *
      g w z (τ + (l : ℝ) * T) * starRingEnd ℂ (g w z (τ + (m : ℝ) * T))
theorem perturbativeCoeff_def {K : ℕ} (L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ)
    (k w : Fin K) (l m t : ℤ) :
    perturbativeCoeff L α T g k w l m t =
      ((2 : ℝ) : ℂ) * ∫ z in Set.Icc 0 L, ((Real.exp (-α * z) : ℝ) : ℂ) *
        ∫ τ : ℝ, starRingEnd ℂ (g k z τ) * g k z (τ + (t : ℝ) * T) *
          g w z (τ + (l : ℝ) * T) * starRingEnd ℂ (g w z (τ + (m : ℝ) * T)) := by rfl

/-- Along the XPM diagonal `l = m` and `t = 0`, `perturbativeCoeff` is the complex coercion of a
real intensity-overlap integral. -/
theorem perturbativeCoeff_diag_eq_ofReal {K : ℕ} (L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ)
    (k w : Fin K) (m : ℤ) :
    perturbativeCoeff L α T g k w m m 0 =
      (((2 : ℝ) * ∫ z in Set.Icc 0 L, Real.exp (-α * z) *
        ∫ τ : ℝ, ‖g k z τ‖ ^ 2 * ‖g w z (τ + (m : ℝ) * T)‖ ^ 2 : ℝ) : ℂ) := by
  have hpt (z τ : ℝ) : starRingEnd ℂ (g k z τ) * g k z (τ + ((0 : ℤ) : ℝ) * T) *
      g w z (τ + (m : ℝ) * T) * starRingEnd ℂ (g w z (τ + (m : ℝ) * T)) =
      ((‖g k z τ‖ ^ 2 * ‖g w z (τ + (m : ℝ) * T)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Int.cast_zero, zero_mul, add_zero]
    calc starRingEnd ℂ (g k z τ) * g k z τ * g w z (τ + (m : ℝ) * T) *
          starRingEnd ℂ (g w z (τ + (m : ℝ) * T))
      _ = (starRingEnd ℂ (g k z τ) * g k z τ) *
            (g w z (τ + (m : ℝ) * T) * starRingEnd ℂ (g w z (τ + (m : ℝ) * T))) := by ring
      _ = (‖g k z τ‖ : ℂ) ^ 2 * (‖g w z (τ + (m : ℝ) * T)‖ : ℂ) ^ 2 := by
          rw [Complex.conj_mul', Complex.mul_conj']
      _ = ((‖g k z τ‖ ^ 2 * ‖g w z (τ + (m : ℝ) * T)‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  simp_rw [perturbativeCoeff_def, hpt, integral_complex_ofReal, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, ← Complex.ofReal_mul]

@[simp, grind =] theorem im_perturbativeCoeff_diag_zero {K : ℕ} (L α T : ℝ)
    (g : Fin K → ℝ → ℝ → ℂ) (k w : Fin K) (m : ℤ) :
    (perturbativeCoeff L α T g k w m m 0).im = 0 := by
  rw [perturbativeCoeff_diag_eq_ofReal, Complex.ofReal_im]

/-- The real part of `perturbativeCoeff L α T g k w m m 0` is nonnegative for all waveforms. -/
theorem re_perturbativeCoeff_diag_nonneg {K : ℕ} (L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ)
    (k w : Fin K) (m : ℤ) : 0 ≤ (perturbativeCoeff L α T g k w m m 0).re := by
  rw [perturbativeCoeff_diag_eq_ofReal, Complex.ofReal_re]
  refine mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ ?_)
  exact mul_nonneg (Real.exp_nonneg _)
    (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Real cross-phase modulation coupling coefficient from nonlinearity `γ` and waveforms `g`. -/
def xpmCouplingFromFiber {K : ℕ} (γ L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ) (k w : Fin K) (m : ℤ) : ℝ :=
  γ * (perturbativeCoeff L α T g k w m m 0).re
theorem xpmCouplingFromFiber_def {K : ℕ} (γ L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ)
    (k w : Fin K) (m : ℤ) :
    xpmCouplingFromFiber γ L α T g k w m = γ * (perturbativeCoeff L α T g k w m m 0).re := by rfl
theorem xpmCouplingFromFiber_nonneg {K : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (L α T : ℝ)
    (g : Fin K → ℝ → ℝ → ℂ) (k w : Fin K) (m : ℤ) : 0 ≤ xpmCouplingFromFiber γ L α T g k w m :=
  mul_nonneg hγ (re_perturbativeCoeff_diag_nonneg L α T g k w m)
theorem xpmCouplingFromFiber_nonpos {K : ℕ} {γ : ℝ} (hγ : γ ≤ 0) (L α T : ℝ)
    (g : Fin K → ℝ → ℝ → ℂ) (k w : Fin K) (m : ℤ) : xpmCouplingFromFiber γ L α T g k w m ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg hγ (re_perturbativeCoeff_diag_nonneg L α T g k w m)

/-- All fiber-derived XPM coupling coefficients share a uniform sign determined by `γ`. -/
theorem xpmCouplingFromFiber_uniformSign {K : ℕ} (γ L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ) :
    (∀ k w : Fin K, ∀ m : ℤ, 0 ≤ xpmCouplingFromFiber γ L α T g k w m) ∨
      (∀ k w : Fin K, ∀ m : ℤ, xpmCouplingFromFiber γ L α T g k w m ≤ 0) :=
  (le_total 0 γ).imp (fun hγ k w m ↦ xpmCouplingFromFiber_nonneg hγ L α T g k w m)
    (fun hγ k w m ↦ xpmCouplingFromFiber_nonpos hγ L α T g k w m)

/-- Full first-order perturbative inter-channel nonlinear interference (NLI) term for user `k`. -/
def fullPerturbativeNLI {K : ℕ} (γ : ℝ) (S : Fin K → Fin K → ℤ → ℤ → ℤ → ℂ)
    (x : Fin K → ℤ → ℂ) (k : Fin K) (i : ℤ) : ℂ :=
  Complex.I * (γ : ℂ) * ∑' t : ℤ, x k (i - t) *
    ∑' l : ℤ, ∑' m : ℤ, ∑ w ∈ Finset.univ.erase k,
      S k w l m t * x w (i - l) * starRingEnd ℂ (x w (i - m))
theorem fullPerturbativeNLI_def {K : ℕ} (γ : ℝ) (S : Fin K → Fin K → ℤ → ℤ → ℤ → ℂ)
    (x : Fin K → ℤ → ℂ) (k : Fin K) (i : ℤ) :
    fullPerturbativeNLI γ S x k i = Complex.I * (γ : ℂ) * ∑' t : ℤ, x k (i - t) *
      ∑' l : ℤ, ∑' m : ℤ, ∑ w ∈ Finset.univ.erase k,
        S k w l m t * x w (i - l) * starRingEnd ℂ (x w (i - m)) := by rfl

/-- Full first-order perturbative discrete-time WDM channel output for user `k` at time `i : ℤ`. -/
def fullPerturbativeOutput {K : ℕ} (γ : ℝ) (S : Fin K → Fin K → ℤ → ℤ → ℤ → ℂ)
    (x η : Fin K → ℤ → ℂ) (k : Fin K) (i : ℤ) : ℂ :=
  x k i + η k i + fullPerturbativeNLI γ S x k i
theorem fullPerturbativeOutput_def {K : ℕ} (γ : ℝ) (S : Fin K → Fin K → ℤ → ℤ → ℤ → ℂ)
    (x η : Fin K → ℤ → ℂ) (k : Fin K) (i : ℤ) :
    fullPerturbativeOutput γ S x η k i = x k i + η k i + fullPerturbativeNLI γ S x k i := by rfl

end PerturbativeModel

/-! ### Truncated finite-memory XPM model and peak power constraints -/

section TruncatedXPM

/-- Zero-padded extension of a length-`n` complex block codeword `u : Fin n → ℂ` to `ℤ`. -/
def zeroPadWord {n : ℕ} (u : Fin n → ℂ) (t : ℤ) : ℂ :=
  if h : 0 ≤ t ∧ t < (n : ℤ) then u ⟨t.toNat, by omega⟩ else 0
theorem zeroPadWord_def {n : ℕ} (u : Fin n → ℂ) (t : ℤ) :
    zeroPadWord u t = if h : 0 ≤ t ∧ t < (n : ℤ) then u ⟨t.toNat, by omega⟩ else 0 := by rfl
@[simp, grind =] theorem zeroPadWord_natCast {n : ℕ} (u : Fin n → ℂ) (i : Fin n) :
    zeroPadWord u (i : ℤ) = u i := by
  have hb : 0 ≤ ((i : ℕ) : ℤ) ∧ ((i : ℕ) : ℤ) < (n : ℤ) :=
    ⟨Int.natCast_nonneg i.1, by exact_mod_cast i.2⟩
  rw [zeroPadWord_def, dite_eq_left_of_eq_true (eq_true hb)]
  exact congrArg u (Fin.ext (Int.toNat_natCast i.1))
theorem zeroPadWord_of_lt_zero {n : ℕ} (u : Fin n → ℂ) {t : ℤ} (ht : t < 0) :
    zeroPadWord u t = 0 := by rw [zeroPadWord_def]; split_ifs with h <;> [omega; rfl]
theorem zeroPadWord_of_ge {n : ℕ} (u : Fin n → ℂ) {t : ℤ} (ht : (n : ℤ) ≤ t) :
    zeroPadWord u t = 0 := by rw [zeroPadWord_def]; split_ifs with h <;> [omega; rfl]
theorem norm_sq_zeroPadWord_le {n : ℕ} {u : Fin n → ℂ} {P : ℝ}
    (hP : 0 ≤ P) (hu : ∀ i : Fin n, ‖u i‖ ^ 2 ≤ P) (t : ℤ) : ‖zeroPadWord u t‖ ^ 2 ≤ P := by
  rw [zeroPadWord_def]; split_ifs with h
  · exact hu _
  · simpa using hP

/-- Per-user symbolwise peak power constraint `‖x k i‖ ^ 2 ≤ P k` across all users and times. -/
def IsPeakPowerBounded {K n : ℕ} (P : Fin K → ℝ) (x : Fin K → Fin n → ℂ) : Prop :=
  ∀ k : Fin K, ∀ i : Fin n, ‖x k i‖ ^ 2 ≤ P k
theorem isPeakPowerBounded_def {K n : ℕ} (P : Fin K → ℝ) (x : Fin K → Fin n → ℂ) :
    IsPeakPowerBounded P x ↔ ∀ k : Fin K, ∀ i : Fin n, ‖x k i‖ ^ 2 ≤ P k := by rfl
@[simp, grind =] theorem isPeakPowerBounded_iff {K n : ℕ} {P : Fin K → ℝ}
    {x : Fin K → Fin n → ℂ} :
    IsPeakPowerBounded P x ↔ ∀ k : Fin K, ∀ i : Fin n, ‖x k i‖ ^ 2 ≤ P k := by rfl
theorem isPeakPowerBounded_iff_sup' {K n : ℕ} (hn : 1 ≤ n) (P : Fin K → ℝ)
    (x : Fin K → Fin n → ℂ) :
    IsPeakPowerBounded P x ↔ ∀ k : Fin K,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i : Fin n ↦ ‖x k i‖ ^ 2) ≤ P k := by simp [Finset.sup'_le_iff]

/-- Aggregate cross-phase modulation rotation term experienced by user `k` at symbol `i`. -/
def xpmPhase {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) : ℝ :=
  ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    ∑ w ∈ Finset.univ.erase k, c k w m * ‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2
theorem xpmPhase_def {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) :
    xpmPhase M c x k i = ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ w ∈ Finset.univ.erase k, c k w m * ‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 := by rfl

/-- Extremal XPM phase sum when every interferer `w ≠ k` transmits at peak power `P w`. -/
def maxXPMPhaseSum {K : ℕ} (P : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : ℝ :=
  ∑ w ∈ Finset.univ.erase k, P w * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m
theorem maxXPMPhaseSum_def {K : ℕ} (P : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    maxXPMPhaseSum P M c k =
      ∑ w ∈ Finset.univ.erase k, P w * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m := by rfl

/-- At interior indices `M ≤ i < n - M`, constant-modulus interferers of power `P w` yield
`xpmPhase M c x k i = maxXPMPhaseSum P M c k`. -/
theorem xpmPhase_eq_maxXPMPhaseSum_of_interior {K n : ℕ} {P : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} {x : Fin K → Fin n → ℂ} {k : Fin K} {i : Fin n}
    (hlo : M ≤ i.1) (hhi : i.1 + M < n)
    (hx : ∀ w : Fin K, w ≠ k → ∀ j : Fin n, ‖x w j‖ ^ 2 = P w) :
    xpmPhase M c x k i = maxXPMPhaseSum P M c k := by
  rw [xpmPhase_def, maxXPMPhaseSum_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hbounds : 0 ≤ (i : ℤ) - m ∧ (i : ℤ) - m < (n : ℤ) := by omega
  rw [zeroPadWord_def, dite_eq_left_of_eq_true (eq_true hbounds),
    hx w (Finset.ne_of_mem_erase hw), mul_comm]

/-- Under `IsPeakPowerBounded P x`, `0 ≤ P w`, and uniformly signed XPM couplings `c k w m` on
`[-M, M]`, `(xpmPhase M c x k i) ^ 2 ≤ (maxXPMPhaseSum P M c k) ^ 2`. -/
theorem sq_xpmPhase_le_sq_maxXPMPhaseSum {K n : ℕ} {P : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} {x : Fin K → Fin n → ℂ}
    (hx : IsPeakPowerBounded P x) (hP : ∀ w : Fin K, 0 ≤ P w) (k : Fin K)
    (hc : (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), 0 ≤ c k w m) ∨
      (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≤ 0))
    (i : Fin n) : (xpmPhase M c x k i) ^ 2 ≤ (maxXPMPhaseSum P M c k) ^ 2 := by
  have hphase : xpmPhase M c x k i = ∑ w ∈ Finset.univ.erase k, ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      c k w m * ‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 := by rw [xpmPhase_def, Finset.sum_comm]
  have hmax : maxXPMPhaseSum P M c k = ∑ w ∈ Finset.univ.erase k, ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      c k w m * P w := by
    rw [maxXPMPhaseSum_def]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rcases hc with hc_pos | hc_neg
  · have h0 : 0 ≤ xpmPhase M c x k i := by
      rw [hphase]; exact Finset.sum_nonneg fun w hw ↦ Finset.sum_nonneg fun m hm ↦
        mul_nonneg (hc_pos w (Finset.ne_of_mem_erase hw) m hm) (sq_nonneg _)
    have hle : xpmPhase M c x k i ≤ maxXPMPhaseSum P M c k := by
      rw [hphase, hmax]; exact Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun m hm ↦
        mul_le_mul_of_nonneg_left (norm_sq_zeroPadWord_le (hP w) (hx w) ((i : ℤ) - m))
          (hc_pos w (Finset.ne_of_mem_erase hw) m hm)
    nlinarith
  · have h0 : xpmPhase M c x k i ≤ 0 := by
      rw [hphase]; exact Finset.sum_nonpos fun w hw ↦ Finset.sum_nonpos fun m hm ↦
        mul_nonpos_of_nonpos_of_nonneg (hc_neg w (Finset.ne_of_mem_erase hw) m hm) (sq_nonneg _)
    have hge : maxXPMPhaseSum P M c k ≤ xpmPhase M c x k i := by
      rw [hphase, hmax]; exact Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun m hm ↦
        mul_le_mul_of_nonpos_left (norm_sq_zeroPadWord_le (hP w) (hx w) ((i : ℤ) - m))
          (hc_neg w (Finset.ne_of_mem_erase hw) m hm)
    nlinarith

/-- Multiplicative XPM gain `1 + I * xpmPhase M c x k i` acting on user `k`'s symbol at `i`. -/
def xpmGain {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) : ℂ :=
  1 + Complex.I * (xpmPhase M c x k i : ℂ)
theorem xpmGain_def {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) :
    xpmGain M c x k i = 1 + Complex.I * (xpmPhase M c x k i : ℂ) := by rfl
@[simp, grind =] theorem re_xpmGain {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) : (xpmGain M c x k i).re = 1 := by
  simp [xpmGain]
@[simp, grind =] theorem im_xpmGain {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) :
    (xpmGain M c x k i).im = xpmPhase M c x k i := by simp [xpmGain]
@[simp, grind =] theorem norm_sq_xpmGain {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) :
    ‖xpmGain M c x k i‖ ^ 2 = 1 + (xpmPhase M c x k i) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re_xpmGain, im_xpmGain]; ring
theorem xpmGain_ne_zero {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) : xpmGain M c x k i ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp at hre

/-- Finite-memory-`M` approximate WDM interference channel output for user `k` at symbol `i`. -/
def wdmApproxOutput {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x η : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) : ℂ :=
  x k i * xpmGain M c x k i + η k i
theorem wdmApproxOutput_def {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (x : Fin K → Fin n → ℂ) :
    wdmApproxOutput M c x = fun η k i ↦ x k i * xpmGain M c x k i + η k i := by rfl
@[simp, grind =] theorem wdmApproxOutput_apply {K n : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x η : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) :
    wdmApproxOutput M c x η k i = x k i * xpmGain M c x k i + η k i := by rfl

/-- When `S` vanishes outside `t = 0`, `l = m`, `m ∈ [-M, M]` and `(γ : ℂ) * S k w m m 0 = c k w m`,
`fullPerturbativeOutput` on zero-padded words coincides with `wdmApproxOutput`. -/
theorem fullPerturbativeOutput_eq_wdmApproxOutput {K n : ℕ} (γ : ℝ)
    (S : Fin K → Fin K → ℤ → ℤ → ℤ → ℂ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (x η : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n)
    (hS_supp : ∀ w ≠ k, ∀ l m t : ℤ,
      ¬(t = 0 ∧ l = m ∧ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) → S k w l m t = 0)
    (hS_diag : ∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (γ : ℂ) * S k w m m 0 = (c k w m : ℂ)) :
    fullPerturbativeOutput γ S (fun v t ↦ zeroPadWord (x v) t)
      (fun v t ↦ zeroPadWord (η v) t) k (i : ℤ) = wdmApproxOutput M c x η k i := by
  let term (l m t : ℤ) : ℂ := ∑ w ∈ Finset.univ.erase k,
    S k w l m t * zeroPadWord (x w) ((i : ℤ) - l) * starRingEnd ℂ (zeroPadWord (x w) ((i : ℤ) - m))
  have ht_eq : (∑' t : ℤ, zeroPadWord (x k) ((i : ℤ) - t) * ∑' l : ℤ, ∑' m : ℤ, term l m t) =
      x k i * ∑' l : ℤ, ∑' m : ℤ, term l m 0 := by
    rw [tsum_eq_single 0]
    · simp only [sub_zero, zeroPadWord_natCast]
    · intro t ht
      have h0 : (∑' l : ℤ, ∑' m : ℤ, term l m t) = 0 := by
        convert tsum_zero with l; convert tsum_zero with m
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        rw [hS_supp w (Finset.ne_of_mem_erase hw) l m t (fun h ↦ ht h.1), zero_mul, zero_mul]
      rw [h0, mul_zero]
  have hm_collapse (l : ℤ) : (∑' m : ℤ, term l m 0) = ∑ w ∈ Finset.univ.erase k,
      S k w l l 0 * ((‖zeroPadWord (x w) ((i : ℤ) - l)‖ ^ 2 : ℝ) : ℂ) := by
    rw [tsum_eq_single l]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [mul_assoc, Complex.mul_conj', Complex.ofReal_pow]
    · intro m hm; refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [hS_supp w (Finset.ne_of_mem_erase hw) l m 0 (fun h ↦ hm h.2.1.symm), zero_mul, zero_mul]
  have hlm_eq : (∑' l : ℤ, ∑' m : ℤ, term l m 0) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ w ∈ Finset.univ.erase k,
        S k w m m 0 * ((‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hm_collapse]
    refine tsum_eq_sum fun m hm ↦ Finset.sum_eq_zero fun w hw ↦ ?_
    rw [hS_supp w (Finset.ne_of_mem_erase hw) m m 0 (fun h ↦ hm h.2.2), zero_mul]
  have hscale : (γ : ℂ) * (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ w ∈ Finset.univ.erase k,
        S k w m m 0 * ((‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 : ℝ) : ℂ)) =
      (xpmPhase M c x k i : ℂ) := by
    rw [xpmPhase_def, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [← mul_assoc, hS_diag w (Finset.ne_of_mem_erase hw) m hm, ← Complex.ofReal_mul]
  rw [fullPerturbativeOutput_def, fullPerturbativeNLI_def, zeroPadWord_natCast, zeroPadWord_natCast]
  change x k i + η k i +
      Complex.I * (γ : ℂ) * (∑' t : ℤ, zeroPadWord (x k) ((i : ℤ) - t) * ∑' l : ℤ, ∑' m : ℤ,
        term l m t) = _
  rw [ht_eq, hlm_eq, wdmApproxOutput_apply, xpmGain_def]
  linear_combination Complex.I * x k i * hscale

end TruncatedXPM

/-! ### Circularly symmetric complex Gaussian noise and WDM channel law -/

section ComplexGaussianNoise

theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma complexGaussian1D_eq_map_prod (μ : ℂ) (σ : ℝ) :
    InformationTheory.complexGaussian1D μ (2 * σ ^ 2) =
      ((ProbabilityTheory.gaussianReal μ.re (σ ^ 2).toNNReal).prod
        (ProbabilityTheory.gaussianReal μ.im (σ ^ 2).toNNReal)).map
        Complex.measurableEquivRealProd.symm := by
  have h := InformationTheory.map_re_im_complexGaussian1D μ (by positivity : 0 ≤ 2 * σ ^ 2)
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  change (InformationTheory.complexGaussian1D μ (2 * σ ^ 2)).map
      Complex.measurableEquivRealProd = _ at h
  rw [← h, MeasurableEquiv.map_symm_map]

/-- Left complex translation shifts the mean of `InformationTheory.complexGaussian1D`. -/
theorem complexGaussian1D_map_add_left (z₀ μ : ℂ) (σ : ℝ) :
    (InformationTheory.complexGaussian1D μ (2 * σ ^ 2)).map (z₀ + ·) =
      InformationTheory.complexGaussian1D (z₀ + μ) (2 * σ ^ 2) := by
  rw [complexGaussian1D_eq_map_prod μ σ, complexGaussian1D_eq_map_prod (z₀ + μ) σ,
    Measure.map_map (measurable_const_add z₀) Complex.measurableEquivRealProd.symm.measurable]
  have hcomp : (z₀ + ·) ∘ Complex.measurableEquivRealProd.symm =
      Complex.measurableEquivRealProd.symm ∘ Prod.map (z₀.re + ·) (z₀.im + ·) :=
    funext fun p ↦ Complex.ext (by simp) (by simp)
  rw [hcomp, ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable
      ((measurable_const_add _).prodMap (measurable_const_add _)),
    ← Measure.map_prod_map _ _ (measurable_const_add _) (measurable_const_add _),
    gaussianReal_map_const_add, gaussianReal_map_const_add]
  simp [add_comm]

theorem complexGaussian1D_map_add_right (z₀ μ : ℂ) (σ : ℝ) :
    (InformationTheory.complexGaussian1D μ (2 * σ ^ 2)).map (· + z₀) =
      InformationTheory.complexGaussian1D (μ + z₀) (2 * σ ^ 2) := by
  have hcomm : (fun z : ℂ ↦ z + z₀) = (z₀ + ·) := funext fun z ↦ add_comm z z₀
  rw [hcomm, complexGaussian1D_map_add_left, add_comm z₀ μ]

/-- For `0 < σ`, `InformationTheory.complexGaussian1D 0 (2 * σ ^ 2)` has Lebesgue density
`InformationTheory.isotropicGaussianPDF (σ ^ 2)` on `ℂ`. -/
theorem complexGaussian1D_zero_eq_withDensity {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.complexGaussian1D 0 (2 * σ ^ 2) = volume.withDensity (fun z : ℂ ↦
      ENNReal.ofReal (InformationTheory.isotropicGaussianPDF (σ ^ 2) z)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ2).ne'
  rw [complexGaussian1D_eq_map_prod 0 σ, Complex.zero_re, Complex.zero_im,
    gaussianReal_of_var_ne_zero 0 hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  change ((volume : Measure (ℝ × ℝ)).withDensity (fun p : ℝ × ℝ ↦
      gaussianPDF 0 (σ ^ 2).toNNReal p.1 * gaussianPDF 0 (σ ^ 2).toNNReal p.2)).map
      Complex.measurableEquivRealProd.symm = _
  ext s hs
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hmeas_g : Measurable (fun p : ℝ × ℝ ↦
      gaussianPDF 0 (σ ^ 2).toNNReal p.1 * gaussianPDF 0 (σ ^ 2).toNNReal p.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  rw [Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hs,
    withDensity_apply _ (Complex.measurableEquivRealProd.symm.measurable hs),
    withDensity_apply _ hs, ← hmp.map_eq,
    setLIntegral_map (Complex.measurableEquivRealProd.symm.measurable hs)
      hmeas_g Complex.measurableEquivRealProd.measurable]
  have hpre : Complex.measurableEquivRealProd ⁻¹'
      (Complex.measurableEquivRealProd.symm ⁻¹' s) = s := by ext z; simp
  rw [hpre]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [InformationTheory.isotropicGaussianPDF_apply hσ2 z, Complex.finrank_real_complex,
    gaussianPDFReal_def]
  simp only [Complex.measurableEquivRealProd_apply, sub_zero, Real.coe_toNNReal (σ ^ 2) hσ2.le]
  have hpi_pos : 0 < 2 * π * σ ^ 2 := by positivity
  have hsqrt : (√(2 * π * σ ^ 2))⁻¹ * (√(2 * π * σ ^ 2))⁻¹ =
      (2 * π * σ ^ 2) ^ (-(2 : ℕ) / (2 : ℝ)) := by
    rw [← mul_inv, Real.mul_self_sqrt hpi_pos.le,
      show -(2 : ℕ) / (2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hexp : Real.exp (-z.re ^ 2 / (2 * σ ^ 2)) * Real.exp (-z.im ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, norm_sq_eq_re_sq_add_im_sq]; congr 1; ring
  calc (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-z.re ^ 2 / (2 * σ ^ 2)) *
        ((√(2 * π * σ ^ 2))⁻¹ * Real.exp (-z.im ^ 2 / (2 * σ ^ 2)))
    _ = ((√(2 * π * σ ^ 2))⁻¹ * (√(2 * π * σ ^ 2))⁻¹) *
          (Real.exp (-z.re ^ 2 / (2 * σ ^ 2)) * Real.exp (-z.im ^ 2 / (2 * σ ^ 2))) := by ring
    _ = (2 * π * σ ^ 2) ^ (-(2 : ℕ) / (2 : ℝ)) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) := by
        rw [hsqrt, hexp]

/-- Joint additive amplifier noise distribution across `K` WDM users and block length `n`. -/
def wdmNoiseMeasure {K : ℕ} (n : ℕ) (σ : Fin K → ℝ) : Measure (Fin K → Fin n → ℂ) :=
  Measure.pi fun k : Fin K ↦
    Measure.pi fun _ : Fin n ↦ InformationTheory.complexGaussian1D 0 (2 * (σ k) ^ 2)
theorem wdmNoiseMeasure_def {K : ℕ} (n : ℕ) (σ : Fin K → ℝ) :
    wdmNoiseMeasure n σ =
      Measure.pi fun k : Fin K ↦
        Measure.pi fun _ : Fin n ↦ InformationTheory.complexGaussian1D 0 (2 * (σ k) ^ 2) := by
  rfl
instance instIsProbabilityMeasureWdmNoiseMeasure {K : ℕ} (n : ℕ) (σ : Fin K → ℝ) :
    IsProbabilityMeasure (wdmNoiseMeasure n σ) := by rw [wdmNoiseMeasure_def]; infer_instance

/-- Joint conditional WDM output law given multi-user transmitted block words `x`. -/
def wdmChannelLaw {K n : ℕ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (x : Fin K → Fin n → ℂ) : Measure (Fin K → Fin n → ℂ) :=
  Measure.pi fun k : Fin K ↦
    Measure.pi fun i : Fin n ↦
      InformationTheory.complexGaussian1D (x k i * xpmGain M c x k i) (2 * (σ k) ^ 2)
theorem wdmChannelLaw_def {K n : ℕ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (x : Fin K → Fin n → ℂ) :
    wdmChannelLaw σ M c x = Measure.pi fun k : Fin K ↦
      Measure.pi fun i : Fin n ↦
        InformationTheory.complexGaussian1D (x k i * xpmGain M c x k i) (2 * (σ k) ^ 2) := by
  rfl
instance instIsProbabilityMeasureWdmChannelLaw {K n : ℕ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (x : Fin K → Fin n → ℂ) :
    IsProbabilityMeasure (wdmChannelLaw σ M c x) := by rw [wdmChannelLaw_def]; infer_instance

/-- Pushing `wdmNoiseMeasure n σ` through `wdmApproxOutput M c x` yields `wdmChannelLaw σ M c x`. -/
theorem map_wdmApproxOutput_wdmNoiseMeasure {K n : ℕ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (x : Fin K → Fin n → ℂ) :
    (wdmNoiseMeasure n σ).map (wdmApproxOutput M c x) = wdmChannelLaw σ M c x := by
  rw [wdmNoiseMeasure_def, wdmChannelLaw_def, wdmApproxOutput_def]
  let fk : ∀ k : Fin K, (Fin n → ℂ) → (Fin n → ℂ) :=
    fun k ηk i ↦ x k i * xpmGain M c x k i + ηk i
  have hmeas_fk : ∀ k : Fin K, Measurable (fk k) := fun k ↦ by unfold fk; fun_prop
  change (Measure.pi fun k : Fin K ↦
      Measure.pi fun _ : Fin n ↦
        InformationTheory.complexGaussian1D 0 (2 * (σ k) ^ 2)).map (fun η k ↦ fk k (η k)) = _
  rw [Measure.pi_map_pi fun k ↦ (hmeas_fk k).aemeasurable]
  congr 1; funext k
  change (Measure.pi fun _ : Fin n ↦
      InformationTheory.complexGaussian1D 0 (2 * (σ k) ^ 2)).map
      (fun ηk i ↦ (fun z ↦ x k i * xpmGain M c x k i + z) (ηk i)) = _
  rw [Measure.pi_map_pi fun _ ↦ (measurable_const_add _).aemeasurable]
  congr 1; funext i; rw [complexGaussian1D_map_add_left, add_zero]

end ComplexGaussianNoise

/-! ### Multi-user peak-power block codes, operational capacity region, and closed-form bounds -/

section OperationalCapacity

/-- Deterministic `K`-user length-`n` block code with message-set sizes `L : Fin K → ℕ` and
per-user symbolwise peak power constraints `P : Fin K → ℝ`. -/
@[ext] structure WDMBlockCode (K n : ℕ) (P : Fin K → ℝ) (L : Fin K → ℕ) where
  /-- Per-user deterministic encoder mapping a message in `Fin (L k)` to `Fin n → ℂ`. -/
  encoder : ∀ k : Fin K, Fin (L k) → (Fin n → ℂ)
  /-- Per-symbol peak power bound `‖encoder k m i‖ ^ 2 ≤ P k`. -/
  peak_le : ∀ k : Fin K, ∀ m : Fin (L k), ∀ i : Fin n, ‖encoder k m i‖ ^ 2 ≤ P k
  /-- Per-user deterministic channel output decoder. -/
  decoder : ∀ k : Fin K, (Fin n → ℂ) → Fin (L k)
  /-- Borel measurability of each user's decoder. -/
  measurable_decoder : ∀ k : Fin K, Measurable (decoder k)

theorem WDMBlockCode.isPeakPowerBounded {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (code : WDMBlockCode K n P L) (m : ∀ k : Fin K, Fin (L k)) :
    IsPeakPowerBounded P (fun k ↦ code.encoder k (m k)) :=
  fun k i ↦ code.peak_le k (m k) i

/-- Uniform probability measure on `Fin l` for `0 < l`, guarded to `0` when `l = 0`. -/
def uniformFinMeasure (l : ℕ) : Measure (Fin l) :=
  if hl : 0 < l then (@PMF.uniformFintype (Fin l) _ ⟨⟨0, hl⟩⟩).toMeasure else 0
theorem uniformFinMeasure_def (l : ℕ) :
    uniformFinMeasure l =
      if hl : 0 < l then (@PMF.uniformFintype (Fin l) _ ⟨⟨0, hl⟩⟩).toMeasure else 0 := by rfl
theorem uniformFinMeasure_of_pos {l : ℕ} (hl : 0 < l) :
    uniformFinMeasure l = (@PMF.uniformFintype (Fin l) _ ⟨⟨0, hl⟩⟩).toMeasure := by
  rw [uniformFinMeasure_def, dite_eq_left_of_eq_true (eq_true hl)]
theorem isProbabilityMeasure_uniformFinMeasure {l : ℕ} (hl : 1 ≤ l) :
    IsProbabilityMeasure (uniformFinMeasure l) := by
  rw [uniformFinMeasure_of_pos hl]; infer_instance
theorem uniformFinMeasure_singleton {l : ℕ} (hl : 1 ≤ l) (m : Fin l) :
    uniformFinMeasure l {m} = (l : ℝ≥0∞)⁻¹ := by
  let inst : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  rw [uniformFinMeasure_of_pos hl,
    PMF.toMeasure_apply_singleton (@PMF.uniformFintype (Fin l) _ inst) m
      (measurableSet_singleton m),
    @PMF.uniformFintype_apply (Fin l) _ inst m, Fintype.card_fin]

/-- Product uniform message measure across the `K` independent WDM users. -/
def wdmMsgMeasure {K : ℕ} (L : Fin K → ℕ) : Measure (∀ k : Fin K, Fin (L k)) :=
  Measure.pi fun k : Fin K ↦ uniformFinMeasure (L k)
theorem wdmMsgMeasure_def {K : ℕ} (L : Fin K → ℕ) :
    wdmMsgMeasure L = Measure.pi fun k : Fin K ↦ uniformFinMeasure (L k) := by rfl
theorem isProbabilityMeasure_wdmMsgMeasure {K : ℕ} {L : Fin K → ℕ} (hL : ∀ k : Fin K, 1 ≤ L k) :
    IsProbabilityMeasure (wdmMsgMeasure L) := by
  have (k : Fin K) : IsProbabilityMeasure (uniformFinMeasure (L k)) :=
    isProbabilityMeasure_uniformFinMeasure (hL k)
  rw [wdmMsgMeasure_def]; infer_instance

/-- Joint sample-space measure `(wdmMsgMeasure L).prod (wdmNoiseMeasure n σ)`. -/
def wdmCodeSampleMeasure {K n : ℕ} (L : Fin K → ℕ) (σ : Fin K → ℝ) :
    Measure ((∀ k : Fin K, Fin (L k)) × (Fin K → Fin n → ℂ)) :=
  (wdmMsgMeasure L).prod (wdmNoiseMeasure n σ)
theorem wdmCodeSampleMeasure_def {K n : ℕ} (L : Fin K → ℕ) (σ : Fin K → ℝ) :
    wdmCodeSampleMeasure (n := n) L σ = (wdmMsgMeasure L).prod (wdmNoiseMeasure n σ) := by rfl
theorem isProbabilityMeasure_wdmCodeSampleMeasure {K n : ℕ} {L : Fin K → ℕ}
    (hL : ∀ k : Fin K, 1 ≤ L k) (σ : Fin K → ℝ) :
    IsProbabilityMeasure (wdmCodeSampleMeasure (n := n) L σ) := by
  have := isProbabilityMeasure_wdmMsgMeasure hL
  rw [wdmCodeSampleMeasure_def]; infer_instance

/-- Received length-`n` output vector observed by user `k` on sample point `ω = (msg, η)`. -/
def wdmCodeUserOutput {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) (k : Fin K)
    (ω : (∀ v : Fin K, Fin (L v)) × (Fin K → Fin n → ℂ)) : Fin n → ℂ :=
  wdmApproxOutput M c (fun v ↦ code.encoder v (ω.1 v)) ω.2 k
theorem wdmCodeUserOutput_def {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) (k : Fin K)
    (ω : (∀ v : Fin K, Fin (L v)) × (Fin K → Fin n → ℂ)) :
    wdmCodeUserOutput M c code k ω =
      wdmApproxOutput M c (fun v ↦ code.encoder v (ω.1 v)) ω.2 k := by rfl
@[simp] theorem wdmCodeUserOutput_apply {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) (k : Fin K)
    (ω : (∀ v : Fin K, Fin (L v)) × (Fin K → Fin n → ℂ)) (i : Fin n) :
    wdmCodeUserOutput M c code k ω i =
      code.encoder k (ω.1 k) i * xpmGain M c (fun v ↦ code.encoder v (ω.1 v)) k i + ω.2 k i := by
        rfl
theorem measurable_wdmCodeUserOutput {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) (k : Fin K) :
    Measurable (wdmCodeUserOutput M c code k) := by
  rw [measurable_pi_iff]; intro i
  have hsig : Measurable (fun m : (∀ v : Fin K, Fin (L v)) ↦
      code.encoder k (m k) i * xpmGain M c (fun v ↦ code.encoder v (m v)) k i) :=
    measurable_of_countable _
  have hnoise : Measurable (fun ω : (∀ v : Fin K, Fin (L v)) × (Fin K → Fin n → ℂ) ↦ ω.2 k i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd)
  exact (hsig.comp measurable_fst).add hnoise

/-- Average probability of joint multi-user decoding error under uniform messages and noise. -/
def jointAvgError {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) : ℝ :=
  (wdmCodeSampleMeasure (n := n) L σ).real
    {ω | ∃ k : Fin K, code.decoder k (wdmCodeUserOutput M c code k ω) ≠ ω.1 k}
theorem jointAvgError_def {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) :
    jointAvgError σ M c code = (wdmCodeSampleMeasure (n := n) L σ).real
      {ω | ∃ k : Fin K, code.decoder k (wdmCodeUserOutput M c code k ω) ≠ ω.1 k} := by rfl

/-- Per-user marginal average decoding error probability of user `k`. -/
def userAvgError {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (code : WDMBlockCode K n P L) (k : Fin K) : ℝ :=
  (wdmCodeSampleMeasure (n := n) L σ).real
    {ω | code.decoder k (wdmCodeUserOutput M c code k ω) ≠ ω.1 k}
theorem userAvgError_def {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (code : WDMBlockCode K n P L) (k : Fin K) :
    userAvgError σ M c code k = (wdmCodeSampleMeasure (n := n) L σ).real
      {ω | code.decoder k (wdmCodeUserOutput M c code k ω) ≠ ω.1 k} := by rfl
theorem jointAvgError_nonneg {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) :
    0 ≤ jointAvgError σ M c code := measureReal_nonneg
theorem userAvgError_nonneg {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (code : WDMBlockCode K n P L) (k : Fin K) :
    0 ≤ userAvgError σ M c code k := measureReal_nonneg
theorem userAvgError_le_one {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (hL : ∀ v : Fin K, 1 ≤ L v) (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) (k : Fin K) :
    userAvgError σ M c code k ≤ 1 := by
  have := isProbabilityMeasure_wdmCodeSampleMeasure (n := n) hL σ
  exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
theorem jointAvgError_le_one {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (hL : ∀ v : Fin K, 1 ≤ L v) (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) :
    jointAvgError σ M c code ≤ 1 := by
  have := isProbabilityMeasure_wdmCodeSampleMeasure (n := n) hL σ
  exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
theorem userAvgError_le_jointAvgError {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (hL : ∀ v : Fin K, 1 ≤ L v) (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (code : WDMBlockCode K n P L) (k : Fin K) :
    userAvgError σ M c code k ≤ jointAvgError σ M c code := by
  have := isProbabilityMeasure_wdmCodeSampleMeasure (n := n) hL σ
  exact measureReal_mono (fun _ hω ↦ ⟨k, hω⟩) (measure_ne_top _ _)

/-- When every interfering user `w ≠ k` carries a single message (`L w = 1`), `jointAvgError`
equals user `k`'s individual error probability `userAvgError`. -/
theorem jointAvgError_eq_userAvgError_of_other_eq_one {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (code : WDMBlockCode K n P L) (k : Fin K) (hL : ∀ w : Fin K, w ≠ k → L w = 1) :
    jointAvgError σ M c code = userAvgError σ M c code k := by
  rw [jointAvgError_def, userAvgError_def]; congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ⟨k, h⟩⟩
  rintro ⟨w, hw⟩
  by_cases hwk : w = k
  · exact hwk ▸ hw
  · have hsub : Subsingleton (Fin (L w)) := hL w hwk ▸ inferInstance
    exact absurd (Subsingleton.elim _ _) hw

theorem jointAvgError_eq_zero_of_all_eq_one {K n : ℕ} {P : Fin K → ℝ} {L : Fin K → ℕ}
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (code : WDMBlockCode K n P L) (hL : ∀ v : Fin K, L v = 1) :
    jointAvgError σ M c code = 0 := by
  have hempty : {ω : (∀ v : Fin K, Fin (L v)) × (Fin K → Fin n → ℂ) |
      ∃ k : Fin K, code.decoder k (wdmCodeUserOutput M c code k ω) ≠ ω.1 k} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_not]
    intro v
    have hsub : Subsingleton (Fin (L v)) := hL v ▸ inferInstance
    exact Subsingleton.elim _ _
  rw [jointAvgError_def, hempty, measureReal_empty]

/-- Joint operational achievability of a nonnegative rate tuple `R : Fin K → ℝ` (in bits per
channel use) over the `K`-user peak-power-constrained WDM interference channel. -/
def IsAchievableWDMRateTuple {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (R : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ R k) ∧
    ∃ (L : ℕ → Fin K → ℕ) (code : ∀ n : ℕ, 1 ≤ n → WDMBlockCode K n P (L n)),
      (∀ᶠ n in Filter.atTop, ∀ k : Fin K, 1 ≤ L n k ∧ R k ≤ Real.logb 2 (L n k) / (n : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ ↦ if hn : 1 ≤ n then jointAvgError σ M c (code n hn) else 0)
        Filter.atTop (nhds 0)
theorem isAchievableWDMRateTuple_def {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (R : Fin K → ℝ) :
    IsAchievableWDMRateTuple P σ M c R ↔
      (∀ k : Fin K, 0 ≤ R k) ∧
        ∃ (L : ℕ → Fin K → ℕ) (code : ∀ n : ℕ, 1 ≤ n → WDMBlockCode K n P (L n)),
          (∀ᶠ n in Filter.atTop, ∀ k : Fin K,
            1 ≤ L n k ∧ R k ≤ Real.logb 2 (L n k) / (n : ℝ)) ∧
          Filter.Tendsto (fun n : ℕ ↦ if hn : 1 ≤ n then jointAvgError σ M c (code n hn) else 0)
            Filter.atTop (nhds 0) := by rfl

/-- For nonnegative peak power budgets `0 ≤ P k`, the zero rate tuple is achievable. -/
theorem isAchievableWDMRateTuple_zero {K : ℕ} {P : Fin K → ℝ} (hP : ∀ k : Fin K, 0 ≤ P k)
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    IsAchievableWDMRateTuple P σ M c 0 := by
  refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ 1, fun n _ ↦
    { encoder := fun _ _ _ ↦ 0
      peak_le := fun k _ _ ↦ by simpa using hP k
      decoder := fun _ _ ↦ ⟨0, Nat.zero_lt_one⟩
      measurable_decoder := fun _ ↦ measurable_const },
    Filter.Eventually.of_forall fun _ _ ↦ ⟨le_rfl, by simp⟩, ?_⟩
  have hzero : (fun n : ℕ ↦ if hn : 1 ≤ n then jointAvgError σ M c
      ({ encoder := fun _ _ _ ↦ 0, peak_le := fun k _ _ ↦ by simpa using hP k,
         decoder := fun _ _ ↦ ⟨0, Nat.zero_lt_one⟩,
         measurable_decoder := fun _ ↦ measurable_const } :
        WDMBlockCode K n P (fun _ ↦ 1)) else 0) = fun _ ↦ 0 := funext fun n ↦ by
    split_ifs with hn
    · exact jointAvgError_eq_zero_of_all_eq_one σ M c _ (fun _ ↦ rfl)
    · rfl
  rw [hzero]; exact tendsto_const_nhds

/-- Multi-user operational capacity region as the closure of jointly achievable rate tuples. -/
def capacityRegion {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) : Set (Fin K → ℝ) :=
  closure {R : Fin K → ℝ | IsAchievableWDMRateTuple P σ M c R}
theorem capacityRegion_def {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    capacityRegion P σ M c = closure {R : Fin K → ℝ | IsAchievableWDMRateTuple P σ M c R} := by rfl
theorem subset_capacityRegion {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    {R : Fin K → ℝ | IsAchievableWDMRateTuple P σ M c R} ⊆ capacityRegion P σ M c := subset_closure
theorem isClosed_capacityRegion {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    IsClosed (capacityRegion P σ M c) := isClosed_closure
theorem zero_mem_capacityRegion {K : ℕ} {P : Fin K → ℝ} (hP : ∀ k : Fin K, 0 ≤ P k)
    (σ : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    (0 : Fin K → ℝ) ∈ capacityRegion P σ M c :=
  subset_closure (isAchievableWDMRateTuple_zero hP σ M c)
theorem nonneg_of_mem_capacityRegion {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} {R : Fin K → ℝ}
    (hR : R ∈ capacityRegion P σ M c) (k : Fin K) : 0 ≤ R k := by
  have hsub : {R' : Fin K → ℝ | IsAchievableWDMRateTuple P σ M c R'} ⊆
      {R' : Fin K → ℝ | 0 ≤ R' k} := fun _ h ↦ h.1 k
  exact closure_minimal hsub (isClosed_le continuous_const (continuous_apply k)) hR

/-- Single-user capacity of user `k` as the supremum of coordinate `k` over `capacityRegion`. -/
def singleUserCapacity {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : ℝ :=
  sSup ((fun R : Fin K → ℝ ↦ R k) '' capacityRegion P σ M c)
theorem singleUserCapacity_def {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    singleUserCapacity P σ M c k = sSup ((fun R : Fin K → ℝ ↦ R k) '' capacityRegion P σ M c) := by
      rfl

/-- Analytical lower-bound expression on user `k`'s single-user capacity. -/
def wdmCapacityLowerBound {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + P k / (2 * (σ k) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P M c k) ^ 2))
theorem wdmCapacityLowerBound_def {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    wdmCapacityLowerBound P σ M c k = Real.logb 2 (1 + P k / (2 * (σ k) ^ 2 * Real.exp 1) *
      (1 + (maxXPMPhaseSum P M c k) ^ 2)) := by rfl

/-- Genie-aided converse upper-bound expression on user `k`'s single-user capacity. -/
def wdmCapacityUpperBound {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + P k / (2 * (σ k) ^ 2) * (1 + (maxXPMPhaseSum P M c k) ^ 2))
theorem wdmCapacityUpperBound_def {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    wdmCapacityUpperBound P σ M c k =
      Real.logb 2 (1 + P k / (2 * (σ k) ^ 2) * (1 + (maxXPMPhaseSum P M c k) ^ 2)) := by rfl

theorem wdmCapacityLowerBound_nonneg {K : ℕ} {P : Fin K → ℝ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hPk : 0 ≤ P k) :
    0 ≤ wdmCapacityLowerBound P σ M c k := by
  rw [wdmCapacityLowerBound_def]
  refine Real.logb_nonneg one_lt_two ?_
  have hterm : 0 ≤ P k / (2 * (σ k) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P M c k) ^ 2) :=
    mul_nonneg (div_nonneg hPk (by positivity)) (by positivity)
  linarith

theorem wdmCapacityUpperBound_nonneg {K : ℕ} {P : Fin K → ℝ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hPk : 0 ≤ P k) :
    0 ≤ wdmCapacityUpperBound P σ M c k := by
  rw [wdmCapacityUpperBound_def]
  refine Real.logb_nonneg one_lt_two ?_
  have hterm : 0 ≤ P k / (2 * (σ k) ^ 2) * (1 + (maxXPMPhaseSum P M c k) ^ 2) :=
    mul_nonneg (div_nonneg hPk (by positivity)) (by positivity)
  linarith

/-- For `0 ≤ P k`, `wdmCapacityLowerBound` does not exceed `wdmCapacityUpperBound`. -/
theorem wdmCapacityLowerBound_le_wdmCapacityUpperBound {K : ℕ} {P : Fin K → ℝ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hPk : 0 ≤ P k) :
    wdmCapacityLowerBound P σ M c k ≤ wdmCapacityUpperBound P σ M c k := by
  by_cases hσ : σ k = 0
  · rw [wdmCapacityLowerBound_def, wdmCapacityUpperBound_def, hσ]; simp
  · rw [wdmCapacityLowerBound_def, wdmCapacityUpperBound_def]
    have hσ2 : 0 < 2 * (σ k) ^ 2 := by positivity
    have hdiv : P k / (2 * (σ k) ^ 2 * Real.exp 1) ≤ P k / (2 * (σ k) ^ 2) :=
      div_le_div_of_nonneg_left hPk hσ2
        (le_mul_of_one_le_right hσ2.le (Real.one_le_exp zero_le_one))
    have hmul : P k / (2 * (σ k) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P M c k) ^ 2) ≤
        P k / (2 * (σ k) ^ 2) * (1 + (maxXPMPhaseSum P M c k) ^ 2) :=
      mul_le_mul_of_nonneg_right hdiv (by positivity)
    have hpos : 0 < 1 + P k / (2 * (σ k) ^ 2 * Real.exp 1) *
        (1 + (maxXPMPhaseSum P M c k) ^ 2) := by
      have : 0 ≤ P k / (2 * (σ k) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P M c k) ^ 2) :=
        mul_nonneg (div_nonneg hPk (by positivity)) (by positivity)
      linarith
    exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)

end OperationalCapacity

end Papers.arxiv_2205_12193
