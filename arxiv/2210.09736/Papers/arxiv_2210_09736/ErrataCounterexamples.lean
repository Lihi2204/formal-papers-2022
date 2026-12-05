module

public import Papers.arxiv_2210_09736.DiscreteHankel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Mathematical Counterexamples for Compiled Source Discrepancies

Formalization of concrete, explicit counterexamples on canonical Mathlib/TauCeti/PaperLib
carriers for every compiled mathematical discrepancy in Rundong Zhou and Nicolas Grisouard,
*Spectral solver for Cauchy problems in polar coordinates using discrete Hankel transforms*
(`arXiv:2210.09736v4`).

## Main declarations

* `dhtOrthogonalityResidual_zero_one_ne_one`: failure of exact finite-`N` discrete Bessel
  orthogonality (`\label{eq:orthogonality}`) at `q = 0, N = 1, m = n = 1`.
* `dhtMatrix_zero_one_not_scaled_inv`: failure of `k_{q, N + 1}^2 M_qᵀ M_qᵀ = I` at `q = 0, N = 1`.
* `dhtMatrix_zero_two_not_symmetric`: failure of symmetry `M_{q, ij} = M_{q, ji}` at
  `q = 0, N = 2`.
* `fourierBesselCoeff_zero_one`, `fourierBesselPartialSum_zero_one_const_ne_one`: failure of the
  finite-`N` identity `S_q^N(r) = f_q^N(r)` (`\label{eq:equality}`) for the constant radial
  function `f(r) = 1` at `q = 0, N = 1, r = r_{0, 1}`.
* `boundaryPolyCounterexample`, `boundaryPolyCounterexample_one`,
  `deriv_boundaryPolyCounterexample_one`, `iteratedDeriv_two_boundaryPolyCounterexample_one`,
  `radialLaplacianZero_boundaryPolyCounterexample_one`: polynomial `(1 - r)^2` satisfying the
  `p = 1` boundary vanishing condition (`\label{eq:p}`) while having nonvanishing second
  derivative and radial Laplacian `(Δ_0 f)(1) = 2 ≠ 0`.
* `wrongWallSoliton`, `wrongWallSoliton_ne_zero_residual`: non-zero stationary Gross–Pitaevskii
  residual for `tanh(x / (2 ξ))` (`\label{sec:BEC}`).
* `multiVortexFactor`, `multiVortexAnsatz`, `multiVortexAnsatz_extra_zero`: spurious second zero
  at `(r = 1/2, θ = π)` in the multi-vortex ansatz for `p = 2, r₀ = 1/2, θ₀ = 0`
  (`\label{sec:BEC}`).
* `becEnergyIntegrandPaper`, `becEnergyPaper`, `becEnergyPaper_at_unit_modulus`: strictly positive
  energy density `1 / ξ^2` and integrated energy `π / ξ^2` at uniform condensate density `|ψ| = 1`
  due to the `(|ψ|^2 + 1)^2` sign typo in `\label{eq:energy}`.

## Source correspondence

* `sections/method.tex` (`\label{sec:DHT}`,
  `\label{eq:orthogonality}`, `\label{eq:equality}`, `\label{eq:p}`).
* `sections/example.tex` (`\label{sec:BEC}`, `\label{eq:background}`,
  `\label{eq:energy}`).

## Axioms

All declarations are proved from standard Lean axioms.
-/

public section
noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix

namespace Papers.arxiv_2210_09736

/-! ### 1. Alternating-Series Sandwich and Quantitative Bessel Bounds -/

private def besselJTerm (n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial)

private lemma hasSum_besselJ_natCast_real (n : ℕ) (x : ℝ) :
    HasSum (besselJTerm n x) (Real.besselJ (n : ℝ) x) := by
  have hre := Complex.reCLM.hasSum (Complex.hasSum_besselJ_natCast n (x : ℂ))
  simp only [Complex.reCLM_apply] at hre
  have hval : (Complex.besselJ (n : ℂ) (x : ℂ)).re = Real.besselJ (n : ℝ) x := by
    have h := Real.ofReal_besselJ_intCast (n : ℤ) x
    exact_mod_cast congrArg Complex.re h.symm
  rw [hval] at hre
  refine hre.congr_fun fun j ↦ ?_
  dsimp only [besselJTerm]
  have hreal : ((-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j + n) /
      ((j.factorial : ℂ) * ((j + n).factorial : ℂ))) =
      (((-1 : ℝ) ^ j * (x / 2) ^ (2 * j + n) /
        ((j.factorial : ℝ) * ((j + n).factorial : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreal, Complex.ofReal_re]

private lemma besselJTerm_pair_nonpos (n : ℕ) {x : ℝ} {k : ℕ}
    (hk : (x / 2) ^ 2 ≤ (((k + 1) * (k + 1 + n)) : ℝ)) :
    besselJTerm n x k + besselJTerm n x (k + 1) =
      besselJTerm n x k * (1 - (x / 2) ^ 2 / (((k + 1 : ℕ) : ℝ) * ((k + 1 + n : ℕ) : ℝ))) ∧
      0 ≤ 1 - (x / 2) ^ 2 / (((k + 1 : ℕ) : ℝ) * ((k + 1 + n : ℕ) : ℝ)) := by
  have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hfac2 : ((k + 1 + n).factorial : ℝ) = ((k + 1 + n : ℕ) : ℝ) * ((k + n).factorial : ℝ) := by
    have hnat : (k + 1 + n).factorial = (k + 1 + n) * (k + n).factorial := by
      rw [show k + 1 + n = (k + n) + 1 by omega, Nat.factorial_succ]
    exact_mod_cast hnat
  have hpow : (x / 2) ^ (2 * (k + 1) + n) = (x / 2) ^ (2 * k + n) * (x / 2) ^ 2 := by
    rw [show 2 * (k + 1) + n = (2 * k + n) + 2 by omega, pow_add]
  have hsign : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
    rw [pow_succ]
    ring
  have hf1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((k + n).factorial : ℝ) ≠ 0 := by positivity
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hk2 : ((k + 1 + n : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · dsimp only [besselJTerm]
    rw [hfac1, hfac2, hpow, hsign]
    field_simp [hf1, hf2, hk1, hk2]
    ring
  · rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast hk

private lemma besselJTerm_even_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ besselJTerm n x (2 * k) := by
  dsimp only [besselJTerm]
  rw [pow_mul, neg_one_sq, one_pow, one_mul]
  positivity

private lemma besselJTerm_odd_nonpos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    besselJTerm n x (2 * k + 1) ≤ 0 := by
  dsimp only [besselJTerm]
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_div, neg_nonpos]
  positivity

private lemma tsum_add_even_odd_nonpos {t : ℕ → ℝ} (hsum : Summable t)
    (hpair : ∀ k : ℕ, t (2 * k) + t (2 * k + 1) ≤ 0) :
    ∑' k : ℕ, t k ≤ 0 := by
  have hse : Summable (fun k : ℕ ↦ t (2 * k)) :=
    hsum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hso : Summable (fun k : ℕ ↦ t (2 * k + 1)) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  rw [← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
  simpa using (hse.add hso).tsum_le_tsum hpair summable_zero

private lemma tsum_add_even_odd_nonneg {t : ℕ → ℝ} (hsum : Summable t)
    (hpair : ∀ k : ℕ, 0 ≤ t (2 * k) + t (2 * k + 1)) :
    0 ≤ ∑' k : ℕ, t k := by
  have hse : Summable (fun k : ℕ ↦ t (2 * k)) :=
    hsum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hso : Summable (fun k : ℕ ↦ t (2 * k + 1)) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  rw [← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
  simpa using summable_zero.tsum_le_tsum hpair (hse.add hso)

private lemma besselJ_natCast_le_sum_range (n m : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hbound : (x / 2) ^ 2 ≤ ((2 * m + 2) * (2 * m + 2 + n) : ℝ)) :
    Real.besselJ (n : ℝ) x ≤ ∑ j ∈ Finset.range (2 * m + 1), besselJTerm n x j := by
  have hsum := hasSum_besselJ_natCast_real n x
  have htail : HasSum (fun k : ℕ ↦ besselJTerm n x (k + (2 * m + 1)))
      (Real.besselJ (n : ℝ) x - ∑ j ∈ Finset.range (2 * m + 1), besselJTerm n x j) :=
    (hasSum_nat_add_iff' (2 * m + 1)).mpr hsum
  have hpair_le (k : ℕ) :
      besselJTerm n x (2 * k + (2 * m + 1)) + besselJTerm n x (2 * k + 1 + (2 * m + 1)) ≤ 0 := by
    have hidx1 : 2 * k + (2 * m + 1) = 2 * (k + m) + 1 := by omega
    have hidx2 : 2 * k + 1 + (2 * m + 1) = (2 * (k + m) + 1) + 1 := by omega
    rw [hidx1, hidx2]
    have h1 : (2 * m + 2 : ℝ) ≤ ((2 * (k + m) + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * m + 2 ≤ (2 * (k + m) + 1) + 1)
    have h2 : (2 * m + 2 + n : ℝ) ≤ ((2 * (k + m) + 1 : ℕ) : ℝ) + 1 + n := by
      exact_mod_cast (by omega : 2 * m + 2 + n ≤ (2 * (k + m) + 1) + 1 + n)
    have hk_ge : ((2 * m + 2) * (2 * m + 2 + n) : ℝ) ≤
        ((((2 * (k + m) + 1 : ℕ) : ℝ) + 1) * (((2 * (k + m) + 1 : ℕ) : ℝ) + 1 + n)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    obtain ⟨heq, hfac⟩ :=
      besselJTerm_pair_nonpos n (k := 2 * (k + m) + 1) (hbound.trans hk_ge)
    rw [heq]
    exact mul_nonpos_of_nonpos_of_nonneg (besselJTerm_odd_nonpos n hx (k + m)) hfac
  have htail_le :
      Real.besselJ (n : ℝ) x - ∑ j ∈ Finset.range (2 * m + 1), besselJTerm n x j ≤ 0 := by
    rw [← htail.tsum_eq]
    exact tsum_add_even_odd_nonpos htail.summable hpair_le
  linarith

private lemma sum_range_le_besselJ_natCast (n m : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hbound : (x / 2) ^ 2 ≤ ((2 * m + 3) * (2 * m + 3 + n) : ℝ)) :
    ∑ j ∈ Finset.range (2 * m + 2), besselJTerm n x j ≤ Real.besselJ (n : ℝ) x := by
  have hsum := hasSum_besselJ_natCast_real n x
  have htail : HasSum (fun k : ℕ ↦ besselJTerm n x (k + (2 * m + 2)))
      (Real.besselJ (n : ℝ) x - ∑ j ∈ Finset.range (2 * m + 2), besselJTerm n x j) :=
    (hasSum_nat_add_iff' (2 * m + 2)).mpr hsum
  have hpair_ge (k : ℕ) :
      0 ≤ besselJTerm n x (2 * k + (2 * m + 2)) +
        besselJTerm n x (2 * k + 1 + (2 * m + 2)) := by
    have hidx1 : 2 * k + (2 * m + 2) = 2 * (k + m + 1) := by omega
    have hidx2 : 2 * k + 1 + (2 * m + 2) = 2 * (k + m + 1) + 1 := by omega
    rw [hidx1, hidx2]
    have h1 : (2 * m + 3 : ℝ) ≤ ((2 * (k + m + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * m + 3 ≤ 2 * (k + m + 1) + 1)
    have h2 : (2 * m + 3 + n : ℝ) ≤ ((2 * (k + m + 1) : ℕ) : ℝ) + 1 + n := by
      exact_mod_cast (by omega : 2 * m + 3 + n ≤ 2 * (k + m + 1) + 1 + n)
    have hk_ge : ((2 * m + 3) * (2 * m + 3 + n) : ℝ) ≤
        ((((2 * (k + m + 1) : ℕ) : ℝ) + 1) * (((2 * (k + m + 1) : ℕ) : ℝ) + 1 + n)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    obtain ⟨heq, hfac⟩ :=
      besselJTerm_pair_nonpos n (k := 2 * (k + m + 1)) (hbound.trans hk_ge)
    rw [heq]
    exact mul_nonneg (besselJTerm_even_nonneg n hx (k + m + 1)) hfac
  have htail_ge :
      0 ≤ Real.besselJ (n : ℝ) x - ∑ j ∈ Finset.range (2 * m + 2), besselJTerm n x j := by
    rw [← htail.tsum_eq]
    exact tsum_add_even_odd_nonneg htail.summable hpair_ge
  linarith

private lemma besselJ_zero_lo_pos : 0 < Real.besselJ 0 (240482 / 100000) := by
  have h := sum_range_le_besselJ_natCast 0 4 (x := 240482 / 100000) (by norm_num) (by norm_num)
  norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma besselJ_zero_hi_neg : Real.besselJ 0 (240483 / 100000) < 0 := by
  have h := besselJ_natCast_le_sum_range 0 4 (x := 240483 / 100000) (by norm_num) (by norm_num)
  norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma besselJ_zero_second_lo_neg : Real.besselJ 0 (552007 / 100000) < 0 := by
  have h := besselJ_natCast_le_sum_range 0 6 (x := 552007 / 100000) (by norm_num) (by norm_num)
  norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma besselJ_zero_second_hi_pos : 0 < Real.besselJ 0 (552008 / 100000) := by
  have h := sum_range_le_besselJ_natCast 0 7 (x := 552008 / 100000) (by norm_num) (by norm_num)
  norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma two_mul_sqrt_two_lt_besselJNatZero_one_one :
    2 * √2 < Real.besselJNatZero 1 1 := by
  have h1 : 2 * √((1 : ℝ) + 1) < Real.besselJOrderZero 1 1 :=
    Real.two_mul_sqrt_lt_besselJOrderZero_one (by norm_num)
  have hcast : Real.besselJOrderZero ((1 : ℕ) : ℝ) 1 = Real.besselJNatZero 1 1 :=
    Real.besselJOrderZero_natCast 1 1
  rw [Nat.cast_one] at hcast
  rw [hcast, show (1 : ℝ) + 1 = 2 by norm_num] at h1
  exact h1

private lemma besselJNatZero_zero_one_mem_Ioo :
    (240482 / 100000 : ℝ) < Real.besselJNatZero 0 1 ∧
      Real.besselJNatZero 0 1 < 240483 / 100000 := by
  have hcont : ContinuousOn (Real.besselJ 0) (Icc (240482 / 100000) (240483 / 100000)) := by
    simpa using (Real.continuous_besselJ_natCast 0).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by norm_num) hcont
    ⟨besselJ_zero_hi_neg.le, besselJ_zero_lo_pos.le⟩
  have hc_pos : 0 < c := by linarith [hc.1]
  have hc_ne_lo : c ≠ 240482 / 100000 := fun h ↦ by
    rw [h] at hfc
    linarith [besselJ_zero_lo_pos]
  have hc_ne_hi : c ≠ 240483 / 100000 := fun h ↦ by
    rw [h] at hfc
    linarith [besselJ_zero_hi_neg]
  rcases (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero 0 hc_pos).mp
    (by simpa using hfc) with ⟨m, hm, rfl⟩
  have hk2_gt : (5 / 2 : ℝ) < Real.besselJNatZero 0 2 := by
    have hsqrt : (5 / 4 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hint := (Real.besselJNatZero_lt_succ_order_lt_succ 0 le_rfl).2
    linarith [two_mul_sqrt_two_lt_besselJNatZero_one_one]
  have hm_lt : m < 2 := by
    by_contra! hge
    have hle := (Real.strictMono_besselJNatZero 0).monotone hge
    linarith [hc.2]
  have hm_eq : m = 1 := by omega
  subst hm_eq
  exact ⟨lt_of_le_of_ne hc.1 hc_ne_lo.symm, lt_of_le_of_ne hc.2 hc_ne_hi⟩

private lemma besselJNatZero_zero_two_mem_Ioo :
    (552007 / 100000 : ℝ) < Real.besselJNatZero 0 2 ∧
      Real.besselJNatZero 0 2 < 552008 / 100000 := by
  have hcont : ContinuousOn (Real.besselJ 0) (Icc (552007 / 100000) (552008 / 100000)) := by
    simpa using (Real.continuous_besselJ_natCast 0).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by norm_num) hcont
    ⟨besselJ_zero_second_lo_neg.le, besselJ_zero_second_hi_pos.le⟩
  have hc_pos : 0 < c := by linarith [hc.1]
  have hc_ne_lo : c ≠ 552007 / 100000 := fun h ↦ by
    rw [h] at hfc
    linarith [besselJ_zero_second_lo_neg]
  have hc_ne_hi : c ≠ 552008 / 100000 := fun h ↦ by
    rw [h] at hfc
    linarith [besselJ_zero_second_hi_pos]
  rcases (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero 0 hc_pos).mp
    (by simpa using hfc) with ⟨m, hm, rfl⟩
  have hm_gt : 1 < m := by
    by_contra! hle
    have h1 := (Real.strictMono_besselJNatZero 0).monotone hle
    linarith [hc.1, besselJNatZero_zero_one_mem_Ioo.2]
  have hk3_gt : (28 / 5 : ℝ) < Real.besselJNatZero 0 3 := by
    have hgap := Real.pi_le_besselJOrderZero_succ_sub (ν := 1) (by norm_num) le_rfl
    have hc1 : Real.besselJOrderZero 1 1 = Real.besselJNatZero 1 1 := by simp
    have hc2 : Real.besselJOrderZero 1 2 = Real.besselJNatZero 1 2 := by simp
    rw [hc1, hc2] at hgap
    have hsqrt : (7 / 5 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hint := (Real.besselJNatZero_lt_succ_order_lt_succ 0 (by omega : 1 ≤ 2)).2
    linarith [two_mul_sqrt_two_lt_besselJNatZero_one_one, Real.pi_gt_three]
  have hm_lt : m < 3 := by
    by_contra! hge
    have h3 := (Real.strictMono_besselJNatZero 0).monotone hge
    linarith [hc.2]
  have hm_eq : m = 2 := by omega
  subst hm_eq
  exact ⟨lt_of_le_of_ne hc.1 hc_ne_lo.symm, lt_of_le_of_ne hc.2 hc_ne_hi⟩

private lemma besselJ_one_pos_on_Ioc :
    ∀ x ∈ Ioc (0 : ℝ) (5 / 2), 0 < Real.besselJ 1 x := by
  intro x hx
  have hj1 : (5 / 2 : ℝ) < Real.besselJNatZero 1 1 := by
    have hsqrt : (5 / 4 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith [two_mul_sqrt_two_lt_besselJNatZero_one_one]
  have hlt : x < Real.besselJNatZero 1 1 := hx.2.trans_lt hj1
  by_contra! hle
  have h1 : 0 < Real.besselJ 1 1 := by
    have h := sum_range_le_besselJ_natCast 1 2 (x := 1) (by norm_num) (by norm_num)
    norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith
  have hcont : ContinuousOn (Real.besselJ 1) (uIcc x 1) := by
    simpa using (Real.continuous_besselJ_natCast 1).continuousOn
  have hex : ∃ c ∈ uIcc x 1, Real.besselJ 1 c = 0 := by
    rcases le_total x 1 with hx1 | hx1
    · have hcont' : ContinuousOn (Real.besselJ 1) (Icc x 1) := by
        simpa [uIcc_of_le hx1] using hcont
      simpa [uIcc_of_le hx1] using intermediate_value_Icc hx1 hcont' ⟨hle, h1.le⟩
    · have hcont' : ContinuousOn (Real.besselJ 1) (Icc 1 x) := by
        simpa [uIcc_of_ge hx1] using hcont
      simpa [uIcc_of_ge hx1] using intermediate_value_Icc' hx1 hcont' ⟨hle, h1.le⟩
  obtain ⟨c, hc, hfc⟩ := hex
  have hc_pos : 0 < c := by
    rcases le_total x 1 with hx1 | hx1
    · rw [uIcc_of_le hx1] at hc
      exact hx.1.trans_le hc.1
    · rw [uIcc_of_ge hx1] at hc
      linarith [hc.1]
  have hc_lt : c < Real.besselJNatZero 1 1 := by
    rcases le_total x 1 with hx1 | hx1
    · rw [uIcc_of_le hx1] at hc
      exact hc.2.trans_lt (by linarith)
    · rw [uIcc_of_ge hx1] at hc
      exact hc.2.trans_lt hlt
  rcases (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero 1 hc_pos).mp
    (by simpa using hfc) with ⟨m, hm, rfl⟩
  have hge := (Real.strictMono_besselJNatZero 1).monotone hm
  linarith

private lemma antitoneOn_besselJ_zero_Icc :
    AntitoneOn (Real.besselJ 0) (Icc (0 : ℝ) (5 / 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (5 / 2))
    (by simpa using (Real.continuous_besselJ_natCast 0).continuousOn)
    (fun x _ ↦ ((Real.hasDerivAt_besselJ_zero x).differentiableAt).differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(Real.hasDerivAt_besselJ_zero x).deriv, neg_nonpos]
  exact (besselJ_one_pos_on_Ioc x ⟨hx.1, hx.2.le⟩).le

private lemma besselJ_zero_ratio_le :
    Real.besselJ 0 (Real.besselJNatZero 0 1 ^ 2 / Real.besselJNatZero 0 2) ≤
      7438622 / 10000000 := by
  obtain ⟨hk1_lo, hk1_hi⟩ := besselJNatZero_zero_one_mem_Ioo
  obtain ⟨hk2_lo, hk2_hi⟩ := besselJNatZero_zero_two_mem_Ioo
  set q : ℝ := (240482 / 100000 : ℝ) ^ 2 / (552008 / 100000)
  have hq_le : q ≤ Real.besselJNatZero 0 1 ^ 2 / Real.besselJNatZero 0 2 := by
    have hnum : (240482 / 100000 : ℝ) ^ 2 ≤ Real.besselJNatZero 0 1 ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) hnum (by linarith) hk2_hi.le
  have hr_le : Real.besselJNatZero 0 1 ^ 2 / Real.besselJNatZero 0 2 ≤ 5 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hmono := antitoneOn_besselJ_zero_Icc
    (⟨by positivity, by norm_num⟩ : q ∈ Icc (0 : ℝ) (5 / 2))
    ⟨by positivity, hr_le⟩ hq_le
  have hub := besselJ_natCast_le_sum_range 0 3 (x := q) (by positivity) (by
    dsimp only [q]
    norm_num)
  dsimp only [q] at hub
  norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at hub
  linarith

private lemma besselJ_zero_ratio_ge :
    (7 / 10 : ℝ) ≤ Real.besselJ 0 (Real.besselJNatZero 0 1 ^ 2 / Real.besselJNatZero 0 2) := by
  obtain ⟨hk1_lo, hk1_hi⟩ := besselJNatZero_zero_one_mem_Ioo
  obtain ⟨hk2_lo, hk2_hi⟩ := besselJNatZero_zero_two_mem_Ioo
  set q : ℝ := (240483 / 100000 : ℝ) ^ 2 / (552007 / 100000)
  have hr_le_q : Real.besselJNatZero 0 1 ^ 2 / Real.besselJNatZero 0 2 ≤ q := by
    have hnum : Real.besselJNatZero 0 1 ^ 2 ≤ (240483 / 100000 : ℝ) ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) hnum (by norm_num) hk2_lo.le
  have hq_le : q ≤ 5 / 2 := by
    dsimp only [q]
    norm_num
  have hmono := antitoneOn_besselJ_zero_Icc
    ⟨by positivity, hr_le_q.trans hq_le⟩
    (⟨by positivity, hq_le⟩ : q ∈ Icc (0 : ℝ) (5 / 2)) hr_le_q
  have hlb := sum_range_le_besselJ_natCast 0 2 (x := q) (by positivity) (by
    dsimp only [q]
    norm_num)
  dsimp only [q] at hlb
  norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at hlb
  linarith

private lemma hasDerivAt_besselJ_one (x : ℝ) :
    HasDerivAt (Real.besselJ 1) ((Real.besselJ 0 x - Real.besselJ 2 x) / 2) x := by
  have h := Real.hasDerivAt_besselJ_int 1 x
  norm_num at h
  exact h

private lemma antitoneOn_besselJ_one_near_first_zero :
    AntitoneOn (Real.besselJ 1) (Icc (240482 / 100000 : ℝ) (240483 / 100000)) := by
  refine antitoneOn_of_deriv_nonpos
    (convex_Icc (240482 / 100000 : ℝ) (240483 / 100000))
    (by simpa using (Real.continuous_besselJ_natCast 1).continuousOn)
    (fun x _ ↦ (hasDerivAt_besselJ_one x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_besselJ_one x).deriv]
  have hj0 : Real.besselJ 0 x ≤ 1 / 10000 := by
    have hmono := antitoneOn_besselJ_zero_Icc
      (⟨by norm_num, by norm_num⟩ : (240482 / 100000 : ℝ) ∈ Icc (0 : ℝ) (5 / 2))
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1.le
    have hlo := besselJ_natCast_le_sum_range 0 4 (x := 240482 / 100000) (by norm_num) (by norm_num)
    norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at hlo
    linarith
  have hj2 : (1 / 10 : ℝ) ≤ Real.besselJ 2 x := by
    have hpt : (4 / 10 : ℝ) ≤ Real.besselJ 2 (240482 / 100000) := by
      have hlo :=
        sum_range_le_besselJ_natCast 2 2 (x := 240482 / 100000) (by norm_num) (by norm_num)
      norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at hlo ⊢
      linarith
    have hd2 : ∀ y : ℝ,
        HasDerivAt (Real.besselJ 2) ((Real.besselJ 1 y - Real.besselJ 3 y) / 2) y := by
      intro y
      have h := Real.hasDerivAt_besselJ_int 2 y
      norm_num at h
      exact h
    have hlip : ‖Real.besselJ 2 x - Real.besselJ 2 (240482 / 100000)‖ ≤
        (1 : ℝ) * ‖x - 240482 / 100000‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ (hd2 y).differentiableAt)
        (fun y _ ↦ ?_) (convex_Icc (240482 / 100000) (240483 / 100000))
        ⟨by norm_num, by norm_num⟩ ⟨hx.1.le, hx.2.le⟩
      rw [(hd2 y).deriv, Real.norm_eq_abs]
      have h1 := Real.abs_besselJ_int_le_one 1 y
      have h3 := Real.abs_besselJ_int_le_one 3 y
      push_cast at h1 h3
      have habs : |Real.besselJ 1 y - Real.besselJ 3 y| ≤
          |Real.besselJ 1 y| + |Real.besselJ 3 y| := abs_sub _ _
      rw [abs_div, abs_two]
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_le] at hlip
    have hdiff : |x - 240482 / 100000| = x - 240482 / 100000 := abs_of_pos (by linarith [hx.1])
    rw [hdiff] at hlip
    linarith [hlip.1, hx.2]
  linarith

private lemma besselJ_one_first_zero_ge :
    (5191465 / 10000000 : ℝ) ≤ Real.besselJ 1 (Real.besselJNatZero 0 1) := by
  obtain ⟨hk1_lo, hk1_hi⟩ := besselJNatZero_zero_one_mem_Ioo
  have h1 : (5191465 / 10000000 : ℝ) ≤ Real.besselJ 1 (240483 / 100000) := by
    have h := sum_range_le_besselJ_natCast 1 4 (x := 240483 / 100000) (by norm_num) (by norm_num)
    norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith
  have hmono := antitoneOn_besselJ_one_near_first_zero
    ⟨hk1_lo.le, hk1_hi.le⟩ ⟨by norm_num, by norm_num⟩ hk1_hi.le
  linarith

private lemma besselJ_one_first_zero_le :
    Real.besselJ 1 (Real.besselJNatZero 0 1) ≤ 52 / 100 := by
  obtain ⟨hk1_lo, hk1_hi⟩ := besselJNatZero_zero_one_mem_Ioo
  have h1 : Real.besselJ 1 (240482 / 100000) ≤ 52 / 100 := by
    have h := besselJ_natCast_le_sum_range 1 3 (x := 240482 / 100000) (by norm_num) (by norm_num)
    norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith
  have hmono := antitoneOn_besselJ_one_near_first_zero
    ⟨by norm_num, by norm_num⟩ ⟨hk1_lo.le, hk1_hi.le⟩ hk1_lo.le
  linarith

private lemma abs_besselJ_one_second_zero_le :
    |Real.besselJ 1 (Real.besselJNatZero 0 2)| ≤ 35 / 100 := by
  obtain ⟨hk2_lo, hk2_hi⟩ := besselJNatZero_zero_two_mem_Ioo
  have h1 : |Real.besselJ 1 (552007 / 100000)| ≤ 341 / 1000 := by
    have hlo := sum_range_le_besselJ_natCast 1 7 (x := 552007 / 100000) (by norm_num) (by norm_num)
    have hhi := besselJ_natCast_le_sum_range 1 7 (x := 552007 / 100000) (by norm_num) (by norm_num)
    norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at hlo hhi
    rw [abs_le]
    constructor <;> linarith
  have hlip : ‖Real.besselJ 1 (Real.besselJNatZero 0 2) - Real.besselJ 1 (552007 / 100000)‖ ≤
      (1 : ℝ) * ‖Real.besselJNatZero 0 2 - 552007 / 100000‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hasDerivAt_besselJ_one x).differentiableAt)
      (fun x _ ↦ ?_) (convex_Icc (552007 / 100000) (552008 / 100000))
      ⟨by norm_num, by norm_num⟩ ⟨hk2_lo.le, hk2_hi.le⟩
    rw [(hasDerivAt_besselJ_one x).deriv, Real.norm_eq_abs]
    have h0 := Real.abs_besselJ_int_le_one 0 x
    have h2 := Real.abs_besselJ_int_le_one 2 x
    push_cast at h0 h2
    have habs : |Real.besselJ 0 x - Real.besselJ 2 x| ≤
        |Real.besselJ 0 x| + |Real.besselJ 2 x| := abs_sub _ _
    rw [abs_div, abs_two]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hlip
  have hdiff : |Real.besselJNatZero 0 2 - 552007 / 100000| =
      Real.besselJNatZero 0 2 - 552007 / 100000 := abs_of_pos (by linarith)
  have htri : |Real.besselJ 1 (Real.besselJNatZero 0 2)| ≤
      |Real.besselJ 1 (Real.besselJNatZero 0 2) - Real.besselJ 1 (552007 / 100000)| +
        |Real.besselJ 1 (552007 / 100000)| := by
    simpa [sub_add_cancel] using
      abs_add_le (Real.besselJ 1 (Real.besselJNatZero 0 2) - Real.besselJ 1 (552007 / 100000))
        (Real.besselJ 1 (552007 / 100000))
  linarith

/-! ### 2. Finite-`N` Failure of Discrete Orthogonality and DHT Matrix Properties -/

/-- Counterexample to `\label{eq:orthogonality}`: at `q = 0, N = 1, m = n = 1`, the normalized
discrete inner product `(2 / J_1(k_{0, 1})^2) (J_0(k_{0, 1} r), J_0(k_{0, 1} r))_0` is strictly
less than `1`. -/
theorem dhtOrthogonalityResidual_zero_one_ne_one :
    dhtOrthogonalityResidual 0 1 ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ ≠ 1 := by
  intro heq
  rw [dhtOrthogonalityResidual_apply, dhtInner_apply, Finset.univ_unique, Finset.sum_singleton,
    dhtWeight_apply, dhtGridPoint_apply] at heq
  simp only [Fin.default_eq_zero, Fin.val_zero, zero_add, Nat.cast_zero] at heq
  set k1 : ℝ := Real.besselJNatZero 0 1
  set k2 : ℝ := Real.besselJNatZero 0 2
  set J1 : ℝ := Real.besselJ 1 k1
  set J0 : ℝ := Real.besselJ 0 (k1 ^ 2 / k2)
  have hk2_pos : 0 < k2 := Real.besselJNatZero_pos 0 (by omega)
  have hJ1_ne : J1 ≠ 0 := by
    have h := Real.besselJ_succ_besselJNatZero_ne_zero 0 (by omega : 1 ≤ 1)
    rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num] at h
    exact h
  have harg : k1 * (k1 / k2) = k1 ^ 2 / k2 := by ring
  have hmul_eq : 4 * J0 ^ 2 = k2 ^ 2 * J1 ^ 4 := by
    have h1 : (2 / J1 ^ 2) * (2 / (k2 ^ 2 * J1 ^ 2) * J0 * J0) = 1 := by
      dsimp only [J0]
      rw [← harg]
      exact heq
    have hden : k2 ^ 2 * J1 ^ 4 ≠ 0 := by positivity
    field_simp [hJ1_ne, hk2_pos.ne'] at h1
    linarith
  have hJ0_pos : 0 < J0 := by linarith [besselJ_zero_ratio_ge]
  have hJ1_ge : (5191465 / 10000000 : ℝ) ≤ J1 := besselJ_one_first_zero_ge
  have hJ0_le : J0 ≤ 7438622 / 10000000 := besselJ_zero_ratio_le
  have hk2_gt : (552007 / 100000 : ℝ) < k2 := besselJNatZero_zero_two_mem_Ioo.1
  have hsq_lt : (2 * J0) ^ 2 < (k2 * J1 ^ 2) ^ 2 := by
    have h1 : 2 * J0 < k2 * J1 ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Counterexample to `\label{sec:DHT}`: at `q = 0, N = 1`, `k_{0, 2}^2 M_0ᵀ M_0ᵀ ≠ I`. -/
theorem dhtMatrix_zero_one_not_scaled_inv :
    (Real.besselJNatZero 0 2 ^ 2) • ((dhtMatrix 0 1)ᵀ * (dhtMatrix 0 1)ᵀ) ≠ 1 := by
  intro heq
  apply dhtOrthogonalityResidual_zero_one_ne_one
  have hentry := congrFun (congrFun heq ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.one_apply_eq,
    Finset.univ_unique, Finset.sum_singleton, Matrix.transpose_apply, dhtMatrix_apply] at hentry
  rw [dhtOrthogonalityResidual_apply, dhtInner_apply, Finset.univ_unique, Finset.sum_singleton,
    dhtWeight_apply, dhtGridPoint_apply]
  have hdef : (default : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
  rw [hdef] at hentry ⊢
  simp only [Nat.cast_zero, zero_add] at hentry ⊢
  rw [show (1 : ℕ) + 1 = 2 by rfl] at hentry ⊢
  have hk2 : Real.besselJNatZero 0 2 ≠ 0 :=
    (Real.besselJNatZero_pos 0 (by omega)).ne'
  have harg : Real.besselJNatZero 0 1 *
      (Real.besselJNatZero 0 1 / Real.besselJNatZero 0 2) =
      Real.besselJNatZero 0 1 * Real.besselJNatZero 0 1 / Real.besselJNatZero 0 2 := by ring
  rw [harg]
  conv_rhs => rw [← hentry]
  field_simp [hk2]

/-- Counterexample to `\label{sec:DHT}`: at `q = 0, N = 2`, the DHT matrix `M_0` is not
symmetric (`M_{0, 12} ≠ M_{0, 21}`). -/
theorem dhtMatrix_zero_two_not_symmetric :
    dhtMatrix 0 2 ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ dhtMatrix 0 2 ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  intro heq
  rw [dhtMatrix_apply, dhtMatrix_apply] at heq
  simp only [Nat.cast_zero, zero_add] at heq
  set k1 : ℝ := Real.besselJNatZero 0 1
  set k2 : ℝ := Real.besselJNatZero 0 2
  set k3 : ℝ := Real.besselJNatZero 0 3
  have hk1_pos : 0 < k1 := Real.besselJNatZero_pos 0 (by omega)
  have hk2_pos : 0 < k2 := Real.besselJNatZero_pos 0 (by omega)
  have hk1_hi : k1 < 240483 / 100000 := besselJNatZero_zero_one_mem_Ioo.2
  have hk2_hi : k2 < 552008 / 100000 := besselJNatZero_zero_two_mem_Ioo.2
  have hk3_gt : (8 : ℝ) < k3 := by
    have hj8 : 0 < Real.besselJ 0 8 := by
      have h := sum_range_le_besselJ_natCast 0 8 (x := 8) (by norm_num) (by norm_num)
      norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
      linarith
    have hj9 : Real.besselJ 0 9 < 0 := by
      have h := besselJ_natCast_le_sum_range 0 9 (x := 9) (by norm_num) (by norm_num)
      norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
      linarith
    have hcont : ContinuousOn (Real.besselJ 0) (Icc (8 : ℝ) 9) := by
      simpa using (Real.continuous_besselJ_natCast 0).continuousOn
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by norm_num) hcont ⟨hj9.le, hj8.le⟩
    have hc_pos : 0 < c := by linarith [hc.1]
    have hc_ne8 : c ≠ 8 := fun h ↦ by rw [h] at hfc; linarith
    have hc_ne9 : c ≠ 9 := fun h ↦ by rw [h] at hfc; linarith
    rcases (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero 0 hc_pos).mp
      (by simpa using hfc) with ⟨m, hm, rfl⟩
    have hm_gt : 2 < m := by
      by_contra! hle
      have h2 := (Real.strictMono_besselJNatZero 0).monotone hle
      linarith [hc.1, hk2_hi]
    have hk4_gt : (9 : ℝ) < Real.besselJNatZero 0 4 := by
      have hg1 := Real.pi_le_besselJOrderZero_succ_sub (ν := 1) (by norm_num) (by omega : 1 ≤ 1)
      have hg2 := Real.pi_le_besselJOrderZero_succ_sub (ν := 1) (by norm_num) (by omega : 1 ≤ 2)
      have hc1 : Real.besselJOrderZero 1 1 = Real.besselJNatZero 1 1 := by simp
      have hc2 : Real.besselJOrderZero 1 2 = Real.besselJNatZero 1 2 := by simp
      have hc3 : Real.besselJOrderZero 1 3 = Real.besselJNatZero 1 3 := by simp
      rw [hc1, hc2] at hg1
      rw [hc2, hc3] at hg2
      have hsqrt : (141 / 100 : ℝ) < √2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hint := (Real.besselJNatZero_lt_succ_order_lt_succ 0 (by omega : 1 ≤ 3)).2
      simp only [zero_add] at hint
      rw [show (3 : ℕ) + 1 = 4 by rfl] at hint
      linarith [two_mul_sqrt_two_lt_besselJNatZero_one_one, Real.pi_gt_d2]
    have hm_lt : m < 4 := by
      by_contra! hge
      have h4 := (Real.strictMono_besselJNatZero 0).monotone hge
      linarith [hc.2]
    have hm_eq : m = 3 := by omega
    subst hm_eq
    exact lt_of_le_of_ne hc.1 hc_ne8.symm
  have hk3_pos : 0 < k3 := by linarith
  have hz_pos : 0 < k1 * k2 / k3 := by positivity
  have hz_lt : k1 * k2 / k3 < 5 / 2 := by
    rw [div_lt_iff₀ hk3_pos]
    nlinarith
  have hj0_ne : Real.besselJ 0 (k1 * k2 / k3) ≠ 0 := by
    have hmono := antitoneOn_besselJ_zero_Icc
      (⟨hz_pos.le, hz_lt.le⟩ : k1 * k2 / k3 ∈ Icc (0 : ℝ) (5 / 2))
      (⟨by norm_num, by norm_num⟩ : (2 : ℝ) ∈ Icc (0 : ℝ) (5 / 2))
      (by rw [div_le_iff₀ hk3_pos]; nlinarith)
    have hj0_two : 0 < Real.besselJ 0 2 := by
      have h := sum_range_le_besselJ_natCast 0 2 (x := 2) (by norm_num) (by norm_num)
      norm_num [besselJTerm, Finset.sum_range_succ, Nat.factorial] at h ⊢
      linarith
    exact (hj0_two.trans_le hmono).ne'
  have hj1_1_ne : Real.besselJ 1 k1 ≠ 0 := by
    have h := Real.besselJ_succ_besselJNatZero_ne_zero 0 (by omega : 1 ≤ 1)
    rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num] at h
    exact h
  have hj1_2_ne : Real.besselJ 1 k2 ≠ 0 := by
    have h := Real.besselJ_succ_besselJNatZero_ne_zero 0 (by omega : 1 ≤ 2)
    rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num] at h
    exact h
  have harg : k2 * k1 / k3 = k1 * k2 / k3 := by ring
  have hrew : 2 * Real.besselJ 0 (k1 * k2 / k3) / (k3 ^ 2 * Real.besselJ 1 k1 ^ 2) =
      2 * Real.besselJ 0 (k1 * k2 / k3) / (k3 ^ 2 * Real.besselJ 1 k2 ^ 2) := by
    calc
      2 * Real.besselJ 0 (k1 * k2 / k3) / (k3 ^ 2 * Real.besselJ 1 k1 ^ 2) =
          2 * Real.besselJ 0 (k2 * k1 / k3) / (k3 ^ 2 * Real.besselJ 1 k2 ^ 2) := heq
      _ = 2 * Real.besselJ 0 (k1 * k2 / k3) / (k3 ^ 2 * Real.besselJ 1 k2 ^ 2) := by rw [harg]
  have hsq_eq : Real.besselJ 1 k1 ^ 2 = Real.besselJ 1 k2 ^ 2 := by
    field_simp [hj0_ne, hk3_pos.ne', hj1_1_ne, hj1_2_ne] at hrew
    linarith
  have hb1 : (5191465 / 10000000 : ℝ) ≤ Real.besselJ 1 k1 := besselJ_one_first_zero_ge
  have hb2 : |Real.besselJ 1 k2| ≤ 35 / 100 := abs_besselJ_one_second_zero_le
  have hb2_sq : Real.besselJ 1 k2 ^ 2 ≤ (35 / 100 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.besselJ 1 k2)]
  nlinarith

/-! ### 3. Finite-`N` Failure of Truncated Fourier–Bessel Equality (`eq:equality`) -/

/-- Exact first `q = 0` Fourier–Bessel coefficient of the constant radial function `f(r) = 1`:
`a_{0, 1} = 2 / (k_{0, 1} J_1(k_{0, 1}))`. -/
theorem fourierBesselCoeff_zero_one :
    fourierBesselCoeff 0 (fun _ ↦ (1 : ℝ)) 1 =
      2 / (Real.besselJNatZero 0 1 * Real.besselJ 1 (Real.besselJNatZero 0 1)) := by
  rw [fourierBesselCoeff_apply]
  simp only [Nat.cast_zero, zero_add]
  set α : ℝ := Real.besselJNatZero 0 1
  have hα : 0 < α := Real.besselJNatZero_pos 0 (by omega)
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t / α) * Real.besselJ 1 (α * t))
        (r * (1 : ℝ) * Real.besselJ 0 (α * r)) r := by
    intro r _
    have ht : HasDerivAt (fun t : ℝ ↦ α * t) α r := by
      simpa using (hasDerivAt_id' r).const_mul α
    have hb := (Real.hasDerivAt_mul_besselJ_one (α * r)).comp r ht
    have hdiv := hb.div_const (α ^ 2)
    refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp only [Function.comp_apply]
      field_simp [hα.ne']
    · field_simp [hα.ne']
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ r * (1 : ℝ) * Real.besselJ 0 (α * r)) volume 0 1 := by
    have hc0 : Continuous (Real.besselJ 0) := by
      simpa using Real.continuous_besselJ_natCast 0
    exact ((continuous_id.mul continuous_const).mul
      (hc0.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, zero_div, zero_mul, sub_zero]
  have hJ1 : Real.besselJ 1 α ≠ 0 := by
    have h := Real.besselJ_succ_besselJNatZero_ne_zero 0 (by omega : 1 ≤ 1)
    rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num] at h
    exact h
  field_simp [hα.ne', hJ1]

/-- Counterexample to `\label{eq:equality}`: for the constant radial function `f(r) = 1` at
`q = 0, N = 1`, the truncated Fourier–Bessel sum `f_0^1(r_{0, 1})` does not equal `f(r_{0, 1}) = 1`
(whereas `S_0^1(r) → 1` as `r → r_{0, 1}` by `tendsto_cardinalInterp_grid`). -/
theorem fourierBesselPartialSum_zero_one_const_ne_one :
    fourierBesselPartialSum 0 1 (fourierBesselCoeff 0 (fun _ ↦ (1 : ℝ)))
      (dhtGridPoint 0 1 ⟨0, Nat.zero_lt_one⟩) ≠ 1 := by
  intro heq
  rw [fourierBesselPartialSum_apply, Finset.Icc_self, Finset.sum_singleton,
    fourierBesselCoeff_zero_one, dhtGridPoint_apply] at heq
  simp only [zero_add, Nat.cast_zero] at heq
  set k1 : ℝ := Real.besselJNatZero 0 1
  set k2 : ℝ := Real.besselJNatZero 0 2
  set J1 : ℝ := Real.besselJ 1 k1
  set J0 : ℝ := Real.besselJ 0 (k1 ^ 2 / k2)
  have hk1_pos : 0 < k1 := Real.besselJNatZero_pos 0 (by omega)
  have hJ1_ne : J1 ≠ 0 := by
    have h := Real.besselJ_succ_besselJNatZero_ne_zero 0 (by omega : 1 ≤ 1)
    rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num] at h
    exact h
  have harg : k1 * (k1 / k2) = k1 ^ 2 / k2 := by ring
  have hmul : 2 * J0 = k1 * J1 := by
    have h1 : (2 / (k1 * J1)) * J0 = 1 := by
      dsimp only [J0]
      rw [← harg]
      exact heq
    field_simp [hk1_pos.ne', hJ1_ne] at h1
    linarith
  have hk1_hi : k1 < 240483 / 100000 := besselJNatZero_zero_one_mem_Ioo.2
  have hJ1_ge : (5191465 / 10000000 : ℝ) ≤ J1 := besselJ_one_first_zero_ge
  have hJ1_le : J1 ≤ 52 / 100 := besselJ_one_first_zero_le
  have hJ0_ge : (7 / 10 : ℝ) ≤ J0 := besselJ_zero_ratio_ge
  nlinarith

/-! ### 4. Boundary-Derivative Decay Counterexample (`eq:p`) -/

/-- Radial polynomial `f(r) = (1 - r)^2` satisfying `f(1) = f'(1) = 0` (`p = 1` in
`\label{eq:p}`) while violating the even-derivative / radial-Laplacian boundary condition
`(Δ_0 f)(1) = f''(1) + f'(1) = 2 ≠ 0`. -/
@[expose] def boundaryPolyCounterexample (r : ℝ) : ℝ :=
  (1 - r) ^ 2

/-- Unapplied definition of `boundaryPolyCounterexample`. -/
theorem boundaryPolyCounterexample_def :
    boundaryPolyCounterexample = fun r : ℝ ↦ (1 - r) ^ 2 :=
  rfl

/-- Evaluation of `boundaryPolyCounterexample`. -/
@[simp]
theorem boundaryPolyCounterexample_apply (r : ℝ) :
    boundaryPolyCounterexample r = (1 - r) ^ 2 :=
  rfl

/-- Dirichlet boundary vanishing `f(1) = 0` for `boundaryPolyCounterexample`. -/
theorem boundaryPolyCounterexample_one :
    boundaryPolyCounterexample 1 = 0 := by
  simp

private lemma hasDerivAt_one_sub (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)
  change HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) r at h
  rwa [zero_sub] at h

private lemma hasDerivAt_boundaryPolyCounterexample (r : ℝ) :
    HasDerivAt boundaryPolyCounterexample (-2 * (1 - r)) r := by
  have h2 := (hasDerivAt_one_sub r).pow 2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  ring

/-- First-derivative vanishing `f'(1) = 0` (`p = 1` in `\label{eq:p}`). -/
theorem deriv_boundaryPolyCounterexample_one :
    deriv boundaryPolyCounterexample 1 = 0 := by
  rw [(hasDerivAt_boundaryPolyCounterexample 1).deriv]
  ring

/-- Nonvanishing second radial derivative `f''(1) = 2 ≠ 0`. -/
theorem iteratedDeriv_two_boundaryPolyCounterexample_one :
    iteratedDeriv 2 boundaryPolyCounterexample 1 = 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv_eq : deriv boundaryPolyCounterexample = fun r : ℝ ↦ -2 * (1 - r) :=
    funext fun r ↦ (hasDerivAt_boundaryPolyCounterexample r).deriv
  rw [hderiv_eq]
  have h2 : HasDerivAt (fun r : ℝ ↦ -2 * (1 - r)) 2 1 := by
    simpa using (hasDerivAt_one_sub 1).const_mul (-2 : ℝ)
  exact h2.deriv

/-- Nonvanishing radial Laplacian `(Δ_0 f)(1) = f''(1) + r⁻¹ f'(1) = 2 ≠ 0` at `r = 1`. -/
theorem radialLaplacianZero_boundaryPolyCounterexample_one :
    iteratedDeriv 2 boundaryPolyCounterexample 1 +
      (1 : ℝ)⁻¹ * deriv boundaryPolyCounterexample 1 = 2 := by
  rw [iteratedDeriv_two_boundaryPolyCounterexample_one, deriv_boundaryPolyCounterexample_one]
  ring

/-! ### 5. Gross–Pitaevskii Section Errata (`sections/example.tex`) -/

/-- Stationary dark-soliton profile `ψ_∞(x) = tanh(x / (2 ξ))` printed in `\label{sec:BEC}`
(missing the factor of `√2` in the denominator `tanh(x / (√2 ξ))`). -/
@[expose] def wrongWallSoliton (ξ x : ℝ) : ℝ :=
  Real.tanh (x / (2 * ξ))

/-- Unapplied definition of `wrongWallSoliton`. -/
theorem wrongWallSoliton_def :
    wrongWallSoliton = fun ξ x : ℝ ↦ Real.tanh (x / (2 * ξ)) :=
  rfl

/-- Evaluation of `wrongWallSoliton`. -/
@[simp]
theorem wrongWallSoliton_apply (ξ x : ℝ) :
    wrongWallSoliton ξ x = Real.tanh (x / (2 * ξ)) :=
  rfl

private lemma deriv_tanh_eq_one_sub_sq (y : ℝ) :
    deriv Real.tanh y = 1 - Real.tanh y ^ 2 := by
  rw [(Real.hasDerivAt_tanh y).deriv, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have hid := Real.cosh_sq_sub_sinh_sq y
  field_simp [hcosh]
  linarith

/-- Counterexample to the stationary Gross–Pitaevskii wall-soliton claim in `\label{sec:BEC}`:
at `ξ = 1, x = 1`, `ψ_∞(x) = tanh(x / (2 ξ))` has nonzero stationary GPE residual
`-(1/2) ψ_∞''(1) + (1 / (2 ξ^2)) (ψ_∞(1)^2 - 1) ψ_∞(1) ≠ 0`. -/
theorem wrongWallSoliton_ne_zero_residual :
    -(1 / 2 : ℝ) * deriv (deriv (wrongWallSoliton 1)) 1 +
      (1 / (2 * (1 : ℝ) ^ 2)) * (wrongWallSoliton 1 1 ^ 2 - 1) * wrongWallSoliton 1 1 ≠ 0 := by
  have hd1 : ∀ x : ℝ, HasDerivAt (wrongWallSoliton 1)
      ((1 - Real.tanh (x / 2) ^ 2) * (1 / 2)) x := by
    intro x
    have hx : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id' x).div_const (2 : ℝ)
    have ht := (Real.hasDerivAt_tanh (x / 2)).comp x hx
    refine ht.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [wrongWallSoliton_apply]) |>.congr_deriv ?_
    rw [← (Real.hasDerivAt_tanh (x / 2)).deriv, deriv_tanh_eq_one_sub_sq]
  have hd1_fun : deriv (wrongWallSoliton 1) =
      fun x : ℝ ↦ (1 - Real.tanh (x / 2) ^ 2) * (1 / 2) :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : deriv (deriv (wrongWallSoliton 1)) 1 =
      -(1 / 2 : ℝ) * Real.tanh (1 / 2) * (1 - Real.tanh (1 / 2) ^ 2) := by
    rw [hd1_fun]
    have hx : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) (1 : ℝ) := by
      simpa using (hasDerivAt_id' (1 : ℝ)).div_const (2 : ℝ)
    have ht : HasDerivAt (fun t : ℝ ↦ Real.tanh (t / 2))
        ((1 - Real.tanh (1 / 2) ^ 2) * (1 / 2)) (1 : ℝ) := by
      have h := (Real.hasDerivAt_tanh ((1 : ℝ) / 2)).comp (1 : ℝ) hx
      refine h.congr_deriv ?_
      rw [← (Real.hasDerivAt_tanh ((1 : ℝ) / 2)).deriv, deriv_tanh_eq_one_sub_sq]
    have hsq := ht.pow 2
    have hsub := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hsq
    have hmul := hsub.mul_const (1 / 2 : ℝ)
    change HasDerivAt (fun t : ℝ ↦ (1 - Real.tanh (t / 2) ^ 2) * (1 / 2))
      ((0 - ↑2 * Real.tanh (1 / 2) ^ (2 - 1) * ((1 - Real.tanh (1 / 2) ^ 2) * (1 / 2))) *
        (1 / 2)) (1 : ℝ) at hmul
    rw [hmul.deriv]
    ring
  rw [hd2, wrongWallSoliton_apply]
  have hrew : -(1 / 2 : ℝ) * (-(1 / 2 : ℝ) * Real.tanh (1 / 2) * (1 - Real.tanh (1 / 2) ^ 2)) +
      1 / (2 * (1 : ℝ) ^ 2) * (Real.tanh (1 / (2 * 1)) ^ 2 - 1) * Real.tanh (1 / (2 * 1)) =
      -(1 / 4 : ℝ) * Real.tanh (1 / 2) * (1 - Real.tanh (1 / 2) ^ 2) := by
    norm_num
    ring
  rw [hrew]
  have ht_pos : 0 < Real.tanh (1 / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  have ht_lt_one : Real.tanh (1 / 2) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    have hdiff : Real.sinh (1 / 2) < Real.cosh (1 / 2) := by
      have hexp : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith
    exact hdiff
  have hfac_pos : 0 < 1 - Real.tanh (1 / 2) ^ 2 := by nlinarith
  intro hzero
  nlinarith

/-- Complex numerator `r exp(i p θ) - r₀ exp(i p θ₀)` of the multi-vortex wave-function ansatz
in `\label{sec:BEC}`. -/
@[expose] def multiVortexFactor (r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) -
    (r₀ : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ₀ : ℂ))

/-- Unapplied definition of `multiVortexFactor`. -/
theorem multiVortexFactor_def :
    multiVortexFactor = fun (r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) ↦
      (r : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) -
        (r₀ : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ₀ : ℂ)) :=
  rfl

/-- Evaluation of `multiVortexFactor`. -/
@[simp]
theorem multiVortexFactor_apply (r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) :
    multiVortexFactor r₀ θ₀ p r θ =
      (r : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) -
        (r₀ : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (θ₀ : ℂ)) :=
  rfl

/-- Multi-vortex wave-function ansatz `ψ_v^{r₀; θ₀; p}(r, θ)` printed in `\label{sec:BEC}`. -/
@[expose] def multiVortexAnsatz (ξ r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) : ℂ :=
  multiVortexFactor r₀ θ₀ p r θ /
    (Real.sqrt (ξ ^ 2 + ‖multiVortexFactor r₀ θ₀ p r θ‖ ^ 2) : ℂ)

/-- Unapplied definition of `multiVortexAnsatz`. -/
theorem multiVortexAnsatz_def :
    multiVortexAnsatz = fun (ξ r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) ↦
      multiVortexFactor r₀ θ₀ p r θ /
        (Real.sqrt (ξ ^ 2 + ‖multiVortexFactor r₀ θ₀ p r θ‖ ^ 2) : ℂ) :=
  rfl

/-- Evaluation of `multiVortexAnsatz`. -/
@[simp]
theorem multiVortexAnsatz_apply (ξ r₀ θ₀ : ℝ) (p : ℤ) (r θ : ℝ) :
    multiVortexAnsatz ξ r₀ θ₀ p r θ =
      multiVortexFactor r₀ θ₀ p r θ /
        (Real.sqrt (ξ ^ 2 + ‖multiVortexFactor r₀ θ₀ p r θ‖ ^ 2) : ℂ) :=
  rfl

/-- Counterexample to `\label{sec:BEC}`: for winding number `p = 2` and target center
`(r₀ = 1/2, θ₀ = 0)`, `multiVortexAnsatz` vanishes at BOTH distinct unit-disk points
`(r = 1/2, θ = 0)` and `(r = 1/2, θ = π)` (describing `p` separate charge-`1` zeros on the
circle `r = r₀` rather than a single charge-`p` vortex at `(r₀, θ₀)`). -/
theorem multiVortexAnsatz_extra_zero (ξ : ℝ) :
    multiVortexAnsatz ξ (1 / 2) 0 2 (1 / 2) 0 = 0 ∧
      multiVortexAnsatz ξ (1 / 2) 0 2 (1 / 2) Real.pi = 0 ∧
      ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) ≠
        ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [multiVortexAnsatz_apply, multiVortexFactor_apply]
  · simp only [multiVortexAnsatz_apply, multiVortexFactor_apply, Int.cast_ofNat,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hexp : Complex.exp (Complex.I * (2 : ℂ) * (Real.pi : ℂ)) = 1 := by
      have harg : Complex.I * (2 : ℂ) * (Real.pi : ℂ) = 2 * Real.pi * Complex.I := by ring
      rw [harg, Complex.exp_two_pi_mul_I]
    rw [hexp, mul_one, sub_self, zero_div]
  · have hpi : Complex.exp (Complex.I * (Real.pi : ℝ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hpi, mul_neg_one]
    norm_num

/-- Energy integrand `(1 / 2) (|∇ψ|^2 + (1 / (2 ξ^2)) (|ψ|^2 + 1)^2)` printed in
`\label{eq:energy}` (with `+ 1` instead of `- 1`). -/
@[expose] def becEnergyIntegrandPaper (ξ gradNormSq : ℝ) (ψ : ℂ) : ℝ :=
  (1 / 2) * (gradNormSq + (1 / (2 * ξ ^ 2)) * (‖ψ‖ ^ 2 + 1) ^ 2)

/-- Unapplied definition of `becEnergyIntegrandPaper`. -/
theorem becEnergyIntegrandPaper_def :
    becEnergyIntegrandPaper = fun (ξ gradNormSq : ℝ) (ψ : ℂ) ↦
      (1 / 2) * (gradNormSq + (1 / (2 * ξ ^ 2)) * (‖ψ‖ ^ 2 + 1) ^ 2) :=
  rfl

/-- Evaluation of `becEnergyIntegrandPaper`. -/
@[simp]
theorem becEnergyIntegrandPaper_apply (ξ gradNormSq : ℝ) (ψ : ℂ) :
    becEnergyIntegrandPaper ξ gradNormSq ψ =
      (1 / 2) * (gradNormSq + (1 / (2 * ξ ^ 2)) * (‖ψ‖ ^ 2 + 1) ^ 2) :=
  rfl

/-- Disk integral of `becEnergyIntegrandPaper` over the unit disk `Metric.ball (0 : ℂ) 1`
(`\label{eq:energy}`). -/
@[expose] def becEnergyPaperWithGrad (ξ : ℝ) (ψ : ℂ → ℂ) (gradNormSq : ℂ → ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) 1, becEnergyIntegrandPaper ξ (gradNormSq z) (ψ z)

/-- Unapplied definition of `becEnergyPaperWithGrad`. -/
theorem becEnergyPaperWithGrad_def :
    becEnergyPaperWithGrad = fun (ξ : ℝ) (ψ : ℂ → ℂ) (gradNormSq : ℂ → ℝ) ↦
      ∫ z in Metric.ball (0 : ℂ) 1, becEnergyIntegrandPaper ξ (gradNormSq z) (ψ z) :=
  rfl

/-- Evaluation of `becEnergyPaperWithGrad`. -/
@[simp]
theorem becEnergyPaperWithGrad_apply (ξ : ℝ) (ψ : ℂ → ℂ) (gradNormSq : ℂ → ℝ) :
    becEnergyPaperWithGrad ξ ψ gradNormSq =
      ∫ z in Metric.ball (0 : ℂ) 1, becEnergyIntegrandPaper ξ (gradNormSq z) (ψ z) :=
  rfl

/-- Counterexample to `\label{eq:energy}`: for a uniform ground-state condensate `ψ(z) = 1`
(`|∇ψ|^2 = 0`) and any `ξ ≠ 0`, `becEnergyIntegrandPaper` equals `1 / ξ^2 > 0` instead of `0`,
and its unit-disk integral `becEnergyPaperWithGrad` equals `π / ξ^2 > 0`. -/
theorem becEnergyPaper_at_unit_modulus {ξ : ℝ} (hξ : ξ ≠ 0) :
    becEnergyIntegrandPaper ξ 0 1 = 1 / ξ ^ 2 ∧
      0 < becEnergyIntegrandPaper ξ 0 1 ∧
      becEnergyPaperWithGrad ξ (fun _ ↦ (1 : ℂ)) (fun _ ↦ (0 : ℝ)) = Real.pi / ξ ^ 2 ∧
      0 < becEnergyPaperWithGrad ξ (fun _ ↦ (1 : ℂ)) (fun _ ↦ (0 : ℝ)) := by
  have hint_eq : becEnergyIntegrandPaper ξ 0 1 = 1 / ξ ^ 2 := by
    rw [becEnergyIntegrandPaper_apply]
    simp only [norm_one, one_pow, zero_add]
    field_simp [hξ]
    ring
  have hint_pos : 0 < becEnergyIntegrandPaper ξ 0 1 := by
    rw [hint_eq]
    positivity
  have hvol : (volume.restrict (Metric.ball (0 : ℂ) 1)).real univ = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have henergy_eq :
      becEnergyPaperWithGrad ξ (fun _ ↦ (1 : ℂ)) (fun _ ↦ (0 : ℝ)) = Real.pi / ξ ^ 2 := by
    rw [becEnergyPaperWithGrad_apply]
    simp only [hint_eq, MeasureTheory.integral_const, smul_eq_mul, hvol]
    ring
  refine ⟨hint_eq, hint_pos, henergy_eq, ?_⟩
  rw [henergy_eq]
  positivity

end Papers.arxiv_2210_09736

end
