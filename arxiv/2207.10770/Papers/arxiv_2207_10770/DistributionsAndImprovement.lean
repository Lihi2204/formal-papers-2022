module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Çalıkyılmaz, Sadi Turgut, "Quantum
   search in sets with prior knowledge", arXiv:2207.10770, https://arxiv.org/abs/2207.10770.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_10770.ExpectedIterations
public import Papers.arxiv_2207_10770.Optimality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV Analytical Results: Permutation Invariance, Distributions, and Improvement Theorems

Formalizes the analytical claims of Section IV (`main.tex:256-359`), the Abstract (`main.tex:81`),
and Section V (`main.tex:360-365`) of Umut Çalıkyılmaz and Sadi Turgut, *"Quantum search in sets
with prior knowledge"* (`arXiv:2207.10770`).

## Main results

* `Papers.arxiv_2207_10770.isFeasibleConfig_comp_perm`,
  `Papers.arxiv_2207_10770.modExpectedIters_comp_perm`,
  `Papers.arxiv_2207_10770.expectedIters_comp_perm`, and
  `Papers.arxiv_2207_10770.achievableModExpectedIters_comp_perm`: exact permutation invariance
  of the feasible set, objective, and achievable expected iteration counts under arbitrary
  reordering of the search space (`main.tex:269,358,362`).
* `Papers.arxiv_2207_10770.sum_discretizeDensity_eq_one`,
  `Papers.arxiv_2207_10770.discretizeDensity_powerLaw`,
  `Papers.arxiv_2207_10770.discretizeDensity_exp`, and
  `Papers.arxiv_2207_10770.integral_halfNormalDensity_eq_one`: continuous-to-discrete
  probability discretization Eq. (22) (`main.tex:266`) and exact normalization / closed forms for
  the power-law, truncated exponential, and half-normal densities (`main.tex:269`).
* `Papers.arxiv_2207_10770.variance_powerLawDensity` and
  `Papers.arxiv_2207_10770.discreteVariance_uniform`: exact continuous power-law variance and
  discrete uniform variance (`main.tex:273`).
* `Papers.arxiv_2207_10770.uniform_twoStep_global_min`: exact global constrained minimizer of
  the 2-step modified method (`K = 1`) for the uniform prior on any `N ≥ 1` (proved via convexity
  of `u ↦ cos²(√u)` on `[0, (π/2)²]` and Jensen's inequality), together with the unconditional
  non-vacuity witness `Papers.arxiv_2207_10770.optimality_nonvacuity_witness` for Section III.
* `Papers.arxiv_2207_10770.exists_feasible_lt_grover`: for every `N ≥ 1`, `K ≥ 1`, and every
  prior distribution `p`, generic search strictly improves on exact Grover's `(π/4) √N`.
* `Papers.arxiv_2207_10770.exists_feasible_lt_uniform_opt_of_nonuniform`: for every `N ≥ 2`
  and every non-uniform prior distribution `p`, generic search strictly beats even the exact
  2-step uniform global optimum (`main.tex:81,304-306,362`).
-/

public section

namespace Papers.arxiv_2207_10770

open Filter Finset MeasureTheory Real Set
open scoped Topology

noncomputable section

/-! ### Permutation Invariance (`main.tex:269, 358, 362`) -/

/-- Permuting the search-space elements leaves the constraint defects Eq. (15) invariant. -/
theorem constraintDefect_comp_perm {N K : ℕ} (σ : Equiv.Perm (Fin N))
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) (j : Fin K) :
    constraintDefect m (fun k i ↦ θ k (σ i)) j = constraintDefect m θ j := by
  simp only [constraintDefect_eq]
  congr 1
  exact Equiv.sum_comp σ (fun i ↦ θ j i ^ 2)

/-- Permuting the search-space elements preserves feasibility Eq. (15). -/
theorem isFeasibleConfig_comp_perm {N K : ℕ} (σ : Equiv.Perm (Fin N))
    (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ) :
    IsFeasibleConfig m (fun k i ↦ θ k (σ i)) ↔ IsFeasibleConfig m θ := by
  simp only [isFeasibleConfig_iff_defect_zero, constraintDefect_comp_perm]

/-- Permuting both prior `p` and angles `θ` leaves `modExpectedIters` invariant
(`main.tex:269,358`). -/
theorem modExpectedIters_comp_perm {N K : ℕ} (σ : Equiv.Perm (Fin N))
    (p : Fin N → ℝ) (m : Fin K → ℝ) (mLast : ℝ) (θ : Fin K → Fin N → ℝ) :
    modExpectedIters (p ∘ σ) m mLast (fun k i ↦ θ k (σ i)) =
      modExpectedIters p m mLast θ := by
  simp only [modExpectedIters_eq_sum, modExpectedItersAt_eq_sum, modFailPrefixProb_eq_prod,
    Function.comp_apply]
  exact Equiv.sum_comp σ fun i ↦
    p i * ∑ j : Fin (K + 1), modStepCount m mLast j *
      ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < (j : ℕ)), Real.cos (θ k i) ^ 2

/-- Permuting both prior `p` and angles `θ` leaves infinite-horizon `expectedIters` invariant
(`main.tex:269,358`). -/
theorem expectedIters_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N))
    (p : Fin N → ℝ) (m : ℕ → ℝ) (θ : ℕ → Fin N → ℝ) :
    expectedIters (p ∘ σ) m (fun k i ↦ θ k (σ i)) = expectedIters p m θ := by
  simp only [expectedIters_eq_sum, expectedItersAt_eq_tsum, failPrefixProb_eq_prod,
    Function.comp_apply]
  exact Equiv.sum_comp σ fun i ↦
    p i * ∑' j : ℕ, m j * ∏ k ∈ Finset.range j, Real.cos (θ k i) ^ 2

/-- Set of achievable expected iteration counts for feasible `(K + 1)`-step modified-method
configurations with nonnegative step counts. -/
def achievableModExpectedIters {N : ℕ} (K : ℕ) (p : Fin N → ℝ) (mLast : ℝ) : Set ℝ :=
  {E : ℝ | ∃ (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ),
    (∀ j, 0 ≤ m j) ∧ IsFeasibleConfig m θ ∧ E = modExpectedIters p m mLast θ}

/-- Permutation invariance of the achievable expected iteration counts (and hence of their infimum)
under arbitrary reorderings of the prior distribution `p` (`main.tex:269,358,362`). -/
theorem achievableModExpectedIters_comp_perm {N : ℕ} (K : ℕ) (σ : Equiv.Perm (Fin N))
    (p : Fin N → ℝ) (mLast : ℝ) :
    achievableModExpectedIters K (p ∘ σ) mLast = achievableModExpectedIters K p mLast := by
  ext E
  constructor
  · rintro ⟨m, θ, hm, hfeas, rfl⟩
    refine ⟨m, fun k i ↦ θ k (σ.symm i), hm, ?_, ?_⟩
    · exact (isFeasibleConfig_comp_perm σ.symm m θ).mpr hfeas
    · have h := modExpectedIters_comp_perm σ p m mLast (fun k i ↦ θ k (σ.symm i))
      simpa using h
  · rintro ⟨m, θ, hm, hfeas, rfl⟩
    refine ⟨m, fun k i ↦ θ k (σ i), hm, (isFeasibleConfig_comp_perm σ m θ).mpr hfeas, ?_⟩
    exact (modExpectedIters_comp_perm σ p m mLast θ).symm

/-- Exact permutation invariance of the infimum expected number of iterations
(`main.tex:269,358,362`). -/
theorem sInf_achievableModExpectedIters_comp_perm {N : ℕ} (K : ℕ) (σ : Equiv.Perm (Fin N))
    (p : Fin N → ℝ) (mLast : ℝ) :
    sInf (achievableModExpectedIters K (p ∘ σ) mLast) =
      sInf (achievableModExpectedIters K p mLast) := by
  rw [achievableModExpectedIters_comp_perm]

/-! ### Section 4.1: Continuous-to-Discrete Probability Discretization (Eq. (22)) -/

/-- Discrete probability distribution obtained from a continuous density `f` on `[0, 1]` via
Eq. (22) (`main.tex:266`): `p_i = ∫_{i/N}^{(i+1)/N} f(x) dx`. -/
def discretizeDensity (f : ℝ → ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  ∫ x in ((i : ℕ) : ℝ) / N..(((i : ℕ) + 1 : ℕ) : ℝ) / N, f x

/-- Nonnegativity of `discretizeDensity f N i` whenever `f ≥ 0` on `[0, 1]`. -/
theorem discretizeDensity_nonneg {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) (i : Fin N) :
    0 ≤ discretizeDensity f N i := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hab : ((i : ℕ) : ℝ) / N ≤ (((i : ℕ) + 1 : ℕ) : ℝ) / N := by
    apply div_le_div_of_nonneg_right _ hN0.le
    push_cast
    linarith
  refine intervalIntegral.integral_nonneg hab fun x hx ↦ hf x ?_
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / N := by positivity
  have h1 : (((i : ℕ) + 1 : ℕ) : ℝ) / N ≤ 1 := by
    rw [div_le_one hN0]
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact ⟨le_trans h0 hx.1, le_trans hx.2 h1⟩

/-- The discretized probabilities sum to `∫_0^1 f(x) dx` (Eq. (22), `main.tex:266`). -/
theorem sum_discretizeDensity_eq_integral {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    (hf : IntervalIntegrable f volume 0 1) :
    ∑ i : Fin N, discretizeDensity f N i = ∫ x in (0 : ℝ)..1, f x := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  have hint : ∀ k < N, IntervalIntegrable f volume (a k) (a (k + 1)) := by
    intro k hk
    have h0 : (0 : ℝ) ≤ a k := by positivity
    have h1 : a (k + 1) ≤ 1 := by
      rw [div_le_one hN0]
      exact_mod_cast Nat.succ_le_of_lt hk
    have hle : a k ≤ a (k + 1) := by
      apply div_le_div_of_nonneg_right _ hN0.le
      push_cast
      linarith
    exact hf.mono_set (by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc h0 h1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, div_self hN0.ne']
  rw [ha0, haN] at hsum
  simp only [discretizeDensity]
  rw [← hsum, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), f x) N]

/-- If `f` is an integrable probability density on `[0, 1]`, then `discretizeDensity f N` sums
to `1`. -/
theorem sum_discretizeDensity_eq_one {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    (hf_int : IntervalIntegrable f volume 0 1) (hf_one : ∫ x in (0 : ℝ)..1, f x = 1) :
    ∑ i : Fin N, discretizeDensity f N i = 1 := by
  rw [sum_discretizeDensity_eq_integral hN hf_int, hf_one]

/-- Power-law density `f_d(x) = (d + 1) x^d` on `[0, 1]` (`main.tex:269`, `d = 0, ..., 5`). -/
def powerLawDensity (d : ℕ) (x : ℝ) : ℝ :=
  ((d : ℝ) + 1) * x ^ d

/-- Power-law density is nonnegative on `[0, 1]`. -/
theorem powerLawDensity_nonneg (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ powerLawDensity d x := by
  rw [powerLawDensity]
  positivity

/-- Normalization `∫_0^1 (d + 1) x^d dx = 1`. -/
theorem integral_powerLawDensity_eq_one (d : ℕ) :
    ∫ x in (0 : ℝ)..1, powerLawDensity d x = 1 := by
  simp only [powerLawDensity]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  simp only [one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero]
  field_simp [hd]

/-- Closed-form discretized probabilities for `f_d(x) = (d + 1) x^d`:
`p_i = ((i + 1) / N)^{d+1} - (i / N)^{d+1}`. -/
theorem discretizeDensity_powerLaw (d N : ℕ) (i : Fin N) :
    discretizeDensity (powerLawDensity d) N i =
      ((((i : ℕ) + 1 : ℕ) : ℝ) / N) ^ (d + 1) - (((i : ℕ) : ℝ) / N) ^ (d + 1) := by
  simp only [discretizeDensity, powerLawDensity]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hd]

/-- For `d = 0` (`f(x) = 1`), Eq. (22) yields the uniform distribution `p_i = 1 / N`. -/
theorem discretizeDensity_powerLaw_zero {N : ℕ} (hN : 0 < N) (i : Fin N) :
    discretizeDensity (powerLawDensity 0) N i = (N : ℝ)⁻¹ := by
  rw [discretizeDensity_powerLaw]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hN0]
  ring

/-- Exact continuous variance of `powerLawDensity d` on `[0, 1]`:
`Var(X) = (d + 1) / ((d + 3) (d + 2)²)` (`main.tex:273`). -/
theorem variance_powerLawDensity (d : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ 2 * powerLawDensity d x) -
        (∫ x in (0 : ℝ)..1, x * powerLawDensity d x) ^ 2 =
      ((d : ℝ) + 1) / (((d : ℝ) + 3) * ((d : ℝ) + 2) ^ 2) := by
  have h1 : (fun x : ℝ ↦ x * powerLawDensity d x) = fun x ↦ ((d : ℝ) + 1) * x ^ (d + 1) := by
    funext x
    rw [powerLawDensity, pow_succ]
    ring
  have h2 : (fun x : ℝ ↦ x ^ 2 * powerLawDensity d x) = fun x ↦ ((d : ℝ) + 1) * x ^ (d + 2) := by
    funext x
    rw [powerLawDensity, pow_succ, pow_succ]
    ring
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
  have hd2 : ((d : ℝ) + 1 + 1) ≠ 0 := by positivity
  have hd3 : ((d : ℝ) + 2 + 1) ≠ 0 := by positivity
  have hd2' : ((d : ℝ) + 2) ≠ 0 := by positivity
  have hd3' : ((d : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hd2, hd3, hd2', hd3']
  ring

/-- Discrete variance `∑_i p_i i² - (∑_i p_i i)²` of a distribution `p` on `Fin N`
(`main.tex:273`). -/
def discreteVariance {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, p i * ((i : ℕ) : ℝ) ^ 2) - (∑ i : Fin N, p i * ((i : ℕ) : ℝ)) ^ 2

private lemma sum_range_nat_cast (N : ℕ) :
    ∑ i ∈ Finset.range N, (i : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_nat_cast_sq (N : ℕ) :
    ∑ i ∈ Finset.range N, (i : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact discrete variance `(N² - 1) / 12` of the uniform distribution on `{0, ..., N - 1}`
(`main.tex:273`). -/
theorem discreteVariance_uniform {N : ℕ} (hN : 0 < N) :
    discreteVariance (fun _ : Fin N ↦ (N : ℝ)⁻¹) = ((N : ℝ) ^ 2 - 1) / 12 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [discreteVariance, ← Finset.mul_sum, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ) ^ 2) N,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ)) N,
    sum_range_nat_cast_sq, sum_range_nat_cast]
  field_simp [hN0]
  ring

/-- Normalized truncated exponential density `f(x) = (c / (1 - e^{-c})) e^{-cx}` on `[0, 1]`
(`main.tex:269`, `c = 30`). -/
def expDensity (c : ℝ) (x : ℝ) : ℝ :=
  (c / (1 - Real.exp (-c))) * Real.exp (-c * x)

/-- Positivity of `expDensity c x` for `c > 0`. -/
theorem expDensity_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 < expDensity c x := by
  have hexp : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-c) := sub_pos.mpr hexp
  rw [expDensity]
  positivity

/-- Closed-form discretized probabilities for `expDensity c` (`c > 0`). -/
theorem discretizeDensity_exp {c : ℝ} (hc : 0 < c) (N : ℕ) (i : Fin N) :
    discretizeDensity (expDensity c) N i =
      (Real.exp (-c * (((i : ℕ) : ℝ) / N)) -
          Real.exp (-c * ((((i : ℕ) + 1 : ℕ) : ℝ) / N))) /
        (1 - Real.exp (-c)) := by
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc.ne'
  have hden : 1 - Real.exp (-c) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  simp only [discretizeDensity, expDensity]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := Real.exp) hnc, integral_exp, smul_eq_mul]
  field_simp [hc.ne', hden]
  ring

/-- Normalization `∫_0^1 expDensity c x dx = 1` for `c > 0`. -/
theorem integral_expDensity_eq_one {c : ℝ} (hc : 0 < c) :
    ∫ x in (0 : ℝ)..1, expDensity c x = 1 := by
  have h := discretizeDensity_exp hc 1 0
  have hden : 1 - Real.exp (-c) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  simpa [discretizeDensity, div_self hden] using h

/-- Normalized truncated half-normal density `f(x) = A e^{-cx²}` on `[0, 1]`
(`main.tex:269`, `c = 18`). -/
def halfNormalDensity (c : ℝ) (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, Real.exp (-c * t ^ 2))⁻¹ * Real.exp (-c * x ^ 2)

/-- The normalization integral `∫_0^1 e^{-ct²} dt` is strictly positive for every `c`. -/
theorem integral_exp_neg_sq_pos (c : ℝ) :
    0 < ∫ t in (0 : ℝ)..1, Real.exp (-c * t ^ 2) := by
  refine intervalIntegral.integral_pos (by norm_num) (by fun_prop)
    (fun x _ ↦ (Real.exp_pos _).le) ⟨0, by norm_num, Real.exp_pos _⟩

/-- Positivity of `halfNormalDensity c x`. -/
theorem halfNormalDensity_pos (c x : ℝ) :
    0 < halfNormalDensity c x := by
  rw [halfNormalDensity]
  exact mul_pos (inv_pos.mpr (integral_exp_neg_sq_pos c)) (Real.exp_pos _)

/-- Normalization `∫_0^1 halfNormalDensity c x dx = 1`. -/
theorem integral_halfNormalDensity_eq_one (c : ℝ) :
    ∫ x in (0 : ℝ)..1, halfNormalDensity c x = 1 := by
  simp only [halfNormalDensity]
  rw [intervalIntegral.integral_const_mul,
    inv_mul_cancel₀ (integral_exp_neg_sq_pos c).ne']

/-- Symmetric densities about `1/2` produce reflection-symmetric discretized probabilities
(`main.tex:269` normal vs. half-normal remark). -/
theorem discretizeDensity_symm_rev {g : ℝ → ℝ} (hsymm : ∀ x, g (1 - x) = g x)
    {N : ℕ} (hN : 0 < N) (i : Fin N) :
    discretizeDensity g N i.rev = discretizeDensity g N i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [discretizeDensity, discretizeDensity]
  have hsub := intervalIntegral.integral_comp_sub_left g (1 : ℝ)
    (a := ((i : ℕ) : ℝ) / N) (b := (((i : ℕ) + 1 : ℕ) : ℝ) / N)
  have hcomp : (fun x : ℝ ↦ g (1 - x)) = g := funext hsymm
  rw [hcomp] at hsub
  have ha : 1 - (((i : ℕ) + 1 : ℕ) : ℝ) / N = ((i.rev : ℕ) : ℝ) / N := by
    have hrev : (i.rev : ℕ) + ((i : ℕ) + 1) = N := by
      rw [Fin.val_rev]
      omega
    have hrevR : ((i.rev : ℕ) : ℝ) + (((i : ℕ) + 1 : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast hrev
    field_simp [hN0]
    linarith
  have hb : 1 - ((i : ℕ) : ℝ) / N = (((i.rev : ℕ) + 1 : ℕ) : ℝ) / N := by
    have hrev : ((i.rev : ℕ) + 1) + (i : ℕ) = N := by
      rw [Fin.val_rev]
      omega
    have hrevR : (((i.rev : ℕ) + 1 : ℕ) : ℝ) + ((i : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast hrev
    field_simp [hN0]
    linarith
  rw [ha, hb] at hsub
  exact hsub.symm

/-! ### Exact Global 2-Step Uniform Optimum and Non-Vacuity Witness for Section III -/

private lemma convexOn_cos_sq_sqrt :
    ConvexOn ℝ (Set.Icc 0 ((Real.pi / 2) ^ 2)) (fun u : ℝ ↦ Real.cos (Real.sqrt u) ^ 2) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.cos (Real.sqrt u) ^ 2)
      (Set.Icc 0 ((Real.pi / 2) ^ 2)) := by
    fun_prop
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) ((Real.pi / 2) ^ 2),
      HasDerivAt (fun t : ℝ ↦ Real.cos (Real.sqrt t) ^ 2)
        (-(Real.sin (2 * Real.sqrt u) / (2 * Real.sqrt u))) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
    have h1 := Real.hasDerivAt_sqrt hu0
    have h2 := h1.cos
    have h3 := h2.fun_pow 2
    convert h3 using 1
    rw [Real.sin_two_mul]
    field_simp [hsqrt_pos.ne']
    ring
  have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ Real.cos (Real.sqrt u) ^ 2)
      (interior (Set.Icc 0 ((Real.pi / 2) ^ 2))) := by
    rw [interior_Icc]
    exact fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (fun u : ℝ ↦ Real.cos (Real.sqrt u) ^ 2))
      (interior (Set.Icc 0 ((Real.pi / 2) ^ 2))) := by
    rw [interior_Icc]
    intro a ha b hb hab
    rw [(hderiv a ha).deriv, (hderiv b hb).deriv]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have ha_pos : 0 < a := ha.1
      have hb_pos : 0 < b := hb.1
      have ha_s : 0 < 2 * Real.sqrt a := by positivity
      have hb_s : 0 < 2 * Real.sqrt b := by positivity
      have hsq_pi : Real.sqrt ((Real.pi / 2) ^ 2) = Real.pi / 2 :=
        Real.sqrt_sq (by positivity)
      have ha_le : 2 * Real.sqrt a ≤ Real.pi := by
        have := Real.sqrt_le_sqrt ha.2.le
        linarith
      have hb_le : 2 * Real.sqrt b ≤ Real.pi := by
        have := Real.sqrt_le_sqrt hb.2.le
        linarith
      have h2lt : 2 * Real.sqrt a < 2 * Real.sqrt b := by
        have := Real.sqrt_lt_sqrt ha.1.le hlt
        linarith
      have hanti := strictAntiOn_sinc ⟨ha_s, ha_le⟩ ⟨hb_s, hb_le⟩ h2lt
      linarith
  exact MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hcont hdiff hmono

private lemma uniformTwoStepFactor_le_eval (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    uniformTwoStepFactor ≤ t / 2 + (Real.pi / 4) * Real.cos t ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ s / 2 + (Real.pi / 4) * Real.cos s ^ 2
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (1 / 2 - (Real.pi / 4) * Real.sin (2 * s)) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    have h2 : HasDerivAt (fun r : ℝ ↦ (Real.pi / 4) * Real.cos r ^ 2)
        (-((Real.pi / 4) * (2 * Real.cos s * Real.sin s))) s := by
      have hc := ((Real.hasDerivAt_cos s).fun_pow 2).const_mul (Real.pi / 4)
      convert hc using 1
      ring
    convert h1.fun_add h2 using 1
    rw [Real.sin_two_mul]
    ring
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h2pi_pos : 0 < 2 / Real.pi := by positivity
  have h2pi_le1 : 2 / Real.pi ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  set β₀ : ℝ := Real.arcsin (2 / Real.pi) / 2
  have hβ₀_pos : 0 < β₀ := by
    have := Real.arcsin_pos.mpr h2pi_pos
    dsimp [β₀]
    linarith
  have hβ₀_lt_pi4 : β₀ < Real.pi / 4 := by
    have hlt := Real.arcsin_lt_arcsin (x := 2 / Real.pi) (y := 1) (by linarith)
      ((div_lt_one (by positivity)).mpr (by linarith)) le_rfl
    rw [Real.arcsin_one] at hlt
    dsimp [β₀]
    linarith
  have hβ_eq : uniformOptAngle = Real.pi / 2 - β₀ := uniformOptAngle_eq
  have ⟨hβ_pi4, hβ_pi2, _⟩ := uniformOptAngle_bounds
  have ⟨_, hg_lt⟩ := uniformTwoStepFactor_bounds
  have hcont : Continuous φ := by fun_prop
  by_cases ht_lo : t ≤ β₀
  · have hmono : MonotoneOn φ (Set.Icc 0 β₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]
      intro s hs
      rw [(hφ_deriv s).deriv]
      have hsin_le : Real.sin (2 * s) ≤ 2 / Real.pi := by
        have hval : Real.sin (2 * β₀) = 2 / Real.pi := by
          have h2 : 2 * β₀ = Real.arcsin (2 / Real.pi) := by dsimp [β₀]; ring
          rw [h2, Real.sin_arcsin (by linarith) h2pi_le1]
        rw [← hval]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.1])
          (by linarith [hβ₀_lt_pi4]) (by linarith [hs.2])
      have hmul : (Real.pi / 4) * Real.sin (2 * s) ≤ (Real.pi / 4) * (2 / Real.pi) :=
        mul_le_mul_of_nonneg_left hsin_le (by positivity)
      have hsimp : (Real.pi / 4) * (2 / Real.pi) = 1 / 2 := by
        field_simp [Real.pi_ne_zero]
        ring
      linarith
    have h0le := hmono ⟨le_rfl, hβ₀_pos.le⟩ ⟨ht0, ht_lo⟩ ht0
    simp only [φ, Real.cos_zero, one_pow, mul_one, zero_div, zero_add] at h0le
    linarith
  · push Not at ht_lo
    by_cases ht_mid : t ≤ uniformOptAngle
    · have hanti : AntitoneOn φ (Set.Icc β₀ uniformOptAngle) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
          (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Icc]
        intro s hs
        rw [(hφ_deriv s).deriv]
        have hsin_ge : 2 / Real.pi ≤ Real.sin (2 * s) := by
          have hval : Real.sin (2 * β₀) = 2 / Real.pi := by
            have h2 : 2 * β₀ = Real.arcsin (2 / Real.pi) := by dsimp [β₀]; ring
            rw [h2, Real.sin_arcsin (by linarith) h2pi_le1]
          by_cases hs_half : 2 * s ≤ Real.pi / 2
          · rw [← hval]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hβ₀_pos]) hs_half
              (by linarith [hs.1])
          · push Not at hs_half
            rw [← Real.sin_pi_sub (2 * s), ← hval]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hβ₀_pos])
              (by linarith [hs_half]) (by linarith [hs.2, hβ_eq])
        have hmul : (Real.pi / 4) * (2 / Real.pi) ≤ (Real.pi / 4) * Real.sin (2 * s) :=
          mul_le_mul_of_nonneg_left hsin_ge (by positivity)
        have hsimp : (Real.pi / 4) * (2 / Real.pi) = 1 / 2 := by
          field_simp [Real.pi_ne_zero]
          ring
        linarith
      rw [uniformTwoStepFactor_eq]
      exact hanti ⟨ht_lo.le, ht_mid⟩ ⟨by linarith, le_rfl⟩ ht_mid
    · push Not at ht_mid
      have hmono : MonotoneOn φ (Set.Icc uniformOptAngle (Real.pi / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
          (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Icc]
        intro s hs
        rw [(hφ_deriv s).deriv]
        have hsin_le : Real.sin (2 * s) ≤ 2 / Real.pi := by
          rw [← sin_two_mul_uniformOptAngle, ← Real.sin_pi_sub (2 * s),
            ← Real.sin_pi_sub (2 * uniformOptAngle)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.2]) (by linarith)
            (by linarith [hs.1])
        have hmul : (Real.pi / 4) * Real.sin (2 * s) ≤ (Real.pi / 4) * (2 / Real.pi) :=
          mul_le_mul_of_nonneg_left hsin_le (by positivity)
        have hsimp : (Real.pi / 4) * (2 / Real.pi) = 1 / 2 := by
          field_simp [Real.pi_ne_zero]
          ring
        linarith
      rw [uniformTwoStepFactor_eq]
      exact hmono ⟨le_rfl, hβ_pi2.le⟩ ⟨ht_mid.le, ht1⟩ ht_mid.le

private lemma modExpectedItersAt_one {N : ℕ} (m : Fin 1 → ℝ) (mLast : ℝ)
    (θ : Fin 1 → Fin N → ℝ) (i : Fin N) :
    modExpectedItersAt m mLast θ i = m 0 + mLast * Real.cos (θ 0 i) ^ 2 := by
  rw [modExpectedItersAt_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_one,
    modStepCount_castSucc, modStepCount_last, modFailPrefixProb_last, Fin.prod_univ_one]
  have h0 : modFailPrefixProb θ i (0 : Fin 1).castSucc = 1 := modFailPrefixProb_zero θ i
  rw [h0, mul_one]

/-- **Exact Global 2-Step Uniform Minimum** (`K = 1`): for every `N ≥ 1` and every feasible
2-step configuration `(m, θ)` with `m 0 ≥ 0`, the uniform-prior expected number of iterations
is at least `uniformTwoStepFactor * √N`, achieved at `m* 0 = (β* / 2) √N`, `θ* 0 i = β*`. -/
theorem uniform_twoStep_global_min {N : ℕ} (hN : 0 < N) :
    let p : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    let mStar : Fin 1 → ℝ := fun _ ↦ (uniformOptAngle / 2) * Real.sqrt N
    let θStar : Fin 1 → Fin N → ℝ := fun _ _ ↦ uniformOptAngle
    IsFeasibleConfig mStar θStar ∧
      modExpectedIters p mStar (groverFinalIters N) θStar =
        uniformTwoStepFactor * Real.sqrt N ∧
      ∀ (m : Fin 1 → ℝ) (θ : Fin 1 → Fin N → ℝ),
        0 ≤ m 0 → IsFeasibleConfig m θ →
        uniformTwoStepFactor * Real.sqrt N ≤
          modExpectedIters p m (groverFinalIters N) θ := by
  dsimp only
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  let p : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  let mStar : Fin 1 → ℝ := fun _ ↦ (uniformOptAngle / 2) * Real.sqrt N
  let θStar : Fin 1 → Fin N → ℝ := fun _ _ ↦ uniformOptAngle
  have hModEval : ∀ (m : Fin 1 → ℝ) (θ : Fin 1 → Fin N → ℝ),
      modExpectedIters p m (groverFinalIters N) θ =
        m 0 + (Real.pi / 4) * Real.sqrt N * ((N : ℝ)⁻¹ * ∑ i : Fin N, Real.cos (θ 0 i) ^ 2) := by
    intro m θ
    simp only [modExpectedIters_eq_sum, modExpectedItersAt_one, groverFinalIters_eq, p]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_add]
    have hcancel : (N : ℝ)⁻¹ * ((N : ℝ) * m 0) = m 0 := by field_simp [hN0.ne']
    rw [hcancel]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [isFeasibleConfig_iff]
    intro j
    fin_cases j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 4 * (uniformOptAngle / 2 * Real.sqrt N) ^ 2 = uniformOptAngle ^ 2 * Real.sqrt N ^ 2 := by
      ring
    rw [this, hsqN, mul_comm]
  · rw [hModEval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      uniformTwoStepFactor_eq]
    field_simp [hN0.ne']
  · intro m θ hm0 hfeas
    rw [hModEval]
    let θ' : Fin N → ℝ := fun i ↦ min |θ 0 i| (Real.pi / 2)
    have hθ'_nonneg : ∀ i, 0 ≤ θ' i := fun i ↦ le_min (abs_nonneg _) (by positivity)
    have hθ'_le_pi2 : ∀ i, θ' i ≤ Real.pi / 2 := fun i ↦ min_le_right _ _
    have hθ'_sq_le : ∀ i, θ' i ^ 2 ≤ θ 0 i ^ 2 := by
      intro i
      have h1 : θ' i ≤ |θ 0 i| := min_le_left _ _
      have h2 : θ' i ^ 2 ≤ |θ 0 i| ^ 2 := by nlinarith [hθ'_nonneg i, h1]
      rwa [sq_abs] at h2
    have hcos_le : ∀ i, Real.cos (θ' i) ^ 2 ≤ Real.cos (θ 0 i) ^ 2 := by
      intro i
      by_cases hle : |θ 0 i| ≤ Real.pi / 2
      · have heq : θ' i = |θ 0 i| := min_eq_left hle
        rw [heq, Real.cos_abs]
      · have heq : θ' i = Real.pi / 2 := min_eq_right (le_of_not_ge hle)
        rw [heq, Real.cos_pi_div_two, zero_pow two_ne_zero]
        exact sq_nonneg _
    set uBar : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, θ' i ^ 2
    have huBar_nonneg : 0 ≤ uBar := by
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have huBar_le_pi2 : uBar ≤ (Real.pi / 2) ^ 2 := by
      have hsum_le : ∑ i : Fin N, θ' i ^ 2 ≤ (N : ℝ) * (Real.pi / 2) ^ 2 := by
        calc
          ∑ i : Fin N, θ' i ^ 2 ≤ ∑ _i : Fin N, (Real.pi / 2) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [hθ'_nonneg i, hθ'_le_pi2 i]
          _ = (N : ℝ) * (Real.pi / 2) ^ 2 := by simp
      calc
        uBar = (N : ℝ)⁻¹ * ∑ i : Fin N, θ' i ^ 2 := rfl
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (Real.pi / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (Real.pi / 2) ^ 2 := by field_simp [hN0.ne']
    set t : ℝ := Real.sqrt uBar
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht1 : t ≤ Real.pi / 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
      exact Real.sqrt_le_sqrt huBar_le_pi2
    have hconstraint : ∑ i : Fin N, θ 0 i ^ 2 = 4 * m 0 ^ 2 :=
      (isFeasibleConfig_iff m θ).mp hfeas 0
    have hm_ge : (t / 2) * Real.sqrt N ≤ m 0 := by
      have hsq_le : ((t / 2) * Real.sqrt N) ^ 2 ≤ m 0 ^ 2 := by
        have ht2 : t ^ 2 = uBar := Real.sq_sqrt huBar_nonneg
        have h1 : uBar ≤ (N : ℝ)⁻¹ * (4 * m 0 ^ 2) := by
          rw [← hconstraint]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hθ'_sq_le i)
            (by positivity)
        have h2 : ((t / 2) * Real.sqrt N) ^ 2 = uBar * (N : ℝ) / 4 := by
          rw [mul_pow, div_pow, ht2, hsqN]
          ring
        rw [h2]
        have h3 : uBar * (N : ℝ) ≤ 4 * m 0 ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 hN0.le
          field_simp [hN0.ne'] at this
          linarith
        linarith
      nlinarith [mul_nonneg (div_nonneg ht0 (by norm_num : (0 : ℝ) ≤ 2)) hsN.le, hm0]
    have hjensen :
        Real.cos t ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, Real.cos (θ' i) ^ 2 := by
      have hconv := convexOn_cos_sq_sqrt.map_sum_le
        (t := (Finset.univ : Finset (Fin N)))
        (w := fun _ ↦ (N : ℝ)⁻¹)
        (p := fun i ↦ θ' i ^ 2)
        (fun _ _ ↦ by positivity)
        (by simp [mul_inv_cancel₀ hN0.ne'])
        (fun i _ ↦ ⟨sq_nonneg _, by nlinarith [hθ'_nonneg i, hθ'_le_pi2 i]⟩)
      have hsum_eq : ∑ i : Fin N, (N : ℝ)⁻¹ • θ' i ^ 2 = uBar := by
        simp [uBar, Finset.mul_sum]
      have hrhs_eq :
          ∑ i : Fin N, (N : ℝ)⁻¹ • Real.cos (Real.sqrt (θ' i ^ 2)) ^ 2 =
            (N : ℝ)⁻¹ * ∑ i : Fin N, Real.cos (θ' i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_eq_mul, Real.sqrt_sq (hθ'_nonneg i)]
      rw [hsum_eq, hrhs_eq] at hconv
      exact hconv
    have hcos_avg :
        Real.cos t ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, Real.cos (θ 0 i) ^ 2 :=
      le_trans hjensen (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcos_le i)
        (by positivity))
    have h1d := uniformTwoStepFactor_le_eval t ht0 ht1
    have hscaled :
        uniformTwoStepFactor * Real.sqrt N ≤
          (t / 2 + (Real.pi / 4) * Real.cos t ^ 2) * Real.sqrt N :=
      mul_le_mul_of_nonneg_right h1d hsN.le
    nlinarith [mul_le_mul_of_nonneg_left hcos_avg (by positivity : 0 ≤ (Real.pi / 4) * Real.sqrt N)]

/-- **Unconditional non-degenerate joint-hypothesis non-vacuity witness** for the main Section III
optimality theorem `localExtr_satisfiesOptimalityConditions` (`N = 2, K = 1`, uniform prior,
global constrained local minimizer with positive `m*`, `θ* ∈ (0, π/2)`, and unique positive
Lagrange multiplier `λ*`). -/
theorem optimality_nonvacuity_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let mStar : Fin 1 → ℝ := fun _ ↦ (uniformOptAngle / 2) * Real.sqrt 2
    let θStar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ uniformOptAngle
    IsFeasibleConfig mStar θStar ∧
      (∀ j, mStar j ≠ 0 ∨ ∃ i, θStar j i ≠ 0) ∧
      IsLocalExtrOn (fun y : ModConfig 2 1 ↦ modExpectedIters p y.1 (groverFinalIters 2) y.2)
        {y | IsFeasibleConfig y.1 y.2} (mStar, θStar) ∧
      ∃! lam : Fin 1 → ℝ, SatisfiesOptimalityConditions p (groverFinalIters 2) mStar θStar lam := by
  dsimp only
  have hmin := uniform_twoStep_global_min (N := 2) (by omega)
  dsimp only at hmin
  simp only [Nat.cast_ofNat] at hmin
  set p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set mStar : Fin 1 → ℝ := fun _ ↦ (uniformOptAngle / 2) * Real.sqrt 2
  set θStar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ uniformOptAngle
  have ⟨_, _, hβ_1⟩ := uniformOptAngle_bounds
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hm_pos : 0 < mStar 0 := by positivity
  have hp_eq : p = fun _ : Fin 2 ↦ (2 : ℝ)⁻¹ := by
    funext i
    norm_num [p]
  have hreg : ∀ j : Fin 1, mStar j ≠ 0 ∨ ∃ i : Fin 2, θStar j i ≠ 0 := by
    intro j
    fin_cases j
    exact Or.inl hm_pos.ne'
  have hlocalMin :
      IsLocalMinOn (fun y : ModConfig 2 1 ↦ modExpectedIters p y.1 (groverFinalIters 2) y.2)
        {y | IsFeasibleConfig y.1 y.2} (mStar, θStar) := by
    have hopen : IsOpen {y : ModConfig 2 1 | 0 < y.1 0} :=
      isOpen_lt continuous_const ((continuous_apply 0).comp continuous_fst)
    have hnhd : {y : ModConfig 2 1 | 0 < y.1 0} ∈ 𝓝 (mStar, θStar) :=
      hopen.mem_nhds hm_pos
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [nhdsWithin_le_nhds hnhd, self_mem_nhdsWithin] with y hy_pos hy_feas
    rw [hp_eq]
    rw [hmin.2.1]
    exact hmin.2.2 y.1 y.2 hy_pos.le hy_feas
  have hextr :
      IsLocalExtrOn (fun y : ModConfig 2 1 ↦ modExpectedIters p y.1 (groverFinalIters 2) y.2)
        {y | IsFeasibleConfig y.1 y.2} (mStar, θStar) := Or.inl hlocalMin
  exact ⟨hmin.1, hreg, hextr,
    localExtr_satisfiesOptimalityConditions p (groverFinalIters 2) hmin.1 hreg hextr⟩

/-! ### Core Paper Improvement Theorems (Abstract, Section IV.2, Section V) -/

/-- **Strict improvement over exact Grover `(π/4) √N` for every prior distribution `p`**
(`main.tex:81,100,304`): for every `N ≥ 1`, every `K ≥ 1`, and every probability distribution `p`
on `Fin N`, there exists a feasible `(K + 1)`-step modified-method strategy with expected
iterations equal to `uniformTwoStepFactor * √N < groverFinalIters N`. -/
theorem exists_feasible_lt_grover {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {p : Fin N → ℝ} (hp_sum : ∑ i : Fin N, p i = 1) :
    ∃ (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ),
      (∀ j, 0 ≤ m j) ∧
      IsFeasibleConfig m θ ∧
      modExpectedIters p m (groverFinalIters N) θ = uniformTwoStepFactor * Real.sqrt N ∧
      modExpectedIters p m (groverFinalIters N) θ < groverFinalIters N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  have ⟨_, _, hβ_1⟩ := uniformOptAngle_bounds
  have ⟨_, hg_lt⟩ := uniformTwoStepFactor_bounds
  -- Place the optimal single uniform step at index `0` and zero steps at `j > 0`.
  let m : Fin K → ℝ := fun j ↦ if (j : ℕ) = 0 then (uniformOptAngle / 2) * Real.sqrt N else 0
  let θ : Fin K → Fin N → ℝ := fun j _ ↦ if (j : ℕ) = 0 then uniformOptAngle else 0
  have hm_nonneg : ∀ j, 0 ≤ m j := by
    intro j
    by_cases hj : (j : ℕ) = 0
    · simp only [m, hj, ↓reduceIte]
      positivity
    · simp [m, hj]
  have hfeas : IsFeasibleConfig m θ := by
    rw [isFeasibleConfig_iff]
    intro j
    by_cases hj : (j : ℕ) = 0
    · simp only [m, θ, hj, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h4 : 4 * (uniformOptAngle / 2 * Real.sqrt N) ^ 2 =
          uniformOptAngle ^ 2 * Real.sqrt N ^ 2 := by ring
      rw [h4, hsqN, mul_comm]
    · simp [m, θ, hj]
  have hE : modExpectedIters p m (groverFinalIters N) θ = uniformTwoStepFactor * Real.sqrt N := by
    have hAt : ∀ i : Fin N,
        modExpectedItersAt m (groverFinalIters N) θ i = uniformTwoStepFactor * Real.sqrt N := by
      intro i
      rw [modExpectedItersAt_eq_sum, Fin.sum_univ_castSucc, modStepCount_last]
      have hsum_m :
          ∑ j : Fin K, modStepCount m (groverFinalIters N) j.castSucc *
              modFailPrefixProb θ i j.castSucc =
            (uniformOptAngle / 2) * Real.sqrt N := by
        rw [Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
        · rw [modStepCount_castSucc]
          have h0 : modFailPrefixProb θ i (⟨0, hK⟩ : Fin K).castSucc = 1 := by
            change modFailPrefixProb θ i 0 = 1
            exact modFailPrefixProb_zero θ i
          rw [h0, mul_one]
          simp [m]
        · intro j _ hj
          have hjval : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [m, hjval]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hprod_last : modFailPrefixProb θ i (Fin.last K) = Real.cos uniformOptAngle ^ 2 := by
        rw [modFailPrefixProb_last, Finset.prod_eq_single (⟨0, hK⟩ : Fin K)]
        · simp [θ]
        · intro j _ hj
          have hjval : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [θ, hjval, Real.cos_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum_m, hprod_last, groverFinalIters_eq, uniformTwoStepFactor_eq]
      ring
    simp only [modExpectedIters_eq_sum, hAt, ← Finset.sum_mul, hp_sum, one_mul]
  refine ⟨m, θ, hm_nonneg, hfeas, hE, ?_⟩
  rw [hE, groverFinalIters_eq]
  exact mul_lt_mul_of_pos_right hg_lt hsN

/-- **Strict improvement for every non-uniform prior distribution over the uniform optimum**
(`main.tex:81,304-306,362`): for every `N ≥ 2` and every non-uniform probability distribution `p`
on `Fin N`, there exists a feasible 2-step generic search configuration `(m, θ)` (with `m 0 > 0`
and `θ 0 i ∈ (0, π/2)`) whose expected number of iterations is strictly smaller than the exact
2-step uniform global optimum `uniformTwoStepFactor * √N` (and hence strictly smaller than exact
Grover's `(π/4) √N`). -/
theorem exists_feasible_lt_uniform_opt_of_nonuniform {N : ℕ} (hN : 2 ≤ N)
    {p : Fin N → ℝ} (hp_sum : ∑ i : Fin N, p i = 1) (hp_nonunif : ∃ i : Fin N, p i ≠ (N : ℝ)⁻¹) :
    ∃ (m : Fin 1 → ℝ) (θ : Fin 1 → Fin N → ℝ),
      0 < m 0 ∧
      (∀ i : Fin N, 0 < θ 0 i ∧ θ 0 i < Real.pi / 2) ∧
      IsFeasibleConfig m θ ∧
      modExpectedIters p m (groverFinalIters N) θ < uniformTwoStepFactor * Real.sqrt N := by
  have hNpos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  have ⟨hβ_pi4, hβ_pi2, hβ_1⟩ := uniformOptAngle_bounds
  set β : ℝ := uniformOptAngle
  have hβ_pos : 0 < β := by linarith
  let v : Fin N → ℝ := fun i ↦ p i - (N : ℝ)⁻¹
  have hv_sum : ∑ i : Fin N, v i = 0 := by
    simp [v, Finset.sum_sub_distrib, hp_sum, mul_inv_cancel₀ hN0.ne']
  set S : ℝ := ∑ i : Fin N, v i ^ 2
  have hS_pos : 0 < S := by
    obtain ⟨i₀, hi₀⟩ := hp_nonunif
    have hvi₀ : v i₀ ≠ 0 := sub_ne_zero.mpr hi₀
    have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hvi₀) hle
  have hpv_eq : ∑ i : Fin N, p i * v i = S := by
    have hrew : ∑ i : Fin N, v i ^ 2 =
        (∑ i : Fin N, p i * v i) - (N : ℝ)⁻¹ * ∑ i : Fin N, v i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v]
      ring
    rw [hv_sum, mul_zero, sub_zero] at hrew
    exact hrew.symm
  set R : ℝ := Real.sqrt N * β
  have hR_pos : 0 < R := mul_pos hsN hβ_pos
  have hR_sq : R ^ 2 = (N : ℝ) * β ^ 2 := by
    rw [mul_pow, hsqN]
  let ρ : ℝ → ℝ := fun t ↦ Real.sqrt ((N : ℝ) * β ^ 2 + t ^ 2 * S)
  let θPath : ℝ → Fin N → ℝ := fun t i ↦ (R / ρ t) * (β + t * v i)
  let mStar : Fin 1 → ℝ := fun _ ↦ (β / 2) * Real.sqrt N
  have hsum_path : ∀ t : ℝ, ∑ i : Fin N, (β + t * v i) ^ 2 = (N : ℝ) * β ^ 2 + t ^ 2 * S := by
    intro t
    have hexp : ∑ i : Fin N, (β + t * v i) ^ 2 =
        (∑ _i : Fin N, β ^ 2) + (2 * β * t) * (∑ i : Fin N, v i) +
          t ^ 2 * (∑ i : Fin N, v i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hexp, hv_sum, mul_zero, add_zero]
    simp [S]
  have hρ_pos : ∀ t : ℝ, 0 < ρ t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
  have hρ_zero : ρ 0 = R := by
    simp only [ρ, zero_pow two_ne_zero, zero_mul, add_zero, ← hR_sq, Real.sqrt_sq hR_pos.le]
  have hfeas_path : ∀ t : ℝ, IsFeasibleConfig mStar (fun _ ↦ θPath t) := by
    intro t
    rw [isFeasibleConfig_iff]
    intro j
    fin_cases j
    have hpos : 0 < (N : ℝ) * β ^ 2 + t ^ 2 * S := by positivity
    have hsum :
        ∑ i : Fin N, θPath t i ^ 2 =
          (R / ρ t) ^ 2 * ∑ i : Fin N, (β + t * v i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [θPath]
      ring
    rw [hsum, hsum_path t, div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne', hR_sq]
    simp only [mStar]
    have h4 : 4 * (β / 2 * Real.sqrt N) ^ 2 = β ^ 2 * Real.sqrt N ^ 2 := by ring
    rw [h4, hsqN, mul_comm]
  have hρ_deriv : HasDerivAt ρ 0 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * β ^ 2 + t ^ 2 * S) 0 0 := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using (hasDerivAt_const (0 : ℝ) ((N : ℝ) * β ^ 2)).fun_add (hsq.mul_const S)
    have hsq_ne : (N : ℝ) * β ^ 2 + (0 : ℝ) ^ 2 * S ≠ 0 := by positivity
    have hcomp := (Real.hasDerivAt_sqrt hsq_ne).comp 0 hinner
    convert hcomp using 1
    · rfl
    · ring
  have hratio_deriv : HasDerivAt (fun t : ℝ ↦ R / ρ t) 0 0 := by
    have hinv := hρ_deriv.inv (by rw [hρ_zero]; exact hR_pos.ne')
    have hmul := hinv.const_mul R
    simpa [div_eq_mul_inv] using hmul
  have hθ_deriv : ∀ i : Fin N, HasDerivAt (fun t : ℝ ↦ θPath t i) (v i) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ β + t * v i) (v i) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) β).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v i))
    have hmul := hratio_deriv.fun_mul hlin
    simpa [θPath, hρ_zero, div_self hR_pos.ne'] using hmul
  let f : ℝ → ℝ := fun t ↦ modExpectedIters p mStar (groverFinalIters N) (fun _ ↦ θPath t)
  have hf_eq : ∀ t : ℝ,
      f t = mStar 0 + (Real.pi / 4) * Real.sqrt N *
        ∑ i : Fin N, p i * Real.cos (θPath t i) ^ 2 := by
    intro t
    simp only [f, modExpectedIters_eq_sum, modExpectedItersAt_one, groverFinalIters_eq, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hf_zero : f 0 = uniformTwoStepFactor * Real.sqrt N := by
    rw [hf_eq]
    have hθ0 : ∀ i : Fin N, θPath 0 i = β := fun i ↦ by
      simp [θPath, hρ_zero, div_self hR_pos.ne']
    simp only [hθ0, ← Finset.sum_mul, hp_sum, one_mul, mStar, uniformTwoStepFactor_eq, β]
    ring
  have hf_deriv : HasDerivAt f (-(Real.sqrt N / 2) * S) 0 := by
    have hsum_d :
        HasDerivAt (fun t : ℝ ↦ ∑ i : Fin N, p i * Real.cos (θPath t i) ^ 2)
          (-(2 / Real.pi) * S) 0 := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          HasDerivAt (fun t : ℝ ↦ p i * Real.cos (θPath t i) ^ 2)
            (-(2 / Real.pi) * (p i * v i)) 0 := by
        intro i _
        have hθ0 : θPath 0 i = β := by simp [θPath, hρ_zero, div_self hR_pos.ne']
        have hcos := (hθ_deriv i).cos
        have hsq := (hcos.fun_pow 2).const_mul (p i)
        convert hsq using 1
        rw [hθ0]
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        have hcs : Real.cos β * Real.sin β = 1 / Real.pi := cos_mul_sin_uniformOptAngle
        calc
          -(2 / Real.pi) * (p i * v i) = p i * (-(2 * (Real.cos β * Real.sin β)) * v i) := by
            rw [hcs]; ring
          _ = p i * (2 * Real.cos β * (-Real.sin β * v i)) := by ring
      have h := HasDerivAt.fun_sum hterm
      simpa [← Finset.mul_sum, hpv_eq] using h
    have hscaled := (hasDerivAt_const (0 : ℝ) (mStar 0)).fun_add
      (hsum_d.const_mul ((Real.pi / 4) * Real.sqrt N))
    have hfun : (fun t ↦ mStar 0 + (Real.pi / 4) * Real.sqrt N *
        ∑ i : Fin N, p i * Real.cos (θPath t i) ^ 2) = f := funext (fun t ↦ (hf_eq t).symm)
    rw [hfun] at hscaled
    convert hscaled using 1
    field_simp [Real.pi_ne_zero]
    ring
  -- By negative derivative at `0`, `f t < f 0` for all sufficiently small `t > 0`.
  have hneg : -(Real.sqrt N / 2) * S < 0 := by
    have hpos : 0 < (Real.sqrt N / 2) * S := by positivity
    linarith
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf_deriv
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f t < f 0 := by
    have hlt_zero : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t⁻¹ • (f (0 + t) - f 0) < 0 :=
      hslope.eventually (gt_mem_nhds hneg)
    have hgt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
    have hsub := Filter.Eventually.filter_mono
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht ↦ ne_of_gt ht))
      hlt_zero
    filter_upwards [hgt, hsub] with t ht hst
    simp only [smul_eq_mul, zero_add] at hst
    have hmul := mul_neg_of_pos_of_neg ht hst
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
    linarith
  have hev_bounds :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin N, 0 < θPath t i ∧ θPath t i < Real.pi / 2 := by
    have hcont_i : ∀ i : Fin N, ContinuousAt (fun t ↦ θPath t i) 0 := fun i ↦
      (hθ_deriv i).continuousAt
    have hall : ∀ i : Fin N, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 < θPath t i ∧ θPath t i < Real.pi / 2 := by
      intro i
      have hθ0 : θPath 0 i = β := by simp [θPath, hρ_zero, div_self hR_pos.ne']
      have hmem : Set.Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝 (θPath 0 i) :=
        Ioo_mem_nhds (by rw [hθ0]; exact hβ_pos) (by rw [hθ0]; exact hβ_pi2)
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hcont_i i).eventually hmem)
    exact Filter.eventually_all.mpr hall
  have hnonempty : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  obtain ⟨t, ht_lt, ht_bounds⟩ := (hev_neg.and hev_bounds).exists
  refine ⟨mStar, fun _ ↦ θPath t, by positivity, ht_bounds, hfeas_path t, ?_⟩
  rwa [hf_zero] at ht_lt

end

end Papers.arxiv_2207_10770
