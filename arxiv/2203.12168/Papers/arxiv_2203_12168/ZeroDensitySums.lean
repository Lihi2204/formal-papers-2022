module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiumin Ren, Wei Zhang, "Averages of
   exponential twists of the von Mangoldt function", arXiv:2203.12168,
   https://arxiv.org/abs/2203.12168, DOI: https://doi.org/10.1017/S0004972722000430. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.RiemannHypothesis.ZeroDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import PaperLib.NumberTheory.LFunctions.KorobovZeroFree
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Density Moment Estimates and Korobov–Vinogradov Sub-Exponential Saving

This module formalizes the zero-counting moment bounds, low- and high-ordinate weighted sums over
nontrivial zeros of the Riemann zeta function, and the Korobov–Vinogradov sub-exponential saving
in Section 2 of Ren and Zhang (`arXiv:2203.12168`), proved under standard Lean axioms.

Given a zero-density estimate `RiemannZeta.HasZeroDensityBound A B` of the form
$N(\sigma, T) \ll T^{A(1 - \sigma)} (\log T)^B$ together with the Korobov–Vinogradov zero-free
region $\sigma \le \sigma_0(T) = 1 - c_0 (\log T)^{-2/3} (\log \log T)^{-1/3}$, we establish:

1. An exact Fubini / Stieltjes identity expressing
   $\sum_{\rho \in [1/2, 1] \times [-U, U]} x^{\Re\rho}$ (counted with multiplicity) in terms of
   $N(1/2, U) x^{1/2}$ and $\log x \int_{1/2}^{\sigma_0} N(\sigma, U) x^\sigma\,d\sigma$.
2. A general zero-moment upper bound over $[0, 1] \times [-U, U]$ for $2 \le U \le T$ and
   $T \ge 3$.
3. Weighted low-ordinate and dyadic high-ordinate zero-sum bounds at cutoff
   $U_0 = 4(1 + \theta \pi k |\alpha| (2x)^\theta)$ and height $T = x$ (including the upper
   dyadic endpoint term $x^{(A - 1)/2}$ near $\sigma = 1/2$ where $A(1 - \sigma) \ge 1$).
4. Elementary asymptotic domination estimates and the unified sub-exponential saving
   $O(k^{-1/2} x^{1 - \theta/2} \exp(-c_0 (\log x)^{1/3 - \varepsilon}))$ for $2 \le A \le 12/5$
   and $1 \le k < x^{1/A - \theta - \varepsilon}$.

## Main declarations

- `Papers.arxiv_2203_12168.zeroDensityExponent`,
  `Papers.arxiv_2203_12168.zeroDensityExponent_def`,
  `Papers.arxiv_2203_12168.zeroDensityExponent_apply`: the exponent
  $g(\sigma) = \sigma + \theta A (1 - \sigma) - \theta / 2$.
- `Papers.arxiv_2203_12168.sum_rpow_re_zetaZerosInBox_half_eq`: exact integral representation
  of the zero moment on $[1/2, \sigma_0]$.
- `Papers.arxiv_2203_12168.exists_sum_rpow_re_zetaZerosInBox_le`: zero-moment upper bound under
  `RiemannZeta.HasZeroDensityBound` and the Korobov–Vinogradov zero-free region.
- `Papers.arxiv_2203_12168.exists_low_ordinate_zero_sum_le`: weighted low-ordinate zero-sum
  bound below $4(1 + \theta \pi k |\alpha| (2x)^\theta)$.
- `Papers.arxiv_2203_12168.exists_high_ordinate_zero_sum_le`: dyadic high-ordinate zero-sum
  bound above $4(1 + \theta \pi k |\alpha| (2x)^\theta)$.
- `Papers.arxiv_2203_12168.exists_combined_ordinate_zero_sum_le`: combined low- and
  high-ordinate zero-sum bound with shared Korobov–Vinogradov constant.
- `Papers.arxiv_2203_12168.exists_rpow_neg_mul_log_rpow_le_exp_neg`,
  `Papers.arxiv_2203_12168.exists_log_rpow_mul_exp_korobov_le_exp_neg`: asymptotic domination
  of polynomial and Korobov–Vinogradov factors by $\exp(-c_0 (\log x)^{1/3 - \varepsilon})$.
- `Papers.arxiv_2203_12168.exists_zeroSums_le_korobov_of_hasZeroDensityBound`,
  `Papers.arxiv_2203_12168.exists_zeroSums_le_subexp_of_hasZeroDensityBound`: unified
  Korobov–Vinogradov saving for the combined low- and high-ordinate zero sums when
  $2 \le A \le 12/5$ and $1 \le k < x^{1/A - \theta - \varepsilon}$.

## Source correspondence

- `main.tex` (lines 264--267, definition of $g(\sigma)$):
  `zeroDensityExponent`, `zeroDensityExponent_def`, `zeroDensityExponent_apply`.
- `main.tex` (lines 230--247, Stieltjes zero-moment bound):
  `sum_rpow_re_zetaZerosInBox_half_eq`, `exists_sum_rpow_re_zetaZerosInBox_le`.
- `main.tex` (lines 249--255, low-ordinate zero sum):
  `exists_low_ordinate_zero_sum_le`.
- `main.tex` (lines 257--275, dyadic high-ordinate and combined
  zero sums): `exists_high_ordinate_zero_sum_le`, `exists_combined_ordinate_zero_sum_le`.
- `main.tex` (lines 277--294, sub-exponential saving):
  `exists_rpow_neg_mul_log_rpow_le_exp_neg`, `exists_log_rpow_mul_exp_korobov_le_exp_neg`,
  `exists_zeroSums_le_korobov_of_hasZeroDensityBound`,
  `exists_zeroSums_le_subexp_of_hasZeroDensityBound`.

## Formalization notes

- **Dyadic high-ordinate endpoint term ($x^{(A - 1) / 2}$)**: In `main.tex` (lines 257--263), the
  dyadic high-ordinate sum is bounded by replacing $T_1$ with the lower cutoff $k x^\theta$ across
  all $\sigma \in [1/2, \sigma_0]$. However, near $\sigma = 1/2$ the exponent $A(1 - \sigma) - 1$
  of $T_1$ equals $A / 2 - 1 \ge 0$ for $A \ge 2$ (strictly positive for Huxley's $A = 12/5$), so
  $T_1^{A/2 - 1} x^{1/2}$ is maximized at the upper dyadic endpoint $T_1 = x$, contributing
  $x^{(A - 1) / 2}$. Both `exists_high_ordinate_zero_sum_le` and
  `exists_combined_ordinate_zero_sum_le` explicitly include $x^{(A - 1) / 2}$; for
  $2 \le A \le 12/5$ and $1 \le k < x^{1/A - \theta - \varepsilon}$, this term satisfies
  $x^{(A - 1) / 2} \le k^{-1/2} x^{1 - \theta/2} x^{-11/120}$ and is absorbed into the final
  sub-exponential bound without affecting Theorem 1.1 or Theorem 1.2.
-/

public section

namespace Papers.arxiv_2203_12168

open Finset MeasureTheory

/-- Exponent $g(\sigma) = \sigma + \theta A (1 - \sigma) - \theta / 2$ governing the $x$-power in
weighted zero-density sums over the critical strip. -/
noncomputable def zeroDensityExponent (A θ σ : ℝ) : ℝ :=
  σ + θ * A * (1 - σ) - θ / 2

/-- Function-level expansion of `zeroDensityExponent`. -/
theorem zeroDensityExponent_def :
    zeroDensityExponent = fun A θ σ ↦ σ + θ * A * (1 - σ) - θ / 2 := by rfl

/-- Pointwise evaluation of `zeroDensityExponent`. -/
@[simp]
theorem zeroDensityExponent_apply (A θ σ : ℝ) :
    zeroDensityExponent A θ σ = σ + θ * A * (1 - σ) - θ / 2 := by rfl

private lemma zetaZeroCount_eq_sum (σ T : ℝ) :
    RiemannZeta.zetaZeroCount σ T =
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox σ T, RiemannZeta.zetaZeroOrder ρ := rfl

private lemma zetaZerosInBox_eq_filter_of_le {σ₁ σ₂ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    RiemannZeta.zetaZerosInBox σ₂ T =
      (RiemannZeta.zetaZerosInBox σ₁ T).filter (fun ρ ↦ σ₂ ≤ ρ.re) := by
  ext ρ
  simp only [RiemannZeta.mem_zetaZerosInBox, Finset.mem_filter]
  exact ⟨fun ⟨hζ, hlo, hhi, him⟩ ↦ ⟨⟨hζ, hσ.trans hlo, hhi, him⟩, hlo⟩,
    fun ⟨⟨hζ, _, hhi, him⟩, hlo⟩ ↦ ⟨hζ, hlo, hhi, him⟩⟩

private lemma hasDerivAt_rpow_const_base {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ x ^ t) (Real.log x * x ^ σ) σ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log x * t) (Real.log x * 1) σ :=
    (hasDerivAt_id σ).const_mul (Real.log x)
  rw [mul_one] at h1
  have h2 := h1.exp
  have heq : (fun t : ℝ ↦ Real.exp (Real.log x * t)) = (fun t : ℝ ↦ x ^ t) :=
    funext fun t ↦ (Real.rpow_def_of_pos hx t).symm
  rwa [heq, ← Real.rpow_def_of_pos hx σ, mul_comm] at h2

private lemma log_mul_integral_rpow_eq_sub {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    Real.log x * (∫ σ in a..b, x ^ σ) = x ^ b - x ^ a := by
  rw [← intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun σ : ℝ ↦ Real.log x * x ^ σ) :=
    continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl hx.ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ ↦ hasDerivAt_rpow_const_base hx σ) (hcont.intervalIntegrable a b)

private lemma intervalIntegrable_ite_le_mul_rpow {x a b c : ℝ} (hx : 0 < x)
    (hab : a ≤ b) (hbc : b ≤ c) (w : ℝ) :
    IntervalIntegrable (fun σ : ℝ ↦ if σ ≤ b then w * x ^ σ else 0) volume a c := by
  have hcont : Continuous (fun σ : ℝ ↦ w * x ^ σ) :=
    continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl hx.ne')
  have h1 : IntervalIntegrable (fun σ : ℝ ↦ if σ ≤ b then w * x ^ σ else 0) volume a b :=
    (hcont.intervalIntegrable a b).congr fun σ hσ ↦ by
      rw [Set.uIoc_of_le hab] at hσ
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hσ.2 h).symm
  have h2 : IntervalIntegrable (fun σ : ℝ ↦ if σ ≤ b then w * x ^ σ else 0) volume b c :=
    IntervalIntegrable.zero.congr fun σ hσ ↦ by
      rw [Set.uIoc_of_le hbc] at hσ
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hσ.1)).symm
  exact h1.trans h2

private lemma integral_ite_le_mul_rpow {x a b c : ℝ} (hx : 0 < x)
    (hab : a ≤ b) (hbc : b ≤ c) (w : ℝ) :
    Real.log x * (∫ σ in a..c, (if σ ≤ b then w * x ^ σ else 0)) =
      w * x ^ b - w * x ^ a := by
  have hcont : Continuous (fun σ : ℝ ↦ w * x ^ σ) :=
    continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl hx.ne')
  have h1_eq : Set.EqOn (fun σ : ℝ ↦ if σ ≤ b then w * x ^ σ else 0)
      (fun σ : ℝ ↦ w * x ^ σ) (Set.uIoc a b) := fun σ hσ ↦ by
    rw [Set.uIoc_of_le hab] at hσ; exact ite_eq_left_iff.mpr fun h ↦ absurd hσ.2 h
  have h2_eq : Set.EqOn (fun σ : ℝ ↦ if σ ≤ b then w * x ^ σ else 0)
      (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIoc b c) := fun σ hσ ↦ by
    rw [Set.uIoc_of_le hbc] at hσ; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hσ.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcont.intervalIntegrable a b).congr h1_eq.symm)
      (IntervalIntegrable.zero.congr h2_eq.symm),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h1_eq),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h2_eq),
    intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_const_mul,
    ← mul_assoc, mul_comm (Real.log x) w, mul_assoc, log_mul_integral_rpow_eq_sub hx, mul_sub]

private lemma intervalIntegrable_and_integral_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun σ ↦ ∑ i ∈ s, f i σ) volume a b ∧
      (∫ σ in a..b, ∑ i ∈ s, f i σ) = ∑ i ∈ s, ∫ σ in a..b, f i σ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have hint_i := hf i (Finset.mem_cons_self i s)
    simp only [Finset.sum_cons]
    exact ⟨hint_i.add hint_s, by rw [intervalIntegral.integral_add hint_i hint_s, heq_s]⟩

private lemma zetaZeroCount_mul_rpow_eq_sum_ite {x U σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (RiemannZeta.zetaZeroCount σ U : ℝ) * x ^ σ =
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) U,
        (if σ ≤ ρ.re then (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ σ else 0) := by
  rw [zetaZeroCount_eq_sum, zetaZerosInBox_eq_filter_of_le hσ, Nat.cast_sum, Finset.sum_mul,
    Finset.sum_filter]

private lemma intervalIntegrable_zetaZeroCount_mul_rpow {x U σ₀ : ℝ} (hx : 0 < x)
    (hσ₀_lo : 1 / 2 ≤ σ₀)
    (hre_le : ∀ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) U, ρ.re ≤ σ₀) :
    IntervalIntegrable (fun σ : ℝ ↦ (RiemannZeta.zetaZeroCount σ U : ℝ) * x ^ σ)
      volume (1 / 2) σ₀ := by
  refine (intervalIntegrable_and_integral_sum (RiemannZeta.zetaZerosInBox (1 / 2) U)
    (fun ρ σ ↦ if σ ≤ ρ.re then (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ σ else 0)
    (a := (1 / 2 : ℝ)) (b := σ₀) fun ρ hρ ↦
      intervalIntegrable_ite_le_mul_rpow hx (RiemannZeta.mem_zetaZerosInBox.mp hρ).2.1
        (hre_le ρ hρ) _).1.congr fun σ hσ ↦ ?_
  rw [Set.uIoc_of_le hσ₀_lo] at hσ
  exact (zetaZeroCount_mul_rpow_eq_sum_ite hσ.1.le).symm

/-- Exact Fubini / Stieltjes identity expressing the multiplicity-weighted zero moment
$\sum_{\Re\rho \ge 1/2,\,|\Im\rho| \le U} x^{\Re\rho}$ in terms of $N(1/2, U) x^{1/2}$ and the
integral of $N(\sigma, U) x^\sigma$ over $[1/2, \sigma_0]$ whenever every zero in the box has
$\Re\rho \le \sigma_0$. -/
theorem sum_rpow_re_zetaZerosInBox_half_eq {x U σ₀ : ℝ} (hx : 0 < x)
    (hσ₀_lo : 1 / 2 ≤ σ₀)
    (hre_le : ∀ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) U, ρ.re ≤ σ₀) :
    (∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) U,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) =
      (RiemannZeta.zetaZeroCount (1 / 2) U : ℝ) * x ^ (1 / 2 : ℝ) +
      Real.log x * ∫ σ in (1 / 2 : ℝ)..σ₀,
        (RiemannZeta.zetaZeroCount σ U : ℝ) * x ^ σ := by
  have heq : Set.EqOn
      (fun σ : ℝ ↦ (RiemannZeta.zetaZeroCount σ U : ℝ) * x ^ σ)
      (fun σ : ℝ ↦ ∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) U,
        (if σ ≤ ρ.re then (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ σ else 0))
      (Set.uIoc (1 / 2) σ₀) := fun σ hσ ↦ by
    rw [Set.uIoc_of_le hσ₀_lo] at hσ; exact zetaZeroCount_mul_rpow_eq_sum_ite hσ.1.le
  have hint_eq := (intervalIntegrable_and_integral_sum (RiemannZeta.zetaZerosInBox (1 / 2) U)
    (fun ρ σ ↦ if σ ≤ ρ.re then (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ σ else 0)
    (a := (1 / 2 : ℝ)) (b := σ₀) fun ρ hρ ↦
      intervalIntegrable_ite_le_mul_rpow hx (RiemannZeta.mem_zetaZerosInBox.mp hρ).2.1
        (hre_le ρ hρ) _).2
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq), hint_eq,
    Finset.mul_sum]
  have hsum : (∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) U,
      Real.log x * ∫ σ in (1 / 2 : ℝ)..σ₀,
        (if σ ≤ ρ.re then (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ σ else 0)) =
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) U,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) -
      (RiemannZeta.zetaZeroCount (1 / 2) U : ℝ) * x ^ (1 / 2 : ℝ) := by
    rw [zetaZeroCount_eq_sum, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ hρ ↦
      integral_ite_le_mul_rpow hx (RiemannZeta.mem_zetaZerosInBox.mp hρ).2.1 (hre_le ρ hρ) _
  linarith

private noncomputable def kvDenom (T : ℝ) : ℝ :=
  (Real.log T) ^ (2 / 3 : ℝ) * (Real.log (Real.log T)) ^ (1 / 3 : ℝ)

private lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))

private lemma kvDenom_pos_and_mono {T : ℝ} (hT : 3 ≤ T) :
    0 < kvDenom 3 ∧ kvDenom 3 ≤ kvDenom T := by
  have hlog3 : 1 < Real.log 3 := log_three_gt_one
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hlogT : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le hlog3_pos hlogT
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3
  have hll_le : Real.log (Real.log 3) ≤ Real.log (Real.log T) := Real.log_le_log hlog3_pos hlogT
  have hllT_pos : 0 < Real.log (Real.log T) := lt_of_lt_of_le hll3_pos hll_le
  dsimp only [kvDenom]
  exact ⟨by positivity, mul_le_mul (Real.rpow_le_rpow hlog3_pos.le hlogT (by positivity))
    (Real.rpow_le_rpow hll3_pos.le hll_le (by positivity)) (by positivity) (by positivity)⟩

private lemma exists_kv_cutoff :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {T : ℝ}, 3 ≤ T →
      let σ₀ : ℝ := 1 - c₀ / kvDenom T
      5 / 6 ≤ σ₀ ∧ σ₀ < 1 ∧
      ∀ {σ : ℝ}, ∀ ρ ∈ RiemannZeta.zetaZerosInBox σ T, ρ.re ≤ σ₀ := by
  obtain ⟨c_kv, hc_kv, hkv⟩ := RiemannZeta.exists_re_lt_korobov_vinogradov_zetaZerosInBox
  obtain ⟨hD3_pos, _⟩ := kvDenom_pos_and_mono (le_refl 3)
  let c₀ : ℝ := min c_kv ((1 / 6) * kvDenom 3)
  have hc₀_pos : 0 < c₀ := lt_min hc_kv (by positivity)
  refine ⟨c₀, hc₀_pos, fun {T} hT ↦ ?_⟩
  obtain ⟨_, hD_le⟩ := kvDenom_pos_and_mono hT
  have hDT_pos : 0 < kvDenom T := lt_of_lt_of_le hD3_pos hD_le
  have hc₀_le_six : c₀ / kvDenom T ≤ 1 / 6 :=
    (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hD_le (by norm_num)))
      hDT_pos.le).trans_eq (mul_div_cancel_right₀ (1 / 6 : ℝ) hDT_pos.ne')
  have hc₀_div_pos : 0 < c₀ / kvDenom T := div_pos hc₀_pos hDT_pos
  refine ⟨by linarith, by linarith, fun ρ hρ ↦ ?_⟩
  have hlt := hkv hT ρ hρ
  have hdiv_le : c₀ / kvDenom T ≤ c_kv / kvDenom T :=
    div_le_div_of_nonneg_right (min_le_left _ _) hDT_pos.le
  dsimp only [kvDenom] at hdiv_le ⊢
  linarith

private lemma rpow_mul_rpow_le_max_endpoints {U x A σ₀ σ : ℝ} (hU : 0 < U) (hx : 0 < x)
    (hlo : 1 / 2 ≤ σ) (hhi : σ ≤ σ₀) :
    U ^ (A * (1 - σ)) * x ^ σ ≤
      max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀) := by
  have hexp_eq : ∀ t : ℝ, U ^ (A * (1 - t)) * x ^ t =
      Real.exp (A * Real.log U + (Real.log x - A * Real.log U) * t) := fun t ↦ by
    rw [Real.rpow_def_of_pos hU, Real.rpow_def_of_pos hx, ← Real.exp_add]; congr 1; ring
  rw [hexp_eq σ, show A / 2 = A * (1 - (1 / 2 : ℝ)) by ring, hexp_eq (1 / 2), hexp_eq σ₀]
  by_cases hd : 0 ≤ Real.log x - A * Real.log U
  · exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith))
  · exact le_max_of_le_left (Real.exp_le_exp.mpr (by nlinarith))

private lemma sum_rpow_re_zetaZerosInBox_le_of_kv {A B c₀ : ℝ}
    (hZD : RiemannZeta.HasZeroDensityBound A B)
    (hkv : ∀ {T : ℝ}, 3 ≤ T →
      let σ₀ : ℝ := 1 - c₀ / kvDenom T
      5 / 6 ≤ σ₀ ∧ σ₀ < 1 ∧
      ∀ {σ : ℝ}, ∀ ρ ∈ RiemannZeta.zetaZerosInBox σ T, ρ.re ≤ σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x T U : ℝ),
      2 ≤ x → 3 ≤ T → 2 ≤ U → U ≤ T →
      let σ₀ : ℝ := 1 - c₀ / kvDenom T
      5 / 6 ≤ σ₀ ∧ σ₀ < 1 ∧
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 U,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) ≤
        C * (x ^ (1 / 2 : ℝ) * U * Real.log U +
          (Real.log U) ^ B * Real.log x *
            max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀)) := by
  obtain ⟨C₁, hC₁, hN0⟩ := RiemannZeta.exists_zetaZeroCount_zero_le
  obtain ⟨C₂, hC₂, hNσ⟩ := (RiemannZeta.hasZeroDensityBound_iff A B).mp hZD
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun x T U hx hT hU hUT ↦ ?_⟩
  obtain ⟨hσ₀_lo, hσ₀_hi, hreT⟩ := hkv hT
  set σ₀ : ℝ := 1 - c₀ / kvDenom T
  refine ⟨hσ₀_lo, hσ₀_hi, ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hU0 : 0 < U := by linarith
  have hreU : ∀ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) U, ρ.re ≤ σ₀ := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    exact hreT ρ (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hUT⟩)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (RiemannZeta.zetaZerosInBox 0 U)
    (fun ρ ↦ (1 / 2 : ℝ) ≤ ρ.re)
    (fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re)).symm
  rw [← zetaZerosInBox_eq_filter_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsplit
  have hlow_re : (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 U).filter (fun ρ ↦ ¬ (1 / 2 : ℝ) ≤ ρ.re),
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) ≤
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 U).filter (fun ρ ↦ ¬ (1 / 2 : ℝ) ≤ ρ.re),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ (1 / 2 : ℝ) :=
    Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (le_of_not_ge (Finset.mem_filter.mp hρ).2))
      (Nat.cast_nonneg _)
  have hrecomb : (RiemannZeta.zetaZeroCount (1 / 2) U : ℝ) * x ^ (1 / 2 : ℝ) +
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 U).filter (fun ρ ↦ ¬ (1 / 2 : ℝ) ≤ ρ.re),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ (1 / 2 : ℝ)) =
      (RiemannZeta.zetaZeroCount 0 U : ℝ) * x ^ (1 / 2 : ℝ) := by
    rw [zetaZeroCount_eq_sum (1 / 2) U, zetaZeroCount_eq_sum 0 U, Nat.cast_sum, Nat.cast_sum,
      Finset.sum_mul, Finset.sum_mul,
      zetaZerosInBox_eq_filter_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Finset.sum_filter_add_sum_filter_not]
  set M : ℝ := max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀)
  have hM_nn : 0 ≤ M := le_max_of_le_left (by positivity)
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hint_le : (∫ σ in (1 / 2 : ℝ)..σ₀, (RiemannZeta.zetaZeroCount σ U : ℝ) * x ^ σ) ≤
      C₂ * (Real.log U) ^ B * M := by
    have hmono := intervalIntegral.integral_mono_on (a := (1 / 2 : ℝ)) (b := σ₀)
      (by linarith) (intervalIntegrable_zetaZeroCount_mul_rpow hx0 (by linarith) hreU)
      intervalIntegrable_const fun σ hσ ↦
        show (RiemannZeta.zetaZeroCount σ U : ℝ) * x ^ σ ≤ C₂ * (Real.log U) ^ B * M from by
          have h1 := mul_le_mul_of_nonneg_right (hNσ U hU σ hσ.1) (Real.rpow_nonneg hx0.le σ)
          have h2 := mul_le_mul_of_nonneg_left
            (rpow_mul_rpow_le_max_endpoints hU0 hx0 hσ.1 hσ.2 (A := A))
            (mul_nonneg hC₂.le (Real.rpow_nonneg hlogU_nn B))
          linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hrhs_nn : 0 ≤ C₂ * (Real.log U) ^ B * M :=
      mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg hlogU_nn B)) hM_nn
    exact hmono.trans ((mul_le_mul_of_nonneg_right (by linarith) hrhs_nn).trans_eq (one_mul _))
  have hterm1 : (RiemannZeta.zetaZeroCount 0 U : ℝ) * x ^ (1 / 2 : ℝ) ≤
      max C₁ C₂ * (x ^ (1 / 2 : ℝ) * U * Real.log U) := by
    have h0 := mul_le_mul_of_nonneg_right (hN0 U hU) (Real.rpow_nonneg hx0.le (1 / 2 : ℝ))
    have hc : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hp : 0 ≤ x ^ (1 / 2 : ℝ) * U * Real.log U := by positivity
    nlinarith
  have hterm2 : Real.log x * ∫ σ in (1 / 2 : ℝ)..σ₀, (RiemannZeta.zetaZeroCount σ U : ℝ) * x ^ σ ≤
      max C₁ C₂ * ((Real.log U) ^ B * Real.log x * M) := by
    have h0 := mul_le_mul_of_nonneg_left hint_le hlogx_nn
    have hc : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hp : 0 ≤ (Real.log U) ^ B * Real.log x * M :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hlogU_nn B) hlogx_nn) hM_nn
    nlinarith
  rw [hsplit, sum_rpow_re_zetaZerosInBox_half_eq hx0 (by linarith) hreU]
  linarith

/-- Upper bound for the multiplicity-weighted zero moment
$\sum_{0 \le \Re\rho \le 1,\,|\Im\rho| \le U} x^{\Re\rho}$ for $2 \le x$, $3 \le T$, and
$2 \le U \le T$, combining a zero-density estimate `RiemannZeta.HasZeroDensityBound A B` on
$[1/2, \sigma_0]$ with the unconditional Riemann–von Mangoldt zero-count bound and the
Korobov–Vinogradov zero-free cutoff
$\sigma_0 = 1 - c_0 (\log T)^{-2/3} (\log \log T)^{-1/3} \in [5/6, 1)$. -/
theorem exists_sum_rpow_re_zetaZerosInBox_le {A B : ℝ}
    (hZD : RiemannZeta.HasZeroDensityBound A B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (x T U : ℝ),
      2 ≤ x → 3 ≤ T → 2 ≤ U → U ≤ T →
      let σ₀ : ℝ :=
        1 - c₀ / ((Real.log T) ^ (2 / 3 : ℝ) * (Real.log (Real.log T)) ^ (1 / 3 : ℝ))
      5 / 6 ≤ σ₀ ∧ σ₀ < 1 ∧
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 U,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) ≤
        C * (x ^ (1 / 2 : ℝ) * U * Real.log U +
          (Real.log U) ^ B * Real.log x *
            max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀)) := by
  obtain ⟨c₀, hc₀, hkv⟩ := exists_kv_cutoff
  exact ⟨c₀, hc₀, sum_rpow_re_zetaZerosInBox_le_of_kv hZD hkv⟩

private noncomputable def ordinateCutoff (α : ℝ) (k : ℕ) (x θ : ℝ) : ℝ :=
  4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)

private lemma ordinateCutoff_bounds {α x θ : ℝ} {k : ℕ} (hα : α ≠ 0) (hθ0 : 0 < θ)
    (hx : 3 ≤ x) (hk : 1 ≤ k) :
    4 ≤ ordinateCutoff α k x θ ∧
      ordinateCutoff α k x θ ≤
        (4 + 4 * θ * Real.pi * |α| * (2 : ℝ) ^ θ) * ((k : ℝ) * x ^ θ) ∧
      min 1 (4 * θ * Real.pi * |α|) * ((k : ℝ) * x ^ θ) ≤ ordinateCutoff α k x θ := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hkx : 1 ≤ (k : ℝ) * x ^ θ :=
    one_le_mul_of_one_le_of_one_le hk1 (Real.one_le_rpow (by linarith) hθ0.le)
  have h2_ge1 : 1 ≤ (2 : ℝ) ^ θ := Real.one_le_rpow (by norm_num) hθ0.le
  have h2x : (2 * x) ^ θ = (2 : ℝ) ^ θ * x ^ θ := Real.mul_rpow (by norm_num) hx0.le
  have hterm_nn : 0 ≤ θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ := by positivity
  dsimp only [ordinateCutoff]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [h2x]; nlinarith [Real.pi_pos]
  · rw [h2x]
    have hle1 : min 1 (4 * θ * Real.pi * |α|) ≤ 4 * θ * Real.pi * |α| := min_le_right _ _
    have hcoef : 4 * θ * Real.pi * |α| ≤ 4 * θ * Real.pi * |α| * (2 : ℝ) ^ θ :=
      le_mul_of_one_le_right (by positivity) h2_ge1
    calc
      min 1 (4 * θ * Real.pi * |α|) * ((k : ℝ) * x ^ θ)
          ≤ (4 * θ * Real.pi * |α|) * ((k : ℝ) * x ^ θ) :=
            mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ ≤ (4 * θ * Real.pi * |α| * (2 : ℝ) ^ θ) * ((k : ℝ) * x ^ θ) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * ((2 : ℝ) ^ θ * x ^ θ)) := by linarith

private lemma log_rpow_bounds_of_le {U x B : ℝ} (hU : 3 ≤ U) (hUx : U ≤ x) (hB : 0 < B) :
    Real.log U ≤ (Real.log x) ^ (B + 1) ∧
      (Real.log U) ^ B * Real.log x ≤ (Real.log x) ^ (B + 1) := by
  have hlogU1 : 1 ≤ Real.log U := log_three_gt_one.le.trans (Real.log_le_log (by norm_num) hU)
  have hlogUx : Real.log U ≤ Real.log x := Real.log_le_log (by linarith) hUx
  have hlogx1 : 1 ≤ Real.log x := hlogU1.trans hlogUx
  have hlogx_pos : 0 < Real.log x := by linarith
  refine ⟨hlogUx.trans ((Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith))), ?_⟩
  calc
    (Real.log U) ^ B * Real.log x
        ≤ (Real.log x) ^ B * (Real.log x) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by linarith) hlogUx hB.le) hlogx_pos.le
    _ = (Real.log x) ^ (B + 1) := (Real.rpow_add hlogx_pos B 1).symm

private lemma inv_sqrt_low_weight_le {α x θ : ℝ} {k : ℕ} (hα : α ≠ 0) (hθ0 : 0 < θ)
    (hx : 0 < x) (hk : 1 ≤ k) :
    (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ ≤
      (Real.sqrt (θ * |α|))⁻¹ * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-θ / 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hsqrt_le : Real.sqrt (θ * |α|) * ((k : ℝ) ^ (1 / 2 : ℝ) * x ^ (θ / 2)) ≤
      Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ) := by
    rw [← Real.sqrt_eq_rpow (k : ℝ), show θ / 2 = θ * (1 / 2 : ℝ) by ring, Real.rpow_mul hx.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hk_pos.le, ← Real.sqrt_mul (mul_pos hθ0 hα_pos).le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hinv := inv_anti₀ (by positivity) hsqrt_le
  rwa [mul_inv, mul_inv, ← Real.rpow_neg hk_pos.le, ← Real.rpow_neg hx.le,
    show -(θ / 2) = -θ / 2 by ring] at hinv

private lemma low_ordinate_endpoint_le {A K₁ U x θ σ : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hK₁ : 1 ≤ K₁) (hU0 : 0 < U)
    (hU_ub : U ≤ K₁ * ((k : ℝ) * x ^ θ)) (hx : 0 < x) (hk : 1 ≤ k)
    (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1) :
    ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-θ / 2)) * (U ^ (A * (1 - σ)) * x ^ σ) ≤
      K₁ ^ (A / 2) * ((k : ℝ) ^ (A * (1 - σ) - 1 / 2) * x ^ (zeroDensityExponent A θ σ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hU_rpow : U ^ (A * (1 - σ)) ≤
      K₁ ^ (A / 2) * ((k : ℝ) ^ (A * (1 - σ)) * x ^ (θ * A * (1 - σ))) := by
    calc
      U ^ (A * (1 - σ))
          ≤ (K₁ * ((k : ℝ) * x ^ θ)) ^ (A * (1 - σ)) :=
            Real.rpow_le_rpow hU0.le hU_ub (mul_nonneg hA (by linarith))
      _ = K₁ ^ (A * (1 - σ)) * ((k : ℝ) ^ (A * (1 - σ)) * x ^ (θ * A * (1 - σ))) := by
            rw [Real.mul_rpow (by linarith) (by positivity),
              Real.mul_rpow hk_pos.le (Real.rpow_nonneg hx.le θ), ← Real.rpow_mul hx.le,
              show θ * (A * (1 - σ)) = θ * A * (1 - σ) by ring]
      _ ≤ K₁ ^ (A / 2) * ((k : ℝ) ^ (A * (1 - σ)) * x ^ (θ * A * (1 - σ))) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK₁ (by nlinarith))
              (by positivity)
  have hkr : (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (A * (1 - σ)) =
      (k : ℝ) ^ (A * (1 - σ) - 1 / 2) := by
    rw [← Real.rpow_add hk_pos]; congr 1; ring
  have hxr : x ^ (-θ / 2) * (x ^ (θ * A * (1 - σ)) * x ^ σ) = x ^ (zeroDensityExponent A θ σ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, zeroDensityExponent_apply]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU_rpow (Real.rpow_nonneg hx.le σ))
    (by positivity)).trans_eq ?_
  calc
    ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-θ / 2)) *
        ((K₁ ^ (A / 2) * ((k : ℝ) ^ (A * (1 - σ)) * x ^ (θ * A * (1 - σ)))) * x ^ σ)
        = K₁ ^ (A / 2) * (((k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (A * (1 - σ))) *
            (x ^ (-θ / 2) * (x ^ (θ * A * (1 - σ)) * x ^ σ))) := by ring
    _ = K₁ ^ (A / 2) * ((k : ℝ) ^ (A * (1 - σ) - 1 / 2) *
          x ^ (zeroDensityExponent A θ σ)) := by rw [hkr, hxr]

private lemma low_ordinate_zero_sum_le_of_kv {A B α θ c₀ : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hZD : RiemannZeta.HasZeroDensityBound A B)
    (hα : α ≠ 0) (hθ0 : 0 < θ)
    (hkv : ∀ {T : ℝ}, 3 ≤ T →
      let σ₀ : ℝ := 1 - c₀ / kvDenom T
      5 / 6 ≤ σ₀ ∧ σ₀ < 1 ∧
      ∀ {σ : ℝ}, ∀ ρ ∈ RiemannZeta.zetaZerosInBox σ T, ρ.re ≤ σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ), 3 ≤ x → 1 ≤ k →
      let σ₀ : ℝ := 1 - c₀ / kvDenom x
      (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
            (fun ρ ↦ |ρ.im| ≤ ordinateCutoff α k x θ),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) ≤
        C * (Real.log x) ^ (B + 1) *
          ((k : ℝ) ^ (1 / 2 : ℝ) * x ^ ((1 + θ) / 2) +
            max ((k : ℝ) ^ (A / 2 - 1 / 2) * x ^ (zeroDensityExponent A θ (1 / 2)))
              ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀))) := by
  obtain ⟨C₀, hC₀, hmom⟩ := sum_rpow_re_zetaZerosInBox_le_of_kv hZD hkv
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  let K₁ : ℝ := 4 + 4 * θ * Real.pi * |α| * (2 : ℝ) ^ θ
  have hK₁_ge1 : 1 ≤ K₁ := by
    have : 0 ≤ 4 * θ * Real.pi * |α| * (2 : ℝ) ^ θ := by positivity
    dsimp only [K₁]; linarith
  let C : ℝ := (Real.sqrt (θ * |α|))⁻¹ * C₀ * max K₁ (K₁ ^ (A / 2))
  refine ⟨C, by positivity, fun x k hx hk ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogx_pos : 0 < Real.log x :=
    lt_of_lt_of_le (by linarith [log_three_gt_one]) (Real.log_le_log (by norm_num) hx)
  set U₀ : ℝ := ordinateCutoff α k x θ
  set U : ℝ := min U₀ x
  obtain ⟨hU₀_ge4, hU₀_ub, _⟩ := ordinateCutoff_bounds hα hθ0 hx hk
  have hU_ge3 : 3 ≤ U := le_min (by linarith) hx
  have hU_le_x : U ≤ x := min_le_right _ _
  have hU_ub : U ≤ K₁ * ((k : ℝ) * x ^ θ) := (min_le_left _ _).trans hU₀_ub
  have hfilter : (RiemannZeta.zetaZerosInBox 0 x).filter (fun ρ ↦ |ρ.im| ≤ U₀) =
      RiemannZeta.zetaZerosInBox 0 U := by
    ext ρ; simp only [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox, U, le_min_iff]; tauto
  obtain ⟨hσ₀_lo, hσ₀_hi, hsum_le⟩ := hmom x x U (by linarith) hx (by linarith) hU_le_x
  set σ₀ : ℝ := 1 - c₀ / kvDenom x
  obtain ⟨hlog1, hlog2⟩ := log_rpow_bounds_of_le hU_ge3 hU_le_x hB
  have hw := inv_sqrt_low_weight_le hα hθ0 hx0 hk
  set W : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-θ / 2)
  have hW_nn : 0 ≤ W := by positivity
  set T_a : ℝ := (k : ℝ) ^ (1 / 2 : ℝ) * x ^ ((1 + θ) / 2)
  set E_max : ℝ := max ((k : ℝ) ^ (A / 2 - 1 / 2) * x ^ (zeroDensityExponent A θ (1 / 2)))
    ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀))
  have ht1 : W * (x ^ (1 / 2 : ℝ) * U * Real.log U) ≤ K₁ * (Real.log x) ^ (B + 1) * T_a := by
    have hkr : (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := by
      have : (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by norm_num
      rw [this, Real.rpow_add hk_pos, Real.rpow_one]
    have hxr : x ^ (-θ / 2) * (x ^ (1 / 2 : ℝ) * x ^ θ) = x ^ ((1 + θ) / 2) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
    have hid : W * (x ^ (1 / 2 : ℝ) * (K₁ * ((k : ℝ) * x ^ θ)) * (Real.log x) ^ (B + 1)) =
        K₁ * (Real.log x) ^ (B + 1) * T_a := by
      calc
        W * (x ^ (1 / 2 : ℝ) * (K₁ * ((k : ℝ) * x ^ θ)) * (Real.log x) ^ (B + 1))
            = K₁ * (Real.log x) ^ (B + 1) *
                (((k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ)) *
                  (x ^ (-θ / 2) * (x ^ (1 / 2 : ℝ) * x ^ θ))) := by dsimp only [W]; ring
        _ = K₁ * (Real.log x) ^ (B + 1) * T_a := by rw [hkr, hxr]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hU_ub (by positivity)) hlog1
        (Real.log_nonneg (by linarith)) (by positivity)) hW_nn).trans_eq hid
  have he1 : W * (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) ≤
      K₁ ^ (A / 2) * ((k : ℝ) ^ (A / 2 - 1 / 2) * x ^ (zeroDensityExponent A θ (1 / 2))) := by
    have h := low_ordinate_endpoint_le hA hK₁_ge1 (by linarith) hU_ub hx0 hk
      (le_refl (1 / 2 : ℝ)) (by norm_num)
    rwa [show A * (1 - (1 / 2 : ℝ)) = A / 2 by ring] at h
  have he2 := low_ordinate_endpoint_le hA hK₁_ge1 (by linarith) hU_ub hx0 hk (by linarith)
    hσ₀_hi.le
  have hmax_le : W * max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀) ≤
      K₁ ^ (A / 2) * E_max := by
    rw [mul_max_of_nonneg _ _ hW_nn, mul_max_of_nonneg _ _ (by positivity)]
    exact max_le_max he1 he2
  have ht2 : W * ((Real.log U) ^ B * Real.log x *
        max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀)) ≤
      K₁ ^ (A / 2) * (Real.log x) ^ (B + 1) * E_max := by
    have hE_nn : 0 ≤ E_max := le_max_of_le_left (by positivity)
    calc
      W * ((Real.log U) ^ B * Real.log x *
          max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀))
          = ((Real.log U) ^ B * Real.log x) *
              (W * max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀)) := by ring
      _ ≤ (Real.log x) ^ (B + 1) * (K₁ ^ (A / 2) * E_max) :=
            mul_le_mul hlog2 hmax_le (mul_nonneg hW_nn (le_max_of_le_left (by positivity)))
              (by positivity)
      _ = K₁ ^ (A / 2) * (Real.log x) ^ (B + 1) * E_max := by ring
  rw [hfilter]
  have hsum_nn : 0 ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 U,
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hstep1 := mul_le_mul hw hsum_le hsum_nn (by positivity)
  have hK_l : K₁ ≤ max K₁ (K₁ ^ (A / 2)) := le_max_left _ _
  have hK_r : K₁ ^ (A / 2) ≤ max K₁ (K₁ ^ (A / 2)) := le_max_right _ _
  have hp1 : 0 ≤ (Real.log x) ^ (B + 1) * T_a := by positivity
  have hp2 : 0 ≤ (Real.log x) ^ (B + 1) * E_max :=
    mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  have hcomb_in : W * (x ^ (1 / 2 : ℝ) * U * Real.log U) +
      W * ((Real.log U) ^ B * Real.log x *
        max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀)) ≤
      max K₁ (K₁ ^ (A / 2)) * (Real.log x) ^ (B + 1) * (T_a + E_max) := by nlinarith
  calc
    (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 U, (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re
        ≤ (Real.sqrt (θ * |α|))⁻¹ * C₀ *
            (W * (x ^ (1 / 2 : ℝ) * U * Real.log U) +
              W * ((Real.log U) ^ B * Real.log x *
                max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀))) :=
          hstep1.trans_eq (by ring)
    _ ≤ (Real.sqrt (θ * |α|))⁻¹ * C₀ *
          (max K₁ (K₁ ^ (A / 2)) * (Real.log x) ^ (B + 1) * (T_a + E_max)) :=
          mul_le_mul_of_nonneg_left hcomb_in (by positivity)
    _ = C * (Real.log x) ^ (B + 1) * (T_a + E_max) := by dsimp only [C]; ring

/-- Weighted low-ordinate zero-sum bound over nontrivial zeros with
$|\Im\rho| \le 4(1 + \theta \pi k |\alpha| (2x)^\theta)$ and $|\Im\rho| \le x$, under a
zero-density estimate `RiemannZeta.HasZeroDensityBound A B`. -/
theorem exists_low_ordinate_zero_sum_le {A B α θ : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hZD : RiemannZeta.HasZeroDensityBound A B)
    (hα : α ≠ 0) (hθ0 : 0 < θ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ), 3 ≤ x → 1 ≤ k →
      let σ₀ : ℝ :=
        1 - c₀ / ((Real.log x) ^ (2 / 3 : ℝ) * (Real.log (Real.log x)) ^ (1 / 3 : ℝ))
      (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
            (fun ρ ↦ |ρ.im| ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) ≤
        C * (Real.log x) ^ (B + 1) *
          ((k : ℝ) ^ (1 / 2 : ℝ) * x ^ ((1 + θ) / 2) +
            max ((k : ℝ) ^ (A / 2 - 1 / 2) * x ^ (zeroDensityExponent A θ (1 / 2)))
              ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀))) := by
  obtain ⟨c₀, hc₀, hkv⟩ := exists_kv_cutoff
  exact ⟨c₀, hc₀, low_ordinate_zero_sum_le_of_kv hA hB hZD hα hθ0 hkv⟩

private lemma sum_le_sum_filter_of_cover {α ι : Type*}
    (s : Finset α) (I : Finset ι) (P : ι → α → Prop) [∀ i, DecidablePred (P i)]
    (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (hcov : ∀ a ∈ s, ∃ i ∈ I, P i a) :
    ∑ a ∈ s, f a ≤ ∑ i ∈ I, ∑ a ∈ s.filter (P i), f a := by
  calc
    ∑ a ∈ s, f a
        ≤ ∑ a ∈ s, ∑ i ∈ I, if P i a then f a else (0 : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          obtain ⟨i₀, hi₀, ha₀⟩ := hcov a ha
          have heq : (if P i₀ a then f a else (0 : ℝ)) = f a :=
            ite_eq_left_iff.mpr fun h ↦ absurd ha₀ h
          exact heq.symm.trans_le
            (Finset.single_le_sum (f := fun i ↦ if P i a then f a else (0 : ℝ))
              (fun i _ ↦ by split_ifs <;> [exact hf a ha; exact le_rfl]) hi₀)
    _ = ∑ i ∈ I, ∑ a ∈ s, if P i a then f a else (0 : ℝ) := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ s.filter (P i), f a :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter (P i) f).symm

private lemma dyadic_shell_sum_le {A B α θ c₀ C₀ x T₁ : ℝ} {k : ℕ}
    (hA_lo : 2 ≤ A) (hA_hi : A ≤ 3) (hB : 0 < B) (hC₀ : 0 < C₀)
    (hα : α ≠ 0) (hθ0 : 0 < θ) (hx : 3 ≤ x) (hk : 1 ≤ k)
    (hT₁_lo : ordinateCutoff α k x θ ≤ T₁) (hT₁_hi : T₁ ≤ x)
    (hmom : ∀ U : ℝ, 2 ≤ U → U ≤ x →
      let σ₀ : ℝ := 1 - c₀ / kvDenom x
      5 / 6 ≤ σ₀ ∧ σ₀ < 1 ∧
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 U,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) ≤
        C₀ * (x ^ (1 / 2 : ℝ) * U * Real.log U +
          (Real.log U) ^ B * Real.log x *
            max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀))) :
    let σ₀ : ℝ := 1 - c₀ / kvDenom x
    let c₂ : ℝ := min 1 (4 * θ * Real.pi * |α|)
    (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
        (fun ρ ↦ T₁ ≤ |ρ.im| ∧ |ρ.im| ≤ min (2 * T₁) x),
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤
      2 * C₀ * (1 + c₂⁻¹) * (Real.log x) ^ (B + 1) *
        (x ^ ((A - 1) / 2) +
          (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hlogx_pos : 0 < Real.log x :=
    lt_of_lt_of_le (by linarith [log_three_gt_one]) (Real.log_le_log (by norm_num) hx)
  obtain ⟨hU₀_ge4, _, hU₀_lb⟩ := ordinateCutoff_bounds hα hθ0 hx hk
  set c₂ : ℝ := min 1 (4 * θ * Real.pi * |α|)
  have hc₂_pos : 0 < c₂ := lt_min zero_lt_one (by positivity)
  have hc₂_le1 : c₂ ≤ 1 := min_le_left _ _
  set U : ℝ := min (2 * T₁) x
  have hT₁_ge4 : 4 ≤ T₁ := hU₀_ge4.trans hT₁_lo
  have hU_lo : T₁ ≤ U := le_min (by linarith) hT₁_hi
  have hU_ge3 : 3 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hlogU_pos : 0 < Real.log U :=
    lt_of_lt_of_le (by linarith [log_three_gt_one]) (Real.log_le_log (by norm_num) hU_ge3)
  have hU_le_x : U ≤ x := min_le_right _ _
  have hU_le_2T : U ≤ 2 * T₁ := min_le_left _ _
  have hU_lb : c₂ * ((k : ℝ) * x ^ θ) ≤ U := hU₀_lb.trans (hT₁_lo.trans hU_lo)
  obtain ⟨hσ₀_lo, hσ₀_hi, hsum_U⟩ := hmom U (by linarith) hU_le_x
  set σ₀ : ℝ := 1 - c₀ / kvDenom x
  obtain ⟨hlog1, hlog2⟩ := log_rpow_bounds_of_le hU_ge3 hU_le_x hB
  have hshell_le : (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
        (fun ρ ↦ T₁ ≤ |ρ.im| ∧ |ρ.im| ≤ U),
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤
      (2 / U) * ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 U,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re := by
    rw [Finset.mul_sum]
    have hsub : (RiemannZeta.zetaZerosInBox 0 x).filter (fun ρ ↦ T₁ ≤ |ρ.im| ∧ |ρ.im| ≤ U) ⊆
        RiemannZeta.zetaZerosInBox 0 U := fun ρ hρ ↦ by
      obtain ⟨hbx, _, himU⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hζ, h0, h1, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hbx
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, h0, h1, himU⟩
    refine (Finset.sum_le_sum fun ρ hρ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
    obtain ⟨_, hT₁_im, _⟩ := Finset.mem_filter.mp hρ
    have hinv : 1 / (1 + |ρ.im|) ≤ 2 / U := by
      rw [div_le_div_iff₀ (by linarith) hU0]; linarith
    have hm := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re by positivity)
    exact (show (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|)) =
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re * (1 / (1 + |ρ.im|)) by ring).trans_le
      (hm.trans_eq (by ring))
  have ht1 : U⁻¹ * (x ^ (1 / 2 : ℝ) * U * Real.log U) ≤
      (Real.log x) ^ (B + 1) * x ^ ((A - 1) / 2) := by
    have heq : U⁻¹ * (x ^ (1 / 2 : ℝ) * U * Real.log U) = Real.log U * x ^ (1 / 2 : ℝ) := by
      field_simp [hU0.ne']
    rw [heq]
    exact mul_le_mul hlog1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      (by positivity) (by positivity)
  have he1 : U⁻¹ * (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) ≤ x ^ ((A - 1) / 2) := by
    have hU_sub : U⁻¹ * U ^ (A / 2) = U ^ (A / 2 - 1) := by
      rw [Real.rpow_sub hU0, Real.rpow_one]; ring
    calc
      U⁻¹ * (U ^ (A / 2) * x ^ (1 / 2 : ℝ))
          = U ^ (A / 2 - 1) * x ^ (1 / 2 : ℝ) := by rw [← mul_assoc, hU_sub]
      _ ≤ x ^ (A / 2 - 1) * x ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hU0.le hU_le_x (by linarith))
              (by positivity)
      _ = x ^ ((A - 1) / 2) := by rw [← Real.rpow_add hx0]; congr 1; ring
  have he2 : U⁻¹ * (U ^ (A * (1 - σ₀)) * x ^ σ₀) ≤
      c₂⁻¹ * ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)) := by
    set q : ℝ := A * (1 - σ₀) - 1
    have hq_hi : q ≤ 0 := by nlinarith
    have hq_lo : -1 ≤ q := by nlinarith
    have hU_sub : U⁻¹ * U ^ (A * (1 - σ₀)) = U ^ q := by
      dsimp only [q]; rw [Real.rpow_sub hU0, Real.rpow_one]; ring
    have hc₂_q : c₂ ^ q ≤ c₂⁻¹ := by
      rw [← Real.rpow_neg_one c₂]
      exact Real.rpow_le_rpow_of_exponent_ge hc₂_pos hc₂_le1 hq_lo
    have hU_q : U ^ q ≤ c₂⁻¹ * ((k : ℝ) ^ q * x ^ (θ * q)) := by
      calc
        U ^ q ≤ (c₂ * ((k : ℝ) * x ^ θ)) ^ q :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hU_lb hq_hi
        _ = c₂ ^ q * ((k : ℝ) ^ q * x ^ (θ * q)) := by
              rw [Real.mul_rpow hc₂_pos.le (by positivity),
                Real.mul_rpow hk_pos.le (Real.rpow_nonneg hx0.le θ), ← Real.rpow_mul hx0.le]
        _ ≤ c₂⁻¹ * ((k : ℝ) ^ q * x ^ (θ * q)) :=
              mul_le_mul_of_nonneg_right hc₂_q (by positivity)
    have hk_up : (k : ℝ) ^ q ≤ (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by dsimp only [q]; linarith)
    have hx_up : x ^ (θ * q + σ₀) ≤ x ^ (zeroDensityExponent A θ σ₀) := by
      rw [zeroDensityExponent_apply]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [q]; nlinarith)
    calc
      U⁻¹ * (U ^ (A * (1 - σ₀)) * x ^ σ₀)
          = U ^ q * x ^ σ₀ := by rw [← mul_assoc, hU_sub]
      _ ≤ c₂⁻¹ * ((k : ℝ) ^ q * (x ^ (θ * q) * x ^ σ₀)) := by
            have := mul_le_mul_of_nonneg_right hU_q (Real.rpow_nonneg hx0.le σ₀); linarith
      _ = c₂⁻¹ * ((k : ℝ) ^ q * x ^ (θ * q + σ₀)) := by rw [← Real.rpow_add hx0]
      _ ≤ c₂⁻¹ * ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hk_up hx_up (by positivity) (by positivity))
              (by positivity)
  set E_2 : ℝ := (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)
  have hmax_le : U⁻¹ * max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀) ≤
      x ^ ((A - 1) / 2) + c₂⁻¹ * E_2 := by
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le (he1.trans (le_add_of_nonneg_right (by positivity)))
      (he2.trans (le_add_of_nonneg_left (by positivity)))
  have ht2 : U⁻¹ * ((Real.log U) ^ B * Real.log x *
        max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀)) ≤
      (Real.log x) ^ (B + 1) * (x ^ ((A - 1) / 2) + c₂⁻¹ * E_2) := by
    calc
      U⁻¹ * ((Real.log U) ^ B * Real.log x *
          max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀))
          = ((Real.log U) ^ B * Real.log x) *
              (U⁻¹ * max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀)) := by ring
      _ ≤ (Real.log x) ^ (B + 1) * (x ^ ((A - 1) / 2) + c₂⁻¹ * E_2) :=
          mul_le_mul hlog2 hmax_le
            (mul_nonneg (by positivity) (le_max_of_le_left (by positivity))) (by positivity)
  have hp1 : 0 ≤ (Real.log x) ^ (B + 1) * x ^ ((A - 1) / 2) := by positivity
  have hp2 : 0 ≤ (Real.log x) ^ (B + 1) * E_2 := by positivity
  have hc₂_inv_ge1 : 1 ≤ c₂⁻¹ := (one_le_inv₀ hc₂_pos).mpr hc₂_le1
  have hcomb_in : U⁻¹ * (x ^ (1 / 2 : ℝ) * U * Real.log U) +
      U⁻¹ * ((Real.log U) ^ B * Real.log x *
        max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀)) ≤
      (1 + c₂⁻¹) * (Real.log x) ^ (B + 1) * (x ^ ((A - 1) / 2) + E_2) := by nlinarith
  calc
    (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter (fun ρ ↦ T₁ ≤ |ρ.im| ∧ |ρ.im| ≤ U),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|)))
        ≤ 2 * C₀ * (U⁻¹ * (x ^ (1 / 2 : ℝ) * U * Real.log U) +
            U⁻¹ * ((Real.log U) ^ B * Real.log x *
              max (U ^ (A / 2) * x ^ (1 / 2 : ℝ)) (U ^ (A * (1 - σ₀)) * x ^ σ₀))) :=
          (hshell_le.trans (mul_le_mul_of_nonneg_left hsum_U (by positivity))).trans_eq
            (by rw [div_eq_mul_inv]; ring)
    _ ≤ 2 * C₀ * ((1 + c₂⁻¹) * (Real.log x) ^ (B + 1) * (x ^ ((A - 1) / 2) + E_2)) :=
          mul_le_mul_of_nonneg_left hcomb_in (by positivity)
    _ = 2 * C₀ * (1 + c₂⁻¹) * (Real.log x) ^ (B + 1) * (x ^ ((A - 1) / 2) + E_2) := by ring

private lemma high_ordinate_zero_sum_le_of_kv {A B α θ c₀ : ℝ}
    (hA_lo : 2 ≤ A) (hA_hi : A ≤ 3) (hB : 0 < B) (hZD : RiemannZeta.HasZeroDensityBound A B)
    (hα : α ≠ 0) (hθ0 : 0 < θ)
    (hkv : ∀ {T : ℝ}, 3 ≤ T →
      let σ₀ : ℝ := 1 - c₀ / kvDenom T
      5 / 6 ≤ σ₀ ∧ σ₀ < 1 ∧
      ∀ {σ : ℝ}, ∀ ρ ∈ RiemannZeta.zetaZerosInBox σ T, ρ.re ≤ σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ), 3 ≤ x → 1 ≤ k →
      let σ₀ : ℝ := 1 - c₀ / kvDenom x
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
          (fun ρ ↦ ordinateCutoff α k x θ ≤ |ρ.im|),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤
        C * (Real.log x) ^ (B + 2) *
          (x ^ ((A - 1) / 2) +
            (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)) := by
  obtain ⟨C₀, hC₀, hmom⟩ := sum_rpow_re_zetaZerosInBox_le_of_kv hZD hkv
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  let c₂ : ℝ := min 1 (4 * θ * Real.pi * |α|)
  have hc₂_pos : 0 < c₂ := lt_min zero_lt_one (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 2 * C₀ * (1 + c₂⁻¹) * ((Real.log 2)⁻¹ + 1)
  refine ⟨C, by positivity, fun x k hx hk ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogx_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  set U₀ : ℝ := ordinateCutoff α k x θ
  obtain ⟨hU₀_ge4, _, _⟩ := ordinateCutoff_bounds hα hθ0 hx hk
  have hU₀_pos : 0 < U₀ := by linarith
  set σ₀ : ℝ := 1 - c₀ / kvDenom x
  by_cases hUx : x < U₀
  · have hemp : (RiemannZeta.zetaZerosInBox 0 x).filter (fun ρ ↦ U₀ ≤ |ρ.im|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ρ hρ; linarith [(RiemannZeta.mem_zetaZerosInBox.mp hρ).2.2.2]
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hUx
    set J : ℕ := ⌊Real.log x / Real.log 2⌋₊ + 1
    set s₀ := (RiemannZeta.zetaZerosInBox 0 x).filter (fun ρ ↦ U₀ ≤ |ρ.im|)
    let P : ℕ → ℂ → Prop := fun j ρ ↦
      (2 : ℝ) ^ j * U₀ ≤ |ρ.im| ∧ |ρ.im| ≤ min (2 * ((2 : ℝ) ^ j * U₀)) x
    have hcov : ∀ ρ ∈ s₀, ∃ j ∈ Finset.range J, P j ρ := fun ρ hρ ↦ by
      obtain ⟨hbx, hlo_im⟩ := Finset.mem_filter.mp hρ
      have hhi_im : |ρ.im| ≤ x := (RiemannZeta.mem_zetaZerosInBox.mp hbx).2.2.2
      have hdiv_ge1 : 1 ≤ |ρ.im| / U₀ := (one_le_div hU₀_pos).mpr hlo_im
      have hdiv_pos : 0 < |ρ.im| / U₀ := by linarith
      set q : ℝ := Real.log (|ρ.im| / U₀) / Real.log 2
      set j₀ : ℕ := ⌊q⌋₊
      have hj₀_le : (j₀ : ℝ) ≤ q :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hdiv_ge1) hlog2_pos.le)
      have h2j₀_lo : (2 : ℝ) ^ j₀ ≤ |ρ.im| / U₀ := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.exp_log hdiv_pos]
        exact Real.exp_le_exp.mpr (by linarith [(le_div_iff₀ hlog2_pos).mp hj₀_le])
      have h2j₀_hi : |ρ.im| / U₀ < 2 * (2 : ℝ) ^ j₀ := by
        have h2 := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one q))
        rwa [Real.exp_log hdiv_pos, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast, mul_comm] at h2
      have hj₀_lt_J : j₀ < J := by
        refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
        refine div_le_div_of_nonneg_right (Real.log_le_log hdiv_pos ?_) hlog2_pos.le
        exact (div_le_iff₀ hU₀_pos).mpr (hhi_im.trans (le_mul_of_one_le_right hx0.le (by linarith)))
      exact ⟨j₀, Finset.mem_range.mpr hj₀_lt_J, (le_div_iff₀ hU₀_pos).mp h2j₀_lo,
        le_min (((div_lt_iff₀ hU₀_pos).mp h2j₀_hi).le.trans_eq (by ring)) hhi_im⟩
    have hsum_cov := sum_le_sum_filter_of_cover s₀ (Finset.range J) P
      (fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|)))
      (fun _ _ ↦ by positivity) hcov
    set B_shell : ℝ := 2 * C₀ * (1 + c₂⁻¹) * (Real.log x) ^ (B + 1) *
      (x ^ ((A - 1) / 2) +
        (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀))
    have hB_shell_nn : 0 ≤ B_shell := by positivity
    have hshell_each : ∀ j ∈ Finset.range J,
        (∑ ρ ∈ s₀.filter (P j),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤ B_shell := fun j _ ↦ by
      set T₁ : ℝ := (2 : ℝ) ^ j * U₀
      by_cases hTx : T₁ ≤ x
      · have hT₁_lo : U₀ ≤ T₁ := le_mul_of_one_le_left hU₀_pos.le (one_le_pow₀ (by norm_num))
        have hsub : s₀.filter (P j) ⊆
            (RiemannZeta.zetaZerosInBox 0 x).filter
              (fun ρ ↦ T₁ ≤ |ρ.im| ∧ |ρ.im| ≤ min (2 * T₁) x) := fun ρ hρ ↦ by
          obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hρ
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hp⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (dyadic_shell_sum_le hA_lo hA_hi hB hC₀ hα hθ0 hx hk hT₁_lo hTx
            fun U hU2 hUx' ↦ hmom x x U (by linarith) hx hU2 hUx')
      · push Not at hTx
        have hemp : s₀.filter (P j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ρ hρ hP
          linarith [(RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1).2.2.2, hP.1]
        rw [hemp, Finset.sum_empty]; exact hB_shell_nn
    have hJ_le : (J : ℝ) ≤ ((Real.log 2)⁻¹ + 1) * Real.log x := by
      have hfl : (⌊Real.log x / Real.log 2⌋₊ : ℝ) ≤ Real.log x / Real.log 2 :=
        Nat.floor_le (div_nonneg hlogx_pos.le hlog2_pos.le)
      have hcast : (J : ℝ) = (⌊Real.log x / Real.log 2⌋₊ : ℝ) + 1 := by exact_mod_cast rfl
      rw [hcast, div_eq_mul_inv] at *; nlinarith
    calc
      (∑ ρ ∈ s₀, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|)))
          ≤ ∑ j ∈ Finset.range J, B_shell := hsum_cov.trans (Finset.sum_le_sum hshell_each)
      _ = (J : ℝ) * B_shell := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (((Real.log 2)⁻¹ + 1) * Real.log x) * B_shell :=
            mul_le_mul_of_nonneg_right hJ_le hB_shell_nn
      _ = C * ((Real.log x) ^ (B + 1) * (Real.log x) ^ (1 : ℝ)) *
            (x ^ ((A - 1) / 2) +
              (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)) := by
            rw [Real.rpow_one]; dsimp only [C, B_shell]; ring
      _ = C * (Real.log x) ^ (B + 2) *
            (x ^ ((A - 1) / 2) +
              (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)) := by
            rw [← Real.rpow_add hlogx_pos, show B + 1 + 1 = B + 2 by ring]

/-- Dyadic high-ordinate zero-sum bound over nontrivial zeros with
$4(1 + \theta \pi k |\alpha| (2x)^\theta) \le |\Im\rho| \le x$ under a zero-density estimate
`RiemannZeta.HasZeroDensityBound A B` with $2 \le A \le 3$. -/
theorem exists_high_ordinate_zero_sum_le {A B α θ : ℝ}
    (hA_lo : 2 ≤ A) (hA_hi : A ≤ 3) (hB : 0 < B) (hZD : RiemannZeta.HasZeroDensityBound A B)
    (hα : α ≠ 0) (hθ0 : 0 < θ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ), 3 ≤ x → 1 ≤ k →
      let σ₀ : ℝ :=
        1 - c₀ / ((Real.log x) ^ (2 / 3 : ℝ) * (Real.log (Real.log x)) ^ (1 / 3 : ℝ))
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
          (fun ρ ↦ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) ≤ |ρ.im|),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤
        C * (Real.log x) ^ (B + 2) *
          (x ^ ((A - 1) / 2) +
            (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)) := by
  obtain ⟨c₀, hc₀, hkv⟩ := exists_kv_cutoff
  exact ⟨c₀, hc₀, high_ordinate_zero_sum_le_of_kv hA_lo hA_hi hB hZD hα hθ0 hkv⟩

/-- Combined low- and high-ordinate weighted zero-sum bound with a shared Korobov–Vinogradov
constant $c_0 > 0$ for $2 \le A \le 3$. -/
theorem exists_combined_ordinate_zero_sum_le {A B α θ : ℝ}
    (hA_lo : 2 ≤ A) (hA_hi : A ≤ 3) (hB : 0 < B) (hZD : RiemannZeta.HasZeroDensityBound A B)
    (hα : α ≠ 0) (hθ0 : 0 < θ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ), 3 ≤ x → 1 ≤ k →
      let σ₀ : ℝ :=
        1 - c₀ / ((Real.log x) ^ (2 / 3 : ℝ) * (Real.log (Real.log x)) ^ (1 / 3 : ℝ))
      5 / 6 ≤ σ₀ ∧ σ₀ < 1 ∧
      (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
            (fun ρ ↦ |ρ.im| ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
          (fun ρ ↦ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) ≤ |ρ.im|),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤
        C * (Real.log x) ^ (B + 2) *
          ((k : ℝ) ^ (1 / 2 : ℝ) * x ^ ((1 + θ) / 2) + x ^ ((A - 1) / 2) +
            max ((k : ℝ) ^ (A / 2 - 1 / 2) * x ^ (zeroDensityExponent A θ (1 / 2)))
              ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀))) := by
  obtain ⟨c₀, hc₀, hkv⟩ := exists_kv_cutoff
  obtain ⟨C₁, hC₁, hlow⟩ := low_ordinate_zero_sum_le_of_kv (by linarith) hB hZD hα hθ0 hkv
  obtain ⟨C₂, hC₂, hhigh⟩ := high_ordinate_zero_sum_le_of_kv hA_lo hA_hi hB hZD hα hθ0 hkv
  refine ⟨c₀, hc₀, C₁ + C₂, by positivity, fun x k hx hk ↦ ?_⟩
  obtain ⟨hσ₀_lo, hσ₀_hi, _⟩ := hkv hx
  set σ₀ : ℝ := 1 - c₀ / kvDenom x
  refine ⟨hσ₀_lo, hσ₀_hi, ?_⟩
  have hl := hlow x k hx hk
  have hh := hhigh x k hx hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hlogx1 : 1 ≤ Real.log x := log_three_gt_one.le.trans (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog_step : (Real.log x) ^ (B + 1) ≤ (Real.log x) ^ (B + 2) :=
    Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith)
  set T_a : ℝ := (k : ℝ) ^ (1 / 2 : ℝ) * x ^ ((1 + θ) / 2)
  set T_b : ℝ := x ^ ((A - 1) / 2)
  set E_1 : ℝ := (k : ℝ) ^ (A / 2 - 1 / 2) * x ^ (zeroDensityExponent A θ (1 / 2))
  set E_2 : ℝ := (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)
  have hTa : 0 ≤ T_a := by positivity
  have hTb : 0 ≤ T_b := by positivity
  have hE1 : 0 ≤ E_1 := by positivity
  have hE2_max : E_2 ≤ max E_1 E_2 := le_max_right _ _
  have hmax_nn : 0 ≤ max E_1 E_2 := le_max_of_le_left hE1
  have hl' : C₁ * (Real.log x) ^ (B + 1) * (T_a + max E_1 E_2) ≤
      C₁ * (Real.log x) ^ (B + 2) * (T_a + T_b + max E_1 E_2) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_step hC₁.le) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hh' : C₂ * (Real.log x) ^ (B + 2) * (T_b + E_2) ≤
      C₂ * (Real.log x) ^ (B + 2) * (T_a + T_b + max E_1 E_2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact (add_le_add hl hh).trans
    ((add_le_add hl' hh').trans_eq (by dsimp only [T_a, T_b, E_1, E_2, σ₀, kvDenom]; ring))

private lemma pow_mul_exp_neg_le {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (m : ℕ) :
    v ^ m * Real.exp (-a * v) ≤ (m.factorial : ℝ) / a ^ m := by
  have h1 : (a * v) ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (a * v) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (a * v) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.self_mem_range_succ m)
  have h2 := h1.trans (Real.sum_le_exp_of_nonneg (mul_nonneg ha.le hv) (m + 1))
  have h3 := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)).mp h2) (Real.exp_pos (-a * v)).le
  rw [mul_right_comm (Real.exp (a * v)), ← Real.exp_add, show a * v + -a * v = 0 by ring,
    Real.exp_zero, one_mul, mul_pow] at h3
  rw [le_div_iff₀ (pow_pos ha m)]
  linarith

private lemma rpow_le_max_of_mem_Icc {a b u : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b)
    (r : ℝ) : u ^ r ≤ max (a ^ r) (b ^ r) := by
  by_cases hr : 0 ≤ r
  · exact le_max_of_le_right (Real.rpow_le_rpow (ha.le.trans hau) hub hr)
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos ha hau (le_of_not_ge hr))

private lemma exists_rpow_neg_mul_log_rpow_le_exp_neg_third {δ M c : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x →
      x ^ (-δ) * (Real.log x) ^ M ≤ K * Real.exp (-c * (Real.log x) ^ (1 / 3 : ℝ)) := by
  let m : ℕ := ⌈max M 0⌉₊
  let K : ℝ := ((m.factorial : ℝ) / (δ / 2) ^ m) * Real.exp (|c| * (2 * |c| / δ + 1))
  refine ⟨K, by positivity, fun x hx ↦ ?_⟩
  set L : ℝ := Real.log x
  have hL_gt1 : 1 < L := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) hx)
  have hL_pos : 0 < L := by linarith
  have hLM : L ^ M ≤ L ^ m :=
    (Real.rpow_le_rpow_of_exponent_le hL_gt1.le
      ((le_max_left M 0).trans (Nat.le_ceil _))).trans_eq (Real.rpow_natCast L m)
  have hx_exp : x ^ (-δ) = Real.exp (-(δ / 2) * L) * Real.exp (-(δ / 2) * L) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < x), ← Real.exp_add]; congr 1; dsimp only [L]; ring
  have hfac1 : L ^ m * Real.exp (-(δ / 2) * L) ≤ (m.factorial : ℝ) / (δ / 2) ^ m :=
    pow_mul_exp_neg_le (by positivity) hL_pos.le m
  set u : ℝ := L ^ (1 / 3 : ℝ)
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow hL_gt1.le (by positivity)
  have hu3 : u ^ 3 = L := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hlin : -(δ / 2) * L + c * u ≤ |c| * (2 * |c| / δ + 1) := by
    have hcu : c * u ≤ |c| * u := mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    rw [← hu3]
    by_cases hu_hi : u ≤ 2 * |c| / δ + 1
    · have h1 := mul_le_mul_of_nonneg_left hu_hi (abs_nonneg c)
      have h2 : 0 ≤ (δ / 2) * u ^ 3 := by positivity
      linarith
    · push Not at hu_hi
      have hcu2 : |c| < (δ / 2) * u ^ 2 := by
        have := (div_lt_iff₀ hδ).mp (show 2 * |c| / δ < u ^ 2 by nlinarith); linarith
      have hcu3 : |c| * u < (δ / 2) * u ^ 3 := by nlinarith
      have hnn : 0 ≤ |c| * (2 * |c| / δ + 1) := by positivity
      linarith
  have hfac2 : Real.exp (-(δ / 2) * L) ≤
      Real.exp (|c| * (2 * |c| / δ + 1)) * Real.exp (-c * u) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc
    x ^ (-δ) * L ^ M
        ≤ (L ^ m * Real.exp (-(δ / 2) * L)) * Real.exp (-(δ / 2) * L) := by
          rw [hx_exp]; exact (mul_le_mul_of_nonneg_left hLM (by positivity)).trans_eq (by ring)
    _ ≤ ((m.factorial : ℝ) / (δ / 2) ^ m) *
          (Real.exp (|c| * (2 * |c| / δ + 1)) * Real.exp (-c * u)) :=
        mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    _ = K * Real.exp (-c * u) := by dsimp only [K]; ring

/-- Elementary asymptotic domination showing that any polynomial decay $x^{-\delta} (\log x)^M$
with $\delta > 0$ is bounded on $[2, \infty)$ by a constant multiple of
$\exp(-c_0 (\log x)^{1/3 - \varepsilon})$ for every $\varepsilon > 0$ and $c_0 \in \mathbb{R}$. -/
theorem exists_rpow_neg_mul_log_rpow_le_exp_neg
    {δ M c₀ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x →
      x ^ (-δ) * (Real.log x) ^ M ≤
        K * Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
  obtain ⟨K₃, hK₃, hge3⟩ :=
    exists_rpow_neg_mul_log_rpow_le_exp_neg_third (δ := δ) (M := M) (c := |c₀|) hδ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_M : ℝ := max ((Real.log 2) ^ M) ((Real.log 3) ^ M)
  let B₀ : ℝ := max ((Real.log 2) ^ (1 / 3 - ε)) ((Real.log 3) ^ (1 / 3 - ε))
  have hKM_pos : 0 < K_M := lt_max_of_lt_left (Real.rpow_pos_of_pos hlog2_pos M)
  let K₂ : ℝ := K_M * Real.exp (|c₀| * B₀)
  refine ⟨max K₂ K₃, lt_max_of_lt_left (by positivity), fun x hx ↦ ?_⟩
  by_cases hx3 : 3 ≤ x
  · have hL_gt1 : 1 < Real.log x :=
      lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) hx3)
    have hL_pos : 0 < Real.log x := by linarith
    have hpow : (Real.log x) ^ (1 / 3 - ε) ≤ (Real.log x) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
    have hexp_le : Real.exp (-|c₀| * (Real.log x) ^ (1 / 3 : ℝ)) ≤
        Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self c₀)
        (Real.rpow_nonneg hL_pos.le (1 / 3 - ε))
      have h2 := mul_le_mul_of_nonneg_left hpow (abs_nonneg c₀)
      linarith
    exact (hge3 x hx3).trans
      (mul_le_mul (le_max_right _ _) hexp_le (by positivity) (lt_max_of_lt_right hK₃).le)
  · push Not at hx3
    have hlog_lo : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hlog_hi : Real.log x ≤ Real.log 3 := Real.log_le_log (by linarith) hx3.le
    have hx_decay : x ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hLM := rpow_le_max_of_mem_Icc hlog2_pos hlog_lo hlog_hi M
    have hL_eps := rpow_le_max_of_mem_Icc hlog2_pos hlog_lo hlog_hi (1 / 3 - ε)
    have hexp1 : 1 ≤ Real.exp (|c₀| * B₀) * Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self c₀)
        (Real.rpow_nonneg (hlog2_pos.le.trans hlog_lo) (1 / 3 - ε))
      have h2 := mul_le_mul_of_nonneg_left hL_eps (abs_nonneg c₀)
      linarith
    calc
      x ^ (-δ) * (Real.log x) ^ M
          ≤ K_M := (mul_le_mul hx_decay hLM
            (Real.rpow_nonneg (hlog2_pos.le.trans hlog_lo) M) zero_le_one).trans_eq (one_mul _)
      _ ≤ K₂ * Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) :=
            (le_mul_of_one_le_right hKM_pos.le hexp1).trans_eq (by dsimp only [K₂]; ring)
      _ ≤ max K₂ K₃ * Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Elementary asymptotic domination showing that any Korobov–Vinogradov saving factor
$(\log x)^M \exp(-c_1 (\log x)^{1/3} (\log \log x)^{-1/3})$ with $c_1 > 0$ is bounded on
$[3, \infty)$ by a constant multiple of $\exp(-c_0 (\log x)^{1/3 - \varepsilon})$ for every
$\varepsilon > 0$ and $c_0 \in \mathbb{R}$. -/
theorem exists_log_rpow_mul_exp_korobov_le_exp_neg
    {M c₁ c₀ ε : ℝ} (hc₁ : 0 < c₁) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x →
      (Real.log x) ^ M *
        Real.exp (-c₁ * (Real.log x) ^ (1 / 3 : ℝ) /
          (Real.log (Real.log x)) ^ (1 / 3 : ℝ)) ≤
        K * Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
  let δ₀ : ℝ := min ε (1 / 6)
  have hδ₀_pos : 0 < δ₀ := lt_min hε (by norm_num)
  have hδ₀_le_eps : δ₀ ≤ ε := min_le_left _ _
  have hδ₀_le_six : δ₀ ≤ 1 / 6 := min_le_right _ _
  let α : ℝ := 3 * δ₀ / 2
  have hα_pos : 0 < α := by positivity
  let p : ℝ := 1 / 3 - δ₀ / 2
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  let c₂ : ℝ := c₁ / (α⁻¹) ^ (1 / 3 : ℝ)
  have hc₂_pos : 0 < c₂ := by positivity
  let m : ℕ := ⌈max (M / p) 0⌉₊
  let U_max : ℝ := max 1 (2 * (|c₀| + 1) / c₂)
  have hU_max_ge1 : 1 ≤ U_max := le_max_left _ _
  let B_max : ℝ := |c₀| * U_max ^ (2 / (3 * δ₀))
  let K : ℝ := ((m.factorial : ℝ) / (c₂ / 2) ^ m) * Real.exp B_max
  refine ⟨K, by positivity, fun x hx ↦ ?_⟩
  set L : ℝ := Real.log x
  have hL_gt1 : 1 < L := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) hx)
  have hL_pos : 0 < L := by linarith
  set LL : ℝ := Real.log L
  have hLL_pos : 0 < LL := Real.log_pos hL_gt1
  have hLL_ub : LL ≤ α⁻¹ * L ^ α := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos α)
    rw [Real.log_rpow hL_pos] at h1
    exact (le_inv_mul_iff₀ hα_pos).mpr (by linarith)
  have hLL_rpow : LL ^ (1 / 3 : ℝ) ≤ (α⁻¹) ^ (1 / 3 : ℝ) * L ^ (δ₀ / 2) := by
    calc
      LL ^ (1 / 3 : ℝ) ≤ (α⁻¹ * L ^ α) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hLL_pos.le hLL_ub (by positivity)
      _ = (α⁻¹) ^ (1 / 3 : ℝ) * L ^ (δ₀ / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL_pos.le]
            congr 2; dsimp only [α]; ring
  have hkv_lb : c₂ * L ^ p ≤ c₁ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ) := by
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg hc₁.le (Real.rpow_nonneg hL_pos.le (1 / 3 : ℝ)))
      (Real.rpow_pos_of_pos hLL_pos (1 / 3 : ℝ)) hLL_rpow
    have heq : c₁ * L ^ (1 / 3 : ℝ) / ((α⁻¹) ^ (1 / 3 : ℝ) * L ^ (δ₀ / 2)) = c₂ * L ^ p := by
      rw [show L ^ p = L ^ (1 / 3 : ℝ) / L ^ (δ₀ / 2) from Real.rpow_sub hL_pos (1 / 3) (δ₀ / 2)]
      dsimp only [c₂]; ring
    exact heq ▸ hdiv
  set v : ℝ := L ^ p
  have hv_ge1 : 1 ≤ v := Real.one_le_rpow hL_gt1.le hp_pos.le
  have hLM_le : L ^ M ≤ v ^ m := by
    have hv_eq : v ^ (M / p) = L ^ M := by
      dsimp only [v]; rw [← Real.rpow_mul hL_pos.le, mul_div_cancel₀ M hp_pos.ne']
    rw [← hv_eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hv_ge1 ((le_max_left _ _).trans (Nat.le_ceil _))
  have hfac1 : L ^ M * Real.exp (-(c₂ / 2) * v) ≤ (m.factorial : ℝ) / (c₂ / 2) ^ m :=
    (mul_le_mul_of_nonneg_right hLM_le (by positivity)).trans
      (pow_mul_exp_neg_le (by positivity) (by linarith) m)
  set u : ℝ := L ^ (δ₀ / 2)
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow hL_gt1.le (by positivity)
  have hlin : -(c₂ / 2) * v + c₀ * L ^ (1 / 3 - ε) ≤ B_max := by
    have hB_nn : 0 ≤ B_max := by positivity
    by_cases hu_hi : U_max ≤ u
    · have hu_c : 2 * |c₀| / c₂ ≤ u :=
        (div_le_div_of_nonneg_right (by linarith) hc₂_pos.le).trans
          ((le_max_right _ _).trans hu_hi)
      have hpow_le : L ^ (1 / 3 - ε) ≤ v / u :=
        (Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by dsimp only [p]; linarith)).trans_eq
          (Real.rpow_sub hL_pos p (δ₀ / 2))
      have h1 : c₀ * L ^ (1 / 3 - ε) ≤ |c₀| * (v / u) :=
        (mul_le_mul_of_nonneg_right (le_abs_self c₀) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg c₀))
      have h2 : |c₀| / u ≤ c₂ / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith [(div_le_iff₀ hc₂_pos).mp hu_c]
      have h3 : |c₀| * (v / u) ≤ (c₂ / 2) * v := by
        rw [show |c₀| * (v / u) = (|c₀| / u) * v by ring]
        exact mul_le_mul_of_nonneg_right h2 (by linarith)
      linarith
    · push Not at hu_hi
      have hL_ub : L ≤ U_max ^ (2 / δ₀) := by
        have heq : u ^ (2 / δ₀) = L := by
          dsimp only [u]
          rw [← Real.rpow_mul hL_pos.le,
            show δ₀ / 2 * (2 / δ₀) = 1 by field_simp [hδ₀_pos.ne'], Real.rpow_one]
        rw [← heq]; exact Real.rpow_le_rpow (by linarith) hu_hi.le (by positivity)
      have hL3 : L ^ (1 / 3 - ε) ≤ U_max ^ (2 / (3 * δ₀)) := by
        calc
          L ^ (1 / 3 - ε) ≤ (U_max ^ (2 / δ₀)) ^ (1 / 3 : ℝ) :=
                (Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)).trans
                  (Real.rpow_le_rpow hL_pos.le hL_ub (by positivity))
          _ = U_max ^ (2 / (3 * δ₀)) := by
                rw [← Real.rpow_mul (by linarith),
                  show 2 / δ₀ * (1 / 3 : ℝ) = 2 / (3 * δ₀) by ring]
      have hc0_ub : c₀ * L ^ (1 / 3 - ε) ≤ B_max :=
        (mul_le_mul_of_nonneg_right (le_abs_self c₀) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hL3 (abs_nonneg c₀))
      have hv_term : 0 ≤ (c₂ / 2) * v := by positivity
      linarith
  have hexp_split : Real.exp (-c₁ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ)) ≤
      Real.exp (-(c₂ / 2) * v) * Real.exp (-(c₂ / 2) * v) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have : -c₁ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ) =
        -(c₁ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ)) := by ring
    linarith
  have hfac2 : Real.exp (-(c₂ / 2) * v) ≤
      Real.exp B_max * Real.exp (-c₀ * L ^ (1 / 3 - ε)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc
    L ^ M * Real.exp (-c₁ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ))
        ≤ (L ^ M * Real.exp (-(c₂ / 2) * v)) * Real.exp (-(c₂ / 2) * v) :=
          (mul_le_mul_of_nonneg_left hexp_split (by positivity)).trans_eq (by ring)
    _ ≤ ((m.factorial : ℝ) / (c₂ / 2) ^ m) *
          (Real.exp B_max * Real.exp (-c₀ * L ^ (1 / 3 - ε))) :=
        mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    _ = K * Real.exp (-c₀ * L ^ (1 / 3 - ε)) := by dsimp only [K]; ring

private lemma subterm_bounds_of_lt_rpow {A θ ε c₀ x : ℝ} {k : ℕ}
    (hA_lo : 2 ≤ A) (hA_hi : A ≤ 12 / 5) (hε : 0 < ε)
    (hx : 3 ≤ x) (hk : 1 ≤ k) (hk_lt : (k : ℝ) < x ^ (1 / A - θ - ε)) :
    let σ₀ : ℝ := 1 - c₀ / kvDenom x
    σ₀ < 1 →
      (k : ℝ) ^ (1 / 2 : ℝ) * x ^ ((1 + θ) / 2) ≤
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * x ^ (-ε) ∧
      (k : ℝ) ^ (A / 2 - 1 / 2) * x ^ (zeroDensityExponent A θ (1 / 2)) ≤
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * x ^ (-(A / 2 * ε)) ∧
      x ^ ((A - 1) / 2) ≤
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * x ^ (-(11 / 120 : ℝ)) ∧
      (k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀) ≤
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
          Real.exp (-(A * ε * c₀) * (Real.log x) ^ (1 / 3 : ℝ) /
            (Real.log (Real.log x)) ^ (1 / 3 : ℝ)) := by
  intro σ₀ hσ₀_hi
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hA_pos : 0 < A := by linarith
  have hinvA_le : 1 / A ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hA_lo
  have hkA_lt : (k : ℝ) ^ A * x ^ (θ * A - 1) ≤ x ^ (-A * ε) := by
    have h1 : (k : ℝ) ^ A ≤ (x ^ (1 / A - θ - ε)) ^ A :=
      Real.rpow_le_rpow hk_pos.le hk_lt.le hA_pos.le
    rw [← Real.rpow_mul hx0.le,
      show (1 / A - θ - ε) * A = 1 - θ * A - A * ε by field_simp [hA_pos.ne']] at h1
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
      (by rw [← Real.rpow_add hx0]; congr 1; ring)
  have hfactor : ∀ σ : ℝ,
      (k : ℝ) ^ (A * (1 - σ) - 1 / 2) * x ^ (zeroDensityExponent A θ σ) =
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
          ((k : ℝ) ^ A * x ^ (θ * A - 1)) ^ (1 - σ) := fun σ ↦ by
    have hkr : (k : ℝ) ^ (A * (1 - σ) - 1 / 2) =
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * ((k : ℝ) ^ A) ^ (1 - σ) := by
      rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; congr 1; ring
    have hxr : x ^ (zeroDensityExponent A θ σ) =
        x ^ (1 - θ / 2) * (x ^ (θ * A - 1)) ^ (1 - σ) := by
      rw [zeroDensityExponent_apply, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; congr 1; ring
    rw [hkr, hxr, Real.mul_rpow (by positivity) (by positivity)]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hk1_le : (k : ℝ) * x ^ (θ - 1 / 2) ≤ x ^ (-ε) := by
      calc
        (k : ℝ) * x ^ (θ - 1 / 2) ≤ x ^ (1 / A - 1 / 2 - ε) :=
              (mul_le_mul_of_nonneg_right hk_lt.le (by positivity)).trans_eq
                (by rw [← Real.rpow_add hx0]; congr 1; ring)
        _ ≤ x ^ (-ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hkr : (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := by
      have : (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by norm_num
      rw [this, Real.rpow_add hk_pos, Real.rpow_one]
    have hxr : x ^ (1 - θ / 2) * x ^ (θ - 1 / 2) = x ^ ((1 + θ) / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hid : (k : ℝ) ^ (1 / 2 : ℝ) * x ^ ((1 + θ) / 2) =
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * ((k : ℝ) * x ^ (θ - 1 / 2)) := by
      rw [← hkr, ← hxr]; ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left hk1_le (by positivity)
  · have h := hfactor (1 / 2)
    rw [show A * (1 - (1 / 2 : ℝ)) = A / 2 by ring,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    rw [h]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Real.rpow_le_rpow (by positivity) hkA_lt (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hx0.le]; congr 1; ring)
  · have hk_half : (k : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / (2 * A) - θ / 2) := by
      have h0 : (k : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ ((1 / A - θ - ε) * (1 / 2 : ℝ)) :=
        (Real.rpow_le_rpow hk_pos.le hk_lt.le (by norm_num)).trans_eq
          (Real.rpow_mul hx0.le _ _).symm
      have hdiv2 : 1 / (2 * A) = (1 / A) / 2 := by ring
      exact h0.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hexp_A : (A - 1) / 2 + 1 / (2 * A) - 1 ≤ -(11 / 120 : ℝ) := by
      have hfac : A ^ 2 - 3 * A + 1 = (A - 2) * (A - 12 / 5) + (7 / 5) * A - 19 / 5 := by ring
      have hprod : (A - 2) * (A - 12 / 5) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      rw [show (A - 1) / 2 + 1 / (2 * A) - 1 = (A ^ 2 - 3 * A + 1) / (2 * A) by
        field_simp [hA_pos.ne']; ring, div_le_iff₀ (by linarith : 0 < 2 * A)]
      linarith
    have hk_inv_one : (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc
      x ^ ((A - 1) / 2)
          ≤ ((k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 / (2 * A) - θ / 2)) * x ^ ((A - 1) / 2) := by
            nth_rw 1 [← one_mul (x ^ ((A - 1) / 2)), ← hk_inv_one]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_half (by positivity)) (by positivity)
      _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
            x ^ ((A - 1) / 2 + 1 / (2 * A) - 1) := by
            rw [mul_assoc, ← Real.rpow_add hx0, mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
      _ ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) * x ^ (-(11 / 120 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 hexp_A) (by positivity)
  · rw [hfactor σ₀]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1_sub_pos : 0 < 1 - σ₀ := by linarith
    have h1_sub_eq : 1 - σ₀ = c₀ / kvDenom x := by dsimp only [σ₀]; ring
    set L : ℝ := Real.log x
    have hL_pos : 0 < L :=
      lt_of_lt_of_le (by linarith [log_three_gt_one]) (Real.log_le_log (by norm_num) hx)
    have hL_div : L / L ^ (2 / 3 : ℝ) = L ^ (1 / 3 : ℝ) := by
      rw [show (1 / 3 : ℝ) = 1 - 2 / 3 by norm_num, Real.rpow_sub hL_pos, Real.rpow_one]
    calc
      ((k : ℝ) ^ A * x ^ (θ * A - 1)) ^ (1 - σ₀)
          ≤ Real.exp (L * (-A * ε * (1 - σ₀))) :=
            (Real.rpow_le_rpow (by positivity) hkA_lt h1_sub_pos.le).trans_eq
              (by rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0])
      _ = Real.exp (-(A * ε * c₀) * L ^ (1 / 3 : ℝ) / (Real.log L) ^ (1 / 3 : ℝ)) := by
            congr 1
            rw [h1_sub_eq]
            dsimp only [kvDenom]
            rw [show Real.log x = L from rfl,
              show L * (-A * ε * (c₀ / (L ^ (2 / 3 : ℝ) * (Real.log L) ^ (1 / 3 : ℝ)))) =
                -(A * ε * c₀) * (L / L ^ (2 / 3 : ℝ)) / (Real.log L) ^ (1 / 3 : ℝ) by ring,
              hL_div]

/-- Unified Korobov–Vinogradov sub-exponential saving with explicit
$\exp(-c_0 (\log x)^{1/3} (\log \log x)^{-1/3})$ decay ($c_0 > 0$) for the combined low- and
high-ordinate zero sums under `RiemannZeta.HasZeroDensityBound A B` with $2 \le A \le 12/5$ and
$1 \le k < x^{1/A - \theta - \varepsilon}$. -/
theorem exists_zeroSums_le_korobov_of_hasZeroDensityBound
    {A B α θ ε : ℝ} (hA_lo : 2 ≤ A) (hA_hi : A ≤ 12 / 5)
    (hB : 0 < B) (hZD : RiemannZeta.HasZeroDensityBound A B)
    (hα : α ≠ 0) (hθ0 : 0 < θ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
      3 ≤ x → 1 ≤ k → (k : ℝ) < x ^ (1 / A - θ - ε) →
      (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
            (fun ρ ↦ |ρ.im| ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
          (fun ρ ↦ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) ≤ |ρ.im|),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤
        C * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
          Real.exp (-c₀ * (Real.log x) ^ (1 / 3 : ℝ) /
            (Real.log (Real.log x)) ^ (1 / 3 : ℝ)) := by
  obtain ⟨c_kv, hc_kv, C₀, hC₀, hcomb⟩ :=
    exists_combined_ordinate_zero_sum_le hA_lo (by linarith) hB hZD hα hθ0
  have hA_pos : 0 < A := by linarith
  let c₀ : ℝ := A * ε * c_kv / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hll3_pos : 0 < (Real.log (Real.log 3)) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (Real.log_pos log_three_gt_one) _
  let c_lin : ℝ := c₀ / (Real.log (Real.log 3)) ^ (1 / 3 : ℝ)
  obtain ⟨K₁, hK₁, hb1⟩ :=
    exists_rpow_neg_mul_log_rpow_le_exp_neg_third (δ := ε) (M := B + 2) (c := c_lin) hε
  obtain ⟨K₂, hK₂, hb2⟩ :=
    exists_rpow_neg_mul_log_rpow_le_exp_neg_third (δ := A / 2 * ε) (M := B + 2) (c := c_lin)
      (by positivity)
  obtain ⟨K₃, hK₃, hb3⟩ :=
    exists_rpow_neg_mul_log_rpow_le_exp_neg_third (δ := 11 / 120) (M := B + 2) (c := c_lin)
      (by norm_num)
  obtain ⟨K₄, hK₄, hb4⟩ :=
    exists_log_rpow_mul_exp_korobov_le_exp_neg (M := B + 2) (c₁ := c₀) (c₀ := 0) hc₀_pos hε
  refine ⟨c₀, hc₀_pos, C₀ * (K₁ + K₃ + max K₂ K₄), by positivity, fun x k hx hk hk_lt ↦ ?_⟩
  obtain ⟨_, hσ₀_hi, hsum⟩ := hcomb x k hx hk
  obtain ⟨hs1, hs2, hs3, hs4⟩ :=
    subterm_bounds_of_lt_rpow hA_lo hA_hi hε hx hk hk_lt hσ₀_hi
  set L : ℝ := Real.log x
  set LL : ℝ := Real.log L
  set E_kv : ℝ := Real.exp (-c₀ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ))
  set P : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2)
  have hP_nn : 0 ≤ P := by positivity
  have hL_nn : 0 ≤ L ^ (B + 2) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hexp_dom : Real.exp (-c_lin * L ^ (1 / 3 : ℝ)) ≤ E_kv := by
    refine Real.exp_le_exp.mpr ?_
    have hlog3_le : Real.log 3 ≤ L := Real.log_le_log (by norm_num) hx
    have hll_le : (Real.log (Real.log 3)) ^ (1 / 3 : ℝ) ≤ LL ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (Real.log_pos log_three_gt_one).le
        (Real.log_le_log (by linarith [log_three_gt_one]) hlog3_le) (by positivity)
    have hdiv : c₀ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ) ≤ c_lin * L ^ (1 / 3 : ℝ) :=
      (div_le_div_of_nonneg_left
        (mul_nonneg hc₀_pos.le (Real.rpow_nonneg (by linarith [log_three_gt_one]) _))
        hll3_pos hll_le).trans_eq (by dsimp only [c_lin]; ring)
    have hneg : -c₀ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ) =
        -(c₀ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ)) := by ring
    linarith
  have hpoly : ∀ {T K_i δ : ℝ}, 0 < K_i → T ≤ P * x ^ (-δ) →
      x ^ (-δ) * L ^ (B + 2) ≤ K_i * Real.exp (-c_lin * L ^ (1 / 3 : ℝ)) →
      L ^ (B + 2) * T ≤ K_i * P * E_kv := fun {T K_i δ} hKi hT hb ↦ by
    calc
      L ^ (B + 2) * T ≤ P * (x ^ (-δ) * L ^ (B + 2)) :=
            (mul_le_mul_of_nonneg_left hT hL_nn).trans_eq (by ring)
      _ ≤ P * (K_i * E_kv) :=
            mul_le_mul_of_nonneg_left
              ((hb).trans (mul_le_mul_of_nonneg_left hexp_dom hKi.le)) hP_nn
      _ = K_i * P * E_kv := by ring
  have hd1 := hpoly hK₁ hs1 (hb1 x hx)
  have hd2 := hpoly hK₂ hs2 (hb2 x hx)
  have hd3 := hpoly hK₃ hs3 (hb3 x hx)
  set σ₀ : ℝ := 1 - c_kv / kvDenom x
  have hd4 : L ^ (B + 2) *
        ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)) ≤ K₄ * P * E_kv := by
    have hb4' := hb4 x hx
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hb4'
    have hexp2 : Real.exp (-(A * ε * c_kv) * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ)) =
        Real.exp (-c₀ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ)) * E_kv := by
      dsimp only [E_kv, c₀]; rw [← Real.exp_add]; congr 1; ring
    calc
      L ^ (B + 2) * ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀))
          ≤ P * (L ^ (B + 2) * Real.exp (-c₀ * L ^ (1 / 3 : ℝ) / LL ^ (1 / 3 : ℝ))) * E_kv := by
            exact (mul_le_mul_of_nonneg_left hs4 hL_nn).trans_eq (by rw [hexp2]; ring)
      _ ≤ K₄ * P * E_kv :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hb4' hP_nn) (by positivity)).trans_eq (by ring)
  have hd_max : L ^ (B + 2) *
      max ((k : ℝ) ^ (A / 2 - 1 / 2) * x ^ (zeroDensityExponent A θ (1 / 2)))
        ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀)) ≤
      max K₂ K₄ * P * E_kv := by
    rw [mul_max_of_nonneg _ _ hL_nn]
    exact max_le
      (hd2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hP_nn) (by positivity)))
      (hd4.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hP_nn) (by positivity)))
  have hsum4 : L ^ (B + 2) *
      ((k : ℝ) ^ (1 / 2 : ℝ) * x ^ ((1 + θ) / 2) + x ^ ((A - 1) / 2) +
        max ((k : ℝ) ^ (A / 2 - 1 / 2) * x ^ (zeroDensityExponent A θ (1 / 2)))
          ((k : ℝ) ^ (A * (1 - σ₀) - 1 / 2) * x ^ (zeroDensityExponent A θ σ₀))) ≤
      (K₁ + K₃ + max K₂ K₄) * P * E_kv := by linarith
  refine hsum.trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum4 hC₀.le).trans_eq (by dsimp only [P]; ring)

/-- Unified sub-exponential saving
$O(k^{-1/2} x^{1 - \theta/2} \exp(-c_0 (\log x)^{1/3 - \varepsilon}))$ for the combined low- and
high-ordinate zero sums under `RiemannZeta.HasZeroDensityBound A B` with $2 \le A \le 12/5$ and
$1 \le k < x^{1/A - \theta - \varepsilon}$. -/
theorem exists_zeroSums_le_subexp_of_hasZeroDensityBound
    {A B α θ ε : ℝ} (hA_lo : 2 ≤ A) (hA_hi : A ≤ 12 / 5)
    (hB : 0 < B) (hZD : RiemannZeta.HasZeroDensityBound A B)
    (hα : α ≠ 0) (hθ0 : 0 < θ) (hε : 0 < ε) (c₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (k : ℕ),
      3 ≤ x → 1 ≤ k → (k : ℝ) < x ^ (1 / A - θ - ε) →
      (Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ))⁻¹ *
        (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
            (fun ρ ↦ |ρ.im| ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ)),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ ρ.re) +
      (∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 x).filter
          (fun ρ ↦ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) ≤ |ρ.im|),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x ^ ρ.re / (1 + |ρ.im|))) ≤
        C * (k : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 - θ / 2) *
          Real.exp (-c₀ * (Real.log x) ^ (1 / 3 - ε)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hkor⟩ :=
    exists_zeroSums_le_korobov_of_hasZeroDensityBound hA_lo hA_hi hB hZD hα hθ0 hε
  obtain ⟨K, hK, hdom⟩ :=
    exists_log_rpow_mul_exp_korobov_le_exp_neg (M := 0) (c₁ := c₁) (c₀ := c₀) hc₁ hε
  refine ⟨C₁ * K, by positivity, fun x k hx hk hk_lt ↦ ?_⟩
  have h1 := hkor x k hx hk hk_lt
  have h2 := hdom x hx
  rw [Real.rpow_zero, one_mul] at h2
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

end Papers.arxiv_2203_12168
