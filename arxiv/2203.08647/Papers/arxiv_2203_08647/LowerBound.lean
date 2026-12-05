module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. Alameda, Caroline Bang, Zachary
   Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel, "Cutoff in the
   Bernoulli-Laplace model with $O(n)$ swaps", arXiv:2203.08647,
   https://arxiv.org/abs/2203.08647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08647.EigenAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total Variation Lower Bound for the $(n, k)$-Bernoulli–Laplace Model

Formalizes Section 3.2 (, Theorem 3.4) of
`mixing_penultimate.tex` (`arXiv:2203.08647`):
* Stationary mean and variance of $f(x) = \sqrt{n - 1} f_1(x)$:
  `sum_blStationary_mul_scaledEigen` and `sum_blStationary_mul_scaledEigen_sq_le_half`.
* Time-$t$ mean and variance starting from $0$:
  `expect_zero_scaledEigen` and `variance_zero_scaledEigen_eventually_le`.
* Chebyshev concentration and total-variation / mixing-time lower bounds:
  `blLowerBoundConst`, `tvDist_zero_ge_one_sub_of_le`, `blTvDist_ge_one_sub_of_le`, and
  `blMixingTime_ge_sub_const`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2203_08647

/-! ### 1. Stationary and Time-$t$ Moments of $f(x) = \sqrt{n - 1} f_1(x)$ -/

/-- Stationary expectation $\mathbb{E}_{\pi_n}[f] = 0$ for $f(x) = \sqrt{n - 1} f_1(x)$. -/
theorem sum_blStationary_mul_scaledEigen {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : Fin (n + 1), blStationary n x * (Real.sqrt ((n : ℝ) - 1) * blEigen1 n x) = 0 := by
  have hfac : ∑ x : Fin (n + 1), blStationary n x * (Real.sqrt ((n : ℝ) - 1) * blEigen1 n x) =
      Real.sqrt ((n : ℝ) - 1) * ∑ x : Fin (n + 1), blStationary n x * blEigen1 n x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hfac, sum_blStationary_mul_blEigen1 hn, mul_zero]

/-- Stationary variance bound $\mathrm{Var}_{\pi_n}(f) = \frac{n - 1}{2n - 1} \le \frac{1}{2}$
for $n \ge 2$. -/
theorem sum_blStationary_mul_scaledEigen_sq_le_half {n : ℕ} (hn : 2 ≤ n) :
    ∑ x : Fin (n + 1),
      blStationary n x * (Real.sqrt ((n : ℝ) - 1) * blEigen1 n x) ^ 2 ≤ 1 / 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hsum : ∑ x : Fin (n + 1), blStationary n x * (Real.sqrt ((n : ℝ) - 1) * blEigen1 n x) ^ 2 =
      ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
    have hterm (x : Fin (n + 1)) :
        blStationary n x * (Real.sqrt ((n : ℝ) - 1) * blEigen1 n x) ^ 2 =
          ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) * blStationary n x +
            ((n : ℝ) - 1) * ((2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1)) *
              (blStationary n x * blEigen2 n x) := by rw [mul_pow, hsq, blEigen1_sq_eq hn]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      (isProbDist_blStationary n).sum_eq_one, sum_blStationary_mul_blEigen2 hn]; ring
  rw [hsum, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

private lemma blEigen1_zero (n : ℕ) : blEigen1 n 0 = 1 - 2 * (0 : ℝ) / n := rfl
private lemma blEigen2_zero (n : ℕ) :
    blEigen2 n 0 = 1 - 2 * (2 * (n : ℝ) - 1) * 0 / (n : ℝ) ^ 2 +
      2 * (2 * (n : ℝ) - 1) * 0 * ((0 : ℝ) - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := rfl

/-- Time-$t$ expectation $\mathbb{E}_0[f(X_t)] = \sqrt{n - 1} f_1(k)^t$. -/
theorem expect_zero_scaledEigen {n k t : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ∑ y : Fin (n + 1), ((blMatrix n k ^ t) ⟨0, Nat.succ_pos n⟩ y) *
        (Real.sqrt ((n : ℝ) - 1) * blEigen1 n y) =
      Real.sqrt ((n : ℝ) - 1) * blEigen1 n k ^ t := by
  have hf0 : blEigen1 n ((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) : ℕ) = 1 := by
    rw [Nat.cast_zero, blEigen1_zero]; ring
  have hfac : ∑ y : Fin (n + 1), ((blMatrix n k ^ t) ⟨0, Nat.succ_pos n⟩ y) *
        (Real.sqrt ((n : ℝ) - 1) * blEigen1 n y) =
      Real.sqrt ((n : ℝ) - 1) *
        ∑ y : Fin (n + 1), (blMatrix n k ^ t) ⟨0, Nat.succ_pos n⟩ y * blEigen1 n y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hfac, sum_blMatrix_pow_mul_blEigen1 hn hk t ⟨0, Nat.succ_pos n⟩, hf0, mul_one]

private lemma tendsto_blCutoffTime_atTop {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    Tendsto (blCutoffTime lam) atTop atTop := by
  have hlog_neg : Real.log (1 - 2 * lam) < 0 := Real.log_neg (by linarith) (by linarith)
  have hden : 0 < 2 * |Real.log (1 - 2 * lam)| := mul_pos (by norm_num) (abs_pos.mpr hlog_neg.ne)
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [funext (blCutoffTime_def lam)] using hlog_atTop.atTop_div_const hden

private lemma eventually_floor_cutoff_sub_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (c₀ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ((Nat.floor (blCutoffTime lam n - c₀) : ℕ) : ℝ) ≤
        blCutoffTime lam n + 3 * blWindowScale lam n := by
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hwin : Tendsto (fun n : ℕ ↦ 3 * blWindowScale lam n) atTop atTop := by
    have hmul := hloglog.const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 3) (inv_pos.mpr hlam0))
    convert hmul using 1; ext n; rw [blWindowScale_def]; ring
  filter_upwards [(tendsto_atTop.mp (tendsto_blCutoffTime_atTop hlam0 hlam1)) c₀,
    (tendsto_atTop.mp hwin) (-c₀)] with n hcut _
  have hfl : ((Nat.floor (blCutoffTime lam n - c₀) : ℕ) : ℝ) ≤ blCutoffTime lam n - c₀ :=
    Nat.floor_le (sub_nonneg.mpr hcut)
  linarith

private lemma blSwapAssump_eventually_le_half {k : ℕ → ℕ} {lam : ℝ} (hk : BLSwapAssump k lam) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 2 * k n < n := by
  have ⟨hlam0, hlam1, hlim, _, _⟩ := hk
  filter_upwards [(tendsto_order.mp hlim).1 (lam / 2) (by linarith),
    (tendsto_order.mp hlim).2 ((lam + 1 / 2) / 2) (by linarith),
    eventually_ge_atTop 2] with n hlo hhi hn2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn_pos] at hlo; rw [div_lt_iff₀ hn_pos] at hhi
  have hk_pos : 0 < (k n : ℝ) := by nlinarith
  have h2k_lt : (2 * k n : ℕ) < (n : ℝ) := by push_cast; nlinarith
  exact ⟨Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos), Nat.cast_lt.mp h2k_lt⟩

/-- Eventual variance bound $\mathrm{Var}_0(f(X_{t_0})) \le 3/2$ for
$t_0 = \lfloor t_n - c_0 \rfloor$. -/
theorem variance_zero_scaledEigen_eventually_le {k : ℕ → ℕ} {lam : ℝ}
    (hk : BLSwapAssump k lam) (c₀ : ℝ) :
    let t₀ : ℕ → ℕ := fun n ↦ Nat.floor (blCutoffTime lam n - c₀)
    ∀ᶠ n : ℕ in atTop,
      ∑ y : Fin (n + 1),
        ((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩ y) *
          (Real.sqrt ((n : ℝ) - 1) * blEigen1 n y -
            Real.sqrt ((n : ℝ) - 1) * blEigen1 n (k n) ^ t₀ n) ^ 2 ≤ 3 / 2 := by
  intro t₀
  have ⟨hlam0, hlam1, _, _, _⟩ := hk
  set q : ℝ := 1 - 2 * lam
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  set L : ℝ := |Real.log q|
  have hL_pos : 0 < L := abs_pos.mpr hlog_neg.ne
  have hlog_eq : Real.log q = -L := by dsimp [L]; rw [abs_of_neg hlog_neg]; ring
  have ht_le := eventually_floor_cutoff_sub_le hlam0 hlam1 c₀
  have hlim1 : Tendsto (fun n : ℕ ↦ blEigen1 n (k n) ^ t₀ n / q ^ t₀ n) atTop (𝓝 1) :=
    tendsto_blEigen1_pow_div hk ht_le
  have hlim2 : Tendsto (fun n : ℕ ↦ blEigen2 n (k n) ^ t₀ n / q ^ (2 * t₀ n)) atTop (𝓝 1) :=
    tendsto_blEigen2_pow_div hk ht_le
  have hratio : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1)) atTop (𝓝 1) := by
    have h2n : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) - 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (2 * (n : ℝ) - 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2n)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    field_simp [show 2 * (n : ℝ) - 1 ≠ 0 by linarith]; ring
  have hdiff_lim :
      Tendsto (fun n : ℕ ↦
        (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) * (blEigen2 n (k n) ^ t₀ n / q ^ (2 * t₀ n)) -
          (blEigen1 n (k n) ^ t₀ n / q ^ t₀ n) ^ 2) atTop (𝓝 0) := by
    simpa [sq] using (hratio.mul hlim2).sub (hlim1.mul hlim1)
  set C : ℝ := Real.exp (2 * L * (c₀ + 1))
  have hC_pos : 0 < C := Real.exp_pos _
  filter_upwards [eventually_ge_atTop 2, blSwapAssump_eventually_le_half hk,
    (tendsto_atTop.mp (tendsto_blCutoffTime_atTop hlam0 hlam1)) c₀,
    (tendsto_order.mp hdiff_lim).2 C⁻¹ (inv_pos.mpr hC_pos)] with n hn2 ⟨_, h2k⟩ hcut hdiff_lt
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hkn : k n ≤ n := by omega
  have hP := (isStochasticMatrix_blMatrix n (k n)).pow (t₀ n)
  set m : ℝ := Real.sqrt ((n : ℝ) - 1) * blEigen1 n (k n) ^ t₀ n
  have hexp := expect_zero_scaledEigen (t := t₀ n) (by omega) hkn
  have hsq : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hf20 : blEigen2 n ((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) : ℕ) = 1 := by
    rw [Nat.cast_zero, blEigen2_zero]; ring
  have hm2 :
      ∑ y : Fin (n + 1),
        ((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩ y) *
          (Real.sqrt ((n : ℝ) - 1) * blEigen1 n y) ^ 2 =
        ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) +
          ((n : ℝ) - 1) * ((2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1)) *
            blEigen2 n (k n) ^ t₀ n := by
    have hterm (y : Fin (n + 1)) :
        ((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩ y) *
          (Real.sqrt ((n : ℝ) - 1) * blEigen1 n y) ^ 2 =
        ((n : ℝ) - 1) *
          (((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩ y) * blEigen1 n y ^ 2) := by
      rw [mul_pow, hsq]; ring
    simp_rw [hterm, ← Finset.mul_sum,
      sum_blMatrix_pow_mul_blEigen1_sq hn2 hkn (t₀ n) ⟨0, Nat.succ_pos n⟩, hf20, mul_one]; ring
  have hvar :
      ∑ y : Fin (n + 1),
        ((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩ y) *
          (Real.sqrt ((n : ℝ) - 1) * blEigen1 n y - m) ^ 2 =
        ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) +
          (((n : ℝ) - 1) * q ^ (2 * t₀ n)) *
            ((2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) *
              (blEigen2 n (k n) ^ t₀ n / q ^ (2 * t₀ n)) -
              (blEigen1 n (k n) ^ t₀ n / q ^ t₀ n) ^ 2) := by
    have ht (y : Fin (n + 1)) :
        ((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩ y) *
          (Real.sqrt ((n : ℝ) - 1) * blEigen1 n y - m) ^ 2 =
        ((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩ y) *
          (Real.sqrt ((n : ℝ) - 1) * blEigen1 n y) ^ 2 -
        2 * m * (((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩ y) *
          (Real.sqrt ((n : ℝ) - 1) * blEigen1 n y)) +
        m ^ 2 * ((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩ y) := by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hP.row_sum ⟨0, Nat.succ_pos n⟩, hm2, show 2 * m * m = 2 * m ^ 2 by ring]
    have hm_sq : m ^ 2 = ((n : ℝ) - 1) * blEigen1 n (k n) ^ (2 * t₀ n) := by
      dsimp [m]; rw [mul_pow, hsq, ← pow_mul, mul_comm (t₀ n) 2]
    rw [hm_sq, div_pow, ← pow_mul]
    field_simp [pow_ne_zero _ hq0.ne']; ring
  have hfl_gt : blCutoffTime lam n - c₀ - 1 ≤ (t₀ n : ℝ) :=
    (Nat.sub_one_lt_floor (blCutoffTime lam n - c₀)).le
  have hexp_le : q ^ (2 * t₀ n) ≤ (n : ℝ)⁻¹ * C := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, hlog_eq]
    have harg : -L * ((2 * t₀ n : ℕ) : ℝ) ≤ -Real.log n + 2 * L * (c₀ + 1) := by
      have hcut_eq : 2 * L * blCutoffTime lam n = Real.log n := by
        rw [blCutoffTime_def]; dsimp [L, q]
        rw [show 2 * |Real.log (1 - 2 * lam)| *
          (Real.log n / (2 * |Real.log (1 - 2 * lam)|)) =
          (2 * |Real.log (1 - 2 * lam)|) * Real.log n / (2 * |Real.log (1 - 2 * lam)|) by ring]
        exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hL_pos.ne')
      push_cast; nlinarith
    calc Real.exp (-L * ((2 * t₀ n : ℕ) : ℝ))
        ≤ Real.exp (-Real.log n + 2 * L * (c₀ + 1)) := Real.exp_le_exp.mpr harg
      _ = (n : ℝ)⁻¹ * C := by rw [Real.exp_add, Real.exp_neg, Real.exp_log hn_pos]
  have hpref_le : ((n : ℝ) - 1) * q ^ (2 * t₀ n) ≤ C := by
    calc ((n : ℝ) - 1) * q ^ (2 * t₀ n)
        ≤ (n : ℝ) * ((n : ℝ)⁻¹ * C) :=
          mul_le_mul (by linarith) hexp_le (pow_nonneg hq0.le _) hn_pos.le
      _ = C := by field_simp [hn_pos.ne']
  have hbase_le : ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hrem_le :
      (((n : ℝ) - 1) * q ^ (2 * t₀ n)) *
        ((2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) * (blEigen2 n (k n) ^ t₀ n / q ^ (2 * t₀ n)) -
          (blEigen1 n (k n) ^ t₀ n / q ^ t₀ n) ^ 2) ≤ 1 := by
    have hnn : 0 ≤ ((n : ℝ) - 1) * q ^ (2 * t₀ n) := mul_nonneg (by linarith) (pow_nonneg hq0.le _)
    calc _ ≤ (((n : ℝ) - 1) * q ^ (2 * t₀ n)) * C⁻¹ := mul_le_mul_of_nonneg_left hdiff_lt.le hnn
      _ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_right hpref_le (inv_nonneg.mpr hC_pos.le)
      _ = 1 := mul_inv_cancel₀ hC_pos.ne'
  rw [hvar]; linarith

/-! ### 2. Chebyshev Concentration and Lower Bound (, Theorem 3.4) -/

/-- Lower-bound constant $c(\lambda, \varepsilon) =
\frac{\log(\sqrt{3} + 100) - \frac{1}{2} \log \varepsilon}{|\log(1 - 2\lambda)|}$. -/
noncomputable def blLowerBoundConst (lam ε : ℝ) : ℝ :=
  (Real.log (Real.sqrt 3 + 100) - (1 / 2) * Real.log ε) / |Real.log (1 - 2 * lam)|

private lemma chebyshev_fin_ge {n : ℕ} {μ : Fin (n + 1) → ℝ} (hμ : IsProbDist μ)
    (g : Fin (n + 1) → ℝ) {c : ℝ} (hc : 0 < c) :
    1 - (∑ x : Fin (n + 1), μ x * g x ^ 2) / c ^ 2 ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ |g x| ≤ c), μ x := by
  classical
  set S : Finset (Fin (n + 1)) := Finset.univ.filter (fun x : Fin (n + 1) ↦ |g x| ≤ c)
  have hcompl : c ^ 2 * ∑ x ∈ Sᶜ, μ x ≤ ∑ x : Fin (n + 1), μ x * g x ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ Sᶜ, c ^ 2 * μ x ≤ ∑ x ∈ Sᶜ, μ x * g x ^ 2 := Finset.sum_le_sum fun x hx ↦ ?_
      _ ≤ ∑ x : Fin (n + 1), μ x * g x ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hμ.nonneg x) (sq_nonneg _)
    have hgt : c < |g x| := not_le.mp fun hle ↦
      (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩)
    have hsq : c ^ 2 ≤ g x ^ 2 := by rw [← sq_abs (g x)]; exact pow_le_pow_left₀ hc.le hgt.le 2
    nlinarith [hμ.nonneg x]
  have hsum_compl := (le_div_iff₀' (sq_pos_of_pos hc)).mpr hcompl
  have htot := Finset.sum_add_sum_compl S μ; rw [hμ.sum_eq_one] at htot; linarith

/-- Total variation distance lower bound starting from $0$ below the cutoff time. -/
theorem tvDist_zero_ge_one_sub_of_le {k : ℕ → ℕ} {lam ε : ℝ}
    (hk : BLSwapAssump k lam) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ,
      (t : ℝ) ≤ blCutoffTime lam n - blLowerBoundConst lam ε →
      1 - ε ≤ tvDistVec ((blMatrix n (k n) ^ t) ⟨0, Nat.succ_pos n⟩) (blStationary n) := by
  by_cases hε1 : 1 ≤ ε
  · exact ⟨0, fun n _ t _ ↦ (by linarith : 1 - ε ≤ 0).trans (tvDistVec_nonneg _ _)⟩
  · have hε_lt : ε < 1 := not_le.mp hε1
    have ⟨hlam0, hlam1, _, _, _⟩ := hk
    set q : ℝ := 1 - 2 * lam; set L : ℝ := |Real.log q|
    have hq0 : 0 < q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
    have hL_pos : 0 < L := abs_pos.mpr hlog_neg.ne
    have hlog_eq : Real.log q = -L := by dsimp [L]; rw [abs_of_neg hlog_neg]; ring
    set c₀ : ℝ := blLowerBoundConst lam ε
    set t₀ : ℕ → ℕ := fun n ↦ Nat.floor (blCutoffTime lam n - c₀)
    have hlim1 : Tendsto (fun n : ℕ ↦ blEigen1 n (k n) ^ t₀ n / q ^ t₀ n) atTop (𝓝 1) :=
      tendsto_blEigen1_pow_div hk (eventually_floor_cutoff_sub_le hlam0 hlam1 c₀)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 2 |>.and
      ((tendsto_atTop.mp (tendsto_blCutoffTime_atTop hlam0 hlam1)) c₀ |>.and
        ((tendsto_order.mp hlim1).1 (1 / 2) (by norm_num) |>.and
          (variance_zero_scaledEigen_eventually_le hk c₀))))
    refine ⟨N, fun n hn t ht ↦ ?_⟩
    obtain ⟨hn2, hcut, hratio1, hvar_n⟩ := hN n hn
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < n := by linarith
    have hrow_eq (s : ℕ) :
        Pi.single (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) (1 : ℝ) ᵥ* (blMatrix n (k n) ^ s) =
          (blMatrix n (k n) ^ s) ⟨0, Nat.succ_pos n⟩ := by
      ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    have hanti := (isStochasticMatrix_blMatrix n (k n)).tvDistVec_vecMul_pow_antitone
      (isStationaryMeasure_blMatrix n (k n))
      (Pi.single (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) (1 : ℝ)) (Nat.le_floor ht)
    dsimp only at hanti; rw [hrow_eq t, hrow_eq (t₀ n)] at hanti
    suffices hgoal :
        1 - ε ≤ tvDistVec ((blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩) (blStationary n) from
      hgoal.trans hanti
    set μ : Fin (n + 1) → ℝ := (blMatrix n (k n) ^ t₀ n) ⟨0, Nat.succ_pos n⟩
    have hμ_prob : IsProbDist μ := ⟨((isStochasticMatrix_blMatrix n (k n)).pow (t₀ n)).nonneg _,
      ((isStochasticMatrix_blMatrix n (k n)).pow (t₀ n)).row_sum _⟩
    set f : Fin (n + 1) → ℝ := fun x ↦ Real.sqrt ((n : ℝ) - 1) * blEigen1 n x
    set m : ℝ := Real.sqrt ((n : ℝ) - 1) * blEigen1 n (k n) ^ t₀ n
    set α : ℝ := 1 / Real.sqrt ε; set r : ℝ := Real.sqrt (2 / ε)
    have hsqrt_ε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hα_pos : 0 < α := div_pos zero_lt_one hsqrt_ε
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (by norm_num) hε)
    have hα2 : α ^ 2 = 1 / ε := by dsimp [α]; rw [div_pow, one_pow, Real.sq_sqrt hε.le]
    have hr2 : r ^ 2 = 2 / ε := Real.sq_sqrt (div_nonneg (by norm_num) hε.le)
    set A : Finset (Fin (n + 1)) := Finset.univ.filter (fun x : Fin (n + 1) ↦ |f x| ≤ α)
    set B : Finset (Fin (n + 1)) :=
      Finset.univ.filter (fun x : Fin (n + 1) ↦ |f x - m| ≤ r * Real.sqrt (3 / 2))
    have hπA : 1 - ε / 2 ≤ ∑ x ∈ A, blStationary n x := by
      have hch := chebyshev_fin_ge (isProbDist_blStationary n) f hα_pos
      have hst := sum_blStationary_mul_scaledEigen_sq_le_half hn2
      have hdiv : (∑ x : Fin (n + 1), blStationary n x * f x ^ 2) / α ^ 2 ≤ ε / 2 := by
        rw [hα2, div_div_eq_mul_div, div_one]; nlinarith
      linarith
    have hμB : 1 - ε / 2 ≤ ∑ x ∈ B, μ x := by
      have hcB : 0 < r * Real.sqrt (3 / 2) := mul_pos hr_pos (Real.sqrt_pos.mpr (by norm_num))
      have hch := chebyshev_fin_ge hμ_prob (fun x ↦ f x - m) hcB
      have hcB2 : (r * Real.sqrt (3 / 2)) ^ 2 = 3 / ε := by
        rw [mul_pow, hr2, Real.sq_sqrt (by norm_num)]; field_simp [hε.ne']
      have hdiv : (∑ x : Fin (n + 1), μ x * (f x - m) ^ 2) / (r * Real.sqrt (3 / 2)) ^ 2 ≤
          ε / 2 := by
        rw [hcB2, div_div_eq_mul_div]; dsimp only [f]; nlinarith
      linarith
    have hm_ge : ((Real.sqrt 3 + 100) / 4) / Real.sqrt ε ≤ m := by
      have hsqrt_n : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hsqrt_n1 : 1 / 2 ≤ Real.sqrt ((n : ℝ) - 1) / Real.sqrt n := by
        have h14 : (1 / 4 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hn_pos]; linarith
        rw [← Real.sqrt_div (by linarith)]
        calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) := Real.sqrt_le_sqrt h14
      have ht_le_sub : (t₀ n : ℝ) ≤ blCutoffTime lam n - c₀ :=
        Nat.floor_le (sub_nonneg.mpr hcut)
      have hq_t₀ : Real.sqrt n * q ^ t₀ n ≥ (Real.sqrt 3 + 100) / Real.sqrt ε := by
        have harg : -L * (blCutoffTime lam n - c₀) ≤ -L * (t₀ n : ℝ) := by nlinarith
        have hL' : |Real.log (1 - 2 * lam)| ≠ 0 := hL_pos.ne'
        have hcut_exp : Real.sqrt n * Real.exp (-L * blCutoffTime lam n) = 1 := by
          have ha : -L * blCutoffTime lam n = -(Real.log n * (1 / 2)) := by
            rw [blCutoffTime_def]; dsimp [L, q]; field_simp [hL']
          rw [ha, Real.exp_neg, ← Real.rpow_def_of_pos hn_pos, ← Real.sqrt_eq_rpow]
          exact mul_inv_cancel₀ hsqrt_n.ne'
        have hc₀_exp : Real.exp (-L * (-c₀)) = (Real.sqrt 3 + 100) / Real.sqrt ε := by
          have ha : -L * (-c₀) = Real.log (Real.sqrt 3 + 100) - Real.log ε * (1 / 2) := by
            dsimp [c₀, blLowerBoundConst, L, q]; field_simp [hL']
          rw [ha, Real.exp_sub, Real.exp_log (by positivity),
            ← Real.rpow_def_of_pos hε, ← Real.sqrt_eq_rpow]
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, hlog_eq]
        calc (Real.sqrt 3 + 100) / Real.sqrt ε
            = (Real.sqrt n * Real.exp (-L * blCutoffTime lam n)) * Real.exp (-L * (-c₀)) := by
              rw [hcut_exp, hc₀_exp, one_mul]
          _ = Real.sqrt n * Real.exp (-L * (blCutoffTime lam n - c₀)) := by
              rw [show -L * (blCutoffTime lam n - c₀) =
                -L * blCutoffTime lam n + -L * (-c₀) by ring, Real.exp_add, mul_assoc]
          _ ≤ Real.sqrt n * Real.exp (-L * (t₀ n : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hsqrt_n.le
      have hm_fac :
          m = (Real.sqrt ((n : ℝ) - 1) / Real.sqrt n) *
            (blEigen1 n (k n) ^ t₀ n / q ^ t₀ n) * (Real.sqrt n * q ^ t₀ n) := by
        dsimp [m]; field_simp [hsqrt_n.ne', pow_ne_zero _ hq0.ne']
      rw [hm_fac]
      calc ((Real.sqrt 3 + 100) / 4) / Real.sqrt ε
          = (1 / 4) * ((Real.sqrt 3 + 100) / Real.sqrt ε) := by ring
        _ ≤ _ := mul_le_mul (by nlinarith) hq_t₀ (by positivity) (by positivity)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      have hfx := (Finset.mem_filter.mp hxA).2
      have hfxm := (Finset.mem_filter.mp hxB).2
      have hsqrt3_lt : Real.sqrt 3 < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hrad : r * Real.sqrt (3 / 2) + α = (Real.sqrt 3 + 1) / Real.sqrt ε := by
        dsimp [r, α]
        rw [← Real.sqrt_mul (div_nonneg (by norm_num) hε.le),
          show (2 / ε) * (3 / 2) = 3 / ε by ring, Real.sqrt_div (by norm_num)]
        exact (add_div _ _ _).symm
      have hstrict : r * Real.sqrt (3 / 2) + α < m := by
        rw [hrad]; exact (div_lt_div_iff_of_pos_right hsqrt_ε).mpr (by linarith) |>.trans_le hm_ge
      have htri : m ≤ r * Real.sqrt (3 / 2) + α := by
        calc m ≤ |m| := le_abs_self m
          _ = |(m - f x) + f x| := by ring_nf
          _ ≤ |m - f x| + |f x| := abs_add_le _ _
          _ = |f x - m| + |f x| := by rw [abs_sub_comm]
          _ ≤ r * Real.sqrt (3 / 2) + α := add_le_add hfxm hfx
      linarith
    have hμA : ∑ x ∈ A, μ x ≤ ε / 2 := by
      have hle_compl := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_compl_iff_disjoint_left.mpr hdisj.symm) fun x _ _ ↦ hμ_prob.nonneg x
      have htot := Finset.sum_add_sum_compl B μ; rw [hμ_prob.sum_eq_one] at htot; linarith
    have htv := abs_sum_sub_le_tvDistVec
      (hμ_prob.sum_eq_one.trans (isProbDist_blStationary n).sum_eq_one.symm) A
    rw [Finset.sum_sub_distrib] at htv
    have hneg : ∑ x ∈ A, blStationary n x - ∑ x ∈ A, μ x ≤
        |∑ x ∈ A, μ x - ∑ x ∈ A, blStationary n x| := (neg_le_abs _).trans_eq' (by ring)
    linarith

/-- Worst-case total variation distance lower bound below the cutoff time. -/
theorem blTvDist_ge_one_sub_of_le {k : ℕ → ℕ} {lam ε : ℝ}
    (hk : BLSwapAssump k lam) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ,
      (t : ℝ) ≤ blCutoffTime lam n - blLowerBoundConst lam ε →
      1 - ε ≤ blTvDist n (k n) t := by
  obtain ⟨N, hN⟩ := tvDist_zero_ge_one_sub_of_le hk hε
  refine ⟨N, fun n hn t ht ↦ (hN n hn t ht).trans ?_⟩
  rw [blTvDist_eq_sup']
  exact Finset.le_sup'
    (fun x : Fin (n + 1) ↦ tvDistVec ((blMatrix n (k n) ^ t) x) (blStationary n))
    (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)

private lemma blStepProb_pos_nat {n k : ℕ} (hk : k ≤ n) (x y i j : ℕ) (hx : x ≤ n) (hy : y ≤ n)
    (hik : i ≤ k) (hjk : j ≤ k) (hix : i ≤ x) (hki : k - i ≤ n - x)
    (hjnx : j ≤ n - x) (hkj : k - j ≤ x) (hxy : x + j = y + i) :
    0 < blMatrix n k ⟨x, Nat.lt_succ_of_le hx⟩ ⟨y, Nat.lt_succ_of_le hy⟩ := by
  rw [blMatrix_apply, blStepProb_of_le hk]
  have h1 : 0 < (hypergeometricWeight n x k i).toReal := ENNReal.toReal_pos
    ((hypergeometricWeight_ne_zero_iff n x k i).mpr ⟨hix, hik, hki⟩)
    (hypergeometricWeight_ne_top n x k i hk)
  have h2 : 0 < (hypergeometricWeight n (n - x) k j).toReal := ENNReal.toReal_pos
    ((hypergeometricWeight_ne_zero_iff n (n - x) k j).mpr ⟨hjnx, hjk, by omega⟩)
    (hypergeometricWeight_ne_top n (n - x) k j hk)
  have hterm : 0 < if x + j = y + i then (hypergeometricWeight n x k i).toReal *
      (hypergeometricWeight n (n - x) k j).toReal else 0 := by simp [hxy, mul_pos h1 h2]
  refine hterm.trans_le ((Finset.single_le_sum
    (f := fun j' ↦ if x + j' = y + i then
      (hypergeometricWeight n x k i).toReal * (hypergeometricWeight n (n - x) k j').toReal else 0)
    (fun j' _ ↦ by split_ifs <;> positivity) (Finset.mem_range_succ_iff.mpr hjk)).trans ?_)
  exact Finset.single_le_sum
    (f := fun i' ↦ ∑ j' ∈ Finset.range (k + 1), if x + j' = y + i' then
      (hypergeometricWeight n x k i').toReal * (hypergeometricWeight n (n - x) k j').toReal else 0)
    (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ by split_ifs <;> positivity)
    (Finset.mem_range_succ_iff.mpr hik)

private lemma blStationary_pos (n : ℕ) (x : Fin (n + 1)) : 0 < blStationary n x := by
  rw [blStationary_eq_choose]
  have hx : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.2
  have h1 : 0 < (n.choose (x : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hx)
  have h2 : 0 < (n.choose (n - (x : ℕ)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le n x))
  have h3 : 0 < ((2 * n).choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  positivity

private lemma tendsto_blTvDist_zero {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < n) :
    Tendsto (blTvDist n k) atTop (𝓝 0) := by
  have hkn : k ≤ n := by omega
  have h0_lt : 0 < n + 1 := Nat.succ_pos n
  have hk_lt : k < n + 1 := by omega
  have h0k : 0 < (blMatrix n k ^ 1) ⟨0, h0_lt⟩ ⟨k, hk_lt⟩ := by
    rw [pow_one]; exact blStepProb_pos_nat hkn 0 k 0 k (by omega) hkn (by omega) le_rfl (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hk0 : 0 < (blMatrix n k ^ 1) ⟨k, hk_lt⟩ ⟨0, h0_lt⟩ := by
    rw [pow_one]; exact blStepProb_pos_nat hkn k 0 k 0 hkn (by omega) le_rfl (by omega) le_rfl
      (by omega) (by omega) (by omega) (by omega)
  have hkk : 0 < (blMatrix n k ^ 1) ⟨k, hk_lt⟩ ⟨k, hk_lt⟩ := by
    rw [pow_one]; exact blStepProb_pos_nat hkn k k 1 1 hkn hkn hk1 hk1 hk1
      (by omega) (by omega) (by omega) rfl
  have h00_2 : 0 < (blMatrix n k ^ 2) ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ :=
    Matrix.pow_apply_add_pos_of_pos (blStepProb_nonneg n k) h0k hk0
  have h00_3 : 0 < (blMatrix n k ^ 3) ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ :=
    Matrix.pow_apply_add_pos_of_pos (blStepProb_nonneg n k)
      (Matrix.pow_apply_add_pos_of_pos (blStepProb_nonneg n k) h0k hkk) hk0
  have hto0 : ∀ x : Fin (n + 1), ∃ m > 0, 0 < (blMatrix n k ^ m) x ⟨0, h0_lt⟩ := by
    intro x; obtain ⟨xv, hxv⟩ := x
    induction xv using Nat.strong_induction_on with
    | ind xv ih =>
      rcases eq_or_ne xv 0 with rfl | hne0
      · exact ⟨2, by omega, h00_2⟩
      · by_cases hlt : xv < k
        · have hxk : 0 < (blMatrix n k ^ 1) ⟨xv, hxv⟩ ⟨k, hk_lt⟩ := by
            rw [pow_one]; exact blStepProb_pos_nat hkn xv k xv k (by omega) hkn (by omega) le_rfl
              le_rfl (by omega) (by omega) (by omega) (by omega)
          exact ⟨2, by omega, Matrix.pow_apply_add_pos_of_pos (blStepProb_nonneg n k) hxk hk0⟩
        · by_cases heq : xv = k
          · subst heq; exact ⟨1, by omega, hk0⟩
          · obtain ⟨m, hm0, hm⟩ := ih (xv - k) (by omega) (by omega)
            have hx_sub : 0 < (blMatrix n k ^ 1) ⟨xv, hxv⟩ ⟨xv - k, by omega⟩ := by
              rw [pow_one]; exact blStepProb_pos_nat hkn xv (xv - k) k 0 (by omega) (by omega)
                le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            exact ⟨1 + m, by omega,
              Matrix.pow_apply_add_pos_of_pos (blStepProb_nonneg n k) hx_sub hm⟩
  have hIrr : (blMatrix n k).IsIrreducible := by
    refine (Matrix.isIrreducible_iff_exists_pow_pos (blStepProb_nonneg n k)).mpr fun x y ↦ ?_
    obtain ⟨m₁, hm₁0, hm₁⟩ := hto0 x; obtain ⟨m₂, hm₂0, hm₂⟩ := hto0 y
    have hrev := (isReversibleMeasure_blMatrix n k).pow m₂ ⟨0, h0_lt⟩ y
    have h0y : 0 < (blMatrix n k ^ m₂) ⟨0, h0_lt⟩ y := by
      have hpos : 0 < blStationary n y * (blMatrix n k ^ m₂) y ⟨0, h0_lt⟩ :=
        mul_pos (blStationary_pos n y) hm₂
      rw [← hrev] at hpos; exact pos_of_mul_pos_right hpos (blStationary_pos n ⟨0, h0_lt⟩).le
    exact ⟨m₁ + m₂, by omega, Matrix.pow_apply_add_pos_of_pos (blStepProb_nonneg n k) hm₁ h0y⟩
  have hAp : (blMatrix n k).IsAperiodic := by
    rw [Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrr]
    have h2mem := Matrix.mem_returnTimeSubgroup_of_pow_pos (by omega : 1 ≤ 2) h00_2
    have h3mem := Matrix.mem_returnTimeSubgroup_of_pow_pos (by omega : 1 ≤ 3) h00_3
    have h1mem : (1 : ℤ) ∈ Matrix.returnTimeSubgroup (blMatrix n k) ⟨0, h0_lt⟩ := by
      simpa using (Matrix.returnTimeSubgroup (blMatrix n k) ⟨0, h0_lt⟩).sub_mem h3mem h2mem
    rw [Matrix.returnTimeSubgroup_eq_zmultiples_statePeriod, Int.mem_zmultiples_iff,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Int.ofNat_dvd] at h1mem
    rw [Matrix.matrixPeriod_eq_statePeriod hIrr ⟨0, h0_lt⟩]; exact Nat.dvd_one.mp h1mem
  exact ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr ⟨hIrr, hAp⟩).tendsto_maxTvDist
    (isStochasticMatrix_blMatrix n k) (isStationaryMeasure_blMatrix n k) (isProbDist_blStationary n)

/-- Lower bound on the $\varepsilon$-mixing time $t_{\mathrm{mix}}^{(n)}(\varepsilon) \ge
t_n - c(\varepsilon)$. -/
theorem blMixingTime_ge_sub_const {k : ℕ → ℕ} {lam ε : ℝ}
    (hk : BLSwapAssump k lam) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      blCutoffTime lam n - c ≤ (blMixingTime n (k n) ε : ℝ) := by
  obtain ⟨hε0, hε1⟩ := hε
  set ε' : ℝ := (1 - ε) / 2
  have hε'0 : 0 < ε' := by dsimp [ε']; linarith
  set c : ℝ := max 1 (blLowerBoundConst lam ε' + 1)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_gt : blLowerBoundConst lam ε' < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨N₁, hN₁⟩ := blTvDist_ge_one_sub_of_le hk hε'0
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (blSwapAssump_eventually_le_half hk)
  refine ⟨c, hc_pos, max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨hk1, hk2⟩ := hN₂ n (le_of_max_le_right hn)
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_blTvDist_zero hk1 hk2)).2 ε hε0)
  have hmix : blTvDist n (k n) (blMixingTime n (k n) ε) ≤ ε :=
    Matrix.maxTvDist_mixingTime_le ⟨m, (hm m le_rfl).le⟩
  by_contra hlt
  have hle : (blMixingTime n (k n) ε : ℝ) ≤ blCutoffTime lam n - blLowerBoundConst lam ε' := by
    linarith [not_le.mp hlt]
  have hge := hN₁ n (le_of_max_le_left hn) (blMixingTime n (k n) ε) hle
  dsimp [ε'] at hge; linarith

end Papers.arxiv_2203_08647
