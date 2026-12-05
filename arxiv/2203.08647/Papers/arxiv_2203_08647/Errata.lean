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
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples for arXiv:2203.08647

This module provides self-contained Lean counterexamples on genuine carriers for two minor
typographical discrepancies in `mixing_penultimate.tex`
(`arXiv:2203.08647`):

1. **Lemma 3.2 (,  and , lines 454–455)**:
   The printed expansions for $f_2(k)^t$ and $f_3(k)^t$ write $1 - 2\lambda$ in the denominators
   of the linear terms $-\frac{2t \Delta_n'}{1 - 2\lambda}$ and
   $-\frac{2t \Delta_n''}{1 - 2\lambda}$, omitting the chain-rule denominators $(1 - 2\lambda)^2$
   and $1 - 2\lambda + 2\lambda^2$ coming from $g'(x) = \frac{-2}{1 - 2x}$ at $h_2(\lambda)$ and
   $\lambda - \lambda^2$. We construct an explicit sequence $k(n)$ satisfying `BLSwapAssump k (1/4)`
   and $t(n) = \lfloor t_n \rfloor$ for which the printed $O(t^2 (\Delta_n')^2)$ and
   $O(t^2 (\Delta_n'')^2)$ remainder bounds fail (`not_as_id2_printed` and `not_as_id3_printed`),
   whereas the corrected expansions (`blEigen2_pow_taylor` and `blEigen3_pow_taylor` in
   `EigenAsymptotics.lean`) hold.
2. **Lemma 5.3 (, line 839)**:
   The upper summation limit $J_x$ is printed as $\lfloor kp - x\sigma \rfloor$ instead of
   $\lfloor kp + x\sigma \rfloor$ (from Lahiri, Chatterjee, and Maiti 2007, Eq. (4.28)–(4.29)) for
   $x \in [-\delta\sigma, 0]$. With $J_x = \lfloor kp - x\sigma \rfloor$, taking $x = -\delta\sigma$
   places the central mode $j = \lfloor kp \rfloor$ inside $[L, J_x]$, preventing exponential
   decay in $x^2$ as $n \to \infty$ (`not_statLemma_printed`).

## Main declarations

* `Papers.arxiv_2203_08647.errataSwapSeq`, `Papers.arxiv_2203_08647.blSwapAssump_errataSwapSeq`:
  explicit swap sequence $k(n)$ satisfying `BLSwapAssump` at $\lambda = 1/4$ with
  $\Delta_n \sim (\log n)^{-2}$.
* `Papers.arxiv_2203_08647.not_as_id2_printed`,
  `Papers.arxiv_2203_08647.not_as_id3_printed`: disproofs of the unadjusted denominators in
   and .
* `Papers.arxiv_2203_08647.not_statLemma_printed`: disproof of  with
  $J_x = \lfloor kp - x\sigma \rfloor$.

## Source correspondence

`mixing_penultimate.tex` (`arXiv:2203.08647`), Lemma 3.2
(, lines 454–455) and Lemma 5.3 (, lines 837–842).

## Formalization Notes

See the module summary above and `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Asymptotics BigOperators Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2203_08647

/-! ### 1. Counterexample to Lemma 3.2 Denominators -/

/-- Explicit swap sequence $k(n) = \max 1 \lfloor n / 4 + n / (\log n)^2 \rfloor$ for $n \ge 16$
(and $1$ for $n < 16$), satisfying `BLSwapAssump` at $\lambda = 1/4$ with
$\Delta_n \sim (\log n)^{-2}$. -/
noncomputable def errataSwapSeq (n : ℕ) : ℕ :=
  if 16 ≤ n then max 1 ⌊(n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2⌋₊ else 1

private lemma errataSwapSeq_of_ge {n : ℕ} (hn : 16 ≤ n) :
    errataSwapSeq n = ⌊(n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2⌋₊ := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hge4 : (4 : ℝ) ≤ (n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2 := by
    have h1 : (4 : ℝ) ≤ (n : ℝ) / 4 := by linarith
    have h2 : 0 ≤ (n : ℝ) / (Real.log n) ^ 2 := by positivity
    linarith
  have hfloor_ge : 1 ≤ ⌊(n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2⌋₊ :=
    Nat.le_floor (by norm_num; linarith)
  simp [errataSwapSeq, hn, max_eq_right hfloor_ge]

private lemma errataSwapSeq_delta_bounds :
    ∀ᶠ n : ℕ in atTop,
      1 / (2 * (Real.log n) ^ 2) ≤ blDelta errataSwapSeq (1 / 4) n ∧
      blDelta errataSwapSeq (1 / 4) n ≤ 1 / (Real.log n) ^ 2 := by
  have hlim : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hc := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using hc
  filter_upwards [eventually_ge_atTop 16,
    hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn hsmall
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_gt1 : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    linarith [Real.exp_one_lt_d9]
  have hlog2_pos : 0 < (Real.log n) ^ 2 := sq_pos_of_pos (by linarith)
  rw [blDelta_def, errataSwapSeq_of_ge hn]
  have hfl_le : ((⌊(n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2⌋₊ : ℕ) : ℝ) ≤
      (n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2 :=
    Nat.floor_le (by positivity)
  have hfl_gt : (n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2 - 1 <
      ((⌊(n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2⌋₊ : ℕ) : ℝ) :=
    Nat.sub_one_lt_floor _
  constructor
  · have h1n_le : 1 / (n : ℝ) ≤ 1 / (2 * (Real.log n) ^ 2) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have hsm : (Real.log n) ^ 2 / (n : ℝ) < 1 / 2 := hsmall
      rw [div_lt_iff₀ hn_pos] at hsm
      linarith
    have hsub : (n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2 - 1 ≤
        ((⌊(n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2⌋₊ : ℕ) : ℝ) := hfl_gt.le
    have hdiv : ((n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2 - 1) / (n : ℝ) =
        1 / 4 + 1 / (Real.log n) ^ 2 - 1 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    have hmono : ((n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2 - 1) / (n : ℝ) ≤
        ((⌊(n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2⌋₊ : ℕ) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hsub hn_pos.le
    have hhalf : 1 / (Real.log n) ^ 2 = 2 * (1 / (2 * (Real.log n) ^ 2)) := by ring
    linarith
  · have hdiv : ((n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2) / (n : ℝ) =
        1 / 4 + 1 / (Real.log n) ^ 2 := by
      field_simp [hn_pos.ne']
    have hmono : ((⌊(n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2⌋₊ : ℕ) : ℝ) / (n : ℝ) ≤
        ((n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right hfl_le hn_pos.le
    linarith

/-- `errataSwapSeq` satisfies all conditions of `BLSwapAssump` at $\lambda = 1/4$. -/
theorem blSwapAssump_errataSwapSeq : BLSwapAssump errataSwapSeq (1 / 4 : ℝ) := by
  have hlog2_lim : Tendsto (fun n : ℕ ↦ 1 / (Real.log n) ^ 2) atTop (𝓝 0) := by
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop (hlog_atTop.atTop_mul_atTop₀ hlog_atTop |>.congr fun n ↦
      (sq (Real.log n)).symm)
  have hlog1_lim : Tendsto (fun n : ℕ ↦ 1 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hlim_d : Tendsto (blDelta errataSwapSeq (1 / 4)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog2_lim ?_ ?_
      · filter_upwards [errataSwapSeq_delta_bounds, eventually_ge_atTop 2] with n ⟨hlo, _⟩ hn2
        have hpos : 0 ≤ 1 / (2 * (Real.log n) ^ 2) := by positivity
        exact hpos.trans hlo
      · filter_upwards [errataSwapSeq_delta_bounds] with n ⟨_, hhi⟩
        exact hhi
    simpa [blDelta_def] using hlim_d.add (tendsto_const_nhds (x := (1 / 4 : ℝ)))
  · refine ⟨7 / 16, ⟨by norm_num, by norm_num⟩, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have hn_pos : (0 : ℝ) < n := by positivity
      have hk_pos : (0 : ℝ) < (errataSwapSeq n : ℝ) := by
        dsimp [errataSwapSeq]
        split_ifs with h16
        · positivity
        · norm_num
      exact div_pos hk_pos hn_pos
    · rcases lt_or_ge n 16 with hlt | hge
      · have heq : errataSwapSeq n = 1 := by simp [errataSwapSeq, not_le.mpr hlt]
        rw [heq, div_lt_iff₀ (by positivity)]
        have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
        norm_num
        linarith
      · have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hge
        have hn_pos : (0 : ℝ) < n := by linarith
        have hlog_gt : 11 / 4 < Real.log n := by
          have hexp11 : Real.exp 11 < (n : ℝ) ^ 4 := by
            have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
            have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
            have hpow11 : Real.exp 11 = (Real.exp 1) ^ 11 := by
              rw [← Real.exp_nat_mul]; norm_num
            rw [hpow11]
            have h11 : (Real.exp 1) ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
              pow_lt_pow_left₀ he1 he0 (by norm_num)
            have h16_4 : (65536 : ℝ) ≤ (n : ℝ) ^ 4 := by
              have : (16 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 :=
                pow_le_pow_left₀ (by norm_num) hnR 4
              linarith
            linarith [show (2.7182818286 : ℝ) ^ 11 < 65536 by norm_num]
          have hlog11 : 11 < Real.log ((n : ℝ) ^ 4) :=
            (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp11
          rw [Real.log_pow] at hlog11
          push_cast at hlog11
          linarith
        rw [errataSwapSeq_of_ge hge, div_lt_iff₀ hn_pos]
        have hfl : ((⌊(n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2⌋₊ : ℕ) : ℝ) ≤
            (n : ℝ) / 4 + (n : ℝ) / (Real.log n) ^ 2 :=
          Nat.floor_le (by positivity)
        have hlog_sq : 7 < (Real.log n) ^ 2 := by nlinarith
        have hbound : (n : ℝ) / (Real.log n) ^ 2 < (n : ℝ) / 7 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          exact mul_lt_mul_of_pos_left hlog_sq hn_pos
        linarith
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlog1_lim)
    filter_upwards [errataSwapSeq_delta_bounds, eventually_ge_atTop 2] with n ⟨hlo, hhi⟩ hn2
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
    have hpos : 0 ≤ blDelta errataSwapSeq (1 / 4) n :=
      (show (0 : ℝ) ≤ 1 / (2 * (Real.log n) ^ 2) by positivity).trans hlo
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_pos.le]
    rw [blDelta_def] at hpos
    rw [abs_of_nonneg hpos]
    calc ((errataSwapSeq n : ℝ) / n - 1 / 4) * Real.log n
        ≤ (1 / (Real.log n) ^ 2) * Real.log n := mul_le_mul_of_nonneg_right hhi hlog_pos.le
      _ = 1 / Real.log n := by field_simp [hlog_pos.ne']

/-- Counterexample showing that using denominator $1 - 2\lambda$ in the linear Taylor term of
$f_2(k(n))^t$ fails under `BLSwapAssump`: at $\lambda = 1/4$ and $t(n) = \lfloor t_n \rfloor$,
the residual $\Theta(t_n \Delta_n') = \Theta((\log n)^{-1})$ is not
$O(t_n^2 (\Delta_n')^2) = O((\log n)^{-2})$. -/
theorem not_as_id2_printed :
    let t : ℕ → ℕ := fun n ↦ ⌊blCutoffTime (1 / 4) n⌋₊
    BLSwapAssump errataSwapSeq (1 / 4) ∧
    (∀ n : ℕ, (t n : ℝ) ≤ blCutoffTime (1 / 4) n) ∧
    ¬ ((fun n : ℕ ↦ blEigen2 n (errataSwapSeq n) ^ t n -
          (1 - 2 * (1 / 4 : ℝ)) ^ (2 * t n) *
            (1 - 2 * (t n : ℝ) * blDelta' errataSwapSeq (1 / 4) n / (1 - 2 * (1 / 4 : ℝ))))
        =O[atTop]
        (fun n : ℕ ↦ (1 - 2 * (1 / 4 : ℝ)) ^ (2 * t n) *
          ((t n : ℝ) ^ 2 * blDelta' errataSwapSeq (1 / 4) n ^ 2))) := by
  intro t
  refine ⟨blSwapAssump_errataSwapSeq, fun n ↦ Nat.floor_le (by
    rw [blCutoffTime_def]
    have hlog : 0 ≤ Real.log n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0))
    positivity), ?_⟩
  intro hO
  have ht_ev : ∀ᶠ n : ℕ in atTop,
      (t n : ℝ) ≤ blCutoffTime (1 / 4) n + 3 * blWindowScale (1 / 4) n := by
    filter_upwards [eventually_ge_atTop 16] with m hm
    have hmR : (16 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog : 1 < Real.log m := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hll : 0 ≤ Real.log (Real.log m) := Real.log_nonneg hlog.le
    have h1 : (t m : ℝ) ≤ blCutoffTime (1 / 4) m := Nat.floor_le (by
      rw [blCutoffTime_def]; positivity)
    have h2 : 0 ≤ 3 * blWindowScale (1 / 4) m := by
      rw [blWindowScale_def]; positivity
    linarith
  have hrep := blEigen2_pow_taylor blSwapAssump_errataSwapSeq ht_ev
  have hdiff := hrep.sub hO
  rw [Asymptotics.isBigO_iff] at hdiff
  obtain ⟨C, hC⟩ := hdiff
  rw [eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcut_eq : ∀ n : ℕ, blCutoffTime (1 / 4) n = Real.log n / (2 * Real.log 2) := by
    intro n
    rw [blCutoffTime_def]
    have h12 : (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [h12, one_div, Real.log_inv, abs_neg, abs_of_pos hlog2_pos]
  have hlog2_div_lim : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hc := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using hc
  have hΔ'_bounds : ∀ᶠ n : ℕ in atTop,
      1 / (4 * (Real.log n) ^ 2) ≤ blDelta' errataSwapSeq (1 / 4) n ∧
      blDelta' errataSwapSeq (1 / 4) n ≤ 3 / (Real.log n) ^ 2 := by
    filter_upwards [errataSwapSeq_delta_bounds, eventually_ge_atTop 16,
      hlog2_div_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with
        n ⟨hlo, hhi⟩ hn16 hsmall
    have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
    have hΔ_nn : 0 ≤ blDelta errataSwapSeq (1 / 4) n :=
      (show (0 : ℝ) ≤ 1 / (2 * (Real.log n) ^ 2) by positivity).trans hlo
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (errataSwapSeq n : ℝ) / n := ⟨_, rfl⟩
    have hΔ_eq : x = 1 / 4 + blDelta errataSwapSeq (1 / 4) n := by
      rw [hx, blDelta_def]; ring
    have h_id : blDelta' errataSwapSeq (1 / 4) n =
        blDelta errataSwapSeq (1 / 4) n * (2 * (1 - x - 1 / 4)) +
        (x * (1 - x)) / ((n : ℝ) - 1) := by
      rw [hx, blDelta'_def, blH1_def, blEigen2_def, blH2_def, blDelta_def]
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn_pos.ne', hn1]
      ring
    have hk_le_half : x ≤ 1 / 2 := by
      rw [hΔ_eq]
      have hlog_gt2 : 2 < Real.log n := by
        rw [Real.lt_log_iff_exp_lt hn_pos]
        have hexp2 : Real.exp 2 < 9 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
        linarith
      have : 1 / (Real.log n) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlog_pos) (by norm_num)]
        nlinarith
      linarith
    have hk_nn : 0 ≤ x := by rw [hx]; positivity
    have hk1_nn : 0 ≤ 1 - x := by linarith
    have h2x : 2 * x ≤ 1 := by linarith
    have h2_sub_lo : 1 / 2 ≤ 2 * (1 - x - 1 / 4) := by
      have h1 : 2 * (1 - x - 1 / 4) = 1 / 2 + (1 - 2 * x) := by ring
      linarith
    have h2_sub_hi : 2 * (1 - x - 1 / 4) ≤ 2 := by
      have h1 : 2 * (1 - x - 1 / 4) + (1 / 2 + 2 * x) = 2 := by ring
      have h2 : 0 ≤ 1 / 2 + 2 * x := by positivity
      linarith
    constructor
    · have hterm1 : (1 / 2) * blDelta errataSwapSeq (1 / 4) n ≤
          blDelta errataSwapSeq (1 / 4) n * (2 * (1 - x - 1 / 4)) := by
        rw [mul_comm (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left h2_sub_lo hΔ_nn
      have hterm2 : 0 ≤ (x * (1 - x)) / ((n : ℝ) - 1) := by
        apply div_nonneg _ (by linarith)
        nlinarith
      have hq : 1 / (4 * (Real.log n) ^ 2) = (1 / 2) * (1 / (2 * (Real.log n) ^ 2)) := by ring
      linarith
    · have hterm1 : blDelta errataSwapSeq (1 / 4) n * (2 * (1 - x - 1 / 4)) ≤
          2 * blDelta errataSwapSeq (1 / 4) n := by
        have hm := mul_le_mul_of_nonneg_left h2_sub_hi hΔ_nn
        linarith
      have hterm2 : (x * (1 - x)) / ((n : ℝ) - 1) ≤ 1 / ((n : ℝ) - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have hm2 : x * (1 - x) ≤ x := by
          simpa using mul_le_mul_of_nonneg_left (show 1 - x ≤ 1 by linarith) hk_nn
        have hprod_le1 : x * (1 - x) ≤ 1 := by linarith
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith]
      have h1n_le : 1 / ((n : ℝ) - 1) ≤ 1 / (Real.log n) ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (sq_pos_of_pos hlog_pos)]
        have hsm : (Real.log n) ^ 2 / (n : ℝ) < 1 / 2 := hsmall
        rw [div_lt_iff₀ hn_pos] at hsm
        linarith
      have h3eq : 2 * (1 / (Real.log n) ^ 2) + 1 / (Real.log n) ^ 2 =
          3 / (Real.log n) ^ 2 := by ring
      linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hΔ'_bounds
  have hlarge2 : ∃ m : ℕ, max (max N₀ 64) N₁ ≤ m ∧
      (36 * (|C| + 1)) / Real.log 2 < Real.log m := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop ((36 * (|C| + 1)) / Real.log 2)))
    refine ⟨max m (max (max N₀ 64) N₁), le_max_right _ _, ?_⟩
    exact hm _ (le_max_left _ _)
  obtain ⟨m, hm_ge, hm_log⟩ := hlarge2
  have hm_N₀ := hN₀ m ((le_max_left _ _).trans ((le_max_left _ _).trans hm_ge))
  obtain ⟨hΔ'_lo, hΔ'_hi⟩ := hN₁ m ((le_max_right _ _).trans hm_ge)
  have hmR : (64 : ℝ) ≤ m := by
    exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans hm_ge))
  have hlogm_gt2 : 2 < Real.log m := by
    have hm_pos : (0 : ℝ) < m := by linarith
    rw [Real.lt_log_iff_exp_lt hm_pos]
    have hexp2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    linarith
  have hpow_pos : (0 : ℝ) < (1 - 2 * (1 / 4 : ℝ)) ^ (2 * t m) := by positivity
  have ht_ge : Real.log m / (2 * Real.log 2) - 1 ≤ (t m : ℝ) := by
    dsimp [t]; rw [hcut_eq]; exact (Nat.sub_one_lt_floor _).le
  have ht_le : (t m : ℝ) ≤ Real.log m / (2 * Real.log 2) := by
    dsimp [t]; rw [hcut_eq]; exact Nat.floor_le (by positivity)
  have ht_pos : 0 < (t m : ℝ) := by
    have : 2 * Real.log 2 < Real.log m := by linarith [Real.log_two_lt_d9]
    have : 1 < Real.log m / (2 * Real.log 2) := (one_lt_div (by positivity)).mpr this
    linarith
  have hΔ'_pos : 0 < blDelta' errataSwapSeq (1 / 4) m :=
    lt_of_lt_of_le (by positivity) hΔ'_lo
  have hdiff_id :
      (blEigen2 m (errataSwapSeq m) ^ t m -
        (1 - 2 * (1 / 4 : ℝ)) ^ (2 * t m) *
          (1 - 2 * (t m : ℝ) * blDelta' errataSwapSeq (1 / 4) m / (1 - 2 * (1 / 4 : ℝ)) ^ 2)) -
      (blEigen2 m (errataSwapSeq m) ^ t m -
        (1 - 2 * (1 / 4 : ℝ)) ^ (2 * t m) *
          (1 - 2 * (t m : ℝ) * blDelta' errataSwapSeq (1 / 4) m / (1 - 2 * (1 / 4 : ℝ)))) =
      (1 - 2 * (1 / 4 : ℝ)) ^ (2 * t m) *
        (4 * (t m : ℝ) * blDelta' errataSwapSeq (1 / 4) m) := by
    ring
  rw [hdiff_id, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos hpow_pos (by positivity)),
    abs_of_pos (mul_pos hpow_pos (by positivity))] at hm_N₀
  have hm_N₀' : (1 - 2 * (1 / 4 : ℝ)) ^ (2 * t m) *
      (4 * (t m : ℝ) * blDelta' errataSwapSeq (1 / 4) m) ≤
      (1 - 2 * (1 / 4 : ℝ)) ^ (2 * t m) *
        (C * ((t m : ℝ) ^ 2 * blDelta' errataSwapSeq (1 / 4) m ^ 2)) := by
    linarith [show C * ((1 - 2 * (1 / 4 : ℝ)) ^ (2 * t m) *
        ((t m : ℝ) ^ 2 * blDelta' errataSwapSeq (1 / 4) m ^ 2)) =
      (1 - 2 * (1 / 4 : ℝ)) ^ (2 * t m) *
        (C * ((t m : ℝ) ^ 2 * blDelta' errataSwapSeq (1 / 4) m ^ 2)) by ring]
  have hcancel := le_of_mul_le_mul_left hm_N₀' hpow_pos
  have hcancel2 : 4 ≤ C * ((t m : ℝ) * blDelta' errataSwapSeq (1 / 4) m) := by
    nlinarith [mul_pos ht_pos hΔ'_pos]
  have hprod_le : (t m : ℝ) * blDelta' errataSwapSeq (1 / 4) m ≤
      (Real.log m / (2 * Real.log 2)) * (3 / (Real.log m) ^ 2) :=
    mul_le_mul ht_le hΔ'_hi hΔ'_pos.le (by positivity)
  have hsimp : (Real.log m / (2 * Real.log 2)) * (3 / (Real.log m) ^ 2) =
      3 / (2 * Real.log 2 * Real.log m) := by
    field_simp [(show (0 : ℝ) < Real.log m by linarith).ne', hlog2_pos.ne']
  rw [hsimp] at hprod_le
  have hC_pos : 0 < C := by
    by_contra hle; push Not at hle
    nlinarith [mul_pos ht_pos hΔ'_pos]
  have hfinal : 4 * (2 * Real.log 2 * Real.log m) ≤ 3 * C := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le hC_pos.le
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hmul
    have hcancel2' := mul_le_mul_of_nonneg_right hcancel2
      (show (0 : ℝ) ≤ 2 * Real.log 2 * Real.log m by positivity)
    linarith [hcancel2'.trans hmul]
  have hcontra : 3 * C < 4 * (2 * Real.log 2 * Real.log m) := by
    rw [div_lt_iff₀ hlog2_pos] at hm_log
    nlinarith [le_abs_self C]
  linarith

/-- Counterexample showing that using denominator $1 - 2\lambda$ in the linear Taylor term of
$f_3(k(n))^t$ fails under `BLSwapAssump`: at $\lambda = 1/4$ and $t(n) = \lfloor t_n \rfloor$,
the residual $\Theta(t_n \Delta_n'') = \Theta((\log n)^{-1})$ is not
$O(t_n^2 (\Delta_n'')^2) = O((\log n)^{-2})$. -/
theorem not_as_id3_printed :
    let t : ℕ → ℕ := fun n ↦ ⌊blCutoffTime (1 / 4) n⌋₊
    BLSwapAssump errataSwapSeq (1 / 4) ∧
    (∀ n : ℕ, (t n : ℝ) ≤ blCutoffTime (1 / 4) n) ∧
    ¬ ((fun n : ℕ ↦ blEigen3 n (errataSwapSeq n) ^ t n -
          (1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t n *
            (1 - 2 * (t n : ℝ) * blDelta'' errataSwapSeq (1 / 4) n / (1 - 2 * (1 / 4 : ℝ))))
        =O[atTop]
        (fun n : ℕ ↦ (1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t n *
          ((t n : ℝ) ^ 2 * blDelta'' errataSwapSeq (1 / 4) n ^ 2))) := by
  intro t
  refine ⟨blSwapAssump_errataSwapSeq, fun n ↦ Nat.floor_le (by
    rw [blCutoffTime_def]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)))
        (by positivity)), ?_⟩
  intro hO
  have ht_ev : ∀ᶠ n : ℕ in atTop,
      (t n : ℝ) ≤ blCutoffTime (1 / 4) n + 3 * blWindowScale (1 / 4) n := by
    filter_upwards [eventually_ge_atTop 16] with m hm
    have hmR : (16 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog : 1 < Real.log m := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hll : 0 ≤ Real.log (Real.log m) := Real.log_nonneg hlog.le
    have h1 : (t m : ℝ) ≤ blCutoffTime (1 / 4) m := Nat.floor_le (by
      rw [blCutoffTime_def]; positivity)
    have h2 : 0 ≤ 3 * blWindowScale (1 / 4) m := by
      rw [blWindowScale_def]; positivity
    linarith
  have hrep := blEigen3_pow_taylor blSwapAssump_errataSwapSeq ht_ev
  have hdiff := hrep.sub hO
  rw [Asymptotics.isBigO_iff] at hdiff
  obtain ⟨C, hC⟩ := hdiff
  rw [eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcut_eq : ∀ n : ℕ, blCutoffTime (1 / 4) n = Real.log n / (2 * Real.log 2) := by
    intro n
    rw [blCutoffTime_def]
    have h12 : (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [h12, one_div, Real.log_inv, abs_neg, abs_of_pos hlog2_pos]
  have hΔ''_bounds : ∀ᶠ n : ℕ in atTop,
      1 / (8 * (Real.log n) ^ 2) ≤ blDelta'' errataSwapSeq (1 / 4) n ∧
      blDelta'' errataSwapSeq (1 / 4) n ≤ 1 / (Real.log n) ^ 2 := by
    filter_upwards [errataSwapSeq_delta_bounds, eventually_ge_atTop 16] with n ⟨hlo, hhi⟩ hn16
    have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
    have hlog_gt2 : 2 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt hn_pos]
      have hexp2 : Real.exp 2 < 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      linarith
    have hΔ_eq : (errataSwapSeq n : ℝ) / n = 1 / 4 + blDelta errataSwapSeq (1 / 4) n := by
      rw [blDelta_def]; ring
    have h_id : blDelta'' errataSwapSeq (1 / 4) n =
        blDelta errataSwapSeq (1 / 4) n * (1 - (errataSwapSeq n : ℝ) / n - 1 / 4) := by
      simp only [blDelta''_def, blDelta_def]; field_simp [hn_pos.ne']; ring
    have hk_le : (errataSwapSeq n : ℝ) / n ≤ 1 / 2 := by
      rw [hΔ_eq]
      have : 1 / (Real.log n) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlog_pos) (by norm_num)]
        nlinarith
      linarith
    have hΔ_nn : 0 ≤ blDelta errataSwapSeq (1 / 4) n :=
      (show (0 : ℝ) ≤ 1 / (2 * (Real.log n) ^ 2) by positivity).trans hlo
    have h1_sub_lo : 1 / 4 ≤ 1 - (errataSwapSeq n : ℝ) / n - 1 / 4 := by linarith
    have h1_sub_hi : 1 - (errataSwapSeq n : ℝ) / n - 1 / 4 ≤ 1 := by linarith
    rw [h_id]
    constructor
    · have hm1 := mul_le_mul_of_nonneg_left h1_sub_lo hΔ_nn
      have hm2 := mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      have h18 : 1 / (8 * (Real.log n) ^ 2) = 1 / (2 * (Real.log n) ^ 2) * (1 / 4) := by ring
      linarith
    · have hm1 := mul_le_mul_of_nonneg_left h1_sub_hi hΔ_nn
      linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hΔ''_bounds
  have hlarge : ∃ m : ℕ, max (max N₀ 64) N₁ ≤ m ∧
      (10 * (|C| + 1)) / Real.log 2 < Real.log m := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop ((10 * (|C| + 1)) / Real.log 2)))
    refine ⟨max m (max (max N₀ 64) N₁), le_max_right _ _, ?_⟩
    exact hm _ (le_max_left _ _)
  obtain ⟨m, hm_ge, hm_log⟩ := hlarge
  have hm_N₀ := hN₀ m ((le_max_left _ _).trans ((le_max_left _ _).trans hm_ge))
  obtain ⟨hΔ''_lo, hΔ''_hi⟩ := hN₁ m ((le_max_right _ _).trans hm_ge)
  have hmR : (64 : ℝ) ≤ m := by
    exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans hm_ge))
  have hlogm_gt2 : 2 < Real.log m := by
    have hm_pos : (0 : ℝ) < m := by linarith
    rw [Real.lt_log_iff_exp_lt hm_pos]
    have hexp2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    linarith
  have hpow_pos : (0 : ℝ) < (1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t m := by positivity
  have ht_ge : Real.log m / (2 * Real.log 2) - 1 ≤ (t m : ℝ) := by
    dsimp [t]; rw [hcut_eq]; exact (Nat.sub_one_lt_floor _).le
  have ht_le : (t m : ℝ) ≤ Real.log m / (2 * Real.log 2) := by
    dsimp [t]; rw [hcut_eq]; exact Nat.floor_le (by positivity)
  have ht_pos : 0 < (t m : ℝ) := by
    have : 2 * Real.log 2 < Real.log m := by linarith [Real.log_two_lt_d9]
    have : 1 < Real.log m / (2 * Real.log 2) := (one_lt_div (by positivity)).mpr this
    linarith
  have hΔ''_pos : 0 < blDelta'' errataSwapSeq (1 / 4) m :=
    lt_of_lt_of_le (by positivity) hΔ''_lo
  have hdiff_id :
      (blEigen3 m (errataSwapSeq m) ^ t m -
        (1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t m *
          (1 - 2 * (t m : ℝ) * blDelta'' errataSwapSeq (1 / 4) m /
            (1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2))) -
      (blEigen3 m (errataSwapSeq m) ^ t m -
        (1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t m *
          (1 - 2 * (t m : ℝ) * blDelta'' errataSwapSeq (1 / 4) m / (1 - 2 * (1 / 4 : ℝ)))) =
      -((1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t m *
        ((4 / 5 : ℝ) * (t m : ℝ) * blDelta'' errataSwapSeq (1 / 4) m)) := by
    ring
  rw [hdiff_id, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_pos (mul_pos hpow_pos (by positivity)),
    abs_of_pos (mul_pos hpow_pos (by positivity))] at hm_N₀
  have hm_N₀' : (1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t m *
      ((4 / 5 : ℝ) * (t m : ℝ) * blDelta'' errataSwapSeq (1 / 4) m) ≤
      (1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t m *
        (C * ((t m : ℝ) ^ 2 * blDelta'' errataSwapSeq (1 / 4) m ^ 2)) := by
    linarith [show C * ((1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t m *
        ((t m : ℝ) ^ 2 * blDelta'' errataSwapSeq (1 / 4) m ^ 2)) =
      (1 - 2 * (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) ^ 2) ^ t m *
        (C * ((t m : ℝ) ^ 2 * blDelta'' errataSwapSeq (1 / 4) m ^ 2)) by ring]
  have hcancel := le_of_mul_le_mul_left hm_N₀' hpow_pos
  have hcancel2 : 4 / 5 ≤ C * ((t m : ℝ) * blDelta'' errataSwapSeq (1 / 4) m) := by
    nlinarith [mul_pos ht_pos hΔ''_pos]
  have hprod_le : (t m : ℝ) * blDelta'' errataSwapSeq (1 / 4) m ≤
      (Real.log m / (2 * Real.log 2)) * (1 / (Real.log m) ^ 2) :=
    mul_le_mul ht_le hΔ''_hi hΔ''_pos.le (by positivity)
  have hsimp : (Real.log m / (2 * Real.log 2)) * (1 / (Real.log m) ^ 2) =
      1 / (2 * Real.log 2 * Real.log m) := by
    field_simp [(show (0 : ℝ) < Real.log m by linarith).ne', hlog2_pos.ne']
  rw [hsimp] at hprod_le
  have hC_pos : 0 < C := by
    by_contra hle; push Not at hle
    nlinarith [mul_pos ht_pos hΔ''_pos]
  have hfinal : 4 * (2 * Real.log 2 * Real.log m) ≤ 5 * C := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le hC_pos.le
    rw [mul_one_div, le_div_iff₀ (by positivity)] at hmul
    have hcancel2' := mul_le_mul_of_nonneg_right hcancel2
      (show (0 : ℝ) ≤ 2 * Real.log 2 * Real.log m by positivity)
    linarith [hcancel2'.trans hmul]
  have hcontra : 5 * C < 4 * (2 * Real.log 2 * Real.log m) := by
    rw [div_lt_iff₀ hlog2_pos] at hm_log
    nlinarith [le_abs_self C]
  linarith

/-! ### 2. Counterexample to Printed Upper Summation Limit in Lemma 5.3 -/

private noncomputable def centralHyperProb (r : ℕ) : ℝ :=
  ((Nat.choose (2 * r) r : ℝ) ^ 2) / (Nat.choose (4 * r) (2 * r) : ℝ)

private lemma centralHyperProb_pos {r : ℕ} : 0 < centralHyperProb r := by
  dsimp [centralHyperProb]
  have h1 : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
  have h2 : 0 < Nat.choose (4 * r) (2 * r) := Nat.choose_pos (by omega)
  positivity

private lemma choose_two_mul_succ (r : ℕ) :
    (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * ((r : ℝ) + 1) =
      (Nat.choose (2 * r) r : ℝ) * (2 * (2 * (r : ℝ) + 1)) := by
  have hf2 : Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1) * Nat.factorial (r + 1) =
      Nat.factorial (2 * (r + 1)) := by
    have hsub : 2 * (r + 1) - (r + 1) = r + 1 := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * (r + 1) by omega)
  have hf1 : Nat.choose (2 * r) r * Nat.factorial r * Nat.factorial r =
      Nat.factorial (2 * r) := by
    have hsub : 2 * r - r = r := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
  have hfac_r1 : Nat.factorial (r + 1) = (r + 1) * Nat.factorial r := Nat.factorial_succ r
  have hfac_2r2 : Nat.factorial (2 * (r + 1)) =
      (2 * r + 2) * ((2 * r + 1) * Nat.factorial (2 * r)) := by
    have heq : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
  have hnat : Nat.choose (2 * (r + 1)) (r + 1) * (r + 1) *
      (Nat.factorial r * Nat.factorial r) =
      Nat.choose (2 * r) r * (2 * (2 * r + 1)) *
      (Nat.factorial r * Nat.factorial r) := by
    calc Nat.choose (2 * (r + 1)) (r + 1) * (r + 1) *
          (Nat.factorial r * Nat.factorial r)
        = (Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1)) *
            Nat.factorial r := by rw [hfac_r1]; ring
      _ = ((Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1)) *
            Nat.factorial (r + 1)) / (r + 1) := by
            have hdiv : ((Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1)) *
                ((r + 1) * Nat.factorial r)) / (r + 1) =
                (Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1)) * Nat.factorial r := by
              have hassoc : (Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1)) *
                  ((r + 1) * Nat.factorial r) =
                  ((Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1)) *
                    Nat.factorial r) * (r + 1) := by ring
              rw [hassoc, Nat.mul_div_cancel _ (by omega)]
            calc (Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1)) * Nat.factorial r
                = ((Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1)) *
                    ((r + 1) * Nat.factorial r)) / (r + 1) := hdiv.symm
              _ = ((Nat.choose (2 * (r + 1)) (r + 1) * Nat.factorial (r + 1)) *
                    Nat.factorial (r + 1)) / (r + 1) := by
                  congr 2
      _ = Nat.factorial (2 * (r + 1)) / (r + 1) := by rw [hf2]
      _ = ((r + 1) * (2 * ((2 * r + 1) * Nat.factorial (2 * r)))) / (r + 1) := by
            rw [hfac_2r2]; congr 1; ring
      _ = 2 * ((2 * r + 1) * Nat.factorial (2 * r)) :=
            Nat.mul_div_cancel_left _ (by omega)
      _ = 2 * ((2 * r + 1) * (Nat.choose (2 * r) r * Nat.factorial r * Nat.factorial r)) := by
            rw [hf1]
      _ = Nat.choose (2 * r) r * (2 * (2 * r + 1)) *
            (Nat.factorial r * Nat.factorial r) := by ring
  have hcancel := Nat.eq_of_mul_eq_mul_right
    (by positivity : 0 < Nat.factorial r * Nat.factorial r) hnat
  have hcast : ((Nat.choose (2 * (r + 1)) (r + 1) * (r + 1) : ℕ) : ℝ) =
      ((Nat.choose (2 * r) r * (2 * (2 * r + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hcancel
  push_cast at hcast
  linarith

private lemma choose_four_mul_succ (r : ℕ) :
    (Nat.choose (4 * (r + 1)) (2 * (r + 1)) : ℝ) * (((r : ℝ) + 1) * (2 * (r : ℝ) + 1)) =
      (Nat.choose (4 * r) (2 * r) : ℝ) * (2 * (4 * (r : ℝ) + 3) * (4 * (r : ℝ) + 1)) := by
  have ha := choose_two_mul_succ (2 * r)
  have hb := choose_two_mul_succ (2 * r + 1)
  have h41 : 4 * (r + 1) = 2 * (2 * r + 1 + 1) := by omega
  have h21 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
  have h40 : 4 * r = 2 * (2 * r) := by omega
  rw [h41, h21, h40]
  have h1 : (Nat.choose (2 * (2 * r + 1 + 1)) (2 * r + 1 + 1) : ℝ) *
      (((2 * r + 1 : ℕ) : ℝ) + 1) =
      (Nat.choose (2 * (2 * r + 1)) (2 * r + 1) : ℝ) *
        (2 * (2 * ((2 * r + 1 : ℕ) : ℝ) + 1)) := hb
  have h2 : (Nat.choose (2 * (2 * r + 1)) (2 * r + 1) : ℝ) * (((2 * r : ℕ) : ℝ) + 1) =
      (Nat.choose (2 * (2 * r)) (2 * r) : ℝ) * (2 * (2 * ((2 * r : ℕ) : ℝ) + 1)) := ha
  push_cast at h1 h2
  have hmul := congrArg (fun x ↦ x * (2 * (r : ℝ) + 1)) h1
  have hrew : (Nat.choose (2 * (2 * r + 1 + 1)) (2 * r + 1 + 1) : ℝ) *
      (2 * (r : ℝ) + 2) * (2 * (r : ℝ) + 1) =
      ((Nat.choose (2 * (2 * r + 1)) (2 * r + 1) : ℝ) * (2 * (r : ℝ) + 1)) *
        (2 * (4 * (r : ℝ) + 3)) := by
    linarith
  rw [h2] at hrew
  linarith

private lemma centralHyperProb_succ (r : ℕ) :
    centralHyperProb (r + 1) =
      centralHyperProb r * (2 * (2 * (r : ℝ) + 1) ^ 3 /
        (((r : ℝ) + 1) * (4 * (r : ℝ) + 3) * (4 * (r : ℝ) + 1))) := by
  dsimp [centralHyperProb]
  have hc2 : 0 < (Nat.choose (2 * r) r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc4 : 0 < (Nat.choose (4 * r) (2 * r) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h1 := choose_two_mul_succ r
  have h2 := choose_four_mul_succ r
  have h1' : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) =
      (Nat.choose (2 * r) r : ℝ) * (2 * (2 * (r : ℝ) + 1)) / ((r : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]
    exact h1
  have h2' : (Nat.choose (4 * (r + 1)) (2 * (r + 1)) : ℝ) =
      (Nat.choose (4 * r) (2 * r) : ℝ) * (2 * (4 * (r : ℝ) + 3) * (4 * (r : ℝ) + 1)) /
        (((r : ℝ) + 1) * (2 * (r : ℝ) + 1)) := by
    rw [eq_div_iff (by positivity)]
    exact h2
  rw [h1', h2']
  field_simp [hc2.ne', hc4.ne']

private lemma centralHyperProb_sq_weighted_mono {r s : ℕ} (hrs : r ≤ s) :
    centralHyperProb r ^ 2 * ((r : ℝ) + 3 / 8) ≤
      centralHyperProb s ^ 2 * ((s : ℝ) + 3 / 8) := by
  induction hrs with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine ih.trans ?_
    rw [centralHyperProb_succ]
    have hpos : 0 < centralHyperProb m ^ 2 := sq_pos_of_pos centralHyperProb_pos
    have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((m : ℝ) ^ 2), sq_nonneg (m : ℝ)]

private lemma tendsto_centralHyperProb_sq_weighted :
    Tendsto (fun r : ℕ ↦ centralHyperProb r ^ 2 * ((r : ℝ) + 3 / 8))
      atTop (𝓝 (2 / Real.pi)) := by
  have h_eq : ∀ᶠ r : ℕ in atTop,
      centralHyperProb r ^ 2 * ((r : ℝ) + 3 / 8) =
        (Stirling.stirlingSeq (2 * r) ^ 4 /
          (Stirling.stirlingSeq r ^ 4 * Stirling.stirlingSeq (4 * r))) ^ 2 *
          (2 * (((r : ℝ) + 3 / 8) / (r : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with r hr1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hfact_eq : ∀ m : ℕ, 1 ≤ m →
        (Nat.factorial m : ℝ) =
          Stirling.stirlingSeq m * Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m := by
      intro m hm1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      dsimp [Stirling.stirlingSeq]
      have hden : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
      field_simp [hden]
    have hc2 : (Nat.choose (2 * r) r : ℝ) =
        (Nat.factorial (2 * r) : ℝ) / ((Nat.factorial r : ℝ) ^ 2) := by
      have hnat : Nat.choose (2 * r) r * Nat.factorial r * Nat.factorial r =
          Nat.factorial (2 * r) := by
        have hsub : 2 * r - r = r := by omega
        simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      have hcast : ((Nat.choose (2 * r) r * Nat.factorial r * Nat.factorial r : ℕ) : ℝ) =
          (Nat.factorial (2 * r) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rw [eq_div_iff (by positivity)]
      linarith
    have hc4 : (Nat.choose (4 * r) (2 * r) : ℝ) =
        (Nat.factorial (4 * r) : ℝ) / ((Nat.factorial (2 * r) : ℝ) ^ 2) := by
      have hnat : Nat.choose (4 * r) (2 * r) * Nat.factorial (2 * r) * Nat.factorial (2 * r) =
          Nat.factorial (4 * r) := by
        have hsub : 4 * r - 2 * r = 2 * r := by omega
        simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 4 * r by omega)
      have hcast :
          ((Nat.choose (4 * r) (2 * r) * Nat.factorial (2 * r) * Nat.factorial (2 * r) : ℕ) : ℝ) =
            (Nat.factorial (4 * r) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rw [eq_div_iff (by positivity)]
      linarith
    have hch : centralHyperProb r =
        (Nat.factorial (2 * r) : ℝ) ^ 4 /
          (((Nat.factorial r : ℝ) ^ 4) * (Nat.factorial (4 * r) : ℝ)) := by
      dsimp [centralHyperProb]
      rw [hc2, hc4]
      field_simp [Nat.factorial_ne_zero]
    rw [hch, hfact_eq r hr1, hfact_eq (2 * r) (by omega), hfact_eq (4 * r) (by omega)]
    push_cast
    have hexp_pow : (((2 * (r : ℝ)) / Real.exp 1) ^ (2 * r)) ^ 4 =
        (((r : ℝ) / Real.exp 1) ^ r) ^ 4 * (((4 * (r : ℝ)) / Real.exp 1) ^ (4 * r)) := by
      have h2 : (2 * (r : ℝ)) / Real.exp 1 = 2 * ((r : ℝ) / Real.exp 1) := by ring
      have h4 : (4 * (r : ℝ)) / Real.exp 1 = 4 * ((r : ℝ) / Real.exp 1) := by ring
      rw [h2, h4, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hpow24 : (2 : ℝ) ^ (2 * r * 4) = (4 : ℝ) ^ (4 * r) := by
        have hfour : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [hfour, ← pow_mul]
        ring_nf
      have hsplit : r * 4 + 4 * r = 2 * r * 4 := by omega
      calc (2 : ℝ) ^ (2 * r * 4) * ((r : ℝ) / Real.exp 1) ^ (2 * r * 4)
          = (4 : ℝ) ^ (4 * r) * ((r : ℝ) / Real.exp 1) ^ (r * 4 + 4 * r) := by rw [hpow24, hsplit]
        _ = (4 : ℝ) ^ (4 * r) *
              (((r : ℝ) / Real.exp 1) ^ (r * 4) * ((r : ℝ) / Real.exp 1) ^ (4 * r)) := by
            rw [pow_add]
        _ = ((r : ℝ) / Real.exp 1) ^ (r * 4) *
              ((4 : ℝ) ^ (4 * r) * ((r : ℝ) / Real.exp 1) ^ (4 * r)) := by ring
    have hs1 : Stirling.stirlingSeq r ≠ 0 := (Stirling.sqrt_pi_le_stirlingSeq (by omega)).trans_lt'
      (Real.sqrt_pos.mpr Real.pi_pos) |>.ne'
    have hs4 : Stirling.stirlingSeq (4 * r) ≠ 0 :=
      (Stirling.sqrt_pi_le_stirlingSeq (by omega)).trans_lt'
        (Real.sqrt_pos.mpr Real.pi_pos) |>.ne'
    have hsq2 : Real.sqrt (2 * (2 * (r : ℝ))) ^ 2 = 4 * (r : ℝ) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hsq1 : Real.sqrt (2 * (r : ℝ)) ^ 2 = 2 * (r : ℝ) := Real.sq_sqrt (by positivity)
    have hsq4 : Real.sqrt (2 * (4 * (r : ℝ))) ^ 2 = 8 * (r : ℝ) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    calc (((Stirling.stirlingSeq (2 * r) * Real.sqrt (2 * (2 * (r : ℝ))) *
            ((2 * (r : ℝ)) / Real.exp 1) ^ (2 * r)) ^ 4) /
          (((Stirling.stirlingSeq r * Real.sqrt (2 * (r : ℝ)) *
              ((r : ℝ) / Real.exp 1) ^ r) ^ 4) *
            (Stirling.stirlingSeq (4 * r) * Real.sqrt (2 * (4 * (r : ℝ))) *
              ((4 * (r : ℝ)) / Real.exp 1) ^ (4 * r)))) ^ 2 * ((r : ℝ) + 3 / 8)
        = (Stirling.stirlingSeq (2 * r) ^ 4 /
            (Stirling.stirlingSeq r ^ 4 * Stirling.stirlingSeq (4 * r))) ^ 2 *
          ((Real.sqrt (2 * (2 * (r : ℝ))) ^ 2) ^ 4 /
            ((Real.sqrt (2 * (r : ℝ)) ^ 2) ^ 4 * Real.sqrt (2 * (4 * (r : ℝ))) ^ 2)) *
          ((((2 * (r : ℝ)) / Real.exp 1) ^ (2 * r)) ^ 4 /
            ((((r : ℝ) / Real.exp 1) ^ r) ^ 4 *
              (((4 * (r : ℝ)) / Real.exp 1) ^ (4 * r)))) ^ 2 * ((r : ℝ) + 3 / 8) := by
          ring
      _ = (Stirling.stirlingSeq (2 * r) ^ 4 /
            (Stirling.stirlingSeq r ^ 4 * Stirling.stirlingSeq (4 * r))) ^ 2 *
          ((4 * (r : ℝ)) ^ 4 / ((2 * (r : ℝ)) ^ 4 * (8 * (r : ℝ)))) *
          1 ^ 2 * ((r : ℝ) + 3 / 8) := by
          rw [hsq2, hsq1, hsq4, hexp_pow, div_self (by positivity)]
      _ = (Stirling.stirlingSeq (2 * r) ^ 4 /
            (Stirling.stirlingSeq r ^ 4 * Stirling.stirlingSeq (4 * r))) ^ 2 *
          (2 * (((r : ℝ) + 3 / 8) / (r : ℝ))) := by
          field_simp [hr_pos.ne']
          ring
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hs2 : Tendsto (fun r : ℕ ↦ Stirling.stirlingSeq (2 * r)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hs.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)
  have hs4 : Tendsto (fun r : ℕ ↦ Stirling.stirlingSeq (4 * r)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hs.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := hpi_pos.ne'
  have hrat1 : Tendsto (fun r : ℕ ↦
      (Stirling.stirlingSeq (2 * r) ^ 4 /
        (Stirling.stirlingSeq r ^ 4 * Stirling.stirlingSeq (4 * r))) ^ 2)
      atTop (𝓝 ((Real.sqrt Real.pi ^ 4 /
        (Real.sqrt Real.pi ^ 4 * Real.sqrt Real.pi)) ^ 2)) :=
    ((hs2.pow 4).div ((hs.pow 4).mul hs4) (by positivity)).pow 2
  have hrat2 : Tendsto (fun r : ℕ ↦ 2 * (((r : ℝ) + 3 / 8) / (r : ℝ))) atTop (𝓝 2) := by
    have h1 : Tendsto (fun r : ℕ ↦ (1 : ℝ) + (3 / 8 : ℝ) / (r : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (3 / 8 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun r : ℕ ↦ 2 * ((1 : ℝ) + (3 / 8 : ℝ) / (r : ℝ))) atTop (𝓝 2) := by
      simpa using h1.const_mul 2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    field_simp [hr_pos.ne']
  have hlim_eq : (Real.sqrt Real.pi ^ 4 /
      (Real.sqrt Real.pi ^ 4 * Real.sqrt Real.pi)) ^ 2 * 2 = 2 / Real.pi := by
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc (Real.sqrt Real.pi ^ 4 / (Real.sqrt Real.pi ^ 4 * Real.sqrt Real.pi)) ^ 2 * 2
        = (1 / Real.sqrt Real.pi) ^ 2 * 2 := by
          congr 2
          field_simp [hpi_ne]
      _ = 2 / Real.sqrt Real.pi ^ 2 := by ring
      _ = 2 / Real.pi := by rw [hsq]
  rw [← hlim_eq]
  exact hrat1.mul hrat2

private lemma centralHyperProb_sq_weighted_le {r : ℕ} :
    centralHyperProb r ^ 2 * ((r : ℝ) + 3 / 8) ≤ 2 / Real.pi :=
  ge_of_tendsto tendsto_centralHyperProb_sq_weighted
    ((eventually_ge_atTop r).mono fun _ hrs ↦ centralHyperProb_sq_weighted_mono hrs)

private lemma centralHyperProb_sub_gauss_ge {r : ℕ} (hr4 : 4 ≤ r) :
    (1 / 20 : ℝ) / (r : ℝ) ^ 2 ≤
      |centralHyperProb r - Real.sqrt (2 / (Real.pi * r))| := by
  have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hr_pos : (0 : ℝ) < r := by linarith
  have hsq_le := centralHyperProb_sq_weighted_le (r := r)
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have h2pi_le1 : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith
  have hdiff_sq : (3 / (4 * Real.pi)) / ((r : ℝ) * ((r : ℝ) + 3 / 8)) ≤
      Real.sqrt (2 / (Real.pi * r)) ^ 2 - centralHyperProb r ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have h1 : centralHyperProb r ^ 2 ≤ (2 / Real.pi) / ((r : ℝ) + 3 / 8) := by
      rw [le_div_iff₀ (by positivity)]
      exact hsq_le
    have h2 : 2 / (Real.pi * (r : ℝ)) - (2 / Real.pi) / ((r : ℝ) + 3 / 8) =
        (3 / (4 * Real.pi)) / ((r : ℝ) * ((r : ℝ) + 3 / 8)) := by
      field_simp [Real.pi_pos.ne', hr_pos.ne']
      ring
    linarith
  have hsum_le : Real.sqrt (2 / (Real.pi * r)) + centralHyperProb r ≤ 2 := by
    have h1 : Real.sqrt (2 / (Real.pi * r)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by positivity)]
      nlinarith
    have h2 : centralHyperProb r ≤ 1 := by
      have hsq1 : centralHyperProb r ^ 2 ≤ 1 := by
        have hmul_ge : centralHyperProb r ^ 2 ≤
            centralHyperProb r ^ 2 * ((r : ℝ) + 3 / 8) :=
          le_mul_of_one_le_right (sq_nonneg _) (by linarith)
        linarith
      nlinarith [centralHyperProb_pos (r := r)]
    linarith
  have hsub_pos : 0 ≤ Real.sqrt (2 / (Real.pi * r)) - centralHyperProb r := by
    by_contra hlt; push Not at hlt
    have hsum_pos : 0 < Real.sqrt (2 / (Real.pi * r)) + centralHyperProb r := by
      linarith [Real.sqrt_nonneg (2 / (Real.pi * r)), centralHyperProb_pos (r := r)]
    have hneg : Real.sqrt (2 / (Real.pi * r)) ^ 2 - centralHyperProb r ^ 2 < 0 := by
      nlinarith
    have hpos_lhs : 0 < (3 / (4 * Real.pi)) / ((r : ℝ) * ((r : ℝ) + 3 / 8)) := by positivity
    linarith
  rw [abs_sub_comm, abs_of_nonneg hsub_pos]
  have hprod : (3 / (4 * Real.pi)) / ((r : ℝ) * ((r : ℝ) + 3 / 8)) ≤
      (Real.sqrt (2 / (Real.pi * r)) - centralHyperProb r) * 2 := by
    have hfac : Real.sqrt (2 / (Real.pi * r)) ^ 2 - centralHyperProb r ^ 2 =
        (Real.sqrt (2 / (Real.pi * r)) - centralHyperProb r) *
          (Real.sqrt (2 / (Real.pi * r)) + centralHyperProb r) := by ring
    nlinarith
  have hprod2 : (3 / (8 * Real.pi)) / ((r : ℝ) * ((r : ℝ) + 3 / 8)) ≤
      Real.sqrt (2 / (Real.pi * r)) - centralHyperProb r := by
    have htwice : (3 / (4 * Real.pi)) / ((r : ℝ) * ((r : ℝ) + 3 / 8)) =
        2 * ((3 / (8 * Real.pi)) / ((r : ℝ) * ((r : ℝ) + 3 / 8))) := by ring
    linarith
  have hlow : (1 / 20 : ℝ) / (r : ℝ) ^ 2 ≤
      (3 / (8 * Real.pi)) / ((r : ℝ) * ((r : ℝ) + 3 / 8)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h38pi : 3 / 32 ≤ 3 / (8 * Real.pi) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hmul_pi : (3 / 32 : ℝ) * (r : ℝ) ^ 2 ≤ (3 / (8 * Real.pi)) * (r : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h38pi (sq_nonneg _)
    nlinarith [sq_nonneg (r : ℝ)]
  exact hlow.trans hprod2

/-- Counterexample showing that replacing the lower-tail upper summation limit
$\lfloor kp + x\sigma \rfloor$ with $\lfloor kp - x\sigma \rfloor$ for $x \in [-\delta\sigma, 0]$
fails uniformly as $r \to \infty$: taking $n = 4r$, $k = 2r$, $\ell = 2r$, $\delta = 1/2$, and
$x = -\delta\sigma$ includes the central mode $j = r$ in the tail sum. -/
theorem not_statLemma_printed :
    ¬ ∃ C : ℝ, ∀ (n k l : ℕ) (δ x : ℝ),
      0 < (k : ℝ) / n → (k : ℝ) / n < 1 →
      0 < (l : ℝ) / n → (l : ℝ) / n < 1 →
      1 ≤ 6 * min ((k : ℝ) * ((l : ℝ) / n)) ((k : ℝ) * (1 - (l : ℝ) / n)) →
      0 < δ → δ ≤ 1 / 2 →
      let σ := Real.sqrt ((k : ℝ) * ((l : ℝ) / n) * (1 - (l : ℝ) / n) * (1 - (k : ℝ) / n));
      -δ * σ ≤ x → x ≤ 0 →
      let J_printed := ⌊(k : ℝ) * ((l : ℝ) / n) - x * σ⌋₊;
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦
          -δ * σ ≤ ((j : ℝ) - (k : ℝ) * ((l : ℝ) / n)) / σ ∧ j ≤ J_printed),
        |(hypergeometricMeasure n l k).real {j} -
          gaussianPDFReal 0 1 (((j : ℝ) - (k : ℝ) * ((l : ℝ) / n)) / σ) / σ| ≤
        C / (σ * (1 - (k : ℝ) / n)) * (1 + x ^ 2) * Real.exp (-0.07 * x ^ 2) := by
  rintro ⟨C, hC⟩
  have hlarge : ∃ r : ℕ, 4 ≤ r ∧
      (40 * (|C| + 1)) * (r : ℝ) ^ 3 < Real.exp ((7 / 1600 : ℝ) * (r : ℝ)) := by
    have hlim : Tendsto (fun r : ℕ ↦ ((r : ℝ) ^ 3) / Real.exp ((7 / 1600 : ℝ) * (r : ℝ)))
        atTop (𝓝 0) := by
      have hc := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
        (Tendsto.const_mul_atTop
          (by norm_num : (0 : ℝ) < 7 / 1600) tendsto_natCast_atTop_atTop)
      have hsc : Tendsto (fun r : ℕ ↦ ((1600 / 7 : ℝ) ^ 3) *
          (((7 / 1600 : ℝ) * (r : ℝ)) ^ 3 * Real.exp (-((7 / 1600 : ℝ) * (r : ℝ)))))
          atTop (𝓝 0) := by
        simpa using hc.const_mul ((1600 / 7 : ℝ) ^ 3)
      refine hsc.congr fun r ↦ ?_
      rw [Real.exp_neg, ← div_eq_mul_inv]
      ring
    have hpos_eps : 0 < 1 / (40 * (|C| + 1)) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hpos_eps))
    refine ⟨max N 4, le_max_right _ _, ?_⟩
    have hr_ge : 4 ≤ max N 4 := le_max_right _ _
    have hrR : (4 : ℝ) ≤ (max N 4 : ℕ) := by exact_mod_cast hr_ge
    have hlt := hN (max N 4) (le_max_left _ _)
    rw [div_lt_div_iff₀ (Real.exp_pos _) (by positivity : (0 : ℝ) < 40 * (|C| + 1))] at hlt
    linarith
  obtain ⟨r, hr4, hexp⟩ := hlarge
  have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hr_pos : (0 : ℝ) < r := by linarith
  have hkn : ((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ) = 1 / 2 := by
    push_cast; field_simp [hr_pos.ne']; ring
  have hln : ((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ) = 1 / 2 := hkn
  have hmin : 1 ≤ 6 * min (((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ)))
      (((2 * r : ℕ) : ℝ) * (1 - ((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))) := by
    rw [hln]; push_cast; norm_num; linarith
  set σ : ℝ := Real.sqrt (((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ)) *
    (1 - ((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ)) *
    (1 - ((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ)))
  have hσ_eq : σ = Real.sqrt r / 2 := by
    dsimp [σ]
    rw [hkn]
    push_cast
    have harg : 2 * (r : ℝ) * (1 / 2) * (1 - 1 / 2) * (1 - 1 / 2) = (r : ℝ) / 4 := by ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [harg, Real.sqrt_div hr_pos.le, hsqrt4]
  have hσ_pos : 0 < σ := by rw [hσ_eq]; positivity
  have hspec := hC (4 * r) (2 * r) (2 * r) (1 / 2) (-(1 / 2) * σ)
    (by rw [hkn]; norm_num) (by rw [hkn]; norm_num)
    (by rw [hln]; norm_num) (by rw [hln]; norm_num)
    hmin (by norm_num) le_rfl le_rfl (by nlinarith)
  dsimp only at hspec
  have hmem : r ∈ (Finset.range (2 * r + 1)).filter (fun j : ℕ ↦
      -(1 / 2) * σ ≤ ((j : ℝ) - ((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))) / σ ∧
        j ≤ ⌊((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ)) -
          (-(1 / 2) * σ) * σ⌋₊) := by
    rw [Finset.mem_filter, Finset.mem_range, hln]
    push_cast
    refine ⟨by omega, ?_, ?_⟩
    · have hzero : ((r : ℝ) - 2 * (r : ℝ) * (1 / 2)) / σ = 0 := by ring
      rw [hzero]
      nlinarith
    · exact Nat.le_floor (by nlinarith [sq_nonneg σ])
  have hsingle : |(hypergeometricMeasure (4 * r) (2 * r) (2 * r)).real {r} -
      gaussianPDFReal 0 1
        (((r : ℝ) - ((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))) / σ) / σ| ≤
      ∑ j ∈ (Finset.range (2 * r + 1)).filter (fun j : ℕ ↦
          -(1 / 2) * σ ≤
            ((j : ℝ) - ((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))) / σ ∧
            j ≤ ⌊((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ)) -
              (-(1 / 2) * σ) * σ⌋₊),
        |(hypergeometricMeasure (4 * r) (2 * r) (2 * r)).real {j} -
          gaussianPDFReal 0 1
            (((j : ℝ) - ((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))) / σ) / σ| :=
    Finset.single_le_sum
      (f := fun j : ℕ ↦
        |(hypergeometricMeasure (4 * r) (2 * r) (2 * r)).real {j} -
          gaussianPDFReal 0 1
            (((j : ℝ) - ((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))) / σ) / σ|)
      (fun _ _ ↦ abs_nonneg _) hmem
  have hhyper_eq : (hypergeometricMeasure (4 * r) (2 * r) (2 * r)).real {r} =
      centralHyperProb r := by
    rw [hypergeometricMeasure_real_singleton (by omega)]
    have hsub : 4 * r - 2 * r = 2 * r := by omega
    have hsub2 : 2 * r - r = r := by omega
    simp [centralHyperProb, hsub, hsub2, show r ≤ 2 * r by omega, sq]
  have hgauss_eq : gaussianPDFReal 0 1
      (((r : ℝ) - ((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))) / σ) / σ =
      Real.sqrt (2 / (Real.pi * r)) := by
    rw [hln]
    have harg : ((r : ℝ) - ((2 * r : ℕ) : ℝ) * (1 / 2)) / σ = 0 := by push_cast; ring
    rw [harg, hσ_eq]
    simp only [gaussianPDFReal, sub_self, zero_pow (two_ne_zero), neg_zero, zero_div,
      Real.exp_zero, NNReal.coe_one, mul_one]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsq : Real.sqrt (2 / (Real.pi * r)) ^ 2 =
        ((Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt r / 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, inv_pow, div_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hr_pos.le]
      field_simp [hpi_pos.ne', hr_pos.ne']
    have hpos1 : 0 ≤ Real.sqrt (2 / (Real.pi * r)) := Real.sqrt_nonneg _
    have hpos2 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt r / 2) := by positivity
    exact ((sq_eq_sq₀ hpos1 hpos2).mp hsq).symm
  have hdiff_ge := centralHyperProb_sub_gauss_ge hr4
  have hrhs_le : C / (σ * (1 - ((2 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))) *
      (1 + (-(1 / 2) * σ) ^ 2) * Real.exp (-0.07 * (-(1 / 2) * σ) ^ 2) ≤
      (2 * (|C| + 1)) * (r : ℝ) * Real.exp (-((7 / 1600 : ℝ) * (r : ℝ))) := by
    rw [hkn, hσ_eq]
    have hsq : Real.sqrt r ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have hsqrt_ge2 : 2 ≤ Real.sqrt r := by
      have h2eq : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2eq]
      exact Real.sqrt_le_sqrt hrR
    have hexp_eq : -0.07 * (-(1 / 2) * (Real.sqrt r / 2)) ^ 2 = -((7 / 1600 : ℝ) * (r : ℝ)) := by
      calc -0.07 * (-(1 / 2) * (Real.sqrt r / 2)) ^ 2
          = -(7 / 1600 : ℝ) * Real.sqrt r ^ 2 := by ring
        _ = -((7 / 1600 : ℝ) * (r : ℝ)) := by rw [hsq]; ring
    have hpoly_eq : 1 + (-(1 / 2) * (Real.sqrt r / 2)) ^ 2 = 1 + (r : ℝ) / 16 := by
      calc 1 + (-(1 / 2) * (Real.sqrt r / 2)) ^ 2
          = 1 + Real.sqrt r ^ 2 / 16 := by ring
        _ = 1 + (r : ℝ) / 16 := by rw [hsq]
    have hden_eq : Real.sqrt r / 2 * (1 - 1 / 2) = Real.sqrt r / 4 := by ring
    rw [hexp_eq, hpoly_eq, hden_eq]
    have h1 : C / (Real.sqrt r / 4) ≤ 2 * (|C| + 1) := by
      rw [div_le_iff₀ (by positivity)]
      have hhalf : 1 / 2 ≤ Real.sqrt r / 4 := by linarith
      nlinarith [le_abs_self C, abs_nonneg C]
    have h2 : 1 + (r : ℝ) / 16 ≤ (r : ℝ) := by linarith
    have hexp_pos : 0 < Real.exp (-((7 / 1600 : ℝ) * (r : ℝ))) := Real.exp_pos _
    have h12 : C / (Real.sqrt r / 4) * (1 + (r : ℝ) / 16) ≤ 2 * (|C| + 1) * (r : ℝ) := by
      calc C / (Real.sqrt r / 4) * (1 + (r : ℝ) / 16)
          ≤ (2 * (|C| + 1)) * (1 + (r : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ 2 * (|C| + 1) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    exact mul_le_mul_of_nonneg_right h12 hexp_pos.le
  have hcomb : (1 / 20 : ℝ) / (r : ℝ) ^ 2 ≤
      (2 * (|C| + 1)) * (r : ℝ) * Real.exp (-((7 / 1600 : ℝ) * (r : ℝ))) := by
    rw [hhyper_eq, hgauss_eq] at hsingle
    exact hdiff_ge.trans (hsingle.trans (hspec.trans hrhs_le))
  rw [Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (Real.exp_pos _)] at hcomb
  nlinarith

end Papers.arxiv_2203_08647
