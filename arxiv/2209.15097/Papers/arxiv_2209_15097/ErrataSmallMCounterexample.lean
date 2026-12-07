module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v2), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.ErrataSmallMEvent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Small-Heterogeneity Counterexample for Literal `lem:sepa1` (`M → 1⁺`)

Compiling counterexample on genuine `gmmSample`, `laSimMatrix`, and `withinBlockSimDiff` carriers
showing why the literal `- (2 / n_l) |...|` subtraction in `lem:sepa1` (`MAIN.tex` lines
1216–1241) fails as `M → 1⁺` even when restricted to mutually distinct `(k, l, l')` and
`δ = 1`, `4 (1 + δ)^2 / δ^2 ≤ m` (`arXiv:2209.15097v2`), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `MAIN.tex`, Appendix A.5.3 (`\label{lem:sepa1}`, lines
  1216–1241), and `Papers/arxiv-2209.15097/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

section SmallMAbsValueCounterexample

private lemma small_M_abs_snr {t : ℕ} (ht_ge : 1000 ≤ t) :
    let m₀ : ℕ := t ^ 12
    let p : ℕ := t ^ 12
    let n : ℕ := 3 * t ^ 12
    let z : Fin n → Fin 3 := smallMZ m₀
    let M : ℝ := 1 + (t : ℝ)⁻¹ ^ 4
    let Sigma : Fin 3 → Matrix (Fin p) (Fin p) ℝ := ![1, 1, M • 1]
    let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, pow12_pos ht_ge⟩ 1
    ∃ d : ℝ, 0 ≤ d ∧ d ^ 2 ≤ (t : ℝ) ^ 4 / 1000 ∧
      4 * (1 + (1 : ℝ)) ^ 2 / (1 : ℝ) ^ 2 ≤ minHarmonicClusterSize z ∧
      4 * (1 + (1 : ℝ)) * M ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2) *
          (M ^ ((3 : ℝ) / 2) +
            √(M ^ 3 + ((1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (1 : ℝ))) *
              (((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * 3)) +
                4 * Real.log ((n : ℝ) * 3)) / (minHarmonicClusterSize z * Real.log n)))) *
          Real.log n ≤ centroidSepSq ![0, d • e₀, (-d) • e₀] Sigma ∧
      M ^ 2 * (M - 1) ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2) *
          (1 + 2 * (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / M *
            (3 * Real.log M + 4 * M * (M - 1) *
              ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * 3)) +
                4 * Real.log ((n : ℝ) * 3)))) ≤
        centroidSepSq ![0, d • e₀, (-d) • e₀] Sigma := by
  intro m₀ p n z M Sigma e₀
  have ht_r : (1000 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have ht_pos : (0 : ℝ) < t := by linarith only [ht_r]
  have hm₀_pos : 0 < m₀ := pow12_pos ht_ge
  have hp : 0 < p := hm₀_pos
  have hM_gt : 1 < M := lt_add_of_pos_right 1 (by positivity)
  have hM_pos : 0 < M := by linarith only [hM_gt]
  have hM_le : M ≤ 2 := by
    have : (t : ℝ)⁻¹ ^ 4 ≤ 1 := by
      rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [ht_r]))
    linarith only [this, show M = 1 + (t : ℝ)⁻¹ ^ 4 from rfl]
  have hm_eq : minHarmonicClusterSize z = (m₀ : ℝ) :=
    minHarmonicClusterSize_eq_of_const_card (by norm_num) card_clusterFiber_smallMZ
  have hlogn_ge : 10 ≤ Real.log (n : ℝ) := by
    have h10 : Real.exp 10 ≤ (3 : ℝ) ^ 10 :=
      (show Real.exp 10 = (Real.exp 1) ^ 10 by rw [← Real.exp_nat_mul]; norm_num).symm ▸
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 10
    have h3 : (3 : ℝ) ^ 10 ≤ (n : ℝ) := by
      have hn' : (3 : ℝ) * 1000 ^ 12 ≤ (n : ℝ) := by
        dsimp [n]; push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht_r 12) (by norm_num)
      linarith only [hn', show (3 : ℝ) ^ 10 ≤ 3 * 1000 ^ 12 by norm_num]
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 10) (h10.trans h3)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge]
  have hlog_nK_nn : 0 ≤ Real.log ((n : ℝ) * 3) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n * 3))
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM_gt.le
  have hM1_nn : 0 ≤ M - 1 := sub_nonneg.mpr hM_gt.le
  let I : ℝ := (p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * 3)) + 4 * Real.log ((n : ℝ) * 3)
  set S₁ : ℝ := 4 * (1 + (1 : ℝ)) * M ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2) *
    (M ^ ((3 : ℝ) / 2) + √(M ^ 3 + ((1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (1 : ℝ))) *
      (I / ((m₀ : ℝ) * Real.log n)))) * Real.log n
  set S₂ : ℝ := M ^ 2 * (M - 1) ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2) *
    (1 + 2 * (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / M *
      (3 * Real.log M + 4 * M * (M - 1) * I))
  have hlog_nK_le_p : Real.log ((n : ℝ) * 3) ≤ (p : ℝ) := by
    have h2 : Real.log ((n : ℝ) * 3) = Real.log 9 + Real.log (p : ℝ) := by
      dsimp [n, p]
      rw [show ((3 * t ^ 12 : ℕ) : ℝ) * 3 = 9 * (t : ℝ) ^ 12 by push_cast; ring,
        Real.log_mul (by norm_num) (by positivity)]
      push_cast; rfl
    have hlog9 : Real.log 9 ≤ 8 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hrt : Real.log (p : ℝ) ≤ 2 * √(p : ℝ) := by
      have hp_pos' : (0 : ℝ) < p := by positivity
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos')
      rw [Real.log_sqrt hp_pos'.le] at this; linarith only [this]
    have hpr : (1000 : ℝ) ^ 12 ≤ (p : ℝ) := by
      dsimp [p]; push_cast; exact pow_le_pow_left₀ (by norm_num) ht_r 12
    nlinarith only [h2, hlog9, hrt, hpr, Real.sqrt_nonneg p, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hinner_le : I ≤ 7 * (p : ℝ) := by
    have hsq : √((p : ℝ) * Real.log ((n : ℝ) * 3)) ≤ (p : ℝ) := Real.sqrt_le_iff.mpr
      ⟨Nat.cast_nonneg p, by
        rw [sq]; exact mul_le_mul_of_nonneg_left hlog_nK_le_p (Nat.cast_nonneg p)⟩
    linarith only [hsq, hlog_nK_le_p]
  have hS1_le : S₁ ≤ 4096 * Real.log (n : ℝ) := by
    have hfrac : I / ((m₀ : ℝ) * Real.log n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hm_mul : 10 * (m₀ : ℝ) ≤ (m₀ : ℝ) * Real.log n := by
        nlinarith only [hlogn_ge, (Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)]
      have hmp : (m₀ : ℝ) = (p : ℝ) := by rfl
      linarith only [hinner_le, hm_mul, hmp, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    have hM3 : M ^ ((3 : ℝ) / 2) ≤ 3 := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hM_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hrt : √M ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hM_le]⟩
      nlinarith only [hM_pos, hM_le, hrt]
    have hsqrt_le : √(M ^ 3 + ((1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (1 : ℝ))) *
        (I / ((m₀ : ℝ) * Real.log n))) ≤ 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have h1 : M ^ 3 ≤ 8 := by nlinarith only [pow_le_pow_left₀ hM_pos.le hM_le 3]
      have hcoef : (1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (1 : ℝ)) ≤ 1 := by
        norm_num; linarith only [hM_le]
      linarith only [h1, show ((1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (1 : ℝ))) *
        (I / ((m₀ : ℝ) * Real.log n)) ≤ 1 by nlinarith only [hcoef, hfrac, hM_pos]]
    have hcoef_le : 4 * (1 + (1 : ℝ)) * M ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2) ≤
        512 := by
      have hM2 : M ^ 2 ≤ 4 := by nlinarith only [hM_gt, hM_le]
      norm_num; linarith only [hM2]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef_le (add_le_add hM3 hsqrt_le) (by positivity) (by positivity))
      hlogn_pos.le).trans (by nlinarith only [hlogn_pos])
  have hS2_le : S₂ ≤ 4096 := by
    have hlogM : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hM_pos
    have hM1_eq : M - 1 = (t : ℝ)⁻¹ ^ 4 := by dsimp [M]; ring
    have h4M : 3 * Real.log M + 4 * M * (M - 1) * I ≤ 3 + 56 * (t : ℝ) ^ 8 := by
      have hp_t : (p : ℝ) = (t : ℝ) ^ 12 := by simp [p]
      have h1 : 4 * M * (M - 1) * I ≤ 4 * 2 * (t : ℝ)⁻¹ ^ 4 * (7 * (t : ℝ) ^ 12) :=
        mul_le_mul (by rw [hM1_eq]; gcongr) (by rw [← hp_t]; exact hinner_le)
          (by positivity) (by positivity)
      have h2 : 4 * 2 * (t : ℝ)⁻¹ ^ 4 * (7 * (t : ℝ) ^ 12) = 56 * (t : ℝ) ^ 8 := by
        field_simp [ht_pos.ne']; ring
      linarith only [hlogM, hM_le, h1, h2]
    have hcoef_le : M ^ 2 * (M - 1) ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2) ≤
        64 * (t : ℝ)⁻¹ ^ 8 := by
      rw [hM1_eq, show (1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 16 by norm_num]
      have hM2 : M ^ 2 ≤ 4 := by nlinarith only [hM_gt, hM_le]
      calc M ^ 2 * ((t : ℝ)⁻¹ ^ 4) ^ 2 / (1 / 16)
          ≤ 4 * ((t : ℝ)⁻¹ ^ 4) ^ 2 / (1 / 16) := by gcongr
        _ = 64 * (t : ℝ)⁻¹ ^ 8 := by ring
    have hpar_le : 1 + 2 * (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / M *
        (3 * Real.log M + 4 * M * (M - 1) * I) ≤ 3 + 28 * (t : ℝ) ^ 8 := by
      have hfac : 2 * (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / M ≤ 1 / 2 := by
        norm_num; exact div_le_self (by norm_num) hM_gt.le
      linarith only [mul_le_mul hfac h4M (by positivity) (by norm_num)]
    have hpar_nn : 0 ≤ 1 + 2 * (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / M *
        (3 * Real.log M + 4 * M * (M - 1) * I) := by positivity
    calc S₂ ≤ (64 * (t : ℝ)⁻¹ ^ 8) * (3 + 28 * (t : ℝ) ^ 8) :=
          mul_le_mul hcoef_le hpar_le hpar_nn (by positivity)
      _ = 192 * (t : ℝ)⁻¹ ^ 8 + 1792 := by field_simp [ht_pos.ne']; ring
      _ ≤ 4096 := by
          have : (t : ℝ)⁻¹ ^ 8 ≤ 1 := by
            rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [ht_r]))
          linarith only [this]
  have hS1_nn : 0 ≤ S₁ := by dsimp [S₁]; positivity
  have hS_max : max S₁ S₂ + 1 ≤ 4100 * Real.log (n : ℝ) := by
    have hS2' : S₂ ≤ 410 * Real.log (n : ℝ) := by linarith only [hS2_le, hlogn_ge]
    rcases max_cases S₁ S₂ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
      linarith only [hS1_le, hS2', hlogn_ge]
  let d : ℝ := √(M * (max S₁ S₂ + 1))
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hmax_nn : 0 ≤ max S₁ S₂ + 1 := add_nonneg (le_max_of_le_left hS1_nn) zero_le_one
  have hd_sq_eq : d ^ 2 = M * (max S₁ S₂ + 1) := Real.sq_sqrt (mul_nonneg hM_pos.le hmax_nn)
  have hd_sq_le : d ^ 2 ≤ (t : ℝ) ^ 4 / 1000 := by
    have hlogt : Real.log (n : ℝ) ≤ 26 * (t : ℝ) := by
      have h1 : Real.log (n : ℝ) = Real.log 3 + 12 * Real.log (t : ℝ) := by
        dsimp [n]; rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by norm_num) (by positivity),
          Real.log_pow]; push_cast; rfl
      have h3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have ht1 : Real.log (t : ℝ) ≤ (t : ℝ) :=
        (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith only [ht_pos])
      linarith only [h1, h3, ht1, ht_r]
    have hd_t : d ^ 2 ≤ 213200 * (t : ℝ) := calc
      d ^ 2 = M * (max S₁ S₂ + 1) := hd_sq_eq
      _ ≤ 2 * (4100 * Real.log (n : ℝ)) := mul_le_mul hM_le hS_max hmax_nn (by norm_num)
      _ ≤ 2 * (4100 * (26 * (t : ℝ))) := by gcongr
      _ = 213200 * (t : ℝ) := by ring
    have ht3 : 213200000 ≤ (t : ℝ) ^ 3 :=
      (by norm_num : (213200000 : ℝ) ≤ 1000 ^ 3).trans (pow_le_pow_left₀ (by norm_num) ht_r 3)
    exact hd_t.trans (by
      nlinarith only [ht3, ht_pos, show (t : ℝ) ^ 4 = (t : ℝ) * (t : ℝ) ^ 3 by ring])
  let μ : Fin 3 → EuclideanSpace ℝ (Fin p) := ![0, d • e₀, (-d) • e₀]
  have hDelta : max S₁ S₂ + 1 ≤ centroidSepSq μ Sigma := by
    have hdiv : max S₁ S₂ + 1 ≤ d ^ 2 / M :=
      (le_div_iff₀ hM_pos).mpr (by rw [mul_comm]; exact hd_sq_eq.ge)
    have hpair : ∀ k l : Fin 3, k ≠ l →
        d ^ 2 / M ≤ ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ k - μ l)‖ ^ 2 := by
      intro k l hkl
      have hk_norm : ∃ sa : ℝ, 0 < sa ∧ sa ≤ M ∧ Sigma k = sa • 1 := by
        fin_cases k
        · exact ⟨1, zero_lt_one, hM_gt.le, by simp [Sigma]⟩
        · exact ⟨1, zero_lt_one, hM_gt.le, by simp [Sigma]⟩
        · exact ⟨M, hM_pos, le_rfl, by simp [Sigma]⟩
      rcases hk_norm with ⟨sa, hsa_pos, hsa_le, hSk⟩
      have hd_2d : d ^ 2 ≤ (2 * d) ^ 2 := by
        rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg d) (by norm_num)
      have hdiff : ∃ c : ℝ, d ^ 2 ≤ c ^ 2 ∧ μ k - μ l = c • e₀ := by
        fin_cases k <;> fin_cases l <;> dsimp only at hkl ⊢
        · exact absurd rfl hkl
        · exact ⟨-d, by rw [neg_sq], by simp [μ, neg_smul]⟩
        · exact ⟨d, le_rfl, by simp [μ]⟩
        · exact ⟨d, le_rfl, by simp [μ]⟩
        · exact absurd rfl hkl
        · exact ⟨2 * d, hd_2d, by simp [μ, neg_smul, two_mul, add_smul]⟩
        · exact ⟨-d, by rw [neg_sq], by simp [μ]⟩
        · exact ⟨-(2 * d), by rw [neg_sq]; exact hd_2d, by
            simp [μ, neg_smul, two_mul, add_smul]; abel⟩
        · exact absurd rfl hkl
      rcases hdiff with ⟨c, hc_sq, hdiff_eq⟩
      rw [hSk, hdiff_eq, norm_sq_inv_sqrt_smul_one_single_ec hp hsa_pos c,
        div_le_div_iff₀ hM_pos hsa_pos]
      exact mul_le_mul hc_sq hsa_le hsa_pos.le (sq_nonneg c)
    rw [centroidSepSq_def, dite_eq_left (by norm_num : (2 : ℕ) ≤ 3)]
    exact hdiv.trans (Finset.le_inf' _ _ fun q hq ↦ hpair q.1 q.2 (Finset.mem_filter.mp hq).2)
  have hm_ge : 4 * (1 + (1 : ℝ)) ^ 2 / (1 : ℝ) ^ 2 ≤ minHarmonicClusterSize z := by
    rw [hm_eq]
    have h16 : (16 : ℝ) ≤ (m₀ : ℝ) := by
      dsimp [m₀]; push_cast
      exact (by norm_num : (16 : ℝ) ≤ 1000 ^ 12).trans (pow_le_pow_left₀ (by norm_num) ht_r 12)
    linarith only [h16, show (4 * (1 + (1 : ℝ)) ^ 2 / (1 : ℝ) ^ 2 : ℝ) = 16 by norm_num]
  exact ⟨d, hd_nn, hd_sq_le, hm_ge,
    by rw [hm_eq]
       exact (le_max_left S₁ S₂).trans ((le_add_of_nonneg_right zero_le_one).trans hDelta),
    (le_max_right S₁ S₂).trans ((le_add_of_nonneg_right zero_le_one).trans hDelta)⟩

private lemma small_M_abs_prob {C : ℝ} {t : ℕ} (ht_ge : 1000 ≤ t) (ht_C : 1000 * max C 0 ≤ (t : ℝ))
    {d : ℝ} (hd_nn : 0 ≤ d) (hd_sq : d ^ 2 ≤ (t : ℝ) ^ 4 / 1000) :
    let m₀ : ℕ := t ^ 12
    let p : ℕ := t ^ 12
    let n : ℕ := 3 * t ^ 12
    let z : Fin n → Fin 3 := smallMZ m₀
    let M : ℝ := 1 + (t : ℝ)⁻¹ ^ 4
    let Sigma : Fin 3 → Matrix (Fin p) (Fin p) ℝ := ![1, 1, M • 1]
    let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, pow12_pos ht_ge⟩ 1
    let μ : Fin 3 → EuclideanSpace ℝ (Fin p) := ![0, d • e₀, (-d) • e₀]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      iIndepFun Z P ∧ (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) ∧
      P.real {ω | ∀ k l' l : Fin 3, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
        (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l).det) -
        (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l' -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l').det) -
        (2 / ((clusterFiber z l).card : ℝ)) *
          |withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j| ≥
        ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
          centerSepResidual z μ Sigma l' l} ≤ 1 / 100 ∧
      P.real {ω | ∀ k l' l : Fin 3, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
        (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l).det) -
        (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l' -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l').det) -
        (2 / ((clusterFiber z l).card : ℝ)) *
          |withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j| ≥
        ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
          centerSepResidual z μ Sigma l' l} < 1 - C * (3 : ℝ) ^ 3 * (n : ℝ) ^ (-1 : ℝ) := by
  intro m₀ p n z M Sigma e₀ μ
  have ht_r : (1000 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have ht_pos : (0 : ℝ) < t := by linarith only [ht_r]
  have hm₀_pos : 0 < m₀ := pow12_pos ht_ge
  have hp : 0 < p := hm₀_pos
  have hM_gt : 1 < M := lt_add_of_pos_right 1 (by positivity)
  have hM_eq : covRatioOpNorm Sigma = M := covRatioOpNorm_three_scale_ec hp hM_gt.le
  let Ω := Fin n → Fin p → ℝ
  let P : Measure Ω := Measure.pi fun _ ↦ Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ WithLp.toLp 2 (ω i)
  obtain ⟨hindep, hZ, _⟩ := exists_pi_product_stdGaussian p n
  change iIndepFun Z P at hindep
  change ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P at hZ
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let j₀ : Fin n := ⟨m₀, pow12_lt_mul3 ht_ge⟩
  have hm₀2 : m₀ < 2 * m₀ := by omega
  have hj₀_val : z j₀ = 1 := by
    dsimp [z, j₀]; rw [smallMZ_apply, ite_eq_right (lt_irrefl _), ite_eq_left hm₀2]
  have hj₀_not0 : j₀ ∉ clusterFiber z 0 := by rw [mem_clusterFiber_iff, hj₀_val]; decide
  have hj₀_mem1 : j₀ ∈ clusterFiber z 1 := by rw [mem_clusterFiber_iff, hj₀_val]
  let B₁ := {ω : Ω | 8 * (t : ℝ) ^ 6 < |‖Z j₀ ω‖ ^ 2 - (p : ℝ)|}
  let B₂ := {ω : Ω | 8 * (t : ℝ) ^ 12 + 24 < |(∑ b ∈ clusterFiber z 0, ‖Z b ω‖ ^ 2) -
    ((clusterFiber z 0).card : ℝ) * (p : ℝ)|}
  let B₃ := {ω : Ω | 6 < |⟪clusterSampleMean (clusterFiber z 0) Z ω, Z j₀ ω⟫|}
  let B₄ := {ω : Ω | 10 < |⟪clusterSampleMean (clusterFiber z 1) Z ω, Z j₀ ω⟫ -
    ((clusterFiber z 1).card : ℝ)⁻¹ * (p : ℝ)|}
  let B₅ := {ω : Ω | 6 < ‖clusterSampleMean (clusterFiber z 0) Z ω‖}
  let B₆ := {ω : Ω | 5 < |⟪e₀, Z j₀ ω⟫|}
  have hexp12 : Real.exp (-12 : ℝ) ≤ 1 / 4096 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h12 : (4096 : ℝ) ≤ Real.exp 12 := calc
      (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h2 12
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith only [h12])
  have hop1 : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ = 1 := by
    rw [← one_smul ℝ (1 : Matrix (Fin p) (Fin p) ℝ), l2_opNorm_smul_one_ec hp,
      abs_of_pos zero_lt_one]
  have hB₁ : P.real B₁ ≤ 2 * Real.exp (-12) := by
    have hq := measureReal_abs_sum_inner_sub_trace_gt_le hindep hZ
      (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef
      Matrix.isHermitian_one {j₀} (by norm_num : (0 : ℝ) ≤ 12)
    simp only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, mul_one,
      Matrix.trace_one, Fintype.card_fin, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
      one_mul, real_inner_self_eq_norm_sq, hop1] at hq
    refine (measureReal_mono fun ω hω ↦ ?_).trans hq
    simp only [B₁, Set.mem_ofPred_eq] at hω ⊢
    have hrt : √((p : ℝ) * 12) ≤ (7 / 2 : ℝ) * (t : ℝ) ^ 6 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by simp [p]; nlinarith only [pow_nonneg ht_pos.le 6]⟩
    have h24 : (24 : ℝ) ≤ (t : ℝ) ^ 6 :=
      (by norm_num : (24 : ℝ) ≤ 1000 ^ 6).trans (pow_le_pow_left₀ (by norm_num) ht_r 6)
    linarith only [hω, hrt, h24]
  have hB₂ : P.real B₂ ≤ 2 * Real.exp (-12) := by
    have hq := measureReal_abs_sum_inner_sub_trace_gt_le hindep hZ
      (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef
      Matrix.isHermitian_one (clusterFiber z 0) (by norm_num : (0 : ℝ) ≤ 12)
    simp only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, mul_one,
      Matrix.trace_one, Fintype.card_fin, real_inner_self_eq_norm_sq, hop1] at hq
    refine (measureReal_mono fun ω hω ↦ ?_).trans hq
    simp only [B₂, Set.mem_ofPred_eq] at hω ⊢
    rw [card_clusterFiber_smallMZ 0] at hω ⊢
    have hrt : √((m₀ : ℝ) * (p : ℝ) * 12) ≤ 4 * (t : ℝ) ^ 12 := Real.sqrt_le_iff.mpr
      ⟨by positivity, by simp [m₀, p]; nlinarith only [pow_nonneg ht_pos.le 12]⟩
    linarith only [hω, hrt]
  have hm1 : (1000 : ℝ) ^ 12 ≤ (m₀ : ℝ) := by
    dsimp [m₀]; push_cast; exact pow_le_pow_left₀ (by norm_num) ht_r 12
  have hB₃ : P.real B₃ ≤ 2 * Real.exp (-12) := by
    have hq := measureReal_abs_inner_clusterSampleMean_gt_le_of_notMem hindep hZ
      (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef
      1 hj₀_not0 (by norm_num : (0 : ℝ) ≤ 12)
    simp only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.transpose_one,
      mul_one, Matrix.trace_one, Fintype.card_fin, hop1] at hq
    refine (measureReal_mono fun ω hω ↦ ?_).trans hq
    simp only [B₃, Set.mem_ofPred_eq] at hω ⊢
    have hrt1 : √(2 * (((clusterFiber z 0).card : ℝ)⁻¹ * (p : ℝ)) * 12) ≤ 5 := by
      rw [card_clusterFiber_smallMZ 0, show (m₀ : ℝ) = (p : ℝ) from rfl,
        inv_mul_cancel₀ (by positivity)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hrt2 : √(((clusterFiber z 0).card : ℝ)⁻¹) * 1 * 12 ≤ 1 := by
      rw [card_clusterFiber_smallMZ 0, mul_one]
      have hsq : √((m₀ : ℝ)⁻¹) ≤ 1 / 12 := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith only [hm1]
      linarith only [hsq]
    linarith only [hω, hrt1, hrt2]
  have hB₄ : P.real B₄ ≤ 4 * Real.exp (-12) := by
    have hq := measureReal_abs_inner_clusterSampleMean_sub_trace_gt_le_of_mem hindep hZ
      (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef
      Matrix.isHermitian_one hj₀_mem1 (by norm_num : (0 : ℝ) ≤ 12)
    simp only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, mul_one,
      Matrix.trace_one, Fintype.card_fin, hop1] at hq
    refine (measureReal_mono fun ω hω ↦ ?_).trans hq
    simp only [B₄, Set.mem_ofPred_eq] at hω ⊢
    have hrt_p : 2 * √((p : ℝ) * 12) + 24 ≤ 4 * (m₀ : ℝ) := by
      have : √((p : ℝ) * 12) ≤ (m₀ : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [show (m₀ : ℝ) = (p : ℝ) from rfl]
        nlinarith only [hm1, show (m₀ : ℝ) = (p : ℝ) from rfl]⟩
      linarith only [this, hm1]
    have hpart1 : ((clusterFiber z 1).card : ℝ)⁻¹ * (2 * √((p : ℝ) * 12) + 2 * 1 * 12) ≤ 4 := by
      rw [card_clusterFiber_smallMZ 1, inv_mul_le_iff₀ (by positivity)]; linarith only [hrt_p]
    have hrt2 : √(2 * (((clusterFiber z 1).card : ℝ)⁻¹ * (p : ℝ)) * 12) ≤ 5 := by
      rw [card_clusterFiber_smallMZ 1, show (m₀ : ℝ) = (p : ℝ) from rfl,
        inv_mul_cancel₀ (by positivity)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hrt3 : √(((clusterFiber z 1).card : ℝ)⁻¹) * 1 * 12 ≤ 1 := by
      rw [card_clusterFiber_smallMZ 1, mul_one]
      have hsq : √((m₀ : ℝ)⁻¹) ≤ 1 / 12 := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith only [hm1]
      linarith only [hsq]
    linarith only [hω, hpart1, hrt2, hrt3]
  have hB₅ : P.real B₅ ≤ Real.exp (-12) := by
    have hq := measureReal_norm_clusterSampleMean_gt_le hindep hZ
      (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef
      (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef
      (clusterFiber z 0) (by norm_num : (0 : ℝ) ≤ 12)
    simp only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, mul_one,
      Matrix.trace_one, Fintype.card_fin] at hq
    have hid : (((clusterFiber z 0).card : ℝ)⁻¹ * (p : ℝ)) = 1 := by
      rw [card_clusterFiber_smallMZ 0, show (m₀ : ℝ) = (p : ℝ) from rfl,
        inv_mul_cancel₀ (by positivity)]
    rw [hid, Real.sqrt_one, mul_one] at hq
    have henv : gaussianQuadEnvelope 12 ≤ 6 :=
      (gaussianQuadEnvelope_le_one_add_sqrt_two_mul (by norm_num : (0 : ℝ) ≤ 12)).trans
        (by have : √(2 * (12 : ℝ)) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            linarith only [this])
    exact (measureReal_mono fun ω hω ↦ henv.trans_lt hω).trans hq
  have hB₆ : P.real B₆ ≤ 2 * Real.exp (-12) := by
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hsub : HasSubgaussianMGF (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪e₀, x⟫) (‖e₀‖₊ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
      rw [← multivariateGaussian_zero_one]
      refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
      · change s ∈ integrableExpSet (fun x ↦ ⟪e₀, x⟫) (multivariateGaussian 0 1)
        rw [integrableExpSet_inner_multivariateGaussian]; trivial
      · rw [mgf_inner_multivariateGaussian 0 e₀ (Matrix.PosDef.one).posSemidef s,
          inner_zero_right, mul_zero, zero_add, Matrix.toLpLin_one, LinearMap.id_apply,
          real_inner_self_eq_norm_sq]
        push_cast; ring_nf; exact le_rfl
    have hq : P.real {ω | √(2 * 1 ^ 2 * 12) < |⟪e₀, Z j₀ ω⟫|} ≤ 2 * Real.exp (-12) := by
      have hq' := (((hZ j₀).map_eq ▸ hsub.hasTwoSidedSubGammaMGF).of_map
        (hZ j₀).aemeasurable).measureReal_abs_gt_quantile_le (by norm_num : (0 : ℝ) ≤ 12)
      dsimp only [Function.comp_def] at hq'
      rw [NNReal.coe_pow, coe_nnNorm, he₀_norm, NNReal.coe_zero, zero_mul, add_zero] at hq'
      exact hq'
    refine (measureReal_mono fun ω hω ↦ ?_).trans hq
    simp only [B₆, Set.mem_ofPred_eq] at hω ⊢
    have : √(2 * 1 ^ 2 * 12) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith only [hω, this]
  let Good : Set Ω := {ω | ∀ k l' l : Fin 3, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
    (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
        (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l -
          gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l).det) -
    (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
        (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l' -
          gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l').det) -
    (2 / ((clusterFiber z l).card : ℝ)) *
      |withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j| ≥
    ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
        ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
      (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
      centerSepResidual z μ Sigma l' l}
  have hsub_union : Good ⊆ B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ (B₅ ∪ B₆)))) := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, not_or, B₁, B₂, B₃, B₄, B₅, B₆, Set.mem_ofPred_eq, not_lt] at hnot
    dsimp only [z, m₀, p, j₀] at hnot
    rw [card_clusterFiber_smallMZ 0, card_clusterFiber_smallMZ 1] at hnot
    have hgmm : gmmSample z μ Sigma Z ω =
        fun i ↦ μ (z i) + (CFC.sqrt (Sigma (z i))).toEuclideanLin (Z i ω) :=
      funext fun i ↦ gmmSample_apply z μ Sigma Z ω i
    refine abs_value_small_M_fail_on_event ht_ge hd_nn hd_sq (fun i ↦ Z i ω) hnot.1
      hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2.1 hnot.2.2.2.2.2
      fun k l' l h1 h2 h3 j hj ↦ ?_
    have hω' := hω k l' l h1 h2 h3 j hj
    rw [hgmm] at hω'
    simpa only [z, m₀, p, μ, Sigma, M, e₀] using hω'
  have hprob_le : P.real Good ≤ 1 / 100 := calc
    P.real Good ≤ P.real (B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ (B₅ ∪ B₆))))) :=
      measureReal_mono hsub_union (measure_ne_top P _)
    _ ≤ P.real B₁ + (P.real B₂ + (P.real B₃ + (P.real B₄ + (P.real B₅ + P.real B₆)))) :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
        (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add le_rfl
          ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))))))))
    _ ≤ 13 * Real.exp (-12) := by linarith only [hB₁, hB₂, hB₃, hB₄, hB₅, hB₆]
    _ ≤ 13 * (1 / 4096) := mul_le_mul_of_nonneg_left hexp12 (by norm_num)
    _ ≤ 1 / 100 := by norm_num
  have hlt_bound : (1 / 100 : ℝ) < 1 - C * (3 : ℝ) ^ 3 * (n : ℝ) ^ (-1 : ℝ) := by
    have hn_ge_C : 3000 * max C 0 ≤ (n : ℝ) := by
      have ht_le_t12 : (t : ℝ) ≤ (t : ℝ) ^ 12 := le_self_pow₀ (by linarith only [ht_r]) (by omega)
      dsimp [n]; push_cast; linarith only [ht_C, ht_le_t12]
    have hn_eq : (n : ℝ) ^ (-1 : ℝ) = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
    have h1 : C * (3 : ℝ) ^ 3 * (n : ℝ)⁻¹ ≤ max C 0 * 27 * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith only [le_max_left C 0]) (by positivity)
    have h2 : max C 0 * 27 * (n : ℝ)⁻¹ ≤ 1 / 100 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast (by omega : 0 < n))]
      linarith only [hn_ge_C, le_max_right C 0]
    linarith only [show C * (3 : ℝ) ^ 3 * (n : ℝ) ^ (-1 : ℝ) ≤ 1 / 100 by
      rw [hn_eq]; linarith only [h1, h2]]
  exact ⟨Ω, inferInstance, P, Z, hindep, hZ, hprob_le, lt_of_le_of_lt hprob_le hlt_bound⟩

/-- **Small-`M` (`M → 1⁺`) counterexample for literal `lem:sepa1` with `|...|`**: for any
`C : ℝ` and `0 < ε`, there exists a 3-cluster GMM (`p = m₀ = t¹²`, `n = 3 t¹²`,
`Σ = ![1, 1, (1 + t⁻⁴) • 1]`, `1 < M < 1 + ε`, `δ = 1`, `4 (1 + δ)^2 / δ^2 ≤ m`) satisfying both
SNR separation displays of `MAIN.tex` lines 1220–1227, where the literal `-(2 / n_l) |...|`
event over mutually distinct `(k, l, l')` has probability at most `1 / 100` (strictly below
`1 - C K^3 n^{-δ}`). -/
theorem errata_lem_sepa1_small_M_abs_value_counterexample (C ε : ℝ) (hε : 0 < ε) :
    ∃ (p n K : ℕ) (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
      (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (delta beta eta : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      0 < p ∧ 2 ≤ n ∧ 2 ≤ K ∧ (∀ k, (Sigma k).PosDef) ∧
      1 < covRatioOpNorm Sigma ∧ covRatioOpNorm Sigma < 1 + ε ∧
      0 < delta ∧ delta ≤ 1 ∧ 0 < beta ∧ beta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z ∧
      4 * (1 + delta) * (covRatioOpNorm Sigma) ^ 2 / ((1 - beta) ^ 2 * eta ^ 2) *
          ((covRatioOpNorm Sigma) ^ ((3 : ℝ) / 2) +
            √((covRatioOpNorm Sigma) ^ 3 +
              ((1 - beta) ^ 2 * covRatioOpNorm Sigma / (1 + delta)) *
                (((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                  4 * Real.log ((n : ℝ) * K)) /
                  (minHarmonicClusterSize z * Real.log n)))) * Real.log n ≤
          centroidSepSq μ Sigma ∧
      (covRatioOpNorm Sigma) ^ 2 * (covRatioOpNorm Sigma - 1) ^ 2 /
          ((1 - beta) ^ 2 * (1 - eta) ^ 2) *
          (1 + 2 * (1 - beta) * (1 - eta) / covRatioOpNorm Sigma *
            (3 * Real.log (covRatioOpNorm Sigma) +
              4 * covRatioOpNorm Sigma * (covRatioOpNorm Sigma - 1) *
                ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                  4 * Real.log ((n : ℝ) * K)))) ≤ centroidSepSq μ Sigma ∧
      iIndepFun Z P ∧ (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) ∧
      P.real {ω | ∀ k l' l : Fin K, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
        (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l).det) -
        (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l' -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l').det) -
        (2 / ((clusterFiber z l).card : ℝ)) *
          |withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j| ≥
        (beta / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
          centerSepResidual z μ Sigma l' l} ≤ 1 / 100 ∧
      P.real {ω | ∀ k l' l : Fin K, k ≠ l → l' ≠ l → k ≠ l' → ∀ j ∈ clusterFiber z l',
        (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l).det) -
        (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin
            (sampleMean (clusterFiber z) (gmmSample z μ Sigma Z ω) l' -
              gmmSample z μ Sigma Z ω j)‖ ^ 2 + Real.log (Sigma l').det) -
        (2 / ((clusterFiber z l).card : ℝ)) *
          |withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j| ≥
        (beta / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
          centerSepResidual z μ Sigma l' l} < 1 - C * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
  let T := max 1000 (max (Nat.ceil ε⁻¹ + 1) (Nat.ceil (1000 * max C 0) + 1))
  obtain ⟨t, ht_ge, ht_eps, ht_C⟩ :
      ∃ t : ℕ, 1000 ≤ t ∧ ε⁻¹ < (t : ℝ) ∧ 1000 * max C 0 ≤ (t : ℝ) :=
    ⟨T, le_max_left _ _,
      (Nat.le_ceil ε⁻¹).trans_lt (by
        exact_mod_cast (Nat.lt_of_succ_le (le_trans (le_max_left _ _) (le_max_right 1000 _)) :
          Nat.ceil ε⁻¹ < T)),
      (Nat.le_ceil (1000 * max C 0)).trans (by
        exact_mod_cast (le_trans (Nat.le_add_right _ 1)
          (le_trans (le_max_right _ _) (le_max_right 1000 _)) :
          Nat.ceil (1000 * max C 0) ≤ T))⟩
  have ht_r : (1000 : ℝ) ≤ t := by exact_mod_cast ht_ge
  have ht_pos : (0 : ℝ) < t := by linarith only [ht_r]
  have hp : 0 < t ^ 12 := pow12_pos ht_ge
  let M : ℝ := 1 + (t : ℝ)⁻¹ ^ 4
  have hM_gt : 1 < M := lt_add_of_pos_right 1 (by positivity)
  have hM_pos : 0 < M := by linarith only [hM_gt]
  have hM_lt_eps : M < 1 + ε := by
    have hinv_eps : (t : ℝ)⁻¹ < ε := (inv_lt_comm₀ ht_pos hε).mpr ht_eps
    have h1 : (t : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [ht_r])
    have hpow4 : (t : ℝ)⁻¹ ^ 4 ≤ (t : ℝ)⁻¹ := calc
      (t : ℝ)⁻¹ ^ 4 = (t : ℝ)⁻¹ * (t : ℝ)⁻¹ ^ 3 := by ring
      _ ≤ (t : ℝ)⁻¹ * 1 ^ 3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h1 3) (by positivity)
      _ = (t : ℝ)⁻¹ := by ring
    linarith only [hinv_eps, hpow4, show M = 1 + (t : ℝ)⁻¹ ^ 4 from rfl]
  let Sigma : Fin 3 → Matrix (Fin (t ^ 12)) (Fin (t ^ 12)) ℝ := ![1, 1, M • 1]
  have hM_eq : covRatioOpNorm Sigma = M := covRatioOpNorm_three_scale_ec hp hM_gt.le
  obtain ⟨d, hd_nn, hd_sq, hm_ge, hS1, hS2⟩ := small_M_abs_snr ht_ge
  obtain ⟨Ω, _, P, Z, hindep, hZ, hle, hlt⟩ := small_M_abs_prob ht_ge ht_C hd_nn hd_sq
  let e₀ : EuclideanSpace ℝ (Fin (t ^ 12)) := EuclideanSpace.single ⟨0, hp⟩ 1
  refine ⟨t ^ 12, 3 * t ^ 12, 3, smallMZ (t ^ 12), ![0, d • e₀, (-d) • e₀], Sigma, 1, 1 / 2,
    1 / 2, Ω, inferInstance, P, Z, hp, by have := hp; omega, by norm_num,
    fun k ↦ by fin_cases k <;> first | exact Matrix.PosDef.one | exact smul_one_posDef_ec hM_pos,
    hM_eq.symm ▸ hM_gt, hM_eq.symm ▸ hM_lt_eps, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hm_ge, ?_, ?_, hindep, hZ, hle, ?_⟩
  · simpa only [hM_eq, Nat.cast_ofNat] using hS1
  · simpa only [hM_eq, Nat.cast_ofNat] using hS2
  · simpa only [neg_div, Nat.cast_ofNat] using hlt

end SmallMAbsValueCounterexample

end Papers.arxiv_2209_15097

end
