module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleixo Sanchez, Alistair Stewart, Fatemeh
   Shirazi, "Bridging Sapling: Private Cross-Chain Transfers", arXiv:2204.10611,
   https://arxiv.org/abs/2204.10611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2204_10611.MarginalBounds
public import Papers.arxiv_2204_10611.SplittingProtocol

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_10611.BinaryRandomSplit

/-!
# Bayesian Inference Security Bounds (Theorem 5.4)

Formalizes Section 5.4 and Theorem 5.4 (`main.tex:937-957`) of Aleixo Sanchez, Alistair Stewart,
and Fatemeh Shirazi, *Bridging Sapling: Private Cross-Chain Transfers* (`arXiv:2204.10611`),
building the exact discrete Bayesian posterior via `Cslib.Probability.PMF.posteriorDist`.

## Main definitions

- `Papers.arxiv_2204_10611.marginalPiecePMF`: marginal distribution of the piece size `V`
  observed by a uniformly chosen vault.
- `Papers.arxiv_2204_10611.posteriorT`: Bayesian posterior distribution `Pr[T = t | V = v]`
  constructed via `Cslib.Probability.PMF.posteriorDist`.

## Main results

- `Papers.arxiv_2204_10611.marginalPiecePMF_toReal_eq_marginalExpX_div`: exact identity
  `Pr[V = pieceValue j] = E[X_j] / k`.
- `Papers.arxiv_2204_10611.posteriorT_toReal_pieceValue`: exact Bayes-rule ratio identity
  `Pr[T = t | V = pieceValue j] = Pr[T = t] * (E[X_j | T = t] / E[X_j])`.
- `Papers.arxiv_2204_10611.inference_security_theorem`: Theorem 5.4 (`main.tex:941-950`),
  bounding the posterior-to-prior ratio in all three regimes (`V = 2^(j - 1)`, `V = 0`, and
  `V = 2^m` with `t ≥ 2^(m + 1)`).
- `Papers.arxiv_2204_10611.inference_bound_two_pow_j_add_one_counterexample`: refutation of
  the literal `V = 2^(j + 1)` exponent typo in `main.tex:941,943` at `k = 8, h = 5, j = 2, t = 31`.
- `Papers.arxiv_2204_10611.inference_security_nonvacuity`: unconditional non-degenerate
  witness (`k = 16, h = 12`) inhabiting all regimes of Theorem 5.4 simultaneously.
-/

public section

namespace Papers.arxiv_2204_10611

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Marginal Vault Piece Distribution and Bayesian Posterior -/

/-- Marginal distribution of the piece size `V` observed by a uniformly chosen vault. -/
@[nolint defsWithUnderscore]
noncomputable def marginalPiecePMF (r h : ℕ) (hh : 0 < h) : PMF ℕ :=
  (priorPMF h hh).bind (vaultPiecePMF r h)

/-- Exact marginal probability formula (`main.tex:956`): `Pr[V = pieceValue j] = E[X_j] / k`. -/
theorem marginalPiecePMF_toReal_eq_marginalExpX_div (r h : ℕ) (hh : 0 < h) (j : ℕ) :
    (marginalPiecePMF r h hh (pieceValue j)).toReal = marginalExpX r h hh j / (2 ^ r : ℝ) := by
  unfold marginalPiecePMF
  rw [marginalExpX_eq_sum, PMF.bind_apply, tsum_eq_sum (s := Finset.Ico 1 (2 ^ h))]
  · have hfin : ∀ t ∈ Finset.Ico 1 (2 ^ h),
        priorPMF h hh t * vaultPiecePMF r h t (pieceValue j) ≠ ⊤ := fun t _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [ENNReal.toReal_sum hfin, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ENNReal.toReal_mul, vaultPiecePMF_toReal_eq_condExpX_div, mul_div_assoc]
  · intro t ht
    rw [Finset.mem_Ico] at ht
    rw [priorPMF_apply_of_not_mem hh ht, zero_mul]

/-- Support characterization for `pieceValue j` in `marginalPiecePMF` via `marginalExpX > 0`. -/
theorem pieceValue_mem_support_marginalPiecePMF_iff (r h : ℕ) (hh : 0 < h) (j : ℕ) :
    pieceValue j ∈ (marginalPiecePMF r h hh).support ↔ 0 < marginalExpX r h hh j := by
  rw [PMF.mem_support_iff]
  have hne_top : marginalPiecePMF r h hh (pieceValue j) ≠ ⊤ := PMF.apply_ne_top _ _
  constructor
  · intro hne
    have hpos : 0 < (marginalPiecePMF r h hh (pieceValue j)).toReal :=
      ENNReal.toReal_pos hne hne_top
    rw [marginalPiecePMF_toReal_eq_marginalExpX_div] at hpos
    have h2r : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    exact (div_pos_iff_of_pos_right h2r).mp hpos
  · intro hpos heq
    have hzero : (marginalPiecePMF r h hh (pieceValue j)).toReal = 0 := by
      rw [heq]
      simp
    rw [marginalPiecePMF_toReal_eq_marginalExpX_div] at hzero
    have h2r : (2 ^ r : ℝ) ≠ 0 := by positivity
    have := (div_eq_zero_iff.mp hzero).resolve_right h2r
    linarith

/-- Bayesian posterior distribution `Pr[T = t | V = v]` given that a randomly chosen vault
observed piece size `v`, defined directly via `Cslib.Probability.PMF.posteriorDist`. -/
@[nolint defsWithUnderscore]
noncomputable def posteriorT (r h v : ℕ) (hh : 0 < h)
    (hv : v ∈ (marginalPiecePMF r h hh).support) : PMF ℕ :=
  posteriorDist (priorPMF h hh) (vaultPiecePMF r h) v hv

/-- Bayes-rule ratio identity (`main.tex:954-956`): for any `j`,
`Pr[T = t | V = pieceValue j] = Pr[T = t] * (E[X_j | T = t] / E[X_j])`. -/
theorem posteriorT_toReal_pieceValue (r h j t : ℕ) (hh : 0 < h)
    (hv : pieceValue j ∈ (marginalPiecePMF r h hh).support) :
    (posteriorT r h (pieceValue j) hh hv t).toReal =
      (priorPMF h hh t).toReal * (condExpX r h t j / marginalExpX r h hh j) := by
  have hv_bind : pieceValue j ∈ ((priorPMF h hh).bind (vaultPiecePMF r h)).support := hv
  have hpost : posteriorT r h (pieceValue j) hh hv t =
      (priorPMF h hh t * vaultPiecePMF r h t (pieceValue j)) /
        marginalPiecePMF r h hh (pieceValue j) := by
    unfold posteriorT
    rw [show posteriorDist (priorPMF h hh) (vaultPiecePMF r h) (pieceValue j) hv t =
        posteriorDist (priorPMF h hh) (vaultPiecePMF r h) (pieceValue j) hv_bind t from rfl]
    rw [posteriorDist_apply, bind_pair_apply]
    rfl
  rw [hpost, ENNReal.toReal_div, ENNReal.toReal_mul, vaultPiecePMF_toReal_eq_condExpX_div,
    marginalPiecePMF_toReal_eq_marginalExpX_div]
  have h2r : (2 ^ r : ℝ) ≠ 0 := by positivity
  field_simp

/-- Convenience wrapper for `posteriorT_toReal_pieceValue` when `v` is written as an explicit
piece value `v = pieceValue j` (avoiding dependent rewriting of the support witness `hv`). -/
theorem posteriorT_toReal_eq_of_pieceValue {r h v j t : ℕ} {hh : 0 < h}
    (hv_eq : v = pieceValue j) (hv : v ∈ (marginalPiecePMF r h hh).support) :
    (posteriorT r h v hh hv t).toReal =
      (priorPMF h hh t).toReal * (condExpX r h t j / marginalExpX r h hh j) := by
  subst hv_eq
  exact posteriorT_toReal_pieceValue r h j t hh hv

/-! ### Theorem 5.4 (`main.tex:941-950`) -/

/-- Auxiliary inequality: `3 * (2^r - 2 * r) ≥ 2 * r` for all `r ≥ 3`. -/
private theorem three_mul_two_pow_sub_two_r_ge {r : ℕ} (hr3 : 3 ≤ r) :
    2 * (r : ℝ) ≤ 3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) := by
  have hnat : 8 * r ≤ 3 * 2 ^ r := by
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 3 := ⟨r - 3, by omega⟩
    induction t with
    | zero => norm_num
    | succ t ih =>
      have h8 : 8 ≤ 2 ^ (t + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ (t + 1 + 3) = 2 * 2 ^ (t + 3) := by
        have : t + 1 + 3 = (t + 3) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      omega
  have hreal : 8 * (r : ℝ) ≤ 3 * (2 ^ r : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Theorem 5.4, Part 1** (`main.tex:941-945`, with piece size `V = 2^(j - 1)` matching
`main.tex:901`): for any `1 ≤ j ≤ m + 1` and `t` with `Pr[T = t | V = 2^(j - 1)] > 0` and either
`1 ≤ j < m + 1` or `t < 2^(m + 1)`,
`Pr[T = t | V = 2^(j - 1)] ≤ Pr[T = t] * 3h / min(k/2, max(m + 1 - j, log₂ k))`. -/
theorem posterior_bound_pow_two {r h j t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (hj1 : 1 ≤ j) (hj_le : j ≤ maxExp r h + 1)
    (hv : 2 ^ (j - 1) ∈ (marginalPiecePMF r h (by omega)).support)
    (hpos : 0 < (posteriorT r h (2 ^ (j - 1)) (by omega) hv t).toReal)
    (hcase : j < maxExp r h + 1 ∨ t < 2 ^ (maxExp r h + 1)) :
    (posteriorT r h (2 ^ (j - 1)) (by omega) hv t).toReal ≤
      (priorPMF h (by omega) t).toReal *
        (3 * (h : ℝ) / ((min (2 ^ (r - 1)) (max (maxExp r h + 1 - j) r) : ℕ) : ℝ)) := by
  have hhpos : 0 < h := by omega
  have hpv : 2 ^ (j - 1) = pieceValue j := (pieceValue_pos hj1).symm
  have hpost_eq := posteriorT_toReal_eq_of_pieceValue (hh := hhpos) hpv hv (t := t)
  rw [hpost_eq] at hpos ⊢
  -- Extract `1 ≤ t < 2^h` from `hpos > 0`.
  have ht_mem : 1 ≤ t ∧ t < 2 ^ h := by
    by_contra hnot
    have h0 : (priorPMF h hhpos t).toReal = 0 := by
      rw [priorPMF_apply_of_not_mem hhpos hnot]
      simp
    rw [h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hv' : pieceValue j ∈ (marginalPiecePMF r h hhpos).support := hpv ▸ hv
  have hmarg_pos : 0 < marginalExpX r h hhpos j :=
    (pieceValue_mem_support_marginalPiecePMF_iff r h hhpos j).mp hv'
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhpos
  have hdenom_pos : (0 : ℝ) < ((min (2 ^ (r - 1)) (max (maxExp r h + 1 - j) r) : ℕ) : ℝ) := by
    have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    have h2 : 1 ≤ max (maxExp r h + 1 - j) r := le_trans hr (Nat.le_max_right _ _)
    have h3 : 1 ≤ min (2 ^ (r - 1)) (max (maxExp r h + 1 - j) r) := le_min h1 h2
    exact_mod_cast h3
  rw [div_le_div_iff₀ hmarg_pos hdenom_pos]
  by_cases hj_small : j ≤ maxExp r h - 2 ^ (r - 1)
  · -- Regime 1: `1 ≤ j ≤ m - k/2`
    have hub := conditional_ub_nonmax hr hh hm ht_mem.1 ht_mem.2 hj1 hcase
    have hlb := marginal_lb_small hr hh hm hj1 hj_small
    have hmin_le : ((min (2 ^ (r - 1)) (max (maxExp r h + 1 - j) r) : ℕ) : ℝ) ≤
        (2 ^ (r - 1) : ℝ) := by exact_mod_cast Nat.min_le_left _ _
    have h2r : (2 ^ r : ℝ) = 2 * (2 ^ (r - 1) : ℝ) := by
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp [pow_succ, mul_comm]
    have hmul_lb : (2 ^ (r - 1) : ℝ) / 2 ≤ (h : ℝ) * marginalExpX r h hhpos j := by
      have h1 : (2 ^ r : ℝ) / 4 ≤ (h : ℝ) * marginalExpX r h hhpos j := by
        have := mul_le_mul_of_nonneg_left hlb hh_pos.le
        have heq : (h : ℝ) * ((2 ^ r : ℝ) / (4 * (h : ℝ))) = (2 ^ r : ℝ) / 4 := by field_simp
        linarith
      linarith
    calc condExpX r h t j * ((min (2 ^ (r - 1)) (max (maxExp r h + 1 - j) r) : ℕ) : ℝ)
        ≤ (3 / 2) * (2 ^ (r - 1) : ℝ) :=
          mul_le_mul hub hmin_le (by positivity) (by norm_num)
      _ = 3 * ((2 ^ (r - 1) : ℝ) / 2) := by ring
      _ ≤ 3 * ((h : ℝ) * marginalExpX r h hhpos j) := by linarith
      _ = 3 * (h : ℝ) * marginalExpX r h hhpos j := by ring
  · by_cases hj_mid : j < maxExp r h + 1
    · -- Regime 2: `m - k/2 < j < m + 1`
      have hub := conditional_ub_nonmax hr hh hm ht_mem.1 ht_mem.2 hj1 (Or.inl hj_mid)
      have hlb := marginal_lb_mid hr hh hm hj1 (not_le.mp hj_small) hj_mid
      have hmin_le : ((min (2 ^ (r - 1)) (max (maxExp r h + 1 - j) r) : ℕ) : ℝ) ≤
          ((max (maxExp r h + 1 - j) r : ℕ) : ℝ) := by exact_mod_cast Nat.min_le_right _ _
      have hmul_lb : ((max (maxExp r h + 1 - j) r : ℕ) : ℝ) / 2 ≤
          (h : ℝ) * marginalExpX r h hhpos j := by
        have := mul_le_mul_of_nonneg_left hlb hh_pos.le
        have heq : (h : ℝ) * (((max (maxExp r h + 1 - j) r : ℕ) : ℝ) / (2 * (h : ℝ))) =
            ((max (maxExp r h + 1 - j) r : ℕ) : ℝ) / 2 := by field_simp
        linarith
      calc condExpX r h t j * ((min (2 ^ (r - 1)) (max (maxExp r h + 1 - j) r) : ℕ) : ℝ)
          ≤ (3 / 2) * ((max (maxExp r h + 1 - j) r : ℕ) : ℝ) :=
            mul_le_mul hub hmin_le (by positivity) (by norm_num)
        _ = 3 * (((max (maxExp r h + 1 - j) r : ℕ) : ℝ) / 2) := by ring
        _ ≤ 3 * ((h : ℝ) * marginalExpX r h hhpos j) := by linarith
        _ = 3 * (h : ℝ) * marginalExpX r h hhpos j := by ring
    · -- Regime 3: `j = m + 1` and `t < 2^(m + 1)`
      have hj_eq : j = maxExp r h + 1 := by omega
      have ht_small : t < 2 ^ (maxExp r h + 1) := hcase.resolve_left hj_mid
      subst hj_eq
      have hsub0 : maxExp r h + 1 - (maxExp r h + 1) = 0 := Nat.sub_self _
      rw [hsub0, Nat.max_eq_right (Nat.zero_le r)]
      have hub := conditional_ub_max_small hr hh hm ht_mem.1 ht_mem.2 ht_small
      by_cases hr3 : 3 ≤ r
      · have hlb := marginal_lb_max hr hh hm
        have h3ge := three_mul_two_pow_sub_two_r_ge hr3
        have hlb_r : (r : ℝ) / (2 * (h : ℝ)) ≤ marginalExpX r h hhpos (maxExp r h + 1) := by
          have : (r : ℝ) / (2 * (h : ℝ)) ≤
              3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / (4 * (h : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          exact this.trans hlb
        have hmin_le : ((min (2 ^ (r - 1)) r : ℕ) : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast Nat.min_le_right _ _
        have hmul_lb : (r : ℝ) / 2 ≤ (h : ℝ) * marginalExpX r h hhpos (maxExp r h + 1) := by
          have := mul_le_mul_of_nonneg_left hlb_r hh_pos.le
          have heq : (h : ℝ) * ((r : ℝ) / (2 * (h : ℝ))) = (r : ℝ) / 2 := by field_simp
          linarith
        calc condExpX r h t (maxExp r h + 1) * ((min (2 ^ (r - 1)) r : ℕ) : ℝ)
            ≤ 1 * (r : ℝ) := mul_le_mul hub hmin_le (by positivity) (by norm_num)
          _ ≤ 3 * ((r : ℝ) / 2) := by linarith
          _ ≤ 3 * ((h : ℝ) * marginalExpX r h hhpos (maxExp r h + 1)) := by linarith
          _ = 3 * (h : ℝ) * marginalExpX r h hhpos (maxExp r h + 1) := by ring
      · have hr12 : r = 1 ∨ r = 2 := by omega
        rcases hr12 with rfl | rfl
        · -- For `r = 1`, `maxExp 1 h = h`, so `t < 2^m`, making `condExpX = 0` (`hpos` absurd).
          have hm_eq : maxExp 1 h = h := by rw [maxExp_eq]; omega
          have hcond0 : condExpX 1 h t (maxExp 1 h + 1) = 0 := by
            have hub0 := conditional_ub_max hr hh hm ht_mem.1 ht_mem.2
            have hdiv0 : t / 2 ^ maxExp 1 h = 0 :=
              Nat.div_eq_of_lt (by simpa [hm_eq] using ht_mem.2)
            rw [hdiv0, Nat.cast_zero] at hub0
            exact le_antisymm hub0 (condExpX_nonneg _ _ _ _)
          rw [hcond0, zero_div, mul_zero] at hpos
          exact False.elim (lt_irrefl 0 hpos)
        · -- For `r = 2`, `E[X_{m+1} | T = t] ≤ 1` and `E[X_{m+1}] ≥ 2 / (3h)`.
          have hlb2 := marginal_lb_max_r2 hh
          have hmin2 : ((min (2 ^ (2 - 1)) 2 : ℕ) : ℝ) = 2 := by norm_num
          rw [hmin2]
          have hmul_lb : (2 : ℝ) / 3 ≤ (h : ℝ) * marginalExpX 2 h hhpos (maxExp 2 h + 1) := by
            have := mul_le_mul_of_nonneg_left hlb2 hh_pos.le
            have heq : (h : ℝ) * ((2 : ℝ) / (3 * (h : ℝ))) = 2 / 3 := by field_simp
            linarith
          linarith

/-- **Theorem 5.4, Part 2** (`main.tex:946-947`): for `V = 0`,
`Pr[T = t | V = 0] ≤ 8 * Pr[T = t]`. -/
theorem posterior_bound_zero {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (hv : 0 ∈ (marginalPiecePMF r h (by omega)).support) (t : ℕ) :
    (posteriorT r h 0 (by omega) hv t).toReal ≤ 8 * (priorPMF h (by omega) t).toReal := by
  have hhpos : 0 < h := by omega
  rw [posteriorT_toReal_eq_of_pieceValue (hh := hhpos) pieceValue_zero.symm hv]
  have hprior_nonneg : 0 ≤ (priorPMF h hhpos t).toReal := ENNReal.toReal_nonneg
  have hub := conditional_ub_zero r h t
  have hlb := marginal_lb_zero hr hh hm
  have hmarg_pos : 0 < marginalExpX r h hhpos 0 := by
    have h2r : (0 : ℝ) < (2 ^ r : ℝ) / 8 := by positivity
    linarith
  have hratio : condExpX r h t 0 / marginalExpX r h hhpos 0 ≤ 8 := by
    rw [div_le_iff₀ hmarg_pos]
    linarith
  calc (priorPMF h hhpos t).toReal * (condExpX r h t 0 / marginalExpX r h hhpos 0)
      ≤ (priorPMF h hhpos t).toReal * 8 := mul_le_mul_of_nonneg_left hratio hprior_nonneg
    _ = 8 * (priorPMF h hhpos t).toReal := mul_comm _ _

/-- **Theorem 5.4, Part 3** (`main.tex:948-949`): for `V = 2^m` and `2^(m + 1) ≤ t < 2^h`,
`Pr[T = t | V = 2^m] ≤ Pr[T = t] * (4h * ⌊t / 2^m⌋) / (3 * (k - 2 * log₂ k))`. -/
theorem posterior_bound_max_large {r h t : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h)
    (ht_lo : 2 ^ (maxExp r h + 1) ≤ t) (hth : t < 2 ^ h)
    (hv : 2 ^ maxExp r h ∈ (marginalPiecePMF r h (by omega)).support) :
    (posteriorT r h (2 ^ maxExp r h) (by omega) hv t).toReal ≤
      (priorPMF h (by omega) t).toReal *
        (4 * (h : ℝ) * ((t / 2 ^ maxExp r h : ℕ) : ℝ) /
          (3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)))) := by
  have hhpos : 0 < h := by omega
  have ht1 : 1 ≤ t := by have := Nat.one_le_two_pow (n := maxExp r h + 1); omega
  have hr3 : 3 ≤ r := (split_case2_bounds hr hh hm ht_lo hth).1
  have hpv : 2 ^ maxExp r h = pieceValue (maxExp r h + 1) := by
    rw [pieceValue_pos (by omega), Nat.add_sub_cancel]
  rw [posteriorT_toReal_eq_of_pieceValue (hh := hhpos) hpv hv]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hub := conditional_ub_max hr hh hm ht1 hth
  have hlb := marginal_lb_max hr hh hm
  have h3ge := three_mul_two_pow_sub_two_r_ge hr3
  have hden_pos : (0 : ℝ) < 3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhpos
  have hmarg_pos : 0 < marginalExpX r h hhpos (maxExp r h + 1) := by
    have : 0 < 3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / (4 * (h : ℝ)) := by positivity
    linarith
  rw [div_le_div_iff₀ hmarg_pos hden_pos]
  have hmul_lb : 3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) ≤
      4 * (h : ℝ) * marginalExpX r h hhpos (maxExp r h + 1) := by
    have := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ 4 * (h : ℝ))
    have heq : 4 * (h : ℝ) * (3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) / (4 * (h : ℝ))) =
        3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)) := by field_simp
    linarith
  have hdiv_nonneg : (0 : ℝ) ≤ ((t / 2 ^ maxExp r h : ℕ) : ℝ) := by positivity
  calc condExpX r h t (maxExp r h + 1) * (3 * ((2 ^ r : ℝ) - 2 * (r : ℝ)))
      ≤ ((t / 2 ^ maxExp r h : ℕ) : ℝ) *
          (4 * (h : ℝ) * marginalExpX r h hhpos (maxExp r h + 1)) :=
        mul_le_mul hub hmul_lb hden_pos.le hdiv_nonneg
    _ = 4 * (h : ℝ) * ((t / 2 ^ maxExp r h : ℕ) : ℝ) *
          marginalExpX r h hhpos (maxExp r h + 1) := by ring

/-- **Theorem 5.4** (`main.tex:941-950`): combined Bayesian inference bounds for all three
vault-observation regimes (`V = 2^(j - 1)`, `V = 0`, and `V = 2^m` with `t ≥ 2^(m + 1)`). -/
theorem inference_security_theorem {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h) :
    (∀ j t, 1 ≤ j → j ≤ maxExp r h + 1 →
        ∀ hv : 2 ^ (j - 1) ∈ (marginalPiecePMF r h (by omega)).support,
        0 < (posteriorT r h (2 ^ (j - 1)) (by omega) hv t).toReal →
        (j < maxExp r h + 1 ∨ t < 2 ^ (maxExp r h + 1)) →
        (posteriorT r h (2 ^ (j - 1)) (by omega) hv t).toReal ≤
          (priorPMF h (by omega) t).toReal *
            (3 * (h : ℝ) / ((min (2 ^ (r - 1)) (max (maxExp r h + 1 - j) r) : ℕ) : ℝ))) ∧
      (∀ (hv : 0 ∈ (marginalPiecePMF r h (by omega)).support) (t : ℕ),
        (posteriorT r h 0 (by omega) hv t).toReal ≤ 8 * (priorPMF h (by omega) t).toReal) ∧
      (∀ t, 2 ^ (maxExp r h + 1) ≤ t → t < 2 ^ h →
        ∀ hv : 2 ^ maxExp r h ∈ (marginalPiecePMF r h (by omega)).support,
        (posteriorT r h (2 ^ maxExp r h) (by omega) hv t).toReal ≤
          (priorPMF h (by omega) t).toReal *
            (4 * (h : ℝ) * ((t / 2 ^ maxExp r h : ℕ) : ℝ) /
              (3 * ((2 ^ r : ℝ) - 2 * (r : ℝ))))) :=
  ⟨fun _ _ hj1 hj2 hv hpos hcase ↦ posterior_bound_pow_two hr hh hm hj1 hj2 hv hpos hcase,
    fun hv t ↦ posterior_bound_zero hr hh hm hv t,
    fun _ ht_lo hth hv ↦ posterior_bound_max_large hr hh hm ht_lo hth hv⟩

/-! ### Compiled-Source Note Counterexample (`main.tex:941,943`) -/

/-- Counterexample refuting the literal `V = 2^(j + 1)` exponent typo in Theorem 5.4
(`main.tex:941,943`): for `k = 8` (`r = 3`), `h = 5` (`m = 3`), `j = 2` (`1 ≤ j < m + 1`), and
`t = 31`, `V = 2^(j + 1) = 8 = 2^m` has positive posterior probability at `t = 31` while
`Pr[T = 31 | V = 2^(2 + 1)] > Pr[T = 31] * 3h / min(k/2, max(m + 1 - j, log₂ k))`
(`= 5 * Pr[T = 31]`). -/
theorem inference_bound_two_pow_j_add_one_counterexample :
    ∃ hv : 2 ^ (2 + 1) ∈ (marginalPiecePMF 3 5 (by omega)).support,
      0 < (posteriorT 3 5 (2 ^ (2 + 1)) (by omega) hv 31).toReal ∧
      (priorPMF 5 (by omega) 31).toReal *
          (3 * (5 : ℝ) / ((min (2 ^ (3 - 1)) (max (maxExp 3 5 + 1 - 2) 3) : ℕ) : ℝ)) <
        (posteriorT 3 5 (2 ^ (2 + 1)) (by omega) hv 31).toReal := by
  have hm3 : maxExp 3 5 = 3 := by rw [maxExp_eq]
  have hpv4 : 2 ^ (2 + 1) = pieceValue 4 := by
    rw [pieceValue_pos (by omega)]
  have hmarg_pos : 0 < marginalExpX 3 5 (by omega) 4 := by
    have hlb := marginal_lb_max (r := 3) (h := 5) (by omega) (by omega) (by omega)
    rw [hm3] at hlb
    norm_num at hlb
    linarith
  have hv : 2 ^ (2 + 1) ∈ (marginalPiecePMF 3 5 (by omega)).support := by
    rw [hpv4, pieceValue_mem_support_marginalPiecePMF_iff]
    exact hmarg_pos
  -- Step 1: Compute `condExpX 3 5 31 4 = 3`.
  have hcond31 : condExpX 3 5 31 4 = 3 := by
    rw [condExpX_pos_eq (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)]
    have hge16 : 2 ^ (maxExp 3 5 + 1) ≤ 31 := by rw [hm3]; norm_num
    rcases split_case2_eq hge16 with ⟨hd, _, hs, hb⟩
    rw [hm3] at hd hs hb ⊢
    have hd2 : splitFixed 3 5 31 = 2 := by rw [hd]; norm_num
    have hs0 : splitShift 3 5 31 = 0 := by rw [hs]; norm_num
    have hb15 : splitBound 3 5 31 = 15 := by rw [hb]; norm_num
    rw [hd2, hs0, hb15]
    simp only [↓reduceIte, Nat.reduceSub, Nat.zero_le, Nat.sub_zero]
    have hbit := binary_random_split_top_bit_eq (c := 3) (a := 7) (by norm_num)
    norm_num at hbit
    rw [hbit]
    norm_num
  -- Step 2: Upper bound `marginalExpX 3 5 _ 4 < 3 / 5`.
  have hmarg_lt : marginalExpX 3 5 (by omega) 4 < 3 / 5 := by
    rw [marginalExpX_eq_avg_shells]
    have hsum_top : ∑ a ∈ Finset.range 8, bitOneProb (8 + a) 3 < 29 / 10 := by
      have hterm : ∀ a ∈ Finset.range 8,
          bitOneProb (8 + a) 3 = ((a : ℝ) + 1) / (9 + (a : ℝ)) := by
        intro a ha
        have halt : a < 2 ^ 3 := by simpa using Finset.mem_range.mp ha
        have h := binary_random_split_top_bit_eq (c := 3) halt
        have h8 : (2 ^ 3 : ℕ) = 8 := by norm_num
        rw [h8] at h
        rw [h]
        ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    -- Shells n = 0, 1, 2 have `t < 8`, so `condExpX 3 5 t 4 = 0`.
    have hshell_zero : ∀ n < 3, shellExpX 3 5 n 4 = 0 := by
      intro n hn
      rw [shellExpX_eq_avg]
      have hpt : ∀ a ∈ Finset.range (2 ^ n), condExpX 3 5 (2 ^ n + a) 4 = 0 := by
        intro a ha
        have halt : a < 2 ^ n := Finset.mem_range.mp ha
        have ht1 : 1 ≤ 2 ^ n + a := by have := Nat.one_le_two_pow (n := n); omega
        have hlt8 : 2 ^ n + a < 8 := by
          have : 2 ^ n ≤ 4 := by
            calc 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 4 := by norm_num
          omega
        have hub := conditional_ub_max (r := 3) (h := 5) (t := 2 ^ n + a)
          (by omega) (by omega) (by omega) ht1 (by omega)
        rw [hm3] at hub
        have hdiv0 : (2 ^ n + a) / 2 ^ 3 = 0 := Nat.div_eq_of_lt hlt8
        rw [hdiv0, Nat.cast_zero] at hub
        exact le_antisymm hub (condExpX_nonneg _ _ _ _)
      rw [Finset.sum_congr rfl hpt, Finset.sum_const_zero, mul_zero]
    -- Shell n = 3 (`t = 8 + a`, `a < 8`): `condExpX = 2 * bitOneProb (8 + a) 3`.
    have hshell3 : shellExpX 3 5 3 4 =
        (1 / 4 : ℝ) * ∑ a ∈ Finset.range 8, bitOneProb (8 + a) 3 := by
      rw [shellExpX_eq_avg]
      have hpt : ∀ a ∈ Finset.range 8, condExpX 3 5 (8 + a) 4 = 2 * bitOneProb (8 + a) 3 := by
        intro a ha
        have halt : a < 8 := Finset.mem_range.mp ha
        rw [condExpX_pos_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hlt16 : 8 + a < 2 ^ (maxExp 3 5 + 1) := by rw [hm3]; omega
        rcases split_case1_eq hlt16 with ⟨hd, _, hs, hb⟩
        have hlog : Nat.log 2 (8 + a) = 3 := le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by omega)))
          ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega))
        rw [hd, hs, hb, hlog, hm3]
        simp
      have h23 : (2 ^ 3 : ℕ) = 8 := by norm_num
      rw [h23, Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      norm_num
      ring
    -- Shell n = 4 (`t = 16 + a`, `a < 16`): `d = 1` for `a < 8` and `d = 2` for `8 ≤ a < 16`.
    have hshell4 : shellExpX 3 5 4 4 =
        3 / 2 + (1 / 4 : ℝ) * ∑ a ∈ Finset.range 8, bitOneProb (8 + a) 3 := by
      rw [shellExpX_eq_avg]
      have h24 : (2 ^ 4 : ℕ) = 16 := by norm_num
      rw [h24]
      have hsplit : ∑ a ∈ Finset.range 16, condExpX 3 5 (16 + a) 4 =
          (∑ a ∈ Finset.range 8, condExpX 3 5 (16 + a) 4) +
            ∑ a ∈ Finset.range 8, condExpX 3 5 (16 + (8 + a)) 4 := by
        have := Finset.sum_range_add (fun a ↦ condExpX 3 5 (16 + a) 4) 8 8
        simpa using this
      have hpt1 : ∀ a ∈ Finset.range 8,
          condExpX 3 5 (16 + a) 4 = 1 + 2 * bitOneProb (8 + a) 3 := by
        intro a ha
        have halt : a < 8 := Finset.mem_range.mp ha
        rw [condExpX_pos_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hge : 2 ^ (maxExp 3 5 + 1) ≤ 16 + a := by rw [hm3]; omega
        rcases split_case2_eq hge with ⟨hd, _, hs, hb⟩
        rw [hm3] at hd hs hb ⊢
        have hdiv : (16 + a) / 2 ^ 3 = 2 := by omega
        rw [hdiv] at hd hs hb
        have hd1 : splitFixed 3 5 (16 + a) = 1 := by rw [hd]
        have hs0 : splitShift 3 5 (16 + a) = 0 := by rw [hs]; norm_num
        have hb_eq : splitBound 3 5 (16 + a) = 8 + a := by
          rw [hb]
          have : (2 ^ 3 - (2 - 1)) / 2 = 3 := by norm_num
          rw [this]
          omega
        rw [hd1, hs0, hb_eq]
        simp
      have hpt2 : ∀ a ∈ Finset.range 8,
          condExpX 3 5 (16 + (8 + a)) 4 = 2 + 2 * bitOneProb (8 + a) 3 := by
        intro a ha
        have halt : a < 8 := Finset.mem_range.mp ha
        rw [condExpX_pos_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hge : 2 ^ (maxExp 3 5 + 1) ≤ 16 + (8 + a) := by rw [hm3]; omega
        rcases split_case2_eq hge with ⟨hd, _, hs, hb⟩
        rw [hm3] at hd hs hb ⊢
        have hdiv : (16 + (8 + a)) / 2 ^ 3 = 3 := by omega
        rw [hdiv] at hd hs hb
        have hd2 : splitFixed 3 5 (16 + (8 + a)) = 2 := by rw [hd]
        have hs0 : splitShift 3 5 (16 + (8 + a)) = 0 := by rw [hs]; norm_num
        have hb_eq : splitBound 3 5 (16 + (8 + a)) = 8 + a := by
          rw [hb]
          have : (2 ^ 3 - (3 - 1)) / 2 = 3 := by norm_num
          rw [this]
          omega
        rw [hd2, hs0, hb_eq]
        simp
      rw [hsplit, Finset.sum_congr rfl hpt1, Finset.sum_congr rfl hpt2,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_range, ← Finset.mul_sum]
      norm_num
      ring
    have hsum5 : ∑ n ∈ Finset.range 5, shellExpX 3 5 n 4 =
        shellExpX 3 5 3 4 + shellExpX 3 5 4 4 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        hshell_zero 0 (by omega), hshell_zero 1 (by omega), hshell_zero 2 (by omega), zero_add]
    rw [hsum5, hshell3, hshell4]
    linarith
  -- Step 3: Conclude both positivity and violation of the literal `V = 2^(j + 1)` bound.
  have hpost31 := posteriorT_toReal_eq_of_pieceValue (hh := by omega) hpv4 hv (t := 31)
  have hpr : 0 < (priorPMF 5 (by omega) 31).toReal :=
    priorPMF_toReal_pos (by omega) (by omega) (by norm_num)
  refine ⟨hv, ?_, ?_⟩
  · rw [hpost31, hcond31]
    positivity
  · rw [hpost31, hcond31, hm3]
    refine mul_lt_mul_of_pos_left ?_ hpr
    have hrhs : 3 * (5 : ℝ) / ((min (2 ^ (3 - 1)) (max (3 + 1 - 2) 3) : ℕ) : ℝ) = 5 := by
      norm_num
    rw [hrhs, lt_div_iff₀ hmarg_pos]
    linarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness (`k = 16`, `r = 4`, `h = 12`, `m = 9`, matching the
paper's `k = 16` recommendation in `main.tex:866`) inhabiting all hypotheses of Lemmas 5.2–5.3
and all three regimes of Theorem 5.4 simultaneously. -/
theorem inference_security_nonvacuity :
    ∃ (r h : ℕ) (_hr : 1 ≤ r) (_hh : 1 ≤ h) (_hm : 3 ≤ r → 2 ^ (r - 1) + r - 2 ≤ h),
      r = 4 ∧ h = 12 ∧ maxExp r h = 9 ∧
      (∃ (hv_pow : 2 ^ (5 - 1) ∈ (marginalPiecePMF r h (by omega)).support)
         (hv_zero : 0 ∈ (marginalPiecePMF r h (by omega)).support)
         (hv_max : 2 ^ maxExp r h ∈ (marginalPiecePMF r h (by omega)).support),
        0 < (posteriorT r h (2 ^ (5 - 1)) (by omega) hv_pow 100).toReal ∧
        0 < (posteriorT r h 0 (by omega) hv_zero 100).toReal ∧
        2 ^ (maxExp r h + 1) ≤ 2048 ∧ 2048 < 2 ^ h ∧
        0 < (posteriorT r h (2 ^ maxExp r h) (by omega) hv_max 2048).toReal) := by
  have hr : 1 ≤ 4 := by omega
  have hh : 1 ≤ 12 := by omega
  have hm : 3 ≤ 4 → 2 ^ (4 - 1) + 4 - 2 ≤ 12 := by decide
  have hm9 : maxExp 4 12 = 9 := by rw [maxExp_eq]
  -- Show all three piece values lie in the marginal support via Lemma 5.3.
  have hmarg_pow : 0 < marginalExpX 4 12 (by omega) 5 := by
    have hlb := marginal_lb_mid (r := 4) (h := 12) (j := 5) hr hh hm (by omega)
      (by rw [hm9]; norm_num) (by rw [hm9]; norm_num)
    rw [hm9] at hlb
    norm_num at hlb
    linarith
  have hmarg_zero : 0 < marginalExpX 4 12 (by omega) 0 := by
    have hlb := marginal_lb_zero hr hh hm
    norm_num at hlb
    linarith
  have hmarg_max : 0 < marginalExpX 4 12 (by omega) (maxExp 4 12 + 1) := by
    have hlb := marginal_lb_max hr hh hm
    norm_num at hlb
    linarith
  have hpv5 : 2 ^ (5 - 1) = pieceValue 5 := (pieceValue_pos (by omega)).symm
  have hpv0 : 0 = pieceValue 0 := pieceValue_zero.symm
  have hpvm : 2 ^ maxExp 4 12 = pieceValue (maxExp 4 12 + 1) := by
    rw [pieceValue_pos (by omega), Nat.add_sub_cancel]
  have hv_pow : 2 ^ (5 - 1) ∈ (marginalPiecePMF 4 12 (by omega)).support := by
    rw [hpv5, pieceValue_mem_support_marginalPiecePMF_iff]
    exact hmarg_pow
  have hv_zero : 0 ∈ (marginalPiecePMF 4 12 (by omega)).support := by
    have h0 : pieceValue 0 ∈ (marginalPiecePMF 4 12 (by omega)).support :=
      (pieceValue_mem_support_marginalPiecePMF_iff 4 12 (by omega) 0).mpr hmarg_zero
    rwa [pieceValue_zero] at h0
  have hv_max : 2 ^ maxExp 4 12 ∈ (marginalPiecePMF 4 12 (by omega)).support := by
    rw [hpvm, pieceValue_mem_support_marginalPiecePMF_iff]
    exact hmarg_max
  refine ⟨4, 12, hr, hh, hm, rfl, rfl, hm9, hv_pow, hv_zero, hv_max, ?_, ?_, ?_, ?_, ?_⟩
  · -- Positive posterior at `V = 2^4 = 16`, `t = 100`.
    rw [posteriorT_toReal_eq_of_pieceValue (hh := by omega) hpv5 hv_pow]
    have hpr : 0 < (priorPMF 12 (by omega) 100).toReal :=
      priorPMF_toReal_pos (by omega) (by omega) (by norm_num)
    have hcond : 0 < condExpX 4 12 100 5 := by
      rw [condExpX_pos_eq hr hh hm (by omega) (by norm_num) (by omega)]
      have hlt : 100 < 2 ^ (maxExp 4 12 + 1) := by rw [hm9]; norm_num
      rcases split_case1_eq hlt with ⟨hd, _, hs, hb⟩
      have hlog : Nat.log 2 100 = 6 := le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by norm_num)))
        ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by norm_num))
      rw [hd, hs, hb, hlog, hm9]
      have hs0 : 6 + 1 - 2 ^ (4 - 1) = 0 := by norm_num
      rw [hs0]
      simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, Nat.reduceSub, Nat.zero_le,
        Nat.sub_zero, pow_zero, Nat.div_one]
      have hbit := (binary_random_split_lower_bit (c := 6) (a := 36) (j := 4)
        (by norm_num) (by norm_num)).1
      have h100 : (2 ^ 6 + 36 : ℕ) = 100 := by norm_num
      rw [h100] at hbit
      linarith
    positivity
  · -- Positive posterior at `V = 0`, `t = 100`.
    rw [posteriorT_toReal_eq_of_pieceValue (hh := by omega) hpv0 hv_zero]
    have hpr : 0 < (priorPMF 12 (by omega) 100).toReal :=
      priorPMF_toReal_pos (by omega) (by omega) (by norm_num)
    have hcond : 0 < condExpX 4 12 100 0 := by
      have hlb := condExpX_zero_case1_ge (r := 4) (h := 12) (t := 100)
        hr hh hm (by omega) (by norm_num) (by rw [hm9]; norm_num)
      norm_num at hlb
      linarith
    positivity
  · rw [hm9]; norm_num
  · norm_num
  · -- Positive posterior at `V = 2^9 = 512`, `t = 2048`.
    rw [posteriorT_toReal_eq_of_pieceValue (hh := by omega) hpvm hv_max]
    have hpr : 0 < (priorPMF 12 (by omega) 2048).toReal :=
      priorPMF_toReal_pos (by omega) (by omega) (by norm_num)
    have hcond : 0 < condExpX 4 12 2048 (maxExp 4 12 + 1) := by
      rw [condExpX_pos_eq hr hh hm (by omega) (by norm_num) (by omega)]
      have hge : 2 ^ (maxExp 4 12 + 1) ≤ 2048 := by rw [hm9]; norm_num
      have hd : splitFixed 4 12 2048 = 3 := by
        rw [(split_case2_eq hge).1, hm9]; norm_num
      simp only [↓reduceIte, hd, Nat.add_sub_cancel]
      have hnonneg : 0 ≤ if splitShift 4 12 2048 ≤ maxExp 4 12 then
          2 * bitOneProb (splitBound 4 12 2048) (maxExp 4 12 - splitShift 4 12 2048)
        else 0 := by
        split_ifs
        · exact mul_nonneg (by norm_num) (bitOneProb_nonneg _ _)
        · rfl
      norm_num
      linarith
    positivity

end Papers.arxiv_2204_10611

end
