module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang
   Hong, "No-regret learning for repeated non-cooperative games with lossy bandits",
   arXiv:2205.06968 (v1), https://arxiv.org/abs/2205.06968. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Subcritical and Critical Harmonic Recurrence Bounds

This module formalizes the subcritical (`0 < β < 1 / 6`) and critical (`β = 1 / 6`) harmonic
product-sum recurrence bounds used for mean-squared Nash equilibrium convergence rates in repeated
games with lossy bandit feedback, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_06968

open Filter
open scoped Asymptotics

/-! ### Subcritical and Critical Harmonic Recurrence Bounds -/

/-- Harmonic sum lower bound `log (k + 1) ≤ ∑_{t=1}^k 1 / t` for `k ≥ 1`. -/
private lemma log_add_one_le_sum_Icc_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) ≤ ∑ t ∈ Finset.Icc 1 k, (t : ℝ)⁻¹ := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one]
    have hlog : Real.log ((1 : ℝ) + 1) ≤ ((1 : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    have hstep : Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, ← Real.log_div (by positivity) hm_pos.ne']
      have hdiv : ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) = 1 + ((m : ℝ) + 1)⁻¹ := by
        field_simp [hm_pos.ne']
      rw [hdiv]
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((m : ℝ) + 1)⁻¹)
      linarith
    linarith

/-- Harmonic sum upper bound `∑_{t=1}^s 1 / t ≤ 1 + log s` for `s ≥ 1`. -/
private lemma sum_Icc_inv_le_one_add_log {s : ℕ} (hs : 1 ≤ s) :
    ∑ t ∈ Finset.Icc 1 s, (t : ℝ)⁻¹ ≤ 1 + Real.log (s : ℝ) := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : 0 < (m : ℝ) := by positivity
    have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [hcast]
        field_simp [hm1_pos.ne']
        ring
      linarith
    linarith

/-- Tail harmonic sum lower bound `log (k / s) - 1 ≤ ∑_{t=s+1}^k 1 / t` for `1 ≤ s ≤ k`. -/
private lemma log_div_sub_one_le_sum_Icc_inv {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    Real.log ((k : ℝ) / (s : ℝ)) - 1 ≤ ∑ t ∈ Finset.Icc (s + 1) k, (t : ℝ)⁻¹ := by
  have hk1 : 1 ≤ k := hs.trans hsk
  have hsplit : ∑ t ∈ Finset.Icc 1 k, (t : ℝ)⁻¹ =
      (∑ t ∈ Finset.Icc 1 s, (t : ℝ)⁻¹) + ∑ t ∈ Finset.Icc (s + 1) k, (t : ℝ)⁻¹ := by
    have hIco : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := rfl
    have hIco1 : Finset.Icc 1 s = Finset.Ico 1 (s + 1) := rfl
    have hIco2 : Finset.Icc (s + 1) k = Finset.Ico (s + 1) (k + 1) := rfl
    rw [hIco, hIco1, hIco2, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have hlow := log_add_one_le_sum_Icc_inv hk1
  have hhigh := sum_Icc_inv_le_one_add_log hs
  have hs_pos : 0 < (s : ℝ) := by positivity
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log hk_pos (by linarith)
  rw [Real.log_div hk_pos.ne' hs_pos.ne']
  linarith

/-- General exponential-harmonic unrolling of `x_{k+1} ≤ (1 - c / k) x_k + H / k ^ (4 / 3)`
for any `0 < c < 1` and `H ≥ 0`. -/
private lemma harmonic_recurrence_power_sum_bound {x : ℕ → ℝ} (hx : ∀ k ≥ 1, 0 ≤ x k)
    {c H : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hH : 0 ≤ H)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ (1 - c / (k : ℝ)) * x k + H / (k : ℝ) ^ (4 / 3 : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) ≤ (k : ℝ) ^ (-c) * x 1 + H * (k : ℝ) ^ (-(4 / 3 : ℝ)) +
      H * Real.exp c * (k : ℝ) ^ (-c) *
        ∑ s ∈ Finset.Icc 1 (k - 1), (s : ℝ) ^ (c - 4 / 3) := by
  have hexp_unroll : ∀ m ≥ 1,
      x (m + 1) ≤ Real.exp (-c * ∑ t ∈ Finset.Icc 1 m, (t : ℝ)⁻¹) * x 1 +
        H * ((∑ s ∈ Finset.Icc 1 (m - 1),
          Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) m, (t : ℝ)⁻¹) * (s : ℝ) ^ (-(4 / 3 : ℝ))) +
          (m : ℝ) ^ (-(4 / 3 : ℝ))) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hr := hrec 1 le_rfl
      simp only [Nat.cast_one, div_one, Real.one_rpow, Finset.Icc_self, Finset.sum_singleton,
        inv_one, mul_one, Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
        Finset.sum_empty, zero_add] at hr ⊢
      have hexp : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
      have hm1 := mul_le_mul_of_nonneg_right hexp (hx 1 le_rfl)
      linarith
    | succ n hn ih =>
      have hr := hrec (n + 1) (by omega)
      have hn1_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
      have hc_div_lt : c / ((n + 1 : ℕ) : ℝ) < 1 := by
        calc
          c / ((n + 1 : ℕ) : ℝ) ≤ c / 1 := div_le_div_of_nonneg_left hc0.le zero_lt_one hn1_ge
          _ = c := div_one c
          _ < 1 := hc1
      have h1c_nn : 0 ≤ 1 - c / ((n + 1 : ℕ) : ℝ) := sub_nonneg.mpr hc_div_lt.le
      have hexp_step : 1 - c / ((n + 1 : ℕ) : ℝ) ≤ Real.exp (-c * ((n + 1 : ℕ) : ℝ)⁻¹) := by
        have h := Real.add_one_le_exp (-c * ((n + 1 : ℕ) : ℝ)⁻¹)
        have heq : -c * ((n + 1 : ℕ) : ℝ)⁻¹ + 1 = 1 - c / ((n + 1 : ℕ) : ℝ) := by
          rw [div_eq_mul_inv]; ring
        linarith
      have hrhs_ih_nn : 0 ≤ Real.exp (-c * ∑ t ∈ Finset.Icc 1 n, (t : ℝ)⁻¹) * x 1 +
          H * ((∑ s ∈ Finset.Icc 1 (n - 1),
            Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) n, (t : ℝ)⁻¹) *
              (s : ℝ) ^ (-(4 / 3 : ℝ))) + (n : ℝ) ^ (-(4 / 3 : ℝ))) := by
        have hx1 : 0 ≤ x 1 := hx 1 le_rfl
        have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 (n - 1),
            Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) n, (t : ℝ)⁻¹) *
              (s : ℝ) ^ (-(4 / 3 : ℝ)) :=
          Finset.sum_nonneg fun s _ ↦ mul_nonneg (Real.exp_nonneg _)
            (Real.rpow_nonneg (Nat.cast_nonneg s) _)
        have hn_rpow : 0 ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        positivity
      have hcomb : (1 - c / ((n + 1 : ℕ) : ℝ)) * x (n + 1) ≤
          Real.exp (-c * ((n + 1 : ℕ) : ℝ)⁻¹) *
            (Real.exp (-c * ∑ t ∈ Finset.Icc 1 n, (t : ℝ)⁻¹) * x 1 +
              H * ((∑ s ∈ Finset.Icc 1 (n - 1),
                Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) n, (t : ℝ)⁻¹) *
                  (s : ℝ) ^ (-(4 / 3 : ℝ))) + (n : ℝ) ^ (-(4 / 3 : ℝ)))) :=
        (mul_le_mul_of_nonneg_left ih h1c_nn).trans
          (mul_le_mul_of_nonneg_right hexp_step hrhs_ih_nn)
      have hfirst :
          Real.exp (-c * ((n + 1 : ℕ) : ℝ)⁻¹) *
              (Real.exp (-c * ∑ t ∈ Finset.Icc 1 n, (t : ℝ)⁻¹) * x 1) =
            Real.exp (-c * ∑ t ∈ Finset.Icc 1 (n + 1), (t : ℝ)⁻¹) * x 1 := by
        rw [← mul_assoc, ← Real.exp_add, Finset.sum_Icc_succ_top (by omega)]
        congr 2
        ring
      have hsum_merge :
          Real.exp (-c * ((n + 1 : ℕ) : ℝ)⁻¹) *
              ((∑ s ∈ Finset.Icc 1 (n - 1),
                Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) n, (t : ℝ)⁻¹) *
                  (s : ℝ) ^ (-(4 / 3 : ℝ))) + (n : ℝ) ^ (-(4 / 3 : ℝ))) =
            ∑ s ∈ Finset.Icc 1 n,
              Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) (n + 1), (t : ℝ)⁻¹) *
                (s : ℝ) ^ (-(4 / 3 : ℝ)) := by
        have htop_split : ∑ s ∈ Finset.Icc 1 n,
            Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) (n + 1), (t : ℝ)⁻¹) *
              (s : ℝ) ^ (-(4 / 3 : ℝ)) =
          (∑ s ∈ Finset.Icc 1 (n - 1),
            Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) (n + 1), (t : ℝ)⁻¹) *
              (s : ℝ) ^ (-(4 / 3 : ℝ))) +
          Real.exp (-c * ∑ t ∈ Finset.Icc (n + 1) (n + 1), (t : ℝ)⁻¹) *
            (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
          conv_lhs => rw [show n = n - 1 + 1 by omega]
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hn_eq : n - 1 + 1 = n := by omega
          simp only [hn_eq]
        rw [htop_split, Finset.Icc_self, Finset.sum_singleton, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_le : s + 1 ≤ n + 1 := by
          have := (Finset.mem_Icc.mp hs).2
          omega
        rw [← mul_assoc, ← Real.exp_add, Finset.sum_Icc_succ_top hs_le]
        congr 2
        ring
      have hlast_div :
          H / ((n + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) = H * ((n + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
      simp only [Nat.add_sub_cancel]
      calc
        x (n + 1 + 1)
          ≤ (1 - c / ((n + 1 : ℕ) : ℝ)) * x (n + 1) + H / ((n + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) := hr
        _ ≤ Real.exp (-c * ((n + 1 : ℕ) : ℝ)⁻¹) *
              (Real.exp (-c * ∑ t ∈ Finset.Icc 1 n, (t : ℝ)⁻¹) * x 1 +
                H * ((∑ s ∈ Finset.Icc 1 (n - 1),
                  Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) n, (t : ℝ)⁻¹) *
                    (s : ℝ) ^ (-(4 / 3 : ℝ))) + (n : ℝ) ^ (-(4 / 3 : ℝ)))) +
              H * ((n + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) := by
            rw [← hlast_div]
            exact add_le_add_left hcomb _
        _ = Real.exp (-c * ∑ t ∈ Finset.Icc 1 (n + 1), (t : ℝ)⁻¹) * x 1 +
              H * ((∑ s ∈ Finset.Icc 1 n,
                Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) (n + 1), (t : ℝ)⁻¹) *
                  (s : ℝ) ^ (-(4 / 3 : ℝ))) +
                ((n + 1 : ℕ) : ℝ) ^ (-(4 / 3 : ℝ))) := by
            rw [mul_add, hfirst]
            have hH_pull :
                Real.exp (-c * ((n + 1 : ℕ) : ℝ)⁻¹) *
                  (H * ((∑ s ∈ Finset.Icc 1 (n - 1),
                    Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) n, (t : ℝ)⁻¹) *
                      (s : ℝ) ^ (-(4 / 3 : ℝ))) + (n : ℝ) ^ (-(4 / 3 : ℝ)))) =
                H * ∑ s ∈ Finset.Icc 1 n,
                  Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) (n + 1), (t : ℝ)⁻¹) *
                    (s : ℝ) ^ (-(4 / 3 : ℝ)) := by
              rw [← mul_assoc, mul_comm (Real.exp _) H, mul_assoc, hsum_merge]
            rw [hH_pull]
            ring
  have hk_pos : 0 < (k : ℝ) := by positivity
  have h1_bound : Real.exp (-c * ∑ t ∈ Finset.Icc 1 k, (t : ℝ)⁻¹) ≤ (k : ℝ) ^ (-c) := by
    have hlog : Real.log (k : ℝ) ≤ ∑ t ∈ Finset.Icc 1 k, (t : ℝ)⁻¹ :=
      (Real.log_le_log hk_pos (by linarith)).trans (log_add_one_le_sum_Icc_inv hk)
    rw [Real.rpow_def_of_pos hk_pos, mul_comm (Real.log (k : ℝ)) (-c)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsum_bound :
      ∑ s ∈ Finset.Icc 1 (k - 1),
        Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) k, (t : ℝ)⁻¹) * (s : ℝ) ^ (-(4 / 3 : ℝ)) ≤
      Real.exp c * (k : ℝ) ^ (-c) * ∑ s ∈ Finset.Icc 1 (k - 1), (s : ℝ) ^ (c - 4 / 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsk : s ≤ k := by have := (Finset.mem_Icc.mp hs).2; omega
    have hs_pos : 0 < (s : ℝ) := by positivity
    have htail := log_div_sub_one_le_sum_Icc_inv hs1 hsk
    have hexp_le :
        Real.exp (-c * ∑ t ∈ Finset.Icc (s + 1) k, (t : ℝ)⁻¹) ≤
          Real.exp (c + (-c) * Real.log ((k : ℝ) / (s : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_eq :
        Real.exp (c + (-c) * Real.log ((k : ℝ) / (s : ℝ))) * (s : ℝ) ^ (-(4 / 3 : ℝ)) =
          Real.exp c * (k : ℝ) ^ (-c) * (s : ℝ) ^ (c - 4 / 3) := by
      rw [Real.exp_add, mul_comm (-c), ← Real.rpow_def_of_pos (div_pos hk_pos hs_pos),
        Real.div_rpow hk_pos.le hs_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le, neg_neg]
      calc
        Real.exp c * ((k : ℝ) ^ (-c) * (s : ℝ) ^ c) * (s : ℝ) ^ (-(4 / 3 : ℝ))
          = Real.exp c * (k : ℝ) ^ (-c) * ((s : ℝ) ^ c * (s : ℝ) ^ (-(4 / 3 : ℝ))) := by ring
        _ = Real.exp c * (k : ℝ) ^ (-c) * (s : ℝ) ^ (c - 4 / 3) := by
            rw [← Real.rpow_add hs_pos]
            congr 2
    rw [← hexp_eq]
    exact mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hs_pos.le _)
  have hunroll := hexp_unroll k hk
  have hm1 := mul_le_mul_of_nonneg_right h1_bound (hx 1 le_rfl)
  have hm2 := mul_le_mul_of_nonneg_left hsum_bound hH
  linarith

/-- Shift comparison `k ^ (-c) ≤ 2 ^ c * (k + 1) ^ (-c)` for `c ≥ 0` and `k ≥ 1`. -/
private lemma rpow_neg_shift_le {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-c) ≤ (2 : ℝ) ^ c * ((k + 1 : ℕ) : ℝ) ^ (-c) := by
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hk1_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle : ((k + 1 : ℕ) : ℝ) / 2 ≤ (k : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow_le : (((k + 1 : ℕ) : ℝ) / 2) ^ c ≤ (k : ℝ) ^ c :=
    Real.rpow_le_rpow (half_pos hk1_pos).le hle hc
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos (half_pos hk1_pos) c) hpow_le
  rw [Real.rpow_neg hk_pos.le, Real.rpow_neg hk1_pos.le]
  refine hinv.trans_eq ?_
  rw [Real.div_rpow hk1_pos.le zero_le_two, inv_div, div_eq_mul_inv]

/-- Explicit step bound for the subcritical harmonic recurrence (`0 < β < 1 / 6`):
`x (k + 1) ≤ k ^ (-2β) x_1 + H k ^ (-4/3) + H exp(2β) (1 + 1 / (1/3 - 2β)) k ^ (-2β)` for all
`k ≥ 1`. -/
theorem subcritical_harmonic_recurrence_explicit_bound {x : ℕ → ℝ}
    (hx : ∀ k ≥ 1, 0 ≤ x k) {β H : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 6) (hH : 0 ≤ H)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ (1 - 2 * β / (k : ℝ)) * x k + H / (k : ℝ) ^ (4 / 3 : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) ≤ (k : ℝ) ^ (-2 * β) * x 1 + H * (k : ℝ) ^ (-(4 / 3 : ℝ)) +
      H * Real.exp (2 * β) * (1 + 1 / (1 / 3 - 2 * β)) * (k : ℝ) ^ (-2 * β) := by
  have hc0 : 0 < 2 * β := by linarith
  have hc1 : 2 * β < 1 := by linarith
  have hbase := harmonic_recurrence_power_sum_bound hx hc0 hc1 hH hrec hk
  have hneg : -(2 * β) = -2 * β := by ring
  rw [hneg] at hbase
  have hsum_le : ∑ s ∈ Finset.Icc 1 (k - 1), (s : ℝ) ^ (2 * β - 4 / 3) ≤
      1 + 1 / (1 / 3 - 2 * β) := by
    have hgap : 0 < 1 / 3 - 2 * β := by linarith
    by_cases hk2 : 2 ≤ k
    · obtain ⟨m, hm_eq⟩ : ∃ m, k - 1 = m := ⟨k - 1, rfl⟩
      rw [hm_eq]
      have hm1 : 1 ≤ m := by omega
      clear hm_eq
      have hsplit : ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ (2 * β - 4 / 3) =
          1 + ∑ i ∈ Finset.Ico 1 m, ((i + 1 : ℕ) : ℝ) ^ (2 * β - 4 / 3) := by
        induction m, hm1 using Nat.le_induction with
        | base => simp
        | succ d hd ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hd]
          ring
      have hanti : AntitoneOn (fun u : ℝ ↦ u ^ (2 * β - 4 / 3))
          (Set.Icc ((1 : ℕ) : ℝ) (m : ℝ)) := by
        intro u hu _ _ huv
        have hu1 : (1 : ℝ) ≤ u := by simpa using hu.1
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hu1) huv (by linarith)
      have hint_le :
          ∑ i ∈ Finset.Ico 1 m, ((i + 1 : ℕ) : ℝ) ^ (2 * β - 4 / 3) ≤
            ∫ u in (1 : ℝ)..(m : ℝ), u ^ (2 * β - 4 / 3) := by
        simpa using hanti.sum_le_integral_Ico hm1
      have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (m : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hm1)]
        intro h0
        linarith [h0.1]
      have hint_eq : ∫ u in (1 : ℝ)..(m : ℝ), u ^ (2 * β - 4 / 3) =
          ((m : ℝ) ^ (2 * β - 1 / 3) - 1) / (2 * β - 1 / 3) := by
        rw [integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩)]
        have h1 : (1 : ℝ) ^ (2 * β - 4 / 3 + 1) = 1 := Real.one_rpow _
        have hexp : 2 * β - 4 / 3 + 1 = 2 * β - 1 / 3 := by ring
        rw [h1, hexp]
      have hval_le :
          ((m : ℝ) ^ (2 * β - 1 / 3) - 1) / (2 * β - 1 / 3) ≤
            1 / (1 / 3 - 2 * β) := by
        have hrew : ((m : ℝ) ^ (2 * β - 1 / 3) - 1) / (2 * β - 1 / 3) =
            (1 - (m : ℝ) ^ (2 * β - 1 / 3)) / (1 / 3 - 2 * β) := by
          rw [← neg_div_neg_eq]
          congr 1 <;> ring
        rw [hrew]
        have hrpow_nn : 0 ≤ (m : ℝ) ^ (2 * β - 1 / 3) :=
          Real.rpow_nonneg (Nat.cast_nonneg _) _
        exact div_le_div_of_nonneg_right (by linarith) hgap.le
      linarith
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
      positivity
  have hfac_nn : 0 ≤ H * Real.exp (2 * β) * (k : ℝ) ^ (-2 * β) := by
    have hk_nn : 0 ≤ (k : ℝ) ^ (-2 * β) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    positivity
  have hm := mul_le_mul_of_nonneg_left hsum_le hfac_nn
  linarith

/-- Subcritical (`0 < β < 1 / 6`) asymptotic `=O[atTop]` rate bound: `x_k = O(k ^ (-2β))`. -/
theorem subcritical_harmonic_recurrence_bound {x : ℕ → ℝ}
    (hx : ∀ k ≥ 1, 0 ≤ x k) {β H : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 6) (hH : 0 ≤ H)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ (1 - 2 * β / (k : ℝ)) * x k + H / (k : ℝ) ^ (4 / 3 : ℝ)) :
    (fun k : ℕ ↦ x k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-2 * β)) := by
  let M : ℝ := x 1 + H + H * Real.exp (2 * β) * (1 + 1 / (1 / 3 - 2 * β))
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (2 * β) * M) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hk1_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hexp_bound := subcritical_harmonic_recurrence_explicit_bound hx hβ0 hβ1 hH hrec hk
  have h43_le : (k : ℝ) ^ (-(4 / 3 : ℝ)) ≤ (k : ℝ) ^ (-2 * β) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by linarith)
  have hx_step : x (k + 1) ≤ M * (k : ℝ) ^ (-2 * β) := by
    have hm := mul_le_mul_of_nonneg_left h43_le hH
    dsimp [M]
    linarith
  have hshift : (k : ℝ) ^ (-2 * β) ≤ (2 : ℝ) ^ (2 * β) * ((k + 1 : ℕ) : ℝ) ^ (-2 * β) := by
    have hneg : -2 * β = -(2 * β) := by ring
    rw [hneg]
    exact rpow_neg_shift_le (by linarith) hk
  have hM_nn : 0 ≤ M := by
    have hx1 : 0 ≤ x 1 := hx 1 le_rfl
    have hgap : 0 < 1 / 3 - 2 * β := by linarith
    dsimp [M]
    positivity
  rw [Real.norm_of_nonneg (hx (k + 1) (by omega)),
    Real.norm_of_nonneg (Real.rpow_nonneg hk1_pos.le _)]
  calc
    x (k + 1) ≤ M * (k : ℝ) ^ (-2 * β) := hx_step
    _ ≤ M * ((2 : ℝ) ^ (2 * β) * ((k + 1 : ℕ) : ℝ) ^ (-2 * β)) :=
        mul_le_mul_of_nonneg_left hshift hM_nn
    _ = (2 : ℝ) ^ (2 * β) * M * ((k + 1 : ℕ) : ℝ) ^ (-2 * β) := by ring

/-- Explicit step bound for the critical (`β = 1 / 6`, i.e. `2β = 1 / 3`) harmonic recurrence:
`x (k + 1) ≤ k ^ (-1/3) x_1 + H k ^ (-4/3) + H exp(1/3) (1 + log k) k ^ (-1/3)` for `k ≥ 1`. -/
theorem critical_harmonic_recurrence_explicit_bound {x : ℕ → ℝ}
    (hx : ∀ k ≥ 1, 0 ≤ x k) {H : ℝ} (hH : 0 ≤ H)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ (1 - (1 / 3 : ℝ) / (k : ℝ)) * x k + H / (k : ℝ) ^ (4 / 3 : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) * x 1 + H * (k : ℝ) ^ (-(4 / 3 : ℝ)) +
      H * Real.exp (1 / 3) * (1 + Real.log (k : ℝ)) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hbase := harmonic_recurrence_power_sum_bound hx (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1) hH hrec hk
  have hsum_le : ∑ s ∈ Finset.Icc 1 (k - 1), (s : ℝ) ^ ((1 / 3 : ℝ) - 4 / 3) ≤
      1 + Real.log (k : ℝ) := by
    by_cases hk2 : 2 ≤ k
    · have hk1 : 1 ≤ k - 1 := by omega
      have hcongr : ∑ s ∈ Finset.Icc 1 (k - 1), (s : ℝ) ^ ((1 / 3 : ℝ) - 4 / 3) =
          ∑ s ∈ Finset.Icc 1 (k - 1), (s : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hexp : (1 / 3 : ℝ) - 4 / 3 = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]
      rw [hcongr]
      have hlog_le : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.sub_le k 1)
      linarith [sum_Icc_inv_le_one_add_log hk1]
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp
  have hfac_nn : 0 ≤ H * Real.exp (1 / 3) * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hk_nn : 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    positivity
  have hm := mul_le_mul_of_nonneg_left hsum_le hfac_nn
  linarith

/-- Critical (`β = 1 / 6`) asymptotic `=O[atTop]` rate bound:
`x_k = O(k ^ (-1/3) * log k)`. -/
theorem critical_harmonic_recurrence_bound {x : ℕ → ℝ}
    (hx : ∀ k ≥ 1, 0 ≤ x k) {H : ℝ} (hH : 0 ≤ H)
    (hrec : ∀ k ≥ 1, x (k + 1) ≤ (1 - (1 / 3 : ℝ) / (k : ℝ)) * x k + H / (k : ℝ) ^ (4 / 3 : ℝ)) :
    (fun k : ℕ ↦ x k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (k : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := (x 1 + H) / Real.log 2 + H * Real.exp (1 / 3) * (1 / Real.log 2 + 1)
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (1 / 3 : ℝ) * M) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hk1_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog_ge : Real.log 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := hlog2_pos.trans_le hlog_ge
  have hone_le_log : 1 ≤ (1 / Real.log 2) * Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [one_div_mul_eq_div, one_le_div hlog2_pos]
    exact hlog_ge
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
  have hexp_bound := critical_harmonic_recurrence_explicit_bound hx hH hrec hk
  have h43_le : (k : ℝ) ^ (-(4 / 3 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)
  have hx1_nn : 0 ≤ x 1 := hx 1 le_rfl
  have hk_rpow_nn : 0 ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hx_step : x (k + 1) ≤ M * ((k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    have hm1 : (x 1 + H) * 1 ≤
        (x 1 + H) * ((1 / Real.log 2) * Real.log ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hone_le_log (by positivity)
    have hm2 : 1 + Real.log (k : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log ((k + 1 : ℕ) : ℝ) := by
      linarith
    have hm3 := mul_le_mul_of_nonneg_left h43_le hH
    have hm4 := mul_le_mul_of_nonneg_left hm2
      (by positivity : 0 ≤ H * Real.exp (1 / 3) * (k : ℝ) ^ (-(1 / 3 : ℝ)))
    have hm5 := mul_le_mul_of_nonneg_right hm1 hk_rpow_nn
    dsimp [M]
    have halg :
        ((x 1 + H) / Real.log 2 + H * Real.exp (1 / 3) * (1 / Real.log 2 + 1)) *
          ((k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log ((k + 1 : ℕ) : ℝ)) =
        (x 1 + H) * (1 / Real.log 2 * Real.log ((k + 1 : ℕ) : ℝ)) * (k : ℝ) ^ (-(1 / 3 : ℝ)) +
          H * Real.exp (1 / 3) * (k : ℝ) ^ (-(1 / 3 : ℝ)) *
            ((1 / Real.log 2 + 1) * Real.log ((k + 1 : ℕ) : ℝ)) := by
      ring
    linarith
  have hshift :
      (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        (2 : ℝ) ^ (1 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) :=
    rpow_neg_shift_le (by norm_num) hk
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    positivity
  have hrhs_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log ((k + 1 : ℕ) : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hk1_pos.le _) hlog_pos.le
  rw [Real.norm_of_nonneg (hx (k + 1) (by omega)), Real.norm_of_nonneg hrhs_nn]
  calc
    x (k + 1) ≤ M * ((k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log ((k + 1 : ℕ) : ℝ)) := hx_step
    _ ≤ M * (((2 : ℝ) ^ (1 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) *
          Real.log ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hshift hlog_pos.le) hM_nn
    _ = (2 : ℝ) ^ (1 / 3 : ℝ) * M *
          (((k + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log ((k + 1 : ℕ) : ℝ)) := by ring

end Papers.arxiv_2205_06968
