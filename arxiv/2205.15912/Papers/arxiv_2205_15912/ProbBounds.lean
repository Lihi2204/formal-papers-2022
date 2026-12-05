module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2205_15912.Defs

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Bounds for Section 5 Pseudo-Centroid Analysis (`arXiv:2205.15912`)

This module proves the probabilistic lemmas used in Section 5 (`GET-PSEUDO-CENTROID`,
L417–L482) of *Efficient Algorithms for Sorting in Trees* (`arXiv:2205.15912`), entirely under
standard Lean axioms:

- **Binomial median lower bound (`binomial_ge_floor_mul_ge_half`, Kaas–Buhrman 1980, cited L435)**:
  unconditional elementary proof for all `m : ℕ` and `p ∈ [0, 1/2]` via pairwise binomial-term
  comparison and monotone coin coupling.
- **Chernoff upper-tail & asymptotic threshold (`pseudoCentroidThreshold`,
  `two_le_log_of_ge_threshold`, `pseudoCentroid_size_ineq`, `union_bound_exp_le_quarter`,
  `chernoff_subtree_sample_le`, Section 5 L437–L455)**: specialization of
  `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`.
- **Expected sample size & random-sample gap expectation (`expected_sample_card_eq`,
  `card_between_sampled_le_gap`, `expected_gap_size_le`, Section 5 L475)**.
-/

public section

namespace Papers.arxiv_2205_15912

open scoped ENNReal unitInterval BigOperators
open Cslib Cslib.Probability.PMF

/-! ## 1. Binomial Median Lower Bound (Kaas–Buhrman 1980, cited Section 5 L435) -/

section BinomialMedian

/-- Monotone coupling of `coin p₁` and `coin p₂` when `p₁ ≤ p₂`. -/
private noncomputable def coupleCoin (p₁ p₂ : I) (hle : (p₁ : ℝ) ≤ (p₂ : ℝ)) :
    PMF (Bool × Bool) :=
  PMF.ofFintype (fun ab ↦ match ab with
    | (true, true) => ENNReal.ofReal (p₁ : ℝ)
    | (false, true) => ENNReal.ofReal ((p₂ : ℝ) - (p₁ : ℝ))
    | (false, false) => ENNReal.ofReal (1 - (p₂ : ℝ))
    | (true, false) => 0) (by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    dsimp only
    rw [add_zero, ← ENNReal.ofReal_add (sub_nonneg.mpr hle) (sub_nonneg.mpr p₂.2.2),
      ← ENNReal.ofReal_add p₁.2.1 (by linarith [p₂.2.2])]
    ring_nf
    exact ENNReal.ofReal_one)

private theorem coupleCoin_map_fst (p₁ p₂ : I) (hle : (p₁ : ℝ) ≤ (p₂ : ℝ)) :
    (coupleCoin p₁ p₂ hle).map Prod.fst = coin p₁ := by
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, coin_apply]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, coupleCoin, PMF.ofFintype_apply, zero_add, add_zero]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) (sub_nonneg.mpr p₂.2.2)]
    ring_nf
  · simp only [Bool.true_eq_false, ↓reduceIte, coupleCoin, PMF.ofFintype_apply, add_zero]

private theorem coupleCoin_map_snd (p₁ p₂ : I) (hle : (p₁ : ℝ) ≤ (p₂ : ℝ)) :
    (coupleCoin p₁ p₂ hle).map Prod.snd = coin p₂ := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, coin_apply]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, coupleCoin, PMF.ofFintype_apply, zero_add, add_zero]
  · simp only [Bool.true_eq_false, ↓reduceIte, coupleCoin, PMF.ofFintype_apply, add_zero]
    rw [← ENNReal.ofReal_add p₁.2.1 (sub_nonneg.mpr hle)]
    ring_nf

private theorem coupleCoin_support_le (p₁ p₂ : I) (hle : (p₁ : ℝ) ≤ (p₂ : ℝ))
    {ab : Bool × Bool} (hab : ab ∈ (coupleCoin p₁ p₂ hle).support) :
    ab.1 = true → ab.2 = true := by
  rcases ab with ⟨a, b⟩
  cases a <;> cases b <;> simp [coupleCoin] at hab ⊢

/-- Stochastic monotonicity of independent coin counts: increasing `p₁ ≤ p₂` increases
`P(#{i | v i = true} ≥ k)`. -/
theorem binomial_tail_mono (m k : ℕ) {p₁ p₂ : I} (hle : (p₁ : ℝ) ≤ (p₂ : ℝ)) :
    (pi fun _ : Fin m ↦ coin p₁).toOuterMeasure
        {v | k ≤ (Finset.univ.filter fun i ↦ v i = true).card} ≤
      (pi fun _ : Fin m ↦ coin p₂).toOuterMeasure
        {v | k ≤ (Finset.univ.filter fun i ↦ v i = true).card} := by
  let J := pi fun _ : Fin m ↦ coupleCoin p₁ p₂ hle
  have h1 : pi (fun _ : Fin m ↦ coin p₁) = J.map (fun w i ↦ (w i).1) := by
    rw [← pi_map]
    simp_rw [coupleCoin_map_fst]
  have h2 : pi (fun _ : Fin m ↦ coin p₂) = J.map (fun w i ↦ (w i).2) := by
    rw [← pi_map]
    simp_rw [coupleCoin_map_snd]
  rw [h1, h2, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  rw [toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator]
  refine tsum_le_tsum fun w ↦ ?_
  by_cases hw : J w = 0
  · simp [hw]
  · have hsup : ∀ i, w i ∈ (coupleCoin p₁ p₂ hle).support :=
      (mem_support_pi_iff _ w).mp ((PMF.mem_support_iff J w).mpr hw)
    have hsub : (Finset.univ.filter fun i ↦ (w i).1 = true) ⊆
        (Finset.univ.filter fun i ↦ (w i).2 = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact coupleCoin_support_le p₁ p₂ hle (hsup i) hi
    have hcard := Finset.card_le_card hsub
    by_cases hk : k ≤ (Finset.univ.filter fun i ↦ (w i).1 = true).card
    · have hk2 : k ≤ (Finset.univ.filter fun i ↦ (w i).2 = true).card := le_trans hk hcard
      simp [Set.indicator, hk, hk2]
    · simp [Set.indicator, hk]

/-- Binomial term `C(m, r) * p^r * (1 - p)^(m - r)`. -/
private def binomTerm (m : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  (m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r)

/-- Pairwise binomial inequality: for `1 ≤ k ≤ m / 2`, `p = k / m`, and `0 ≤ j < k`,
`binomTerm m (k / m) (k - 1 - j) ≤ binomTerm m (k / m) (k + j)`. -/
private theorem binomTerm_pair_le {m k : ℕ} (hk1 : 1 ≤ k) (hkm : 2 * k ≤ m) :
    ∀ j, j < k →
      binomTerm m ((k : ℝ) / m) (k - 1 - j) ≤ binomTerm m ((k : ℝ) / m) (k + j) := by
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hmk_pos : (0 : ℝ) < (m - k : ℕ) := by
    have : 0 < m - k := by omega
    exact_mod_cast this
  have h1sub : 1 - (k : ℝ) / m = ((m - k : ℕ) : ℝ) / m := by
    have hle : k ≤ m := by omega
    rw [Nat.cast_sub hle]
    field_simp [hm_pos.ne']
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.sub_zero, add_zero, binomTerm, h1sub]
    have hchoose : (m.choose k : ℝ) * (k : ℝ) =
        (m.choose (k - 1) : ℝ) * ((m - k + 1 : ℕ) : ℝ) := by
      have hc := Nat.choose_succ_right_eq m (k - 1)
      have hks : k - 1 + 1 = k := by omega
      have hms : m - (k - 1) = m - k + 1 := by omega
      rw [hks, hms] at hc
      exact_mod_cast hc
    have hexp1 : ((k : ℝ) / m) ^ k = ((k : ℝ) / m) ^ (k - 1) * ((k : ℝ) / m) := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have hexp2 : (((m - k : ℕ) : ℝ) / m) ^ (m - (k - 1)) =
        (((m - k : ℕ) : ℝ) / m) ^ (m - k) * (((m - k : ℕ) : ℝ) / m) := by
      have : m - (k - 1) = (m - k) + 1 := by omega
      rw [this, pow_succ]
    rw [hexp1, hexp2]
    have hpow1 : 0 ≤ ((k : ℝ) / m) ^ (k - 1) := by positivity
    have hpow2 : 0 ≤ (((m - k : ℕ) : ℝ) / m) ^ (m - k) := by positivity
    have hcore : (m.choose (k - 1) : ℝ) * (((m - k : ℕ) : ℝ) / m) ≤
        (m.choose k : ℝ) * ((k : ℝ) / m) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hm_pos]
      have h1 : ((m - k : ℕ) : ℝ) ≤ ((m - k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have h2 : (m.choose (k - 1) : ℝ) * ((m - k : ℕ) : ℝ) ≤
          (m.choose (k - 1) : ℝ) * ((m - k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith
    calc (m.choose (k - 1) : ℝ) * ((k : ℝ) / m) ^ (k - 1) *
          ((((m - k : ℕ) : ℝ) / m) ^ (m - k) * (((m - k : ℕ) : ℝ) / m))
        = (((k : ℝ) / m) ^ (k - 1) * (((m - k : ℕ) : ℝ) / m) ^ (m - k)) *
            ((m.choose (k - 1) : ℝ) * (((m - k : ℕ) : ℝ) / m)) := by ring
      _ ≤ (((k : ℝ) / m) ^ (k - 1) * (((m - k : ℕ) : ℝ) / m) ^ (m - k)) *
            ((m.choose k : ℝ) * ((k : ℝ) / m)) :=
          mul_le_mul_of_nonneg_left hcore (mul_nonneg hpow1 hpow2)
      _ = (m.choose k : ℝ) * (((k : ℝ) / m) ^ (k - 1) * ((k : ℝ) / m)) *
            (((m - k : ℕ) : ℝ) / m) ^ (m - k) := by ring
  | succ j ih =>
    intro hj
    have hih := ih (by omega)
    set r₁ := k - 1 - (j + 1)
    set r₂ := k + j
    have hr₁s : r₁ + 1 = k - 1 - j := by omega
    have hch1 : (m.choose (r₁ + 1) : ℝ) * ((r₁ + 1 : ℕ) : ℝ) =
        (m.choose r₁ : ℝ) * ((m - r₁ : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m r₁
    have hch2 : (m.choose (r₂ + 1) : ℝ) * ((r₂ + 1 : ℕ) : ℝ) =
        (m.choose r₂ : ℝ) * ((m - r₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m r₂
    have hpos_mid : 0 < binomTerm m ((k : ℝ) / m) (r₁ + 1) := by
      rw [hr₁s]
      unfold binomTerm
      rw [h1sub]
      have hcp : 0 < m.choose (k - 1 - j) := Nat.choose_pos (by omega)
      positivity
    rw [← hr₁s] at hih
    have hstep1 : binomTerm m ((k : ℝ) / m) r₁ * ((m - r₁ : ℕ) : ℝ) * (k : ℝ) =
        binomTerm m ((k : ℝ) / m) (r₁ + 1) * ((r₁ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by
      unfold binomTerm
      rw [h1sub]
      have hpow_k : ((k : ℝ) / m) ^ (r₁ + 1) = ((k : ℝ) / m) ^ r₁ * ((k : ℝ) / m) := pow_succ _ _
      have hpow_mk : (((m - k : ℕ) : ℝ) / m) ^ (m - r₁) =
          (((m - k : ℕ) : ℝ) / m) ^ (m - (r₁ + 1)) * (((m - k : ℕ) : ℝ) / m) := by
        have : m - r₁ = m - (r₁ + 1) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow_k, hpow_mk]
      calc (m.choose r₁ : ℝ) * ((k : ℝ) / m) ^ r₁ *
              ((((m - k : ℕ) : ℝ) / m) ^ (m - (r₁ + 1)) * (((m - k : ℕ) : ℝ) / m)) *
              ((m - r₁ : ℕ) : ℝ) * (k : ℝ)
          = ((m.choose r₁ : ℝ) * ((m - r₁ : ℕ) : ℝ)) * ((k : ℝ) / m) ^ r₁ *
              (((m - k : ℕ) : ℝ) / m) ^ (m - (r₁ + 1)) * (((m - k : ℕ) : ℝ) * (k : ℝ) / m) := by
              ring
        _ = ((m.choose (r₁ + 1) : ℝ) * ((r₁ + 1 : ℕ) : ℝ)) * ((k : ℝ) / m) ^ r₁ *
              (((m - k : ℕ) : ℝ) / m) ^ (m - (r₁ + 1)) * (((m - k : ℕ) : ℝ) * (k : ℝ) / m) := by
              rw [hch1]
        _ = _ := by ring
    have hstep2 : binomTerm m ((k : ℝ) / m) (r₂ + 1) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) =
        binomTerm m ((k : ℝ) / m) r₂ * ((m - r₂ : ℕ) : ℝ) * (k : ℝ) := by
      unfold binomTerm
      rw [h1sub]
      have hpow_k : ((k : ℝ) / m) ^ (r₂ + 1) = ((k : ℝ) / m) ^ r₂ * ((k : ℝ) / m) := pow_succ _ _
      have hpow_mk : (((m - k : ℕ) : ℝ) / m) ^ (m - r₂) =
          (((m - k : ℕ) : ℝ) / m) ^ (m - (r₂ + 1)) * (((m - k : ℕ) : ℝ) / m) := by
        have : m - r₂ = m - (r₂ + 1) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow_k, hpow_mk]
      calc (m.choose (r₂ + 1) : ℝ) * (((k : ℝ) / m) ^ r₂ * ((k : ℝ) / m)) *
              (((m - k : ℕ) : ℝ) / m) ^ (m - (r₂ + 1)) *
              ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)
          = ((m.choose (r₂ + 1) : ℝ) * ((r₂ + 1 : ℕ) : ℝ)) * ((k : ℝ) / m) ^ r₂ *
              (((m - k : ℕ) : ℝ) / m) ^ (m - (r₂ + 1)) * ((k : ℝ) * ((m - k : ℕ) : ℝ) / m) := by
              ring
        _ = ((m.choose r₂ : ℝ) * ((m - r₂ : ℕ) : ℝ)) * ((k : ℝ) / m) ^ r₂ *
              (((m - k : ℕ) : ℝ) / m) ^ (m - (r₂ + 1)) * ((k : ℝ) * ((m - k : ℕ) : ℝ) / m) := by
              rw [hch2]
        _ = _ := by ring
    have halg : ((r₁ + 1 : ℕ) : ℝ) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) ^ 2 ≤
        ((m - r₁ : ℕ) : ℝ) * ((m - r₂ : ℕ) : ℝ) * (k : ℝ) ^ 2 := by
      have ha : (r₁ + 1 : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
        have : r₁ + 1 + (j + 1) = k := by omega
        have hcast : ((r₁ + 1 + (j + 1) : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hb : (r₂ + 1 : ℝ) = (k : ℝ) + (j : ℝ) + 1 := by
        have : r₂ + 1 = k + j + 1 := by omega
        have hcast : ((r₂ + 1 : ℕ) : ℝ) = ((k + j + 1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hc : ((m - r₁ : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + (j : ℝ) + 2 := by
        have : m - r₁ = (m - k) + j + 2 := by omega
        have hcast : ((m - r₁ : ℕ) : ℝ) = (((m - k) + j + 2 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hd : ((m - r₂ : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) - (j : ℝ) := by
        have : (m - r₂) + j = m - k := by omega
        have hcast : (((m - r₂) + j : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hkb : (k : ℝ) ≤ ((m - k : ℕ) : ℝ) := by
        have : k ≤ m - k := by omega
        exact_mod_cast this
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      push_cast
      rw [ha, hb, hc, hd]
      nlinarith [sq_nonneg ((m - k : ℕ) : ℝ), sq_nonneg (k : ℝ),
        mul_nonneg (sub_nonneg.mpr (show (k : ℝ) ^ 2 ≤ ((m - k : ℕ) : ℝ) ^ 2 by nlinarith))
          (show (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) + 2) by nlinarith)]
    have hdenom_pos :
        0 < ((m - r₁ : ℕ) : ℝ) * (k : ℝ) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by
      have : 0 < m - r₁ := by omega
      have : 0 < r₂ + 1 := by omega
      positivity
    have hprod_le :
        binomTerm m ((k : ℝ) / m) r₁ *
            (((m - r₁ : ℕ) : ℝ) * (k : ℝ) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) ≤
        binomTerm m ((k : ℝ) / m) (r₂ + 1) *
            (((m - r₁ : ℕ) : ℝ) * (k : ℝ) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) := by
      have hL : binomTerm m ((k : ℝ) / m) r₁ *
            (((m - r₁ : ℕ) : ℝ) * (k : ℝ) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) =
          binomTerm m ((k : ℝ) / m) (r₁ + 1) *
            (((r₁ + 1 : ℕ) : ℝ) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) ^ 2) := by
        calc _ = (binomTerm m ((k : ℝ) / m) r₁ * ((m - r₁ : ℕ) : ℝ) * (k : ℝ)) *
                  (((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) := by ring
          _ = (binomTerm m ((k : ℝ) / m) (r₁ + 1) * ((r₁ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
                  (((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) := by rw [hstep1]
          _ = _ := by ring
      have hR : binomTerm m ((k : ℝ) / m) (r₂ + 1) *
            (((m - r₁ : ℕ) : ℝ) * (k : ℝ) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) =
          binomTerm m ((k : ℝ) / m) r₂ *
            (((m - r₁ : ℕ) : ℝ) * ((m - r₂ : ℕ) : ℝ) * (k : ℝ) ^ 2) := by
        calc _ = (binomTerm m ((k : ℝ) / m) (r₂ + 1) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
                  (((m - r₁ : ℕ) : ℝ) * (k : ℝ)) := by ring
          _ = (binomTerm m ((k : ℝ) / m) r₂ * ((m - r₂ : ℕ) : ℝ) * (k : ℝ)) *
                  (((m - r₁ : ℕ) : ℝ) * (k : ℝ)) := by rw [hstep2]
          _ = _ := by ring
      rw [hL, hR]
      have hnonneg : 0 ≤ ((m - r₁ : ℕ) : ℝ) * ((m - r₂ : ℕ) : ℝ) * (k : ℝ) ^ 2 := by positivity
      calc binomTerm m ((k : ℝ) / m) (r₁ + 1) *
              (((r₁ + 1 : ℕ) : ℝ) * ((r₂ + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) ^ 2)
          ≤ binomTerm m ((k : ℝ) / m) (r₁ + 1) *
              (((m - r₁ : ℕ) : ℝ) * ((m - r₂ : ℕ) : ℝ) * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left halg hpos_mid.le
        _ ≤ binomTerm m ((k : ℝ) / m) r₂ *
              (((m - r₁ : ℕ) : ℝ) * ((m - r₂ : ℕ) : ℝ) * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hih hnonneg
    have : binomTerm m ((k : ℝ) / m) r₁ ≤ binomTerm m ((k : ℝ) / m) (r₂ + 1) :=
      le_of_mul_le_mul_right hprod_le hdenom_pos
    simpa [r₁, r₂, Nat.add_assoc] using this

/-- Probability that `m` i.i.d. `coin p` trials yield exactly `r` successes equals `binomTerm`. -/
private theorem pi_coin_card_eq_binomTerm (m r : ℕ) (p : I) :
    ((pi fun _ : Fin m ↦ coin p).toOuterMeasure
      {v | (Finset.univ.filter fun i ↦ v i = true).card = r}).toReal =
    binomTerm m (p : ℝ) r := by
  classical
  rw [toOuterMeasure_apply_toReal]
  have hterm : ∀ v : Fin m → Bool,
      ((pi fun _ : Fin m ↦ coin p) v).toReal =
        (p : ℝ) ^ (Finset.univ.filter fun i ↦ v i = true).card *
        (1 - (p : ℝ)) ^ (m - (Finset.univ.filter fun i ↦ v i = true).card) := by
    intro v
    rw [pi_apply, ENNReal.toReal_prod]
    simp_rw [coin_apply_toReal]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    have hcard : (Finset.univ.filter fun i : Fin m ↦ v i = true).card +
        (Finset.univ.filter fun i : Fin m ↦ ¬ v i = true).card = m := by
      simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun i ↦ v i = true)
    omega
  trans (∑ v : Fin m → Bool,
      if (Finset.univ.filter fun i ↦ v i = true).card = r then
        ((pi fun _ : Fin m ↦ coin p) v).toReal else 0)
  · exact Finset.sum_congr rfl fun v _ ↦ by
      by_cases h : (Finset.univ.filter fun i ↦ v i = true).card = r <;> simp [h]
  rw [← Finset.sum_filter]
  have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin m → Bool ↦
      (Finset.univ.filter fun i ↦ v i = true).card = r),
      ((pi fun _ : Fin m ↦ coin p) v).toReal = (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (m - r) := by
    intro v hv
    rw [hterm, (Finset.mem_filter.mp hv).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcount : (Finset.univ.filter fun v : Fin m → Bool ↦
      (Finset.univ.filter fun i ↦ v i = true).card = r).card = m.choose r := by
    have hbij : (Finset.univ.filter fun v : Fin m → Bool ↦
          (Finset.univ.filter fun i ↦ v i = true).card = r).card =
        (Finset.powersetCard r (Finset.univ : Finset (Fin m))).card := by
      refine Finset.card_bij (fun v _ ↦ Finset.univ.filter fun i ↦ v i = true) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩
      · intro v₁ _ v₂ _ heq
        funext i
        have hi : i ∈ Finset.univ.filter (fun j ↦ v₁ j = true) ↔
            i ∈ Finset.univ.filter (fun j ↦ v₂ j = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : v₁ i <;> cases h2 : v₂ i <;> simp_all
      · intro s hs
        refine ⟨fun i ↦ decide (i ∈ s), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have hfeq : Finset.univ.filter (fun i ↦ i ∈ s) = s := by ext i; simp
          rw [hfeq]
          exact (Finset.mem_powersetCard.mp hs).2
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcount]
  unfold binomTerm
  ring

/-- **Binomial median lower bound (Kaas–Buhrman 1980, cited Section 5 L435)** for `p ∈ [0, 1/2]`:
if `X ~ Binomial(m, p)` with `p ≤ 1 / 2`, then `P(X ≥ ⌊m * p⌋) ≥ 1 / 2`. -/
theorem binomial_ge_floor_mul_ge_half (m : ℕ) (p : I) (hp : (p : ℝ) ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤
      ((pi fun _ : Fin m ↦ coin p).toOuterMeasure
        {v | Nat.floor ((m : ℝ) * (p : ℝ)) ≤
          (Finset.univ.filter fun i ↦ v i = true).card}).toReal := by
  classical
  set k := Nat.floor ((m : ℝ) * (p : ℝ))
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]
    have huniv : {v : Fin m → Bool | 0 ≤ (Finset.univ.filter fun i ↦ v i = true).card} =
        Set.univ := Set.eq_univ_of_forall fun _ ↦ Nat.zero_le _
    have h1 : ((pi fun _ : Fin m ↦ coin p).toOuterMeasure Set.univ).toReal = 1 := by
      rw [toOuterMeasure_apply_toReal]
      trans (∑ a : Fin m → Bool, ((pi fun _ : Fin m ↦ coin p) a).toReal)
      · exact Finset.sum_congr rfl fun a _ ↦ ite_eq_left (Set.mem_univ a)
      · exact sum_toReal _
    rw [huniv, h1]
    norm_num
  · have hkp_le : (k : ℝ) ≤ (m : ℝ) * (p : ℝ) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) p.2.1)
    have h2k_le : 2 * k ≤ m := by
      have hreal : (2 * k : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast hreal
    have hm_pos : (0 : ℝ) < m := by
      have : 0 < m := by omega
      exact_mod_cast this
    let p₀ : I := ⟨(k : ℝ) / m, div_nonneg (Nat.cast_nonneg _) hm_pos.le,
      (div_le_one hm_pos).mpr (by exact_mod_cast (show k ≤ m by omega))⟩
    have hp₀_le : (p₀ : ℝ) ≤ (p : ℝ) := (div_le_iff₀ hm_pos).mpr (by linarith)
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (binomial_tail_mono m k hp₀_le)
    refine le_trans ?_ hmono
    have hdecomp : ∀ (S : Finset ℕ),
        ((pi fun _ : Fin m ↦ coin p₀).toOuterMeasure
          {v | (Finset.univ.filter fun i ↦ v i = true).card ∈ S}).toReal =
        ∑ r ∈ S, binomTerm m (p₀ : ℝ) r := by
      intro S
      rw [toOuterMeasure_apply_toReal]
      trans (∑ v : Fin m → Bool, ∑ r ∈ S,
          if (Finset.univ.filter fun i ↦ v i = true).card = r then
            ((pi fun _ : Fin m ↦ coin p₀) v).toReal else 0)
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hm : (Finset.univ.filter fun i ↦ v i = true).card ∈ S
        · rw [ite_eq_left (show v ∈ {v : Fin m → Bool |
              (Finset.univ.filter fun i ↦ v i = true).card ∈ S} from hm)]
          rw [Finset.sum_eq_single ((Finset.univ.filter fun i ↦ v i = true).card)]
          · simp
          · intro r _ hne; exact ite_eq_right hne.symm
          · intro hnot; exact absurd hm hnot
        · rw [ite_eq_right (show v ∉ {v : Fin m → Bool |
              (Finset.univ.filter fun i ↦ v i = true).card ∈ S} from hm)]
          symm
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          exact ite_eq_right fun (heq : (Finset.univ.filter fun i ↦ v i = true).card = r) ↦
            hm (heq ▸ hr)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← pi_coin_card_eq_binomTerm m r p₀, toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : (Finset.univ.filter fun i ↦ v i = true).card = r <;> simp [h]
    have hlt_eq :
        ((pi fun _ : Fin m ↦ coin p₀).toOuterMeasure
          {v | (Finset.univ.filter fun i ↦ v i = true).card < k}).toReal =
        ∑ r ∈ Finset.range k, binomTerm m (p₀ : ℝ) r := by
      have hset : {v : Fin m → Bool | (Finset.univ.filter fun i ↦ v i = true).card < k} =
          {v | (Finset.univ.filter fun i ↦ v i = true).card ∈ Finset.range k} := by
        ext v; simp
      rw [hset, hdecomp]
    have hge_eq :
        ((pi fun _ : Fin m ↦ coin p₀).toOuterMeasure
          {v | k ≤ (Finset.univ.filter fun i ↦ v i = true).card}).toReal =
        ∑ r ∈ Finset.Ico k (m + 1), binomTerm m (p₀ : ℝ) r := by
      have hset : {v : Fin m → Bool | k ≤ (Finset.univ.filter fun i ↦ v i = true).card} =
          {v | (Finset.univ.filter fun i ↦ v i = true).card ∈ Finset.Ico k (m + 1)} := by
        ext v
        simp only [Set.mem_ofPred_eq, Finset.mem_Ico]
        refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
        have hle : (Finset.univ.filter fun i : Fin m ↦ v i = true).card ≤ m := by
          simpa [Fintype.card_fin] using
            Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ v i = true)
        exact Nat.lt_succ_of_le hle
      rw [hset, hdecomp]
    have hlt_le_ge :
        ((pi fun _ : Fin m ↦ coin p₀).toOuterMeasure
          {v | (Finset.univ.filter fun i ↦ v i = true).card < k}).toReal ≤
        ((pi fun _ : Fin m ↦ coin p₀).toOuterMeasure
          {v | k ≤ (Finset.univ.filter fun i ↦ v i = true).card}).toReal := by
      rw [hlt_eq, hge_eq]
      have hrev : ∑ r ∈ Finset.range k, binomTerm m (p₀ : ℝ) r =
          ∑ j ∈ Finset.range k, binomTerm m (p₀ : ℝ) (k - 1 - j) := by
        refine Finset.sum_bij (fun r _ ↦ k - 1 - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_range] at hr₁ hr₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨k - 1 - j, by rw [Finset.mem_range]; omega, by omega⟩
        · intro r hr; rw [Finset.mem_range] at hr; congr 1; omega
      have hsub : ∑ j ∈ Finset.range k, binomTerm m (p₀ : ℝ) (k + j) ≤
          ∑ r ∈ Finset.Ico k (m + 1), binomTerm m (p₀ : ℝ) r := by
        have hmap : ∑ j ∈ Finset.range k, binomTerm m (p₀ : ℝ) (k + j) =
            ∑ r ∈ Finset.Ico k (k + k), binomTerm m (p₀ : ℝ) r := by
          refine Finset.sum_bij (fun j _ ↦ k + j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro r hr
            rw [Finset.mem_Ico] at hr
            exact ⟨r - k, by rw [Finset.mem_range]; omega, by omega⟩
          · intro _ _; rfl
        rw [hmap]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ ↦ by
          unfold binomTerm; have := p₀.2.1; have := p₀.2.2; positivity)
        intro r hr
        rw [Finset.mem_Ico] at hr ⊢
        omega
      rw [hrev]
      refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) hsub
      exact binomTerm_pair_le hkpos h2k_le j (Finset.mem_range.mp hj)
    have hcompl :
        ((pi fun _ : Fin m ↦ coin p₀).toOuterMeasure
          {v | k ≤ (Finset.univ.filter fun i ↦ v i = true).card}).toReal +
        ((pi fun _ : Fin m ↦ coin p₀).toOuterMeasure
          {v | (Finset.univ.filter fun i ↦ v i = true).card < k}).toReal = 1 := by
      have hc := toOuterMeasure_toReal_add_compl (pi fun _ : Fin m ↦ coin p₀)
        {v | k ≤ (Finset.univ.filter fun i ↦ v i = true).card}
      have hceq : ({v : Fin m → Bool | k ≤ (Finset.univ.filter fun i ↦ v i = true).card})ᶜ =
          {v | (Finset.univ.filter fun i ↦ v i = true).card < k} := by
        ext v; simp
      rwa [hceq] at hc
    linarith

end BinomialMedian

/-! ## 2. Chernoff Upper Tail and Asymptotic Threshold (Section 5, L437–L455) -/

section ChernoffAndThresholds

/-- Explicit threshold `N₀ = 10^8` for Section 5's asymptotic inequalities (`n ≥ N₀` implies
`1 / log n ≤ 1 / 2`, `2n/5 - log n ≥ n/4`, and `n * exp(-n / (300 * log n)) ≤ 1/4`). -/
@[expose] def pseudoCentroidThreshold : ℕ := 100000000

/-- Below `pseudoCentroidThreshold`, `(n : ℝ) ≤ 2 ^ 27`. -/
theorem le_pow_27_of_not_ge_threshold {n : ℕ} (h : ¬ pseudoCentroidThreshold ≤ n) :
    (n : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) := by
  have h1 : (n : ℝ) ≤ 100000000 := by
    unfold pseudoCentroidThreshold at h
    exact_mod_cast (show n ≤ 100000000 by omega)
  have h2 : (100000000 : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) := by norm_num
  linarith

/-- Elementary fourth-root bound on logarithm: `Real.log x ≤ 4 * x ^ (1/4)` for all `x > 0`. -/
theorem log_le_four_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hpos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow hx] at h1
  linarith

/-- For `n ≥ pseudoCentroidThreshold`, `2 ≤ Real.log n` (so `1 / Real.log n ∈ (0, 1 / 2]`). -/
theorem two_le_log_of_ge_threshold {n : ℕ} (hn : pseudoCentroidThreshold ≤ n) :
    2 ≤ Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by
    unfold pseudoCentroidThreshold at hn
    exact_mod_cast (show 16 ≤ n by omega)
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have he1 : Real.exp 1 ≤ 4 := by
    have : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [this]
    have hpos := Real.exp_pos (1 / 2 : ℝ)
    nlinarith
  have he2 : Real.exp 2 ≤ (n : ℝ) := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 2) he2

/-- For `n ≥ pseudoCentroidThreshold`, `2 * n / 5 - Real.log n ≥ n / 4` (Section 5, L430). -/
theorem pseudoCentroid_size_ineq {n : ℕ} (hn : pseudoCentroidThreshold ≤ n) :
    (n : ℝ) / 4 ≤ 2 * (n : ℝ) / 5 - Real.log (n : ℝ) := by
  have hn_real : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hlog := log_le_four_mul_rpow_quarter hpos
  set r := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hr100 : 100 ≤ r := by
    have h4 : (100 : ℝ) ^ (4 : ℝ) = 100000000 := by norm_num
    calc (100 : ℝ) = ((100 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ = (100000000 : ℝ) ^ ((1 : ℝ) / 4) := by rw [h4]
      _ ≤ r := Real.rpow_le_rpow (by norm_num) hn_real (by norm_num)
  have hr4 : r ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have hr2 : 10000 ≤ r ^ 2 := by nlinarith
  have hr3 : 1000000 ≤ r ^ 3 := by nlinarith
  have hq : r ≤ (n : ℝ) / 1000 := by
    have : 1000 * r ≤ r ^ 4 := by nlinarith
    linarith
  linarith

/-- For `n ≥ pseudoCentroidThreshold`, `n * exp (-n / (300 * log n)) ≤ 1 / 4` (Section 5, L454). -/
theorem union_bound_exp_le_quarter {n : ℕ} (hn : pseudoCentroidThreshold ≤ n) :
    (n : ℝ) * Real.exp (-((n : ℝ) / (300 * Real.log (n : ℝ)))) ≤ 1 / 4 := by
  have hn_real : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hlog2 := two_le_log_of_ge_threshold hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog := log_le_four_mul_rpow_quarter hpos
  set r := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hr100 : 100 ≤ r := by
    have h4 : (100 : ℝ) ^ (4 : ℝ) = 100000000 := by norm_num
    calc (100 : ℝ) = ((100 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ = (100000000 : ℝ) ^ ((1 : ℝ) / 4) := by rw [h4]
      _ ≤ r := Real.rpow_le_rpow (by norm_num) hn_real (by norm_num)
  have hr4 : r ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have hr2 : 10000 ≤ r ^ 2 := by nlinarith
  have hr3 : 1000000 ≤ r ^ 3 := by nlinarith
  have hfrac : Real.log (4 * (n : ℝ)) ≤ (n : ℝ) / (300 * Real.log (n : ℝ)) := by
    have hlog4 : Real.log (4 * (n : ℝ)) ≤ 4 * r + 4 := by
      rw [Real.log_mul (by norm_num) hpos.ne']
      have h4le : Real.log 4 ≤ 4 :=
        le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      linarith
    have hdenom : 300 * Real.log (n : ℝ) ≤ 1200 * r := by linarith
    have hnum : (4 * r + 4) * (1200 * r) ≤ r ^ 4 := by nlinarith
    have h1 : (4 * r + 4) * (300 * Real.log (n : ℝ)) ≤ (n : ℝ) := by
      calc (4 * r + 4) * (300 * Real.log (n : ℝ))
          ≤ (4 * r + 4) * (1200 * r) := mul_le_mul_of_nonneg_left hdenom (by linarith)
        _ ≤ r ^ 4 := hnum
        _ = (n : ℝ) := hr4
    exact le_trans hlog4 ((le_div_iff₀ (by positivity)).mpr h1)
  have hexp : Real.exp (-((n : ℝ) / (300 * Real.log (n : ℝ)))) ≤ (4 * (n : ℝ))⁻¹ := by
    rw [← Real.exp_log (show (0 : ℝ) < 4 * n by positivity), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hfrac)
  calc (n : ℝ) * Real.exp (-((n : ℝ) / (300 * Real.log (n : ℝ))))
      ≤ (n : ℝ) * (4 * (n : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hexp hpos.le
    _ = 1 / 4 := by field_simp [hpos.ne']

/-- **Multiplicative Chernoff upper-tail bound for sampled subtree size (Section 5, L441–L451)**:
for any subset `S ⊆ H` of size `1 ≤ |S| ≤ n` and sampling probability `p ∈ (0, 1]`,
`P(#(S ∩ V) ≥ |S| * p + n * p / 10) ≤ exp(-n * p / 300)`. -/
theorem chernoff_subtree_sample_le {α : Type*} {H S : Finset α}
    (hsub : S ⊆ H) (hS : S.Nonempty) (p : I) (hp : 0 < (p : ℝ)) :
    ((pi fun _ : H ↦ coin p).toOuterMeasure
      {v | (S.card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤
        ((S.attach.filter fun x ↦ v ⟨x.1, hsub x.2⟩ = true).card : ℝ)}).toReal ≤
    Real.exp (-((H.card : ℝ) * (p : ℝ) / 300)) := by
  classical
  let score : H → Bool → ℝ := fun x b ↦ if x.1 ∈ S ∧ b = true then 1 else 0
  have hscore : ∀ (x : H) (b : Bool), b ∈ (coin p).support → score x b ∈ Set.Icc (0 : ℝ) 1 := by
    intro x b _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean : (∑ x : H, ∑ b : Bool, (coin p b).toReal * score x b) =
      (S.card : ℝ) * (p : ℝ) := by
    have hper : ∀ x : H, (∑ b : Bool, (coin p b).toReal * score x b) =
        if x.1 ∈ S then (p : ℝ) else 0 := by
      intro x
      rw [Fintype.sum_bool]
      simp only [score, coin_apply_toReal, Bool.false_eq_true, and_false, and_true, ↓reduceIte,
        mul_zero, add_zero, mul_ite, mul_one]
    simp_rw [hper, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun x : H ↦ x.1 ∈ S).card = S.card := by
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro s hs; exact ⟨⟨s, hsub hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
    exact_mod_cast hcard
  have hsum_eq : ∀ v : H → Bool,
      (∑ x : H, score x (v x)) =
        ((S.attach.filter fun x ↦ v ⟨x.1, hsub x.2⟩ = true).card : ℝ) := by
    intro v
    simp only [score, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2.1⟩) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext (congrArg (Subtype.val : S → α) h)
    · intro x hx
      refine ⟨⟨x.1, hsub x.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  set μ : ℝ := (S.card : ℝ) * (p : ℝ)
  set δ : ℝ := (H.card : ℝ) / (10 * (S.card : ℝ))
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hSleH : (S.card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hδ_ge : (1 : ℝ) / 10 ≤ δ := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hδ0 : 0 ≤ δ := by linarith
  have h1add : (1 + δ) * μ = (S.card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 := by
    dsimp only [μ, δ]
    field_simp [hSpos.ne']
  have hch := pi_sum_ge_one_add_mul (fun _ : H ↦ coin p) score hscore (μ := μ) (δ := δ)
    hmean.le hδ0
  simp_rw [hsum_eq, h1add] at hch
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  rw [neg_le_neg_iff]
  have hδμ : δ * μ = (H.card : ℝ) * (p : ℝ) / 10 := by
    dsimp only [μ, δ]
    field_simp [hSpos.ne']
  have hfrac : (1 : ℝ) / 30 ≤ δ / (2 + δ) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hnum : δ ^ 2 * μ / (2 + δ) = (δ * μ) * (δ / (2 + δ)) := by ring
  rw [hnum, hδμ]
  calc (H.card : ℝ) * (p : ℝ) / 300
      = ((H.card : ℝ) * (p : ℝ) / 10) * (1 / 30) := by ring
    _ ≤ ((H.card : ℝ) * (p : ℝ) / 10) * (δ / (2 + δ)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)

end ChernoffAndThresholds

/-! ## 3. Expected Sample Size and Gap Length in a Bernoulli-Sampled Chain (Section 5, L475) -/

section SampleAndGapLength

/-- Expected number of `true` entries in `|ι|` independent `coin p` trials equals `|ι| * p`. -/
theorem expected_sample_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : I) :
    ∑ v : ι → Bool,
        ((pi fun _ : ι ↦ coin p) v).toReal * ((Finset.univ.filter fun i ↦ v i = true).card : ℝ) =
      (Fintype.card ι : ℝ) * (p : ℝ) := by
  have hcard : ∀ v : ι → Bool,
      ((Finset.univ.filter fun i ↦ v i = true).card : ℝ) =
        ∑ i : ι, if v i = true then (1 : ℝ) else 0 := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hper : ∀ i : ι,
      (∑ v : ι → Bool, ((pi fun _ : ι ↦ coin p) v).toReal *
        if v i = true then (1 : ℝ) else 0) = (p : ℝ) := by
    intro i
    have hprod : (∑ v : ι → Bool, ((pi fun _ : ι ↦ coin p) v).toReal *
          if v i = true then (1 : ℝ) else 0) =
        ∏ j : ι, ∑ b : Bool,
          if j = i ∧ b = false then (0 : ℝ) else (coin p b).toReal := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hvi : v i = true
      · rw [ite_eq_left hvi, mul_one, pi_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hnot : ¬ (j = i ∧ v j = false) := fun ⟨hj, hvf⟩ ↦ by subst hj; simp [hvi] at hvf
        rw [ite_eq_right hnot]
      · rw [ite_eq_right hvi, mul_zero]
        have hvf : v i = false := by cases h : v i <;> simp_all
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_left ⟨rfl, hvf⟩)
    rw [hprod]
    have hfac : ∀ j : ι,
        (∑ b : Bool, if j = i ∧ b = false then (0 : ℝ) else (coin p b).toReal) =
          if j = i then (p : ℝ) else 1 := by
      intro j
      rw [Fintype.sum_bool]
      by_cases hj : j = i
      · simp [hj, coin_apply_toReal]
      · simp [hj, coin_apply_toReal]
    simp only [hfac, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hper, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Left gap distance from pivot index `a < m` to the nearest sampled index `≤ a` (treating
index `0` as always sampled, since `root ∈ Z`). -/
@[expose] def leftGap (m a : ℕ) (z : Fin m → Bool) : ℕ :=
  (Finset.range a).filter (fun d ↦ ∀ j : Fin m, a - d ≤ j.1 → j.1 ≤ a → z j = false) |>.card

/-- Right gap distance from pivot index `a < m` to the nearest sampled index `> a` (or `m`). -/
@[expose] def rightGap (m a : ℕ) (z : Fin m → Bool) : ℕ :=
  (Finset.range (m - a - 1)).filter
    (fun d ↦ ∀ j : Fin m, a + 1 ≤ j.1 → j.1 ≤ a + 1 + d → z j = false) |>.card

/-- Every index `r` strictly between the sampled predecessor and sampled successor of `a`
(together with the predecessor itself) falls in `[a - leftGap, a + rightGap]`, so the gap
interval has size at most `1 + leftGap + rightGap`. -/
theorem card_between_sampled_le_gap {m a : ℕ} (ha : a < m) (z : Fin m → Bool)
    {lo hi : ℕ} (hlo : lo ≤ a) (hhi : a < hi) (hhi_le : hi ≤ m)
    (hno_left : ∀ j : Fin m, lo < j.1 → j.1 ≤ a → z j = false)
    (hno_right : ∀ j : Fin m, a < j.1 → j.1 < hi → z j = false) :
    hi - lo ≤ 1 + leftGap m a z + rightGap m a z := by
  have hL : a - lo ≤ leftGap m a z := by
    unfold leftGap
    have hsub : Finset.range (a - lo) ⊆
        (Finset.range a).filter
          (fun d ↦ ∀ j : Fin m, a - d ≤ j.1 → j.1 ≤ a → z j = false) := by
      intro d hd
      rw [Finset.mem_range] at hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj1 hj2 ↦ ?_⟩
      exact hno_left j (by omega) hj2
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hR : hi - a - 1 ≤ rightGap m a z := by
    unfold rightGap
    have hsub : Finset.range (hi - a - 1) ⊆
        (Finset.range (m - a - 1)).filter
          (fun d ↦ ∀ j : Fin m, a + 1 ≤ j.1 → j.1 ≤ a + 1 + d → z j = false) := by
      intro d hd
      rw [Finset.mem_range] at hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj1 hj2 ↦ ?_⟩
      exact hno_right j (by omega) (by omega)
    simpa [Finset.card_range] using Finset.card_le_card hsub
  omega

/-- Helper: for any subset `S : Finset (Fin m)` and `p : I`, the probability that all coins in `S`
come up `false` is `(1 - p) ^ S.card`. -/
private theorem pi_coin_all_false (m : ℕ) (p : I) (S : Finset (Fin m)) :
    (∑ z : Fin m → Bool,
      if ∀ j ∈ S, z j = false then ((pi fun _ : Fin m ↦ coin p) z).toReal else 0) =
      (1 - (p : ℝ)) ^ S.card := by
  classical
  have hprod : (∑ z : Fin m → Bool,
        if ∀ j ∈ S, z j = false then ((pi fun _ : Fin m ↦ coin p) z).toReal else 0) =
      ∏ i : Fin m, ∑ b : Bool,
        if i ∈ S ∧ b = true then (0 : ℝ) else (coin p b).toReal := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : ∀ j ∈ S, z j = false
    · rw [ite_eq_left hz, pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hnot : ¬ (i ∈ S ∧ z i = true) := fun ⟨hi, hzt⟩ ↦ by simp [hz i hi] at hzt
      rw [ite_eq_right hnot]
    · rw [ite_eq_right hz]
      push Not at hz
      rcases hz with ⟨j, hjS, hzj⟩
      have hzt : z j = true := by cases h : z j <;> simp_all
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_left ⟨hjS, hzt⟩)
  rw [hprod]
  have hfactor : ∀ i : Fin m,
      (∑ b : Bool, if i ∈ S ∧ b = true then (0 : ℝ) else (coin p b).toReal) =
        if i ∈ S then 1 - (p : ℝ) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S
    · simp [hi, coin_apply_toReal]
    · simp [hi, coin_apply_toReal]
  simp only [hfactor, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  congr 1
  have : Finset.univ.filter (fun i : Fin m ↦ i ∈ S) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [this]

/-- Helper geometric sum bound in `ℝ`: for `0 < p ≤ 1`, `∑ d ∈ range k, (1 - p)^(d + 1) ≤ 1 / p`. -/
private theorem sum_one_sub_pow_le_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    (∑ d ∈ Finset.range k, (1 - p) ^ (d + 1)) ≤ 1 / p := by
  have hmul : p * (∑ d ∈ Finset.range k, (1 - p) ^ (d + 1)) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have htel : p * (∑ d ∈ Finset.range (k + 1), (1 - p) ^ (d + 1)) =
          (1 - p) - (1 - p) ^ (k + 2) := by
        clear ih
        induction k with
        | zero => simp; ring
        | succ k ihk =>
          rw [Finset.sum_range_succ, mul_add, ihk]
          ring
      rw [htel]
      have h1 : 0 ≤ (1 - p) ^ (k + 2) := pow_nonneg (sub_nonneg.mpr hp1) _
      linarith
  exact (le_div_iff₀ hp0).mpr (by linarith)

/-- **Expected gap length bound (Section 5, L475)**: for a fixed pivot `a < m` and independent
`coin p` sampling of `Fin m`, `E[1 + leftGap + rightGap] ≤ 1 + 2 / p`. -/
theorem expected_gap_size_le {m a : ℕ} (ha : a < m) (p : I) (hp : 0 < (p : ℝ)) :
    ∑ z : Fin m → Bool,
        ((pi fun _ : Fin m ↦ coin p) z).toReal * ((1 + leftGap m a z + rightGap m a z : ℕ) : ℝ) ≤
      1 + 2 / (p : ℝ) := by
  have hsplit : ∀ z : Fin m → Bool,
      ((1 + leftGap m a z + rightGap m a z : ℕ) : ℝ) =
        1 + (leftGap m a z : ℝ) + (rightGap m a z : ℝ) := by
    intro z; push_cast; ring
  simp_rw [hsplit, mul_add, mul_one, Finset.sum_add_distrib]
  have h1 : ∑ z : Fin m → Bool, ((pi fun _ : Fin m ↦ coin p) z).toReal = 1 := sum_toReal _
  have hL : ∑ z : Fin m → Bool, ((pi fun _ : Fin m ↦ coin p) z).toReal * (leftGap m a z : ℝ) ≤
      1 / (p : ℝ) := by
    have hcard : ∀ z : Fin m → Bool, (leftGap m a z : ℝ) =
        ∑ d ∈ Finset.range a,
          if ∀ j : Fin m, a - d ≤ j.1 → j.1 ≤ a → z j = false then (1 : ℝ) else 0 := by
      intro z
      unfold leftGap
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hper : ∀ d ∈ Finset.range a,
        (∑ z : Fin m → Bool, ((pi fun _ : Fin m ↦ coin p) z).toReal *
          if ∀ j : Fin m, a - d ≤ j.1 → j.1 ≤ a → z j = false then (1 : ℝ) else 0) =
        (1 - (p : ℝ)) ^ (d + 1) := by
      intro d hd
      rw [Finset.mem_range] at hd
      let S : Finset (Fin m) := Finset.univ.filter fun (j : Fin m) ↦ a - d ≤ j.1 ∧ j.1 ≤ a
      have hScard : S.card = d + 1 := by
        rw [← Finset.card_range (d + 1)]
        refine Finset.card_bij (fun (j : Fin m) _ ↦ j.1 - (a - d)) ?_ ?_ ?_
        · intro j hj
          have hjb := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨a - d + k, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
            by dsimp only; omega⟩
      have hev : ∀ z : Fin m → Bool,
          (∀ j : Fin m, a - d ≤ j.1 → j.1 ≤ a → z j = false) ↔ ∀ j ∈ S, z j = false := by
        intro z
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
      simp_rw [mul_ite, mul_one, mul_zero, hev]
      have hval := pi_coin_all_false m p S
      rw [hScard] at hval
      rw [← hval]
    rw [Finset.sum_congr rfl hper]
    exact sum_one_sub_pow_le_inv hp p.2.2 a
  have hR : ∑ z : Fin m → Bool, ((pi fun _ : Fin m ↦ coin p) z).toReal * (rightGap m a z : ℝ) ≤
      1 / (p : ℝ) := by
    have hcard : ∀ z : Fin m → Bool, (rightGap m a z : ℝ) =
        ∑ d ∈ Finset.range (m - a - 1),
          if ∀ j : Fin m, a + 1 ≤ j.1 → j.1 ≤ a + 1 + d → z j = false then (1 : ℝ) else 0 := by
      intro z
      unfold rightGap
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hper : ∀ d ∈ Finset.range (m - a - 1),
        (∑ z : Fin m → Bool, ((pi fun _ : Fin m ↦ coin p) z).toReal *
          if ∀ j : Fin m, a + 1 ≤ j.1 → j.1 ≤ a + 1 + d → z j = false then (1 : ℝ) else 0) =
        (1 - (p : ℝ)) ^ (d + 1) := by
      intro d hd
      rw [Finset.mem_range] at hd
      let S : Finset (Fin m) := Finset.univ.filter fun (j : Fin m) ↦ a + 1 ≤ j.1 ∧ j.1 ≤ a + 1 + d
      have hScard : S.card = d + 1 := by
        rw [← Finset.card_range (d + 1)]
        refine Finset.card_bij (fun (j : Fin m) _ ↦ j.1 - (a + 1)) ?_ ?_ ?_
        · intro j hj
          have hjb := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨a + 1 + k, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
            by dsimp only; omega⟩
      have hev : ∀ z : Fin m → Bool,
          (∀ j : Fin m, a + 1 ≤ j.1 → j.1 ≤ a + 1 + d → z j = false) ↔ ∀ j ∈ S, z j = false := by
        intro z
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
      simp_rw [mul_ite, mul_one, mul_zero, hev]
      have hval := pi_coin_all_false m p S
      rw [hScard] at hval
      rw [← hval]
    rw [Finset.sum_congr rfl hper]
    exact sum_one_sub_pow_le_inv hp p.2.2 (m - a - 1)
  have h2p : (1 : ℝ) / (p : ℝ) + 1 / (p : ℝ) = 2 / (p : ℝ) := by ring
  linarith

end SampleAndGapLength

end Papers.arxiv_2205_15912
