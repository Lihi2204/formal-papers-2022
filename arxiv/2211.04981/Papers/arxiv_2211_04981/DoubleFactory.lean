module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04981.BernsteinEnvelope
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linear Doubling Bernoulli Factory (`p ↦ 2p`)

This module instantiates `BernsteinEnvelope.DyadicEnvelope` with the concave capped-doubling lower
envelope `min (2x) (1 - 2ε)` and the convex bump upper envelope to build an exact linear doubling
factory `doubleFactory : CoinAlgorithm Bool` mapping `Bern(p)` to `Bern(2p)` on `[0, 1/2 - 2ε]`
for any `0 < ε < 1/4`, with a uniform exponential trial-count tail.

## Main definitions

* `Papers.arxiv_2211_04981.BernsteinEnvelope.doubleEnvelope`: certified `DyadicEnvelope` for
  `p ↦ 2 * p` on `[0, 1/2 - 2 * ε]`.
* `Papers.arxiv_2211_04981.BernsteinEnvelope.doubleFactory`: `CoinAlgorithm Bool` realizing
  `doubleEnvelope`.

## Main results

* `doubleFactory_hasExpTail`: uniform exponential trial-count tail on `[0, 1/2 - 2 * ε]`.
* `doubleFactory_generates`: exact simulation of `Bern(2 * p)` for all `p ∈ [0, 1/2 - 2 * ε]`.
-/

public section

open scoped ENNReal unitInterval BigOperators
open Filter Topology Finset

namespace Papers.arxiv_2211_04981

namespace BernsteinEnvelope

private def capDouble (ε x : ℝ) : ℝ :=
  min (2 * x) (1 - 2 * ε)

private noncomputable def bumpW (ε x : ℝ) : ℝ :=
  max 0 (x - (1 / 2 - 7 * ε / 4))

private theorem capDouble_abs_sub_le (ε x y : ℝ) :
    |capDouble ε x - capDouble ε y| ≤ 2 * |x - y| := by
  dsimp [capDouble]
  rw [abs_le]
  have h1 := le_abs_self (x - y)
  have h2 := neg_le_abs (x - y)
  constructor <;>
    (cases le_total (2 * x) (1 - 2 * ε) <;> cases le_total (2 * y) (1 - 2 * ε) <;>
      simp_all <;> linarith)

private theorem hgAvg_capDouble_le {ε : ℝ} {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    hgAvg n (fun i ↦ capDouble ε ((i : ℝ) / n)) k ≤
      capDouble ε ((k : ℝ) / (2 * n)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  refine le_min ?_ ?_
  · calc
      hgAvg n (fun i ↦ capDouble ε ((i : ℝ) / n)) k
          ≤ hgAvg n (fun i ↦ 2 * ((i : ℝ) / n)) k := hgAvg_mono fun i _ ↦ min_le_left _ _
      _ = (2 / (n : ℝ)) * hgAvg n (fun i ↦ (i : ℝ)) k := by
            rw [hgAvg_eq_sum, hgAvg_eq_sum, mul_sum]
            exact sum_congr rfl fun i _ ↦ by ring
      _ = 2 * ((k : ℝ) / (2 * n)) := by rw [hgAvg_linear hk]; field_simp [hn_pos.ne']
  · calc
      hgAvg n (fun i ↦ capDouble ε ((i : ℝ) / n)) k
          ≤ hgAvg n (fun _ ↦ 1 - 2 * ε) k := hgAvg_mono fun i _ ↦ min_le_right _ _
      _ = 1 - 2 * ε := hgAvg_const hk _

private theorem bumpW_le_hgAvg {ε : ℝ} {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    bumpW ε ((k : ℝ) / (2 * n)) ≤ hgAvg n (fun i ↦ bumpW ε ((i : ℝ) / n)) k := by
  have hn_pos : (0 : ℝ) < n := by positivity
  refine max_le (sum_nonneg fun i _ ↦ mul_nonneg (hgWeight_nonneg n k i) (le_max_left _ _)) ?_
  calc
    (k : ℝ) / (2 * n) - (1 / 2 - 7 * ε / 4)
        = (1 / (n : ℝ)) * hgAvg n (fun i ↦ (i : ℝ)) k -
            hgAvg n (fun _ ↦ 1 / 2 - 7 * ε / 4) k := by
          rw [hgAvg_linear hk, hgAvg_const hk]; field_simp [hn_pos.ne']
    _ = hgAvg n (fun i ↦ (i : ℝ) / n - (1 / 2 - 7 * ε / 4)) k := by
          rw [hgAvg_sub (f := fun i ↦ (i : ℝ) / n)]; congr 1
          rw [hgAvg_eq_sum, hgAvg_eq_sum, mul_sum]
          exact sum_congr rfl fun i _ ↦ by field_simp [hn_pos.ne']
    _ ≤ hgAvg n (fun i ↦ bumpW ε ((i : ℝ) / n)) k := hgAvg_mono fun i _ ↦ le_max_right _ _

private theorem two_mul_add_one_le_exp {c : ℝ} {n : ℕ} (hc : 0 < c) (hn : 1 ≤ n)
    (hbig : 6 / c ^ 2 ≤ n) :
    2 * (n : ℝ) + 1 ≤ Real.exp (c * n) := by
  have hx : 0 ≤ c * (n : ℝ) := by positivity
  have hexp := Real.sum_le_exp_of_nonneg hx 3
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hexp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : 3 * (n : ℝ) ≤ (c * n) ^ 2 / 2 := by
    have h1 : 6 ≤ (n : ℝ) * c ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc)).mp hbig
    nlinarith
  linarith

/-- Certified dyadic Bernstein envelope for `p ↦ 2 * p` on `[0, 1/2 - 2 * ε]`. -/
noncomputable def doubleEnvelope {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) : DyadicEnvelope :=
  let n₀ : ℕ := Nat.ceil (256 / ε ^ 4) + 1
  let c₀ : ℝ := ε ^ 2 / 4
  have hn₀_pos : 1 ≤ n₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hc₀_pos : 0 < c₀ := by positivity
  have hn₀_ge : 256 / ε ^ 4 ≤ (n₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  have hc₀n₀_ge : 8 / ε ≤ c₀ * (n₀ : ℝ) := by
    have h1 : 64 / ε ^ 2 ≤ c₀ * (n₀ : ℝ) := by
      have : c₀ * (256 / ε ^ 4) = 64 / ε ^ 2 := by dsimp [c₀]; field_simp [hε0.ne']; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hn₀_ge hc₀_pos.le
    have h2 : 8 / ε ≤ 64 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith
    exact le_trans h2 h1
  have hη_le : ∀ m, 8 * Real.exp (-c₀ * (dyadicSize n₀ m : ℝ)) ≤ ε := by
    intro m
    have hnm : (n₀ : ℝ) ≤ dyadicSize n₀ m := by
      exact_mod_cast le_dyadicSize n₀ m
    have hcn : 8 / ε ≤ c₀ * dyadicSize n₀ m :=
      le_trans hc₀n₀_ge (mul_le_mul_of_nonneg_left hnm hc₀_pos.le)
    have hcn_pos : 0 < c₀ * dyadicSize n₀ m := lt_of_lt_of_le (by positivity) hcn
    have hexp_inv : Real.exp (-c₀ * dyadicSize n₀ m) ≤ 1 / (c₀ * dyadicSize n₀ m) := by
      rw [show -c₀ * dyadicSize n₀ m = -(c₀ * dyadicSize n₀ m) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ hcn_pos (by linarith [Real.add_one_le_exp (c₀ * dyadicSize n₀ m)])
    calc
      8 * Real.exp (-c₀ * dyadicSize n₀ m)
          ≤ 8 * (1 / (c₀ * dyadicSize n₀ m)) := mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
      _ = 8 / (c₀ * dyadicSize n₀ m) := by ring
      _ ≤ 8 / (8 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcn
      _ = ε := by field_simp [hε0.ne']
  have hβ_le : ∀ m, 16 / (ε * Real.sqrt (dyadicSize n₀ m)) ≤ ε := by
    intro m
    have hnm : 256 / ε ^ 4 ≤ (dyadicSize n₀ m : ℝ) := by
      refine le_trans hn₀_ge ?_
      exact_mod_cast le_dyadicSize n₀ m
    have hrt : 16 / ε ^ 2 ≤ Real.sqrt (dyadicSize n₀ m) := by
      rw [show (16 : ℝ) / ε ^ 2 = Real.sqrt (256 / ε ^ 4) by
        rw [Real.sqrt_div (by norm_num),
          show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hnm
    have hrt_pos : 0 < Real.sqrt (dyadicSize n₀ m) := lt_of_lt_of_le (by positivity) hrt
    rw [div_le_iff₀ (mul_pos hε0 hrt_pos)]
    have := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hrt
    linarith
  { n₀ := n₀
    hn₀ := hn₀_pos
    a := fun m k ↦ capDouble ε ((k : ℝ) / dyadicSize n₀ m)
    b := fun m k ↦
      capDouble ε ((k : ℝ) / dyadicSize n₀ m) +
        8 * Real.exp (-c₀ * (dyadicSize n₀ m : ℝ)) +
        (16 / (ε * Real.sqrt (dyadicSize n₀ m))) * bumpW ε ((k : ℝ) / dyadicSize n₀ m)
    a_nonneg := fun m k _ ↦ le_min (by positivity) (by linarith)
    a_le_b := fun m k _ ↦ by
      have h1 : 0 ≤ 8 * Real.exp (-c₀ * (dyadicSize n₀ m : ℝ)) := by positivity
      have h2 : 0 ≤ (16 / (ε * Real.sqrt (dyadicSize n₀ m))) *
          bumpW ε ((k : ℝ) / dyadicSize n₀ m) :=
        mul_nonneg (by positivity) (le_max_left _ _)
      linarith
    b_le_one := fun m k hk ↦ by
      have hn_pos : (0 : ℝ) < dyadicSize n₀ m := by exact_mod_cast dyadicSize_pos hn₀_pos m
      have hx_le : (k : ℝ) / dyadicSize n₀ m ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hk
      have hW_le : bumpW ε ((k : ℝ) / dyadicSize n₀ m) ≤ 1 := max_le zero_le_one (by linarith)
      have hF_le : capDouble ε ((k : ℝ) / dyadicSize n₀ m) ≤ 1 - 2 * ε := min_le_right _ _
      have hβ_term : (16 / (ε * Real.sqrt (dyadicSize n₀ m))) *
          bumpW ε ((k : ℝ) / dyadicSize n₀ m) ≤ ε :=
        le_trans (mul_le_of_le_one_right (by positivity) hW_le) (hβ_le m)
      linarith [hη_le m]
    a_mono := fun m k hk ↦ by
      rw [dyadicSize_succ] at hk ⊢
      simpa [Nat.cast_mul, Nat.cast_ofNat] using
        hgAvg_capDouble_le (ε := ε) (dyadicSize_pos hn₀_pos m) hk
    b_mono := fun m k hk ↦ by
      set n := dyadicSize n₀ m
      have hn1 : 1 ≤ n := dyadicSize_pos hn₀_pos m
      have hn_pos : (0 : ℝ) < n := by positivity
      have hk2n : k ≤ 2 * n := by rwa [dyadicSize_succ] at hk
      set x : ℝ := (k : ℝ) / (2 * n)
      have h2n_cast : ((dyadicSize n₀ (m + 1) : ℕ) : ℝ) = 2 * (n : ℝ) := by
        rw [dyadicSize_succ]; push_cast; rfl
      rw [h2n_cast, hgAvg_add, hgAvg_add, hgAvg_const hk2n, hgAvg_mul_const]
      set η := 8 * Real.exp (-c₀ * (n : ℝ))
      set η' := 8 * Real.exp (-c₀ * (2 * (n : ℝ)))
      set β := 16 / (ε * Real.sqrt n)
      set β' := 16 / (ε * Real.sqrt (2 * n))
      have hW_conv : bumpW ε x ≤ hgAvg n (fun i ↦ bumpW ε ((i : ℝ) / n)) k :=
        bumpW_le_hgAvg hn1 hk2n
      have hβ_pos : 0 ≤ β := by positivity
      have hβ'_le : β' ≤ β := by
        dsimp [β, β']
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos hε0 (Real.sqrt_pos.mpr hn_pos))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hε0.le)
      have hβ_diff : (β - β') * (ε / 4) ≥ 1 / Real.sqrt n := by
        have hrt2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
          rw [show (4 : ℝ) / 3 = Real.sqrt ((4 / 3) ^ 2) by
            rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hinv : 1 / Real.sqrt 2 ≤ 3 / 4 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
        have hβ'_eq : β' = β * (1 / Real.sqrt 2) := by
          dsimp [β, β']
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hε0.ne', (Real.sqrt_pos.mpr hn_pos).ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        have hsub : β - β' ≥ β / 4 := by
          rw [hβ'_eq]
          have := mul_le_mul_of_nonneg_left hinv hβ_pos
          linarith
        calc
          (β - β') * (ε / 4) ≥ (β / 4) * (ε / 4) :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
          _ = 1 / Real.sqrt n := by
                dsimp [β]; field_simp [hε0.ne', (Real.sqrt_pos.mpr hn_pos).ne']; norm_num
      have hη_diff : 4 * Real.exp (-c₀ * n) ≤ η - η' := by
        have hc₀n_ge1 : (1 : ℝ) ≤ c₀ * n := by
          have hnm : (n₀ : ℝ) ≤ n := by
            dsimp [n]
            exact_mod_cast le_dyadicSize n₀ m
          have h1 : 8 / ε ≤ c₀ * n := le_trans hc₀n₀_ge (mul_le_mul_of_nonneg_left hnm hc₀_pos.le)
          have h2 : (1 : ℝ) ≤ 8 / ε := by rw [one_le_div hε0]; linarith
          exact le_trans h2 h1
        have hexp_half : Real.exp (-c₀ * n) ≤ 1 / 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp (c₀ * n) := by linarith [Real.add_one_le_exp (c₀ * n)]
          rw [show -c₀ * (n : ℝ) = -(c₀ * n) by ring, Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) h1
        have hη'_eq : η' = 8 * (Real.exp (-c₀ * n) * Real.exp (-c₀ * n)) := by
          dsimp [η']
          rw [← Real.exp_add]; congr 2; ring
        have hη'_le : η' ≤ 4 * Real.exp (-c₀ * n) := by
          rw [hη'_eq]
          have := mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos (-c₀ * n)).le
          linarith
        dsimp [η]; linarith
      have htail_bound : 2 * (2 * (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * (ε / 2) ^ 2)) ≤
          4 * Real.exp (-c₀ * n) := by
        have hbig : 6 / c₀ ^ 2 ≤ (n : ℝ) := by
          have h6 : 6 / c₀ ^ 2 = 96 / ε ^ 4 := by dsimp [c₀]; field_simp [hε0.ne']; ring
          have hnm : (n₀ : ℝ) ≤ n := by
            dsimp [n]
            exact_mod_cast le_dyadicSize n₀ m
          rw [h6]
          have h96 : 96 / ε ^ 4 ≤ 256 / ε ^ 4 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          exact le_trans (le_trans h96 hn₀_ge) hnm
        have hexp_ge := two_mul_add_one_le_exp hc₀_pos hn1 hbig
        have hprod : (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * (ε / 2) ^ 2) ≤
            Real.exp (-c₀ * n) := by
          have heq : -2 * (n : ℝ) * (ε / 2) ^ 2 = -(c₀ * n) + (-c₀ * n) := by dsimp [c₀]; ring
          rw [heq, Real.exp_add, Real.exp_neg]
          calc
            (2 * (n : ℝ) + 1) * ((Real.exp (c₀ * n))⁻¹ * Real.exp (-c₀ * n))
                ≤ Real.exp (c₀ * n) * ((Real.exp (c₀ * n))⁻¹ * Real.exp (-c₀ * n)) :=
                  mul_le_mul_of_nonneg_right hexp_ge (by positivity)
            _ = Real.exp (-c₀ * n) := by
                  rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
        linarith
      by_cases hband : 1 / 2 - 3 * ε / 2 ≤ x ∧ x ≤ 1 / 2 - ε / 2
      · have hW_ge : ε / 4 ≤ bumpW ε x := le_trans (by linarith [hband.1]) (le_max_right 0 _)
        have hlip : capDouble ε x - hgAvg n (fun i ↦ capDouble ε ((i : ℝ) / n)) k ≤
            1 / Real.sqrt n := by
          have hdiff : capDouble ε x - hgAvg n (fun i ↦ capDouble ε ((i : ℝ) / n)) k =
              ∑ i ∈ range (n + 1), hgWeight n k i *
                (capDouble ε x - capDouble ε ((i : ℝ) / n)) := by
            rw [hgAvg_eq_sum]
            simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sum_hgWeight_eq_one hk2n, one_mul]
          rw [hdiff]
          calc
            ∑ i ∈ range (n + 1), hgWeight n k i *
                (capDouble ε x - capDouble ε ((i : ℝ) / n))
                ≤ ∑ i ∈ range (n + 1), hgWeight n k i * (2 * |(i : ℝ) / n - x|) := by
                  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hgWeight_nonneg n k i)
                  calc capDouble ε x - capDouble ε ((i : ℝ) / n)
                      ≤ |capDouble ε x - capDouble ε ((i : ℝ) / n)| := le_abs_self _
                    _ ≤ 2 * |x - (i : ℝ) / n| := capDouble_abs_sub_le ε _ _
                    _ = 2 * |(i : ℝ) / n - x| := by rw [abs_sub_comm]
            _ = 2 * ∑ i ∈ range (n + 1), hgWeight n k i * |(i : ℝ) / n - x| := by
                  rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
            _ ≤ 2 * (1 / (2 * Real.sqrt n)) :=
                  mul_le_mul_of_nonneg_left (hgAvg_l1_le hn1 hk2n) (by norm_num)
            _ = 1 / Real.sqrt n := by ring
        have h1 : (β - β') * (ε / 4) ≤ (β - β') * bumpW ε x :=
          mul_le_mul_of_nonneg_left hW_ge (by linarith)
        have h2 : β * bumpW ε x ≤ β * hgAvg n (fun i ↦ bumpW ε ((i : ℝ) / n)) k :=
          mul_le_mul_of_nonneg_left hW_conv hβ_pos
        linarith [Real.exp_pos (-c₀ * n)]
      · have hW_mono : β' * bumpW ε x ≤ β * hgAvg n (fun i ↦ bumpW ε ((i : ℝ) / n)) k :=
          le_trans (mul_le_mul_of_nonneg_right hβ'_le (le_max_left _ _))
            (mul_le_mul_of_nonneg_left hW_conv hβ_pos)
        have hF_loss : capDouble ε x - hgAvg n (fun i ↦ capDouble ε ((i : ℝ) / n)) k ≤
            4 * Real.exp (-c₀ * n) := by
          have hcases : x < 1 / 2 - 3 * ε / 2 ∨ 1 / 2 - ε / 2 < x := by
            by_contra h; push Not at h; exact hband h
          have htail := hgWeight_tail_le hn1 hk2n (t := ε / 2) (by positivity)
          rcases hcases with hleft | hright
          · have hFx : capDouble ε x = 2 * x := min_eq_left (by linarith)
            have hdiff : capDouble ε x - hgAvg n (fun i ↦ capDouble ε ((i : ℝ) / n)) k =
                ∑ i ∈ range (n + 1), hgWeight n k i *
                  (2 * ((i : ℝ) / n) - capDouble ε ((i : ℝ) / n)) := by
              rw [hFx]
              have h2x : 2 * x = ∑ i ∈ range (n + 1), hgWeight n k i * (2 * ((i : ℝ) / n)) := by
                have hm := hgAvg_linear hk2n
                rw [hgAvg_eq_sum] at hm
                dsimp [x]
                calc
                  2 * ((k : ℝ) / (2 * n)) = (2 / (n : ℝ)) * ((k : ℝ) / 2) := by
                        field_simp [hn_pos.ne']
                  _ = (2 / (n : ℝ)) * ∑ i ∈ range (n + 1), hgWeight n k i * (i : ℝ) := by rw [hm]
                  _ = ∑ i ∈ range (n + 1), hgWeight n k i * (2 * ((i : ℝ) / n)) := by
                        rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
              rw [h2x, hgAvg_eq_sum, ← sum_sub_distrib]
              exact sum_congr rfl fun i _ ↦ by ring
            rw [hdiff]
            calc
              ∑ i ∈ range (n + 1), hgWeight n k i *
                  (2 * ((i : ℝ) / n) - capDouble ε ((i : ℝ) / n))
                  ≤ ∑ i ∈ (range (n + 1)).filter (fun i : ℕ ↦ ε / 2 ≤ |(i : ℝ) / n - x|),
                      hgWeight n k i * 2 := by
                    rw [← sum_filter_add_sum_filter_not (range (n + 1))
                      (fun i : ℕ ↦ ε / 2 ≤ |(i : ℝ) / n - x|)]
                    have hzero : ∑ i ∈ (range (n + 1)).filter
                        (fun i : ℕ ↦ ¬ ε / 2 ≤ |(i : ℝ) / n - x|),
                        hgWeight n k i * (2 * ((i : ℝ) / n) - capDouble ε ((i : ℝ) / n)) = 0 := by
                      refine sum_eq_zero fun i hi ↦ ?_
                      have hlt : |(i : ℝ) / n - x| < ε / 2 := not_le.mp (mem_filter.mp hi).2
                      have hi_lt : (i : ℝ) / n < 1 / 2 - ε := by linarith [(abs_lt.mp hlt).2]
                      rw [show capDouble ε ((i : ℝ) / n) = 2 * ((i : ℝ) / n) from
                        min_eq_left (by linarith), sub_self, mul_zero]
                    rw [hzero, add_zero]
                    refine sum_le_sum fun i hi ↦
                      mul_le_mul_of_nonneg_left ?_ (hgWeight_nonneg n k i)
                    have hin : (i : ℝ) / n ≤ 1 := by
                      rw [div_le_one hn_pos]
                      exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1)
                    have hFnn : 0 ≤ capDouble ε ((i : ℝ) / n) :=
                      le_min (by positivity) (by linarith)
                    linarith
              _ = 2 * ∑ i ∈ (range (n + 1)).filter (fun i : ℕ ↦ ε / 2 ≤ |(i : ℝ) / n - x|),
                    hgWeight n k i := by rw [← sum_mul, mul_comm]
              _ ≤ 2 * (2 * (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * (ε / 2) ^ 2)) :=
                    mul_le_mul_of_nonneg_left htail (by norm_num)
              _ ≤ 4 * Real.exp (-c₀ * n) := htail_bound
          · have hFx : capDouble ε x = 1 - 2 * ε := min_eq_right (by linarith)
            have hdiff : capDouble ε x - hgAvg n (fun i ↦ capDouble ε ((i : ℝ) / n)) k =
                ∑ i ∈ range (n + 1), hgWeight n k i *
                  (1 - 2 * ε - capDouble ε ((i : ℝ) / n)) := by
              rw [hFx, hgAvg_eq_sum]
              simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sum_hgWeight_eq_one hk2n, one_mul]
            rw [hdiff]
            calc
              ∑ i ∈ range (n + 1), hgWeight n k i *
                  (1 - 2 * ε - capDouble ε ((i : ℝ) / n))
                  ≤ ∑ i ∈ (range (n + 1)).filter (fun i : ℕ ↦ ε / 2 ≤ |(i : ℝ) / n - x|),
                      hgWeight n k i * 2 := by
                    rw [← sum_filter_add_sum_filter_not (range (n + 1))
                      (fun i : ℕ ↦ ε / 2 ≤ |(i : ℝ) / n - x|)]
                    have hzero : ∑ i ∈ (range (n + 1)).filter
                        (fun i : ℕ ↦ ¬ ε / 2 ≤ |(i : ℝ) / n - x|),
                        hgWeight n k i * (1 - 2 * ε - capDouble ε ((i : ℝ) / n)) = 0 := by
                      refine sum_eq_zero fun i hi ↦ ?_
                      have hlt : |(i : ℝ) / n - x| < ε / 2 := not_le.mp (mem_filter.mp hi).2
                      have hi_gt : 1 / 2 - ε < (i : ℝ) / n := by linarith [(abs_lt.mp hlt).1]
                      rw [show capDouble ε ((i : ℝ) / n) = 1 - 2 * ε from
                        min_eq_right (by linarith), sub_self, mul_zero]
                    rw [hzero, add_zero]
                    refine sum_le_sum fun i hi ↦
                      mul_le_mul_of_nonneg_left ?_ (hgWeight_nonneg n k i)
                    have hFnn : 0 ≤ capDouble ε ((i : ℝ) / n) :=
                      le_min (by positivity) (by linarith)
                    linarith
              _ = 2 * ∑ i ∈ (range (n + 1)).filter (fun i : ℕ ↦ ε / 2 ≤ |(i : ℝ) / n - x|),
                    hgWeight n k i := by rw [← sum_mul, mul_comm]
              _ ≤ 2 * (2 * (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * (ε / 2) ^ 2)) :=
                    mul_le_mul_of_nonneg_left htail (by norm_num)
              _ ≤ 4 * Real.exp (-c₀ * n) := htail_bound
        linarith }

/-- Exact Bernoulli factory doubling `p ↦ 2 * p` on `[0, 1/2 - 2 * ε]` with exponential tail. -/
noncomputable def doubleFactory {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) : CoinAlgorithm Bool :=
  (doubleEnvelope hε0 hε1).toAlgorithm

private theorem doubleEnvelope_gap_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (p : I)
    (hp : (p : ℝ) ≤ 1 / 2 - 2 * ε) (m : ℕ) :
    let E := doubleEnvelope hε0 hε1
    bernEval (dyadicSize E.n₀ m) (fun k ↦ E.b m k - E.a m k) p ≤
      9 * (Real.exp (-(ε ^ 2 / 8))) ^ (dyadicSize E.n₀ m) := by
  intro E
  set n := dyadicSize E.n₀ m
  have hn1 : 1 ≤ n := dyadicSize_pos E.hn₀ m
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdiff : ∀ k, E.b m k - E.a m k =
      8 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) +
        (16 / (ε * Real.sqrt n)) * bumpW ε ((k : ℝ) / n) := by
    intro k
    have hn_eq : dyadicSize (Nat.ceil (256 / ε ^ 4) + 1) m = n := rfl
    dsimp only [E, doubleEnvelope]
    rw [hn_eq]; ring
  have hβ_le1 : 16 / (ε * Real.sqrt n) ≤ 1 := by
    have hn₀_ge : 256 / ε ^ 4 ≤ (n : ℝ) := by
      have h1 : 256 / ε ^ 4 ≤ (E.n₀ : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
      have h2 : (E.n₀ : ℝ) ≤ n := by
        dsimp [n]
        exact_mod_cast le_dyadicSize E.n₀ m
      exact le_trans h1 h2
    have hrt : 16 / ε ^ 2 ≤ Real.sqrt n := by
      rw [show (16 : ℝ) / ε ^ 2 = Real.sqrt (256 / ε ^ 4) by
        rw [Real.sqrt_div (by norm_num),
          show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hn₀_ge
    have hβ_le_ε : 16 / (ε * Real.sqrt n) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hε0 (Real.sqrt_pos.mpr hn_pos))]
      have := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hrt
      linarith
    linarith
  have hW_exp : bernEval n (fun k ↦ bumpW ε ((k : ℝ) / n)) p ≤
      Real.exp (-(ε ^ 2 / 8) * (n : ℝ)) := by
    rw [bernEval_eq_sum]
    rw [← sum_filter_add_sum_filter_not (range (n + 1))
      (fun k : ℕ ↦ (ε / 4) * n ≤ (k : ℝ) - n * (p : ℝ))]
    have hzero : ∑ k ∈ (range (n + 1)).filter
        (fun k : ℕ ↦ ¬ (ε / 4) * n ≤ (k : ℝ) - n * (p : ℝ)),
        binomProb n p k * bumpW ε ((k : ℝ) / n) = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hlt : (k : ℝ) - n * (p : ℝ) < (ε / 4) * n := not_le.mp (mem_filter.mp hk).2
      have hdiv : (k : ℝ) / n < 1 / 2 - 7 * ε / 4 := by
        have : (k : ℝ) / n < (p : ℝ) + ε / 4 := by rw [div_lt_iff₀ hn_pos]; linarith
        linarith
      rw [show bumpW ε ((k : ℝ) / n) = 0 from max_eq_left (by linarith), mul_zero]
    rw [hzero, add_zero]
    calc
      ∑ k ∈ (range (n + 1)).filter (fun k : ℕ ↦ (ε / 4) * n ≤ (k : ℝ) - n * (p : ℝ)),
          binomProb n p k * bumpW ε ((k : ℝ) / n)
          ≤ ∑ k ∈ (range (n + 1)).filter (fun k : ℕ ↦ (ε / 4) * n ≤ (k : ℝ) - n * (p : ℝ)),
              binomProb n p k := by
            refine sum_le_sum fun k hk ↦ mul_le_of_le_one_right (binomProb_nonneg p.2.1 p.2.2) ?_
            have hkn : (k : ℝ) / n ≤ 1 := by
              rw [div_le_one hn_pos]
              exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
            exact max_le zero_le_one (by linarith)
      _ ≤ Real.exp (-2 * ((ε / 4) * n) ^ 2 / n) :=
            Cslib.sum_filter_le_sub_choose_mul_pow_le n p.2.1 p.2.2 (by positivity)
      _ = Real.exp (-(ε ^ 2 / 8) * (n : ℝ)) := by congr 1; field_simp [hn_pos.ne']; ring
  have hsum : bernEval n (fun k ↦ E.b m k - E.a m k) p =
      8 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) +
        (16 / (ε * Real.sqrt n)) * bernEval n (fun k ↦ bumpW ε ((k : ℝ) / n)) p := by
    simp only [hdiff, bernEval_eq_sum, mul_add, sum_add_distrib, ← sum_mul, sum_binomProb_eq_one,
      one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hsum, ← Real.exp_nat_mul]
  have hexp_le : Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) ≤ Real.exp ((n : ℝ) * -(ε ^ 2 / 8)) := by
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ε ^ 2 * (n : ℝ) := by positivity
    linarith
  have hW_nn : 0 ≤ bernEval n (fun k ↦ bumpW ε ((k : ℝ) / n)) p :=
    sum_nonneg fun k _ ↦ mul_nonneg (binomProb_nonneg p.2.1 p.2.2) (le_max_left _ _)
  have hterm2 : (16 / (ε * Real.sqrt n)) * bernEval n (fun k ↦ bumpW ε ((k : ℝ) / n)) p ≤
      Real.exp ((n : ℝ) * -(ε ^ 2 / 8)) := by
    calc
      (16 / (ε * Real.sqrt n)) * bernEval n (fun k ↦ bumpW ε ((k : ℝ) / n)) p
          ≤ 1 * bernEval n (fun k ↦ bumpW ε ((k : ℝ) / n)) p :=
            mul_le_mul_of_nonneg_right hβ_le1 hW_nn
      _ = bernEval n (fun k ↦ bumpW ε ((k : ℝ) / n)) p := one_mul _
      _ ≤ Real.exp (-(ε ^ 2 / 8) * (n : ℝ)) := hW_exp
      _ = Real.exp ((n : ℝ) * -(ε ^ 2 / 8)) := by congr 1; ring
  linarith

/-- Uniform exponential trial-count tail for `doubleFactory` on `[0, 1/2 - 2 * ε]`. -/
theorem doubleFactory_hasExpTail {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ C ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (p : I), (p : ℝ) ≤ 1 / 2 - 2 * ε →
        (doubleFactory hε0 hε1).HasExpTail (Cslib.Probability.PMF.coin p) C ρ := by
  set E := doubleEnvelope hε0 hε1
  set ρ₀ := Real.exp (-(ε ^ 2 / 8))
  have hρ₀0 : 0 < ρ₀ := Real.exp_pos _
  have hρ₀1 : ρ₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith [sq_pos_of_pos hε0])
  have hrt_lt : Real.sqrt ρ₀ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ₀0.le hρ₀1
  refine ⟨max 9 (1 / ρ₀ ^ E.n₀), le_trans (by norm_num) (le_max_left _ _),
    Real.sqrt ρ₀, Real.sqrt_pos.mpr hρ₀0, hrt_lt, fun p hp ↦ ?_⟩
  exact E.toAlgorithm_hasExpTail p (by norm_num : (1 : ℝ) ≤ 9) hρ₀0 hρ₀1
    (doubleEnvelope_gap_le hε0 hε1 p hp)

/-- Exactness of `doubleFactory`: generates `Bern(2 * p)` for every `p ∈ [0, 1/2 - 2 * ε]`. -/
theorem doubleFactory_generates {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (p : I)
    (hp : (p : ℝ) ≤ 1 / 2 - 2 * ε) :
    (doubleFactory hε0 hε1).Generates (Cslib.Probability.PMF.coin p)
      (Cslib.Probability.PMF.coin ⟨2 * (p : ℝ), by linarith [p.2.1], by linarith⟩) := by
  set E := doubleEnvelope hε0 hε1
  obtain ⟨C, _, ρ, hρ0, hρ1, htail⟩ := doubleFactory_hasExpTail hε0 hε1
  have hnone := CoinAlgorithm.tendsto_run_none_of_hasExpTail hρ0.le hρ1 (htail p hp)
  have hρ₀0 : 0 < Real.exp (-(ε ^ 2 / 8)) := Real.exp_pos _
  have hρ₀1 : Real.exp (-(ε ^ 2 / 8)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [sq_pos_of_pos hε0])
  refine E.toAlgorithm_generates p ⟨2 * (p : ℝ), by linarith [p.2.1], by linarith⟩ hnone
    (fun m ↦ ?_) (fun m ↦ ?_) ?_
  · set n := dyadicSize E.n₀ m
    have hn1 : 1 ≤ n := dyadicSize_pos E.hn₀ m
    calc
      bernEval n (E.a m) p ≤ bernEval n (fun k ↦ 2 * ((k : ℝ) / n)) p :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _)
          (binomProb_nonneg p.2.1 p.2.2)
      _ = 2 * bernEval n (fun k ↦ (k : ℝ) / n) p := by
            rw [bernEval_eq_sum, bernEval_eq_sum, mul_sum]
            exact sum_congr rfl fun k _ ↦ by ring
      _ = 2 * (p : ℝ) := by rw [bernEval_div n hn1]
  · set n := dyadicSize E.n₀ m
    have hn1 : 1 ≤ n := dyadicSize_pos E.hn₀ m
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_eq : dyadicSize (Nat.ceil (256 / ε ^ 4) + 1) m = n := rfl
    have hloss : 2 * (p : ℝ) - bernEval n (E.a m) p ≤ 2 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by
      have h2p : 2 * (p : ℝ) = bernEval n (fun k ↦ 2 * ((k : ℝ) / n)) p := by
        calc
          2 * (p : ℝ) = 2 * bernEval n (fun k ↦ (k : ℝ) / n) p := by rw [bernEval_div n hn1]
          _ = bernEval n (fun k ↦ 2 * ((k : ℝ) / n)) p := by
                rw [bernEval_eq_sum, bernEval_eq_sum, mul_sum]
                exact sum_congr rfl fun k _ ↦ by ring
      rw [h2p]
      have hsub : bernEval n (fun k ↦ 2 * ((k : ℝ) / n)) p - bernEval n (E.a m) p =
          ∑ k ∈ range (n + 1), binomProb n p k *
            (2 * ((k : ℝ) / n) - capDouble ε ((k : ℝ) / n)) := by
        simp only [bernEval_eq_sum, E, doubleEnvelope, hn_eq, mul_sub, sum_sub_distrib]
      rw [hsub, ← sum_filter_add_sum_filter_not (range (n + 1))
        (fun k : ℕ ↦ ε * n ≤ (k : ℝ) - n * (p : ℝ))]
      have hzero : ∑ k ∈ (range (n + 1)).filter (fun k : ℕ ↦ ¬ ε * n ≤ (k : ℝ) - n * (p : ℝ)),
          binomProb n p k * (2 * ((k : ℝ) / n) - capDouble ε ((k : ℝ) / n)) = 0 := by
        refine sum_eq_zero fun k hk ↦ ?_
        have hlt : (k : ℝ) - n * (p : ℝ) < ε * n := not_le.mp (mem_filter.mp hk).2
        have hdiv : (k : ℝ) / n < 1 / 2 - ε := by
          have : (k : ℝ) / n < (p : ℝ) + ε := by rw [div_lt_iff₀ hn_pos]; linarith
          linarith
        rw [show capDouble ε ((k : ℝ) / n) = 2 * ((k : ℝ) / n) from min_eq_left (by linarith),
          sub_self, mul_zero]
      rw [hzero, add_zero]
      calc
        ∑ k ∈ (range (n + 1)).filter (fun k : ℕ ↦ ε * n ≤ (k : ℝ) - n * (p : ℝ)),
            binomProb n p k * (2 * ((k : ℝ) / n) - capDouble ε ((k : ℝ) / n))
            ≤ ∑ k ∈ (range (n + 1)).filter (fun k : ℕ ↦ ε * n ≤ (k : ℝ) - n * (p : ℝ)),
                binomProb n p k * 2 := by
              refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
                (binomProb_nonneg p.2.1 p.2.2)
              have hkn : (k : ℝ) / n ≤ 1 := by
                rw [div_le_one hn_pos]
                exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
              have hFnn : 0 ≤ capDouble ε ((k : ℝ) / n) := le_min (by positivity) (by linarith)
              linarith
        _ = 2 * ∑ k ∈ (range (n + 1)).filter (fun k : ℕ ↦ ε * n ≤ (k : ℝ) - n * (p : ℝ)),
              binomProb n p k := by rw [← sum_mul, mul_comm]
        _ ≤ 2 * Real.exp (-2 * (ε * n) ^ 2 / n) :=
              mul_le_mul_of_nonneg_left
                (Cslib.sum_filter_le_sub_choose_mul_pow_le n p.2.1 p.2.2 (by positivity))
                (by norm_num)
        _ ≤ 2 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              rw [show -2 * (ε * n) ^ 2 / n = -2 * ε ^ 2 * n by field_simp [hn_pos.ne']]
              have : 0 ≤ ε ^ 2 * (n : ℝ) := by positivity
              linarith
    have hgap_ge : 8 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) ≤
        bernEval n (E.b m) p - bernEval n (E.a m) p := by
      have hsub : bernEval n (E.b m) p - bernEval n (E.a m) p =
          ∑ k ∈ range (n + 1), binomProb n p k * (E.b m k - E.a m k) := by
        rw [← bernEval_eq_sum, bernEval_sub]
      rw [hsub]
      calc
        8 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ))
            = ∑ k ∈ range (n + 1), binomProb n p k * (8 * Real.exp (-(ε ^ 2 / 4) * (n : ℝ))) := by
              rw [← sum_mul, sum_binomProb_eq_one, one_mul]
        _ ≤ ∑ k ∈ range (n + 1), binomProb n p k * (E.b m k - E.a m k) := by
              refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
                (binomProb_nonneg p.2.1 p.2.2)
              dsimp only [E, doubleEnvelope]
              rw [hn_eq]
              have : 0 ≤ (16 / (ε * Real.sqrt n)) * bumpW ε ((k : ℝ) / n) :=
                mul_nonneg (by positivity) (le_max_left _ _)
              linarith
    linarith [Real.exp_pos (-(ε ^ 2 / 4) * (n : ℝ))]
  · have hpow_tend : Tendsto (fun m : ℕ ↦ 9 * (Real.exp (-(ε ^ 2 / 8))) ^ (dyadicSize E.n₀ m))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun m : ℕ ↦ dyadicSize E.n₀ m) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
          calc b ≤ m := hm
            _ = 1 * m := (one_mul m).symm
            _ ≤ E.n₀ * 2 ^ m := Nat.mul_le_mul E.hn₀ (Nat.le_of_lt Nat.lt_two_pow_self)⟩
      simpa [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀0.le hρ₀1).comp hsub).const_mul 9
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tend
      (fun m ↦ sum_nonneg fun k hk ↦ mul_nonneg (binomProb_nonneg p.2.1 p.2.2)
        (sub_nonneg.mpr (E.a_le_b m k (Nat.lt_succ_iff.mp (mem_range.mp hk)))))
      (doubleEnvelope_gap_le hε0 hε1 p hp)

end BernsteinEnvelope

end Papers.arxiv_2211_04981
