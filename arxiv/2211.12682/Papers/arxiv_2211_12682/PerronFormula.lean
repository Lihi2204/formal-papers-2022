module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lu, Xianchang Meng, "Asymptotic
   estimate on the distance energy of lattices", arXiv:2211.12682,
   https://arxiv.org/abs/2211.12682, DOI: https://doi.org/10.55016/ojs/cdm.v20i2.76744. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2211_12682/README.md.
-/

public import Papers.arxiv_2211_12682.DirichletFactorization
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Karatsuba's Truncated Perron Formula for $r(n)^k$

This module formalizes Lemma 3.3 (`\label{lem-Perron}`, Karatsuba's truncated Perron formula at
half-integers $x = N + 1/2$) and its instantiation on $a_n = r(n)^k$ from Section 3 of Zhipeng Lu
and Xianchang Meng, *Asymptotic estimate on the distance energy of lattices* (`arXiv:2211.12682v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_12682.karatsuba_perron_formula`: Karatsuba's truncated Perron formula at
  half-integers $x = N + 1/2$ with explicit remainder $O(x^b / (T (b - 1)^\alpha) + x A(2x) \log x
  / T)$.
* `Papers.arxiv_2211_12682.exists_karatsuba_perron_bound_twoSqReprCount_pow`: instantiation on
  $a_n = r(n)^k$ with pole order $\alpha = 2^{k-1}$ and divisor-power majorant.

## Source correspondence

* Section 3, Lemma 3.3 (`\label{lem-Perron}`, `main.tex:169-174`): `karatsuba_perron_formula`,
  `exists_karatsuba_perron_bound_twoSqReprCount_pow`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset
open scoped LSeries.notation Topology Real

namespace Papers.arxiv_2211_12682

/-! ### Part 5: Karatsuba's Truncated Perron Formula and $r(n)^k$ Instantiation -/

private theorem half_abs_sub_one_le_abs_log {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2) :
    |u - 1| / 2 ≤ |Real.log u| := by
  by_cases h1 : 1 ≤ u
  · have hu_pos : 0 < u := by linarith
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at hinv
    have hge : (u - 1) / 2 ≤ Real.log u := by
      calc (u - 1) / 2 ≤ (u - 1) / u :=
            div_le_div_of_nonneg_left (by linarith) hu_pos hu2
        _ = 1 - u⁻¹ := by rw [sub_div, div_self hu_pos.ne', one_div]
        _ ≤ Real.log u := by linarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg h1)]; exact hge
  · push Not at h1
    have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    rw [abs_of_neg (by linarith), abs_of_neg (Real.log_neg (by linarith) h1)]; linarith

/-- Karatsuba's truncated Perron formula at half-integer cutoffs $x = N + 1/2$ ($N \ge 1$): if
$\sum_{n=1}^\infty a_n n^{-s}$ converges absolutely on $\mathrm{Re}(s) > 1$, $|a_n| \le A(n)$ for a
positive monotone $A$, and $\sum_{n=1}^\infty |a_n| n^{-\sigma} = O((\sigma - 1)^{-\alpha})$ as
$\sigma \to 1^+$, then for any fixed $b_0 > 1$, uniformly in $1 < b \le b_0$, $T \ge 1$, and
$N \ge 1$, the Perron integral approximates $\sum_{1 \le n \le N} a_n$ within
$O\bigl(x^b / (T (b - 1)^\alpha) + x A(2x) \log x / T\bigr)$. -/
theorem karatsuba_perron_formula {a : ℕ → ℂ} {A : ℝ → ℝ} {α b₀ : ℝ}
    (hconv : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (hA_mono : Monotone A) (hA_pos : ∀ u : ℝ, 0 < u → 0 < A u)
    (ha_le : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ A n) (hα : 0 < α)
    (hDom : (fun σ : ℝ ↦ ∑' n : ℕ, ‖LSeries.term a (σ : ℂ) n‖) =O[𝓝[>] 1]
      (fun σ : ℝ ↦ (σ - 1) ^ (-α)))
    (hb₀ : 1 < b₀) :
    ∃ K > 0, ∀ b : ℝ, 1 < b → b ≤ b₀ → ∀ T : ℝ, 1 ≤ T → ∀ N : ℕ, 1 ≤ N →
      let x : ℝ := (N : ℝ) + 1 / 2
      ‖(∑ n ∈ Finset.Icc 1 N, a n) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in -T..T, LSeries a ((b : ℂ) + (t : ℂ) * Complex.I) *
              TauCeti.perronIntegrand x b t‖ ≤
        K * (x ^ b / (T * (b - 1) ^ α) + x * A (2 * x) * Real.log x / T) := by
  obtain ⟨C₁, hC₁_pos, hC₁_ev⟩ := hDom.exists_pos
  have hC₁_bound := hC₁_ev.bound
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hC₁_bound
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hC₁_bound
  let rδ : ℝ := min (δ₀ / 2) ((b₀ - 1) / 2)
  have hrδ_pos : 0 < rδ := lt_min (half_pos hδ₀_pos) (half_pos (by linarith))
  let Sδ : ℝ := ∑' n : ℕ, ‖LSeries.term a ((1 + rδ : ℝ) : ℂ) n‖
  have hSδ_nn : 0 ≤ Sδ := tsum_nonneg fun _ ↦ norm_nonneg _
  let Cdom : ℝ := max C₁ ((Sδ + 1) * (b₀ - 1) ^ α)
  have hCdom_pos : 0 < Cdom := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  have hdom_all : ∀ b : ℝ, 1 < b → b ≤ b₀ →
      (∑' n : ℕ, ‖LSeries.term a (b : ℂ) n‖) ≤ Cdom * (b - 1) ^ (-α) := by
    intro b hb1 hbb₀
    by_cases hbδ : b < 1 + rδ
    · have hdist : dist b 1 < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        exact (by linarith : b - 1 < rδ).trans ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))
      have h := hδ₀ hdist hb1
      rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
        Real.norm_of_nonneg (by positivity)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hbδ
      have hle_Sδ : (∑' n : ℕ, ‖LSeries.term a (b : ℂ) n‖) ≤ Sδ :=
        Summable.tsum_le_tsum
          (fun n ↦ LSeries.norm_term_le_of_re_le_re a (by simpa using hbδ) n)
          (summable_norm_iff.mpr (hconv (b : ℂ) (by simpa using hb1)))
          (summable_norm_iff.mpr (hconv ((1 + rδ : ℝ) : ℂ) (by simpa using by linarith)))
      have hrpow : 1 ≤ (b₀ - 1) ^ α * (b - 1) ^ (-α) := by
        rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div (by positivity)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hα.le
      calc (∑' n : ℕ, ‖LSeries.term a (b : ℂ) n‖) ≤ Sδ + 1 := by linarith
        _ ≤ (Sδ + 1) * ((b₀ - 1) ^ α * (b - 1) ^ (-α)) :=
            le_mul_of_one_le_right (by positivity) hrpow
        _ ≤ Cdom * (b - 1) ^ (-α) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  let K₁ : ℝ := Cdom / (Real.pi * Real.log 2)
  let K₂ : ℝ := 16 * (2 : ℝ) ^ b₀ * (1 + 2 / Real.log (3 / 2)) / Real.pi
  let K : ℝ := max K₁ K₂
  refine ⟨K, lt_of_lt_of_le (by positivity : 0 < K₁) (le_max_left _ _),
    fun b hb1 hbb₀ T hT N hN ↦ ?_⟩
  intro x
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx_ge : (3 / 2 : ℝ) ≤ x := by dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hceil : ⌈x⌉₊ = N + 1 := by
    refine (Nat.ceil_eq_iff (by omega)).mpr ⟨?_, ?_⟩ <;> (dsimp [x]; push_cast; linarith)
  have hoff : ∀ n : ℕ, a n ≠ 0 → x ≠ (n : ℝ) := fun n _ hxn ↦ by
    have h2 : (2 * N + 1 : ℤ) = 2 * (n : ℤ) := by
      have : (2 : ℝ) * x = 2 * (n : ℝ) := congrArg (2 * ·) hxn
      dsimp [x] at this
      have hcast : ((2 * N + 1 : ℤ) : ℝ) = ((2 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    omega
  have hperron := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le hx_pos (by linarith : 0 < b)
    (by linarith : 0 < T) hoff (hconv (b : ℂ) (by simpa using hb1))
  have hIco_eq : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hceil, hIco_eq, norm_sub_rev] at hperron
  let g : ℕ → ℝ := fun n ↦ ‖a n‖ * ((x / n) ^ b / (Real.pi * T * |Real.log (x / n)|))
  let Snear : Finset ℕ := Finset.filter (fun n : ℕ ↦ N < 2 * n) (Finset.Icc 1 (2 * N))
  have hfar_sum : Summable (fun n : ℕ ↦
      x ^ b / (Real.pi * Real.log 2 * T) * ‖LSeries.term a (b : ℂ) n‖) :=
    (summable_norm_iff.mpr (hconv (b : ℂ) (by simpa using hb1))).mul_left _
  have hnear_sum : Summable (fun n : ℕ ↦ if n ∈ Snear then g n else 0) :=
    summable_of_ne_finset_zero (s := Snear) fun n hn ↦ ite_eq_right hn
  have hg_le : ∀ n : ℕ, g n ≤
      x ^ b / (Real.pi * Real.log 2 * T) * ‖LSeries.term a (b : ℂ) n‖ +
        (if n ∈ Snear then g n else 0) := by
    intro n
    by_cases hnS : n ∈ Snear
    · rw [ite_eq_left hnS]
      exact le_add_of_nonneg_left (by positivity)
    · rw [ite_eq_right hnS, add_zero]
      rcases eq_or_ne n 0 with rfl | hn0; · simp [g]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hlog_ge : Real.log 2 ≤ |Real.log (x / n)| := by
        simp only [Snear, Finset.mem_filter, Finset.mem_Icc, not_and, not_lt] at hnS
        by_cases hn2N : n ≤ 2 * N
        · have h2n : 2 * n ≤ N := hnS ⟨Nat.one_le_iff_ne_zero.mpr hn0, hn2N⟩
          have hge2 : 2 ≤ x / n := by
            rw [le_div_iff₀ hn_pos]; dsimp [x]
            have : (2 * n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2n
            linarith
          exact (Real.log_le_log two_pos hge2).trans (le_abs_self _)
        · have hge2x : 2 * x ≤ (n : ℝ) := by
            have : 2 * N + 1 ≤ n := by omega
            dsimp [x]; have : (2 * N + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          have hle_half : x / n ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
          have hle := Real.log_le_log (div_pos hx_pos hn_pos) hle_half
          rw [one_div, Real.log_inv] at hle
          rw [abs_of_nonpos (by linarith)]; linarith
      rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.ofReal_re]
      dsimp [g]; rw [Real.div_rpow hx_pos.le hn_pos.le]
      calc ‖a n‖ * (x ^ b / (n : ℝ) ^ b / (Real.pi * T * |Real.log (x / n)|))
          ≤ ‖a n‖ * (x ^ b / (n : ℝ) ^ b / (Real.pi * T * Real.log 2)) := by gcongr
        _ = x ^ b / (Real.pi * Real.log 2 * T) * (‖a n‖ / (n : ℝ) ^ b) := by ring
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g]; positivity) hg_le (hfar_sum.add hnear_sum)
  have hg_split : (∑' n : ℕ, g n) ≤
      (∑' n : ℕ, x ^ b / (Real.pi * Real.log 2 * T) * ‖LSeries.term a (b : ℂ) n‖) +
        ∑ n ∈ Snear, g n := by
    have hnear_tsum : (∑' n : ℕ, if n ∈ Snear then g n else 0) = ∑ n ∈ Snear, g n := by
      rw [tsum_eq_sum (s := Snear) (fun n hn ↦ ite_eq_right hn)]
      exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn
    rw [← hnear_tsum, ← hfar_sum.tsum_add hnear_sum]
    exact Summable.tsum_le_tsum hg_le hg_sum (hfar_sum.add hnear_sum)
  have hfar_bd : (∑' n : ℕ, x ^ b / (Real.pi * Real.log 2 * T) * ‖LSeries.term a (b : ℂ) n‖) ≤
      K₁ * (x ^ b / (T * (b - 1) ^ α)) := by
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (hdom_all b hb1 hbb₀) (by positivity)).trans_eq ?_
    dsimp [K₁]; rw [Real.rpow_neg (by linarith)]; ring
  have hnear_bd : (∑ n ∈ Snear, g n) ≤ K₂ * (x * A (2 * x) * Real.log x / T) := by
    have hterm : ∀ n ∈ Snear, g n ≤
        (8 * (2 : ℝ) ^ b₀ * x * A (2 * x) / (Real.pi * T)) *
          (1 / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)|) := by
      intro n hn
      obtain ⟨hnIcc, h2n⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hn2N⟩ := Finset.mem_Icc.mp hnIcc
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have h2x_gt : (n : ℝ) ≤ 2 * x := by
        have hn2N_R : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn2N
        dsimp [x]; linarith
      have ha_n : ‖a n‖ ≤ A (2 * x) := (ha_le n hn1).trans (hA_mono h2x_gt)
      have hxn_lt2 : x / n < 2 := by
        rw [div_lt_iff₀ hn_pos]; dsimp [x]
        have : (N + 1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * n)
        linarith
      have hxn_gt_half : 1 / 2 ≤ x / n := by
        rw [div_le_div_iff₀ two_pos hn_pos]; linarith
      have hrpow_le : (x / n) ^ b ≤ (2 : ℝ) ^ b₀ :=
        (Real.rpow_le_rpow (by positivity) hxn_lt2.le (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le one_le_two hbb₀)
      have hdiff_pos : 0 < |2 * (n : ℝ) - (2 * (N : ℝ) + 1)| :=
        abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ by
          have hZ : (2 * (n : ℤ)) = 2 * (N : ℤ) + 1 := by exact_mod_cast heq
          omega)
      have hlog_lb : |2 * (n : ℝ) - (2 * (N : ℝ) + 1)| / (8 * x) ≤ |Real.log (x / n)| := by
        refine (?_ : _ ≤ |x / n - 1| / 2).trans (half_abs_sub_one_le_abs_log hxn_gt_half hxn_lt2.le)
        have hid : x / n - 1 = -(2 * (n : ℝ) - (2 * (N : ℝ) + 1)) / (2 * (n : ℝ)) := by
          dsimp [x]; field_simp [hn_pos.ne']; ring
        rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos two_pos hn_pos), div_div]
        exact div_le_div_of_nonneg_left hdiff_pos.le (by positivity) (by linarith)
      have hA2x : 0 < A (2 * x) := hA_pos (2 * x) (by positivity)
      dsimp [g]
      calc ‖a n‖ * ((x / n) ^ b / (Real.pi * T * |Real.log (x / n)|))
          ≤ A (2 * x) * ((2 : ℝ) ^ b₀ /
              (Real.pi * T * (|2 * (n : ℝ) - (2 * (N : ℝ) + 1)| / (8 * x)))) := by
            refine mul_le_mul ha_n ?_ (by positivity) hA2x.le
            exact div_le_div₀ (by positivity) hrpow_le (by positivity)
              (mul_le_mul_of_nonneg_left hlog_lb (by positivity))
        _ = (8 * (2 : ℝ) ^ b₀ * x * A (2 * x) / (Real.pi * T)) *
              (1 / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)|) := by
            field_simp [hdiff_pos.ne', Real.pi_pos.ne', (by linarith : T ≠ 0), hx_pos.ne']
    have hsum_inv : (∑ n ∈ Snear, (1 : ℝ) / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)|) ≤
        2 * (1 + 2 / Real.log (3 / 2)) * Real.log x := by
      have hsub_near : Snear ⊆ Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) := fun n hn ↦ by
        obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        rcases le_or_gt n N with hle | hgt
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hn2⟩)
      have hharm : (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) ≤
          (1 + 2 / Real.log (3 / 2)) * Real.log x := by
        have h1 := PaperLib.Real.sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_le hN
        have hγ : Real.eulerMascheroniConstant < 1 :=
          Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
        have hN1 : (1 : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
        have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
          Real.log_le_log (by exact_mod_cast hN) (by dsimp [x]; linarith)
        have h2log : (2 : ℝ) ≤ (2 / Real.log (3 / 2)) * Real.log x := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog32]
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx_ge) (by norm_num)
        linarith
      have hleft : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)|) ≤
          ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
        rw [show (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) =
          ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((N + 1 - n : ℕ) : ℝ) from
          Finset.sum_nbij' (fun m ↦ N + 1 - m) (fun n ↦ N + 1 - n)
            (fun m hm ↦ by
              have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun n hn ↦ by
              have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega)
            (fun n hn ↦ by have := Finset.mem_Icc.mp hn; omega)
            (fun m hm ↦ by have := Finset.mem_Icc.mp hm; congr 2; omega)]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        have hpos : (0 : ℝ) < ((N + 1 - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1 - n)
        have hnN_R : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        refine one_div_le_one_div_of_le hpos ?_
        rw [abs_of_neg (by linarith), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        linarith
      have hright : (∑ n ∈ Finset.Icc (N + 1) (2 * N),
          (1 : ℝ) / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)|) ≤
          ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
        rw [show (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) =
          ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n - N : ℕ) : ℝ) from
          Finset.sum_nbij' (fun m ↦ m + N) (fun n ↦ n - N)
            (fun m hm ↦ by
              have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun n hn ↦ by
              have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun m _ ↦ by omega)
            (fun n hn ↦ by have := Finset.mem_Icc.mp hn; omega)
            (fun m _ ↦ by congr 2; omega)]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
        have hpos : (0 : ℝ) < ((n - N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - N)
        refine one_div_le_one_div_of_le hpos ?_
        have hge : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
        rw [abs_of_pos (by linarith), Nat.cast_sub (by omega)]; linarith
      have hdisj_near : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have := (Finset.mem_Icc.mp hz1).2; have := (Finset.mem_Icc.mp hz2).1; omega
      calc (∑ n ∈ Snear, (1 : ℝ) / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)|)
          ≤ ∑ n ∈ Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N),
              (1 : ℝ) / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_near fun _ _ _ ↦ by positivity
        _ = (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)|) +
              ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)| :=
            Finset.sum_union hdisj_near
        _ ≤ 2 * (1 + 2 / Real.log (3 / 2)) * Real.log x := by linarith
    have hA2x : 0 < A (2 * x) := hA_pos (2 * x) (by positivity)
    calc (∑ n ∈ Snear, g n)
        ≤ (8 * (2 : ℝ) ^ b₀ * x * A (2 * x) / (Real.pi * T)) *
            (∑ n ∈ Snear, (1 : ℝ) / |2 * (n : ℝ) - (2 * (N : ℝ) + 1)|) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (8 * (2 : ℝ) ^ b₀ * x * A (2 * x) / (Real.pi * T)) *
            (2 * (1 + 2 / Real.log (3 / 2)) * Real.log x) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = K₂ * (x * A (2 * x) * Real.log x / T) := by dsimp [K₂]; ring
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hA2x_nn : 0 ≤ A (2 * x) := (hA_pos (2 * x) (by positivity)).le
  have hb1_pos : 0 < b - 1 := by linarith
  have hterm1_nn : 0 ≤ x ^ b / (T * (b - 1) ^ α) := by positivity
  have hterm2_nn : 0 ≤ x * A (2 * x) * Real.log x / T := by positivity
  calc ‖(∑ n ∈ Finset.Icc 1 N, a n) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in -T..T, LSeries a ((b : ℂ) + (t : ℂ) * Complex.I) *
              TauCeti.perronIntegrand x b t‖
      ≤ K₁ * (x ^ b / (T * (b - 1) ^ α)) + K₂ * (x * A (2 * x) * Real.log x / T) :=
        hperron.trans (hg_split.trans (add_le_add hfar_bd hnear_bd))
    _ ≤ K * (x ^ b / (T * (b - 1) ^ α) + x * A (2 * x) * Real.log x / T) := by
        rw [mul_add K]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hterm1_nn)
          (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hterm2_nn)

/-- Instantiation of Karatsuba's truncated Perron formula on $a_n = r(n)^k$ ($k \ge 1$): using
$r(n) = O_\varepsilon(n^{\varepsilon / k})$ and the pole order $\alpha = 2^{k-1}$ at $s = 1$, for
every $\varepsilon > 0$ and $b_0 > 1$ there exists $K > 0$ bounding the Perron remainder uniformly
in $1 < b \le b_0$, $T \ge 1$, and $N \ge 1$ by
$K\bigl(x^b / (T (b - 1)^{2^{k-1}}) + x^{1 + \varepsilon} \log x / T\bigr)$ at $x = N + 1/2$. -/
theorem exists_karatsuba_perron_bound_twoSqReprCount_pow {k : ℕ} (hk : 1 ≤ k) {ε b₀ : ℝ}
    (hε : 0 < ε) (hb₀ : 1 < b₀) :
    ∃ K > 0, ∀ b : ℝ, 1 < b → b ≤ b₀ → ∀ T : ℝ, 1 ≤ T → ∀ N : ℕ, 1 ≤ N →
      let x : ℝ := (N : ℝ) + 1 / 2
      ‖(∑ n ∈ Finset.Icc 1 N, ((twoSqReprCount n : ℂ) ^ k)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in -T..T, LSeries (fun n ↦ (twoSqReprCount n : ℂ) ^ k)
              ((b : ℂ) + (t : ℂ) * Complex.I) * TauCeti.perronIntegrand x b t‖ ≤
        K * (x ^ b / (T * (b - 1) ^ (2 ^ (k - 1) : ℝ)) +
          x ^ (1 + ε) * Real.log x / T) := by
  set m := 2 ^ (k - 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C₀, hC₀_pos, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (div_pos hε hk_pos)
  let A : ℝ → ℝ := fun u ↦ (4 * C₀) ^ k * (max u 1) ^ ε
  have hA_mono : Monotone A := fun u₁ u₂ hle ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (max_le_max_right 1 hle) hε.le) (by positivity)
  have hA_pos : ∀ u : ℝ, 0 < u → 0 < A u := fun u _ ↦ by dsimp [A]; positivity
  have ha_le : ∀ n : ℕ, 1 ≤ n → ‖((twoSqReprCount n : ℂ) ^ k)‖ ≤ A n := fun n hn ↦ by
    rw [norm_pow, Complex.norm_natCast]
    have hr_le : (twoSqReprCount n : ℝ) ≤ 4 * C₀ * (n : ℝ) ^ (ε / (k : ℝ)) := by
      have hz : (twoSqReprCount n : ℝ) = 4 * (twoSqDivisorDiff n : ℝ) := by
        exact_mod_cast twoSqDivisorDiff_eq_twoSqReprCount hn
      have hd : (twoSqDivisorDiff n : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast twoSqDivisorDiff_le_card_divisors n
      nlinarith [hdiv n]
    calc (twoSqReprCount n : ℝ) ^ k ≤ (4 * C₀ * (n : ℝ) ^ (ε / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le k
      _ = A n := by
          dsimp [A]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
            ← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ hk_pos.ne',
            max_eq_left (by exact_mod_cast hn)]
  have hconv : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (twoSqReprCount n : ℂ) ^ k) s := by
    intro s hs; rw [LSeriesSummable, ← summable_norm_iff]
    let η : ℝ := (s.re - 1) / 2
    obtain ⟨C₁, _, hdiv1⟩ := TauCeti.exists_pos_card_divisors_le_rpow
      (div_pos (by dsimp [η]; linarith : 0 < η) hk_pos)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_nat_rpow_inv.mpr (by dsimp [η]; linarith : 1 < s.re - η)).mul_left
        ((4 * C₁) ^ k))
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Real.zero_rpow (by dsimp [η]; linarith : s.re - η ≠ 0)]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hr : (twoSqReprCount n : ℝ) ^ k ≤ (4 * C₁) ^ k * (n : ℝ) ^ η := by
      have hz : (twoSqReprCount n : ℝ) = 4 * (twoSqDivisorDiff n : ℝ) := by
        exact_mod_cast twoSqDivisorDiff_eq_twoSqReprCount hn1
      have hd : (twoSqDivisorDiff n : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast twoSqDivisorDiff_le_card_divisors n
      calc (twoSqReprCount n : ℝ) ^ k ≤ (4 * C₁ * (n : ℝ) ^ (η / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith [hdiv1 n]) k
        _ = (4 * C₁) ^ k * (n : ℝ) ^ η := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
              div_mul_cancel₀ _ hk_pos.ne']
    rw [LSeries.norm_term_eq, ite_eq_right hn0, norm_pow, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right hr (by positivity)).trans_eq
      (by rw [mul_div_assoc, Real.rpow_sub hn_pos, inv_div])
  have hDom : (fun σ : ℝ ↦ ∑' n : ℕ,
      ‖LSeries.term (fun m ↦ (twoSqReprCount m : ℂ) ^ k) (σ : ℂ) n‖) =O[𝓝[>] 1]
      (fun σ : ℝ ↦ (σ - 1) ^ (-(m : ℝ))) := by
    have hD4 : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
    let χ4 : DirichletCharacter ℂ 4 := TauCeti.kroneckerChar ℂ (-4) hD4 (by decide)
    have hχ4_odd : χ4.Odd := by
      rw [DirichletCharacter.Odd]; dsimp [χ4]
      rw [TauCeti.kroneckerChar_neg_one]; norm_num
    have hχ4_ne1 : χ4 ≠ 1 := fun h1 ↦
      DirichletCharacter.Odd.not_even χ4 hχ4_odd (h1 ▸ DirichletCharacter.even_one)
    have hzeta_lim : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * riemannZeta (σ : ℂ))
        (𝓝[>] 1) (𝓝 1) :=
      riemannZeta_residue_one.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun σ hσ ↦ Complex.ofReal_ne_one.mpr (ne_of_gt hσ)))
    have heta_lim : Tendsto (fun σ : ℝ ↦ dirichletEtaFour (σ : ℂ))
        (𝓝[>] 1) (𝓝 (χ4.LFunction 1)) := by
      refine (((χ4.differentiableAt_LFunction 1 (Or.inr hχ4_ne1)).continuousAt.tendsto.comp
        (Complex.continuous_ofReal.tendsto 1)).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      dsimp only [Function.comp_apply]
      rw [DirichletCharacter.LFunction_eq_LSeries χ4 (by simpa using hσ), dirichletEtaFour_def]
      exact LSeries_congr (fun {n} _ ↦ by dsimp [χ4]; rw [TauCeti.kroneckerChar_natCast]) _
    have h2_lim : Tendsto (fun σ : ℝ ↦ 1 - (2 : ℂ) ^ (-(σ : ℂ)))
        (𝓝[>] 1) (𝓝 (1 - (2 : ℂ) ^ (-(1 : ℂ)))) := by
      have h1 : Tendsto (fun σ : ℝ ↦ (2 : ℂ) ^ (-(σ : ℂ)))
          (𝓝 (1 : ℝ)) (𝓝 ((2 : ℂ) ^ (-(1 : ℂ)))) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).neg).const_cpow
          (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
      exact (tendsto_const_nhds.sub h1).mono_left nhdsWithin_le_nhds
    have hprod_lim : Tendsto (fun σ : ℝ ↦ (4 : ℂ) ^ k * (1 - (2 : ℂ) ^ (-(σ : ℂ))) ^ (m - 1) *
        (((σ : ℂ) - 1) * riemannZeta (σ : ℂ) * dirichletEtaFour (σ : ℂ)) ^ m)
        (𝓝[>] 1) (𝓝 ((4 : ℂ) ^ k * (1 - (2 : ℂ) ^ (-(1 : ℂ))) ^ (m - 1) *
          (1 * χ4.LFunction 1) ^ m)) :=
      ((tendsto_const_nhds.mul (h2_lim.pow (m - 1))).mul ((hzeta_lim.mul heta_lim).pow m))
    have hprod_O : (fun σ : ℝ ↦ ‖(4 : ℂ) ^ k * (1 - (2 : ℂ) ^ (-(σ : ℂ))) ^ (m - 1) *
        (((σ : ℂ) - 1) * riemannZeta (σ : ℂ) * dirichletEtaFour (σ : ℂ)) ^ m‖) =O[𝓝[>] 1]
        (fun _ : ℝ ↦ (1 : ℝ)) :=
      (hprod_lim.norm).isBigO_one ℝ
    let Cφ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun j ↦ (wilsonCofactor k j : ℂ)) 1 n‖
    have hsum1 := summable_norm_iff.mpr
      ((wilson_twoSqReprCount_pow_lseries hk).2.2.1 1 (by norm_num))
    obtain ⟨C₂, hC₂_ev⟩ := hprod_O.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨C₂ * (Cφ + 1), ?_⟩
    filter_upwards [self_mem_nhdsWithin, hC₂_ev] with σ (hσ : 1 < σ) hC₂
    have htsum_eq : (∑' n : ℕ,
        ‖LSeries.term (fun j ↦ (twoSqReprCount j : ℂ) ^ k) (σ : ℂ) n‖) =
        ‖LSeries (fun j ↦ (twoSqReprCount j : ℂ) ^ k) (σ : ℂ)‖ := by
      have hterm : ∀ n : ℕ, LSeries.term (fun j ↦ (twoSqReprCount j : ℂ) ^ k) (σ : ℂ) n =
          ((‖LSeries.term (fun j ↦ (twoSqReprCount j : ℂ) ^ k) (σ : ℂ) n‖ : ℝ) : ℂ) := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn0; · simp
        rw [LSeries.norm_term_eq, ite_eq_right hn0, LSeries.term_of_ne_zero hn0, norm_pow,
          Complex.norm_natCast, Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
      rw [LSeries, tsum_congr hterm, ← Complex.ofReal_tsum, Complex.norm_real,
        Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
    have hφ_le : ‖LSeries (fun j ↦ (wilsonCofactor k j : ℂ)) (σ : ℂ)‖ ≤ Cφ + 1 := by
      have h1 := (norm_tsum_le_tsum_norm (summable_norm_iff.mpr
        ((wilson_twoSqReprCount_pow_lseries hk).2.2.1 (σ : ℂ) (by simpa using by linarith)))).trans
        (Summable.tsum_le_tsum
          (fun n ↦ LSeries.norm_term_le_of_re_le_re _ (by simpa using hσ.le) n)
          (summable_norm_iff.mpr ((wilson_twoSqReprCount_pow_lseries hk).2.2.1 (σ : ℂ)
            (by simpa using by linarith))) hsum1)
      have h1' : ‖LSeries (fun j ↦ (wilsonCofactor k j : ℂ)) (σ : ℂ)‖ ≤ Cφ := h1
      linarith
    have hw := (wilson_twoSqReprCount_pow_lseries hk).2.2.2.2.2.2 (σ : ℂ) (by simpa using hσ)
    have hsub_ne : ((σ : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hσ.ne')
    have halg : LSeries (fun j ↦ (twoSqReprCount j : ℂ) ^ k) (σ : ℂ) =
        ((4 : ℂ) ^ k * (1 - (2 : ℂ) ^ (-(σ : ℂ))) ^ (m - 1) *
          (((σ : ℂ) - 1) * riemannZeta (σ : ℂ) * dirichletEtaFour (σ : ℂ)) ^ m) *
          LSeries (fun j ↦ (wilsonCofactor k j : ℂ)) (σ : ℂ) / ((σ : ℂ) - 1) ^ m := by
      rw [hw, show 2 ^ (k - 1) = m from rfl, eq_div_iff (pow_ne_zero m hsub_ne), mul_assoc,
        mul_pow, mul_pow, mul_pow]
      ring
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (by positivity), htsum_eq, halg, norm_div, norm_mul, norm_pow,
      show ‖(σ : ℂ) - 1‖ = σ - 1 by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)],
      Real.rpow_neg (by linarith), Real.rpow_natCast, div_eq_mul_inv, mul_assoc]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one] at hC₂
    have hCφ_pos : 0 ≤ Cφ + 1 := by have : 0 ≤ Cφ := tsum_nonneg fun _ ↦ norm_nonneg _; linarith
    calc ‖_‖ * (‖LSeries (fun j ↦ (wilsonCofactor k j : ℂ)) (σ : ℂ)‖ * ((σ - 1) ^ m)⁻¹)
        ≤ C₂ * ((Cφ + 1) * ((σ - 1) ^ m)⁻¹) :=
          mul_le_mul hC₂ (mul_le_mul_of_nonneg_right hφ_le (by positivity))
            (by positivity) (le_trans (norm_nonneg _) hC₂)
      _ = C₂ * (Cφ + 1) * ((σ - 1) ^ m)⁻¹ := by ring
  obtain ⟨K₀, hK₀_pos, hK₀⟩ :=
    karatsuba_perron_formula hconv hA_mono hA_pos ha_le hm_pos hDom hb₀
  refine ⟨K₀ * max 1 ((4 * C₀) ^ k * (2 : ℝ) ^ ε), by positivity, fun b hb1 hbb₀ T hT N hN ↦ ?_⟩
  intro x
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx_ge1 : (1 : ℝ) ≤ 2 * x := by dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hA2x : x * A (2 * x) = ((4 * C₀) ^ k * (2 : ℝ) ^ ε) * x ^ (1 + ε) := by
    dsimp [A]; rw [max_eq_left hx_ge1, Real.mul_rpow two_pos.le hx_pos.le,
      Real.rpow_add hx_pos, Real.rpow_one]; ring
  refine (hK₀ b hb1 hbb₀ T hT N hN).trans ?_
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by dsimp [x]; linarith)
  rw [hA2x, mul_add K₀, mul_add (K₀ * max 1 ((4 * C₀) ^ k * (2 : ℝ) ^ ε))]
  refine add_le_add ?_ ?_
  · rw [show (2 ^ (k - 1) : ℝ) = (m : ℝ) by dsimp [m]; push_cast; rfl, mul_assoc]
    have hterm_nn : 0 ≤ x ^ b / (T * (b - 1) ^ (m : ℝ)) := by
      have : 0 < b - 1 := by linarith
      positivity
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hterm_nn (le_max_left 1 ((4 * C₀) ^ k * (2 : ℝ) ^ ε))) hK₀_pos.le
  · have hstep : K₀ * ((4 * C₀) ^ k * (2 : ℝ) ^ ε * x ^ (1 + ε) * Real.log x / T) =
        K₀ * ((4 * C₀) ^ k * (2 : ℝ) ^ ε) * (x ^ (1 + ε) * Real.log x / T) := by ring
    rw [hstep]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hK₀_pos.le) (by positivity)


end Papers.arxiv_2211_12682
