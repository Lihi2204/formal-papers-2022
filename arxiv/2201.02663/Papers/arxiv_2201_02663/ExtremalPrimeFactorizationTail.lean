module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Kalyabin, "Remainder in Modified
   Mertens Formula and Ramanujan Inequality", arXiv:2201.02663 (v1),
   https://arxiv.org/abs/2201.02663. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02663.ExtremalPrimeFactorization
public import Papers.arxiv_2201_02663.PrimePowerTail

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Extremal Prime Factorizations: Tail Decomposition and Main Lemma

This module completes Section 2 (`(2.14)`–`(2.21)` and the Main Lemma `(2.7)`) of Gennadiy
Kalyabin, *Remainder in Modified Mertens Formula and Ramanujan Inequality* (`arXiv:2201.02663v1`),
building directly on `Papers.arxiv_2201_02663.ExtremalPrimeFactorization`:

* elementary logarithm bounds (`(2.15)`) and the exact band/core partition `(2.14)` of $U_k$
  into $U_{k, m}$ ($1 \le m < r_k$) and $U_{k, r_k}$ (summing over $0 \le j \le \nu_k$);
* two-sided comparison `(2.16)` with $Y(q_{m+1}, m+1) - Y(q_m, m+1)$ and the leading band
  asymptotic `(2.20)` showing $U_{k, 1} \sqrt{p_k} \log p_k \to \sqrt{2}$ via Proposition 2;
* finite telescoping comparison (`(2.17)`) and core bound (`(2.18)`) combined with the uniform
  prime-gap power estimate to prove `(2.19)` and $U_k \sqrt{p_k} \log p_k \to \sqrt{2}$;
* the main asymptotic `(2.21)` and the Main Lemma `(2.7)` (`exists_extremal_robinQuotient_lower`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2201_02663`:
* Tail partition and bounds `(2.14)`–`(2.20)`: `neg_sq_lt_log_one_sub_add_and_lt_zero`,
  `neg_log_one_sub_le_two_mul`, `extremalTailBand`, `extremalTailCore`,
  `extremalTailSum_eq_sum_band_add_core`, `extremalTailBand_sub_primePowTailSum_bounds`,
  `tendsto_extremalTailBand_one_mul`, `sum_Ioc_one_div_pow_le`, `extremalTailBand_le_two_div`,
  `extremalTailCore_le_two_div`, `tendsto_higher_extremalTail_mul_zero`,
  `tendsto_extremalTailSum_mul`.
* Main asymptotic `(2.21)` and Main Lemma `(2.7)`:
  `tendsto_log_robinQuotient_extremalNumber_sub_mul`, `exists_extremal_robinQuotient_lower`.

## Formalization Notes

Two minor clerical slips in `(2.14)` and `(2.21)` of `arXiv:2201.02663v1` are corrected:
1. Equation `(2.14)` sums $U_{k, r}$ over $j < \nu$, omitting $j = \nu$ ($p_\nu = q_r$,
   $\alpha_\nu = r$); including $j \le \nu$ in `extremalTailCore` makes the partition exact
   (`extremalTailSum_eq_sum_band_add_core`) while preserving `extremalTailCore_le_two_div`.
2. Equation `(2.21)` omits the minus sign on the right-hand side; the limit is $-2\sqrt{2}$
   (`tendsto_log_robinQuotient_extremalNumber_sub_mul`), consistent with `(2.12)` and `(2.7)`.
-/

public section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2201_02663

/-! ### Section 2 `(2.14)`–`(2.20)`: Band Partition and Asymptotics of $U_k$ -/

private lemma tendsto_sqrt_atTop_tail : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
    (le_max_left b 0).trans (by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt hx)⟩

/-- Elementary logarithm inequality from `(2.15)`: for $0 < t < 1 / 4$,
$-t^2 < \log(1 - t) + t < 0$. -/
theorem neg_sq_lt_log_one_sub_add_and_lt_zero {t : ℝ} (ht0 : 0 < t) (ht4 : t < 1 / 4) :
    -t ^ 2 < Real.log (1 - t) + t ∧ Real.log (1 - t) + t < 0 := by
  refine ⟨?_, ?_⟩
  · have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ t + t ^ 2)
    have hpoly : 1 < (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) := by
      have hfactor : (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) - 1 =
          t ^ 2 * (1 - t - t ^ 2 - t ^ 3) / 2 := by ring
      have ht2 : t ^ 2 < 1 / 16 := by nlinarith
      have ht3 : t ^ 3 < 1 / 64 := by nlinarith
      have hpos : 0 < t ^ 2 * (1 - t - t ^ 2 - t ^ 3) / 2 := by nlinarith
      linarith
    have hexp_gt : 1 < (1 - t) * Real.exp (t + t ^ 2) :=
      hpoly.trans_le (mul_le_mul_of_nonneg_left hq (by linarith))
    have hlt : Real.exp (-(t + t ^ 2)) < 1 - t := by
      rw [Real.exp_neg]
      exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)
    linarith [(Real.lt_log_iff_exp_lt (by linarith)).mpr hlt]
  · linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - t) (by linarith : 1 - t ≠ 1)]

/-- Elementary upper bound $-\log(1 - t) \le 2 t$ for $0 < t \le 1 / 2$. -/
theorem neg_log_one_sub_le_two_mul {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ 2 * t := by
  rw [← Real.log_inv]
  have h1t : 0 < 1 - t := by linarith
  have hbound : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [inv_eq_one_div, div_sub_one h1t.ne', div_le_iff₀ h1t]
    nlinarith
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)).trans hbound

private lemma log_div_sub_one_eq_neg_log_one_sub {x : ℝ} (hx : 1 < x) :
    Real.log (x / (x - 1)) = -Real.log (1 - 1 / x) := by
  rw [← Real.log_inv]
  congr 1
  field_simp [(by linarith : x ≠ 0), (by linarith : x - 1 ≠ 0)]

/-- The $m$-th band sum $U_{k, m} := \sum_{q_{m+1} < p_j \le q_m} \log(p_j^{m+1}/(p_j^{m+1}-1))$
from `(2.14)`. -/
noncomputable def extremalTailBand (k m : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range (k + 1)).filter
      (fun j ↦ extremalQ k (m + 1) < Nat.nth Nat.Prime j ∧
        Nat.nth Nat.Prime j ≤ extremalQ k m),
    Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (m + 1)) /
      ((Nat.nth Nat.Prime j : ℝ) ^ (m + 1) - 1))

/-- Definitional unfolding of `extremalTailBand`. -/
theorem extremalTailBand_def (k m : ℕ) :
    extremalTailBand k m =
      ∑ j ∈ (Finset.range (k + 1)).filter
          (fun j ↦ extremalQ k (m + 1) < Nat.nth Nat.Prime j ∧
            Nat.nth Nat.Prime j ≤ extremalQ k m),
        Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (m + 1)) /
          ((Nat.nth Nat.Prime j : ℝ) ^ (m + 1) - 1)) := by rfl

/-- The core sum $U_{k, r_k} := \sum_{j=0}^{\nu_k} \log(p_j^{\alpha_{j,k}+1}/
(p_j^{\alpha_{j,k}+1}-1))$ (including $j = \nu_k$, correcting the omission in `(2.14)`). -/
noncomputable def extremalTailCore (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (extremalNu k + 1),
    Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1)) /
      ((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1))

/-- Definitional unfolding of `extremalTailCore`. -/
theorem extremalTailCore_def (k : ℕ) :
    extremalTailCore k =
      ∑ j ∈ Finset.range (extremalNu k + 1),
        Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1)) /
          ((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1)) := by rfl

/-- Exact band partition `(2.14)` of $U_k$ whenever $2 \le r_k$. -/
theorem extremalTailSum_eq_sum_band_add_core {k : ℕ} (hr : 2 ≤ extremalR k) :
    extremalTailSum k =
      (∑ m ∈ Finset.Ico 1 (extremalR k), extremalTailBand k m) + extremalTailCore k := by
  have hnu_lt : extremalNu k < k := extremalNu_lt hr
  rw [extremalTailSum_def, extremalTailCore_def]
  have hsplit : Finset.range (k + 1) =
      Finset.range (extremalNu k + 1) ∪ Finset.Ico (extremalNu k + 1) (k + 1) := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (extremalNu k + 1))
      (Finset.Ico (extremalNu k + 1) (k + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have := Finset.mem_range.mp hj1
    have := (Finset.mem_Ico.mp hj2).1
    omega
  rw [hsplit, Finset.sum_union hdisj, add_comm]
  congr 1
  have hmaps : ∀ j ∈ Finset.Ico (extremalNu k + 1) (k + 1),
      extremalExp k j ∈ Finset.Ico 1 (extremalR k) := fun j hj ↦ by
    have hj1 := (Finset.mem_Ico.mp hj).1
    have hj2 := (Finset.mem_Ico.mp hj).2
    exact Finset.mem_Ico.mpr ⟨extremalExp_pos hr (by omega),
      extremalExp_lt_extremalR hr (by omega) (by omega)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
  have hmr : m < extremalR k := (Finset.mem_Ico.mp hm).2
  rw [extremalTailBand_def]
  have hfilt_eq : (Finset.Ico (extremalNu k + 1) (k + 1)).filter (fun j ↦ extremalExp k j = m) =
      (Finset.range (k + 1)).filter
        (fun j ↦ extremalQ k (m + 1) < Nat.nth Nat.Prime j ∧
          Nat.nth Nat.Prime j ≤ extremalQ k m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hj2⟩, hexp⟩
      exact ⟨hj2, (extremalExp_eq_iff hr hm1 hmr (by omega)).mp hexp⟩
    · rintro ⟨hj2, hband⟩
      have hexp := (extremalExp_eq_iff hr hm1 hmr (by omega)).mpr hband
      have hgt : extremalNu k < j := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
        · rw [extremalExp_extremalNu hr] at hexp; omega
        · have := extremalR_le_extremalExp_of_lt hr hlt; omega
      exact ⟨⟨by omega, hj2⟩, hexp⟩
  rw [hfilt_eq]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  rw [(extremalExp_eq_iff hr hm1 hmr hjk).mpr (Finset.mem_filter.mp hj).2]

private lemma sum_band_one_div_pow_eq_sub_primePowTailSum {k m s : ℕ}
    (hr : 2 ≤ extremalR k) (hm1 : 1 ≤ m) (hmr : m < extremalR k) (hs : 2 ≤ s) :
    (∑ j ∈ (Finset.range (k + 1)).filter
        (fun j ↦ extremalQ k (m + 1) < Nat.nth Nat.Prime j ∧
          Nat.nth Nat.Prime j ≤ extremalQ k m),
      (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) ^ s) =
    primePowTailSum (extremalQ k (m + 1) : ℝ) (s : ℝ) -
      primePowTailSum (extremalQ k m : ℝ) (s : ℝ) := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hqlt : extremalQ k (m + 1) < extremalQ k m := extremalQ_succ_lt hm1 hmr
  have hqm_le : extremalQ k m ≤ Nat.nth Nat.Prime k := by
    rw [← extremalQ_one k]
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · exact le_rfl
    · exact (extremalQ_strictAntiOn k ⟨le_rfl, by omega⟩ ⟨hm1, hmr.le⟩ hlt).le
  rw [primePowTailSum_def, primePowTailSum_def,
    ← (summable_primePowTailTerm hs1 _).tsum_sub (summable_primePowTailTerm hs1 _)]
  have hpoint : ∀ p : ℕ,
      (if p.Prime ∧ (extremalQ k (m + 1) : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ (s : ℝ) else 0) -
      (if p.Prime ∧ (extremalQ k m : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ (s : ℝ) else 0) =
      if p.Prime ∧ extremalQ k (m + 1) < p ∧ p ≤ extremalQ k m then
        1 / (p : ℝ) ^ s else 0 := by
    intro p
    rw [Real.rpow_natCast]
    by_cases hp : p.Prime
    · by_cases h1 : extremalQ k (m + 1) < p
      · by_cases h2 : p ≤ extremalQ k m
        · have h1r : (extremalQ k (m + 1) : ℝ) < (p : ℝ) := Nat.cast_lt.mpr h1
          have h2r : ¬ ((extremalQ k m : ℝ) < (p : ℝ)) := not_lt.mpr (Nat.cast_le.mpr h2)
          simp [hp, h1, h2, h1r, h2r]
        · have h1r : (extremalQ k (m + 1) : ℝ) < (p : ℝ) := Nat.cast_lt.mpr h1
          have h2r : (extremalQ k m : ℝ) < (p : ℝ) := Nat.cast_lt.mpr (not_le.mp h2)
          simp [hp, h1, h2, h1r, h2r]
      · have h1r : ¬ ((extremalQ k (m + 1) : ℝ) < (p : ℝ)) :=
          not_lt.mpr (Nat.cast_le.mpr (not_lt.mp h1))
        have h2r : ¬ ((extremalQ k m : ℝ) < (p : ℝ)) :=
          not_lt.mpr (Nat.cast_le.mpr ((not_lt.mp h1).trans hqlt.le))
        simp [hp, h1, h1r, h2r]
    · simp [hp]
  simp_rw [hpoint]
  rw [tsum_eq_sum (s := Finset.Icc 0 (extremalQ k m)) (fun p hp ↦
    ite_eq_right fun h ↦ hp (Finset.mem_Icc.mpr ⟨Nat.zero_le p, h.2.2⟩)), ← Finset.sum_filter]
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine Finset.sum_bij (fun j _ ↦ Nat.nth Nat.Prime j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, h2⟩, Nat.prime_nth_prime j, h1, h2⟩
  · intro j₁ _ j₂ _ h; exact hmono.injective h
  · intro p hp
    obtain ⟨_, hpr, h1, h2⟩ := Finset.mem_filter.mp hp
    refine ⟨Nat.count Nat.Prime p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      by rw [Nat.nth_count hpr]; exact ⟨h1, h2⟩⟩, Nat.nth_count hpr⟩
    have hle : p ≤ Nat.nth Nat.Prime k := h2.trans hqm_le
    rw [← Nat.nth_count hpr, hmono.le_iff_le] at hle
    omega
  · intro _ _; rfl

/-- Two-sided comparison `(2.15)`–`(2.16)` for every band $1 \le m < r_k$:
$0 < U_{k,m} - (Y(q_{m+1}, m+1) - Y(q_m, m+1)) < Y(q_{m+1}, 2m+2)$. -/
theorem extremalTailBand_sub_primePowTailSum_bounds {k m : ℕ} (hr : 2 ≤ extremalR k)
    (hm1 : 1 ≤ m) (hmr : m < extremalR k) :
    0 < extremalTailBand k m -
        (primePowTailSum (extremalQ k (m + 1) : ℝ) ((m + 1 : ℕ) : ℝ) -
          primePowTailSum (extremalQ k m : ℝ) ((m + 1 : ℕ) : ℝ)) ∧
    extremalTailBand k m -
        (primePowTailSum (extremalQ k (m + 1) : ℝ) ((m + 1 : ℕ) : ℝ) -
          primePowTailSum (extremalQ k m : ℝ) ((m + 1 : ℕ) : ℝ)) <
      primePowTailSum (extremalQ k (m + 1) : ℝ) ((2 * m + 2 : ℕ) : ℝ) := by
  set S := (Finset.range (k + 1)).filter
    (fun j ↦ extremalQ k (m + 1) < Nat.nth Nat.Prime j ∧
      Nat.nth Nat.Prime j ≤ extremalQ k m)
  rw [extremalTailBand_def, ← sum_band_one_div_pow_eq_sub_primePowTailSum hr hm1 hmr (by omega),
    ← Finset.sum_sub_distrib]
  have hS_ne : S.Nonempty := by
    have hqm_pr : (extremalQ k m).Prime := extremalQ_prime hm1 hmr.le
    have hqm_le : extremalQ k m ≤ Nat.nth Nat.Prime k := by
      rw [← extremalQ_one k]
      rcases eq_or_lt_of_le hm1 with rfl | hlt
      · exact le_rfl
      · exact (extremalQ_strictAntiOn k ⟨le_rfl, by omega⟩ ⟨hm1, hmr.le⟩ hlt).le
    refine ⟨Nat.count Nat.Prime (extremalQ k m), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      ?_⟩⟩
    · have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      rw [← Nat.nth_count hqm_pr, hmono.le_iff_le] at hqm_le
      omega
    · rw [Nat.nth_count hqm_pr]; exact ⟨extremalQ_succ_lt hm1 hmr, le_rfl⟩
  have hterm : ∀ j ∈ S,
      0 < Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (m + 1)) /
          ((Nat.nth Nat.Prime j : ℝ) ^ (m + 1) - 1)) -
        1 / (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) ∧
      Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (m + 1)) /
          ((Nat.nth Nat.Prime j : ℝ) ^ (m + 1) - 1)) -
        1 / (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) <
      1 / (Nat.nth Nat.Prime j : ℝ) ^ (2 * m + 2) := by
    intro j hj
    have hq_ge2 : 2 ≤ extremalQ k (m + 1) := (extremalQ_prime (by omega) hmr).two_le
    have hpj_ge3 : 3 ≤ Nat.nth Nat.Prime j := by
      have := (Finset.mem_filter.mp hj).2.1; omega
    have hpj_r : (3 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast hpj_ge3
    have hpow_ge9 : (9 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) := by
      calc (9 : ℝ) = 3 ^ 2 := by norm_num
        _ ≤ (Nat.nth Nat.Prime j : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hpj_r 2
        _ ≤ (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have ht0 : 0 < 1 / (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) := by positivity
    have ht4 : 1 / (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) < 1 / 4 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    rw [log_div_sub_one_eq_neg_log_one_sub (by linarith)]
    have hlog := neg_sq_lt_log_one_sub_add_and_lt_zero ht0 ht4
    have hsq : (1 / (Nat.nth Nat.Prime j : ℝ) ^ (m + 1)) ^ 2 =
        1 / (Nat.nth Nat.Prime j : ℝ) ^ (2 * m + 2) := by
      rw [div_pow, one_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring]
    constructor <;> linarith
  refine ⟨Finset.sum_pos (fun j hj ↦ (hterm j hj).1) hS_ne, ?_⟩
  have hlt1 : ∑ j ∈ S,
      (Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (m + 1)) /
          ((Nat.nth Nat.Prime j : ℝ) ^ (m + 1) - 1)) -
        1 / (Nat.nth Nat.Prime j : ℝ) ^ (m + 1)) <
      ∑ j ∈ S, (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) ^ (2 * m + 2) :=
    Finset.sum_lt_sum_of_nonempty hS_ne fun j hj ↦ (hterm j hj).2
  rw [sum_band_one_div_pow_eq_sub_primePowTailSum hr hm1 hmr (by omega)] at hlt1
  have hpos : 0 < primePowTailSum (extremalQ k m : ℝ) ((2 * m + 2 : ℕ) : ℝ) :=
    primePowTailSum_pos (by exact_mod_cast (by omega : 1 < 2 * m + 2)) _
  linarith

/-- Leading band asymptotic `(2.20)`: $U_{k, 1} \sqrt{p_k} \log p_k \to \sqrt{2}$. -/
theorem tendsto_extremalTailBand_one_mul :
    Tendsto (fun k : ℕ ↦
      extremalTailBand k 1 *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 (Real.sqrt 2)) := by
  obtain ⟨C₁, hC₁, hdelta⟩ := exists_abs_primePowTailDelta_lt_div_of_le 4 (by norm_num)
  have hq2_top := tendsto_extremalQ_two_atTop
  have hpk_top := tendsto_nth_prime_real
  have hlogq2_top : Tendsto (fun k : ℕ ↦ Real.log (extremalQ k 2 : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hq2_top
  have hlogpk_top : Tendsto (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hpk_top
  have hdelta_q2 : Tendsto (fun k : ℕ ↦ primePowTailDelta (extremalQ k 2 : ℝ) 2) atTop (𝓝 0) := by
    have hbd : Tendsto (fun k : ℕ ↦ C₁ * (Real.log (extremalQ k 2 : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := C₁)).mul (tendsto_inv_atTop_zero.comp hlogq2_top)
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [hq2_top.eventually_gt_atTop (primePowTailThreshold 2)] with k hk
    have h := hdelta 2 (by norm_num) (by norm_num) (extremalQ k 2 : ℝ) hk
    have hsub : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hsub, one_mul, div_eq_mul_inv] at h
    exact h.le
  have hY_q2_2 : Tendsto (fun k : ℕ ↦
      primePowTailSum (extremalQ k 2 : ℝ) 2 *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 (Real.sqrt 2)) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 + primePowTailDelta (extremalQ k 2 : ℝ) 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdelta_q2
    have h2 : Tendsto (fun k : ℕ ↦
        Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) / (extremalQ k 2 : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_extremalQ_two_div_sqrt.inv₀ one_ne_zero
    have h3 : Tendsto (fun k : ℕ ↦
        Real.log (Nat.nth Nat.Prime k : ℝ) / (2 * Real.log (extremalQ k 2 : ℝ))) atTop (𝓝 1) := by
      have hinv :=
        tendsto_log_extremalQ_two_div_log_nth_prime.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      have hhalf := hinv.mul_const (1 / 2 : ℝ)
      norm_num at hhalf
      exact hhalf.congr fun k ↦ by ring
    have hprod : Tendsto (fun k : ℕ ↦
        (1 + primePowTailDelta (extremalQ k 2 : ℝ) 2) *
        (Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) / (extremalQ k 2 : ℝ)) *
        (Real.log (Nat.nth Nat.Prime k : ℝ) / (2 * Real.log (extremalQ k 2 : ℝ))) *
        Real.sqrt 2) atTop (𝓝 (Real.sqrt 2)) := by
      simpa using ((h1.mul h2).mul h3).mul_const (Real.sqrt 2)
    refine hprod.congr' ?_
    filter_upwards [hq2_top.eventually_gt_atTop 1] with k hq1
    rw [primePowTailSum_eq_one_add_delta_div (by norm_num) hq1]
    have hq_ne : (extremalQ k 2 : ℝ) ≠ 0 := (zero_lt_one.trans hq1).ne'
    have hlogq_ne : Real.log (extremalQ k 2 : ℝ) ≠ 0 := (Real.log_pos hq1).ne'
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, Real.rpow_one, Real.sqrt_mul zero_le_two]
    field_simp [hq_ne, hlogq_ne]
    rw [Real.sq_sqrt zero_le_two]
    ring
  have hY_pk_2 : Tendsto (fun k : ℕ ↦
      primePowTailSum (Nat.nth Nat.Prime k : ℝ) 2 *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 0) := by
    have hinv_sqrt : Tendsto (fun k : ℕ ↦ 2 / Real.sqrt (Nat.nth Nat.Prime k : ℝ))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul
          ((tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop_tail).comp hpk_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_sqrt ?_ ?_
    · filter_upwards with k
      exact mul_nonneg (primePowTailSum_nonneg _ _)
        (mul_nonneg (Real.sqrt_nonneg _)
          (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_nth_prime k).one_lt.le)))
    · filter_upwards [hpk_top.eventually_gt_atTop (primePowTailThreshold 2),
        hlogpk_top.eventually_ge_atTop C₁] with k hpk hlogpk
      have hpk1 : 1 < (Nat.nth Nat.Prime k : ℝ) := (one_lt_primePowTailThreshold 2).trans hpk
      have hpk_pos : 0 < (Nat.nth Nat.Prime k : ℝ) := zero_lt_one.trans hpk1
      have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) := Real.log_pos hpk1
      have hd := hdelta 2 (by norm_num) (by norm_num) (Nat.nth Nat.Prime k : ℝ) hpk
      have hd_le1 : primePowTailDelta (Nat.nth Nat.Prime k : ℝ) 2 ≤ 1 := by
        have h1 : C₁ / ((2 - 1) * Real.log (Nat.nth Nat.Prime k : ℝ)) ≤ 1 := by
          rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
          exact (div_le_one hlog_pos).mpr hlogpk
        exact (le_abs_self _).trans (hd.le.trans h1)
      rw [primePowTailSum_eq_one_add_delta_div (by norm_num) hpk1,
        show (2 : ℝ) - 1 = 1 by norm_num, one_mul, Real.rpow_one]
      have hsq : Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.sqrt (Nat.nth Nat.Prime k : ℝ) =
          (Nat.nth Nat.Prime k : ℝ) := Real.mul_self_sqrt hpk_pos.le
      calc (1 + primePowTailDelta (Nat.nth Nat.Prime k : ℝ) 2) /
              ((Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) *
              (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))
          ≤ 2 / ((Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) *
              (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) := by
            gcongr; linarith
        _ = 2 / Real.sqrt (Nat.nth Nat.Prime k : ℝ) := by
            field_simp [hpk_pos.ne', hlog_pos.ne', (Real.sqrt_pos.mpr hpk_pos).ne']
            nlinarith [hsq]
  have hY_q2_4 : Tendsto (fun k : ℕ ↦
      primePowTailSum (extremalQ k 2 : ℝ) 4 *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 0) := by
    have hinv_pk : Tendsto (fun k : ℕ ↦ (64 / 3 : ℝ) / (Nat.nth Nat.Prime k : ℝ))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := (64 / 3 : ℝ))).mul (tendsto_inv_atTop_zero.comp hpk_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_pk ?_ ?_
    · filter_upwards with k
      exact mul_nonneg (primePowTailSum_nonneg _ _)
        (mul_nonneg (Real.sqrt_nonneg _)
          (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_nth_prime k).one_lt.le)))
    · filter_upwards [hq2_top.eventually_gt_atTop (primePowTailThreshold 4),
        hlogq2_top.eventually_ge_atTop C₁,
        tendsto_extremalQ_two_div_sqrt.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        tendsto_log_extremalQ_two_div_log_nth_prime.eventually
          (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))] with k hq4 hlogq4 hqrat hlograt
      have hq1 : 1 < (extremalQ k 2 : ℝ) := (one_lt_primePowTailThreshold 4).trans hq4
      have hq_pos : 0 < (extremalQ k 2 : ℝ) := zero_lt_one.trans hq1
      have hlogq_pos : 0 < Real.log (extremalQ k 2 : ℝ) := Real.log_pos hq1
      have hpk_pos : 0 < (Nat.nth Nat.Prime k : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
      have hs_pos : 0 < Real.sqrt (Nat.nth Nat.Prime k : ℝ) := Real.sqrt_pos.mpr hpk_pos
      have hlogp_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) :=
        Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)
      have hd := hdelta 4 (by norm_num) le_rfl (extremalQ k 2 : ℝ) hq4
      have hd_le1 : primePowTailDelta (extremalQ k 2 : ℝ) 4 ≤ 1 := by
        have h1 : C₁ / ((4 - 1) * Real.log (extremalQ k 2 : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        exact (le_abs_self _).trans (hd.le.trans h1)
      have hq_ge : (1 / 2 : ℝ) * Real.sqrt (Nat.nth Nat.Prime k : ℝ) ≤ (extremalQ k 2 : ℝ) := by
        have h1 : (1 / 2 : ℝ) * Real.sqrt (2 * (Nat.nth Nat.Prime k : ℝ)) ≤ (extremalQ k 2 : ℝ) :=
          ((lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hqrat).le
        linarith [Real.sqrt_le_sqrt (show (Nat.nth Nat.Prime k : ℝ) ≤
          2 * (Nat.nth Nat.Prime k : ℝ) by linarith)]
      have hlogq_ge : (1 / 4 : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) ≤
          Real.log (extremalQ k 2 : ℝ) := ((lt_div_iff₀ hlogp_pos).mp hlograt).le
      have hq3_ge : (1 / 8 : ℝ) * (Real.sqrt (Nat.nth Nat.Prime k : ℝ) ^ 3) ≤
          (extremalQ k 2 : ℝ) ^ (3 : ℕ) := by
        have := pow_le_pow_left₀ (by positivity) hq_ge 3
        linarith [show ((1 / 2 : ℝ) * Real.sqrt (Nat.nth Nat.Prime k : ℝ)) ^ 3 =
          (1 / 8 : ℝ) * Real.sqrt (Nat.nth Nat.Prime k : ℝ) ^ 3 by ring]
      rw [primePowTailSum_eq_one_add_delta_div (by norm_num) hq1,
        show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have hden_ge : (3 : ℝ) * ((1 / 8 : ℝ) * Real.sqrt (Nat.nth Nat.Prime k : ℝ) ^ 3) *
          ((1 / 4 : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) ≤
          3 * (extremalQ k 2 : ℝ) ^ 3 * Real.log (extremalQ k 2 : ℝ) := by
        linarith [mul_le_mul hq3_ge hlogq_ge (by positivity) (by positivity)]
      calc (1 + primePowTailDelta (extremalQ k 2 : ℝ) 4) /
              ((3 : ℕ) * (extremalQ k 2 : ℝ) ^ 3 * Real.log (extremalQ k 2 : ℝ)) *
              (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))
          ≤ 2 / ((3 : ℝ) * ((1 / 8 : ℝ) * Real.sqrt (Nat.nth Nat.Prime k : ℝ) ^ 3) *
              ((1 / 4 : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))) *
              (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)) := by
            rw [Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_right
              (div_le_div₀ (by norm_num) (by linarith) (by positivity) hden_ge) (by positivity)
        _ = (64 / 3 : ℝ) / (Nat.nth Nat.Prime k : ℝ) := by
            have hcube : Real.sqrt (Nat.nth Nat.Prime k : ℝ) ^ 3 =
                (Nat.nth Nat.Prime k : ℝ) * Real.sqrt (Nat.nth Nat.Prime k : ℝ) := by
              rw [pow_succ, Real.sq_sqrt hpk_pos.le]
            rw [hcube]
            field_simp [hpk_pos.ne', hs_pos.ne', hlogp_pos.ne']
            ring
  have hlo : Tendsto (fun k : ℕ ↦
      (primePowTailSum (extremalQ k 2 : ℝ) 2 - primePowTailSum (Nat.nth Nat.Prime k : ℝ) 2) *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 (Real.sqrt 2)) := by simpa [sub_mul] using hY_q2_2.sub hY_pk_2
  have hhi : Tendsto (fun k : ℕ ↦
      (primePowTailSum (extremalQ k 2 : ℝ) 2 - primePowTailSum (Nat.nth Nat.Prime k : ℝ) 2 +
        primePowTailSum (extremalQ k 2 : ℝ) 4) *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 (Real.sqrt 2)) := by simpa [add_mul] using hlo.add hY_q2_4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [tendsto_extremalR.eventually_ge_atTop 2] with k hr2
    have hbd := extremalTailBand_sub_primePowTailSum_bounds hr2 le_rfl (by omega)
    rw [extremalQ_one] at hbd
    have h1 : primePowTailSum (extremalQ k 2 : ℝ) 2 -
        primePowTailSum (Nat.nth Nat.Prime k : ℝ) 2 ≤ extremalTailBand k 1 := by
      have := hbd.1; norm_num at this; linarith
    exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.sqrt_nonneg _)
      (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_nth_prime k).one_lt.le)))
  · filter_upwards [tendsto_extremalR.eventually_ge_atTop 2] with k hr2
    have hbd := extremalTailBand_sub_primePowTailSum_bounds hr2 le_rfl (by omega)
    rw [extremalQ_one] at hbd
    have h2 : extremalTailBand k 1 ≤
        primePowTailSum (extremalQ k 2 : ℝ) 2 - primePowTailSum (Nat.nth Nat.Prime k : ℝ) 2 +
          primePowTailSum (extremalQ k 2 : ℝ) 4 := by
      have := hbd.2; norm_num at this; linarith
    exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.sqrt_nonneg _)
      (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_nth_prime k).one_lt.le)))

/-- Elementary finite telescoping comparison: for all $a \ge 1$, $N$, and $m \ge 1$,
$\sum_{n = a + 1}^N n^{-(m + 1)} \le (m \cdot a^m)^{-1}$. -/
theorem sum_Ioc_one_div_pow_le {a N m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Ioc a N, (1 : ℝ) / (n : ℝ) ^ (m + 1) ≤
      1 / ((m : ℝ) * (a : ℝ) ^ m) := by
  by_cases haN : a ≤ N
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : ∀ n : ℕ, 1 ≤ n →
        (m : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (m + 1) ≤
          1 / (n : ℝ) ^ m - 1 / ((n + 1 : ℕ) : ℝ) ^ m := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hgeom : (m : ℝ) * (n : ℝ) ^ (m - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m := by
        have h := geom_sum₂_mul ((n + 1 : ℕ) : ℝ) (n : ℝ) m
        have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [hsub, mul_one] at h
        rw [← h]
        calc (m : ℝ) * (n : ℝ) ^ (m - 1)
            = ∑ _i ∈ Finset.range m, (n : ℝ) ^ (m - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.range m, ((n + 1 : ℕ) : ℝ) ^ i * (n : ℝ) ^ (m - 1 - i) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_lt : i < m := Finset.mem_range.mp hi
              have hle : (n : ℝ) ^ i ≤ ((n + 1 : ℕ) : ℝ) ^ i :=
                pow_le_pow_left₀ hn_pos.le (by push_cast; linarith) i
              calc (n : ℝ) ^ (m - 1)
                  = (n : ℝ) ^ i * (n : ℝ) ^ (m - 1 - i) := by
                    rw [← pow_add, Nat.add_sub_of_le (by omega)]
                _ ≤ ((n + 1 : ℕ) : ℝ) ^ i * (n : ℝ) ^ (m - 1 - i) :=
                    mul_le_mul_of_nonneg_right hle (by positivity)
      have h1 : (m : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (m + 1) ≤
          (m : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ m) := by
        refine div_le_div_of_nonneg_left hm_pos.le (by positivity) ?_
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
      have h2 : (m : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ m) =
          ((m : ℝ) * (n : ℝ) ^ (m - 1)) / ((n : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ m) := by
        have hpow : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm]
          rw [pow_succ']
        rw [hpow]; field_simp [hn_pos.ne', hn1_pos.ne']
      have h3 : ((m : ℝ) * (n : ℝ) ^ (m - 1)) / ((n : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ m) ≤
          (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) / ((n : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ m) :=
        div_le_div_of_nonneg_right hgeom (by positivity)
      have h4 : (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) / ((n : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ m) =
          1 / (n : ℝ) ^ m - 1 / ((n + 1 : ℕ) : ℝ) ^ m := by
        field_simp [hn_pos.ne', hn1_pos.ne']
      linarith
    have hbij : ∑ n ∈ Finset.Ioc a N, (m : ℝ) / (n : ℝ) ^ (m + 1) =
        ∑ n ∈ Finset.Ico a N, (m : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (m + 1) := by
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro n₁ hn₁ n₂ hn₂ h
        have := (Finset.mem_Ioc.mp hn₁).1; have := (Finset.mem_Ioc.mp hn₂).1; omega
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        exact ⟨n + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; have h1 := (Finset.mem_Ioc.mp hn).1; rw [Nat.sub_add_cancel (by omega)]
    have htele : ∑ n ∈ Finset.Ico a N,
        (1 / (n : ℝ) ^ m - 1 / ((n + 1 : ℕ) : ℝ) ^ m) =
        1 / (a : ℝ) ^ m - 1 / (N : ℝ) ^ m := by
      have h := Finset.sum_Ico_sub (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ m) haN
      rw [Finset.sum_sub_distrib] at h ⊢
      linarith
    have hmul_le : (m : ℝ) * ∑ n ∈ Finset.Ioc a N, (1 : ℝ) / (n : ℝ) ^ (m + 1) ≤
        1 / (a : ℝ) ^ m := by
      calc (m : ℝ) * ∑ n ∈ Finset.Ioc a N, (1 : ℝ) / (n : ℝ) ^ (m + 1)
          = ∑ n ∈ Finset.Ioc a N, (m : ℝ) / (n : ℝ) ^ (m + 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ n ∈ Finset.Ico a N, (m : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (m + 1) := hbij
        _ ≤ ∑ n ∈ Finset.Ico a N, (1 / (n : ℝ) ^ m - 1 / ((n + 1 : ℕ) : ℝ) ^ m) :=
            Finset.sum_le_sum fun n hn ↦ hstep n (ha.trans (Finset.mem_Ico.mp hn).1)
        _ = 1 / (a : ℝ) ^ m - 1 / (N : ℝ) ^ m := htele
        _ ≤ 1 / (a : ℝ) ^ m := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) ^ m by positivity]
    rw [le_div_iff₀ (by positivity)]
    have ha_pos : (0 : ℝ) < (a : ℝ) ^ m := by positivity
    linarith [(le_div_iff₀ ha_pos).mp hmul_le]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Elementary upper bound `(2.17)` for every band $1 \le m < r_k$:
$U_{k,m} \le 2 / (m \cdot q_{m+1,k}^m)$. -/
theorem extremalTailBand_le_two_div {k m : ℕ} (hm1 : 1 ≤ m) (hmr : m < extremalR k) :
    extremalTailBand k m ≤ 2 / ((m : ℝ) * (extremalQ k (m + 1) : ℝ) ^ m) := by
  rw [extremalTailBand_def]
  set S := (Finset.range (k + 1)).filter
    (fun j ↦ extremalQ k (m + 1) < Nat.nth Nat.Prime j ∧
      Nat.nth Nat.Prime j ≤ extremalQ k m)
  have h1 : ∑ j ∈ S,
      Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (m + 1)) /
        ((Nat.nth Nat.Prime j : ℝ) ^ (m + 1) - 1)) ≤
      2 * ∑ j ∈ S, (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
      Nat.ofNat_le_cast.mpr (Nat.prime_nth_prime j).two_le
    have hpow_ge4 : (4 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Nat.nth Nat.Prime j : ℝ) ^ 2 := pow_le_pow_left₀ zero_le_two hp2 2
        _ ≤ (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [log_div_sub_one_eq_neg_log_one_sub (by linarith)]
    exact neg_log_one_sub_le_two_mul (by positivity)
      ((one_div_le_one_div (by linarith) zero_lt_two).mpr (by linarith))
  have h2 : ∑ j ∈ S, (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) ≤
      ∑ n ∈ Finset.Ioc (extremalQ k (m + 1)) (extremalQ k m),
        (1 : ℝ) / (n : ℝ) ^ (m + 1) := by
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    rw [← Finset.sum_image (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (m + 1))
      (g := Nat.nth Nat.Prime) (fun a _ b _ h ↦ hmono.injective h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hj).2
  have h3 := sum_Ioc_one_div_pow_le (N := extremalQ k m)
    (extremalQ_prime (by omega) hmr).one_lt.le hm1
  calc _ ≤ 2 * ∑ j ∈ S, (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) := h1
    _ ≤ 2 * ∑ n ∈ Finset.Ioc (extremalQ k (m + 1)) (extremalQ k m),
          (1 : ℝ) / (n : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left h2 zero_le_two
    _ ≤ 2 * (1 / ((m : ℝ) * (extremalQ k (m + 1) : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_left h3 zero_le_two
    _ = 2 / ((m : ℝ) * (extremalQ k (m + 1) : ℝ) ^ m) := by ring

/-- Core tail bound `(2.18)`: whenever $2 \le r_k$,
$U_{k, r_k} \le 2 / q_{r_k, k}^{r_k - 1}$. -/
theorem extremalTailCore_le_two_div {k : ℕ} (hr : 2 ≤ extremalR k) :
    extremalTailCore k ≤ 2 / (extremalQ k (extremalR k) : ℝ) ^ (extremalR k - 1) := by
  rw [extremalTailCore_def]
  have hqr_pr : (extremalQ k (extremalR k)).Prime := extremalQ_prime (by omega) le_rfl
  have hqr_pos : 0 < (extremalQ k (extremalR k) : ℝ) := Nat.cast_pos.mpr hqr_pr.pos
  have hqr_ge2 : (2 : ℝ) ≤ (extremalQ k (extremalR k) : ℝ) := Nat.ofNat_le_cast.mpr hqr_pr.two_le
  have hterm_le : ∀ j ∈ Finset.range (extremalNu k + 1),
      Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1)) /
        ((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1)) ≤
      2 / (extremalQ k (extremalR k) : ℝ) ^ (extremalR k) := by
    intro j hj
    have hj_le : j ≤ extremalNu k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpj_ge2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
      Nat.ofNat_le_cast.mpr (Nat.prime_nth_prime j).two_le
    have hexp_ge : extremalR k ≤ extremalExp k j := by
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · rw [extremalExp_extremalNu hr]
      · exact extremalR_le_extremalExp_of_lt hr hlt
    have hpow_ge8 : (8 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Nat.nth Nat.Prime j : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hpj_ge2 3
        _ ≤ (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    have hlog_le : Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1)) /
        ((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1)) ≤
        2 / (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) := by
      rw [log_div_sub_one_eq_neg_log_one_sub (by linarith)]
      have := neg_log_one_sub_le_two_mul (by positivity :
        0 < 1 / (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1))
        ((one_div_le_one_div (by linarith) zero_lt_two).mpr (by linarith))
      linarith [show 2 * (1 / (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1)) =
        2 / (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) by ring]
    have hpow_gt : (extremalQ k (extremalR k) : ℝ) ^ (extremalR k) ≤
        (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) := by
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · rw [nth_prime_extremalNu (by omega), extremalExp_extremalNu hr]
        exact pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
      · have hpj_lt : Nat.nth Nat.Prime j < extremalQ k (extremalR k) := by
          rw [← nth_prime_extremalNu (by omega)]
          exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hlt
        have hlogj_pos : 0 < Real.log (Nat.nth Nat.Prime j : ℝ) := Real.log_pos (by linarith)
        have hlogj_lt : Real.log (Nat.nth Nat.Prime j : ℝ) <
            Real.log (extremalQ k (extremalR k) : ℝ) :=
          Real.log_lt_log (by linarith) (Nat.cast_lt.mpr hpj_lt)
        have hfl_ge1 : 1 ≤ ⌊((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
            Real.log (Nat.nth Nat.Prime j : ℝ)⌋₊ := by
          have := extremalR_le_extremalExp_of_lt hr hlt
          rw [extremalExp_def, ite_eq_left hlt] at this
          omega
        have hexp_succ : extremalExp k j + 1 =
            ⌊((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
              Real.log (Nat.nth Nat.Prime j : ℝ)⌋₊ := by
          rw [extremalExp_def, ite_eq_left hlt]; omega
        have hgt : ((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
            Real.log (Nat.nth Nat.Prime j : ℝ) - 1 <
            ((extremalExp k j + 1 : ℕ) : ℝ) := by
          rw [hexp_succ]
          linarith [Nat.lt_floor_add_one
            (((extremalR k + 1 : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ)) /
              Real.log (Nat.nth Nat.Prime j : ℝ))]
        have hmul := mul_lt_mul_of_pos_right hgt hlogj_pos
        rw [sub_mul, div_mul_cancel₀ _ hlogj_pos.ne', one_mul] at hmul
        have hexp_lt := Real.exp_lt_exp.mpr (show
          (extremalR k : ℝ) * Real.log (extremalQ k (extremalR k) : ℝ) <
            ((extremalExp k j + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ) by linarith)
        rw [mul_comm (extremalR k : ℝ), Real.exp_mul, Real.exp_log hqr_pos, Real.rpow_natCast,
          mul_comm ((extremalExp k j + 1 : ℕ) : ℝ), Real.exp_mul,
          Real.exp_log (by linarith : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ)),
          Real.rpow_natCast] at hexp_lt
        exact hexp_lt.le
    exact hlog_le.trans (div_le_div_of_nonneg_left zero_le_two (by positivity) hpow_gt)
  calc ∑ j ∈ Finset.range (extremalNu k + 1),
        Real.log (((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1)) /
          ((Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) - 1))
      ≤ ∑ _j ∈ Finset.range (extremalNu k + 1),
          2 / (extremalQ k (extremalR k) : ℝ) ^ (extremalR k) := Finset.sum_le_sum hterm_le
    _ = ((extremalNu k + 1 : ℕ) : ℝ) *
          (2 / (extremalQ k (extremalR k) : ℝ) ^ (extremalR k)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (extremalQ k (extremalR k) : ℝ) *
          (2 / (extremalQ k (extremalR k) : ℝ) ^ (extremalR k)) := by
        have hnu_le : extremalNu k + 1 ≤ extremalQ k (extremalR k) := by
          have := extremalNu_add_two_le_extremalQ (k := k) (by omega); omega
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnu_le) (by positivity)
    _ = 2 / (extremalQ k (extremalR k) : ℝ) ^ (extremalR k - 1) := by
        set q : ℝ := (extremalQ k (extremalR k) : ℝ)
        have hpow : q ^ (extremalR k) = q * q ^ (extremalR k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ extremalR k)]
          rw [pow_succ']
        rw [hpow]
        field_simp [hqr_pos.ne']

/-- Negligibility `(2.19)` of the higher bands and core sum:
$(\sum_{m=2}^{r_k - 1} U_{k,m} + U_{k,r_k}) \sqrt{p_k} \log p_k \to 0$. -/
theorem tendsto_higher_extremalTail_mul_zero :
    Tendsto (fun k : ℕ ↦
      ((∑ m ∈ Finset.Ico 2 (extremalR k), extremalTailBand k m) + extremalTailCore k) *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hpow_bd⟩ := exists_rpow_le_exp_mul_extremalQ_pow
  have htwo_pk : Tendsto (fun k : ℕ ↦ 2 * (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two tendsto_nth_prime_real
  have hlog2_div : Tendsto (fun k : ℕ ↦
      (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) ^ 2 /
        (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero.comp htwo_pk).pow 2
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr fun k ↦ ?_
    have h2pk_pos : 0 < 2 * (Nat.nth Nat.Prime k : ℝ) :=
      mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos)
    rw [Function.comp_apply, div_pow,
      ← Real.rpow_natCast ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 12 : ℝ)),
      ← Real.rpow_mul h2pk_pos.le]
    congr 2; norm_num
  have hub : Tendsto (fun k : ℕ ↦
      3 * Real.exp (2 * C₁) *
        ((Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) ^ 2 /
          (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 6 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hlog2_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards with k
    have hband_nn : ∀ m, 0 ≤ extremalTailBand k m := fun m ↦
      Finset.sum_nonneg fun j _ ↦ Real.log_nonneg (by
        have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
          Nat.ofNat_le_cast.mpr (Nat.prime_nth_prime j).two_le
        have hpow : 1 < (Nat.nth Nat.Prime j : ℝ) ^ (m + 1) :=
          one_lt_pow₀ (by linarith) (Nat.succ_ne_zero m)
        exact (one_le_div (by linarith)).mpr (by linarith))
    have hcore_nn : 0 ≤ extremalTailCore k :=
      Finset.sum_nonneg fun j _ ↦ Real.log_nonneg (by
        have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
          Nat.ofNat_le_cast.mpr (Nat.prime_nth_prime j).two_le
        have hpow : 1 < (Nat.nth Nat.Prime j : ℝ) ^ (extremalExp k j + 1) :=
          one_lt_pow₀ (by linarith) (Nat.succ_ne_zero _)
        exact (one_le_div (by linarith)).mpr (by linarith))
    exact mul_nonneg (add_nonneg (Finset.sum_nonneg fun m _ ↦ hband_nn m) hcore_nn)
      (mul_nonneg (Real.sqrt_nonneg _)
        (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_nth_prime k).one_lt.le)))
  · filter_upwards [hpow_bd, tendsto_extremalR.eventually_ge_atTop 4] with k hpk_bd hr4
    have h2pk_ge1 : (1 : ℝ) ≤ 2 * (Nat.nth Nat.Prime k : ℝ) := by
      have := Nat.ofNat_le_cast (α := ℝ).mpr (Nat.prime_nth_prime k).two_le; linarith
    have h2pk_pos : 0 < 2 * (Nat.nth Nat.Prime k : ℝ) := by linarith
    have hbands_le : ∑ m ∈ Finset.Ico 2 (extremalR k), extremalTailBand k m ≤
        (extremalR k : ℝ) *
          (Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ)) := by
      calc ∑ m ∈ Finset.Ico 2 (extremalR k), extremalTailBand k m
          ≤ ∑ _m ∈ Finset.Ico 2 (extremalR k),
              Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
            have hmr : m < extremalR k := (Finset.mem_Ico.mp hm).2
            have h1 := extremalTailBand_le_two_div (k := k) (by omega) hmr
            have h2 := hpk_bd (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmr⟩)
            rw [Nat.add_sub_cancel] at h2
            have hfrac : (2 / 3 : ℝ) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
              push_cast; linarith
            have hrpow_le : (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ) ≤
                Real.exp (2 * C₁) * (extremalQ k (m + 1) : ℝ) ^ m :=
              (Real.rpow_le_rpow_of_exponent_le h2pk_ge1 hfrac).trans h2
            have hq_pos : 0 < (extremalQ k (m + 1) : ℝ) ^ m :=
              pow_pos (Nat.cast_pos.mpr (extremalQ_prime (by omega) hmr).pos) m
            have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            calc extremalTailBand k m
                ≤ 2 / ((m : ℝ) * (extremalQ k (m + 1) : ℝ) ^ m) := h1
              _ ≤ 1 / (extremalQ k (m + 1) : ℝ) ^ m := by
                  rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith
              _ ≤ Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ) := by
                  rw [div_le_div_iff₀ hq_pos (by positivity)]; linarith
        _ = ((Finset.Ico 2 (extremalR k)).card : ℝ) *
              (Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (extremalR k : ℝ) *
              (Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ)) := by
            have hcard : (Finset.Ico 2 (extremalR k)).card ≤ extremalR k := by
              rw [Nat.card_Ico]; omega
            gcongr
    have hcore_le : extremalTailCore k ≤
        2 * Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ) := by
      have h1 := extremalTailCore_le_two_div (k := k) (by omega)
      have h2 := hpk_bd (extremalR k) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hfrac : (2 / 3 : ℝ) ≤ ((extremalR k - 1 : ℕ) : ℝ) / (extremalR k : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hcast : ((extremalR k - 1 : ℕ) : ℝ) = (extremalR k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hr4r : (4 : ℝ) ≤ (extremalR k : ℝ) := by exact_mod_cast hr4
        rw [hcast]; linarith
      have hrpow_le : (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ) ≤
          Real.exp (2 * C₁) * (extremalQ k (extremalR k) : ℝ) ^ (extremalR k - 1) :=
        (Real.rpow_le_rpow_of_exponent_le h2pk_ge1 hfrac).trans h2
      have hqr_pos : 0 < (extremalQ k (extremalR k) : ℝ) ^ (extremalR k - 1) :=
        pow_pos (Nat.cast_pos.mpr (extremalQ_prime (by omega) le_rfl).pos) _
      refine h1.trans ?_
      rw [div_le_div_iff₀ hqr_pos (by positivity)]
      linarith
    have hr_le := extremalR_le_log_two_mul_nth_prime k
    have hL_ge1 : (1 : ℝ) ≤ Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) :=
      (one_lt_log_two_mul_nth_prime k).le
    have hsum_comb : (∑ m ∈ Finset.Ico 2 (extremalR k), extremalTailBand k m) +
        extremalTailCore k ≤
        3 * Real.exp (2 * C₁) * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) /
          (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ) := by
      have h3 : (extremalR k : ℝ) + 2 ≤ 3 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by
        linarith
      calc _ ≤ (extremalR k : ℝ) *
              (Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ)) +
            2 * Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ) :=
          add_le_add hbands_le hcore_le
        _ = ((extremalR k : ℝ) + 2) *
              (Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ (3 * Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) *
              (Real.exp (2 * C₁) / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 3 * Real.exp (2 * C₁) * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) /
              (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ) := by ring
    have hM_le : Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ) ≤
        (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ) *
          Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) := by
      have hp_pos : 0 < (Nat.nth Nat.Prime k : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.log_le_log hp_pos (by linarith))
        (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_nth_prime k).one_lt.le))
        (Real.sqrt_nonneg _)
    calc ((∑ m ∈ Finset.Ico 2 (extremalR k), extremalTailBand k m) + extremalTailCore k) *
            (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))
        ≤ (3 * Real.exp (2 * C₁) * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) /
            (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ)) *
          ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ) *
            Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) :=
          mul_le_mul hsum_comb hM_le (mul_nonneg (Real.sqrt_nonneg _)
            (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_nth_prime k).one_lt.le)))
            (by positivity)
      _ = 3 * Real.exp (2 * C₁) *
            ((Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) ^ 2 /
              (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 6 : ℝ)) := by
          have hdiv : (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ) /
              (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ) =
              1 / (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_sub h2pk_pos, show (1 / 2 : ℝ) - 2 / 3 = -(1 / 6) by norm_num,
              Real.rpow_neg h2pk_pos.le, ← one_div]
          calc (3 * Real.exp (2 * C₁) * Real.log (2 * (Nat.nth Nat.Prime k : ℝ)) /
                  (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ)) *
                ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ) *
                  Real.log (2 * (Nat.nth Nat.Prime k : ℝ)))
              = 3 * Real.exp (2 * C₁) * (Real.log (2 * (Nat.nth Nat.Prime k : ℝ))) ^ 2 *
                  ((2 * (Nat.nth Nat.Prime k : ℝ)) ^ (1 / 2 : ℝ) /
                    (2 * (Nat.nth Nat.Prime k : ℝ)) ^ (2 / 3 : ℝ)) := by ring
            _ = _ := by rw [hdiv]; ring

/-- Total tail asymptotic: $U_k \sqrt{p_k} \log p_k \to \sqrt{2}$ as $k \to \infty$. -/
theorem tendsto_extremalTailSum_mul :
    Tendsto (fun k : ℕ ↦
      extremalTailSum k *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 (Real.sqrt 2)) := by
  have hsum := tendsto_extremalTailBand_one_mul.add tendsto_higher_extremalTail_mul_zero
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [tendsto_extremalR.eventually_ge_atTop 2] with k hr2
  rw [extremalTailSum_eq_sum_band_add_core hr2]
  have hIco : Finset.Ico 1 (extremalR k) = insert 1 (Finset.Ico 2 (extremalR k)) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp)]
  ring

/-! ### Section 2 `(2.21)` & Main Lemma `(2.7)` -/

/-- Main asymptotic `(2.21)`:
$(\log G(N_k^*) - (S(p_k) - \log\log\theta(p_k))) \sqrt{p_k} \log p_k \to -2\sqrt{2}$
(restoring the missing minus sign on the right-hand side of `(2.21)` in `arXiv:2201.02663v1`). -/
theorem tendsto_log_robinQuotient_extremalNumber_sub_mul :
    Tendsto (fun k : ℕ ↦
      (Real.log (extremalNumber k).robinQuotient -
        (PaperLib.EulerProduct.mertensLogSum (Nat.nth Nat.Prime k) -
          Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))))) *
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) *
          Real.log (Nat.nth Nat.Prime k : ℝ)))
      atTop (𝓝 (-(2 * Real.sqrt 2))) := by
  have hlim : Tendsto (fun k : ℕ ↦
      -(extremalTailSum k *
          (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))) -
        ((Real.log (Real.log (Real.log (extremalNumber k : ℝ))) -
            Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k)))) *
          (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))))
      atTop (𝓝 (-(2 * Real.sqrt 2))) := by
    have h := tendsto_extremalTailSum_mul.neg.sub
      tendsto_log_log_log_extremalNumber_sub_log_log_theta_mul
    convert h using 2
    ring
  refine hlim.congr' ?_
  filter_upwards [tendsto_extremalR.eventually_ge_atTop 2] with k hr2
  rw [log_robinQuotient_extremalNumber_eq hr2]
  ring

/-- Main Lemma `(2.7)` of `arXiv:2201.02663v1`: there exist sequences $\delta_k \to 0$ and
integers $N_k^*$ with $\mathrm{gpf}(N_k^*) = p_k$ and $3 \le N_k^*$ such that for all $k \ge 1$,
$S(p_k) - \log\log\theta(p_k) - (2\sqrt{2} + \delta_k) / (\sqrt{p_k} \log p_k) <
\log G(N_k^*)$. -/
theorem exists_extremal_robinQuotient_lower :
    ∃ (δ : ℕ → ℝ) (N : ℕ → ℕ),
      Tendsto δ atTop (𝓝 0) ∧
      ∀ k : ℕ, 1 ≤ k →
        (N k).greatestPrimeFactor = Nat.nth Nat.Prime k ∧
        3 ≤ N k ∧
        PaperLib.EulerProduct.mertensLogSum (Nat.nth Nat.Prime k) -
          Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))) -
          (2 * Real.sqrt 2 + δ k) /
            (Real.sqrt (Nat.nth Nat.Prime k : ℝ) *
              Real.log (Nat.nth Nat.Prime k : ℝ)) <
          Real.log (N k).robinQuotient := by
  let M : ℕ → ℝ := fun k ↦
    Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)
  let diff : ℕ → ℝ := fun k ↦
    (Real.log (extremalNumber k).robinQuotient -
      (PaperLib.EulerProduct.mertensLogSum (Nat.nth Nat.Prime k) -
        Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k))))) * M k
  let δ : ℕ → ℝ := fun k ↦ -(2 * Real.sqrt 2) - diff k + 1 / ((k : ℝ) + 1)
  refine ⟨δ, extremalNumber, ?_, fun k hk ↦ ?_⟩
  · have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h := (tendsto_const_nhds (x := -(2 * Real.sqrt 2))).sub
      tendsto_log_robinQuotient_extremalNumber_sub_mul |>.add hinv
    convert h using 2
    ring
  · refine ⟨greatestPrimeFactor_extremalNumber k, three_le_extremalNumber hk, ?_⟩
    have hpk_pos : 0 < (Nat.nth Nat.Prime k : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
    have hlogp_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) :=
      Real.log_pos (Nat.one_lt_cast.mpr (Nat.prime_nth_prime k).one_lt)
    have hM_pos : 0 < M k := mul_pos (Real.sqrt_pos.mpr hpk_pos) hlogp_pos
    have hinv_pos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hnum : -diff k < 2 * Real.sqrt 2 + δ k := by
      dsimp only [δ]
      linarith
    have hdiv : -diff k / M k < (2 * Real.sqrt 2 + δ k) / M k :=
      div_lt_div_of_pos_right hnum hM_pos
    have hcancel : -diff k / M k =
        (PaperLib.EulerProduct.mertensLogSum (Nat.nth Nat.Prime k) -
          Real.log (Real.log (Chebyshev.theta (Nat.nth Nat.Prime k)))) -
        Real.log (extremalNumber k).robinQuotient := by
      dsimp only [diff]
      rw [neg_div, mul_div_cancel_right₀ _ hM_pos.ne']
      ring
    rw [hcancel] at hdiv
    linarith

end Papers.arxiv_2201_02663
