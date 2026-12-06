module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v1),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12287.LinearClustersDensity

import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Linear-Form Prime Clusters and Primes in Short Arithmetic Progressions

This module formalizes Corollary `\ref{app}` (`\eqref{appeq}`) and Remark `\ref{reeq1}` from
Sections 1 and 3 of Yong-Gao Chen and Yuchen Ding, *Quantitative results of the Romanov type
representation functions* (`arXiv:2204.12287`), inside `Papers.arxiv_2204_12287.LinearClusters`,
and re-exports `cd_admissible_subfamily`, `maynard_dense_clusters_theorem`, `maynard_coprime`,
`theorem_M_smooth`, `theorem_M`, `linearFormPrimeCount_lower_bound`, and `proposition_pro` via
`Papers.arxiv_2204_12287.LinearClustersDensity`.

## Main declarations

- `Papers.arxiv_2204_12287.LinearClusters.corollary_app`: Corollary `\ref{app}` (`\eqref{appeq}`)
  giving $\pi(q n + y; q, a) - \pi(q n; q, a) \gg_\varepsilon \log y$ for
  $\gg x \exp(-\sqrt{\log x})$ integers $n \in [x, 2x)$.
- `Papers.arxiv_2204_12287.LinearClusters.remark_reeq1`: Remark `\ref{reeq1}` specializing
  Corollary `\ref{app}` to $q = a = 1$.

## Source correspondence

- `main.tex`:
  - Section 1, Corollary `\ref{app}` (lines 305–315) and Remark `\ref{reeq1}` (lines 316–323):
    `corollary_app`, `remark_reeq1`.
  - Section 3, proof of Corollary `\ref{app}` (lines 837–895): `corollary_app`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12287.LinearClusters

open Finset Real

/-! ### 1. Analytic Growth Helpers -/

private lemma log_le_rpow_div' {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    Real.log u ≤ u ^ δ / δ := by
  have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu δ)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma exists_log_rpow_le_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x → (Real.log x) ^ β ≤ x ^ α := by
  let δ : ℝ := α / (2 * β)
  have hδ : 0 < δ := by positivity
  let X : ℝ := max 2 ((1 / δ) ^ (1 / δ))
  refine ⟨X, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hX_le : (1 / δ) ^ (1 / δ) ≤ x := (le_max_right _ _).trans hx
  have hxδ : 1 / δ ≤ x ^ δ := by
    have h0 : 0 ≤ 1 / δ := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hX_le hδ.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hlog : Real.log x ≤ x ^ (2 * δ) := by
    have h1 := log_le_rpow_div' hδ hx_pos
    calc Real.log x ≤ x ^ δ / δ := h1
      _ = (1 / δ) * x ^ δ := by ring
      _ ≤ x ^ δ * x ^ δ := mul_le_mul_of_nonneg_right hxδ (Real.rpow_nonneg hx_pos.le δ)
      _ = x ^ (2 * δ) := by rw [← Real.rpow_add hx_pos]; ring_nf
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hpow := Real.rpow_le_rpow hlog_nn hlog hβ.le
  refine hpow.trans_eq ?_
  rw [← Real.rpow_mul hx_pos.le]
  congr 1
  dsimp [δ]
  field_simp [hβ.ne']

private lemma exists_rpow_mul_exp_neg_sqrt_le_one {C c m : ℝ}
    (_hC : 0 ≤ C) (hc : 0 < c) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u → C * u ^ m * Real.exp (-c * Real.sqrt u) ≤ 1 := by
  let k : ℕ := ⌈max m 0⌉₊ + 1
  let R : ℝ := ((2 * k + 1).factorial : ℝ) / (c / 2) ^ (2 * k + 1)
  refine ⟨max (max 1 (R ^ 2)) ((Real.log (max 1 C) / (c / 2)) ^ 2),
    (le_max_left 1 (R ^ 2)).trans (le_max_left _ _), fun u hu ↦ ?_⟩
  have huU₁ := (le_max_left _ _).trans hu
  have huU₂ := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := (le_max_left _ _).trans huU₁
  have hu0 : 0 < u := by linarith only [hu1]
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hR_le : R ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ R)]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans huU₁)
  have hexp := Real.pow_div_factorial_le_exp ((c / 2) * Real.sqrt u) (by positivity) (2 * k + 1)
  have hfac_pos : (0 : ℝ) < (2 * k + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 : (Real.sqrt u) ^ (2 * k + 1) ≤ R * Real.exp ((c / 2) * Real.sqrt u) := by
    have hmul : ((c / 2) * Real.sqrt u) ^ (2 * k + 1) ≤
        ((2 * k + 1).factorial : ℝ) * Real.exp ((c / 2) * Real.sqrt u) :=
      ((div_le_iff₀ hfac_pos).mp hexp).trans_eq (mul_comm _ _)
    rw [mul_pow] at hmul
    dsimp [R]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith only [hmul]
  have h2 : (Real.sqrt u) ^ (2 * k) ≤ Real.exp ((c / 2) * Real.sqrt u) := by
    have hmul : Real.sqrt u * (Real.sqrt u) ^ (2 * k) ≤
        Real.sqrt u * Real.exp ((c / 2) * Real.sqrt u) :=
      calc Real.sqrt u * (Real.sqrt u) ^ (2 * k) = (Real.sqrt u) ^ (2 * k + 1) := by ring
        _ ≤ R * Real.exp ((c / 2) * Real.sqrt u) := h1
        _ ≤ Real.sqrt u * Real.exp ((c / 2) * Real.sqrt u) :=
            mul_le_mul_of_nonneg_right hR_le (Real.exp_pos _).le
    exact le_of_mul_le_mul_left hmul hsqrt_pos
  have hum : u ^ m ≤ Real.exp ((c / 2) * Real.sqrt u) := by
    have hm_le : m ≤ (k : ℝ) :=
      (le_max_left m 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    calc u ^ m ≤ u ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hm_le
      _ = (Real.sqrt u) ^ (2 * k) := by rw [Real.rpow_natCast, pow_mul, Real.sq_sqrt hu0.le]
      _ ≤ Real.exp ((c / 2) * Real.sqrt u) := h2
  have hC_exp : C ≤ Real.exp ((c / 2) * Real.sqrt u) := by
    have hlogC : Real.log (max 1 C) / (c / 2) ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg (le_max_left 1 C)) (by positivity))]
      exact Real.sqrt_le_sqrt huU₂
    have hmul : Real.log (max 1 C) ≤ (c / 2) * Real.sqrt u := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < c / 2)).mp hlogC; linarith only [this]
    calc C ≤ max 1 C := le_max_right _ _
      _ = Real.exp (Real.log (max 1 C)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((c / 2) * Real.sqrt u) := Real.exp_le_exp.mpr hmul
  have hexp_eq : Real.exp ((c / 2) * Real.sqrt u) * Real.exp ((c / 2) * Real.sqrt u) =
      Real.exp (c * Real.sqrt u) := by rw [← Real.exp_add]; congr 1; ring
  have hprod : C * u ^ m ≤ Real.exp (c * Real.sqrt u) :=
    (mul_le_mul hC_exp hum (Real.rpow_nonneg hu0.le m) (Real.exp_pos _).le).trans_eq hexp_eq
  rw [show -c * Real.sqrt u = -(c * Real.sqrt u) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  exact hprod

/-! ### 2. Interval Prime-Counting and Case Lemmas for Corollary `\ref{app}` -/

private lemma int_isCoprime_natCast {a b : ℕ} (h : Nat.Coprime a b) :
    IsCoprime (a : ℤ) (b : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using h)

private lemma primeCountingMod_sub_eq_card_Ioc {z₁ z₂ : ℝ} (_hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂)
    (q : ℕ) (a : ℤ) :
    (Nat.primeCountingMod z₂ q a : ℝ) - (Nat.primeCountingMod z₁ q a : ℝ) =
      (((Finset.Ioc ⌊z₁⌋₊ ⌊z₂⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) := by
  classical
  rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def]
  let S₂ := (Finset.Icc 1 ⌊z₂⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])
  let S₁ := (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])
  have hsub : S₁ ⊆ S₂ :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hz₁₂))
  have hsdiff : S₂ \ S₁ =
      (Finset.Ioc ⌊z₁⌋₊ ⌊z₂⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)]) := by
    ext p
    simp only [S₂, S₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hp₂⟩, hp, hm⟩, hnot⟩
      refine ⟨⟨?_, hp₂⟩, hp, hm⟩
      by_contra hle; exact hnot ⟨⟨hp.one_le, not_lt.mp hle⟩, hp, hm⟩
    · rintro ⟨⟨hp₁, hp₂⟩, hp, hm⟩
      exact ⟨⟨⟨hp.one_le, hp₂⟩, hp, hm⟩, fun h ↦ by omega⟩
  change (S₂.card : ℝ) - (S₁.card : ℝ) = _
  rw [← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub, hsdiff]

private lemma primeCountingMod_sub_le_div_add_two {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y)
    {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    (Nat.primeCountingMod (z + y) q a : ℝ) - (Nat.primeCountingMod z q a : ℝ) ≤
      y / (q : ℝ) + 2 := by
  rw [primeCountingMod_sub_eq_card_Ioc hz (by linarith only [hy])]
  let k : ℕ := ⌊z + y⌋₊ - ⌊z⌋₊
  have hsub_le : ((Finset.Ioc ⌊z⌋₊ ⌊z + y⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card ≤
      ((Finset.Ioc 0 k).filter
        (fun m : ℕ ↦ (m : ℤ) ≡ a - (⌊z⌋₊ : ℤ) [ZMOD (q : ℤ)])).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p - ⌊z⌋₊) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · obtain ⟨hI, _, hm⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ioc.mp hI
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨Nat.sub_pos_of_lt hp_lo, Nat.sub_le_sub_right hp_hi ⌊z⌋₊⟩, ?_⟩
      rw [Nat.cast_sub hp_lo.le]
      exact Int.ModEq.sub_right _ hm
    · obtain ⟨hI₁, _⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hI₂, _⟩ := Finset.mem_filter.mp hp₂
      have := (Finset.mem_Ioc.mp hI₁).1
      have := (Finset.mem_Ioc.mp hI₂).1
      dsimp at heq; omega
  have hcard_le := hsub_le.trans (Nat.card_Ioc_filter_modEq_le hq (a - (⌊z⌋₊ : ℤ)))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hk_le : (k : ℝ) ≤ y + 1 := by
    have h1 : (⌊z + y⌋₊ : ℝ) ≤ z + y := Nat.floor_le (by linarith only [hz, hy])
    have h2 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
    have hfl : ⌊z⌋₊ ≤ ⌊z + y⌋₊ := Nat.floor_mono (by linarith only [hy])
    dsimp [k]
    rw [Nat.cast_sub hfl]
    linarith only [h1, h2]
  have hdiv_le : ((k / q : ℕ) : ℝ) ≤ (k : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hcast : (((Finset.Ioc ⌊z⌋₊ ⌊z + y⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ) ≤ (k / q : ℕ) + 1 := by
    exact_mod_cast hcard_le
  have h1 : (k : ℝ) / (q : ℝ) ≤ (y + 1) / (q : ℝ) := div_le_div_of_nonneg_right hk_le hq_pos.le
  have h2 : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hq)
  have hsplit : (y + 1) / (q : ℝ) = y / (q : ℝ) + 1 / (q : ℝ) := add_div y 1 (q : ℝ)
  linarith only [hcast, hdiv_le, h1, h2, hsplit]

private lemma logIntegral_sub_ge_div_log' {z₁ z₂ : ℝ} (hz₁ : 2 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    (z₂ - z₁) / Real.log z₂ ≤ TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁ := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) MeasureTheory.volume 2 z₁ := by
    simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) MeasureTheory.volume z₁ z₂ := by
    simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 (by linarith) (by linarith)
  have hsub : TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁ =
      ∫ t in z₁..z₂, (Real.log t)⁻¹ := by
    rw [TauCeti.Real.logIntegral_def, TauCeti.Real.logIntegral_def,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring
  rw [hsub]
  simpa using TauCeti.Real.le_integral_inv_log_pow 1 (by linarith) hz₁₂

private lemma app_case_one {ε' C₀ c_M x_M : ℝ} (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 100)
    (hC₀ : 0 < C₀) (_hc_M : 0 < c_M)
    (hM : ∀ {x : ℝ} {k : ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ},
      x_M ≤ x → C₀ ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log x) ^ (1 / 5 : ℝ) →
      (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) < 0.9 * Real.log (Real.log x) ∧
        0 ≤ v i ∧ (v i : ℝ) ≤ x ^ (1 / 5 : ℝ) ∧ IsCoprime (u i : ℤ) (v i)) →
      Function.Injective (fun i : Fin k ↦ (u i, v i)) →
      c_M * x * Real.exp (-C₀ * (Real.log x) ^ (1 / 5 : ℝ)) ≤
        (Int.primeClusterCount Set.univ {p : ℕ | p.Prime} k u v x
          (C₀⁻¹ * Real.log (k : ℝ)) : ℝ))
    {x y : ℝ} {a q : ℕ} (hx_e : Real.exp (Real.exp 1) < x) (hx_M : x_M ≤ x)
    (hy1 : 1 < y) (hy_lo : (max C₀ 4 + 1) ^ (2 / ε') ≤ y) (hy_hi : y ≤ (Real.log x) ^ (3 : ℕ))
    (ha1 : 1 ≤ a) (haq : a ≤ q) (hcop : Nat.Coprime a q)
    (hq_lt_y : (q : ℝ) < y ^ (1 - ε')) (hq_lt_log : (q : ℝ) < 0.9 * Real.log (Real.log x))
    (hx_exp : C₀ * (Real.log x) ^ (1 / 5 : ℝ) ≤ Real.sqrt (Real.log x))
    (hx_kq : (Real.log x) ^ (1 / 5 : ℝ) * Real.log x ≤ x ^ (1 / 5 : ℝ))
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≤ c_M) (hc₂ : c₂ ≤ ε' / (4 * C₀)) :
    c₁ * x * Real.exp (-Real.sqrt (Real.log x)) ≤
      (((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
            (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)).card : ℝ) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_e
  have hlogx1 : 1 ≤ Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos _) hx_e
    rw [Real.log_exp] at h
    exact (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans h.le
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx1]
  let k : ℕ := ⌊y ^ (ε' / 2)⌋₊
  have hy_pow_ge : max C₀ 4 + 1 ≤ y ^ (ε' / 2) := by
    have h0 : 0 ≤ (max C₀ 4 + 1 : ℝ) := by positivity
    have h := Real.rpow_le_rpow (by positivity) hy_lo (by positivity : 0 ≤ ε' / 2)
    rwa [← Real.rpow_mul h0, div_mul_div_cancel₀ hε'_pos.ne', div_self (by norm_num),
      Real.rpow_one] at h
  have hk_ge_C₀ : C₀ ≤ (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one (y ^ (ε' / 2))
    have h1 : C₀ + 1 ≤ max C₀ 4 + 1 := by linarith only [le_max_left C₀ 4]
    linarith only [hlt, h1, hy_pow_ge]
  have hk_ge4 : 4 ≤ k := by
    have hle : (4 : ℝ) ≤ y ^ (ε' / 2) :=
      (by linarith only [le_max_right C₀ 4] : (4 : ℝ) ≤ max C₀ 4 + 1).trans hy_pow_ge
    exact Nat.le_floor (by norm_num; linarith only [hle])
  have hk_le_y : (k : ℝ) ≤ y ^ (ε' / 2) :=
    Nat.floor_le (Real.rpow_nonneg (by linarith only [hy1]) _)
  have hk_le_log : (k : ℝ) ≤ (Real.log x) ^ (1 / 5 : ℝ) := by
    have hpow1 : y ^ (ε' / 2) ≤ ((Real.log x) ^ (3 : ℕ)) ^ (ε' / 2) :=
      Real.rpow_le_rpow (by linarith only [hy1]) hy_hi (by positivity)
    have hpow2 : ((Real.log x) ^ (3 : ℕ)) ^ (ε' / 2) = (Real.log x) ^ (3 * ε' / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; congr 1; push_cast; ring
    exact hk_le_y.trans (hpow1.trans (hpow2.trans_le
      (Real.rpow_le_rpow_of_exponent_le hlogx1 (by linarith only [hε'_le] : 3 * ε' / 2 ≤ 1 / 5))))
  let u : Fin k → ℕ := fun _ ↦ q
  let v : Fin k → ℤ := fun i ↦ (i : ℤ) * (q : ℤ) + (a : ℤ)
  have hq1 : 1 ≤ q := ha1.trans haq
  have hq_logx : (q : ℝ) ≤ Real.log x := by
    have h1 : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    linarith only [hq_lt_log, h1, Real.log_nonneg hlogx1]
  have huv : ∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) < 0.9 * Real.log (Real.log x) ∧
      0 ≤ v i ∧ (v i : ℝ) ≤ x ^ (1 / 5 : ℝ) ∧ IsCoprime (u i : ℤ) (v i) := fun i ↦ by
    refine ⟨hq1, hq_lt_log, by positivity, ?_, ?_⟩
    · have hi_le : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      have haq_r : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast haq
      have hv_le_kq : (v i : ℝ) ≤ (k : ℝ) * (q : ℝ) := by
        dsimp [v]; push_cast; nlinarith only [hi_le, haq_r]
      exact hv_le_kq.trans ((mul_le_mul hk_le_log hq_logx (Nat.cast_nonneg q)
        (Real.rpow_nonneg hlogx_pos.le _)).trans hx_kq)
    · rcases int_isCoprime_natCast hcop with ⟨s, t, hst⟩
      exact ⟨t - s * (i : ℤ), s, by dsimp [v]; linear_combination hst⟩
  have hinj : Function.Injective (fun i : Fin k ↦ (u i, v i)) := fun i j hij ↦ by
    have h1 : (i : ℤ) * (q : ℤ) + (a : ℤ) = (j : ℤ) * (q : ℤ) + (a : ℤ) := congrArg Prod.snd hij
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hq0 (add_right_cancel h1)))
  have hM_bd := hM hx_M hk_ge_C₀ hk_le_log huv hinj
  have hlogk_lb : c₂ * Real.log y ≤ C₀⁻¹ * Real.log (k : ℝ) := by
    have hk_half : (1 / 2 : ℝ) * y ^ (ε' / 2) ≤ (k : ℝ) := by
      have hlt := Nat.lt_floor_add_one (y ^ (ε' / 2))
      have h5 : (5 : ℝ) ≤ y ^ (ε' / 2) :=
        (by linarith only [le_max_right C₀ 4] : (5 : ℝ) ≤ max C₀ 4 + 1).trans hy_pow_ge
      linarith only [hlt, h5]
    have hy4_ge2 : (2 : ℝ) ≤ y ^ (ε' / 4) := by
      have h1 : (4 : ℝ) ≤ y ^ (ε' / 2) :=
        (by linarith only [le_max_right C₀ 4] : (4 : ℝ) ≤ max C₀ 4 + 1).trans hy_pow_ge
      have hsq : y ^ (ε' / 2) = (y ^ (ε' / 4)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hy1])]; congr 1; ring
      rw [hsq] at h1; nlinarith only [h1, Real.rpow_nonneg (by linarith only [hy1]) (ε' / 4)]
    have hk_ge_y4 : y ^ (ε' / 4) ≤ (k : ℝ) := by
      have hmul : y ^ (ε' / 2) = y ^ (ε' / 4) * y ^ (ε' / 4) := by
        rw [← Real.rpow_add (by linarith only [hy1])]; congr 1; ring
      exact (by rw [hmul]; nlinarith only [hy4_ge2] :
        y ^ (ε' / 4) ≤ (1 / 2 : ℝ) * y ^ (ε' / 2)).trans hk_half
    have hlogk : (ε' / 4) * Real.log y ≤ Real.log (k : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos (by linarith only [hy1]) _) hk_ge_y4
      rwa [Real.log_rpow (by linarith only [hy1])] at h
    calc c₂ * Real.log y ≤ (ε' / (4 * C₀)) * Real.log y :=
          mul_le_mul_of_nonneg_right hc₂ (Real.log_nonneg hy1.le)
      _ = C₀⁻¹ * ((ε' / 4) * Real.log y) := by ring
      _ ≤ C₀⁻¹ * Real.log (k : ℝ) := mul_le_mul_of_nonneg_left hlogk (by positivity)
  have hk_mul_q : (k : ℝ) * (q : ℝ) ≤ y := by
    have hy_split : y ^ (ε' / 2) * y ^ (1 - ε') ≤ y := by
      rw [← Real.rpow_add (by linarith only [hy1])]
      exact (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith only [hε'_pos])).trans_eq
        (Real.rpow_one y)
    exact (mul_le_mul hk_le_y hq_lt_y.le (Nat.cast_nonneg q)
      (Real.rpow_nonneg (by linarith only [hy1]) _)).trans hy_split
  have hcard_le : Int.primeClusterCount Set.univ {p : ℕ | p.Prime} k u v x
      (C₀⁻¹ * Real.log (k : ℝ)) ≤
      ((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
            (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    obtain ⟨hn_dyad, hcard_ge⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hn_dyad, hlogk_lb.trans (hcard_ge.trans ?_)⟩
    have hn_nonneg : 0 ≤ (n : ℝ) := by
      have := (Int.mem_dyadicFinset_iff.mp hn_dyad).1; linarith only [hx_pos, this]
    rw [primeCountingMod_sub_eq_card_Ioc (by positivity) (by linarith only [hy1]) q a]
    refine Nat.cast_le.mpr ?_
    refine Finset.card_le_card_of_injOn (fun z : ℤ ↦ z.toNat) (fun z hz ↦ ?_)
      (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_)
    · obtain ⟨⟨i, hi_eq⟩, p, hp_mem, hp_eq⟩ := Int.mem_primeClusterValues_iff.mp hz
      have hp_prime : p.Prime := hp_mem
      have hz_eq_p : z = (p : ℤ) := hp_eq.symm
      dsimp only
      rw [hz_eq_p, Int.toNat_natCast]
      have hp_real : (p : ℝ) = (q : ℝ) * (n : ℝ) + ((i : ℕ) : ℝ) * (q : ℝ) + (a : ℝ) := by
        have h1 : (p : ℤ) = (q : ℤ) * n + ((i : ℤ) * (q : ℤ) + (a : ℤ)) :=
          hz_eq_p.symm.trans hi_eq.symm
        have h2 : (p : ℝ) = ((q : ℤ) * n + ((i : ℤ) * (q : ℤ) + (a : ℤ)) : ℤ) := by
          exact_mod_cast h1
        push_cast at h2; linarith only [h2]
      have hp_gt : (q : ℝ) * (n : ℝ) < (p : ℝ) := by
        have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have hiq_nn : 0 ≤ ((i : ℕ) : ℝ) * (q : ℝ) := by positivity
        linarith only [hp_real, ha1_r, hiq_nn]
      have hp_le : (p : ℝ) ≤ (q : ℝ) * (n : ℝ) + y := by
        have hi_le : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
        have haq_r : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast haq
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith only [hp_real, hi_le, haq_r, hk_mul_q, hq_nn]
      have hp_mod : (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)] := by
        rw [hz_eq_p.symm.trans hi_eq.symm]
        exact Int.modEq_iff_dvd.mpr ⟨-(n + (i : ℤ)), by dsimp [u, v]; ring⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hp_gt, Nat.le_floor hp_le⟩,
          hp_prime, hp_mod⟩
    · obtain ⟨_, p₁, _, hp₁⟩ := Int.mem_primeClusterValues_iff.mp hz₁
      obtain ⟨_, p₂, _, hp₂⟩ := Int.mem_primeClusterValues_iff.mp hz₂
      dsimp only at heq
      rw [← hp₁, ← hp₂, Int.toNat_natCast, Int.toNat_natCast] at heq
      rw [← hp₁, ← hp₂, heq]
  have hcast : (Int.primeClusterCount Set.univ {p : ℕ | p.Prime} k u v x
      (C₀⁻¹ * Real.log (k : ℝ)) : ℝ) ≤
      (((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
            (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hexp_mono : c₁ * x * Real.exp (-Real.sqrt (Real.log x)) ≤
      c_M * x * Real.exp (-C₀ * (Real.log x) ^ (1 / 5 : ℝ)) := by
    have hexp_le : Real.exp (-Real.sqrt (Real.log x)) ≤
        Real.exp (-C₀ * (Real.log x) ^ (1 / 5 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [hx_exp])
    gcongr
  exact hexp_mono.trans (hM_bd.trans hcast)

private lemma app_case_two {M_thresh ε' x_lb : ℝ} (hM_thresh : 0 < M_thresh) (hε' : 0 < ε')
    (hlb : ∀ {x : ℝ} {u : ℕ} {v : ℤ}, x_lb ≤ x →
      1 ≤ u → (u : ℝ) ≤ (Real.log x) ^ (1 : ℝ) →
      0 ≤ v → (v : ℝ) ≤ x ^ (1 / 5 : ℝ) → IsCoprime (u : ℤ) v →
      (2 * (u : ℝ) / (3 * (u.totient : ℝ))) * (x / Real.log x) ≤
        (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ))
    {x y : ℝ} {a q : ℕ} (hx_e : Real.exp (Real.exp 1) < x) (hx_lb : x_lb ≤ x)
    (hy1 : 1 < y) (hy_hi : y < (M_thresh + 1) ^ (2 / ε'))
    (ha1 : 1 ≤ a) (haq : a ≤ q) (hcop : Nat.Coprime a q)
    (hq_lt_y : (q : ℝ) < y ^ (1 - ε')) (hq_lt_log : (q : ℝ) < 0.9 * Real.log (Real.log x))
    (hx_a : Real.log x ≤ x ^ (1 / 5 : ℝ))
    (hx_exp : (2 / 3 : ℝ) / Real.log x ≥ Real.exp (-Real.sqrt (Real.log x)))
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≤ 1) (hc₂ : c₂ ≤ ε' / (2 * Real.log (M_thresh + 1))) :
    c₁ * x * Real.exp (-Real.sqrt (Real.log x)) ≤
      (((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
            (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)).card : ℝ) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_e
  have hlogx1 : 1 ≤ Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos _) hx_e
    rw [Real.log_exp] at h
    exact (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans h.le
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx1]
  have hq1 : 1 ≤ q := ha1.trans haq
  have hq_logx : (q : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have h1 : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    linarith only [hq_lt_log, h1, Real.log_nonneg hlogx1]
  have ha_le_x5 : ((a : ℤ) : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    have haq_r : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast haq
    rw [Real.rpow_one] at hq_logx
    exact_mod_cast (haq_r.trans hq_logx).trans hx_a
  have hcop_z : IsCoprime (q : ℤ) (a : ℤ) := (int_isCoprime_natCast hcop).symm
  have hpi_lb := hlb hx_lb hq1 hq_logx (by exact_mod_cast (by omega : (0 : ℤ) ≤ a))
    ha_le_x5 hcop_z
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have hq_div_tot : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) :=
    (one_le_div htot_pos).mpr (Nat.cast_le.mpr (Nat.totient_le q))
  have hx_div_nn : 0 ≤ x / Real.log x := div_nonneg hx_pos.le hlogx_pos.le
  have htwo_thirds : (2 / 3 : ℝ) * (x / Real.log x) ≤
      (Int.linearFormPrimeCount {p : ℕ | p.Prime} q (a : ℤ) Set.univ x : ℝ) := by
    calc (2 / 3 : ℝ) * (x / Real.log x)
        = (2 / 3) * 1 * (x / Real.log x) := by ring
      _ ≤ (2 / 3) * ((q : ℝ) / (q.totient : ℝ)) * (x / Real.log x) := by gcongr
      _ = (2 * (q : ℝ) / (3 * (q.totient : ℝ))) * (x / Real.log x) := by ring
      _ ≤ _ := hpi_lb
  have hc2_log_le : c₂ * Real.log y ≤ 1 := by
    have hM_ge1 : 1 ≤ M_thresh + 1 := by linarith only [hM_thresh]
    have hlogM_pos : 0 < Real.log (M_thresh + 1) :=
      Real.log_pos (by linarith only [hM_thresh] : 1 < M_thresh + 1)
    have hlogy_lt : Real.log y < (2 / ε') * Real.log (M_thresh + 1) := by
      have h := Real.log_lt_log (by linarith only [hy1]) hy_hi
      rwa [Real.log_rpow (by linarith only [hM_ge1])] at h
    calc c₂ * Real.log y
        ≤ (ε' / (2 * Real.log (M_thresh + 1))) * ((2 / ε') * Real.log (M_thresh + 1)) :=
          mul_le_mul hc₂ hlogy_lt.le (Real.log_nonneg hy1.le) (by positivity)
      _ = 1 := by field_simp [hε'.ne', hlogM_pos.ne']
  have hq_lt_y1 : (q : ℝ) ≤ y := by
    have hy_pow : y ^ (1 - ε') ≤ y :=
      (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith only [hε'])).trans_eq (Real.rpow_one y)
    exact hq_lt_y.le.trans hy_pow
  have hcard_le : Int.linearFormPrimeCount {p : ℕ | p.Prime} q (a : ℤ) Set.univ x ≤
      ((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
            (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)).card := by
    classical
    rw [Int.linearFormPrimeCount_def]
    refine Finset.card_le_card fun n hn ↦ ?_
    obtain ⟨hn_dyad, p, hp_mem, hp_eq⟩ := Finset.mem_filter.mp hn
    have hp_prime : p.Prime := hp_mem
    have hn_nonneg : 0 ≤ (n : ℝ) := by
      have := (Int.mem_dyadicFinset_iff.mp hn_dyad).1; linarith only [hx_pos, this]
    refine Finset.mem_filter.mpr ⟨hn_dyad, hc2_log_le.trans ?_⟩
    rw [primeCountingMod_sub_eq_card_Ioc (by positivity) (by linarith only [hy1]) q a]
    have hp_real : (p : ℝ) = (q : ℝ) * (n : ℝ) + (a : ℝ) := by
      have h : (p : ℝ) = ((q : ℤ) * n + (a : ℤ) : ℤ) := by exact_mod_cast hp_eq.symm
      push_cast at h; exact h
    have hp_gt : (q : ℝ) * (n : ℝ) < (p : ℝ) := by
      have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      linarith only [hp_real, ha1_r]
    have hp_le : (p : ℝ) ≤ (q : ℝ) * (n : ℝ) + y := by
      have haq_r : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast haq
      linarith only [hp_real, haq_r, hq_lt_y1]
    have hp_mod : (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)] := by
      rw [← hp_eq]; exact Int.modEq_iff_dvd.mpr ⟨-n, by ring⟩
    have hp_in : p ∈ (Finset.Ioc ⌊(q : ℝ) * (n : ℝ)⌋₊ ⌊(q : ℝ) * (n : ℝ) + y⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)]) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hp_gt, Nat.le_floor hp_le⟩,
          hp_prime, hp_mod⟩
    simpa only [Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨p, hp_in⟩))
  have hcast : (Int.linearFormPrimeCount {p : ℕ | p.Prime} q (a : ℤ) Set.univ x : ℝ) ≤
      (((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
            (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)).card : ℝ) := by
    exact_mod_cast hcard_le
  calc c₁ * x * Real.exp (-Real.sqrt (Real.log x))
      ≤ 1 * x * ((2 / 3 : ℝ) / Real.log x) := by gcongr
    _ = (2 / 3 : ℝ) * (x / Real.log x) := by ring
    _ ≤ _ := htwo_thirds.trans hcast

private lemma div_log_le_div_log' {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hloga : 1 ≤ Real.log a := by
    have := Real.log_le_log (Real.exp_pos 1) ha
    rwa [Real.log_exp] at this
  have hlogb : 1 ≤ Real.log b := hloga.trans (Real.log_le_log ha_pos hab)
  have hdiv1 : 1 ≤ b / a := (one_le_div ha_pos).mpr hab
  have hlog_div : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div hb_pos.ne' ha_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  have hmul : b / a - 1 ≤ (b / a - 1) * Real.log a :=
    le_mul_of_one_le_right (sub_nonneg.mpr hdiv1) hloga
  have hba : Real.log b ≤ (b / a) * Real.log a := by linarith only [hlog_div, hmul]
  have hcross : a * Real.log b ≤ b * Real.log a := by
    have := mul_le_mul_of_nonneg_left hba ha_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ ha_pos.ne'] at this
  exact (div_le_div_iff₀ (by linarith only [hloga]) (by linarith only [hlogb])).mpr hcross

private lemma app_case_three {c_sw C_sw : ℝ} (hc_sw : 0 < c_sw) (_hC_sw : 0 < C_sw)
    (hSW : ∀ z : ℝ, 2 ≤ z → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log z) ^ (1 : ℝ) →
      ∀ b : ℤ, IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod z q b : ℝ) - TauCeti.Real.logIntegral z / (q.totient : ℝ)| ≤
          C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z)))
    {x y : ℝ} {a q : ℕ} (hx_e : Real.exp (Real.exp 1) < x)
    (hy_lo : (Real.log x) ^ (3 : ℕ) < y) (hy_hi : y ≤ (q : ℝ) * x / 2)
    (ha1 : 1 ≤ a) (haq : a ≤ q) (hcop : Nat.Coprime a q)
    (hq_lt_log : (q : ℝ) < 0.9 * Real.log (Real.log x))
    (hx_log144 : 144 ≤ Real.log x)
    (hx_sw : 4 * C_sw * (Real.log x) ^ (2 : ℕ) * Real.exp (-c_sw * Real.sqrt (Real.log x)) ≤
      1 / 24)
    (hx_pigeon1 : 2 * Real.log x * Real.exp (-Real.sqrt (Real.log x)) ≤ 1 / 12)
    (hx_pigeon2 : 6 * (Real.log (Real.log x)) ^ 2 ≤ (Real.log x) ^ 2 / 12)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≤ 1) (hc₂ : c₂ ≤ 1) :
    c₁ * x * Real.exp (-Real.sqrt (Real.log x)) ≤
      (((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
            (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)).card : ℝ) := by
  have hx2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp 1) :=
      Real.exp_le_exp.mpr (by linarith only [h1])
    linarith only [h1, h2, hx_e]
  have hx_pos : 0 < x := by linarith only [hx2]
  have hlogx1 : 1 ≤ Real.log x := by linarith only [hx_log144]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx1]
  have hq1 : 1 ≤ q := ha1.trans haq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hy_pos : 0 < y := lt_trans (pow_pos hlogx_pos 3) hy_lo
  have hq_logx : (q : ℝ) ≤ Real.log x := by
    have h1 : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    have h2 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx1
    linarith only [hq_lt_log, h1, h2]
  have hq_loglogx : (q : ℝ) ≤ Real.log (Real.log x) := by
    have h1 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx1
    linarith only [hq_lt_log, h1]
  let D : Finset ℤ := Int.dyadicFinset Set.univ x
  let f : ℤ → ℝ := fun n ↦
    (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
      (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)
  let P : Finset ℕ := (Finset.Ioc ⌊(3 / 2 : ℝ) * (q : ℝ) * x⌋₊ ⌊2 * (q : ℝ) * x⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])
  have hy_q_ge2 : 2 ≤ y / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos]
    have hlog_sq : 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hx_log144]
    have hlogx_cube : 2 * Real.log x ≤ (Real.log x) ^ (3 : ℕ) := by
      nlinarith only [hlog_sq, hx_log144]
    nlinarith only [hy_lo, hlogx_cube, hq_logx, hq_pos]
  have hsum_swap : (y / (2 * (q : ℝ))) * (P.card : ℝ) ≤ ∑ n ∈ D, f n := by
    have hpt_n : ∀ n ∈ D,
        ∑ p ∈ P, (if (q : ℝ) * (n : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * (n : ℝ) + y
          then (1 : ℝ) else 0) ≤ f n := fun n hn ↦ by
      have hn_nn : 0 ≤ (n : ℝ) := by
        have := (Int.mem_dyadicFinset_iff.mp hn).1; linarith only [hx_pos, this]
      dsimp [f]
      rw [primeCountingMod_sub_eq_card_Ioc (by positivity) (by linarith only [hy_pos]) q a]
      have hsub : P.filter (fun p : ℕ ↦ (q : ℝ) * (n : ℝ) < (p : ℝ) ∧
          (p : ℝ) ≤ (q : ℝ) * (n : ℝ) + y) ⊆
          (Finset.Ioc ⌊(q : ℝ) * (n : ℝ)⌋₊ ⌊(q : ℝ) * (n : ℝ) + y⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)]) := by
        intro p hp
        obtain ⟨hpP, hlt, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hpP
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hlt, Nat.le_floor hle⟩,
            hpr, hmod⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.sum_boole]
      exact Nat.cast_le.mpr hcard
    have h1 : ∑ p ∈ P, ∑ n ∈ D,
        (if (q : ℝ) * (n : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * (n : ℝ) + y
          then (1 : ℝ) else 0) ≤ ∑ n ∈ D, f n := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum hpt_n
    have hpt_p : ∀ p ∈ P, y / (2 * (q : ℝ)) ≤ ∑ n ∈ D,
        (if (q : ℝ) * (n : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * (n : ℝ) + y
          then (1 : ℝ) else 0) := fun p hp ↦ by
      obtain ⟨hpI, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ioc.mp hpI
      have hp_gt : (3 / 2 : ℝ) * (q : ℝ) * x < (p : ℝ) :=
        (Nat.floor_lt (by positivity)).mp hp_lo
      have hp_le : (p : ℝ) ≤ 2 * (q : ℝ) * x :=
        (Nat.le_floor_iff (by positivity)).mp hp_hi
      let L : ℤ := ⌈((p : ℝ) - y) / (q : ℝ)⌉
      let R : ℤ := ⌈(p : ℝ) / (q : ℝ)⌉
      have hIco_sub : Finset.Ico L R ⊆ D.filter (fun n : ℤ ↦
          (q : ℝ) * (n : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * (n : ℝ) + y) := by
        intro n hn
        obtain ⟨hLn, hnR⟩ := Finset.mem_Ico.mp hn
        have hn_lo : ((p : ℝ) - y) / (q : ℝ) ≤ (n : ℝ) := Int.ceil_le.mp hLn
        have hn_hi : (n : ℝ) < (p : ℝ) / (q : ℝ) := Int.lt_ceil.mp hnR
        have hqn_lo : (p : ℝ) - y ≤ (q : ℝ) * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hn_lo hq_pos.le
          rwa [mul_div_cancel₀ _ hq_pos.ne'] at this
        have hqn_hi : (q : ℝ) * (n : ℝ) < (p : ℝ) := by
          have := mul_lt_mul_of_pos_left hn_hi hq_pos
          rwa [mul_div_cancel₀ _ hq_pos.ne'] at this
        have hx_le_n : x ≤ (n : ℝ) := by
          have : (q : ℝ) * x ≤ (q : ℝ) * (n : ℝ) := by linarith only [hp_gt, hy_hi, hqn_lo]
          exact le_of_mul_le_mul_left this hq_pos
        have hn_lt_2x : (n : ℝ) < 2 * x := by
          have : (q : ℝ) * (n : ℝ) < (q : ℝ) * (2 * x) := by linarith only [hp_le, hqn_hi]
          exact lt_of_mul_lt_mul_left this hq_pos.le
        exact Finset.mem_filter.mpr
          ⟨Int.mem_dyadicFinset_iff.mpr ⟨hx_le_n, hn_lt_2x, trivial⟩, hqn_hi,
            by linarith only [hqn_lo]⟩
      have hcard_ico : y / (q : ℝ) - 1 ≤ ((Finset.Ico L R).card : ℝ) := by
        have hLR : L ≤ R :=
          Int.ceil_mono (div_le_div_of_nonneg_right (by linarith only [hy_pos]) hq_pos.le)
        rw [Int.card_Ico, ← Int.cast_natCast ((R - L).toNat),
          Int.toNat_of_nonneg (sub_nonneg.mpr hLR), Int.cast_sub]
        have h1 : (p : ℝ) / (q : ℝ) ≤ (R : ℝ) := Int.le_ceil _
        have h2 : (L : ℝ) < ((p : ℝ) - y) / (q : ℝ) + 1 := Int.ceil_lt_add_one _
        have h3 : (p : ℝ) / (q : ℝ) - ((p : ℝ) - y) / (q : ℝ) = y / (q : ℝ) := by
          field_simp [hq_pos.ne']; ring
        linarith only [h1, h2, h3]
      have hcard_D : y / (2 * (q : ℝ)) ≤
          ((D.filter (fun n : ℤ ↦ (q : ℝ) * (n : ℝ) < (p : ℝ) ∧
            (p : ℝ) ≤ (q : ℝ) * (n : ℝ) + y)).card : ℝ) := by
        have hhalf : y / (2 * (q : ℝ)) ≤ y / (q : ℝ) - 1 := by
          have : y / (2 * (q : ℝ)) = y / (q : ℝ) / 2 := by ring
          linarith only [hy_q_ge2, this]
        exact hhalf.trans (hcard_ico.trans (Nat.cast_le.mpr (Finset.card_le_card hIco_sub)))
      rwa [Finset.sum_boole]
    calc (y / (2 * (q : ℝ))) * (P.card : ℝ)
        = ∑ _p ∈ P, y / (2 * (q : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ P, ∑ n ∈ D,
          (if (q : ℝ) * (n : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * (n : ℝ) + y
            then (1 : ℝ) else 0) := Finset.sum_le_sum hpt_p
      _ ≤ ∑ n ∈ D, f n := h1
  let z₁ : ℝ := (3 / 2 : ℝ) * (q : ℝ) * x
  let z₂ : ℝ := 2 * (q : ℝ) * x
  have hz₁_ge : x ≤ z₁ := by
    have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    dsimp [z₁]; nlinarith only [hq1_r, hx_pos]
  have hz₁_le_z₂ : z₁ ≤ z₂ := by dsimp [z₁, z₂]; nlinarith only [hq_pos, hx_pos]
  have hz₁_ge2 : 2 ≤ z₁ := hx2.trans hz₁_ge
  have hz₂_ge2 : 2 ≤ z₂ := hz₁_ge2.trans hz₁_le_z₂
  have hP_card_eq : (P.card : ℝ) =
      (Nat.primeCountingMod z₂ q a : ℝ) - (Nat.primeCountingMod z₁ q a : ℝ) :=
    (primeCountingMod_sub_eq_card_Ioc (by positivity) hz₁_le_z₂ q a).symm
  have hlogz₁_ge : Real.log x ≤ Real.log z₁ := Real.log_le_log hx_pos hz₁_ge
  have hlogz₂_ge : Real.log x ≤ Real.log z₂ := Real.log_le_log hx_pos (hz₁_ge.trans hz₁_le_z₂)
  have hcop_a : IsCoprime (a : ℤ) (q : ℤ) := int_isCoprime_natCast hcop
  have hsw1 := hSW z₁ hz₁_ge2 q hq1 (by rw [Real.rpow_one]; exact hq_logx.trans hlogz₁_ge) a hcop_a
  have hsw2 := hSW z₂ hz₂_ge2 q hq1 (by rw [Real.rpow_one]; exact hq_logx.trans hlogz₂_ge) a hcop_a
  have hz₂_le : z₂ ≤ 2 * x * Real.log x := by dsimp [z₂]; nlinarith only [hq_logx, hx_pos]
  have hlogz₂_le : Real.log z₂ ≤ (4 / 3 : ℝ) * Real.log x := by
    have h1 : Real.log z₂ ≤ Real.log (2 * x * Real.log x) :=
      Real.log_le_log (by positivity) hz₂_le
    have h2 : Real.log (2 * x * Real.log x) = Real.log 2 + Real.log x + Real.log (Real.log x) := by
      rw [Real.log_mul (by positivity) hlogx_pos.ne', Real.log_mul two_ne_zero hx_pos.ne']
    have hlog2_le : Real.log 2 ≤ (1 / 6 : ℝ) * Real.log x := by
      have hlog2_lt : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [hlog2_lt, hx_log144]
    have hloglog_le : Real.log (Real.log x) ≤ (1 / 6 : ℝ) * Real.log x := by
      have h1' := log_le_rpow_div' (δ := 1 / 2) (u := Real.log x) (by norm_num) hlogx_pos
      rw [← Real.sqrt_eq_rpow] at h1'
      have h12 : (12 : ℝ) ≤ Real.sqrt (Real.log x) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
        exact Real.sqrt_le_sqrt (by linarith only [hx_log144])
      nlinarith only [h1', h12, Real.sqrt_nonneg (Real.log x), Real.sq_sqrt hlogx_pos.le]
    linarith only [h1, h2, hlog2_le, hloglog_le]
  have hlogz₂_pos : 0 < Real.log z₂ := by linarith only [hlogx_pos, hlogz₂_ge]
  have hli_sub : (3 / 8 : ℝ) * ((q : ℝ) * (x / Real.log x)) ≤
      TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁ := by
    have hli := logIntegral_sub_ge_div_log' hz₁_ge2 hz₁_le_z₂
    have hz_diff : z₂ - z₁ = (1 / 2 : ℝ) * (q : ℝ) * x := by dsimp [z₁, z₂]; ring
    rw [hz_diff] at hli
    have hdiv : ((1 / 2 : ℝ) * (q : ℝ) * x) / ((4 / 3 : ℝ) * Real.log x) ≤
        ((1 / 2 : ℝ) * (q : ℝ) * x) / Real.log z₂ :=
      div_le_div_of_nonneg_left (by positivity) hlogz₂_pos hlogz₂_le
    refine le_trans ?_ (hdiv.trans hli)
    ring_nf; exact le_rfl
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have hq_div_tot : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) :=
    (one_le_div htot_pos).mpr (Nat.cast_le.mpr (Nat.totient_le q))
  have hli_div : (3 / 8 : ℝ) * (x / Real.log x) ≤
      (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (q.totient : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hli_sub htot_pos.le
    have hdiv_nn : 0 ≤ x / Real.log x := div_nonneg hx_pos.le hlogx_pos.le
    calc (3 / 8 : ℝ) * (x / Real.log x)
        = (3 / 8) * 1 * (x / Real.log x) := by ring
      _ ≤ (3 / 8) * ((q : ℝ) / (q.totient : ℝ)) * (x / Real.log x) := by gcongr
      _ = ((3 / 8) * ((q : ℝ) * (x / Real.log x))) / (q.totient : ℝ) := by ring
      _ ≤ _ := h1
  have herr_sw : C_sw * z₂ * Real.exp (-c_sw * Real.sqrt (Real.log z₂)) +
      C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁)) ≤
      (1 / 24 : ℝ) * (x / Real.log x) := by
    have hexp₁ : Real.exp (-c_sw * Real.sqrt (Real.log z₁)) ≤
        Real.exp (-c_sw * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith only [Real.sqrt_le_sqrt hlogz₁_ge, hc_sw])
    have hexp₂ : Real.exp (-c_sw * Real.sqrt (Real.log z₂)) ≤
        Real.exp (-c_sw * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith only [Real.sqrt_le_sqrt hlogz₂_ge, hc_sw])
    have hz₁_le : z₁ ≤ 2 * x * Real.log x := hz₁_le_z₂.trans hz₂_le
    have hC_nn : 0 ≤ C_sw := by
      have h0 : 0 ≤ C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁)) :=
        (abs_nonneg _).trans hsw1
      exact nonneg_of_mul_nonneg_left
        (nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)) (by linarith only [hz₁_ge2])
    have hmul := mul_le_mul_of_nonneg_left hx_sw (div_nonneg hx_pos.le hlogx_pos.le)
    calc C_sw * z₂ * Real.exp (-c_sw * Real.sqrt (Real.log z₂)) +
          C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁))
        ≤ C_sw * (2 * x * Real.log x) * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
            C_sw * (2 * x * Real.log x) * Real.exp (-c_sw * Real.sqrt (Real.log x)) := by gcongr
      _ = (x / Real.log x) * (4 * C_sw * (Real.log x) ^ (2 : ℕ) *
            Real.exp (-c_sw * Real.sqrt (Real.log x))) := by
          field_simp [hlogx_pos.ne']; norm_num
      _ ≤ (x / Real.log x) * (1 / 24) := hmul
      _ = (1 / 24 : ℝ) * (x / Real.log x) := by ring
  have hP_lb : (1 / 3 : ℝ) * (x / Real.log x) ≤ (P.card : ℝ) := by
    have hsw1' := (abs_le.mp hsw1).2
    have hsw2' := (abs_le.mp hsw2).1
    have hsub_div :
        (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (q.totient : ℝ) =
        TauCeti.Real.logIntegral z₂ / (q.totient : ℝ) -
          TauCeti.Real.logIntegral z₁ / (q.totient : ℝ) := sub_div _ _ _
    calc (1 / 3 : ℝ) * (x / Real.log x)
        = (3 / 8 : ℝ) * (x / Real.log x) - (1 / 24 : ℝ) * (x / Real.log x) := by ring
      _ ≤ (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (q.totient : ℝ) -
            (C_sw * z₂ * Real.exp (-c_sw * Real.sqrt (Real.log z₂)) +
              C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁))) :=
          sub_le_sub hli_div herr_sw
      _ = (TauCeti.Real.logIntegral z₂ / (q.totient : ℝ) -
            C_sw * z₂ * Real.exp (-c_sw * Real.sqrt (Real.log z₂))) -
            (TauCeti.Real.logIntegral z₁ / (q.totient : ℝ) +
              C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁))) := by ring
      _ ≤ (Nat.primeCountingMod z₂ q a : ℝ) - (Nat.primeCountingMod z₁ q a : ℝ) :=
          sub_le_sub (by linarith only [hsw2']) (by linarith only [hsw1'])
      _ = (P.card : ℝ) := hP_card_eq.symm
  have hsum_lb : (x * y) / (6 * (q : ℝ) * Real.log x) ≤ ∑ n ∈ D, f n := by
    calc (x * y) / (6 * (q : ℝ) * Real.log x)
        = (y / (2 * (q : ℝ))) * ((1 / 3 : ℝ) * (x / Real.log x)) := by ring
      _ ≤ (y / (2 * (q : ℝ))) * (P.card : ℝ) := by gcongr
      _ ≤ ∑ n ∈ D, f n := hsum_swap
  by_contra hlt
  push Not at hlt
  let G : Finset ℤ := D.filter (fun n : ℤ ↦ c₂ * Real.log y ≤ f n)
  have hsum_split : ∑ n ∈ D, f n = (∑ n ∈ G, f n) + (∑ n ∈ D \ G, f n) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun n : ℤ ↦ c₂ * Real.log y ≤ f n) D),
      add_comm]
  have hG_sum : ∑ n ∈ G, f n < (1 / 12 : ℝ) * ((x * y) / ((q : ℝ) * Real.log x)) := by
    have hf_ub : ∀ n ∈ G, f n ≤ 2 * (y / (q : ℝ)) := fun n hn ↦ by
      have hnD : n ∈ D := (Finset.mem_filter.mp hn).1
      have hn_nn : 0 ≤ (n : ℝ) := by
        have := (Int.mem_dyadicFinset_iff.mp hnD).1; linarith only [hx_pos, this]
      have h1 := primeCountingMod_sub_le_div_add_two (by positivity : 0 ≤ (q : ℝ) * (n : ℝ))
        hy_pos.le hq1 (a : ℤ)
      change f n ≤ y / (q : ℝ) + 2 at h1
      linarith only [h1, hy_q_ge2]
    have hsum1 : ∑ n ∈ G, f n ≤ (G.card : ℝ) * (2 * (y / (q : ℝ))) :=
      (Finset.sum_le_sum hf_ub).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have hmul_strict : (G.card : ℝ) * (2 * (y / (q : ℝ))) <
        (c₁ * x * Real.exp (-Real.sqrt (Real.log x))) * (2 * (y / (q : ℝ))) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have hle1 : (c₁ * x * Real.exp (-Real.sqrt (Real.log x))) * (2 * (y / (q : ℝ))) ≤
        (1 * x * Real.exp (-Real.sqrt (Real.log x))) * (2 * (y / (q : ℝ))) := by gcongr
    have hle2 : (1 * x * Real.exp (-Real.sqrt (Real.log x))) * (2 * (y / (q : ℝ))) ≤
        (1 / 12 : ℝ) * ((x * y) / ((q : ℝ) * Real.log x)) := by
      have h1 := mul_le_mul_of_nonneg_left hx_pigeon1
        (div_nonneg (mul_nonneg hx_pos.le hy_pos.le) (mul_nonneg hq_pos.le hlogx_pos.le))
      calc (1 * x * Real.exp (-Real.sqrt (Real.log x))) * (2 * (y / (q : ℝ)))
          = ((x * y) / ((q : ℝ) * Real.log x)) *
              (2 * Real.log x * Real.exp (-Real.sqrt (Real.log x))) := by
            field_simp [hq_pos.ne', hlogx_pos.ne']
        _ ≤ ((x * y) / ((q : ℝ) * Real.log x)) * (1 / 12) := h1
        _ = (1 / 12 : ℝ) * ((x * y) / ((q : ℝ) * Real.log x)) := by ring
    exact hsum1.trans_lt (hmul_strict.trans_le (hle1.trans hle2))
  have hDG_sum : ∑ n ∈ D \ G, f n ≤ (1 / 12 : ℝ) * ((x * y) / ((q : ℝ) * Real.log x)) := by
    have hlog_sq : 3 ≤ (Real.log x) ^ 2 := by nlinarith only [hx_log144]
    have hlog_cube3 : (3 : ℝ) ≤ (Real.log x) ^ (3 : ℕ) := by nlinarith only [hlog_sq, hx_log144]
    have hy_ge1 : 1 ≤ y := by linarith only [hlog_cube3, hy_lo]
    have hlogy_ub : Real.log y ≤ y * (3 * Real.log (Real.log x)) / (Real.log x) ^ (3 : ℕ) := by
      have hexp1_le : Real.exp 1 ≤ (Real.log x) ^ (3 : ℕ) :=
        (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans hlog_cube3
      have hdiv := div_log_le_div_log' hexp1_le hy_lo.le
      have hlog_pow : Real.log ((Real.log x) ^ (3 : ℕ)) = 3 * Real.log (Real.log x) := by
        rw [Real.log_pow]; norm_num
      rw [hlog_pow] at hdiv
      have hloglogx_pos : 0 < Real.log (Real.log x) :=
        Real.log_pos (by linarith only [hx_log144] : 1 < Real.log x)
      have hlogy_pos : 0 < Real.log y :=
        Real.log_pos (lt_of_le_of_lt (by linarith only [hlog_cube3] : 1 ≤ (Real.log x) ^ (3 : ℕ))
          hy_lo)
      rw [div_le_div_iff₀ (by positivity) hlogy_pos] at hdiv
      rw [le_div_iff₀ (pow_pos hlogx_pos 3)]
      linarith only [hdiv]
    have hDG_pt : ∀ n ∈ D \ G, f n ≤ Real.log y := fun n hn ↦ by
      have hnot : ¬ (c₂ * Real.log y ≤ f n) := fun h ↦
        (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hn).1, h⟩)
      have h1 : f n < c₂ * Real.log y := lt_of_not_ge hnot
      have h2 : c₂ * Real.log y ≤ 1 * Real.log y :=
        mul_le_mul_of_nonneg_right hc₂ (Real.log_nonneg hy_ge1)
      linarith only [h1, h2]
    have hcard_D : ((D \ G).card : ℝ) ≤ 2 * x := by
      have hsub : (D \ G).card ≤ D.card := Finset.card_le_card Finset.sdiff_subset
      have hd1 : (D.card : ℝ) ≤ x + 1 := Int.dyadicCount_univ_le_add_one hx_pos.le
      have hcast : ((D \ G).card : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hsub
      linarith only [hcast, hd1, hx2]
    have hsum1 : ∑ n ∈ D \ G, f n ≤ (2 * x) * Real.log y := by
      calc ∑ n ∈ D \ G, f n ≤ ∑ _n ∈ D \ G, Real.log y := Finset.sum_le_sum hDG_pt
        _ = ((D \ G).card : ℝ) * Real.log y := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * x) * Real.log y :=
            mul_le_mul_of_nonneg_right hcard_D (Real.log_nonneg hy_ge1)
    have h1 : 6 * (q : ℝ) * Real.log (Real.log x) ≤ (Real.log x) ^ 2 / 12 := by
      have hloglog_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx1
      calc 6 * (q : ℝ) * Real.log (Real.log x)
          ≤ 6 * Real.log (Real.log x) * Real.log (Real.log x) := by gcongr
        _ = 6 * (Real.log (Real.log x)) ^ 2 := by ring
        _ ≤ (Real.log x) ^ 2 / 12 := hx_pigeon2
    calc ∑ n ∈ D \ G, f n ≤ (2 * x) * Real.log y := hsum1
      _ ≤ (2 * x) * (y * (3 * Real.log (Real.log x)) / (Real.log x) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left hlogy_ub (by positivity)
      _ = ((x * y) / ((q : ℝ) * Real.log x)) *
            (6 * (q : ℝ) * Real.log (Real.log x) / (Real.log x) ^ 2) := by
          field_simp [hq_pos.ne', hlogx_pos.ne']; ring
      _ ≤ ((x * y) / ((q : ℝ) * Real.log x)) * (((Real.log x) ^ 2 / 12) / (Real.log x) ^ 2) := by
          gcongr
      _ = (1 / 12 : ℝ) * ((x * y) / ((q : ℝ) * Real.log x)) := by
          field_simp [hlogx_pos.ne']
  have hcontra : ∑ n ∈ D, f n < (x * y) / (6 * (q : ℝ) * Real.log x) := by
    rw [hsum_split]
    have h1 := add_lt_add_of_lt_of_le hG_sum hDG_sum
    refine h1.trans_eq ?_
    ring
  linarith only [hsum_lb, hcontra]

private lemma primeCountingMod_le_self {z : ℝ} (hz : 0 ≤ z) (q : ℕ) (a : ℤ) :
    (Nat.primeCountingMod z q a : ℝ) ≤ z := by
  rw [Nat.primeCountingMod_def]
  have hcard : ((Finset.Icc 1 ⌊z⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)])).card ≤ (Finset.Icc 1 ⌊z⌋₊).card :=
    Finset.card_filter_le _ _
  have hIcc : (Finset.Icc 1 ⌊z⌋₊).card ≤ ⌊z⌋₊ := by rw [Nat.card_Icc]; omega
  exact (Nat.cast_le.mpr (hcard.trans hIcc)).trans (Nat.floor_le hz)

private lemma app_case_sw_large_y {c_sw C_sw : ℝ} (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hSW : ∀ z : ℝ, 2 ≤ z → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log z) ^ (1 : ℝ) →
      ∀ b : ℤ, IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod z q b : ℝ) - TauCeti.Real.logIntegral z / (q.totient : ℝ)| ≤
          C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z)))
    {x y : ℝ} {a q : ℕ} (hx_pos : 0 < x) (hy16 : 16 ≤ y) (hx_lt_2y : x < 2 * y)
    (ha1 : 1 ≤ a) (haq : a ≤ q) (hcop : Nat.Coprime a q)
    (hq_lt_half_log : (q : ℝ) ≤ (1 / 2) * Real.log y)
    (hy_quad : 4 * Real.log y + 1 ≤ y) (hy_cube : 4 * (Real.log y) ^ (3 : ℕ) ≤ y)
    (hy_sqrt : y ^ (1 / 2 : ℝ) ≤ y / (8 * (Real.log y) ^ 2))
    (hy_sw : 2 * C_sw * (4 * Real.log y + 1) * (Real.log y) ^ 2 *
      Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y)) ≤ 1 / 8)
    {c₂ : ℝ} (hc₂ : c₂ ≤ 1) :
    ∀ n ∈ Int.dyadicFinset Set.univ x,
      c₂ * Real.log y ≤
        (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
          (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ) := by
  intro n hn
  have hy_pos : 0 < y := by linarith only [hy16]
  have hlogy_ge2 : 2 ≤ Real.log y := by
    have h1 : Real.exp 2 ≤ 16 := by
      have := Real.exp_one_lt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      linarith only [this, he2, mul_le_mul this.le this.le (Real.exp_pos 1).le (by norm_num)]
    have h := Real.log_le_log (Real.exp_pos 2) (h1.trans hy16)
    rwa [Real.log_exp] at h
  have hlogy_pos : 0 < Real.log y := by linarith only [hlogy_ge2]
  have hy_div_nn : 0 ≤ y / (Real.log y) ^ 2 := div_nonneg hy_pos.le (sq_nonneg _)
  have hq1 : 1 ≤ q := ha1.trans haq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have htot_le_q : (q.totient : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
  have hcop_a : IsCoprime (a : ℤ) (q : ℤ) := int_isCoprime_natCast hcop
  have hn_bounds := Int.mem_dyadicFinset_iff.mp hn
  have hn_nn : 0 ≤ (n : ℝ) := by linarith only [hx_pos, hn_bounds.1]
  have hn_lt_4y : (n : ℝ) < 4 * y := by linarith only [hn_bounds.2.1, hx_lt_2y]
  let z₁ : ℝ := (q : ℝ) * (n : ℝ)
  let z₂ : ℝ := (q : ℝ) * (n : ℝ) + y
  have hz₁_nn : 0 ≤ z₁ := mul_nonneg hq_pos.le hn_nn
  have hy_le_z₂ : y ≤ z₂ := by dsimp [z₂]; linarith only [hz₁_nn]
  have hz₂_ge2 : 2 ≤ z₂ := by linarith only [hy16, hy_le_z₂]
  have hz₁_le_z₂ : z₁ ≤ z₂ := by dsimp [z₁, z₂]; linarith only [hy_pos]
  have hz₂_ub : z₂ ≤ (4 * Real.log y + 1) * y := by
    have h1 : (q : ℝ) * (n : ℝ) ≤ ((1 / 2) * Real.log y) * (4 * y) :=
      mul_le_mul hq_lt_half_log hn_lt_4y.le hn_nn (by positivity)
    have h2 : (1 / 2 : ℝ) * Real.log y * (4 * y) = 2 * Real.log y * y := by ring
    have h3 : 2 * Real.log y * y ≤ 4 * Real.log y * y := by
      nlinarith only [hlogy_pos, hy_pos]
    dsimp [z₂]
    linarith only [h1, h2, h3]
  have hz₂_le_sq : z₂ ≤ y ^ (2 : ℕ) :=
    hz₂_ub.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hy_quad hy_pos.le)
  have hlogz₂_le : Real.log z₂ ≤ 2 * Real.log y := by
    have h := Real.log_le_log (by linarith only [hy_pos, hy_le_z₂]) hz₂_le_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlogz₂_ge : Real.log y ≤ Real.log z₂ := Real.log_le_log hy_pos hy_le_z₂
  have hq_le_logz₂ : (q : ℝ) ≤ (Real.log z₂) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    linarith only [hq_lt_half_log, hlogy_pos, hlogz₂_ge]
  have herr_bd : ∀ z : ℝ, y ^ (1 / 2 : ℝ) ≤ z → z ≤ (4 * Real.log y + 1) * y →
      C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z)) ≤
        (1 / 16 : ℝ) * (y / (Real.log y) ^ 2) := fun z hz_lo hz_hi ↦ by
    have hlogz_ge : (1 / 2 : ℝ) * Real.log y ≤ Real.log z := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hy_pos _) hz_lo
      rwa [Real.log_rpow hy_pos] at h
    have hexp_half : Real.exp (-c_sw * Real.sqrt (Real.log z)) ≤
        Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 / 2 : ℝ) * Real.sqrt (Real.log y) ≤ Real.sqrt (Real.log z) := by
        have h1 : (1 / 4 : ℝ) * Real.log y ≤ (1 / 2 : ℝ) * Real.log y := by
          linarith only [hlogy_pos]
        have h2 : ((1 / 2 : ℝ) * Real.sqrt (Real.log y)) ^ 2 ≤ Real.log z := by
          rw [mul_pow, Real.sq_sqrt hlogy_pos.le]
          linarith only [h1, hlogz_ge]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (Real.log y))]
        exact Real.sqrt_le_sqrt h2
      nlinarith only [hsq, hc_sw]
    calc C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z))
        ≤ C_sw * ((4 * Real.log y + 1) * y) *
            Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y)) := by
          have hz_nn : 0 ≤ z := (Real.rpow_nonneg hy_pos.le _).trans hz_lo
          have hC_nn := hC_sw.le
          gcongr
      _ = (y / (Real.log y) ^ 2) * (C_sw * (4 * Real.log y + 1) * (Real.log y) ^ 2 *
            Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y))) := by
          field_simp [hlogy_pos.ne']
      _ ≤ (y / (Real.log y) ^ 2) * (1 / 16) := by
          have hhalf : C_sw * (4 * Real.log y + 1) * (Real.log y) ^ 2 *
              Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y)) ≤ 1 / 16 := by
            linarith only [hy_sw]
          exact mul_le_mul_of_nonneg_left hhalf hy_div_nn
      _ = (1 / 16 : ℝ) * (y / (Real.log y) ^ 2) := by ring
  have hy_half_le_y : y ^ (1 / 2 : ℝ) ≤ y := by
    calc y ^ (1 / 2 : ℝ) ≤ y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hy16]) (by norm_num)
      _ = y := Real.rpow_one y
  have hsw2 := hSW z₂ hz₂_ge2 q hq1 hq_le_logz₂ a hcop_a
  have herr_z₂ := herr_bd z₂ (hy_half_le_y.trans hy_le_z₂) hz₂_ub
  have hgoal_from_quarter : (1 / 4 : ℝ) * (y / (Real.log y) ^ 2) ≤
      (Nat.primeCountingMod z₂ q a : ℝ) - (Nat.primeCountingMod z₁ q a : ℝ) →
      c₂ * Real.log y ≤
        (Nat.primeCountingMod z₂ q a : ℝ) - (Nat.primeCountingMod z₁ q a : ℝ) := fun h ↦ by
    have h1 : Real.log y ≤ (1 / 4 : ℝ) * (y / (Real.log y) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlogy_pos)]
      linarith only [hy_cube]
    have h2 : c₂ * Real.log y ≤ Real.log y := by
      have := mul_le_mul_of_nonneg_right hc₂ hlogy_pos.le
      simpa only [one_mul] using this
    exact h2.trans (h1.trans h)
  refine hgoal_from_quarter ?_
  by_cases hz₁_small : z₁ ≤ y ^ (1 / 2 : ℝ)
  · have hpi1 : (Nat.primeCountingMod z₁ q a : ℝ) ≤ (1 / 8 : ℝ) * (y / (Real.log y) ^ 2) :=
      ((primeCountingMod_le_self hz₁_nn q a).trans (hz₁_small.trans hy_sqrt)).trans_eq (by ring)
    have hli2 : (y / 2) / Real.log y ≤ TauCeti.Real.logIntegral z₂ := by
      have hli_y2 : (y - 2) / Real.log y ≤ TauCeti.Real.logIntegral y := by
        have h := logIntegral_sub_ge_div_log' le_rfl (by linarith only [hy16] : (2 : ℝ) ≤ y)
        have h2 : TauCeti.Real.logIntegral 2 = 0 := by
          rw [TauCeti.Real.logIntegral_def, intervalIntegral.integral_same]
        linarith only [h, h2]
      have hli_yz2 : TauCeti.Real.logIntegral y ≤ TauCeti.Real.logIntegral z₂ := by
        have h := logIntegral_sub_ge_div_log' (by linarith only [hy16] : (2 : ℝ) ≤ y) hy_le_z₂
        have hnn : 0 ≤ (z₂ - y) / Real.log z₂ :=
          div_nonneg (by linarith only [hy_le_z₂]) (by linarith only [hlogz₂_ge, hlogy_pos])
        linarith only [h, hnn]
      have hy2_div : (y / 2) / Real.log y ≤ (y - 2) / Real.log y :=
        div_le_div_of_nonneg_right (by linarith only [hy16]) hlogy_pos.le
      exact hy2_div.trans (hli_y2.trans hli_yz2)
    have hli_div : y / (Real.log y) ^ 2 ≤ TauCeti.Real.logIntegral z₂ / (q.totient : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hli2 htot_pos.le
      calc y / (Real.log y) ^ 2 = ((y / 2) / Real.log y) / ((1 / 2) * Real.log y) := by
            field_simp [hlogy_pos.ne']
        _ ≤ ((y / 2) / Real.log y) / (q.totient : ℝ) :=
            div_le_div_of_nonneg_left (div_nonneg (by linarith only [hy_pos]) hlogy_pos.le)
              htot_pos (htot_le_q.trans hq_lt_half_log)
        _ ≤ TauCeti.Real.logIntegral z₂ / (q.totient : ℝ) := h1
    have hsw2' := (abs_le.mp hsw2).1
    have hpi2 : (15 / 16 : ℝ) * (y / (Real.log y) ^ 2) ≤ (Nat.primeCountingMod z₂ q a : ℝ) := by
      linarith only [hsw2', herr_z₂, hli_div]
    linarith only [hpi2, hpi1, hy_div_nn]
  · push Not at hz₁_small
    have hz₁_ge2 : 2 ≤ z₁ := by
      have h2 : (2 : ℝ) ≤ y ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4)
          (by linarith only [hy16] : (4 : ℝ) ≤ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [h, h4]
      linarith only [h2, hz₁_small]
    have hlogz₁_ge : (1 / 2 : ℝ) * Real.log y ≤ Real.log z₁ := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hy_pos _) hz₁_small.le
      rwa [Real.log_rpow hy_pos] at h
    have hq_le_logz₁ : (q : ℝ) ≤ (Real.log z₁) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact hq_lt_half_log.trans hlogz₁_ge
    have hsw1 := hSW z₁ hz₁_ge2 q hq1 hq_le_logz₁ a hcop_a
    have herr_z₁ := herr_bd z₁ hz₁_small.le (hz₁_le_z₂.trans hz₂_ub)
    have hli_sub := logIntegral_sub_ge_div_log' hz₁_ge2 hz₁_le_z₂
    have hz_diff : z₂ - z₁ = y := by dsimp [z₁, z₂]; ring
    rw [hz_diff] at hli_sub
    have hli_div : y / (Real.log y) ^ 2 ≤
        (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (q.totient : ℝ) := by
      have h1 : y / (2 * Real.log y) ≤
          TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁ :=
        (div_le_div_of_nonneg_left hy_pos.le (by linarith only [hlogz₂_ge, hlogy_pos])
          hlogz₂_le).trans hli_sub
      have h2 := div_le_div_of_nonneg_right h1 htot_pos.le
      calc y / (Real.log y) ^ 2 = (y / (2 * Real.log y)) / ((1 / 2) * Real.log y) := by
            field_simp [hlogy_pos.ne']
        _ ≤ (y / (2 * Real.log y)) / (q.totient : ℝ) :=
            div_le_div_of_nonneg_left (div_nonneg hy_pos.le (by linarith only [hlogy_pos]))
              htot_pos (htot_le_q.trans hq_lt_half_log)
        _ ≤ _ := h2
    have hsw1' := (abs_le.mp hsw1).2
    have hsw2' := (abs_le.mp hsw2).1
    have hsub_div :
        (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (q.totient : ℝ) =
        TauCeti.Real.logIntegral z₂ / (q.totient : ℝ) -
          TauCeti.Real.logIntegral z₁ / (q.totient : ℝ) := sub_div _ _ _
    linarith only [hli_div, herr_z₁, herr_z₂, hsw1', hsw2', hsub_div, hy_div_nn]

private lemma exists_sw_large_y_threshold (c_sw C_sw : ℝ) (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw) :
    ∃ U_y : ℝ, Real.exp (Real.exp 2) ≤ U_y ∧
      ∀ y : ℝ, U_y ≤ y →
        16 ≤ y ∧
        64 ≤ Real.log y ∧
        4 * Real.log y + 1 ≤ y ∧
        4 * (Real.log y) ^ (3 : ℕ) ≤ y ∧
        y ^ (1 / 2 : ℝ) ≤ y / (8 * (Real.log y) ^ 2) ∧
        2 * C_sw * (4 * Real.log y + 1) * (Real.log y) ^ 2 *
          Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y)) ≤ 1 / 8 := by
  obtain ⟨X₁, _, hX₁⟩ := exists_log_rpow_le_rpow (α := 1 / 2) (β := 1) (by norm_num) one_pos
  obtain ⟨X₂, _, hX₂⟩ := exists_log_rpow_le_rpow (α := 1 / 2) (β := 3) (by norm_num) (by norm_num)
  obtain ⟨X₃, _, hX₃⟩ := exists_log_rpow_le_rpow (α := 1 / 4) (β := 2) (by norm_num) (by norm_num)
  obtain ⟨U_sw, _, hU_sw⟩ := exists_rpow_mul_exp_neg_sqrt_le_one
    (C := 160 * C_sw) (by positivity) (by positivity : 0 < c_sw / 2) (m := 3)
  let U_y : ℝ := max (max (max (Real.exp 64) (Real.exp (Real.exp 2))) (max 100 (8 ^ 4)))
    (max (max X₁ X₂) (max X₃ (Real.exp U_sw)))
  have hUy_e2 : Real.exp (Real.exp 2) ≤ U_y :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨U_y, hUy_e2, fun y hy ↦ ?_⟩
  have hy64 : 64 ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos 64)
      (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hy)
    rwa [Real.log_exp] at h
  have hy100 : 100 ≤ y :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hy
  have hy84 : (8 : ℝ) ^ 4 ≤ y :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hy
  have hyX1 : X₁ ≤ y :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hy
  have hyX2 : X₂ ≤ y :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hy
  have hyX3 : X₃ ≤ y :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy
  have hyUsw : U_sw ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos U_sw)
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy)
    rwa [Real.log_exp] at h
  have hy_pos : 0 < y := by linarith only [hy100]
  have hy_ge10 : 10 ≤ y ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 100) hy100
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h100 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
      rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [h, h100]
  have hy_half_sq : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
    rw [← Real.rpow_add hy_pos]; norm_num
  refine ⟨by linarith only [hy100], hy64, ?_, ?_, ?_, ?_⟩
  · have h1 := hX₁ y hyX1
    rw [Real.rpow_one] at h1
    nlinarith only [h1, hy_half_sq, hy_ge10]
  · have h2 := hX₂ y hyX2
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    nlinarith only [h2, hy_half_sq, hy_ge10]
  · have h3 := hX₃ y hyX3
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
    have hy4 : 8 ≤ y ^ (1 / 4 : ℝ) := by
      have hpow : (y ^ (1 / 4 : ℝ)) ^ 4 = y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
      exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
        (by linarith only [hpow, hy84])
    have hy_split : y ^ (1 / 2 : ℝ) * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) = y := by
      rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; norm_num
    have hlog_pos : 0 < Real.log y := by linarith only [hy64]
    rw [le_div_iff₀ (by positivity)]
    calc y ^ (1 / 2 : ℝ) * (8 * (Real.log y) ^ 2)
        ≤ y ^ (1 / 2 : ℝ) * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) := by gcongr
      _ = y := hy_split
  · have h41 : 4 * Real.log y + 1 ≤ 5 * Real.log y := by linarith only [hy64]
    have h1 := hU_sw (Real.log y) hyUsw
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    calc 2 * C_sw * (4 * Real.log y + 1) * (Real.log y) ^ 2 *
          Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y))
        ≤ 2 * C_sw * (5 * Real.log y) * (Real.log y) ^ 2 *
            Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y)) := by gcongr
      _ = (1 / 16 : ℝ) * (160 * C_sw * (Real.log y) ^ (3 : ℕ) *
            Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y))) := by ring
      _ ≤ (1 / 16 : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 1 / 8 := by norm_num

private lemma log_log_two_mul_le_half_log {y : ℝ} (hy1 : 1 ≤ y) (hy64 : 64 ≤ Real.log y) :
    0.9 * Real.log (Real.log (2 * y)) ≤ (1 / 2) * Real.log y := by
  have hy_pos : 0 < y := by linarith only [hy1]
  have hlog2 : 0 < Real.log 2 ∧ Real.log 2 < 1 :=
    ⟨Real.log_pos one_lt_two, by linarith only [Real.log_two_lt_d9]⟩
  have hlog2y_pos : 0 < Real.log (2 * y) := by
    rw [Real.log_mul two_ne_zero hy_pos.ne']; linarith only [hlog2.1, hy64]
  have hlog2y_le : Real.log (2 * y) ≤ 2 * Real.log y := by
    rw [Real.log_mul two_ne_zero hy_pos.ne']; linarith only [hlog2.2, hy64]
  have h1 : Real.log (Real.log (2 * y)) ≤ Real.log (2 * Real.log y) :=
    Real.log_le_log hlog2y_pos hlog2y_le
  have h2 : Real.log (2 * Real.log y) = Real.log 4 + Real.log (Real.log y / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity : Real.log y / 2 ≠ 0)]; ring_nf
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith only [hlog2.2]
  have h3 : Real.log (Real.log y / 2) ≤ Real.log y / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith only [hy64])
  linarith only [h1, h2, hlog4, h3, hy64]

private lemma app_sw_large_y_count {c_sw C_sw : ℝ} (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hSW : ∀ z : ℝ, 2 ≤ z → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log z) ^ (1 : ℝ) →
      ∀ b : ℤ, IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod z q b : ℝ) - TauCeti.Real.logIntegral z / (q.totient : ℝ)| ≤
          C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z)))
    {U_y : ℝ} (hUy : ∀ y : ℝ, U_y ≤ y →
      16 ≤ y ∧ 64 ≤ Real.log y ∧ 4 * Real.log y + 1 ≤ y ∧ 4 * (Real.log y) ^ (3 : ℕ) ≤ y ∧
      y ^ (1 / 2 : ℝ) ≤ y / (8 * (Real.log y) ^ 2) ∧
      2 * C_sw * (4 * Real.log y + 1) * (Real.log y) ^ 2 *
        Real.exp (-(c_sw / 2) * Real.sqrt (Real.log y)) ≤ 1 / 8)
    {x y : ℝ} {a q : ℕ} (hx_e : Real.exp (Real.exp 1) < x) (hy_Uy : U_y ≤ y)
    (hx_lt_2y : x < 2 * y) (ha1 : 1 ≤ a) (haq : a ≤ q) (hcop : Nat.Coprime a q)
    (hq_lt_half_log : (q : ℝ) ≤ (1 / 2) * Real.log y)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≤ 1 / 2) (hc₂ : c₂ ≤ 1) :
    c₁ * x * Real.exp (-Real.sqrt (Real.log x)) ≤
      (((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
            (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)).card : ℝ) := by
  have hx2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp 1) :=
      Real.exp_le_exp.mpr (by linarith only [h1])
    linarith only [h1, h2, hx_e]
  have hx_pos : 0 < x := by linarith only [hx2]
  obtain ⟨hy16, _, hy_quad, hy_cube, hy_sqrt, hy_sw⟩ := hUy y hy_Uy
  have hall := app_case_sw_large_y hc_sw hC_sw hSW hx_pos hy16 hx_lt_2y ha1 haq hcop
    hq_lt_half_log hy_quad hy_cube hy_sqrt hy_sw hc₂
  rw [Finset.filter_eq_self.mpr hall]
  have hdyad_lb : x / 2 ≤ (Int.dyadicCount Set.univ x : ℝ) :=
    Int.div_two_le_dyadicCount_univ hx2
  have hexp_le1 : Real.exp (-Real.sqrt (Real.log x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [Real.sqrt_nonneg (Real.log x)])
  rw [← Int.dyadicCount_def Set.univ x]
  calc c₁ * x * Real.exp (-Real.sqrt (Real.log x))
      ≤ (1 / 2 : ℝ) * x * 1 := by gcongr
    _ = x / 2 := by ring
    _ ≤ (Int.dyadicCount Set.univ x : ℝ) := hdyad_lb

/-! ### 3. Corollary `\ref{app}` and Remark `\ref{reeq1}` -/

/-- **Corollary `\ref{app}`** (`\eqref{appeq}`, `main.tex` lines 305–315): for every
$\varepsilon > 0$, there exist constants $m_0 > e^e$ and $c_1, c_2 > 0$ depending only on
$\varepsilon$ such that for any $x > e^e$, $y > 1$ with $\max(x, y) \ge m_0$, and integers
$1 \le a \le q < \min\{y^{1 - \varepsilon}, 0.9 \log\log x\}$ with $\gcd(a, q) = 1$, at least
$c_1 x \exp(-\sqrt{\log x})$ integers $n \in [x, 2x)$ satisfy
$\pi(q n + y; q, a) - \pi(q n; q, a) \ge c_2 \log y$. -/
theorem corollary_app {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ c₁ c₂ : ℝ, Real.exp (Real.exp 1) < m₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {x y : ℝ} {a q : ℕ},
        Real.exp (Real.exp 1) < x → 1 < y → (m₀ ≤ x ∨ m₀ ≤ y) →
        1 ≤ a → a ≤ q → Nat.Coprime a q →
        (q : ℝ) < min (y ^ (1 - ε)) (0.9 * Real.log (Real.log x)) →
        c₁ * x * Real.exp (-Real.sqrt (Real.log x)) ≤
          (((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
            c₂ * Real.log y ≤
              (Nat.primeCountingMod ((q : ℝ) * (n : ℝ) + y) q a : ℝ) -
                (Nat.primeCountingMod ((q : ℝ) * (n : ℝ)) q a : ℝ)).card : ℝ) := by
  let ε' : ℝ := min ε (1 / 100)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 100 := min_le_right _ _
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨C₀, c_M, x_M, hC₀, hc_M, hx_M_e2, hM⟩ :=
    theorem_M (α := 1 / 5) (by norm_num) (by norm_num)
  obtain ⟨x_lb, _, hlb⟩ :=
    linearFormPrimeCount_lower_bound (α := 1 / 5) (β := 1) (by norm_num) (by norm_num) one_pos
  obtain ⟨c_sw, hc_sw, hSW_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C_sw, hC_sw, hSW⟩ := hSW_all 1 zero_lt_one
  obtain ⟨U_y, hUy_e2, hUy⟩ := exists_sw_large_y_threshold c_sw C_sw hc_sw hC_sw
  obtain ⟨X_kq, _, hX_kq⟩ :=
    exists_log_rpow_le_rpow (α := 1 / 5) (β := 6 / 5) (by norm_num) (by norm_num)
  obtain ⟨U_pigeon, _, hU_pigeon⟩ :=
    exists_rpow_mul_exp_neg_sqrt_le_one (C := 24) (c := 1) (m := 1) (by norm_num) one_pos
  obtain ⟨U_sw_err, _, hU_sw_err⟩ :=
    exists_rpow_mul_exp_neg_sqrt_le_one (C := 96 * C_sw) (c := c_sw) (m := 2)
      (by positivity) hc_sw
  let U_x : ℝ := max (max 288 ((max C₀ 1) ^ 4)) (max U_pigeon U_sw_err)
  let m₀ : ℝ := max (max x_M x_lb) (max X_kq (max (Real.exp U_x) (2 * U_y)))
  let c₁ : ℝ := min c_M (1 / 2)
  let c₂ : ℝ := min 1 (min (ε' / (4 * C₀)) (ε' / (2 * Real.log (max C₀ 4 + 1))))
  have hM4_pos : 0 < max C₀ 4 := lt_of_lt_of_le (by norm_num) (le_max_right C₀ 4)
  have hlogM4_pos : 0 < Real.log (max C₀ 4 + 1) :=
    Real.log_pos (by linarith only [hM4_pos])
  have hm₀_gt : Real.exp (Real.exp 1) < m₀ :=
    (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr one_lt_two)).trans_le
      (hx_M_e2.trans ((le_max_left x_M x_lb).trans (le_max_left _ _)))
  refine ⟨m₀, c₁, c₂, hm₀_gt, lt_min hc_M (by norm_num),
    lt_min one_pos (lt_min (by positivity) (by positivity)),
    fun {x} {y} {a} {q} hx_e hy1 hxy ha1 haq hcop hq_min ↦ ?_⟩
  have hq_lt_y_ε : (q : ℝ) < y ^ (1 - ε) := lt_of_lt_of_le hq_min (min_le_left _ _)
  have hq_lt_y : (q : ℝ) < y ^ (1 - ε') :=
    hq_lt_y_ε.trans_le (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith only [hε'_le_ε]))
  have hq_lt_log : (q : ℝ) < 0.9 * Real.log (Real.log x) :=
    lt_of_lt_of_le hq_min (min_le_right _ _)
  have hc₁_le_M : c₁ ≤ c_M := min_le_left _ _
  have hc₁_le_one : c₁ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hc₁_le_half : c₁ ≤ 1 / 2 := min_le_right _ _
  have hc₂_le_one : c₂ ≤ 1 := min_le_left _ _
  have hc₂_le_case1 : c₂ ≤ ε' / (4 * C₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hc₂_le_case2 : c₂ ≤ ε' / (2 * Real.log (max C₀ 4 + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  by_cases h_small_y : m₀ ≤ x ∧ y ≤ (q : ℝ) * x / 2
  · obtain ⟨hx_m₀, hy_hi_qx⟩ := h_small_y
    have hx_M : x_M ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx_m₀
    have hx_lb : x_lb ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx_m₀
    have hx_Xkq : X_kq ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_m₀
    have hx_Ux_exp : Real.exp U_x ≤ x :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_m₀
    have hlogx_ge_Ux : U_x ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos U_x) hx_Ux_exp; rwa [Real.log_exp] at this
    have hx_log288 : 288 ≤ Real.log x :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hlogx_ge_Ux
    have hlogx_pos : 0 < Real.log x := by linarith only [hx_log288]
    have hlogx1 : 1 ≤ Real.log x := by linarith only [hx_log288]
    have hx_a_pow : (Real.log x) ^ (6 / 5 : ℝ) ≤ x ^ (1 / 5 : ℝ) := hX_kq x hx_Xkq
    have hx_kq : (Real.log x) ^ (1 / 5 : ℝ) * Real.log x ≤ x ^ (1 / 5 : ℝ) := by
      have hmul : (Real.log x) ^ (1 / 5 : ℝ) * Real.log x = (Real.log x) ^ (6 / 5 : ℝ) := by
        calc (Real.log x) ^ (1 / 5 : ℝ) * Real.log x
            = (Real.log x) ^ (1 / 5 : ℝ) * (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log x) ^ ((1 / 5 : ℝ) + 1) := (Real.rpow_add hlogx_pos (1 / 5) 1).symm
          _ = (Real.log x) ^ (6 / 5 : ℝ) := by norm_num
      linarith only [hmul, hx_a_pow]
    have hx_a : Real.log x ≤ x ^ (1 / 5 : ℝ) :=
      ((Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hlogx1 (by norm_num : (1 : ℝ) ≤ 6 / 5))).trans hx_a_pow
    by_cases hy_cube : y ≤ (Real.log x) ^ (3 : ℕ)
    · by_cases hy_thresh : (max C₀ 4 + 1) ^ (2 / ε') ≤ y
      · have hx_exp : C₀ * (Real.log x) ^ (1 / 5 : ℝ) ≤ Real.sqrt (Real.log x) := by
          have hC0_4 : (max C₀ 1) ^ 4 ≤ Real.log x :=
            ((le_max_right _ _).trans (le_max_left _ _)).trans hlogx_ge_Ux
          have hC0_rpow : C₀ ≤ (Real.log x) ^ (1 / 4 : ℝ) := by
            have hpow : ((Real.log x) ^ (1 / 4 : ℝ)) ^ 4 = Real.log x := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; norm_num
            have hmax : max C₀ 1 ≤ (Real.log x) ^ (1 / 4 : ℝ) :=
              le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
                (by linarith only [hpow, hC0_4])
            exact (le_max_left C₀ 1).trans hmax
          have h310 : C₀ ≤ (Real.log x) ^ (3 / 10 : ℝ) :=
            hC0_rpow.trans (Real.rpow_le_rpow_of_exponent_le hlogx1 (by norm_num))
          calc C₀ * (Real.log x) ^ (1 / 5 : ℝ)
              ≤ (Real.log x) ^ (3 / 10 : ℝ) * (Real.log x) ^ (1 / 5 : ℝ) := by gcongr
            _ = Real.sqrt (Real.log x) := by
                rw [← Real.rpow_add hlogx_pos, show (3 / 10 : ℝ) + 1 / 5 = 1 / 2 by norm_num,
                  Real.sqrt_eq_rpow]
        exact app_case_one hε'_pos hε'_le hC₀ hc_M hM hx_e hx_M hy1 hy_thresh hy_cube
          ha1 haq hcop hq_lt_y hq_lt_log hx_exp hx_kq hc₁_le_M hc₂_le_case1
      · push Not at hy_thresh
        have hx_exp : (2 / 3 : ℝ) / Real.log x ≥ Real.exp (-Real.sqrt (Real.log x)) := by
          have hUp := hU_pigeon (Real.log x)
            (((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_ge_Ux)
          rw [Real.rpow_one, neg_one_mul] at hUp
          rw [ge_iff_le, le_div_iff₀ hlogx_pos]
          linarith only [hUp]
        exact app_case_two hM4_pos hε'_pos hlb hx_e hx_lb hy1 hy_thresh ha1 haq hcop
          hq_lt_y hq_lt_log hx_a hx_exp hc₁_le_one hc₂_le_case2
    · push Not at hy_cube
      have hx_sw : 4 * C_sw * (Real.log x) ^ (2 : ℕ) *
          Real.exp (-c_sw * Real.sqrt (Real.log x)) ≤ 1 / 24 := by
        have hUsw := hU_sw_err (Real.log x)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hlogx_ge_Ux)
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hUsw
        linarith only [hUsw]
      have hx_pigeon1 : 2 * Real.log x * Real.exp (-Real.sqrt (Real.log x)) ≤ 1 / 12 := by
        have hUp := hU_pigeon (Real.log x)
          (((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_ge_Ux)
        rw [Real.rpow_one, neg_one_mul] at hUp
        linarith only [hUp]
      have hx_pigeon2 : 6 * (Real.log (Real.log x)) ^ 2 ≤ (Real.log x) ^ 2 / 12 := by
        have hloglog_le := log_le_rpow_div' (δ := 1 / 2) (u := Real.log x) (by norm_num) hlogx_pos
        rw [← Real.sqrt_eq_rpow] at hloglog_le
        have hloglog_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx1
        have hsq : (Real.log (Real.log x)) ^ 2 ≤ 4 * Real.log x := by
          have h1 : (Real.log (Real.log x)) ^ 2 ≤ (2 * Real.sqrt (Real.log x)) ^ 2 := by
            nlinarith only [hloglog_le, hloglog_nn, Real.sqrt_nonneg (Real.log x)]
          have h2 : (2 * Real.sqrt (Real.log x)) ^ 2 = 4 * Real.log x := by
            rw [mul_pow, Real.sq_sqrt hlogx_pos.le]; norm_num
          linarith only [h1, h2]
        nlinarith only [hsq, hx_log288]
      exact app_case_three hc_sw hC_sw hSW hx_e hy_cube hy_hi_qx ha1 haq hcop
        hq_lt_log (by linarith only [hx_log288]) hx_sw hx_pigeon1 hx_pigeon2
        hc₁_le_one hc₂_le_one
  · have hUy_pos : 0 < U_y := lt_of_lt_of_le (Real.exp_pos _) hUy_e2
    have hm₀_2Uy : 2 * U_y ≤ m₀ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hy_Uy_and_lt : U_y ≤ y ∧ x < 2 * y := by
      by_cases hx_lt : x < m₀
      · have hm₀_le_y : m₀ ≤ y := Or.resolve_left hxy (not_le.mpr hx_lt)
        exact ⟨by linarith only [hUy_pos, hm₀_2Uy, hm₀_le_y],
          by linarith only [hx_lt, hm₀_le_y, hy1]⟩
      · push Not at hx_lt
        have hy_gt : (q : ℝ) * x / 2 < y := by
          by_contra hy_le; exact h_small_y ⟨hx_lt, not_lt.mp hy_le⟩
        have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast ha1.trans haq
        have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_e
        have hx2_lt_y : x / 2 < y :=
          lt_of_le_of_lt (by nlinarith only [hq1_r, hx_pos]) hy_gt
        exact ⟨by linarith only [hx_lt, hm₀_2Uy, hx2_lt_y], by linarith only [hx2_lt_y]⟩
    obtain ⟨hy_Uy, hx_lt_2y⟩ := hy_Uy_and_lt
    have hy64 : 64 ≤ Real.log y := (hUy y hy_Uy).2.1
    have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_e
    have hlogx_gt1 : 1 < Real.log x := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hx_e; rw [Real.log_exp] at h1
      exact lt_of_le_of_lt (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1)
        h1
    have hloglog_le : Real.log (Real.log x) ≤ Real.log (Real.log (2 * y)) :=
      Real.log_le_log (by linarith only [hlogx_gt1]) (Real.log_le_log hx_pos hx_lt_2y.le)
    have hq_half : (q : ℝ) ≤ (1 / 2) * Real.log y := by
      have h1 : 0.9 * Real.log (Real.log x) ≤ 0.9 * Real.log (Real.log (2 * y)) :=
        mul_le_mul_of_nonneg_left hloglog_le (by norm_num)
      exact (hq_lt_log.le.trans h1).trans (log_log_two_mul_le_half_log hy1.le hy64)
    exact app_sw_large_y_count hc_sw hC_sw hSW hUy hx_e hy_Uy hx_lt_2y ha1 haq hcop hq_half
      hc₁_le_half hc₂_le_one

private lemma primeCountingMod_one_one (z : ℝ) :
    Nat.primeCountingMod z 1 1 = Nat.primeCounting ⌊z⌋₊ := by
  classical
  rw [Nat.primeCountingMod_def, Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.cast_one, Int.modEq_one,
    and_true]
  exact ⟨fun ⟨⟨_, hp2⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le hp2, hp⟩,
    fun ⟨hp_lt, hp⟩ ↦ ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hp_lt⟩, hp⟩⟩

/-- **Remark `\ref{reeq1}`** (`main.tex` lines 316–323): specializing Corollary `\ref{app}` to
$q = a = 1$ yields $\pi(n + y) - \pi(n) \gg \log y$ for $\gg x \exp(-\sqrt{\log x})$ integers
$n \in [x, 2x)$, provided $x > e^e$, $y > 1$, and at least one of $x$ and $y$ is sufficiently
large. -/
theorem remark_reeq1 :
    ∃ m₀ c₁ c₂ : ℝ, Real.exp (Real.exp 1) < m₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {x y : ℝ}, Real.exp (Real.exp 1) < x → 1 < y → (m₀ ≤ x ∨ m₀ ≤ y) →
        c₁ * x * Real.exp (-Real.sqrt (Real.log x)) ≤
          (((Int.dyadicFinset Set.univ x).filter fun n : ℤ ↦
            c₂ * Real.log y ≤
              (Nat.primeCounting ⌊(n : ℝ) + y⌋₊ : ℝ) -
                (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ)).card : ℝ) := by
  obtain ⟨m_app, c₁_app, c₂_app, hm_app, hc₁_app, hc₂_app, happ⟩ :=
    corollary_app (ε := 1 / 2) (by norm_num)
  obtain ⟨c_sw, hc_sw, hSW_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C_sw, hC_sw, hSW⟩ := hSW_all 1 zero_lt_one
  obtain ⟨U_y, _, hUy⟩ := exists_sw_large_y_threshold c_sw C_sw hc_sw hC_sw
  let m₀ : ℝ := max m_app (max U_y (Real.exp (Real.exp (10 / 9)) + 1))
  let c₁ : ℝ := min c₁_app (1 / 2)
  let c₂ : ℝ := min c₂_app 1
  refine ⟨m₀, c₁, c₂, lt_of_lt_of_le hm_app (le_max_left _ _), lt_min hc₁_app (by norm_num),
    lt_min hc₂_app one_pos, fun {x} {y} hx_e hy1 hxy ↦ ?_⟩
  have heq_filter :
      (Int.dyadicFinset Set.univ x).filter (fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCountingMod ((1 : ℕ) * (n : ℝ) + y) 1 1 : ℝ) -
            (Nat.primeCountingMod ((1 : ℕ) * (n : ℝ)) 1 1 : ℝ)) =
      (Int.dyadicFinset Set.univ x).filter (fun n : ℤ ↦
        c₂ * Real.log y ≤
          (Nat.primeCounting ⌊(n : ℝ) + y⌋₊ : ℝ) - (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ)) := by
    ext n; simp only [Finset.mem_filter, Nat.cast_one, one_mul, primeCountingMod_one_one]
  by_cases hx_gt : Real.exp (Real.exp (10 / 9)) < x
  · have hq_y : ((1 : ℕ) : ℝ) < y ^ (1 - (1 / 2 : ℝ)) := by
      rw [Nat.cast_one, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
      exact Real.one_lt_rpow hy1 (by norm_num)
    have hq_log : ((1 : ℕ) : ℝ) < 0.9 * Real.log (Real.log x) := by
      have h1 : Real.exp (10 / 9) < Real.log x := by
        have h := Real.log_lt_log (Real.exp_pos _) hx_gt; rwa [Real.log_exp] at h
      have h2 : 10 / 9 < Real.log (Real.log x) := by
        have h := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h
      rw [Nat.cast_one]; linarith only [h2]
    have hxy_app : m_app ≤ x ∨ m_app ≤ y :=
      hxy.elim (fun h ↦ Or.inl ((le_max_left _ _).trans h))
        (fun h ↦ Or.inr ((le_max_left _ _).trans h))
    have happ1 := happ hx_e hy1 hxy_app le_rfl le_rfl (Nat.coprime_one_left 1)
      (lt_min hq_y hq_log)
    have hcard_le :
        ((Int.dyadicFinset Set.univ x).filter (fun n : ℤ ↦
          c₂_app * Real.log y ≤
            (Nat.primeCountingMod ((1 : ℕ) * (n : ℝ) + y) 1 1 : ℝ) -
              (Nat.primeCountingMod ((1 : ℕ) * (n : ℝ)) 1 1 : ℝ))).card ≤
        ((Int.dyadicFinset Set.univ x).filter (fun n : ℤ ↦
          c₂ * Real.log y ≤
            (Nat.primeCounting ⌊(n : ℝ) + y⌋₊ : ℝ) -
              (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ))).card := by
      rw [← heq_filter]
      refine Finset.card_le_card fun n hn ↦ ?_
      obtain ⟨hnD, h1⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hnD,
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.log_nonneg hy1.le)).trans h1⟩
    have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_e
    have hc₁_le : c₁ ≤ c₁_app := min_le_left _ _
    have hmono : c₁ * x * Real.exp (-Real.sqrt (Real.log x)) ≤
        c₁_app * x * Real.exp (-Real.sqrt (Real.log x)) := by gcongr
    exact hmono.trans (happ1.trans (by exact_mod_cast hcard_le))
  · push Not at hx_gt
    have hx_lt_m₀ : x < m₀ := by
      have h1 : Real.exp (Real.exp (10 / 9)) + 1 ≤ m₀ :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith only [hx_gt, h1]
    have hm₀_le_y : m₀ ≤ y := Or.resolve_left hxy (not_le.mpr hx_lt_m₀)
    have hy_Uy : U_y ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hm₀_le_y
    have hy64 : 64 ≤ Real.log y := (hUy y hy_Uy).2.1
    have hq_half : ((1 : ℕ) : ℝ) ≤ (1 / 2) * Real.log y := by
      rw [Nat.cast_one]; linarith only [hy64]
    have hres := app_sw_large_y_count hc_sw hC_sw hSW hUy (a := 1) (q := 1) hx_e hy_Uy
      (by linarith only [hx_lt_m₀, hm₀_le_y, hy1] : x < 2 * y) le_rfl le_rfl
      (Nat.coprime_one_left 1) hq_half (c₁ := c₁) (c₂ := c₂) (min_le_right c₁_app (1 / 2))
      (min_le_right c₂_app 1)
    rw [show ((1 : ℕ) : ℤ) = 1 from Nat.cast_one] at hres
    rwa [heq_filter] at hres

end Papers.arxiv_2204_12287.LinearClusters
