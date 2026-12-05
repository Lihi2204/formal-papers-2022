module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.PrimeDensityAP
public import Papers.arxiv_2202_07961.PrimeDensityGRH

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic

/-!
# `2-RIT` Prime-Density Bounds and `coRP` / `coNP` Counting Lemmas (`arXiv:2202.07961`)

This module derives Proposition `prop:density_corp` (`corp.tex:141-152`, `app_prob.tex`) and
Equation `eq:numprimnocon` (`corp.tex:167`) of N. Balaji, K. Nosan, M. Shirmohammadi, and
J. Worrell, *"Identity Testing for Radical Expressions"* (`arXiv:2202.07961`), together with
Case-1 boundary witnesses for `corp.tex:134, 150`.

## Main results

- `corpSampleSet`: finite progression sample set `{p < ⌈B⌉₊ | p ≡ b [MOD M]}`.
- `prop_density_corp_prime_prob_of_grh`: Proposition `prop:density_corp` Part (i) under
  `DirichletRiemannHypothesis`, giving probability `≥ 1 / (6 * s ^ 3)` for every coprime modulus
  `0 < M ≤ 2 ^ (2 * s ^ 2)` (covering both `8 * A` and the repaired `twoRITProgression` modulus).
- `prop_density_corp_div_norm_prob`: Proposition `prop:density_corp` Part (ii), proved
  **unconditionally** via `prime_density_unconditional` for every nonzero
  `N_val ≤ 2 ^ (2 ^ (s ^ 3))`.
- `exists_primesInAPCount_two_pow_3s3_gt`: Equation `eq:numprimnocon` (`corp.tex:167`), proved
  **unconditionally** via `prime_density_unconditional`.
- `two_pow_5k3_vs_5s3_counterexample` and `alpha_zero_div_witness`: compiling Case-1 witnesses
  on standard Lean axioms.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Real
open scoped BigOperators

namespace Papers.arxiv_2202_07961

/-! ### 1. Progression sample set and cardinality bounds -/

/-- The finite progression sample set `{p < ⌈B⌉₊ | p ≡ b [MOD M]}` used in `corp.tex:134`
and `app_prob.tex:12` (with repaired upper bound `B = 2 ^ (5 * s ^ 3)`). -/
@[expose] noncomputable def corpSampleSet (M b : ℕ) (B : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil B)).filter fun p => p ≡ b [MOD M]

/-- Explicit finset characterization of `corpSampleSet M b B`. -/
theorem corpSampleSet_eq_filter (M b : ℕ) (B : ℝ) :
    corpSampleSet M b B = (Finset.range (Nat.ceil B)).filter fun p => p ≡ b [MOD M] :=
  rfl

/-- Exact cardinality bounds for `{p < N | p ≡ b [MOD M]}` when `0 < M` and `b < M`:
`N / M ≤ card ≤ N / M + 1`. -/
theorem card_filter_modEq_bounds {M b N : ℕ} (hM : 0 < M) (hb : b < M) :
    N / M ≤ ((Finset.range N).filter fun p => p ≡ b [MOD M]).card ∧
    ((Finset.range N).filter fun p => p ≡ b [MOD M]).card ≤ N / M + 1 := by
  let S := (Finset.range N).filter fun p => p ≡ b [MOD M]
  constructor
  · have hinj : Finset.card (Finset.range (N / M)) ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun k => k * M + b) ?_ ?_
      · intro k hk
        have hklt : k < N / M := Finset.mem_range.mp hk
        have hlt : k * M + b < N := by
          have h1 : (k + 1) * M ≤ (N / M) * M := Nat.mul_le_mul_right M hklt
          have h2 : (N / M) * M ≤ N := by rw [mul_comm]; exact Nat.mul_div_le N M
          nlinarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
        change (k * M + b) % M = b % M
        rw [Nat.mul_add_mod_self_right]
      · intro k₁ _ k₂ _ heq
        dsimp only at heq
        have h1 : k₁ * M = k₂ * M := by omega
        exact Nat.eq_of_mul_eq_mul_right hM h1
    simpa only [Finset.card_range] using hinj
  · have hinj : S.card ≤ Finset.card (Finset.range (N / M + 1)) := by
      refine Finset.card_le_card_of_injOn (fun p => p / M) ?_ ?_
      · intro p hp
        have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        have hle : p / M ≤ N / M := Nat.div_le_div_right hpN.le
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      · intro p₁ hp₁ p₂ hp₂ hq
        dsimp only at hq
        have hmod1 : p₁ % M = b := by
          have := (Finset.mem_filter.mp hp₁).2
          change p₁ % M = b % M at this
          rwa [Nat.mod_eq_of_lt hb] at this
        have hmod2 : p₂ % M = b := by
          have := (Finset.mem_filter.mp hp₂).2
          change p₂ % M = b % M at this
          rwa [Nat.mod_eq_of_lt hb] at this
        have hd1 := Nat.div_add_mod p₁ M
        have hd2 := Nat.div_add_mod p₂ M
        rw [← hd1, ← hd2, hq, hmod1, hmod2]
    simpa only [Finset.card_range] using hinj

/-- Every nonzero natural `N ≤ 2 ^ B` has at most `B` distinct prime factors. -/
theorem card_primeFactors_le_of_le_two_pow {N B : ℕ} (hN : 0 < N) (hle : N ≤ 2 ^ B) :
    N.primeFactors.card ≤ B := by
  have hprod_le : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have h2pow : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    calc 2 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod fun p hp =>
            (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : 2 ^ N.primeFactors.card ≤ 2 ^ B := h2pow.trans (hprod_le.trans hle)
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow

/-! ### 2. Elementary exponential domination helper -/

/-- For every `K > 0` and `a > 0`, there is `s₀ ≥ 4` such that for all `s ≥ s₀`,
`K * (s : ℝ) ^ 6 * (2 : ℝ) ^ (2 * s ^ 2) ≤ (2 : ℝ) ^ (a * (s : ℝ) ^ 3)`. -/
private lemma exists_poly6_two_pow_sq_le_two_pow_cube {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    ∃ s₀ : ℕ, 4 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      K * (s : ℝ) ^ 6 * (2 : ℝ) ^ (2 * s ^ 2) ≤ (2 : ℝ) ^ (a * (s : ℝ) ^ 3) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set s₀ : ℕ := max 4 (⌈(2 * Real.log (K + 2) + 40) / a⌉₊ + 1)
  refine ⟨s₀, le_max_left _ _, fun s hs => ?_⟩
  have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (le_max_left 4 _).trans hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs_big : (2 * Real.log (K + 2) + 40) / a ≤ (s : ℝ) := by
    have h1 : ⌈(2 * Real.log (K + 2) + 40) / a⌉₊ ≤ s :=
      (Nat.le_succ _).trans ((le_max_right 4 _).trans hs)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hnnK : 0 ≤ Real.log (K + 2) := Real.log_nonneg (by linarith)
  have hs2 : (16 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have hs3 : (16 : ℝ) * (s : ℝ) ≤ (s : ℝ) ^ 3 := by
    calc (16 : ℝ) * (s : ℝ) ≤ (s : ℝ) ^ 2 * (s : ℝ) := mul_le_mul_of_nonneg_right hs2 hs_pos.le
      _ = (s : ℝ) ^ 3 := by ring
  have h40_as : (40 : ℝ) ≤ a * (s : ℝ) := by
    have := (div_le_iff₀ ha).mp hs_big; linarith
  have h40s2 : 40 * (s : ℝ) ^ 2 ≤ a * (s : ℝ) ^ 3 := by
    calc 40 * (s : ℝ) ^ 2 ≤ (a * (s : ℝ)) * (s : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h40_as (sq_nonneg _)
      _ = a * (s : ℝ) ^ 3 := by ring
  have hlogK : Real.log K ≤ (a / 4) * (s : ℝ) ^ 3 * Real.log 2 := by
    have h1 : Real.log K ≤ Real.log (K + 2) := Real.log_le_log hK (by linarith)
    have h2 : 2 * Real.log (K + 2) ≤ a * (s : ℝ) := by
      have := (div_le_iff₀ ha).mp hs_big; linarith
    calc Real.log K ≤ Real.log (K + 2) := h1
      _ ≤ a * (s : ℝ) / 2 := by linarith
      _ ≤ (a / 8) * (s : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_left hs3 ha.le
          linarith
      _ = (a / 4) * (s : ℝ) ^ 3 * (1 / 2) := by ring
      _ ≤ (a / 4) * (s : ℝ) ^ 3 * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hlogS6 : 6 * Real.log (s : ℝ) ≤ (a / 4) * (s : ℝ) ^ 3 * Real.log 2 := by
    have h1 : Real.log (s : ℝ) ≤ (s : ℝ) := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    have h48 : 48 * (s : ℝ) ≤ 40 * (s : ℝ) ^ 2 := by nlinarith
    calc 6 * Real.log (s : ℝ) ≤ 6 * (s : ℝ) := by linarith
      _ ≤ (a / 8) * (s : ℝ) ^ 3 := by linarith
      _ = (a / 4) * (s : ℝ) ^ 3 * (1 / 2) := by ring
      _ ≤ (a / 4) * (s : ℝ) ^ 3 * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have h2s2 : (2 * s ^ 2 : ℝ) * Real.log 2 ≤ (a / 2) * (s : ℝ) ^ 3 * Real.log 2 := by
    have h2 : (2 : ℝ) * (s : ℝ) ^ 2 ≤ (a / 2) * (s : ℝ) ^ 3 := by linarith
    exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have hlog_lhs : Real.log (K * (s : ℝ) ^ 6 * (2 : ℝ) ^ (2 * s ^ 2)) ≤
      a * (s : ℝ) ^ 3 * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hK.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; linarith
  have hexp := Real.exp_le_exp.mpr hlog_lhs
  rw [Real.exp_log (by positivity)] at hexp
  have hrhs : Real.exp (a * (s : ℝ) ^ 3 * Real.log 2) = (2 : ℝ) ^ (a * (s : ℝ) ^ 3) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  linarith

/-! ### 3. Proposition `prop:density_corp` Part (i) (under GRH) -/

/-- **Proposition `prop:density_corp` Part (i) (`corp.tex:147-148`, `app_prob.tex:10-18`,
under GRH)**: there is an effective threshold `s₀ ≥ 4` such that under `DirichletRiemannHypothesis`,
for every `s ≥ s₀`, every coprime modulus `0 < M ≤ 2 ^ (2 * s ^ 2)`, and every `b < M` with
`Coprime b M`, a uniformly chosen element of `corpSampleSet M b (2 ^ (5 * s ^ 3))` is prime with
probability at least `1 / (6 * s ^ 3)`. -/
theorem prop_density_corp_prime_prob_of_grh :
    ∃ s₀ : ℕ, 4 ≤ s₀ ∧
      ∀ (_ : DirichletRiemannHypothesis) {s M b : ℕ},
        s₀ ≤ s → 0 < M → M ≤ 2 ^ (2 * s ^ 2) → b < M → Nat.Coprime b M →
          0 < (corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card ∧
          1 / (6 * (s : ℝ) ^ 3) ≤
            (primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) : ℝ) /
              ((corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card : ℝ) := by
  obtain ⟨c, hc_pos, hGRH_ap⟩ := prime_density_of_grh
  obtain ⟨s₁, _, hdom⟩ := exists_poly6_two_pow_sq_le_two_pow_cube
    (K := 120 * (c + 1)) (a := (5 / 2 : ℝ)) (by positivity) (by norm_num)
  refine ⟨max s₁ 4, le_max_right _ _, fun hGRH {s M b} hs hM hM_le hb hcop => ?_⟩
  have hs4 : 4 ≤ s := (le_max_right _ _).trans hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set N : ℕ := 2 ^ (5 * s ^ 3)
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ (5 * s ^ 3) := by dsimp only [N]; push_cast; rfl
  have hceil_eq : Nat.ceil ((2 : ℝ) ^ (5 * s ^ 3)) = N := by rw [← hN_cast, Nat.ceil_natCast]
  have hdom_s := hdom s ((le_max_left _ _).trans hs)
  have hM_le_r : (M : ℝ) ≤ (2 : ℝ) ^ (2 * s ^ 2) := by exact_mod_cast hM_le
  have hsqrtN : Real.sqrt (N : ℝ) = (2 : ℝ) ^ ((5 / 2 : ℝ) * (s : ℝ) ^ 3) := by
    rw [hN_cast, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hM_le_sqrt : 120 * (c + 1) * (s : ℝ) ^ 6 * (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hsqrtN]
    calc 120 * (c + 1) * (s : ℝ) ^ 6 * (M : ℝ)
        ≤ 120 * (c + 1) * (s : ℝ) ^ 6 * (2 : ℝ) ^ (2 * s ^ 2) :=
          mul_le_mul_of_nonneg_left hM_le_r (by positivity)
      _ ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * (s : ℝ) ^ 3) := hdom_s
  have hN_ge_M : 100 * M ≤ N := by
    have h1 : (100 : ℝ) * (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have hs6 : (1 : ℝ) ≤ (s : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ s))
      have hcoef : (100 : ℝ) ≤ 120 * (c + 1) * (s : ℝ) ^ 6 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hcoef hM_pos.le).trans hM_le_sqrt
    have h2 : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        dsimp only [N]; exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (N : ℝ) := Real.sqrt_sq (by linarith)
    exact_mod_cast h1.trans h2
  have hcard_bds : N / M ≤ (corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card ∧
      (corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card ≤ N / M + 1 := by
    unfold corpSampleSet; rw [hceil_eq]
    exact card_filter_modEq_bounds hM hb
  have hcard_pos : 0 < (corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card := by
    have : 100 ≤ N / M := (Nat.le_div_iff_mul_le hM).mpr (by linarith)
    omega
  refine ⟨hcard_pos, ?_⟩
  have hcard_ub : ((corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card : ℝ) ≤
      (101 / 100 : ℝ) * ((N : ℝ) / (M : ℝ)) := by
    have h1 : ((corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card : ℝ) ≤ (N : ℝ) / (M : ℝ) + 1 := by
      have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := Nat.cast_div_le
      have h2 : ((corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card : ℝ) ≤ (N / M : ℕ) + 1 := by
        exact_mod_cast hcard_bds.2
      linarith
    have hNM_ge100 : (100 : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]; exact_mod_cast hN_ge_M
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    dsimp only [N]
    have : 1 ≤ s ^ 3 := Nat.one_le_pow 3 s (by omega)
    exact_mod_cast Nat.le_self_pow (by omega : 5 * s ^ 3 ≠ 0) 2
  have hgrh := hGRH_ap hGRH M b hM hcop (N : ℝ) hN2
  rw [hN_cast] at hgrh
  have hlogN_eq : Real.log ((2 : ℝ) ^ (5 * s ^ 3)) = 5 * (s : ℝ) ^ 3 * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN_pos : 0 < Real.log ((2 : ℝ) ^ (5 * s ^ 3)) := by rw [hlogN_eq]; positivity
  have hlogN_le : Real.log ((2 : ℝ) ^ (5 * s ^ 3)) ≤ 4 * (s : ℝ) ^ 3 := by
    rw [hlogN_eq]; nlinarith [pow_pos hs_pos 3]
  have hphi_le : (M.totient : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.totient_le M)
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  have hmain : (1 / (4 * (s : ℝ) ^ 3)) * ((N : ℝ) / (M : ℝ)) ≤
      (2 : ℝ) ^ (5 * s ^ 3) / ((M.totient : ℝ) * Real.log ((2 : ℝ) ^ (5 * s ^ 3))) := by
    calc (1 / (4 * (s : ℝ) ^ 3)) * ((N : ℝ) / (M : ℝ))
        = (2 : ℝ) ^ (5 * s ^ 3) / ((M : ℝ) * (4 * (s : ℝ) ^ 3)) := by rw [hN_cast]; ring
      _ ≤ (2 : ℝ) ^ (5 * s ^ 3) / ((M.totient : ℝ) * Real.log ((2 : ℝ) ^ (5 * s ^ 3))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul hphi_le hlogN_le hlogN_pos.le hM_pos.le)
  have herr : c * Real.sqrt ((2 : ℝ) ^ (5 * s ^ 3)) * Real.log ((2 : ℝ) ^ (5 * s ^ 3)) ≤
      (1 / (20 * (s : ℝ) ^ 3)) * ((N : ℝ) / (M : ℝ)) := by
    have h1 : 20 * (s : ℝ) ^ 3 * (M : ℝ) * (c * Real.log ((2 : ℝ) ^ (5 * s ^ 3))) ≤
        Real.sqrt (N : ℝ) := by
      calc 20 * (s : ℝ) ^ 3 * (M : ℝ) * (c * Real.log ((2 : ℝ) ^ (5 * s ^ 3)))
          ≤ 20 * (s : ℝ) ^ 3 * (M : ℝ) * (c * (4 * (s : ℝ) ^ 3)) := by gcongr
        _ = 80 * c * (s : ℝ) ^ 6 * (M : ℝ) := by ring
        _ ≤ 120 * (c + 1) * (s : ℝ) ^ 6 * (M : ℝ) := by
            have hc80 : 80 * c ≤ 120 * (c + 1) := by linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc80 (by positivity)) hM_pos.le
        _ ≤ Real.sqrt (N : ℝ) := hM_le_sqrt
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (N : ℝ))
    rw [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (N : ℝ)), hN_cast] at hmul
    rw [show (1 / (20 * (s : ℝ) ^ 3)) * ((N : ℝ) / (M : ℝ)) =
        (2 : ℝ) ^ (5 * s ^ 3) / (20 * (s : ℝ) ^ 3 * (M : ℝ)) by rw [hN_cast]; ring,
      le_div_iff₀ (by positivity)]
    linarith
  rw [le_div_iff₀ (Nat.cast_pos.mpr hcard_pos)]
  calc (1 / (6 * (s : ℝ) ^ 3)) * ((corpSampleSet M b ((2 : ℝ) ^ (5 * s ^ 3))).card : ℝ)
      ≤ (1 / (6 * (s : ℝ) ^ 3)) * ((101 / 100 : ℝ) * ((N : ℝ) / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hcard_ub (by positivity)
    _ ≤ (1 / (5 * (s : ℝ) ^ 3)) * ((N : ℝ) / (M : ℝ)) := by
        rw [← mul_assoc]
        have h1 : (1 / (6 * (s : ℝ) ^ 3)) * (101 / 100 : ℝ) ≤ 1 / (5 * (s : ℝ) ^ 3) := by
          rw [show (1 / (6 * (s : ℝ) ^ 3)) * (101 / 100 : ℝ) = 101 / (600 * (s : ℝ) ^ 3) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [pow_pos hs_pos 3]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) : ℝ) := by
        have hsub : (1 / (4 * (s : ℝ) ^ 3)) * ((N : ℝ) / (M : ℝ)) -
            (1 / (20 * (s : ℝ) ^ 3)) * ((N : ℝ) / (M : ℝ)) =
            (1 / (5 * (s : ℝ) ^ 3)) * ((N : ℝ) / (M : ℝ)) := by ring
        linarith

/-! ### 4. Proposition `prop:density_corp` Part (ii) & Equation `eq:numprimnocon` (unconditional) -/

/-- **Unconditional prime count lower bound** at `2 ^ (a * s ^ 3)` (`a ∈ {3, 5}`) via
`prime_density_unconditional`: for every `a > 0`, there exists `s₀ ≥ 4` such that for all `s ≥ s₀`,
`0 < M ≤ 2 ^ (2 * s ^ 2)`, and `Coprime b M`,
`(2 : ℝ) ^ ((a / 2 - 1 / 4) * (s : ℝ) ^ 3) < (primesInAPCount M b (2 ^ (a * s ^ 3)) : ℝ)`. -/
private lemma exists_primesInAPCount_two_pow_unconditional (a : ℕ) (ha : 2 ≤ a) :
    ∃ s₀ : ℕ, 4 ≤ s₀ ∧
      ∀ {s M b : ℕ}, s₀ ≤ s → 0 < M → M ≤ 2 ^ (2 * s ^ 2) → Nat.Coprime b M →
        (2 : ℝ) ^ ((((a : ℝ) / 2 - 1 / 4) * (s : ℝ) ^ 3)) <
          (primesInAPCount M b ((2 : ℝ) ^ (a * s ^ 3)) : ℝ) := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, huncond⟩ := prime_density_unconditional
  obtain ⟨s₁, _, hdom1⟩ := exists_poly6_two_pow_sq_le_two_pow_cube
    (K := 2 / c₁) (a := (a : ℝ) * c₁) (by positivity) (by positivity)
  obtain ⟨s₂, _, hdom2⟩ := exists_poly6_two_pow_sq_le_two_pow_cube
    (K := 2 * (a : ℝ) / c₂) (a := (1 / 4 : ℝ)) (by positivity) (by norm_num)
  refine ⟨max (max s₁ s₂) 4, le_max_right _ _, fun {s M b} hs hM hM_le hcop => ?_⟩
  have hs4 : 4 ≤ s := (le_max_right _ _).trans hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_le_r : (M : ℝ) ≤ (2 : ℝ) ^ (2 * s ^ 2) := by exact_mod_cast hM_le
  set x : ℝ := (2 : ℝ) ^ (a * s ^ 3)
  have hx2 : 2 ≤ x := by
    dsimp only [x]
    have h1 : 1 ≤ a * s ^ 3 := Nat.mul_pos (by omega) (Nat.one_le_pow 3 s (by omega))
    exact_mod_cast Nat.le_self_pow (by omega : a * s ^ 3 ≠ 0) 2
  have hx_pos : 0 < x := by linarith
  have hM_lt : (M : ℝ) < c₁ * x ^ c₁ := by
    have h1 := hdom1 s (((le_max_left _ _).trans (le_max_left _ _)).trans hs)
    have hxc₁ : x ^ c₁ = (2 : ℝ) ^ (((a : ℝ) * c₁) * (s : ℝ) ^ 3) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hs6 : (1 : ℝ) ≤ (s : ℝ) ^ 6 := one_le_pow₀ hs1_r
    have h2 : (2 / c₁) * (M : ℝ) ≤ x ^ c₁ := by
      rw [hxc₁]
      calc (2 / c₁) * (M : ℝ) ≤ (2 / c₁) * (s : ℝ) ^ 6 * (2 : ℝ) ^ (2 * s ^ 2) := by
            have : (M : ℝ) ≤ (s : ℝ) ^ 6 * (2 : ℝ) ^ (2 * s ^ 2) := by nlinarith
            have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 / c₁)
            linarith
        _ ≤ (2 : ℝ) ^ (((a : ℝ) * c₁) * (s : ℝ) ^ 3) := h1
    have h3 := mul_le_mul_of_nonneg_left h2 hc₁_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hc₁_pos.ne'] at h3
    linarith
  have hlb := huncond hM hcop hx2 hM_lt
  have hlogx : Real.log x ≤ (a : ℝ) * (s : ℝ) ^ 3 := by
    dsimp only [x]
    rw [Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        _ = 1 := Real.log_exp 1
    push_cast
    calc (a : ℝ) * (s : ℝ) ^ 3 * Real.log 2
        ≤ (a : ℝ) * (s : ℝ) ^ 3 * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = (a : ℝ) * (s : ℝ) ^ 3 := mul_one _
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hphi_le : (M.totient : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.totient_le M)
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  have hsqrt_x : x / Real.sqrt x = (2 : ℝ) ^ (((a : ℝ) / 2) * (s : ℝ) ^ 3) := by
    rw [Real.sqrt_eq_rpow]
    have hx_eq : x = (2 : ℝ) ^ ((a : ℝ) * (s : ℝ) ^ 3) := by
      dsimp only [x]; rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have hsqrt_eq : x ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (((a : ℝ) / 2) * (s : ℝ) ^ 3) := by
      rw [hx_eq, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hsqrt_eq, hx_eq, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have h2 := hdom2 s (((le_max_right _ _).trans (le_max_left _ _)).trans hs)
  have hden_lt : (M.totient : ℝ) * Real.log x / c₂ <
      (2 : ℝ) ^ ((1 / 4 : ℝ) * (s : ℝ) ^ 3) := by
    have hs3 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs1_r
    have h1 : (M.totient : ℝ) * Real.log x / c₂ ≤ ((a : ℝ) / c₂) * (s : ℝ) ^ 3 * (M : ℝ) := by
      have hm : (M.totient : ℝ) * Real.log x ≤ (M : ℝ) * ((a : ℝ) * (s : ℝ) ^ 3) :=
        mul_le_mul hphi_le hlogx hlogx_pos.le hM_pos.le
      have hd := div_le_div_of_nonneg_right hm hc₂_pos.le
      linarith [show (M : ℝ) * ((a : ℝ) * (s : ℝ) ^ 3) / c₂ =
        ((a : ℝ) / c₂) * (s : ℝ) ^ 3 * (M : ℝ) by ring]
    have hpos_lhs : 0 < ((a : ℝ) / c₂) * (s : ℝ) ^ 3 * (M : ℝ) := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      positivity
    have h3 : (2 * (a : ℝ) / c₂) * (s : ℝ) ^ 3 * (M : ℝ) ≤
        (2 : ℝ) ^ ((1 / 4 : ℝ) * (s : ℝ) ^ 3) := by
      calc (2 * (a : ℝ) / c₂) * (s : ℝ) ^ 3 * (M : ℝ)
          ≤ (2 * (a : ℝ) / c₂) * (s : ℝ) ^ 6 * (2 : ℝ) ^ (2 * s ^ 2) := by
            have hs36 : (s : ℝ) ^ 3 ≤ (s : ℝ) ^ 6 := by nlinarith
            have hprod : (s : ℝ) ^ 3 * (M : ℝ) ≤ (s : ℝ) ^ 6 * (2 : ℝ) ^ (2 * s ^ 2) :=
              mul_le_mul hs36 hM_le_r hM_pos.le (by positivity)
            have ha_nn : (0 : ℝ) ≤ 2 * (a : ℝ) / c₂ := by positivity
            have := mul_le_mul_of_nonneg_left hprod ha_nn
            linarith
        _ ≤ (2 : ℝ) ^ ((1 / 4 : ℝ) * (s : ℝ) ^ 3) := h2
    have h2eq : (2 * (a : ℝ) / c₂) * (s : ℝ) ^ 3 * (M : ℝ) =
        2 * (((a : ℝ) / c₂) * (s : ℝ) ^ 3 * (M : ℝ)) := by ring
    linarith
  have hmain_lt : (2 : ℝ) ^ ((((a : ℝ) / 2 - 1 / 4) * (s : ℝ) ^ 3)) <
      c₂ * x / ((M.totient : ℝ) * Real.sqrt x * Real.log x) := by
    have hrew : c₂ * x / ((M.totient : ℝ) * Real.sqrt x * Real.log x) =
        (x / Real.sqrt x) / ((M.totient : ℝ) * Real.log x / c₂) := by
      field_simp [hc₂_pos.ne', hphi_pos.ne', (Real.sqrt_pos.mpr hx_pos).ne', hlogx_pos.ne']
    rw [hrew, hsqrt_x, lt_div_iff₀ (by positivity)]
    calc (2 : ℝ) ^ ((((a : ℝ) / 2 - 1 / 4) * (s : ℝ) ^ 3)) * ((M.totient : ℝ) * Real.log x / c₂)
        < (2 : ℝ) ^ ((((a : ℝ) / 2 - 1 / 4) * (s : ℝ) ^ 3)) *
            (2 : ℝ) ^ ((1 / 4 : ℝ) * (s : ℝ) ^ 3) :=
          mul_lt_mul_of_pos_left hden_lt (by positivity)
      _ = (2 : ℝ) ^ (((a : ℝ) / 2) * (s : ℝ) ^ 3) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  exact hmain_lt.trans_le hlb

/-- **Proposition `prop:density_corp` Part (ii) (`corp.tex:150`, `app_prob.tex:20-23`,
unconditional)**: there exists an effective threshold `s₀ ≥ 4` such that **unconditionally**
(without GRH), for every `s ≥ s₀`, every coprime modulus `0 < M ≤ 2 ^ (2 * s ^ 2)`, every `b` with
`Coprime b M`, and every nonzero `N_val ≤ 2 ^ (2 ^ (s ^ 3))` (such as `|N_{K/ℚ}(α)|` for nonzero
`α`), the conditional probability that a random prime `p < 2 ^ (5 * s ^ 3)` with `p ≡ b [MOD M]`
divides `N_val` is at most `2 ^ (-(s ^ 3))`. -/
theorem prop_density_corp_div_norm_prob :
    ∃ s₀ : ℕ, 4 ≤ s₀ ∧
      ∀ {s M b N_val : ℕ},
        s₀ ≤ s → 0 < M → M ≤ 2 ^ (2 * s ^ 2) → Nat.Coprime b M →
        0 < N_val → N_val ≤ 2 ^ (2 ^ (s ^ 3)) →
          0 < primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) ∧
          (((Finset.range (2 ^ (5 * s ^ 3))).filter
              fun p => p.Prime ∧ p ≡ b [MOD M] ∧ p ∣ N_val).card : ℝ) /
            (primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) : ℝ) ≤
            (2 : ℝ) ^ (-((s ^ 3 : ℕ) : ℤ)) := by
  obtain ⟨s₀, hs₀4, hcnt⟩ := exists_primesInAPCount_two_pow_unconditional 5 (by norm_num)
  refine ⟨s₀, hs₀4, fun {s M b N_val} hs hM hM_le hcop hN_pos hN_le => ?_⟩
  have hpi_gt := hcnt hs hM hM_le hcop
  have h2pow_le : (2 : ℝ) ^ (2 * s ^ 3) ≤ (primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) : ℝ) := by
    have hexp : ((2 * s ^ 3 : ℕ) : ℝ) ≤ (((5 : ℝ) / 2 - 1 / 4) * (s : ℝ) ^ 3) := by
      push_cast; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 3]
    calc (2 : ℝ) ^ (2 * s ^ 3) = (2 : ℝ) ^ ((2 * s ^ 3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ ((((5 : ℝ) / 2 - 1 / 4) * (s : ℝ) ^ 3)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ (primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) : ℝ) := hpi_gt.le
  have hpi_pos : 0 < primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) := by
    have : (0 : ℝ) < (primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) : ℝ) :=
      lt_of_lt_of_le (by positivity) h2pow_le
    exact_mod_cast this
  refine ⟨hpi_pos, ?_⟩
  have hbad_sub : ((Finset.range (2 ^ (5 * s ^ 3))).filter
      fun p => p.Prime ∧ p ≡ b [MOD M] ∧ p ∣ N_val) ⊆ N_val.primeFactors := by
    intro p hp
    obtain ⟨_, hp_p, _, hdvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp_p, hdvd, hN_pos.ne'⟩
  have hbad_le : (((Finset.range (2 ^ (5 * s ^ 3))).filter
      fun p => p.Prime ∧ p ≡ b [MOD M] ∧ p ∣ N_val).card : ℝ) ≤ (2 : ℝ) ^ (s ^ 3) := by
    have h1 := (Finset.card_le_card hbad_sub).trans
      (card_primeFactors_le_of_le_two_pow hN_pos hN_le)
    exact_mod_cast h1
  rw [div_le_iff₀ (Nat.cast_pos.mpr hpi_pos), zpow_neg, zpow_natCast]
  calc (((Finset.range (2 ^ (5 * s ^ 3))).filter
          fun p => p.Prime ∧ p ≡ b [MOD M] ∧ p ∣ N_val).card : ℝ)
      ≤ (2 : ℝ) ^ (s ^ 3) := hbad_le
    _ = ((2 : ℝ) ^ (s ^ 3))⁻¹ * (2 : ℝ) ^ (2 * s ^ 3) := by
        rw [show 2 * s ^ 3 = s ^ 3 + s ^ 3 by ring, pow_add, inv_mul_cancel_left₀ (by positivity)]
    _ ≤ ((2 : ℝ) ^ (s ^ 3))⁻¹ * (primesInAPCount M b ((2 : ℝ) ^ (5 * s ^ 3)) : ℝ) :=
        mul_le_mul_of_nonneg_left h2pow_le (by positivity)

/-- **Equation `eq:numprimnocon` (`corp.tex:167`, unconditional)**:
there exists an effective threshold `s₀ ≥ 4` such that **unconditionally**, for every `s ≥ s₀`,
every coprime modulus `0 < M ≤ 2 ^ (2 * s ^ 2)`, and every `b` with `Coprime b M`,
`2 ^ (s ^ 3) < primesInAPCount M b (2 ^ (3 * s ^ 3))`. -/
theorem exists_primesInAPCount_two_pow_3s3_gt :
    ∃ s₀ : ℕ, 4 ≤ s₀ ∧
      ∀ {s M b : ℕ}, s₀ ≤ s → 0 < M → M ≤ 2 ^ (2 * s ^ 2) → Nat.Coprime b M →
        2 ^ (s ^ 3) < primesInAPCount M b ((2 : ℝ) ^ (3 * s ^ 3)) := by
  obtain ⟨s₀, hs₀4, hcnt⟩ := exists_primesInAPCount_two_pow_unconditional 3 (by norm_num)
  refine ⟨s₀, hs₀4, fun {s M b} hs hM hM_le hcop => ?_⟩
  have hpi_gt := hcnt hs hM hM_le hcop
  have hexp : ((s ^ 3 : ℕ) : ℝ) ≤ (((3 : ℝ) / 2 - 1 / 4) * (s : ℝ) ^ 3) := by
    push_cast; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 3]
  have hlt : ((2 ^ (s ^ 3) : ℕ) : ℝ) < (primesInAPCount M b ((2 : ℝ) ^ (3 * s ^ 3)) : ℝ) := by
    calc ((2 ^ (s ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ ((s ^ 3 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((((3 : ℝ) / 2 - 1 / 4) * (s : ℝ) ^ 3)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ < (primesInAPCount M b ((2 : ℝ) ^ (3 * s ^ 3)) : ℝ) := hpi_gt
  exact_mod_cast hlt

/-! ### 5. Case-1 discrepancy witnesses (`corp.tex:134, 150`) -/

/-- **Case-1 witness (`corp.tex:134` vs `app_prob.tex:12`)**: with `k = 1`, prime radicand
`a₁ = 37 < 2 ^ 6`, modulus `8 * 37 = 296`, and CRT solution `b = 148` (`148 ≡ 4 [MOD 8]` and
`148 ≡ 0 [MOD 37]`), the progression `8 * 37 * ℕ + 149` contains **zero** elements
`≤ 2 ^ (5 * 1 ^ 3) = 32`, confirming that the sample bound in `corp.tex:134` must be
`2 ^ (5 * s ^ 3)` (as used in `app_prob.tex:12`), not `2 ^ (5 * k ^ 3)`. -/
theorem two_pow_5k3_vs_5s3_counterexample :
    Nat.Prime 37 ∧ 37 < 2 ^ 6 ∧
    148 % 8 = 4 ∧ 148 % 37 = 0 ∧
    ∀ p ≤ 2 ^ (5 * 1 ^ 3), ¬ (p ≡ 148 + 1 [MOD 8 * 37]) := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, fun p hp hmod => ?_⟩
  change p % (8 * 37) = (148 + 1) % (8 * 37) at hmod
  have hlt : p < 8 * 37 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hmod
  omega

/-- **Case-1 witness (`corp.tex:150`)**: when `α = 0`, `N(α) = 0` is divisible by every prime `p`,
so for every nonempty prime set `S` the fraction of primes dividing `0` equals `1 > 2 ^ (-(s ^ 3))`
for all `s ≥ 1`, confirming that Proposition `prop:density_corp` Part (ii) requires `α ≠ 0`. -/
theorem alpha_zero_div_witness {S : Finset ℕ} (hS : S.Nonempty) {s : ℕ} (hs : 1 ≤ s) :
    ((S.filter (fun p => p ∣ 0)).card : ℝ) / (S.card : ℝ) = 1 ∧
    (2 : ℝ) ^ (-((s ^ 3 : ℕ) : ℤ)) < 1 := by
  have hfilt : S.filter (fun p => p ∣ 0) = S := Finset.filter_true_of_mem fun _ _ => dvd_zero _
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  refine ⟨by rw [hfilt, div_self hpos.ne'], ?_⟩
  rw [zpow_neg, zpow_natCast]
  have hs3 : 1 ≤ s ^ 3 := Nat.one_le_pow 3 s hs
  have h2 : (1 : ℝ) < (2 : ℝ) ^ (s ^ 3) := one_lt_pow₀ one_lt_two (by omega)
  exact inv_lt_one_of_one_lt₀ h2

end Papers.arxiv_2202_07961

end
