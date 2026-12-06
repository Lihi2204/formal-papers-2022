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

public import PaperLib.NumberTheory.PrimeClusters.LandauPageBombieri
public import PaperLib.NumberTheory.PrimeClusters.WellDistributed
public import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
public import Mathlib.Data.Nat.MaxPrimeFac

import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Verification of Maynard's Well-Distribution Hypothesis on `Set.univ`

This module proves the uniform prime-count lower bound along coprime linear forms
$L(n) = u n + v$ and verifies Maynard's well-distribution hypothesis
(`Int.IsMaynardWellDistributed 2 Set.univ {p : ℕ | p.Prime} k u v B x (1 / 3)`) for
Proposition `\ref{Pro}` of Yong-Gao Chen and Yuchen Ding, *Quantitative results of the Romanov
type representation functions* (`arXiv:2204.12287`), inside
`Papers.arxiv_2204_12287.LinearClusters`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without megatheorems.

## Main declarations

- `Papers.arxiv_2204_12287.LinearClusters.linearFormPrimeCount_lower_bound`: uniform lower
  bound $\mathcal{P}_{L, \mathbb{Z}}[x] \ge \frac{2 u}{3 \varphi(u)} \frac{x}{\log x}$ for
  coprime $L(n) = u n + v$ with $1 \le u \le (\log x)^\beta$ and $0 \le v \le x^\alpha$.
- `Papers.arxiv_2204_12287.LinearClusters.proposition_pro`: Proposition `\ref{Pro}` verifying
  `Int.IsMaynardWellDistributed 2 Set.univ {p : ℕ | p.Prime} k u v B x (1 / 3)` with
  $|\varphi(B) / B - 1| \le C_B / \log\log x$ and $P(u_i) < 0.9 \log\log x$.

## Source correspondence

- `main.tex`:
  - Section 2, Proposition `\ref{Pro}` (lines 531–542, proof lines 544–792):
    `Papers.arxiv_2204_12287.LinearClusters.proposition_pro`.
  - Section 3, prime-count lower bound in proof of Theorem `\ref{M}` (lines 810–815):
    `Papers.arxiv_2204_12287.LinearClusters.linearFormPrimeCount_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12287.LinearClusters

open Finset Real

/-! ### Analytic growth and comparison helpers -/

private lemma log_le_rpow_div {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    Real.log u ≤ u ^ δ / δ := by
  have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu δ)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma exists_rpow_mul_exp_neg_sqrt_le {c m : ℝ} (hc : 0 < c) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u →
      u ^ m * Real.exp (-c * Real.sqrt u) ≤ 1 := by
  let k : ℕ := ⌈m⌉₊ + 1
  let R : ℝ := ((2 * k + 1).factorial : ℝ) / c ^ (2 * k + 1)
  refine ⟨max 1 (R ^ 2), le_max_left _ _, fun u hu ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hR_le : R ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ R)]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hu)
  have ht_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hexp := Real.pow_div_factorial_le_exp (c * Real.sqrt u) (by positivity) (2 * k + 1)
  have hfac_pos : (0 : ℝ) < (2 * k + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 : (c * Real.sqrt u) ^ (2 * k + 1) ≤
      (2 * k + 1).factorial * Real.exp (c * Real.sqrt u) :=
    ((div_le_iff₀ hfac_pos).mp hexp).trans_eq (mul_comm _ _)
  rw [mul_pow] at h1
  have h2 : (Real.sqrt u) ^ (2 * k + 1) ≤ R * Real.exp (c * Real.sqrt u) := by
    dsimp only [R]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h3 : (Real.sqrt u) ^ (2 * k) ≤ Real.exp (c * Real.sqrt u) := by
    have hmul : Real.sqrt u * (Real.sqrt u) ^ (2 * k) ≤
        Real.sqrt u * Real.exp (c * Real.sqrt u) :=
      calc
        Real.sqrt u * (Real.sqrt u) ^ (2 * k) = (Real.sqrt u) ^ (2 * k + 1) := by ring
        _ ≤ R * Real.exp (c * Real.sqrt u) := h2
        _ ≤ Real.sqrt u * Real.exp (c * Real.sqrt u) :=
            mul_le_mul_of_nonneg_right hR_le (Real.exp_pos _).le
    exact le_of_mul_le_mul_left hmul ht_pos
  have hk_eq : (Real.sqrt u) ^ (2 * k) = u ^ k := by
    rw [pow_mul, Real.sq_sqrt hu0.le]
  have hm_le_k : m ≤ (k : ℝ) := (Nat.le_ceil m).trans (by exact_mod_cast Nat.le_succ ⌈m⌉₊)
  have hum_le : u ^ m ≤ Real.exp (c * Real.sqrt u) :=
    (Real.rpow_le_rpow_of_exponent_le hu1 hm_le_k).trans (by
      rw [Real.rpow_natCast, ← hk_eq]; exact h3)
  rw [show -c * Real.sqrt u = -(c * Real.sqrt u) by ring, Real.exp_neg,
    ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact hum_le

private lemma exists_rpow_mul_exp_neg_le_const {C c m ε : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hε : 0 < ε) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u →
      C * u ^ m * Real.exp (-c * Real.sqrt u) ≤ ε := by
  obtain ⟨U₁, _, hbd⟩ := exists_rpow_mul_exp_neg_sqrt_le (c := c / 2) (m := m) (by positivity)
  let R : ℝ := max C 1 / ε
  let U₃ : ℝ := (Real.log (max 1 R) / (c / 2)) ^ 2
  refine ⟨max U₁ (max 1 U₃), le_trans (le_max_left _ _) (le_max_right _ _),
    fun u hu ↦ ?_⟩
  have huU₁ : U₁ ≤ u := (le_max_left _ _).trans hu
  have huU₃ : U₃ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have h1 := hbd u huU₁
  have hlogR : Real.log (max 1 R) / (c / 2) ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg (le_max_left 1 R)) (by positivity))]
    exact Real.sqrt_le_sqrt huU₃
  have h2 : max 1 R ≤ Real.exp ((c / 2) * Real.sqrt u) := by
    have hmul : Real.log (max 1 R) ≤ (c / 2) * Real.sqrt u := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < c / 2)).mp hlogR
      linarith
    calc
      max 1 R = Real.exp (Real.log (max 1 R)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((c / 2) * Real.sqrt u) := Real.exp_le_exp.mpr hmul
  have h2_inv : Real.exp (-(c / 2) * Real.sqrt u) ≤ ε / max C 1 := by
    rw [show -(c / 2) * Real.sqrt u = -((c / 2) * Real.sqrt u) by ring, Real.exp_neg,
      ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    calc
      max C 1 = ε * (max C 1 / ε) := by field_simp [hε.ne']
      _ = ε * R := rfl
      _ ≤ ε * max 1 R := mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le
      _ ≤ ε * Real.exp ((c / 2) * Real.sqrt u) := mul_le_mul_of_nonneg_left h2 hε.le
  have hexp_split : Real.exp (-c * Real.sqrt u) =
      Real.exp (-(c / 2) * Real.sqrt u) * Real.exp (-(c / 2) * Real.sqrt u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    C * u ^ m * Real.exp (-c * Real.sqrt u)
      = C * (u ^ m * Real.exp (-(c / 2) * Real.sqrt u)) * Real.exp (-(c / 2) * Real.sqrt u) := by
        rw [hexp_split]; ring
    _ ≤ C * 1 * (ε / max C 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2_inv (Real.exp_pos _).le (by linarith)
    _ ≤ max C 1 * (ε / max C 1) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = ε := by field_simp [(lt_of_lt_of_le zero_lt_one (le_max_right C 1)).ne']

private lemma exists_rpow_add_one_mul_log_le {α c : ℝ} (hα : α < 1 / 4) (hc : 0 < c) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u →
      (100 * u ^ (2 * max α 0) + 1) * Real.log u ≤ c * Real.sqrt u := by
  let β : ℝ := max α 0
  have hβ_lt : β < 1 / 4 := max_lt hα (by norm_num)
  let δ : ℝ := (1 / 2 - 2 * β) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let M : ℝ := (101 / (δ * c)) ^ (1 / δ)
  refine ⟨max 1 M, le_max_left _ _, fun u hu ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hM_le : M ≤ u := (le_max_right _ _).trans hu
  have huδ : 101 / (δ * c) ≤ u ^ δ := by
    have h0 : 0 ≤ 101 / (δ * c) := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hM_le hδ.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  have hlog : Real.log u ≤ u ^ δ / δ := log_le_rpow_div hδ hu0
  have h100 : 100 * u ^ (2 * β) + 1 ≤ 101 * u ^ (2 * β) := by
    have h1 : 1 ≤ u ^ (2 * β) := Real.one_le_rpow hu1 (by positivity)
    linarith
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hpow_eq : u ^ (2 * β) * u ^ δ * u ^ δ = Real.sqrt u := by
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, Real.sqrt_eq_rpow]
    congr 1
    dsimp [δ]
    ring
  calc
    (100 * u ^ (2 * β) + 1) * Real.log u
      ≤ (101 * u ^ (2 * β)) * (u ^ δ / δ) := mul_le_mul h100 hlog hlog_nn (by positivity)
    _ = (101 / δ) * (u ^ (2 * β) * u ^ δ) := by ring
    _ = c * (101 / (δ * c)) * (u ^ (2 * β) * u ^ δ) := by field_simp [hc.ne', hδ.ne']
    _ ≤ c * u ^ δ * (u ^ (2 * β) * u ^ δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left huδ hc.le
    _ = c * (u ^ (2 * β) * u ^ δ * u ^ δ) := by ring
    _ = c * Real.sqrt u := by rw [hpow_eq]

/-! ### Bridging `Int.linearFormPrimeModCount` and `Nat.primeCountingMod` -/

private lemma abs_linearFormPrimeModCount_sub_primeCountingMod_le {x : ℝ} (_hx : 0 ≤ x)
    {u q : ℕ} (hu : 1 ≤ u) (_hq : 1 ≤ q) {v a : ℤ} :
    |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a : ℝ) -
      ((Nat.primeCountingMod (2 * (u : ℝ) * x + (v : ℝ)) (q * u) ((u : ℤ) * a + v) : ℝ) -
        (Nat.primeCountingMod ((u : ℝ) * x + (v : ℝ)) (q * u) ((u : ℤ) * a + v) : ℝ))| ≤ 1 := by
  classical
  let z₁ : ℝ := (u : ℝ) * x + (v : ℝ)
  let z₂ : ℝ := 2 * (u : ℝ) * x + (v : ℝ)
  let m : ℕ := q * u
  let L : ℤ := (u : ℤ) * a + v
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have huz_pos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hz₁_le_z₂ : z₁ ≤ z₂ := by dsimp [z₁, z₂]; nlinarith
  let Hi : Finset ℕ := (Finset.Icc 1 ⌊z₂⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ L [ZMOD (m : ℤ)])
  let Lo : Finset ℕ := (Finset.Icc 1 ⌊z₁⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ L [ZMOD (m : ℤ)])
  have hLo_sub : Lo ⊆ Hi := Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hz₁_le_z₂))
  have hdiff_card : ((Hi \ Lo).card : ℝ) =
      (Nat.primeCountingMod z₂ m L : ℝ) - (Nat.primeCountingMod z₁ m L : ℝ) := by
    rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def]
    change ((Hi \ Lo).card : ℝ) = (Hi.card : ℝ) - (Lo.card : ℝ)
    rw [Finset.card_sdiff_of_subset hLo_sub, Nat.cast_sub (Finset.card_le_card hLo_sub)]
  let S : Finset ℤ := (Int.dyadicFinset Set.univ x).filter
    (fun n : ℤ ↦ n ≡ a [ZMOD (q : ℤ)] ∧ ∃ p ∈ ({p : ℕ | p.Prime} : Set ℕ),
      (u : ℤ) * n + v = (p : ℤ))
  let T : Finset ℕ := S.image (fun n : ℤ ↦ ((u : ℤ) * n + v).toNat)
  have hT_card : T.card = Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a := by
    rw [Int.linearFormPrimeModCount_def]
    refine Finset.card_image_of_injOn fun n₁ hn₁ n₂ hn₂ hto ↦ ?_
    obtain ⟨_, _, p₁, _, h1⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨_, _, p₂, _, h2⟩ := Finset.mem_filter.mp hn₂
    have hp₁_nn : 0 ≤ (u : ℤ) * n₁ + v := by rw [h1]; exact Int.natCast_nonneg p₁
    have hp₂_nn : 0 ≤ (u : ℤ) * n₂ + v := by rw [h2]; exact Int.natCast_nonneg p₂
    have heq_z : (u : ℤ) * n₁ + v = (u : ℤ) * n₂ + v := by
      have := congrArg (Int.ofNat : ℕ → ℤ) hto
      simpa only [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hp₁_nn,
        Int.toNat_of_nonneg hp₂_nn] using this
    exact Int.eq_of_mul_eq_mul_left huz_pos.ne' (by linarith)
  have hT_sub : T ⊆ insert ⌊z₁⌋₊ (Hi \ Lo) := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨n, hnS, rfl⟩
    obtain ⟨hnd, hnq, r, hr, hnr⟩ := Finset.mem_filter.mp hnS
    have hr_prime : r.Prime := hr
    have hdx := Int.mem_dyadicFinset_iff.mp hnd
    have hto_r : ((u : ℤ) * n + v).toNat = r := by rw [hnr]; exact Int.toNat_natCast r
    rw [hto_r]
    have hr_real : (r : ℝ) = (u : ℝ) * (n : ℝ) + (v : ℝ) := by exact_mod_cast hnr.symm
    have hrz₁ : z₁ ≤ (r : ℝ) := by dsimp [z₁]; nlinarith [hdx.1]
    have hrz₂ : (r : ℝ) < z₂ := by dsimp [z₂]; nlinarith [hdx.2.1]
    have hr_mod : (r : ℤ) ≡ L [ZMOD (m : ℤ)] := by
      rw [← hnr]
      rw [Int.modEq_iff_dvd] at hnq ⊢
      obtain ⟨t, ht⟩ := hnq
      refine ⟨t, ?_⟩
      have heq : L - ((u : ℤ) * n + v) = (u : ℤ) * (a - n) := by dsimp [L]; ring
      rw [heq, ht]
      dsimp [m]; ring
    have hr_Hi : r ∈ Hi := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr_prime.one_le, Nat.le_floor hrz₂.le⟩, hr_prime, hr_mod⟩
    by_cases hr_Lo : r ∈ Lo
    · have hr_fl : r ≤ ⌊z₁⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_Lo).1).2
      have hz₁_pos : 0 < z₁ := by
        have hfl_pos : 0 < ⌊z₁⌋₊ := Nat.lt_of_lt_of_le hr_prime.pos hr_fl
        exact lt_of_not_ge fun hle ↦ by rw [Nat.floor_of_nonpos hle] at hfl_pos; omega
      have hr_le_z₁ : (r : ℝ) ≤ z₁ := (Nat.le_floor_iff hz₁_pos.le).mp hr_fl
      have hr_eq_z₁ : z₁ = (r : ℝ) := le_antisymm hrz₁ hr_le_z₁
      have hfl_eq : ⌊z₁⌋₊ = r := by rw [hr_eq_z₁, Nat.floor_natCast]
      rw [hfl_eq]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hr_Hi, hr_Lo⟩)
  have hHL_sub : Hi \ Lo ⊆ insert ⌊z₂⌋₊ T := fun p hp ↦ by
    obtain ⟨hpHi, hpLo⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpI, hp_prime, hp_mod⟩ := Finset.mem_filter.mp hpHi
    have hp_fl₂ : p ≤ ⌊z₂⌋₊ := (Finset.mem_Icc.mp hpI).2
    have hz₂_pos : 0 < z₂ := lt_of_not_ge fun hle ↦ by
      rw [Nat.floor_of_nonpos hle] at hp_fl₂
      have := hp_prime.one_le
      omega
    have hp_le_z₂ : (p : ℝ) ≤ z₂ := (Nat.le_floor_iff hz₂_pos.le).mp hp_fl₂
    have hp_not_fl₁ : ¬ p ≤ ⌊z₁⌋₊ := fun hle ↦ hpLo
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hle⟩, hp_prime, hp_mod⟩)
    have hz₁_lt_p : z₁ < (p : ℝ) := by
      have : ⌊z₁⌋₊ + 1 ≤ p := Nat.lt_of_not_le hp_not_fl₁
      have hlt : z₁ < (⌊z₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z₁
      have hcast : ((⌊z₁⌋₊ : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    by_cases hp_eq : (p : ℝ) = z₂
    · have hfl_eq : ⌊z₂⌋₊ = p := by rw [← hp_eq, Nat.floor_natCast]
      rw [hfl_eq]
      exact Finset.mem_insert_self _ _
    · have hp_lt_z₂ : (p : ℝ) < z₂ := lt_of_le_of_ne hp_le_z₂ hp_eq
      rw [Int.modEq_iff_dvd] at hp_mod
      obtain ⟨t, ht⟩ := hp_mod
      let n : ℤ := a - (q : ℤ) * t
      have hnr : (u : ℤ) * n + v = (p : ℤ) := by
        have hmt : (m : ℤ) * t = (q : ℤ) * (u : ℤ) * t :=
          congrArg (· * t) (Nat.cast_mul q u)
        have heq : L - (p : ℤ) = (q : ℤ) * (u : ℤ) * t := by rw [← hmt]; exact ht
        dsimp [n, L] at heq ⊢
        linarith
      have hn_real : (p : ℝ) = (u : ℝ) * (n : ℝ) + (v : ℝ) := by exact_mod_cast hnr.symm
      have hn_lo : x ≤ (n : ℝ) := by
        have : (u : ℝ) * x ≤ (u : ℝ) * (n : ℝ) := by dsimp [z₁] at hz₁_lt_p; linarith
        exact le_of_mul_le_mul_left this hu_pos
      have hn_hi : (n : ℝ) < 2 * x := by
        have : (u : ℝ) * (n : ℝ) < (u : ℝ) * (2 * x) := by dsimp [z₂] at hp_lt_z₂; linarith
        exact lt_of_mul_lt_mul_left this hu_pos.le
      have hn_mod : n ≡ a [ZMOD (q : ℤ)] := Int.modEq_iff_dvd.mpr ⟨t, by dsimp [n]; ring⟩
      have hnS : n ∈ S := Finset.mem_filter.mpr
        ⟨Int.mem_dyadicFinset_iff.mpr ⟨hn_lo, hn_hi, trivial⟩, hn_mod, p, hp_prime, hnr⟩
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, hnS, ?_⟩)
      rw [hnr]
      exact Int.toNat_natCast p
  have hc1 : T.card ≤ (Hi \ Lo).card + 1 :=
    (Finset.card_le_card hT_sub).trans (Finset.card_insert_le _ _)
  have hc2 : (Hi \ Lo).card ≤ T.card + 1 :=
    (Finset.card_le_card hHL_sub).trans (Finset.card_insert_le _ _)
  rw [← hT_card, ← hdiff_card, abs_le]
  constructor
  · have : ((Hi \ Lo).card : ℝ) ≤ (T.card : ℝ) + 1 := by exact_mod_cast hc2
    linarith
  · have : (T.card : ℝ) ≤ ((Hi \ Lo).card : ℝ) + 1 := by exact_mod_cast hc1
    linarith

private lemma abs_linearFormPrimeCount_sub_primeCountingMod_le {x : ℝ} (hx : 0 ≤ x)
    {u : ℕ} (hu : 1 ≤ u) {v : ℤ} :
    |(Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) -
      ((Nat.primeCountingMod (2 * (u : ℝ) * x + (v : ℝ)) u v : ℝ) -
        (Nat.primeCountingMod ((u : ℝ) * x + (v : ℝ)) u v : ℝ))| ≤ 1 := by
  have h := abs_linearFormPrimeModCount_sub_primeCountingMod_le hx hu le_rfl (v := v) (a := 0)
  simpa [Int.linearFormPrimeModCount_one_right] using h

private lemma logIntegral_sub_ge_div_log {z₁ z₂ : ℝ} (hz₁ : 2 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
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

private lemma primeCounting_eq_primeCountingMod_one (z : ℝ) (b : ℤ) :
    Nat.primeCounting ⌊z⌋₊ = Nat.primeCountingMod z 1 b := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one,
    Nat.primeCountingMod_def]
  congr 1
  refine Finset.filter_congr fun p _ ↦ ?_
  simp [Int.modEq_one]

/-! ### Modular proof helpers for `linearFormPrimeCount_lower_bound` -/

private lemma one_le_div_24_mul_div_log {x : ℝ} (hx2 : 2 ≤ x) (hlogx1 : 1 ≤ Real.log x)
    (hexp : (Real.log x) ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) ≤ 1 / 24) :
    (1 : ℝ) ≤ (1 / 24) * (x / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsq : (1 / 2 : ℝ) * Real.sqrt (Real.log x) ≤ (1 / 2 : ℝ) * Real.log x := by
    have : Real.sqrt (Real.log x) ≤ Real.log x := by
      rw [Real.sqrt_le_left hlogx_pos.le]; nlinarith
    linarith
  have hx_half : Real.exp ((1 / 2 : ℝ) * Real.sqrt (Real.log x)) ≤ Real.sqrt x := by
    conv_rhs => rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    rw [Real.exp_le_exp]
    nlinarith
  have hle_sqrt : Real.log x ≤ (1 / 24) * Real.sqrt x := by
    rw [Real.rpow_one, show -(1 / 2 : ℝ) * Real.sqrt (Real.log x) =
      -((1 / 2 : ℝ) * Real.sqrt (Real.log x)) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)] at hexp
    have hmul := mul_le_mul_of_nonneg_left hx_half (by norm_num : (0 : ℝ) ≤ 1 / 24)
    linarith
  have hsqrt_le : Real.sqrt x ≤ x := by rw [Real.sqrt_le_self_iff]; exact Or.inr (by linarith)
  have h1 : Real.log x ≤ x / 24 := by linarith
  rw [show (1 / 24 : ℝ) * (x / Real.log x) = (x / 24) / Real.log x by ring, le_div_iff₀ hlogx_pos]
  linarith

private lemma linearFormPrimeCount_lower_bound_aux {α β c_sw C_sw x : ℝ}
    (hα4 : α < 1 / 4) (hβ0 : 0 < β) (hc_sw : 0 < c_sw) (hC_sw : 0 < C_sw)
    (hSW : ∀ z : ℝ, 2 ≤ z → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log z) ^ β →
      ∀ b : ℤ, IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod z q b : ℝ) - TauCeti.Real.logIntegral z / (q.totient : ℝ)| ≤
          C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z)))
    (hx2 : 2 ≤ x) (hlogx1 : 1 ≤ Real.log x)
    (hlogx_6log3 : 6 * Real.log 3 ≤ Real.log x) (hlogx_beta : (12 * β) ^ 2 ≤ Real.log x)
    (hU1 : 6 * C_sw * (Real.log x) ^ (β + 1) * Real.exp (-c_sw * Real.sqrt (Real.log x)) ≤ 1 / 24)
    (hU2 : (Real.log x) ^ (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) ≤ 1 / 24)
    {u : ℕ} {v : ℤ} (hu1 : 1 ≤ u) (hu_le : (u : ℝ) ≤ (Real.log x) ^ β)
    (hv0 : 0 ≤ v) (hv_le : (v : ℝ) ≤ x ^ α) (hcop : IsCoprime (u : ℤ) v) :
    (2 * (u : ℝ) / (3 * (u.totient : ℝ))) * (x / Real.log x) ≤
      (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hv_le_x : (v : ℝ) ≤ x := hv_le.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : α ≤ 1)).trans_eq
      (Real.rpow_one x))
  let z₁ : ℝ := (u : ℝ) * x + (v : ℝ)
  let z₂ : ℝ := 2 * (u : ℝ) * x + (v : ℝ)
  have hu1_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have hv0_r : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv0
  have hz₁_ge_x : x ≤ z₁ := by dsimp [z₁]; nlinarith
  have hz₁_le_z₂ : z₁ ≤ z₂ := by dsimp [z₁, z₂]; nlinarith
  have hz₂_ge_x : x ≤ z₂ := hz₁_ge_x.trans hz₁_le_z₂
  have hz₁_ge2 : 2 ≤ z₁ := hx2.trans hz₁_ge_x
  have hz₂_ge2 : 2 ≤ z₂ := hx2.trans hz₂_ge_x
  have hz₂_le : z₂ ≤ 3 * x * (Real.log x) ^ β := by
    have hux : (u : ℝ) * x ≤ x * (Real.log x) ^ β := by nlinarith
    have h1 : x ≤ x * (Real.log x) ^ β :=
      le_mul_of_one_le_right hx_pos.le (Real.one_le_rpow hlogx1 hβ0.le)
    dsimp [z₂]; linarith
  have hlogz₁_ge : Real.log x ≤ Real.log z₁ := Real.log_le_log hx_pos hz₁_ge_x
  have hlogz₂_ge : Real.log x ≤ Real.log z₂ := Real.log_le_log hx_pos hz₂_ge_x
  have hsw1 := hSW z₁ hz₁_ge2 u hu1
    (hu_le.trans (Real.rpow_le_rpow hlogx_pos.le hlogz₁_ge hβ0.le)) v hcop.symm
  have hsw2 := hSW z₂ hz₂_ge2 u hu1
    (hu_le.trans (Real.rpow_le_rpow hlogx_pos.le hlogz₂_ge hβ0.le)) v hcop.symm
  have hloglog_le : β * Real.log (Real.log x) ≤ (1 / 6) * Real.log x := by
    have h1 := log_le_rpow_div (δ := 1 / 2) (u := Real.log x) (by norm_num) hlogx_pos
    rw [← Real.sqrt_eq_rpow] at h1
    have hsq : 12 * β ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 * β)]
      exact Real.sqrt_le_sqrt hlogx_beta
    have h3 : 2 * β * Real.sqrt (Real.log x) ≤ (1 / 6) * (Real.sqrt (Real.log x)) ^ 2 := by
      nlinarith only [hsq, Real.sqrt_nonneg (Real.log x)]
    rw [Real.sq_sqrt hlogx_pos.le] at h3
    have h1' : β * Real.log (Real.log x) ≤ 2 * β * Real.sqrt (Real.log x) := by
      nlinarith only [h1, hβ0]
    linarith only [h1', h3]
  have hlogz₂_le : Real.log z₂ ≤ (4 / 3) * Real.log x := by
    have h1 : Real.log z₂ ≤ Real.log (3 * x * (Real.log x) ^ β) :=
      Real.log_le_log (by linarith only [hx_pos, hz₂_ge_x]) hz₂_le
    have h2 : Real.log (3 * x * (Real.log x) ^ β) =
        Real.log 3 + Real.log x + β * Real.log (Real.log x) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hx_pos.ne', Real.log_rpow hlogx_pos]
    linarith only [h1, h2, hloglog_le, hlogx_6log3]
  have hlogz₂_pos : 0 < Real.log z₂ := Real.log_pos (by linarith only [hx2, hz₂_ge_x])
  have hli_sub : (3 / 4) * ((u : ℝ) * (x / Real.log x)) ≤
      TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁ := by
    have hli := logIntegral_sub_ge_div_log hz₁_ge2 hz₁_le_z₂
    have hz_diff : z₂ - z₁ = (u : ℝ) * x := by dsimp [z₁, z₂]; ring
    rw [hz_diff] at hli
    have hdiv : (u : ℝ) * x / ((4 / 3) * Real.log x) ≤ (u : ℝ) * x / Real.log z₂ :=
      div_le_div_of_nonneg_left (by positivity) hlogz₂_pos hlogz₂_le
    refine le_trans ?_ (hdiv.trans hli)
    ring_nf; exact le_rfl
  have htot_pos : (0 : ℝ) < (u.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hu1)
  have hu_div_tot_ge1 : (1 : ℝ) ≤ (u : ℝ) / (u.totient : ℝ) :=
    (one_le_div htot_pos).mpr (Nat.cast_le.mpr (Nat.totient_le u))
  have hli_div : (3 / 4) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x) ≤
      (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (u.totient : ℝ) := by
    have := div_le_div_of_nonneg_right hli_sub htot_pos.le
    refine le_trans ?_ this
    ring_nf; exact le_rfl
  have hexp_z₁ : Real.exp (-c_sw * Real.sqrt (Real.log z₁)) ≤
      Real.exp (-c_sw * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by nlinarith only [Real.sqrt_le_sqrt hlogz₁_ge, hc_sw])
  have hexp_z₂ : Real.exp (-c_sw * Real.sqrt (Real.log z₂)) ≤
      Real.exp (-c_sw * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by nlinarith only [Real.sqrt_le_sqrt hlogz₂_ge, hc_sw])
  have herr_sw : C_sw * z₂ * Real.exp (-c_sw * Real.sqrt (Real.log z₂)) +
      C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁)) ≤ (1 / 24) * (x / Real.log x) := by
    have hz1_le : z₁ ≤ 3 * x * (Real.log x) ^ β := hz₁_le_z₂.trans hz₂_le
    have hsum_z : C_sw * z₂ * Real.exp (-c_sw * Real.sqrt (Real.log z₂)) +
        C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁)) ≤
        6 * C_sw * x * (Real.log x) ^ β * Real.exp (-c_sw * Real.sqrt (Real.log x)) := by
      calc C_sw * z₂ * Real.exp (-c_sw * Real.sqrt (Real.log z₂)) +
            C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁))
          ≤ C_sw * (3 * x * (Real.log x) ^ β) * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
              C_sw * (3 * x * (Real.log x) ^ β) * Real.exp (-c_sw * Real.sqrt (Real.log x)) := by
            gcongr
        _ = 6 * C_sw * x * (Real.log x) ^ β * Real.exp (-c_sw * Real.sqrt (Real.log x)) := by ring
    have hpow_split : (Real.log x) ^ (β + 1) = (Real.log x) ^ β * Real.log x := by
      rw [Real.rpow_add hlogx_pos, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hU1 (div_nonneg hx_pos.le hlogx_pos.le)
    refine hsum_z.trans ?_
    calc
      6 * C_sw * x * (Real.log x) ^ β * Real.exp (-c_sw * Real.sqrt (Real.log x))
        = (x / Real.log x) * (6 * C_sw * (Real.log x) ^ (β + 1) *
            Real.exp (-c_sw * Real.sqrt (Real.log x))) := by
          rw [hpow_split]; field_simp [hlogx_pos.ne']
      _ ≤ (x / Real.log x) * (1 / 24) := hmul
      _ = (1 / 24) * (x / Real.log x) := by ring
  have hone_le_div : (1 : ℝ) ≤ (1 / 24) * (x / Real.log x) :=
    one_le_div_24_mul_div_log hx2 hlogx1 hU2
  have hcomb_sw : (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (u.totient : ℝ) -
      (1 / 24) * (x / Real.log x) ≤
      (Nat.primeCountingMod z₂ u v : ℝ) - (Nat.primeCountingMod z₁ u v : ℝ) := by
    have hsw1' := (abs_le.mp hsw1).2
    have hsw2' := (abs_le.mp hsw2).1
    have hsub_div :
        (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (u.totient : ℝ) =
        TauCeti.Real.logIntegral z₂ / (u.totient : ℝ) -
          TauCeti.Real.logIntegral z₁ / (u.totient : ℝ) := sub_div _ _ _
    calc (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (u.totient : ℝ) -
          (1 / 24) * (x / Real.log x)
        ≤ (TauCeti.Real.logIntegral z₂ / (u.totient : ℝ) -
            TauCeti.Real.logIntegral z₁ / (u.totient : ℝ)) -
            (C_sw * z₂ * Real.exp (-c_sw * Real.sqrt (Real.log z₂)) +
              C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁))) := by
          rw [hsub_div]; exact sub_le_sub_left herr_sw _
      _ = (TauCeti.Real.logIntegral z₂ / (u.totient : ℝ) -
            C_sw * z₂ * Real.exp (-c_sw * Real.sqrt (Real.log z₂))) -
            (TauCeti.Real.logIntegral z₁ / (u.totient : ℝ) +
              C_sw * z₁ * Real.exp (-c_sw * Real.sqrt (Real.log z₁))) := by ring
      _ ≤ (Nat.primeCountingMod z₂ u v : ℝ) - (Nat.primeCountingMod z₁ u v : ℝ) :=
          sub_le_sub (by linarith only [hsw2']) (by linarith only [hsw1'])
  have hpi_bd := (abs_le.mp
    (abs_linearFormPrimeCount_sub_primeCountingMod_le hx_pos.le hu1 (v := v))).1
  have hx_div_pos : 0 ≤ x / Real.log x := div_nonneg hx_pos.le hlogx_pos.le
  have hgap : (1 / 12 : ℝ) * (x / Real.log x) ≤
      (1 / 12 : ℝ) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x) := by
    calc (1 / 12 : ℝ) * (x / Real.log x)
        = (1 / 12) * 1 * (x / Real.log x) := by ring
      _ ≤ (1 / 12) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x) := by gcongr
  have hfin : (2 / 3) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x) ≤
      (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) := by
    calc (2 / 3 : ℝ) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x)
        = (3 / 4) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x) -
            (1 / 12) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x) := by ring
      _ ≤ (TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (u.totient : ℝ) -
            (1 / 12) * (x / Real.log x) := sub_le_sub hli_div hgap
      _ = ((TauCeti.Real.logIntegral z₂ - TauCeti.Real.logIntegral z₁) / (u.totient : ℝ) -
            (1 / 24) * (x / Real.log x)) - (1 / 24) * (x / Real.log x) := by ring
      _ ≤ ((Nat.primeCountingMod z₂ u v : ℝ) - (Nat.primeCountingMod z₁ u v : ℝ)) - 1 :=
            sub_le_sub hcomb_sw hone_le_div
      _ ≤ (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) := by
            change ((Nat.primeCountingMod (2 * (u : ℝ) * x + (v : ℝ)) u v : ℝ) -
              (Nat.primeCountingMod ((u : ℝ) * x + (v : ℝ)) u v : ℝ)) - 1 ≤ _
            linarith only [hpi_bd]
  refine le_trans (le_of_eq ?_) hfin
  ring

/-- Uniform prime-count lower bound for coprime affine linear forms $L(n) = u n + v$ over
$\mathcal{A} = \mathbb{Z}$ (`x ≤ n < 2x`): for $0 < \alpha < 1 / 4$ and $\beta > 0$, there exists
$x_0 \ge e^{e^2}$ such that for all $x \ge x_0$, $1 \le u \le (\log x)^\beta$, and
$0 \le v \le x^\alpha$ with $\gcd(u, v) = 1$,
$\mathcal{P}_{L, \mathbb{Z}}[x] \ge \frac{2 u}{3 \varphi(u)} \frac{x}{\log x}$. -/
theorem linearFormPrimeCount_lower_bound {α β : ℝ}
    (_hα0 : 0 < α) (hα4 : α < 1 / 4) (hβ0 : 0 < β) :
    ∃ x₀ : ℝ, Real.exp (Real.exp 2) ≤ x₀ ∧
      ∀ {x : ℝ} {u : ℕ} {v : ℤ}, x₀ ≤ x →
        1 ≤ u → (u : ℝ) ≤ (Real.log x) ^ β →
        0 ≤ v → (v : ℝ) ≤ x ^ α → IsCoprime (u : ℤ) v →
        (2 * (u : ℝ) / (3 * (u.totient : ℝ))) * (x / Real.log x) ≤
          (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) := by
  obtain ⟨c_sw, hc_sw, hSW_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C_sw, hC_sw, hSW⟩ := hSW_all β hβ0
  obtain ⟨U₁, _, hU₁_spec⟩ := exists_rpow_mul_exp_neg_le_const (C := 6 * C_sw)
    (by positivity) hc_sw (m := β + 1) (ε := 1 / 24) (by norm_num)
  obtain ⟨U₂, _, hU₂_spec⟩ := exists_rpow_mul_exp_neg_le_const (C := 1)
    zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) (m := 1) (ε := 1 / 24) (by norm_num)
  let U_log : ℝ := max (Real.exp 2) (max U₁ (max U₂ (max (6 * Real.log 3) ((12 * β) ^ 2))))
  refine ⟨Real.exp U_log, Real.exp_le_exp.mpr (le_max_left _ _),
    fun {x} {u} {v} hx hu1 hu_le hv0 hv_le hcop ↦ ?_⟩
  have hlogx_ge : U_log ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos U_log) hx
    rwa [Real.log_exp] at this
  have hlogx_ge_e2 : Real.exp 2 ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
  have hx2 : 2 ≤ x := by
    have h1 : Real.exp (Real.exp 2) ≤ x :=
      (Real.exp_le_exp.mpr hlogx_ge_e2).trans_eq (Real.exp_log
        (lt_of_lt_of_le (Real.exp_pos U_log) hx))
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    exact h2.trans ((Real.exp_le_exp.mpr h2).trans h1)
  have hlogx1 : 1 ≤ Real.log x := by
    linarith only [hlogx_ge_e2, Real.add_one_le_exp (2 : ℝ)]
  have hU2_bd := hU₂_spec (Real.log x)
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogx_ge)
  rw [one_mul] at hU2_bd
  exact linearFormPrimeCount_lower_bound_aux hα4 hβ0 hc_sw hC_sw hSW hx2 hlogx1
    (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hlogx_ge)
    (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hlogx_ge)
    (hU₁_spec (Real.log x) (((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_ge))
    hU2_bd hu1 hu_le hv0 hv_le hcop

/-! ### Modular proof helpers for `proposition_pro` -/

private lemma abs_primeCountingMod_sub_div_totient_le {x z β c_sw c_eff C_sw C_sw1 : ℝ}
    (hβ0 : 0 < β) (hc_eff0 : 0 ≤ c_eff) (hc_eff_sw : c_eff ≤ c_sw) (hx_pos : 0 < x)
    (hlogx1 : 1 ≤ Real.log x) (hxz : x ≤ z) (hz_le : z ≤ 3 * x * (Real.log x) ^ β) (hz2 : 2 ≤ z)
    {u : ℕ} (hu1 : 1 ≤ u) (hu_le : (u : ℝ) ≤ (Real.log x) ^ β) {v : ℤ} (hcop : IsCoprime (u : ℤ) v)
    (hsw_u : |(Nat.primeCountingMod z u v : ℝ) -
      TauCeti.Real.logIntegral z / (u.totient : ℝ)| ≤
        C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z)))
    (hsw_1 : |(Nat.primeCountingMod z 1 0 : ℝ) - TauCeti.Real.logIntegral z| ≤
      C_sw1 * z * Real.exp (-c_sw * Real.sqrt (Real.log z))) :
    |(Nat.primeCountingMod z u v : ℝ) - (Nat.primeCounting ⌊z⌋₊ : ℝ) / (u.totient : ℝ)| ≤
      3 * (C_sw + C_sw1) * x * (Real.log x) ^ β * Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
  have _ := hβ0; have _ := hu_le; have _ := hcop; have _ := hz2; have _ := hlogx1
  rw [← primeCounting_eq_primeCountingMod_one] at hsw_1
  have hlogz_ge : Real.log x ≤ Real.log z := Real.log_le_log hx_pos hxz
  have hexp_z : Real.exp (-c_sw * Real.sqrt (Real.log z)) ≤
      Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log z) := Real.sqrt_le_sqrt hlogz_ge
    have hmul : c_eff * Real.sqrt (Real.log x) ≤ c_sw * Real.sqrt (Real.log z) :=
      mul_le_mul hc_eff_sw hsq (Real.sqrt_nonneg _) (hc_eff0.trans hc_eff_sw)
    linarith
  have htot_ge1 : (1 : ℝ) ≤ (u.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hu1)
  have htot_pos : (0 : ℝ) < (u.totient : ℝ) := by linarith
  have hdiv1 : |(TauCeti.Real.logIntegral z - (Nat.primeCounting ⌊z⌋₊ : ℝ)) / (u.totient : ℝ)| ≤
      C_sw1 * z * Real.exp (-c_sw * Real.sqrt (Real.log z)) := by
    rw [abs_div, abs_of_pos htot_pos, abs_sub_comm]
    exact (_root_.div_le_self (abs_nonneg _) htot_ge1).trans hsw_1
  have htri := abs_add_le
    ((Nat.primeCountingMod z u v : ℝ) - TauCeti.Real.logIntegral z / (u.totient : ℝ))
    ((TauCeti.Real.logIntegral z - (Nat.primeCounting ⌊z⌋₊ : ℝ)) / (u.totient : ℝ))
  have heq : (Nat.primeCountingMod z u v : ℝ) - (Nat.primeCounting ⌊z⌋₊ : ℝ) / (u.totient : ℝ) =
      ((Nat.primeCountingMod z u v : ℝ) - TauCeti.Real.logIntegral z / (u.totient : ℝ)) +
        (TauCeti.Real.logIntegral z - (Nat.primeCounting ⌊z⌋₊ : ℝ)) / (u.totient : ℝ) := by ring
  have hpow_nn : 0 ≤ (Real.log x) ^ β := Real.rpow_nonneg (by linarith) β
  have hexp_nn : 0 ≤ Real.exp (-c_eff * Real.sqrt (Real.log x)) := (Real.exp_pos _).le
  have hsw_nn : 0 ≤ C_sw + C_sw1 := by
    have h0 : 0 ≤ C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z)) :=
      (abs_nonneg _).trans hsw_u
    have h1 : 0 ≤ C_sw1 * z * Real.exp (-c_sw * Real.sqrt (Real.log z)) :=
      (abs_nonneg _).trans hsw_1
    have hz_pos : 0 < z := by linarith
    have he_pos : 0 < Real.exp (-c_sw * Real.sqrt (Real.log z)) := Real.exp_pos _
    have hc1 : 0 ≤ C_sw := nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left h0 he_pos) hz_pos
    have hc2 : 0 ≤ C_sw1 := nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left h1 he_pos) hz_pos
    linarith
  have hmul : (C_sw + C_sw1) * z * Real.exp (-c_sw * Real.sqrt (Real.log z)) ≤
      3 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
        Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
    calc (C_sw + C_sw1) * z * Real.exp (-c_sw * Real.sqrt (Real.log z))
        ≤ (C_sw + C_sw1) * (3 * x * (Real.log x) ^ β) *
            Real.exp (-c_eff * Real.sqrt (Real.log x)) := by gcongr
      _ = 3 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
            Real.exp (-c_eff * Real.sqrt (Real.log x)) := by ring
  rw [heq]
  calc |(Nat.primeCountingMod z u v : ℝ) - TauCeti.Real.logIntegral z / (u.totient : ℝ) +
          (TauCeti.Real.logIntegral z - (Nat.primeCounting ⌊z⌋₊ : ℝ)) / (u.totient : ℝ)|
      ≤ |(Nat.primeCountingMod z u v : ℝ) - TauCeti.Real.logIntegral z / (u.totient : ℝ)| +
          |(TauCeti.Real.logIntegral z - (Nat.primeCounting ⌊z⌋₊ : ℝ)) / (u.totient : ℝ)| := htri
    _ ≤ C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z)) +
          C_sw1 * z * Real.exp (-c_sw * Real.sqrt (Real.log z)) := add_le_add hsw_u hdiv1
    _ = (C_sw + C_sw1) * z * Real.exp (-c_sw * Real.sqrt (Real.log z)) := by ring
    _ ≤ 3 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
          Real.exp (-c_eff * Real.sqrt (Real.log x)) := hmul

private lemma prop_cond2_pointwise_bound {x β c_eff C_sw C_sw1 : ℝ}
    {u q : ℕ} (hu1 : 1 ≤ u) (hq1 : 1 ≤ q) {v : ℤ} (hcop : IsCoprime (u : ℤ) v)
    (hx0 : 0 ≤ x)
    (herr1 : |(Nat.primeCountingMod ((u : ℝ) * x + (v : ℝ)) u v : ℝ) -
      (Nat.primeCounting ⌊(u : ℝ) * x + (v : ℝ)⌋₊ : ℝ) / (u.totient : ℝ)| ≤
        3 * (C_sw + C_sw1) * x * (Real.log x) ^ β * Real.exp (-c_eff * Real.sqrt (Real.log x)))
    (herr2 : |(Nat.primeCountingMod (2 * (u : ℝ) * x + (v : ℝ)) u v : ℝ) -
      (Nat.primeCounting ⌊2 * (u : ℝ) * x + (v : ℝ)⌋₊ : ℝ) / (u.totient : ℝ)| ≤
        3 * (C_sw + C_sw1) * x * (Real.log x) ^ β * Real.exp (-c_eff * Real.sqrt (Real.log x))) :
    ((((Finset.range q).filter fun a : ℕ ↦
        IsCoprime ((u : ℤ) * (a : ℤ) + v) (q : ℤ)).sup fun a : ℕ ↦
      Real.toNNReal |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a : ℝ) -
        (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) /
          (Nat.linearFormTotient u q : ℝ)| : NNReal) : ℝ) ≤
      Nat.maxPrimeCountingModError (2 * (u : ℝ) * x + (v : ℝ)) (q * u) +
        Nat.maxPrimeCountingModError ((u : ℝ) * x + (v : ℝ)) (q * u) +
        (6 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
          Real.exp (-c_eff * Real.sqrt (Real.log x))) * (q.totient : ℝ)⁻¹ + 2 := by
  let z₁ : ℝ := (u : ℝ) * x + (v : ℝ)
  let z₂ : ℝ := 2 * (u : ℝ) * x + (v : ℝ)
  have hφ_ge1 : (1 : ℝ) ≤ (Nat.linearFormTotient u q : ℝ) := by
    exact_mod_cast Nat.one_le_linearFormTotient hu1 hq1
  have hφ_pos : (0 : ℝ) < (Nat.linearFormTotient u q : ℝ) := by linarith only [hφ_ge1]
  have hφ_eq := Nat.cast_linearFormTotient hu1 q
  have hφ_inv : (Nat.linearFormTotient u q : ℝ)⁻¹ ≤ (q.totient : ℝ)⁻¹ := by
    have htot_q_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    exact inv_anti₀ htot_q_pos (by exact_mod_cast Nat.totient_le_linearFormTotient hu1 q)
  have herr_sum_nn : 0 ≤ 3 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
      Real.exp (-c_eff * Real.sqrt (Real.log x)) := (abs_nonneg _).trans herr1
  let M_q : ℝ := Nat.maxPrimeCountingModError z₂ (q * u) +
    Nat.maxPrimeCountingModError z₁ (q * u) +
    (6 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
      Real.exp (-c_eff * Real.sqrt (Real.log x))) * (q.totient : ℝ)⁻¹ + 2
  have hM_nn : 0 ≤ M_q := by
    dsimp [M_q]
    have h1 := Nat.maxPrimeCountingModError_nonneg z₂ (q * u)
    have h2 := Nat.maxPrimeCountingModError_nonneg z₁ (q * u)
    have h3 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
    have h4 : 0 ≤ (6 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
        Real.exp (-c_eff * Real.sqrt (Real.log x))) * (q.totient : ℝ)⁻¹ :=
      mul_nonneg (by linarith only [herr_sum_nn]) h3
    linarith only [h1, h2, h4]
  change _ ≤ M_q
  rw [← Real.coe_toNNReal M_q hM_nn, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
  have hLq : IsCoprime ((u : ℤ) * (a : ℤ) + v) (q : ℤ) := (Finset.mem_filter.mp ha).2
  have hLu : IsCoprime ((u : ℤ) * (a : ℤ) + v) (u : ℤ) := by
    rcases hcop with ⟨s, t, hst⟩
    refine ⟨t, s - t * (a : ℤ), ?_⟩
    calc t * ((u : ℤ) * (a : ℤ) + v) + (s - t * (a : ℤ)) * (u : ℤ)
        = s * (u : ℤ) + t * v := by ring
      _ = 1 := hst
  have hLqu : IsCoprime ((u : ℤ) * (a : ℤ) + v) ((q * u : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; exact hLq.mul_right hLu
  have hqu1 : 1 ≤ q * u := Nat.mul_pos hq1 hu1
  have herr_m1 := Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError z₁ hqu1 hLqu
  have herr_m2 := Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError z₂ hqu1 hLqu
  have hbridge1 : |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a : ℝ) -
      ((Nat.primeCountingMod z₂ (q * u) ((u : ℤ) * a + v) : ℝ) -
        (Nat.primeCountingMod z₁ (q * u) ((u : ℤ) * a + v) : ℝ))| ≤ 1 :=
    abs_linearFormPrimeModCount_sub_primeCountingMod_le hx0 hu1 hq1 (v := v) (a := (a : ℤ))
  have hbridge2 : |(Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) -
      ((Nat.primeCountingMod z₂ u v : ℝ) - (Nat.primeCountingMod z₁ u v : ℝ))| ≤ 1 :=
    abs_linearFormPrimeCount_sub_primeCountingMod_le hx0 hu1 (v := v)
  have hbridge2_div : |((Nat.primeCountingMod z₂ u v : ℝ) -
        (Nat.primeCountingMod z₁ u v : ℝ)) / (Nat.linearFormTotient u q : ℝ) -
      (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) /
        (Nat.linearFormTotient u q : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hφ_pos, abs_sub_comm]
    exact (_root_.div_le_self (abs_nonneg _) hφ_ge1).trans hbridge2
  have hqu_tot_pos : ((q * u).totient : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hqu1)).ne'
  have hu_tot_pos : (u.totient : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hu1)).ne'
  have hdiff_id : ∀ A B : ℝ,
      A / ((q * u).totient : ℝ) - B / (Nat.linearFormTotient u q : ℝ) =
      (Nat.linearFormTotient u q : ℝ)⁻¹ * (A / (u.totient : ℝ) - B) := fun A B ↦ by
    rw [hφ_eq]; field_simp [hqu_tot_pos, hu_tot_pos]
  have hmain_z : ∀ {z : ℝ},
      |(Nat.primeCountingMod z u v : ℝ) - (Nat.primeCounting ⌊z⌋₊ : ℝ) / (u.totient : ℝ)| ≤
        3 * (C_sw + C_sw1) * x * (Real.log x) ^ β * Real.exp (-c_eff * Real.sqrt (Real.log x)) →
      |(Nat.primeCountingMod z (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCounting ⌊z⌋₊ : ℝ) / ((q * u).totient : ℝ)| ≤
        Nat.maxPrimeCountingModError z (q * u) →
      |(Nat.primeCountingMod z (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCountingMod z u v : ℝ) / (Nat.linearFormTotient u q : ℝ)| ≤
        Nat.maxPrimeCountingModError z (q * u) +
          (3 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
            Real.exp (-c_eff * Real.sqrt (Real.log x))) * (q.totient : ℝ)⁻¹ :=
    fun {z} hz_u hz_m ↦ by
      have hid : (Nat.primeCountingMod z (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCountingMod z u v : ℝ) / (Nat.linearFormTotient u q : ℝ) =
          ((Nat.primeCountingMod z (q * u) ((u : ℤ) * a + v) : ℝ) -
            (Nat.primeCounting ⌊z⌋₊ : ℝ) / ((q * u).totient : ℝ)) +
          (Nat.linearFormTotient u q : ℝ)⁻¹ *
            ((Nat.primeCounting ⌊z⌋₊ : ℝ) / (u.totient : ℝ) -
              (Nat.primeCountingMod z u v : ℝ)) := by
        rw [← hdiff_id]; ring
      have htri := abs_add_le
        ((Nat.primeCountingMod z (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCounting ⌊z⌋₊ : ℝ) / ((q * u).totient : ℝ))
        ((Nat.linearFormTotient u q : ℝ)⁻¹ *
          ((Nat.primeCounting ⌊z⌋₊ : ℝ) / (u.totient : ℝ) - (Nat.primeCountingMod z u v : ℝ)))
      have hφ_inv_pos : 0 < (Nat.linearFormTotient u q : ℝ)⁻¹ := inv_pos.mpr hφ_pos
      rw [abs_mul, abs_of_pos hφ_inv_pos] at htri
      have hz_u' : |(Nat.primeCounting ⌊z⌋₊ : ℝ) / (u.totient : ℝ) -
          (Nat.primeCountingMod z u v : ℝ)| ≤
          3 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
            Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
        rw [abs_sub_comm]; exact hz_u
      have h2 := mul_le_mul hφ_inv hz_u' (abs_nonneg _) (by positivity)
      rw [hid]
      calc _ ≤ _ := htri
        _ ≤ Nat.maxPrimeCountingModError z (q * u) + (q.totient : ℝ)⁻¹ *
              (3 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
                Real.exp (-c_eff * Real.sqrt (Real.log x))) := add_le_add hz_m h2
        _ = _ := by ring
  have hmain_z₂ := hmain_z herr2 herr_m2
  have hmain_z₁ := hmain_z herr1 herr_m1
  have hsplit : (Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a : ℝ) -
      (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) /
        (Nat.linearFormTotient u q : ℝ) =
      ((Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a : ℝ) -
        ((Nat.primeCountingMod z₂ (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCountingMod z₁ (q * u) ((u : ℤ) * a + v) : ℝ))) +
      (((Nat.primeCountingMod z₂ (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCountingMod z₂ u v : ℝ) / (Nat.linearFormTotient u q : ℝ)) -
        ((Nat.primeCountingMod z₁ (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCountingMod z₁ u v : ℝ) / (Nat.linearFormTotient u q : ℝ))) +
      (((Nat.primeCountingMod z₂ u v : ℝ) - (Nat.primeCountingMod z₁ u v : ℝ)) /
          (Nat.linearFormTotient u q : ℝ) -
        (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) /
          (Nat.linearFormTotient u q : ℝ)) := by ring
  rw [hsplit]
  have ht1 := abs_add_le
    (((Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a : ℝ) -
        ((Nat.primeCountingMod z₂ (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCountingMod z₁ (q * u) ((u : ℤ) * a + v) : ℝ))) +
      (((Nat.primeCountingMod z₂ (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCountingMod z₂ u v : ℝ) / (Nat.linearFormTotient u q : ℝ)) -
        ((Nat.primeCountingMod z₁ (q * u) ((u : ℤ) * a + v) : ℝ) -
          (Nat.primeCountingMod z₁ u v : ℝ) / (Nat.linearFormTotient u q : ℝ))))
    (((Nat.primeCountingMod z₂ u v : ℝ) - (Nat.primeCountingMod z₁ u v : ℝ)) /
        (Nat.linearFormTotient u q : ℝ) -
      (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) /
        (Nat.linearFormTotient u q : ℝ))
  have ht2 := abs_add_le
    ((Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a : ℝ) -
      ((Nat.primeCountingMod z₂ (q * u) ((u : ℤ) * a + v) : ℝ) -
        (Nat.primeCountingMod z₁ (q * u) ((u : ℤ) * a + v) : ℝ)))
    (((Nat.primeCountingMod z₂ (q * u) ((u : ℤ) * a + v) : ℝ) -
        (Nat.primeCountingMod z₂ u v : ℝ) / (Nat.linearFormTotient u q : ℝ)) -
      ((Nat.primeCountingMod z₁ (q * u) ((u : ℤ) * a + v) : ℝ) -
        (Nat.primeCountingMod z₁ u v : ℝ) / (Nat.linearFormTotient u q : ℝ)))
  have ht3 := abs_sub
    ((Nat.primeCountingMod z₂ (q * u) ((u : ℤ) * a + v) : ℝ) -
      (Nat.primeCountingMod z₂ u v : ℝ) / (Nat.linearFormTotient u q : ℝ))
    ((Nat.primeCountingMod z₁ (q * u) ((u : ℤ) * a + v) : ℝ) -
      (Nat.primeCountingMod z₁ u v : ℝ) / (Nat.linearFormTotient u q : ℝ))
  calc _ ≤ _ := ht1
    _ ≤ (1 + (Nat.maxPrimeCountingModError z₂ (q * u) +
          (3 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
            Real.exp (-c_eff * Real.sqrt (Real.log x))) * (q.totient : ℝ)⁻¹ +
          (Nat.maxPrimeCountingModError z₁ (q * u) +
            (3 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
              Real.exp (-c_eff * Real.sqrt (Real.log x))) * (q.totient : ℝ)⁻¹))) + 1 :=
        add_le_add (ht2.trans (add_le_add hbridge1 (ht3.trans (add_le_add hmain_z₂ hmain_z₁))))
          hbridge2_div
    _ = M_q := by dsimp [M_q]; ring

private lemma prop_cond2_sum_bound {x α β c_LP c_sw c_eff C_LP C_sw C_sw1 : ℝ}
    (hα4 : α < 1 / 4) (hβ0 : 0 < β) (hc_eff0 : 0 ≤ c_eff) (hc_eff_LP : c_eff ≤ c_LP)
    (hc_eff_sw : c_eff ≤ c_sw) (hc_eff_third : c_eff ≤ 1 / 3) (hC_LP : 0 < C_LP)
    (hC_sw : 0 < C_sw) (hC_sw1 : 0 < C_sw1) (hx8 : 8 ≤ x) (hlogx1 : 1 ≤ Real.log x)
    {B u : ℕ} {v : ℤ} (hu1 : 1 ≤ u) (hu_le : (u : ℝ) ≤ (Real.log x) ^ β)
    (hu_cop_B : u.Coprime B) (hv0 : 0 ≤ v) (hv_le : (v : ℝ) ≤ x ^ α) (hcop : IsCoprime (u : ℤ) v)
    (hB_pi : ∀ {Q : ℕ}, 1 ≤ Q → (Q : ℝ) ≤ x ^ (1 / 3 : ℝ) * (Real.log x) ^ β →
      ∀ {z : ℝ}, x ≤ z → z ≤ 3 * x * (Real.log x) ^ β →
        (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B), Nat.maxPrimeCountingModError z q) ≤
          C_LP * x * Real.exp (-c_LP * Real.sqrt (Real.log x)))
    (hSW_β : ∀ z : ℝ, 2 ≤ z → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log z) ^ β →
      ∀ b : ℤ, IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod z q b : ℝ) - TauCeti.Real.logIntegral z / (q.totient : ℝ)| ≤
          C_sw * z * Real.exp (-c_sw * Real.sqrt (Real.log z)))
    (hSW_1 : ∀ z : ℝ, 2 ≤ z → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log z) ^ (1 : ℝ) →
      ∀ b : ℤ, IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod z q b : ℝ) - TauCeti.Real.logIntegral z / (q.totient : ℝ)| ≤
          C_sw1 * z * Real.exp (-c_sw * Real.sqrt (Real.log z))) :
    (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter (·.Coprime B),
        ((((Finset.range q).filter fun a : ℕ ↦
            IsCoprime ((u : ℤ) * (a : ℤ) + v) (q : ℤ)).sup fun a : ℕ ↦
          Real.toNNReal |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a : ℝ) -
            (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) /
              (Nat.linearFormTotient u q : ℝ)| : NNReal) : ℝ)) ≤
      (2 * C_LP + 144 * (C_sw + C_sw1) + 2) * x * (Real.log x) ^ (β + 1) *
        Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hv_le_x : (v : ℝ) ≤ x := hv_le.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : α ≤ 1)).trans_eq
      (Real.rpow_one x))
  let z₁ : ℝ := (u : ℝ) * x + (v : ℝ)
  let z₂ : ℝ := 2 * (u : ℝ) * x + (v : ℝ)
  have hu1_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have hv0_r : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv0
  have hz₁_ge_x : x ≤ z₁ := by dsimp [z₁]; nlinarith only [hu1_r, hv0_r, hx_pos]
  have hz₁_le_z₂ : z₁ ≤ z₂ := by dsimp [z₁, z₂]; nlinarith only [hu1_r, hx_pos]
  have hz₂_ge_x : x ≤ z₂ := hz₁_ge_x.trans hz₁_le_z₂
  have hz₁_ge2 : 2 ≤ z₁ := hx2.trans hz₁_ge_x
  have hz₂_ge2 : 2 ≤ z₂ := hx2.trans hz₂_ge_x
  have hz₂_le : z₂ ≤ 3 * x * (Real.log x) ^ β := by
    have hux : (u : ℝ) * x ≤ x * (Real.log x) ^ β := by nlinarith only [hu_le, hx_pos]
    have hpow1 : x ≤ x * (Real.log x) ^ β :=
      le_mul_of_one_le_right hx_pos.le (Real.one_le_rpow hlogx1 hβ0.le)
    dsimp [z₂]; linarith only [hux, hpow1, hv_le_x]
  have hz₁_le : z₁ ≤ 3 * x * (Real.log x) ^ β := hz₁_le_z₂.trans hz₂_le
  have hlogz₁_ge : Real.log x ≤ Real.log z₁ := Real.log_le_log hx_pos hz₁_ge_x
  have hlogz₂_ge : Real.log x ≤ Real.log z₂ := Real.log_le_log hx_pos hz₂_ge_x
  have hsw1_z₁ := hSW_1 z₁ hz₁_ge2 1 le_rfl
    (by rw [Nat.cast_one, Real.rpow_one]; exact hlogx1.trans hlogz₁_ge) 0 isCoprime_one_right
  rw [Nat.totient_one, Nat.cast_one, div_one] at hsw1_z₁
  have hsw1_z₂ := hSW_1 z₂ hz₂_ge2 1 le_rfl
    (by rw [Nat.cast_one, Real.rpow_one]; exact hlogx1.trans hlogz₂_ge) 0 isCoprime_one_right
  rw [Nat.totient_one, Nat.cast_one, div_one] at hsw1_z₂
  have herr_u1 := abs_primeCountingMod_sub_div_totient_le hβ0 hc_eff0 hc_eff_sw hx_pos hlogx1
    hz₁_ge_x hz₁_le hz₁_ge2 hu1 hu_le hcop
    (hSW_β z₁ hz₁_ge2 u hu1 (hu_le.trans (Real.rpow_le_rpow hlogx_pos.le hlogz₁_ge hβ0.le))
      v hcop.symm)
    hsw1_z₁
  have herr_u2 := abs_primeCountingMod_sub_div_totient_le hβ0 hc_eff0 hc_eff_sw hx_pos hlogx1
    hz₂_ge_x hz₂_le hz₂_ge2 hu1 hu_le hcop
    (hSW_β z₂ hz₂_ge2 u hu1 (hu_le.trans (Real.rpow_le_rpow hlogx_pos.le hlogz₂_ge hβ0.le))
      v hcop.symm)
    hsw1_z₂
  let S_q : Finset ℕ := (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter (·.Coprime B)
  have hsum_all : (∑ q ∈ S_q,
      ((((Finset.range q).filter fun a : ℕ ↦
          IsCoprime ((u : ℤ) * (a : ℤ) + v) (q : ℤ)).sup fun a : ℕ ↦
        Real.toNNReal |(Int.linearFormPrimeModCount {p : ℕ | p.Prime} u v Set.univ x q a : ℝ) -
          (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) /
            (Nat.linearFormTotient u q : ℝ)| : NNReal) : ℝ)) ≤
      (∑ q ∈ S_q, Nat.maxPrimeCountingModError z₂ (q * u)) +
        (∑ q ∈ S_q, Nat.maxPrimeCountingModError z₁ (q * u)) +
        (∑ q ∈ S_q, (6 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
          Real.exp (-c_eff * Real.sqrt (Real.log x))) * (q.totient : ℝ)⁻¹) +
        (∑ _q ∈ S_q, (2 : ℝ)) := by
    have hpt := Finset.sum_le_sum fun q (hq : q ∈ S_q) ↦ by
      have hq_filt : q ∈ (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter (·.Coprime B) := hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_filt).1).1
      exact prop_cond2_pointwise_bound hu1 hq1 hcop hx_pos.le herr_u1 herr_u2
    rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hpt
  let Q' : ℕ := ⌊x ^ (1 / 3 : ℝ) * (Real.log x) ^ β⌋₊
  have hQ'_ge1 : 1 ≤ Q' := by
    have h1 : (1 : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by linarith only [hx8] : (1 : ℝ) ≤ x) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h2 : (1 : ℝ) ≤ (Real.log x) ^ β := Real.one_le_rpow hlogx1 hβ0.le
    exact Nat.le_floor (by simpa only [Nat.cast_one] using one_le_mul_of_one_le_of_one_le h1 h2)
  have hQ'_le : (Q' : ℝ) ≤ x ^ (1 / 3 : ℝ) * (Real.log x) ^ β := Nat.floor_le (by positivity)
  have hsum_LP : ∀ {z : ℝ}, x ≤ z → z ≤ 3 * x * (Real.log x) ^ β →
      (∑ q ∈ S_q, Nat.maxPrimeCountingModError z (q * u)) ≤
        C_LP * x * Real.exp (-c_eff * Real.sqrt (Real.log x)) := fun {z} hxz hz_le ↦ by
    have hinj : Set.InjOn (fun q : ℕ ↦ q * u) S_q := fun q₁ _ q₂ _ h ↦
      mul_right_cancel₀ (by omega : u ≠ 0) h
    have hsub : S_q.image (fun q : ℕ ↦ q * u) ⊆ (Finset.Icc 1 Q').filter (·.Coprime B) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have hq_mem := Finset.mem_filter.mp hq
      have hq_I := Finset.mem_Icc.mp hq_mem.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq_I.1 hu1, Nat.le_floor ?_⟩,
        hq_mem.2.mul_left hu_cop_B⟩
      have hq_r : (q : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
        (Nat.cast_le.mpr hq_I.2).trans (Nat.floor_le (Real.rpow_nonneg hx_pos.le _))
      calc ((q * u : ℕ) : ℝ) = (q : ℝ) * (u : ℝ) := by push_cast; ring
        _ ≤ x ^ (1 / 3 : ℝ) * (Real.log x) ^ β :=
            mul_le_mul hq_r hu_le (Nat.cast_nonneg _) (Real.rpow_nonneg hx_pos.le _)
    have hsum_img : (∑ q ∈ S_q, Nat.maxPrimeCountingModError z (q * u)) =
        ∑ m ∈ S_q.image (fun q : ℕ ↦ q * u), Nat.maxPrimeCountingModError z m :=
      (Finset.sum_image (fun _ h₁ _ h₂ heq ↦ hinj h₁ h₂ heq)).symm
    rw [hsum_img]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ Nat.maxPrimeCountingModError_nonneg z _).trans ?_
    refine (hB_pi hQ'_ge1 hQ'_le hxz hz_le).trans ?_
    have hexp_LP : Real.exp (-c_LP * Real.sqrt (Real.log x)) ≤
        Real.exp (-c_eff * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hc_eff_LP, Real.sqrt_nonneg (Real.log x)])
    gcongr
  have hsum_tot : (∑ q ∈ S_q, (6 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
      Real.exp (-c_eff * Real.sqrt (Real.log x))) * (q.totient : ℝ)⁻¹) ≤
      144 * (C_sw + C_sw1) * x * (Real.log x) ^ (β + 1) *
        Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
    rw [← Finset.mul_sum]
    have hinv_le : ∑ q ∈ S_q, (q.totient : ℝ)⁻¹ ≤ 24 * Real.log x := by
      have hs1 : ∑ q ∈ S_q, (q.totient : ℝ)⁻¹ ≤
          ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊, (q.totient : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      have hs2 := Nat.sum_Icc_inv_totient_le ⌊x ^ (1 / 3 : ℝ)⌋₊
      have hfl_le : (⌊x ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ x := by
        have h1 := Nat.floor_le (Real.rpow_nonneg hx_pos.le (1 / 3 : ℝ))
        have h2 : x ^ (1 / 3 : ℝ) ≤ x :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx8])
            (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x)
        linarith only [h1, h2]
      have hlog_fl : Real.log (⌊x ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ Real.log x := by
        by_cases h0 : ⌊x ^ (1 / 3 : ℝ)⌋₊ = 0
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact hlogx_pos.le
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) hfl_le
      linarith only [hs1, hs2, hlog_fl, hlogx1]
    have hpow_split : (Real.log x) ^ (β + 1) = (Real.log x) ^ β * Real.log x := by
      rw [Real.rpow_add hlogx_pos, Real.rpow_one]
    calc
      (6 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
          Real.exp (-c_eff * Real.sqrt (Real.log x))) * ∑ q ∈ S_q, (q.totient : ℝ)⁻¹
        ≤ (6 * (C_sw + C_sw1) * x * (Real.log x) ^ β *
            Real.exp (-c_eff * Real.sqrt (Real.log x))) * (24 * Real.log x) := by gcongr
      _ = 144 * (C_sw + C_sw1) * x * ((Real.log x) ^ β * Real.log x) *
            Real.exp (-c_eff * Real.sqrt (Real.log x)) := by ring
      _ = 144 * (C_sw + C_sw1) * x * (Real.log x) ^ (β + 1) *
            Real.exp (-c_eff * Real.sqrt (Real.log x)) := by rw [← hpow_split]
  have hsum_two : (∑ _q ∈ S_q, (2 : ℝ)) ≤ 2 * x * Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
    have hcard : (S_q.card : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
      have h1 : S_q.card ≤ ⌊x ^ (1 / 3 : ℝ)⌋₊ :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg hx_pos.le _))
    have hsq_le : Real.sqrt (Real.log x) ≤ Real.log x := by
      rw [Real.sqrt_le_left hlogx_pos.le]; nlinarith only [hlogx1]
    have hceff_x : Real.exp (c_eff * Real.sqrt (Real.log x)) ≤ x ^ (2 / 3 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos, Real.exp_le_exp]
      have : c_eff * Real.sqrt (Real.log x) ≤ (1 / 3 : ℝ) * Real.log x :=
        mul_le_mul hc_eff_third hsq_le (Real.sqrt_nonneg _) (by norm_num)
      linarith only [this, hlogx_pos]
    have hx_third : x ^ (1 / 3 : ℝ) ≤ x * Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
      have hmul : x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      rw [show -c_eff * Real.sqrt (Real.log x) = -(c_eff * Real.sqrt (Real.log x)) by ring,
        Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      calc x ^ (1 / 3 : ℝ) * Real.exp (c_eff * Real.sqrt (Real.log x))
          ≤ x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) := by gcongr
        _ = x := hmul
    simp only [Finset.sum_const, nsmul_eq_mul]
    linarith only [hcard, hx_third]
  have hlogx_pow1 : (1 : ℝ) ≤ (Real.log x) ^ (β + 1) := Real.one_le_rpow hlogx1 (by positivity)
  have h1 : C_LP * x * Real.exp (-c_eff * Real.sqrt (Real.log x)) ≤
      C_LP * x * (Real.log x) ^ (β + 1) * Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
    calc C_LP * x * Real.exp (-c_eff * Real.sqrt (Real.log x))
        = C_LP * x * 1 * Real.exp (-c_eff * Real.sqrt (Real.log x)) := by ring
      _ ≤ C_LP * x * (Real.log x) ^ (β + 1) * Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
          gcongr
  have h2 : 2 * x * Real.exp (-c_eff * Real.sqrt (Real.log x)) ≤
      2 * x * (Real.log x) ^ (β + 1) * Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
    calc 2 * x * Real.exp (-c_eff * Real.sqrt (Real.log x))
        = 2 * x * 1 * Real.exp (-c_eff * Real.sqrt (Real.log x)) := by ring
      _ ≤ 2 * x * (Real.log x) ^ (β + 1) * Real.exp (-c_eff * Real.sqrt (Real.log x)) := by
          gcongr
  have hz2_sum := hsum_LP hz₂_ge_x hz₂_le
  have hz1_sum := hsum_LP hz₁_ge_x hz₁_le
  linarith [hsum_all, hz2_sum, hz1_sum, hsum_tot, hsum_two, h1, h2]

private lemma prop_cond2_compare_rhs {x α c_eff K_tot : ℝ} {k u : ℕ} {v : ℤ}
    (hc_eff : 0 < c_eff) (hK_tot : 0 ≤ K_tot) (hx_pos : 0 < x) (hlogx1 : 1 ≤ Real.log x)
    (hk_le : (k : ℝ) ≤ (Real.log x) ^ α) (hu1 : 1 ≤ u) {β : ℝ}
    (hpow_bd : K_tot * (Real.log x) ^ (β + 1) *
      Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x)) ≤ 4 / 3)
    (hk_bd : (100 * (Real.log x) ^ (2 * max α 0) + 1) * Real.log (Real.log x) ≤
      (c_eff / 3) * Real.sqrt (Real.log x))
    (h_lb_u : (2 * (u : ℝ) / (3 * (u.totient : ℝ))) * (x / Real.log x) ≤
      (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ)) :
    K_tot * x * (Real.log x) ^ (β + 1) * Real.exp (-c_eff * Real.sqrt (Real.log x)) ≤
      2 * ((Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) /
        (Real.log x) ^ (100 * k ^ 2)) := by
  have hlogx_pos : 0 < Real.log x := by linarith
  have hpow_k_le : (Real.log x) ^ (100 * k ^ 2 + 1) ≤
      Real.exp ((c_eff / 3) * Real.sqrt (Real.log x)) := by
    have hk_sq : (k : ℝ) ^ 2 ≤ (Real.log x) ^ (2 * max α 0) := by
      have hk_b : (k : ℝ) ≤ (Real.log x) ^ (max α 0) :=
        hk_le.trans (Real.rpow_le_rpow_of_exponent_le hlogx1 (le_max_left α 0))
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_b 2
      rw [← Real.rpow_natCast ((Real.log x) ^ max α 0) 2, ← Real.rpow_mul hlogx_pos.le] at h2
      simpa [mul_comm (max α 0) (2 : ℝ)] using h2
    have h100 : (100 * (k : ℝ) ^ 2 + 1) * Real.log (Real.log x) ≤
        (100 * (Real.log x) ^ (2 * max α 0) + 1) * Real.log (Real.log x) := by
      have : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx1
      gcongr
    have hk_exp := h100.trans hk_bd
    rw [← Real.rpow_natCast (Real.log x) (100 * k ^ 2 + 1), Real.rpow_def_of_pos hlogx_pos,
      Real.exp_le_exp]
    push_cast
    linarith
  have h_lb_x : (2 / 3 : ℝ) * (x / Real.log x) ≤
      (Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) := by
    have htot_pos : (0 : ℝ) < (u.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hu1)
    have hge1 : (1 : ℝ) ≤ (u : ℝ) / (u.totient : ℝ) :=
      (one_le_div htot_pos).mpr (Nat.cast_le.mpr (Nat.totient_le u))
    have hdiv_nn : 0 ≤ x / Real.log x := div_nonneg hx_pos.le hlogx_pos.le
    calc (2 / 3 : ℝ) * (x / Real.log x)
        = (2 / 3) * 1 * (x / Real.log x) := by ring
      _ ≤ (2 / 3) * ((u : ℝ) / (u.totient : ℝ)) * (x / Real.log x) := by gcongr
      _ = (2 * (u : ℝ) / (3 * (u.totient : ℝ))) * (x / Real.log x) := by ring
      _ ≤ _ := h_lb_u
  have h_rhs_lb : (4 / 3 : ℝ) * x / (Real.log x) ^ (100 * k ^ 2 + 1) ≤
      2 * ((Int.linearFormPrimeCount {p : ℕ | p.Prime} u v Set.univ x : ℝ) /
        (Real.log x) ^ (100 * k ^ 2)) := by
    have hdiv := div_le_div_of_nonneg_right h_lb_x (pow_nonneg hlogx_pos.le (100 * k ^ 2))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hdiv zero_le_two)
    rw [pow_succ]; field_simp [hlogx_pos.ne']; norm_num
  have hexp_1 : Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hc_eff, Real.sqrt_nonneg (Real.log x)])
  have hexp_k_inv : Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x)) ≤
      ((Real.log x) ^ (100 * k ^ 2 + 1))⁻¹ := by
    rw [show -(c_eff / 3) * Real.sqrt (Real.log x) = -((c_eff / 3) * Real.sqrt (Real.log x))
      by ring, Real.exp_neg]
    exact inv_anti₀ (pow_pos hlogx_pos _) hpow_k_le
  have hexp_split : Real.exp (-c_eff * Real.sqrt (Real.log x)) =
      Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x)) *
        Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x)) *
        Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hmid : K_tot * x * (Real.log x) ^ (β + 1) * Real.exp (-c_eff * Real.sqrt (Real.log x)) ≤
      (4 / 3 : ℝ) * x / (Real.log x) ^ (100 * k ^ 2 + 1) := by
    have hnn1 : 0 ≤ K_tot * (Real.log x) ^ (β + 1) *
        Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x)) := by
      have : 0 ≤ (Real.log x) ^ (β + 1) := Real.rpow_nonneg hlogx_pos.le _
      positivity
    calc
      K_tot * x * (Real.log x) ^ (β + 1) * Real.exp (-c_eff * Real.sqrt (Real.log x))
        = (K_tot * (Real.log x) ^ (β + 1) * Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x))) *
            x * Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x)) *
            Real.exp (-(c_eff / 3) * Real.sqrt (Real.log x)) := by
          rw [hexp_split]; ring
      _ ≤ (4 / 3 : ℝ) * x * ((Real.log x) ^ (100 * k ^ 2 + 1))⁻¹ * 1 := by gcongr
      _ = (4 / 3 : ℝ) * x / (Real.log x) ^ (100 * k ^ 2 + 1) := by ring
  exact hmid.trans h_rhs_lb

/-- **Proposition `\ref{Pro}`** (`main.tex` lines 531–542): for $0 < \alpha < 1 / 4$ and
$\beta > 0$, there exist $c_1, C_B > 0$ and $x_0 \ge e^{e^2}$ such that for every $x \ge x_0$,
there exists $B \ge 1$ with $B \le \exp(c_1 \sqrt{\log x})$ and
$|\varphi(B) / B - 1| \le C_B / \log\log x$ such that Maynard's Hypothesis 1
(`Int.IsMaynardWellDistributed 2 Set.univ {p : ℕ | p.Prime} k u v B x (1 / 3)`) holds for every
family of $k \le (\log x)^\alpha$ coprime linear forms $L_i(n) = u_i n + v_i$ with
$1 \le u_i \le (\log x)^\beta$, $P(u_i) < 0.9 \log\log x$, and $0 \le v_i \le x^\alpha$. -/
theorem proposition_pro {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4) (hβ0 : 0 < β) :
    ∃ c₁ C_B x₀ : ℝ, 0 < c₁ ∧ 0 < C_B ∧ Real.exp (Real.exp 2) ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) ∧
          |(B.totient : ℝ) / (B : ℝ) - 1| ≤ C_B / Real.log (Real.log x) ∧
          ∀ {k : ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ},
            (k : ℝ) ≤ (Real.log x) ^ α →
            (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ (Real.log x) ^ β ∧
              (Nat.maxPrimeFac (u i) : ℝ) < 0.9 * Real.log (Real.log x) ∧
              0 ≤ v i ∧ (v i : ℝ) ≤ x ^ α ∧ IsCoprime (u i : ℤ) (v i)) →
            Int.IsMaynardWellDistributed 2 Set.univ {p : ℕ | p.Prime} k u v B x (1 / 3) := by
  obtain ⟨x_univ, _, h_univ⟩ :=
    Int.univ_dyadicModCount_wellDistributed (by linarith : α < 1 / 2)
  obtain ⟨c₁, c_LP, hc₁, hc_LP, hLP_all⟩ :=
    PaperLib.Nat.exists_landauPage_coprime_rpow_window_le
  obtain ⟨C_LP, x_LP, hC_LP, _, hLP⟩ :=
    hLP_all (1 / 3) 3 β β (by norm_num) (by norm_num) (by norm_num) hβ0.le hβ0.le
  obtain ⟨c_sw, hc_sw, hSW_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C_sw, hC_sw, hSW_β⟩ := hSW_all β hβ0
  obtain ⟨C_sw1, hC_sw1, hSW_1⟩ := hSW_all 1 zero_lt_one
  obtain ⟨x_lb, _, h_lb⟩ := linearFormPrimeCount_lower_bound hα0 hα4 hβ0
  let c_eff : ℝ := min (min c_LP c_sw) (1 / 3)
  have hc_eff : 0 < c_eff := lt_min (lt_min hc_LP hc_sw) (by norm_num)
  have hc_eff_LP : c_eff ≤ c_LP := (min_le_left _ _).trans (min_le_left _ _)
  have hc_eff_sw : c_eff ≤ c_sw := (min_le_left _ _).trans (min_le_right _ _)
  have hc_eff_third : c_eff ≤ 1 / 3 := min_le_right _ _
  let K_tot : ℝ := 2 * C_LP + 144 * (C_sw + C_sw1) + 2
  obtain ⟨U_pow, _, hU_pow_spec⟩ := exists_rpow_mul_exp_neg_le_const (C := K_tot)
    (c := c_eff / 3) (m := β + 1) (ε := 4 / 3) (by positivity) (by positivity) (by norm_num)
  obtain ⟨U_k, _, hU_k_spec⟩ := exists_rpow_add_one_mul_log_le hα4 (c := c_eff / 3)
    (by positivity)
  let U_log : ℝ := max (Real.exp 2) (max U_pow U_k)
  let x₀ : ℝ := max (Real.exp U_log) (max x_univ (max x_LP (max x_lb 8)))
  have hx₀_e2 : Real.exp (Real.exp 2) ≤ x₀ :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨c₁, 2, x₀, hc₁, by norm_num, hx₀_e2, fun x hx ↦ ?_⟩
  have hx_exp : Real.exp U_log ≤ x := (le_max_left _ _).trans hx
  have hx_univ : x_univ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_LP : x_LP ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_lb : x_lb ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hx
  have hx8 : 8 ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hx
  have hlogx_ge : U_log ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos U_log) hx_exp
    rwa [Real.log_exp] at this
  have hlogx1 : 1 ≤ Real.log x := by
    linarith [(le_max_left _ _).trans hlogx_ge, Real.add_one_le_exp (2 : ℝ)]
  have hloglogx_pos : 0 < Real.log (Real.log x) := by
    have h2 : Real.exp 2 ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
    have hlog := Real.log_le_log (Real.exp_pos 2) h2
    rw [Real.log_exp] at hlog
    linarith
  obtain ⟨B, hB1, hB_le, hB_pr, hB_pi⟩ := hLP x hx_LP
  have hB_tot : |(B.totient : ℝ) / (B : ℝ) - 1| ≤ 2 / Real.log (Real.log x) := by
    rcases hB_pr with rfl | ⟨hB_prime, hB_gt⟩
    · simp only [Nat.totient_one, Nat.cast_one, div_one, sub_self, abs_zero]
      positivity
    · have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_prime.pos
      rw [Nat.totient_prime hB_prime, Nat.cast_sub hB_prime.one_le, Nat.cast_one,
        sub_div, div_self hB_pos.ne', sub_sub_cancel_left, abs_neg,
        abs_of_pos (one_div_pos.mpr hB_pos)]
      have h1 : 1 / (B : ℝ) ≤ 1 / Real.log (Real.log x) :=
        one_div_le_one_div_of_le hloglogx_pos hB_gt.le
      have h2 : 1 / Real.log (Real.log x) ≤ 2 / Real.log (Real.log x) :=
        div_le_div_of_nonneg_right (by norm_num) hloglogx_pos.le
      exact h1.trans h2
  refine ⟨B, hB1, hB_le, hB_tot, fun {k} {u} {v} hk_le huv ↦ ?_⟩
  obtain ⟨h1, h3⟩ := h_univ x hx_univ k hk_le
  rw [Int.isMaynardWellDistributed_iff]
  refine ⟨h1, fun i ↦ ?_, h3⟩
  have ⟨hu_ge1, hu_le, hu_mpf, hv_nn, hv_le, hcop⟩ := huv i
  have hu_cop_B : (u i).Coprime B := by
    rcases hB_pr with rfl | ⟨hB_prime, hB_gt⟩
    · exact Nat.coprime_one_right (u i)
    · refine (hB_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
      rcases eq_or_lt_of_le hu_ge1 with hu1 | hu1_lt
      · rw [← hu1] at hdvd; exact hB_prime.ne_one (Nat.eq_one_of_dvd_one hdvd)
      · have hle_mpf : B ≤ (u i).maxPrimeFac :=
          Nat.le_maxPrimeFac (by omega : u i ≠ 0) hB_prime hdvd
        have hle_r : (B : ℝ) ≤ ((u i).maxPrimeFac : ℝ) := by exact_mod_cast hle_mpf
        linarith
  have hsum := prop_cond2_sum_bound hα4 hβ0 hc_eff.le hc_eff_LP hc_eff_sw hc_eff_third hC_LP
    hC_sw hC_sw1 hx8 hlogx1 hu_ge1 hu_le hu_cop_B hv_nn hv_le hcop hB_pi hSW_β hSW_1
  have hrhs := prop_cond2_compare_rhs hc_eff (by positivity) (by linarith) hlogx1 hk_le hu_ge1
    (hU_pow_spec (Real.log x) (((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_ge))
    (hU_k_spec (Real.log x) (((le_max_right _ _).trans (le_max_right _ _)).trans hlogx_ge))
    (h_lb hx_lb hu_ge1 hu_le hv_nn hv_le hcop)
  exact hsum.trans hrhs

end Papers.arxiv_2204_12287.LinearClusters
