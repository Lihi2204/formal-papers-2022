module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v2), https://arxiv.org/abs/2209.13423v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_13423.LowerBoundPrelims
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Multi-Scale Station Partition and Telescoping Load Bound

This module formalizes the multi-scale station partition and telescoping single-round probability
sum bound at the heart of Lemma 3.4 (`\label{lem:lb-final}`, Section 3) of De Marco, Kowalski,
and Stachowiak (`arXiv:2209.13423v2`), under standard Lean axioms:

1. **Same-`ε` algebraic comparison and sharp internal re-parameterization** (`DetCR.tex`, line
   1862): using the same parameter `ε` simultaneously in `k' = k * (1 - 2 * ε)`, the geometric
   telescoping factor `(1 - ε)`, and `c = (1 - 2 * ε) / (4 + 2 * ε)` yields
   `(k' * log k / (2 * c * k)) * (1 - ε) = (2 + ε) * (1 - ε) * log k < (2 + ε) * log k`
   (`same_eps_sigma_bound_lt_target`). Setting the internal partition step parameter to
   `η = ε / 6` and effective remaining pool size to `k_eff = k * (1 - ε / 2)` repairs the constant
   comparison for the exact `c = (1 - 2 * ε) / (4 + 2 * ε)` stated in Lemma 3.4 while leaving
   linear headroom for integer ceiling roundings (`reparam_sigma_bound_ge_target`,
   `reparam_sigma_sq_bound_ge_target`).
2. **Multi-scale partition budget** (`\label{eq:bound-S}`, `DetCR.tex`, lines 1753–1794): scale
   windows `scaleWindowReal` and `scaleWindow`, finite geometric and arithmetico-geometric partial
   sum bounds, the `k_eff / 2` partition sum bound (`sum_scalePartReal_le_half`), integer ceiling
   part sizes (`scalePartSize`), and disjoint subset partitioning
   (`exists_disjoint_scale_partition`).
3. **Cutoff scale covering and telescoping load bound** (`\label{equation:sigma}`, `DetCR.tex`,
   lines 1801–1841): exact telescoping sum `(1 - η)^j + ∑_{q=1}^{j-1} η (1 - η)^{j-q} = 1 - η`
   (`telescoping_eta_sum`), discrete interval covering by adjacent scale windows
   (`exists_cutoff_scale`), and the `(2 + η) * log k` single-round transmission probability sum
   lower bound (`sum_uniformWakeupTxProb_ge_two_add_eta_mul_log`).

## Main declarations

* `Papers.arxiv_2209_13423.same_eps_sigma_bound_lt_target`,
  `Papers.arxiv_2209_13423.reparam_sigma_bound_ge_target`,
  `Papers.arxiv_2209_13423.reparam_sigma_sq_bound_ge_target`: exact algebraic evaluation of the
  same-`ε` load formula and repaired internal `(η, k_eff)` lower bounds.
* `Papers.arxiv_2209_13423.scaleWindowReal`, `Papers.arxiv_2209_13423.scaleWindow`,
  `Papers.arxiv_2209_13423.scalePartSize`: real and integer multi-scale wake-up windows and
  station subset cardinalities.
* `Papers.arxiv_2209_13423.sum_scalePartReal_le_half`,
  `Papers.arxiv_2209_13423.two_mul_ceil_add_sum_scalePartSize_le`,
  `exists_disjoint_scale_partition`: multi-scale station budget bounds and disjoint partition
  construction.
* `Papers.arxiv_2209_13423.telescoping_eta_sum`,
  `Papers.arxiv_2209_13423.exists_cutoff_scale`,
  `Papers.arxiv_2209_13423.sum_uniformWakeupTxProb_ge_two_add_eta_mul_log`: scale-window
  covering and telescoping transmission-probability sum lower bound.

## Source correspondence

* `\label{eq:bound-S}` (`DetCR.tex`, lines 1753–1794): `scaleWindowReal`, `scaleWindow`,
  `scalePartSize`, `sum_scalePartReal_le_half`, `two_mul_ceil_add_sum_scalePartSize_le`,
  `exists_disjoint_scale_partition`.
* `\label{equation:sigma}` (`DetCR.tex`, lines 1801–1841): `telescoping_eta_sum`,
  `exists_cutoff_scale`, `sum_uniformWakeupTxProb_ge_two_add_eta_mul_log`.

## Formalization Notes

* In the final constant check of Lemma 3.4 (`DetCR.tex`, line 1862), substituting
  `k' = k * (1 - 2 * ε)` and `c = (1 - 2 * ε) / (4 + 2 * ε)` into `(k' * log k / (2 * c * k)) *
  (1 - ε)` yields `(2 + ε) * (1 - ε) * log k`, which is strictly smaller than `(2 + ε) * log k`
  for all `0 < ε < 1 / 2` and `k ≥ 2` (`same_eps_sigma_bound_lt_target`). Choosing the internal
  partition step parameter `η = ε / 6` and `k_eff = k * (1 - ε / 2)` yields `(2 + η) * log k` for
  the exact constant `c = (1 - 2 * ε) / (4 + 2 * ε)` stated in Lemma 3.4
  (`reparam_sigma_bound_ge_target`, `reparam_sigma_sq_bound_ge_target`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Same-`ε` algebraic comparison and sharp internal re-parameterization -/

/-- For `0 < ε < 1 / 2`, `2 ≤ k`, `k' = k * (1 - 2 * ε)`, and `c = (1 - 2 * ε) / (4 + 2 * ε)`, the
expression `(k' * log k / (2 * c * k)) * (1 - ε)` simplifies to `(2 + ε) * (1 - ε) * log k`, which
is strictly less than `(2 + ε) * log k`. -/
theorem same_eps_sigma_bound_lt_target {ε : ℝ} {k : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hk : 2 ≤ k) :
    let k' : ℝ := (k : ℝ) * (1 - 2 * ε)
    let c : ℝ := (1 - 2 * ε) / (4 + 2 * ε)
    (k' * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - ε) =
        (2 + ε) * (1 - ε) * Real.log (k : ℝ) ∧
      (k' * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - ε) <
        (2 + ε) * Real.log (k : ℝ) := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have h42ε : 0 < 4 + 2 * ε := by linarith
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  have heq :
      ((k : ℝ) * (1 - 2 * ε) * Real.log (k : ℝ) /
          (2 * ((1 - 2 * ε) / (4 + 2 * ε)) * (k : ℝ))) * (1 - ε) =
        (2 + ε) * (1 - ε) * Real.log (k : ℝ) := by
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_lt_mul_of_pos_right (by nlinarith) hlog

/-- Setting `η = ε / 6` and `k_eff = k * (1 - ε / 2)` repairs the constant comparison for the
exact constant `c = (1 - 2 * ε) / (4 + 2 * ε)` of Lemma 3.4: for all `0 < ε < 1 / 2` and `2 ≤ k`,
`(k_eff * log k / (2 * c * k)) * (1 - η) ≥ (2 + η) * log k`. -/
theorem reparam_sigma_bound_ge_target {ε : ℝ} {k : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hk : 2 ≤ k) :
    let η : ℝ := ε / 6
    let k_eff : ℝ := (k : ℝ) * (1 - ε / 2)
    let c : ℝ := (1 - 2 * ε) / (4 + 2 * ε)
    (2 + η) * Real.log (k : ℝ) ≤
      (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have h42ε : 0 < 4 + 2 * ε := by linarith
  have hlog : 0 ≤ Real.log (k : ℝ) := le_of_lt (Real.log_pos (by exact_mod_cast hk))
  have heq :
      ((k : ℝ) * (1 - ε / 2) * Real.log (k : ℝ) /
          (2 * ((1 - 2 * ε) / (4 + 2 * ε)) * (k : ℝ))) * (1 - ε / 6) =
        ((1 - ε / 2) * (1 - ε / 6) * (2 + ε) / (1 - 2 * ε)) * Real.log (k : ℝ) := by
    field_simp
    ring
  rw [heq]
  refine mul_le_mul_of_nonneg_right ?_ hlog
  rw [le_div_iff₀ h12ε]
  have hdiff :
      (1 - ε / 2) * (1 - ε / 6) * (2 + ε) - (2 + ε / 6) * (1 - 2 * ε) =
        ε * (7 / 2 - ε / 6 + ε ^ 2 / 12) := by ring
  nlinarith [sq_nonneg ε]

/-- Strengthened re-parameterized load bound retaining an additional `(1 - η)` factor to absorb
integer floor rounding of sub-scale contention sizes `⌊(1 - η)^j * k⌋₊`: for `0 < ε < 1 / 2` and
`2 ≤ k`, `(k_eff * log k / (2 * c * k)) * (1 - η)^2 ≥ (2 + η) * log k`. -/
theorem reparam_sigma_sq_bound_ge_target {ε : ℝ} {k : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hk : 2 ≤ k) :
    let η : ℝ := ε / 6
    let k_eff : ℝ := (k : ℝ) * (1 - ε / 2)
    let c : ℝ := (1 - 2 * ε) / (4 + 2 * ε)
    (2 + η) * Real.log (k : ℝ) ≤
      (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) ^ 2 := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have h42ε : 0 < 4 + 2 * ε := by linarith
  have hlog : 0 ≤ Real.log (k : ℝ) := le_of_lt (Real.log_pos (by exact_mod_cast hk))
  have heq :
      ((k : ℝ) * (1 - ε / 2) * Real.log (k : ℝ) /
          (2 * ((1 - 2 * ε) / (4 + 2 * ε)) * (k : ℝ))) * (1 - ε / 6) ^ 2 =
        ((1 - ε / 2) * (1 - ε / 6) ^ 2 * (2 + ε) / (1 - 2 * ε)) * Real.log (k : ℝ) := by
    field_simp
    ring
  rw [heq]
  refine mul_le_mul_of_nonneg_right ?_ hlog
  rw [le_div_iff₀ h12ε]
  have hdiff :
      (1 - ε / 2) * (1 - ε / 6) ^ 2 * (2 + ε) - (2 + ε / 6) * (1 - 2 * ε) =
        ε * (19 / 6 - ε / 9 + ε ^ 2 * (1 / 6 - ε / 72)) := by ring
  have hquad : 0 ≤ ε ^ 2 * (1 / 6 - ε / 72) :=
    mul_nonneg (sq_nonneg ε) (by linarith)
  nlinarith

/-! ### Scale windows and multi-scale partition budget -/

/-- Real scale-`j` wake-up window endpoint `c * k^2 * (1 - η)^(2 * j) / log (k * (1 - η)^j)`. -/
noncomputable def scaleWindowReal (c : ℝ) (k : ℕ) (η : ℝ) (j : ℕ) : ℝ :=
  c * (k : ℝ) ^ 2 * (1 - η) ^ (2 * j) / Real.log ((k : ℝ) * (1 - η) ^ j)

theorem scaleWindowReal_def (c : ℝ) (k : ℕ) (η : ℝ) (j : ℕ) :
    scaleWindowReal c k η j =
      c * (k : ℝ) ^ 2 * (1 - η) ^ (2 * j) / Real.log ((k : ℝ) * (1 - η) ^ j) := by rfl

@[simp, grind =]
theorem scaleWindowReal_zero (c : ℝ) (k : ℕ) (η : ℝ) :
    scaleWindowReal c k η 0 = c * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
  simp [scaleWindowReal]

/-- Integer scale-`j` wake-up window `⌊scaleWindowReal c k η j⌋₊`. -/
noncomputable def scaleWindow (c : ℝ) (k : ℕ) (η : ℝ) (j : ℕ) : ℕ :=
  ⌊scaleWindowReal c k η j⌋₊

theorem scaleWindow_def (c : ℝ) (k : ℕ) (η : ℝ) (j : ℕ) :
    scaleWindow c k η j = ⌊scaleWindowReal c k η j⌋₊ := by rfl

@[simp, grind =]
theorem scaleWindow_zero (c : ℝ) (k : ℕ) (η : ℝ) :
    scaleWindow c k η 0 = ⌊c * (k : ℝ) ^ 2 / Real.log (k : ℝ)⌋₊ := by
  simp [scaleWindow]

private lemma one_le_log_of_exp_one_le {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  have h := Real.log_le_log (Real.exp_pos 1) hx
  rwa [Real.log_exp] at h

private lemma one_lt_log_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) : 1 < Real.log x := by
  have h := Real.log_lt_log (Real.exp_pos 1) hx
  rwa [Real.log_exp] at h

private lemma sq_div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x ^ 2 / Real.log x ≤ y ^ 2 / Real.log y := by
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hx_pos : 0 < x := lt_of_lt_of_le hexp hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hlogx_ge : 1 ≤ Real.log x := one_le_log_of_exp_one_le hx
  have hlogy_ge : 1 ≤ Real.log y := hlogx_ge.trans (Real.log_le_log hx_pos hxy)
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx_ge
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le zero_lt_one hlogy_ge
  rw [div_le_div_iff₀ hlogx_pos hlogy_pos]
  have hr_ge : 1 ≤ y / x := (one_le_div hx_pos).mpr hxy
  have hlog_div : Real.log y - Real.log x = Real.log (y / x) :=
    (Real.log_div hy_pos.ne' hx_pos.ne').symm
  have hlog_le : Real.log (y / x) ≤ y / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
  have hr_sq : y / x - 1 ≤ (y / x) ^ 2 - 1 := by nlinarith
  have hmul_log : (y / x) ^ 2 - 1 ≤ ((y / x) ^ 2 - 1) * Real.log x :=
    le_mul_of_one_le_right (by nlinarith) hlogx_ge
  have hcomb : Real.log y - Real.log x ≤ ((y / x) ^ 2 - 1) * Real.log x := by linarith
  have hscaled : x ^ 2 * (Real.log y - Real.log x) ≤ x ^ 2 * (((y / x) ^ 2 - 1) * Real.log x) :=
    mul_le_mul_of_nonneg_left hcomb (sq_nonneg x)
  have hrhs : x ^ 2 * (((y / x) ^ 2 - 1) * Real.log x) = (y ^ 2 - x ^ 2) * Real.log x := by
    have := hx_pos.ne'
    field_simp
  linarith

private lemma log_le_mul_add {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.log x ≤ α * x - 1 - Real.log α := by
  have hprod : Real.log (α * x) ≤ α * x - 1 := Real.log_le_sub_one_of_pos (mul_pos hα hx)
  rw [Real.log_mul hα.ne' hx.ne'] at hprod
  linarith

private lemma sum_Icc_one_sub_pow_eq (η : ℝ) (n : ℕ) :
    η * ∑ j ∈ Finset.Icc 1 n, (1 - η) ^ j = (1 - η) - (1 - η) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

/-- Finite geometric partial sum upper bound `∑_{j=1}^n (1 - η)^j ≤ (1 - η) / η` for
`0 < η ≤ 1`. -/
theorem sum_Icc_one_sub_pow_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 - η) ^ j ≤ (1 - η) / η := by
  rw [le_div_iff₀ hη0, mul_comm, sum_Icc_one_sub_pow_eq]
  have hpow : 0 ≤ (1 - η) ^ (n + 1) := pow_nonneg (by linarith) _
  linarith

private lemma sum_Icc_mul_one_sub_pow_eq (η : ℝ) (n : ℕ) :
    η ^ 2 * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (1 - η) ^ j =
      (1 - η) - ((n + 1 : ℝ) * (1 - η) ^ (n + 1) - (n : ℝ) * (1 - η) ^ (n + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    push_cast
    ring

/-- Finite arithmetico-geometric partial sum upper bound
`∑_{j=1}^n j * (1 - η)^j ≤ (1 - η) / η^2` for `0 < η ≤ 1`. -/
theorem sum_Icc_mul_one_sub_pow_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (1 - η) ^ j ≤ (1 - η) / η ^ 2 := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη0
  rw [le_div_iff₀ hη2, mul_comm, sum_Icc_mul_one_sub_pow_eq]
  have hrem : 0 ≤ (n + 1 : ℝ) * (1 - η) ^ (n + 1) - (n : ℝ) * (1 - η) ^ (n + 2) := by
    have hfact :
        (n + 1 : ℝ) * (1 - η) ^ (n + 1) - (n : ℝ) * (1 - η) ^ (n + 2) =
          (1 - η) ^ (n + 1) * (1 + (n : ℝ) * η) := by ring
    rw [hfact]
    exact mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
  linarith

/-- Multi-scale partition sum bound: whenever
`(k : ℝ) * (1 - η) ^ j'` is at least `max (exp 1) (exp (-log (1 - η) / η^2))`,
`∑_{j=1}^{j'} k_eff * η * (1 - η)^j * log k / (2 * log (k * (1 - η)^j)) ≤ k_eff / 2`. -/
theorem sum_scalePartReal_le_half {k_eff η : ℝ} {k j' : ℕ}
    (hk_eff : 0 ≤ k_eff) (hη0 : 0 < η) (hη1 : η < 1 / 2) (hk : 1 ≤ k)
    (hB_e : Real.exp 1 ≤ (k : ℝ) * (1 - η) ^ j')
    (hB_η : Real.exp (-Real.log (1 - η) / η ^ 2) ≤ (k : ℝ) * (1 - η) ^ j') :
    ∑ j ∈ Finset.Icc 1 j',
        k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
          (2 * Real.log ((k : ℝ) * (1 - η) ^ j)) ≤
      k_eff / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1η_pos : 0 < 1 - η := by linarith
  have h1η_le : 1 - η ≤ 1 := by linarith
  have hη_le_one : η ≤ 1 := by linarith
  have hlog_1η_neg : Real.log (1 - η) ≤ 0 := Real.log_nonpos h1η_pos.le h1η_le
  have hlog_j'_ge_one : 1 ≤ Real.log ((k : ℝ) * (1 - η) ^ j') :=
    one_le_log_of_exp_one_le hB_e
  have hlog_j'_pos : 0 < Real.log ((k : ℝ) * (1 - η) ^ j') :=
    lt_of_lt_of_le zero_lt_one hlog_j'_ge_one
  have hlog_j'_η : -Real.log (1 - η) / η ^ 2 ≤ Real.log ((k : ℝ) * (1 - η) ^ j') := by
    have h := Real.log_le_log (Real.exp_pos _) hB_η
    rwa [Real.log_exp] at h
  have hratio_η2 :
      -Real.log (1 - η) / Real.log ((k : ℝ) * (1 - η) ^ j') ≤ η ^ 2 := by
    rw [div_le_iff₀ hlog_j'_pos]
    have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη0
    have := (div_le_iff₀ hη2_pos).mp hlog_j'_η
    linarith
  have hterm : ∀ j ∈ Finset.Icc 1 j',
      k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
          (2 * Real.log ((k : ℝ) * (1 - η) ^ j)) ≤
        (k_eff * η / 2) * (1 - η) ^ j +
          (k_eff * η ^ 3 / 2) * ((j : ℝ) * (1 - η) ^ j) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨_, hj_le⟩
    have hpow_ge : (1 - η) ^ j' ≤ (1 - η) ^ j := pow_le_pow_of_le_one h1η_pos.le h1η_le hj_le
    have hxj_ge : (k : ℝ) * (1 - η) ^ j' ≤ (k : ℝ) * (1 - η) ^ j :=
      mul_le_mul_of_nonneg_left hpow_ge hk_pos.le
    have hlog_j_ge : Real.log ((k : ℝ) * (1 - η) ^ j') ≤ Real.log ((k : ℝ) * (1 - η) ^ j) :=
      Real.log_le_log (mul_pos hk_pos (pow_pos h1η_pos j')) hxj_ge
    have hlog_j_pos : 0 < Real.log ((k : ℝ) * (1 - η) ^ j) :=
      lt_of_lt_of_le hlog_j'_pos hlog_j_ge
    have hlog_split :
        Real.log ((k : ℝ) * (1 - η) ^ j) = Real.log (k : ℝ) + (j : ℝ) * Real.log (1 - η) := by
      rw [Real.log_mul hk_pos.ne' (pow_pos h1η_pos j).ne', Real.log_pow]
    have hfrac_split :
        Real.log (k : ℝ) / Real.log ((k : ℝ) * (1 - η) ^ j) =
          1 + (j : ℝ) * (-Real.log (1 - η) / Real.log ((k : ℝ) * (1 - η) ^ j)) := by
      have := hlog_j_pos.ne'
      rw [eq_comm]
      field_simp
      linarith
    have hdiv_mono :
        -Real.log (1 - η) / Real.log ((k : ℝ) * (1 - η) ^ j) ≤
          -Real.log (1 - η) / Real.log ((k : ℝ) * (1 - η) ^ j') :=
      div_le_div_of_nonneg_left (by linarith) hlog_j'_pos hlog_j_ge
    have hfrac_le :
        Real.log (k : ℝ) / Real.log ((k : ℝ) * (1 - η) ^ j) ≤ 1 + (j : ℝ) * η ^ 2 := by
      rw [hfrac_split]
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith [mul_le_mul_of_nonneg_left (hdiv_mono.trans hratio_η2) hj_nn]
    have hrewrite :
        k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
            (2 * Real.log ((k : ℝ) * (1 - η) ^ j)) =
          (k_eff * η * (1 - η) ^ j / 2) *
            (Real.log (k : ℝ) / Real.log ((k : ℝ) * (1 - η) ^ j)) := by ring
    rw [hrewrite]
    have hcoeff_nn : 0 ≤ k_eff * η * (1 - η) ^ j / 2 := by positivity
    calc
      (k_eff * η * (1 - η) ^ j / 2) *
          (Real.log (k : ℝ) / Real.log ((k : ℝ) * (1 - η) ^ j))
          ≤ (k_eff * η * (1 - η) ^ j / 2) * (1 + (j : ℝ) * η ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac_le hcoeff_nn
      _ = (k_eff * η / 2) * (1 - η) ^ j +
            (k_eff * η ^ 3 / 2) * ((j : ℝ) * (1 - η) ^ j) := by ring
  calc
    ∑ j ∈ Finset.Icc 1 j',
        k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
          (2 * Real.log ((k : ℝ) * (1 - η) ^ j))
        ≤ ∑ j ∈ Finset.Icc 1 j',
            ((k_eff * η / 2) * (1 - η) ^ j +
              (k_eff * η ^ 3 / 2) * ((j : ℝ) * (1 - η) ^ j)) :=
      Finset.sum_le_sum hterm
    _ = (k_eff * η / 2) * (∑ j ∈ Finset.Icc 1 j', (1 - η) ^ j) +
          (k_eff * η ^ 3 / 2) * (∑ j ∈ Finset.Icc 1 j', (j : ℝ) * (1 - η) ^ j) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (k_eff * η / 2) * ((1 - η) / η) +
          (k_eff * η ^ 3 / 2) * ((1 - η) / η ^ 2) := by
      refine add_le_add
        (mul_le_mul_of_nonneg_left (sum_Icc_one_sub_pow_le hη0 hη_le_one j') (by positivity))
        (mul_le_mul_of_nonneg_left (sum_Icc_mul_one_sub_pow_le hη0 hη_le_one j') (by positivity))
    _ = k_eff * (1 - η) / 2 + k_eff * η * (1 - η) / 2 := by
      have := hη0.ne'
      field_simp
    _ ≤ k_eff * (1 - η) / 2 + k_eff * η / 2 := by nlinarith
    _ = k_eff / 2 := by ring

/-- Integer station count `s_j` assigned to scale `j` of the multi-scale partition:
`⌈k_eff / 2⌉₊` for `j = 0`, and `⌈k_eff * η * (1 - η)^j * log k / (2 * log (k * (1 - η)^j))⌉₊`
for `j ≥ 1`. -/
noncomputable def scalePartSize (k_eff : ℝ) (k : ℕ) (η : ℝ) (j : ℕ) : ℕ :=
  if j = 0 then ⌈k_eff / 2⌉₊
  else ⌈k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
    (2 * Real.log ((k : ℝ) * (1 - η) ^ j))⌉₊

theorem scalePartSize_def (k_eff : ℝ) (k : ℕ) (η : ℝ) (j : ℕ) :
    scalePartSize k_eff k η j =
      if j = 0 then ⌈k_eff / 2⌉₊
      else ⌈k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
        (2 * Real.log ((k : ℝ) * (1 - η) ^ j))⌉₊ := by rfl

@[simp, grind =]
theorem scalePartSize_zero (k_eff : ℝ) (k : ℕ) (η : ℝ) :
    scalePartSize k_eff k η 0 = ⌈k_eff / 2⌉₊ := by
  simp [scalePartSize]

/-- Formula for `scalePartSize` at positive scale index `j ≥ 1`. -/
theorem scalePartSize_of_pos (k_eff : ℝ) (k : ℕ) (η : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    scalePartSize k_eff k η j =
      ⌈k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
        (2 * Real.log ((k : ℝ) * (1 - η) ^ j))⌉₊ := by
  rw [scalePartSize_def, ite_eq_right_iff.mpr (by omega)]

/-- Integer ceiling station budget: with `η = ε / 6`, `k_eff = k * (1 - ε / 2)`, and
`m = ⌈k * η⌉₊`, the total number of stations `2 * m + s_0 + ∑_{j=1}^{j'} s_j` is at most `k`
once `k` exceeds an explicit threshold depending only on `ε`. -/
theorem two_mul_ceil_add_sum_scalePartSize_le {ε : ℝ} {k j' : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hk : 2 ≤ k)
    (hj'_ub : j' ≤ ⌈Real.log (k : ℝ) / (ε / 6)⌉₊ + 1)
    (hB_e : Real.exp 1 ≤ (k : ℝ) * (1 - ε / 6) ^ j')
    (hB_η : Real.exp (-Real.log (1 - ε / 6) / (ε / 6) ^ 2) ≤ (k : ℝ) * (1 - ε / 6) ^ j')
    (hk_large : (2 / (ε / 6)) * ((-1 - Real.log ((ε / 6) ^ 2 / 2)) / (ε / 6) + 5) ≤ (k : ℝ)) :
    let η : ℝ := ε / 6
    let k_eff : ℝ := (k : ℝ) * (1 - ε / 2)
    let m : ℕ := ⌈(k : ℝ) * η⌉₊
    2 * m + scalePartSize k_eff k η 0 +
      (∑ j ∈ Finset.Icc 1 j', scalePartSize k_eff k η j) ≤ k := by
  dsimp only
  let η : ℝ := ε / 6
  let k_eff : ℝ := (k : ℝ) * (1 - ε / 2)
  let m : ℕ := ⌈(k : ℝ) * η⌉₊
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 2 := by dsimp [η]; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_eff_nn : 0 ≤ k_eff := by dsimp [k_eff]; nlinarith
  have hm_le : (m : ℝ) ≤ (k : ℝ) * η + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hs0_le : (scalePartSize k_eff k η 0 : ℝ) ≤ k_eff / 2 + 1 := by
    rw [scalePartSize_zero]
    exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hsj_le : ∀ j ∈ Finset.Icc 1 j',
      (scalePartSize k_eff k η j : ℝ) ≤
        k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
          (2 * Real.log ((k : ℝ) * (1 - η) ^ j)) + 1 := by
    intro j hj
    rw [scalePartSize_of_pos k_eff k η (Finset.mem_Icc.mp hj).1]
    have hj_le : j ≤ j' := (Finset.mem_Icc.mp hj).2
    have hpow_ge : (1 - η) ^ j' ≤ (1 - η) ^ j :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hj_le
    have hlog_ge : 1 ≤ Real.log ((k : ℝ) * (1 - η) ^ j) :=
      one_le_log_of_exp_one_le (hB_e.trans (mul_le_mul_of_nonneg_left hpow_ge hk_pos.le))
    have hlog_k_nn : 0 ≤ Real.log (k : ℝ) :=
      le_of_lt (Real.log_pos (by exact_mod_cast hk))
    have hnn : 0 ≤ k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
        (2 * Real.log ((k : ℝ) * (1 - η) ^ j)) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk_eff_nn hη0.le)
        (pow_nonneg (by linarith) j)) hlog_k_nn) (by linarith)
    exact le_of_lt (Nat.ceil_lt_add_one hnn)
  have hsum_ceil :
      (∑ j ∈ Finset.Icc 1 j', (scalePartSize k_eff k η j : ℝ)) ≤ k_eff / 2 + (j' : ℝ) := by
    calc
      (∑ j ∈ Finset.Icc 1 j', (scalePartSize k_eff k η j : ℝ))
          ≤ ∑ j ∈ Finset.Icc 1 j',
              (k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
                (2 * Real.log ((k : ℝ) * (1 - η) ^ j)) + 1) :=
        Finset.sum_le_sum hsj_le
      _ = (∑ j ∈ Finset.Icc 1 j',
            k_eff * η * (1 - η) ^ j * Real.log (k : ℝ) /
              (2 * Real.log ((k : ℝ) * (1 - η) ^ j))) +
            ((Finset.Icc 1 j').card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ k_eff / 2 + (j' : ℝ) := by
        have hcard : ((Finset.Icc 1 j').card : ℝ) = (j' : ℝ) := by simp
        rw [hcard]
        linarith [sum_scalePartReal_le_half hk_eff_nn hη0 hη1 (by omega) hB_e hB_η]
  have hj'_real : (j' : ℝ) ≤ Real.log (k : ℝ) / η + 2 := by
    have hj1 : (j' : ℝ) ≤ (⌈Real.log (k : ℝ) / η⌉₊ : ℝ) + 1 := by exact_mod_cast hj'_ub
    have hlog_nn : 0 ≤ Real.log (k : ℝ) / η :=
      div_nonneg (le_of_lt (Real.log_pos (by exact_mod_cast hk))) hη0.le
    have hceil := le_of_lt (Nat.ceil_lt_add_one hlog_nn)
    linarith
  have hlog_bound : Real.log (k : ℝ) ≤ (η ^ 2 / 2) * (k : ℝ) - 1 - Real.log (η ^ 2 / 2) :=
    log_le_mul_add (by positivity) hk_pos
  have hj'_absorb : (j' : ℝ) + 3 ≤ (k : ℝ) * η := by
    have hdiv_log :
        Real.log (k : ℝ) / η ≤ (η / 2) * (k : ℝ) + (-1 - Real.log (η ^ 2 / 2)) / η := by
      rw [div_le_iff₀ hη0]
      have : ((η / 2) * (k : ℝ) + (-1 - Real.log (η ^ 2 / 2)) / η) * η =
          (η ^ 2 / 2) * (k : ℝ) - 1 - Real.log (η ^ 2 / 2) := by
        have := hη0.ne'; field_simp; ring
      linarith
    have hk_mul : (-1 - Real.log (η ^ 2 / 2)) / η + 5 ≤ (η / 2) * (k : ℝ) := by
      change (2 / η) * ((-1 - Real.log (η ^ 2 / 2)) / η + 5) ≤ (k : ℝ) at hk_large
      have hmul_pos := mul_le_mul_of_nonneg_left hk_large (show (0 : ℝ) ≤ η / 2 by positivity)
      have hcancel :
          (η / 2) * ((2 / η) * ((-1 - Real.log (η ^ 2 / 2)) / η + 5)) =
            (-1 - Real.log (η ^ 2 / 2)) / η + 5 := by
        have := hη0.ne'; field_simp
      linarith
    linarith
  have hk_eff_ident : 2 * ((k : ℝ) * η) + k_eff = (k : ℝ) * (1 - η) := by
    dsimp [k_eff, η]; ring
  have htotal_real :
      ((2 * m + scalePartSize k_eff k η 0 +
        ∑ j ∈ Finset.Icc 1 j', scalePartSize k_eff k η j : ℕ) : ℝ) ≤ (k : ℝ) := by
    push_cast
    linarith
  exact_mod_cast htotal_real

private lemma exists_finset_partition_sizes {α : Type*} [DecidableEq α] (U : Finset α)
    (n : ℕ) (sz : ℕ → ℕ) (hsum : (∑ j ∈ Finset.range n, sz j) ≤ U.card) :
    ∃ part : ℕ → Finset α,
      ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint part ∧
      (Finset.range (n + 1)).biUnion part = U ∧
      ∀ j < n, (part j).card = sz j := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ U, ?_, by simp, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    omega
  | succ n ih =>
    rw [Finset.sum_range_succ] at hsum
    rcases ih (Nat.le_of_add_right_le hsum) with ⟨part₀, hdisj₀, hbi₀, hcard₀⟩
    have htotal₀ : (∑ j ∈ Finset.range (n + 1), (part₀ j).card) = U.card := by
      rw [← Finset.card_biUnion hdisj₀, hbi₀]
    have hsum_card :
        (∑ j ∈ Finset.range n, (part₀ j).card) = ∑ j ∈ Finset.range n, sz j :=
      Finset.sum_congr rfl fun j hj ↦ hcard₀ j (Finset.mem_range.mp hj)
    rw [Finset.sum_range_succ, hsum_card] at htotal₀
    have hle_last : sz n ≤ (part₀ n).card := by omega
    rcases Finset.exists_subset_card_eq hle_last with ⟨A, hA_sub, hA_card⟩
    let part : ℕ → Finset α := fun j ↦
      if j < n then part₀ j else if j = n then A else part₀ n \ A
    have hpart_lt : ∀ j < n, part j = part₀ j := fun j hj ↦ by simp [part, hj]
    have hpart_n : part n = A := by simp [part]
    have hpart_sn : part (n + 1) = part₀ n \ A := by simp [part]
    have hsub_n : ∀ j ∈ Finset.range (n + 2),
        part j ⊆ part₀ (if j < n then j else n) := by
      intro j hj
      by_cases hlt : j < n
      · simp [part, hlt]
      · by_cases heq : j = n
        · subst heq; simp [part, hA_sub]
        · have hsn : j = n + 1 := by simp only [Finset.mem_range] at hj; omega
          subst hsn; simp [part, hlt]
    refine ⟨part, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      dsimp only [Function.onFun]
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_cases hi_lt : i < n
      · by_cases hj_lt : j < n
        · rw [hpart_lt i hi_lt, hpart_lt j hj_lt]
          exact hdisj₀ (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hij
        · have hsub_j : part j ⊆ part₀ n := by
            simpa [hj_lt] using hsub_n j (Finset.mem_range.mpr hj)
          rw [hpart_lt i hi_lt]
          exact Disjoint.mono_right hsub_j
            (hdisj₀ (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (by omega))
      · by_cases hj_lt : j < n
        · have hsub_i : part i ⊆ part₀ n := by
            simpa [hi_lt] using hsub_n i (Finset.mem_range.mpr hi)
          rw [hpart_lt j hj_lt]
          exact Disjoint.mono_left hsub_i
            (hdisj₀ (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (by omega))
        · rcases (show (i = n ∧ j = n + 1) ∨ (i = n + 1 ∧ j = n) by omega) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hpart_n, hpart_sn]; exact disjoint_sdiff_self_right
          · rw [hpart_sn, hpart_n]; exact disjoint_sdiff_self_left
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_range]
      rw [← hbi₀]
      simp only [Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, hx⟩
        by_cases hlt : j < n
        · exact ⟨j, by omega, hpart_lt j hlt ▸ hx⟩
        · refine ⟨n, by omega, ?_⟩
          have := hsub_n j (Finset.mem_range.mpr hj) hx
          simpa [hlt] using this
      · rintro ⟨j, hj, hx⟩
        by_cases hlt : j < n
        · exact ⟨j, by omega, (hpart_lt j hlt).symm ▸ hx⟩
        · have hjn : j = n := by omega
          subst hjn
          by_cases hxA : x ∈ A
          · exact ⟨j, by omega, hpart_n.symm ▸ hxA⟩
          · exact ⟨j + 1, by omega, hpart_sn.symm ▸ Finset.mem_sdiff.mpr ⟨hx, hxA⟩⟩
    · intro j hj
      by_cases hlt : j < n
      · rw [hpart_lt j hlt]; exact hcard₀ j hlt
      · have hjn : j = n := by omega
        rw [hjn, hpart_n, hA_card]

/-- Disjoint multi-scale partition of any station subset `U` of size `k - 2 * m` into
`S_0, S_1, ..., S_{j'}, S_{j'+1}` whenever `2 * m + s_0 + ∑_{j=1}^{j'} s_j ≤ k`. -/
theorem exists_disjoint_scale_partition {α : Type*} [DecidableEq α] {U : Finset α}
    {k m j' : ℕ} {k_eff η : ℝ}
    (hU : U.card = k - 2 * m)
    (hbudget : 2 * m + scalePartSize k_eff k η 0 +
      (∑ j ∈ Finset.Icc 1 j', scalePartSize k_eff k η j) ≤ k) :
    ∃ part : ℕ → Finset α,
      ((Finset.range (j' + 2) : Finset ℕ) : Set ℕ).PairwiseDisjoint part ∧
      (Finset.range (j' + 2)).biUnion part = U ∧
      ∀ j ≤ j', (part j).card = scalePartSize k_eff k η j := by
  have hrange_sum :
      (∑ j ∈ Finset.range (j' + 1), scalePartSize k_eff k η j) =
        scalePartSize k_eff k η 0 + ∑ j ∈ Finset.Icc 1 j', scalePartSize k_eff k η j := by
    have hsplit : Finset.range (j' + 1) = insert 0 (Finset.Icc 1 j') := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
  have hsum_le : (∑ j ∈ Finset.range (j' + 1), scalePartSize k_eff k η j) ≤ U.card := by
    rw [hrange_sum, hU]; omega
  rcases exists_finset_partition_sizes U (j' + 1) (scalePartSize k_eff k η) hsum_le with
    ⟨part, hdisj, hbi, hcard⟩
  exact ⟨part, hdisj, hbi, fun j hj ↦ hcard j (by omega)⟩

/-! ### Cutoff scale covering and telescoping load bound -/

/-- Exact telescoping identity `(1 - η)^j + ∑_{q=1}^{j-1} η * (1 - η)^(j - q) = 1 - η` for all
`j ≥ 1`. -/
theorem telescoping_eta_sum (η : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (1 - η) ^ j + (∑ q ∈ Finset.Ico 1 j, η * (1 - η) ^ (j - q)) = 1 - η := by
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hn1 : 1 ≤ n := hn_pos
      rw [Finset.sum_Ico_succ_top hn1]
      have hfactor :
          (∑ q ∈ Finset.Ico 1 n, η * (1 - η) ^ (n + 1 - q)) =
            (1 - η) * ∑ q ∈ Finset.Ico 1 n, η * (1 - η) ^ (n - q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq_lt : q < n := (Finset.mem_Ico.mp hq).2
        rw [show n + 1 - q = (n - q) + 1 by omega, pow_succ]
        ring
      rw [hfactor, Nat.add_sub_self_left, pow_one, pow_succ]
      have hrec := ih hn1
      linear_combination (1 - η) * hrec

private lemma discrete_antitone_cover (f : ℕ → ℕ) {j' : ℕ} (hj' : 1 ≤ j')
    (hanti : ∀ j, 1 ≤ j → j ≤ j' → f j ≤ f (j - 1)) :
    ∀ t' ∈ Finset.Icc (f j') (f 0),
      ∃ j ∈ Finset.Icc 1 j', t' ∈ Finset.Icc (f j) (f (j - 1)) := by
  induction j' with
  | zero => omega
  | succ n ih =>
    intro t' ht'
    rcases Finset.mem_Icc.mp ht' with ⟨ht'_lo, ht'_hi⟩
    by_cases hn : n = 0
    · subst hn
      exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Finset.mem_Icc.mpr ⟨ht'_lo, ht'_hi⟩⟩
    · by_cases hmid : t' ≤ f n
      · exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
          Finset.mem_Icc.mpr ⟨ht'_lo, by simpa using hmid⟩⟩
      · push Not at hmid
        rcases ih (by omega) (fun j hj1 hjn ↦ hanti j hj1 (by omega)) t'
          (Finset.mem_Icc.mpr ⟨by omega, ht'_hi⟩) with ⟨j, hj_mem, ht'_mem⟩
        exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj_mem).1,
          (Finset.mem_Icc.mp hj_mem).2.trans (Nat.le_succ n)⟩, ht'_mem⟩

/-- Existence and properties of the minimal cutoff scale `j' ≥ 1` with
`scaleWindow c k η j' ≤ m + 1`: once `k` exceeds an explicit threshold depending on `η`, `c`, and
any target lower bound `B ≥ exp 1`, `j'` satisfies `j' ≤ ⌈log k / η⌉₊ + 1`,
`(k : ℝ) * (1 - η)^j ≥ B` for all `j ≤ j'`, `scaleWindow c k η q > m + 1` for all `q < j'`, and
the intervals `Finset.Icc (scaleWindow c k η j) (scaleWindow c k η (j - 1))` (`1 ≤ j ≤ j'`) cover
`Finset.Icc (m + 1) (scaleWindow c k η 0)`. -/
theorem exists_cutoff_scale {η c B : ℝ} {k : ℕ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hc : 0 < c) (hB : Real.exp 1 ≤ B)
    (hk2 : 2 ≤ k)
    (hk_safe1 : Real.exp 1 / (1 - η) < (k : ℝ))
    (hk_safe2 : c * (Real.exp 1 / (1 - η)) ^ 2 ≤ (k : ℝ) * η)
    (hk_top : ⌈(k : ℝ) * η⌉₊ + 1 < scaleWindow c k η 0)
    (hk_B : c * B ^ 2 / (η * (1 - η) ^ 2) ≤ (k : ℝ)) :
    let m : ℕ := ⌈(k : ℝ) * η⌉₊
    ∃ j' : ℕ,
      1 ≤ j' ∧
      j' ≤ ⌈Real.log (k : ℝ) / η⌉₊ + 1 ∧
      (∀ j ≤ j', B ≤ (k : ℝ) * (1 - η) ^ j) ∧
      (∀ q < j', m + 1 < scaleWindow c k η q) ∧
      scaleWindow c k η j' ≤ m + 1 ∧
      (∀ t' ∈ Finset.Icc (m + 1) (scaleWindow c k η 0),
        ∃ j ∈ Finset.Icc 1 j',
          t' ∈ Finset.Icc (scaleWindow c k η j) (scaleWindow c k η (j - 1))) := by
  classical
  dsimp only
  let m : ℕ := ⌈(k : ℝ) * η⌉₊
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1η_pos : 0 < 1 - η := by linarith
  have h1η_le : 1 - η ≤ 1 := by linarith
  let J_ub : ℕ := ⌈Real.log (k : ℝ) / η⌉₊ + 1
  have hJ_ub_small : (k : ℝ) * (1 - η) ^ J_ub < 1 := by
    have hpow_exp : (1 - η) ^ J_ub ≤ Real.exp (-((J_ub : ℝ) * η)) := by
      calc
        (1 - η) ^ J_ub ≤ (Real.exp (-η)) ^ J_ub :=
          pow_le_pow_left₀ h1η_pos.le (by linarith [Real.add_one_le_exp (-η)]) J_ub
        _ = Real.exp (-((J_ub : ℝ) * η)) := by
          rw [← Real.exp_nat_mul]; ring_nf
    have hJ_gt : Real.log (k : ℝ) < (J_ub : ℝ) * η := by
      have hceil_ge : Real.log (k : ℝ) / η ≤ (⌈Real.log (k : ℝ) / η⌉₊ : ℝ) := Nat.le_ceil _
      have hJ_cast : (J_ub : ℝ) = (⌈Real.log (k : ℝ) / η⌉₊ : ℝ) + 1 := by
        dsimp [J_ub]; push_cast; ring
      have := (div_le_iff₀ hη0).mp hceil_ge
      nlinarith
    have hexp_lt : Real.exp (-((J_ub : ℝ) * η)) < (k : ℝ)⁻¹ := by
      have hinv : (k : ℝ)⁻¹ = Real.exp (-Real.log (k : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log hk_pos]
      rw [hinv]
      exact Real.exp_lt_exp.mpr (by linarith)
    calc
      (k : ℝ) * (1 - η) ^ J_ub ≤ (k : ℝ) * Real.exp (-((J_ub : ℝ) * η)) :=
        mul_le_mul_of_nonneg_left hpow_exp hk_pos.le
      _ < (k : ℝ) * (k : ℝ)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hk_pos
      _ = 1 := mul_inv_cancel₀ hk_pos.ne'
  have h1_lt_e_div : 1 < Real.exp 1 / (1 - η) := by
    rw [one_lt_div h1η_pos]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hex_safe : ∃ j : ℕ, 1 ≤ j ∧ (k : ℝ) * (1 - η) ^ j ≤ Real.exp 1 / (1 - η) :=
    ⟨J_ub, by dsimp [J_ub]; omega, by linarith⟩
  let j_safe : ℕ := Nat.find hex_safe
  have hj_safe_spec := Nat.find_spec hex_safe
  have hj_safe_le_J : j_safe ≤ J_ub :=
    Nat.find_min' hex_safe ⟨by dsimp [J_ub]; omega, by linarith⟩
  have hprev_safe : Real.exp 1 / (1 - η) < (k : ℝ) * (1 - η) ^ (j_safe - 1) := by
    by_cases h1 : j_safe = 1
    · simpa [h1] using hk_safe1
    · have hlt : j_safe - 1 < j_safe := by omega
      have hnot := Nat.find_min hex_safe hlt
      push Not at hnot
      exact hnot (by omega)
  have hxj_safe_gt_e : Real.exp 1 < (k : ℝ) * (1 - η) ^ j_safe := by
    have hpow_step : (k : ℝ) * (1 - η) ^ j_safe =
        (1 - η) * ((k : ℝ) * (1 - η) ^ (j_safe - 1)) := by
      conv_lhs => rw [show j_safe = (j_safe - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow_step]
    have hmul := mul_lt_mul_of_pos_left hprev_safe h1η_pos
    have hcancel : (1 - η) * (Real.exp 1 / (1 - η)) = Real.exp 1 :=
      mul_div_cancel₀ _ h1η_pos.ne'
    linarith
  have hx_gt_e : ∀ j ≤ j_safe, Real.exp 1 < (k : ℝ) * (1 - η) ^ j := by
    intro j hj
    exact lt_of_lt_of_le hxj_safe_gt_e
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1η_pos.le h1η_le hj) hk_pos.le)
  have hsw_safe : scaleWindow c k η j_safe ≤ m + 1 := by
    have hlog_gt : 1 < Real.log ((k : ℝ) * (1 - η) ^ j_safe) :=
      one_lt_log_of_exp_one_lt hxj_safe_gt_e
    have hreal_le : scaleWindowReal c k η j_safe ≤ (k : ℝ) * η := by
      rw [scaleWindowReal_def]
      have hnum : c * (k : ℝ) ^ 2 * (1 - η) ^ (2 * j_safe) =
          c * ((k : ℝ) * (1 - η) ^ j_safe) ^ 2 := by ring
      rw [hnum]
      calc
        c * ((k : ℝ) * (1 - η) ^ j_safe) ^ 2 / Real.log ((k : ℝ) * (1 - η) ^ j_safe)
            ≤ c * ((k : ℝ) * (1 - η) ^ j_safe) ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hlog_gt.le
        _ = c * ((k : ℝ) * (1 - η) ^ j_safe) ^ 2 := div_one _
        _ ≤ c * (Real.exp 1 / (1 - η)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          exact pow_le_pow_left₀ (by positivity) hj_safe_spec.2 2
        _ ≤ (k : ℝ) * η := hk_safe2
    have hfl : scaleWindow c k η j_safe ≤ m := by
      rw [scaleWindow_def]
      exact (Nat.floor_mono hreal_le).trans (Nat.floor_le_ceil _)
    omega
  have hex_j' : ∃ j : ℕ, 1 ≤ j ∧ scaleWindow c k η j ≤ m + 1 :=
    ⟨j_safe, hj_safe_spec.1, hsw_safe⟩
  let j' : ℕ := Nat.find hex_j'
  have hj'_spec := Nat.find_spec hex_j'
  have hj'_le_safe : j' ≤ j_safe := Nat.find_min' hex_j' ⟨hj_safe_spec.1, hsw_safe⟩
  have hj'_gt : ∀ q < j', m + 1 < scaleWindow c k η q := by
    intro q hq
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · exact hk_top
    · have hnot := Nat.find_min hex_j' hq
      push Not at hnot
      exact hnot hq_pos
  have hx_B : ∀ j ≤ j', B ≤ (k : ℝ) * (1 - η) ^ j := by
    have hjm1_gt : m + 1 < scaleWindow c k η (j' - 1) := hj'_gt (j' - 1) (by omega)
    have hlog_jm1 : 1 < Real.log ((k : ℝ) * (1 - η) ^ (j' - 1)) :=
      one_lt_log_of_exp_one_lt (hx_gt_e (j' - 1) (by omega))
    have hreal_gt : (k : ℝ) * η < scaleWindowReal c k η (j' - 1) := by
      have hm_ge : (k : ℝ) * η ≤ (m : ℝ) := Nat.le_ceil _
      have hfl_le : (scaleWindow c k η (j' - 1) : ℝ) ≤ scaleWindowReal c k η (j' - 1) := by
        rw [scaleWindow_def]
        refine Nat.floor_le ?_
        rw [scaleWindowReal_def]
        exact div_nonneg (by positivity) (by linarith)
      have hlt_nat : (m : ℝ) + 1 < (scaleWindow c k η (j' - 1) : ℝ) := by exact_mod_cast hjm1_gt
      linarith
    have hsq_jm1 : (k : ℝ) * η < c * ((k : ℝ) * (1 - η) ^ (j' - 1)) ^ 2 := by
      rw [scaleWindowReal_def] at hreal_gt
      have hnum : c * (k : ℝ) ^ 2 * (1 - η) ^ (2 * (j' - 1)) =
          c * ((k : ℝ) * (1 - η) ^ (j' - 1)) ^ 2 := by ring
      rw [hnum] at hreal_gt
      have hle1 :
          c * ((k : ℝ) * (1 - η) ^ (j' - 1)) ^ 2 / Real.log ((k : ℝ) * (1 - η) ^ (j' - 1)) ≤
            c * ((k : ℝ) * (1 - η) ^ (j' - 1)) ^ 2 / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hlog_jm1.le
      linarith
    have hB_sq : B ^ 2 ≤ ((k : ℝ) * (1 - η) ^ j') ^ 2 := by
      have hstep : (k : ℝ) * (1 - η) ^ j' =
          (1 - η) * ((k : ℝ) * (1 - η) ^ (j' - 1)) := by
        conv_lhs => rw [show j' = (j' - 1) + 1 by omega, pow_succ]
        ring
      rw [hstep]
      have h1 : c * B ^ 2 ≤ (k : ℝ) * η * (1 - η) ^ 2 := by
        have hden : 0 < η * (1 - η) ^ 2 := by positivity
        have := (div_le_iff₀ hden).mp hk_B
        linarith
      have h2 : (k : ℝ) * η * (1 - η) ^ 2 ≤
          c * ((1 - η) * ((k : ℝ) * (1 - η) ^ (j' - 1))) ^ 2 := by
        have : c * ((1 - η) * ((k : ℝ) * (1 - η) ^ (j' - 1))) ^ 2 =
            (c * ((k : ℝ) * (1 - η) ^ (j' - 1)) ^ 2) * (1 - η) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hsq_jm1.le (sq_nonneg _)
      exact le_of_mul_le_mul_left (h1.trans h2) hc
    have hB_pos : 0 ≤ B := le_trans (Real.exp_pos 1).le hB
    have hxj'_pos : 0 ≤ (k : ℝ) * (1 - η) ^ j' := by positivity
    have hB_j' : B ≤ (k : ℝ) * (1 - η) ^ j' := by nlinarith
    intro j hj
    exact hB_j'.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1η_pos.le h1η_le hj) hk_pos.le)
  have hanti : ∀ j, 1 ≤ j → j ≤ j' → scaleWindow c k η j ≤ scaleWindow c k η (j - 1) := by
    intro j hj1 hjj'
    rw [scaleWindow_def, scaleWindow_def]
    refine Nat.floor_mono ?_
    rw [scaleWindowReal_def, scaleWindowReal_def]
    have hrewrite : ∀ r : ℕ,
        c * (k : ℝ) ^ 2 * (1 - η) ^ (2 * r) / Real.log ((k : ℝ) * (1 - η) ^ r) =
          c * (((k : ℝ) * (1 - η) ^ r) ^ 2 / Real.log ((k : ℝ) * (1 - η) ^ r)) := by
      intro r; ring
    rw [hrewrite j, hrewrite (j - 1)]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine sq_div_log_mono (le_of_lt (hx_gt_e j (hjj'.trans hj'_le_safe))) ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h1η_pos.le h1η_le (by omega)) hk_pos.le
  refine ⟨j', hj'_spec.1, hj'_le_safe.trans hj_safe_le_J, hx_B, hj'_gt, hj'_spec.2, ?_⟩
  intro t' ht'
  rcases Finset.mem_Icc.mp ht' with ⟨ht'_lo, ht'_hi⟩
  exact discrete_antitone_cover (scaleWindow c k η) hj'_spec.1 hanti t'
    (Finset.mem_Icc.mpr ⟨hj'_spec.2.trans ht'_lo, ht'_hi⟩)

/-- Single-round telescoping probability sum lower bound: under the
multi-scale partition `part` with `W_max u = scaleWindow c k η q` on `u ∈ part q`, in every round
`t' ∈ Finset.Icc (m + 1) (scaleWindow c k η 0)` the sum of uniform wake-up transmission
probabilities across `U_rand = (Finset.range (j' + 1)).biUnion part` is at least
`(2 + η) * log k`. -/
theorem sum_uniformWakeupTxProb_ge_two_add_eta_mul_log {N k κ₀ j' : ℕ} {ε : ℝ}
    {S : Schedule N} {part : ℕ → Finset (Fin N)}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hk2 : 2 ≤ k) (hkN : k ≤ N)
    (hj'1 : 1 ≤ j')
    (hx_B : ∀ j ≤ j',
      max (max (Real.exp 1 + 1) ((κ₀ : ℝ) + 2)) (1 / (ε / 6)) ≤
        (k : ℝ) * (1 - ε / 6) ^ j)
    (hq_gt : ∀ q < j',
      ⌈(k : ℝ) * (ε / 6)⌉₊ + 1 < scaleWindow ((1 - 2 * ε) / (4 + 2 * ε)) k (ε / 6) q)
    (hcover : ∀ t' ∈ Finset.Icc (⌈(k : ℝ) * (ε / 6)⌉₊ + 1)
        (scaleWindow ((1 - 2 * ε) / (4 + 2 * ε)) k (ε / 6) 0),
      ∃ j ∈ Finset.Icc 1 j',
        t' ∈ Finset.Icc (scaleWindow ((1 - 2 * ε) / (4 + 2 * ε)) k (ε / 6) j)
          (scaleWindow ((1 - 2 * ε) / (4 + 2 * ε)) k (ε / 6) (j - 1)))
    (hdisj : ((Finset.range (j' + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint part)
    (hcard : ∀ q ≤ j', (part q).card = scalePartSize ((k : ℝ) * (1 - ε / 2)) k (ε / 6) q)
    (hCR : ∀ κ, κ₀ < κ → κ < k →
      IsContentionResolutionAck S κ
        ⌊((1 - 2 * ε) / (4 + 2 * ε)) * (κ : ℝ) ^ 2 / Real.log (κ : ℝ)⌋₊) :
    let η : ℝ := ε / 6
    let c : ℝ := (1 - 2 * ε) / (4 + 2 * ε)
    let m : ℕ := ⌈(k : ℝ) * η⌉₊
    let U_rand : Finset (Fin N) := (Finset.range (j' + 1)).biUnion part
    let W_max : Fin N → ℕ := fun u ↦
      ∑ q ∈ Finset.range (j' + 1), if u ∈ part q then scaleWindow c k η q else 0
    ∀ t' ∈ Finset.Icc (m + 1) (scaleWindow c k η 0),
      (2 + η) * Real.log (k : ℝ) ≤ ∑ u ∈ U_rand, uniformWakeupTxProb S u (W_max u) t' := by
  dsimp only
  let η : ℝ := ε / 6
  let c : ℝ := (1 - 2 * ε) / (4 + 2 * ε)
  let k_eff : ℝ := (k : ℝ) * (1 - ε / 2)
  let m : ℕ := ⌈(k : ℝ) * η⌉₊
  let U_rand : Finset (Fin N) := (Finset.range (j' + 1)).biUnion part
  let W_max : Fin N → ℕ := fun u ↦
    ∑ q ∈ Finset.range (j' + 1), if u ∈ part q then scaleWindow c k η q else 0
  have hη0 : 0 < η := by positivity
  have h1η_pos : 0 < 1 - η := by dsimp [η]; linarith
  have h1η_le : 1 - η ≤ 1 := by dsimp [η]; linarith
  have hc_pos : 0 < c := by dsimp [c]; exact div_pos (by linarith) (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_k_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk2)
  have hW_eq : ∀ q ≤ j', ∀ u ∈ part q, W_max u = scaleWindow c k η q := by
    intro q hq u hu
    dsimp [W_max]
    rw [Finset.sum_eq_single q]
    · simp [hu]
    · intro q' hq' hne
      have hdis : Disjoint (part q) (part q') :=
        hdisj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (Finset.mem_coe.mpr hq') hne.symm
      have hu_not : u ∉ part q' := Finset.disjoint_left.mp hdis hu
      simp [hu_not]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  intro t' ht'
  rcases hcover t' ht' with ⟨j, hj_mem, ht'_j⟩
  rcases Finset.mem_Icc.mp hj_mem with ⟨hj1, hjj'⟩
  rcases Finset.mem_Icc.mp ht'_j with ⟨ht'_lo, ht'_hi⟩
  have hx_j_B := hx_B j hjj'
  have hx_j_e1 : Real.exp 1 + 1 ≤ (k : ℝ) * (1 - η) ^ j :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hx_j_B)
  have hx_j_κ0 : (κ₀ : ℝ) + 2 ≤ (k : ℝ) * (1 - η) ^ j :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hx_j_B)
  have hx_j_invη : 1 / η ≤ (k : ℝ) * (1 - η) ^ j :=
    (le_max_right _ _).trans hx_j_B
  let κ_j : ℕ := ⌊(1 - η) ^ j * (k : ℝ)⌋₊
  have hκ_j_gt_real : (1 - η) ^ j * (k : ℝ) - 1 < (κ_j : ℝ) :=
    Nat.sub_one_lt_floor _
  have hκ_j_le_real : (κ_j : ℝ) ≤ (1 - η) ^ j * (k : ℝ) :=
    Nat.floor_le (by positivity)
  have hκ_j_gt_κ0 : κ₀ < κ_j := by
    have : (κ₀ : ℝ) + 1 < (κ_j : ℝ) := by linarith
    exact_mod_cast (show (κ₀ : ℝ) < (κ_j : ℝ) by linarith)
  have hκ_j_lt_k : κ_j < k := by
    have hpow_lt : (1 - η) ^ j < 1 :=
      (pow_le_pow_of_le_one h1η_pos.le h1η_le hj1).trans_lt (by rw [pow_one]; linarith)
    have hlt : (1 - η) ^ j * (k : ℝ) < (k : ℝ) :=
      (mul_lt_mul_of_pos_right hpow_lt hk_pos).trans_eq (one_mul _)
    exact (Nat.floor_lt (by positivity)).mpr hlt
  have hκ_j_ge_e : Real.exp 1 ≤ (κ_j : ℝ) := by linarith
  let a : ℝ := (κ_j : ℝ) / (k : ℝ)
  have ha_nn : 0 ≤ a := by positivity
  have ha_mul_k : a * (k : ℝ) = (κ_j : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
  have ha_ceil : ⌈a * (k : ℝ)⌉₊ = κ_j := by rw [ha_mul_k, Nat.ceil_natCast]
  have ha_ge : (1 - η) * (1 - η) ^ j ≤ a := by
    dsimp [a]
    rw [le_div_iff₀ hk_pos]
    have h1 : 1 ≤ η * ((k : ℝ) * (1 - η) ^ j) := by
      have := (div_le_iff₀ hη0).mp hx_j_invη
      linarith
    nlinarith
  have hCR_Lj : IsContentionResolutionAck S ⌈a * (k : ℝ)⌉₊ (scaleWindow c k η j) := by
    rw [ha_ceil, isContentionResolutionAck_iff]
    have hCR0 := (isContentionResolutionAck_iff S κ_j _).mp (hCR κ_j hκ_j_gt_κ0 hκ_j_lt_k)
    have hL_le : ⌊c * (κ_j : ℝ) ^ 2 / Real.log (κ_j : ℝ)⌋₊ ≤ scaleWindow c k η j := by
      rw [scaleWindow_def, scaleWindowReal_def]
      refine Nat.floor_mono ?_
      have hrew1 : c * (κ_j : ℝ) ^ 2 / Real.log (κ_j : ℝ) =
          c * ((κ_j : ℝ) ^ 2 / Real.log (κ_j : ℝ)) := by ring
      have hrew2 : c * (k : ℝ) ^ 2 * (1 - η) ^ (2 * j) / Real.log ((k : ℝ) * (1 - η) ^ j) =
          c * (((k : ℝ) * (1 - η) ^ j) ^ 2 / Real.log ((k : ℝ) * (1 - η) ^ j)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left
        (sq_div_log_mono hκ_j_ge_e (by linarith)) hc_pos.le
    exact fun W hW ↦ resolvesWithinAck_mono hL_le (hCR0 W hW)
  have hanti_q : ∀ q ≤ j - 1, scaleWindow c k η (j - 1) ≤ scaleWindow c k η q := by
    intro q hq
    rw [scaleWindow_def, scaleWindow_def]
    refine Nat.floor_mono ?_
    rw [scaleWindowReal_def, scaleWindowReal_def]
    have hrew : ∀ r : ℕ,
        c * (k : ℝ) ^ 2 * (1 - η) ^ (2 * r) / Real.log ((k : ℝ) * (1 - η) ^ r) =
          c * (((k : ℝ) * (1 - η) ^ r) ^ 2 / Real.log ((k : ℝ) * (1 - η) ^ r)) := fun r ↦ by ring
    rw [hrew (j - 1), hrew q]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    have hx_jm1 : Real.exp 1 ≤ (k : ℝ) * (1 - η) ^ (j - 1) := by
      have := hx_B (j - 1) (by omega)
      have h1 : Real.exp 1 + 1 ≤ (k : ℝ) * (1 - η) ^ (j - 1) :=
        (le_max_left _ _).trans ((le_max_left _ _).trans this)
      linarith
    exact sq_div_log_mono hx_jm1
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1η_pos.le h1η_le hq) hk_pos.le)
  have hsum_part : ∀ q < j,
      a * ((part q).card : ℝ) * Real.log ((1 - η) ^ q * (k : ℝ)) /
          (c * (k : ℝ) * ((1 - η) ^ q) ^ 2) ≤
        ∑ u ∈ part q, uniformWakeupTxProb S u (W_max u) t' := by
    intro q hq
    have hq_le_j' : q ≤ j' := by omega
    have hrew_W : ∑ u ∈ part q, uniformWakeupTxProb S u (W_max u) t' =
        ∑ u ∈ part q, uniformWakeupTxProb S u (scaleWindow c k η q) t' :=
      Finset.sum_congr rfl fun u hu ↦ by rw [hW_eq q hq_le_j' u hu]
    rw [hrew_W]
    have hx_q_e : Real.exp 1 + 1 ≤ (k : ℝ) * (1 - η) ^ q :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (hx_B q hq_le_j'))
    have hlog_kq : 0 < Real.log ((k : ℝ) * (1 - η) ^ q) :=
      Real.log_pos (by linarith [Real.exp_pos 1, Real.add_one_le_exp (1 : ℝ)])
    have hlog_bq : 0 < Real.log ((1 - η) ^ q * (k : ℝ)) := by rwa [mul_comm]
    have hLq_pos : 0 < scaleWindow c k η q := by
      have hgt : m + 1 < scaleWindow c k η q := hq_gt q (lt_of_lt_of_le hq hjj')
      omega
    have hLq_le : (scaleWindow c k η q : ℝ) ≤
        c * (k : ℝ) ^ 2 * ((1 - η) ^ q) ^ 2 / Real.log ((1 - η) ^ q * (k : ℝ)) := by
      have h1 : (scaleWindow c k η q : ℝ) ≤ scaleWindowReal c k η q := by
        rw [scaleWindow_def]
        refine Nat.floor_le ?_
        rw [scaleWindowReal_def]
        exact div_nonneg (by positivity) hlog_kq.le
      have h2 : scaleWindowReal c k η q =
          c * (k : ℝ) ^ 2 * ((1 - η) ^ q) ^ 2 / Real.log ((1 - η) ^ q * (k : ℝ)) := by
        rw [scaleWindowReal_def, mul_comm ((1 - η) ^ q)]
        ring
      linarith
    have haN : ⌈a * (k : ℝ)⌉₊ ≤ N := by rw [ha_ceil]; exact hκ_j_lt_k.le.trans hkN
    have ht'_in : t' ∈ Finset.Icc (scaleWindow c k η j) (scaleWindow c k η q) :=
      Finset.mem_Icc.mpr ⟨ht'_lo, ht'_hi.trans (hanti_q q (by omega))⟩
    exact sum_uniformWakeup_prob_ge_of_isContentionResolutionAck ha_nn (pow_pos h1η_pos q)
      hc_pos hk_pos hlog_bq hLq_pos hLq_le haN hCR_Lj ht'_in
  have hpart0_ge :
      (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) * (1 - η) ^ j ≤
        ∑ u ∈ part 0, uniformWakeupTxProb S u (W_max u) t' := by
    have h0 := hsum_part 0 (by omega)
    simp only [pow_zero, one_mul, one_pow, mul_one] at h0
    have hs0_ge : k_eff / 2 ≤ ((part 0).card : ℝ) := by
      rw [hcard 0 (by omega), scalePartSize_zero]
      exact Nat.le_ceil _
    have hcoeff :
        (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) * (1 - η) ^ j ≤
          a * ((part 0).card : ℝ) * Real.log (k : ℝ) / (c * (k : ℝ)) := by
      have hk_eff_nn : 0 ≤ k_eff := by dsimp [k_eff]; nlinarith
      have hmul : ((1 - η) * (1 - η) ^ j) * (k_eff / 2) ≤ a * ((part 0).card : ℝ) :=
        mul_le_mul ha_ge hs0_ge (by positivity) ha_nn
      have hrew : (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) * (1 - η) ^ j =
          (((1 - η) * (1 - η) ^ j) * (k_eff / 2)) * Real.log (k : ℝ) / (c * (k : ℝ)) := by
        field_simp
      rw [hrew]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmul hlog_k_pos.le) (by positivity)
    exact hcoeff.trans h0
  have hpartq_ge : ∀ q ∈ Finset.Ico 1 j,
      (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) *
          (η * (1 - η) ^ (j - q)) ≤
        ∑ u ∈ part q, uniformWakeupTxProb S u (W_max u) t' := by
    intro q hq
    rcases Finset.mem_Ico.mp hq with ⟨hq1, hqj⟩
    have hq_base := hsum_part q hqj
    rw [mul_comm ((1 - η) ^ q) (k : ℝ)] at hq_base
    have hx_q_e : Real.exp 1 + 1 ≤ (k : ℝ) * (1 - η) ^ q :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (hx_B q (by omega)))
    have hlog_q_pos : 0 < Real.log ((k : ℝ) * (1 - η) ^ q) :=
      Real.log_pos (by linarith [Real.exp_pos 1, Real.add_one_le_exp (1 : ℝ)])
    have hsq_ge :
        k_eff * η * (1 - η) ^ q * Real.log (k : ℝ) /
            (2 * Real.log ((k : ℝ) * (1 - η) ^ q)) ≤
          ((part q).card : ℝ) := by
      rw [hcard q (by omega), scalePartSize_of_pos k_eff k η hq1]
      exact Nat.le_ceil _
    have hk_eff_nn : 0 ≤ k_eff := by dsimp [k_eff]; nlinarith
    have hmul :
        ((1 - η) * (1 - η) ^ j) *
            (k_eff * η * (1 - η) ^ q * Real.log (k : ℝ) /
              (2 * Real.log ((k : ℝ) * (1 - η) ^ q))) ≤
          a * ((part q).card : ℝ) :=
      mul_le_mul ha_ge hsq_ge (by positivity) ha_nn
    have hpow_sub : (1 - η) ^ j * (1 - η) ^ q / ((1 - η) ^ q) ^ 2 = (1 - η) ^ (j - q) := by
      have hsplit : j = (j - q) + q := by omega
      conv_lhs => rw [hsplit, pow_add]
      have hne : (1 - η) ^ q ≠ 0 := (pow_pos h1η_pos q).ne'
      field_simp
    have halg :
        (((1 - η) * (1 - η) ^ j) *
            (k_eff * η * (1 - η) ^ q * Real.log (k : ℝ) /
              (2 * Real.log ((k : ℝ) * (1 - η) ^ q)))) *
          Real.log ((k : ℝ) * (1 - η) ^ q) / (c * (k : ℝ) * ((1 - η) ^ q) ^ 2) =
        (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) *
          (η * (1 - η) ^ (j - q)) := by
      have hlog_ne := hlog_q_pos.ne'
      have hpow_ne : (1 - η) ^ q ≠ 0 := (pow_pos h1η_pos q).ne'
      have hc_ne := hc_pos.ne'
      have hk_ne := hk_pos.ne'
      calc
        (((1 - η) * (1 - η) ^ j) *
            (k_eff * η * (1 - η) ^ q * Real.log (k : ℝ) /
              (2 * Real.log ((k : ℝ) * (1 - η) ^ q)))) *
          Real.log ((k : ℝ) * (1 - η) ^ q) / (c * (k : ℝ) * ((1 - η) ^ q) ^ 2)
            = (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) * η *
                ((1 - η) ^ j * (1 - η) ^ q / ((1 - η) ^ q) ^ 2) := by
          field_simp
          rw [mul_comm ((1 - η) ^ q) (k : ℝ), mul_div_cancel_right₀ _ hlog_ne]
        _ = (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) *
              (η * (1 - η) ^ (j - q)) := by
          rw [hpow_sub]; ring
    rw [← halg]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmul hlog_q_pos.le) (by positivity)).trans hq_base
  have hbi_eq :
      ∑ u ∈ U_rand, uniformWakeupTxProb S u (W_max u) t' =
        ∑ q ∈ Finset.range (j' + 1), ∑ u ∈ part q, uniformWakeupTxProb S u (W_max u) t' :=
    Finset.sum_biUnion hdisj
  have hdrop :
      (∑ q ∈ Finset.range j, ∑ u ∈ part q, uniformWakeupTxProb S u (W_max u) t') ≤
        ∑ q ∈ Finset.range (j' + 1), ∑ u ∈ part q, uniformWakeupTxProb S u (W_max u) t' :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega))
      (fun q _ _ ↦ Finset.sum_nonneg fun u _ ↦ uniformWakeupTxProb_nonneg S u (W_max u) t')
  have hsplit_j : Finset.range j = insert 0 (Finset.Ico 1 j) := by
    ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  calc
    (2 + η) * Real.log (k : ℝ)
        ≤ (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) ^ 2 :=
      reparam_sigma_sq_bound_ge_target hε0 hε1 hk2
    _ = (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) *
          ((1 - η) ^ j + ∑ q ∈ Finset.Ico 1 j, η * (1 - η) ^ (j - q)) := by
      rw [telescoping_eta_sum η hj1]; ring
    _ = (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) * (1 - η) ^ j +
          ∑ q ∈ Finset.Ico 1 j,
            (k_eff * Real.log (k : ℝ) / (2 * c * (k : ℝ))) * (1 - η) *
              (η * (1 - η) ^ (j - q)) := by
      rw [mul_add, Finset.mul_sum]
    _ ≤ (∑ u ∈ part 0, uniformWakeupTxProb S u (W_max u) t') +
          ∑ q ∈ Finset.Ico 1 j, ∑ u ∈ part q, uniformWakeupTxProb S u (W_max u) t' :=
      add_le_add hpart0_ge (Finset.sum_le_sum hpartq_ge)
    _ = ∑ q ∈ Finset.range j, ∑ u ∈ part q, uniformWakeupTxProb S u (W_max u) t' := by
      rw [hsplit_j, Finset.sum_insert (by simp)]
    _ ≤ ∑ u ∈ U_rand, uniformWakeupTxProb S u (W_max u) t' := by
      rwa [hbi_eq]

end Papers.arxiv_2209_13423
end
