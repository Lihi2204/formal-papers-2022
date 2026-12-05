module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2212_02260.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Bochner.Herglotz
import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# CRR Chain Sequences and OPUC Measure Realization

This module develops the chain-sequence parameters and general unit-circle OPUC realization
machinery used for Theorem 3.4 of Ribeiro, Sri Ranga, and Lun (`arXiv:2212.02260v1`, Section 3):

1. **Minimal and maximal parameter sequences**: `crrMinParam` ($m_n^{(\lambda)}$) and
   `crrMaxParam` ($M_n^{(\lambda; k)}$) for the shifted positive chain sequence
   $\{d_{k+n}^{(\lambda)}\}_{n \ge 2}$, with minimality/maximality proofs and Chihara series
   divergence `tendsto_sum_prod_crrMaxParam_div_one`.
2. **Bernstein–Szegő approximation and Favard/Verblunsky realization**: given any coefficient
   sequence $a : \mathbb{N} \to \mathbb{C}$ with $\|a_n\| < 1$, construction of `szegoPhi`,
   `bernsteinSzegoMeasure`, Prokhorov weak limit `exists_opucMeasure_of_norm_lt_one`, and
   Pontryagin-uniqueness `measure_eq_of_verblunskyAlpha_eq`.

## Main declarations

* `crrMinParam`, `crrMinParam_chain`, `crrMinParam_le_of_chain`.
* `crrMaxParam`, `crrMaxParam_succ_of_le_half`, `crrMaxParam_succ_of_half_lt`,
  `crrMaxParam_zero_eq_crrMinParam`, `crrMaxParam_pos`, `crrMaxParam_lt_one`,
  `crrMaxParam_chain`, `tendsto_sum_prod_crrMaxParam_div`, `tendsto_sum_prod_crrMaxParam_div_one`,
  `le_crrMaxParam_of_chain`.
* `szegoPhi`, `szegoPhi_monic`, `degree_szegoPhi`, `szegoRho`, `bernsteinSzegoDensity`,
  `bernsteinSzegoMeasure`, `bernsteinSzegoMeasure_finite_and_infinite_support`,
  `bernsteinSzegoMeasure_opuc_properties`, `exists_opucMeasure_of_norm_lt_one`,
  `measure_eq_of_verblunskyAlpha_eq`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v1`):
  - Section 3, Eqs. (3.5)–(3.6) and
    display L581–586: `crrMinParam`, `crrMaxParam`, `crrMinParam_le_of_chain`,
    `le_crrMaxParam_of_chain`.
  - Section 3, Theorem 3.4 preliminaries: `exists_opucMeasure_of_norm_lt_one`,
    `measure_eq_of_verblunskyAlpha_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Filter Finset MeasureTheory Metric Polynomial
open scoped BoundedContinuousFunction ComplexConjugate ENNReal Nat Topology

/-! ### 1. Minimal and Maximal Chain Parameter Sequences -/

section ChainSequences

private lemma hlam_of_hk {k : ℕ} {lam : ℝ} (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) :
    0 < lam := by rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

/-- Minimal parameter sequence $m_n^{(\lambda)} = \frac{1}{2}\frac{n - 1}{\lambda + n - 1}$ for
$n \ge 1$ of the positive chain sequence $\{d_n^{(\lambda)}\}_{n \ge 2}$. -/
@[expose] def crrMinParam (lam : ℝ) (n : ℕ) : ℝ := ((n : ℝ) - 1) / (2 * (lam + (n : ℝ) - 1))

theorem crrMinParam_def (lam : ℝ) (n : ℕ) :
    crrMinParam lam n = ((n : ℝ) - 1) / (2 * (lam + (n : ℝ) - 1)) := rfl

@[grind =] theorem crrMinParam_one (lam : ℝ) : crrMinParam lam 1 = 0 := by simp [crrMinParam]

@[simp, grind =] theorem crrMinParam_succ (lam : ℝ) (m : ℕ) :
    crrMinParam lam (m + 1) = (m : ℝ) / (2 * (lam + (m : ℝ))) := by
  rw [crrMinParam_def]; push_cast; ring_nf

theorem crrMinParam_nonneg {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ crrMinParam lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [crrMinParam_succ]; positivity

theorem crrMinParam_lt_half {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    crrMinParam lam n < 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [crrMinParam_succ, div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith

theorem crrMinParam_lt_one {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    crrMinParam lam n < 1 := (crrMinParam_lt_half hlam hn).trans (by norm_num)

theorem crrMinParam_chain {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    (1 - crrMinParam lam n) * crrMinParam lam (n + 1) = crrCoeffD lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [crrMinParam_succ, crrMinParam_succ, crrCoeffD_succ]
  have : lam + (m : ℝ) ≠ 0 ∧ lam + (m : ℝ) + 1 ≠ 0 := ⟨by positivity, by positivity⟩
  push_cast; field_simp; ring

/-- Minimality of `crrMinParam`: any parameter sequence `g` of $\{d_n^{(\lambda)}\}_{n \ge 2}$
with `0 ≤ g 1` satisfies `crrMinParam lam n ≤ g n` for all `n ≥ 1`. -/
theorem crrMinParam_le_of_chain {lam : ℝ} (hlam : 0 < lam) {g : ℕ → ℝ} (hg1 : 0 ≤ g 1)
    (hg : ∀ m : ℕ, 1 ≤ m → g m ≤ 1 ∧ (1 - g m) * g (m + 1) = crrCoeffD lam m) :
    ∀ n : ℕ, 1 ≤ n → crrMinParam lam n ≤ g n := by
  intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with | zero => simpa using hg1 | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m; obtain ⟨hgm_le, hgm_eq⟩ := hg (m + 1) hm1
    have hgm_lt : g (m + 1) < 1 := lt_of_le_of_ne hgm_le fun h ↦ by
      rw [h, sub_self, zero_mul] at hgm_eq; linarith [crrCoeffD_pos hlam hm1]
    rw [← crrMinParam_chain hlam hm1] at hgm_eq; nlinarith [ih hm1,
      crrMinParam_nonneg hlam (Nat.succ_pos (m + 1)), crrMinParam_lt_one hlam hm1]

/-- Maximal parameter sequence $M_n^{(\lambda; k)}$ ($n \ge 1$) of $\{d_{k+n}^{(\lambda)}\}$. -/
@[expose] def crrMaxParam (k : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  if lam ≤ 1 / 2 then ((k + n : ℝ) - 1) / (2 * (lam + k + n - 1))
  else (2 * lam + k + n - 2) / (2 * (lam + k + n - 1))

theorem crrMaxParam_def (k : ℕ) (lam : ℝ) (n : ℕ) :
    crrMaxParam k lam n = if lam ≤ 1 / 2 then ((k + n : ℝ) - 1) / (2 * (lam + k + n - 1))
      else (2 * lam + k + n - 2) / (2 * (lam + k + n - 1)) := rfl

theorem crrMaxParam_succ_of_le_half (k : ℕ) {lam : ℝ} (hlam : lam ≤ 1 / 2) (m : ℕ) :
    crrMaxParam k lam (m + 1) = ((k : ℝ) + m) / (2 * (lam + k + m)) := by
  rw [crrMaxParam_def, ite_eq_left_iff.mpr fun h ↦ absurd hlam h]; push_cast; ring_nf

theorem crrMaxParam_succ_of_half_lt (k : ℕ) {lam : ℝ} (hlam : 1 / 2 < lam) (m : ℕ) :
    crrMaxParam k lam (m + 1) = (2 * lam + k + m - 1) / (2 * (lam + k + m)) := by
  rw [crrMaxParam_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlam)]
  push_cast; ring_nf

theorem crrMaxParam_zero_eq_crrMinParam {lam : ℝ} (hlam : lam ≤ 1 / 2) (n : ℕ) :
    crrMaxParam 0 lam n = crrMinParam lam n := by
  rw [crrMaxParam_def, ite_eq_left_iff.mpr fun h ↦ absurd hlam h, crrMinParam_def]; simp

private lemma crrMaxParam_cases (k : ℕ) (lam : ℝ) (m : ℕ) :
    (lam ≤ 1 / 2 ∧ crrMaxParam k lam (m + 1) = ((k : ℝ) + m) / (2 * (lam + k + m))) ∨
    (1 / 2 < lam ∧ crrMaxParam k lam (m + 1) = (2 * lam + k + m - 1) / (2 * (lam + k + m))) :=
  (le_or_gt lam (1 / 2)).imp (fun h ↦ ⟨h, crrMaxParam_succ_of_le_half k h m⟩)
    (fun h ↦ ⟨h, crrMaxParam_succ_of_half_lt k h m⟩)

theorem crrMaxParam_nonneg (k : ℕ) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ crrMaxParam k lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases crrMaxParam_cases k lam m with ⟨h, he⟩ | ⟨h, he⟩ <;> rw [he] <;>
    exact div_nonneg (by linarith) (by positivity)

theorem crrMaxParam_pos {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) {n : ℕ} (hn : 1 ≤ n) :
    0 < crrMaxParam k lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases hk with ⟨rfl, hlam⟩ | ⟨hk1, hlam⟩
  · rw [crrMaxParam_succ_of_half_lt 0 hlam m]; exact div_pos (by simp; linarith) (by positivity)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rcases crrMaxParam_cases k lam m with ⟨h, he⟩ | ⟨h, he⟩ <;> rw [he] <;>
      exact div_pos (by linarith) (by positivity)

theorem crrMaxParam_lt_one (k : ℕ) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    crrMaxParam k lam n < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases crrMaxParam_cases k lam m with ⟨h, he⟩ | ⟨h, he⟩ <;>
    · rw [he, div_lt_one (by positivity)]; linarith

theorem crrMaxParam_chain (k : ℕ) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    (1 - crrMaxParam k lam n) * crrMaxParam k lam (n + 1) = crrCoeffD lam (k + n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show k + (m + 1) = (k + m) + 1 by omega, crrCoeffD_succ]
  have : lam + (k : ℝ) + m ≠ 0 ∧ lam + (k : ℝ) + m + 1 ≠ 0 := ⟨by positivity, by positivity⟩
  rcases le_or_gt lam (1 / 2) with h | h <;>
    [rw [crrMaxParam_succ_of_le_half k h m, crrMaxParam_succ_of_le_half k h (m + 1)];
      rw [crrMaxParam_succ_of_half_lt k h m, crrMaxParam_succ_of_half_lt k h (m + 1)]] <;>
    · push_cast; field_simp; ring

private lemma div_one_sub_crrMaxParam_ge {k : ℕ} {lam : ℝ} (hlam : 0 < lam) {j : ℕ} (hj : 2 ≤ j) :
    ((k + j - 1 : ℕ) : ℝ) / ((k + j : ℕ) : ℝ) ≤
      crrMaxParam k lam j / (1 - crrMaxParam k lam j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hden : lam + (k : ℝ) + m ≠ 0 := by positivity
  rw [show k + m.succ - 1 = k + m by omega, show k + m.succ = k + m + 1 by omega]; push_cast
  rcases crrMaxParam_cases k lam m with ⟨h, he⟩ | ⟨h, he⟩ <;>
    · rw [he, div_le_div_iff₀ (by positivity)
        (sub_pos.mpr (by rw [div_lt_one (by positivity)]; linarith))]; field_simp; nlinarith

/-- Divergence of the Chihara partial sums $\sum_{n=n_0}^N \prod_{j=n_0}^n \frac{M_j}{1 - M_j}$
for every `k : ℕ`, `lam > 0`, and starting index `n₀ ≥ 2`. -/
theorem tendsto_sum_prod_crrMaxParam_div (k : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {n₀ : ℕ} (hn₀ : 2 ≤ n₀) : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Ico n₀ (N + 1),
      ∏ j ∈ Finset.Ico n₀ (n + 1), crrMaxParam k lam j / (1 - crrMaxParam k lam j))
      atTop atTop := by
  set c₀ : ℝ := ((k + n₀ - 1 : ℕ) : ℝ); have hc₀ : 0 < c₀ := Nat.cast_pos.mpr (by omega)
  have hprod_ge n (hn : n₀ ≤ n) : c₀ / ((k + n : ℕ) : ℝ) ≤ ∏ j ∈ Finset.Ico n₀ (n + 1),
      crrMaxParam k lam j / (1 - crrMaxParam k lam j) := by
    have htele : ∏ j ∈ Finset.Ico n₀ (n + 1), ((k + j - 1 : ℕ) : ℝ) / ((k + j : ℕ) : ℝ) =
        c₀ / ((k + n : ℕ) : ℝ) := by
      induction n, hn using Nat.le_induction with
      | base => rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
      | succ m hm ih =>
        have : ((k + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Finset.prod_Ico_succ_top (Nat.le_succ_of_le hm), ih,
          show k + (m + 1) - 1 = k + m by omega]; field_simp
    exact htele ▸ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦
      div_one_sub_crrMaxParam_ge hlam (by rw [Finset.mem_Ico] at hj; omega)
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨n₀, fun N _ ↦ ?_⟩)
    (Tendsto.const_mul_atTop (by positivity : 0 < c₀ / ((k + n₀ : ℕ) : ℝ))
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
        ((tendsto_sub_atTop_nat n₀).comp (tendsto_add_atTop_nat 1))))
  dsimp only [Function.comp_apply]; rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_le_sum fun m _ ↦ le_trans ?_ (hprod_ge (n₀ + m) (by omega))
  have hkn : (1 : ℝ) ≤ k + n₀ := by exact_mod_cast (by omega : 1 ≤ k + n₀)
  rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]) hc₀.le

theorem tendsto_sum_prod_crrMaxParam_div_one {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        ∏ j ∈ Finset.Ico 1 (n + 1), crrMaxParam k lam j / (1 - crrMaxParam k lam j))
      atTop atTop := by
  have hlam := hlam_of_hk hk
  refine (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_mono' atTop
    (eventually_atTop.mpr ⟨2, fun N _ ↦ ?_⟩) (Tendsto.const_mul_atTop (div_pos
      (crrMaxParam_pos hk le_rfl) (sub_pos.mpr (crrMaxParam_lt_one k hlam le_rfl)))
      (tendsto_sum_prod_crrMaxParam_div k hlam (n₀ := 2) le_rfl)))
  dsimp only; rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_range.mpr
      (by have := Finset.mem_Ico.mp hn; omega)) fun _ _ _ ↦ Finset.prod_nonneg fun j hj ↦
      div_nonneg (crrMaxParam_nonneg k hlam (Finset.mem_Ico.mp hj).1)
        (sub_nonneg.mpr (crrMaxParam_lt_one k hlam (Finset.mem_Ico.mp hj).1).le))
  rw [show Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) from by
      ext j; have := Finset.mem_Ico.mp hn; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp)]

/-- Maximality of `crrMaxParam`: for any parameter sequence `g` of
$\{d_{k+n}^{(\lambda)}\}_{n \ge 2}$ (`0 ≤ g m ≤ 1`), `g n ≤ crrMaxParam k lam n`. -/
theorem le_crrMaxParam_of_chain (k : ℕ) {lam : ℝ} (hlam : 0 < lam) {g : ℕ → ℝ}
    (hg : ∀ m : ℕ, 1 ≤ m → 0 ≤ g m ∧ g m ≤ 1 ∧ (1 - g m) * g (m + 1) = crrCoeffD lam (k + m)) :
    ∀ n : ℕ, 1 ≤ n → g n ≤ crrMaxParam k lam n := by
  intro n hn; by_contra hlt; push Not at hlt
  have hg_lt m (hm : 1 ≤ m) : g m < 1 := lt_of_le_of_ne (hg m hm).2.1 fun h1 ↦ by
    have := (hg m hm).2.2; rw [h1, sub_self, zero_mul] at this
    linarith [crrCoeffD_pos hlam (by omega : 1 ≤ k + m)]
  have hlt_lt m (hm : n ≤ m) : crrMaxParam k lam m < g m := by
    induction m, hm using Nat.le_induction with | base => exact hlt | succ m hm ih =>
      have hm1 : 1 ≤ m := hn.trans hm; have hch := crrMaxParam_chain k hlam hm1; by_contra hnot
      have := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) (sub_pos.mpr (hg_lt m hm1)).le
      rcases eq_or_lt_of_le (crrMaxParam_nonneg k hlam (Nat.succ_pos _)) with hM0 | hMpos
      · rw [← hM0, mul_zero] at hch; linarith [crrCoeffD_pos hlam (by omega : 1 ≤ k + m)]
      · linarith [(hg m hm1).2.2, mul_lt_mul_of_pos_right (sub_lt_sub_left ih 1) hMpos]
  set N₀ := max n 2; have hN₀ : n ≤ N₀ := le_max_left n 2
  let u m := (1 - g m) / (g m - crrMaxParam k lam m)
  let P m := ∏ j ∈ Finset.Ico (N₀ + 1) (m + 1), crrMaxParam k lam j / (1 - crrMaxParam k lam j)
  have htele M (hM : N₀ ≤ M) : ∑ m ∈ Finset.Ico (N₀ + 1) (M + 1), P m = u N₀ - P M * u M := by
    induction M, hM using Nat.le_induction with | base => simp [P] | succ m hm ih =>
      have h1mM := (sub_pos.mpr (crrMaxParam_lt_one k hlam (Nat.succ_pos m))).ne'
      have hd1 := (sub_pos.mpr (hlt_lt m (hN₀.trans hm))).ne'
      have hd2 := (sub_pos.mpr (hlt_lt (m + 1) (hN₀.trans (by omega)))).ne'
      have hrel := (hg m (by omega)).2.2.trans (crrMaxParam_chain k hlam (by omega : 1 ≤ m)).symm
      rw [Finset.sum_Ico_succ_top (by omega : N₀ + 1 ≤ m + 1), ih]
      dsimp [P, u]; rw [Finset.prod_Ico_succ_top (by omega : N₀ + 1 ≤ m + 1) _]
      have hdiv : (1 - g m) / (g m - crrMaxParam k lam m) - (crrMaxParam k lam (m + 1) /
          (1 - crrMaxParam k lam (m + 1))) * ((1 - g (m + 1)) /
          (g (m + 1) - crrMaxParam k lam (m + 1))) =
          crrMaxParam k lam (m + 1) / (1 - crrMaxParam k lam (m + 1)) := by
        field_simp [hd1, hd2, h1mM]; linear_combination (1 - crrMaxParam k lam (m + 1)) * hrel
      linear_combination -(P m * hdiv)
  obtain ⟨M, hM_gt, hM_ge⟩ := (((tendsto_sum_prod_crrMaxParam_div k hlam (n₀ := N₀ + 1)
    (by omega)).eventually_gt_atTop (u N₀)).and (eventually_ge_atTop N₀)).exists
  have hP_pos : 0 < P M := Finset.prod_pos fun j hj ↦ (div_pos
    (Nat.cast_pos.mpr (by rw [Finset.mem_Ico] at hj; omega))
    (Nat.cast_pos.mpr (by rw [Finset.mem_Ico] at hj; omega))).trans_le
    (div_one_sub_crrMaxParam_ge (k := k) hlam (by rw [Finset.mem_Ico] at hj; omega))
  exact not_lt.mpr hM_gt.le (by rw [htele M hM_ge]; linarith [mul_pos hP_pos (div_pos
    (sub_pos.mpr (hg_lt M (by omega))) (sub_pos.mpr (hlt_lt M (hN₀.trans hM_ge))))])

end ChainSequences

/-! ### 2. OPUC Measure Realization from Verblunsky Coefficients -/

section OpucRealization

private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    {f : Circle → E} (hf : Continuous f) (ν : Measure Circle)
    [IsFiniteMeasure ν] : Integrable f ν :=
  have ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ hC z trivial)

/-- Forward Szegő polynomial sequence generated recursively from `a : ℕ → ℂ`, where `a n`
corresponds to `verblunskyAlpha _ (n + 1)`. -/
@[expose] def szegoPhi (a : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => X * szegoPhi a n + C (a n) * circleStar n (szegoPhi a n)

@[simp, grind =] theorem szegoPhi_zero (a : ℕ → ℂ) : szegoPhi a 0 = 1 := rfl

@[simp, grind =] theorem szegoPhi_succ (a : ℕ → ℂ) (n : ℕ) :
    szegoPhi a (n + 1) = X * szegoPhi a n + C (a n) * circleStar n (szegoPhi a n) := rfl

theorem szegoPhi_monic_and_degree (a : ℕ → ℂ) (n : ℕ) :
    (szegoPhi a n).Monic ∧ (szegoPhi a n).degree = (n : WithBot ℕ) := by
  induction n with | zero => simp | succ m ih =>
    have hX : (X * szegoPhi a m).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X, ih.2, add_comm]; simp [Nat.cast_add]
    have hs : (C (a m) * circleStar m (szegoPhi a m)).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
      (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le (degree_circleStar_le m _)).trans_lt
        (by rw [zero_add]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))
    rw [szegoPhi_succ]; exact ⟨(monic_X.mul ih.1).add_of_left (hX ▸ hs),
      by rw [degree_add_eq_left_of_degree_lt (hX ▸ hs), hX]⟩

theorem szegoPhi_monic (a : ℕ → ℂ) (n : ℕ) :
    (szegoPhi a n).Monic := (szegoPhi_monic_and_degree a n).1

theorem degree_szegoPhi (a : ℕ → ℂ) (n : ℕ) :
    (szegoPhi a n).degree = (n : WithBot ℕ) := (szegoPhi_monic_and_degree a n).2

theorem eval_zero_szegoPhi_succ (a : ℕ → ℂ) (n : ℕ) : (szegoPhi a (n + 1)).eval 0 = a n := by
  have h := (szegoPhi_monic a n).coeff_natDegree
  rw [natDegree_eq_of_degree_eq_some (degree_szegoPhi a n)] at h; simp [eval_circleStar_zero, h]

theorem circleStar_szegoPhi_succ (a : ℕ → ℂ) (n : ℕ) :
    circleStar (n + 1) (szegoPhi a (n + 1)) =
      circleStar n (szegoPhi a n) + C (starRingEnd ℂ (a n)) * X * szegoPhi a n := by
  rw [szegoPhi_succ, circleStar_add, circleStar_succ_X_mul, circleStar_C_mul,
    circleStar_succ_of_degree_le (degree_circleStar_le n _),
    circleStar_circleStar (degree_szegoPhi a n).le, mul_assoc]

theorem szegoPhi_sub_mul_circleStar (a : ℕ → ℂ) (n : ℕ) :
    szegoPhi a (n + 1) - C (a n) * circleStar (n + 1) (szegoPhi a (n + 1)) =
      C (((1 - ‖a n‖ ^ 2 : ℝ) : ℂ)) * X * szegoPhi a n := by
  rw [circleStar_szegoPhi_succ, szegoPhi_succ, show X * szegoPhi a n + C (a n) *
      circleStar n (szegoPhi a n) - C (a n) * (circleStar n (szegoPhi a n) +
      C (starRingEnd ℂ (a n)) * X * szegoPhi a n) = (1 - C (a n * starRingEnd ℂ (a n))) * X *
      szegoPhi a n by rw [map_mul]; ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [map_sub]

/-- Product of `1 - ‖a j‖ ^ 2` for `j < N`. -/
def szegoRho (a : ℕ → ℂ) (N : ℕ) : ℝ := ∏ j ∈ Finset.range N, (1 - ‖a j‖ ^ 2)

theorem szegoRho_pos {a : ℕ → ℂ} {N : ℕ} (ha : ∀ j < N, ‖a j‖ < 1) : 0 < szegoRho a N :=
  Finset.prod_pos fun j hj ↦ by nlinarith [ha j (Finset.mem_range.mp hj), norm_nonneg (a j)]

theorem circleStar_szegoPhi_eval_ne_zero {a : ℕ → ℂ} {N : ℕ} (ha : ∀ j < N, ‖a j‖ < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : (circleStar N (szegoPhi a N)).eval w ≠ 0 := by
  by_cases hw_lt : ‖w‖ < 1
  · have hpos n (hn : n ≤ N) : 0 < ‖(circleStar n (szegoPhi a n)).eval w‖ ^ 2 -
        ‖w‖ ^ 2 * ‖(szegoPhi a n).eval w‖ ^ 2 := by
      induction n with | zero => simp; nlinarith [norm_nonneg w] | succ m ih =>
        have hmN : m < N := Nat.lt_of_succ_le hn
        have hstep : ‖(circleStar (m + 1) (szegoPhi a (m + 1))).eval w‖ ^ 2 -
            ‖(szegoPhi a (m + 1)).eval w‖ ^ 2 = (1 - ‖a m‖ ^ 2) * (‖(circleStar m
              (szegoPhi a m)).eval w‖ ^ 2 - ‖w‖ ^ 2 * ‖(szegoPhi a m).eval w‖ ^ 2) := by
          rw [circleStar_szegoPhi_succ, szegoPhi_succ]; simp only [← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, eval_add, eval_mul, eval_X, eval_C, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          ring
        nlinarith [mul_pos (by nlinarith [norm_nonneg (a m), ha m hmN] : 0 < 1 - ‖a m‖ ^ 2)
          (ih hmN.le), mul_nonneg (by nlinarith [norm_nonneg w] : 0 ≤ 1 - ‖w‖ ^ 2)
          (sq_nonneg ‖(szegoPhi a (m + 1)).eval w‖)]
    intro h0; have hN := hpos N le_rfl; rw [h0, norm_zero, zero_pow two_ne_zero, zero_sub] at hN
    linarith [mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg ‖(szegoPhi a N).eval w‖)]
  · have hw1 : ‖w‖ = 1 := le_antisymm hw (not_lt.mp hw_lt)
    have hnb n (hn : n ≤ N) :
        ¬ ((circleStar n (szegoPhi a n)).eval w = 0 ∧ (szegoPhi a n).eval w = 0) := by
      induction n with | zero => simp | succ m ih =>
        rintro ⟨hQ1, hP1⟩; have hmN : m < N := Nat.lt_of_succ_le hn
        have hsub := congrArg (Polynomial.eval w) (szegoPhi_sub_mul_circleStar a m)
        simp only [eval_sub, eval_mul, eval_C, eval_X, hP1, hQ1, mul_zero, sub_zero] at hsub
        have hP0 := (mul_eq_zero.mp hsub.symm).resolve_left (mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg (a m), ha m hmN]))
          (norm_ne_zero_iff.mp (by rw [hw1]; exact one_ne_zero)))
        have hrec := congrArg (Polynomial.eval w) (circleStar_szegoPhi_succ a m)
        simp only [eval_add, eval_mul, eval_C, eval_X, hQ1, hP0, mul_zero, add_zero] at hrec
        exact ih hmN.le ⟨hrec.symm, hP0⟩
    intro hQ; let z : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw1⟩
    have hQ' : (z : ℂ) ^ N * starRingEnd ℂ ((szegoPhi a N).eval w) = 0 := by
      simpa [z, hQ] using (eval_circleStar_circle N (degree_szegoPhi a N).le z).symm
    exact hnb N le_rfl ⟨hQ, (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp
      ((mul_eq_zero.mp hQ').resolve_left (pow_ne_zero N z.coe_ne_zero))⟩

private lemma norm_ret_le_one (w : ℂ) : ‖w / ((max 1 ‖w‖ : ℝ) : ℂ)‖ ≤ 1 := by
  have hpos : 0 < max 1 ‖w‖ := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_one hpos]
  exact le_max_right 1 ‖w‖

/-- Continuous, strictly positive extension of the Bernstein–Szegő density
$\rho_N / |\Phi_N^*(w)|^2$ from the unit circle to `ℂ`. -/
def bernsteinSzegoDensity (a : ℕ → ℂ) (N : ℕ) (w : ℂ) : ℝ :=
  szegoRho a N / ‖(circleStar N (szegoPhi a N)).eval (w / ((max 1 ‖w‖ : ℝ) : ℂ))‖ ^ 2

theorem continuous_bernsteinSzegoDensity (a : ℕ → ℂ) {N : ℕ} (ha : ∀ j < N, ‖a j‖ < 1) :
    Continuous (bernsteinSzegoDensity a N) :=
  continuous_const.div (((circleStar N (szegoPhi a N)).continuous.comp (continuous_id.div
    (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
    fun w ↦ Complex.ofReal_ne_zero.mpr (by linarith [le_max_left (1 : ℝ) ‖w‖]))).norm.pow 2)
    fun w ↦ pow_ne_zero 2
      (norm_ne_zero_iff.mpr (circleStar_szegoPhi_eval_ne_zero ha (norm_ret_le_one w)))

theorem bernsteinSzegoDensity_pos {a : ℕ → ℂ} {N : ℕ} (ha : ∀ j < N, ‖a j‖ < 1) (w : ℂ) :
    0 < bernsteinSzegoDensity a N w := div_pos (szegoRho_pos ha)
  (pow_pos (norm_pos_iff.mpr (circleStar_szegoPhi_eval_ne_zero ha (norm_ret_le_one w))) 2)

/-- Finite Bernstein–Szegő measure on `Circle` realizing the first `N` Verblunsky coefficients. -/
@[expose] def bernsteinSzegoMeasure (a : ℕ → ℂ) (N : ℕ) : Measure Circle :=
  TauCeti.circleDensityMeasure (bernsteinSzegoDensity a N)

theorem bernsteinSzegoMeasure_def (a : ℕ → ℂ) (N : ℕ) :
    bernsteinSzegoMeasure a N = TauCeti.circleDensityMeasure (bernsteinSzegoDensity a N) := rfl

theorem bernsteinSzegoMeasure_finite_and_infinite_support {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ j < N, ‖a j‖ < 1) : IsFiniteMeasure (bernsteinSzegoMeasure a N) ∧
      (bernsteinSzegoMeasure a N).support.Infinite :=
  have hc := continuous_bernsteinSzegoDensity a ha
  ⟨TauCeti.isFiniteMeasure_circleDensityMeasure
      ((hc.comp (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * Real.pi)),
    MeasureTheory.infinite_support_circleDensityMeasure hc
      fun w _ ↦ bernsteinSzegoDensity_pos ha w⟩

theorem circlePolyInner_X_pow_bernsteinSzegoStar {a : ℕ → ℂ} {N : ℕ}
    (ha : ∀ j < N, ‖a j‖ < 1) (m : ℕ) :
    circlePolyInner (bernsteinSzegoMeasure a N) (X ^ m) (circleStar N (szegoPhi a N)) =
      if m = 0 then (szegoRho a N : ℂ) else 0 := by
  have hc := continuous_bernsteinSzegoDensity a ha; let Q := circleStar N (szegoPhi a N)
  rw [bernsteinSzegoMeasure, circlePolyInner_def, TauCeti.integral_circleDensityMeasure (E := ℂ)
    (hc.comp (continuous_circleMap 0 1)).aestronglyMeasurable
    (fun w _ ↦ (bernsteinSzegoDensity_pos ha w).le) fun ζ ↦ (X ^ m).eval ζ *
      starRingEnd ℂ (Q.eval ζ)]; simp only [Complex.real_smul]
  have hQ_ne w (hw : w ∈ closedBall (0 : ℂ) 1) : Q.eval w ≠ 0 :=
    circleStar_szegoPhi_eval_ne_zero ha (mem_closedBall_zero_iff.mp hw)
  have hEq : Set.EqOn
      (fun ζ ↦ (bernsteinSzegoDensity a N ζ : ℂ) * ((X ^ m).eval ζ * starRingEnd ℂ (Q.eval ζ)))
      (fun ζ ↦ (szegoRho a N : ℂ) * ζ ^ m / Q.eval ζ) (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
    dsimp only; rw [abs_one, mem_sphere_zero_iff_norm] at hζ
    have hnorm : (‖Q.eval ζ‖ ^ 2 : ℂ) = Q.eval ζ * starRingEnd ℂ (Q.eval ζ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp only [bernsteinSzegoDensity, hζ, max_self, Complex.ofReal_one, div_one,
      Complex.ofReal_div, Complex.ofReal_pow, eval_pow, eval_X]
    change ((szegoRho a N : ℂ) / (‖Q.eval ζ‖ ^ 2 : ℂ)) * (ζ ^ m * starRingEnd ℂ (Q.eval ζ)) = _
    rw [hnorm]; field_simp [hQ_ne ζ (by rw [mem_closedBall_zero_iff, hζ])]
  rw [Real.circleAverage_congr_sphere hEq, Real.circleAverage_eq_circleIntegral one_ne_zero]
  cases m with
  | zero =>
    have hg : DifferentiableOn ℂ (fun w ↦ (szegoRho a N : ℂ) / Q.eval w) (closedBall 0 1) :=
      fun w hw ↦
        ((differentiableAt_const _).div Q.differentiableAt (hQ_ne w hw)).differentiableWithinAt
    rw [circleIntegral.integral_congr zero_le_one (f := fun z ↦ (z - 0)⁻¹ • _)
        (g := fun z ↦ (z - 0)⁻¹ • ((szegoRho a N : ℂ) / Q.eval z)) (fun z _ ↦ by simp),
      hg.circleIntegral_sub_inv_smul (mem_ball_self zero_lt_one), smul_eq_mul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (by simp [Complex.I_ne_zero]), one_mul]
    have h := (szegoPhi_monic a N).coeff_natDegree
    rw [natDegree_eq_of_degree_eq_some (degree_szegoPhi a N)] at h
    simp [Q, eval_circleStar_zero, h]
  | succ k =>
    let g w := (szegoRho a N : ℂ) * w ^ k / Q.eval w
    have hg : DifferentiableOn ℂ g (closedBall 0 1) := fun w hw ↦
      (((differentiableAt_const _).mul (differentiableAt_id.pow k)).div
        Q.differentiableAt (hQ_ne w hw)).differentiableWithinAt
    rw [circleIntegral.integral_congr zero_le_one (g := g) (fun z hz ↦ by
        have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; simp)
        simp only [g, sub_zero, smul_eq_mul, pow_succ']; field_simp [hz0]),
      (hg.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero zero_le_one,
      smul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]

theorem bernsteinSzegoMeasure_opuc_properties {a : ℕ → ℂ} {N : ℕ} (ha : ∀ j < N, ‖a j‖ < 1) :
    IsProbabilityMeasure (bernsteinSzegoMeasure a N) ∧
      (∀ n ≤ N, opucPhi (bernsteinSzegoMeasure a N) n = szegoPhi a n) ∧
      (∀ j < N, verblunskyAlpha (bernsteinSzegoMeasure a N) (j + 1) = a j) ∧
      (∀ n ≤ N, opucNormSq (bernsteinSzegoMeasure a N) n = szegoRho a n) := by
  let σ := bernsteinSzegoMeasure a N
  have ⟨_, hsupp⟩ := bernsteinSzegoMeasure_finite_and_infinite_support ha
  have hQ0 : (circleStar N (szegoPhi a N)).eval 0 = 1 := by
    have h := (szegoPhi_monic a N).coeff_natDegree
    rw [natDegree_eq_of_degree_eq_some (degree_szegoPhi a N)] at h; simp [eval_circleStar_zero, h]
  have hopucStar : opucPhiStar σ N = circleStar N (szegoPhi a N) :=
    (opucPhiStar_unique hsupp (degree_circleStar_le N _) hQ0 fun k _ _ ↦ by
      rw [← circlePolyInner_conj_symm, circlePolyInner_X_pow_bernsteinSzegoStar ha k]
      simp [ite_eq_right_iff.mpr fun h : k = 0 ↦ absurd h (by omega)]).symm
  have hopucN : opucPhi σ N = szegoPhi a N := by
    have h := congrArg (circleStar N) hopucStar
    rwa [opucPhiStar_def, circleStar_circleStar (degree_opucPhi σ N).le,
      circleStar_circleStar (degree_szegoPhi a N).le] at h
  have hdown k (hk : k ≤ N) : opucPhi σ (N - k) = szegoPhi a (N - k) := by
    induction k with | zero => simpa using hopucN | succ m ih =>
      have hΦ : opucPhi σ ((N - (m + 1)) + 1) = szegoPhi a ((N - (m + 1)) + 1) := by
        rw [show (N - (m + 1)) + 1 = N - m by omega]; exact ih (by omega)
      have hsub1 := opucPhi_sub_mul_opucPhiStar hsupp (N - (m + 1))
      rw [hΦ, verblunskyAlpha_def, hΦ, eval_zero_szegoPhi_succ, opucPhiStar_def, hΦ] at hsub1
      have h1ma : 1 - ‖a (N - (m + 1))‖ ^ 2 ≠ 0 := by
        nlinarith [norm_nonneg (a (N - (m + 1))), ha (N - (m + 1)) (by omega)]
      exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h1ma))
        X_ne_zero) (hsub1.symm.trans (szegoPhi_sub_mul_circleStar a (N - (m + 1))))
  have hphi n (hn : n ≤ N) : opucPhi σ n = szegoPhi a n := by
    have h := hdown (N - n) (Nat.sub_le N n); rwa [Nat.sub_sub_self hn] at h
  have halpha j (hj : j < N) : verblunskyAlpha σ (j + 1) = a j := by
    rw [verblunskyAlpha_def, hphi (j + 1) hj, eval_zero_szegoPhi_succ]
  have hnorm_N : opucNormSq σ N = szegoRho a N := by
    have horth m : circlePolyInner σ (circleStar N (szegoPhi a N)) (X ^ m) =
        if m = 0 then (szegoRho a N : ℂ) else 0 := by
      rw [← circlePolyInner_conj_symm, circlePolyInner_X_pow_bernsteinSzegoStar ha m]
      split_ifs <;> simp
    have hinner : circlePolyInner σ (opucPhiStar σ N) (opucPhiStar σ N) = (szegoRho a N : ℂ) := by
      rw [hopucStar]; conv_lhs => rhs; rw [(circleStar N (szegoPhi a N)).as_sum_range_C_mul_X_pow]
      rw [circlePolyInner_sum_right, Finset.sum_eq_single 0 (fun k _ hk0 ↦ by
          rw [circlePolyInner_C_mul_right, horth k, ite_eq_right_iff.mpr (by omega), mul_zero])
        (by simp), circlePolyInner_C_mul_right, pow_zero,
        show (1 : ℂ[X]) = X ^ 0 by simp, horth 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp [coeff_zero_eq_eval_zero, hQ0]
    rw [opucNormSq_def, ← circlePolyInner_opucPhiStar_self σ N, hinner, Complex.ofReal_re]
  have hnorm n (hn : n ≤ N) : opucNormSq σ n = szegoRho a n * σ.real Set.univ := by
    induction n with | zero => simp [szegoRho, opucNormSq_zero] | succ m ih =>
      rw [opucNormSq_succ hsupp m, halpha m hn, ih (Nat.le_of_succ_le hn)]
      simp only [szegoRho, Finset.prod_range_succ]; ring
  have hprob : σ.real Set.univ = 1 :=
    (mul_eq_left₀ (szegoRho_pos ha).ne').mp ((hnorm N le_rfl).symm.trans hnorm_N)
  exact ⟨⟨(ENNReal.toReal_eq_one_iff (σ Set.univ)).mp hprob⟩, hphi, halpha,
    fun n hn ↦ by rw [hnorm n hn, hprob, mul_one]⟩

/-- Existence of a probability measure on `Circle` with infinite support realizing any sequence
of Verblunsky coefficients `a : ℕ → ℂ` with `‖a n‖ < 1` for all `n`. -/
theorem exists_opucMeasure_of_norm_lt_one {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ < 1) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧ μ.support.Infinite ∧
      ∀ n : ℕ, verblunskyAlpha μ (n + 1) = a n := by
  let σ N := bernsteinSzegoMeasure a N
  have hprop N := bernsteinSzegoMeasure_opuc_properties (fun j _ ↦ ha j) (a := a) (N := N)
  have hfin N : IsFiniteMeasure (σ N) := ⟨by rw [(hprop N).1.measure_univ]; simp⟩
  obtain ⟨μ, idx, _, hidx, hμmass, hlim⟩ := TauCeti.finite_measure_subseq_limit σ 1
    (fun N ↦ by rw [(hprop N).1.measure_univ]; simp) IsTightMeasureSet.of_compactSpace
  have hμfin : IsFiniteMeasure μ := ⟨hμmass.trans_lt (by simp)⟩
  have hprob : IsProbabilityMeasure μ := by
    have h1 := hlim (BoundedContinuousFunction.const Circle (1 : ℝ))
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h1
    simp_rw [show ∀ k, (σ (idx k)).real Set.univ = 1 from
      fun k ↦ by have := (hprop (idx k)).1; simp] at h1
    exact ⟨(ENNReal.toReal_eq_one_iff (μ Set.univ)).mp
      (tendsto_nhds_unique h1 tendsto_const_nhds)⟩
  have hinner_lim (f g : ℂ[X]) :
      Tendsto (fun k ↦ circlePolyInner (σ (idx k)) f g) atTop (𝓝 (circlePolyInner μ f g)) := by
    let fn (z : Circle) : ℂ := f.eval (z : ℂ) * starRingEnd ℂ (g.eval (z : ℂ))
    have hfc : Continuous fn := (f.continuous.comp continuous_subtype_val).mul
      (continuous_star.comp (g.continuous.comp continuous_subtype_val))
    let fnRe : Circle →ᵇ ℝ := .mkOfCompact ⟨fun z ↦ (fn z).re, Complex.continuous_re.comp hfc⟩
    let fnIm : Circle →ᵇ ℝ := .mkOfCompact ⟨fun z ↦ (fn z).im, Complex.continuous_im.comp hfc⟩
    have hEq (ν : Measure Circle) [IsFiniteMeasure ν] : circlePolyInner ν f g =
        ((∫ z, fnRe z ∂ν : ℝ) : ℂ) + Complex.I * ((∫ z, fnIm z ∂ν : ℝ) : ℂ) := by
      have hi := integrable_of_continuous_circle hfc ν
      rw [circlePolyInner_def, show ∫ z, fnRe z ∂ν = (∫ z, fn z ∂ν).re by
          simpa [fnRe] using Complex.reCLM.integral_comp_comm hi,
        show ∫ z, fnIm z ∂ν = (∫ z, fn z ∂ν).im by
          simpa [fnIm] using Complex.imCLM.integral_comp_comm hi]
      exact (Complex.re_add_im (∫ z : Circle, fn z ∂ν)).symm.trans (by ring)
    simpa only [Function.comp_apply, fun k ↦ hEq (σ (idx k)), hEq μ] using
      (Complex.continuous_ofReal.tendsto _ |>.comp (hlim fnRe)).add
        ((tendsto_const_nhds (x := Complex.I)).mul
          (Complex.continuous_ofReal.tendsto _ |>.comp (hlim fnIm)))
  have horth_szego n m (hm : m < n) : circlePolyInner μ (szegoPhi a n) (X ^ m) = 0 :=
    tendsto_nhds_unique (hinner_lim (szegoPhi a n) (X ^ m))
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun k hk ↦ by
        have ⟨_, hk_supp⟩ := bernsteinSzegoMeasure_finite_and_infinite_support (fun j _ ↦ ha j)
          (a := a) (N := idx k)
        rw [← (hprop (idx k)).2.1 n (hk.trans (hidx.id_le k))]
        exact (opucPhi_orthog_X_pow hk_supp n hm).symm⟩))
  have hnorm_szego n : circlePolyInner μ (szegoPhi a n) (szegoPhi a n) = (szegoRho a n : ℂ) :=
    tendsto_nhds_unique (hinner_lim (szegoPhi a n) (szegoPhi a n))
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun k hk ↦ by
        change (szegoRho a n : ℂ) = circlePolyInner (σ (idx k)) (szegoPhi a n) (szegoPhi a n)
        rw [← (hprop (idx k)).2.1 n (hk.trans (hidx.id_le k)), ← coe_opucNormSq (σ (idx k)) n,
          (hprop (idx k)).2.2.2 n (hk.trans (hidx.id_le k))]⟩))
  have hsupp : μ.support.Infinite := fun hfin ↦ by
    let S := hfin.toFinset; let q : ℂ[X] := ∏ s ∈ S, (X - C (s : ℂ)); let N := S.card
    have hq_monic : q.Monic := monic_prod_of_monic S _ fun _ _ ↦ monic_X_sub_C _
    have hr_deg : (szegoPhi a N - q).degree < (N : WithBot ℕ) := by
      have hq_deg : q.degree = (N : WithBot ℕ) := by
        simpa [q, N, natDegree_prod_of_monic S (fun s : Circle ↦ X - C (s : ℂ))
          fun _ _ ↦ monic_X_sub_C _] using degree_eq_natDegree hq_monic.ne_zero
      rw [← degree_szegoPhi a N]; exact degree_sub_lt_left
        ((degree_szegoPhi a N).trans hq_deg.symm) (szegoPhi_monic a N).ne_zero
        ((szegoPhi_monic a N).leadingCoeff.trans hq_monic.leadingCoeff.symm)
    have horth_diff : circlePolyInner μ (szegoPhi a N) (szegoPhi a N - q) = 0 := by
      by_cases hr0 : szegoPhi a N - q = 0
      · simp [hr0]
      · have hnat : (szegoPhi a N - q).natDegree < N := by
          rw [degree_eq_natDegree hr0] at hr_deg; exact WithBot.coe_lt_coe.mp hr_deg
        conv_lhs => rhs; rw [(szegoPhi a N - q).as_sum_range_C_mul_X_pow]
        rw [circlePolyInner_sum_right]; exact Finset.sum_eq_zero fun m hm ↦ by
          rw [circlePolyInner_C_mul_right,
            horth_szego N m ((Finset.mem_range.mp hm).trans_le hnat), mul_zero]
    have hq_ae : ∀ᵐ z : Circle ∂μ, q.eval (z : ℂ) = 0 := by
      rw [MeasureTheory.ae_iff]; refine MeasureTheory.measure_mono_null
        (s := {z : Circle | q.eval (z : ℂ) ≠ 0}) (t := μ.supportᶜ) (fun z hz hz_s ↦ hz ?_)
        (Measure.measure_compl_support (μ := μ))
      simp only [q, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.mpr hz_s) (sub_self _)
    have hnorm0 := circlePolyInner_sub_right μ (szegoPhi a N) (szegoPhi a N) q
    rw [horth_diff, show circlePolyInner μ (szegoPhi a N) q = 0 from by
      rw [circlePolyInner_def]; exact integral_eq_zero_of_ae (hq_ae.mono fun z hz ↦ by simp [hz]),
      sub_zero, hnorm_szego N] at hnorm0
    exact (szegoRho_pos (fun j _ ↦ ha j)).ne' (Complex.ofReal_eq_zero.mp hnorm0.symm)
  refine ⟨μ, hprob, hsupp, fun n ↦ ?_⟩
  rw [verblunskyAlpha_def, ← opucPhi_unique hsupp (szegoPhi_monic a (n + 1))
    (degree_szegoPhi a (n + 1)) (horth_szego (n + 1)), eval_zero_szegoPhi_succ]

/-- Uniqueness of finite Borel measures on `Circle` with infinite support, equal total mass, and
identical Verblunsky coefficients. -/
theorem measure_eq_of_verblunskyAlpha_eq {μ₁ μ₂ : Measure Circle}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (hsupp₁ : μ₁.support.Infinite)
    (hsupp₂ : μ₂.support.Infinite) (hmass : μ₁.real Set.univ = μ₂.real Set.univ)
    (halpha : ∀ n : ℕ, verblunskyAlpha μ₁ (n + 1) = verblunskyAlpha μ₂ (n + 1)) : μ₁ = μ₂ := by
  have hphi n : opucPhi μ₁ n = opucPhi μ₂ n := by
    induction n with | zero => simp | succ m ih =>
      rw [opucPhi_succ_eq hsupp₁ m, opucPhi_succ_eq hsupp₂ m, opucPhiStar_def, opucPhiStar_def,
        ih, halpha m]
  have hinner k : circlePolyInner μ₁ (X ^ k) 1 = circlePolyInner μ₂ (X ^ k) 1 := by
    induction k using Nat.strong_induction_on with | ind k ih => cases k with
      | zero => simp [circlePolyInner_def, integral_const, hmass]
      | succ m =>
        let r := X ^ (m + 1) - opucPhi μ₁ (m + 1)
        have hr_deg : r.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
          rw [← degree_X_pow (R := ℂ) (m + 1)]; exact degree_sub_lt_left
            ((degree_X_pow (R := ℂ) (m + 1)).trans (degree_opucPhi μ₁ (m + 1)).symm)
            (monic_X_pow (m + 1)).ne_zero ((monic_X_pow (m + 1)).leadingCoeff.trans
              (opucPhi_monic μ₁ (m + 1)).leadingCoeff.symm)
        have hr_eq : circlePolyInner μ₁ r 1 = circlePolyInner μ₂ r 1 := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · have hnat : r.natDegree < m + 1 := by
              rw [degree_eq_natDegree hr0] at hr_deg; exact WithBot.coe_lt_coe.mp hr_deg
            conv_lhs => lhs; rw [r.as_sum_range_C_mul_X_pow]
            conv_rhs => lhs; rw [r.as_sum_range_C_mul_X_pow]
            rw [circlePolyInner_sum_left, circlePolyInner_sum_left]
            exact Finset.sum_congr rfl fun j hj ↦ by
              rw [circlePolyInner_C_mul_left, circlePolyInner_C_mul_left,
                ih j ((Finset.mem_range.mp hj).trans_le hnat)]
        have h1 := opucPhi_orthog_X_pow hsupp₁ (m + 1) (Nat.succ_pos m)
        have h2 : circlePolyInner μ₂ (opucPhi μ₁ (m + 1)) (X ^ 0) = 0 :=
          hphi (m + 1) ▸ opucPhi_orthog_X_pow hsupp₂ (m + 1) (Nat.succ_pos m)
        rw [pow_zero] at h1 h2; simpa [r, circlePolyInner_sub_left, h1, h2] using hr_eq
  have hmom_int (n : ℤ) : ∫ z : Circle, (z : ℂ) ^ n ∂μ₁ = ∫ z : Circle, (z : ℂ) ^ n ∂μ₂ := by
    rcases n with k | k
    · simpa [circlePolyInner_def] using hinner k
    · have hneg (z : Circle) : (z : ℂ) ^ (Int.negSucc k) = starRingEnd ℂ ((z : ℂ) ^ (k + 1)) := by
        rw [zpow_negSucc, map_pow, inv_eq_of_mul_eq_one_right]
        rw [← mul_pow, mul_comm, Complex.conj_mul', z.norm_coe]; simp
      simp_rw [hneg]; rw [integral_conj, integral_conj]
      exact congrArg (starRingEnd ℂ) (by simpa [circlePolyInner_def] using hinner (k + 1))
  borelize (PontryaginDual (Multiplicative ℤ))
  let μ₁f : FiniteMeasure Circle := ⟨μ₁, inferInstance⟩
  let μ₂f : FiniteMeasure Circle := ⟨μ₂, inferInstance⟩
  let e := TauCeti.circleEquivPontryaginDualInt
  have hP := FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq
    (P := μ₁f.map e) (Q := μ₂f.map e) fun n ↦ by
      rw [FiniteMeasure.pontryaginMeasureTransform_map_circleEquivPontryaginDualInt,
        FiniteMeasure.pontryaginMeasureTransform_map_circleEquivPontryaginDualInt]
      exact hmom_int n
  have hm : Measurable (e : Circle → _) := (map_continuous _).measurable
  have hms : Measurable (e.symm : _ → Circle) := (map_continuous _).measurable
  have hmap (ν : FiniteMeasure Circle) : (ν.map e).map e.symm = ν := by
    ext s hs; simp [Measure.map_map hms hm]
  exact congrArg FiniteMeasure.toMeasure
    ((hmap μ₁f).symm.trans ((congrArg (·.map e.symm) hP).trans (hmap μ₂f)))

end OpucRealization

end Papers.arxiv_2212_02260

end
