module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Spiga, "An explicit upper bound on
   the number of subgroups of a finite group", arXiv:2210.02972,
   https://arxiv.org/abs/2210.02972, DOI: https://doi.org/10.1016/j.jpaa.2022.107312. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Gaussian Sum Bounds and Spiga's Auxiliary Function $S(p, a)$

This module formalizes the first part of Section 3 of Pablo Spiga, *An explicit upper bound on the
number of subgroups of a finite group* (`arXiv:2210.02972`), introducing Spiga's scaled
$q$-Pochhammer constant $c(p) = 2.129 \, C(p)$ (`subgroupBoundConst`), the piecewise subgroup
upper-bound function $S(p, a)$ (`subgroupBoundS`), the Gaussian $q$-binomial sum bound
$\sum_{k=0}^a \binom{a}{k}_p \le S(p, a)$, the uniform divisibility bound
$S(p, a) \le 7.3722 \, p^{a \log_2(r) / 4}$ for positive multiples $r$ of $p^a$, refined $p = 2$
bounds for multiples of $16 \cdot 2^a$ and $2^{14} \cdot 2^a$, and a formal counterexample
documenting the misprinted $a^2 / 2$ exponent in equation `\eqref{variousS}`.

## Main declarations

- `Papers.arxiv_2210_02972.subgroupBoundConst`,
  `Papers.arxiv_2210_02972.subgroupBoundConst_def`: Spiga's constant $c(p) = 2.129 \, C(p)$
  built from `qBinomConst`.
- `Papers.arxiv_2210_02972.subgroupBoundConst_pos`,
  `Papers.arxiv_2210_02972.subgroupBoundConst_anti`,
  `Papers.arxiv_2210_02972.subgroupBoundConst_two_lt`,
  `Papers.arxiv_2210_02972.subgroupBoundConst_three_lt_four`: positivity, antitonicity in
  $p \ge 2$, and the explicit numerical bounds $c(2) < 7.3722$ and $c(3) < 4$.
- `Papers.arxiv_2210_02972.subgroupBoundS`, `Papers.arxiv_2210_02972.subgroupBoundS_def`,
  `Papers.arxiv_2210_02972.subgroupBoundS_zero`..`subgroupBoundS_of_six_le`,
  `Papers.arxiv_2210_02972.subgroupBoundS_pos`: Spiga's auxiliary function $S(p, a)$ (repaired
  to $c(p) p^{a^2 / 4}$ for $a \ge 6$), its case evaluations, and positivity for $p \ge 2$.
- `Papers.arxiv_2210_02972.sum_natCast_qBinom_le_subgroupBoundS`,
  `Papers.arxiv_2210_02972.sum_qBinom_le_subgroupBoundS`: the total Gaussian $q$-binomial sum
  bound $\sum_{k=0}^a \binom{a}{k}_p \le S(p, a)$ for $p \ge 2$.
- `Papers.arxiv_2210_02972.subgroupBoundS_le_mul_rpow`: for prime $p$, $a \ge 1$, and $r > 0$
  with $p^a \mid r$, $S(p, a) \le 7.3722 \, p^{a \log_2(r) / 4}$.
- `Papers.arxiv_2210_02972.subgroupBoundS_two_le_of_sixteen_mul_le`,
  `Papers.arxiv_2210_02972.subgroupBoundS_two_le_of_pow_fourteen_mul_le`: refined $p = 2$ upper
  bounds when $16 \cdot 2^a \le r$ and $16384 \cdot 2^a \le r$.
- `Papers.arxiv_2210_02972.literalSubgroupBoundS`,
  `Papers.arxiv_2210_02972.literalSubgroupBoundS_def`,
  `Papers.arxiv_2210_02972.literalSubgroupBoundS_of_le_five`,
  `Papers.arxiv_2210_02972.literalSubgroupBoundS_of_six_le`,
  `Papers.arxiv_2210_02972.not_literalSubgroupBoundS_le_mul_rpow`: the literal printed $a \ge 6$
  formula $c(p) p^{a^2 / 2}$ and formal refutation of Lemma `\label{lemma0}` under it.

## Source correspondence

- `main.tex`:
  - Section 3, equation `\eqref{eq:cp}` (lines 125–129):
    `subgroupBoundConst`, `subgroupBoundConst_def`, `subgroupBoundConst_pos`,
    `subgroupBoundConst_anti`, `subgroupBoundConst_two_lt`, `subgroupBoundConst_three_lt_four`.
  - Equation `\eqref{variousS}` (lines 130–141): `subgroupBoundS`, `subgroupBoundS_def`,
    `subgroupBoundS_zero`..`subgroupBoundS_of_six_le`, `subgroupBoundS_pos`.
  - Remark 3.1 (`\label{remark1}`, lines 143–173): `sum_natCast_qBinom_le_subgroupBoundS`,
    `sum_qBinom_le_subgroupBoundS`.
  - Lemma 3.2 (`\label{lemma0}`, lines 176–182): `subgroupBoundS_le_mul_rpow`, plus refined
    $p = 2$ divisibility estimates `subgroupBoundS_two_le_of_sixteen_mul_le` and
    `subgroupBoundS_two_le_of_pow_fourteen_mul_le` supporting Corollary `\label{corollary1}`
    and Section `\label{final}`.

## Formalization Notes

1. **Erratum 1 (`\eqref{variousS}`, `main.tex` line 139)**: Equation `\eqref{variousS}` literally
   prints $S(p, a) := c(p) p^{a^2 / 2}$ for $a \ge 6$, whereas Remark `\label{remark1}` (lines
   162–171) and the proof of Lemma `\label{lemma0}` (line 181) both derive and use
   $S(p, a) = c(p) p^{a^2 / 4}$. With the literal exponent $a^2 / 2$, Lemma `\label{lemma0}` fails
   at $(p, a, r) = (2, 6, 64)$, proved in `not_literalSubgroupBoundS_le_mul_rpow`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2210_02972

/-! ### Spiga's constant $c(p)$ -/

/-- Spiga's scaled Euler/$q$-Pochhammer constant $c(p) = 2.129 \, C(p)$, where
$C(p) = \prod_{j=0}^{\infty} (1 - p^{-(j+1)})^{-1}$ is `qBinomConst (p : ℝ)`. -/
noncomputable def subgroupBoundConst (p : ℕ) : ℝ :=
  2.129 * qBinomConst (p : ℝ)

/-- Definitional unfolding of `subgroupBoundConst` as $2.129$ times `qBinomConst`. -/
theorem subgroupBoundConst_def (p : ℕ) :
    subgroupBoundConst p = 2.129 * qBinomConst (p : ℝ) := by rfl

/-- For every natural number $p \ge 2$, Spiga's constant `subgroupBoundConst p` is strictly
positive. -/
theorem subgroupBoundConst_pos {p : ℕ} (hp : 2 ≤ p) : 0 < subgroupBoundConst p := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  rw [subgroupBoundConst_def]
  exact mul_pos (by norm_num) (qBinomConst_pos hp1)

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 :=
      fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hih := ih hfs
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ (hfs i hi).1
    have h1fa : 0 ≤ 1 - f a := sub_nonneg.mpr hfa.2
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left hih h1fa
    have hprod_nonneg : 0 ≤ f a * ∑ i ∈ s, f i := mul_nonneg hfa.1 hsum_nonneg
    linarith

private lemma sum_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ i ∈ Finset.range K, r ^ i ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hident : (1 - r) * ∑ i ∈ Finset.range K, r ^ i = 1 - r ^ K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle : (1 - r) * ∑ i ∈ Finset.range K, r ^ i ≤ 1 := by
    rw [hident]
    linarith [pow_nonneg hr0 K]
  calc ∑ i ∈ Finset.range K, r ^ i
      = (1 - r)⁻¹ * ((1 - r) * ∑ i ∈ Finset.range K, r ^ i) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1r.ne', one_mul]
    _ ≤ (1 - r)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_pos.mpr h1r).le
    _ = (1 - r)⁻¹ := mul_one _

private lemma qBinomConst_anti_real {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    qBinomConst y ≤ qBinomConst x := by
  have hy : 1 < y := hx.trans_le hxy
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := zero_lt_one.trans hy
  rw [qBinomConst_def, qBinomConst_def]
  refine le_of_tendsto_of_tendsto'
    (multipliable_qBinomConst hy).hasProd.tendsto_prod_nat
    (multipliable_qBinomConst hx).hasProd.tendsto_prod_nat fun N ↦ ?_
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hlt : y⁻¹ ^ (j + 1) < 1 :=
      pow_lt_one₀ (inv_pos.mpr hy0).le (inv_lt_one_of_one_lt₀ hy) (Nat.succ_ne_zero j)
    exact (inv_pos.mpr (sub_pos.mpr hlt)).le
  · have hinv : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hxy
    have hpow : y⁻¹ ^ (j + 1) ≤ x⁻¹ ^ (j + 1) :=
      pow_le_pow_left₀ (inv_pos.mpr hy0).le hinv (j + 1)
    have hxlt : x⁻¹ ^ (j + 1) < 1 :=
      pow_lt_one₀ (inv_pos.mpr hx0).le (inv_lt_one_of_one_lt₀ hx) (Nat.succ_ne_zero j)
    exact inv_anti₀ (sub_pos.mpr hxlt) (by linarith)

/-- Spiga's constant $c(p)$ is antitone on integers $p \ge 2$: if $2 \le p \le q$, then
$c(q) \le c(p)$. -/
theorem subgroupBoundConst_anti {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    subgroupBoundConst q ≤ subgroupBoundConst p := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  rw [subgroupBoundConst_def, subgroupBoundConst_def]
  exact mul_le_mul_of_nonneg_left (qBinomConst_anti_real hp1 hpq') (by norm_num)

private lemma qBinomConst_le_prod_range_mul {q : ℝ} (hq : 1 < q) (M : ℕ)
    (hδ : q⁻¹ ^ (M + 1) / (1 - q⁻¹) < 1) :
    qBinomConst q ≤
      (∏ j ∈ Finset.range M, (1 - q⁻¹ ^ (j + 1))⁻¹) *
        (1 - q⁻¹ ^ (M + 1) / (1 - q⁻¹))⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hinv0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hinv1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have h1δ : 0 < 1 - q⁻¹ ^ (M + 1) / (1 - q⁻¹) := sub_pos.mpr hδ
  rw [qBinomConst_def]
  refine le_of_tendsto (multipliable_qBinomConst hq).hasProd.tendsto_prod_nat ?_
  filter_upwards [eventually_ge_atTop M] with N hMN
  obtain ⟨K, rfl⟩ : ∃ K, N = M + K := ⟨N - M, (Nat.add_sub_of_le hMN).symm⟩
  rw [Finset.prod_range_add]
  have hpref_nonneg : 0 ≤ ∏ j ∈ Finset.range M, (1 - q⁻¹ ^ (j + 1))⁻¹ := by
    refine Finset.prod_nonneg fun j _ ↦ ?_
    have hlt : q⁻¹ ^ (j + 1) < 1 := pow_lt_one₀ hinv0.le hinv1 (Nat.succ_ne_zero j)
    exact (inv_pos.mpr (sub_pos.mpr hlt)).le
  apply mul_le_mul_of_nonneg_left _ hpref_nonneg
  rw [Finset.prod_inv_distrib]
  apply inv_anti₀ h1δ
  have hsum_le : ∑ i ∈ Finset.range K, q⁻¹ ^ (M + i + 1) ≤ q⁻¹ ^ (M + 1) / (1 - q⁻¹) := by
    have hfactor : ∑ i ∈ Finset.range K, q⁻¹ ^ (M + i + 1) =
        q⁻¹ ^ (M + 1) * ∑ i ∈ Finset.range K, q⁻¹ ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_add, (by omega : M + i + 1 = M + 1 + i)]
    rw [hfactor, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (sum_pow_le_inv_one_sub hinv0.le hinv1 K)
      (pow_nonneg hinv0.le _)
  have hweier : 1 - ∑ i ∈ Finset.range K, q⁻¹ ^ (M + i + 1) ≤
      ∏ i ∈ Finset.range K, (1 - q⁻¹ ^ (M + i + 1)) := by
    refine one_sub_sum_le_prod_one_sub _ _ fun i _ ↦ ⟨pow_nonneg hinv0.le _, ?_⟩
    exact (pow_lt_one₀ hinv0.le hinv1 (Nat.succ_ne_zero _)).le
  linarith

/-- Explicit numerical upper bound $c(2) < 7.3722$ on Spiga's constant at $p = 2$. -/
theorem subgroupBoundConst_two_lt : subgroupBoundConst 2 < 7.3722 := by
  have hbound := qBinomConst_le_prod_range_mul (q := (2 : ℝ)) (by norm_num) 10 (by norm_num)
  rw [subgroupBoundConst_def, Nat.cast_ofNat]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero] at hbound
  linarith [by norm_num at hbound; exact hbound]

/-- Explicit numerical upper bound $c(3) < 4$ on Spiga's constant at $p = 3$. -/
theorem subgroupBoundConst_three_lt_four : subgroupBoundConst 3 < 4 := by
  have hbound := qBinomConst_le_prod_range_mul (q := (3 : ℝ)) (by norm_num) 4 (by norm_num)
  rw [subgroupBoundConst_def, Nat.cast_ofNat]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero] at hbound
  linarith [by norm_num at hbound; exact hbound]

/-! ### Spiga's auxiliary function $S(p, a)$ -/

/-- Spiga's piecewise upper-bound function $S(p, a)$ bounding the total number of subgroups of a
finite group of order $p^a$: exact polynomial evaluations of $\sum_{k=0}^a \binom{a}{k}_p$ for
$0 \le a \le 5$, and $c(p) p^{a^2 / 4}$ for $a \ge 6$. -/
noncomputable def subgroupBoundS (p a : ℕ) : ℝ :=
  match a with
  | 0 => 1
  | 1 => 2
  | 2 => (p : ℝ) + 3
  | 3 => 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) + 4
  | 4 => (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 3 * (p : ℝ) + 5
  | 5 => 2 * (p : ℝ) ^ 6 + 2 * (p : ℝ) ^ 5 + 6 * (p : ℝ) ^ 4 + 6 * (p : ℝ) ^ 3 +
      6 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 6
  | _ => subgroupBoundConst p * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4)

/-- Explicit pattern-matching characterization of `subgroupBoundS`. -/
theorem subgroupBoundS_def (p a : ℕ) :
    subgroupBoundS p a =
      match a with
      | 0 => 1
      | 1 => 2
      | 2 => (p : ℝ) + 3
      | 3 => 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) + 4
      | 4 => (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 3 * (p : ℝ) + 5
      | 5 => 2 * (p : ℝ) ^ 6 + 2 * (p : ℝ) ^ 5 + 6 * (p : ℝ) ^ 4 + 6 * (p : ℝ) ^ 3 +
          6 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 6
      | _ => subgroupBoundConst p * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4) := by rfl

/-- Evaluation of `subgroupBoundS p 0`: $S(p, 0) = 1$. -/
@[simp, grind =]
theorem subgroupBoundS_zero (p : ℕ) : subgroupBoundS p 0 = 1 := by rfl

/-- Evaluation of `subgroupBoundS p 1`: $S(p, 1) = 2$. -/
@[simp, grind =]
theorem subgroupBoundS_one (p : ℕ) : subgroupBoundS p 1 = 2 := by rfl

/-- Evaluation of `subgroupBoundS p 2`: $S(p, 2) = p + 3$. -/
@[simp, grind =]
theorem subgroupBoundS_two (p : ℕ) : subgroupBoundS p 2 = (p : ℝ) + 3 := by rfl

/-- Evaluation of `subgroupBoundS p 3`: $S(p, 3) = 2 p^2 + 2 p + 4$. -/
@[simp, grind =]
theorem subgroupBoundS_three (p : ℕ) :
    subgroupBoundS p 3 = 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) + 4 := by rfl

/-- Evaluation of `subgroupBoundS p 4`: $S(p, 4) = p^4 + 3 p^3 + 4 p^2 + 3 p + 5$. -/
@[simp, grind =]
theorem subgroupBoundS_four (p : ℕ) :
    subgroupBoundS p 4 =
      (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 3 * (p : ℝ) + 5 := by rfl

/-- Evaluation of `subgroupBoundS p 5`:
$S(p, 5) = 2 p^6 + 2 p^5 + 6 p^4 + 6 p^3 + 6 p^2 + 4 p + 6$. -/
@[simp, grind =]
theorem subgroupBoundS_five (p : ℕ) :
    subgroupBoundS p 5 =
      2 * (p : ℝ) ^ 6 + 2 * (p : ℝ) ^ 5 + 6 * (p : ℝ) ^ 4 + 6 * (p : ℝ) ^ 3 +
        6 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 6 := by rfl

/-- Evaluation of `subgroupBoundS p a` in the asymptotic regime $a \ge 6$:
$S(p, a) = c(p) p^{a^2 / 4}$. -/
@[simp, grind =]
theorem subgroupBoundS_of_six_le {p a : ℕ} (ha : 6 ≤ a) :
    subgroupBoundS p a = subgroupBoundConst p * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 6 := ⟨a - 6, by omega⟩
  rfl

/-- For every natural number $p \ge 2$ and every $a \in \mathbb{N}$, `subgroupBoundS p a` is
strictly positive. -/
theorem subgroupBoundS_pos {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : 0 < subgroupBoundS p a := by
  rcases lt_or_ge a 6 with ha | ha
  · interval_cases a <;>
      · simp only [subgroupBoundS_zero, subgroupBoundS_one, subgroupBoundS_two,
          subgroupBoundS_three, subgroupBoundS_four, subgroupBoundS_five]
        positivity
  · rw [subgroupBoundS_of_six_le ha]
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    exact mul_pos (subgroupBoundConst_pos hp) (Real.rpow_pos_of_pos hp0 _)

/-! ### Gaussian $q$-binomial sum bound -/

private lemma pow_sub_eq_pow_mul_inv_pow {x : ℝ} (hx : x ≠ 0) {m d : ℕ} (hdm : d ≤ m) :
    x ^ (m - d) = x ^ m * x⁻¹ ^ d := by
  calc x ^ (m - d)
      = x ^ (m - d) * (x * x⁻¹) ^ d := by rw [mul_inv_cancel₀ hx, one_pow, mul_one]
    _ = (x ^ (m - d) * x ^ d) * x⁻¹ ^ d := by rw [mul_pow, ← mul_assoc]
    _ = x ^ m * x⁻¹ ^ d := by rw [← pow_add, Nat.sub_add_cancel hdm]

private lemma sum_pow_even_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), (p : ℝ) ^ (k * (2 * m - k)) ≤
      2.129 * (p : ℝ) ^ (((2 * m : ℕ) : ℝ) ^ 2 / 4) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hinv_le : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
  have hsplit : ∑ k ∈ Finset.range (2 * m + 1), (p : ℝ) ^ (k * (2 * m - k)) =
      (p : ℝ) ^ (m ^ 2) * (1 + 2 * ∑ j ∈ Finset.range m, ((p : ℝ)⁻¹) ^ ((j + 1) ^ 2)) := by
    have hlen : 2 * m + 1 = m + (m + 1) := by omega
    rw [hlen, Finset.sum_range_add]
    have hleft : ∑ k ∈ Finset.range m, (p : ℝ) ^ (k * (2 * m - k)) =
        ∑ j ∈ Finset.range m, (p : ℝ) ^ (m ^ 2 - (j + 1) ^ 2) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.mp hj
      congr 1
      have h1 : m - 1 - j = m - (j + 1) := by omega
      have h2 : 2 * m - (m - (j + 1)) = m + (j + 1) := by omega
      rw [h1, h2]
      have hj1 : j + 1 ≤ m := by omega
      have hsq : (j + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hj' 2
      zify [hj1, hsq]
      ring
    have hright : ∑ i ∈ Finset.range (m + 1), (p : ℝ) ^ ((m + i) * (2 * m - (m + i))) =
        (p : ℝ) ^ (m ^ 2) + ∑ j ∈ Finset.range m, (p : ℝ) ^ (m ^ 2 - (j + 1) ^ 2) := by
      rw [Finset.sum_range_succ']
      have h0 : (m + 0) * (2 * m - (m + 0)) = m ^ 2 := by
        rw [add_zero, Nat.two_mul, Nat.add_sub_cancel, sq]
      rw [h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.mp hj
      congr 1
      have h2 : 2 * m - (m + (j + 1)) = m - (j + 1) := by omega
      rw [h2]
      have hj1 : j + 1 ≤ m := by omega
      have hsq : (j + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hj' 2
      zify [hj1, hsq]
      ring
    have hterm : ∑ j ∈ Finset.range m, (p : ℝ) ^ (m ^ 2 - (j + 1) ^ 2) =
        (p : ℝ) ^ (m ^ 2) * ∑ j ∈ Finset.range m, ((p : ℝ)⁻¹) ^ ((j + 1) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.mp hj
      exact pow_sub_eq_pow_mul_inv_pow hp0.ne' (Nat.pow_le_pow_left hj' 2)
    rw [hleft, hright, hterm]
    ring
  have htail : ∑ j ∈ Finset.range m, ((p : ℝ)⁻¹) ^ ((j + 1) ^ 2) ≤
      (2⁻¹ : ℝ) ^ 1 + (2⁻¹ : ℝ) ^ 4 + (2⁻¹ : ℝ) ^ 9 + (2⁻¹ : ℝ) ^ 15 := by
    let K := m - 3
    have hmK : m ≤ 3 + K := by omega
    calc ∑ j ∈ Finset.range m, ((p : ℝ)⁻¹) ^ ((j + 1) ^ 2)
        ≤ ∑ j ∈ Finset.range m, (2⁻¹ : ℝ) ^ ((j + 1) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (inv_pos.mpr hp0).le hinv_le _
      _ ≤ ∑ j ∈ Finset.range (3 + K), (2⁻¹ : ℝ) ^ ((j + 1) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmK)
            fun _ _ _ ↦ by positivity
      _ = (∑ j ∈ Finset.range 3, (2⁻¹ : ℝ) ^ ((j + 1) ^ 2)) +
            ∑ i ∈ Finset.range K, (2⁻¹ : ℝ) ^ ((3 + i + 1) ^ 2) := Finset.sum_range_add _ 3 K
      _ ≤ ((2⁻¹ : ℝ) ^ 1 + (2⁻¹ : ℝ) ^ 4 + (2⁻¹ : ℝ) ^ 9) + (2⁻¹ : ℝ) ^ 15 := by
          apply add_le_add
          · simp [Finset.sum_range_succ]
          · calc ∑ i ∈ Finset.range K, (2⁻¹ : ℝ) ^ ((3 + i + 1) ^ 2)
                ≤ ∑ i ∈ Finset.range K, (2⁻¹ : ℝ) ^ (16 + i) := by
                  refine Finset.sum_le_sum fun i _ ↦
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
                  nlinarith
              _ = (2⁻¹ : ℝ) ^ 16 * ∑ i ∈ Finset.range K, (2⁻¹ : ℝ) ^ i := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ ↦ pow_add _ 16 i
              _ ≤ (2⁻¹ : ℝ) ^ 16 * (1 - (2⁻¹ : ℝ))⁻¹ :=
                  mul_le_mul_of_nonneg_left
                    (sum_pow_le_inv_one_sub (by norm_num) (by norm_num) K) (by positivity)
              _ = (2⁻¹ : ℝ) ^ 15 := by norm_num
      _ = (2⁻¹ : ℝ) ^ 1 + (2⁻¹ : ℝ) ^ 4 + (2⁻¹ : ℝ) ^ 9 + (2⁻¹ : ℝ) ^ 15 := by ring
  have hexp : (((2 * m : ℕ) : ℝ) ^ 2 / 4) = ((m ^ 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hsplit, hexp, Real.rpow_natCast, mul_comm ((p : ℝ) ^ (m ^ 2))]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp0.le _)
  linarith

private lemma sum_pow_odd_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 2), (p : ℝ) ^ (k * (2 * m + 1 - k)) ≤
      2.129 * (p : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) ^ 2 / 4) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hinv_le : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
  have hsplit : ∑ k ∈ Finset.range (2 * m + 2), (p : ℝ) ^ (k * (2 * m + 1 - k)) =
      (p : ℝ) ^ (m * (m + 1)) *
        (2 * ∑ j ∈ Finset.range (m + 1), ((p : ℝ)⁻¹) ^ (j * (j + 1))) := by
    have hlen : 2 * m + 2 = (m + 1) + (m + 1) := by omega
    rw [hlen, Finset.sum_range_add]
    have hleft : ∑ k ∈ Finset.range (m + 1), (p : ℝ) ^ (k * (2 * m + 1 - k)) =
        ∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (m * (m + 1) - j * (j + 1)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      congr 1
      have h1 : m + 1 - 1 - j = m - j := by omega
      have h2 : 2 * m + 1 - (m - j) = m + 1 + j := by omega
      rw [h1, h2]
      have hmul : j * (j + 1) ≤ m * (m + 1) := Nat.mul_le_mul hj' (Nat.add_le_add_right hj' 1)
      zify [hj', hmul]
      ring
    have hright : ∑ j ∈ Finset.range (m + 1),
          (p : ℝ) ^ ((m + 1 + j) * (2 * m + 1 - (m + 1 + j))) =
        ∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (m * (m + 1) - j * (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      congr 1
      have h2 : 2 * m + 1 - (m + 1 + j) = m - j := by omega
      rw [h2]
      have hmul : j * (j + 1) ≤ m * (m + 1) := Nat.mul_le_mul hj' (Nat.add_le_add_right hj' 1)
      zify [hj', hmul]
      ring
    have hterm : ∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (m * (m + 1) - j * (j + 1)) =
        (p : ℝ) ^ (m * (m + 1)) * ∑ j ∈ Finset.range (m + 1), ((p : ℝ)⁻¹) ^ (j * (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact pow_sub_eq_pow_mul_inv_pow hp0.ne' (Nat.mul_le_mul hj' (Nat.add_le_add_right hj' 1))
    rw [hleft, hright, hterm]
    ring
  let B : ℝ := 2 * (1 + (2⁻¹ : ℝ) ^ 2 + (2⁻¹ : ℝ) ^ 6 + (2⁻¹ : ℝ) ^ 12 + (2⁻¹ : ℝ) ^ 19)
  have htail : 2 * ∑ j ∈ Finset.range (m + 1), ((p : ℝ)⁻¹) ^ (j * (j + 1)) ≤ B := by
    let K := m + 1 - 4
    have hmK : m + 1 ≤ 4 + K := by omega
    have hsum : ∑ j ∈ Finset.range (m + 1), ((p : ℝ)⁻¹) ^ (j * (j + 1)) ≤
        1 + (2⁻¹ : ℝ) ^ 2 + (2⁻¹ : ℝ) ^ 6 + (2⁻¹ : ℝ) ^ 12 + (2⁻¹ : ℝ) ^ 19 := by
      calc ∑ j ∈ Finset.range (m + 1), ((p : ℝ)⁻¹) ^ (j * (j + 1))
          ≤ ∑ j ∈ Finset.range (m + 1), (2⁻¹ : ℝ) ^ (j * (j + 1)) :=
            Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (inv_pos.mpr hp0).le hinv_le _
        _ ≤ ∑ j ∈ Finset.range (4 + K), (2⁻¹ : ℝ) ^ (j * (j + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmK)
              fun _ _ _ ↦ by positivity
        _ = (∑ j ∈ Finset.range 4, (2⁻¹ : ℝ) ^ (j * (j + 1))) +
              ∑ i ∈ Finset.range K, (2⁻¹ : ℝ) ^ ((4 + i) * (4 + i + 1)) :=
            Finset.sum_range_add _ 4 K
        _ ≤ (1 + (2⁻¹ : ℝ) ^ 2 + (2⁻¹ : ℝ) ^ 6 + (2⁻¹ : ℝ) ^ 12) + (2⁻¹ : ℝ) ^ 19 := by
            apply add_le_add
            · simp [Finset.sum_range_succ]
            · calc ∑ i ∈ Finset.range K, (2⁻¹ : ℝ) ^ ((4 + i) * (4 + i + 1))
                  ≤ ∑ i ∈ Finset.range K, (2⁻¹ : ℝ) ^ (20 + i) := by
                    refine Finset.sum_le_sum fun i _ ↦
                      pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
                    nlinarith
                _ = (2⁻¹ : ℝ) ^ 20 * ∑ i ∈ Finset.range K, (2⁻¹ : ℝ) ^ i := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun i _ ↦ pow_add _ 20 i
                _ ≤ (2⁻¹ : ℝ) ^ 20 * (1 - (2⁻¹ : ℝ))⁻¹ :=
                    mul_le_mul_of_nonneg_left
                      (sum_pow_le_inv_one_sub (by norm_num) (by norm_num) K) (by positivity)
                _ = (2⁻¹ : ℝ) ^ 19 := by norm_num
        _ = 1 + (2⁻¹ : ℝ) ^ 2 + (2⁻¹ : ℝ) ^ 6 + (2⁻¹ : ℝ) ^ 12 + (2⁻¹ : ℝ) ^ 19 := by ring
    exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hB_le : B ≤ 2.129 * (p : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow4 : ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (p : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      norm_num
    have h4 : B ^ 4 ≤ (2.129 * (p : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
      rw [mul_pow 2.129, hpow4]
      have hnum : B ^ 4 ≤ 2.129 ^ 4 * 2 := by
        dsimp [B]
        norm_num
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
  have hexp : (((2 * m + 1 : ℕ) : ℝ) ^ 2 / 4) = ((m * (m + 1) : ℕ) : ℝ) + (1 : ℝ) / 4 := by
    push_cast
    ring
  rw [hsplit, hexp, Real.rpow_add hp0, Real.rpow_natCast]
  calc (p : ℝ) ^ (m * (m + 1)) * (2 * ∑ j ∈ Finset.range (m + 1), ((p : ℝ)⁻¹) ^ (j * (j + 1)))
      ≤ (p : ℝ) ^ (m * (m + 1)) * B :=
        mul_le_mul_of_nonneg_left htail (pow_nonneg hp0.le _)
    _ ≤ (p : ℝ) ^ (m * (m + 1)) * (2.129 * (p : ℝ) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hB_le (pow_nonneg hp0.le _)
    _ = 2.129 * ((p : ℝ) ^ (m * (m + 1)) * (p : ℝ) ^ ((1 : ℝ) / 4)) := by ring

/-- Real-valued total Gaussian $q$-binomial sum bound: for every natural number $p \ge 2$ and
every $a \in \mathbb{N}$, $\sum_{k=0}^a \binom{a}{k}_p \le S(p, a)$. -/
theorem sum_natCast_qBinom_le_subgroupBoundS {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ∑ k ∈ Finset.range (a + 1), ((qBinom p a k : ℕ) : ℝ) ≤ subgroupBoundS p a := by
  rcases lt_or_ge a 6 with ha | ha
  · apply le_of_eq
    rw [← Nat.cast_sum]
    interval_cases a <;>
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, qBinom_zero_right,
          qBinom_self, qBinom_succ_succ, subgroupBoundS_zero, subgroupBoundS_one,
          subgroupBoundS_two, subgroupBoundS_three, subgroupBoundS_four, subgroupBoundS_five]
        push_cast
        ring
  · rw [subgroupBoundS_of_six_le ha, subgroupBoundConst_def]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hCpos : 0 ≤ qBinomConst (p : ℝ) := (qBinomConst_pos hp1).le
    calc ∑ k ∈ Finset.range (a + 1), ((qBinom p a k : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range (a + 1), qBinomConst (p : ℝ) * (p : ℝ) ^ (k * (a - k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact natCast_qBinom_le_qBinomConst_mul_pow hp
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = qBinomConst (p : ℝ) * ∑ k ∈ Finset.range (a + 1), (p : ℝ) ^ (k * (a - k)) := by
          rw [← Finset.mul_sum]
      _ ≤ qBinomConst (p : ℝ) * (2.129 * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4)) := by
          apply mul_le_mul_of_nonneg_left _ hCpos
          rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
          · exact sum_pow_even_le hp m
          · exact sum_pow_odd_le hp m
      _ = 2.129 * qBinomConst (p : ℝ) * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4) := by ring

/-- Natural-number cast total Gaussian $q$-binomial sum bound: for every natural number $p \ge 2$
and every $a \in \mathbb{N}$, casting $\sum_{k=0}^a \binom{a}{k}_p$ to $\mathbb{R}$ is bounded
above by `subgroupBoundS p a`. -/
theorem sum_qBinom_le_subgroupBoundS {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ((∑ k ∈ Finset.range (a + 1), qBinom p a k : ℕ) : ℝ) ≤ subgroupBoundS p a := by
  rw [Nat.cast_sum]
  exact sum_natCast_qBinom_le_subgroupBoundS hp a

/-! ### Divisibility upper bounds on $S(p, a)$ -/

private lemma subgroupBoundS_le_mul_pow_floor {p a : ℕ} (hp : 2 ≤ p) (ha1 : 1 ≤ a)
    (ha5 : a ≤ 5) :
    subgroupBoundS p a ≤ 7.3722 * (p : ℝ) ^ (a ^ 2 / 4) := by
  let d : ℝ := (p : ℝ) - 2
  have hd : 0 ≤ d := by
    dsimp [d]
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hp_eq : (p : ℝ) = d + 2 := by
    dsimp [d]
    ring
  interval_cases a
  · simp only [subgroupBoundS_one, Nat.reducePow, Nat.reduceDiv, pow_zero]
    norm_num
  · simp only [subgroupBoundS_two, Nat.reducePow, Nat.reduceDiv, pow_one, hp_eq]
    linarith
  · simp only [subgroupBoundS_three, Nat.reducePow, Nat.reduceDiv, hp_eq]
    have hdiff : 7.3722 * (d + 2) ^ 2 - (2 * (d + 2) ^ 2 + 2 * (d + 2) + 4) =
        5.3722 * d ^ 2 + 19.4888 * d + 13.4888 := by ring
    linarith [show 0 ≤ 5.3722 * d ^ 2 + 19.4888 * d + 13.4888 by positivity]
  · simp only [subgroupBoundS_four, Nat.reducePow, Nat.reduceDiv, hp_eq]
    have hdiff : 7.3722 * (d + 2) ^ 4 -
          ((d + 2) ^ 4 + 3 * (d + 2) ^ 3 + 4 * (d + 2) ^ 2 + 3 * (d + 2) + 5) =
        6.3722 * d ^ 4 + 47.9776 * d ^ 3 + 130.9328 * d ^ 2 + 148.9104 * d + 50.9552 := by ring
    linarith [show 0 ≤ 6.3722 * d ^ 4 + 47.9776 * d ^ 3 + 130.9328 * d ^ 2 + 148.9104 * d +
      50.9552 by positivity]
  · simp only [subgroupBoundS_five, Nat.reducePow, Nat.reduceDiv, hp_eq]
    have hdiff : 7.3722 * (d + 2) ^ 6 -
          (2 * (d + 2) ^ 6 + 2 * (d + 2) ^ 5 + 6 * (d + 2) ^ 4 + 6 * (d + 2) ^ 3 +
            6 * (d + 2) ^ 2 + 4 * (d + 2) + 6) =
        5.3722 * d ^ 6 + 62.4664 * d ^ 5 + 296.332 * d ^ 4 + 725.552 * d ^ 3 +
          943.328 * d ^ 2 + 579.4624 * d + 97.8208 := by ring
    linarith [show 0 ≤ 5.3722 * d ^ 6 + 62.4664 * d ^ 5 + 296.332 * d ^ 4 + 725.552 * d ^ 3 +
      943.328 * d ^ 2 + 579.4624 * d + 97.8208 by positivity]

/-- For every prime $p$, positive integer $a \ge 1$, and positive multiple $r > 0$ of $p^a$,
Spiga's subgroup bound satisfies $S(p, a) \le 7.3722 \, p^{a \log_2(r) / 4}$. -/
theorem subgroupBoundS_le_mul_rpow {p a r : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hr : 0 < r)
    (hdvd : p ^ a ∣ r) :
    subgroupBoundS p a ≤ 7.3722 * (p : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hpa_le : p ^ a ≤ r := Nat.le_of_dvd hr hdvd
  have hpa_real : (p : ℝ) ^ a ≤ (r : ℝ) := by exact_mod_cast hpa_le
  have hlog_p : 1 ≤ Real.logb 2 (p : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (p : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hp_real
  have hlog_r : (a : ℝ) ≤ Real.logb 2 (r : ℝ) := by
    calc (a : ℝ)
        = (a : ℝ) * 1 := (mul_one _).symm
      _ ≤ (a : ℝ) * Real.logb 2 (p : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_p (Nat.cast_nonneg a)
      _ = Real.logb 2 ((p : ℝ) ^ a) := (Real.logb_pow 2 (p : ℝ) a).symm
      _ ≤ Real.logb 2 (r : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (pow_pos hp0 a) hpa_real
  have hexp_le : (a : ℝ) ^ 2 / 4 ≤ (a : ℝ) * Real.logb 2 (r : ℝ) / 4 := by
    have hmul : (a : ℝ) * (a : ℝ) ≤ (a : ℝ) * Real.logb 2 (r : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_r (Nat.cast_nonneg a)
    linarith [sq (a : ℝ)]
  have hrpow_mono : (p : ℝ) ^ ((a : ℝ) ^ 2 / 4) ≤
      (p : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hp1_le hexp_le
  suffices h : subgroupBoundS p a ≤ 7.3722 * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4) by
    exact h.trans (mul_le_mul_of_nonneg_left hrpow_mono (by norm_num))
  rcases lt_or_ge a 6 with ha6 | ha6
  · have hfloor_exp : ((a ^ 2 / 4 : ℕ) : ℝ) ≤ (a : ℝ) ^ 2 / 4 := by
      have hnat : 4 * (a ^ 2 / 4) ≤ a ^ 2 := Nat.mul_div_le (a ^ 2) 4
      have hreal : (4 : ℝ) * ((a ^ 2 / 4 : ℕ) : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    have hpow_le : (p : ℝ) ^ (a ^ 2 / 4) ≤ (p : ℝ) ^ ((a : ℝ) ^ 2 / 4) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hp1_le hfloor_exp
    exact (subgroupBoundS_le_mul_pow_floor hp2 ha (by omega)).trans
      (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
  · rw [subgroupBoundS_of_six_le ha6]
    have hc : subgroupBoundConst p ≤ 7.3722 :=
      (subgroupBoundConst_anti (by norm_num) hp2).trans subgroupBoundConst_two_lt.le
    exact mul_le_mul_of_nonneg_right hc (by positivity)

private lemma subgroupBoundS_two_le_of_two_pow_mul_le {a r m k : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (ha : 1 ≤ a) (hr : 2 ^ m * 2 ^ a ≤ r) (hkm : 4 * k ≤ 6 * m)
    (hsmall : ∀ b : ℕ, 1 ≤ b → b ≤ 5 →
      (subgroupBoundS 2 b) ^ 4 ≤ c ^ 4 * (2 : ℝ) ^ (b ^ 2 + m * b))
    (hlarge : 7.3722 ≤ c * (2 : ℝ) ^ k) :
    subgroupBoundS 2 a ≤ c * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
  have hpow_le : (2 : ℝ) ^ (m + a) ≤ (r : ℝ) := by
    have hnat : 2 ^ (m + a) ≤ r := by rwa [pow_add]
    exact_mod_cast hnat
  have hlog : (m : ℝ) + (a : ℝ) ≤ Real.logb 2 (r : ℝ) := by
    calc (m : ℝ) + (a : ℝ)
        = ((m + a : ℕ) : ℝ) * Real.logb 2 2 := by
          rw [Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add]
      _ = Real.logb 2 ((2 : ℝ) ^ (m + a)) := (Real.logb_pow 2 2 (m + a)).symm
      _ ≤ Real.logb 2 (r : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
  have hexp : ((a : ℝ) ^ 2 + (m : ℝ) * (a : ℝ)) / 4 ≤
      (a : ℝ) * Real.logb 2 (r : ℝ) / 4 := by
    have hmul : (a : ℝ) * ((m : ℝ) + (a : ℝ)) ≤ (a : ℝ) * Real.logb 2 (r : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg a)
    linarith [sq (a : ℝ)]
  have hrpow : (2 : ℝ) ^ (((a : ℝ) ^ 2 + (m : ℝ) * (a : ℝ)) / 4) ≤
      (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  suffices h : subgroupBoundS 2 a ≤ c * (2 : ℝ) ^ (((a : ℝ) ^ 2 + (m : ℝ) * (a : ℝ)) / 4) by
    exact h.trans (mul_le_mul_of_nonneg_left hrpow hc)
  rcases lt_or_ge a 6 with ha6 | ha6
  · have h4 : (subgroupBoundS 2 a) ^ 4 ≤
        (c * (2 : ℝ) ^ (((a : ℝ) ^ 2 + (m : ℝ) * (a : ℝ)) / 4)) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have hexp4 : ((a : ℝ) ^ 2 + (m : ℝ) * (a : ℝ)) / 4 * (4 : ℕ) =
          ((a ^ 2 + m * a : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp4, Real.rpow_natCast]
      exact hsmall a ha (by omega)
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
  · rw [subgroupBoundS_of_six_le ha6]
    have hka : (k : ℝ) ≤ (m : ℝ) * (a : ℝ) / 4 := by
      have hkm' : (4 : ℝ) * (k : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hkm
      have ha6' : (6 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha6
      nlinarith
    have hexp_ge : (a : ℝ) ^ 2 / 4 + (k : ℝ) ≤ ((a : ℝ) ^ 2 + (m : ℝ) * (a : ℝ)) / 4 := by
      linarith
    calc subgroupBoundConst 2 * (2 : ℝ) ^ ((a : ℝ) ^ 2 / 4)
        ≤ 7.3722 * (2 : ℝ) ^ ((a : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right subgroupBoundConst_two_lt.le (by positivity)
      _ ≤ (c * (2 : ℝ) ^ k) * (2 : ℝ) ^ ((a : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = c * (2 : ℝ) ^ ((a : ℝ) ^ 2 / 4 + (k : ℝ)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
          ring
      _ ≤ c * (2 : ℝ) ^ (((a : ℝ) ^ 2 + (m : ℝ) * (a : ℝ)) / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge) hc

/-- Refined $p = 2$ subgroup bound when $16 \cdot 2^a \le r$: for every $a \ge 1$,
$S(2, a) \le 0.85 \cdot 2^{a \log_2(r) / 4}$. -/
theorem subgroupBoundS_two_le_of_sixteen_mul_le {a r : ℕ} (ha : 1 ≤ a) (hr : 16 * 2 ^ a ≤ r) :
    subgroupBoundS 2 a ≤ 0.85 * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
  have hr' : 2 ^ 4 * 2 ^ a ≤ r := by simpa using hr
  refine subgroupBoundS_two_le_of_two_pow_mul_le (k := 6) (by norm_num) ha hr' (by decide)
    (fun b hb1 hb5 ↦ ?_) (by norm_num)
  interval_cases b <;> norm_num

/-- Refined $p = 2$ subgroup bound when $16384 \cdot 2^a \le r$ (i.e., $2^{14} \cdot 2^a \le r$):
for every $a \ge 1$, $S(2, a) \le 0.15 \cdot 2^{a \log_2(r) / 4}$. -/
theorem subgroupBoundS_two_le_of_pow_fourteen_mul_le {a r : ℕ} (ha : 1 ≤ a)
    (hr : 16384 * 2 ^ a ≤ r) :
    subgroupBoundS 2 a ≤ 0.15 * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
  have hr' : 2 ^ 14 * 2 ^ a ≤ r := by
    have h14 : (2 : ℕ) ^ 14 = 16384 := by norm_num
    rwa [h14]
  refine subgroupBoundS_two_le_of_two_pow_mul_le (k := 21) (by norm_num) ha hr' (by decide)
    (fun b hb1 hb5 ↦ ?_) (by norm_num)
  interval_cases b <;> norm_num

/-! ### Source discrepancies formalizations and counterexamples -/

/-- The literal piecewise function printed in the source display equation for $S(p, a)$, which
agrees with `subgroupBoundS` for $a \le 5$ and uses the misprinted exponent $a^2 / 2$ instead of
$a^2 / 4$ for $a \ge 6$. -/
noncomputable def literalSubgroupBoundS (p a : ℕ) : ℝ :=
  if a ≤ 5 then subgroupBoundS p a
  else subgroupBoundConst p * (p : ℝ) ^ ((a : ℝ) ^ 2 / 2)

/-- Definitional unfolding of `literalSubgroupBoundS`. -/
theorem literalSubgroupBoundS_def (p a : ℕ) :
    literalSubgroupBoundS p a =
      if a ≤ 5 then subgroupBoundS p a
      else subgroupBoundConst p * (p : ℝ) ^ ((a : ℝ) ^ 2 / 2) := by rfl

/-- For $a \le 5$, `literalSubgroupBoundS p a` agrees with `subgroupBoundS p a`. -/
@[simp, grind =]
theorem literalSubgroupBoundS_of_le_five {p a : ℕ} (ha : a ≤ 5) :
    literalSubgroupBoundS p a = subgroupBoundS p a := by
  simp only [literalSubgroupBoundS_def, ha, ↓reduceIte]

/-- For $a \ge 6$, `literalSubgroupBoundS p a` evaluates to the literally printed expression
$c(p) p^{a^2 / 2}$. -/
@[simp, grind =]
theorem literalSubgroupBoundS_of_six_le {p a : ℕ} (ha : 6 ≤ a) :
    literalSubgroupBoundS p a = subgroupBoundConst p * (p : ℝ) ^ ((a : ℝ) ^ 2 / 2) := by
  have hnot : ¬ a ≤ 5 := by omega
  simp only [literalSubgroupBoundS_def, hnot, ↓reduceIte]

/-- Counterexample refuting the divisibility bound under the literal exponent $a^2 / 2$: at
$(p, a, r) = (2, 6, 64)$, $p$ is prime, $a \ge 1$, $r > 0$, and $p^a \mid r$, yet
`literalSubgroupBoundS 2 6` strictly exceeds $7.3722 \cdot 2^{6 \log_2(64) / 4}$. -/
theorem not_literalSubgroupBoundS_le_mul_rpow :
    ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ 0 < r ∧ p ^ a ∣ r ∧
      ¬ literalSubgroupBoundS p a ≤ 7.3722 * (p : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) := by
  refine ⟨2, 6, 64, Nat.prime_two, by decide, by decide, by decide, ?_⟩
  rw [literalSubgroupBoundS_of_six_le (by decide), subgroupBoundConst_def]
  have hlog64 : Real.logb 2 (64 : ℝ) = 6 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlhs : ((6 : ℕ) : ℝ) ^ 2 / 2 = ((18 : ℕ) : ℝ) := by norm_num
  have hrhs : ((6 : ℕ) : ℝ) * Real.logb 2 ((64 : ℕ) : ℝ) / 4 = ((9 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat, Nat.cast_ofNat, hlog64]
    norm_num
  rw [hlhs, hrhs, Nat.cast_ofNat, Real.rpow_natCast, Real.rpow_natCast]
  have hc2 : 1 < qBinomConst 2 := one_lt_qBinomConst_two
  intro hle
  linarith [by norm_num at hle; exact hle]

end Papers.arxiv_2210_02972
