module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "Tur\'an
   Inequalities for Infinite Product Generating Functions", arXiv:2207.09409,
   https://arxiv.org/abs/2207.09409, DOI: https://doi.org/10.1007/s11139-023-00763-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Class $\mathbb{D}$, Canonical Double Sequences, Radii of Convergence, and Thresholds

Foundational double-sequence carriers, convergence-radius identities, canonical examples, and
asymptotic threshold functions for Bernhard Heim and Markus Neuhauser, *Turán Inequalities for
Infinite Product Generating Functions* (`arXiv:2207.09409`):

1. **Normalized arithmetic functions and power-series radii**: `IsNormalizedArithFun`, power
   sequences $\psi_d(n) = n^d$ (`psiSeq`), divisor-power sums $\sigma_d(n) = \sum_{\ell \mid n}
   \ell^d$ (`sigmaSeq`), shifted and logarithmic formal multilinear series (`shiftedGenSeries`,
   `logGenSeries`), and equality of their Cauchy–Hadamard radii
   (`radius_logGenSeries_eq_shiftedGenSeries`).
2. **Double-sequence class $\mathbb{D}$**: `MemClassD`, canonical inhabitants `memClassD_psiSeq`
   and `memClassD_sigmaSeq` (each with convergence radius `1`), upper bound `R ≤ 1`
   (`MemClassD.radius_logGenSeries_one_le_one`), strong multiplicative domination
   (`HasStrongDomination`), and the extremal boundary sequence `extremalClassDSeq`.
3. **Explicit asymptotic thresholds modulo $3$**: `dZeroModZero`, `dZeroModOne`, and `dZeroModTwo`
   from Theorem 1.2.

## Main declarations

* `Papers.arxiv_2207_09409.IsNormalizedArithFun`, `Papers.arxiv_2207_09409.psiSeq`,
  `Papers.arxiv_2207_09409.sigmaSeq`, `Papers.arxiv_2207_09409.shiftedGenSeries`,
  `Papers.arxiv_2207_09409.logGenSeries`,
  `Papers.arxiv_2207_09409.radius_logGenSeries_eq_shiftedGenSeries`.
* `Papers.arxiv_2207_09409.MemClassD`, `Papers.arxiv_2207_09409.memClassD_psiSeq`,
  `Papers.arxiv_2207_09409.memClassD_sigmaSeq`, `Papers.arxiv_2207_09409.HasStrongDomination`,
  `Papers.arxiv_2207_09409.extremalClassDSeq`,
  `Papers.arxiv_2207_09409.memClassD_extremalClassDSeq`.
* `Papers.arxiv_2207_09409.dZeroModZero`, `Papers.arxiv_2207_09409.dZeroModOne`,
  `Papers.arxiv_2207_09409.dZeroModTwo`.

## Source correspondence

* `HN_Turan_19072022.tex` (`arXiv:2207.09409`):
  Abstract (`lines 129-144`), Section 1 Definition (`\label{condition}`, `lines 205-230`),
  and Section 1 Theorem 1.2 thresholds (`lines 332-358`).

## Formalization Notes

See `README.md#formalization-notes` for `extremalClassDSeq` and `HasStrongDomination` in
connection with the upper bounds of Proposition 4.1 (`PropositionBounds.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_09409

open Finset
open scoped BigOperators

/-! ### 1. Normalized arithmetic functions and generating-series radii -/

/-- An arithmetic function `g : ℕ → K` is normalized if `g 1 = 1`. -/
def IsNormalizedArithFun {K : Type*} [One K] (g : ℕ → K) : Prop :=
  g 1 = 1

theorem isNormalizedArithFun_def {K : Type*} [One K] (g : ℕ → K) :
    IsNormalizedArithFun g = (g 1 = 1) := by rfl

@[simp]
theorem isNormalizedArithFun_iff {K : Type*} [One K] {g : ℕ → K} :
    IsNormalizedArithFun g ↔ g 1 = 1 := by rfl

/-- The power double sequence $\psi_d(n) = n^d$ over $\mathbb{R}$. -/
def psiSeq (d n : ℕ) : ℝ :=
  (n : ℝ) ^ d

theorem psiSeq_def (d n : ℕ) : psiSeq d n = (n : ℝ) ^ d := by rfl

@[simp]
theorem psiSeq_apply (d n : ℕ) : psiSeq d n = (n : ℝ) ^ d := by rfl

/-- For every `d : ℕ`, $\psi_d(1) = 1$. -/
theorem isNormalizedArithFun_psiSeq (d : ℕ) : IsNormalizedArithFun (psiSeq d) := by
  simp

/-- The divisor-power sum double sequence $\sigma_d(n) = \sum_{\ell \mid n} \ell^d$ over
$\mathbb{R}$, delegating to `ArithmeticFunction.sigma`. -/
def sigmaSeq (d n : ℕ) : ℝ :=
  (ArithmeticFunction.sigma d n : ℝ)

theorem sigmaSeq_def (d n : ℕ) : sigmaSeq d n = (ArithmeticFunction.sigma d n : ℝ) := by rfl

@[simp]
theorem sigmaSeq_apply (d n : ℕ) : sigmaSeq d n = (ArithmeticFunction.sigma d n : ℝ) := by rfl

/-- For every `d : ℕ`, $\sigma_d(1) = 1$. -/
theorem isNormalizedArithFun_sigmaSeq (d : ℕ) : IsNormalizedArithFun (sigmaSeq d) := by
  simp [ArithmeticFunction.sigma_one]

/-- The shifted formal multilinear series $\sum_{m = 0}^\infty h(m + 1)\, q^m =
\sum_{n = 1}^\infty h(n)\, q^{n - 1}$ attached to `h : ℕ → ℝ`. -/
def shiftedGenSeries (h : ℕ → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun m ↦ h (m + 1)

theorem shiftedGenSeries_def (h : ℕ → ℝ) :
    shiftedGenSeries h = FormalMultilinearSeries.ofScalars ℝ fun m ↦ h (m + 1) := by rfl

/-- The logarithmic formal multilinear series $\sum_{n = 1}^\infty \frac{h(n)}{n}\, q^n$ attached
to `h : ℕ → ℝ` (with zero constant term at `n = 0`). -/
def logGenSeries (h : ℕ → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun n ↦ if n = 0 then 0 else h n / (n : ℝ)

theorem logGenSeries_def (h : ℕ → ℝ) :
    logGenSeries h =
      FormalMultilinearSeries.ofScalars ℝ fun n ↦ if n = 0 then 0 else h n / (n : ℝ) := by rfl

private lemma norm_shiftedGenSeries (h : ℕ → ℝ) (m : ℕ) :
    ‖shiftedGenSeries h m‖ = |h (m + 1)| := by
  simp [shiftedGenSeries]

private lemma norm_logGenSeries_succ (h : ℕ → ℝ) (m : ℕ) :
    ‖logGenSeries h (m + 1)‖ = |h (m + 1)| / ((m : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp [logGenSeries, abs_of_pos hpos]

/-- The logarithmic series $\sum_{n = 1}^\infty h(n) \frac{q^n}{n}$ and the shifted series
$\sum_{n = 1}^\infty h(n) q^{n - 1}$ have the exact same radius of convergence in `ℝ≥0∞`. -/
theorem radius_logGenSeries_eq_shiftedGenSeries (h : ℕ → ℝ) :
    (logGenSeries h).radius = (shiftedGenSeries h).radius := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr0 hr ↦ ?_
    have hrpos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr0
    obtain ⟨r', hrr', hr'lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hr'coe : (r : ℝ) < (r' : ℝ) := by exact_mod_cast hrr'
    have hsum : Summable fun n : ℕ ↦ ‖logGenSeries h n‖ * (r' : ℝ) ^ n :=
      (logGenSeries h).summable_norm_mul_pow hr'lt
    have hsum_succ : Summable fun m : ℕ ↦ (|h (m + 1)| / ((m : ℝ) + 1)) * (r' : ℝ) ^ (m + 1) :=
      ((summable_nat_add_iff 1).mpr hsum).congr fun m ↦ by rw [norm_logGenSeries_succ]
    have hr'pos : (0 : ℝ) < (r' : ℝ) := hrpos.trans hr'coe
    have hq : (r : ℝ) / (r' : ℝ) < 1 := (div_lt_one hr'pos).mpr hr'coe
    have hq0 : 0 ≤ (r : ℝ) / (r' : ℝ) := by positivity
    have hgeom : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * ((r : ℝ) / (r' : ℝ)) ^ m := by
      have h1 := summable_geometric_of_lt_one hq0 hq
      have h2 := hasSum_coe_mul_geometric_of_norm_lt_one
        (by rwa [Real.norm_of_nonneg hq0] : ‖(r : ℝ) / (r' : ℝ)‖ < 1)
      exact (h2.summable.add h1).congr fun m ↦ by ring
    obtain ⟨C, hC⟩ := hgeom.tendsto_atTop_zero.bddAbove_range
    refine (shiftedGenSeries h).le_radius_of_summable_norm (r := r) ?_
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      (hsum_succ.mul_left ((max C 0) / (r' : ℝ)))
    rw [norm_shiftedGenSeries]
    have hm : ((m : ℝ) + 1) * ((r : ℝ) / (r' : ℝ)) ^ m ≤ max C 0 :=
      (hC ⟨m, rfl⟩).trans (le_max_left C 0)
    have hpow : (r : ℝ) ^ m = ((r : ℝ) / (r' : ℝ)) ^ m * (r' : ℝ) ^ m := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hr'pos.ne')]
    calc |h (m + 1)| * (r : ℝ) ^ m
        = (|h (m + 1)| / ((m : ℝ) + 1)) * (r' : ℝ) ^ m *
            (((m : ℝ) + 1) * ((r : ℝ) / (r' : ℝ)) ^ m) := by
          rw [hpow]; field_simp
      _ ≤ (|h (m + 1)| / ((m : ℝ) + 1)) * (r' : ℝ) ^ m * max C 0 := by
          gcongr
      _ = (max C 0 / (r' : ℝ)) * ((|h (m + 1)| / ((m : ℝ) + 1)) * (r' : ℝ) ^ (m + 1)) := by
          rw [pow_succ]; field_simp
  · refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr ↦ ?_
    have hsum : Summable fun m : ℕ ↦ ‖shiftedGenSeries h m‖ * (r : ℝ) ^ m :=
      (shiftedGenSeries h).summable_norm_mul_pow hr
    refine (logGenSeries h).le_radius_of_summable_norm (r := r) ?_
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) (hsum.mul_left (r : ℝ))
    rw [norm_logGenSeries_succ, norm_shiftedGenSeries, pow_succ]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv : |h (m + 1)| / ((m : ℝ) + 1) ≤ |h (m + 1)| :=
      div_le_self (abs_nonneg _) hm1
    calc (|h (m + 1)| / ((m : ℝ) + 1)) * ((r : ℝ) ^ m * (r : ℝ))
        ≤ |h (m + 1)| * ((r : ℝ) ^ m * (r : ℝ)) := by gcongr
      _ = (r : ℝ) * (|h (m + 1)| * (r : ℝ) ^ m) := by ring

/-! ### 2. The double-sequence class $\mathbb{D}$ and canonical inhabitants -/

/-- The class $\mathbb{D}$ of real double sequences $\{g_d(n)\}_{d, n \ge 1}$ with normalization
$g_d(1) = 1$, positive radius of convergence at $q = 0$ for every $d \ge 1$, and
$0 \le g_d(n) - n^d \le g_1(n) (n - 1)^{d - 1}$ for all $d, n \ge 1$. -/
def MemClassD (g : ℕ → ℕ → ℝ) : Prop :=
  (∀ d, 1 ≤ d → g d 1 = 1) ∧
  (∀ d, 1 ≤ d → 0 < (shiftedGenSeries (g d)).radius) ∧
  (∀ d n, 1 ≤ d → 1 ≤ n →
    0 ≤ g d n - (n : ℝ) ^ d ∧
    g d n - (n : ℝ) ^ d ≤ g 1 n * ((n : ℝ) - 1) ^ (d - 1))

theorem memClassD_def (g : ℕ → ℕ → ℝ) :
    MemClassD g =
      ((∀ d, 1 ≤ d → g d 1 = 1) ∧
      (∀ d, 1 ≤ d → 0 < (shiftedGenSeries (g d)).radius) ∧
      (∀ d n, 1 ≤ d → 1 ≤ n →
        0 ≤ g d n - (n : ℝ) ^ d ∧
        g d n - (n : ℝ) ^ d ≤ g 1 n * ((n : ℝ) - 1) ^ (d - 1))) := by rfl

/-- Normalization $g_d(1) = 1$ for $g \in \mathbb{D}$ and $d \ge 1$. -/
theorem MemClassD.apply_one {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ} (hd : 1 ≤ d) :
    g d 1 = 1 :=
  hg.1 d hd

/-- Every row $g_d$ ($d \ge 1$) of $g \in \mathbb{D}$ is a normalized arithmetic function. -/
theorem MemClassD.isNormalizedArithFun {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ} (hd : 1 ≤ d) :
    IsNormalizedArithFun (g d) :=
  hg.apply_one hd

/-- Positive radius of convergence of $\sum_{n \ge 1} g_d(n) q^{n - 1}$ for $g \in \mathbb{D}$. -/
theorem MemClassD.radius_shiftedGenSeries_pos {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ}
    (hd : 1 ≤ d) : 0 < (shiftedGenSeries (g d)).radius :=
  hg.2.1 d hd

/-- Positive radius of convergence of $\sum_{n \ge 1} g_d(n) q^n / n$ for $g \in \mathbb{D}$. -/
theorem MemClassD.radius_logGenSeries_pos {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ}
    (hd : 1 ≤ d) : 0 < (logGenSeries (g d)).radius := by
  rw [radius_logGenSeries_eq_shiftedGenSeries]
  exact hg.radius_shiftedGenSeries_pos hd

/-- Lower bound $0 \le g_d(n) - n^d$ for $g \in \mathbb{D}$ and $d, n \ge 1$. -/
theorem MemClassD.sub_pow_nonneg {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d n : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) : 0 ≤ g d n - (n : ℝ) ^ d :=
  (hg.2.2 d n hd hn).1

/-- Lower bound $n^d \le g_d(n)$ for $g \in \mathbb{D}$ and $d, n \ge 1$. -/
theorem MemClassD.pow_le {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d n : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) : (n : ℝ) ^ d ≤ g d n :=
  sub_nonneg.mp (hg.sub_pow_nonneg hd hn)

/-- Upper bound $g_d(n) - n^d \le g_1(n) (n - 1)^{d - 1}$ for $g \in \mathbb{D}$. -/
theorem MemClassD.sub_pow_le {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d n : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) : g d n - (n : ℝ) ^ d ≤ g 1 n * ((n : ℝ) - 1) ^ (d - 1) :=
  (hg.2.2 d n hd hn).2

/-- Upper bound $g_d(n) \le n^d + g_1(n) (n - 1)^{d - 1}$ for $g \in \mathbb{D}$. -/
theorem MemClassD.le_pow_add {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d n : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) : g d n ≤ (n : ℝ) ^ d + g 1 n * ((n : ℝ) - 1) ^ (d - 1) := by
  linarith [hg.sub_pow_le hd hn]

/-- For $g \in \mathbb{D}$ and $n \ge 1$, $n \le g_1(n)$. -/
theorem MemClassD.natCast_le_one {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ g 1 n := by
  simpa using hg.pow_le le_rfl hn

/-- Strict positivity $0 < g_d(n)$ for $g \in \mathbb{D}$ and $d, n \ge 1$. -/
theorem MemClassD.pos {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    0 < g d n :=
  lt_of_lt_of_le (by positivity) (hg.pow_le hd hn)

/-- Nonnegativity $0 \le g_d(n)$ for $g \in \mathbb{D}$ and $d, n \ge 1$. -/
theorem MemClassD.nonneg {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d n : ℕ} (hd : 1 ≤ d)
    (hn : 1 ≤ n) : 0 ≤ g d n :=
  (hg.pos hd hn).le

/-- Every sequence in $\mathbb{D}$ satisfies $(n : ℝ) \le g_1(n)$, so $\sum_{n \ge 1} g_1(n) q^n/n$
diverges at $q = 1$ and therefore has radius of convergence at most $1$. -/
theorem MemClassD.radius_logGenSeries_one_le_one {g : ℕ → ℕ → ℝ} (hg : MemClassD g) :
    (logGenSeries (g 1)).radius ≤ 1 := by
  rw [radius_logGenSeries_eq_shiftedGenSeries]
  by_contra hlt
  push Not at hlt
  have hsum : Summable fun m : ℕ ↦ ‖shiftedGenSeries (g 1) m‖ * ((1 : NNReal) : ℝ) ^ m :=
    (shiftedGenSeries (g 1)).summable_norm_mul_pow hlt
  have hge : ∀ m : ℕ, (1 : ℝ) ≤ ‖shiftedGenSeries (g 1) m‖ * ((1 : NNReal) : ℝ) ^ m := by
    intro m
    rw [norm_shiftedGenSeries, NNReal.coe_one, one_pow, mul_one]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact hm1.trans ((hg.natCast_le_one (Nat.succ_pos m)).trans (le_abs_self _))
  have htend := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
  linarith [hge N]

private lemma radius_shiftedGenSeries_eq_one_of_poly_bound {h : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (hlo : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ |h n|)
    (hhi : ∀ n : ℕ, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ d) :
    (shiftedGenSeries h).radius = 1 := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hsum := (shiftedGenSeries h).summable_norm_mul_pow (r := 1) hlt
    have htend := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, norm_shiftedGenSeries, NNReal.coe_one, one_pow, mul_one,
      abs_of_nonneg (abs_nonneg _)] at hN'
    linarith [hlo (N + 1) (Nat.succ_pos N)]
  · refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr0 hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr0
    refine (shiftedGenSeries h).le_radius_of_summable_norm (r := r) ?_
    have hpow : Summable fun n : ℕ ↦ ((n : ℝ) ^ d) * (r : ℝ) ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg r.coe_nonneg])
    have hpow_succ : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ d) * (r : ℝ) ^ (m + 1) :=
      (summable_nat_add_iff 1).mpr hpow
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      (hpow_succ.mul_left (C / (r : ℝ)))
    rw [norm_shiftedGenSeries]
    calc |h (m + 1)| * (r : ℝ) ^ m
        ≤ (C * ((m + 1 : ℕ) : ℝ) ^ d) * (r : ℝ) ^ m := by
          gcongr; exact hhi (m + 1) (Nat.succ_pos m)
      _ = (C / (r : ℝ)) * ((((m + 1 : ℕ) : ℝ) ^ d) * (r : ℝ) ^ (m + 1)) := by
          rw [pow_succ]; field_simp

/-- For every `d : ℕ`, the shifted power series of $\psi_d(n) = n^d$ has radius of convergence
equal to `1`. -/
theorem radius_shiftedGenSeries_psiSeq (d : ℕ) :
    (shiftedGenSeries (psiSeq d)).radius = 1 := by
  refine radius_shiftedGenSeries_eq_one_of_poly_bound (C := 1) (d := d) (fun n hn ↦ ?_)
    (fun n _ ↦ ?_)
  · rw [psiSeq_apply, abs_of_nonneg (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast hn)
  · rw [psiSeq_apply, abs_of_nonneg (by positivity), one_mul]

/-- The power double sequence $\psi_d(n) = n^d$ belongs to $\mathbb{D}$. -/
theorem memClassD_psiSeq : MemClassD psiSeq := by
  refine ⟨fun d _ ↦ by simp, fun d _ ↦ ?_, fun d n _ hn ↦ ?_⟩
  · rw [radius_shiftedGenSeries_psiSeq]; exact zero_lt_one
  · rw [psiSeq_apply, psiSeq_apply, pow_one, sub_self]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact ⟨le_rfl, by positivity⟩

/-- For every `d : ℕ`, the shifted power series of $\sigma_d(n)$ has radius of convergence `1`. -/
theorem radius_shiftedGenSeries_sigmaSeq (d : ℕ) :
    (shiftedGenSeries (sigmaSeq d)).radius = 1 := by
  refine radius_shiftedGenSeries_eq_one_of_poly_bound (C := 1) (d := d + 1) (fun n hn ↦ ?_)
    (fun n _ ↦ ?_)
  · rw [sigmaSeq_apply, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    have hpos : 0 < ArithmeticFunction.sigma d n := by
      rw [pos_iff_ne_zero]
      exact mt ArithmeticFunction.sigma_eq_zero.mp (by omega)
    exact_mod_cast hpos
  · rw [sigmaSeq_apply, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), one_mul]
    exact_mod_cast ArithmeticFunction.sigma_le_pow_succ d n

/-- The divisor-power sum double sequence $\sigma_d(n) = \sum_{\ell \mid n} \ell^d$ belongs to
$\mathbb{D}$. -/
theorem memClassD_sigmaSeq : MemClassD sigmaSeq := by
  refine ⟨fun d _ ↦ by simp [ArithmeticFunction.sigma_one], fun d _ ↦ ?_, fun d n hd hn ↦ ?_⟩
  · rw [radius_shiftedGenSeries_sigmaSeq]; exact zero_lt_one
  · have hmem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
    have hcast : ∀ k : ℕ, sigmaSeq k n - (n : ℝ) ^ k =
        ∑ ℓ ∈ n.divisors.erase n, (ℓ : ℝ) ^ k := by
      intro k
      rw [sigmaSeq_apply, ArithmeticFunction.sigma_apply]
      push_cast
      linarith [Finset.add_sum_erase n.divisors (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ k) hmem]
    rw [hcast d]
    refine ⟨Finset.sum_nonneg fun ℓ _ ↦ by positivity, ?_⟩
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcast1 : sigmaSeq 1 n = ∑ ℓ ∈ n.divisors, (ℓ : ℝ) := by
      rw [sigmaSeq_apply, ArithmeticFunction.sigma_apply]; simp
    calc ∑ ℓ ∈ n.divisors.erase n, (ℓ : ℝ) ^ d
        ≤ ∑ ℓ ∈ n.divisors.erase n, (ℓ : ℝ) * ((n : ℝ) - 1) ^ (d - 1) := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          have hne : ℓ ≠ n := (Finset.mem_erase.mp hℓ).1
          have hle : ℓ ≤ n :=
            Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (Finset.mem_erase.mp hℓ).2).1
          have hℓlt : (ℓ : ℝ) ≤ (n : ℝ) - 1 := by
            have : ℓ ≤ n - 1 := by omega
            exact (Nat.cast_le.mpr this).trans (by rw [Nat.cast_sub hn]; norm_num)
          have hpow : (ℓ : ℝ) ^ d = (ℓ : ℝ) * (ℓ : ℝ) ^ (d - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
          rw [hpow]
          gcongr
      _ = (∑ ℓ ∈ n.divisors.erase n, (ℓ : ℝ)) * ((n : ℝ) - 1) ^ (d - 1) := by
          rw [Finset.sum_mul]
      _ ≤ sigmaSeq 1 n * ((n : ℝ) - 1) ^ (d - 1) := by
          rw [hcast1]
          gcongr
          exact Finset.erase_subset n n.divisors

/-- Strengthened upper-growth condition $g_d(n) - n^d \le (g_1(n) - n)(n - 1)^{d - 1}$, satisfied
by both $\psi_d$ and $\sigma_d$, under which the exact upper bounds of Proposition 4.1 hold for all
$d \ge 1$. -/
def HasStrongDomination (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ d n, 1 ≤ d → 1 ≤ n → g d n - (n : ℝ) ^ d ≤ (g 1 n - (n : ℝ)) * ((n : ℝ) - 1) ^ (d - 1)

theorem hasStrongDomination_def (g : ℕ → ℕ → ℝ) :
    HasStrongDomination g =
      (∀ d n, 1 ≤ d → 1 ≤ n →
        g d n - (n : ℝ) ^ d ≤ (g 1 n - (n : ℝ)) * ((n : ℝ) - 1) ^ (d - 1)) := by rfl

/-- The power sequence $\psi_d$ satisfies `HasStrongDomination`. -/
theorem hasStrongDomination_psiSeq : HasStrongDomination psiSeq := by
  intro d n _ _
  simp

/-- The divisor-sum sequence $\sigma_d$ satisfies `HasStrongDomination`. -/
theorem hasStrongDomination_sigmaSeq : HasStrongDomination sigmaSeq := by
  intro d n hd hn
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hcast : ∀ k : ℕ, sigmaSeq k n - (n : ℝ) ^ k =
      ∑ ℓ ∈ n.divisors.erase n, (ℓ : ℝ) ^ k := by
    intro k
    rw [sigmaSeq_apply, ArithmeticFunction.sigma_apply]
    push_cast
    linarith [Finset.add_sum_erase n.divisors (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ k) hmem]
  have h1 := hcast d
  have h2 := hcast 1
  simp only [pow_one] at h2
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  have hne : ℓ ≠ n := (Finset.mem_erase.mp hℓ).1
  have hle : ℓ ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (Finset.mem_erase.mp hℓ).2).1
  have hℓlt : (ℓ : ℝ) ≤ (n : ℝ) - 1 := by
    have : ℓ ≤ n - 1 := by omega
    exact (Nat.cast_le.mpr this).trans (by rw [Nat.cast_sub hn]; norm_num)
  conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  gcongr

/-- Under `MemClassD g` and `HasStrongDomination g`, $g_d(n) \le g_1(n)\, n^{d - 1}$ for all
$d, n \ge 1$. -/
theorem HasStrongDomination.le_mul_pow {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    (hstrong : HasStrongDomination g) {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    g d n ≤ g 1 n * (n : ℝ) ^ (d - 1) := by
  have h1 : 0 ≤ g 1 n - (n : ℝ) := sub_nonneg.mpr (hg.natCast_le_one hn)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow : ((n : ℝ) - 1) ^ (d - 1) ≤ (n : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ hn1 (by linarith) (d - 1)
  have hnd : (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  calc g d n ≤ (n : ℝ) ^ d + (g 1 n - (n : ℝ)) * ((n : ℝ) - 1) ^ (d - 1) := by
        linarith [hstrong d n hd hn]
    _ ≤ (n : ℝ) * (n : ℝ) ^ (d - 1) + (g 1 n - (n : ℝ)) * (n : ℝ) ^ (d - 1) := by
        rw [hnd]; gcongr
    _ = g 1 n * (n : ℝ) ^ (d - 1) := by ring

/-- The extremal boundary sequence in $\mathbb{D}$ defined by $g_1(n) = n$ and
$g_d(n) = n^d + n(n - 1)^{d - 1}$ for $d \ge 2$ (and $n$ for $d = 0$). -/
def extremalClassDSeq (d n : ℕ) : ℝ :=
  if d ≤ 1 then (n : ℝ) else (n : ℝ) ^ d + (n : ℝ) * ((n : ℝ) - 1) ^ (d - 1)

theorem extremalClassDSeq_def (d n : ℕ) :
    extremalClassDSeq d n =
      if d ≤ 1 then (n : ℝ) else (n : ℝ) ^ d + (n : ℝ) * ((n : ℝ) - 1) ^ (d - 1) := by rfl

@[simp]
theorem extremalClassDSeq_one_left (n : ℕ) : extremalClassDSeq 1 n = (n : ℝ) := by
  simp [extremalClassDSeq]

theorem extremalClassDSeq_of_two_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    extremalClassDSeq d n = (n : ℝ) ^ d + (n : ℝ) * ((n : ℝ) - 1) ^ (d - 1) := by
  rw [extremalClassDSeq_def, ite_eq_right (by omega)]

/-- The extremal boundary sequence `extremalClassDSeq` belongs to $\mathbb{D}$. -/
theorem memClassD_extremalClassDSeq : MemClassD extremalClassDSeq := by
  refine ⟨fun d _ ↦ ?_, fun d hd ↦ ?_, fun d n _ hn ↦ ?_⟩
  · by_cases hd1 : d ≤ 1
    · simp [extremalClassDSeq, hd1]
    · rw [extremalClassDSeq_of_two_le (by omega)]
      have hne : d - 1 ≠ 0 := by omega
      simp [zero_pow hne]
  · have hrad : (shiftedGenSeries (extremalClassDSeq d)).radius = 1 := by
      refine radius_shiftedGenSeries_eq_one_of_poly_bound (C := 2) (d := d) (fun n hn ↦ ?_)
        (fun n hn ↦ ?_)
      · by_cases hd1 : d ≤ 1
        · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          simp only [extremalClassDSeq, hd1, ↓reduceIte, abs_of_nonneg hn0]
          exact_mod_cast hn
        · rw [extremalClassDSeq_of_two_le (by omega)]
          have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hpos : 0 ≤ (n : ℝ) ^ d + (n : ℝ) * ((n : ℝ) - 1) ^ (d - 1) := by positivity
          rw [abs_of_nonneg hpos]
          have h1 : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hn)
          have h2 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) ^ (d - 1) := by positivity
          linarith
      · by_cases hd1 : d ≤ 1
        · have hd_eq : d = 1 := by omega
          subst hd_eq
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          rw [extremalClassDSeq_one_left, pow_one, abs_of_nonneg hn0]
          linarith
        · rw [extremalClassDSeq_of_two_le (by omega)]
          have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hpos : 0 ≤ (n : ℝ) ^ d + (n : ℝ) * ((n : ℝ) - 1) ^ (d - 1) := by positivity
          rw [abs_of_nonneg hpos]
          have hpow : ((n : ℝ) - 1) ^ (d - 1) ≤ (n : ℝ) ^ (d - 1) :=
            pow_le_pow_left₀ hn1 (by linarith) (d - 1)
          have hnd : (n : ℝ) * (n : ℝ) ^ (d - 1) = (n : ℝ) ^ d := by
            conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
          calc (n : ℝ) ^ d + (n : ℝ) * ((n : ℝ) - 1) ^ (d - 1)
              ≤ (n : ℝ) ^ d + (n : ℝ) * (n : ℝ) ^ (d - 1) := by gcongr
            _ = 2 * (n : ℝ) ^ d := by rw [hnd]; ring
    rw [hrad]; exact zero_lt_one
  · have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    by_cases hd1 : d ≤ 1
    · have hd_eq : d = 1 := by omega
      subst hd_eq
      simp only [extremalClassDSeq_one_left, pow_one, sub_self, Nat.sub_self, pow_zero, mul_one]
      exact ⟨le_rfl, Nat.cast_nonneg n⟩
    · rw [extremalClassDSeq_of_two_le (by omega), extremalClassDSeq_one_left]
      have hterm : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) ^ (d - 1) := by positivity
      exact ⟨by linarith, by linarith⟩

/-! ### 3. Explicit asymptotic thresholds modulo $3$ -/

/-- The explicit $d$-threshold $d_0(n, x)$ in the case $n \equiv 0 \pmod{3}$ (`Theorem 1.2(i)`). -/
def dZeroModZero (n : ℕ) (x r : ℝ) : ℝ :=
  1 + 2 * (n : ℝ) / (3 * Real.log (9 / 8)) *
    (Real.log ((n : ℝ) / 3) - Real.log x - 3 * Real.log r)

theorem dZeroModZero_def (n : ℕ) (x r : ℝ) :
    dZeroModZero n x r =
      1 + 2 * (n : ℝ) / (3 * Real.log (9 / 8)) *
        (Real.log ((n : ℝ) / 3) - Real.log x - 3 * Real.log r) := by rfl

/-- The explicit $d$-threshold $d_0(n, x)$ in the case $n \equiv 1 \pmod{3}$ (`Theorem 1.2(ii)`). -/
def dZeroModOne (n : ℕ) (x r : ℝ) : ℝ :=
  1 + 2 * (n : ℝ) / (3 * Real.log (9 / 8)) *
    (Real.log (((n : ℝ) - 1) / 3) - Real.log x - 3 * Real.log r)

theorem dZeroModOne_def (n : ℕ) (x r : ℝ) :
    dZeroModOne n x r =
      1 + 2 * (n : ℝ) / (3 * Real.log (9 / 8)) *
        (Real.log (((n : ℝ) - 1) / 3) - Real.log x - 3 * Real.log r) := by rfl

/-- The explicit $d$-threshold $d_0(n, x)$ in the case $n \equiv 2 \pmod{3}$
(`Theorem 1.2(iii)`). -/
def dZeroModTwo (n : ℕ) (x r : ℝ) : ℝ :=
  1 + 1 / Real.log (9 / 8) *
    (-Real.log (((n : ℝ) - 2) / (3 * (n : ℝ) + 3) * (1 / x + 1 / 2) - 1 / 3) +
      ((n : ℝ) - 2) / 3 * Real.log (((n : ℝ) - 2) / 3) -
      ((n : ℝ) + 1) / 3 * Real.log x -
      (n : ℝ) * Real.log r)

theorem dZeroModTwo_def (n : ℕ) (x r : ℝ) :
    dZeroModTwo n x r =
      1 + 1 / Real.log (9 / 8) *
        (-Real.log (((n : ℝ) - 2) / (3 * (n : ℝ) + 3) * (1 / x + 1 / 2) - 1 / 3) +
          ((n : ℝ) - 2) / 3 * Real.log (((n : ℝ) - 2) / 3) -
          ((n : ℝ) + 1) / 3 * Real.log x -
          (n : ℝ) * Real.log r) := by rfl

end Papers.arxiv_2207_09409
