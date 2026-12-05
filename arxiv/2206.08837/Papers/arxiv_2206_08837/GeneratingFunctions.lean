module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank,
   "Moment Generating Stirling Numbers and Applications", arXiv:2206.08837,
   https://arxiv.org/abs/2206.08837. Original paper copyright (c) 2022 Ludwig Frank,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Papers.arxiv_2206_08837.FirstKind

/-!
# Moment Generating Stirling Numbers: Formal and Convergent Generating Functions

Second part of Section 2.2 (*Advanced Topics*, lines 439--493) of Ludwig Frank,
*Moment Generating Stirling Numbers and Applications* (`arXiv:2206.08837`), establishing the formal
and convergent ordinary, exponential, double exponential, binomial, and mixed
exponential-binomial generating functions for $b_{i, j, k}$.

## Main declarations

- **Formal generating series**: `PowerSeries.momentStirlingSecondOgf`,
  `PowerSeries.momentStirlingSecondEgf`,
  `PowerSeries.one_sub_mul_prod_mul_momentStirlingSecondOgf`,
  `PowerSeries.momentStirlingSecondEgf_eq`.
- **Convergent real generating functions & errata witnesses (Eqs. `\label{a39}`--`\label{a44}`)**:
  `hasSum_momentStirlingSecond_mul_pow`, `hasSum_momentStirlingSecond_div_factorial`,
  `hasSum_prod_momentStirlingSecond_div_factorial`,
  `hasSum_prod_momentStirlingSecond_second_div_factorial`,
  `hasSum_momentStirlingSecond_mul_ringChoose`,
  `hasSum_iterated_momentStirlingSecond_div_factorial_mul_ringChoose`,
  `hasSum_prod_momentStirlingSecond_div_factorial_mul_natCast_ringChoose`,
  `hasSum_prod_momentStirlingSecond_div_factorial_mul_ringChoose_of_lt_one`,
  `erratum_generating_a42_counterexample`, `erratum_generating_a43_counterexample`,
  `erratum_generating_a44_counterexample`.

## Source correspondence

Source file: `main.tex`, Section 2.2 (lines 439--493):

- Eqs. `\label{a39}`--`\label{a41}` (lines 443--455):
  `PowerSeries.momentStirlingSecondOgf`, `PowerSeries.momentStirlingSecondOgf_def`,
  `PowerSeries.coeff_momentStirlingSecondOgf`,
  `PowerSeries.one_sub_mul_prod_mul_momentStirlingSecondOgf`,
  `hasSum_momentStirlingSecond_mul_pow`, `tsum_momentStirlingSecond_mul_pow`,
  `PowerSeries.momentStirlingSecondEgf`, `PowerSeries.momentStirlingSecondEgf_def`,
  `PowerSeries.coeff_momentStirlingSecondEgf`, `PowerSeries.momentStirlingSecondEgf_eq`,
  `hasSum_momentStirlingSecond_div_factorial`, `tsum_momentStirlingSecond_div_factorial`,
  `hasSum_momentStirlingSecond_int_div_factorial`,
  `hasSum_prod_momentStirlingSecond_div_factorial`,
  `tsum_prod_momentStirlingSecond_div_factorial`,
  `tsum_iterated_momentStirlingSecond_div_factorial`.
- Eqs. `\label{a42}`--`\label{a44}` (lines 456--468, repaired + witnesses):
  `hasSum_prod_momentStirlingSecond_second_div_factorial`,
  `tsum_prod_momentStirlingSecond_second_div_factorial`,
  `tsum_iterated_momentStirlingSecond_second_div_factorial`,
  `hasSum_prod_momentStirlingSecond_int_second_div_factorial`,
  `erratum_generating_a42_counterexample`,
  `hasSum_momentStirlingSecond_mul_ringChoose`, `tsum_momentStirlingSecond_mul_ringChoose`,
  `erratum_generating_a43_counterexample`,
  `hasSum_iterated_momentStirlingSecond_div_factorial_mul_ringChoose`,
  `tsum_iterated_momentStirlingSecond_div_factorial_mul_ringChoose`,
  `hasSum_prod_momentStirlingSecond_div_factorial_mul_natCast_ringChoose`,
  `tsum_prod_momentStirlingSecond_div_factorial_mul_natCast_ringChoose`,
  `hasSum_prod_momentStirlingSecond_div_factorial_mul_ringChoose_of_lt_one`,
  `tsum_prod_momentStirlingSecond_div_factorial_mul_ringChoose_of_lt_one`,
  `erratum_generating_a44_counterexample`.

## Formalization Notes

In `main.tex` (lines 456--491), three generating-function evaluations contain minor
typographical slips in their closed-form right-hand sides:

1. **Eq. `\label{a42}` (lines 458--459)**: The paper writes
   $E_k(x, z) = \sum_{i, j \ge 0} b_{i, j, k} \frac{x^i}{i!} \frac{z^j}{j!} =
   e^{k z} \exp((e^x - 1) z)$. Summing first over $i$ via Eq. `\label{a40}` yields the factor
   $e^{k x}$ (independent of $j$) rather than $e^{k z}$, so the value is
   $e^{k x} \exp((e^x - 1) z)$. For $k = 1$, $x = 1$, $z = 2$, the series sums to
   $e^{2 e - 1}$, whereas the printed formula evaluates to $e^{2 e}$
   (`erratum_generating_a42_counterexample`).
2. **Eq. `\label{a43}` (lines 463 & 488--490)**: The paper writes
   $B_{i, k}(x) = \sum_{j \ge 0} b_{i, j, k} \binom{x}{j} = x^i (k + 1)^i$ by substituting
   $\sum_{j=0}^{r} \binom{x}{j} b_{r, j, 0} = x^r$ into
   $\sum_{r=0}^{i} \binom{i}{r} k^{i - r} x^r$ and writing $x^i (k + 1)^i$ instead of $(x + k)^i$
   (compare Eq. `\label{a7a}`). For $i = 1$, $k = 1$, $x = 2$, the series equals
   $x + k = 3$, whereas $x^1 (k + 1)^1 = 4$ (`erratum_generating_a43_counterexample`).
3. **Eq. `\label{a44}` (lines 467 & 491)**: Propagating Eq. `\label{a43}` into the
   exponential series in $y$, the paper writes
   $EB_k(x, y) = \sum_{i, j \ge 0} b_{i, j, k} \frac{y^i}{i!} \binom{x}{j} = e^{(k + 1) x y}$.
   Using the repaired inner sum $(x + k)^i$, the iterated series sums unconditionally to
   $e^{(x + k) y}$ for all $k, x, y \in \mathbb{R}$, and the joint `ℕ × ℕ` series converges
   absolutely to $e^{(x + k) y}$ whenever $x \in \mathbb{N}$ or $e^{|y|} - 1 < 1$ (for non-natural
   $x$ and $e^{|y|} - 1 > 1$, the binomial series $\sum_j |\binom{x}{j}| (e^{|y|} - 1)^j$ diverges
   because `binomialSeries` has radius $1$). At $k = 1$, $x = 2$, $y = 1$, both the iterated and
   joint sums equal $e^3 \neq e^4$ (`erratum_generating_a44_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset PowerSeries
open Finset

/-! ### Formal ordinary and exponential generating series -/

namespace PowerSeries

/-- Formal ordinary generating series $\sum_{i \ge 0} b_{i, j, k} X^i \in R\llbracket X \rrbracket$
of the moment generating Stirling numbers of the second kind over a commutative ring $R$. -/
def momentStirlingSecondOgf {R : Type*} [CommRing R] (j : ℕ) (k : R) : R⟦X⟧ :=
  _root_.PowerSeries.mk fun i ↦ momentStirlingSecond i j k

/-- Unfolding of `PowerSeries.momentStirlingSecondOgf`. -/
theorem momentStirlingSecondOgf_def {R : Type*} [CommRing R] (j : ℕ) (k : R) :
    momentStirlingSecondOgf j k = _root_.PowerSeries.mk fun i ↦ momentStirlingSecond i j k := rfl

@[simp, grind =]
theorem coeff_momentStirlingSecondOgf {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    _root_.PowerSeries.coeff i (momentStirlingSecondOgf j k) = momentStirlingSecond i j k :=
  _root_.PowerSeries.coeff_mk _ _

private lemma one_sub_C_add_succ_mul_ogf_succ {R : Type*} [CommRing R] (j : ℕ) (k : R) :
    (1 - _root_.PowerSeries.C (k + ((j + 1 : ℕ) : R)) * _root_.PowerSeries.X) *
        momentStirlingSecondOgf (j + 1) k =
      ((j + 1 : ℕ) : R) • (_root_.PowerSeries.X * momentStirlingSecondOgf j k) := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, _root_.PowerSeries.coeff_C_mul,
      _root_.PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, coeff_momentStirlingSecondOgf,
      momentStirlingSecond_zero_succ, _root_.PowerSeries.smul_eq_C_mul,
      _root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_zero_X_mul, mul_zero]
  | succ i =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, _root_.PowerSeries.coeff_C_mul,
      _root_.PowerSeries.coeff_succ_X_mul, coeff_momentStirlingSecondOgf,
      coeff_momentStirlingSecondOgf, _root_.PowerSeries.smul_eq_C_mul,
      _root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_succ_X_mul,
      coeff_momentStirlingSecondOgf, momentStirlingSecond_succ_succ]
    push_cast; ring

/-- Formal rational ordinary generating series identity (Eq. `\label{a39}`):
$(1 - k X) \left(\prod_{r=1}^{j} (1 - (k + r) X)\right) F_{j, k}(X) = j!\, X^j$ in
$R\llbracket X \rrbracket$. -/
theorem one_sub_mul_prod_mul_momentStirlingSecondOgf {R : Type*} [CommRing R] (j : ℕ) (k : R) :
    (1 - _root_.PowerSeries.C k * _root_.PowerSeries.X) *
        (∏ r ∈ Finset.Icc 1 j, (1 - _root_.PowerSeries.C (k + (r : R)) * _root_.PowerSeries.X)) *
        momentStirlingSecondOgf j k =
      (j.factorial : R) • _root_.PowerSeries.X ^ j := by
  induction j with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.prod_empty, mul_one, Nat.factorial_zero,
      Nat.cast_one, one_smul, pow_zero]
    ext n
    cases n with
    | zero =>
      rw [sub_mul, one_mul, map_sub, mul_assoc, _root_.PowerSeries.coeff_C_mul,
        _root_.PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, coeff_momentStirlingSecondOgf,
        momentStirlingSecond_zero_zero, _root_.PowerSeries.coeff_one,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    | succ i =>
      rw [sub_mul, one_mul, map_sub, mul_assoc, _root_.PowerSeries.coeff_C_mul,
        _root_.PowerSeries.coeff_succ_X_mul, coeff_momentStirlingSecondOgf,
        coeff_momentStirlingSecondOgf, momentStirlingSecond_zero_right,
        momentStirlingSecond_zero_right, pow_succ', sub_self, _root_.PowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero i h).elim]
  | succ j ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1), ← mul_assoc, mul_assoc _ _
      (momentStirlingSecondOgf (j + 1) k), one_sub_C_add_succ_mul_ogf_succ, Algebra.mul_smul_comm,
      mul_left_comm _ _root_.PowerSeries.X _, ih, Algebra.mul_smul_comm, smul_smul,
      Nat.factorial_succ, Nat.cast_mul, pow_succ']

/-- Formal exponential generating series
$\sum_{i \ge 0} b_{i, j, k} \frac{X^i}{i!} \in R\llbracket X \rrbracket$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
def momentStirlingSecondEgf {R : Type*} [CommRing R] [Algebra ℚ R] (j : ℕ) (k : R) : R⟦X⟧ :=
  _root_.PowerSeries.mk fun i ↦ algebraMap ℚ R (i.factorial : ℚ)⁻¹ * momentStirlingSecond i j k

/-- Unfolding of `PowerSeries.momentStirlingSecondEgf`. -/
theorem momentStirlingSecondEgf_def {R : Type*} [CommRing R] [Algebra ℚ R] (j : ℕ) (k : R) :
    momentStirlingSecondEgf j k = _root_.PowerSeries.mk fun i ↦
      algebraMap ℚ R (i.factorial : ℚ)⁻¹ * momentStirlingSecond i j k :=
  rfl

@[simp, grind =]
theorem coeff_momentStirlingSecondEgf {R : Type*} [CommRing R] [Algebra ℚ R] (i j : ℕ) (k : R) :
    _root_.PowerSeries.coeff i (momentStirlingSecondEgf j k) =
      algebraMap ℚ R (i.factorial : ℚ)⁻¹ * momentStirlingSecond i j k :=
  _root_.PowerSeries.coeff_mk _ _

/-- Formal exponential generating series identity (Eq. `\label{a40}`):
$\sum_{i \ge 0} b_{i, j, k} \frac{X^i}{i!} = (e^X - 1)^j \cdot \exp(k X)$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem momentStirlingSecondEgf_eq {R : Type*} [CommRing R] [Algebra ℚ R] (j : ℕ) (k : R) :
    momentStirlingSecondEgf j k = (_root_.PowerSeries.exp R - 1) ^ j *
      _root_.PowerSeries.rescale k (_root_.PowerSeries.exp R) := by
  rw [_root_.PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  ext i
  rw [coeff_momentStirlingSecondEgf, momentStirlingSecond_eq_sum_pow_mul_zero_param,
    Finset.mul_sum, _root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [momentStirlingSecond_zero_param, _root_.PowerSeries.smul_eq_C_mul,
    _root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_stirlingSecondPow,
    _root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_exp]
  dsimp only
  have hch_q : (i.factorial : ℚ)⁻¹ * (i.choose r : ℚ) * (Nat.stirlingSecond r j : ℚ) =
      ((Nat.stirlingSecond r j : ℚ) / (r.factorial : ℚ)) * (1 / ((i - r).factorial : ℚ)) := by
    have h1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have h2 : ((i - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (i - r).factorial_ne_zero
    have h3 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hmul : (i.choose r : ℚ) * (r.factorial : ℚ) * ((i - r).factorial : ℚ) =
        (i.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hri
    field_simp [h1, h2, h3]
    linear_combination (Nat.stirlingSecond r j : ℚ) * hmul
  have hmap := congrArg (algebraMap ℚ R) hch_q
  rw [map_mul, map_mul, map_mul, map_natCast, map_natCast] at hmap
  calc
    algebraMap ℚ R (i.factorial : ℚ)⁻¹ *
        ((i.choose r : R) * k ^ (i - r) * ((Nat.stirlingSecond r j : R) * (j.factorial : R)))
        = (algebraMap ℚ R (i.factorial : ℚ)⁻¹ * (i.choose r : R) * (Nat.stirlingSecond r j : R)) *
            ((j.factorial : R) * k ^ (i - r)) := by ring
    _ = (algebraMap ℚ R ((Nat.stirlingSecond r j : ℚ) / (r.factorial : ℚ)) *
          algebraMap ℚ R (1 / ((i - r).factorial : ℚ))) *
            ((j.factorial : R) * k ^ (i - r)) := by rw [hmap]
    _ = (j.factorial : R) *
          algebraMap ℚ R ((Nat.stirlingSecond r j : ℚ) / (r.factorial : ℚ)) *
          (k ^ (i - r) * algebraMap ℚ R (1 / ((i - r).factorial : ℚ))) := by ring

end PowerSeries

/-! ### Convergent real generating functions and errata witnesses -/

section AnalyticGeneratingFunctions

/-- Convergent ordinary generating function (Eq. `\label{a39}`): for
$j \in \mathbb{N}$ and $k, x \in \mathbb{R}$ with $|k x| < 1$ and $|(k + r) x| < 1$ for all
$1 \le r \le j$,
$\sum_{i=0}^{\infty} b_{i, j, k} x^i = \frac{1}{1 - k x} \cdot
\frac{j!\, x^j}{\prod_{r=1}^{j} (1 - (k + r) x)}$. -/
theorem hasSum_momentStirlingSecond_mul_pow (j : ℕ) {k x : ℝ} (hk : |k * x| < 1)
    (hkr : ∀ r ∈ Finset.Icc 1 j, |(k + (r : ℝ)) * x| < 1) :
    HasSum (fun i : ℕ ↦ momentStirlingSecond i j k * x ^ i)
      ((1 / (1 - k * x)) *
        ((j.factorial : ℝ) * x ^ j / ∏ r ∈ Finset.Icc 1 j, (1 - (k + (r : ℝ)) * x))) := by
  induction j with
  | zero =>
    simp only [momentStirlingSecond_zero_right, Nat.factorial_zero, Nat.cast_one, pow_zero,
      mul_one, Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.prod_empty, div_one, one_div]
    simpa [mul_pow] using hasSum_geometric_of_abs_lt_one hk
  | succ j ih =>
    have hkr_j : ∀ r ∈ Finset.Icc 1 j, |(k + (r : ℝ)) * x| < 1 :=
      fun r hr ↦ hkr r (Finset.Icc_subset_Icc_right (Nat.le_succ j) hr)
    have ih' := ih hkr_j
    have htop_abs : |(k + ((j + 1 : ℕ) : ℝ)) * x| < 1 :=
      hkr (j + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hsum_step : Summable (fun i : ℕ ↦ momentStirlingSecond i (j + 1) k * x ^ i) := by
      have hterm : (fun i : ℕ ↦ momentStirlingSecond i (j + 1) k * x ^ i) =
          fun i : ℕ ↦ ∑ r ∈ Finset.range (j + 2),
            (((j + 1).choose r : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1 - r) * (((r : ℝ) + k) * x) ^ i := by
        ext i; rw [momentStirlingSecond_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
      rw [hterm]
      refine summable_sum fun r hr ↦ ?_
      have hrle : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have habs : |((r : ℝ) + k) * x| < 1 := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simpa using hk
        · simpa [add_comm] using hkr r (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hrle⟩)
      exact (hasSum_geometric_of_abs_lt_one habs).summable.mul_left _
    obtain ⟨S, hS⟩ := hsum_step
    have hshift : HasSum (fun i : ℕ ↦ momentStirlingSecond (i + 1) (j + 1) k * x ^ (i + 1)) S := by
      have hs1 := (hasSum_nat_add_iff (f := fun i : ℕ ↦ momentStirlingSecond i (j + 1) k * x ^ i)
        1).mpr (by simpa [momentStirlingSecond_zero_succ] using hS)
      exact hs1
    have hrec_fun : (fun i : ℕ ↦ momentStirlingSecond (i + 1) (j + 1) k * x ^ (i + 1)) =
        fun i : ℕ ↦ ((j + 1 : ℝ) * x) * (momentStirlingSecond i j k * x ^ i) +
          ((k + ((j + 1 : ℕ) : ℝ)) * x) * (momentStirlingSecond i (j + 1) k * x ^ i) := by
      ext i; rw [momentStirlingSecond_succ_succ, pow_succ]; push_cast; ring
    rw [hrec_fun] at hshift
    have hlin : HasSum
        (fun i : ℕ ↦ ((j + 1 : ℝ) * x) * (momentStirlingSecond i j k * x ^ i) +
          ((k + ((j + 1 : ℕ) : ℝ)) * x) * (momentStirlingSecond i (j + 1) k * x ^ i))
        (((j + 1 : ℝ) * x) *
          ((1 / (1 - k * x)) *
            ((j.factorial : ℝ) * x ^ j / ∏ r ∈ Finset.Icc 1 j, (1 - (k + (r : ℝ)) * x))) +
          ((k + ((j + 1 : ℕ) : ℝ)) * x) * S) :=
      (ih'.mul_left _).add (hS.mul_left _)
    have hSeq := hshift.unique hlin
    have hden_ne : 1 - (k + ((j + 1 : ℕ) : ℝ)) * x ≠ 0 := by linarith [(abs_lt.mp htop_abs).2]
    have hprod_ne : (∏ r ∈ Finset.Icc 1 j, (1 - (k + (r : ℝ)) * x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ by linarith [(abs_lt.mp (hkr_j r hr)).2]
    have hkx_ne : 1 - k * x ≠ 0 := by linarith [(abs_lt.mp hk).2]
    have hS_val : S = (1 / (1 - k * x)) *
        (((j + 1).factorial : ℝ) * x ^ (j + 1) /
          ∏ r ∈ Finset.Icc 1 (j + 1), (1 - (k + (r : ℝ)) * x)) := by
      have hsub : (1 - (k + ((j + 1 : ℕ) : ℝ)) * x) * S =
          ((j + 1 : ℝ) * x) *
            ((1 / (1 - k * x)) *
              ((j.factorial : ℝ) * x ^ j / ∏ r ∈ Finset.Icc 1 j, (1 - (k + (r : ℝ)) * x))) := by
        linarith
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1)]
      set P : ℝ := ∏ r ∈ Finset.Icc 1 j, (1 - (k + (r : ℝ)) * x)
      set D : ℝ := 1 - (k + ((j + 1 : ℕ) : ℝ)) * x
      set K : ℝ := 1 - k * x
      apply mul_left_cancel₀ (hden_ne : D ≠ 0)
      rw [hsub, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp [hkx_ne, hprod_ne, hden_ne]
    exact hS_val ▸ hS

/-- `tsum` form of the ordinary generating function (Eq. `\label{a39}`). -/
theorem tsum_momentStirlingSecond_mul_pow (j : ℕ) {k x : ℝ} (hk : |k * x| < 1)
    (hkr : ∀ r ∈ Finset.Icc 1 j, |(k + (r : ℝ)) * x| < 1) :
    ∑' i : ℕ, momentStirlingSecond i j k * x ^ i =
      (1 / (1 - k * x)) *
        ((j.factorial : ℝ) * x ^ j / ∏ r ∈ Finset.Icc 1 j, (1 - (k + (r : ℝ)) * x)) :=
  (hasSum_momentStirlingSecond_mul_pow j hk hkr).tsum_eq

/-- Convergent exponential generating function (Eq. `\label{a40}`): for all
$j \in \mathbb{N}$ and $k, x \in \mathbb{R}$,
$\sum_{i=0}^{\infty} b_{i, j, k} \frac{x^i}{i!} = (e^x - 1)^j e^{k x}$. -/
theorem hasSum_momentStirlingSecond_div_factorial (j : ℕ) (k x : ℝ) :
    HasSum (fun i : ℕ ↦ momentStirlingSecond i j k * (x ^ i / (i.factorial : ℝ)))
      ((Real.exp x - 1) ^ j * Real.exp (k * x)) := by
  have hterm : (fun i : ℕ ↦ momentStirlingSecond i j k * (x ^ i / (i.factorial : ℝ))) =
      fun i : ℕ ↦ ∑ r ∈ Finset.range (j + 1),
        ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r)) *
          ((((r : ℝ) + k) * x) ^ i / (i.factorial : ℝ)) := by
    ext i; rw [momentStirlingSecond_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow]; ring
  rw [hterm]
  have hsum : HasSum
      (fun i : ℕ ↦ ∑ r ∈ Finset.range (j + 1),
        ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r)) *
          ((((r : ℝ) + k) * x) ^ i / (i.factorial : ℝ)))
      (∑ r ∈ Finset.range (j + 1),
        ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r)) * Real.exp (((r : ℝ) + k) * x)) := by
    refine hasSum_sum fun r _ ↦ ?_
    have hexp : HasSum (fun i : ℕ ↦ (((r : ℝ) + k) * x) ^ i / (i.factorial : ℝ))
        (Real.exp (((r : ℝ) + k) * x)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    exact hexp.mul_left _
  have hval : ∑ r ∈ Finset.range (j + 1),
      ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r)) * Real.exp (((r : ℝ) + k) * x) =
      (Real.exp x - 1) ^ j * Real.exp (k * x) := by
    have hbin : ∑ r ∈ Finset.range (j + 1),
        ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r)) * Real.exp (((r : ℝ) + k) * x) =
        (∑ r ∈ Finset.range (j + 1),
          (Real.exp x) ^ r * (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ)) * Real.exp (k * x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [add_mul, Real.exp_add, Real.exp_nat_mul]; ring
    rw [hbin, ← add_pow (Real.exp x) (-1 : ℝ) j]
    ring
  exact hval ▸ hsum

/-- `tsum` form of the exponential generating function (Eq. `\label{a40}`). -/
theorem tsum_momentStirlingSecond_div_factorial (j : ℕ) (k x : ℝ) :
    ∑' i : ℕ, momentStirlingSecond i j k * (x ^ i / (i.factorial : ℝ)) =
      (Real.exp x - 1) ^ j * Real.exp (k * x) :=
  (hasSum_momentStirlingSecond_div_factorial j k x).tsum_eq

/-- Integer-$k$ specialization of the exponential generating function (Eq. `\label{a40}`). -/
theorem hasSum_momentStirlingSecond_int_div_factorial (j : ℕ) (k : ℤ) (x : ℝ) :
    HasSum (fun i : ℕ ↦ ((momentStirlingSecond i j k : ℤ) : ℝ) * (x ^ i / (i.factorial : ℝ)))
      ((Real.exp x - 1) ^ j * Real.exp ((k : ℝ) * x)) := by
  refine (hasSum_momentStirlingSecond_div_factorial j (k : ℝ) x).congr_fun fun i ↦ ?_
  have hmap := RingHom.map_momentStirlingSecond (Int.castRingHom ℝ) i j k
  simp only [eq_intCast] at hmap
  exact congrArg (· * (x ^ i / (i.factorial : ℝ))) hmap

private lemma abs_momentStirlingSecond_le (i j : ℕ) (k : ℝ) :
    |momentStirlingSecond i j k| ≤ momentStirlingSecond i j |k| := by
  rw [momentStirlingSecond_eq_sum_pow_mul_zero_param i j k,
    momentStirlingSecond_eq_sum_pow_mul_zero_param i j |k|]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hc0 : 0 ≤ (i.choose r : ℝ) := Nat.cast_nonneg _
  have hb0 : 0 ≤ momentStirlingSecond r j (0 : ℝ) := momentStirlingSecond_nonneg r j le_rfl
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hc0, abs_of_nonneg hb0]

private lemma summable_norm_momentStirlingSecond_div_factorial (j : ℕ) (k x : ℝ) :
    Summable (fun i : ℕ ↦ ‖momentStirlingSecond i j k * (x ^ i / (i.factorial : ℝ))‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (hasSum_momentStirlingSecond_div_factorial j |k| |x|).summable
  have hfac0 : 0 ≤ (i.factorial : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg hfac0]
  exact mul_le_mul_of_nonneg_right (abs_momentStirlingSecond_le i j k) (by positivity)

private lemma hasSum_prod_of_summable_norm {α β : Type*} {f : α × β → ℝ} {g : α → ℝ} {a : ℝ}
    (hnorm : Summable (fun p : α × β ↦ ‖f p‖))
    (hinner : ∀ x : α, HasSum (fun y : β ↦ f (x, y)) (g x))
    (houter : HasSum g a) :
    HasSum f a := by
  have hs : Summable f := hnorm.of_norm
  have heq : (∑' p, f p) = a := (hs.hasSum.prod_fiberwise hinner).unique houter
  exact heq ▸ hs.hasSum

/-- Joint double exponential generating function on `ℕ × ℕ` (Eq. `\label{a41}`):
$\sum_{(i, k) \in \mathbb{N}^2} b_{i, j, k} \frac{x^i}{i!} \frac{y^k}{k!} =
(e^x - 1)^j \exp(e^x y)$. -/
theorem hasSum_prod_momentStirlingSecond_div_factorial (j : ℕ) (x y : ℝ) :
    HasSum (fun p : ℕ × ℕ ↦
        momentStirlingSecond p.1 j (p.2 : ℝ) * (x ^ p.1 / (p.1.factorial : ℝ)) *
          (y ^ p.2 / (p.2.factorial : ℝ)))
      ((Real.exp x - 1) ^ j * Real.exp (Real.exp x * y)) := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    momentStirlingSecond p.1 j (p.2 : ℝ) * (x ^ p.1 / (p.1.factorial : ℝ)) *
      (y ^ p.2 / (p.2.factorial : ℝ))
  have hnorm_swap : Summable (fun q : ℕ × ℕ ↦ ‖f (q.2, q.1)‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have hrow : ∀ k : ℕ, HasSum (fun i : ℕ ↦ ‖f (i, k)‖)
        ((Real.exp |x| - 1) ^ j * Real.exp ((k : ℝ) * |x|) * (|y| ^ k / (k.factorial : ℝ))) := by
      intro k
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hs := (hasSum_momentStirlingSecond_div_factorial j (k : ℝ) |x|).mul_right
        (|y| ^ k / (k.factorial : ℝ))
      refine hs.congr_fun fun i ↦ ?_
      have hb0 : 0 ≤ momentStirlingSecond i j (k : ℝ) := momentStirlingSecond_nonneg i j hk0
      have hfi : 0 ≤ (i.factorial : ℝ) := Nat.cast_nonneg _
      have hfk : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb0, abs_div, abs_div, abs_pow,
        abs_pow, abs_of_nonneg hfi, abs_of_nonneg hfk]
    refine ⟨fun k ↦ (hrow k).summable, ?_⟩
    simp_rw [fun k ↦ (hrow k).tsum_eq]
    have hexp : HasSum (fun k : ℕ ↦
        (Real.exp |x| * |y|) ^ k / (k.factorial : ℝ)) (Real.exp (Real.exp |x| * |y|)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    refine (hexp.mul_left ((Real.exp |x| - 1) ^ j)).summable.congr fun k ↦ ?_
    rw [mul_pow, ← Real.exp_nat_mul]; ring
  have hswap : HasSum (fun q : ℕ × ℕ ↦ f (q.2, q.1))
      ((Real.exp x - 1) ^ j * Real.exp (Real.exp x * y)) := by
    refine hasSum_prod_of_summable_norm
      (g := fun k : ℕ ↦ ((Real.exp x - 1) ^ j * Real.exp ((k : ℝ) * x)) *
        (y ^ k / (k.factorial : ℝ))) hnorm_swap (fun k ↦ ?_) ?_
    · exact (hasSum_momentStirlingSecond_div_factorial j (k : ℝ) x).mul_right
        (y ^ k / (k.factorial : ℝ))
    · have hexp : HasSum (fun k : ℕ ↦ (Real.exp x * y) ^ k / (k.factorial : ℝ))
          (Real.exp (Real.exp x * y)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
      refine (hexp.mul_left ((Real.exp x - 1) ^ j)).congr_fun fun k ↦ ?_
      rw [mul_pow, ← Real.exp_nat_mul]; ring
  exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hswap

/-- Joint `tsum` form of the double exponential generating function (Eq. `\label{a41}`). -/
theorem tsum_prod_momentStirlingSecond_div_factorial (j : ℕ) (x y : ℝ) :
    ∑' p : ℕ × ℕ, momentStirlingSecond p.1 j (p.2 : ℝ) * (x ^ p.1 / (p.1.factorial : ℝ)) *
        (y ^ p.2 / (p.2.factorial : ℝ)) =
      (Real.exp x - 1) ^ j * Real.exp (Real.exp x * y) :=
  (hasSum_prod_momentStirlingSecond_div_factorial j x y).tsum_eq

/-- Iterated `tsum` form of the double exponential generating function (Eq. `\label{a41}`):
$\sum_{i=0}^{\infty} \sum_{k=0}^{\infty} b_{i, j, k} \frac{x^i}{i!} \frac{y^k}{k!} =
(e^x - 1)^j \exp(e^x y)$. -/
theorem tsum_iterated_momentStirlingSecond_div_factorial (j : ℕ) (x y : ℝ) :
    (∑' i : ℕ, ∑' k : ℕ, momentStirlingSecond i j (k : ℝ) * (x ^ i / (i.factorial : ℝ)) *
        (y ^ k / (k.factorial : ℝ))) =
      (Real.exp x - 1) ^ j * Real.exp (Real.exp x * y) := by
  have hs := (hasSum_prod_momentStirlingSecond_div_factorial j x y).summable
  rw [← hs.tsum_prod, tsum_prod_momentStirlingSecond_div_factorial]

/-- Repaired bivariate exponential generating function in $(i, j)$ (Eq. `\label{a42}`):
for all $k, x, z \in \mathbb{R}$,
$\sum_{(i, j) \in \mathbb{N}^2} b_{i, j, k} \frac{x^i}{i!} \frac{z^j}{j!} =
e^{k x} \exp((e^x - 1) z)$. -/
theorem hasSum_prod_momentStirlingSecond_second_div_factorial (k x z : ℝ) :
    HasSum (fun p : ℕ × ℕ ↦
        momentStirlingSecond p.1 p.2 k * (x ^ p.1 / (p.1.factorial : ℝ)) *
          (z ^ p.2 / (p.2.factorial : ℝ)))
      (Real.exp (k * x) * Real.exp ((Real.exp x - 1) * z)) := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    momentStirlingSecond p.1 p.2 k * (x ^ p.1 / (p.1.factorial : ℝ)) *
      (z ^ p.2 / (p.2.factorial : ℝ))
  have hnorm_swap : Summable (fun q : ℕ × ℕ ↦ ‖f (q.2, q.1)‖) := by
    have hdom : Summable (fun q : ℕ × ℕ ↦
        momentStirlingSecond q.2 q.1 |k| * (|x| ^ q.2 / (q.2.factorial : ℝ)) *
          (|z| ^ q.1 / (q.1.factorial : ℝ))) := by
      rw [summable_prod_of_nonneg]
      · refine ⟨fun j ↦ ((hasSum_momentStirlingSecond_div_factorial j |k| |x|).mul_right
          (|z| ^ j / (j.factorial : ℝ))).summable, ?_⟩
        simp_rw [fun j ↦ ((hasSum_momentStirlingSecond_div_factorial j |k| |x|).mul_right
          (|z| ^ j / (j.factorial : ℝ))).tsum_eq]
        have hexp : HasSum (fun j : ℕ ↦ ((Real.exp |x| - 1) * |z|) ^ j / (j.factorial : ℝ))
            (Real.exp ((Real.exp |x| - 1) * |z|)) := by
          rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
        refine (hexp.mul_left (Real.exp (|k| * |x|))).summable.congr fun j ↦ ?_
        rw [mul_pow]; ring
      · rintro ⟨j, i⟩
        have hb := momentStirlingSecond_nonneg i j (abs_nonneg k)
        positivity
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hdom
    have hf2 : 0 ≤ (q.2.factorial : ℝ) := Nat.cast_nonneg _
    have hf1 : 0 ≤ (q.1.factorial : ℝ) := Nat.cast_nonneg _
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow,
      abs_of_nonneg hf2, abs_of_nonneg hf1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_momentStirlingSecond_le q.2 q.1 k) (by positivity))
      (by positivity)
  have hswap : HasSum (fun q : ℕ × ℕ ↦ f (q.2, q.1))
      (Real.exp (k * x) * Real.exp ((Real.exp x - 1) * z)) := by
    refine hasSum_prod_of_summable_norm
      (g := fun j : ℕ ↦ ((Real.exp x - 1) ^ j * Real.exp (k * x)) *
        (z ^ j / (j.factorial : ℝ))) hnorm_swap (fun j ↦ ?_) ?_
    · exact (hasSum_momentStirlingSecond_div_factorial j k x).mul_right
        (z ^ j / (j.factorial : ℝ))
    · have hexp : HasSum (fun j : ℕ ↦ ((Real.exp x - 1) * z) ^ j / (j.factorial : ℝ))
          (Real.exp ((Real.exp x - 1) * z)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
      refine (hexp.mul_left (Real.exp (k * x))).congr_fun fun j ↦ ?_
      rw [mul_pow]; ring
  exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hswap

/-- Joint `tsum` form of the repaired bivariate exponential generating function
(Eq. `\label{a42}`). -/
theorem tsum_prod_momentStirlingSecond_second_div_factorial (k x z : ℝ) :
    ∑' p : ℕ × ℕ, momentStirlingSecond p.1 p.2 k * (x ^ p.1 / (p.1.factorial : ℝ)) *
        (z ^ p.2 / (p.2.factorial : ℝ)) =
      Real.exp (k * x) * Real.exp ((Real.exp x - 1) * z) :=
  (hasSum_prod_momentStirlingSecond_second_div_factorial k x z).tsum_eq

/-- Iterated `tsum` form of the repaired bivariate exponential generating function
(Eq. `\label{a42}`):
$\sum_{i=0}^{\infty} \sum_{j=0}^{\infty} b_{i, j, k} \frac{x^i}{i!} \frac{z^j}{j!} =
e^{k x} \exp((e^x - 1) z)$. -/
theorem tsum_iterated_momentStirlingSecond_second_div_factorial (k x z : ℝ) :
    (∑' i : ℕ, ∑' j : ℕ, momentStirlingSecond i j k * (x ^ i / (i.factorial : ℝ)) *
        (z ^ j / (j.factorial : ℝ))) =
      Real.exp (k * x) * Real.exp ((Real.exp x - 1) * z) := by
  have hs := (hasSum_prod_momentStirlingSecond_second_div_factorial k x z).summable
  rw [← hs.tsum_prod, tsum_prod_momentStirlingSecond_second_div_factorial]

/-- Integer-$k$ specialization of the repaired bivariate exponential generating function
(Eq. `\label{a42}`). -/
theorem hasSum_prod_momentStirlingSecond_int_second_div_factorial (k : ℤ) (x z : ℝ) :
    HasSum (fun p : ℕ × ℕ ↦
        ((momentStirlingSecond p.1 p.2 k : ℤ) : ℝ) * (x ^ p.1 / (p.1.factorial : ℝ)) *
          (z ^ p.2 / (p.2.factorial : ℝ)))
      (Real.exp ((k : ℝ) * x) * Real.exp ((Real.exp x - 1) * z)) := by
  refine (hasSum_prod_momentStirlingSecond_second_div_factorial (k : ℝ) x z).congr_fun fun p ↦ ?_
  have hmap := RingHom.map_momentStirlingSecond (Int.castRingHom ℝ) p.1 p.2 k
  simp only [eq_intCast] at hmap
  exact congrArg (fun v ↦ v * (x ^ p.1 / (p.1.factorial : ℝ)) * (z ^ p.2 / (p.2.factorial : ℝ)))
    hmap

/-- Counterexample witness for the printed right-hand side of Eq. `\label{a42}`:
at $k = 1 \in \mathbb{Z}$, $x = 1$, and $z = 2$, the series converges absolutely on
$\mathbb{N} \times \mathbb{N}$ to $e^{1} \exp((e^1 - 1) \cdot 2) \neq
e^{1 \cdot 2} \exp((e^1 - 1) \cdot 2)$. -/
theorem erratum_generating_a42_counterexample :
    Summable (fun p : ℕ × ℕ ↦
        ((momentStirlingSecond p.1 p.2 (1 : ℤ) : ℤ) : ℝ) * ((1 : ℝ) ^ p.1 / (p.1.factorial : ℝ)) *
          ((2 : ℝ) ^ p.2 / (p.2.factorial : ℝ))) ∧
      (∑' p : ℕ × ℕ,
        ((momentStirlingSecond p.1 p.2 (1 : ℤ) : ℤ) : ℝ) * ((1 : ℝ) ^ p.1 / (p.1.factorial : ℝ)) *
          ((2 : ℝ) ^ p.2 / (p.2.factorial : ℝ))) ≠
        Real.exp (((1 : ℤ) : ℝ) * (2 : ℝ)) * Real.exp ((Real.exp 1 - 1) * (2 : ℝ)) := by
  have hs := hasSum_prod_momentStirlingSecond_int_second_div_factorial 1 1 2
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  intro heq
  have hexp_eq : Real.exp (((1 : ℤ) : ℝ) * 1) = Real.exp (((1 : ℤ) : ℝ) * 2) :=
    mul_right_cancel₀ (Real.exp_ne_zero _) heq
  have harg := Real.exp_injective hexp_eq
  norm_num at harg

/-- Repaired binomial generating function (Eq. `\label{a43}`): for all
$i \in \mathbb{N}$ and $k, x \in \mathbb{R}$,
$\sum_{j=0}^{\infty} b_{i, j, k} \binom{x}{j} = (x + k)^i$. -/
theorem hasSum_momentStirlingSecond_mul_ringChoose (i : ℕ) (k x : ℝ) :
    HasSum (fun j : ℕ ↦ momentStirlingSecond i j k * Ring.choose x j) ((x + k) ^ i) := by
  rw [Real.add_pow_eq_sum_choose_mul_momentStirlingSecond i x k]
  have hfin : HasSum (fun j : ℕ ↦ Ring.choose x j * momentStirlingSecond i j k)
      (∑ j ∈ Finset.range (i + 1), Ring.choose x j * momentStirlingSecond i j k) :=
    hasSum_sum_of_ne_finset_zero fun j hj ↦ by
      have hlt : i < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero]
  exact hfin.congr_fun fun j ↦ mul_comm _ _

/-- `tsum` form of the repaired binomial generating function (Eq. `\label{a43}`). -/
theorem tsum_momentStirlingSecond_mul_ringChoose (i : ℕ) (k x : ℝ) :
    ∑' j : ℕ, momentStirlingSecond i j k * Ring.choose x j = (x + k) ^ i :=
  (hasSum_momentStirlingSecond_mul_ringChoose i k x).tsum_eq

/-- Counterexample witness for the printed right-hand side of Eq. `\label{a43}`:
at $i = 1$, $k = 1$, and $x = 2$, $\sum_{j=0}^{\infty} b_{1, j, 1} \binom{2}{j} = 3 \neq
2^1 (1 + 1)^1 = 4$. -/
theorem erratum_generating_a43_counterexample :
    Summable (fun j : ℕ ↦ momentStirlingSecond 1 j (1 : ℝ) * Ring.choose (2 : ℝ) j) ∧
      (∑' j : ℕ, momentStirlingSecond 1 j (1 : ℝ) * Ring.choose (2 : ℝ) j) ≠
        (2 : ℝ) ^ 1 * ((1 : ℝ) + 1) ^ 1 := by
  refine ⟨(hasSum_momentStirlingSecond_mul_ringChoose 1 1 2).summable, ?_⟩
  rw [tsum_momentStirlingSecond_mul_ringChoose]
  norm_num

/-- Repaired mixed exponential-binomial generating function in iterated form
(Eq. `\label{a44}`): for all $k, x, y \in \mathbb{R}$,
$\sum_{i=0}^{\infty} \left(\sum_{j=0}^{\infty} b_{i, j, k} \frac{y^i}{i!} \binom{x}{j}\right) =
e^{(x + k) y}$. -/
theorem hasSum_iterated_momentStirlingSecond_div_factorial_mul_ringChoose (k x y : ℝ) :
    HasSum (fun i : ℕ ↦
        ∑' j : ℕ, momentStirlingSecond i j k * (y ^ i / (i.factorial : ℝ)) * Ring.choose x j)
      (Real.exp ((x + k) * y)) := by
  have hexp : HasSum (fun i : ℕ ↦ ((x + k) * y) ^ i / (i.factorial : ℝ))
      (Real.exp ((x + k) * y)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  refine hexp.congr_fun fun i ↦ ?_
  have hinner : HasSum
      (fun j : ℕ ↦ momentStirlingSecond i j k * (y ^ i / (i.factorial : ℝ)) * Ring.choose x j)
      ((y ^ i / (i.factorial : ℝ)) * (x + k) ^ i) := by
    refine ((hasSum_momentStirlingSecond_mul_ringChoose i k x).mul_left
      (y ^ i / (i.factorial : ℝ))).congr_fun fun j ↦ ?_
    ring
  rw [hinner.tsum_eq, mul_pow]; ring

/-- Iterated `tsum` form of the repaired mixed exponential-binomial generating function
(Eq. `\label{a44}`). -/
theorem tsum_iterated_momentStirlingSecond_div_factorial_mul_ringChoose (k x y : ℝ) :
    (∑' i : ℕ, ∑' j : ℕ,
        momentStirlingSecond i j k * (y ^ i / (i.factorial : ℝ)) * Ring.choose x j) =
      Real.exp ((x + k) * y) :=
  (hasSum_iterated_momentStirlingSecond_div_factorial_mul_ringChoose k x y).tsum_eq

/-- Unconditional joint `ℕ × ℕ` mixed exponential-binomial generating function for natural
binomial argument $x = n \in \mathbb{N}$ (Eq. `\label{a44}`):
$\sum_{(i, j) \in \mathbb{N}^2} b_{i, j, k} \frac{y^i}{i!} \binom{n}{j} = e^{(n + k) y}$. -/
theorem hasSum_prod_momentStirlingSecond_div_factorial_mul_natCast_ringChoose (k y : ℝ) (n : ℕ) :
    HasSum (fun p : ℕ × ℕ ↦
        momentStirlingSecond p.1 p.2 k * (y ^ p.1 / (p.1.factorial : ℝ)) *
          Ring.choose (n : ℝ) p.2)
      (Real.exp (((n : ℝ) + k) * y)) := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    momentStirlingSecond p.1 p.2 k * (y ^ p.1 / (p.1.factorial : ℝ)) * Ring.choose (n : ℝ) p.2
  have hch_zero : ∀ j : ℕ, j ∉ Finset.range (n + 1) → Ring.choose (n : ℝ) j = 0 := by
    intro j hj
    have hlt : n < j := by simp only [Finset.mem_range, not_lt] at hj; omega
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hnorm_swap : Summable (fun q : ℕ × ℕ ↦ ‖f (q.2, q.1)‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have hrow : ∀ j : ℕ, Summable (fun i : ℕ ↦ ‖f (i, j)‖) := fun j ↦ by
      refine ((summable_norm_momentStirlingSecond_div_factorial j k y).mul_right
        ‖Ring.choose (n : ℝ) j‖).congr fun i ↦ ?_
      dsimp only [f]; rw [← norm_mul]
    refine ⟨hrow, summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj ↦ ?_⟩
    have hz : ∀ i : ℕ, ‖f (i, j)‖ = 0 := fun i ↦ by
      dsimp only [f]; rw [hch_zero j hj, mul_zero, norm_zero]
    simp [hz]
  have hswap : HasSum (fun q : ℕ × ℕ ↦ f (q.2, q.1)) (Real.exp (((n : ℝ) + k) * y)) := by
    refine hasSum_prod_of_summable_norm
      (g := fun j : ℕ ↦ ((Real.exp y - 1) ^ j * Real.exp (k * y)) * Ring.choose (n : ℝ) j)
      hnorm_swap (fun j ↦ ?_) ?_
    · exact (hasSum_momentStirlingSecond_div_factorial j k y).mul_right (Ring.choose (n : ℝ) j)
    · have hfin : HasSum (fun j : ℕ ↦
          ((Real.exp y - 1) ^ j * Real.exp (k * y)) * Ring.choose (n : ℝ) j)
          (∑ j ∈ Finset.range (n + 1),
            ((Real.exp y - 1) ^ j * Real.exp (k * y)) * Ring.choose (n : ℝ) j) :=
        hasSum_sum_of_ne_finset_zero fun j hj ↦ by rw [hch_zero j hj, mul_zero]
      have hval : ∑ j ∈ Finset.range (n + 1),
          ((Real.exp y - 1) ^ j * Real.exp (k * y)) * Ring.choose (n : ℝ) j =
          Real.exp (((n : ℝ) + k) * y) := by
        have hbin : ∑ j ∈ Finset.range (n + 1),
            ((Real.exp y - 1) ^ j * Real.exp (k * y)) * Ring.choose (n : ℝ) j =
            Real.exp (k * y) *
              ∑ j ∈ Finset.range (n + 1),
                (Real.exp y - 1) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Ring.choose_natCast, one_pow]; ring
        rw [hbin, ← add_pow (Real.exp y - 1) 1 n, sub_add_cancel, ← Real.exp_nat_mul,
          ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      exact hval ▸ hfin
  exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hswap

/-- Joint `tsum` form of the mixed exponential-binomial generating function for natural
argument $x = n \in \mathbb{N}$ (Eq. `\label{a44}`). -/
theorem tsum_prod_momentStirlingSecond_div_factorial_mul_natCast_ringChoose (k y : ℝ) (n : ℕ) :
    ∑' p : ℕ × ℕ, momentStirlingSecond p.1 p.2 k * (y ^ p.1 / (p.1.factorial : ℝ)) *
        Ring.choose (n : ℝ) p.2 = Real.exp (((n : ℝ) + k) * y) :=
  (hasSum_prod_momentStirlingSecond_div_factorial_mul_natCast_ringChoose k y n).tsum_eq

/-- Joint `ℕ × ℕ` mixed exponential-binomial generating function for arbitrary $x \in \mathbb{R}$
within the open convergence strip $e^{|y|} - 1 < 1$ (equivalently $|y| < \log 2$)
(Eq. `\label{a44}`):
$\sum_{(i, j) \in \mathbb{N}^2} b_{i, j, k} \frac{y^i}{i!} \binom{x}{j} = e^{(x + k) y}$. -/
theorem hasSum_prod_momentStirlingSecond_div_factorial_mul_ringChoose_of_lt_one
    (k x : ℝ) {y : ℝ} (hy : Real.exp |y| - 1 < 1) :
    HasSum (fun p : ℕ × ℕ ↦
        momentStirlingSecond p.1 p.2 k * (y ^ p.1 / (p.1.factorial : ℝ)) * Ring.choose x p.2)
      (Real.exp ((x + k) * y)) := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    momentStirlingSecond p.1 p.2 k * (y ^ p.1 / (p.1.factorial : ℝ)) * Ring.choose x p.2
  have hnonneg : 0 ≤ Real.exp |y| - 1 := sub_nonneg.mpr (Real.one_le_exp (abs_nonneg y))
  have hball_abs : Real.exp |y| - 1 ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ x).radius := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnonneg]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_one).mpr hy) binomialSeries_radius_ge_one
  have hbin_norm : Summable (fun j : ℕ ↦ |Ring.choose x j| * (Real.exp |y| - 1) ^ j) := by
    refine ((binomialSeries ℝ x).summable_norm_apply hball_abs).congr fun j ↦ ?_
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnonneg]
  have hnorm_swap : Summable (fun q : ℕ × ℕ ↦ ‖f (q.2, q.1)‖) := by
    have hdom : Summable (fun q : ℕ × ℕ ↦
        momentStirlingSecond q.2 q.1 |k| * (|y| ^ q.2 / (q.2.factorial : ℝ)) *
          |Ring.choose x q.1|) := by
      rw [summable_prod_of_nonneg]
      · refine ⟨fun j ↦ ((hasSum_momentStirlingSecond_div_factorial j |k| |y|).mul_right
          |Ring.choose x j|).summable, ?_⟩
        simp_rw [fun j ↦ ((hasSum_momentStirlingSecond_div_factorial j |k| |y|).mul_right
          |Ring.choose x j|).tsum_eq]
        exact (hbin_norm.mul_left (Real.exp (|k| * |y|))).congr fun _ ↦ by ring
      · rintro ⟨j, i⟩
        have hb := momentStirlingSecond_nonneg i j (abs_nonneg k); positivity
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hdom
    have hf2 : 0 ≤ (q.2.factorial : ℝ) := Nat.cast_nonneg _
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_of_nonneg hf2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_momentStirlingSecond_le q.2 q.1 k) (by positivity))
      (abs_nonneg _)
  have hnorm : Summable (fun p : ℕ × ℕ ↦ ‖f p‖) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp hnorm_swap
  have hrow : ∀ i : ℕ, HasSum (fun j : ℕ ↦ f (i, j))
      (((x + k) * y) ^ i / (i.factorial : ℝ)) := fun i ↦ by
    have hs := (hasSum_momentStirlingSecond_mul_ringChoose i k x).mul_left
      (y ^ i / (i.factorial : ℝ))
    have heq_lim : (y ^ i / (i.factorial : ℝ)) * (x + k) ^ i =
        ((x + k) * y) ^ i / (i.factorial : ℝ) := by rw [mul_pow]; ring
    rw [heq_lim] at hs; exact hs.congr_fun fun j ↦ by dsimp only [f]; ring
  have hout : HasSum (fun i : ℕ ↦ ((x + k) * y) ^ i / (i.factorial : ℝ))
      (Real.exp ((x + k) * y)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  exact hasSum_prod_of_summable_norm hnorm hrow hout

/-- Joint `tsum` form of the mixed exponential-binomial generating function for $e^{|y|} - 1 < 1$
(Eq. `\label{a44}`). -/
theorem tsum_prod_momentStirlingSecond_div_factorial_mul_ringChoose_of_lt_one
    (k x : ℝ) {y : ℝ} (hy : Real.exp |y| - 1 < 1) :
    ∑' p : ℕ × ℕ, momentStirlingSecond p.1 p.2 k * (y ^ p.1 / (p.1.factorial : ℝ)) *
        Ring.choose x p.2 = Real.exp ((x + k) * y) :=
  (hasSum_prod_momentStirlingSecond_div_factorial_mul_ringChoose_of_lt_one k x hy).tsum_eq

/-- Counterexample witness for the printed right-hand side of Eq. `\label{a44}`:
at $k = 1$, $x = 2$, and $y = 1$, the double series is unconditionally summable on
$\mathbb{N} \times \mathbb{N}$, and both the joint sum and the iterated sum equal
$e^{(2 + 1) \cdot 1} = e^3 \neq e^{(1 + 1) \cdot 2 \cdot 1} = e^4$. -/
theorem erratum_generating_a44_counterexample :
    Summable (fun p : ℕ × ℕ ↦
        momentStirlingSecond p.1 p.2 (1 : ℝ) * ((1 : ℝ) ^ p.1 / (p.1.factorial : ℝ)) *
          Ring.choose (2 : ℝ) p.2) ∧
      (∑' p : ℕ × ℕ,
        momentStirlingSecond p.1 p.2 (1 : ℝ) * ((1 : ℝ) ^ p.1 / (p.1.factorial : ℝ)) *
          Ring.choose (2 : ℝ) p.2) ≠
        Real.exp (((1 : ℝ) + 1) * (2 : ℝ) * (1 : ℝ)) ∧
      (∑' i : ℕ, ∑' j : ℕ,
        momentStirlingSecond i j (1 : ℝ) * ((1 : ℝ) ^ i / (i.factorial : ℝ)) *
          Ring.choose (2 : ℝ) j) ≠
        Real.exp (((1 : ℝ) + 1) * (2 : ℝ) * (1 : ℝ)) := by
  have hs := hasSum_prod_momentStirlingSecond_div_factorial_mul_natCast_ringChoose 1 1 2
  have hs' : HasSum (fun p : ℕ × ℕ ↦
      momentStirlingSecond p.1 p.2 (1 : ℝ) * ((1 : ℝ) ^ p.1 / (p.1.factorial : ℝ)) *
        Ring.choose (2 : ℝ) p.2) (Real.exp (((2 : ℝ) + 1) * 1)) := by
    simpa using hs
  have hne : Real.exp (((2 : ℝ) + 1) * 1) ≠ Real.exp (((1 : ℝ) + 1) * (2 : ℝ) * (1 : ℝ)) := by
    intro h
    have harg := Real.exp_injective h
    norm_num at harg
  refine ⟨hs'.summable, ?_, ?_⟩
  · rw [hs'.tsum_eq]; exact hne
  · rw [tsum_iterated_momentStirlingSecond_div_factorial_mul_ringChoose]; exact hne

end AnalyticGeneratingFunctions

end Papers.arxiv_2206_08837
