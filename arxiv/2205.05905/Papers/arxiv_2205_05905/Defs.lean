module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, John M. Campbell,
   "Generalizations and variants of Knuth's old sum", arXiv:2205.05905 (v1),
   https://arxiv.org/abs/2205.05905. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import PaperLib.NumberTheory.Harmonic.Defs

/-!
# Odd Harmonic Numbers and Sequence Difference Operators (`arXiv:2205.05905v1`)

This module defines under standard Lean axioms the rational odd harmonic numbers
$$O_r = \sum_{k=0}^{r-1} \frac{1}{2k + 1} = 1 + \frac{1}{3} + \dots + \frac{1}{2r - 1}$$
introduced in Section 1.1 of Arjun K. Rathie and John M. Campbell, *Generalizations and variants
of Knuth's old sum* (`arXiv:2205.05905v1`), together with the backward and reverse-forward
difference operators $\nabla \tau_n = \tau_n - \tau_{n-1}$ and
$\dot{\Delta} \tau_n = \tau_n - \tau_{n+1}$ introduced in Section 5 (`\eqref{modifiedAbel}`).

## Main declarations

* `Papers.arxiv_2205_05905.oddHarmonicNum`: the $r$-th rational odd harmonic number
  $O_r \in \mathbb{Q}$.
* `Papers.arxiv_2205_05905.oddHarmonicNum_def`,
  `Papers.arxiv_2205_05905.oddHarmonicNum_zero`,
  `Papers.arxiv_2205_05905.oddHarmonicNum_succ`,
  `Papers.arxiv_2205_05905.oddHarmonicNum_one`: definitional unfolding, base values, and step
  recursion.
* `Papers.arxiv_2205_05905.oddHarmonicNum_eq_sum_Icc`: $1$-indexed sum representation
  $O_r = \sum_{k=1}^r \frac{1}{2k - 1}$.
* `Papers.arxiv_2205_05905.oddHarmonicNum_eq_harmonic`: parity relation
  $O_r = H_{2r} - \frac{1}{2} H_r$ in $\mathbb{Q}$.
* `Papers.arxiv_2205_05905.cast_oddHarmonicNum_eq_oddHarmonic`: bridge
  `(oddHarmonicNum r : ℝ) = Harmonic.oddHarmonic r 1` to the real generalized odd harmonic numbers.
* `Papers.arxiv_2205_05905.oddHarmonicNum_two`,
  `Papers.arxiv_2205_05905.oddHarmonicNum_three`: concrete rational evaluations $O_2 = 4/3$ and
  $O_3 = 23/15$.
* `Papers.arxiv_2205_05905.nablaDiff`, `Papers.arxiv_2205_05905.nablaDiff_def`,
  `Papers.arxiv_2205_05905.nablaDiff_succ`, `Papers.arxiv_2205_05905.nablaDiff_of_one_le`:
  backward difference operator $\nabla \tau_n = \tau_n - \tau_{n - 1}$.
* `Papers.arxiv_2205_05905.dotDeltaDiff`, `Papers.arxiv_2205_05905.dotDeltaDiff_def`,
  `Papers.arxiv_2205_05905.dotDeltaDiff_apply`: reverse-forward difference operator
  $\dot{\Delta} \tau_n = \tau_n - \tau_{n + 1}$.

## Source correspondence

* `main.tex` (Section 1.1, lines 125–126): definition of $O_r$ and
  its parity relation with $H_r$ used in Corollary 1 and Equation `\eqref{oddKnuth}`.
* `main.tex` (Section 5, lines 437–438): definitions of
  $\nabla \tau_n = \tau_n - \tau_{n - 1}$ and $\dot{\Delta} \tau_n = \tau_n - \tau_{n + 1}$ in
  Equation `\eqref{modifiedAbel}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05905

open Harmonic

/-- The $r$-th rational odd harmonic number
$O_r = \sum_{k=0}^{r-1} \frac{1}{2k + 1} \in \mathbb{Q}$. -/
def oddHarmonicNum (r : ℕ) : ℚ :=
  ∑ k ∈ Finset.range r, ((2 * k + 1 : ℕ) : ℚ)⁻¹

/-- Definitional expansion of `oddHarmonicNum`. -/
theorem oddHarmonicNum_def (r : ℕ) :
    oddHarmonicNum r = ∑ k ∈ Finset.range r, ((2 * k + 1 : ℕ) : ℚ)⁻¹ := by
  rfl

/-- At $r = 0$, the empty odd harmonic sum vanishes: $O_0 = 0$. -/
@[simp, grind =]
theorem oddHarmonicNum_zero : oddHarmonicNum 0 = 0 := by
  rfl

/-- Step recursion $O_{r + 1} = O_r + \frac{1}{2r + 1}$ in $\mathbb{Q}$. -/
@[simp, grind =]
theorem oddHarmonicNum_succ (r : ℕ) :
    oddHarmonicNum (r + 1) = oddHarmonicNum r + ((2 * r + 1 : ℕ) : ℚ)⁻¹ :=
  Finset.sum_range_succ _ r

/-- First odd harmonic number: $O_1 = 1$. -/
@[grind =]
theorem oddHarmonicNum_one : oddHarmonicNum 1 = 1 := by
  simp

/-- $1$-indexed sum representation $O_r = \sum_{k=1}^r \frac{1}{2k - 1}$ in $\mathbb{Q}$. -/
theorem oddHarmonicNum_eq_sum_Icc (r : ℕ) :
    oddHarmonicNum r = ∑ k ∈ Finset.Icc 1 r, ((2 * k - 1 : ℕ) : ℚ)⁻¹ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [oddHarmonicNum_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos r),
      show 2 * (r + 1) - 1 = 2 * r + 1 by omega]

/-- Exact parity decomposition $O_r = H_{2r} - \frac{1}{2} H_r$ in $\mathbb{Q}$. -/
theorem oddHarmonicNum_eq_harmonic (r : ℕ) :
    oddHarmonicNum r = harmonic (2 * r) - harmonic r / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, oddHarmonicNum_succ, ih,
      harmonic_succ, harmonic_succ, harmonic_succ]
    have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have h2r2 : ((2 * r + 1 + 1 : ℕ) : ℚ) = 2 * ((r + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [h2r2]
    field_simp [hr1]
    ring

/-- Real-cast compatibility connecting `oddHarmonicNum` to `Harmonic.oddHarmonic` at exponent
$s = 1$: `(oddHarmonicNum r : ℝ) = oddHarmonic r 1`. -/
theorem cast_oddHarmonicNum_eq_oddHarmonic (r : ℕ) :
    (oddHarmonicNum r : ℝ) = oddHarmonic r 1 := by
  rw [oddHarmonicNum_def, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    oddHarmonic_natCast_eq_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_one, one_div]

/-- Second odd harmonic number: $O_2 = 1 + \frac{1}{3} = \frac{4}{3}$. -/
theorem oddHarmonicNum_two : oddHarmonicNum 2 = 4 / 3 := by
  norm_num [oddHarmonicNum_succ]

/-- Third odd harmonic number: $O_3 = 1 + \frac{1}{3} + \frac{1}{5} = \frac{23}{15}$. -/
theorem oddHarmonicNum_three : oddHarmonicNum 3 = 23 / 15 := by
  norm_num [oddHarmonicNum_succ]

/-- Backward difference operator $\nabla \tau_n = \tau_n - \tau_{n - 1}$ for sequences indexed by
$\mathbb{N}$ (used for $n \ge 1$ in the modified Abel summation-by-parts formula). -/
def nablaDiff {G : Type*} [Sub G] (τ : ℕ → G) (n : ℕ) : G :=
  τ n - τ (n - 1)

/-- Function-level definitional expansion of `nablaDiff`. -/
theorem nablaDiff_def {G : Type*} [Sub G] (τ : ℕ → G) :
    nablaDiff τ = fun n ↦ τ n - τ (n - 1) := by
  rfl

/-- Pointwise evaluation of `nablaDiff`: $\nabla \tau_n = \tau_n - \tau_{n - 1}$. -/
@[simp, grind =]
theorem nablaDiff_apply {G : Type*} [Sub G] (τ : ℕ → G) (n : ℕ) :
    nablaDiff τ n = τ n - τ (n - 1) := by
  rfl

/-- Evaluation of `nablaDiff` at a successor index: $\nabla \tau_{n + 1} = \tau_{n + 1} - \tau_n$.
-/
theorem nablaDiff_succ {G : Type*} [Sub G] (τ : ℕ → G) (n : ℕ) :
    nablaDiff τ (n + 1) = τ (n + 1) - τ n := by
  rfl

/-- Reverse-forward difference operator $\dot{\Delta} \tau_n = \tau_n - \tau_{n + 1}$ for
sequences indexed by $\mathbb{N}$. -/
def dotDeltaDiff {G : Type*} [Sub G] (τ : ℕ → G) (n : ℕ) : G :=
  τ n - τ (n + 1)

/-- Function-level definitional expansion of `dotDeltaDiff`. -/
theorem dotDeltaDiff_def {G : Type*} [Sub G] (τ : ℕ → G) :
    dotDeltaDiff τ = fun n ↦ τ n - τ (n + 1) := by
  rfl

/-- Pointwise evaluation of `dotDeltaDiff`: $\dot{\Delta} \tau_n = \tau_n - \tau_{n + 1}$. -/
@[simp, grind =]
theorem dotDeltaDiff_apply {G : Type*} [Sub G] (τ : ℕ → G) (n : ℕ) :
    dotDeltaDiff τ n = τ n - τ (n + 1) := by
  rfl

end Papers.arxiv_2205_05905
