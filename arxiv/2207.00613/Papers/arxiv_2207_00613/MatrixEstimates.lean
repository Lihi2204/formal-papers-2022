module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Anshelevich, Austin Pritchett,
   "Product of exponentials concentrates around the exponential of the sum", arXiv:2207.00613v3,
   https://arxiv.org/abs/2207.00613. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00613.Defs
public import Papers.arxiv_2207_00613.MultiDefs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Matrix Exponential Estimates and Lie-Trotter Formulas

Formalization of Section 3 (`Matrix estimates`) and the Lie-Trotter product formula from Section 1
(plus the multi-generator exponential bounds required for Section 5) of Michael Anshelevich and
Austin Pritchett, *Product of exponentials concentrates around the exponential of the sum*
(`arXiv:2207.00613v3`, `Revision3-arXiv.tex`), working in complete real normed algebras and complex
square matrices.

## Main declarations

* `Papers.«arxiv-2207.00613».exp_div_pow_mul_exp_div_pow`: endpoint identity
  `(exp (A / n)) ^ n * (exp (B / n)) ^ n = exp A * exp B` for `0 < n`.
* `Papers.«arxiv-2207.00613».wordExpProd_of_commute`: when `Commute A B` and `0 < n`, every
  `w : BalancedWord2 n` satisfies `wordExpProd A B w = NormedSpace.exp (A + B)`.
* `Papers.«arxiv-2207.00613».norm_exp_mul_le` and `Papers.«arxiv-2207.00613».norm_mul_exp_le`:
  universal action bounds `‖exp C * X‖ ≤ Real.exp ‖C‖ * ‖X‖` and
  `‖X * exp C‖ ≤ ‖X‖ * Real.exp ‖C‖` holding without `‖(1 : 𝔸)‖ ≤ 1`.
* `Papers.«arxiv-2207.00613».norm_wordExpProd_le_of_norm_one_le`: uniform bound
  `‖wordExpProd A B w‖ ≤ Real.exp (‖A‖ + ‖B‖)` when `‖(1 : 𝔸)‖ ≤ 1`.
* `Papers.«arxiv-2207.00613».norm_wordExpProd_le_max_one_norm_one_mul_exp`: general bound
  `‖wordExpProd A B w‖ ≤ max 1 ‖(1 : 𝔸)‖ * Real.exp (‖A‖ + ‖B‖)` valid for arbitrary norms.
* `Papers.«arxiv-2207.00613».erratum_lemma_bounded_frobenius_counterexample`: counterexample to the
  unqualified Frobenius-norm bound of `Lemma:Bounded` on `2 × 2` matrices at `A = B = 0, n = 1`.
* `Papers.«arxiv-2207.00613».norm_exp_mul_exp_sub_exp_add_le`,
  `Papers.«arxiv-2207.00613».norm_exp_mul_exp_sub_exp_swap_le`,
  `Papers.«arxiv-2207.00613».norm_exp_div_mul_exp_div_sub_exp_add_sub_commutator_le`, and
  `Papers.«arxiv-2207.00613».eventually_norm_exp_div_mul_exp_div_le`:
  exact commutator bounds and `Lemma:Product-two`.
* `Papers.«arxiv-2207.00613».norm_wordExpProd_swapAt2_le`,
  `Papers.«arxiv-2207.00613».norm_wordExpProd_sub_le_swapDist2`,
  `Papers.«arxiv-2207.00613».norm_lieTrotter_sub_exp_add_le`, and
  `Papers.«arxiv-2207.00613».tendsto_lieTrotter`: `Prop:one-swap` (a), swap-Lipschitz estimate,
  `Prop:one-swap` (b), and the Lie-Trotter theorem in normed algebras and arbitrary matrix norms.
* `Papers.«arxiv-2207.00613».norm_wordExpProdMulti_swapAt_le` and
  `Papers.«arxiv-2207.00613».norm_lieTrotterMulti_sub_exp_sum_le`: multi-generator analogues for
  `BalancedWord N n`.

## Source correspondence

* `Revision3-arXiv.tex:87-93` (Lie-Trotter product formula) -> `tendsto_lieTrotter`,
  `tendsto_matrix_lieTrotter`, `tendsto_seminorm_matrix_lieTrotter`
* `Revision3-arXiv.tex:98` (Endpoint product formulas) -> `exp_div_pow_mul_exp_div_pow`,
  `exp_div_pow_mul_exp_div_pow_swap`, `matrix_exp_div_pow_mul_exp_div_pow`
* `Revision3-arXiv.tex:340-363` (`\label{Lemma:Bounded}`) -> `norm_wordExpProd_le_of_norm_one_le`,
  `matrix_operator_norm_wordExpProd_le`, `norm_wordExpProd_le_max_one_norm_one_mul_exp`
* `Revision3-arXiv.tex:369-401` (`\label{Lemma:Product-two}`) ->
  `norm_exp_div_mul_exp_div_sub_exp_add_sub_commutator_le`,
  `eventually_norm_exp_div_mul_exp_div_le`
* `Revision3-arXiv.tex:404-447` (`\label{Prop:one-swap}`) -> `norm_wordExpProd_swapAt2_le`,
  `norm_wordExpProd_sub_le_swapDist2`, `norm_lieTrotter_sub_exp_add_le`

## Formalization notes

`Revision3-arXiv.tex:337, 340-354` states Lemma `Lemma:Bounded` for any sub-multiplicative matrix
norm, explicitly listing the Frobenius norm, and bounds `‖e^C‖ ≤ e^{‖C‖}` termwise, which fails
at `k = 0` unless `‖1‖ ≤ 1` (`erratum_lemma_bounded_frobenius_counterexample` shows
`‖1‖_F = √2 > 1` on `Matrix (Fin 2) (Fin 2) ℂ`). We add `‖(1 : 𝔸)‖ ≤ 1` in
`norm_wordExpProd_le_of_norm_one_le`, prove the general bound
`norm_wordExpProd_le_max_one_norm_one_mul_exp` without `‖1‖ ≤ 1`, and verify that all downstream
estimates (`Lemma:Product-two`, `Prop:one-swap`, and Lie-Trotter) hold without `‖1‖ ≤ 1` using
`norm_exp_mul_le` and `norm_mul_exp_le`.
-/

public section

namespace Papers.arxiv_2207_00613

open Finset Filter Topology
open scoped Nat

/-! ### Elementary endpoint and commuting-word formulas -/

section Endpoint

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- For `0 < n`, `(exp (A / n)) ^ n * (exp (B / n)) ^ n = exp A * exp B`. -/
theorem exp_div_pow_mul_exp_div_pow (A B : 𝔸) {n : ℕ} (hn : 0 < n) :
    (NormedSpace.exp (((n : ℝ)⁻¹) • A)) ^ n * (NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n =
      NormedSpace.exp A * NormedSpace.exp B := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← NormedSpace.exp_nsmul, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ hne, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hne,
    one_smul]

/-- For `0 < n`, `(exp (B / n)) ^ n * (exp (A / n)) ^ n = exp B * exp A`. -/
theorem exp_div_pow_mul_exp_div_pow_swap (A B : 𝔸) {n : ℕ} (hn : 0 < n) :
    (NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n * (NormedSpace.exp (((n : ℝ)⁻¹) • A)) ^ n =
      NormedSpace.exp B * NormedSpace.exp A :=
  exp_div_pow_mul_exp_div_pow B A hn

private theorem list_prod_exp_smul_of_commute {c : ℝ} {L : List 𝔸}
    (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute x y) :
    (L.map fun x ↦ NormedSpace.exp (c • x)).prod = NormedSpace.exp (c • L.sum) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  induction L with
  | nil => simp
  | cons a t ih =>
    have ht : ∀ x ∈ t, ∀ y ∈ t, Commute x y := fun x hx y hy ↦
      hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hca : Commute a t.sum := Commute.list_sum_right a t fun y hy ↦
      hcomm a List.mem_cons_self y (List.mem_cons_of_mem a hy)
    have hsmul : Commute (c • a) (c • t.sum) := (hca.smul_left c).smul_right c
    rw [List.map_cons, List.prod_cons, ih ht, List.sum_cons, smul_add,
      ← NormedSpace.exp_add_of_commute hsmul]

/-- If `Commute A B` and `0 < n`, every balanced word `w : BalancedWord2 n` evaluates to
`NormedSpace.exp (A + B)`. -/
theorem wordExpProd_of_commute {A B : 𝔸} (hAB : Commute A B) {n : ℕ} (hn : 0 < n)
    (w : BalancedWord2 n) : wordExpProd A B w = NormedSpace.exp (A + B) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let L : List 𝔸 := List.ofFn fun i : Fin (2 * n) ↦ (w.letter i).select A B
  have hmap :
      (List.ofFn fun i : Fin (2 * n) ↦
        NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select A B)) =
        L.map (fun x ↦ NormedSpace.exp (((n : ℝ)⁻¹) • x)) := by
    simp [L, List.map_ofFn, Function.comp_def]
  have hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute x y := by
    intro x hx y hy
    simp only [L, List.mem_ofFn] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    cases w.letter i <;> cases w.letter j <;> simp [Commute.refl, hAB, hAB.symm]
  have hsum : L.sum = n • A + n • B := by
    rw [show L.sum = ∑ i : Fin (2 * n), (w.letter i).select A B by simp [L, List.sum_ofFn]]
    have hsplit : ∀ i : Fin (2 * n), (w.letter i).select A B =
        (if w.letter i = .A then A else 0) + (if w.letter i = .B then B else 0) := by
      intro i; cases h : w.letter i <;> simp
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const]
    rw [w.card_A, w.card_B]
  rw [wordExpProd_def, hmap, list_prod_exp_smul_of_commute hcomm, hsum,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_add, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- If `A` commutes pairwise and `0 < n`, every multi-generator balanced word
`w : BalancedWord N n` evaluates to `NormedSpace.exp (∑ k : Fin N, A k)`. -/
theorem wordExpProdMulti_of_commute {N : ℕ} {A : Fin N → 𝔸}
    (hA : Pairwise fun k l ↦ Commute (A k) (A l)) {n : ℕ} (hn : 0 < n) (w : BalancedWord N n) :
    wordExpProdMulti A w = NormedSpace.exp (∑ k : Fin N, A k) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let L : List 𝔸 := List.ofFn fun i : Fin (N * n) ↦ A (w.letter i)
  have hmap :
      (List.ofFn fun i : Fin (N * n) ↦ NormedSpace.exp (((n : ℝ)⁻¹) • A (w.letter i))) =
        L.map (fun x ↦ NormedSpace.exp (((n : ℝ)⁻¹) • x)) := by
    simp [L, List.map_ofFn, Function.comp_def]
  have hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute x y := by
    intro x hx y hy
    simp only [L, List.mem_ofFn] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    by_cases h : w.letter i = w.letter j
    · rw [h]
    · exact hA h
  have hsum : L.sum = n • ∑ k : Fin N, A k := by
    rw [show L.sum = ∑ i : Fin (N * n), A (w.letter i) by simp [L, List.sum_ofFn]]
    have hfiber :
        ∑ i : Fin (N * n), A (w.letter i) =
          ∑ k : Fin N, ∑ _i ∈ Finset.univ.filter (fun i : Fin (N * n) ↦ w.letter i = k), A k := by
      symm
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (N * n))) w.letter
        (fun i ↦ A (w.letter i))]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦
        congrArg A (Finset.mem_filter.mp hi).2.symm
    rw [hfiber]
    simp_rw [Finset.sum_const, w.card_letter, ← Finset.smul_sum]
  rw [wordExpProdMulti_def, hmap, list_prod_exp_smul_of_commute hcomm, hsum,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

end Endpoint

section MatrixEndpoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix endpoint formula (`Revision3-arXiv.tex:98`):
`(exp (A / n)) ^ n * (exp (B / n)) ^ n = exp A * exp B` for `0 < n`. -/
theorem matrix_exp_div_pow_mul_exp_div_pow (A B : Matrix ι ι ℂ) {n : ℕ} (hn : 0 < n) :
    (NormedSpace.exp (((n : ℝ)⁻¹) • A)) ^ n * (NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n =
      NormedSpace.exp A * NormedSpace.exp B := by
  open scoped Matrix.Norms.Operator in
  exact exp_div_pow_mul_exp_div_pow A B hn

/-- Swapped matrix endpoint formula (`Revision3-arXiv.tex:98`):
`(exp (B / n)) ^ n * (exp (A / n)) ^ n = exp B * exp A` for `0 < n`. -/
theorem matrix_exp_div_pow_mul_exp_div_pow_swap (A B : Matrix ι ι ℂ) {n : ℕ} (hn : 0 < n) :
    (NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n * (NormedSpace.exp (((n : ℝ)⁻¹) • A)) ^ n =
      NormedSpace.exp B * NormedSpace.exp A :=
  matrix_exp_div_pow_mul_exp_div_pow B A hn

end MatrixEndpoint

/-! ### Universal exponential action bounds, `Lemma:Bounded`, and Frobenius erratum -/

section Bounded

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem norm_list_sum_le (L : List 𝔸) : ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le a t.sum).trans (add_le_add le_rfl ih)

/-- Universal left-multiplication bound for `NormedSpace.exp`, valid WITHOUT `‖(1 : 𝔸)‖ ≤ 1`:
`‖exp C * X‖ ≤ Real.exp ‖C‖ * ‖X‖`. -/
theorem norm_exp_mul_le (C X : 𝔸) :
    ‖NormedSpace.exp C * X‖ ≤ Real.exp ‖C‖ * ‖X‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hsumCX :
      HasSum (fun k : ℕ ↦ ((k !⁻¹ : ℝ) • C ^ k) * X) (NormedSpace.exp C * X) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) C).mul_right X
  have hbound : HasSum (fun k : ℕ ↦ (k !⁻¹ : ℝ) * ‖C‖ ^ k * ‖X‖) (Real.exp ‖C‖ * ‖X‖) := by
    have hre : HasSum (fun k : ℕ ↦ (k !⁻¹ : ℝ) • ‖C‖ ^ k) (Real.exp ‖C‖) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖C‖
    simpa only [smul_eq_mul] using hre.mul_right ‖X‖
  refine hsumCX.norm_le_of_bounded hbound fun k ↦ ?_
  rw [smul_mul_assoc, norm_smul, Real.norm_of_nonneg (by positivity)]
  cases k with
  | zero => simp
  | succ m =>
    rw [mul_assoc]
    gcongr
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_pow_le' C (Nat.succ_pos m)) (norm_nonneg X))

/-- Universal right-multiplication bound for `NormedSpace.exp`, valid WITHOUT `‖(1 : 𝔸)‖ ≤ 1`:
`‖X * exp C‖ ≤ ‖X‖ * Real.exp ‖C‖`. -/
theorem norm_mul_exp_le (X C : 𝔸) :
    ‖X * NormedSpace.exp C‖ ≤ ‖X‖ * Real.exp ‖C‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hsumXC :
      HasSum (fun k : ℕ ↦ X * ((k !⁻¹ : ℝ) • C ^ k)) (X * NormedSpace.exp C) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) C).mul_left X
  have hbound : HasSum (fun k : ℕ ↦ ‖X‖ * ((k !⁻¹ : ℝ) * ‖C‖ ^ k)) (‖X‖ * Real.exp ‖C‖) := by
    have hre : HasSum (fun k : ℕ ↦ (k !⁻¹ : ℝ) • ‖C‖ ^ k) (Real.exp ‖C‖) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖C‖
    simpa only [smul_eq_mul] using hre.mul_left ‖X‖
  refine hsumXC.norm_le_of_bounded hbound fun k ↦ ?_
  rw [mul_smul_comm, norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm]
  gcongr
  cases k with
  | zero => simp
  | succ m =>
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_pow_le' C (Nat.succ_pos m)) (norm_nonneg X))

private theorem norm_list_prod_exp_smul_mul_le (c : ℝ) (L : List 𝔸) (X : 𝔸) :
    ‖(L.map fun x ↦ NormedSpace.exp (c • x)).prod * X‖ ≤
      Real.exp (|c| * (L.map norm).sum) * ‖X‖ := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    calc
      ‖NormedSpace.exp (c • a) * ((t.map fun x ↦ NormedSpace.exp (c • x)).prod * X)‖ ≤
          Real.exp ‖c • a‖ * ‖(t.map fun x ↦ NormedSpace.exp (c • x)).prod * X‖ :=
        norm_exp_mul_le _ _
      _ ≤ Real.exp (|c| * ‖a‖) * (Real.exp (|c| * (t.map norm).sum) * ‖X‖) := by
        gcongr
        rw [norm_smul, Real.norm_eq_abs]
      _ = Real.exp (|c| * ((a :: t).map norm).sum) * ‖X‖ := by
        rw [← mul_assoc, ← Real.exp_add, List.map_cons, List.sum_cons, mul_add]

private theorem norm_mul_list_prod_exp_smul_le (X : 𝔸) (c : ℝ) (L : List 𝔸) :
    ‖X * (L.map fun x ↦ NormedSpace.exp (c • x)).prod‖ ≤
      ‖X‖ * Real.exp (|c| * (L.map norm).sum) := by
  induction L generalizing X with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    calc
      ‖(X * NormedSpace.exp (c • a)) * (t.map fun x ↦ NormedSpace.exp (c • x)).prod‖ ≤
          ‖X * NormedSpace.exp (c • a)‖ * Real.exp (|c| * (t.map norm).sum) := ih _
      _ ≤ (‖X‖ * Real.exp ‖c • a‖) * Real.exp (|c| * (t.map norm).sum) := by
        gcongr; exact norm_mul_exp_le _ _
      _ = ‖X‖ * Real.exp (|c| * ((a :: t).map norm).sum) := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc, ← Real.exp_add, List.map_cons, List.sum_cons,
          mul_add]

private theorem norm_sandwich_list_prod_exp_smul_le (c : ℝ) (L₁ L₂ : List 𝔸) (X : 𝔸) :
    ‖(L₁.map fun x ↦ NormedSpace.exp (c • x)).prod * X *
        (L₂.map fun x ↦ NormedSpace.exp (c • x)).prod‖ ≤
      Real.exp (|c| * ((L₁.map norm).sum + (L₂.map norm).sum)) * ‖X‖ := by
  calc
    ‖((L₁.map fun x ↦ NormedSpace.exp (c • x)).prod * X) *
        (L₂.map fun x ↦ NormedSpace.exp (c • x)).prod‖ ≤
        ‖(L₁.map fun x ↦ NormedSpace.exp (c • x)).prod * X‖ *
          Real.exp (|c| * (L₂.map norm).sum) := norm_mul_list_prod_exp_smul_le _ _ _
    _ ≤ (Real.exp (|c| * (L₁.map norm).sum) * ‖X‖) * Real.exp (|c| * (L₂.map norm).sum) := by
      gcongr; exact norm_list_prod_exp_smul_mul_le _ _ _
    _ = Real.exp (|c| * ((L₁.map norm).sum + (L₂.map norm).sum)) * ‖X‖ := by
      rw [mul_right_comm, ← Real.exp_add, ← mul_add]

private theorem norm_mul_pow_exp_le (Z C : 𝔸) (k : ℕ) :
    ‖Z * (NormedSpace.exp C) ^ k‖ ≤ ‖Z‖ * Real.exp (k * ‖C‖) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [← NormedSpace.exp_nsmul]
  calc
    ‖Z * NormedSpace.exp (k • C)‖ ≤ ‖Z‖ * Real.exp ‖k • C‖ := norm_mul_exp_le _ _
    _ = ‖Z‖ * Real.exp (k * ‖C‖) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]

private theorem norm_pow_list_prod_exp_mul_le (c : ℝ) (L : List 𝔸) (j : ℕ) (Z : 𝔸) :
    ‖((L.map fun x ↦ NormedSpace.exp (c • x)).prod) ^ j * Z‖ ≤
      Real.exp ((j : ℝ) * (|c| * (L.map norm).sum)) * ‖Z‖ := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    calc
      ‖(L.map fun x ↦ NormedSpace.exp (c • x)).prod *
            (((L.map fun x ↦ NormedSpace.exp (c • x)).prod) ^ k * Z)‖ ≤
          Real.exp (|c| * (L.map norm).sum) *
            ‖((L.map fun x ↦ NormedSpace.exp (c • x)).prod) ^ k * Z‖ :=
        norm_list_prod_exp_smul_mul_le c L _
      _ ≤ Real.exp (|c| * (L.map norm).sum) *
            (Real.exp ((k : ℝ) * (|c| * (L.map norm).sum)) * ‖Z‖) := by gcongr
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * (|c| * (L.map norm).sum)) * ‖Z‖ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem sum_norm_word2_eq (A B : 𝔸) {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) :
    (n : ℝ)⁻¹ * ((List.ofFn fun i : Fin (2 * n) ↦ (w.letter i).select A B).map norm).sum =
      ‖A‖ + ‖B‖ := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfn : ((List.ofFn fun i : Fin (2 * n) ↦ (w.letter i).select A B).map norm).sum =
      ∑ i : Fin (2 * n), ‖(w.letter i).select A B‖ := by
    simp [List.map_ofFn, Function.comp_def, List.sum_ofFn]
  rw [hfn]
  have hsplit : ∀ i : Fin (2 * n), ‖(w.letter i).select A B‖ =
      (if w.letter i = .A then ‖A‖ else 0) + (if w.letter i = .B then ‖B‖ else 0) := by
    intro i; cases w.letter i <;> simp
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, w.card_A, w.card_B, nsmul_eq_mul, ← mul_add, ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul]

/-- General bound on `wordExpProd` valid WITHOUT `‖(1 : 𝔸)‖ ≤ 1`:
`‖wordExpProd A B w‖ ≤ max 1 ‖(1 : 𝔸)‖ * Real.exp (‖A‖ + ‖B‖)`. -/
theorem norm_wordExpProd_le_max_one_norm_one_mul_exp (A B : 𝔸) {n : ℕ} (w : BalancedWord2 n) :
    ‖wordExpProd A B w‖ ≤ max 1 ‖(1 : 𝔸)‖ * Real.exp (‖A‖ + ‖B‖) := by
  by_cases hn : n = 0
  · subst hn
    rw [wordExpProd_zero_word]
    have hexp : 1 ≤ Real.exp (‖A‖ + ‖B‖) := Real.one_le_exp (by positivity)
    calc
      ‖(1 : 𝔸)‖ ≤ max 1 ‖(1 : 𝔸)‖ * 1 := by simp
      _ ≤ max 1 ‖(1 : 𝔸)‖ * Real.exp (‖A‖ + ‖B‖) := by gcongr
  · let L : List 𝔸 := List.ofFn fun i : Fin (2 * n) ↦ (w.letter i).select A B
    have hmap :
        (List.ofFn fun i : Fin (2 * n) ↦
          NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select A B)) =
          L.map (fun x ↦ NormedSpace.exp (((n : ℝ)⁻¹) • x)) := by
      simp [L, List.map_ofFn, Function.comp_def]
    rw [wordExpProd_def, hmap]
    have hprod := norm_list_prod_exp_smul_mul_le ((n : ℝ)⁻¹) L (1 : 𝔸)
    rw [mul_one, abs_of_nonneg (by positivity), sum_norm_word2_eq A B (Nat.pos_of_ne_zero hn) w]
      at hprod
    exact (hprod.trans_eq (mul_comm _ _)).trans (by gcongr; exact le_max_right _ _)

/-- **Lemma (`\label{Lemma:Bounded}`, `Revision3-arXiv.tex:340-363`)**:
In any complete normed real algebra with `‖(1 : 𝔸)‖ ≤ 1`, every balanced word product satisfies
`‖wordExpProd A B w‖ ≤ Real.exp (‖A‖ + ‖B‖)` uniformly in `n` and `w`. -/
theorem norm_wordExpProd_le_of_norm_one_le (h_one : ‖(1 : 𝔸)‖ ≤ 1) (A B : 𝔸) {n : ℕ}
    (w : BalancedWord2 n) :
    ‖wordExpProd A B w‖ ≤ Real.exp (‖A‖ + ‖B‖) := by
  simpa [max_eq_left h_one] using norm_wordExpProd_le_max_one_norm_one_mul_exp A B w

end Bounded

section MatrixBounded

open scoped Matrix.Norms.Operator in
/-- Specialization of `Lemma:Bounded` (`Revision3-arXiv.tex:340-363`) to complex matrices under the
operator norm (`Matrix.Norms.Operator`), where `‖1‖ ≤ 1` holds automatically. -/
theorem matrix_operator_norm_wordExpProd_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) {n : ℕ} (w : BalancedWord2 n) :
    ‖wordExpProd A B w‖ ≤ Real.exp (‖A‖ + ‖B‖) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by simp [Subsingleton.elim (1 : Matrix ι ι ℂ) 0]
    exact norm_wordExpProd_le_of_norm_one_le h1 A B w
  | inr _ =>
    exact norm_wordExpProd_le_of_norm_one_le (by simp) A B w

open scoped Matrix.Norms.Frobenius in
/-- **Erratum counterexample for `Lemma:Bounded` (`Revision3-arXiv.tex:337,340-354`)**:
Under the Frobenius norm (`Matrix.Norms.Frobenius`) on `2 × 2` complex matrices, taking
`A = B = 0`, `n = 1`, and `w = stdWord2 1`, the word product is `I₂` with Frobenius norm `√2`,
whereas `exp (‖0‖ + ‖0‖) = 1 < √2`. -/
theorem erratum_lemma_bounded_frobenius_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 0
    let B : Matrix (Fin 2) (Fin 2) ℂ := 0
    let w : BalancedWord2 1 := stdWord2 1
    ‖wordExpProd A B w‖ = Real.sqrt 2 ∧
      Real.exp (‖A‖ + ‖B‖) = 1 ∧ Real.exp (‖A‖ + ‖B‖) < ‖wordExpProd A B w‖ := by
  intro A B w
  have hw : wordExpProd A B w = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [A, B, w, wordExpProd_stdWord2]
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = Real.sqrt 2 := by
    have hnn : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖₊ = NNReal.sqrt 2 := by
      simpa using (Matrix.frobenius_nnNorm_one (n := Fin 2) (α := ℂ))
    simpa [Real.coe_sqrt] using congrArg NNReal.toReal hnn
  have hexp0 : Real.exp (‖A‖ + ‖B‖) = 1 := by simp [A, B]
  have hlt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨by rw [hw, hnorm1], hexp0, by rw [hw, hnorm1, hexp0]; exact hlt⟩

end MatrixBounded

/-! ### Exact commutator exponential bounds and `Lemma:Product-two` -/

section CommutatorBounds

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

private theorem hasDerivAt_exp_smul_sub_const_mul (X Y : 𝔸) (t s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Y) * X * NormedSpace.exp ((t - u) • Y))
      (NormedSpace.exp (s • Y) * (Y * X - X * Y) * NormedSpace.exp ((t - s) • Y)) s := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h1c : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Y) * X)
      ((NormedSpace.exp (s • Y) * Y) * X) s := (hasDerivAt_exp_smul_const Y s).mul_const X
  have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • Y))
      ((-1 : ℝ) • (Y * NormedSpace.exp ((t - s) • Y))) s :=
    (hasDerivAt_exp_smul_const' Y (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
  convert h1c.mul h2 using 1
  simp only [neg_smul, one_smul]
  noncomm_ring

private theorem exp_mul_sub_mul_exp (X Y : 𝔸) (t : ℝ) :
    NormedSpace.exp (t • Y) * X - X * NormedSpace.exp (t • Y) =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp (s • Y) * (Y * X - X * Y) * NormedSpace.exp ((t - s) • Y) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hcont : Continuous fun s : ℝ ↦
      NormedSpace.exp (s • Y) * (Y * X - X * Y) * NormedSpace.exp ((t - s) • Y) :=
    (((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul_const
      (Y * X - X * Y)).mul
      (NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_smul_sub_const_mul X Y t s) (hcont.intervalIntegrable 0 t)
  simp only [sub_self, zero_smul, NormedSpace.exp_zero, mul_one, one_mul, sub_zero] at hftc
  exact hftc.symm

private theorem norm_exp_mul_sub_mul_exp_le (X Y : 𝔸) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • Y) * X - X * NormedSpace.exp (t • Y)‖ ≤
      t * Real.exp (t * ‖Y‖) * ‖X * Y - Y * X‖ := by
  rw [exp_mul_sub_mul_exp]
  calc
    ‖∫ s in (0 : ℝ)..t,
        NormedSpace.exp (s • Y) * (Y * X - X * Y) * NormedSpace.exp ((t - s) • Y)‖ ≤
        (Real.exp (t * ‖Y‖) * ‖X * Y - Y * X‖) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [Set.uIoc_of_le ht] at hs
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        calc
          ‖(NormedSpace.exp (s • Y) * (Y * X - X * Y)) * NormedSpace.exp ((t - s) • Y)‖ ≤
              ‖NormedSpace.exp (s • Y) * (Y * X - X * Y)‖ * Real.exp ‖(t - s) • Y‖ :=
            norm_mul_exp_le _ _
          _ ≤ (Real.exp ‖s • Y‖ * ‖Y * X - X * Y‖) * Real.exp ‖(t - s) • Y‖ := by
            gcongr; exact norm_exp_mul_le _ _
          _ = Real.exp (s * ‖Y‖) * ‖X * Y - Y * X‖ * Real.exp ((t - s) * ‖Y‖) := by
            rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_smul, Real.norm_of_nonneg hts,
              ← norm_neg (X * Y - Y * X), neg_sub]
          _ = Real.exp (t * ‖Y‖) * ‖X * Y - Y * X‖ := by
            rw [mul_right_comm, ← Real.exp_add]; ring_nf
    _ = t * Real.exp (t * ‖Y‖) * ‖X * Y - Y * X‖ := by
      rw [sub_zero, abs_of_nonneg ht]; ring

private theorem hasDerivAt_exp_smul_add_split (X Y : 𝔸) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        NormedSpace.exp (u • X) * NormedSpace.exp (u • Y) * NormedSpace.exp ((1 - u) • (X + Y)))
      (NormedSpace.exp (t • X) *
          (X * NormedSpace.exp (t • Y) - NormedSpace.exp (t • Y) * X) *
          NormedSpace.exp ((1 - t) • (X + Y))) t := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hXY := (hasDerivAt_exp_smul_const X t).mul (hasDerivAt_exp_smul_const Y t)
  have hZ : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((1 - u) • (X + Y)))
      ((-1 : ℝ) • ((X + Y) * NormedSpace.exp ((1 - t) • (X + Y)))) t :=
    (hasDerivAt_exp_smul_const' (X + Y) (1 - t)).scomp t ((hasDerivAt_id t).const_sub 1)
  have hcomm' : NormedSpace.exp (t • Y) * Y = Y * NormedSpace.exp (t • Y) :=
    (Commute.smul_right (Commute.refl Y) t).exp_right.symm.eq
  refine (hXY.mul hZ).congr_deriv ?_
  rw [neg_smul, one_smul, mul_neg]
  calc
    (NormedSpace.exp (t • X) * X * NormedSpace.exp (t • Y) +
          NormedSpace.exp (t • X) * (NormedSpace.exp (t • Y) * Y)) *
        NormedSpace.exp ((1 - t) • (X + Y)) +
      -(NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
          ((X + Y) * NormedSpace.exp ((1 - t) • (X + Y)))) =
        NormedSpace.exp (t • X) * (X * NormedSpace.exp (t • Y) + NormedSpace.exp (t • Y) * Y -
          NormedSpace.exp (t • Y) * (X + Y)) * NormedSpace.exp ((1 - t) • (X + Y)) := by
      noncomm_ring
    _ = NormedSpace.exp (t • X) *
          (X * NormedSpace.exp (t • Y) - NormedSpace.exp (t • Y) * X) *
          NormedSpace.exp ((1 - t) • (X + Y)) := by
      rw [mul_add, hcomm']; congr 2; abel

/-- Sharp universal commutator bound for `exp X * exp Y - exp (X + Y)`, valid in ANY complete
real normed algebra WITHOUT `‖(1 : 𝔸)‖ ≤ 1`:
`‖exp X * exp Y - exp (X + Y)‖ ≤ (1 / 2) * ‖X * Y - Y * X‖ * Real.exp (‖X‖ + ‖Y‖)`. -/
theorem norm_exp_mul_exp_sub_exp_add_le (X Y : 𝔸) :
    ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y)‖ ≤
      (1 / 2 : ℝ) * ‖X * Y - Y * X‖ * Real.exp (‖X‖ + ‖Y‖) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let phi : ℝ → 𝔸 := fun t ↦
    NormedSpace.exp (t • X) * (X * NormedSpace.exp (t • Y) - NormedSpace.exp (t • Y) * X) *
      NormedSpace.exp ((1 - t) • (X + Y))
  have hcont : Continuous phi :=
    (((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
      ((continuous_const.mul
        (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))).sub
        ((NormedSpace.exp_continuous.comp
          (continuous_id.smul continuous_const)).mul_const X))).mul
      (NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_exp_smul_add_split X Y t) (hcont.intervalIntegrable 0 1)
  simp only [sub_self, zero_smul, NormedSpace.exp_zero, mul_one, one_smul, one_mul,
    sub_zero] at hftc
  have hpoint : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖phi t‖ ≤ t * (Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) := by
    intro t ht
    have hcomm_norm := norm_exp_mul_sub_mul_exp_le X Y ht.1.le
    rw [← norm_neg, neg_sub] at hcomm_norm
    calc
      ‖phi t‖ ≤
          ‖NormedSpace.exp (t • X) * (X * NormedSpace.exp (t • Y) - NormedSpace.exp (t • Y) * X)‖ *
            Real.exp ‖(1 - t) • (X + Y)‖ := norm_mul_exp_le _ _
      _ ≤ (Real.exp ‖t • X‖ * ‖X * NormedSpace.exp (t • Y) - NormedSpace.exp (t • Y) * X‖) *
            Real.exp ‖(1 - t) • (X + Y)‖ := by gcongr; exact norm_exp_mul_le _ _
      _ ≤ (Real.exp (t * ‖X‖) * (t * Real.exp (t * ‖Y‖) * ‖X * Y - Y * X‖)) *
            Real.exp ((1 - t) * (‖X‖ + ‖Y‖)) := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hadd : Real.exp ((1 - t) * ‖X + Y‖) ≤ Real.exp ((1 - t) * (‖X‖ + ‖Y‖)) := by
          gcongr; exact norm_add_le X Y
        have hleft :
            Real.exp (t * ‖X‖) * ‖X * NormedSpace.exp (t • Y) - NormedSpace.exp (t • Y) * X‖ ≤
              Real.exp (t * ‖X‖) * (t * Real.exp (t * ‖Y‖) * ‖X * Y - Y * X‖) :=
          mul_le_mul_of_nonneg_left hcomm_norm (by positivity)
        have htnn : 0 ≤ t := ht.1.le
        exact mul_le_mul hleft hadd (by positivity) (by positivity)
      _ = t * (Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) := by
        calc
          _ = t * ((Real.exp (t * ‖X‖) * Real.exp (t * ‖Y‖)) *
                Real.exp ((1 - t) * (‖X‖ + ‖Y‖))) * ‖X * Y - Y * X‖ := by ring
          _ = t * Real.exp (t * ‖X‖ + t * ‖Y‖ + (1 - t) * (‖X‖ + ‖Y‖)) *
                ‖X * Y - Y * X‖ := by rw [← Real.exp_add, ← Real.exp_add]
          _ = t * (Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) := by
            have hexp : t * ‖X‖ + t * ‖Y‖ + (1 - t) * (‖X‖ + ‖Y‖) = ‖X‖ + ‖Y‖ := by ring
            rw [hexp, mul_assoc]
  have hle : ‖∫ t in (0 : ℝ)..1, phi t‖ ≤
      ∫ t in (0 : ℝ)..1, t * (Real.exp (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖) :=
    intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (Filter.Eventually.of_forall hpoint)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
  rw [← hftc]
  exact hle.trans_eq (by rw [intervalIntegral.integral_mul_const, integral_id]; ring)

/-- Sharp universal commutator bound for `exp X * exp Y - exp Y * exp X`, valid WITHOUT
`‖(1 : 𝔸)‖ ≤ 1`:
`‖exp X * exp Y - exp Y * exp X‖ ≤ ‖X * Y - Y * X‖ * Real.exp (‖X‖ + ‖Y‖)`. -/
theorem norm_exp_mul_exp_sub_exp_swap_le (X Y : 𝔸) :
    ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp Y * NormedSpace.exp X‖ ≤
      ‖X * Y - Y * X‖ * Real.exp (‖X‖ + ‖Y‖) := by
  have h1 := norm_exp_mul_exp_sub_exp_add_le X Y
  have h2 := norm_exp_mul_exp_sub_exp_add_le Y X
  rw [add_comm Y X, ← norm_neg (Y * X - X * Y), neg_sub, add_comm ‖Y‖ ‖X‖] at h2
  calc
    ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp Y * NormedSpace.exp X‖ =
        ‖(NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y)) -
          (NormedSpace.exp Y * NormedSpace.exp X - NormedSpace.exp (X + Y))‖ := by
      congr 1; abel
    _ ≤ ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y)‖ +
        ‖NormedSpace.exp Y * NormedSpace.exp X - NormedSpace.exp (X + Y)‖ := norm_sub_le _ _
    _ ≤ (1 / 2 : ℝ) * ‖X * Y - Y * X‖ * Real.exp (‖X‖ + ‖Y‖) +
        (1 / 2 : ℝ) * ‖X * Y - Y * X‖ * Real.exp (‖X‖ + ‖Y‖) := add_le_add h1 h2
    _ = ‖X * Y - Y * X‖ * Real.exp (‖X‖ + ‖Y‖) := by ring

/-- Cubic-tail estimate (`Revision3-arXiv.tex:387-392`): for `1 ≤ n` (hence `0 < n`), subtracting
the second-order commutator `(1 / (2 * n^2)) • (A * B - B * A)` from
`exp (A / n) * exp (B / n) - exp ((A + B) / n)` leaves remainder at most
`(2 / n^3) * Real.exp (‖A‖ + ‖B‖)`. -/
theorem norm_exp_div_mul_exp_div_sub_exp_add_sub_commutator_le (A B : 𝔸) {n : ℕ} (hn : 1 ≤ n) :
    ‖NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B) -
        NormedSpace.exp (((n : ℝ)⁻¹) • (A + B)) -
        ((1 / (2 * (n : ℝ) ^ 2)) • (A * B - B * A))‖ ≤
      (2 / (n : ℝ) ^ 3) * Real.exp (‖A‖ + ‖B‖) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let X : 𝔸 := ((n : ℝ)⁻¹) • A
  let Y : 𝔸 := ((n : ℝ)⁻¹) • B
  have hquad : ((1 / (2 : ℝ)) • (X * Y - Y * X)) = (1 / (2 * (n : ℝ) ^ 2)) • (A * B - B * A) := by
    simp only [X, Y, smul_mul_smul_comm, ← smul_sub, smul_smul]
    congr 1; ring
  let g : ℕ → 𝔸 := fun m ↦
    (∑ k ∈ Finset.range (m + 1),
      ((k !⁻¹ : ℝ) • X ^ k) * (((m - k)!⁻¹ : ℝ) • Y ^ (m - k))) - (m !⁻¹ : ℝ) • (X + Y) ^ m
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g, Finset.sum_range_succ, Nat.factorial]; abel
  have hg2 : g 2 = (1 / (2 : ℝ)) • (X * Y - Y * X) := by
    have hpow2 : (X + Y) ^ 2 = X ^ 2 + X * Y + Y * X + Y ^ 2 := by rw [sq, sq, sq]; noncomm_ring
    simp only [g, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, one_smul, pow_zero, pow_one, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, hpow2, smul_add, smul_sub]
    rw [show ((2 : ℝ)⁻¹ : ℝ) = (1 / 2 : ℝ) by norm_num]
    have hhalf : X * Y - (1 / 2 : ℝ) • (X * Y) = (1 / 2 : ℝ) • (X * Y) := by
      have h1 : (1 : ℝ) • (X * Y) - (1 / 2 : ℝ) • (X * Y) = (1 / 2 : ℝ) • (X * Y) := by
        rw [← sub_smul]; norm_num
      simpa only [one_smul] using h1
    calc
      (1 / 2 : ℝ) • Y ^ 2 + X * Y + (1 / 2 : ℝ) • X ^ 2 -
          ((1 / 2 : ℝ) • X ^ 2 + (1 / 2 : ℝ) • (X * Y) + (1 / 2 : ℝ) • (Y * X) +
            (1 / 2 : ℝ) • Y ^ 2) = (X * Y - (1 / 2 : ℝ) • (X * Y)) - (1 / 2 : ℝ) • (Y * X) := by
        abel
      _ = (1 / 2 : ℝ) • (X * Y) - (1 / 2 : ℝ) • (Y * X) := by rw [hhalf]
  have hsumX := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X
  have hsumY := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) Y
  have hhasX := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hhasY := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Y
  have hprod_has :
      HasSum (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
        ((k !⁻¹ : ℝ) • X ^ k) * (((m - k)!⁻¹ : ℝ) • Y ^ (m - k)))
        (NormedSpace.exp X * NormedSpace.exp Y) := by
    simpa only [hhasX.tsum_eq, hhasY.tsum_eq] using
      hasSum_sum_range_mul_of_summable_norm hsumX hsumY
  have hshift_has :
      HasSum (fun m : ℕ ↦ g (m + 3))
        (NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y) -
          (1 / (2 * (n : ℝ) ^ 2)) • (A * B - B * A)) := by
    have hsum3 : ∑ m ∈ Finset.range 3, g m = (1 / (2 * (n : ℝ) ^ 2)) • (A * B - B * A) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hg0, hg1, hg2,
        zero_add, zero_add, hquad]
    have hraw := (hasSum_nat_add_iff' (f := g) 3).2
      (hprod_has.sub (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (X + Y)))
    rwa [hsum3] at hraw
  have hterm_le : ∀ m : ℕ,
      ‖g (m + 3)‖ ≤ (2 / (n : ℝ) ^ 3) * (((m + 3)!⁻¹ : ℝ) * (‖A‖ + ‖B‖) ^ (m + 3)) := by
    intro m
    let r : ℝ := ‖A‖ + ‖B‖
    have hXY_norm : ∀ k : ℕ, ‖X ^ k * Y ^ (m + 3 - k)‖ ≤
        (‖A‖ / (n : ℝ)) ^ k * (‖B‖ / (n : ℝ)) ^ (m + 3 - k) := by
      intro k
      have hX_le : ∀ j, j ≠ 0 → ‖X ^ j‖ ≤ (‖A‖ / (n : ℝ)) ^ j := fun j hj ↦
        (norm_pow_le' X (Nat.pos_of_ne_zero hj)).trans_eq (by
          simp [X, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), inv_mul_eq_div])
      have hY_le : ∀ j, j ≠ 0 → ‖Y ^ j‖ ≤ (‖B‖ / (n : ℝ)) ^ j := fun j hj ↦
        (norm_pow_le' Y (Nat.pos_of_ne_zero hj)).trans_eq (by
          simp [Y, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), inv_mul_eq_div])
      by_cases hk0 : k = 0
      · subst hk0; simpa using hY_le (m + 3) (by omega)
      · by_cases hm0 : m + 3 - k = 0
        · rw [hm0, pow_zero, pow_zero, mul_one, mul_one]; exact hX_le k hk0
        · exact (norm_mul_le _ _).trans (mul_le_mul (hX_le k hk0) (hY_le _ hm0)
            (by positivity) (by positivity))
    have hprod_bd :
        ‖∑ k ∈ Finset.range (m + 4),
            ((k !⁻¹ : ℝ) • X ^ k) * (((m + 3 - k)!⁻¹ : ℝ) • Y ^ (m + 3 - k))‖ ≤
          ((m + 3)!⁻¹ : ℝ) * (r ^ (m + 3) / (n : ℝ) ^ (m + 3)) := by
      calc
        ‖∑ k ∈ Finset.range (m + 4),
            ((k !⁻¹ : ℝ) • X ^ k) * (((m + 3 - k)!⁻¹ : ℝ) • Y ^ (m + 3 - k))‖ ≤
            ∑ k ∈ Finset.range (m + 4),
              ‖((k !⁻¹ : ℝ) • X ^ k) * (((m + 3 - k)!⁻¹ : ℝ) • Y ^ (m + 3 - k))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (m + 4),
              ((k !⁻¹ : ℝ) * ((m + 3 - k)!⁻¹ : ℝ)) *
                ((‖A‖ / (n : ℝ)) ^ k * (‖B‖ / (n : ℝ)) ^ (m + 3 - k)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [smul_mul_smul_comm, norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hXY_norm k) (by positivity)
        _ = ((m + 3)!⁻¹ : ℝ) * (r / (n : ℝ)) ^ (m + 3) := by
          rw [show r / (n : ℝ) = ‖A‖ / (n : ℝ) + ‖B‖ / (n : ℝ) by simp [r, add_div], add_pow,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ m + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hch : (((m + 3).choose k : ℕ) : ℝ) * (k ! : ℝ) * ((m + 3 - k)! : ℝ) =
              ((m + 3)! : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
          have hf1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hf2 : ((m + 3 - k)! : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 3 - k))
          have hf3 : ((m + 3)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 3))
          have hchoose : ((m + 3)!⁻¹ : ℝ) * (((m + 3).choose k : ℕ) : ℝ) =
              (k !⁻¹ : ℝ) * ((m + 3 - k)!⁻¹ : ℝ) := by
            field_simp [hf1, hf2, hf3]; rw [hch]
          calc
            (k !⁻¹ : ℝ) * ((m + 3 - k)!⁻¹ : ℝ) *
                ((‖A‖ / (n : ℝ)) ^ k * (‖B‖ / (n : ℝ)) ^ (m + 3 - k)) =
                ((m + 3)!⁻¹ : ℝ) * (((m + 3).choose k : ℕ) : ℝ) *
                  ((‖A‖ / (n : ℝ)) ^ k * (‖B‖ / (n : ℝ)) ^ (m + 3 - k)) := by
              rw [hchoose]
            _ = _ := by ring
        _ = ((m + 3)!⁻¹ : ℝ) * (r ^ (m + 3) / (n : ℝ) ^ (m + 3)) := by rw [div_pow]
    have hsecond : ‖((m + 3)!⁻¹ : ℝ) • (X + Y) ^ (m + 3)‖ ≤
        ((m + 3)!⁻¹ : ℝ) * (r ^ (m + 3) / (n : ℝ) ^ (m + 3)) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      refine (norm_pow_le' _ (by omega)).trans ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans_eq ?_
      simp only [X, Y, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
      rw [← mul_add, inv_mul_eq_div, div_pow]
    calc
      ‖g (m + 3)‖ ≤
          ‖∑ k ∈ Finset.range (m + 4),
              ((k !⁻¹ : ℝ) • X ^ k) * (((m + 3 - k)!⁻¹ : ℝ) • Y ^ (m + 3 - k))‖ +
            ‖((m + 3)!⁻¹ : ℝ) • (X + Y) ^ (m + 3)‖ := norm_sub_le _ _
      _ ≤ ((m + 3)!⁻¹ : ℝ) * (r ^ (m + 3) / (n : ℝ) ^ (m + 3)) +
            ((m + 3)!⁻¹ : ℝ) * (r ^ (m + 3) / (n : ℝ) ^ (m + 3)) := add_le_add hprod_bd hsecond
      _ = (2 / (n : ℝ) ^ (m + 3)) * (((m + 3)!⁻¹ : ℝ) * r ^ (m + 3)) := by ring
      _ ≤ (2 / (n : ℝ) ^ 3) * (((m + 3)!⁻¹ : ℝ) * r ^ (m + 3)) := by
        have hpow3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ (m + 3) :=
          pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
        have hpos3 : 0 < (n : ℝ) ^ 3 := by positivity
        gcongr
  have hsum_r : HasSum (fun k : ℕ ↦ (k !⁻¹ : ℝ) * (‖A‖ + ‖B‖) ^ k) (Real.exp (‖A‖ + ‖B‖)) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖A‖ + ‖B‖)
  have htail_le :
      (∑' m : ℕ, ((m + 3)!⁻¹ : ℝ) * (‖A‖ + ‖B‖) ^ (m + 3)) ≤ Real.exp (‖A‖ + ‖B‖) := by
    have hh := (hasSum_nat_add_iff' 3).2 hsum_r
    have hnonneg : 0 ≤ ∑ m ∈ Finset.range 3, (m !⁻¹ : ℝ) * (‖A‖ + ‖B‖) ^ m :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith [hh.tsum_eq]
  have hhas_bound :
      HasSum (fun m : ℕ ↦ (2 / (n : ℝ) ^ 3) * (((m + 3)!⁻¹ : ℝ) * (‖A‖ + ‖B‖) ^ (m + 3)))
        ((2 / (n : ℝ) ^ 3) * ∑' m : ℕ, ((m + 3)!⁻¹ : ℝ) * (‖A‖ + ‖B‖) ^ (m + 3)) := by
    have hs := (((summable_nat_add_iff 3).2 hsum_r.summable).mul_left (2 / (n : ℝ) ^ 3)).hasSum
    rwa [← tsum_mul_left]
  simpa only [X, Y, smul_add] using
    (hshift_has.norm_le_of_bounded hhas_bound hterm_le).trans (by gcongr)

/-- **Lemma (`\label{Lemma:Product-two}`, `Revision3-arXiv.tex:369-401`)**:
For sufficiently large `n : ℕ` (valid WITHOUT `‖1‖ ≤ 1`),
`‖exp (A / n) * exp (B / n) - exp ((A + B) / n)‖ ≤ (1 / n^2) * ‖A * B - B * A‖` and
`‖exp (A / n) * exp (B / n) - exp (B / n) * exp (A / n)‖ ≤ (2 / n^2) * ‖A * B - B * A‖`. -/
theorem eventually_norm_exp_div_mul_exp_div_le (A B : 𝔸) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ‖NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B) -
          NormedSpace.exp (((n : ℝ)⁻¹) • (A + B))‖ ≤
          (1 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ ∧
        ‖NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B) -
            NormedSpace.exp (((n : ℝ)⁻¹) • B) * NormedSpace.exp (((n : ℝ)⁻¹) • A)‖ ≤
          (2 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  by_cases hcomm : A * B = B * A
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hAB : Commute (((n : ℝ)⁻¹) • A) (((n : ℝ)⁻¹) • B) :=
      (Commute.smul_left (show Commute A B from hcomm) _).smul_right _
    have h1 :
        NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B) =
          NormedSpace.exp (((n : ℝ)⁻¹) • (A + B)) := by
      rw [smul_add, NormedSpace.exp_add_of_commute hAB]
    have h2 :
        NormedSpace.exp (((n : ℝ)⁻¹) • B) * NormedSpace.exp (((n : ℝ)⁻¹) • A) =
          NormedSpace.exp (((n : ℝ)⁻¹) • (A + B)) := by
      rw [smul_add, add_comm (((n : ℝ)⁻¹) • A), NormedSpace.exp_add_of_commute hAB.symm]
    rw [h1, h2, sub_self, norm_zero, sub_eq_zero.mpr hcomm, norm_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have hpos : 0 < ‖A * B - B * A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcomm)
    obtain ⟨N, hN⟩ := exists_nat_gt ((4 * Real.exp (‖A‖ + ‖B‖)) / ‖A * B - B * A‖)
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have htail :
        (2 / (n : ℝ) ^ 3) * Real.exp (‖A‖ + ‖B‖) ≤
          (1 / (2 * (n : ℝ) ^ 2)) * ‖A * B - B * A‖ := by
      have hlt : 4 * Real.exp (‖A‖ + ‖B‖) / ‖A * B - B * A‖ < n :=
        lt_of_lt_of_le hN (by exact_mod_cast (le_max_left N 1).trans hn)
      have hmul : 4 * Real.exp (‖A‖ + ‖B‖) < (n : ℝ) * ‖A * B - B * A‖ := (div_lt_iff₀ hpos).mp hlt
      have hdiv : 2 * Real.exp (‖A‖ + ‖B‖) / (n : ℝ) ≤ (1 / 2 : ℝ) * ‖A * B - B * A‖ := by
        rw [div_le_iff₀ hnpos]; linarith
      calc
        (2 / (n : ℝ) ^ 3) * Real.exp (‖A‖ + ‖B‖) =
            (1 / (n : ℝ) ^ 2) * (2 * Real.exp (‖A‖ + ‖B‖) / (n : ℝ)) := by ring
        _ ≤ (1 / (n : ℝ) ^ 2) * ((1 / 2 : ℝ) * ‖A * B - B * A‖) := by gcongr
        _ = (1 / (2 * (n : ℝ) ^ 2)) * ‖A * B - B * A‖ := by ring
    have hstep : ∀ X Y : 𝔸,
        (2 / (n : ℝ) ^ 3) * Real.exp (‖X‖ + ‖Y‖) ≤
          (1 / (2 * (n : ℝ) ^ 2)) * ‖X * Y - Y * X‖ →
        ‖NormedSpace.exp (((n : ℝ)⁻¹) • X) * NormedSpace.exp (((n : ℝ)⁻¹) • Y) -
            NormedSpace.exp (((n : ℝ)⁻¹) • (X + Y))‖ ≤
          (1 / (n : ℝ) ^ 2) * ‖X * Y - Y * X‖ := by
      intro X Y hXY_tail
      let rem : 𝔸 := (1 / (2 * (n : ℝ) ^ 2)) • (X * Y - Y * X)
      have hc := norm_exp_div_mul_exp_div_sub_exp_add_sub_commutator_le X Y hn1
      have hrem : ‖rem‖ = (1 / (2 * (n : ℝ) ^ 2)) * ‖X * Y - Y * X‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        ‖NormedSpace.exp (((n : ℝ)⁻¹) • X) * NormedSpace.exp (((n : ℝ)⁻¹) • Y) -
            NormedSpace.exp (((n : ℝ)⁻¹) • (X + Y))‖ =
            ‖(NormedSpace.exp (((n : ℝ)⁻¹) • X) * NormedSpace.exp (((n : ℝ)⁻¹) • Y) -
              NormedSpace.exp (((n : ℝ)⁻¹) • (X + Y)) - rem) + rem‖ := by congr 1; abel
        _ ≤ ‖NormedSpace.exp (((n : ℝ)⁻¹) • X) * NormedSpace.exp (((n : ℝ)⁻¹) • Y) -
              NormedSpace.exp (((n : ℝ)⁻¹) • (X + Y)) - rem‖ + ‖rem‖ := norm_add_le _ _
        _ ≤ (2 / (n : ℝ) ^ 3) * Real.exp (‖X‖ + ‖Y‖) +
              (1 / (2 * (n : ℝ) ^ 2)) * ‖X * Y - Y * X‖ := by rw [hrem]; exact add_le_add hc le_rfl
        _ ≤ (1 / (2 * (n : ℝ) ^ 2)) * ‖X * Y - Y * X‖ +
              (1 / (2 * (n : ℝ) ^ 2)) * ‖X * Y - Y * X‖ := add_le_add hXY_tail le_rfl
        _ = (1 / (n : ℝ) ^ 2) * ‖X * Y - Y * X‖ := by ring
    have h1 := hstep A B htail
    have h2 := hstep B A (by rwa [add_comm ‖B‖ ‖A‖, ← norm_neg (B * A - A * B), neg_sub])
    rw [add_comm B A, ← norm_neg (B * A - A * B), neg_sub] at h2
    refine ⟨h1, ?_⟩
    calc
      ‖NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B) -
          NormedSpace.exp (((n : ℝ)⁻¹) • B) * NormedSpace.exp (((n : ℝ)⁻¹) • A)‖ =
          ‖(NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B) -
              NormedSpace.exp (((n : ℝ)⁻¹) • (A + B))) -
            (NormedSpace.exp (((n : ℝ)⁻¹) • B) * NormedSpace.exp (((n : ℝ)⁻¹) • A) -
              NormedSpace.exp (((n : ℝ)⁻¹) • (A + B)))‖ := by congr 1; abel
      _ ≤ ‖NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B) -
              NormedSpace.exp (((n : ℝ)⁻¹) • (A + B))‖ +
            ‖NormedSpace.exp (((n : ℝ)⁻¹) • B) * NormedSpace.exp (((n : ℝ)⁻¹) • A) -
              NormedSpace.exp (((n : ℝ)⁻¹) • (A + B))‖ := norm_sub_le _ _
      _ ≤ (1 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ + (1 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ :=
        add_le_add h1 h2
      _ = (2 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ := by ring

end CommutatorBounds

/-! ### `Prop:one-swap`, swap-Lipschitz continuity, and Lie-Trotter formulas -/

section PropOneSwap

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem list_prod_append_swap_sub (L₁ L₂ : List 𝔸) (x y : 𝔸) :
    (L₁ ++ x :: y :: L₂).prod - (L₁ ++ y :: x :: L₂).prod =
      L₁.prod * (x * y - y * x) * L₂.prod := by
  simp only [List.prod_append, List.prod_cons]
  noncomm_ring

omit [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem list_ofFn_split_swap {m : ℕ} (f : Fin m → 𝔸) (i : ℕ) (hi : i + 1 < m) :
    let L := List.ofFn f
    L = L.take i ++ f ⟨i, by omega⟩ :: f ⟨i + 1, hi⟩ :: L.drop (i + 2) ∧
      List.ofFn (f ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) =
        L.take i ++ f ⟨i + 1, hi⟩ :: f ⟨i, by omega⟩ :: L.drop (i + 2) := by
  intro L
  have hL : L = L.take i ++ f ⟨i, by omega⟩ :: f ⟨i + 1, hi⟩ :: L.drop (i + 2) := by
    have hi0 : i < L.length := by simp [L]; omega
    have hi1 : i + 1 < L.length := by simp [L]; omega
    conv_lhs => rw [← List.take_append_drop i L]
    congr 1
    rw [← List.cons_getElem_drop_succ (h := hi0), ← List.cons_getElem_drop_succ (h := hi1)]
    simp [L]
  refine ⟨hL, ?_⟩
  apply List.ext_getElem
  · simp [L]; omega
  · intro k hk1 _
    simp only [List.length_ofFn] at hk1
    rw [List.getElem_ofFn, Function.comp_apply]
    by_cases hlt : k < i
    · have htake : k < (L.take i).length := by simp [L]; omega
      rw [List.getElem_append_left htake, List.getElem_take, List.getElem_ofFn]
      have h1 : (⟨k, hk1⟩ : Fin m) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have hv : k = i := congrArg Fin.val h; omega
      have h2 : (⟨k, hk1⟩ : Fin m) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
        have hv : k = i + 1 := congrArg Fin.val h; omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · have hlen_take : (L.take i).length = i := by simp [L]; omega
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_take]
      rcases (show k = i ∨ k = i + 1 ∨ i + 2 ≤ k by omega) with rfl | hkeq | hge
      · simp [Equiv.swap_apply_left]
      · subst hkeq
        simp [show (i + 1) - i = 1 by omega, Equiv.swap_apply_right]
      · have hsub : k - i = (k - (i + 2)) + 2 := by omega
        have hrhs :
            (f ⟨i + 1, hi⟩ :: f ⟨i, by omega⟩ :: L.drop (i + 2))[k - i]'(by
              simp only [List.length_cons, List.length_drop, L, List.length_ofFn]; omega) =
              L[k]'(by simp only [L, List.length_ofFn]; exact hk1) := by
          conv_lhs => simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
        rw [hrhs, List.getElem_ofFn]
        have h1 : (⟨k, hk1⟩ : Fin m) ≠ ⟨i, by omega⟩ := fun h ↦ by
          have hv : k = i := congrArg Fin.val h; omega
        have h2 : (⟨k, hk1⟩ : Fin m) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
          have hv : k = i + 1 := congrArg Fin.val h; omega
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem list_prod_exp_swap_diff_le (c : ℝ) (hc : 0 ≤ c) {m : ℕ} (f : Fin m → 𝔸)
    (i : ℕ) (hi : i + 1 < m) :
    ‖((List.ofFn f).map fun x ↦ NormedSpace.exp (c • x)).prod -
        ((List.ofFn (f ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)).map
          fun x ↦ NormedSpace.exp (c • x)).prod‖ ≤
      c ^ 2 * ‖f ⟨i, by omega⟩ * f ⟨i + 1, hi⟩ - f ⟨i + 1, hi⟩ * f ⟨i, by omega⟩‖ *
        Real.exp (c * ((List.ofFn f).map norm).sum) := by
  let L := List.ofFn f
  obtain ⟨hL1, hL2⟩ := list_ofFn_split_swap f i hi
  let x := f ⟨i, by omega⟩
  let y := f ⟨i + 1, hi⟩
  have hdiff :
      (L.map fun z ↦ NormedSpace.exp (c • z)).prod -
          ((List.ofFn (f ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)).map
            fun z ↦ NormedSpace.exp (c • z)).prod =
        ((L.take i).map fun z ↦ NormedSpace.exp (c • z)).prod *
            (NormedSpace.exp (c • x) * NormedSpace.exp (c • y) -
              NormedSpace.exp (c • y) * NormedSpace.exp (c • x)) *
          ((L.drop (i + 2)).map fun z ↦ NormedSpace.exp (c • z)).prod := by
    conv_lhs => rw [show L = L.take i ++ x :: y :: L.drop (i + 2) from hL1, hL2]
    simp only [List.map_append, List.map_cons]
    exact list_prod_append_swap_sub _ _ _ _
  have hsand := norm_sandwich_list_prod_exp_smul_le c (L.take i) (L.drop (i + 2))
    (NormedSpace.exp (c • x) * NormedSpace.exp (c • y) -
      NormedSpace.exp (c • y) * NormedSpace.exp (c • x))
  have hmid :
      ‖NormedSpace.exp (c • x) * NormedSpace.exp (c • y) -
          NormedSpace.exp (c • y) * NormedSpace.exp (c • x)‖ ≤
        c ^ 2 * ‖x * y - y * x‖ * Real.exp (c * (‖x‖ + ‖y‖)) := by
    refine (norm_exp_mul_exp_sub_exp_swap_le (c • x) (c • y)).trans_eq ?_
    simp only [smul_mul_smul_comm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc, ← mul_add, sq]
    rw [Real.norm_of_nonneg (mul_nonneg hc hc)]
  have hsum : c * ((L.take i).map norm).sum + c * ((L.drop (i + 2)).map norm).sum +
      c * (‖x‖ + ‖y‖) = c * (L.map norm).sum := by
    conv_rhs => rw [show L = L.take i ++ x :: y :: L.drop (i + 2) from hL1]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  change ‖(L.map fun z ↦ NormedSpace.exp (c • z)).prod -
      ((List.ofFn (f ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)).map
        fun z ↦ NormedSpace.exp (c • z)).prod‖ ≤
    c ^ 2 * ‖x * y - y * x‖ * Real.exp (c * (L.map norm).sum)
  rw [hdiff]
  calc
    ‖((L.take i).map fun z ↦ NormedSpace.exp (c • z)).prod *
          (NormedSpace.exp (c • x) * NormedSpace.exp (c • y) -
            NormedSpace.exp (c • y) * NormedSpace.exp (c • x)) *
          ((L.drop (i + 2)).map fun z ↦ NormedSpace.exp (c • z)).prod‖ ≤
        Real.exp (|c| * (((L.take i).map norm).sum + ((L.drop (i + 2)).map norm).sum)) *
          ‖NormedSpace.exp (c • x) * NormedSpace.exp (c • y) -
            NormedSpace.exp (c • y) * NormedSpace.exp (c • x)‖ := hsand
    _ ≤ Real.exp (c * ((L.take i).map norm).sum + c * ((L.drop (i + 2)).map norm).sum) *
          (c ^ 2 * ‖x * y - y * x‖ * Real.exp (c * (‖x‖ + ‖y‖))) := by
      rw [abs_of_nonneg hc, mul_add]; gcongr
    _ = c ^ 2 * ‖x * y - y * x‖ * Real.exp (c * (L.map norm).sum) := by
      rw [mul_left_comm (Real.exp _), mul_assoc, ← Real.exp_add, hsum]; ring

/-- **Proposition (`\label{Prop:one-swap}` part (a), `Revision3-arXiv.tex:409-415`)**:
Swapping two neighboring letters in `w : BalancedWord2 n` (`0 < n`) changes `wordExpProd A B w`
by at most `(2 / n^2) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)` (valid WITHOUT `‖1‖ ≤ 1`). -/
theorem norm_wordExpProd_swapAt2_le (A B : 𝔸) {n : ℕ} (w : BalancedWord2 n)
    (i : ℕ) (hi : i + 1 < 2 * n) :
    ‖wordExpProd A B w - wordExpProd A B (swapAt2 w i hi)‖ ≤
      (2 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
  have hn : 0 < n := by omega
  let f : Fin (2 * n) → 𝔸 := fun k ↦ (w.letter k).select A B
  have h1 : wordExpProd A B w =
      ((List.ofFn f).map fun x ↦ NormedSpace.exp (((n : ℝ)⁻¹) • x)).prod := by
    simp [wordExpProd_def, f, List.map_ofFn, Function.comp_def]
  have h2 : wordExpProd A B (swapAt2 w i hi) =
      ((List.ofFn (f ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)).map
        fun x ↦ NormedSpace.exp (((n : ℝ)⁻¹) • x)).prod := by
    simp [wordExpProd_def, f, swapAt2_letter, List.map_ofFn, Function.comp_def]
  have hbd := list_prod_exp_swap_diff_le ((n : ℝ)⁻¹) (by positivity) f i hi
  rw [← h1, ← h2, sum_norm_word2_eq A B hn w] at hbd
  have hcomm_bd : ‖f ⟨i, by omega⟩ * f ⟨i + 1, hi⟩ - f ⟨i + 1, hi⟩ * f ⟨i, by omega⟩‖ ≤
      2 * ‖A * B - B * A‖ := by
    dsimp [f]
    cases w.letter ⟨i, by omega⟩ <;> cases w.letter ⟨i + 1, hi⟩
    · simp only [Letter2.select_A, sub_self, norm_zero]; positivity
    · simp only [Letter2.select_A, Letter2.select_B]
      linarith [norm_nonneg (A * B - B * A)]
    · simp only [Letter2.select_B, Letter2.select_A]
      rw [← norm_neg, neg_sub]; linarith [norm_nonneg (A * B - B * A)]
    · simp only [Letter2.select_B, sub_self, norm_zero]; positivity
  calc
    ‖wordExpProd A B w - wordExpProd A B (swapAt2 w i hi)‖ ≤
        ((n : ℝ)⁻¹) ^ 2 * ‖f ⟨i, by omega⟩ * f ⟨i + 1, hi⟩ - f ⟨i + 1, hi⟩ * f ⟨i, by omega⟩‖ *
          Real.exp (‖A‖ + ‖B‖) := hbd
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * (2 * ‖A * B - B * A‖) * Real.exp (‖A‖ + ‖B‖) := by gcongr
    _ = (2 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by ring

private theorem norm_wordExpProd_sub_le_of_swapSteps2 (A B : 𝔸) {n k : ℕ}
    {w v : BalancedWord2 n} (h : SwapSteps2 k w v) :
    ‖wordExpProd A B w - wordExpProd A B v‖ ≤
      (k : ℝ) * ((2 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) := by
  induction h with
  | zero => simp
  | @succ m w u v hwu _ ih =>
    rw [adjSwap2_iff] at hwu
    rcases hwu with ⟨i, hi, rfl⟩
    calc
      ‖wordExpProd A B w - wordExpProd A B v‖ =
          ‖(wordExpProd A B w - wordExpProd A B (swapAt2 w i hi)) +
            (wordExpProd A B (swapAt2 w i hi) - wordExpProd A B v)‖ := by congr 1; abel
      _ ≤ ‖wordExpProd A B w - wordExpProd A B (swapAt2 w i hi)‖ +
            ‖wordExpProd A B (swapAt2 w i hi) - wordExpProd A B v‖ := norm_add_le _ _
      _ ≤ (2 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) +
            (m : ℝ) * ((2 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) :=
          add_le_add (norm_wordExpProd_swapAt2_le A B w i hi) ih
      _ = ((m + 1 : ℕ) : ℝ) * ((2 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) := by
        push_cast; ring

/-- Swap-distance Lipschitz estimate (`Prop:one-swap` (a) iterated along minimal swap chains):
if `w` and `v` are connected by adjacent swaps (`∃ k, SwapSteps2 k w v`), then
`‖wordExpProd A B w - wordExpProd A B v‖ ≤ swapDist2 w v * ((2 / n^2) * ‖[A, B]‖ * exp(‖A‖+‖B‖))`.
-/
theorem norm_wordExpProd_sub_le_swapDist2 (A B : 𝔸) {n : ℕ} {w v : BalancedWord2 n}
    (h : ∃ k, SwapSteps2 k w v) :
    ‖wordExpProd A B w - wordExpProd A B v‖ ≤
      (swapDist2 w v : ℝ) * ((2 / (n : ℝ) ^ 2) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)) :=
  norm_wordExpProd_sub_le_of_swapSteps2 A B (swapSteps2_swapDist2_of_exists h)

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem pow_sub_pow_telescope (X Y : 𝔸) (n : ℕ) :
    X ^ n - Y ^ n = ∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : X ^ (m + 1) - Y ^ (m + 1) = (X ^ m - Y ^ m) * Y + X ^ m * (X - Y) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [hsplit, Finset.sum_range_succ, ih, Finset.sum_mul, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hpow : Y ^ (m - 1 - j) * Y = Y ^ (m - j) := by
      rw [← pow_succ]; congr 1; omega
    rw [mul_assoc, mul_assoc, hpow, ← mul_assoc]

private theorem norm_telescope_sum_le {n : ℕ} (hn : 0 < n) {X Y Z : 𝔸} {S δ : ℝ}
    (hX_pow : ∀ (j : ℕ) (Z' : 𝔸), ‖X ^ j * Z'‖ ≤ Real.exp ((j : ℝ) * ((n : ℝ)⁻¹ * S)) * ‖Z'‖)
    (hZ_norm : ‖Z‖ ≤ S) (hY_eq : Y = NormedSpace.exp (((n : ℝ)⁻¹) • Z))
    (hXY : ‖X - Y‖ ≤ δ * Real.exp ((n : ℝ)⁻¹ * S)) (hδ : 0 ≤ δ) :
    ‖X ^ n - Y ^ n‖ ≤ (n : ℝ) * δ * Real.exp S := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [pow_sub_pow_telescope X Y n]
  calc
    ‖∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - 1 - j)‖ ≤
        ∑ j ∈ Finset.range n, ‖X ^ j * (X - Y) * Y ^ (n - 1 - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, δ * Real.exp S := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hhexp : (j : ℝ) * ((n : ℝ)⁻¹ * S) + (n : ℝ)⁻¹ * S +
          ((n - 1 - j : ℕ) : ℝ) * ((n : ℝ)⁻¹ * S) = S := by
        have hreal : (j : ℝ) + 1 + ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (show j + 1 + (n - 1 - j) = n by omega)
        calc
          _ = ((j : ℝ) + 1 + ((n - 1 - j : ℕ) : ℝ)) * ((n : ℝ)⁻¹ * S) := by ring
          _ = (n : ℝ) * ((n : ℝ)⁻¹ * S) := by rw [hreal]
          _ = S := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      calc
        ‖(X ^ j * (X - Y)) * Y ^ (n - 1 - j)‖ ≤
            ‖X ^ j * (X - Y)‖ * Real.exp ((n - 1 - j : ℕ) * ‖((n : ℝ)⁻¹) • Z‖) := by
          rw [hY_eq]; exact norm_mul_pow_exp_le _ _ _
        _ ≤ (Real.exp ((j : ℝ) * ((n : ℝ)⁻¹ * S)) * (δ * Real.exp ((n : ℝ)⁻¹ * S))) *
              Real.exp ((n - 1 - j : ℕ) * ((n : ℝ)⁻¹ * S)) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
          gcongr
          exact (hX_pow j (X - Y)).trans (mul_le_mul_of_nonneg_left hXY (by positivity))
        _ = δ * Real.exp S := by
          rw [mul_left_comm (Real.exp _), ← mul_assoc δ, mul_assoc δ, mul_assoc δ,
            ← Real.exp_add, ← Real.exp_add, hhexp]
    _ = (n : ℝ) * δ * Real.exp S := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Proposition (`\label{Prop:one-swap}` part (b), `Revision3-arXiv.tex:417-422,438-446`)**:
Quantitative Lie-Trotter bound valid for ALL `0 < n` and WITHOUT `‖1‖ ≤ 1`:
`‖(exp (A / n) * exp (B / n)) ^ n - exp (A + B)‖ ≤ (1 / n) * ‖A * B - B * A‖ * exp (‖A‖ + ‖B‖)`. -/
theorem norm_lieTrotter_sub_exp_add_le (A B : 𝔸) {n : ℕ} (hn : 0 < n) :
    ‖(NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n -
        NormedSpace.exp (A + B)‖ ≤
      (1 / (n : ℝ)) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let X : 𝔸 := NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B)
  let Y : 𝔸 := NormedSpace.exp (((n : ℝ)⁻¹) • (A + B))
  have hYn : Y ^ n = NormedSpace.exp (A + B) := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hne,
      one_smul]
  have hX_pow : ∀ (j : ℕ) (Z' : 𝔸),
      ‖X ^ j * Z'‖ ≤ Real.exp ((j : ℝ) * ((n : ℝ)⁻¹ * (‖A‖ + ‖B‖))) * ‖Z'‖ := by
    intro j Z'
    have h := norm_pow_list_prod_exp_mul_le ((n : ℝ)⁻¹) [A, B] j Z'
    simpa [X, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)] using h
  have hXY : ‖X - Y‖ ≤
      ((1 / (2 * (n : ℝ) ^ 2)) * ‖A * B - B * A‖) * Real.exp ((n : ℝ)⁻¹ * (‖A‖ + ‖B‖)) := by
    have hbd := norm_exp_mul_exp_sub_exp_add_le (((n : ℝ)⁻¹) • A) (((n : ℝ)⁻¹) • B)
    rw [← smul_add] at hbd
    refine hbd.trans_eq ?_
    simp only [smul_mul_smul_comm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), ← mul_add]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by positivity))]
    congr 1; ring
  rw [← hYn]
  have hbd := norm_telescope_sum_le hn hX_pow (norm_add_le A B) rfl hXY (by positivity)
  calc
    ‖X ^ n - Y ^ n‖ ≤
        (n : ℝ) * ((1 / (2 * (n : ℝ) ^ 2)) * ‖A * B - B * A‖) * Real.exp (‖A‖ + ‖B‖) := hbd
    _ = (1 / (2 * (n : ℝ))) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
      field_simp [hne]
    _ ≤ (1 / (n : ℝ)) * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) := by
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      gcongr; linarith

/-- **Lie-Trotter product formula (`Revision3-arXiv.tex:87-93`)** in any complete real normed
algebra (no `‖1‖ ≤ 1` assumption):
`(exp (A / n) * exp (B / n)) ^ n → exp (A + B)` as `n → ∞`. -/
theorem tendsto_lieTrotter (A B : 𝔸) :
    Filter.Tendsto
      (fun n : ℕ ↦ (NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n)
      Filter.atTop (𝓝 (NormedSpace.exp (A + B))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun n : ℕ ↦ (n : ℝ)⁻¹ * (‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simpa [one_div, mul_assoc] using norm_lieTrotter_sub_exp_add_le A B hn
  · simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const (‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)))

end PropOneSwap

section MatrixLieTrotter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lie-Trotter product formula for complex square matrices (`Revision3-arXiv.tex:87-93`)**:
topological convergence in `Matrix ι ι ℂ`. -/
theorem tendsto_matrix_lieTrotter (A B : Matrix ι ι ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n)
      Filter.atTop (𝓝 (NormedSpace.exp (A + B))) := by
  open scoped Matrix.Norms.Operator in
  exact tendsto_lieTrotter A B

/-- **Lie-Trotter product formula with respect to ANY matrix norm (`Revision3-arXiv.tex:87-93`)**:
for any `ν : Seminorm ℂ (Matrix ι ι ℂ)`,
`ν ((exp (A / n) * exp (B / n)) ^ n - exp (A + B)) → 0` as `n → ∞`. -/
theorem tendsto_seminorm_matrix_lieTrotter (ν : Seminorm ℂ (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ν ((NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n -
          NormedSpace.exp (A + B)))
      Filter.atTop (nhds 0) := by
  have hcont : Continuous ν := Seminorm.continuous_of_finiteDimensional ν
  have hsub :
      Filter.Tendsto
        (fun n : ℕ ↦
          (NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n -
            NormedSpace.exp (A + B))
        Filter.atTop (nhds 0) := by
    simpa only [sub_self] using
      (tendsto_matrix_lieTrotter A B).sub (tendsto_const_nhds (x := NormedSpace.exp (A + B)))
  have hcomp := (hcont.tendsto 0).comp hsub
  simpa only [Function.comp_def, map_zero] using hcomp

end MatrixLieTrotter

/-! ### Multi-generator (`N`-matrix) estimates for `BalancedWord N n` -/

section MultiEstimates

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Multi-generator adjacent swap estimate on `BalancedWord N n`:
swapping positions `i` and `i + 1` changes `wordExpProdMulti A w` by at most
`(2 * S ^ 2 * Real.exp S) / n ^ 2` where `S = ∑ k : Fin N, ‖A k‖` (valid without `‖1‖ ≤ 1`). -/
theorem norm_wordExpProdMulti_swapAt_le {N n : ℕ} (A : Fin N → 𝔸) (w : BalancedWord N n)
    (i : ℕ) (hi : i + 1 < N * n) :
    let S : ℝ := ∑ k : Fin N, ‖A k‖
    ‖wordExpProdMulti A w - wordExpProdMulti A (swapAt w i hi)‖ ≤
      (2 * S ^ 2 * Real.exp S) / (n : ℝ) ^ 2 := by
  intro S
  have hn : 0 < n := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hi)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : Fin (N * n) → 𝔸 := fun m ↦ A (w.letter m)
  have h1 : wordExpProdMulti A w =
      ((List.ofFn f).map fun x ↦ NormedSpace.exp (((n : ℝ)⁻¹) • x)).prod := by
    simp [wordExpProdMulti_def, f, List.map_ofFn, Function.comp_def]
  have h2 : wordExpProdMulti A (swapAt w i hi) =
      ((List.ofFn (f ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)).map
        fun x ↦ NormedSpace.exp (((n : ℝ)⁻¹) • x)).prod := by
    simp [wordExpProdMulti_def, f, swapAt_letter, List.map_ofFn, Function.comp_def]
  have hMsum : ((List.ofFn f).map norm).sum = (n : ℝ) * S := by
    simp only [f, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    have hfib :
        ∑ m : Fin (N * n), ‖A (w.letter m)‖ =
          ∑ k : Fin N, ∑ m ∈ Finset.univ.filter (fun m : Fin (N * n) ↦ w.letter m = k),
            ‖A (w.letter m)‖ := by
      symm
      exact Finset.sum_fiberwise (Finset.univ : Finset (Fin (N * n))) w.letter
        (fun m ↦ ‖A (w.letter m)‖)
    rw [hfib]
    have hfib2 :
        ∑ k : Fin N, ∑ m ∈ Finset.univ.filter (fun m : Fin (N * n) ↦ w.letter m = k),
            ‖A (w.letter m)‖ =
          ∑ k : Fin N, (n : ℝ) * ‖A k‖ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcon : ∀ m ∈ Finset.univ.filter (fun m : Fin (N * n) ↦ w.letter m = k),
          ‖A (w.letter m)‖ = ‖A k‖ := fun m hm ↦
        congrArg (fun t ↦ ‖A t‖) (Finset.mem_filter.mp hm).2
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, w.card_letter, nsmul_eq_mul]
    rw [hfib2, ← Finset.mul_sum]
  have hk₁ : ‖f ⟨i, by omega⟩‖ ≤ S :=
    Finset.single_le_sum (f := fun k : Fin N ↦ ‖A k‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
  have hk₂ : ‖f ⟨i + 1, hi⟩‖ ≤ S :=
    Finset.single_le_sum (f := fun k : Fin N ↦ ‖A k‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
  have hcomm_le : ‖f ⟨i, by omega⟩ * f ⟨i + 1, hi⟩ - f ⟨i + 1, hi⟩ * f ⟨i, by omega⟩‖ ≤
      2 * S ^ 2 := by
    calc
      ‖f ⟨i, by omega⟩ * f ⟨i + 1, hi⟩ - f ⟨i + 1, hi⟩ * f ⟨i, by omega⟩‖ ≤
          ‖f ⟨i, by omega⟩‖ * ‖f ⟨i + 1, hi⟩‖ + ‖f ⟨i + 1, hi⟩‖ * ‖f ⟨i, by omega⟩‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ S * S + S * S := by gcongr
      _ = 2 * S ^ 2 := by ring
  have hbd := list_prod_exp_swap_diff_le ((n : ℝ)⁻¹) (by positivity) f i hi
  rw [← h1, ← h2] at hbd
  rw [hMsum, ← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul] at hbd
  calc
    ‖wordExpProdMulti A w - wordExpProdMulti A (swapAt w i hi)‖ ≤
        ((n : ℝ)⁻¹) ^ 2 * ‖f ⟨i, by omega⟩ * f ⟨i + 1, hi⟩ - f ⟨i + 1, hi⟩ * f ⟨i, by omega⟩‖ *
          Real.exp S := hbd
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * (2 * S ^ 2) * Real.exp S := by gcongr
    _ = (2 * S ^ 2 * Real.exp S) / (n : ℝ) ^ 2 := by ring

private theorem norm_exp_list_sub_exp_sum_le (c : ℝ) (hc : 0 ≤ c) (L : List 𝔸) :
    ‖(L.map fun x ↦ NormedSpace.exp (c • x)).prod - NormedSpace.exp (c • L.sum)‖ ≤
      (1 / 2 : ℝ) * c ^ 2 * (L.map norm).sum ^ 2 * Real.exp (c * (L.map norm).sum) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  induction L with
  | nil => simp
  | cons a t ih =>
    let S_t : ℝ := (t.map norm).sum
    have hSt : 0 ≤ S_t := List.sum_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, _, rfl⟩; exact norm_nonneg x
    have h1 :
        ‖NormedSpace.exp (c • a) *
            ((t.map fun x ↦ NormedSpace.exp (c • x)).prod - NormedSpace.exp (c • t.sum))‖ ≤
          (1 / 2 : ℝ) * c ^ 2 * S_t ^ 2 * Real.exp (c * (‖a‖ + S_t)) := by
      calc
        _ ≤ Real.exp ‖c • a‖ *
              ‖(t.map fun x ↦ NormedSpace.exp (c • x)).prod - NormedSpace.exp (c • t.sum)‖ :=
          norm_exp_mul_le _ _
        _ ≤ Real.exp (c * ‖a‖) * ((1 / 2 : ℝ) * c ^ 2 * S_t ^ 2 * Real.exp (c * S_t)) := by
          rw [norm_smul, Real.norm_of_nonneg hc]; gcongr
        _ = (1 / 2 : ℝ) * c ^ 2 * S_t ^ 2 * Real.exp (c * (‖a‖ + S_t)) := by
          rw [mul_add, Real.exp_add]; ring
    have h2 :
        ‖NormedSpace.exp (c • a) * NormedSpace.exp (c • t.sum) -
            NormedSpace.exp (c • a + c • t.sum)‖ ≤
          c ^ 2 * (‖a‖ * S_t) * Real.exp (c * (‖a‖ + S_t)) := by
      have htsum_norm : ‖t.sum‖ ≤ S_t := norm_list_sum_le t
      have hcomm : ‖(c • a) * (c • t.sum) - (c • t.sum) * (c • a)‖ ≤ 2 * c ^ 2 * (‖a‖ * S_t) := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hc hc)]
        rw [← sq]
        calc
          c ^ 2 * ‖a * t.sum - t.sum * a‖ ≤ c ^ 2 * (‖a‖ * ‖t.sum‖ + ‖t.sum‖ * ‖a‖) := by
            gcongr; exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ c ^ 2 * (‖a‖ * S_t + S_t * ‖a‖) := by gcongr
          _ = 2 * c ^ 2 * (‖a‖ * S_t) := by ring
      calc
        _ ≤ (1 / 2 : ℝ) * ‖(c • a) * (c • t.sum) - (c • t.sum) * (c • a)‖ *
              Real.exp (‖c • a‖ + ‖c • t.sum‖) :=
          norm_exp_mul_exp_sub_exp_add_le (c • a) (c • t.sum)
        _ ≤ (1 / 2 : ℝ) * (2 * c ^ 2 * (‖a‖ * S_t)) * Real.exp (c * (‖a‖ + S_t)) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, ← mul_add]; gcongr
        _ = c ^ 2 * (‖a‖ * S_t) * Real.exp (c * (‖a‖ + S_t)) := by ring
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    have hsplit :
        NormedSpace.exp (c • a) * (t.map fun x ↦ NormedSpace.exp (c • x)).prod -
            NormedSpace.exp (c • (a + t.sum)) =
          NormedSpace.exp (c • a) *
              ((t.map fun x ↦ NormedSpace.exp (c • x)).prod - NormedSpace.exp (c • t.sum)) +
            (NormedSpace.exp (c • a) * NormedSpace.exp (c • t.sum) -
              NormedSpace.exp (c • a + c • t.sum)) := by rw [smul_add]; noncomm_ring
    rw [hsplit]
    calc
      _ ≤ ‖NormedSpace.exp (c • a) *
              ((t.map fun x ↦ NormedSpace.exp (c • x)).prod - NormedSpace.exp (c • t.sum))‖ +
            ‖NormedSpace.exp (c • a) * NormedSpace.exp (c • t.sum) -
              NormedSpace.exp (c • a + c • t.sum)‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * c ^ 2 * S_t ^ 2 * Real.exp (c * (‖a‖ + S_t)) +
            c ^ 2 * (‖a‖ * S_t) * Real.exp (c * (‖a‖ + S_t)) := add_le_add h1 h2
      _ ≤ (1 / 2 : ℝ) * c ^ 2 * (‖a‖ + S_t) ^ 2 * Real.exp (c * (‖a‖ + S_t)) := by
        have hsq : (1 / 2 : ℝ) * S_t ^ 2 + ‖a‖ * S_t ≤ (1 / 2 : ℝ) * (‖a‖ + S_t) ^ 2 := by
          nlinarith [sq_nonneg ‖a‖]
        calc
          _ = c ^ 2 * ((1 / 2 : ℝ) * S_t ^ 2 + ‖a‖ * S_t) * Real.exp (c * (‖a‖ + S_t)) := by ring
          _ ≤ c ^ 2 * ((1 / 2 : ℝ) * (‖a‖ + S_t) ^ 2) * Real.exp (c * (‖a‖ + S_t)) := by gcongr
          _ = _ := by ring
      _ = _ := by simp [List.map_cons, List.sum_cons, S_t]

omit [CompleteSpace 𝔸] in
private theorem wordExpProdMulti_stdWord_eq {N n : ℕ} (A : Fin N → 𝔸) :
    wordExpProdMulti A (stdWord N n) =
      ((List.ofFn fun k : Fin N ↦ NormedSpace.exp (((n : ℝ)⁻¹) • A k)).prod) ^ n := by
  by_cases hN : N = 0
  · subst hN; simp [wordExpProdMulti_def]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let block : List 𝔸 := List.ofFn fun k : Fin N ↦ NormedSpace.exp (((n : ℝ)⁻¹) • A k)
    have hsplit : ∀ m : ℕ,
        (List.ofFn fun i : Fin (N * m) ↦
          NormedSpace.exp (((n : ℝ)⁻¹) • A ⟨i.val % N, Nat.mod_lt _ hNpos⟩)).prod =
          block.prod ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
        have hlist :
            (List.ofFn fun i : Fin (N * (r + 1)) ↦
                NormedSpace.exp (((n : ℝ)⁻¹) • A ⟨i.val % N, Nat.mod_lt _ hNpos⟩)) =
              (List.ofFn fun i : Fin (N * r) ↦
                NormedSpace.exp (((n : ℝ)⁻¹) • A ⟨i.val % N, Nat.mod_lt _ hNpos⟩)) ++ block := by
          apply List.ext_getElem
          · simp [block, Nat.mul_add]
          · intro j hj1 _
            simp only [List.length_ofFn] at hj1
            rw [List.getElem_ofFn]
            by_cases hjr : j < N * r
            · rw [List.getElem_append_left (by simpa using hjr), List.getElem_ofFn]
            · have hlen_l :
                  (List.ofFn fun i : Fin (N * r) ↦
                    NormedSpace.exp (((n : ℝ)⁻¹) • A ⟨i.val % N, Nat.mod_lt _ hNpos⟩)).length =
                    N * r := List.length_ofFn
              rw [List.getElem_append_right (by omega)]
              simp only [hlen_l, block, List.getElem_ofFn]
              have hmod : j % N = (j - N * r) % N := by
                have hge : N * r ≤ j := not_lt.mp hjr
                conv_lhs => rw [← Nat.add_sub_cancel' hge, Nat.mul_add_mod]
              have hlt_N : j - N * r < N := by
                have hmul_lt : j < N * r + N := by simpa [Nat.mul_add] using hj1
                omega
              exact congrArg (fun k : Fin N ↦ NormedSpace.exp (((n : ℝ)⁻¹) • A k))
                (Fin.ext (by dsimp; rw [hmod, Nat.mod_eq_of_lt hlt_N]))
        rw [hlist, List.prod_append, ihr, pow_succ]
    have hstd :
        (List.ofFn fun i : Fin (N * n) ↦
          NormedSpace.exp (((n : ℝ)⁻¹) • A ((stdWord N n).letter i))) =
          List.ofFn fun i : Fin (N * n) ↦
            NormedSpace.exp (((n : ℝ)⁻¹) • A ⟨i.val % N, Nat.mod_lt _ hNpos⟩) := by
      apply List.ext_getElem
      · simp
      · intro j _ _
        rw [List.getElem_ofFn, List.getElem_ofFn, stdWord_letter hNpos]
    rw [wordExpProdMulti_def, hstd]
    exact hsplit n

/-- Multi-generator Lie-Trotter estimate on `BalancedWord N n`: for `0 < n` and
`S = ∑ k : Fin N, ‖A k‖`,
`‖wordExpProdMulti A (stdWord N n) - NormedSpace.exp (∑ k : Fin N, A k)‖ ≤ (S ^ 2 * Real.exp S) / n`
(valid WITHOUT `‖1‖ ≤ 1`). -/
theorem norm_lieTrotterMulti_sub_exp_sum_le {N n : ℕ} (hn : 0 < n) (A : Fin N → 𝔸) :
    let S : ℝ := ∑ k : Fin N, ‖A k‖
    ‖wordExpProdMulti A (stdWord N n) - NormedSpace.exp (∑ k : Fin N, A k)‖ ≤
      (S ^ 2 * Real.exp S) / (n : ℝ) := by
  intro S
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hN : N = 0
  · subst hN; simp [wordExpProdMulti_def, S]
  · let L : List 𝔸 := List.ofFn A
    let X : 𝔸 := (L.map fun x ↦ NormedSpace.exp (((n : ℝ)⁻¹) • x)).prod
    let Y : 𝔸 := NormedSpace.exp (((n : ℝ)⁻¹) • L.sum)
    have hLsum : L.sum = ∑ k : Fin N, A k := by simp [L, List.sum_ofFn]
    have hLnorm : (L.map norm).sum = S := by
      simp [L, S, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    have hX_eq : wordExpProdMulti A (stdWord N n) = X ^ n := by
      rw [wordExpProdMulti_stdWord_eq]; simp [X, L, List.map_ofFn, Function.comp_def]
    have hYn : Y ^ n = NormedSpace.exp (∑ k : Fin N, A k) := by
      rw [← hLsum, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hne, one_smul]
    have hX_pow : ∀ (j : ℕ) (Z' : 𝔸),
        ‖X ^ j * Z'‖ ≤ Real.exp ((j : ℝ) * ((n : ℝ)⁻¹ * S)) * ‖Z'‖ := fun j Z' ↦ by
      simpa [X, hLnorm, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)] using
        norm_pow_list_prod_exp_mul_le ((n : ℝ)⁻¹) L j Z'
    have hXY : ‖X - Y‖ ≤ ((1 / 2 : ℝ) * ((n : ℝ)⁻¹) ^ 2 * S ^ 2) * Real.exp ((n : ℝ)⁻¹ * S) := by
      simpa only [X, Y, hLnorm] using norm_exp_list_sub_exp_sum_le ((n : ℝ)⁻¹) (by positivity) L
    rw [hX_eq, ← hYn]
    have hbd := norm_telescope_sum_le hn hX_pow (norm_list_sum_le L |>.trans_eq hLnorm) rfl hXY
      (by positivity)
    calc
      ‖X ^ n - Y ^ n‖ ≤
          (n : ℝ) * ((1 / 2 : ℝ) * ((n : ℝ)⁻¹) ^ 2 * S ^ 2) * Real.exp S := hbd
      _ = ((1 / 2 : ℝ) * (S ^ 2 * Real.exp S)) / (n : ℝ) := by field_simp [hne]
      _ ≤ (1 * (S ^ 2 * Real.exp S)) / (n : ℝ) := by
        have hS : 0 ≤ S ^ 2 * Real.exp S := by positivity
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        gcongr; norm_num
      _ = (S ^ 2 * Real.exp S) / (n : ℝ) := by rw [one_mul]

end MultiEstimates

end Papers.arxiv_2207_00613
