module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Niu, Hui Zhang, Youzhou Zhou,
   "Confluent Vandermonde with Arnoldi", arXiv:2207.01852, https://arxiv.org/abs/2207.01852v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01852.InterpolationFitting
public import Papers.arxiv_2207_01852.HarmonicSloshing
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Discrete Fourier-Hermite Extension and Steklov Eigenvalue Problem

Formalization under standard Lean axioms of the discrete collocation systems, thin-QR basis
reductions, boundary non-vacuity witnesses, and formalization notes for Sections 4--6 of
Qiang Niu, Hui Zhang, and Youzhou Zhou, *Confluent Vandermonde with Arnoldi*
(`arXiv:2207.01852v1`).

## Main declarations

- **Section 4 (Hermite Fourier extension)**: `fourierChainScale`, `fourierChainScale_unitary`,
  `fourierChainScale_mul_confluentVandermonde`, `fourierScaledKrylovOp`,
  `fourierChainScale_conj_confluentKrylovOp`, `fourierHermiteRealMatrix`,
  `fourierRealToComplexCoeff`, `fourierHermiteRealMatrix_scaled_confluentVandermonde_mulVec`,
  `fourierHermiteRealMatrix_scaled_confluentEvalMatrix_mulVec`,
  `fourierExt_unscaled_discrepancy_counterexample`, `fourierExt_chebyshev500_grid_witness`.
- **Sections 5--6 (Discrete Steklov & thin-QR)**: `steklovBeta`, `steklovValueMatrix`,
  `steklovNormalMatrix`, `steklov_pencil_iff_block_eq`,
  `steklov_confluentArnoldiQ_iff_sampled_normalDeriv`, `steklov_confluentArnoldiQ_const_zero_mode`,
  `exists_thinQR_of_mulVec_injective`, `steklov_thinQR_forward`, `steklov_thinQR_iff`,
  `ellipseBoundaryPoint`, `ellipseOuterNormal`, `finrank_krylovSubspace_ellipseGrid`,
  `injective_mulVec_steklovValueMatrix_ellipseGrid`, `ellipse_steklov_nonvacuity_witness`,
  `dtnStar_equispaced_grid_witness`.

## Source correspondence

- `vand.tex` (`arXiv:2207.01852v1`):
  - Section 4 (Example 3, lines 276--305): `fourierChainScale`, `fourierHermiteRealMatrix`,
    `fourierRealToComplexCoeff`, `fourierHermiteRealMatrix_scaled_confluentVandermonde_mulVec`,
    `fourierExt_unscaled_discrepancy_counterexample`, `fourierExt_chebyshev500_grid_witness`.
  - Sections 5--6 (Examples 4--5, lines 322--402): `steklovBeta`, `steklovValueMatrix`,
    `steklovNormalMatrix`, `steklov_pencil_iff_block_eq`, `exists_thinQR_of_mulVec_injective`,
    `steklov_thinQR_iff`, `ellipseBoundaryPoint`, `ellipseOuterNormal`,
    `ellipse_steklov_nonvacuity_witness`, `dtnStar_equispaced_grid_witness`.

## Formalization notes

1. **Section 4 (Example 3, `vand.tex` lines 293--302 of `arXiv:2207.01852v1`)**: The real
   block modification and imaginary-part evaluation apply directly to the unscaled derivative
   block `V' = (k z^{k-1})` (representing `p'(z)`), whereas the chain rule for
   `z(x) = exp(i π x / 2)` gives `-(2 / π) d/dx Re(p(z(x))) = Im(z(x) p'(z(x)))`, requiring
   derivative rows to be scaled by `diag(z)` (`fourierChainScale z`). Without scaling, at
   `n = 1`, `c = (0, 1)ᵀ`, and `s = (1)`, the true scaled derivative is `1` while the unscaled
   block yields `0 ≠ 1` (`fourierExt_unscaled_discrepancy_counterexample`).
-/

public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2207_01852

/-! ### 1. Discrete Fourier-Hermite System, Unitary Krylov Conjugation & Chain-Rule Discrepancy -/

/-- Unitary block-diagonal chain-rule scaling `diag(I_m, diag(z))` on `(Fin 2 × Fin m)`. -/
def fourierChainScale {m : ℕ} (z : Fin m → ℂ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  Matrix.diagonal fun p ↦ if p.1 = 0 then 1 else z p.2

theorem fourierChainScale_def {m : ℕ} (z : Fin m → ℂ) :
    fourierChainScale z = Matrix.diagonal fun p ↦ if p.1 = 0 then 1 else z p.2 := by rfl

@[simp, grind =] theorem fourierChainScale_apply {m : ℕ} (z : Fin m → ℂ) (p q : Fin 2 × Fin m) :
    fourierChainScale z p q = if p = q then (if p.1 = 0 then 1 else z p.2) else 0 := by
  rw [fourierChainScale_def, Matrix.diagonal_apply]

/-- `fourierChainScale z` is unitary on unit-circle Fourier extension nodes `z_j`. -/
theorem fourierChainScale_unitary {m : ℕ} (x : Fin m → ℝ) :
    (fourierChainScale (fun j ↦ fourierExtNode (x j)))ᴴ *
        fourierChainScale (fun j ↦ fourierExtNode (x j)) = 1 ∧
      fourierChainScale (fun j ↦ fourierExtNode (x j)) *
        (fourierChainScale (fun j ↦ fourierExtNode (x j)))ᴴ = 1 := by
  refine ⟨?_, ?_⟩
  · ext ⟨r, j⟩ ⟨s, l⟩
    simp only [fourierChainScale_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
    by_cases h : (r, j) = (s, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      fin_cases r
      · simp
      · simp [conj_fourierExtNode_mul_self]
    · simp [h]
  · ext ⟨r, j⟩ ⟨s, l⟩
    simp only [fourierChainScale_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
    by_cases h : (r, j) = (s, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      fin_cases r
      · simp
      · simp [mul_conj_fourierExtNode_self]
    · simp [h]

/-- Scaling `confluentVandermonde z n 1` by `fourierChainScale z` yields `z_j^k` and `k z_j^k`. -/
theorem fourierChainScale_mul_confluentVandermonde {m n : ℕ} (z : Fin m → ℂ)
    (j : Fin m) (k : Fin (n + 1)) :
    (fourierChainScale z * confluentVandermonde z n 1) (0, j) k = z j ^ (k : ℕ) ∧
      (fourierChainScale z * confluentVandermonde z n 1) (1, j) k =
        (k : ℂ) * z j ^ (k : ℕ) := by
  rw [fourierChainScale_def, Matrix.diagonal_mul, Matrix.diagonal_mul]
  refine ⟨by simp [confluentVandermonde_apply], ?_⟩
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, confluentVandermonde_apply, Fin.val_one,
    vandermondeDerivMatrix_one_apply]
  split_ifs with hk
  · simp [hk]
  · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]

/-- Block Krylov operator `[[Z, 0]; [Z, Z]]` after unitary chain-rule conjugation. -/
def fourierScaledKrylovOp {m : ℕ} (z : Fin m → ℂ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then (if p.1 = 0 ∧ q.1 = 1 then 0 else z p.2) else 0

theorem fourierScaledKrylovOp_def {m : ℕ} (z : Fin m → ℂ) :
    fourierScaledKrylovOp z =
      Matrix.of fun p q ↦ if p.2 = q.2 then (if p.1 = 0 ∧ q.1 = 1 then 0 else z p.2) else 0 := by
  rfl

@[simp, grind =] theorem fourierScaledKrylovOp_apply {m : ℕ} (z : Fin m → ℂ) (p q : Fin 2 × Fin m) :
    fourierScaledKrylovOp z p q =
      if p.2 = q.2 then (if p.1 = 0 ∧ q.1 = 1 then 0 else z p.2) else 0 := by
  rw [fourierScaledKrylovOp_def]; rfl

/-- Unitary conjugation identity: `D * K * Dᴴ = [[Z, 0]; [Z, Z]]` on unit-circle nodes. -/
theorem fourierChainScale_conj_confluentKrylovOp {m : ℕ} (x : Fin m → ℝ) :
    let z : Fin m → ℂ := fun j ↦ fourierExtNode (x j)
    fourierChainScale z * confluentKrylovOp z 1 * (fourierChainScale z)ᴴ =
      fourierScaledKrylovOp z := by
  intro z; ext ⟨r, i⟩ ⟨s, j⟩
  rw [Matrix.mul_assoc, fourierChainScale_def, Matrix.diagonal_mul, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal]
  simp only [confluentKrylovOp_apply, fourierScaledKrylovOp_apply, Pi.star_apply, RCLike.star_def]
  by_cases hij : i = j
  · subst hij; fin_cases r <;> fin_cases s <;> simp [z, mul_conj_fourierExtNode_self]
  · simp [hij]

/-- Iterating the conjugated Krylov operator on `e_0` yields `(fourierChainScale z * V)`. -/
theorem fourierChainScale_conj_confluentKrylovOp_pow_mulVec {m n : ℕ} (x : Fin m → ℝ)
    (k : Fin (n + 1)) :
    let z : Fin m → ℂ := fun j ↦ fourierExtNode (x j)
    ((fourierChainScale z * confluentKrylovOp z 1 * (fourierChainScale z)ᴴ) ^ (k : ℕ)) *ᵥ
        confluentInitVec m 1 =
      fun p ↦ (fourierChainScale z * confluentVandermonde z n 1) p k := by
  intro z; have hunit := fourierChainScale_unitary x
  have hD_inv : (fourierChainScale z)ᴴ * fourierChainScale z = 1 := hunit.1
  have hD_inv' : fourierChainScale z * (fourierChainScale z)ᴴ = 1 := hunit.2
  have hpow : ∀ t : ℕ,
      (fourierChainScale z * confluentKrylovOp z 1 * (fourierChainScale z)ᴴ) ^ t =
        fourierChainScale z * confluentKrylovOp z 1 ^ t * (fourierChainScale z)ᴴ := fun t ↦ by
    induction t with
    | zero => simpa using hD_inv'.symm
    | succ t ih =>
      rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
      calc fourierChainScale z * (confluentKrylovOp z 1 ^ t *
              ((fourierChainScale z)ᴴ * (fourierChainScale z *
                (confluentKrylovOp z 1 * (fourierChainScale z)ᴴ))))
          = fourierChainScale z * (confluentKrylovOp z 1 ^ t *
              (((fourierChainScale z)ᴴ * fourierChainScale z) *
                (confluentKrylovOp z 1 * (fourierChainScale z)ᴴ))) := by
            simp only [Matrix.mul_assoc]
        _ = fourierChainScale z *
              (confluentKrylovOp z 1 ^ (t + 1) * (fourierChainScale z)ᴴ) := by
            rw [hD_inv, Matrix.one_mul, pow_succ]; simp only [Matrix.mul_assoc]
  have hinit : (fourierChainScale z)ᴴ *ᵥ confluentInitVec m 1 = confluentInitVec m 1 := by
    ext ⟨r, j⟩; rw [fourierChainScale_def, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
    fin_cases r <;> simp [confluentInitVec_apply]
  rw [hpow (k : ℕ), Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinit,
    ← confluentVandermonde_col_eq_pow_mulVec (n := n)]
  ext p; simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]

/-- Real `2m × (2n + 1)` Fourier-Hermite design matrix
`[Re(M_0), Im(M_0(:, 1..n)); Im(M_1), -Re(M_1(:, 1..n))]`. -/
def fourierHermiteRealMatrix {m n : ℕ} (M : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) :
    Matrix (Fin 2 × Fin m) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.of fun (p : Fin 2 × Fin m) (c : Fin (n + 1) ⊕ Fin n) ↦
    if p.1 = 0 then
      match c with | Sum.inl k => (M (0, p.2) k).re | Sum.inr r => (M (0, p.2) r.succ).im
    else match c with | Sum.inl k => (M (1, p.2) k).im | Sum.inr r => -(M (1, p.2) r.succ).re

theorem fourierHermiteRealMatrix_def {m n : ℕ}
    (M : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) :
    fourierHermiteRealMatrix M =
      Matrix.of fun (p : Fin 2 × Fin m) (c : Fin (n + 1) ⊕ Fin n) ↦
        if p.1 = 0 then
          match c with | Sum.inl k => (M (0, p.2) k).re | Sum.inr r => (M (0, p.2) r.succ).im
        else
          match c with
            | Sum.inl k => (M (1, p.2) k).im
            | Sum.inr r => -(M (1, p.2) r.succ).re := by
  rfl

@[simp, grind =] theorem fourierHermiteRealMatrix_apply_zero_inl {m n : ℕ}
    (M : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (j : Fin m) (k : Fin (n + 1)) :
    fourierHermiteRealMatrix M (0, j) (Sum.inl k) = (M (0, j) k).re := by
  rw [fourierHermiteRealMatrix_def]; rfl

@[simp, grind =] theorem fourierHermiteRealMatrix_apply_zero_inr {m n : ℕ}
    (M : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (j : Fin m) (r : Fin n) :
    fourierHermiteRealMatrix M (0, j) (Sum.inr r) = (M (0, j) r.succ).im := by
  rw [fourierHermiteRealMatrix_def]; rfl

@[simp, grind =] theorem fourierHermiteRealMatrix_apply_one_inl {m n : ℕ}
    (M : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (j : Fin m) (k : Fin (n + 1)) :
    fourierHermiteRealMatrix M (1, j) (Sum.inl k) = (M (1, j) k).im := by
  rw [fourierHermiteRealMatrix_def]; rfl

@[simp, grind =] theorem fourierHermiteRealMatrix_apply_one_inr {m n : ℕ}
    (M : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (j : Fin m) (r : Fin n) :
    fourierHermiteRealMatrix M (1, j) (Sum.inr r) = -(M (1, j) r.succ).re := by
  rw [fourierHermiteRealMatrix_def]; rfl

/-- Complex coefficient vector `c = β_L - i [0; β_R] ∈ ℂ^{n + 1}`. -/
def fourierRealToComplexCoeff {n : ℕ} (β : Fin (n + 1) ⊕ Fin n → ℝ) : Fin (n + 1) → ℂ :=
  fun (k : Fin (n + 1)) ↦
    if h : (k : ℕ) = 0 then (β (Sum.inl 0) : ℂ)
    else (β (Sum.inl k) : ℂ) - Complex.I * (β (Sum.inr ⟨(k : ℕ) - 1, by omega⟩) : ℂ)

theorem fourierRealToComplexCoeff_def {n : ℕ} (β : Fin (n + 1) ⊕ Fin n → ℝ) :
    fourierRealToComplexCoeff β = fun (k : Fin (n + 1)) ↦
      if h : (k : ℕ) = 0 then (β (Sum.inl 0) : ℂ)
      else (β (Sum.inl k) : ℂ) - Complex.I * (β (Sum.inr ⟨(k : ℕ) - 1, by omega⟩) : ℂ) := by
  rfl

@[simp, grind =] theorem fourierRealToComplexCoeff_zero {n : ℕ} (β : Fin (n + 1) ⊕ Fin n → ℝ) :
    fourierRealToComplexCoeff β 0 = (β (Sum.inl 0) : ℂ) := by
  rw [fourierRealToComplexCoeff_def]; simp

@[simp, grind =] theorem fourierRealToComplexCoeff_succ {n : ℕ} (β : Fin (n + 1) ⊕ Fin n → ℝ)
    (r : Fin n) : fourierRealToComplexCoeff β r.succ =
      (β (Sum.inl r.succ) : ℂ) - Complex.I * (β (Sum.inr r) : ℂ) := by
  rw [fourierRealToComplexCoeff_def]; simp

/-- Universal real-to-complex identity for `fourierHermiteRealMatrix`. -/
theorem fourierHermiteRealMatrix_mulVec {m n : ℕ}
    (M : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (β : Fin (n + 1) ⊕ Fin n → ℝ) (j : Fin m) :
    (fourierHermiteRealMatrix M *ᵥ β) (0, j) = ((M *ᵥ fourierRealToComplexCoeff β) (0, j)).re ∧
      (fourierHermiteRealMatrix M *ᵥ β) (1, j) =
        ((M *ᵥ fourierRealToComplexCoeff β) (1, j)).im := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ]
    conv_rhs => rw [Matrix.mulVec, dotProduct, Complex.re_sum, Fin.sum_univ_succ]
    have h0 : (M (0, j) 0 * fourierRealToComplexCoeff β 0).re =
        (M (0, j) 0).re * β (Sum.inl 0) := by rw [fourierRealToComplexCoeff_zero]; simp
    have hs : ∀ r : Fin n, (M (0, j) r.succ * fourierRealToComplexCoeff β r.succ).re =
        (M (0, j) r.succ).re * β (Sum.inl r.succ) + (M (0, j) r.succ).im * β (Sum.inr r) :=
      fun r ↦ by rw [fourierRealToComplexCoeff_succ]; simp [Complex.mul_re]
    simp only [fourierHermiteRealMatrix_apply_zero_inl, fourierHermiteRealMatrix_apply_zero_inr,
      h0, Finset.sum_congr rfl fun r _ ↦ hs r, Finset.sum_add_distrib]
    ring
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ]
    conv_rhs => rw [Matrix.mulVec, dotProduct, Complex.im_sum, Fin.sum_univ_succ]
    have h0 : (M (1, j) 0 * fourierRealToComplexCoeff β 0).im =
        (M (1, j) 0).im * β (Sum.inl 0) := by rw [fourierRealToComplexCoeff_zero]; simp
    have hs : ∀ r : Fin n, (M (1, j) r.succ * fourierRealToComplexCoeff β r.succ).im =
        (M (1, j) r.succ).im * β (Sum.inl r.succ) - (M (1, j) r.succ).re * β (Sum.inr r) :=
      fun r ↦ by rw [fourierRealToComplexCoeff_succ]; simp [Complex.mul_im]; ring
    simp only [fourierHermiteRealMatrix_apply_one_inl, fourierHermiteRealMatrix_apply_one_inr,
      h0, Finset.sum_congr rfl fun r _ ↦ hs r, Finset.sum_sub_distrib, neg_mul,
      Finset.sum_neg_distrib]
    ring

private lemma fourierChainScale_vandermonde_complex_eval {m n : ℕ} (x : Fin m → ℝ)
    (c : Fin (n + 1) → ℂ) (j : Fin m) :
    let z : Fin m → ℂ := fun i ↦ fourierExtNode (x i)
    (((fourierChainScale z * confluentVandermonde z n 1) *ᵥ c) (0, j)).re =
        fourierExtSeries c (x j) ∧
      (((fourierChainScale z * confluentVandermonde z n 1) *ᵥ c) (1, j)).im =
        -(2 / Real.pi) * deriv (fourierExtSeries c) (x j) := by
  intro z; have hcol := fourierChainScale_mul_confluentVandermonde (n := n) z j
  rw [fourierExtSeries_def, scaled_deriv_fourierExtSeries]
  refine ⟨congr_arg Complex.re ?_, congr_arg Complex.im ?_⟩ <;>
    simp only [Matrix.mulVec, dotProduct]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [(hcol k).1, mul_comm]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [(hcol k).2, mul_assoc]

/-- Repaired exactness for Hermite Fourier extension with `fourierChainScale`. -/
theorem fourierHermiteRealMatrix_scaled_confluentVandermonde_mulVec {m n : ℕ}
    (x : Fin m → ℝ) (β : Fin (n + 1) ⊕ Fin n → ℝ) (j : Fin m) :
    let z : Fin m → ℂ := fun i ↦ fourierExtNode (x i)
    (fourierHermiteRealMatrix (fourierChainScale z * confluentVandermonde z n 1) *ᵥ β) (0, j) =
        fourierExtSeries (fourierRealToComplexCoeff β) (x j) ∧
      (fourierHermiteRealMatrix (fourierChainScale z * confluentVandermonde z n 1) *ᵥ β) (1, j) =
        -(2 / Real.pi) * deriv (fourierExtSeries (fourierRealToComplexCoeff β)) (x j) := by
  intro z
  have hm :=
    fourierHermiteRealMatrix_mulVec (fourierChainScale z * confluentVandermonde z n 1) β j
  have he := fourierChainScale_vandermonde_complex_eval x (fourierRealToComplexCoeff β) j
  exact ⟨hm.1.trans he.1, hm.2.trans he.2⟩

/-- Exact complex evaluation identity for
`(fourierChainScale z_s * confluentEvalMatrix H z_s 1)`. -/
theorem fourierChainScale_mul_confluentEvalMatrix_mulVec {M n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) ℂ) (s : Fin M → ℝ) (d : Fin (n + 1) → ℂ) (j : Fin M) :
    let z_s : Fin M → ℂ := fun i ↦ fourierExtNode (s i)
    let c : Fin (n + 1) → ℂ := arnoldiToMonomialMatrix H *ᵥ d
    (((fourierChainScale z_s * confluentEvalMatrix H z_s 1) *ᵥ d) (0, j)).re =
        fourierExtSeries c (s j) ∧
      (((fourierChainScale z_s * confluentEvalMatrix H z_s 1) *ᵥ d) (1, j)).im =
        -(2 / Real.pi) * deriv (fourierExtSeries c) (s j) := by
  intro z_s c
  have hfac : fourierChainScale z_s * confluentEvalMatrix H z_s 1 =
      (fourierChainScale z_s * confluentVandermonde z_s n 1) * arnoldiToMonomialMatrix H := by
    rw [confluentEvalMatrix_eq_confluentVandermonde_mul, Matrix.mul_assoc]
  rw [hfac, ← Matrix.mulVec_mulVec]
  exact fourierChainScale_vandermonde_complex_eval s c j

/-- Exact real-realized evaluation identity for `fourierHermiteRealMatrix` on scaled Arnoldi. -/
theorem fourierHermiteRealMatrix_scaled_confluentEvalMatrix_mulVec {M n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) ℂ) (s : Fin M → ℝ) (β : Fin (n + 1) ⊕ Fin n → ℝ)
    (j : Fin M) :
    let z_s : Fin M → ℂ := fun i ↦ fourierExtNode (s i)
    let c : Fin (n + 1) → ℂ := arnoldiToMonomialMatrix H *ᵥ fourierRealToComplexCoeff β
    (fourierHermiteRealMatrix (fourierChainScale z_s * confluentEvalMatrix H z_s 1) *ᵥ β)
        (0, j) = fourierExtSeries c (s j) ∧
      (fourierHermiteRealMatrix (fourierChainScale z_s * confluentEvalMatrix H z_s 1) *ᵥ β)
        (1, j) = -(2 / Real.pi) * deriv (fourierExtSeries c) (s j) := by
  intro z_s c
  have hm :=
    fourierHermiteRealMatrix_mulVec (fourierChainScale z_s * confluentEvalMatrix H z_s 1) β j
  have he :=
    fourierChainScale_mul_confluentEvalMatrix_mulVec H s (fourierRealToComplexCoeff β) j
  exact ⟨hm.1.trans he.1, hm.2.trans he.2⟩

/-- Counterexample to the unscaled Hermite Fourier extension derivative formula (`0 ≠ 1`). -/
theorem fourierExt_unscaled_discrepancy_counterexample :
    let s : Fin 1 → ℝ := ![1]
    let z : Fin 1 → ℂ := fun j ↦ fourierExtNode (s j)
    let c : Fin 2 → ℂ := ![0, 1]
    let β : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![0, 1] ![0]
    s 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ fourierRealToComplexCoeff β = c ∧
      (∀ x : ℝ, fourierExtSeries c x = Real.cos (Real.pi * x / 2)) ∧
      -(2 / Real.pi) * deriv (fourierExtSeries c) (s 0) = 1 ∧
      ((confluentVandermonde z 1 1 *ᵥ c) (1, 0)).im = 0 ∧
      (fourierHermiteRealMatrix (confluentVandermonde z 1 1) *ᵥ β) (1, 0) = 0 ∧ (0 : ℝ) ≠ 1 ∧
      (fourierHermiteRealMatrix (fourierChainScale z * confluentVandermonde z 1 1) *ᵥ β)
        (1, 0) = 1 := by
  intro s z c β
  have hβ_eq : fourierRealToComplexCoeff β = c := by
    ext k; fin_cases k
    · simp [β, c]
    · change (β (Sum.inl 1) : ℂ) - Complex.I * (β (Sum.inr 0) : ℂ) = 1; simp [β]
  have hz0 : z 0 = Complex.I := by
    change fourierExtNode 1 = Complex.I
    rw [fourierExtNode_def, show Complex.I * Real.pi * (1 : ℝ) / 2 =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hderiv : -(2 / Real.pi) * deriv (fourierExtSeries c) (s 0) = 1 := by
    rw [scaled_deriv_fourierExtSeries, Fin.sum_univ_two]; simp [c, z, hz0]
  have hunscaled_c : ((confluentVandermonde z 1 1 *ᵥ c) (1, 0)).im = 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [confluentVandermonde_apply, c]
  have hunscaled_β :
      (fourierHermiteRealMatrix (confluentVandermonde z 1 1) *ᵥ β) (1, 0) = 0 := by
    rw [(fourierHermiteRealMatrix_mulVec (confluentVandermonde z 1 1) β 0).2, hβ_eq]
    exact hunscaled_c
  have hscaled_β :
      (fourierHermiteRealMatrix (fourierChainScale z * confluentVandermonde z 1 1) *ᵥ β)
        (1, 0) = 1 := by
    rw [(fourierHermiteRealMatrix_scaled_confluentVandermonde_mulVec s β 0).2, hβ_eq]; exact hderiv
  refine ⟨by simp [s], hβ_eq, fun x ↦ ?_, hderiv, hunscaled_c, hunscaled_β, zero_ne_one, hscaled_β⟩
  rw [fourierExtSeries_def, Fin.sum_univ_two]
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one]
  simpa using fourierExtNode_pow_re x 1

/-! ### 2. Discrete Steklov Eigenvalue Problem, Thin-QR Reduction & Ellipse Witness -/

/-- Packed real coefficient vector `β = (a; -b̂) ∈ ℝ^{2n + 1}` for the discrete Steklov problem. -/
def steklovBeta {n : ℕ} (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) : Fin (2 * n + 1) → ℝ :=
  fun k ↦ if hk : (k : ℕ) < n + 1 then a ⟨k, hk⟩
    else -bHat ⟨(k : ℕ) - (n + 1), by have _ := k.2; omega⟩

theorem steklovBeta_def {n : ℕ} (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) :
    steklovBeta a bHat = fun (k : Fin (2 * n + 1)) ↦
      if hk : (k : ℕ) < n + 1 then a ⟨k, hk⟩
      else -bHat ⟨(k : ℕ) - (n + 1), by have _ := k.2; omega⟩ := by rfl

@[simp, grind =] theorem steklovBeta_apply_lt {n : ℕ} (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ)
    (k : Fin (n + 1)) : steklovBeta a bHat ⟨k, by have _ := k.2; omega⟩ = a k := by
  rw [steklovBeta_def]
  dsimp
  split_ifs with h
  · rfl
  · exact absurd k.2 h

@[simp, grind =] theorem steklovBeta_apply_ge {n : ℕ} (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ)
    (r : Fin n) : steklovBeta a bHat ⟨n + 1 + r, by have _ := r.2; omega⟩ = -bHat r := by
  rw [steklovBeta_def]
  dsimp
  split_ifs with h
  · omega
  · congr 2; ext; dsimp; omega

/-- Inverse projection extracting `a ∈ ℝ^{n + 1}` from `β ∈ ℝ^{2n + 1}`. -/
def steklovBetaA {n : ℕ} (β : Fin (2 * n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ β ⟨k, by have _ := k.2; omega⟩

theorem steklovBetaA_def {n : ℕ} (β : Fin (2 * n + 1) → ℝ) :
    steklovBetaA β = fun (k : Fin (n + 1)) ↦ β ⟨k, by have _ := k.2; omega⟩ := by rfl

@[simp, grind =] theorem steklovBetaA_apply {n : ℕ} (β : Fin (2 * n + 1) → ℝ) (k : Fin (n + 1)) :
    steklovBetaA β k = β ⟨k, by have _ := k.2; omega⟩ := by rw [steklovBetaA_def]

/-- Inverse projection extracting `b̂ ∈ ℝ^n` from `β = (a; -b̂) ∈ ℝ^{2n + 1}`. -/
def steklovBetaB {n : ℕ} (β : Fin (2 * n + 1) → ℝ) : Fin n → ℝ :=
  fun r ↦ -β ⟨n + 1 + r, by have _ := r.2; omega⟩

theorem steklovBetaB_def {n : ℕ} (β : Fin (2 * n + 1) → ℝ) :
    steklovBetaB β = fun (r : Fin n) ↦ -β ⟨n + 1 + r, by have _ := r.2; omega⟩ := by rfl

@[simp, grind =] theorem steklovBetaB_apply {n : ℕ} (β : Fin (2 * n + 1) → ℝ) (r : Fin n) :
    steklovBetaB β r = -β ⟨n + 1 + r, by have _ := r.2; omega⟩ := by rw [steklovBetaB_def]

@[simp, grind =] theorem steklovBetaA_steklovBeta {n : ℕ} (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) :
    steklovBetaA (steklovBeta a bHat) = a := by ext k; rw [steklovBetaA_apply, steklovBeta_apply_lt]

@[simp, grind =] theorem steklovBetaB_steklovBeta {n : ℕ} (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) :
    steklovBetaB (steklovBeta a bHat) = bHat := by
  ext r; rw [steklovBetaB_apply, steklovBeta_apply_ge, neg_neg]

@[simp, grind =] theorem steklovBeta_steklovBetaA_steklovBetaB {n : ℕ}
    (β : Fin (2 * n + 1) → ℝ) : steklovBeta (steklovBetaA β) (steklovBetaB β) = β := by
  ext ⟨k, hk⟩; by_cases hlt : k < n + 1
  · simp [steklovBeta, hlt]
  · have hidx : (⟨n + 1 + (k - (n + 1)), by omega⟩ : Fin (2 * n + 1)) = ⟨k, hk⟩ := by
      ext; dsimp; omega
    simp [steklovBeta, hlt, hidx]

theorem steklovBeta_eq_zero_iff {n : ℕ} (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) :
    steklovBeta a bHat = 0 ↔ a = 0 ∧ bHat = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · ext k; simpa using congr_fun (congr_arg steklovBetaA h) k
  · ext r; simpa using congr_fun (congr_arg steklovBetaB h) r
  · subst ha hb; ext ⟨k, hk⟩; by_cases hlt : k < n + 1 <;> simp [steklovBeta, hlt]

theorem steklovBeta_injective (n : ℕ) :
    Function.Injective (fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ steklovBeta p.1 p.2) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha := congr_arg steklovBetaA h; have hb := congr_arg steklovBetaB h
  simp only [steklovBetaA_steklovBeta, steklovBetaB_steklovBeta] at ha hb
  exact Prod.ext ha hb

/-- Real Dirichlet boundary value matrix `Q_{00} = [Q_{0, r}, Q_{0, i}(:, 2:n+1)]`. -/
def steklovValueMatrix {m n : ℕ} (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) :
    Matrix (Fin m) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun i k ↦ if hk : (k : ℕ) < n + 1 then (confluentBlock Q 0 i ⟨k, hk⟩).re
    else (confluentBlock Q 0 i ⟨(k : ℕ) - n, by have _ := k.2; omega⟩).im

theorem steklovValueMatrix_def {m n : ℕ} (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) :
    steklovValueMatrix Q = Matrix.of fun (i : Fin m) (k : Fin (2 * n + 1)) ↦
      if hk : (k : ℕ) < n + 1 then (confluentBlock Q 0 i ⟨k, hk⟩).re
      else (confluentBlock Q 0 i ⟨(k : ℕ) - n, by have _ := k.2; omega⟩).im := by rfl

@[simp, grind =] theorem steklovValueMatrix_apply_lt {m n : ℕ}
    (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (i : Fin m) (k : Fin (n + 1)) :
    steklovValueMatrix Q i ⟨k, by have _ := k.2; omega⟩ = (confluentBlock Q 0 i k).re := by
  rw [steklovValueMatrix_def]
  dsimp
  split_ifs with h
  · rfl
  · exact absurd k.2 h

@[simp, grind =] theorem steklovValueMatrix_apply_ge {m n : ℕ}
    (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (i : Fin m) (r : Fin n) :
    steklovValueMatrix Q i ⟨n + 1 + r, by have _ := r.2; omega⟩ =
      (confluentBlock Q 0 i r.succ).im := by
  rw [steklovValueMatrix_def]
  dsimp
  split_ifs with h
  · omega
  · congr 2; ext; dsimp; omega

/-- Real Neumann boundary matrix `Q_ν` for outward unit normal components `ν₁, ν₂`. -/
def steklovNormalMatrix {m n : ℕ} (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ)
    (ν₁ ν₂ : Fin m → ℝ) : Matrix (Fin m) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun i k ↦
    if hk : (k : ℕ) < n + 1 then
      ν₁ i * (confluentBlock Q 1 i ⟨k, hk⟩).re - ν₂ i * (confluentBlock Q 1 i ⟨k, hk⟩).im
    else
      ν₁ i * (confluentBlock Q 1 i ⟨(k : ℕ) - n, by have _ := k.2; omega⟩).im +
        ν₂ i * (confluentBlock Q 1 i ⟨(k : ℕ) - n, by have _ := k.2; omega⟩).re

theorem steklovNormalMatrix_def {m n : ℕ} (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ)
    (ν₁ ν₂ : Fin m → ℝ) :
    steklovNormalMatrix Q ν₁ ν₂ = Matrix.of fun (i : Fin m) (k : Fin (2 * n + 1)) ↦
      if hk : (k : ℕ) < n + 1 then
        ν₁ i * (confluentBlock Q 1 i ⟨k, hk⟩).re - ν₂ i * (confluentBlock Q 1 i ⟨k, hk⟩).im
      else
        ν₁ i * (confluentBlock Q 1 i ⟨(k : ℕ) - n, by have _ := k.2; omega⟩).im +
          ν₂ i * (confluentBlock Q 1 i ⟨(k : ℕ) - n, by have _ := k.2; omega⟩).re := by rfl

@[simp, grind =] theorem steklovNormalMatrix_apply_lt {m n : ℕ}
    (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (ν₁ ν₂ : Fin m → ℝ)
    (i : Fin m) (k : Fin (n + 1)) :
    steklovNormalMatrix Q ν₁ ν₂ i ⟨k, by have _ := k.2; omega⟩ =
      ν₁ i * (confluentBlock Q 1 i k).re - ν₂ i * (confluentBlock Q 1 i k).im := by
  rw [steklovNormalMatrix_def]
  dsimp
  split_ifs with h
  · rfl
  · exact absurd k.2 h

@[simp, grind =] theorem steklovNormalMatrix_apply_ge {m n : ℕ}
    (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (ν₁ ν₂ : Fin m → ℝ)
    (i : Fin m) (r : Fin n) :
    steklovNormalMatrix Q ν₁ ν₂ i ⟨n + 1 + r, by have _ := r.2; omega⟩ =
      ν₁ i * (confluentBlock Q 1 i r.succ).im + ν₂ i * (confluentBlock Q 1 i r.succ).re := by
  rw [steklovNormalMatrix_def]
  dsimp
  split_ifs with h
  · omega
  · have hidx : (⟨n + 1 + (r : ℕ) - n, by have _ := r.2; omega⟩ : Fin (n + 1)) = r.succ := by
      ext; dsimp; omega
    rw [hidx]

private lemma sum_fin_two_mul_add_one {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Fin (2 * n + 1) → α) : ∑ k : Fin (2 * n + 1), f k =
      (∑ k : Fin (n + 1), f ⟨k, by have _ := k.2; omega⟩) +
        ∑ r : Fin n, f ⟨n + 1 + r, by have _ := r.2; omega⟩ := by
  let e : Fin (n + 1) ⊕ Fin n ≃ Fin (2 * n + 1) :=
    { toFun := fun x ↦ match x with
        | .inl a => ⟨a, by have _ := a.2; omega⟩
        | .inr b => ⟨n + 1 + b, by have _ := b.2; omega⟩
      invFun := fun k ↦ if hk : (k : ℕ) < n + 1 then .inl ⟨k, hk⟩
        else .inr ⟨(k : ℕ) - (n + 1), by have _ := k.2; omega⟩
      left_inv := fun x ↦ by
        cases x with
        | inl a => simp [a.2]
        | inr b => simp [show ¬ (n + 1 + (b : ℕ)) < n + 1 by omega]
      right_inv := fun ⟨k, hk⟩ ↦ by
        by_cases hlt : k < n + 1
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte, Fin.mk.injEq]; omega }
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; rfl

/-- Exact block expansion for `Q_{00} β = Q_{0, r} a - Q_{0, i} (0; b̂)`. -/
theorem steklovValueMatrix_mulVec_steklovBeta {m n : ℕ}
    (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) :
    steklovValueMatrix Q *ᵥ steklovBeta a bHat =
      (confluentBlock Q 0).map Complex.re *ᵥ a -
        (confluentBlock Q 0).map Complex.im *ᵥ Fin.cons 0 bHat := by
  ext i; rw [Matrix.mulVec, dotProduct, sum_fin_two_mul_add_one, Fin.sum_univ_succ]
  conv_rhs => rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Matrix.map_apply, Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ,
    steklovValueMatrix_apply_lt, steklovBeta_apply_lt, steklovValueMatrix_apply_ge,
    steklovBeta_apply_ge, mul_neg, Finset.sum_neg_distrib]; ring

/-- Exact block expansion for `Q_ν β`. -/
theorem steklovNormalMatrix_mulVec_steklovBeta {m n : ℕ}
    (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ) (ν₁ ν₂ : Fin m → ℝ)
    (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) :
    steklovNormalMatrix Q ν₁ ν₂ *ᵥ steklovBeta a bHat =
      (Matrix.diagonal ν₁ * (confluentBlock Q 1).map Complex.re -
          Matrix.diagonal ν₂ * (confluentBlock Q 1).map Complex.im) *ᵥ a -
        (Matrix.diagonal ν₁ * (confluentBlock Q 1).map Complex.im +
          Matrix.diagonal ν₂ * (confluentBlock Q 1).map Complex.re) *ᵥ Fin.cons 0 bHat := by
  ext i; rw [Matrix.mulVec, dotProduct, sum_fin_two_mul_add_one, Fin.sum_univ_succ]
  conv_rhs => rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.map_apply,
    Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ, steklovNormalMatrix_apply_lt,
    steklovBeta_apply_lt, steklovNormalMatrix_apply_ge, steklovBeta_apply_ge, mul_neg,
    Finset.sum_neg_distrib, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Equivalence between `Q_ν β = λ Q_{00} β` and the separated real/imaginary block equation. -/
theorem steklov_pencil_iff_block_eq {m n : ℕ} (Q : Matrix (Fin 2 × Fin m) (Fin (n + 1)) ℂ)
    (ν₁ ν₂ : Fin m → ℝ) (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) (lam : ℝ) :
    steklovNormalMatrix Q ν₁ ν₂ *ᵥ steklovBeta a bHat =
        lam • (steklovValueMatrix Q *ᵥ steklovBeta a bHat) ↔
      (Matrix.diagonal ν₁ * (confluentBlock Q 1).map Complex.re -
          Matrix.diagonal ν₂ * (confluentBlock Q 1).map Complex.im) *ᵥ a -
        (Matrix.diagonal ν₁ * (confluentBlock Q 1).map Complex.im +
          Matrix.diagonal ν₂ * (confluentBlock Q 1).map Complex.re) *ᵥ Fin.cons 0 bHat =
      lam • ((confluentBlock Q 0).map Complex.re *ᵥ a -
        (confluentBlock Q 0).map Complex.im *ᵥ Fin.cons 0 bHat) := by
  rw [steklovNormalMatrix_mulVec_steklovBeta, steklovValueMatrix_mulVec_steklovBeta]

private lemma steklov_confluentEvalMatrix_identities {m n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) ℂ) (z : Fin m → ℂ) (ν₁ ν₂ : Fin m → ℝ)
    (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) :
    let b : Fin (n + 1) → ℝ := Fin.cons 0 bHat
    let u : ℂ → ℝ := fun w ↦
      ((∑ k : Fin (n + 1),
        Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) * arnoldiBasisPoly H k).eval w).re
    InnerProductSpace.HarmonicOnNhd u Set.univ ∧ (∀ w : ℂ, -Laplacian.laplacian u w = 0) ∧
      (∀ j : Fin m,
        (steklovValueMatrix (confluentEvalMatrix H z 1) *ᵥ steklovBeta a bHat) j = u (z j)) ∧
      (∀ j : Fin m,
        (steklovNormalMatrix (confluentEvalMatrix H z 1) ν₁ ν₂ *ᵥ steklovBeta a bHat) j =
          normalDeriv u ((ν₁ j : ℂ) + Complex.I * (ν₂ j : ℂ)) (z j)) := by
  intro b u
  set p : ℂ[X] := ∑ k : Fin (n + 1),
    Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) * arnoldiBasisPoly H k
  have hu_eq : u = fun w ↦ (p.eval w).re := rfl
  have hu_sum : ∀ w : ℂ, u w = (∑ k : Fin (n + 1),
      ((a k : ℂ) + Complex.I * (b k : ℂ)) * (arnoldiBasisPoly H k).eval w).re := fun w ↦ by
    change (Polynomial.evalRingHom w p).re = _; dsimp only [p]; rw [map_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp
  refine ⟨hu_eq ▸ harmonicOnNhd_re_eval_poly p Set.univ,
    fun w ↦ hu_eq ▸ neg_laplacian_re_eval_poly p w, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [steklovValueMatrix_mulVec_steklovBeta, hu_sum (z j),
      re_sum_complex_basis (fun k w ↦ (arnoldiBasisPoly H k).eval w) a b (z j)]
    simp only [b, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, confluentBlock_apply,
      confluentEvalMatrix_apply_eq_eval_iterate_derivative, Fin.val_zero,
      Function.iterate_zero_apply, mul_comm]
  · rw [steklovNormalMatrix_mulVec_steklovBeta, show u = _ from funext hu_sum,
      normalDeriv_re_sum_complex_basis (fun k w ↦ (arnoldiBasisPoly H k).eval w) a b
        (fun k ↦ (arnoldiBasisPoly H k).differentiableAt) (ν₁ j) (ν₂ j)]
    have hderiv : ∀ k : Fin (n + 1), deriv (fun w ↦ (arnoldiBasisPoly H k).eval w) (z j) =
        (Polynomial.derivative (arnoldiBasisPoly H k)).eval (z j) := fun k ↦
      ((arnoldiBasisPoly H k).hasDerivAt (z j)).deriv
    simp only [b, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_mul, Matrix.map_apply, confluentBlock_apply,
      confluentEvalMatrix_apply_eq_eval_iterate_derivative, Fin.val_one,
      Function.iterate_one, hderiv, mul_comm]

/-- Harmonic polynomial bridge for `confluentArnoldiQ` under non-breakdown `hdim`. -/
theorem steklov_confluentArnoldiQ_harmonic_bridge {m n : ℕ} {z : Fin m → ℂ}
    (hdim : Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
      (confluentInitEucl m 1) (n + 1)) = n + 1)
    (ν₁ ν₂ : Fin m → ℝ) (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) :
    let Q := confluentArnoldiQ z n 1; let b : Fin (n + 1) → ℝ := Fin.cons 0 bHat
    let u : ℂ → ℝ := fun w ↦ ((∑ k : Fin (n + 1),
      Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) *
        arnoldiBasisPoly (confluentArnoldiH z n 1) k).eval w).re
    InnerProductSpace.HarmonicOnNhd u Set.univ ∧ (∀ w : ℂ, -Laplacian.laplacian u w = 0) ∧
      (∀ j : Fin m, (steklovValueMatrix Q *ᵥ steklovBeta a bHat) j = u (z j)) ∧
      (∀ j : Fin m, (steklovNormalMatrix Q ν₁ ν₂ *ᵥ steklovBeta a bHat) j =
        normalDeriv u ((ν₁ j : ℂ) + Complex.I * (ν₂ j : ℂ)) (z j)) := by
  intro Q b u
  rw [show Q = confluentEvalMatrix (confluentArnoldiH z n 1) z 1 from
    confluentArnoldiQ_eq_confluentEvalMatrix hdim]
  exact steklov_confluentEvalMatrix_identities (confluentArnoldiH z n 1) z ν₁ ν₂ a bHat

/-- Discrete Steklov equivalence: `Q_ν β = λ Q_{00} β` iff `∂_ν u(z_j) = λ u(z_j)` for all `j`. -/
theorem steklov_confluentArnoldiQ_iff_sampled_normalDeriv {m n : ℕ} {z : Fin m → ℂ}
    (hdim : Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
      (confluentInitEucl m 1) (n + 1)) = n + 1)
    (ν₁ ν₂ : Fin m → ℝ) (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) (lam : ℝ) :
    let Q := confluentArnoldiQ z n 1; let b : Fin (n + 1) → ℝ := Fin.cons 0 bHat
    let u : ℂ → ℝ := fun w ↦ ((∑ k : Fin (n + 1),
      Polynomial.C ((a k : ℂ) + Complex.I * (b k : ℂ)) *
        arnoldiBasisPoly (confluentArnoldiH z n 1) k).eval w).re
    steklovNormalMatrix Q ν₁ ν₂ *ᵥ steklovBeta a bHat =
        lam • (steklovValueMatrix Q *ᵥ steklovBeta a bHat) ↔
      ∀ j : Fin m,
        normalDeriv u ((ν₁ j : ℂ) + Complex.I * (ν₂ j : ℂ)) (z j) = lam * u (z j) := by
  intro Q b u
  rcases steklov_confluentArnoldiQ_harmonic_bridge hdim ν₁ ν₂ a bHat with ⟨_, _, hu_val, hu_deriv⟩
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hj := congr_fun h j; rwa [Pi.smul_apply, smul_eq_mul, hu_val j, hu_deriv j] at hj
  · ext j; rw [Pi.smul_apply, smul_eq_mul, hu_val j, hu_deriv j]; exact h j

/-- Universal fundamental zero-eigenvalue constant mode for `confluentArnoldiQ` (`1 ≤ m`). -/
theorem steklov_confluentArnoldiQ_const_zero_mode {m n : ℕ} (hm : 1 ≤ m) (z : Fin m → ℂ)
    (ν₁ ν₂ : Fin m → ℝ) :
    let Q := confluentArnoldiQ z n 1
    let β₀ : Fin (2 * n + 1) → ℝ := steklovBeta (Pi.single 0 1) 0
    β₀ ≠ 0 ∧ steklovValueMatrix Q *ᵥ β₀ = (fun _ ↦ 1) ∧ steklovValueMatrix Q *ᵥ β₀ ≠ 0 ∧
      steklovNormalMatrix Q ν₁ ν₂ *ᵥ β₀ = (0 : ℝ) • (steklovValueMatrix Q *ᵥ β₀) := by
  intro Q β₀; have hcol0 := confluentArnoldiQ_col_zero (𝕜 := ℂ) z n 1
  have hQ0 : ∀ j : Fin m, Q (0, j) 0 = 1 := fun j ↦ by
    have hp := congr_fun hcol0 (0, j); rwa [confluentInitVec_apply] at hp
  have hQ1 : ∀ j : Fin m, Q (1, j) 0 = 0 := fun j ↦ by
    have hp := congr_fun hcol0 (1, j); rwa [confluentInitVec_apply] at hp
  have hcons0 : (Fin.cons (0 : ℝ) (0 : Fin n → ℝ) : Fin (n + 1) → ℝ) = 0 := by
    ext i; cases i using Fin.cases <;> simp
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ by
    have hpi := congr_fun ((steklovBeta_eq_zero_iff (Pi.single 0 (1 : ℝ)) 0).mp h0).1 0
    simp at hpi
  have hval : steklovValueMatrix Q *ᵥ β₀ = fun _ ↦ 1 := by
    ext j; rw [steklovValueMatrix_mulVec_steklovBeta, hcons0, Matrix.mulVec_zero, sub_zero,
      Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
    · simp [confluentBlock_apply, hQ0 j]
    · intro k _ hk0; simp [Pi.single_eq_of_ne hk0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hval_ne : steklovValueMatrix Q *ᵥ β₀ ≠ 0 := fun h0 ↦ by
    have hj := congr_fun (hval.symm.trans h0) ⟨0, hm⟩; simp at hj
  have hnorm : steklovNormalMatrix Q ν₁ ν₂ *ᵥ β₀ = (0 : ℝ) • (steklovValueMatrix Q *ᵥ β₀) := by
    ext j; rw [steklovNormalMatrix_mulVec_steklovBeta, hcons0, Matrix.mulVec_zero, sub_zero,
      Pi.smul_apply, smul_eq_mul, zero_mul, Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
    · simp [confluentBlock_apply, hQ1 j]
    · intro k _ hk0; simp [Pi.single_eq_of_ne hk0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  exact ⟨hβ₀_ne, hval, hval_ne, hnorm⟩

/-- Constructive thin-QR factorization `M = Q_tilde * R_tilde` via `gramSchmidtNormed`. -/
theorem exists_thinQR_of_mulVec_injective {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (hM : Function.Injective M.mulVec) :
    ∃ (Q_tilde : Matrix (Fin m) (Fin r) ℝ) (R_tilde : Matrix (Fin r) (Fin r) ℝ),
      Q_tildeᵀ * Q_tilde = 1 ∧ R_tilde.IsUpperTriangular ∧ IsUnit R_tilde ∧
        M = Q_tilde * R_tilde := by
  let f : Fin r → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have hf_li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hvec : M *ᵥ c = M *ᵥ 0 := by
      rw [Matrix.mulVec_zero]; ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) hc
      rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] at hi
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, f] at hi
      simpa only [Matrix.mulVec, dotProduct, mul_comm, Pi.zero_apply] using hi
    exact congr_fun (hM hvec) j
  let q : Fin r → EuclideanSpace ℝ (Fin m) := InnerProductSpace.gramSchmidtNormed ℝ f
  have hq_orth : Orthonormal ℝ q := InnerProductSpace.gramSchmidtNormed_orthonormal hf_li
  let Q_tilde : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ (q j).ofLp i
  let R_tilde : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j k ↦ inner ℝ (q j) (f k)
  have hQTQ : Q_tildeᵀ * Q_tilde = 1 := by
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinn : (∑ i : Fin m, Q_tildeᵀ j i * Q_tilde i k) = inner ℝ (q j) (q k) := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [Q_tilde, RCLike.inner_apply, mul_comm]
    rw [hinn, orthonormal_iff_ite.mp hq_orth j k]
  have hR_tri : R_tilde.IsUpperTriangular := fun j k hkj ↦ by
    change inner ℝ (q j) (f k) = 0
    have hfk : f k ∈ Submodule.span ℝ (q '' Set.Iic k) := by
      rw [InnerProductSpace.span_gramSchmidtNormed]
      exact InnerProductSpace.mem_span_gramSchmidt ℝ f le_rfl
    refine Submodule.span_induction (p := fun v _ ↦ inner ℝ (q j) v = 0)
      (fun _ hx ↦ by
        rcases hx with ⟨s, hs, rfl⟩; exact hq_orth.2 (lt_of_le_of_lt hs hkj).ne.symm)
      (inner_zero_right _) (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hfk
  have hQR : M = Q_tilde * R_tilde := by
    have hfk_span : ∀ k : Fin r, f k ∈ Submodule.span ℝ (Set.range q) := fun k ↦
      Submodule.span_mono (Set.image_subset_range q _)
        (by rw [InnerProductSpace.span_gramSchmidtNormed]
            exact InnerProductSpace.mem_span_gramSchmidt ℝ f le_rfl)
    have hproj : ∀ v ∈ Submodule.span ℝ (Set.range q),
        v = ∑ j : Fin r, inner ℝ (q j) v • q j := fun v hv ↦ by
      refine Submodule.span_induction (fun _ hx ↦ ?_) (by simp)
        (fun _ _ _ _ hx hy ↦ by
          simp only [inner_add_right, add_smul, Finset.sum_add_distrib]; rw [← hx, ← hy])
        (fun c _ _ hx ↦ by
          simp only [inner_smul_right, mul_smul, ← Finset.smul_sum]; rw [← hx]) hv
      rcases hx with ⟨s, rfl⟩; symm; rw [Finset.sum_eq_single s]
      · rw [real_inner_self_eq_norm_sq, hq_orth.1 s, one_pow, one_smul]
      · intro j _ hjs; rw [hq_orth.2 hjs, zero_smul]
      · intro hs'; exact absurd (Finset.mem_univ s) hs'
    ext i k
    have hfk :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) (hproj (f k) (hfk_span k))
    rw [WithLp.ofLp_sum, Finset.sum_apply] at hfk
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, f] at hfk
    rw [hfk, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hR_inj : Function.Injective R_tilde.mulVec := fun u v huv ↦
    hM (by rw [hQR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv])
  have hR_det : R_tilde.det ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv_ne, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := R_tilde)).mpr h0
    exact hv_ne (hR_inj (hv0.trans (Matrix.mulVec_zero R_tilde).symm))
  exact ⟨Q_tilde, R_tilde, hQTQ, hR_tri,
    R_tilde.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hR_det), hQR⟩

/-- Forward thin-QR Steklov reduction: `Q_ν β = λ Q_{00} β` implies
`(Q_tildeᵀ Q_ν) β = λ R_tilde β`. -/
theorem steklov_thinQR_forward {m r : ℕ} (Q_ν Q₀₀ : Matrix (Fin m) (Fin r) ℝ)
    (Q_tilde : Matrix (Fin m) (Fin r) ℝ) (R_tilde : Matrix (Fin r) (Fin r) ℝ)
    (hQR : Q₀₀ = Q_tilde * R_tilde) (hQTQ : Q_tildeᵀ * Q_tilde = 1)
    (β : Fin r → ℝ) (lam : ℝ) (h : Q_ν *ᵥ β = lam • (Q₀₀ *ᵥ β)) :
    (Q_tildeᵀ * Q_ν) *ᵥ β = lam • (R_tilde *ᵥ β) := by
  calc (Q_tildeᵀ * Q_ν) *ᵥ β = Q_tildeᵀ *ᵥ (Q_ν *ᵥ β) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = lam • (Q_tildeᵀ *ᵥ (Q₀₀ *ᵥ β)) := by rw [h, Matrix.mulVec_smul]
    _ = lam • ((Q_tildeᵀ * Q_tilde) *ᵥ (R_tilde *ᵥ β)) := by
      rw [hQR, ← Matrix.mulVec_mulVec (M := Q_tilde), Matrix.mulVec_mulVec (M := Q_tildeᵀ)]
    _ = lam • (R_tilde *ᵥ β) := by rw [hQTQ, Matrix.one_mulVec]

/-- Exact bidirectional equivalence for thin-QR Steklov reduction. -/
theorem steklov_thinQR_iff {m r : ℕ} (Q_ν Q₀₀ : Matrix (Fin m) (Fin r) ℝ)
    (Q_tilde : Matrix (Fin m) (Fin r) ℝ) (R_tilde : Matrix (Fin r) (Fin r) ℝ)
    (hQR : Q₀₀ = Q_tilde * R_tilde) (hQTQ : Q_tildeᵀ * Q_tilde = 1)
    (β : Fin r → ℝ) (lam : ℝ) :
    Q_ν *ᵥ β = lam • (Q₀₀ *ᵥ β) ↔
      (Q_tildeᵀ * Q_ν) *ᵥ β = lam • (R_tilde *ᵥ β) ∧
        (1 - Q_tilde * Q_tildeᵀ) *ᵥ (Q_ν *ᵥ β) = 0 := by
  refine ⟨fun h ↦ ⟨steklov_thinQR_forward Q_ν Q₀₀ Q_tilde R_tilde hQR hQTQ β lam h, ?_⟩, ?_⟩
  · have hproj : (Q_tilde * Q_tildeᵀ) *ᵥ (Q₀₀ *ᵥ β) = Q₀₀ *ᵥ β := by
      rw [hQR, ← Matrix.mulVec_mulVec (M := Q_tilde) (N := R_tilde),
        ← Matrix.mulVec_mulVec (M := Q_tilde) (N := Q_tildeᵀ),
        Matrix.mulVec_mulVec (M := Q_tildeᵀ) (N := Q_tilde), hQTQ, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h, Matrix.mulVec_smul, hproj, sub_self]
  · rintro ⟨hred, hres⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hres
    calc Q_ν *ᵥ β = (Q_tilde * Q_tildeᵀ) *ᵥ (Q_ν *ᵥ β) := hres
      _ = Q_tilde *ᵥ ((Q_tildeᵀ * Q_ν) *ᵥ β) := by
          rw [← Matrix.mulVec_mulVec (M := Q_tilde) (N := Q_tildeᵀ),
            Matrix.mulVec_mulVec (M := Q_tildeᵀ) (N := Q_ν)]
      _ = lam • (Q₀₀ *ᵥ β) := by
          rw [hred, Matrix.mulVec_smul, hQR, ← Matrix.mulVec_mulVec (M := Q_tilde) (N := R_tilde)]

/-- Boundary parameterization `z(t) = cos t + i (1/5) sin t` of the `1 : 5` ellipse. -/
noncomputable def ellipseBoundaryPoint (t : ℝ) : ℂ :=
  Real.cos t + Complex.I * ((1 / 5 : ℝ) * Real.sin t)

theorem ellipseBoundaryPoint_def (t : ℝ) :
    ellipseBoundaryPoint t = Real.cos t + Complex.I * ((1 / 5 : ℝ) * Real.sin t) := by rfl

@[simp, grind =] theorem ellipseBoundaryPoint_apply (t : ℝ) :
    ellipseBoundaryPoint t = Real.cos t + Complex.I * ((1 / 5 : ℝ) * Real.sin t) := by
  rw [ellipseBoundaryPoint_def]

/-- Outward unit normal on the `1 : 5` ellipse. -/
noncomputable def ellipseOuterNormal (t : ℝ) : ℂ :=
  (((1 / 5 : ℝ) * Real.cos t : ℝ) + Complex.I * (Real.sin t : ℝ)) /
    (Real.sqrt (((1 / 5 : ℝ) * Real.cos t) ^ 2 + (Real.sin t) ^ 2) : ℝ)

theorem ellipseOuterNormal_def (t : ℝ) :
    ellipseOuterNormal t =
      (((1 / 5 : ℝ) * Real.cos t : ℝ) + Complex.I * (Real.sin t : ℝ)) /
        (Real.sqrt (((1 / 5 : ℝ) * Real.cos t) ^ 2 + (Real.sin t) ^ 2) : ℝ) := by rfl

private lemma ellipseNormalDenomSq_pos (t : ℝ) :
    0 < ((1 / 5 : ℝ) * Real.cos t) ^ 2 + (Real.sin t) ^ 2 := by
  nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)]

@[simp, grind =] theorem norm_ellipseOuterNormal (t : ℝ) : ‖ellipseOuterNormal t‖ = 1 := by
  rw [ellipseOuterNormal_def, norm_div]
  set r : ℝ := ((1 / 5 : ℝ) * Real.cos t) ^ 2 + (Real.sin t) ^ 2
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (ellipseNormalDenomSq_pos t)
  have hnum :
      ‖(((1 / 5 : ℝ) * Real.cos t : ℝ) + Complex.I * (Real.sin t : ℝ))‖ = Real.sqrt r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
    congr 1; ring
  rw [hnum, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, div_self hsqrt_pos.ne']

/-- Exact derivative `HasDerivAt` of `ellipseBoundaryPoint`. -/
theorem hasDerivAt_ellipseBoundaryPoint (t : ℝ) :
    HasDerivAt ellipseBoundaryPoint
      ((-Real.sin t : ℝ) + Complex.I * ((1 / 5 : ℝ) * Real.cos t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (Real.cos x : ℂ)) ((-Real.sin t : ℝ) : ℂ) t :=
    (Real.hasDerivAt_cos t).ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ ↦ Complex.I * ((1 / 5 : ℝ) * (Real.sin x : ℂ)))
      (Complex.I * ((1 / 5 : ℝ) * (Real.cos t : ℂ))) t :=
    ((Real.hasDerivAt_sin t).ofReal_comp.const_mul ((1 / 5 : ℝ) : ℂ)).const_mul Complex.I
  have heq : ellipseBoundaryPoint =
      fun x : ℝ ↦ (Real.cos x : ℂ) + Complex.I * ((1 / 5 : ℝ) * (Real.sin x : ℂ)) := rfl
  rw [heq]; convert h1.add h2 using 1

theorem deriv_ellipseBoundaryPoint (t : ℝ) :
    deriv ellipseBoundaryPoint t = (-Real.sin t : ℝ) + Complex.I * ((1 / 5 : ℝ) * Real.cos t) :=
  (hasDerivAt_ellipseBoundaryPoint t).deriv

/-- `ellipseOuterNormal t` is orthogonal to `deriv ellipseBoundaryPoint t`. -/
theorem inner_ellipseOuterNormal_deriv_ellipseBoundaryPoint (t : ℝ) :
    inner ℝ (ellipseOuterNormal t) (deriv ellipseBoundaryPoint t) = 0 := by
  rw [deriv_ellipseBoundaryPoint, ellipseOuterNormal_def, Complex.inner]
  set d : ℝ := Real.sqrt (((1 / 5 : ℝ) * Real.cos t) ^ 2 + (Real.sin t) ^ 2)
  have hnum_re :
      ((((1 / 5 : ℝ) * Real.cos t : ℝ) + Complex.I * (Real.sin t : ℝ)) / (d : ℂ)).re =
        ((1 / 5 : ℝ) * Real.cos t) / d := by
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]; ring
  have hnum_im :
      ((((1 / 5 : ℝ) * Real.cos t : ℝ) + Complex.I * (Real.sin t : ℝ)) / (d : ℂ)).im =
        Real.sin t / d := by
    rw [Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]; ring
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hnum_re, hnum_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
  ring

/-- Equally spaced elliptic angle coordinates `2π j / m` for `j : Fin m`. -/
noncomputable def ellipseGridAngle (m : ℕ) (j : Fin m) : ℝ := 2 * Real.pi * (j : ℝ) / m

theorem ellipseGridAngle_def (m : ℕ) (j : Fin m) :
    ellipseGridAngle m j = 2 * Real.pi * (j : ℝ) / m := by rfl

/-- Equally spaced boundary nodes on the `1 : 5` ellipse. -/
noncomputable def ellipseGridPoints (m : ℕ) : Fin m → ℂ :=
  fun j ↦ ellipseBoundaryPoint (ellipseGridAngle m j)

theorem ellipseGridPoints_def (m : ℕ) :
    ellipseGridPoints m = fun (j : Fin m) ↦ ellipseBoundaryPoint (ellipseGridAngle m j) := by rfl

@[simp, grind =] theorem ellipseGridPoints_apply (m : ℕ) (j : Fin m) :
    ellipseGridPoints m j = ellipseBoundaryPoint (ellipseGridAngle m j) := by
  rw [ellipseGridPoints_def]

private lemma injective_exp_ellipseGridAngle (m : ℕ) :
    Function.Injective (fun j : Fin m ↦ Complex.exp ((ellipseGridAngle m j : ℂ) * Complex.I)) := by
  intro j₁ j₂ h; rcases Complex.exp_eq_exp_iff_exists_int.mp h with ⟨k, hk⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.2)
  have hdiff : ellipseGridAngle m j₁ - ellipseGridAngle m j₂ = 2 * Real.pi * (k : ℝ) := by
    have hi1 : (Complex.I * (-Complex.I) : ℂ) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    have hmul := congr_arg (fun w : ℂ ↦ (w * (-Complex.I)).re) hk
    rw [mul_assoc, hi1, mul_one, Complex.ofReal_re, add_mul, mul_assoc, hi1, mul_one,
      mul_assoc (k : ℂ), mul_assoc (2 * (Real.pi : ℂ)), hi1, mul_one, Complex.add_re,
      Complex.ofReal_re] at hmul
    have hre : ((k : ℂ) * (2 * (Real.pi : ℂ))).re = (k : ℝ) * (2 * Real.pi) := by norm_cast
    rw [hre] at hmul; linarith
  have hlt1 : ellipseGridAngle m j₁ < 2 * Real.pi := by
    rw [ellipseGridAngle_def, mul_div_assoc]
    nlinarith [(div_lt_one hm_pos).mpr (Nat.cast_lt.mpr j₁.2), Real.pi_pos]
  have hlt2 : ellipseGridAngle m j₂ < 2 * Real.pi := by
    rw [ellipseGridAngle_def, mul_div_assoc]
    nlinarith [(div_lt_one hm_pos).mpr (Nat.cast_lt.mpr j₂.2), Real.pi_pos]
  have hnn1 : 0 ≤ ellipseGridAngle m j₁ := by rw [ellipseGridAngle_def]; positivity
  have hnn2 : 0 ≤ ellipseGridAngle m j₂ := by rw [ellipseGridAngle_def]; positivity
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
    have h2 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : -(1 : ℝ) < (k : ℝ))
    omega
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero, ellipseGridAngle_def, ellipseGridAngle_def]
    at hdiff
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  field_simp at hdiff; exact Fin.ext (Nat.cast_injective (by linarith : (j₁ : ℝ) = (j₂ : ℝ)))

/-- All `m` equally spaced points `ellipseGridPoints m` on the `1 : 5` ellipse are distinct. -/
theorem injective_ellipseGridPoints (m : ℕ) : Function.Injective (ellipseGridPoints m) := by
  intro j₁ j₂ h; apply injective_exp_ellipseGridAngle m
  have hre := congr_arg Complex.re h; have him := congr_arg Complex.im h
  simp only [ellipseGridPoints_apply, ellipseBoundaryPoint_def, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.add_im, Complex.mul_im, one_mul, zero_add] at hre him
  have hcos : Real.cos (ellipseGridAngle m j₁) = Real.cos (ellipseGridAngle m j₂) := by
    linarith
  have hsin : Real.sin (ellipseGridAngle m j₁) = Real.sin (ellipseGridAngle m j₂) := by
    linarith
  change Complex.exp ((ellipseGridAngle m j₁ : ℂ) * Complex.I) =
    Complex.exp ((ellipseGridAngle m j₂ : ℂ) * Complex.I)
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hcos, hsin]

/-- Non-breakdown of `confluentArnoldiQ` on the `1 : 5` ellipse with `m = 10n + 1` nodes. -/
theorem finrank_krylovSubspace_ellipseGrid (n : ℕ) :
    Module.finrank ℂ (Module.End.krylovSubspace
        (confluentKrylovOp (ellipseGridPoints (10 * n + 1)) 1).toEuclideanLin
        (confluentInitEucl (10 * n + 1) 1) (n + 1)) = n + 1 := by
  rw [confluentInitEucl_def]
  exact finrank_krylovSubspace_confluentKrylovOp_of_injective
    (injective_ellipseGridPoints (10 * n + 1)) (by omega)

private lemma quad_poly_pow_natDegree_and_coeff (a b : ℂ) (k : ℕ) :
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) ^ k).natDegree ≤ 2 * k ∧
      ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) ^ k).coeff (2 * k) = a ^ k := by
  let q : ℂ[X] := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b
  have hq_deg : q.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hq_coeff : q.coeff 2 = a := by simp [q]
  induction k with
  | zero => simp
  | succ k ih =>
    have hdeg_k : (q ^ k).natDegree ≤ 2 * k := ih.1
    change (q ^ (k + 1)).natDegree ≤ 2 * (k + 1) ∧
      (q ^ (k + 1)).coeff (2 * (k + 1)) = a ^ (k + 1)
    refine ⟨by rw [pow_succ]; exact Polynomial.natDegree_mul_le.trans (by omega), ?_⟩
    rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 by ring,
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_k hq_deg, ih.2, hq_coeff, pow_succ]

private lemma ellipse_mono_re_zero_imp (n : ℕ) (c : Fin (n + 1) → ℂ)
    (hz : ∀ j : Fin (10 * n + 1),
      ((∑ k : Fin (n + 1), c k * (ellipseGridPoints (10 * n + 1) j) ^ (k : ℕ)).re) = 0) :
    (∀ k : Fin (n + 1), 1 ≤ (k : ℕ) → c k = 0) ∧ (c 0).re = 0 := by
  let z := ellipseGridPoints (10 * n + 1)
  let ζ : Fin (10 * n + 1) → ℂ :=
    fun j ↦ Complex.exp ((ellipseGridAngle (10 * n + 1) j : ℂ) * Complex.I)
  have hζ_ne : ∀ j, ζ j ≠ 0 := fun j ↦ Complex.exp_ne_zero _
  have hζ_val : ∀ j, ζ j = (Real.cos (ellipseGridAngle (10 * n + 1) j) : ℂ) +
      Complex.I * (Real.sin (ellipseGridAngle (10 * n + 1) j) : ℂ) := fun j ↦ by
    simpa [ζ, mul_comm Complex.I] using Complex.exp_ofReal_mul_I (ellipseGridAngle (10 * n + 1) j)
  have hζ_inv : ∀ j, (ζ j)⁻¹ = (Real.cos (ellipseGridAngle (10 * n + 1) j) : ℂ) -
      Complex.I * (Real.sin (ellipseGridAngle (10 * n + 1) j) : ℂ) := fun j ↦ by
    refine (eq_inv_of_mul_eq_one_left ?_).symm; rw [hζ_val j]
    have hcs : (Real.cos (ellipseGridAngle (10 * n + 1) j) : ℂ) ^ 2 +
        (Real.sin (ellipseGridAngle (10 * n + 1) j) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (ellipseGridAngle (10 * n + 1) j)
    calc ((Real.cos _ : ℂ) - Complex.I * (Real.sin _ : ℂ)) *
          ((Real.cos _ : ℂ) + Complex.I * (Real.sin _ : ℂ))
        = (Real.cos _ : ℂ) ^ 2 + (Real.sin _ : ℂ) ^ 2 := by ring_nf; rw [Complex.I_sq]; ring
      _ = 1 := hcs
  have hz_laur : ∀ j, z j = (3 / 5 : ℂ) * ζ j + (2 / 5 : ℂ) * (ζ j)⁻¹ := fun j ↦ by
    nth_rw 1 [hζ_val j]; rw [hζ_inv j]
    change ellipseBoundaryPoint (ellipseGridAngle (10 * n + 1) j) = _
    rw [ellipseBoundaryPoint_def]; push_cast; ring
  have hz_star : ∀ j, starRingEnd ℂ (z j) = (2 / 5 : ℂ) * ζ j + (3 / 5 : ℂ) * (ζ j)⁻¹ :=
    fun j ↦ by
      have hstar : starRingEnd ℂ (ζ j) = (ζ j)⁻¹ := eq_inv_of_mul_eq_one_left <| by
        have hn : ‖ζ j‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn] using
          mul_comm (starRingEnd ℂ (ζ j)) (ζ j)
      rw [hz_laur j, map_add, map_mul, map_mul, map_inv₀, hstar, inv_inv]
      simp only [map_div₀, map_ofNat]; ring
  let A : ℂ[X] := Polynomial.C (3 / 5 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (2 / 5 : ℂ)
  let B : ℂ[X] := Polynomial.C (2 / 5 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (3 / 5 : ℂ)
  let L : ℂ[X] := ∑ k : Fin (n + 1),
    (Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ)) * A ^ (k : ℕ) +
      Polynomial.C (starRingEnd ℂ (c k)) * Polynomial.X ^ (n - (k : ℕ)) * B ^ (k : ℕ))
  have hL_eval : ∀ j, L.eval (ζ j) = 0 := fun j ↦ by
    have hzj : (∑ k : Fin (n + 1), c k * z j ^ (k : ℕ)).re = 0 := hz j
    have hre0 : (∑ k : Fin (n + 1), c k * z j ^ (k : ℕ)) +
        starRingEnd ℂ (∑ k : Fin (n + 1), c k * z j ^ (k : ℕ)) = 0 := by
      apply Complex.ext
      · rw [Complex.add_re, Complex.conj_re, hzj, add_zero, Complex.zero_re]
      · rw [Complex.add_im, Complex.conj_im, add_neg_cancel, Complex.zero_im]
    have hmul0 : (ζ j) ^ n * ((∑ k : Fin (n + 1), c k * z j ^ (k : ℕ)) +
        starRingEnd ℂ (∑ k : Fin (n + 1), c k * z j ^ (k : ℕ))) = 0 := by rw [hre0, mul_zero]
    rw [← hmul0]; change Polynomial.evalRingHom (ζ j) L = _; dsimp only [L]
    rw [map_sum, mul_add, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.2
    have hA : A.eval (ζ j) = ζ j * z j := by
      simp only [A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hz_laur j, mul_add, mul_left_comm _ _ (ζ j)⁻¹, mul_inv_cancel₀ (hζ_ne j), mul_one]; ring
    have hB : B.eval (ζ j) = ζ j * starRingEnd ℂ (z j) := by
      simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hz_star j, mul_add, mul_left_comm _ _ (ζ j)⁻¹, mul_inv_cancel₀ (hζ_ne j), mul_one]; ring
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, hA, hB,
      mul_pow]
    have hp : (ζ j) ^ (n - (k : ℕ)) * (ζ j) ^ (k : ℕ) = (ζ j) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    calc c k * (ζ j) ^ (n - (k : ℕ)) * ((ζ j) ^ (k : ℕ) * z j ^ (k : ℕ)) +
          starRingEnd ℂ (c k) * (ζ j) ^ (n - (k : ℕ)) *
            ((ζ j) ^ (k : ℕ) * starRingEnd ℂ (z j) ^ (k : ℕ))
        = ((ζ j) ^ (n - (k : ℕ)) * (ζ j) ^ (k : ℕ)) *
            (c k * z j ^ (k : ℕ) + starRingEnd ℂ (c k) * starRingEnd ℂ (z j) ^ (k : ℕ)) := by ring
      _ = (ζ j) ^ n * (c k * z j ^ (k : ℕ)) +
            (ζ j) ^ n * (starRingEnd ℂ (c k) * starRingEnd ℂ (z j) ^ (k : ℕ)) := by
          rw [hp]; ring
  have hterm_deg : ∀ k : Fin (n + 1),
      (Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ)) * A ^ (k : ℕ) +
        Polynomial.C (starRingEnd ℂ (c k)) * Polynomial.X ^ (n - (k : ℕ)) *
          B ^ (k : ℕ)).natDegree ≤ n + (k : ℕ) := fun k ↦ by
    have hA_deg : (A ^ (k : ℕ)).natDegree ≤ 2 * (k : ℕ) :=
      (quad_poly_pow_natDegree_and_coeff (3 / 5) (2 / 5) (k : ℕ)).1
    have hB_deg : (B ^ (k : ℕ)).natDegree ≤ 2 * (k : ℕ) :=
      (quad_poly_pow_natDegree_and_coeff (2 / 5) (3 / 5) (k : ℕ)).1
    have hd1 : (Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ))).natDegree ≤ n - (k : ℕ) :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hd2 : (Polynomial.C (starRingEnd ℂ (c k)) * Polynomial.X ^ (n - (k : ℕ))).natDegree ≤
        n - (k : ℕ) := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hk_le : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.2
    have hmul1 : (Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ)) * A ^ (k : ℕ)).natDegree ≤
        (Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ))).natDegree +
          (A ^ (k : ℕ)).natDegree := Polynomial.natDegree_mul_le
    have hmul2 : (Polynomial.C (starRingEnd ℂ (c k)) * Polynomial.X ^ (n - (k : ℕ)) *
        B ^ (k : ℕ)).natDegree ≤
        (Polynomial.C (starRingEnd ℂ (c k)) * Polynomial.X ^ (n - (k : ℕ))).natDegree +
          (B ^ (k : ℕ)).natDegree := Polynomial.natDegree_mul_le
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  have hL_deg : L.natDegree ≤ 2 * n := (Polynomial.natDegree_sum_le _ _).trans
    (Finset.sup_le fun k _ ↦ (hterm_deg k).trans (by have _ := k.2; omega))
  have hL_zero : L = 0 := by
    by_contra hne; let S : Finset ℂ := Finset.univ.image ζ
    have hS_card : S.card = 10 * n + 1 := by
      rw [Finset.card_image_of_injective _ (injective_exp_ellipseGridAngle (10 * n + 1)),
        Finset.card_fin]
    have hS_sub : S ⊆ L.roots.toFinset := fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨j, -, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hL_eval j))
    have hcard_le : S.card ≤ L.natDegree :=
      (Finset.card_le_card hS_sub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' L))
    omega
  have hc_pos : ∀ k : Fin (n + 1), 1 ≤ (k : ℕ) → c k = 0 := by
    by_contra hne; push Not at hne
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ c k ≠ 0
    have hS_ne : S.Nonempty := by
      rcases hne with ⟨k, _, hck⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩⟩
    let k₀ : Fin (n + 1) := S.max' hS_ne
    have hk₀_ne : c k₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hcoeff_sum : L.coeff (n + (k₀ : ℕ)) =
        c k₀ * (3 / 5 : ℂ) ^ (k₀ : ℕ) + starRingEnd ℂ (c k₀) * (2 / 5 : ℂ) ^ (k₀ : ℕ) := by
      have hother : ∀ k : Fin (n + 1), k ≠ k₀ →
          (Polynomial.C (c k) * Polynomial.X ^ (n - (k : ℕ)) * A ^ (k : ℕ) +
            Polynomial.C (starRingEnd ℂ (c k)) * Polynomial.X ^ (n - (k : ℕ)) *
              B ^ (k : ℕ)).coeff (n + (k₀ : ℕ)) = 0 := fun k hk_ne ↦ by
        by_cases hmem : k ∈ S
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hterm_deg k)
            (Nat.add_lt_add_left (lt_of_le_of_ne (Finset.le_max' S k hmem)
              (Fin.val_ne_of_ne hk_ne)) n))
        · have hck0 : c k = 0 := by
            by_contra hck; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩)
          simp [hck0]
      change Polynomial.lcoeff ℂ (n + (k₀ : ℕ)) L = _; dsimp only [L]
      rw [map_sum, Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ by
        simpa [Polynomial.lcoeff_apply] using hother k hk_ne)
        (fun h ↦ absurd (Finset.mem_univ k₀) h), Polynomial.lcoeff_apply]
      have hk₀_le : (k₀ : ℕ) ≤ n := Nat.lt_succ_iff.mp k₀.2
      have hsub : n + (k₀ : ℕ) - (n - (k₀ : ℕ)) = 2 * (k₀ : ℕ) := by omega
      rw [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with h1
      · rw [hsub, (quad_poly_pow_natDegree_and_coeff (3 / 5) (2 / 5) (k₀ : ℕ)).2,
          (quad_poly_pow_natDegree_and_coeff (2 / 5) (3 / 5) (k₀ : ℕ)).2]
      · omega
    rcases Nat.eq_zero_or_pos (k₀ : ℕ) with hk₀_z | hk₀_p
    · rcases hne with ⟨k, _, hck⟩
      have hle : (k : ℕ) ≤ (k₀ : ℕ) :=
        Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩)
      omega
    · have h0_eq : c k₀ * (3 / 5 : ℂ) ^ (k₀ : ℕ) +
          starRingEnd ℂ (c k₀) * (2 / 5 : ℂ) ^ (k₀ : ℕ) = 0 := by
        rw [← hcoeff_sum, hL_zero, Polynomial.coeff_zero]
      have hnorm : ‖c k₀‖ * (3 / 5 : ℝ) ^ (k₀ : ℕ) = ‖c k₀‖ * (2 / 5 : ℝ) ^ (k₀ : ℕ) := by
        have h := congr_arg norm (eq_neg_of_add_eq_zero_left h0_eq)
        simpa [norm_mul, norm_pow, RCLike.norm_conj] using h
      have hlt : (2 / 5 : ℝ) ^ (k₀ : ℕ) < (3 / 5 : ℝ) ^ (k₀ : ℕ) :=
        pow_lt_pow_left₀ (by norm_num) (by norm_num) hk₀_p.ne'
      have hpos : 0 < ‖c k₀‖ := norm_pos_iff.mpr hk₀_ne
      nlinarith
  refine ⟨hc_pos, ?_⟩
  have hL0 :
      L = (Polynomial.C (c 0) + Polynomial.C (starRingEnd ℂ (c 0))) * Polynomial.X ^ n := by
    simp only [L]; rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro k _ hk0
      simp [hc_pos k (Nat.one_le_iff_ne_zero.mpr (fun h ↦ hk0 (Fin.ext h)))]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hcoeff_n : ((Polynomial.C (c 0) + Polynomial.C (starRingEnd ℂ (c 0))) *
      Polynomial.X ^ n).coeff (0 + n) = 0 := by
    rw [zero_add, ← hL0, hL_zero, Polynomial.coeff_zero]
  rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_add, Polynomial.coeff_C_zero,
    Polynomial.coeff_C_zero] at hcoeff_n
  have hre := congr_arg Complex.re hcoeff_n
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre; linarith

/-- Injectivity of `steklovValueMatrix (confluentArnoldiQ z n 1).mulVec` on the `m = 10n + 1`
ellipse grid for every `n : ℕ`. -/
theorem injective_mulVec_steklovValueMatrix_ellipseGrid (n : ℕ) :
    Function.Injective
      (steklovValueMatrix (confluentArnoldiQ (ellipseGridPoints (10 * n + 1)) n 1)).mulVec := by
  intro β₁ β₂ hβ; rw [← sub_eq_zero]
  set β : Fin (2 * n + 1) → ℝ := β₁ - β₂
  have hzero : steklovValueMatrix (confluentArnoldiQ (ellipseGridPoints (10 * n + 1)) n 1) *ᵥ
      β = 0 := by change _ *ᵥ (β₁ - β₂) = 0; rw [Matrix.mulVec_sub, hβ, sub_self]
  set z := ellipseGridPoints (10 * n + 1); set H := confluentArnoldiH z n 1
  have hdim := finrank_krylovSubspace_ellipseGrid n
  set a := steklovBetaA β; set bHat := steklovBetaB β
  have hβ_eq : β = steklovBeta a bHat := (steklovBeta_steklovBetaA_steklovBetaB β).symm
  rw [hβ_eq] at hzero
  rcases steklov_confluentArnoldiQ_harmonic_bridge hdim (fun _ ↦ 0) (fun _ ↦ 0) a bHat with
    ⟨_, _, hu_val, _⟩
  set b : Fin (n + 1) → ℝ := Fin.cons 0 bHat
  set d : Fin (n + 1) → ℂ := fun k ↦ (a k : ℂ) + Complex.I * (b k : ℂ)
  set p : ℂ[X] := ∑ k : Fin (n + 1), Polynomial.C (d k) * arnoldiBasisPoly H k
  have hp_deg : p ∈ Polynomial.degreeLE ℂ n := Submodule.sum_mem _ fun k _ ↦ by
    rw [Polynomial.C_mul']; exact Submodule.smul_mem _ (d k) (arnoldiBasisPoly_mem_degreeLE H k)
  set c : Fin (n + 1) → ℂ := arnoldiToMonomialMatrix H *ᵥ d
  have hp_mono : p = ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) := by
    have hp_coe :=
      congr_arg Subtype.val ((polyCoeffEquiv ℂ n).apply_symm_apply ⟨p, hp_deg⟩).symm
    rw [polyCoeffEquiv_symm_apply, coe_polyCoeffEquiv_apply] at hp_coe
    change p = _ at hp_coe; rw [hp_coe]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; rw [polyCoeffVec_apply]; change Polynomial.lcoeff ℂ (k : ℕ) p = c k
    dsimp only [p]; rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, c, Matrix.mulVec, dotProduct,
      arnoldiToMonomialMatrix_apply]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hz_re : ∀ j : Fin (10 * n + 1),
      (∑ k : Fin (n + 1), c k * z j ^ (k : ℕ)).re = 0 := fun j ↦ by
    have hpe : (p.eval (z j)).re = 0 := by have hj := congr_fun hzero j; rwa [hu_val j] at hj
    have heval : (∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval (z j) =
        ∑ k : Fin (n + 1), c k * z j ^ (k : ℕ) := by
      change Polynomial.evalRingHom (z j) _ = _; rw [map_sum]; simp
    rw [hp_mono, heval] at hpe; exact hpe
  obtain ⟨hc_pos, hc0_re⟩ := ellipse_mono_re_zero_imp n c hz_re
  have hc_single : c = Pi.single 0 (c 0) := by
    ext k; cases k using Fin.cases with
    | zero => simp
    | succ r => rw [Pi.single_eq_of_ne (Fin.succ_ne_zero r), hc_pos r.succ (by simp)]
  have harn : arnoldiToMonomialMatrix H *ᵥ Pi.single 0 (c 0) = Pi.single 0 (c 0) := by
    ext k; simp only [Matrix.mulVec, dotProduct, arnoldiToMonomialMatrix_apply]
    rw [Finset.sum_eq_single 0]
    · rw [arnoldiBasisPoly_zero, Pi.single_apply]; cases k using Fin.cases with
      | zero => simp | succ r => simp [Polynomial.coeff_one]
    · intro j _ hj0; simp [Pi.single_eq_of_ne hj0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hd_single : d = Pi.single 0 (c 0) := by
    have hmul := congr_arg (monomialToArnoldiMatrix H).mulVec (hc_single.trans harn.symm)
    have hinv := monomialToArnoldiMatrix_mul_arnoldiToMonomialMatrix
      (confluentArnoldiH_succ_ne_zero hdim)
    have hd_eq : monomialToArnoldiMatrix H *ᵥ c = d := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    rwa [hd_eq, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
  have ha0 : a 0 = 0 := by
    have hd0 := congr_arg Complex.re (congr_fun hd_single 0)
    simpa [d, b, hc0_re] using hd0
  have hd_zero : d = 0 := by
    ext k; cases k using Fin.cases with
    | zero => simp [d, b, ha0]
    | succ r =>
      have hk := congr_fun hd_single r.succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero r)] at hk; exact hk
  have ha_zero : a = 0 := funext fun k ↦ by
    simpa [d] using congr_arg Complex.re (congr_fun hd_zero k)
  have hb_zero : bHat = 0 := funext fun r ↦ by
    simpa [d, b] using congr_arg Complex.im (congr_fun hd_zero r.succ)
  rw [hβ_eq, steklovBeta_eq_zero_iff]; exact ⟨ha_zero, hb_zero⟩

/-- Complete non-vacuity witness on the `1 : 5` ellipse with `m = 10n + 1` nodes (`n ≥ 1`). -/
theorem ellipse_steklov_nonvacuity_witness (n : ℕ) (hn : 1 ≤ n) :
    let m := 10 * n + 1; let z := ellipseGridPoints m; let Q := confluentArnoldiQ z n 1
    let ν₁ := fun j : Fin m ↦ (ellipseOuterNormal (ellipseGridAngle m j)).re
    let ν₂ := fun j : Fin m ↦ (ellipseOuterNormal (ellipseGridAngle m j)).im
    let β₀ : Fin (2 * n + 1) → ℝ := steklovBeta (Pi.single 0 1) 0
    Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
        (confluentInitEucl m 1) (n + 1)) = n + 1 ∧
      Qᴴ * Q = (m : ℂ) • 1 ∧ Function.Injective (steklovValueMatrix Q).mulVec ∧
      (∃ (Q_tilde : Matrix (Fin m) (Fin (2 * n + 1)) ℝ)
         (R_tilde : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ),
        Q_tildeᵀ * Q_tilde = 1 ∧ R_tilde.IsUpperTriangular ∧ IsUnit R_tilde ∧
          steklovValueMatrix Q = Q_tilde * R_tilde) ∧
      (β₀ ≠ 0 ∧ steklovValueMatrix Q *ᵥ β₀ = (fun _ ↦ 1) ∧
        steklovNormalMatrix Q ν₁ ν₂ *ᵥ β₀ = (0 : ℝ) • (steklovValueMatrix Q *ᵥ β₀)) := by
  intro m z Q ν₁ ν₂ β₀
  have hdim := finrank_krylovSubspace_ellipseGrid n
  have hinj := injective_mulVec_steklovValueMatrix_ellipseGrid n
  have hconst := steklov_confluentArnoldiQ_const_zero_mode (n := n) (by omega) z ν₁ ν₂
  exact ⟨hdim, conjTranspose_confluentArnoldiQ_mul_self hdim, hinj,
    exists_thinQR_of_mulVec_injective _ hinj, ⟨hconst.1, hconst.2.1, hconst.2.2.2⟩⟩

/-- **Example 3 (500-point Chebyshev grid Hermite Fourier extension witness)**:
on `x = chebyshevGrid 500` in `[-1, 1]`, the unit-circle nodes `z_j = exp(i π x_j / 2)` are
pairwise distinct, confluent Arnoldi does not break down for any `n < 1000`, `fourierExtTargetFun`
has scaled derivative `-18 / (π (10 - 9 x_j)^2)`, and the chain-rule-scaled real Hermite Fourier
matrix reproduces `fourierExtSeries` and `-(2 / π) d/dx fourierExtSeries`. -/
theorem fourierExt_chebyshev500_grid_witness {n : ℕ} (hn : n < 1000)
    (β : Fin (n + 1) ⊕ Fin n → ℝ) :
    let x := chebyshevGrid 500
    let z : Fin 500 → ℂ := fun j ↦ fourierExtNode (x j)
    let c : Fin (n + 1) → ℂ :=
      arnoldiToMonomialMatrix (confluentArnoldiH z n 1) *ᵥ fourierRealToComplexCoeff β
    Function.Injective z ∧
      Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
        (confluentInitEucl 500 1) (n + 1)) = n + 1 ∧
      (∀ j : Fin 500, x j ∈ Set.Icc (-1 : ℝ) 1 ∧
        -(2 / Real.pi) * deriv fourierExtTargetFun (x j) =
          -18 / (Real.pi * (10 - 9 * x j) ^ 2)) ∧
      (∀ j : Fin 500,
        (fourierHermiteRealMatrix
          (fourierChainScale z * confluentEvalMatrix (confluentArnoldiH z n 1) z 1) *ᵥ β)
          (0, j) = fourierExtSeries c (x j) ∧
        (fourierHermiteRealMatrix
          (fourierChainScale z * confluentEvalMatrix (confluentArnoldiH z n 1) z 1) *ᵥ β)
          (1, j) = -(2 / Real.pi) * deriv (fourierExtSeries c) (x j)) := by
  intro x z c
  have hz_inj : Function.Injective z := by
    intro j₁ j₂ h
    apply (strictMono_chebyshevGrid (m := 500) (by omega)).injective
    have him := congr_arg Complex.im h
    have hsin1 := fourierExtNode_pow_im (x j₁) 1
    have hsin2 := fourierExtNode_pow_im (x j₂) 1
    simp only [pow_one, Nat.cast_one, one_mul] at hsin1 hsin2
    change (fourierExtNode (x j₁)).im = (fourierExtNode (x j₂)).im at him
    rw [hsin1, hsin2] at him
    have hmem1 := chebyshevGrid_mem_Icc 500 j₁
    have hmem2 := chebyshevGrid_mem_Icc 500 j₂
    have hang1 : Real.pi * x j₁ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [hmem1.1, Real.pi_pos], by nlinarith [hmem1.2, Real.pi_pos]⟩
    have hang2 : Real.pi * x j₂ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [hmem2.1, Real.pi_pos], by nlinarith [hmem2.2, Real.pi_pos]⟩
    have heq := Real.strictMonoOn_sin.injOn hang1 hang2 him
    have hpi := Real.pi_ne_zero
    have hx_eq : x j₁ = x j₂ := by field_simp at heq; exact heq
    exact hx_eq
  have hdim : Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
      (confluentInitEucl 500 1) (n + 1)) = n + 1 := by
    rw [confluentInitEucl_def]
    exact finrank_krylovSubspace_confluentKrylovOp_of_injective hz_inj (n := n) (ℓ := 1) (by omega)
  refine ⟨hz_inj, hdim, fun j ↦ ?_, fun j ↦
    fourierHermiteRealMatrix_scaled_confluentEvalMatrix_mulVec
      (confluentArnoldiH z n 1) x β j⟩
  have hmem := chebyshevGrid_mem_Icc 500 j
  exact ⟨hmem, scaled_deriv_fourierExtTargetFun hmem⟩

/-- **Example 4 (`m = 10n` equally spaced star-shaped DtN grid witness)**:
for `n ≥ 1` and `m = 10n` equally spaced angles `t_j = 2π j / m` along `dtnStarCurve`, all
boundary nodes `z_j = γ(t_j)` are pairwise distinct and lie in `dtnStarClosedDomain`, confluent
Arnoldi does not break down (`finrank = n + 1`), `dtnLogDirichlet` is harmonic on a neighborhood of
`dtnStarClosedDomain`, and `normalDeriv dtnLogDirichlet (ν_j) (z_j)` matches the closed-form
logarithmic normal derivative. -/
theorem dtnStar_equispaced_grid_witness {n : ℕ} (hn : 1 ≤ n) :
    let m := 10 * n
    let t : Fin m → ℝ := fun j ↦ 2 * Real.pi * (j : ℝ) / m
    let z : Fin m → ℂ := fun j ↦ dtnStarCurve (t j)
    let ν : Fin m → ℂ := fun j ↦ dtnStarNormal (t j)
    Function.Injective z ∧
      Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
        (confluentInitEucl m 1) (n + 1)) = n + 1 ∧
      InnerProductSpace.HarmonicOnNhd dtnLogDirichlet dtnStarClosedDomain ∧
      (∀ j : Fin m, z j ∈ dtnStarClosedDomain ∧ ‖ν j‖ = 1 ∧
        normalDeriv dtnLogDirichlet (ν j) (z j) =
          (ν j * (2 * Complex.log ((4 / 5 : ℂ) + z j) / ((4 / 5 : ℂ) + z j))).re) := by
  intro m t z ν
  have hz_inj : Function.Injective z := by
    intro j₁ j₂ h
    have hnorm : ‖z j₁‖ = ‖z j₂‖ := congr_arg norm h
    have hnorm_eq (j : Fin m) : ‖z j‖ = dtnStarRadius (t j) := by
      have hr_pos : 0 < dtnStarRadius (t j) :=
        lt_of_lt_of_le (by norm_num) (two_fifths_le_dtnStarRadius (t j))
      dsimp only [z]
      rw [dtnStarCurve_def, norm_mul, show Complex.I * (t j : ℂ) =
        ((t j : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
    rw [hnorm_eq j₁, hnorm_eq j₂] at hnorm
    have hr_ne : (dtnStarRadius (t j₁) : ℂ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 5)
        (two_fifths_le_dtnStarRadius (t j₁))).ne'
    have hexp_eq : Complex.exp ((ellipseGridAngle m j₁ : ℂ) * Complex.I) =
        Complex.exp ((ellipseGridAngle m j₂ : ℂ) * Complex.I) := by
      have h' : Complex.exp ((ellipseGridAngle m j₁ : ℂ) * Complex.I) * (dtnStarRadius (t j₁) : ℂ) =
          Complex.exp ((ellipseGridAngle m j₂ : ℂ) * Complex.I) * (dtnStarRadius (t j₁) : ℂ) := by
        have h1 : Complex.exp ((ellipseGridAngle m j₁ : ℂ) * Complex.I) *
            (dtnStarRadius (t j₁) : ℂ) = z j₁ := by
          simp only [z, dtnStarCurve_def, t, ellipseGridAngle_def, mul_comm Complex.I]
        have h2 : Complex.exp ((ellipseGridAngle m j₂ : ℂ) * Complex.I) *
            (dtnStarRadius (t j₂) : ℂ) = z j₂ := by
          simp only [z, dtnStarCurve_def, t, ellipseGridAngle_def, mul_comm Complex.I]
        rw [h1, hnorm, h2, h]
      exact mul_right_cancel₀ hr_ne h'
    exact injective_exp_ellipseGridAngle m hexp_eq
  have hdim : Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
      (confluentInitEucl m 1) (n + 1)) = n + 1 := by
    rw [confluentInitEucl_def]
    exact finrank_krylovSubspace_confluentKrylovOp_of_injective hz_inj (n := n) (ℓ := 1) (by omega)
  refine ⟨hz_inj, hdim, harmonicOnNhd_dtnLogDirichlet, fun j ↦ ?_⟩
  rw [dtnStarClosedDomain_def]
  exact ⟨⟨1, t j, ⟨zero_le_one, le_rfl⟩, by simp [z]⟩, norm_dtnStarNormal (t j),
    normalDeriv_dtnLogDirichlet (t j)⟩

end Papers.arxiv_2207_01852
