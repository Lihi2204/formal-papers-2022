module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim Saad, Gaurav Gupta, Shima Alizadeh,
   Danielle C. Maddix, "Guiding continuous operator learning through Physics-based boundary
   constraints", arXiv:2212.07477 (v2), https://arxiv.org/abs/2212.07477. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2212_07477.BoundaryOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BOON Discrete Kernel Matrices and Refinement Existence

Formalization of Section 3.2 (`thm:existence_operator`, `src/methods.tex:33-44`) and
Appendix C.1 (`src/appendix.tex:93-265`) of Saad, Gupta, Alizadeh, and Maddix,
*Guiding continuous operator learning through Physics-based boundary constraints*
(`arXiv:2212.07477v2`), proved under standard Lean axioms.

## Main declarations

- **Dirichlet kernel matrix refinement**: `dirichletStepLeft`, `dirichletStepRight`,
  `dirichletStep`, `dirichletLeftMat`, `dirichletRightMat`, `dirichletCorrectedKernel`,
  `lemma_dirichlet`, `dirichletRightMat_mulVec`, `dirichlet_yHat_zero`,
  `dirichletTwoEndpointKernel`, `dirichletTwoEndpoint_bdy`.
- **Neumann kernel matrix refinement**: `lemma_neumann_kernel_discretization`,
  `neumannLeftMat`, `neumannCorrectedKernel`, `lemma_neumann`, and
  `appendix_neumann_offdiag_sign_counterexample`.
- **Periodic kernel matrix refinement**: `periodicLeftMat`, `periodicCorrectedKernel`,
  `lemma_periodic`, `periodicCorrectedKernel_mulVec_eq_of_periodic`.
- **Refinement existence theorem**: `exists_refinedKernel`, `theorem_existence_operator`,
  `theorem_existence_operator_list`.

## Source correspondence

- Section 3.2 (`src/methods.tex:33-44`, Theorem 1).
- Appendix C.1 (`src/appendix.tex:93-265`, Lemmas 1–4 and proof of Theorem 1).

## Formalization notes

- In `arXiv:2212.07477v2` (proof of Lemma 3, `src/appendix.tex:209`), the prose summary of the
  off-diagonal row-0 entry of the Neumann-corrected kernel omits the leading minus sign; see
  `appendix_neumann_offdiag_sign_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07477

open Finset Matrix

/-! ### Helper Summation Lemmas -/

/-- Split a finite sum over `Fin N` into the value at `p` plus the sum over `univ.erase p`. -/
theorem sum_eq_add_erase {N : ℕ} (f : Fin N → ℝ) (p : Fin N) :
    ∑ k : Fin N, f k = f p + ∑ k ∈ Finset.univ.erase p, f k :=
  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ p)).symm

private theorem sum_ite_eq_single {N : ℕ} (p : Fin N) (f : Fin N → ℝ) :
    (∑ k : Fin N, (if k = p then (1 : ℝ) else 0) * f k) = f p := by
  simp [ite_mul, one_mul, zero_mul]

private theorem sum_two_ite {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (a b : ℝ) (f : Fin N → ℝ) :
    (∑ k : Fin N, (if k = p then a else if k = q then b else 0) * f k) =
      a * f p + b * f q := by
  rw [sum_eq_add_erase _ p]
  have h1 : (if p = p then a else if p = q then b else 0) * f p = a * f p := by simp
  have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  have h2 : (if q = p then a else if q = q then b else 0) * f q = b * f q := by simp [hpq.symm]
  have hrest : ∑ k ∈ (Finset.univ.erase p).erase q,
      (if k = p then a else if k = q then b else 0) * f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
  rw [h1, ← Finset.add_sum_erase (Finset.univ.erase p) _ hq, h2, hrest, add_zero]

private theorem mul_row_unit {N : ℕ} (L K : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N)
    (hrow : ∀ k, L i k = if k = i then 1 else 0) : (L * K) i j = K i j := by
  rw [Matrix.mul_apply]
  have hfn : (fun k ↦ L i k * K k j) = fun k ↦ (if k = i then (1 : ℝ) else 0) * K k j := by
    ext k; rw [hrow k]
  rw [hfn, sum_ite_eq_single]

private theorem mulVec_singleton_row {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (p : Fin N)
    (u₀ : Fin N → ℝ) (α₀ αt : ℝ) (hα : α₀ ≠ 0) (hu : u₀ p = α₀)
    (hrow : ∀ j, M p j = if j = p then αt / α₀ else 0) : (M *ᵥ u₀) p = αt := by
  rw [Matrix.mulVec, dotProduct]
  have hfn : (fun j ↦ M p j * u₀ j) =
      fun j ↦ (if j = p then (1 : ℝ) else 0) * (αt / α₀ * u₀ p) := by
    ext j; rw [hrow j]; split_ifs with hj <;> simp_all
  rw [hfn, sum_ite_eq_single, hu]; field_simp

/-! ### 1. Dirichlet Kernel Matrix Refinement -/

/-- Left diagonal matrix for single-index Dirichlet kernel refinement at index `p`. -/
def dirichletStepLeft {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p : Fin N) (β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ if i = p then β / K p p else 1

/-- Unfolding lemma for `dirichletStepLeft`. -/
theorem dirichletStepLeft_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p : Fin N) (β : ℝ) :
    dirichletStepLeft K p β = Matrix.diagonal fun i ↦ if i = p then β / K p p else 1 := by rfl

@[simp, grind =]
theorem dirichletStepLeft_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p i j : Fin N)
    (β : ℝ) :
    dirichletStepLeft K p β i j =
      if i = j then (if i = p then β / K p p else 1) else 0 := by
  simp [dirichletStepLeft_def, Matrix.diagonal_apply, eq_comm]

/-- Right unitriangular-type matrix for single-index Dirichlet kernel refinement at index `p`. -/
def dirichletStepRight {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p : Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = p then -(K p j / K p p) else 0

/-- Unfolding lemma for `dirichletStepRight`. -/
theorem dirichletStepRight_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p : Fin N) :
    dirichletStepRight K p =
      Matrix.of fun i j ↦ if i = j then 1 else if i = p then -(K p j / K p p) else 0 := by rfl

@[simp, grind =]
theorem dirichletStepRight_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p i j : Fin N) :
    dirichletStepRight K p i j =
      if i = j then 1 else if i = p then -(K p j / K p p) else 0 := by rfl

/-- Single-index Dirichlet kernel matrix refinement at pivot `p` with diagonal target `β`. -/
def dirichletStep {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p : Fin N) (β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := dirichletStepLeft K p β * K * dirichletStepRight K p

/-- Unfolding lemma for `dirichletStep`. -/
theorem dirichletStep_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p : Fin N) (β : ℝ) :
    dirichletStep K p β = dirichletStepLeft K p β * K * dirichletStepRight K p := by rfl

private theorem dirichletStep_mul_right_col {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (p i : Fin N) : (K * dirichletStepRight K p) i p = K i p := by
  rw [Matrix.mul_apply]
  have hfn : (fun k ↦ K i k * dirichletStepRight K p k p) =
      fun k ↦ (if k = p then 1 else 0) * K i k := by
    ext k; by_cases hkp : k = p <;> simp [hkp]
  rw [hfn, sum_ite_eq_single]

private theorem dirichletStep_mul_right_ne {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    {p j : Fin N} (hj : j ≠ p) (i : Fin N) :
    (K * dirichletStepRight K p) i j = K i j - (1 / K p p) * K i p * K p j := by
  rw [Matrix.mul_apply]
  have hfn : (fun k ↦ K i k * dirichletStepRight K p k j) =
      fun k ↦ (if k = j then (1 : ℝ) else if k = p then -(K p j / K p p) else 0) * K i k := by
    ext k; by_cases hkj : k = j
    · subst hkj; simp [mul_comm]
    · by_cases hkp : k = p
      · subst hkp; simp [hj.symm]; ring
      · simp [hkj, hkp]
  rw [hfn, sum_two_ite hj 1 (-(K p j / K p p))]; ring

private theorem dirichletStep_apply_left {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p : Fin N)
    (β : ℝ) (i j : Fin N) :
    dirichletStep K p β i j =
      (if i = p then β / K p p else 1) * (K * dirichletStepRight K p) i j := by
  rw [dirichletStep_def, Matrix.mul_assoc, Matrix.mul_apply]
  have hfn : (fun k ↦ dirichletStepLeft K p β i k * (K * dirichletStepRight K p) k j) =
      fun k ↦ (if k = i then (1 : ℝ) else 0) *
        ((if i = p then β / K p p else 1) * (K * dirichletStepRight K p) k j) := by
    ext k; by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Ne.symm hki]
  rw [hfn, sum_ite_eq_single]

/-- Diagonal entry `(p, p)` of `dirichletStep K p β` equals `β` when `K p p ≠ 0`. -/
theorem dirichletStep_self {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p : Fin N) (β : ℝ)
    (hKp : K p p ≠ 0) : dirichletStep K p β p p = β := by
  rw [dirichletStep_apply_left, dirichletStep_mul_right_col]; simp only [↓reduceIte]; field_simp

/-- Off-diagonal entries in row `p` of `dirichletStep K p β` vanish when `K p p ≠ 0`. -/
theorem dirichletStep_row_ne {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) {p j : Fin N}
    (hj : j ≠ p) (β : ℝ) (hKp : K p p ≠ 0) : dirichletStep K p β p j = 0 := by
  rw [dirichletStep_apply_left, dirichletStep_mul_right_ne K hj]; simp only [↓reduceIte]
  have hzero : K p j - 1 / K p p * K p p * K p j = 0 := by field_simp; ring
  rw [hzero, mul_zero]

/-- Entries in column `p` away from row `p` of `dirichletStep K p β` equal `K i p`. -/
theorem dirichletStep_ne_col {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) {p i : Fin N}
    (hi : i ≠ p) (β : ℝ) : dirichletStep K p β i p = K i p := by
  rw [dirichletStep_apply_left, dirichletStep_mul_right_col]; simp [hi]

/-- Interior entries `(i, j)` (`i ≠ p`, `j ≠ p`) of `dirichletStep K p β` undergo a rank-1 Schur
update. -/
theorem dirichletStep_ne_ne {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) {p i j : Fin N}
    (hi : i ≠ p) (hj : j ≠ p) (β : ℝ) :
    dirichletStep K p β i j = K i j - (1 / K p p) * K i p * K p j := by
  rw [dirichletStep_apply_left, dirichletStep_mul_right_ne K hj]; simp [hi]

/-- Single-index Dirichlet refinement enforces `αt` at index `p` when `u₀ p = α₀ ≠ 0`. -/
theorem dirichletStep_mulVec {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (p : Fin N)
    (u₀ : Fin N → ℝ) (α₀ αt : ℝ) (hKp : K p p ≠ 0) (hα : α₀ ≠ 0) (hu : u₀ p = α₀) :
    ((dirichletStep K p (αt / α₀)) *ᵥ u₀) p = αt := by
  refine mulVec_singleton_row _ p u₀ α₀ αt hα hu fun j ↦ ?_
  by_cases hjp : j = p
  · subst hjp; simp [dirichletStep_self K j (αt / α₀) hKp]
  · simp [hjp, dirichletStep_row_ne K hjp (αt / α₀) hKp]

/-- Left diagonal transformation matrix for Dirichlet kernel refinement at index `0`. -/
def dirichletLeftMat {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := dirichletStepLeft K 0 β

/-- Unfolding lemma for `dirichletLeftMat`. -/
theorem dirichletLeftMat_def {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) :
    dirichletLeftMat K β = dirichletStepLeft K 0 β := by rfl

@[simp, grind =]
theorem dirichletLeftMat_apply {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    (i j : Fin N) :
    dirichletLeftMat K β i j = if i = j then (if i = 0 then β / K 0 0 else 1) else 0 := by
  rw [dirichletLeftMat_def, dirichletStepLeft_apply]

/-- Right transformation matrix for Dirichlet kernel refinement at index `0`. -/
def dirichletRightMat {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := dirichletStepRight K 0

/-- Unfolding lemma for `dirichletRightMat`. -/
theorem dirichletRightMat_def {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) :
    dirichletRightMat K = dirichletStepRight K 0 := by rfl

@[simp, grind =]
theorem dirichletRightMat_apply {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    dirichletRightMat K i j = if i = j then 1 else if i = 0 then -(K 0 j / K 0 0) else 0 := by
  rw [dirichletRightMat_def, dirichletStepRight_apply]

/-- Dirichlet-corrected kernel matrix `dirichletLeftMat K β * K * dirichletRightMat K`. -/
def dirichletCorrectedKernel {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := dirichletLeftMat K β * K * dirichletRightMat K

/-- Unfolding lemma for `dirichletCorrectedKernel`. -/
theorem dirichletCorrectedKernel_def {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) :
    dirichletCorrectedKernel K β = dirichletLeftMat K β * K * dirichletRightMat K := by rfl

/-- Entry `(0, 0)` of `dirichletCorrectedKernel K β` equals `β` when `K 0 0 ≠ 0`. -/
theorem dirichletCorrectedKernel_zero_zero {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) (hK : K 0 0 ≠ 0) : dirichletCorrectedKernel K β 0 0 = β :=
  dirichletStep_self K 0 β hK

/-- Row-0 off-diagonal entries of `dirichletCorrectedKernel K β` vanish when `K 0 0 ≠ 0`. -/
theorem dirichletCorrectedKernel_zero_ne {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) (hK : K 0 0 ≠ 0) {j : Fin N} (hj : j ≠ 0) :
    dirichletCorrectedKernel K β 0 j = 0 := dirichletStep_row_ne K hj β hK

/-- Column-0 off-diagonal entries of `dirichletCorrectedKernel K β` equal `K i 0`. -/
theorem dirichletCorrectedKernel_ne_zero {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) {i : Fin N} (hi : i ≠ 0) : dirichletCorrectedKernel K β i 0 = K i 0 :=
  dirichletStep_ne_col K hi β

/-- Interior entries `(i, j)` (`i ≠ 0`, `j ≠ 0`) of `dirichletCorrectedKernel K β` equal
`K i j - (1 / K 0 0) * K i 0 * K 0 j`. -/
theorem dirichletCorrectedKernel_ne_ne {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) {i j : Fin N} (hi : i ≠ 0) (hj : j ≠ 0) :
    dirichletCorrectedKernel K β i j = K i j - (1 / K 0 0) * K i 0 * K 0 j :=
  dirichletStep_ne_ne K hi hj β

/-- Applying `dirichletCorrectedKernel K (αt / α₀)` to `u₀` with `u₀ 0 = α₀ ≠ 0` gives `αt`
at index `0`. -/
theorem lemma_dirichlet {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ)
    (α₀ αt : ℝ) (hK : K 0 0 ≠ 0) (hα : α₀ ≠ 0) (hu : u₀ 0 = α₀) :
    ((dirichletCorrectedKernel K (αt / α₀)) *ᵥ u₀) 0 = αt :=
  dirichletStep_mulVec K 0 u₀ α₀ αt hK hα hu

/-- Evaluating `K *ᵥ e₀` at index `0` recovers `K 0 0`. -/
theorem mulVec_single_zero {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) :
    (K *ᵥ Pi.single 0 (1 : ℝ)) 0 = K 0 0 := by
  rw [Matrix.mulVec, dotProduct]
  have hfn : (fun k : Fin N ↦ K 0 k * (Pi.single 0 (1 : ℝ) : Fin N → ℝ) k) =
      fun k ↦ (if k = 0 then (1 : ℝ) else 0) * K 0 k := by
    ext k; by_cases hk : k = 0 <;> simp [hk]
  rw [hfn, sum_ite_eq_single]

/-- Action of `dirichletRightMat K` on `u₀` expressed via `(K *ᵥ u₀) 0` and `K 0 0`. -/
theorem dirichletRightMat_mulVec {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) (hK : K 0 0 ≠ 0) :
    (dirichletRightMat K) *ᵥ u₀ =
      fun i ↦ if i = 0 then 2 * u₀ 0 - (K *ᵥ u₀) 0 / K 0 0 else u₀ i := by
  ext i; rw [Matrix.mulVec, dotProduct]
  by_cases hi : i = 0
  · subst hi; rw [sum_eq_add_erase _ 0]; simp only [dirichletRightMat_apply, ↓reduceIte, one_mul]
    have hku : (K *ᵥ u₀) 0 = K 0 0 * u₀ 0 + ∑ j ∈ Finset.univ.erase 0, K 0 j * u₀ j := by
      rw [Matrix.mulVec, dotProduct, sum_eq_add_erase _ 0]
    have hsum : (∑ j ∈ Finset.univ.erase 0,
        (if (0 : Fin N) = j then 1 else -(K 0 j / K 0 0)) * u₀ j) =
        -(∑ j ∈ Finset.univ.erase 0, K 0 j * u₀ j) / K 0 0 := by
      rw [div_eq_mul_inv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Ne.symm (Finset.mem_erase.mp hj).1]; ring
    rw [hsum, hku]; field_simp; ring
  · simp only [hi, ↓reduceIte]
    have hfn : (fun j ↦ dirichletRightMat K i j * u₀ j) =
        fun j ↦ (if j = i then (1 : ℝ) else 0) * u₀ j := by
      ext j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hi, Ne.symm hij]
    rw [hfn, sum_ite_eq_single]

/-- Cancellation identity `(K *ᵥ (dirichletRightMat K *ᵥ u₀)) 0 = K 0 0 * u₀ 0`. -/
theorem dirichlet_yHat_zero {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) (hK : K 0 0 ≠ 0) :
    (K *ᵥ ((dirichletRightMat K) *ᵥ u₀)) 0 = K 0 0 * u₀ 0 := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, sum_eq_add_erase _ 0, dirichletRightMat_def]
  have h00 : (K * dirichletStepRight K 0) 0 0 = K 0 0 := dirichletStep_mul_right_col K 0 0
  have hzero : ∑ j ∈ Finset.univ.erase 0, (K * dirichletStepRight K 0) 0 j * u₀ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [dirichletStep_mul_right_ne K (Finset.mem_erase.mp hj).1 0]
    have hcancel : K 0 j - 1 / K 0 0 * K 0 0 * K 0 j = 0 := by field_simp; ring
    rw [hcancel, zero_mul]
  rw [h00, hzero, add_zero]

/-- Two-endpoint Dirichlet kernel refinement enforcing both `0` and `N - 1` for `2 ≤ N`. -/
def dirichletTwoEndpointKernel {N : ℕ} [NeZero N] (_hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (βLeft βRight : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  dirichletStep (dirichletStep K 0 βLeft) ⟨N - 1, by omega⟩ βRight

/-- Unfolding lemma for `dirichletTwoEndpointKernel`. -/
theorem dirichletTwoEndpointKernel_def {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (βLeft βRight : ℝ) :
    dirichletTwoEndpointKernel hN K βLeft βRight =
      dirichletStep (dirichletStep K 0 βLeft) ⟨N - 1, by omega⟩ βRight := by rfl

private theorem zero_ne_lastIdx {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (0 : Fin N) ≠ ⟨N - 1, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

private theorem dirichletTwoEndpoint_schur_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (βLeft : ℝ) (hK0 : K 0 0 ≠ 0)
    (hDet : K 0 0 * K ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ -
      K 0 ⟨N - 1, by omega⟩ * K ⟨N - 1, by omega⟩ 0 ≠ 0) :
    dirichletStep K 0 βLeft ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ ≠ 0 := by
  have hLast : (⟨N - 1, by omega⟩ : Fin N) ≠ 0 := (zero_ne_lastIdx hN).symm
  rw [dirichletStep_ne_ne K hLast hLast βLeft]
  intro hEq; apply hDet; have h1 := sub_eq_zero.mp hEq
  calc K 0 0 * K ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ -
        K 0 ⟨N - 1, by omega⟩ * K ⟨N - 1, by omega⟩ 0
      = K 0 0 * (1 / K 0 0 * K ⟨N - 1, by omega⟩ 0 * K 0 ⟨N - 1, by omega⟩) -
          K 0 ⟨N - 1, by omega⟩ * K ⟨N - 1, by omega⟩ 0 := by rw [h1]
    _ = 0 := by field_simp; ring

/-- Row `0` of `dirichletTwoEndpointKernel` has `(0, 0)` entry `βLeft` and `(0, j) = 0` for
`j ≠ 0`. -/
theorem dirichletTwoEndpointKernel_row_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (βLeft βRight : ℝ) (hK0 : K 0 0 ≠ 0) (j : Fin N) :
    dirichletTwoEndpointKernel hN K βLeft βRight 0 j = if j = 0 then βLeft else 0 := by
  have h0Last : (0 : Fin N) ≠ ⟨N - 1, by omega⟩ := zero_ne_lastIdx hN
  rw [dirichletTwoEndpointKernel_def]
  by_cases hjLast : j = ⟨N - 1, by omega⟩
  · subst hjLast; rw [dirichletStep_ne_col _ h0Last, dirichletStep_row_ne K h0Last.symm _ hK0]
    simp [h0Last.symm]
  · rw [dirichletStep_ne_ne _ h0Last hjLast,
      dirichletStep_row_ne K h0Last.symm βLeft hK0, mul_zero, zero_mul, sub_zero]
    by_cases hj0 : j = 0
    · subst hj0; simp [dirichletStep_self K 0 βLeft hK0]
    · simp [hj0, dirichletStep_row_ne K hj0 βLeft hK0]

/-- Row `N - 1` of `dirichletTwoEndpointKernel` has diagonal `βRight` and off-diagonals `0`. -/
theorem dirichletTwoEndpointKernel_row_last {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (βLeft βRight : ℝ) (hK0 : K 0 0 ≠ 0)
    (hDet : K 0 0 * K ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ -
      K 0 ⟨N - 1, by omega⟩ * K ⟨N - 1, by omega⟩ 0 ≠ 0) (j : Fin N) :
    dirichletTwoEndpointKernel hN K βLeft βRight ⟨N - 1, by omega⟩ j =
      if j = ⟨N - 1, by omega⟩ then βRight else 0 := by
  have hS := dirichletTwoEndpoint_schur_ne_zero hN K βLeft hK0 hDet
  rw [dirichletTwoEndpointKernel_def]
  by_cases hjLast : j = ⟨N - 1, by omega⟩
  · subst hjLast; simp [dirichletStep_self _ _ βRight hS]
  · simp [hjLast, dirichletStep_row_ne _ hjLast βRight hS]

/-- Simultaneous two-endpoint Dirichlet boundary enforcement at both `0` and `N - 1`. -/
theorem dirichletTwoEndpoint_bdy {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ)
    (α₀Left α₀Right αLeft αRight : ℝ) (hK0 : K 0 0 ≠ 0)
    (hDet : K 0 0 * K ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ -
      K 0 ⟨N - 1, by omega⟩ * K ⟨N - 1, by omega⟩ 0 ≠ 0)
    (hαL : α₀Left ≠ 0) (hαR : α₀Right ≠ 0)
    (huL : u₀ 0 = α₀Left) (huR : u₀ ⟨N - 1, by omega⟩ = α₀Right) :
    ((dirichletTwoEndpointKernel hN K (αLeft / α₀Left) (αRight / α₀Right)) *ᵥ u₀) 0 = αLeft ∧
      ((dirichletTwoEndpointKernel hN K (αLeft / α₀Left) (αRight / α₀Right)) *ᵥ u₀)
        ⟨N - 1, by omega⟩ = αRight :=
  ⟨mulVec_singleton_row _ 0 u₀ α₀Left αLeft hαL huL
      (dirichletTwoEndpointKernel_row_zero hN K _ _ hK0),
    mulVec_singleton_row _ ⟨N - 1, by omega⟩ u₀ α₀Right αRight hαR huR
      (dirichletTwoEndpointKernel_row_last hN K _ _ hK0 hDet)⟩

/-! ### 2. Neumann Kernel Condition and Matrix Refinement -/

private theorem neumann_weighted_row_cancel {N : ℕ} [NeZero N] (c : Fin N → ℝ) (hc0 : c 0 ≠ 0)
    (f : Fin N → ℝ) :
    c 0 * -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * f k) +
      ∑ k ∈ Finset.univ.erase 0, c k * f k = 0 := by
  have hsum : c 0 * -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * f k) =
      -(∑ k ∈ Finset.univ.erase 0, c k * f k) := by
    rw [mul_neg, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp
  rw [hsum, neg_add_cancel]

/-- Sufficient entrywise conditions on `K` ensuring `discreteNeumannOp c (K *ᵥ u₀) = αN`. -/
theorem lemma_neumann_kernel_discretization {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (c u₀ : Fin N → ℝ) (αN : ℝ)
    (hc0 : c 0 ≠ 0) (hu0 : u₀ 0 ≠ 0)
    (hK0 : K 0 0 = -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * K k 0) + αN / (c 0 * u₀ 0))
    (hKj : ∀ j ≠ 0, K 0 j = -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * K k j)) :
    discreteNeumannOp c (K *ᵥ u₀) = αN := by
  rw [discreteNeumannOp_apply]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ j : Fin N, (∑ k : Fin N, c k * (K k j * u₀ j)) =
      (c 0 * K 0 j + ∑ k ∈ Finset.univ.erase 0, c k * K k j) * u₀ j := fun j ↦ by
    simp_rw [← mul_assoc]; rw [sum_eq_add_erase (fun k ↦ c k * K k j * u₀ j) 0, ← Finset.sum_mul]
    ring
  simp_rw [hcol]; rw [sum_eq_add_erase _ 0]
  have h0 : (c 0 * K 0 0 + ∑ k ∈ Finset.univ.erase 0, c k * K k 0) * u₀ 0 = αN := by
    rw [hK0, mul_add]
    have hsplit : c 0 * -(∑ k ∈ Finset.univ.erase 0, c k / c 0 * K k 0) +
        c 0 * (αN / (c 0 * u₀ 0)) + ∑ k ∈ Finset.univ.erase 0, c k * K k 0 =
        (c 0 * -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * K k 0) +
          ∑ k ∈ Finset.univ.erase 0, c k * K k 0) + c 0 * (αN / (c 0 * u₀ 0)) := by ring
    rw [hsplit, neumann_weighted_row_cancel c hc0 (fun k ↦ K k 0), zero_add]; field_simp
  have hrest : ∑ j ∈ Finset.univ.erase 0,
      (c 0 * K 0 j + ∑ k ∈ Finset.univ.erase 0, c k * K k j) * u₀ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hKj j (Finset.mem_erase.mp hj).1, neumann_weighted_row_cancel c hc0 (fun k ↦ K k j),
      zero_mul]
  rw [h0, hrest, add_zero]

/-- Left transformation matrix for Neumann kernel refinement with scaling `β` and weights `c`. -/
def neumannLeftMat {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    (c : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then β / K 0 0 else -(c j / c 0)) else if i = j then 1 else 0

/-- Unfolding lemma for `neumannLeftMat`. -/
theorem neumannLeftMat_def {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    (c : Fin N → ℝ) :
    neumannLeftMat K β c = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then β / K 0 0 else -(c j / c 0)) else if i = j then 1 else 0 := by
  rfl

@[simp, grind =]
theorem neumannLeftMat_apply {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    (c : Fin N → ℝ) (i j : Fin N) :
    neumannLeftMat K β c i j =
      if i = 0 then (if j = 0 then β / K 0 0 else -(c j / c 0)) else if i = j then 1 else 0 := by
  rfl

/-- Neumann-corrected kernel matrix `neumannLeftMat K β c * K * dirichletRightMat K`. -/
def neumannCorrectedKernel {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (c : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  neumannLeftMat K β c * K * dirichletRightMat K

/-- Unfolding lemma for `neumannCorrectedKernel`. -/
theorem neumannCorrectedKernel_def {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (c : Fin N → ℝ) :
    neumannCorrectedKernel K β c = neumannLeftMat K β c * K * dirichletRightMat K := by rfl

private theorem neumannCorrectedKernel_row_zero_mul {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (c : Fin N → ℝ) (s : Fin N) :
    (neumannLeftMat K β c * K) 0 s =
      (β / K 0 0) * K 0 s - (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * K k s := by
  rw [Matrix.mul_apply, sum_eq_add_erase _ 0]; simp only [neumannLeftMat_apply, ↓reduceIte]
  rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [(Finset.mem_erase.mp hk).1]; ring

/-- Entry `(0, 0)` of `neumannCorrectedKernel K β c` equals
`β - (1 / c 0) * ∑ k ∈ univ.erase 0, c k * K k 0`. -/
theorem neumannCorrectedKernel_zero_zero {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) (c : Fin N → ℝ) (hK : K 0 0 ≠ 0) :
    neumannCorrectedKernel K β c 0 0 =
      β - (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * K k 0 := by
  rw [neumannCorrectedKernel_def, Matrix.mul_apply]
  have hfn : (fun k ↦ (neumannLeftMat K β c * K) 0 k * dirichletRightMat K k 0) =
      fun k ↦ (if k = 0 then (1 : ℝ) else 0) * (neumannLeftMat K β c * K) 0 k := by
    ext k; by_cases hk0 : k = 0 <;> simp [hk0]
  rw [hfn, sum_ite_eq_single, neumannCorrectedKernel_row_zero_mul]
  have h0 : (β / K 0 0) * K 0 0 = β := by field_simp
  rw [h0]

/-- Entry `(0, j)` (`j ≠ 0`) of `neumannCorrectedKernel K β c` equals
`-(1 / c 0) * ∑ k ∈ univ.erase 0, c k * (K k j - (1 / K 0 0) * K k 0 * K 0 j)`. -/
theorem neumannCorrectedKernel_zero_ne {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) (c : Fin N → ℝ) (hK : K 0 0 ≠ 0) {j : Fin N} (hj : j ≠ 0) :
    neumannCorrectedKernel K β c 0 j =
      -(1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * (K k j - (1 / K 0 0) * K k 0 * K 0 j) := by
  rw [neumannCorrectedKernel_def, Matrix.mul_apply]
  have hfn : (fun k ↦ (neumannLeftMat K β c * K) 0 k * dirichletRightMat K k j) =
      fun k ↦ (if k = j then (1 : ℝ) else if k = 0 then -(K 0 j / K 0 0) else 0) *
        (neumannLeftMat K β c * K) 0 k := by
    ext k; by_cases hkj : k = j
    · subst hkj; simp [mul_comm]
    · by_cases hk0 : k = 0
      · subst hk0; simp [hj.symm]; ring
      · simp [hkj, hk0]
  rw [hfn, sum_two_ite hj 1 (-(K 0 j / K 0 0)), neumannCorrectedKernel_row_zero_mul,
    neumannCorrectedKernel_row_zero_mul]
  have h00 : (β / K 0 0) * K 0 0 = β := by field_simp
  have hsplit : ∑ k ∈ Finset.univ.erase 0, c k * (K k j - (1 / K 0 0) * K k 0 * K 0 j) =
      (∑ k ∈ Finset.univ.erase 0, c k * K k j) -
        (K 0 j / K 0 0) * (∑ k ∈ Finset.univ.erase 0, c k * K k 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h00, hsplit]; ring

/-- Column-0 off-diagonal entries (`i ≠ 0`) of `neumannCorrectedKernel K β c` equal `K i 0`. -/
theorem neumannCorrectedKernel_ne_zero {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) (c : Fin N → ℝ) {i : Fin N} (hi : i ≠ 0) :
    neumannCorrectedKernel K β c i 0 = K i 0 := by
  rw [neumannCorrectedKernel_def, Matrix.mul_assoc, dirichletRightMat_def,
    mul_row_unit (neumannLeftMat K β c) (K * dirichletStepRight K 0) i 0]
  · exact dirichletStep_mul_right_col K 0 i
  · intro k; simp [neumannLeftMat_apply, hi, eq_comm]

/-- Interior entries `(i, j)` (`i ≠ 0`, `j ≠ 0`) of `neumannCorrectedKernel K β c` equal
`K i j - (1 / K 0 0) * K i 0 * K 0 j`. -/
theorem neumannCorrectedKernel_ne_ne {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ)
    (β : ℝ) (c : Fin N → ℝ) {i j : Fin N} (hi : i ≠ 0) (hj : j ≠ 0) :
    neumannCorrectedKernel K β c i j = K i j - (1 / K 0 0) * K i 0 * K 0 j := by
  rw [neumannCorrectedKernel_def, Matrix.mul_assoc, dirichletRightMat_def,
    mul_row_unit (neumannLeftMat K β c) (K * dirichletStepRight K 0) i j]
  · exact dirichletStep_mul_right_ne K hj i
  · intro k; simp [neumannLeftMat_apply, hi, eq_comm]

/-- `neumannCorrectedKernel K β c` with `β = αN / (c 0 * u₀ 0)` satisfies the sufficient
discretization conditions and `discreteNeumannOp c (K_bdy *ᵥ u₀) = αN`. -/
theorem lemma_neumann {N : ℕ} [NeZero N] (K : Matrix (Fin N) (Fin N) ℝ) (c u₀ : Fin N → ℝ)
    (αN β : ℝ) (hK : K 0 0 ≠ 0) (hc0 : c 0 ≠ 0) (hu0 : u₀ 0 ≠ 0)
    (hβ : β = αN / (c 0 * u₀ 0)) :
    (neumannCorrectedKernel K β c 0 0 =
      -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * neumannCorrectedKernel K β c k 0) +
        αN / (c 0 * u₀ 0)) ∧
    (∀ j ≠ 0, neumannCorrectedKernel K β c 0 j =
      -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * neumannCorrectedKernel K β c k j)) ∧
    discreteNeumannOp c ((neumannCorrectedKernel K β c) *ᵥ u₀) = αN := by
  have h0 : neumannCorrectedKernel K β c 0 0 =
      -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * neumannCorrectedKernel K β c k 0) +
        αN / (c 0 * u₀ 0) := by
    rw [neumannCorrectedKernel_zero_zero K β c hK]
    have hsum : (∑ k ∈ Finset.univ.erase 0, (c k / c 0) * neumannCorrectedKernel K β c k 0) =
        (1 / c 0) * ∑ k ∈ Finset.univ.erase 0, c k * K k 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [neumannCorrectedKernel_ne_zero K β c (Finset.mem_erase.mp hk).1]; ring
    rw [hsum, hβ]; ring
  have hj : ∀ j ≠ 0, neumannCorrectedKernel K β c 0 j =
      -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * neumannCorrectedKernel K β c k j) := by
    intro j hj0
    rw [neumannCorrectedKernel_zero_ne K β c hK hj0, neg_mul, ← neg_eq_iff_eq_neg, neg_neg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [neumannCorrectedKernel_ne_ne K β c (Finset.mem_erase.mp hk).1 hj0]; ring
  exact ⟨h0, hj,
    lemma_neumann_kernel_discretization (neumannCorrectedKernel K β c) c u₀ αN hc0 hu0 h0 hj⟩

/-- Counterexample showing that the unsigned sum `∑ k > 0, (c_k / c_0) (K_bdy)_{k,j}` disagrees
with `(K_bdy)_{0,j} = -∑ k > 0, (c_k / c_0) (K_bdy)_{k,j}` on a `2 × 2` matrix with nonzero `(1, 0)`
and `(1, 1)` entries. -/
theorem appendix_neumann_offdiag_sign_counterexample :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
    let c : Fin 2 → ℝ := ![1, 1]
    let K_bdy := neumannCorrectedKernel K 1 c
    K_bdy 0 1 = -1 ∧ K_bdy 0 1 ≠ 0 ∧
    ∑ k ∈ Finset.univ.erase 0, (c k / c 0) * K_bdy k 1 = 1 ∧
    K_bdy 0 1 ≠ ∑ k ∈ Finset.univ.erase 0, (c k / c 0) * K_bdy k 1 ∧
    K_bdy 0 1 = -(∑ k ∈ Finset.univ.erase 0, (c k / c 0) * K_bdy k 1) := by
  intro K c K_bdy
  have hK0 : K 0 0 ≠ 0 := by norm_num [K]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hK01 : K_bdy 0 1 = -1 := by
    rw [show K_bdy = neumannCorrectedKernel K 1 c from rfl,
      neumannCorrectedKernel_zero_ne K 1 c hK0 h10, herase, Finset.sum_singleton]
    norm_num [K, c]
  have hsum : ∑ k ∈ Finset.univ.erase 0, (c k / c 0) * K_bdy k 1 = 1 := by
    rw [herase, Finset.sum_singleton, show K_bdy = neumannCorrectedKernel K 1 c from rfl,
      neumannCorrectedKernel_ne_ne K 1 c h10 h10]
    norm_num [K, c]
  exact ⟨hK01, by rw [hK01]; norm_num, hsum, by rw [hK01, hsum]; norm_num, by rw [hK01, hsum]⟩

/-! ### 3. Periodic Kernel Matrix Refinement -/

/-- Left weighted-averaging matrix for periodic kernel refinement on a grid of size `N`. -/
def periodicLeftMat (N : ℕ) (α β : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∨ i.val = N - 1 then
      (if j.val = 0 then α else 0) + (if j.val = N - 1 then β else 0)
    else if j = i then 1 else 0

/-- Unfolding lemma for `periodicLeftMat`. -/
theorem periodicLeftMat_def (N : ℕ) (α β : ℝ) :
    periodicLeftMat N α β = Matrix.of fun i j ↦
      if i.val = 0 ∨ i.val = N - 1 then
        (if j.val = 0 then α else 0) + (if j.val = N - 1 then β else 0)
      else if j = i then 1 else 0 := by rfl

@[simp, grind =]
theorem periodicLeftMat_apply {N : ℕ} (α β : ℝ) (i j : Fin N) :
    periodicLeftMat N α β i j =
      if i.val = 0 ∨ i.val = N - 1 then
        (if j.val = 0 then α else 0) + (if j.val = N - 1 then β else 0)
      else if j = i then 1 else 0 := by rfl

/-- Periodic-corrected kernel matrix `periodicLeftMat N α β * K`. -/
def periodicCorrectedKernel {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := periodicLeftMat N α β * K

/-- Unfolding lemma for `periodicCorrectedKernel`. -/
theorem periodicCorrectedKernel_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) :
    periodicCorrectedKernel K α β = periodicLeftMat N α β * K := by rfl

private theorem periodicCorrectedKernel_bdy_row {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) (i j : Fin N)
    (hi : i = 0 ∨ i = ⟨N - 1, by omega⟩) :
    periodicCorrectedKernel K α β i j = α * K 0 j + β * K ⟨N - 1, by omega⟩ j := by
  rw [periodicCorrectedKernel_def, Matrix.mul_apply]
  have h0Last : (0 : Fin N) ≠ ⟨N - 1, by omega⟩ := zero_ne_lastIdx hN
  have hival : i.val = 0 ∨ i.val = N - 1 := by rcases hi with rfl | rfl <;> simp
  have hfn : (fun k ↦ periodicLeftMat N α β i k * K k j) =
      fun k ↦ (if k = 0 then α else if k = ⟨N - 1, by omega⟩ then β else 0) * K k j := by
    ext k; rw [periodicLeftMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd hival h]
    by_cases hk0 : k = 0
    · subst hk0; simp [show (0 : ℕ) ≠ N - 1 by omega]
    · have hkv0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      by_cases hkL : k = ⟨N - 1, by omega⟩
      · subst hkL; simp [hkv0]
      · have hkvL : k.val ≠ N - 1 := fun h ↦ hkL (Fin.ext h)
        simp [hk0, hkL, hkv0, hkvL]
  rw [hfn, sum_two_ite h0Last α β]

/-- Row `0` of `periodicCorrectedKernel K α β` equals `α * K 0 j + β * K ⟨N - 1, _⟩ j`. -/
theorem periodicCorrectedKernel_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) (j : Fin N) :
    periodicCorrectedKernel K α β 0 j = α * K 0 j + β * K ⟨N - 1, by omega⟩ j :=
  periodicCorrectedKernel_bdy_row hN K α β 0 j (Or.inl rfl)

/-- Row `N - 1` of `periodicCorrectedKernel K α β` equals
`α * K 0 j + β * K ⟨N - 1, _⟩ j`. -/
theorem periodicCorrectedKernel_last {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) (j : Fin N) :
    periodicCorrectedKernel K α β ⟨N - 1, by omega⟩ j =
      α * K 0 j + β * K ⟨N - 1, by omega⟩ j :=
  periodicCorrectedKernel_bdy_row hN K α β ⟨N - 1, by omega⟩ j (Or.inr rfl)

/-- Interior rows (`i ≠ 0` and `i ≠ N - 1`) of `periodicCorrectedKernel K α β` equal `K i j`. -/
theorem periodicCorrectedKernel_interior {N : ℕ} [NeZero N]
    (K : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) {i : Fin N}
    (hi0 : i ≠ 0) (hiLast : i ≠ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) (j : Fin N) :
    periodicCorrectedKernel K α β i j = K i j := by
  rw [periodicCorrectedKernel_def]; refine mul_row_unit _ K i j fun k ↦ ?_
  have hival : ¬ (i.val = 0 ∨ i.val = N - 1) := by
    rintro (h | h) <;> [exact hi0 (Fin.ext h); exact hiLast (Fin.ext h)]
  rw [periodicLeftMat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hival]

/-- Applying `periodicCorrectedKernel K α β` to any `u₀` yields equal endpoint values. -/
theorem lemma_periodic {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) (u₀ : Fin N → ℝ) :
    ((periodicCorrectedKernel K α β) *ᵥ u₀) 0 =
      ((periodicCorrectedKernel K α β) *ᵥ u₀) ⟨N - 1, by omega⟩ := by
  simp_rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [periodicCorrectedKernel_zero hN K α β j, periodicCorrectedKernel_last hN K α β j]

/-- When `α + β = 1` and `K *ᵥ u₀` is already periodic at the endpoints,
`periodicCorrectedKernel K α β *ᵥ u₀ = K *ᵥ u₀`. -/
theorem periodicCorrectedKernel_mulVec_eq_of_periodic {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (K : Matrix (Fin N) (Fin N) ℝ) (α β : ℝ) (hsum : α + β = 1) (u₀ : Fin N → ℝ)
    (hper : (K *ᵥ u₀) 0 = (K *ᵥ u₀) ⟨N - 1, by omega⟩) :
    (periodicCorrectedKernel K α β) *ᵥ u₀ = K *ᵥ u₀ := by
  ext i; by_cases hi0 : i = 0
  · subst hi0; rw [Matrix.mulVec, dotProduct]
    simp_rw [periodicCorrectedKernel_zero hN K α β, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    change α * (K *ᵥ u₀) 0 + β * (K *ᵥ u₀) ⟨N - 1, by omega⟩ = (K *ᵥ u₀) 0
    rw [← hper, ← add_mul, hsum, one_mul]
  · by_cases hiLast : i = ⟨N - 1, by omega⟩
    · rw [hiLast, ← lemma_periodic hN K α β u₀, Matrix.mulVec, dotProduct]
      simp_rw [periodicCorrectedKernel_zero hN K α β, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      change α * (K *ᵥ u₀) 0 + β * (K *ᵥ u₀) ⟨N - 1, by omega⟩ = (K *ᵥ u₀) ⟨N - 1, by omega⟩
      rw [hper, ← add_mul, hsum, one_mul]
    · rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [periodicCorrectedKernel_interior K α β hi0 hiLast j]

/-! ### 4. Refinement Existence Theorem -/

/-- Existence of a refined kernel matrix `K_bdy` enforcing `bc.linearBCOp (K_bdy *ᵥ u₀) =
bc.target` across all admissible inputs `u₀`. -/
theorem exists_refinedKernel {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K : Matrix (Fin N) (Fin N) ℝ)
    (hK : bc.AdmissibleKernel K) :
    ∃ K_bdy : Matrix (Fin N) (Fin N) ℝ,
      ∀ u₀ : Fin N → ℝ, bc.AdmissibleInput u₀ → bc.linearBCOp (K_bdy *ᵥ u₀) = bc.target := by
  cases bc with
  | dirichlet α₀ αt =>
    rw [DiscreteBoundaryCondition.admissibleKernel_def] at hK
    refine ⟨dirichletCorrectedKernel K (αt / α₀), fun u₀ hu₀ ↦ ?_⟩
    rw [DiscreteBoundaryCondition.admissibleInput_def] at hu₀
    rw [DiscreteBoundaryCondition.linearBCOp_apply, DiscreteBoundaryCondition.target_def]
    exact lemma_dirichlet K u₀ α₀ αt hK.1 hK.2 hu₀
  | neumann α₀ αN c =>
    rw [DiscreteBoundaryCondition.admissibleKernel_def] at hK
    refine ⟨neumannCorrectedKernel K (αN / (c 0 * α₀)) c, fun u₀ hu₀ ↦ ?_⟩
    rw [DiscreteBoundaryCondition.admissibleInput_def] at hu₀
    have hu0_ne : u₀ 0 ≠ 0 := by rw [hu₀]; exact hK.2.1
    have hβ : αN / (c 0 * α₀) = αN / (c 0 * u₀ 0) := by rw [hu₀]
    rw [DiscreteBoundaryCondition.linearBCOp_apply, DiscreteBoundaryCondition.target_def]
    exact (lemma_neumann K c u₀ αN (αN / (c 0 * α₀)) hK.1 hK.2.2 hu0_ne hβ).2.2
  | periodic α β =>
    rw [DiscreteBoundaryCondition.admissibleKernel_def] at hK
    refine ⟨periodicCorrectedKernel K α β, fun u₀ _ ↦ ?_⟩
    rw [DiscreteBoundaryCondition.linearBCOp_apply, DiscreteBoundaryCondition.target_def,
      sub_eq_zero]
    exact lemma_periodic hK K α β u₀

/-- Refinement existence theorem: for every `DiscreteBoundaryCondition` and admissible kernel `K`,
there exists a corrected kernel matrix `K_bdy` achieving zero discrete boundary error
`discreteBoundaryError bc.linearBCOp P D (K_bdy *ᵥ ·) = 0` (hence `< ε` for every `ε > 0`) and
`discreteBdyError = 0` over any finite evaluation dataset `D` whose ground-truth operator `P`
satisfies `bc.linearBCOp (P a) = bc.target`. -/
theorem theorem_existence_operator {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K : Matrix (Fin N) (Fin N) ℝ)
    (hK : bc.AdmissibleKernel K) {m : ℕ}
    (P : (Fin N → ℝ) → (Fin N → ℝ)) (D : Fin m → (Fin N → ℝ) × (Fin N → ℝ))
    (hP : ∀ k : Fin m, bc.linearBCOp (P (D k).1) = bc.target)
    (hdata : ∀ k : Fin m, bc.AdmissibleInput (D k).1) :
    ∃ K_bdy : Matrix (Fin N) (Fin N) ℝ,
      discreteBoundaryError bc.linearBCOp P D (K_bdy *ᵥ ·) = 0 ∧
      (∀ ε : ℝ, 0 < ε → discreteBoundaryError bc.linearBCOp P D (K_bdy *ᵥ ·) < ε) ∧
      discreteBdyError bc (K_bdy *ᵥ ·) (List.ofFn fun k ↦ (D k).1) = 0 := by
  obtain ⟨K_bdy, hK_bdy⟩ := exists_refinedKernel bc K hK
  have hexact : ∀ k : Fin m, bc.linearBCOp (K_bdy *ᵥ (D k).1) = bc.linearBCOp (P (D k).1) :=
    fun k ↦ by rw [hK_bdy (D k).1 (hdata k), hP k]
  refine ⟨K_bdy, discreteBoundaryError_eq_zero_of_exact bc.linearBCOp P D (K_bdy *ᵥ ·) hexact,
    fun ε hε ↦ discreteBoundaryError_lt_of_exact bc.linearBCOp P D (K_bdy *ᵥ ·) hexact hε, ?_⟩
  refine discreteBdyError_eq_zero_of_forall bc (K_bdy *ᵥ ·) _ fun u₀ hu₀ ↦ ?_
  rw [List.mem_ofFn] at hu₀; rcases hu₀ with ⟨k, rfl⟩
  rw [bdyResidual_eq_zero_iff]; exact hK_bdy (D k).1 (hdata k)

/-- List-dataset form of `theorem_existence_operator`: existence of a corrected kernel matrix
`K_bdy` achieving `discreteBdyError bc (K_bdy *ᵥ ·) dataset = 0`. -/
theorem theorem_existence_operator_list {N : ℕ} [NeZero N]
    (bc : DiscreteBoundaryCondition N) (K : Matrix (Fin N) (Fin N) ℝ)
    (hK : bc.AdmissibleKernel K) (dataset : List (Fin N → ℝ))
    (hdata : ∀ u₀ ∈ dataset, bc.AdmissibleInput u₀) :
    ∃ K_bdy : Matrix (Fin N) (Fin N) ℝ, discreteBdyError bc (K_bdy *ᵥ ·) dataset = 0 := by
  obtain ⟨K_bdy, hK_bdy⟩ := exists_refinedKernel bc K hK
  refine ⟨K_bdy, discreteBdyError_eq_zero_of_forall bc (K_bdy *ᵥ ·) dataset fun u₀ hu₀ ↦ ?_⟩
  rw [bdyResidual_eq_zero_iff]; exact hK_bdy u₀ (hdata u₀ hu₀)

end Papers.arxiv_2212_07477
