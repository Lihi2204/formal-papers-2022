module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Simulation of PDEs via Schrödingerisation

This module defines the foundational mathematical structures for formalizing Shi Jin, Nana Liu,
and Yue Yu, *"Quantum simulation of partial differential equations via Schrödingerisation"*
(`arXiv:2212.13969`, Phys. Rev. Lett. 133, 230602 (2024)), built on `Mathlib` and `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2212_13969.rowSparsity`, `Papers.arxiv_2212_13969.matrixSparsity`,
  `Papers.arxiv_2212_13969.maxNorm`: row sparsity and max-norm of complex matrices
  (Section 2, `main.tex:124`).
* `Papers.arxiv_2212_13969.encodeUnitComplex`, `Papers.arxiv_2212_13969.decodeUnitComplex`:
  sign-magnitude binary encoding of complex numbers in the unit disk.
* `Papers.arxiv_2212_13969.SparseAccess`: sparse access to a Hermitian matrix via unitary
  black-boxes `oracleF` and `oracleM` (Definition 1, `main.tex:125-128`).
* `Papers.arxiv_2212_13969.hermitianPart`, `Papers.arxiv_2212_13969.skewHermitianPart`,
  `Papers.arxiv_2212_13969.schrodingerisedHamiltonian`,
  `Papers.arxiv_2212_13969.warpedPhase`: algebraic primitives for Schrödingerisation
  (Sections 3 and 5, `main.tex:144-206`).

## Main results

* `Papers.arxiv_2212_13969.opNorm_toEuclideanCLM_le_sparsity_mul_maxNorm`: Schur-test bound
  `‖A‖_op ≤ s(A) * ‖A‖_max` for Hermitian matrices.
* `Papers.arxiv_2212_13969.SparseAccess.canonical`: every `s`-sparse Hermitian matrix with
  `maxNorm H ≤ scale` admits canonical sparse access.
* `Papers.arxiv_2212_13969.hermitianDecomposition_eq`: exact decomposition
  `A = H + i H̄` into Hermitian matrices (Section 5, `main.tex:197`).
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Bitstring indexing and equivalences -/

/-- Natural-number value of a little-endian `m`-bit string `x : Fin m → Bool`. -/
def bitstringToNat {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if x i then 2 ^ i.val else 0

/-- Little-endian `m`-bit string encoding of a natural number `n`. -/
def natToBitstring (m n : ℕ) : Fin m → Bool :=
  fun i ↦ n.testBit i.val

theorem bitstringToNat_lt {m : ℕ} (x : Fin m → Bool) : bitstringToNat x < 2 ^ m := by
  induction m with
  | zero => simp [bitstringToNat]
  | succ m ih =>
    unfold bitstringToNat
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun i : Fin m ↦ x i.castSucc)
    unfold bitstringToNat at hlt
    have htail : (if x (Fin.last m) then 2 ^ m else 0) ≤ 2 ^ m := by split_ifs <;> omega
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    dsimp only at hlt
    omega

theorem testBit_bitstringToNat {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (bitstringToNat x).testBit i.val = x i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold bitstringToNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set lo := ∑ j : Fin m, if x j.castSucc then 2 ^ j.val else 0
    have hlo : lo < 2 ^ m := bitstringToNat_lt (fun j : Fin m ↦ x j.castSucc)
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.val_last]
      cases hx : x (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hlo
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity)]
        rw [Nat.div_eq_of_lt hlo]
        simp
    · intro j
      simp only [Fin.val_castSucc]
      cases hx : x (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih (fun k : Fin m ↦ x k.castSucc) j
      · simp only [↓reduceIte]
        have hdiv : 2 ^ m = 2 ^ j.val * 2 ^ (m - j.val) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt j.isLt)]
        have hpos : 0 < m - j.val := Nat.sub_pos_of_lt j.isLt
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv,
          Nat.add_mul_div_left _ _ (by positivity)]
        have heven : 2 ∣ 2 ^ (m - j.val) := dvd_pow_self 2 (Nat.ne_of_gt hpos)
        obtain ⟨q, hq⟩ := heven
        rw [hq, Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mul_mod_self_left,
          ← Nat.and_one_is_mod, Nat.and_comm _ 1, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
        exact ih (fun k : Fin m ↦ x k.castSucc) j

theorem bitstringToNat_natToBitstring {m n : ℕ} (hn : n < 2 ^ m) :
    bitstringToNat (natToBitstring m n) = n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · exact testBit_bitstringToNat (natToBitstring m n) ⟨k, hk⟩
  · have hge : m ≤ k := Nat.le_of_not_lt hk
    have h1 : bitstringToNat (natToBitstring m n) < 2 ^ k :=
      lt_of_lt_of_le (bitstringToNat_lt _) (Nat.pow_le_pow_right (by norm_num) hge)
    have h2 : n < 2 ^ k :=
      lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Canonical equivalence between `m`-bit strings and `Fin (2 ^ m)`. -/
def bitstringEquivFin (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun x := ⟨bitstringToNat x, bitstringToNat_lt x⟩
  invFun k := natToBitstring m k.val
  left_inv x := by
    ext i
    exact testBit_bitstringToNat x i
  right_inv k := by
    ext
    exact bitstringToNat_natToBitstring k.isLt

@[simp]
theorem bitstringEquivFin_apply_val {m : ℕ} (x : Fin m → Bool) :
    (bitstringEquivFin m x).val = bitstringToNat x := by rfl

@[simp]
theorem bitstringToNat_false {m : ℕ} :
    bitstringToNat (fun _ : Fin m ↦ false) = 0 := by
  simp [bitstringToNat]

@[simp]
theorem natToBitstring_zero (m : ℕ) : natToBitstring m 0 = fun _ ↦ false := by
  ext i
  simp [natToBitstring]

/-- Canonical equivalence between `m`-bit strings and `ZMod (2 ^ m)`. -/
def bitstringEquivZMod (m : ℕ) : (Fin m → Bool) ≃ ZMod (2 ^ m) :=
  (bitstringEquivFin m).trans
    { toFun := fun k ↦ (k.val : ZMod (2 ^ m))
      invFun := fun z ↦ ⟨z.val, have : NeZero (2 ^ m) := ⟨by positivity⟩; z.val_lt⟩
      left_inv := fun k ↦ by
        have : NeZero (2 ^ m) := ⟨by positivity⟩
        ext
        exact ZMod.val_natCast_of_lt k.isLt
      right_inv := fun z ↦ by
        have : NeZero (2 ^ m) := ⟨by positivity⟩
        exact ZMod.natCast_zmod_val z }

theorem bitstringEquivZMod_val {m : ℕ} (x : Fin m → Bool) :
    (bitstringEquivZMod m x).val = bitstringToNat x := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  exact ZMod.val_natCast_of_lt (bitstringToNat_lt x)

/-! ### Matrix sparsity and max-norm (Section 2, `main.tex:124`) -/

/-- Number of nonzero entries in row `i` of a matrix `A`. -/
noncomputable def rowSparsity {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (i : m) : ℕ := by
  classical
  exact (Finset.univ.filter fun j ↦ A i j ≠ 0).card

/-- Row sparsity `s` of a matrix `A`: the maximum number of nonzero entries in any row
(Section 2, `main.tex:124`). -/
noncomputable def matrixSparsity {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℕ :=
  Finset.univ.sup (rowSparsity A)

/-- Entrywise max-norm `‖A‖_max = max_{i,j} |A_{ij}|` of a complex matrix
(Section 2, `main.tex:124`). -/
noncomputable def maxNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ((Finset.univ.sup fun i : m ↦ Finset.univ.sup fun j : n ↦ ‖A i j‖₊ : NNReal) : ℝ)

theorem rowSparsity_le_matrixSparsity {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : m) : rowSparsity A i ≤ matrixSparsity A :=
  Finset.le_sup (f := rowSparsity A) (Finset.mem_univ i)

theorem rowSparsity_le_card {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (i : m) :
    rowSparsity A i ≤ Fintype.card n := by
  classical
  unfold rowSparsity
  exact Finset.card_filter_le _ _

theorem matrixSparsity_le_card {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matrixSparsity A ≤ Fintype.card n := by
  unfold matrixSparsity
  exact Finset.sup_le fun i _ ↦ rowSparsity_le_card A i

theorem rowSparsity_le_of_subset {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (i : m)
    (S : Finset n) (hS : ∀ j, A i j ≠ 0 → j ∈ S) : rowSparsity A i ≤ S.card := by
  classical
  unfold rowSparsity
  exact Finset.card_le_card fun j hj ↦ hS j (Finset.mem_filter.mp hj).2

theorem matrixSparsity_le_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (s : ℕ) : matrixSparsity A ≤ s ↔ ∀ i, rowSparsity A i ≤ s := by
  unfold matrixSparsity
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

theorem maxNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ maxNorm A :=
  NNReal.coe_nonneg _

theorem norm_entry_le_maxNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ maxNorm A := by
  unfold maxNorm
  have h1 : ‖A i j‖₊ ≤ Finset.univ.sup (fun j' : n ↦ ‖A i j'‖₊) :=
    Finset.le_sup (f := fun j' : n ↦ ‖A i j'‖₊) (Finset.mem_univ j)
  have h2 : Finset.univ.sup (fun j' : n ↦ ‖A i j'‖₊) ≤
      Finset.univ.sup (fun i' : m ↦ Finset.univ.sup fun j' : n ↦ ‖A i' j'‖₊) :=
    Finset.le_sup (f := fun i' : m ↦ Finset.univ.sup fun j' : n ↦ ‖A i' j'‖₊) (Finset.mem_univ i)
  exact_mod_cast le_trans h1 h2

theorem maxNorm_le_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} {r : ℝ} (hr : 0 ≤ r) :
    maxNorm A ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r := by
  constructor
  · intro h i j
    exact le_trans (norm_entry_le_maxNorm A i j) h
  · intro h
    unfold maxNorm
    lift r to NNReal using hr
    exact_mod_cast Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ by exact_mod_cast h i j

theorem maxNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    maxNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hle : ‖A i j‖ ≤ 0 := by simpa [h] using norm_entry_le_maxNorm A i j
    exact norm_le_zero_iff.mp hle
  · rintro rfl
    apply le_antisymm _ (maxNorm_nonneg _)
    rw [maxNorm_le_iff le_rfl]
    intro i j
    simp

theorem maxNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    maxNorm Aᴴ = maxNorm A := by
  apply le_antisymm
  · rw [maxNorm_le_iff (maxNorm_nonneg A)]
    intro i j
    simpa [conjTranspose_apply] using norm_entry_le_maxNorm A j i
  · rw [maxNorm_le_iff (maxNorm_nonneg Aᴴ)]
    intro i j
    have h := norm_entry_le_maxNorm Aᴴ j i
    simpa [conjTranspose_apply] using h

theorem maxNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    maxNorm (A + B) ≤ maxNorm A + maxNorm B := by
  rw [maxNorm_le_iff (add_nonneg (maxNorm_nonneg A) (maxNorm_nonneg B))]
  intro i j
  calc
    ‖(A + B) i j‖ = ‖A i j + B i j‖ := rfl
    _ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le _ _
    _ ≤ maxNorm A + maxNorm B := add_le_add (norm_entry_le_maxNorm A i j)
      (norm_entry_le_maxNorm B i j)

theorem maxNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    maxNorm (c • A) = ‖c‖ * maxNorm A := by
  apply le_antisymm
  · rw [maxNorm_le_iff (mul_nonneg (norm_nonneg c) (maxNorm_nonneg A))]
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_entry_le_maxNorm A i j) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, maxNorm_nonneg]
    · have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcp, maxNorm_le_iff (div_nonneg (maxNorm_nonneg _) hcp.le)]
      intro i j
      rw [le_div_iff₀' hcp]
      have h := norm_entry_le_maxNorm (c • A) i j
      simpa [Matrix.smul_apply, smul_eq_mul, norm_mul] using h

theorem maxNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    maxNorm (Matrix.diagonal d) =
      ((Finset.univ.sup fun i : n ↦ ‖d i‖₊ : NNReal) : ℝ) := by
  apply le_antisymm
  · rw [maxNorm_le_iff (NNReal.coe_nonneg _)]
    intro i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      exact_mod_cast Finset.le_sup (f := fun k : n ↦ ‖d k‖₊) (Finset.mem_univ i)
    · simp [Matrix.diagonal_apply_ne d h]
  · have hnn : (Finset.univ.sup fun i : n ↦ ‖d i‖₊) ≤
        (Finset.univ.sup fun i : n ↦ Finset.univ.sup fun j : n ↦ ‖Matrix.diagonal d i j‖₊) := by
      refine Finset.sup_le fun i _ ↦ ?_
      have h1 : ‖d i‖₊ = ‖Matrix.diagonal d i i‖₊ := by simp
      rw [h1]
      exact le_trans (Finset.le_sup (f := fun j ↦ ‖Matrix.diagonal d i j‖₊) (Finset.mem_univ i))
        (Finset.le_sup (f := fun i' ↦ Finset.univ.sup fun j ↦ ‖Matrix.diagonal d i' j‖₊)
          (Finset.mem_univ i))
    exact_mod_cast hnn

theorem maxNorm_kronecker {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [Fintype m₂] [Fintype n₂] (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    maxNorm (A ⊗ₖ B) = maxNorm A * maxNorm B := by
  apply le_antisymm
  · rw [maxNorm_le_iff (mul_nonneg (maxNorm_nonneg A) (maxNorm_nonneg B))]
    intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [kroneckerMap_apply, norm_mul]
    exact mul_le_mul (norm_entry_le_maxNorm A i₁ j₁) (norm_entry_le_maxNorm B i₂ j₂)
      (norm_nonneg _) (maxNorm_nonneg A)
  · by_cases hA : maxNorm A = 0
    · simp [hA, maxNorm_nonneg]
    · by_cases hB : maxNorm B = 0
      · simp [hB, maxNorm_nonneg]
      · have hAp : 0 < maxNorm A := lt_of_le_of_ne (maxNorm_nonneg A) (Ne.symm hA)
        have hBp : 0 < maxNorm B := lt_of_le_of_ne (maxNorm_nonneg B) (Ne.symm hB)
        rw [← le_div_iff₀ hBp, maxNorm_le_iff (div_nonneg (maxNorm_nonneg _) hBp.le)]
        intro i₁ j₁
        rw [le_div_iff₀ hBp]
        by_cases h1 : ‖A i₁ j₁‖ = 0
        · simp [h1, maxNorm_nonneg]
        · have h1p : 0 < ‖A i₁ j₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1)
          rw [← le_div_iff₀' h1p, maxNorm_le_iff (div_nonneg (maxNorm_nonneg _) h1p.le)]
          intro i₂ j₂
          rw [le_div_iff₀' h1p]
          have h := norm_entry_le_maxNorm (A ⊗ₖ B) (i₁, i₂) (j₁, j₂)
          simpa [kroneckerMap_apply, norm_mul] using h

theorem rowSparsity_add_le {m n : Type*} [Fintype n] (A B : Matrix m n ℂ) (i : m) :
    rowSparsity (A + B) i ≤ rowSparsity A i + rowSparsity B i := by
  classical
  unfold rowSparsity
  calc
    (Finset.univ.filter fun j ↦ (A + B) i j ≠ 0).card
        ≤ ((Finset.univ.filter fun j ↦ A i j ≠ 0) ∪
            (Finset.univ.filter fun j ↦ B i j ≠ 0)).card := by
          apply Finset.card_le_card
          intro j hj
          have hne : (A + B) i j ≠ 0 := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_contra h
          push Not at h
          have hA : A i j = 0 := h.1 (Finset.mem_univ j)
          have hB : B i j = 0 := h.2 (Finset.mem_univ j)
          exact hne (by simp [Matrix.add_apply, hA, hB])
    _ ≤ (Finset.univ.filter fun j ↦ A i j ≠ 0).card +
          (Finset.univ.filter fun j ↦ B i j ≠ 0).card := Finset.card_union_le _ _

theorem matrixSparsity_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    matrixSparsity (A + B) ≤ matrixSparsity A + matrixSparsity B := by
  unfold matrixSparsity
  refine Finset.sup_le fun i _ ↦ ?_
  exact le_trans (rowSparsity_add_le A B i)
    (add_le_add (rowSparsity_le_matrixSparsity A i) (rowSparsity_le_matrixSparsity B i))

theorem rowSparsity_diagonal_le {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) (i : n) :
    rowSparsity (Matrix.diagonal d) i ≤ 1 := by
  classical
  unfold rowSparsity
  have hsub : (Finset.univ.filter fun j ↦ Matrix.diagonal d i j ≠ 0) ⊆ {i} := by
    intro j hj
    have hne : Matrix.diagonal d i j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_singleton]
    by_contra hji
    exact hne (Matrix.diagonal_apply_ne d (Ne.symm hji))
  exact le_trans (Finset.card_le_card hsub) (by simp)

theorem matrixSparsity_diagonal_le {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    matrixSparsity (Matrix.diagonal d) ≤ 1 := by
  unfold matrixSparsity
  exact Finset.sup_le fun i _ ↦ rowSparsity_diagonal_le d i

theorem matrixSparsity_kronecker_diagonal_le {m n κ : Type*} [Fintype m] [Fintype n]
    [Fintype κ] [DecidableEq κ] (A : Matrix m n ℂ) (d : κ → ℂ) :
    matrixSparsity (A ⊗ₖ Matrix.diagonal d) ≤ matrixSparsity A := by
  classical
  unfold matrixSparsity
  refine Finset.sup_le fun ⟨i, k⟩ _ ↦ ?_
  unfold rowSparsity
  have hcard :
      (Finset.univ.filter fun p : n × κ ↦ (A ⊗ₖ Matrix.diagonal d) (i, k) p ≠ 0).card ≤
      (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ⟨j, k'⟩ hp
      have hne : (A ⊗ₖ Matrix.diagonal d) (i, k) (j, k') ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      rw [kroneckerMap_apply] at hne
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, left_ne_zero_of_mul hne⟩)
    · intro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ hfst
      have hne₁ : (A ⊗ₖ Matrix.diagonal d) (i, k) (j₁, k₁) ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have hne₂ : (A ⊗ₖ Matrix.diagonal d) (i, k) (j₂, k₂) ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      rw [kroneckerMap_apply] at hne₁ hne₂
      have hk₁ : k = k₁ := by
        by_contra hne
        exact hne₁ (by simp [Matrix.diagonal_apply_ne d hne])
      have hk₂ : k = k₂ := by
        by_contra hne
        exact hne₂ (by simp [Matrix.diagonal_apply_ne d hne])
      exact Prod.ext hfst (hk₁.symm.trans hk₂)
  exact le_trans hcard (rowSparsity_le_matrixSparsity A i)

/-- **Schur-test operator-norm bound**: for any Hermitian matrix `A`, the Euclidean operator norm
satisfies `‖A‖_op ≤ s(A) * ‖A‖_max`. -/
theorem opNorm_toEuclideanCLM_le_sparsity_mul_maxNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ ≤ (matrixSparsity A : ℝ) * maxNorm A := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Nat.cast_nonneg _) (maxNorm_nonneg A)) ?_
  intro x
  have hsq : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ ^ 2 ≤
      (((matrixSparsity A : ℝ) * maxNorm A) * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : n, ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x).ofLp i‖ ^ 2 ≤
        ((matrixSparsity A : ℝ) * maxNorm A) *
          ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 := by
      intro i
      rw [Matrix.ofLp_toEuclideanCLM]
      have hsum : ‖(A *ᵥ x.ofLp) i‖ ≤ ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ := by
        calc
          ‖(A *ᵥ x.ofLp) i‖ = ‖∑ j : n, A i j * x.ofLp j‖ := rfl
          _ ≤ ∑ j : n, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
          _ = ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ := by simp
      have hcs : (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 ≤
          (∑ j : n, ‖A i j‖) * ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : n ↦ Real.sqrt ‖A i j‖)
          (fun j : n ↦ Real.sqrt ‖A i j‖ * ‖x.ofLp j‖)
        have hlhs : (∑ j : n, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖x.ofLp j‖)) =
            ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
        have hrhs1 : (∑ j : n, Real.sqrt ‖A i j‖ ^ 2) = ∑ j : n, ‖A i j‖ :=
          Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (norm_nonneg _)
        have hrhs2 : (∑ j : n, (Real.sqrt ‖A i j‖ * ‖x.ofLp j‖) ^ 2) =
            ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
        rw [hlhs, hrhs1, hrhs2] at h
        exact h
      have hrowSum : ∑ j : n, ‖A i j‖ ≤ (matrixSparsity A : ℝ) * maxNorm A := by
        calc
          ∑ j : n, ‖A i j‖ = ∑ j ∈ Finset.univ.filter (fun j ↦ A i j ≠ 0), ‖A i j‖ := by
            symm
            refine Finset.sum_filter_of_ne fun j _ hne ↦ ?_
            intro hz
            exact hne (by simp [hz])
          _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ A i j ≠ 0), maxNorm A :=
            Finset.sum_le_sum fun j _ ↦ norm_entry_le_maxNorm A i j
          _ = (rowSparsity A i : ℝ) * maxNorm A := by
            simp [rowSparsity]
          _ ≤ (matrixSparsity A : ℝ) * maxNorm A :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rowSparsity_le_matrixSparsity A i))
              (maxNorm_nonneg A)
      have hnonneg : 0 ≤ ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
      calc
        ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum 2
        _ ≤ (∑ j : n, ‖A i j‖) * ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 := hcs
        _ ≤ ((matrixSparsity A : ℝ) * maxNorm A) * ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hrowSum hnonneg
    calc
      ∑ i : n, ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x).ofLp i‖ ^ 2
          ≤ ∑ i : n, ((matrixSparsity A : ℝ) * maxNorm A) *
              ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((matrixSparsity A : ℝ) * maxNorm A) *
            ∑ j : n, (∑ i : n, ‖A i j‖) * ‖x.ofLp j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
      _ ≤ ((matrixSparsity A : ℝ) * maxNorm A) *
            ∑ j : n, ((matrixSparsity A : ℝ) * maxNorm A) * ‖x.ofLp j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (mul_nonneg (Nat.cast_nonneg _) (maxNorm_nonneg A))
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hcol : ∑ i : n, ‖A i j‖ = ∑ i : n, ‖A j i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hij : A i j = star (A j i) := by
              have h := congrFun (congrFun hA.eq i) j
              simpa [conjTranspose_apply] using h.symm
            rw [hij, norm_star]
          rw [hcol]
          calc
            ∑ i : n, ‖A j i‖ = ∑ i ∈ Finset.univ.filter (fun i ↦ A j i ≠ 0), ‖A j i‖ := by
              symm
              refine Finset.sum_filter_of_ne fun i _ hne ↦ ?_
              intro hz
              exact hne (by simp [hz])
            _ ≤ ∑ _i ∈ Finset.univ.filter (fun i ↦ A j i ≠ 0), maxNorm A :=
              Finset.sum_le_sum fun i _ ↦ norm_entry_le_maxNorm A j i
            _ = (rowSparsity A j : ℝ) * maxNorm A := by simp [rowSparsity]
            _ ≤ (matrixSparsity A : ℝ) * maxNorm A :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rowSparsity_le_matrixSparsity A j))
                (maxNorm_nonneg A)
      _ = ((matrixSparsity A : ℝ) * maxNorm A) ^ 2 * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
          rw [← Finset.mul_sum]
          ring
  have hnonneg : 0 ≤ ((matrixSparsity A : ℝ) * maxNorm A) * ‖x‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (maxNorm_nonneg A)) (norm_nonneg x)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x)]

/-! ### Sign-magnitude binary encoding of complex matrix entries -/

/-- Sign-magnitude `(b + 2)`-bit encoding of a real number `x ∈ [-1, 1]`: bit `0` records `x < 0`
and bit `q + 1` (`0 ≤ q ≤ b`) records the `2^{-q}` binary digit of `⌊|x| · 2^b⌋`. -/
noncomputable def encodeUnitReal (b : ℕ) (x : ℝ) : Fin (b + 2) → Bool :=
  Fin.cons (decide (x < 0)) fun q : Fin (b + 1) ↦
    (Nat.floor (|x| * (2 : ℝ) ^ b)).testBit (b - q.val)

/-- Decoding a sign-magnitude `(b + 2)`-bit string back to a real number. -/
noncomputable def decodeUnitReal (b : ℕ) (bits : Fin (b + 2) → Bool) : ℝ :=
  (if bits 0 then (-1 : ℝ) else 1) *
    ∑ q : Fin (b + 1), if bits q.succ then (2 : ℝ) ^ (-(q.val : ℤ)) else 0

theorem encodeUnitReal_zero (b : ℕ) : encodeUnitReal b 0 = fun _ ↦ false := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [encodeUnitReal]
  · intro q
    simp [encodeUnitReal]

theorem decodeUnitReal_false (b : ℕ) : decodeUnitReal b (fun _ ↦ false) = 0 := by
  simp [decodeUnitReal]

theorem decodeUnitReal_neg (b : ℕ) (x : ℝ) :
    decodeUnitReal b (encodeUnitReal b (-x)) = -decodeUnitReal b (encodeUnitReal b x) := by
  by_cases hx : x = 0
  · subst hx
    simp [encodeUnitReal_zero, decodeUnitReal_false]
  · unfold decodeUnitReal encodeUnitReal
    simp only [Fin.cons_zero, Fin.cons_succ, abs_neg]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hpos : ¬ (-x < 0) := by linarith
      simp [hlt, hpos]
    · have hneg : -x < 0 := by linarith
      have hnlt : ¬ (x < 0) := by linarith
      simp [hneg, hnlt]

private theorem sum_testBit_zpow (b N : ℕ) (hN : N < 2 ^ (b + 1)) :
    (∑ q : Fin (b + 1), if N.testBit (b - q.val) then (2 : ℝ) ^ (-(q.val : ℤ)) else 0) =
      (N : ℝ) / (2 : ℝ) ^ b := by
  have hnat : (∑ q : Fin (b + 1), if N.testBit (b - q.val) then 2 ^ (b - q.val) else 0) = N := by
    have hrev : (∑ q : Fin (b + 1), if N.testBit (b - q.val) then 2 ^ (b - q.val) else 0) =
        ∑ r : Fin (b + 1), if N.testBit r.val then 2 ^ r.val else 0 := by
      refine Fintype.sum_equiv (Fin.revPerm) _ _ fun q ↦ ?_
      have hval : (Fin.revPerm q).val = b - q.val := by
        simp [Fin.revPerm, Fin.val_rev]
      rw [hval]
    rw [hrev]
    exact bitstringToNat_natToBitstring hN
  rw [eq_div_iff (by positivity)]
  rw [Finset.sum_mul]
  have hterm : ∀ q : Fin (b + 1),
      (if N.testBit (b - q.val) then (2 : ℝ) ^ (-(q.val : ℤ)) else 0) * (2 : ℝ) ^ b =
        ((if N.testBit (b - q.val) then 2 ^ (b - q.val) else 0 : ℕ) : ℝ) := by
    intro q
    split_ifs
    · have hle : q.val ≤ b := Nat.le_of_lt_succ q.isLt
      have hsub : (b : ℤ) - (q.val : ℤ) = ((b - q.val : ℕ) : ℤ) := by omega
      rw [← zpow_natCast (2 : ℝ) b, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -(q.val : ℤ) + (b : ℤ) = ((b - q.val : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
      norm_cast
    · simp
  simp_rw [hterm]
  exact_mod_cast hnat

theorem abs_sub_decodeUnitReal_le (b : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |x - decodeUnitReal b (encodeUnitReal b x)| ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
  set N := Nat.floor (|x| * (2 : ℝ) ^ b)
  have hN_nonneg : 0 ≤ |x| * (2 : ℝ) ^ b := mul_nonneg (abs_nonneg x) (by positivity)
  have hN_le : (N : ℝ) ≤ |x| * (2 : ℝ) ^ b := Nat.floor_le hN_nonneg
  have hN_lt_succ : |x| * (2 : ℝ) ^ b < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN_bound : N < 2 ^ (b + 1) := by
    have h1 : (N : ℝ) ≤ (2 : ℝ) ^ b := by
      calc (N : ℝ) ≤ |x| * (2 : ℝ) ^ b := hN_le
        _ ≤ 1 * (2 : ℝ) ^ b := mul_le_mul_of_nonneg_right hx (by positivity)
        _ = (2 : ℝ) ^ b := one_mul _
    have h2 : (N : ℝ) < (2 : ℝ) ^ (b + 1) := by
      have : (2 : ℝ) ^ b < (2 : ℝ) ^ (b + 1) := by
        rw [pow_succ]
        linarith [pow_pos (by norm_num : (0 : ℝ) < 2) b]
      linarith
    exact_mod_cast h2
  have hsum : decodeUnitReal b (encodeUnitReal b x) =
      (if x < 0 then (-1 : ℝ) else 1) * ((N : ℝ) / (2 : ℝ) ^ b) := by
    unfold decodeUnitReal encodeUnitReal
    simp only [Fin.cons_zero, Fin.cons_succ, decide_eq_true_eq]
    rw [sum_testBit_zpow b N hN_bound]
  rw [hsum]
  have hdiff : |(|x| - (N : ℝ) / (2 : ℝ) ^ b)| ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hlo : 0 ≤ |x| - (N : ℝ) / (2 : ℝ) ^ b := by
      rw [sub_nonneg, div_le_iff₀ hpow]
      exact hN_le
    have hhi : |x| - (N : ℝ) / (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
      rw [_root_.zpow_neg, zpow_natCast, inv_eq_one_div, sub_le_iff_le_add, ← add_div,
        le_div_iff₀ hpow]
      linarith
    rw [abs_of_nonneg hlo]
    exact hhi
  by_cases hlt : x < 0
  · simp only [hlt, ↓reduceIte, neg_one_mul]
    rw [abs_of_neg hlt] at hdiff
    have heq : x - -((N : ℝ) / (2 : ℝ) ^ b) = -(-x - (N : ℝ) / (2 : ℝ) ^ b) := by ring
    rw [heq, abs_neg]
    exact hdiff
  · simp only [hlt, ↓reduceIte, one_mul]
    rw [abs_of_nonneg (not_lt.mp hlt)] at hdiff
    exact hdiff

/-- Sign-magnitude `2 * (b + 2)`-bit encoding of a complex number `z` in the unit disk. -/
noncomputable def encodeUnitComplex (b : ℕ) (z : ℂ) : Fin (2 * (b + 2)) → Bool :=
  fun i ↦
    if h : i.val < b + 2 then
      encodeUnitReal b z.re ⟨i.val, h⟩
    else
      encodeUnitReal b z.im ⟨i.val - (b + 2), by omega⟩

/-- Decoding a `2 * (b + 2)`-bit sign-magnitude string back to a complex number. -/
noncomputable def decodeUnitComplex (b : ℕ) (bits : Fin (2 * (b + 2)) → Bool) : ℂ :=
  (decodeUnitReal b (fun i : Fin (b + 2) ↦ bits ⟨i.val, by omega⟩) : ℂ) +
    Complex.I * (decodeUnitReal b (fun i : Fin (b + 2) ↦ bits ⟨i.val + (b + 2), by omega⟩) : ℂ)

theorem encodeUnitComplex_zero (b : ℕ) : encodeUnitComplex b 0 = fun _ ↦ false := by
  ext i
  unfold encodeUnitComplex
  split_ifs <;> simp [encodeUnitReal_zero]

theorem decodeUnitComplex_false (b : ℕ) : decodeUnitComplex b (fun _ ↦ false) = 0 := by
  simp [decodeUnitComplex, decodeUnitReal_false]

theorem decodeUnitComplex_encode_re (b : ℕ) (z : ℂ) :
    (decodeUnitComplex b (encodeUnitComplex b z)).re =
      decodeUnitReal b (encodeUnitReal b z.re) := by
  unfold decodeUnitComplex
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
  congr 1
  ext i
  simp [encodeUnitComplex, i.isLt]

theorem decodeUnitComplex_encode_im (b : ℕ) (z : ℂ) :
    (decodeUnitComplex b (encodeUnitComplex b z)).im =
      decodeUnitReal b (encodeUnitReal b z.im) := by
  unfold decodeUnitComplex
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    zero_mul, Complex.I_im, one_mul, zero_add]
  congr 1
  ext i
  have hnot : ¬ (i.val + (b + 2) < b + 2) := by omega
  simp [encodeUnitComplex, hnot]

theorem decodeUnitComplex_encode_star (b : ℕ) (z : ℂ) :
    decodeUnitComplex b (encodeUnitComplex b (star z)) =
      star (decodeUnitComplex b (encodeUnitComplex b z)) := by
  apply Complex.ext
  · rw [decodeUnitComplex_encode_re, Complex.star_def, Complex.conj_re, Complex.conj_re,
      decodeUnitComplex_encode_re]
  · rw [decodeUnitComplex_encode_im, Complex.star_def, Complex.conj_im, Complex.conj_im,
      decodeUnitComplex_encode_im, decodeUnitReal_neg]

theorem norm_sub_decodeUnitComplex_le (b : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z - decodeUnitComplex b (encodeUnitComplex b z)‖ ≤ 2 * (2 : ℝ) ^ (-(b : ℤ)) := by
  have hre : |z.re| ≤ 1 := le_trans (Complex.abs_re_le_norm z) hz
  have him : |z.im| ≤ 1 := le_trans (Complex.abs_im_le_norm z) hz
  have h1 := abs_sub_decodeUnitReal_le b hre
  have h2 := abs_sub_decodeUnitReal_le b him
  set w := decodeUnitComplex b (encodeUnitComplex b z)
  have hzw : z - w = ((z.re - w.re : ℝ) : ℂ) + Complex.I * ((z.im - w.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hzw]
  calc
    ‖((z.re - w.re : ℝ) : ℂ) + Complex.I * ((z.im - w.im : ℝ) : ℂ)‖
        ≤ ‖((z.re - w.re : ℝ) : ℂ)‖ + ‖Complex.I * ((z.im - w.im : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |z.re - w.re| + |z.im - w.im| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = |z.re - decodeUnitReal b (encodeUnitReal b z.re)| +
          |z.im - decodeUnitReal b (encodeUnitReal b z.im)| := by
        rw [decodeUnitComplex_encode_re, decodeUnitComplex_encode_im]
    _ ≤ (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)) := add_le_add h1 h2
    _ = 2 * (2 : ℝ) ^ (-(b : ℤ)) := by ring

/-! ### Definition 1: Sparse access to a Hermitian matrix (`main.tex:125-128`) -/

/-- **Definition 1 (`main.tex:125-128`)**: Sparse access to a `2^m × 2^m` Hermitian matrix `H`
of sparsity at most `s`, max-norm at most `scale`, and entry precision `b` bits.

Provides the row-sparsity indexing permutation `colIndex j l = F(j, l)` and the binary entry
oracle `entryBits j k` encoding `H_{jk} / scale` to precision `2 · 2^{-b}`, inducing the two
unitary black-boxes `SparseAccess.oracleF` and `SparseAccess.oracleM`. -/
@[ext]
structure SparseAccess {m : ℕ} (H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (s b : ℕ) (scale : ℝ) where
  /-- The accessed matrix `H` is Hermitian. -/
  isHermitian : H.IsHermitian
  /-- Positive max-norm upper bound `scale ≥ ‖H‖_max`. -/
  scale_pos : 0 < scale
  /-- Every entry of `H` is bounded in modulus by `scale`. -/
  maxNorm_le : maxNorm H ≤ scale
  /-- Row-wise permutation `F(j, ·)` whose first `s` slots cover the nonzero entries of row `j`. -/
  colIndex : (Fin m → Bool) → Equiv.Perm (Fin m → Bool)
  /-- Every nonzero entry `H_{jk}` appears among the first `s` slots of `colIndex j`. -/
  covers_nonzero : ∀ j k, H j k ≠ 0 → ∃ l : Fin m → Bool, bitstringToNat l < s ∧ colIndex j l = k
  /-- Sign-magnitude binary encoding of `H_{jk} / scale`. -/
  entryBits : (Fin m → Bool) → (Fin m → Bool) → (Fin (2 * (b + 2)) → Bool)
  /-- The encoded entries preserve Hermitian symmetry. -/
  entryBits_hermitian :
    ∀ j k, decodeUnitComplex b (entryBits k j) = star (decodeUnitComplex b (entryBits j k))
  /-- Zero entries of `H` encode to the all-zero bitstring. -/
  entryBits_zero : ∀ j k, H j k = 0 → entryBits j k = fun _ ↦ false
  /-- Entry approximation accuracy `|H_{jk}/scale - H̃_{jk}/scale| ≤ 2 · 2^{-b}`. -/
  entryBits_approx :
    ∀ j k, ‖H j k / (scale : ℂ) - decodeUnitComplex b (entryBits j k)‖ ≤
      2 * (2 : ℝ) ^ (-(b : ℤ))

namespace SparseAccess

/-- The `b`-bit rounded Hermitian matrix `H̃` encoded by the oracle `O_M`. -/
noncomputable def approxMatrix {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun j k ↦ (scale : ℂ) * decodeUnitComplex b (sa.entryBits j k)

theorem approxMatrix_isHermitian {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    sa.approxMatrix.IsHermitian := by
  ext j k
  rw [conjTranspose_apply, approxMatrix, approxMatrix, star_mul',
    ← sa.entryBits_hermitian k j, Complex.star_def, Complex.conj_ofReal, mul_comm]

theorem approxMatrix_eq_zero_of_eq_zero {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    {j k : Fin m → Bool} (hjk : H j k = 0) : sa.approxMatrix j k = 0 := by
  simp [approxMatrix, sa.entryBits_zero j k hjk, decodeUnitComplex_false]

theorem maxNorm_sub_approxMatrix_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    maxNorm (H - sa.approxMatrix) ≤ 2 * scale * (2 : ℝ) ^ (-(b : ℤ)) := by
  rw [maxNorm_le_iff (by positivity [sa.scale_pos])]
  intro j k
  have hsc : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt sa.scale_pos)
  have hfac : H j k - sa.approxMatrix j k =
      (scale : ℂ) * (H j k / (scale : ℂ) - decodeUnitComplex b (sa.entryBits j k)) := by
    simp only [approxMatrix, mul_sub]
    rw [mul_div_cancel₀ _ hsc]
  rw [Matrix.sub_apply, hfac, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg sa.scale_pos.le]
  calc
    scale * ‖H j k / (scale : ℂ) - decodeUnitComplex b (sa.entryBits j k)‖
        ≤ scale * (2 * (2 : ℝ) ^ (-(b : ℤ))) :=
          mul_le_mul_of_nonneg_left (sa.entryBits_approx j k) sa.scale_pos.le
    _ = 2 * scale * (2 : ℝ) ^ (-(b : ℤ)) := by ring

theorem matrixSparsity_sub_approxMatrix_le {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    matrixSparsity (H - sa.approxMatrix) ≤ s := by
  classical
  unfold matrixSparsity
  refine Finset.sup_le fun j _ ↦ ?_
  unfold rowSparsity
  have hsub : (Finset.univ.filter fun k ↦ (H - sa.approxMatrix) j k ≠ 0) ⊆
      (Finset.univ.filter fun l : Fin m → Bool ↦ bitstringToNat l < s).image (sa.colIndex j) := by
    intro k hk
    have hne : (H - sa.approxMatrix) j k ≠ 0 := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_image]
    have hHne : H j k ≠ 0 := by
      intro hz
      exact hne (by simp [Matrix.sub_apply, hz, sa.approxMatrix_eq_zero_of_eq_zero hz])
    obtain ⟨l, hl, rfl⟩ := sa.covers_nonzero j k hHne
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩, rfl⟩
  have hcard1 := Finset.card_le_card hsub
  have hcard2 := Finset.card_image_le (f := sa.colIndex j)
    (s := Finset.univ.filter fun l : Fin m → Bool ↦ bitstringToNat l < s)
  have hcard3 : (Finset.univ.filter fun l : Fin m → Bool ↦ bitstringToNat l < s).card ≤ s := by
    let F : Finset (Fin m → Bool) := Finset.univ.filter fun l ↦ bitstringToNat l < s
    have hinj : Set.InjOn bitstringToNat (F : Set (Fin m → Bool)) := by
      intro x _ y _ hxy
      exact (bitstringEquivFin m).injective (Fin.ext hxy)
    calc
      F.card ≤ (Finset.range s).card := by
            refine Finset.card_le_card_of_injOn bitstringToNat ?_ hinj
            intro l hl
            have hlt : bitstringToNat l < s := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)
      _ = s := Finset.card_range s
  exact le_trans hcard1 (le_trans hcard2 hcard3)

/-- Unitary permutation implementing `O_F |j⟩|l⟩ = |j⟩|F(j, l)⟩` on `2m` qubits. -/
noncomputable def oracleFPerm {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    Equiv.Perm (Fin (2 * m) → Bool) :=
  have heq : m + m = 2 * m := by omega
  let e : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
    (Equiv.arrowCongr (finCongr heq.symm) (Equiv.refl Bool)).trans (Fin.appendEquiv m m).symm
  e.trans ((Equiv.prodCongrRight sa.colIndex).trans e.symm)

/-- The unitary black-box `O_F` of Definition 1 (`main.tex:126`) acting as
`O_F |j⟩|l⟩ = |j⟩|F(j, l)⟩`. -/
noncomputable def oracleF {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    Cslib.Quantum.Gate (2 * m) :=
  Cslib.Quantum.Gate.ofPerm sa.oracleFPerm

/-- Unitary XOR permutation implementing `O_M |j⟩|k⟩|z⟩ = |j⟩|k⟩|z ⊕ H_{jk}⟩`. -/
noncomputable def oracleMPerm {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    Equiv.Perm (Fin (2 * m + 2 * (b + 2)) → Bool) :=
  have heq : m + m = 2 * m := by omega
  let ePair : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
    (Equiv.arrowCongr (finCongr heq.symm) (Equiv.refl Bool)).trans (Fin.appendEquiv m m).symm
  let e : (Fin (2 * m + 2 * (b + 2)) → Bool) ≃
      ((Fin m → Bool) × (Fin m → Bool)) × (Fin (2 * (b + 2)) → Bool) :=
    (Fin.appendEquiv (2 * m) (2 * (b + 2))).symm.trans (Equiv.prodCongr ePair (Equiv.refl _))
  e.trans ((Equiv.prodCongrRight fun jk ↦ Equiv.addRight (sa.entryBits jk.1 jk.2)).trans e.symm)

/-- The unitary black-box `O_M` of Definition 1 (`main.tex:126`) acting as
`O_M |j⟩|k⟩|z⟩ = |j⟩|k⟩|z ⊕ H_{jk}⟩`. -/
noncomputable def oracleM {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    Cslib.Quantum.Gate (2 * m + 2 * (b + 2)) :=
  Cslib.Quantum.Gate.ofPerm sa.oracleMPerm

/-- Action of `O_F` on computational basis states: `O_F |j, l⟩ = |j, F(j, l)⟩`. -/
theorem oracleF_eval_ket {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (j l : Fin m → Bool) :
    let heq : m + m = 2 * m := by omega
    let enc := (Equiv.arrowCongr (finCongr heq.symm) (Equiv.refl Bool)).trans
      (Fin.appendEquiv m m).symm
    Cslib.Quantum.unitaryEquiv sa.oracleF (Cslib.Quantum.ket (enc.symm (j, l))) =
      Cslib.Quantum.ket (enc.symm (j, sa.colIndex j l)) := by
  intro heq enc
  ext y
  simp only [oracleF, unitaryEquiv_apply, mulVec, dotProduct, Gate.ofPerm_apply, ket_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  have hperm : sa.oracleFPerm (enc.symm (j, l)) = enc.symm (j, sa.colIndex j l) := by
    have h1 : enc (enc.symm (j, l)) = (j, l) := enc.apply_symm_apply (j, l)
    change enc.symm ((Equiv.prodCongrRight sa.colIndex) (enc (enc.symm (j, l)))) =
      enc.symm (j, sa.colIndex j l)
    rw [h1]
    rfl
  rw [hperm]

/-- Action of `O_M` on computational basis states: `O_M |j, k, z⟩ = |j, k, z ⊕ H_{jk}⟩`. -/
theorem oracleM_eval_ket {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (j k : Fin m → Bool) (z : Fin (2 * (b + 2)) → Bool) :
    let heq : m + m = 2 * m := by omega
    let ePair := (Equiv.arrowCongr (finCongr heq.symm) (Equiv.refl Bool)).trans
      (Fin.appendEquiv m m).symm
    let enc := (Fin.appendEquiv (2 * m) (2 * (b + 2))).symm.trans
      (Equiv.prodCongr ePair (Equiv.refl _))
    Cslib.Quantum.unitaryEquiv sa.oracleM (Cslib.Quantum.ket (enc.symm ((j, k), z))) =
      Cslib.Quantum.ket (enc.symm ((j, k), z + sa.entryBits j k)) := by
  intro heq ePair enc
  ext y
  simp only [oracleM, unitaryEquiv_apply, mulVec, dotProduct, Gate.ofPerm_apply, ket_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  have hperm : sa.oracleMPerm (enc.symm ((j, k), z)) =
      enc.symm ((j, k), z + sa.entryBits j k) := by
    have h1 : enc (enc.symm ((j, k), z)) = ((j, k), z) := enc.apply_symm_apply ((j, k), z)
    change enc.symm ((Equiv.prodCongrRight fun jk ↦ Equiv.addRight (sa.entryBits jk.1 jk.2))
      (enc (enc.symm ((j, k), z)))) = enc.symm ((j, k), z + sa.entryBits j k)
    rw [h1]
    rfl
  rw [hperm]

/-- `O_M` is self-inverse (`O_M * O_M = 1`), since XOR is involutive. -/
theorem oracleM_mul_self {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    sa.oracleM * sa.oracleM = 1 := by
  apply Subtype.ext
  have hinv : ∀ x, sa.oracleMPerm (sa.oracleMPerm x) = x := by
    intro x
    have h2 : ∀ (z c : Fin (2 * (b + 2)) → Bool), z + c + c = z := by
      intro z c
      ext i
      simp only [Pi.add_apply]
      cases z i <;> cases c i <;> rfl
    have heq : m + m = 2 * m := by omega
    let ePair : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
      (Equiv.arrowCongr (finCongr heq.symm) (Equiv.refl Bool)).trans (Fin.appendEquiv m m).symm
    let enc : (Fin (2 * m + 2 * (b + 2)) → Bool) ≃
        ((Fin m → Bool) × (Fin m → Bool)) × (Fin (2 * (b + 2)) → Bool) :=
      (Fin.appendEquiv (2 * m) (2 * (b + 2))).symm.trans (Equiv.prodCongr ePair (Equiv.refl _))
    obtain ⟨⟨⟨j, k⟩, z⟩, rfl⟩ := enc.symm.surjective x
    have hstep : ∀ z', sa.oracleMPerm (enc.symm ((j, k), z')) =
        enc.symm ((j, k), z' + sa.entryBits j k) := by
      intro z'
      change enc.symm ((Equiv.prodCongrRight fun jk ↦ Equiv.addRight (sa.entryBits jk.1 jk.2))
        (enc (enc.symm ((j, k), z')))) = enc.symm ((j, k), z' + sa.entryBits j k)
      rw [enc.apply_symm_apply]
      rfl
    rw [hstep, hstep, h2]
  ext x y
  simp only [oracleM, Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Gate.ofPerm_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, hinv]

/-- Canonical sparse-access construction for any `s`-sparse Hermitian matrix `H` with
`maxNorm H ≤ scale`. -/
noncomputable def canonical {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hH : H.IsHermitian) (hs : matrixSparsity H ≤ s)
    (hscale : 0 < scale) (hmax : maxNorm H ≤ scale) :
    SparseAccess H s b scale := by
  classical
  have hex : ∀ j : Fin m → Bool, ∃ p : Equiv.Perm (Fin m → Bool),
      ∀ k, H j k ≠ 0 → ∃ l : Fin m → Bool, bitstringToNat l < s ∧ p l = k := by
    intro j
    let S : Finset (Fin m → Bool) := Finset.univ.filter fun k ↦ H j k ≠ 0
    have hScard : S.card ≤ s := le_trans (rowSparsity_le_matrixSparsity H j) hs
    let T : Finset (Fin m → Bool) :=
      Finset.univ.filter fun l ↦ bitstringToNat l < S.card
    have hTcard : T.card = S.card := by
      have hTle : S.card ≤ 2 ^ m := by
        have h1 : S.card ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ S
        simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
      have himg : T = (Finset.range S.card).attach.image
          (fun ⟨n, hn⟩ ↦ natToBitstring m n) := by
        ext l
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hl
          refine ⟨bitstringToNat l, hl, ?_⟩
          ext i
          exact testBit_bitstringToNat l i
        · rintro ⟨n, hn, rfl⟩
          rwa [bitstringToNat_natToBitstring (lt_of_lt_of_le hn hTle)]
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ h
        simp only [Finset.mem_range] at hn₁ hn₂
        apply Subtype.ext
        have h1 := congrArg bitstringToNat h
        rwa [bitstringToNat_natToBitstring (lt_of_lt_of_le hn₁ hTle),
          bitstringToNat_natToBitstring (lt_of_lt_of_le hn₂ hTle)] at h1
    have heqST : Nonempty (T ≃ S) := by
      rw [← Fintype.card_eq]
      simpa using hTcard
    have heqC : Nonempty (({x // x ∉ T} : Type) ≃ ({x // x ∉ S} : Type)) := by
      rw [← Fintype.card_eq]
      have h1 : Fintype.card {x // x ∉ T} = Fintype.card (Fin m → Bool) - T.card := by
        simp
      have h2 : Fintype.card {x // x ∉ S} = Fintype.card (Fin m → Bool) - S.card := by
        simp
      rw [h1, h2, hTcard]
    obtain ⟨eST⟩ := heqST
    obtain ⟨eC⟩ := heqC
    let p : Equiv.Perm (Fin m → Bool) :=
      (Equiv.sumCompl (· ∈ T)).symm.trans
        ((Equiv.sumCongr eST eC).trans (Equiv.sumCompl (· ∈ S)))
    refine ⟨p, fun k hk ↦ ?_⟩
    have hkS : k ∈ S := by simp [S, hk]
    let l := (eST.symm ⟨k, hkS⟩).1
    have hlT : l ∈ T := (eST.symm ⟨k, hkS⟩).2
    refine ⟨l, lt_of_lt_of_le (by simpa [T] using hlT) hScard, ?_⟩
    simp [p, l, hlT]
  refine
    { isHermitian := hH
      scale_pos := hscale
      maxNorm_le := hmax
      colIndex := fun j ↦ (hex j).choose
      covers_nonzero := fun j ↦ (hex j).choose_spec
      entryBits := fun j k ↦ encodeUnitComplex b (H j k / (scale : ℂ))
      entryBits_hermitian := fun j k ↦ ?_
      entryBits_zero := fun j k hjk ↦ by simp [hjk, encodeUnitComplex_zero]
      entryBits_approx := fun j k ↦ ?_ }
  · have hkj : H k j / (scale : ℂ) = star (H j k / (scale : ℂ)) := by
      have h1 : H k j = star (H j k) := by
        have h := congrFun (congrFun hH.eq k) j
        simpa [conjTranspose_apply] using h.symm
      rw [h1, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [hkj, decodeUnitComplex_encode_star]
  · apply norm_sub_decodeUnitComplex_le b
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hscale.le, div_le_one hscale]
    exact le_trans (norm_entry_le_maxNorm H j k) hmax

end SparseAccess

/-! ### Hermitian decomposition and Schrödingerisation operators (Sections 3 & 5) -/

/-- Hermitian part `H = (A + A†) / 2` of a complex square matrix `A` (Section 5, `main.tex:197`). -/
noncomputable def hermitianPart {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ((2 : ℂ)⁻¹) • (A + Aᴴ)

/-- Skew-Hermitian (imaginary) part `H̄ = i (A† - A) / 2` of `A` (Section 5, `main.tex:197`). -/
noncomputable def skewHermitianPart {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (Complex.I * (2 : ℂ)⁻¹) • (Aᴴ - A)

theorem hermitianPart_isHermitian {n : Type*} (A : Matrix n n ℂ) :
    (hermitianPart A).IsHermitian := by
  unfold hermitianPart Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  congr 1
  simp

theorem skewHermitianPart_isHermitian {n : Type*} (A : Matrix n n ℂ) :
    (skewHermitianPart A).IsHermitian := by
  unfold skewHermitianPart Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_I, map_ofNat]
  ring

/-- Exact Hermitian decomposition `A = H + i H̄` (Section 5, `main.tex:197`). -/
theorem hermitianDecomposition_eq {n : Type*} (A : Matrix n n ℂ) :
    A = hermitianPart A + Complex.I • skewHermitianPart A := by
  ext i j
  simp only [hermitianPart, skewHermitianPart, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem hermitianPart_of_isHermitian {n : Type*} {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    hermitianPart H = H := by
  ext i j
  simp only [hermitianPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hH.eq]
  ring

theorem skewHermitianPart_of_isHermitian {n : Type*} {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    skewHermitianPart H = 0 := by
  ext i j
  simp [skewHermitianPart, hH.eq]

/-- Discrete centered Fourier frequency grid `μ_m = (π / L) * (m - N / 2)` for `m : Fin N`
(Section 3, `main.tex:159`, generalized to arbitrary domain half-width `L > 0`). -/
noncomputable def freqGrid (N : ℕ) (L : ℝ) (m : Fin N) : ℝ :=
  (Real.pi / L) * ((m.val : ℝ) - (N : ℝ) / 2)

/-- Diagonal frequency matrix `D = diag(μ_0, ..., μ_{N-1})` (Section 3, `main.tex:159`). -/
noncomputable def diagFreqMatrix (N : ℕ) (L : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun m ↦ (freqGrid N L m : ℂ)

theorem diagFreqMatrix_isHermitian (N : ℕ) (L : ℝ) : (diagFreqMatrix N L).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [diagFreqMatrix]
  · simp [diagFreqMatrix, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem maxNorm_diagFreqMatrix_le (N : ℕ) {L : ℝ} (hL : 0 < L) :
    maxNorm (diagFreqMatrix N L) ≤ Real.pi * (N : ℝ) / (2 * L) := by
  rw [maxNorm_le_iff (by positivity)]
  intro i j
  by_cases h : i = j
  · subst h
    simp only [diagFreqMatrix, Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs,
      freqGrid]
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
    have hbound : |(i.val : ℝ) - (N : ℝ) / 2| ≤ (N : ℝ) / 2 := by
      rw [abs_le]
      have hi : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt i.isLt
      constructor <;> linarith
    calc
      Real.pi / L * |(i.val : ℝ) - (N : ℝ) / 2| ≤ Real.pi / L * ((N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hbound (div_nonneg Real.pi_pos.le hL.le)
      _ = Real.pi * (N : ℝ) / (2 * L) := by ring
  · simp only [diagFreqMatrix, Matrix.diagonal_apply_ne _ h, norm_zero]
    positivity

/-- The Schrödingerised total Hamiltonian `H_total = H ⊗ D + H̄ ⊗ 1`
(Eq. `eq:schrodinger` at `main.tex:157` for `H̄ = 0`, and Section 5 at `main.tex:205`). -/
noncomputable def schrodingerisedHamiltonian {ι κ : Type*} [DecidableEq κ]
    (H Hbar : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  H ⊗ₖ D + Hbar ⊗ₖ (1 : Matrix κ κ ℂ)

theorem schrodingerisedHamiltonian_isHermitian {ι κ : Type*} [DecidableEq κ]
    {H Hbar : Matrix ι ι ℂ} {D : Matrix κ κ ℂ}
    (hH : H.IsHermitian) (hHbar : Hbar.IsHermitian) (hD : D.IsHermitian) :
    (schrodingerisedHamiltonian H Hbar D).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [schrodingerisedHamiltonian, conjTranspose_apply, Matrix.add_apply,
    kroneckerMap_apply, star_add, star_mul']
  have h1 : star (H j₁ i₁) = H i₁ j₁ := by
    simpa [conjTranspose_apply] using congrFun (congrFun hH.eq i₁) j₁
  have h2 : star (D j₂ i₂) = D i₂ j₂ := by
    simpa [conjTranspose_apply] using congrFun (congrFun hD.eq i₂) j₂
  have h3 : star (Hbar j₁ i₁) = Hbar i₁ j₁ := by
    simpa [conjTranspose_apply] using congrFun (congrFun hHbar.eq i₁) j₁
  have h4 : star ((1 : Matrix κ κ ℂ) j₂ i₂) = (1 : Matrix κ κ ℂ) i₂ j₂ := by
    by_cases h : i₂ = j₂ <;> simp [Matrix.one_apply, h, eq_comm]
  rw [h1, h2, h3, h4]

theorem schrodingerisedHamiltonian_zero_right {ι κ : Type*} [DecidableEq κ]
    (H : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) :
    schrodingerisedHamiltonian H 0 D = H ⊗ₖ D := by
  simp [schrodingerisedHamiltonian]

theorem maxNorm_schrodingerisedHamiltonian_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (H Hbar : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) :
    maxNorm (schrodingerisedHamiltonian H Hbar D) ≤
      maxNorm H * maxNorm D + maxNorm Hbar := by
  unfold schrodingerisedHamiltonian
  have h1 : maxNorm (1 : Matrix κ κ ℂ) ≤ 1 := by
    rw [maxNorm_le_iff zero_le_one]
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  calc
    maxNorm (H ⊗ₖ D + Hbar ⊗ₖ (1 : Matrix κ κ ℂ))
        ≤ maxNorm (H ⊗ₖ D) + maxNorm (Hbar ⊗ₖ (1 : Matrix κ κ ℂ)) := maxNorm_add_le _ _
    _ = maxNorm H * maxNorm D + maxNorm Hbar * maxNorm (1 : Matrix κ κ ℂ) := by
        rw [maxNorm_kronecker, maxNorm_kronecker]
    _ ≤ maxNorm H * maxNorm D + maxNorm Hbar * 1 := by
        gcongr
        exact maxNorm_nonneg Hbar
    _ = maxNorm H * maxNorm D + maxNorm Hbar := by ring

theorem matrixSparsity_schrodingerisedHamiltonian_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (H Hbar : Matrix ι ι ℂ) (d : κ → ℂ) :
    matrixSparsity (schrodingerisedHamiltonian H Hbar (Matrix.diagonal d)) ≤
      matrixSparsity H + matrixSparsity Hbar := by
  unfold schrodingerisedHamiltonian
  have h1 : (1 : Matrix κ κ ℂ) = Matrix.diagonal (fun _ ↦ (1 : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  exact le_trans (matrixSparsity_add_le _ _)
    (add_le_add (matrixSparsity_kronecker_diagonal_le H d)
      (matrixSparsity_kronecker_diagonal_le Hbar _))

/-- The warped phase transformation `w(t, x, p) = e^{-p} u(t, x)`
(Section 3 `main.tex:144` and Appendix A `main.tex:226`). -/
noncomputable def warpedPhase {α : Type*} (u : ℝ → α → ℂ) (t : ℝ) (x : α) (p : ℝ) : ℂ :=
  (Real.exp (-p) : ℂ) * u t x

/-- Symmetrically extended initial warped phase data `w(0, x, p) = e^{-|p|} u_0(x)`
(Appendix A, `main.tex:245`). -/
noncomputable def warpedPhaseInit {α : Type*} (u₀ : α → ℂ) (x : α) (p : ℝ) : ℂ :=
  (Real.exp (-|p|) : ℂ) * u₀ x

theorem warpedPhaseInit_eq_of_nonneg {α : Type*} (u₀ : α → ℂ) (x : α) {p : ℝ} (hp : 0 ≤ p) :
    warpedPhaseInit u₀ x p = (Real.exp (-p) : ℂ) * u₀ x := by
  simp [warpedPhaseInit, abs_of_nonneg hp]

theorem warpedPhase_apply {α : Type*} (u : ℝ → α → ℂ) (t : ℝ) (x : α) (p : ℝ) :
    warpedPhase u t x p = (Real.exp (-p) : ℂ) * u t x := by rfl

theorem warpedPhaseInit_apply {α : Type*} (u₀ : α → ℂ) (x : α) (p : ℝ) :
    warpedPhaseInit u₀ x p = (Real.exp (-|p|) : ℂ) * u₀ x := by rfl

theorem freqGrid_apply (N : ℕ) (L : ℝ) (m : Fin N) :
    freqGrid N L m = (Real.pi / L) * ((m.val : ℝ) - (N : ℝ) / 2) := by rfl

theorem diagFreqMatrix_apply (N : ℕ) (L : ℝ) (i j : Fin N) :
    diagFreqMatrix N L i j = if i = j then (freqGrid N L i : ℂ) else 0 := by
  simp [diagFreqMatrix, Matrix.diagonal_apply]

theorem schrodingerisedHamiltonian_apply {ι κ : Type*} [DecidableEq κ]
    (H Hbar : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) :
    schrodingerisedHamiltonian H Hbar D = H ⊗ₖ D + Hbar ⊗ₖ (1 : Matrix κ κ ℂ) := by rfl

theorem hermitianPart_apply {n : Type*} (A : Matrix n n ℂ) :
    hermitianPart A = ((2 : ℂ)⁻¹) • (A + Aᴴ) := by rfl

theorem skewHermitianPart_apply {n : Type*} (A : Matrix n n ℂ) :
    skewHermitianPart A = (Complex.I * (2 : ℂ)⁻¹) • (Aᴴ - A) := by rfl

theorem bitstringToNat_apply {n : ℕ} (b : Fin n → Bool) :
    bitstringToNat b = ∑ i : Fin n, if b i then 2 ^ i.val else 0 := by rfl

theorem decodeUnitReal_apply (b : ℕ) (bits : Fin (b + 2) → Bool) :
    decodeUnitReal b bits =
      (if bits 0 then (-1 : ℝ) else 1) *
        ∑ q : Fin (b + 1), if bits q.succ then (2 : ℝ) ^ (-(q.val : ℤ)) else 0 := by rfl

theorem decodeUnitComplex_apply (b : ℕ) (bits : Fin (2 * (b + 2)) → Bool) :
    decodeUnitComplex b bits =
      (decodeUnitReal b (fun i : Fin (b + 2) ↦ bits ⟨i.val, by omega⟩) : ℂ) +
        Complex.I *
          (decodeUnitReal b (fun i : Fin (b + 2) ↦ bits ⟨i.val + (b + 2), by omega⟩) : ℂ) := by
  rfl

theorem SparseAccess.approxMatrix_apply {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (j k : Fin m → Bool) :
    sa.approxMatrix j k = (scale : ℂ) * decodeUnitComplex b (sa.entryBits j k) := by rfl

theorem SparseAccess.oracleF_eq_ofPerm {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    sa.oracleF = Cslib.Quantum.Gate.ofPerm sa.oracleFPerm := by rfl

theorem SparseAccess.oracleM_eq_ofPerm {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    sa.oracleM = Cslib.Quantum.Gate.ofPerm sa.oracleMPerm := by rfl

theorem SparseAccess.oracleFPerm_apply {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (u : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    sa.oracleFPerm u i =
      if h : i.val < m then u i
      else sa.colIndex (fun r : Fin m ↦ u ⟨r.val, by omega⟩)
        (fun r : Fin m ↦ u ⟨r.val + m, by omega⟩) ⟨i.val - m, by omega⟩ := by
  unfold SparseAccess.oracleFPerm
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.prodCongrRight_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.refl_apply, Fin.appendEquiv_symm_apply, Fin.appendEquiv_apply, Fin.append,
    Function.comp_apply, finCongr_apply]
  by_cases hi : i.val < m
  · simp only [hi, ↓reduceDIte, Fin.addCases]
    split_ifs with hlt
    · congr 1
    · simp at hlt; omega
  · simp only [hi, ↓reduceDIte, Fin.addCases]
    split_ifs with hlt
    · simp at hlt; omega
    · simp only [eqRec_eq_cast, cast_eq]
      have harg1 : (fun r : Fin m ↦
          u ((finCongr (by omega : 2 * m = m + m)).symm (Fin.castAdd m r))) =
          fun r : Fin m ↦ u ⟨r.val, by omega⟩ := by ext r; rfl
      have harg2 : (fun r : Fin m ↦
          u ((finCongr (by omega : 2 * m = m + m)).symm (Fin.natAdd m r))) =
          fun r : Fin m ↦ u ⟨r.val + m, by omega⟩ := by
        ext r; congr 1; ext; simp [add_comm]
      rw [harg1, harg2]
      rfl

theorem SparseAccess.oracleMPerm_apply {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (u : Fin (2 * m + 2 * (b + 2)) → Bool) (i : Fin (2 * m + 2 * (b + 2))) :
    sa.oracleMPerm u i =
      if h : i.val < 2 * m then u i
      else u i + sa.entryBits (fun r : Fin m ↦ u ⟨r.val, by omega⟩)
        (fun r : Fin m ↦ u ⟨r.val + m, by omega⟩) ⟨i.val - 2 * m, by omega⟩ := by
  unfold SparseAccess.oracleMPerm
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.prodCongrRight_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Fin.appendEquiv_symm_apply, Fin.appendEquiv_apply, Fin.append, Prod.map_apply,
    Function.comp_apply, Equiv.coe_addRight]
  by_cases hi : i.val < 2 * m
  · simp only [hi, ↓reduceDIte, Fin.addCases, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Fin.appendEquiv_apply, Fin.append, Function.comp_apply]
    split_ifs with hlt
    · congr 1
    · simp only [eqRec_eq_cast, cast_eq]
      congr 1; ext; simp
  · simp only [hi, ↓reduceDIte, Fin.addCases, eqRec_eq_cast, cast_eq, Pi.add_apply]
    have harg1 : (fun r : Fin m ↦ u (Fin.castAdd (2 * (b + 2))
        ((finCongr (by omega : 2 * m = m + m)).symm (Fin.castAdd m r)))) =
        fun r : Fin m ↦ u ⟨r.val, by omega⟩ := by ext r; rfl
    have harg2 : (fun r : Fin m ↦ u (Fin.castAdd (2 * (b + 2))
        ((finCongr (by omega : 2 * m = m + m)).symm (Fin.natAdd m r)))) =
        fun r : Fin m ↦ u ⟨r.val + m, by omega⟩ := by
      ext r; congr 1; ext; simp [add_comm]
    rw [harg1, harg2]
    congr 1
    congr 1; ext; simp

/-- A unitary matrix preserves the Euclidean `ℓ²` norm under `Matrix.toEuclideanCLM`. -/
theorem norm_toEuclideanCLM_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v‖ = ‖v‖ := by
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hinner : inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v) = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.ofLp_toEuclideanCLM, star_mulVec]
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, hUhU, vecMul_one, dotProduct_comm]
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v)
  have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  have hc : ((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v‖ ^ 2 : ℝ) : ℂ) =
      ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using h1.symm.trans (hinner.trans h2)
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v‖ ^ 2 = ‖v‖ ^ 2 :=
    Complex.ofReal_injective hc
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v), norm_nonneg v]

/-- A unitary matrix has operator norm at most `1` on `EuclideanSpace ℂ ι`. -/
theorem opNorm_toEuclideanCLM_le_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, norm_toEuclideanCLM_of_mem_unitaryGroup hU v]

end Papers.arxiv_2212_13969
