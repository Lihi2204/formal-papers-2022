module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2211_06294.FloquetBloch

/-!
# Unit-Cell Bloch Matrices, `J`-Unitarity, and Progressive Covariance

This module formalizes the complex unit-cell compatibility, shift, stiffness, chain, and block
phase-shift matrices, `J`-unitarity, and progressive modulation covariance from Section 3.5
(lines 467--509) of Nassar, Norris, and Huang (`arXiv:2211.06294v1`) under standard Lean axioms.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Complex
open scoped ComplexOrder Fin.NatCast Matrix

noncomputable section

private theorem matrix_map_ofReal_mul' {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem matrix_map_ofReal_fromBlocks' {m n p q : Type*}
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (C : Matrix n p ℝ) (D : Matrix n q ℝ) :
    (Matrix.fromBlocks A B C D).map Complex.ofReal =
      Matrix.fromBlocks (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) :=
  Matrix.fromBlocks_map A B C D Complex.ofReal

private theorem cmatrix_eq_of_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : ∀ j i, (A *ᵥ Pi.single j 1) i = (B *ᵥ Pi.single j 1) i) :
    A = B := by
  ext i j; simpa [Matrix.mulVec_single, mul_one] using h j i

private theorem val_fin_add_one {N : ℕ} [NeZero N] (i : Fin N) :
    ((i + 1 : Fin N) : ℕ) = if (i : ℕ) + 1 = N then 0 else (i : ℕ) + 1 := by
  have hN : 0 < N := NeZero.pos N
  by_cases h1 : N = 1
  · subst h1; have : (i : ℕ) = 0 := by omega
    simp
  · have hv1 : ((1 : Fin N) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, hv1]
    split_ifs with heq
    · rw [heq, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)

private theorem fin_add_one_eq_zero_iff {Z : ℕ} [NeZero Z] (i : Fin Z) :
    i + 1 = 0 ↔ (i : ℕ) + 1 = Z := by
  rw [Fin.ext_iff, Fin.val_zero, val_fin_add_one]
  split_ifs with h <;> simp [h]

private theorem fin_add_one_val_eq_zero_iff {Z : ℕ} [NeZero Z] (i : Fin Z) :
    ((i + 1 : Fin Z) : ℕ) = 0 ↔ (i : ℕ) + 1 = Z := by
  rw [← fin_add_one_eq_zero_iff (Z := Z) i, Fin.ext_iff, Fin.val_zero]

private theorem fin_sub_one_val_add_one_eq_iff {Z : ℕ} [NeZero Z] (i : Fin Z) :
    ((i - 1 : Fin Z) : ℕ) + 1 = Z ↔ (i : ℕ) = 0 := by
  rw [← fin_add_one_eq_zero_iff (Z := Z) (i - 1), sub_add_cancel, Fin.ext_iff, Fin.val_zero]

private theorem star_mul_self_of_norm_eq_one {Q : ℂ} (hQ : ‖Q‖ = 1) :
    starRingEnd ℂ Q * Q = 1 := by
  have h : Q * starRingEnd ℂ Q = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hQ, one_pow, Complex.ofReal_one]
  rwa [mul_comm] at h

private theorem star_eq_inv_of_norm_eq_one {Q : ℂ} (hQ : ‖Q‖ = 1) : starRingEnd ℂ Q = Q⁻¹ :=
  eq_inv_of_mul_eq_one_left (star_mul_self_of_norm_eq_one hQ)

/-! ### Unit-Cell Bloch Matrices, `J`-Unitarity, and Progressive Covariance -/

section UnitCellMatrices

/-- Complex unit-cell compatibility matrix `A(Q)` of size `Z × Z` encoding `u_Z = Q u_0`. -/
def blochCompatMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) : Matrix (Fin Z) (Fin Z) ℂ :=
  Matrix.of fun (i j : Fin Z) ↦
    (if j = i + 1 then (if (i : ℕ) + 1 = Z then Q else 1) else 0) - (if j = i then 1 else 0)

theorem blochCompatMatrix_def (Z : ℕ) [NeZero Z] (Q : ℂ) :
    blochCompatMatrix Z Q = Matrix.of fun (i j : Fin Z) ↦
      (if j = i + 1 then (if (i : ℕ) + 1 = Z then Q else 1) else 0) - (if j = i then 1 else 0) :=
  by rfl

@[simp, grind =] theorem blochCompatMatrix_apply (Z : ℕ) [NeZero Z] (Q : ℂ) (i j : Fin Z) :
    blochCompatMatrix Z Q i j =
      (if j = i + 1 then (if (i : ℕ) + 1 = Z then Q else 1) else 0) - (if j = i then 1 else 0) :=
  by rfl

theorem blochCompatMatrix_one (Z : ℕ) [NeZero Z] :
    blochCompatMatrix Z 1 = (compatMatrix Z).map Complex.ofReal := by
  ext i j
  simp only [blochCompatMatrix_apply, Matrix.map_apply, compatMatrix_apply, Complex.ofReal_sub,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  split_ifs <;> rfl

theorem blochCompatMatrix_conj (Z : ℕ) [NeZero Z] (Q : ℂ) :
    blochCompatMatrix Z (starRingEnd ℂ Q) = (blochCompatMatrix Z Q).map (starRingEnd ℂ) := by
  ext i j; simp only [blochCompatMatrix_apply, Matrix.map_apply, map_sub]; split_ifs <;> simp

@[simp] theorem blochCompatMatrix_mulVec_apply (Z : ℕ) [NeZero Z] (Q : ℂ) (u : Fin Z → ℂ)
    (i : Fin Z) :
    (blochCompatMatrix Z Q *ᵥ u) i = (if (i : ℕ) + 1 = Z then Q else 1) * u (i + 1) - u i := by
  simp [Matrix.mulVec, dotProduct, blochCompatMatrix_apply, sub_mul, ite_mul]

/-- Complex unit-cell cyclic shift matrix `S(Q)` of size `Z × Z` with `(0, Z - 1)` entry `Q^*`. -/
def blochShiftMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) : Matrix (Fin Z) (Fin Z) ℂ :=
  Matrix.of fun (i j : Fin Z) ↦
    if j = i - 1 then (if (i : ℕ) = 0 then starRingEnd ℂ Q else 1) else 0

theorem blochShiftMatrix_def (Z : ℕ) [NeZero Z] (Q : ℂ) :
    blochShiftMatrix Z Q = Matrix.of fun (i j : Fin Z) ↦
      if j = i - 1 then (if (i : ℕ) = 0 then starRingEnd ℂ Q else 1) else 0 := by rfl

@[simp, grind =] theorem blochShiftMatrix_apply (Z : ℕ) [NeZero Z] (Q : ℂ) (i j : Fin Z) :
    blochShiftMatrix Z Q i j =
      if j = i - 1 then (if (i : ℕ) = 0 then starRingEnd ℂ Q else 1) else 0 := by rfl

theorem blochShiftMatrix_one (Z : ℕ) [NeZero Z] :
    blochShiftMatrix Z 1 = (shiftMatrix Z).map Complex.ofReal := by
  ext i j; simp [blochShiftMatrix_apply, shiftMatrix_apply]; split_ifs <;> rfl

theorem blochShiftMatrix_conj (Z : ℕ) [NeZero Z] (Q : ℂ) :
    blochShiftMatrix Z (starRingEnd ℂ Q) = (blochShiftMatrix Z Q).map (starRingEnd ℂ) := by
  ext i j; simp only [blochShiftMatrix_apply, Matrix.map_apply]; split_ifs <;> simp

@[simp] theorem blochShiftMatrix_mulVec_apply (Z : ℕ) [NeZero Z] (Q : ℂ) (u : Fin Z → ℂ)
    (i : Fin Z) :
    (blochShiftMatrix Z Q *ᵥ u) i = (if (i : ℕ) = 0 then starRingEnd ℂ Q else 1) * u (i - 1) := by
  simp [Matrix.mulVec, dotProduct, blochShiftMatrix_apply, ite_mul]

@[simp] theorem blochShiftMatrix_conjTranspose_mulVec_apply (Z : ℕ) [NeZero Z] (Q : ℂ)
    (u : Fin Z → ℂ) (i : Fin Z) :
    ((blochShiftMatrix Z Q)ᴴ *ᵥ u) i = (if (i : ℕ) + 1 = Z then Q else 1) * u (i + 1) := by
  have h1 : ∀ j : Fin Z, (blochShiftMatrix Z Q)ᴴ i j * u j =
      if j = i + 1 then (if (j : ℕ) = 0 then Q else 1) * u j else 0 := fun j ↦ by
    have hidx : i = j - 1 ↔ j = i + 1 := by rw [eq_sub_iff_add_eq, eq_comm]
    simp only [Matrix.conjTranspose_apply, blochShiftMatrix_apply, hidx]
    split_ifs <;> simp
  simp_rw [Matrix.mulVec, dotProduct, h1]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have heq := fin_add_one_val_eq_zero_iff (Z := Z) i
  by_cases hi : (i : ℕ) + 1 = Z <;> simp [hi, heq.2, mt heq.1]

/-- Exact relation `blochCompatMatrix Z Q = (blochShiftMatrix Z Q)ᴴ - 1`. -/
theorem blochCompatMatrix_eq_conjTranspose_sub_one (Z : ℕ) [NeZero Z] (Q : ℂ) :
    blochCompatMatrix Z Q = (blochShiftMatrix Z Q)ᴴ - 1 := by
  refine cmatrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, blochCompatMatrix_mulVec_apply,
    blochShiftMatrix_conjTranspose_mulVec_apply]

theorem blochShiftMatrix_mul_conjTranspose (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    blochShiftMatrix Z Q * (blochShiftMatrix Z Q)ᴴ = 1 := by
  refine cmatrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [← Matrix.mulVec_mulVec, blochShiftMatrix_mulVec_apply,
    blochShiftMatrix_conjTranspose_mulVec_apply, sub_add_cancel, Matrix.one_mulVec]
  have h := fin_sub_one_val_add_one_eq_iff (Z := Z) i
  by_cases hi : (i : ℕ) = 0
  · simp [hi, h.2 hi, ← mul_assoc, star_mul_self_of_norm_eq_one hQ]
  · simp [hi, mt h.1 hi]

theorem blochShiftMatrix_conjTranspose_mul (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    (blochShiftMatrix Z Q)ᴴ * blochShiftMatrix Z Q = 1 := by
  refine cmatrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [← Matrix.mulVec_mulVec, blochShiftMatrix_conjTranspose_mulVec_apply,
    blochShiftMatrix_mulVec_apply, add_sub_cancel_right, Matrix.one_mulVec]
  have h := fin_add_one_val_eq_zero_iff (Z := Z) i
  by_cases hi : (i : ℕ) + 1 = Z
  · simp only [hi, ↓reduceIte, h.2 hi]
    rw [← mul_assoc, mul_comm Q _, star_mul_self_of_norm_eq_one hQ, one_mul]
  · simp [hi, mt h.1 hi]

theorem blochShiftMatrix_mem_unitaryGroup (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    blochShiftMatrix Z Q ∈ Matrix.unitaryGroup (Fin Z) ℂ :=
  Matrix.mem_unitaryGroup_iff.2 (blochShiftMatrix_mul_conjTranspose Z hQ)

theorem blochShiftMatrix_mul_blochCompatMatrix (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    blochShiftMatrix Z Q * blochCompatMatrix Z Q =
      blochCompatMatrix Z Q * blochShiftMatrix Z Q := by
  rw [blochCompatMatrix_eq_conjTranspose_sub_one, Matrix.mul_sub, Matrix.sub_mul,
    blochShiftMatrix_mul_conjTranspose Z hQ, blochShiftMatrix_conjTranspose_mul Z hQ,
    Matrix.mul_one, Matrix.one_mul]

theorem blochShiftMatrix_conjTranspose_mul_blochCompatMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) :
    (blochShiftMatrix Z Q)ᴴ * blochCompatMatrix Z Q =
      blochCompatMatrix Z Q * (blochShiftMatrix Z Q)ᴴ := by
  rw [blochCompatMatrix_eq_conjTranspose_sub_one, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul]

private theorem blochShiftMatrix_conjTranspose_pow_mulVec_of_le (Z : ℕ) [NeZero Z] (Q : ℂ)
    {r : ℕ} (hr : r ≤ Z) (u : Fin Z → ℂ) (i : Fin Z) :
    ((blochShiftMatrix Z Q)ᴴ ^ r *ᵥ u) i =
      (if Z ≤ (i : ℕ) + r then Q else 1) * u (i + (Nat.cast r : Fin Z)) := by
  induction r generalizing i with
  | zero =>
      have hlt : ¬ Z ≤ (i : ℕ) + 0 := by omega
      rw [pow_zero, Matrix.one_mulVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), Nat.cast_zero,
        add_zero, one_mul]
  | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, blochShiftMatrix_conjTranspose_mulVec_apply,
        ih (Nat.le_of_succ_le hr), ← mul_assoc,
        show i + 1 + (Nat.cast r : Fin Z) = i + (Nat.cast (r + 1) : Fin Z) by
          rw [Nat.cast_add, Nat.cast_one]; abel]
      congr 1; rw [val_fin_add_one]
      have hiLt : (i : ℕ) < Z := i.isLt
      by_cases hi : (i : ℕ) + 1 = Z
      · have h1 : ¬ Z ≤ r := by omega
        have h2 : Z ≤ (i : ℕ) + (r + 1) := by omega
        simp only [hi, ↓reduceIte, zero_add]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), mul_one]
      · simp only [hi, ↓reduceIte, one_mul]
        congr 1; simp only [show (i : ℕ) + 1 + r = (i : ℕ) + (r + 1) by omega]

/-- Power identity: `(blochShiftMatrix Z Q)ᴴ ^ Z = Q • 1`. -/
theorem blochShiftMatrix_conjTranspose_pow_self (Z : ℕ) [NeZero Z] (Q : ℂ) :
    (blochShiftMatrix Z Q)ᴴ ^ Z = Q • (1 : Matrix (Fin Z) (Fin Z) ℂ) := by
  refine cmatrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [blochShiftMatrix_conjTranspose_pow_mulVec_of_le Z Q le_rfl,
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left Z (i : ℕ)) h,
    show (Nat.cast Z : Fin Z) = 0 by ext; simp, add_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

theorem blochShiftMatrix_pow_self (Z : ℕ) [NeZero Z] (Q : ℂ) :
    blochShiftMatrix Z Q ^ Z = (starRingEnd ℂ Q) • (1 : Matrix (Fin Z) (Fin Z) ℂ) := by
  simpa [Matrix.conjTranspose_pow, Matrix.conjTranspose_smul, Matrix.conjTranspose_one] using
    congrArg Matrix.conjTranspose (blochShiftMatrix_conjTranspose_pow_self Z Q)

theorem blochShiftMatrix_pow_self_of_norm_eq_one (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    blochShiftMatrix Z Q ^ Z = Q⁻¹ • (1 : Matrix (Fin Z) (Fin Z) ℂ) := by
  rw [blochShiftMatrix_pow_self, star_eq_inv_of_norm_eq_one hQ]

theorem det_blochShiftMatrix_sq (Z : ℕ) [NeZero Z] (Q : ℂ) :
    (blochShiftMatrix Z Q).det ^ 2 = (starRingEnd ℂ Q) ^ 2 := by
  have hfac : blochShiftMatrix Z Q =
      Matrix.diagonal (fun i : Fin Z ↦ if (i : ℕ) = 0 then starRingEnd ℂ Q else 1) *
        (shiftMatrix Z).map Complex.ofReal := by
    ext i j
    simp only [blochShiftMatrix_apply, Matrix.diagonal_mul, Matrix.map_apply, shiftMatrix_apply,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    split_ifs <;> simp
  have hdetS : ((shiftMatrix Z).map Complex.ofReal).det ^ 2 = 1 := by
    have hd := congrArg Matrix.det (by
      rw [← matrix_map_ofReal_mul', shiftMatrix_mul_transpose]
      exact Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one :
      (shiftMatrix Z).map Complex.ofReal * ((shiftMatrix Z)ᵀ).map Complex.ofReal = 1)
    rwa [Matrix.det_mul, Matrix.det_one,
      show ((shiftMatrix Z)ᵀ).map Complex.ofReal = ((shiftMatrix Z).map Complex.ofReal)ᵀ by
        ext i j; simp, Matrix.det_transpose, ← sq] at hd
  have h0 : (∏ i : Fin Z, if (i : ℕ) = 0 then starRingEnd ℂ Q else 1) = starRingEnd ℂ Q := by
    refine (Finset.prod_eq_single (0 : Fin Z) (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hi
  rw [hfac, Matrix.det_mul, mul_pow, hdetS, mul_one, Matrix.det_diagonal, h0]

/-- Complex unit-cell stiffness matrix `K(Q) = A(Q)ᴴ diag(k) A(Q)` of size `Z × Z`. -/
def blochStiffMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) (k : Fin Z → ℝ) : Matrix (Fin Z) (Fin Z) ℂ :=
  (blochCompatMatrix Z Q)ᴴ * Matrix.diagonal (fun i ↦ (k i : ℂ)) * blochCompatMatrix Z Q

theorem blochStiffMatrix_def (Z : ℕ) [NeZero Z] (Q : ℂ) (k : Fin Z → ℝ) :
    blochStiffMatrix Z Q k =
      (blochCompatMatrix Z Q)ᴴ * Matrix.diagonal (fun i ↦ (k i : ℂ)) *
        blochCompatMatrix Z Q := by rfl

@[simp, grind =] theorem blochStiffMatrix_apply (Z : ℕ) [NeZero Z] (Q : ℂ) (k : Fin Z → ℝ)
    (i j : Fin Z) :
    blochStiffMatrix Z Q k i j = ((blochCompatMatrix Z Q)ᴴ * Matrix.diagonal (fun r ↦ (k r : ℂ)) *
      blochCompatMatrix Z Q) i j := by rfl

theorem blochStiffMatrix_one (Z : ℕ) [NeZero Z] (k : Fin Z → ℝ) :
    blochStiffMatrix Z 1 k = (stiffMatrix k).map Complex.ofReal := by
  rw [blochStiffMatrix_def, stiffMatrix_def, blochCompatMatrix_one,
    show ((compatMatrix Z).map Complex.ofReal)ᴴ = ((compatMatrix Z)ᵀ).map Complex.ofReal by
      ext i j; simp,
    show Matrix.diagonal (fun i ↦ (k i : ℂ)) = (Matrix.diagonal k).map Complex.ofReal by
      ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> rfl,
    ← matrix_map_ofReal_mul', ← matrix_map_ofReal_mul']

theorem blochStiffMatrix_conj (Z : ℕ) [NeZero Z] (Q : ℂ) (k : Fin Z → ℝ) :
    blochStiffMatrix Z (starRingEnd ℂ Q) k = (blochStiffMatrix Z Q k).map (starRingEnd ℂ) := by
  rw [blochStiffMatrix_def, blochStiffMatrix_def, blochCompatMatrix_conj,
    show ((blochCompatMatrix Z Q).map (starRingEnd ℂ))ᴴ =
      ((blochCompatMatrix Z Q)ᴴ).map (starRingEnd ℂ) by ext i j; simp]
  conv_lhs =>
    rw [show Matrix.diagonal (fun i ↦ (k i : ℂ)) =
      (Matrix.diagonal (fun i ↦ (k i : ℂ))).map (starRingEnd ℂ) by
        ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp]
  simp only [← Matrix.map_mul (f := starRingEnd ℂ)]

theorem isHermitian_blochStiffMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) (k : Fin Z → ℝ) :
    (blochStiffMatrix Z Q k).IsHermitian := by
  rw [Matrix.IsHermitian, blochStiffMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    show Matrix.diagonal (star fun i ↦ (k i : ℂ)) = Matrix.diagonal fun i ↦ (k i : ℂ) by
      ext i j; simp [Matrix.diagonal_apply],
    Matrix.mul_assoc]

theorem dotProduct_blochStiffMatrix_mulVec (Z : ℕ) [NeZero Z] (Q : ℂ) (k : Fin Z → ℝ)
    (u : Fin Z → ℂ) :
    star u ⬝ᵥ (blochStiffMatrix Z Q k *ᵥ u) =
      ∑ i : Fin Z, (k i : ℂ) * (star ((blochCompatMatrix Z Q *ᵥ u) i) *
        (blochCompatMatrix Z Q *ᵥ u) i) := by
  rw [blochStiffMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, mul_left_comm]

theorem posSemidef_blochStiffMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) {k : Fin Z → ℝ}
    (hk : ∀ i, 0 ≤ k i) : (blochStiffMatrix Z Q k).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2
    ⟨isHermitian_blochStiffMatrix Z Q k, fun u ↦ ?_⟩
  rw [dotProduct_blochStiffMatrix_mulVec]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Complex.zero_le_real.2 (hk i)) ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  exact Complex.zero_le_real.2 (sq_nonneg _)

/-- Unit-cell `2Z × 2Z` complex generator matrix `A(Q, m, k) = [[0, M⁻¹], [-K(Q), 0]]`. -/
def blochChainMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ) :
    Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
  Matrix.fromBlocks 0 ((massMatrix m)⁻¹.map Complex.ofReal) (-blochStiffMatrix Z Q k) 0

theorem blochChainMatrix_def (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ) :
    blochChainMatrix Z Q m k =
      Matrix.fromBlocks 0 ((massMatrix m)⁻¹.map Complex.ofReal) (-blochStiffMatrix Z Q k) 0 :=
  by rfl

@[simp, grind =] theorem blochChainMatrix_apply (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ)
    (i j : Fin Z ⊕ Fin Z) :
    blochChainMatrix Z Q m k i j = Matrix.fromBlocks 0 ((massMatrix m)⁻¹.map Complex.ofReal)
      (-blochStiffMatrix Z Q k) 0 i j := by rfl

@[simp] theorem blochChainMatrix_toBlocks₁₁ (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ) :
    (blochChainMatrix Z Q m k).toBlocks₁₁ = 0 := by rfl

@[simp] theorem blochChainMatrix_toBlocks₁₂ (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ) :
    (blochChainMatrix Z Q m k).toBlocks₁₂ = (massMatrix m)⁻¹.map Complex.ofReal := by rfl

@[simp] theorem blochChainMatrix_toBlocks₂₁ (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ) :
    (blochChainMatrix Z Q m k).toBlocks₂₁ = -blochStiffMatrix Z Q k := by rfl

@[simp] theorem blochChainMatrix_toBlocks₂₂ (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ) :
    (blochChainMatrix Z Q m k).toBlocks₂₂ = 0 := by rfl

theorem blochChainMatrix_one (Z : ℕ) [NeZero Z] (m k : Fin Z → ℝ) :
    blochChainMatrix Z 1 m k = (chainMatrix m k).map Complex.ofReal := by
  rw [blochChainMatrix_def, chainMatrix_eq_fromBlocks, matrix_map_ofReal_fromBlocks',
    blochStiffMatrix_one]; simp [Matrix.map_neg]

theorem blochChainMatrix_conj (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ) :
    blochChainMatrix Z (starRingEnd ℂ Q) m k = (blochChainMatrix Z Q m k).map (starRingEnd ℂ) := by
  rw [blochChainMatrix_def, blochChainMatrix_def, Matrix.fromBlocks_map, blochStiffMatrix_conj,
    show ((massMatrix m)⁻¹.map Complex.ofReal).map (starRingEnd ℂ) =
      (massMatrix m)⁻¹.map Complex.ofReal by ext i j; simp]
  simp [Matrix.map_neg]

@[simp] theorem trace_blochChainMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ) :
    (blochChainMatrix Z Q m k).trace = 0 := by
  rw [blochChainMatrix_def]; simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- **`J`-anti-Hermiticity**: `Aᴴ * J_ℂ + J_ℂ * A = 0` for `A = blochChainMatrix Z Q m k`. -/
theorem blochChainMatrix_J_antiHermitian (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : Fin Z → ℝ) :
    (blochChainMatrix Z Q m k)ᴴ * Matrix.J (Fin Z) ℂ +
      Matrix.J (Fin Z) ℂ * blochChainMatrix Z Q m k = 0 := by
  have hM : ((massMatrix m)⁻¹.map Complex.ofReal)ᴴ = (massMatrix m)⁻¹.map Complex.ofReal := by
    have hsym : (massMatrix m)⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_massMatrix m).eq]
    ext i j; simp [hsym.apply i j]
  rw [blochChainMatrix_def, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_neg, (isHermitian_blochStiffMatrix Z Q k).eq, hM, Matrix.J,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp [Matrix.fromBlocks_zero]

/-- Unit-cell `2Z × 2Z` complex block shift matrix `𝐒(Q) = diag(S(Q), S(Q))`. -/
def blochPhaseShift (Z : ℕ) [NeZero Z] (Q : ℂ) : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
  Matrix.fromBlocks (blochShiftMatrix Z Q) 0 0 (blochShiftMatrix Z Q)

theorem blochPhaseShift_def (Z : ℕ) [NeZero Z] (Q : ℂ) :
    blochPhaseShift Z Q = Matrix.fromBlocks (blochShiftMatrix Z Q) 0 0 (blochShiftMatrix Z Q) :=
  by rfl

@[simp, grind =] theorem blochPhaseShift_apply (Z : ℕ) [NeZero Z] (Q : ℂ) (i j : Fin Z ⊕ Fin Z) :
    blochPhaseShift Z Q i j =
      Matrix.fromBlocks (blochShiftMatrix Z Q) 0 0 (blochShiftMatrix Z Q) i j := by rfl

theorem blochPhaseShift_one (Z : ℕ) [NeZero Z] :
    blochPhaseShift Z 1 = (phaseShift Z).map Complex.ofReal := by
  rw [blochPhaseShift_def, phaseShift_def, matrix_map_ofReal_fromBlocks', blochShiftMatrix_one]
  simp

theorem blochPhaseShift_conj (Z : ℕ) [NeZero Z] (Q : ℂ) :
    blochPhaseShift Z (starRingEnd ℂ Q) = (blochPhaseShift Z Q).map (starRingEnd ℂ) := by
  rw [blochPhaseShift_def, blochPhaseShift_def, Matrix.fromBlocks_map, blochShiftMatrix_conj]
  simp

/-- Complex `J`-unitarity predicate `Mᴴ * J_ℂ * M = J_ℂ`. -/
def IsJUnitary {N : ℕ} (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Prop :=
  Mᴴ * Matrix.J (Fin N) ℂ * M = Matrix.J (Fin N) ℂ

theorem isJUnitary_def {N : ℕ} (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    IsJUnitary M = (Mᴴ * Matrix.J (Fin N) ℂ * M = Matrix.J (Fin N) ℂ) := by rfl

@[simp, grind =] theorem isJUnitary_iff {N : ℕ} (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    IsJUnitary M ↔ Mᴴ * Matrix.J (Fin N) ℂ * M = Matrix.J (Fin N) ℂ := by rfl

theorem isJUnitary_one (N : ℕ) :
    IsJUnitary (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) := by rw [isJUnitary_iff]; simp

theorem IsJUnitary.mul {N : ℕ} {A B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (hA : IsJUnitary A) (hB : IsJUnitary B) : IsJUnitary (A * B) := by
  rw [isJUnitary_iff, Matrix.conjTranspose_mul]
  calc Bᴴ * Aᴴ * Matrix.J (Fin N) ℂ * (A * B)
      = Bᴴ * (Aᴴ * Matrix.J (Fin N) ℂ * A) * B := by simp only [Matrix.mul_assoc]
    _ = Matrix.J (Fin N) ℂ := by rw [(isJUnitary_iff A).1 hA, (isJUnitary_iff B).1 hB]

theorem IsJUnitary.pow {N : ℕ} {A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (hA : IsJUnitary A) (r : ℕ) : IsJUnitary (A ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact isJUnitary_one N
  | succ r ih => rw [pow_succ]; exact ih.mul hA

theorem IsJUnitary.inv_eq {N : ℕ} {M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (hM : IsJUnitary M) : M⁻¹ = -Matrix.J (Fin N) ℂ * Mᴴ * Matrix.J (Fin N) ℂ := by
  refine Matrix.inv_eq_left_inv ?_
  calc (-Matrix.J (Fin N) ℂ * Mᴴ * Matrix.J (Fin N) ℂ) * M
      = -Matrix.J (Fin N) ℂ * (Mᴴ * Matrix.J (Fin N) ℂ * M) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [(isJUnitary_iff M).1 hM, Matrix.neg_mul, Matrix.J_squared, neg_neg]

theorem blochPhaseShift_mem_unitaryGroup (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    blochPhaseShift Z Q ∈ Matrix.unitaryGroup (Fin Z ⊕ Fin Z) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blochPhaseShift_def,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
    blochShiftMatrix_mul_conjTranspose Z hQ]
  simp [Matrix.fromBlocks_one]

theorem blochPhaseShift_conjTranspose_mul (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    (blochPhaseShift Z Q)ᴴ * blochPhaseShift Z Q = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (blochPhaseShift_mem_unitaryGroup Z hQ)

theorem blochPhaseShift_mul_conjTranspose (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    blochPhaseShift Z Q * (blochPhaseShift Z Q)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 (blochPhaseShift_mem_unitaryGroup Z hQ)

theorem isJUnitary_blochPhaseShift (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    IsJUnitary (blochPhaseShift Z Q) := by
  rw [isJUnitary_iff, blochPhaseShift_def, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [blochShiftMatrix_conjTranspose_mul Z hQ]

theorem det_blochPhaseShift_conjTranspose (Z : ℕ) [NeZero Z] (Q : ℂ) :
    ((blochPhaseShift Z Q)ᴴ).det = Q ^ 2 := by
  have hS : ((blochShiftMatrix Z Q)ᴴ).det ^ 2 = Q ^ 2 := by
    simpa [Matrix.det_conjTranspose] using congrArg (starRingEnd ℂ) (det_blochShiftMatrix_sq Z Q)
  rw [blochPhaseShift_def, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.det_fromBlocks_zero₂₁, ← sq]
  exact hS

theorem blochPhaseShift_conjTranspose_pow_self (Z : ℕ) [NeZero Z] (Q : ℂ) :
    (blochPhaseShift Z Q)ᴴ ^ Z = Q • (1 : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ) := by
  have hblk : ∀ r : ℕ, (blochPhaseShift Z Q)ᴴ ^ r =
      Matrix.fromBlocks ((blochShiftMatrix Z Q)ᴴ ^ r) 0 0 ((blochShiftMatrix Z Q)ᴴ ^ r) := by
    intro r; induction r with
    | zero => simp [Matrix.fromBlocks_one]
    | succ r ih =>
        rw [pow_succ', ih, blochPhaseShift_def, Matrix.fromBlocks_conjTranspose,
          Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
        simp [pow_succ']
  rw [hblk Z, blochShiftMatrix_conjTranspose_pow_self]
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

theorem blochPhaseShift_pow_self (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1) :
    blochPhaseShift Z Q ^ Z = Q⁻¹ • (1 : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ) := by
  simpa [Matrix.conjTranspose_pow, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    star_eq_inv_of_norm_eq_one hQ] using
    congrArg Matrix.conjTranspose (blochPhaseShift_conjTranspose_pow_self Z Q)

private theorem blochShiftMatrix_mul_diagonal_mul_conjTranspose (Z : ℕ) [NeZero Z] {Q : ℂ}
    (hQ : ‖Q‖ = 1) {a : ℝ → Fin Z → ℝ} {τ : ℝ} (ha : IsProgCovariant a τ) (t : ℝ) :
    blochShiftMatrix Z Q * Matrix.diagonal (fun i ↦ (a t i : ℂ)) * (blochShiftMatrix Z Q)ᴴ =
      Matrix.diagonal (fun i ↦ (a (t + τ) i : ℂ)) := by
  refine cmatrix_eq_of_mulVec_single fun j i ↦ ?_
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    blochShiftMatrix_mulVec_apply, Matrix.mulVec_diagonal,
    blochShiftMatrix_conjTranspose_mulVec_apply, Matrix.mulVec_diagonal,
    (isProgCovariant_iff a τ).1 ha t i]
  have h := fin_sub_one_val_add_one_eq_iff (Z := Z) i
  by_cases hi : (i : ℕ) = 0
  · simp [hi, h.2 hi, mul_left_comm (a t (i - 1) : ℂ) Q _, ← mul_assoc,
      star_mul_self_of_norm_eq_one hQ]
  · simp [hi, mt h.1 hi]

/-- Unit-cell progressive covariance of `blochChainMatrix Z Q` when `‖Q‖ = 1`. -/
theorem blochChainMatrix_add_of_isProgCovariant (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1)
    {m k : ℝ → Fin Z → ℝ} {τ : ℝ} (hm : IsProgCovariant m τ) (hk : IsProgCovariant k τ)
    (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    blochChainMatrix Z Q (m (t + τ)) (k (t + τ)) =
      blochPhaseShift Z Q * blochChainMatrix Z Q (m t) (k t) * (blochPhaseShift Z Q)ᴴ := by
  have hm_inv : IsProgCovariant (fun s n ↦ (m s n)⁻¹) τ :=
    (isProgCovariant_iff _ τ).2 fun s n ↦ congrArg Inv.inv ((isProgCovariant_iff m τ).1 hm s n)
  have hdiag : ∀ f : Fin Z → ℝ,
      (Matrix.diagonal f).map Complex.ofReal = Matrix.diagonal fun i ↦ (f i : ℂ) := fun f ↦ by
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> rfl
  have hM : (massMatrix (m (t + τ)))⁻¹.map Complex.ofReal =
      blochShiftMatrix Z Q * ((massMatrix (m t))⁻¹.map Complex.ofReal) *
        (blochShiftMatrix Z Q)ᴴ := by
    rw [massMatrix_inv_eq_diagonal (hm0 (t + τ)), massMatrix_inv_eq_diagonal (hm0 t), hdiag, hdiag]
    exact (blochShiftMatrix_mul_diagonal_mul_conjTranspose Z hQ hm_inv t).symm
  have hK : blochStiffMatrix Z Q (k (t + τ)) =
      blochShiftMatrix Z Q * blochStiffMatrix Z Q (k t) * (blochShiftMatrix Z Q)ᴴ := by
    have hBt : (blochCompatMatrix Z Q)ᴴ * blochShiftMatrix Z Q =
        blochShiftMatrix Z Q * (blochCompatMatrix Z Q)ᴴ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose (blochShiftMatrix_conjTranspose_mul_blochCompatMatrix Z Q)
    have hCt := (blochShiftMatrix_conjTranspose_mul_blochCompatMatrix Z Q).symm
    calc blochStiffMatrix Z Q (k (t + τ))
        = (blochCompatMatrix Z Q)ᴴ *
            (blochShiftMatrix Z Q * Matrix.diagonal (fun i ↦ (k t i : ℂ)) *
              (blochShiftMatrix Z Q)ᴴ) * blochCompatMatrix Z Q := by
            rw [blochStiffMatrix_def, blochShiftMatrix_mul_diagonal_mul_conjTranspose Z hQ hk t]
      _ = ((blochCompatMatrix Z Q)ᴴ * blochShiftMatrix Z Q) *
            Matrix.diagonal (fun i ↦ (k t i : ℂ)) *
            ((blochShiftMatrix Z Q)ᴴ * blochCompatMatrix Z Q) := by simp only [Matrix.mul_assoc]
      _ = (blochShiftMatrix Z Q * (blochCompatMatrix Z Q)ᴴ) *
            Matrix.diagonal (fun i ↦ (k t i : ℂ)) *
            (blochCompatMatrix Z Q * (blochShiftMatrix Z Q)ᴴ) := by rw [hBt, ← hCt]
      _ = blochShiftMatrix Z Q * blochStiffMatrix Z Q (k t) * (blochShiftMatrix Z Q)ᴴ := by
            rw [blochStiffMatrix_def]; simp only [Matrix.mul_assoc]
  rw [blochChainMatrix_def, blochChainMatrix_def, blochPhaseShift_def,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [hM, hK]

end UnitCellMatrices

end

end Papers.arxiv_2211_06294
