module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Maldonado, "Frieze matrices and
   infinite frieze patterns with coefficients", arXiv:2207.04120 (v3),
   https://arxiv.org/abs/2207.04120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2207_04120.FriezeDeterminant

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Baur–Marsh `2 × n` Minor Matrices and Determinant Formulas

Formalization of Corollary 2.7 of Juan Pablo Maldonado,
*"Frieze matrices and infinite frieze patterns with coefficients"* (`arXiv:2207.04120v3`),
relating the determinant of the symmetric matrix of `2 × 2` column minors of a `2 × n` matrix to
its border and adjacent minors (Baur–Marsh `[BM, Theorem 1.1]`), proved under standard Lean axioms.

Because the paper places `\Delta_{ij}` in the lower triangle (`j ≤ i`) and
`\Delta_{ji} = -\Delta_{ij}` in the upper triangle (`i < j`),
`baurMarshMatrix X = -baurMarshUpperMatrix X`. We prove the universal commutative-ring determinant
identities for both conventions for all `n ≥ 1` (`det_baurMarshUpperMatrix` and
`det_baurMarshMatrix`), together with the generic `n = 3` refutation
`not_det_baurMarshMatrix_forall` and the concrete `2 × 3` witness `baurMarshCounterexampleThree`.
-/

public section

namespace Papers.arxiv_2207_04120

/-! ### `2 × 2` Column Minors and Symmetric Minor Matrices -/

/-- The `2 × 2` minor `\Delta_{ij} = X_{0,i} X_{1,j} - X_{1,i} X_{0,j}` determined by columns
`i` and `j` of a `2 × n` matrix `X`. -/
def minor2 {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S) (i j : Fin n) : S :=
  X 0 i * X 1 j - X 1 i * X 0 j

/-- Definitional unfolding of `minor2`. -/
theorem minor2_def {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S) :
    minor2 X = fun i j : Fin n ↦ X 0 i * X 1 j - X 1 i * X 0 j := by rfl

/-- Evaluation of `minor2` at column indices `i, j : Fin n`. -/
@[simp, grind =]
theorem minor2_apply {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S)
    (i j : Fin n) : minor2 X i j = X 0 i * X 1 j - X 1 i * X 0 j := by rfl

/-- Diagonal `2 × 2` column minors vanish: `\Delta_{ii} = 0`. -/
theorem minor2_self {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S) (i : Fin n) :
    minor2 X i i = 0 := by dsimp only [minor2]; ring

/-- Antisymmetry of `2 × 2` column minors: `\Delta_{ji} = -\Delta_{ij}`. -/
theorem minor2_swap {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S)
    (i j : Fin n) : minor2 X j i = -minor2 X i j := by dsimp only [minor2]; ring

/-- `minor2 X i j` agrees with the determinant of the `2 × 2` column submatrix `[X_i, X_j]`. -/
theorem minor2_eq_det_submatrix {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S)
    (i j : Fin n) : minor2 X i j = (X.submatrix id ![i, j]).det := by
  rw [Matrix.det_fin_two]
  simp only [minor2_apply, Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Three-term Plücker identity `\Delta_{ik} \Delta_{jl} = \Delta_{ij} \Delta_{kl} +
\Delta_{il} \Delta_{jk}` for `2 × 2` column minors of a `2 × n` matrix. -/
theorem minor2_plucker {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S)
    (i j k l : Fin n) :
    minor2 X i k * minor2 X j l = minor2 X i j * minor2 X k l + minor2 X i l * minor2 X j k := by
  dsimp only [minor2]; ring

/-- The paper's `n × n` symmetric minor matrix `A`, defined with `A_{ij} = \Delta_{ij}` for
`j ≤ i` (lower-triangular part) and `A_{ij} = \Delta_{ji}` for `i < j` (upper-triangular part). -/
def baurMarshMatrix {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S) :
    Matrix (Fin n) (Fin n) S :=
  fun i j ↦ if j ≤ i then minor2 X i j else minor2 X j i

/-- Definitional unfolding of `baurMarshMatrix`. -/
theorem baurMarshMatrix_def {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S) :
    baurMarshMatrix X = fun i j : Fin n ↦ if j ≤ i then minor2 X i j else minor2 X j i := by rfl

/-- Lower-triangular evaluation of `baurMarshMatrix` (`j ≤ i`). -/
@[simp, grind =]
theorem baurMarshMatrix_apply_of_ge {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) {i j : Fin n} (h : j ≤ i) :
    baurMarshMatrix X i j = minor2 X i j :=
  ite_eq_left h

/-- Upper-triangular evaluation of `baurMarshMatrix` (`i ≤ j`). -/
@[simp, grind =]
theorem baurMarshMatrix_apply_of_le {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) {i j : Fin n} (h : i ≤ j) :
    baurMarshMatrix X i j = minor2 X j i := by
  by_cases hji : j ≤ i
  · obtain rfl := le_antisymm h hji; exact ite_eq_left hji
  · exact ite_eq_right hji

/-- `baurMarshMatrix X` is symmetric. -/
theorem isSymm_baurMarshMatrix {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S) :
    (baurMarshMatrix X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    rcases le_total i j with hij | hji
    · rw [baurMarshMatrix_apply_of_le X hij, baurMarshMatrix_apply_of_ge X hij]
    · rw [baurMarshMatrix_apply_of_ge X hji, baurMarshMatrix_apply_of_le X hji]

/-- The upper-minor `n × n` symmetric matrix of Baur and Marsh, with entry `\Delta_{ij}` for
`i ≤ j` and `\Delta_{ji}` for `j < i`. -/
def baurMarshUpperMatrix {S : Type*} [CommRing S] {n : ℕ} (X : Matrix (Fin 2) (Fin n) S) :
    Matrix (Fin n) (Fin n) S :=
  fun i j ↦ if i ≤ j then minor2 X i j else minor2 X j i

/-- Definitional unfolding of `baurMarshUpperMatrix`. -/
theorem baurMarshUpperMatrix_def {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) :
    baurMarshUpperMatrix X = fun i j : Fin n ↦ if i ≤ j then minor2 X i j else minor2 X j i := by
  rfl

/-- Upper-triangular evaluation of `baurMarshUpperMatrix` (`i ≤ j`). -/
@[simp, grind =]
theorem baurMarshUpperMatrix_apply_of_le {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) {i j : Fin n} (h : i ≤ j) :
    baurMarshUpperMatrix X i j = minor2 X i j :=
  ite_eq_left h

/-- Lower-triangular evaluation of `baurMarshUpperMatrix` (`j ≤ i`). -/
@[simp, grind =]
theorem baurMarshUpperMatrix_apply_of_ge {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) {i j : Fin n} (h : j ≤ i) :
    baurMarshUpperMatrix X i j = minor2 X j i := by
  by_cases hij : i ≤ j
  · obtain rfl := le_antisymm hij h; exact ite_eq_left hij
  · exact ite_eq_right hij

/-- `baurMarshUpperMatrix X` is symmetric. -/
theorem isSymm_baurMarshUpperMatrix {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) :
    (baurMarshUpperMatrix X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    rcases le_total i j with hij | hji
    · rw [baurMarshUpperMatrix_apply_of_le X hij, baurMarshUpperMatrix_apply_of_ge X hij]
    · rw [baurMarshUpperMatrix_apply_of_ge X hji, baurMarshUpperMatrix_apply_of_le X hji]

/-- The paper's lower-minor matrix `baurMarshMatrix X` is the negation of
`baurMarshUpperMatrix X`. -/
theorem baurMarshMatrix_eq_neg_baurMarshUpperMatrix {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) :
    baurMarshMatrix X = -baurMarshUpperMatrix X := by
  ext i j
  rcases le_total i j with hij | hji
  · rw [baurMarshMatrix_apply_of_le X hij, Matrix.neg_apply,
      baurMarshUpperMatrix_apply_of_le X hij, minor2_swap X i j]
  · rw [baurMarshMatrix_apply_of_ge X hji, Matrix.neg_apply,
      baurMarshUpperMatrix_apply_of_ge X hji, minor2_swap X i j, neg_neg]

/-- The generic `2 × n` matrix of independent polynomial indeterminates `X_{r, c}` over `R`. -/
noncomputable def indeterminateMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin 2) (Fin n) (MvPolynomial (Fin 2 × Fin n) R) :=
  fun r c ↦ MvPolynomial.X (r, c)

/-- Definitional unfolding of `indeterminateMatrix`. -/
theorem indeterminateMatrix_def (R : Type*) [CommRing R] (n : ℕ) :
    indeterminateMatrix R n = fun (r : Fin 2) (c : Fin n) ↦
      (MvPolynomial.X (r, c) : MvPolynomial (Fin 2 × Fin n) R) := by rfl

/-- Evaluation of `indeterminateMatrix` at `(r, c)`. -/
@[simp, grind =]
theorem indeterminateMatrix_apply (R : Type*) [CommRing R] (n : ℕ) (r : Fin 2) (c : Fin n) :
    indeterminateMatrix R n r c = MvPolynomial.X (r, c) := by rfl

/-! ### Frieze Matrix Property and Closed-Form Determinants of Minor Matrices -/

/-- Whenever all off-diagonal `2 × 2` column minors of `X` are non-zero, `baurMarshUpperMatrix X`
is a frieze matrix. -/
theorem isFriezeMatrix_baurMarshUpperMatrix_of_minor2_ne_zero {S : Type*} [CommRing S] {n : ℕ}
    {X : Matrix (Fin 2) (Fin n) S} (h_nz : ∀ i j : Fin n, i ≠ j → minor2 X i j ≠ 0) :
    IsFriezeMatrix (baurMarshUpperMatrix X) where
  isSymm := isSymm_baurMarshUpperMatrix X
  eq_zero_iff i j := by
    constructor
    · intro h0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · rw [baurMarshUpperMatrix_apply_of_le X hij.le] at h0; exact h_nz i j hne h0
      · rw [baurMarshUpperMatrix_apply_of_ge X hji.le] at h0; exact h_nz j i (Ne.symm hne) h0
    · rintro rfl; rw [baurMarshUpperMatrix_apply_of_le X le_rfl, minor2_self]
  diamond i i' j j' hi' hj' hij := by
    have hij_nat : (i : ℕ) < (j : ℕ) := hij
    rw [baurMarshUpperMatrix_apply_of_le X hij.le,
      baurMarshUpperMatrix_apply_of_le X (Fin.le_def.mpr (by omega)),
      baurMarshUpperMatrix_apply_of_le X (Fin.le_def.mpr (by omega)),
      baurMarshUpperMatrix_apply_of_le X (Fin.le_def.mpr (by omega)),
      baurMarshUpperMatrix_apply_of_le X (Fin.le_def.mpr (by omega)),
      baurMarshUpperMatrix_apply_of_le X (Fin.le_def.mpr (by omega))]
    linear_combination minor2_plucker X i i' j j'

/-- Whenever all off-diagonal `2 × 2` column minors of `X` are non-zero, `baurMarshMatrix X` is a
frieze matrix. -/
theorem isFriezeMatrix_baurMarshMatrix_of_minor2_ne_zero {S : Type*} [CommRing S] {n : ℕ}
    {X : Matrix (Fin 2) (Fin n) S} (h_nz : ∀ i j : Fin n, i ≠ j → minor2 X i j ≠ 0) :
    IsFriezeMatrix (baurMarshMatrix X) := by
  rw [baurMarshMatrix_eq_neg_baurMarshUpperMatrix]
  exact (isFriezeMatrix_baurMarshUpperMatrix_of_minor2_ne_zero h_nz).neg

/-- Over any non-trivial commutative ring `R`, distinct columns of `indeterminateMatrix R n` have
non-zero `2 × 2` minor. -/
theorem minor2_indeterminateMatrix_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) :
    minor2 (indeterminateMatrix R n) i j ≠ 0 := by
  classical
  let v : Fin 2 × Fin n → R := fun p ↦ if p = (0, i) ∨ p = (1, j) then 1 else 0
  intro h0
  have heval := congr_arg (MvPolynomial.eval v) h0
  have h10 : ((1 : Fin 2), i) ≠ (0, i) := by simp
  have h1j : ((1 : Fin 2), i) ≠ (1, j) := by simp [hij]
  have h0i : ((0 : Fin 2), j) ≠ (0, i) := by simp [hij.symm]
  have h01 : ((0 : Fin 2), j) ≠ (1, j) := by simp
  simp only [minor2_apply, indeterminateMatrix_apply, map_sub, map_mul, MvPolynomial.eval_X,
    map_zero, v, true_or, or_true, ↓reduceIte, h10, h1j, h0i, h01, or_self, mul_one, mul_zero,
    sub_zero] at heval
  exact one_ne_zero heval

/-- Over any integral domain `R`, the upper-minor matrix of `indeterminateMatrix R n` mapped into
`FractionRing (MvPolynomial (Fin 2 × Fin n) R)` is a frieze matrix. -/
theorem isFriezeMatrix_baurMarshUpperMatrix_indeterminate_map (R : Type*) [CommRing R] [IsDomain R]
    (n : ℕ) :
    IsFriezeMatrix ((baurMarshUpperMatrix (indeterminateMatrix R n)).map
      (algebraMap (MvPolynomial (Fin 2 × Fin n) R)
        (FractionRing (MvPolynomial (Fin 2 × Fin n) R)))) :=
  (isFriezeMatrix_baurMarshUpperMatrix_of_minor2_ne_zero fun _ _ hij ↦
    minor2_indeterminateMatrix_ne_zero R hij).map_of_injective (IsFractionRing.injective _ _)

/-- Over any integral domain `R`, the lower-minor matrix `baurMarshMatrix (indeterminateMatrix R n)`
mapped into `FractionRing (MvPolynomial (Fin 2 × Fin n) R)` is a frieze matrix. -/
theorem isFriezeMatrix_baurMarshMatrix_indeterminate_map (R : Type*) [CommRing R] [IsDomain R]
    (n : ℕ) :
    IsFriezeMatrix ((baurMarshMatrix (indeterminateMatrix R n)).map
      (algebraMap (MvPolynomial (Fin 2 × Fin n) R)
        (FractionRing (MvPolynomial (Fin 2 × Fin n) R)))) :=
  (isFriezeMatrix_baurMarshMatrix_of_minor2_ne_zero fun _ _ hij ↦
    minor2_indeterminateMatrix_ne_zero R hij).map_of_injective (IsFractionRing.injective _ _)

/-- Closed-form determinant of `baurMarshUpperMatrix X` over `FractionRing R` (`0 < n`) when all
off-diagonal `2 × 2` minors are non-zero. -/
theorem det_baurMarshUpperMatrix_fractionRing {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {X : Matrix (Fin 2) (Fin n) (FractionRing R)} (hn : 0 < n)
    (h_nz : ∀ i j : Fin n, i ≠ j → minor2 X i j ≠ 0) :
    (baurMarshUpperMatrix X).det =
      -((-2 : FractionRing R) ^ ((n : ℤ) - 2)) *
        minor2 X ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
        ∏ i : Fin (n - 1), minor2 X ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  have hM := isFriezeMatrix_baurMarshUpperMatrix_of_minor2_ne_zero h_nz
  rw [hM.det_eq hn]
  have htop : baurMarshUpperMatrix X ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      minor2 X ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
    baurMarshUpperMatrix_apply_of_le X (Fin.mk_le_mk.mpr (by omega))
  have hprod : (∏ i : Fin (n - 1), subdiagX (baurMarshUpperMatrix X) i) =
      ∏ i : Fin (n - 1), minor2 X ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [subdiagX_apply, baurMarshUpperMatrix_apply_of_le X (Fin.mk_le_mk.mpr (by omega))]
  rw [htop, hprod]

/-- Signed determinant formula for `baurMarshMatrix X` over `FractionRing R` (`0 < n`) when all
off-diagonal `2 × 2` minors are non-zero. -/
theorem det_baurMarshMatrix_fractionRing_signed {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {X : Matrix (Fin 2) (Fin n) (FractionRing R)} (hn : 0 < n)
    (h_nz : ∀ i j : Fin n, i ≠ j → minor2 X i j ≠ 0) :
    (baurMarshMatrix X).det =
      (-1 : FractionRing R) ^ n *
        (-((-2 : FractionRing R) ^ ((n : ℤ) - 2)) *
          minor2 X ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
          ∏ i : Fin (n - 1), minor2 X ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) := by
  rw [baurMarshMatrix_eq_neg_baurMarshUpperMatrix, Matrix.det_neg, Fintype.card_fin,
    det_baurMarshUpperMatrix_fractionRing hn h_nz]

/-- Repaired closed-form determinant of `baurMarshMatrix X` over `FractionRing R` (`0 < n`) when
all off-diagonal `2 × 2` minors are non-zero:
`det(baurMarshMatrix X) = -(2^(n - 2)) * \Delta_{0, n-1} * \prod_i \Delta_{i, i+1}`. -/
theorem det_baurMarshMatrix_fractionRing {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {X : Matrix (Fin 2) (Fin n) (FractionRing R)} (hn : 0 < n)
    (h_nz : ∀ i j : Fin n, i ≠ j → minor2 X i j ≠ 0) :
    (baurMarshMatrix X).det =
      -((2 : FractionRing R) ^ ((n : ℤ) - 2)) *
        minor2 X ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
        ∏ i : Fin (n - 1), minor2 X ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  rw [det_baurMarshMatrix_fractionRing_signed hn h_nz]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · have hn2 : 2 ≤ n := by omega
    have hzpow : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := by omega
    rw [hzpow, zpow_natCast, zpow_natCast]
    have h1n : (-1 : FractionRing R) ^ n = (-1 : FractionRing R) ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega]
      rw [pow_add]; ring
    have hsign : (-1 : FractionRing R) ^ n * (-((-2 : FractionRing R) ^ (n - 2))) =
        -((2 : FractionRing R) ^ (n - 2)) := by
      rw [h1n, mul_neg, ← mul_pow, show (-1 : FractionRing R) * (-2 : FractionRing R) = 2 by ring]
    rw [← mul_assoc, ← mul_assoc, hsign]

/-- Universal Baur–Marsh determinant formula for `baurMarshUpperMatrix X` over any commutative ring
`S` and any `n ≥ 1`:
`(baurMarshUpperMatrix X).det = -((-2)^(n - 2)) * \Delta_{0, n-1} * \prod_i \Delta_{i, i+1}`. -/
theorem det_baurMarshUpperMatrix {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) (hn : 0 < n) :
    (baurMarshUpperMatrix X).det =
      -((-2 : S) ^ (n - 2)) * minor2 X ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
        ∏ i : Fin (n - 1), minor2 X ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp; ring
  · have hn2 : 2 ≤ n := by omega
    let P := MvPolynomial (Fin 2 × Fin n) ℤ
    let f := algebraMap P (FractionRing P)
    let X_univ := indeterminateMatrix ℤ n
    let X_frac := X_univ.map f
    have hminor_map : ∀ i j : Fin n, minor2 X_frac i j = f (minor2 X_univ i j) := fun i j ↦ by
      simp [X_frac, minor2]
    have h_nz_frac : ∀ i j : Fin n, i ≠ j → minor2 X_frac i j ≠ 0 := by
      intro i j hij h0
      rw [hminor_map, ← map_zero f, (IsFractionRing.injective P (FractionRing P)).eq_iff] at h0
      exact minor2_indeterminateMatrix_ne_zero ℤ hij h0
    have hB_map : baurMarshUpperMatrix X_frac = (baurMarshUpperMatrix X_univ).map f := by
      ext i j
      rcases le_total i j with hij | hji
      · rw [baurMarshUpperMatrix_apply_of_le _ hij, Matrix.map_apply,
          baurMarshUpperMatrix_apply_of_le _ hij, hminor_map]
      · rw [baurMarshUpperMatrix_apply_of_ge _ hji, Matrix.map_apply,
          baurMarshUpperMatrix_apply_of_ge _ hji, hminor_map]
    have hdet_frac := det_baurMarshUpperMatrix_fractionRing hn h_nz_frac
    have hzpow : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := by omega
    have hdet_map : ((baurMarshUpperMatrix X_univ).map f).det =
        f (baurMarshUpperMatrix X_univ).det :=
          (RingHom.map_det f (baurMarshUpperMatrix X_univ)).symm
    have hprod_f : (∏ i : Fin (n - 1), minor2 X_frac ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) =
        f (∏ i : Fin (n - 1), minor2 X_univ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ hminor_map _ _
    rw [hzpow, zpow_natCast, hB_map, hdet_map, hminor_map, hprod_f] at hdet_frac
    have hf_rhs : f (-((-2 : P) ^ (n - 2)) *
        minor2 X_univ ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
        ∏ i : Fin (n - 1), minor2 X_univ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) =
        -((-2 : FractionRing P) ^ (n - 2)) *
          f (minor2 X_univ ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) *
          f (∏ i : Fin (n - 1), minor2 X_univ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) := by
      simp only [map_mul, map_neg, map_pow, map_ofNat]
    have hdet_poly : (baurMarshUpperMatrix X_univ).det =
        -((-2 : P) ^ (n - 2)) * minor2 X_univ ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
          ∏ i : Fin (n - 1), minor2 X_univ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ :=
      IsFractionRing.injective P (FractionRing P) (hdet_frac.trans hf_rhs.symm)
    let φ : MvPolynomial (Fin 2 × Fin n) ℤ →+* S :=
      MvPolynomial.eval₂Hom (Int.castRingHom S) (fun p ↦ X p.1 p.2)
    have hφ_minor : ∀ i j : Fin n, φ (minor2 X_univ i j) = minor2 X i j := fun i j ↦ by
      classical
      rw [minor2_apply, map_sub, map_mul, map_mul]
      simp [φ, X_univ, minor2_apply]
    have hφ_mat : (baurMarshUpperMatrix X_univ).map φ = baurMarshUpperMatrix X := by
      ext i j
      rcases le_total i j with hij | hji
      · rw [Matrix.map_apply, baurMarshUpperMatrix_apply_of_le _ hij,
          baurMarshUpperMatrix_apply_of_le _ hij, hφ_minor]
      · rw [Matrix.map_apply, baurMarshUpperMatrix_apply_of_ge _ hji,
          baurMarshUpperMatrix_apply_of_ge _ hji, hφ_minor]
    have hspec := congr_arg φ hdet_poly
    have hspec_det : φ (baurMarshUpperMatrix X_univ).det =
        ((baurMarshUpperMatrix X_univ).map φ).det := RingHom.map_det φ (baurMarshUpperMatrix X_univ)
    rw [hspec_det, hφ_mat] at hspec
    simp only [map_mul, map_neg, map_pow, map_ofNat, map_prod, hφ_minor] at hspec
    exact hspec

/-- Signed universal determinant formula for the paper's lower-minor matrix `baurMarshMatrix X` over
any commutative ring `S` (`n ≥ 1`). -/
theorem det_baurMarshMatrix_signed {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) (hn : 0 < n) :
    (baurMarshMatrix X).det =
      (-1 : S) ^ n *
        (-((-2 : S) ^ (n - 2)) * minor2 X ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
          ∏ i : Fin (n - 1), minor2 X ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) := by
  rw [baurMarshMatrix_eq_neg_baurMarshUpperMatrix, Matrix.det_neg, Fintype.card_fin,
    det_baurMarshUpperMatrix X hn]

/-- Repaired universal determinant formula for the paper's lower-minor matrix `baurMarshMatrix X`
over any commutative ring `S` (`n ≥ 1`):
`(baurMarshMatrix X).det = -(2^(n - 2)) * \Delta_{0, n-1} * \prod_i \Delta_{i, i+1}`. -/
theorem det_baurMarshMatrix {S : Type*} [CommRing S] {n : ℕ}
    (X : Matrix (Fin 2) (Fin n) S) (hn : 0 < n) :
    (baurMarshMatrix X).det =
      -((2 : S) ^ (n - 2)) * minor2 X ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
        ∏ i : Fin (n - 1), minor2 X ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  rw [det_baurMarshMatrix_signed X hn]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp; ring
  · have hn2 : 2 ≤ n := by omega
    have h1n : (-1 : S) ^ n = (-1 : S) ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega]
      rw [pow_add]; ring
    have hsign : (-1 : S) ^ n * (-((-2 : S) ^ (n - 2))) = -((2 : S) ^ (n - 2)) := by
      rw [h1n, mul_neg, ← mul_pow, show (-1 : S) * (-2 : S) = 2 by ring]
    rw [← mul_assoc, ← mul_assoc, hsign]

/-! ### Generic and Concrete `n = 3` Sign Discrepancy Witnesses -/

/-- For any integral domain `R`, the `3 × 3` lower-minor matrix associated to `indeterminateMatrix`
over `FractionRing (MvPolynomial (Fin 2 × Fin 3) R)` is a genuine frieze matrix. -/
theorem isFriezeMatrix_baurMarshMatrix_indeterminate_three (R : Type*) [CommRing R] [IsDomain R] :
    let P := MvPolynomial (Fin 2 × Fin 3) R
    let X₃ := (indeterminateMatrix R 3).map (algebraMap P (FractionRing P))
    IsFriezeMatrix (baurMarshMatrix X₃) := by
  intro P X₃
  refine isFriezeMatrix_baurMarshMatrix_of_minor2_ne_zero fun i j hij h0 ↦ ?_
  have hmap : minor2 X₃ i j =
      algebraMap P (FractionRing P) (minor2 (indeterminateMatrix R 3) i j) := by
    simp [X₃, minor2]
  rw [hmap, ← map_zero (algebraMap P (FractionRing P)),
    (IsFractionRing.injective P (FractionRing P)).eq_iff] at h0
  exact minor2_indeterminateMatrix_ne_zero R hij h0

/-- Over any characteristic-zero integral domain `R`, the generic `3 × 3` lower-minor matrix
`baurMarshMatrix X₃` has determinant strictly opposite to the paper's unadjusted `-(-2)^(3 - 2)`
formula (`-2 \Delta_{02} \Delta_{01} \Delta_{12} ≠ 2 \Delta_{02} \Delta_{01} \Delta_{12}`). -/
theorem det_baurMarshMatrix_indeterminate_three_ne (R : Type*) [CommRing R] [IsDomain R]
    [CharZero R] :
    let P := MvPolynomial (Fin 2 × Fin 3) R
    let X₃ := (indeterminateMatrix R 3).map (algebraMap P (FractionRing P))
    (baurMarshMatrix X₃).det ≠
      -((-2 : FractionRing P) ^ (3 - 2)) * minor2 X₃ 0 2 *
        ∏ i : Fin 2, minor2 X₃ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  intro P X₃ h_eq
  have hactual := det_baurMarshMatrix X₃ (by omega : 0 < 3)
  rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
    show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl] at hactual
  rw [hactual] at h_eq
  let prodTerm : FractionRing P :=
    minor2 X₃ 0 2 * ∏ i : Fin 2, minor2 X₃ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
  have hfour : (4 : FractionRing P) * prodTerm = 0 := by
    change -((2 : FractionRing P) ^ 1) * minor2 X₃ 0 2 *
        (∏ i : Fin 2, minor2 X₃ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) =
      -((-2 : FractionRing P) ^ 1) * minor2 X₃ 0 2 *
        (∏ i : Fin 2, minor2 X₃ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) at h_eq
    dsimp [prodTerm]; linear_combination -h_eq
  have hminor_ne : ∀ i j : Fin 3, i ≠ j → minor2 X₃ i j ≠ 0 := by
    intro i j hij h0
    have hmap : minor2 X₃ i j =
        algebraMap P (FractionRing P) (minor2 (indeterminateMatrix R 3) i j) := by
      simp [X₃, minor2]
    rw [hmap, ← map_zero (algebraMap P (FractionRing P)),
      (IsFractionRing.injective P (FractionRing P)).eq_iff] at h0
    exact minor2_indeterminateMatrix_ne_zero R hij h0
  have h4_ne : (4 : FractionRing P) ≠ 0 := by
    intro h40
    have h4P : (4 : P) = 0 :=
      IsFractionRing.injective P (FractionRing P) (by rw [map_ofNat, map_zero]; exact h40)
    have h4R : (4 : R) = 0 := MvPolynomial.C_injective (σ := Fin 2 × Fin 3) (R := R)
      (by rw [map_ofNat, map_zero]; exact h4P)
    norm_num at h4R
  have hprod_ne : prodTerm ≠ 0 := by
    dsimp [prodTerm]; rw [Fin.prod_univ_two]
    exact mul_ne_zero (hminor_ne 0 2 (by decide))
      (mul_ne_zero (hminor_ne 0 1 (by decide)) (hminor_ne 1 2 (by decide)))
  exact mul_ne_zero h4_ne hprod_ne hfour

/-- Universal refutation of the paper's unadjusted `-(-2)^{n-2}` determinant formula for
`baurMarshMatrix X` across all characteristic-zero integral domains `R` and positive sizes `n`. -/
theorem not_det_baurMarshMatrix_forall :
    ¬ ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (n : ℕ) (hn : 0 < n),
      let P := MvPolynomial (Fin 2 × Fin n) R
      let X := (indeterminateMatrix R n).map (algebraMap P (FractionRing P))
      (baurMarshMatrix X).det =
        -((-2 : FractionRing P) ^ ((n : ℤ) - 2)) *
          minor2 X ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ *
          ∏ i : Fin (n - 1), minor2 X ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  intro h
  have h3 := h ℤ 3 (by decide)
  dsimp only at h3
  rw [show (((3 : ℕ) : ℤ) - 2) = ((3 - 2 : ℕ) : ℤ) from rfl, zpow_natCast] at h3
  exact det_baurMarshMatrix_indeterminate_three_ne ℤ h3

/-- Explicit `2 × 3` matrix `!![1, 0, 1; 0, 1, 2]` over `FractionRing ℤ` witnessing the sign
discrepancy for `n = 3`. -/
noncomputable def baurMarshCounterexampleThree : Matrix (Fin 2) (Fin 3) (FractionRing ℤ) :=
  !![1, 0, 1; 0, 1, 2]

/-- Definitional unfolding of `baurMarshCounterexampleThree`. -/
theorem baurMarshCounterexampleThree_def :
    baurMarshCounterexampleThree = !![(1 : FractionRing ℤ), 0, 1; 0, 1, 2] := by
  unfold baurMarshCounterexampleThree; rfl

/-- Entrywise evaluation of `baurMarshCounterexampleThree`. -/
@[simp, grind =]
theorem baurMarshCounterexampleThree_apply (i : Fin 2) (j : Fin 3) :
    baurMarshCounterexampleThree i j = ![![(1 : FractionRing ℤ), 0, 1], ![0, 1, 2]] i j := by
  unfold baurMarshCounterexampleThree; rfl

private def intCounterexampleThree : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, 1; 0, 1, 2]

private theorem intCounterexampleThree_ne_zero :
    ∀ i j : Fin 3, i ≠ j → minor2 intCounterexampleThree i j ≠ 0 := by decide

private theorem minor2_counterexampleThree_ne_zero :
    ∀ i j : Fin 3, i ≠ j → minor2 baurMarshCounterexampleThree i j ≠ 0 := by
  have hmap : ∀ i j : Fin 3, minor2 baurMarshCounterexampleThree i j =
      algebraMap ℤ (FractionRing ℤ) (minor2 intCounterexampleThree i j) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      simp [baurMarshCounterexampleThree, intCounterexampleThree, minor2]
  intro i j hij h0
  rw [hmap i j, ← map_zero (algebraMap ℤ (FractionRing ℤ)),
    (IsFractionRing.injective ℤ (FractionRing ℤ)).eq_iff] at h0
  exact intCounterexampleThree_ne_zero i j hij h0

/-- `baurMarshMatrix baurMarshCounterexampleThree` is a genuine `3 × 3` frieze matrix over
`FractionRing ℤ`. -/
theorem isFriezeMatrix_baurMarshMatrix_counterexampleThree :
    IsFriezeMatrix (baurMarshMatrix baurMarshCounterexampleThree) :=
  isFriezeMatrix_baurMarshMatrix_of_minor2_ne_zero minor2_counterexampleThree_ne_zero

/-- The determinant of the paper's lower-minor matrix `baurMarshMatrix baurMarshCounterexampleThree`
is `4` (`= -2^(3 - 2) * \Delta_{02} * \Delta_{01} * \Delta_{12} = -2 * 2 * (1 * (-1))`). -/
theorem det_baurMarshMatrix_counterexampleThree :
    (baurMarshMatrix baurMarshCounterexampleThree).det = 4 := by
  rw [det_baurMarshMatrix baurMarshCounterexampleThree (by decide : 0 < 3), Fin.prod_univ_two]
  simp only [minor2_apply, baurMarshCounterexampleThree_apply]; norm_num

/-- The determinant of the upper-minor matrix `baurMarshUpperMatrix baurMarshCounterexampleThree`
is `-4` (`= -(-2)^(3 - 2) * \Delta_{02} * \Delta_{01} * \Delta_{12} = 2 * 2 * (1 * (-1))`). -/
theorem det_baurMarshUpperMatrix_counterexampleThree :
    (baurMarshUpperMatrix baurMarshCounterexampleThree).det = -4 := by
  rw [det_baurMarshUpperMatrix baurMarshCounterexampleThree (by decide : 0 < 3), Fin.prod_univ_two]
  simp only [minor2_apply, baurMarshCounterexampleThree_apply]; norm_num

/-- Concrete `n = 3` refutation showing `(baurMarshMatrix baurMarshCounterexampleThree).det = 4`
differs from the paper's unadjusted formula
`-((-2)^(3 - 2)) * \Delta_{02} * \Delta_{01} * \Delta_{12} = -4`. -/
theorem det_baurMarshMatrix_counterexampleThree_ne :
    (baurMarshMatrix baurMarshCounterexampleThree).det ≠
      -((-2 : FractionRing ℤ) ^ (3 - 2)) * minor2 baurMarshCounterexampleThree 0 2 *
        ∏ i : Fin 2,
          minor2 baurMarshCounterexampleThree ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  have : CharZero (FractionRing ℤ) :=
    ⟨fun a b h ↦ Int.ofNat.inj <| IsFractionRing.injective ℤ (FractionRing ℤ) (by simpa using h)⟩
  rw [det_baurMarshMatrix_counterexampleThree, Fin.prod_univ_two]
  simp only [minor2_apply, baurMarshCounterexampleThree_apply]; norm_num

end Papers.arxiv_2207_04120
