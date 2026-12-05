module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, A. K. Das, "On some
   properties of $\omega$-uniqueness in tensor complementarity problem", arXiv:2203.08582,
   https://arxiv.org/abs/2203.08582. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, and A. K. Das,
"On some properties of ω-uniqueness in tensor complementarity problem", arXiv:2203.08582 (v1),
https://arxiv.org/abs/2203.08582. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Optimization.Complementarity.ColumnAdequate
public import Papers.arxiv_2203_08582.MonomialOrder
public import Papers.arxiv_2203_08582.Preliminaries

/-!
# Auxiliary Matrix, Auxiliary LCP Lifting, and ω-Uniqueness Transfer for TCP

Formalization of the square `N × N` auxiliary matrix `A.auxMatrix` (`\Bar{A}`), the zero-extended
auxiliary vector `CubicTensor.auxVec` (`\Bar{q}`), the MGLO monomial-lifting solution transfer from
`TCP(q, A)` to `LCP(\Bar{q}, \Bar{A})`, the transfer of `w`-uniqueness from the auxiliary LCP to
`ω`-uniqueness of `TCP(q, A)`, and the accompanying order-`3` and order-`4` examples from A. Dutta,
R. Deb, and A. K. Das, *On some properties of ω-uniqueness in tensor complementarity problem*
(`arXiv:2203.08582v1`), Section 3.1, proved under standard Lean axioms.

## Main declarations

* **Auxiliary matrix and auxiliary vector (`CubicTensor`)**:
  `CubicTensor.auxMatrix`, `CubicTensor.auxMatrix_def`, `CubicTensor.auxMatrix_apply`,
  `CubicTensor.auxMatrix_castLE`, `CubicTensor.auxMatrix_of_le`,
  `CubicTensor.auxMatrix_mulVec_castLE`, `CubicTensor.auxMatrix_mulVec_of_le`,
  `CubicTensor.auxMatrix_mulVec_monomialLift_castLE`,
  `CubicTensor.auxVec`, `CubicTensor.auxVec_def`, `CubicTensor.auxVec_apply`,
  `CubicTensor.auxVec_castLE`, `CubicTensor.auxVec_of_le`.
* **Auxiliary LCP solution lifting and `ω`-uniqueness transfer (`Complementarity`)**:
  `Complementarity.IsTCPSolution.isLCPSolution_auxMatrix_monomialLift`,
  `Complementarity.hasWUniqueTCPSolution_of_hasWUniqueLCPSolution_auxMatrix`,
  `Complementarity.forall_hasWUniqueTCPSolution_of_forall_hasWUniqueLCPSolution_auxMatrix`.
* **Concrete order-`3` and order-`4` examples (`CubicTensor`)**:
  `CubicTensor.monomialCount_three_two`, `CubicTensor.auxMatrix_identity_three_two_submatrix`,
  `CubicTensor.tcpSolutionSet_identity_three_two`,
  `CubicTensor.monomialLift_three_zero_one`,
  `CubicTensor.isLCPSolution_auxMatrix_identity_three_two`,
  `CubicTensor.isLCPSolution_auxMatrix_identity_three_two_iff`,
  `CubicTensor.isColAdequate_auxMatrix_identity_three_two`,
  `CubicTensor.hasWUniqueLCPSolution_auxMatrix_identity_three_two`,
  `CubicTensor.slack_auxMatrix_identity_three_two_eq`,
  `CubicTensor.hasWUniqueTCPSolution_identity_three_two`,
  `CubicTensor.auxExampleFourTwoTensor`, `CubicTensor.auxExampleFourTwoTensor_def`,
  `CubicTensor.auxExampleFourTwoTensor_apply`, `CubicTensor.monomialCount_four_two`,
  `CubicTensor.auxMatrix_auxExampleFourTwoTensor_submatrix`,
  `CubicTensor.isTCPSolution_auxExampleFourTwoTensor_zero_one`,
  `CubicTensor.isTCPSolution_auxExampleFourTwoTensor_one_one`,
  `CubicTensor.tcpSolutionSet_auxExampleFourTwoTensor`,
  `CubicTensor.monomialLift_four_zero_one`, `CubicTensor.monomialLift_four_one_one`,
  `CubicTensor.isLCPSolution_auxMatrix_auxExampleFourTwoTensor_zero_one`,
  `CubicTensor.isLCPSolution_auxMatrix_auxExampleFourTwoTensor_one_one`,
  `CubicTensor.isLCPSolution_auxMatrix_auxExampleFourTwoTensor_iff`.

## Source correspondence

* `arXiv:2203.08582v1`, Section 3.1.1 (`Auxiliary matrix`, `document.tex`, lines 625–874):
  - Auxiliary matrix `\Bar{A}` and vector `\Bar{q}` (`document.tex`, lines 625–648,
    ): `CubicTensor.auxMatrix`, `CubicTensor.auxVec`,
    `CubicTensor.auxMatrix_castLE`, `CubicTensor.auxMatrix_of_le`,
    `CubicTensor.auxMatrix_mulVec_monomialLift_castLE`, `CubicTensor.auxVec_castLE`,
    `CubicTensor.auxVec_of_le`.
  - Theorem 3.7 (`document.tex`, lines 654–715,
    ):
    `Complementarity.IsTCPSolution.isLCPSolution_auxMatrix_monomialLift`.
  - Example 3.7 (`document.tex`, lines 719–761): `CubicTensor.monomialCount_three_two`,
    `CubicTensor.auxMatrix_identity_three_two_submatrix`,
    `CubicTensor.tcpSolutionSet_identity_three_two`,
    `CubicTensor.monomialLift_three_zero_one`,
    `CubicTensor.isLCPSolution_auxMatrix_identity_three_two`,
    `CubicTensor.isLCPSolution_auxMatrix_identity_three_two_iff`.
  - Example 3.8 (`document.tex`, lines 763–822): `CubicTensor.auxExampleFourTwoTensor`,
    `CubicTensor.monomialCount_four_two`,
    `CubicTensor.auxMatrix_auxExampleFourTwoTensor_submatrix`,
    `CubicTensor.isTCPSolution_auxExampleFourTwoTensor_zero_one`,
    `CubicTensor.isTCPSolution_auxExampleFourTwoTensor_one_one`,
    `CubicTensor.tcpSolutionSet_auxExampleFourTwoTensor`,
    `CubicTensor.monomialLift_four_zero_one`, `CubicTensor.monomialLift_four_one_one`,
    `CubicTensor.isLCPSolution_auxMatrix_auxExampleFourTwoTensor_zero_one`,
    `CubicTensor.isLCPSolution_auxMatrix_auxExampleFourTwoTensor_one_one`,
    `CubicTensor.isLCPSolution_auxMatrix_auxExampleFourTwoTensor_iff`.
  - Theorem 3.8 (`document.tex`, lines 825–852, ):
    `Complementarity.hasWUniqueTCPSolution_of_hasWUniqueLCPSolution_auxMatrix`,
    `Complementarity.forall_hasWUniqueTCPSolution_of_forall_hasWUniqueLCPSolution_auxMatrix`.
  - Example 3.9 (`document.tex`, lines 856–874):
    `CubicTensor.isColAdequate_auxMatrix_identity_three_two`,
    `CubicTensor.hasWUniqueLCPSolution_auxMatrix_identity_three_two`,
    `CubicTensor.slack_auxMatrix_identity_three_two_eq`,
    `CubicTensor.hasWUniqueTCPSolution_identity_three_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open CubicTensor Complementarity

namespace Papers.arxiv_2203_08582

namespace CubicTensor

/-! ### Section 1: Auxiliary matrix and auxiliary vector -/

section AuxMatrixAndVec

/-- Square `N × N` auxiliary matrix (`N = monomialCount m n`) associated to a real cubic tensor
`A : CubicTensor m n ℝ`, obtained by placing `coeffMatrix A` in the first `n` rows and padding
all remaining rows `n ≤ i.val` with zeros. -/
noncomputable def auxMatrix {m n : ℕ} (A : CubicTensor m n ℝ) :
    Matrix (Fin (monomialCount m n)) (Fin (monomialCount m n)) ℝ :=
  Matrix.of fun i j ↦ if hi : i.val < n then coeffMatrix A ⟨i.val, hi⟩ j else 0

/-- Definitional expansion of `CubicTensor.auxMatrix`. -/
theorem auxMatrix_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    auxMatrix A =
      Matrix.of fun i j ↦ if hi : i.val < n then coeffMatrix A ⟨i.val, hi⟩ j else 0 :=
  rfl

@[simp, grind =]
theorem auxMatrix_apply {m n : ℕ} (A : CubicTensor m n ℝ)
    (i j : Fin (monomialCount m n)) :
    auxMatrix A i j = if hi : i.val < n then coeffMatrix A ⟨i.val, hi⟩ j else 0 :=
  rfl

/-- For `2 ≤ m`, the `i`-th leading row (`i : Fin n`) of `auxMatrix A` coincides with the `i`-th
row of `coeffMatrix A`. -/
theorem auxMatrix_castLE {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ) (i : Fin n)
    (j : Fin (monomialCount m n)) :
    auxMatrix A (Fin.castLE (le_monomialCount hm) i) j = coeffMatrix A i j := by
  simp only [auxMatrix_apply, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]

/-- Every row of `auxMatrix A` at index `n ≤ i.val` vanishes identically. -/
theorem auxMatrix_of_le {m n : ℕ} (A : CubicTensor m n ℝ)
    {i j : Fin (monomialCount m n)} (hi : n ≤ i.val) :
    auxMatrix A i j = 0 := by
  simp only [auxMatrix_apply, Nat.not_lt.mpr hi, ↓reduceDIte]

/-- For `2 ≤ m`, multiplying `auxMatrix A` by `y` agrees on the first `n` coordinates with
`coeffMatrix A *ᵥ y`. -/
theorem auxMatrix_mulVec_castLE {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ)
    (y : Fin (monomialCount m n) → ℝ) (i : Fin n) :
    (auxMatrix A *ᵥ y) (Fin.castLE (le_monomialCount hm) i) = (coeffMatrix A *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct, auxMatrix_castLE hm]

/-- Multiplying `auxMatrix A` by any vector `y` vanishes at all coordinates `n ≤ i.val`. -/
theorem auxMatrix_mulVec_of_le {m n : ℕ} (A : CubicTensor m n ℝ)
    (y : Fin (monomialCount m n) → ℝ) {i : Fin (monomialCount m n)} (hi : n ≤ i.val) :
    (auxMatrix A *ᵥ y) i = 0 := by
  simp only [Matrix.mulVec, dotProduct, auxMatrix_of_le A hi, zero_mul, Finset.sum_const_zero]

/-- For `2 ≤ m`, the `i`-th leading coordinate of `auxMatrix A *ᵥ monomialLift m x` equals the
tensor vector contraction `A.vecContract x i`. -/
theorem auxMatrix_mulVec_monomialLift_castLE {m n : ℕ} (hm : 2 ≤ m) (A : CubicTensor m n ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (auxMatrix A *ᵥ monomialLift m x) (Fin.castLE (le_monomialCount hm) i) =
      A.vecContract x i := by
  rw [auxMatrix_mulVec_castLE hm, coeffMatrix_mulVec_monomialLift (by omega : 1 ≤ m)]

/-- Zero-extended auxiliary vector in `Fin (monomialCount m n) → ℝ` placing `q : Fin n → ℝ` in the
first `n` coordinates and `0` in all remaining coordinates `n ≤ i.val`. -/
def auxVec (m : ℕ) {n : ℕ} (q : Fin n → ℝ) : Fin (monomialCount m n) → ℝ :=
  fun i ↦ if hi : i.val < n then q ⟨i.val, hi⟩ else 0

/-- Definitional expansion of `auxVec`. -/
theorem auxVec_def (m : ℕ) {n : ℕ} (q : Fin n → ℝ) :
    auxVec m q = fun i ↦ if hi : i.val < n then q ⟨i.val, hi⟩ else 0 :=
  rfl

@[simp, grind =]
theorem auxVec_apply (m : ℕ) {n : ℕ} (q : Fin n → ℝ) (i : Fin (monomialCount m n)) :
    auxVec m q i = if hi : i.val < n then q ⟨i.val, hi⟩ else 0 :=
  rfl

/-- For `2 ≤ m`, `auxVec m q` agrees with `q` on the first `n` coordinates. -/
theorem auxVec_castLE {m n : ℕ} (hm : 2 ≤ m) (q : Fin n → ℝ) (i : Fin n) :
    auxVec m q (Fin.castLE (le_monomialCount hm) i) = q i := by
  simp only [auxVec_apply, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]

/-- `auxVec m q` vanishes at all coordinates `n ≤ i.val`. -/
theorem auxVec_of_le {m n : ℕ} (q : Fin n → ℝ) {i : Fin (monomialCount m n)} (hi : n ≤ i.val) :
    auxVec m q i = 0 := by
  simp only [auxVec_apply, Nat.not_lt.mpr hi, ↓reduceDIte]

end AuxMatrixAndVec

end CubicTensor

namespace Complementarity

/-! ### Section 2: Solution lifting and ω-uniqueness transfer -/

section LiftingAndWUniqueness

/-- For `2 ≤ m`, if `x : Fin n → ℝ` solves `TCP(q, A)`, then its degree-`(m - 1)` MGLO monomial
lift `CubicTensor.monomialLift m x` solves the auxiliary linear complementarity problem
`LCP(CubicTensor.auxMatrix A, CubicTensor.auxVec m q)`. -/
theorem IsTCPSolution.isLCPSolution_auxMatrix_monomialLift {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} (hx : IsTCPSolution A q x) :
    IsLCPSolution (CubicTensor.auxMatrix A) (CubicTensor.auxVec m q)
      (CubicTensor.monomialLift m x) := by
  rw [isTCPSolution_iff] at hx
  obtain ⟨hx_nn, hw_nn, hcomp⟩ := hx
  rw [isLCPSolution_iff]
  refine ⟨CubicTensor.monomialLift_nonneg hx_nn, fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j.val < n
    · let i : Fin n := ⟨j.val, hj⟩
      have hjeq : j = Fin.castLE (CubicTensor.le_monomialCount hm) i := Fin.ext rfl
      rw [hjeq, Pi.add_apply, CubicTensor.auxMatrix_mulVec_monomialLift_castLE hm,
        CubicTensor.auxVec_castLE hm]
      exact hw_nn i
    · have hjle : n ≤ j.val := Nat.not_lt.mp hj
      rw [Pi.add_apply, CubicTensor.auxMatrix_mulVec_of_le A _ hjle,
        CubicTensor.auxVec_of_le q hjle, add_zero]
  · by_cases hj : j.val < n
    · let i : Fin n := ⟨j.val, hj⟩
      have hjeq : j = Fin.castLE (CubicTensor.le_monomialCount hm) i := Fin.ext rfl
      rw [hjeq, CubicTensor.monomialLift_castLE hm, Pi.add_apply,
        CubicTensor.auxMatrix_mulVec_monomialLift_castLE hm, CubicTensor.auxVec_castLE hm]
      have hpow : x i ^ (m - 1) = x i ^ (m - 2) * x i := by
        rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      rw [hpow, mul_assoc]
      have hi0 : x i * (A.vecContract x i + q i) = 0 := hcomp i
      rw [hi0, mul_zero]
    · have hjle : n ≤ j.val := Nat.not_lt.mp hj
      rw [Pi.add_apply, CubicTensor.auxMatrix_mulVec_of_le A _ hjle,
        CubicTensor.auxVec_of_le q hjle, add_zero, mul_zero]

/-- For `2 ≤ m`, if the auxiliary `LCP(CubicTensor.auxMatrix A, CubicTensor.auxVec m q)` has a
`w`-unique solution, then `TCP(q, A)` has an `ω`-unique solution. -/
theorem hasWUniqueTCPSolution_of_hasWUniqueLCPSolution_auxMatrix {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} {q : Fin n → ℝ}
    (hw : HasWUniqueLCPSolution (CubicTensor.auxMatrix A) (CubicTensor.auxVec m q)) :
    HasWUniqueTCPSolution A q := by
  rw [hasWUniqueTCPSolution_iff_forall_isTCPSolution]
  intro x₁ x₂ hx₁ hx₂
  have hy₁ := hx₁.isLCPSolution_auxMatrix_monomialLift hm
  have hy₂ := hx₂.isLCPSolution_auxMatrix_monomialLift hm
  have heq := hw _ _ hy₁ hy₂
  ext i
  have hi := congrFun heq (Fin.castLE (CubicTensor.le_monomialCount hm) i)
  simpa only [Pi.add_apply, CubicTensor.auxMatrix_mulVec_monomialLift_castLE hm,
    CubicTensor.auxVec_castLE hm] using hi

/-- For `2 ≤ m`, if `LCP(CubicTensor.auxMatrix A, p)` has a `w`-unique solution for every right-hand
side `p : Fin (CubicTensor.monomialCount m n) → ℝ`, then `TCP(q, A)` has an `ω`-unique solution
for every `q : Fin n → ℝ`. -/
theorem forall_hasWUniqueTCPSolution_of_forall_hasWUniqueLCPSolution_auxMatrix {m n : ℕ}
    (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hw : ∀ p : Fin (CubicTensor.monomialCount m n) → ℝ,
      HasWUniqueLCPSolution (CubicTensor.auxMatrix A) p) :
    ∀ q : Fin n → ℝ, HasWUniqueTCPSolution A q :=
  fun q ↦
    hasWUniqueTCPSolution_of_hasWUniqueLCPSolution_auxMatrix hm (hw (CubicTensor.auxVec m q))

end LiftingAndWUniqueness

end Complementarity

namespace CubicTensor

/-! ### Section 3: Concrete examples in orders 3 and 4 -/

section Examples

/-- There are `3` homogeneous quadratic monomials (`m = 3`, degree `m - 1 = 2`) in `2` variables:
`x_0^2`, `x_1^2`, and `x_0 x_1`. -/
theorem monomialCount_three_two : monomialCount 3 2 = 3 := by
  rw [monomialCount_eq_choose (by decide) (by decide)]
  decide

private lemma mgloBasisEquiv_three_two_two :
    (mgloBasisEquiv 3 2 (finCongr monomialCount_three_two.symm 2)).1 = ![1, 1] := by
  set j₂ : Fin (monomialCount 3 2) := finCongr monomialCount_three_two.symm 2
  have hj₂ : 2 ≤ j₂.val := le_rfl
  have hnotp : ¬ IsPurePower (mgloBasisEquiv 3 2 j₂).1 :=
    hasAtLeastTwoNonzero_iff_not_isPurePower.mp
      (hasAtLeastTwoNonzero_mgloBasisEquiv_of_le (by decide : 2 ≤ 3) hj₂)
  have hsum : (mgloBasisEquiv 3 2 j₂).1 0 + (mgloBasisEquiv 3 2 j₂).1 1 = 2 := by
    have h := (mgloBasisEquiv 3 2 j₂).2
    rwa [Fin.sum_univ_two] at h
  have hne0 : (mgloBasisEquiv 3 2 j₂).1 0 ≠ 0 := by
    intro h0
    refine hnotp fun i ↦ ?_
    rw [Fin.sum_univ_two, hsum]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  have hne1 : (mgloBasisEquiv 3 2 j₂).1 1 ≠ 0 := by
    intro h1
    refine hnotp fun i ↦ ?_
    rw [Fin.sum_univ_two, hsum]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  have h0 : (mgloBasisEquiv 3 2 j₂).1 0 = 1 := by omega
  have h1 : (mgloBasisEquiv 3 2 j₂).1 1 = 1 := by omega
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1]

private lemma monomialCoeff_identity_three_two_mixed (i : Fin 2) :
    monomialCoeff (CubicTensor.identity 3 2 : CubicTensor 3 2 ℝ) i ![1, 1] = 0 := by
  simp only [monomialCoeff_apply, Nat.zero_lt_succ, ↓reduceDIte]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  split_ifs with hcond
  · have hc0 : 0 < ((Finset.univ.erase (0 : Fin 3)).filter fun l ↦ idx l = 0).card := by
      have h0 := hcond.2 0; simp at h0; omega
    have hc1 : 0 < ((Finset.univ.erase (0 : Fin 3)).filter fun l ↦ idx l = 1).card := by
      have h1 := hcond.2 1; simp at h1; omega
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hc0
    obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp hc1
    have hidx0 : idx l₀ = 0 := (Finset.mem_filter.mp hl₀).2
    have hidx1 : idx l₁ = 1 := (Finset.mem_filter.mp hl₁).2
    exact identity_apply_of_ne (j := l₀) (k := l₁) (by rw [hidx0, hidx1]; decide)
  · rfl

/-- Reindexed along `finCongr monomialCount_three_two.symm : Fin 3 ≃ Fin (monomialCount 3 2)`, the
`3 × 3` auxiliary matrix of `CubicTensor.identity 3 2` equals
`Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]`. -/
theorem auxMatrix_identity_three_two_submatrix :
    ((auxMatrix (CubicTensor.identity 3 2 : CubicTensor 3 2 ℝ))).submatrix
        (finCongr monomialCount_three_two.symm)
        (finCongr monomialCount_three_two.symm) =
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] := by
  have hbasis0 : (mgloBasisEquiv 3 2 (finCongr monomialCount_three_two.symm 0)).1 =
      Pi.single 0 2 := mgloBasisEquiv_castLE (by decide : 2 ≤ 3) 0
  have hbasis1 : (mgloBasisEquiv 3 2 (finCongr monomialCount_three_two.symm 1)).1 =
      Pi.single 1 2 := mgloBasisEquiv_castLE (by decide : 2 ≤ 3) 1
  have hbasis2 : (mgloBasisEquiv 3 2 (finCongr monomialCount_three_two.symm 2)).1 =
      ![1, 1] := mgloBasisEquiv_three_two_two
  ext i j
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.submatrix_apply]
  · rw [auxMatrix_apply]
    split_ifs with hi
    · rw [show (⟨_, hi⟩ : Fin 2) = 0 from rfl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [coeffMatrix_apply, hbasis0, monomialCoeff_single_eq (by decide)]
        simp
      · rw [coeffMatrix_apply, hbasis1, monomialCoeff_single_eq (by decide)]
        exact identity_apply_of_ne (j := (0 : Fin 3)) (k := 1) (by decide)
      · rw [coeffMatrix_apply, hbasis2, monomialCoeff_identity_three_two_mixed]; rfl
    · exact absurd (by decide : (finCongr monomialCount_three_two.symm 0).val < 2) hi
  · rw [auxMatrix_apply]
    split_ifs with hi
    · rw [show (⟨_, hi⟩ : Fin 2) = 1 from rfl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [coeffMatrix_apply, hbasis0, monomialCoeff_single_eq (by decide)]
        exact identity_apply_of_ne (j := (0 : Fin 3)) (k := 1) (by decide)
      · rw [coeffMatrix_apply, hbasis1, monomialCoeff_single_eq (by decide)]
        simp
      · rw [coeffMatrix_apply, hbasis2, monomialCoeff_identity_three_two_mixed]; rfl
    · exact absurd (by decide : (finCongr monomialCount_three_two.symm 1).val < 2) hi
  · rw [auxMatrix_apply]
    split_ifs with hi
    · exact absurd hi (by decide)
    · fin_cases j <;> rfl

/-- For `q = ![0, -1]`, the solution set of `TCP(q, CubicTensor.identity 3 2)` is the singleton
`{![0, 1]}`. -/
theorem tcpSolutionSet_identity_three_two :
    Complementarity.tcpSolutionSet (CubicTensor.identity 3 2) ![0, -1] = {![0, 1]} := by
  have hvc : ∀ x : Fin 2 → ℝ,
      (CubicTensor.identity 3 2 : CubicTensor 3 2 ℝ).vecContract x = ![x 0 ^ 2, x 1 ^ 2] := by
    intro x
    ext i
    rw [CubicTensor.identity_def, CubicTensor.vecContract_diagonal (by decide : 0 < 3)]
    fin_cases i <;> simp
  ext x
  rw [Complementarity.mem_tcpSolutionSet, Set.mem_singleton_iff,
    Complementarity.isTCPSolution_iff, hvc x]
  constructor
  · rintro ⟨hx, hw, hcomp⟩
    have hx0_nn := hx 0
    have hx1_nn := hx 1
    have hw1 := hw 1
    have hc0 := hcomp 0
    have hc1 := hcomp 1
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero] at hw1 hc0 hc1
    have hx0 : x 0 = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by linear_combination hc0)
    have hx1_ne : x 1 ≠ 0 := by
      intro h0
      rw [h0] at hw1
      norm_num at hw1
    have hx1_sq : x 1 ^ 2 - 1 = 0 := (mul_eq_zero.mp hc1).resolve_left hx1_ne
    have hx1 : x 1 = 1 := by nlinarith
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num⟩

/-- Reindexed along `finCongr monomialCount_three_two.symm`, the quadratic monomial lift of
`![0, 1]` equals `![0, 1, 0]`. -/
theorem monomialLift_three_zero_one :
    monomialLift 3 (![0, 1] : Fin 2 → ℝ) ∘ finCongr monomialCount_three_two.symm = ![0, 1, 0] := by
  let e := finCongr monomialCount_three_two.symm
  have he0 : e 0 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 3)) 0 := Fin.ext rfl
  have he1 : e 1 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 3)) 1 := Fin.ext rfl
  ext k
  fin_cases k <;> simp only [Function.comp_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · change monomialLift 3 (![0, 1] : Fin 2 → ℝ) (e 0) = _
    rw [he0, monomialLift_castLE (by decide)]; norm_num
  · change monomialLift 3 (![0, 1] : Fin 2 → ℝ) (e 1) = _
    rw [he1, monomialLift_castLE (by decide)]; norm_num
  · rw [monomialLift_apply, mgloBasisEquiv_three_two_two, evalMonomial_def, Fin.prod_univ_two]
    norm_num

/-- For `q = ![0, -1]`, the lifted vector `monomialLift 3 ![0, 1]` solves the auxiliary
`LCP((auxMatrix (CubicTensor.identity 3 2)), auxVec 3 ![0, -1])`. -/
theorem isLCPSolution_auxMatrix_identity_three_two :
    Complementarity.IsLCPSolution (auxMatrix (CubicTensor.identity 3 2))
      (auxVec 3 ![0, -1]) (monomialLift 3 ![0, 1]) := by
  have hx : Complementarity.IsTCPSolution (CubicTensor.identity 3 2) ![0, -1] ![0, 1] := by
    rw [← Complementarity.mem_tcpSolutionSet, tcpSolutionSet_identity_three_two]
    exact Set.mem_singleton _
  exact hx.isLCPSolution_auxMatrix_monomialLift (by decide : 2 ≤ 3)

private lemma mulVec_auxMatrix_identity_three_two (y : Fin (monomialCount 3 2) → ℝ) :
    ((auxMatrix (CubicTensor.identity 3 2 : CubicTensor 3 2 ℝ)) *ᵥ y) ∘
        finCongr monomialCount_three_two.symm =
      ![y (finCongr monomialCount_three_two.symm 0),
        y (finCongr monomialCount_three_two.symm 1), 0] := by
  let e := finCongr monomialCount_three_two.symm
  have hsub := auxMatrix_identity_three_two_submatrix
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hrow := fun k ↦ congrFun (congrFun hsub 0) k
    simp only [Matrix.submatrix_apply] at hrow
    rw [Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]; dsimp; ring
  · have hrow := fun k ↦ congrFun (congrFun hsub 1) k
    simp only [Matrix.submatrix_apply] at hrow
    rw [Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]; dsimp; ring
  · have hrow := fun k ↦ congrFun (congrFun hsub 2) k
    simp only [Matrix.submatrix_apply] at hrow
    rw [Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]; simp

private lemma auxVec_three_comp_finCongr (q : Fin 2 → ℝ) :
    auxVec 3 q ∘ finCongr monomialCount_three_two.symm = ![q 0, q 1, 0] := by
  let e := finCongr monomialCount_three_two.symm
  have he0 : e 0 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 3)) 0 := Fin.ext rfl
  have he1 : e 1 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 3)) 1 := Fin.ext rfl
  have he2 : 2 ≤ (e 2).val := le_rfl
  ext i
  fin_cases i <;> simp only [Function.comp_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · change auxVec 3 q (e 0) = _; rw [he0, auxVec_castLE (by decide)]; rfl
  · change auxVec 3 q (e 1) = _; rw [he1, auxVec_castLE (by decide)]; rfl
  · change auxVec 3 q (e 2) = _; rw [auxVec_of_le q he2]; rfl

/-- Exact solution-set characterization for the order-`3` identity-tensor auxiliary LCP at
`q = ![0, -1]`: `y` solves `LCP((auxMatrix (CubicTensor.identity 3 2)), auxVec 3 ![0, -1])` if and
only if its MGLO coordinates are `(0, 1, y_2)` with `0 ≤ y_2`. -/
theorem isLCPSolution_auxMatrix_identity_three_two_iff
    (y : Fin (monomialCount 3 2) → ℝ) :
    Complementarity.IsLCPSolution (auxMatrix (CubicTensor.identity 3 2))
        (auxVec 3 ![0, -1]) y ↔
      y (finCongr monomialCount_three_two.symm 0) = 0 ∧
        y (finCongr monomialCount_three_two.symm 1) = 1 ∧
        0 ≤ y (finCongr monomialCount_three_two.symm 2) := by
  set e := finCongr monomialCount_three_two.symm
  rw [Complementarity.isLCPSolution_iff, e.symm.forall_congr_left,
    e.symm.forall_congr_left, e.symm.forall_congr_left]
  simp only [Equiv.symm_symm]
  have hmv := mulVec_auxMatrix_identity_three_two y
  have hqv := auxVec_three_comp_finCongr (![0, -1] : Fin 2 → ℝ)
  have hslack : ∀ k : Fin 3,
      ((auxMatrix (CubicTensor.identity 3 2 : CubicTensor 3 2 ℝ)) *ᵥ y + auxVec 3 ![0, -1]) (e k) =
        (![y (e 0), y (e 1) - 1, 0] : Fin 3 → ℝ) k := fun k ↦ by
    have hm := congrFun hmv k
    have hq := congrFun hqv k
    simp only [Function.comp_apply] at hm hq
    rw [Pi.add_apply, hm, hq]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> dsimp <;> ring
  simp_rw [hslack]
  constructor
  · rintro ⟨hy, hw, hc⟩
    have hy0 := hy 0; have hy2 := hy 2; have hw1 := hw 1; have hc0 := hc 0; have hc1 := hc 1
    dsimp at hy0 hy2 hw1 hc0 hc1
    exact ⟨by nlinarith, by nlinarith, hy2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> dsimp <;> linarith
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> dsimp
      · rw [h0]; ring
      · rw [h1]; ring
      · ring

/-- The auxiliary matrix of `CubicTensor.identity 3 2` is column adequate. -/
theorem isColAdequate_auxMatrix_identity_three_two :
    (auxMatrix (CubicTensor.identity 3 2)).IsColAdequate := by
  rw [← Matrix.isColAdequate_submatrix_equiv_iff (finCongr monomialCount_three_two.symm),
    auxMatrix_identity_three_two_submatrix, Matrix.isColAdequate_iff]
  intro z hz
  have hz0_le : z 0 * z 0 ≤ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hz 0
  have hz1_le : z 1 * z 1 ≤ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hz 1
  have hz0 : z 0 = 0 := by nlinarith
  have hz1 : z 1 = 0 := by nlinarith
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hz0, hz1]

/-- For every `q : Fin 2 → ℝ`, the auxiliary
`LCP((auxMatrix (CubicTensor.identity 3 2)), auxVec 3 q)` has a `w`-unique solution. -/
theorem hasWUniqueLCPSolution_auxMatrix_identity_three_two (q : Fin 2 → ℝ) :
    Complementarity.HasWUniqueLCPSolution (auxMatrix (CubicTensor.identity 3 2)) (auxVec 3 q) :=
  (Matrix.isColAdequate_iff_forall_hasWUniqueLCPSolution _).mp
    isColAdequate_auxMatrix_identity_three_two (auxVec 3 q)

/-- For every `q : Fin 2 → ℝ` and every solution `y` of
`LCP((auxMatrix (CubicTensor.identity 3 2)), auxVec 3 q)`, the reindexed slack vector equals
`![max (q 0) 0, max (q 1) 0, 0]`. -/
theorem slack_auxMatrix_identity_three_two_eq (q : Fin 2 → ℝ)
    {y : Fin (monomialCount 3 2) → ℝ}
    (hy : Complementarity.IsLCPSolution (auxMatrix (CubicTensor.identity 3 2)) (auxVec 3 q) y) :
    ((auxMatrix (CubicTensor.identity 3 2)) *ᵥ y + auxVec 3 q) ∘
        finCongr monomialCount_three_two.symm =
      ![max (q 0) 0, max (q 1) 0, 0] := by
  let e := finCongr monomialCount_three_two.symm
  rw [Complementarity.isLCPSolution_iff] at hy
  obtain ⟨hy_nn, hw_nn, hcomp⟩ := hy
  have hmv := mulVec_auxMatrix_identity_three_two y
  have hqv := auxVec_three_comp_finCongr q
  have hcoord : ∀ i : Fin 2,
      0 ≤ y (e ⟨i.val, by omega⟩) → 0 ≤ y (e ⟨i.val, by omega⟩) + q i →
        y (e ⟨i.val, by omega⟩) * (y (e ⟨i.val, by omega⟩) + q i) = 0 →
        y (e ⟨i.val, by omega⟩) + q i = max (q i) 0 := by
    intro i hynn hwnn hc
    rcases le_total 0 (q i) with hq | hq
    · rw [max_eq_left hq]
      rcases mul_eq_zero.mp hc with hy0 | hw0
      · linarith
      · linarith
    · rw [max_eq_right hq]
      rcases hq.eq_or_lt with hq0 | hqneg
      · rw [hq0] at hc ⊢
        nlinarith
      · have hypos : y (e ⟨i.val, by omega⟩) ≠ 0 := by intro h0; linarith
        exact (mul_eq_zero.mp hc).resolve_left hypos
  ext k
  have hm := congrFun hmv k
  have hq := congrFun hqv k
  simp only [Function.comp_apply, Pi.add_apply] at hm hq ⊢
  rw [hm, hq]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  · have hw0 := hw_nn (e 0); have hc0 := hcomp (e 0)
    have hm0 := congrFun hmv 0; have hq0 := congrFun hqv 0
    simp only [Function.comp_apply, Pi.add_apply, Matrix.cons_val_zero] at hw0 hc0 hm0 hq0
    rw [hm0, hq0] at hw0 hc0
    exact hcoord 0 (hy_nn (e 0)) hw0 hc0
  · have hw1 := hw_nn (e 1); have hc1 := hcomp (e 1)
    have hm1 := congrFun hmv 1; have hq1 := congrFun hqv 1
    simp only [Function.comp_apply, Pi.add_apply, Matrix.cons_val_one] at hw1 hc1 hm1 hq1
    rw [hm1, hq1] at hw1 hc1
    exact hcoord 1 (hy_nn (e 1)) hw1 hc1
  · ring

/-- For every `q : Fin 2 → ℝ`, `TCP(q, CubicTensor.identity 3 2)` has an `ω`-unique solution. -/
theorem hasWUniqueTCPSolution_identity_three_two (q : Fin 2 → ℝ) :
    Complementarity.HasWUniqueTCPSolution (CubicTensor.identity 3 2) q :=
  Complementarity.hasWUniqueTCPSolution_of_hasWUniqueLCPSolution_auxMatrix (by decide : 2 ≤ 3)
    (hasWUniqueLCPSolution_auxMatrix_identity_three_two q)

/-- Order-`4`, dimension-`2` real cubic tensor with entries `a_{0000} = 1`, `a_{0001} = -2`,
`a_{0011} = 1`, `a_{1111} = 1`, and `0` elsewhere. -/
def auxExampleFourTwoTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then 1
    else if idx = ![0, 0, 0, 1] then -2
    else if idx = ![0, 0, 1, 1] then 1
    else if idx = ![1, 1, 1, 1] then 1
    else 0

/-- Definitional expansion of `CubicTensor.auxExampleFourTwoTensor`. -/
theorem auxExampleFourTwoTensor_def :
    auxExampleFourTwoTensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![0, 0, 0, 1] then -2
      else if idx = ![0, 0, 1, 1] then 1
      else if idx = ![1, 1, 1, 1] then 1
      else 0 :=
  rfl

@[simp, grind =]
theorem auxExampleFourTwoTensor_apply (idx : Fin 4 → Fin 2) :
    auxExampleFourTwoTensor idx =
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![0, 0, 0, 1] then -2
      else if idx = ![0, 0, 1, 1] then 1
      else if idx = ![1, 1, 1, 1] then 1
      else 0 :=
  rfl

/-- There are `4` homogeneous cubic monomials (`m = 4`, degree `m - 1 = 3`) in `2` variables:
`x_0^3`, `x_1^3`, `x_0^2 x_1`, and `x_0 x_1^2`. -/
theorem monomialCount_four_two : monomialCount 4 2 = 4 := by
  rw [monomialCount_eq_choose (by decide) (by decide)]
  decide

private lemma mgloBasisEquiv_four_two_mixed_mem (k : Fin 4) (hk : 2 ≤ k.val) :
    (mgloBasisEquiv 4 2 (finCongr monomialCount_four_two.symm k)).1 = ![2, 1] ∨
      (mgloBasisEquiv 4 2 (finCongr monomialCount_four_two.symm k)).1 = ![1, 2] := by
  set jk : Fin (monomialCount 4 2) := finCongr monomialCount_four_two.symm k
  have hjk : 2 ≤ jk.val := hk
  have hnotp : ¬ IsPurePower (mgloBasisEquiv 4 2 jk).1 :=
    hasAtLeastTwoNonzero_iff_not_isPurePower.mp
      (hasAtLeastTwoNonzero_mgloBasisEquiv_of_le (by decide : 2 ≤ 4) hjk)
  have hsum : (mgloBasisEquiv 4 2 jk).1 0 + (mgloBasisEquiv 4 2 jk).1 1 = 3 := by
    have h := (mgloBasisEquiv 4 2 jk).2
    rwa [Fin.sum_univ_two] at h
  have hne0 : (mgloBasisEquiv 4 2 jk).1 0 ≠ 0 := by
    intro h0
    refine hnotp fun i ↦ ?_
    rw [Fin.sum_univ_two, hsum]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  have hne1 : (mgloBasisEquiv 4 2 jk).1 1 ≠ 0 := by
    intro h1
    refine hnotp fun i ↦ ?_
    rw [Fin.sum_univ_two, hsum]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  rcases (by omega :
      ((mgloBasisEquiv 4 2 jk).1 0 = 2 ∧ (mgloBasisEquiv 4 2 jk).1 1 = 1) ∨
        ((mgloBasisEquiv 4 2 jk).1 0 = 1 ∧ (mgloBasisEquiv 4 2 jk).1 1 = 2)) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine Or.inl (funext fun i ↦ ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact h0
    · exact h1
  · refine Or.inr (funext fun i ↦ ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact h0
    · exact h1

private lemma mgloBasisEquiv_four_two_two_and_three :
    (mgloBasisEquiv 4 2 (finCongr monomialCount_four_two.symm 2)).1 = ![2, 1] ∧
      (mgloBasisEquiv 4 2 (finCongr monomialCount_four_two.symm 3)).1 = ![1, 2] := by
  have hlt : finCongr monomialCount_four_two.symm 2 <
      finCongr monomialCount_four_two.symm 3 := by decide
  have hmglo : MgloGt
      (mgloBasisEquiv 4 2 (finCongr monomialCount_four_two.symm 2)).1
      (mgloBasisEquiv 4 2 (finCongr monomialCount_four_two.symm 3)).1 :=
    mgloBasisEquiv_lt_iff.mp hlt
  rcases mgloBasisEquiv_four_two_mixed_mem 2 le_rfl with h2 | h2 <;>
    rcases mgloBasisEquiv_four_two_mixed_mem 3 (by decide) with h3 | h3
  · rw [h2, h3] at hmglo; exact absurd hmglo (mgloGt_irrefl _)
  · exact ⟨h2, h3⟩
  · rw [h2, h3] at hmglo; exact absurd hmglo (by decide)
  · rw [h2, h3] at hmglo; exact absurd hmglo (mgloGt_irrefl _)

private lemma monomialCoeff_auxExampleFourTwoTensor :
    monomialCoeff auxExampleFourTwoTensor 0 ![2, 1] = -2 ∧
      monomialCoeff auxExampleFourTwoTensor 0 ![1, 2] = 1 ∧
      monomialCoeff auxExampleFourTwoTensor 1 ![2, 1] = 0 ∧
      monomialCoeff auxExampleFourTwoTensor 1 ![1, 2] = 0 := by
  have hm1 : ∀ α : Fin 2 → ℕ, α 0 ≠ 0 → monomialCoeff auxExampleFourTwoTensor 1 α = 0 := by
    intro α hα0
    simp only [monomialCoeff_apply, Nat.zero_lt_succ, ↓reduceDIte]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    split_ifs with hc
    · have hne0 : idx ≠ ![0, 0, 0, 0] := fun h ↦ by subst h; exact absurd hc.1 (by decide)
      have hne1 : idx ≠ ![0, 0, 0, 1] := fun h ↦ by subst h; exact absurd hc.1 (by decide)
      have hne2 : idx ≠ ![0, 0, 1, 1] := fun h ↦ by subst h; exact absurd hc.1 (by decide)
      have hne3 : idx ≠ ![1, 1, 1, 1] := fun h ↦ by
        subst h
        have hc0 := hc.2 0
        have hcard : ((Finset.univ.erase (0 : Fin 4)).filter
            fun l ↦ (![1, 1, 1, 1] : Fin 4 → Fin 2) l = 0).card = 0 := by decide
        exact hα0 (hc0.symm.trans hcard)
      simp [auxExampleFourTwoTensor_apply, hne0, hne1, hne2, hne3]
    · rfl
  refine ⟨?_, ?_, hm1 _ (by decide), hm1 _ (by decide)⟩
  · simp only [monomialCoeff_apply, Nat.zero_lt_succ, ↓reduceDIte]
    rw [Finset.sum_eq_single ![0, 0, 0, 1]]
    · have hcond : (![0, 0, 0, 1] : Fin 4 → Fin 2) 0 = 0 ∧
          ∀ k : Fin 2,
            ((Finset.univ.erase (0 : Fin 4)).filter
              fun l ↦ (![0, 0, 0, 1] : Fin 4 → Fin 2) l = k).card =
              (![2, 1] : Fin 2 → ℕ) k := by decide
      simp [hcond, auxExampleFourTwoTensor_apply]
    · intro idx _ hne
      split_ifs with hc
      · have hne0 : idx ≠ ![0, 0, 0, 0] := fun h ↦ by subst h; have := hc.2 1; revert this; decide
        have hne2 : idx ≠ ![0, 0, 1, 1] := fun h ↦ by subst h; have := hc.2 1; revert this; decide
        have hne3 : idx ≠ ![1, 1, 1, 1] := fun h ↦ by subst h; have := hc.1; revert this; decide
        simp [auxExampleFourTwoTensor_apply, hne, hne0, hne2, hne3]
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [monomialCoeff_apply, Nat.zero_lt_succ, ↓reduceDIte]
    rw [Finset.sum_eq_single ![0, 0, 1, 1]]
    · have hcond : (![0, 0, 1, 1] : Fin 4 → Fin 2) 0 = 0 ∧
          ∀ k : Fin 2,
            ((Finset.univ.erase (0 : Fin 4)).filter
              fun l ↦ (![0, 0, 1, 1] : Fin 4 → Fin 2) l = k).card =
              (![1, 2] : Fin 2 → ℕ) k := by decide
      simp [hcond, auxExampleFourTwoTensor_apply]
    · intro idx _ hne
      split_ifs with hc
      · have hne0 : idx ≠ ![0, 0, 0, 0] := fun h ↦ by subst h; have := hc.2 1; revert this; decide
        have hne1 : idx ≠ ![0, 0, 0, 1] := fun h ↦ by subst h; have := hc.2 1; revert this; decide
        have hne3 : idx ≠ ![1, 1, 1, 1] := fun h ↦ by subst h; have := hc.1; revert this; decide
        simp [auxExampleFourTwoTensor_apply, hne, hne0, hne1, hne3]
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Reindexed along `finCongr monomialCount_four_two.symm : Fin 4 ≃ Fin (monomialCount 4 2)`, the
`4 × 4` auxiliary matrix of `auxExampleFourTwoTensor` equals
`Matrix.of ![![1, 0, -2, 1], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]`. -/
theorem auxMatrix_auxExampleFourTwoTensor_submatrix :
    (auxMatrix auxExampleFourTwoTensor).submatrix
        (finCongr monomialCount_four_two.symm)
        (finCongr monomialCount_four_two.symm) =
      Matrix.of ![![1, 0, -2, 1], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
  have hbasis0 : (mgloBasisEquiv 4 2 (finCongr monomialCount_four_two.symm 0)).1 =
      Pi.single 0 3 := mgloBasisEquiv_castLE (by decide : 2 ≤ 4) 0
  have hbasis1 : (mgloBasisEquiv 4 2 (finCongr monomialCount_four_two.symm 1)).1 =
      Pi.single 1 3 := mgloBasisEquiv_castLE (by decide : 2 ≤ 4) 1
  obtain ⟨hbasis2, hbasis3⟩ := mgloBasisEquiv_four_two_two_and_three
  obtain ⟨hm02, hm03, hm12, hm13⟩ := monomialCoeff_auxExampleFourTwoTensor
  ext i j
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.submatrix_apply]
  · rw [auxMatrix_apply]
    split_ifs with hi
    · rw [show (⟨_, hi⟩ : Fin 2) = 0 from rfl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [coeffMatrix_apply, hbasis0, monomialCoeff_single_eq (by decide)]
        have hidx : (fun l : Fin 4 ↦ if l.val = 0 then (0 : Fin 2) else 0) = ![0, 0, 0, 0] := by
          ext l; fin_cases l <;> rfl
        rw [hidx]; simp
      · rw [coeffMatrix_apply, hbasis1, monomialCoeff_single_eq (by decide)]
        have hidx : (fun l : Fin 4 ↦ if l.val = 0 then (0 : Fin 2) else 1) = ![0, 1, 1, 1] := by
          ext l; fin_cases l <;> rfl
        rw [hidx, auxExampleFourTwoTensor_apply]
        split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [coeffMatrix_apply, hbasis2, hm02]; rfl
      · rw [coeffMatrix_apply, hbasis3, hm03]; rfl
    · exact absurd (by decide : (finCongr monomialCount_four_two.symm 0).val < 2) hi
  · rw [auxMatrix_apply]
    split_ifs with hi
    · rw [show (⟨_, hi⟩ : Fin 2) = 1 from rfl]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [coeffMatrix_apply, hbasis0, monomialCoeff_single_eq (by decide)]
        have hidx : (fun l : Fin 4 ↦ if l.val = 0 then (1 : Fin 2) else 0) = ![1, 0, 0, 0] := by
          ext l; fin_cases l <;> rfl
        rw [hidx, auxExampleFourTwoTensor_apply]
        split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [coeffMatrix_apply, hbasis1, monomialCoeff_single_eq (by decide)]
        have hidx : (fun l : Fin 4 ↦ if l.val = 0 then (1 : Fin 2) else 1) = ![1, 1, 1, 1] := by
          ext l; fin_cases l <;> rfl
        rw [hidx, auxExampleFourTwoTensor_apply]
        split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [coeffMatrix_apply, hbasis2, hm12]; rfl
      · rw [coeffMatrix_apply, hbasis3, hm13]; rfl
    · exact absurd (by decide : (finCongr monomialCount_four_two.symm 1).val < 2) hi
  · rw [auxMatrix_apply]
    split_ifs with hi
    · exact absurd hi (by decide)
    · fin_cases j <;> rfl
  · rw [auxMatrix_apply]
    split_ifs with hi
    · exact absurd hi (by decide)
    · fin_cases j <;> rfl

private lemma vecContract_auxExampleFourTwoTensor (x : Fin 2 → ℝ) :
    auxExampleFourTwoTensor.vecContract x =
      ![x 0 ^ 3 - 2 * x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2, x 1 ^ 3] := by
  let e := finCongr monomialCount_four_two.symm
  have he0 : e 0 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 4)) 0 := Fin.ext rfl
  have he1 : e 1 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 4)) 1 := Fin.ext rfl
  obtain ⟨hbasis2, hbasis3⟩ := mgloBasisEquiv_four_two_two_and_three
  have hlift0 : monomialLift 4 x (e 0) = x 0 ^ 3 := by
    rw [he0, monomialLift_castLE (by decide)]
  have hlift1 : monomialLift 4 x (e 1) = x 1 ^ 3 := by
    rw [he1, monomialLift_castLE (by decide)]
  have hlift2 : monomialLift 4 x (e 2) = x 0 ^ 2 * x 1 := by
    rw [monomialLift_apply, hbasis2, evalMonomial_def, Fin.prod_univ_two]
    simp
  have hlift3 : monomialLift 4 x (e 3) = x 0 * x 1 ^ 2 := by
    rw [monomialLift_apply, hbasis3, evalMonomial_def, Fin.prod_univ_two]
    simp
  have hsub := auxMatrix_auxExampleFourTwoTensor_submatrix
  ext i
  rw [← auxMatrix_mulVec_monomialLift_castLE (by decide : 2 ≤ 4), Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp e]
  fin_cases i <;> dsimp only
  · change (∑ k : Fin 4, auxMatrix auxExampleFourTwoTensor (e 0) (e k) *
        monomialLift 4 x (e k)) = _
    have hrow := fun k ↦ congrFun (congrFun hsub 0) k
    simp only [Matrix.submatrix_apply] at hrow
    rw [Fin.sum_univ_four, hrow 0, hrow 1, hrow 2, hrow 3, hlift0, hlift1, hlift2, hlift3]
    dsimp
    ring
  · change (∑ k : Fin 4, auxMatrix auxExampleFourTwoTensor (e 1) (e k) *
        monomialLift 4 x (e k)) = _
    have hrow := fun k ↦ congrFun (congrFun hsub 1) k
    simp only [Matrix.submatrix_apply] at hrow
    rw [Fin.sum_univ_four, hrow 0, hrow 1, hrow 2, hrow 3, hlift0, hlift1, hlift2, hlift3]
    dsimp
    ring

/-- The vector `![0, 1]` solves `TCP(![0, -1], auxExampleFourTwoTensor)`. -/
theorem isTCPSolution_auxExampleFourTwoTensor_zero_one :
    Complementarity.IsTCPSolution auxExampleFourTwoTensor ![0, -1] ![0, 1] := by
  rw [Complementarity.isTCPSolution_iff, vecContract_auxExampleFourTwoTensor]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩

/-- The vector `![1, 1]` solves `TCP(![0, -1], auxExampleFourTwoTensor)`. -/
theorem isTCPSolution_auxExampleFourTwoTensor_one_one :
    Complementarity.IsTCPSolution auxExampleFourTwoTensor ![0, -1] ![1, 1] := by
  rw [Complementarity.isTCPSolution_iff, vecContract_auxExampleFourTwoTensor]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩

/-- For `q = ![0, -1]`, the solution set of `TCP(q, auxExampleFourTwoTensor)` equals
`{![0, 1], ![1, 1]}`. -/
theorem tcpSolutionSet_auxExampleFourTwoTensor :
    Complementarity.tcpSolutionSet auxExampleFourTwoTensor ![0, -1] = {![0, 1], ![1, 1]} := by
  ext x
  rw [Complementarity.mem_tcpSolutionSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [Complementarity.isTCPSolution_iff, vecContract_auxExampleFourTwoTensor] at hx
    obtain ⟨hx_nn, hw_nn, hcomp⟩ := hx
    have hx1_nn := hx_nn 1
    have hw1 := hw_nn 1
    have hc0 := hcomp 0
    have hc1 := hcomp 1
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero] at hw1 hc0 hc1
    have hx1_ne : x 1 ≠ 0 := by
      intro h0
      rw [h0] at hw1
      norm_num at hw1
    have hx1_cube : x 1 ^ 3 - 1 = 0 := (mul_eq_zero.mp hc1).resolve_left hx1_ne
    have hx1 : x 1 = 1 := by
      have hfac : (x 1 - 1) * ((x 1 + 1 / 2) ^ 2 + 3 / 4) = 0 := by linear_combination hx1_cube
      have hpos : 0 < (x 1 + 1 / 2) ^ 2 + 3 / 4 := by positivity
      linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
    rw [hx1] at hc0
    have hfac0 : x 0 ^ 2 * (x 0 - 1) ^ 2 = 0 := by linear_combination hc0
    rcases mul_eq_zero.mp hfac0 with hx0_sq | hx01_sq
    · have hx0 : x 0 = 0 := by nlinarith
      exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
    · have hx0 : x 0 = 1 := by nlinarith
      exact Or.inr (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  · rintro (rfl | rfl)
    · exact isTCPSolution_auxExampleFourTwoTensor_zero_one
    · exact isTCPSolution_auxExampleFourTwoTensor_one_one

/-- Reindexed along `finCongr monomialCount_four_two.symm`, the cubic monomial lift of `![0, 1]`
equals `![0, 1, 0, 0]`. -/
theorem monomialLift_four_zero_one :
    monomialLift 4 (![0, 1] : Fin 2 → ℝ) ∘ finCongr monomialCount_four_two.symm =
      ![0, 1, 0, 0] := by
  let e := finCongr monomialCount_four_two.symm
  have he0 : e 0 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 4)) 0 := Fin.ext rfl
  have he1 : e 1 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 4)) 1 := Fin.ext rfl
  obtain ⟨hbasis2, hbasis3⟩ := mgloBasisEquiv_four_two_two_and_three
  ext k
  fin_cases k <;> simp only [Function.comp_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · change monomialLift 4 (![0, 1] : Fin 2 → ℝ) (e 0) = _
    rw [he0, monomialLift_castLE (by decide)]; norm_num
  · change monomialLift 4 (![0, 1] : Fin 2 → ℝ) (e 1) = _
    rw [he1, monomialLift_castLE (by decide)]; norm_num
  · rw [monomialLift_apply, hbasis2, evalMonomial_def, Fin.prod_univ_two]; norm_num
  · rw [monomialLift_apply, hbasis3, evalMonomial_def, Fin.prod_univ_two]; norm_num

/-- Reindexed along `finCongr monomialCount_four_two.symm`, the cubic monomial lift of `![1, 1]`
equals `![1, 1, 1, 1]`. -/
theorem monomialLift_four_one_one :
    monomialLift 4 (![1, 1] : Fin 2 → ℝ) ∘ finCongr monomialCount_four_two.symm =
      ![1, 1, 1, 1] := by
  let e := finCongr monomialCount_four_two.symm
  have he0 : e 0 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 4)) 0 := Fin.ext rfl
  have he1 : e 1 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 4)) 1 := Fin.ext rfl
  obtain ⟨hbasis2, hbasis3⟩ := mgloBasisEquiv_four_two_two_and_three
  ext k
  fin_cases k <;> simp only [Function.comp_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · change monomialLift 4 (![1, 1] : Fin 2 → ℝ) (e 0) = _
    rw [he0, monomialLift_castLE (by decide)]; norm_num
  · change monomialLift 4 (![1, 1] : Fin 2 → ℝ) (e 1) = _
    rw [he1, monomialLift_castLE (by decide)]; norm_num
  · rw [monomialLift_apply, hbasis2, evalMonomial_def, Fin.prod_univ_two]; norm_num
  · rw [monomialLift_apply, hbasis3, evalMonomial_def, Fin.prod_univ_two]; norm_num

/-- The monomial lift `monomialLift 4 ![0, 1]` solves the auxiliary
`LCP(auxMatrix auxExampleFourTwoTensor, auxVec 4 ![0, -1])`. -/
theorem isLCPSolution_auxMatrix_auxExampleFourTwoTensor_zero_one :
    Complementarity.IsLCPSolution (auxMatrix auxExampleFourTwoTensor)
      (auxVec 4 ![0, -1]) (monomialLift 4 ![0, 1]) :=
  isTCPSolution_auxExampleFourTwoTensor_zero_one.isLCPSolution_auxMatrix_monomialLift
    (by decide : 2 ≤ 4)

/-- The monomial lift `monomialLift 4 ![1, 1]` solves the auxiliary
`LCP(auxMatrix auxExampleFourTwoTensor, auxVec 4 ![0, -1])`. -/
theorem isLCPSolution_auxMatrix_auxExampleFourTwoTensor_one_one :
    Complementarity.IsLCPSolution (auxMatrix auxExampleFourTwoTensor)
      (auxVec 4 ![0, -1]) (monomialLift 4 ![1, 1]) :=
  isTCPSolution_auxExampleFourTwoTensor_one_one.isLCPSolution_auxMatrix_monomialLift
    (by decide : 2 ≤ 4)

private lemma slack_auxMatrix_auxExampleFourTwoTensor (y : Fin (monomialCount 4 2) → ℝ) :
    (auxMatrix auxExampleFourTwoTensor *ᵥ y + auxVec 4 ![0, -1]) ∘
        finCongr monomialCount_four_two.symm =
      ![y (finCongr monomialCount_four_two.symm 0) -
          2 * y (finCongr monomialCount_four_two.symm 2) +
          y (finCongr monomialCount_four_two.symm 3),
        y (finCongr monomialCount_four_two.symm 1) - 1, 0, 0] := by
  let e := finCongr monomialCount_four_two.symm
  have he0 : e 0 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 4)) 0 := Fin.ext rfl
  have he1 : e 1 = Fin.castLE (le_monomialCount (by decide : 2 ≤ 4)) 1 := Fin.ext rfl
  have he2 : 2 ≤ (e 2).val := le_rfl
  have he3 : 2 ≤ (e 3).val := by decide
  have hsub := auxMatrix_auxExampleFourTwoTensor_submatrix
  ext i
  simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hrow := fun k ↦ congrFun (congrFun hsub 0) k
    simp only [Matrix.submatrix_apply] at hrow
    have hq : auxVec 4 (![0, -1] : Fin 2 → ℝ) (e 0) = 0 := by
      rw [he0, auxVec_castLE (by decide)]; rfl
    rw [Fin.sum_univ_four, hrow 0, hrow 1, hrow 2, hrow 3, hq]; dsimp; ring
  · have hrow := fun k ↦ congrFun (congrFun hsub 1) k
    simp only [Matrix.submatrix_apply] at hrow
    have hq : auxVec 4 (![0, -1] : Fin 2 → ℝ) (e 1) = -1 := by
      rw [he1, auxVec_castLE (by decide)]; rfl
    rw [Fin.sum_univ_four, hrow 0, hrow 1, hrow 2, hrow 3, hq]; dsimp; ring
  · have hrow := fun k ↦ congrFun (congrFun hsub 2) k
    simp only [Matrix.submatrix_apply] at hrow
    have hq : auxVec 4 (![0, -1] : Fin 2 → ℝ) (e 2) = 0 := auxVec_of_le _ he2
    rw [Fin.sum_univ_four, hrow 0, hrow 1, hrow 2, hrow 3, hq]; simp
  · have hrow := fun k ↦ congrFun (congrFun hsub 3) k
    simp only [Matrix.submatrix_apply] at hrow
    have hq : auxVec 4 (![0, -1] : Fin 2 → ℝ) (e 3) = 0 := auxVec_of_le _ he3
    rw [Fin.sum_univ_four, hrow 0, hrow 1, hrow 2, hrow 3, hq]; simp

/-- Exact solution-set characterization for
`LCP(auxMatrix auxExampleFourTwoTensor, auxVec 4 ![0, -1])`: `y` is a solution if and only if its
MGLO coordinates `(y_0, y_1, y_2, y_3)` satisfy either
`y_0 = 2 * y_2 - y_3 ∧ y_1 = 1 ∧ 0 ≤ y_3 ∧ y_3 ≤ 2 * y_2` or
`y_0 = 0 ∧ y_1 = 1 ∧ 0 ≤ y_2 ∧ 2 * y_2 ≤ y_3`. -/
theorem isLCPSolution_auxMatrix_auxExampleFourTwoTensor_iff
    (y : Fin (monomialCount 4 2) → ℝ) :
    Complementarity.IsLCPSolution (auxMatrix auxExampleFourTwoTensor) (auxVec 4 ![0, -1]) y ↔
      (y (finCongr monomialCount_four_two.symm 0) =
          2 * y (finCongr monomialCount_four_two.symm 2) -
            y (finCongr monomialCount_four_two.symm 3) ∧
        y (finCongr monomialCount_four_two.symm 1) = 1 ∧
        0 ≤ y (finCongr monomialCount_four_two.symm 3) ∧
        y (finCongr monomialCount_four_two.symm 3) ≤
          2 * y (finCongr monomialCount_four_two.symm 2)) ∨
      (y (finCongr monomialCount_four_two.symm 0) = 0 ∧
        y (finCongr monomialCount_four_two.symm 1) = 1 ∧
        0 ≤ y (finCongr monomialCount_four_two.symm 2) ∧
        2 * y (finCongr monomialCount_four_two.symm 2) ≤
          y (finCongr monomialCount_four_two.symm 3)) := by
  let e := finCongr monomialCount_four_two.symm
  rw [Complementarity.isLCPSolution_iff, e.symm.forall_congr_left,
    e.symm.forall_congr_left, e.symm.forall_congr_left]
  simp only [Equiv.symm_symm]
  have hslack : ∀ k : Fin 4,
      (auxMatrix auxExampleFourTwoTensor *ᵥ y + auxVec 4 ![0, -1]) (e k) =
        (![y (e 0) - 2 * y (e 2) + y (e 3), y (e 1) - 1, 0, 0] : Fin 4 → ℝ) k := fun k ↦ by
    simpa only [Function.comp_apply] using
      congrFun (slack_auxMatrix_auxExampleFourTwoTensor y) k
  simp_rw [hslack]
  constructor
  · rintro ⟨hy, hw, hc⟩
    have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3
    have hw0 := hw 0; have hw1 := hw 1
    have hc0 := hc 0; have hc1 := hc 1
    dsimp at hy0 hy1 hy2 hy3 hw0 hw1 hc0 hc1
    have h1 : y (e 1) = 1 := by nlinarith
    rcases le_total (y (e 3)) (2 * y (e 2)) with hle | hge
    · refine Or.inl ⟨?_, h1, hy3, hle⟩
      rcases mul_eq_zero.mp hc0 with h0 | hw0_eq
      · linarith
      · linarith
    · refine Or.inr ⟨?_, h1, hy2, hge⟩
      rcases mul_eq_zero.mp hc0 with h0 | hw0_eq
      · exact h0
      · linarith
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        rcases h with ⟨h0, h1, h3, hle⟩ | ⟨h0, h1, h2, hge⟩ <;> linarith
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> dsimp <;>
        rcases h with ⟨h0, h1, h3, hle⟩ | ⟨h0, h1, h2, hge⟩ <;> linarith
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> dsimp
      · rcases h with ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ <;> rw [h0] <;> ring
      · rcases h with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ <;> rw [h1] <;> ring
      · ring
      · ring

end Examples

end CubicTensor

end arxiv_2203_08582

end Papers
