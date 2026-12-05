module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Yaya Li, Wei Cheng, Dean
   Crnković, Denis Krotov, Patrick Solé, "Self-dual Hadamard bent sequences", arXiv:2203.16439,
   https://arxiv.org/abs/2203.16439, DOI: https://doi.org/10.1007/s11424-023-2276-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16439.Defs
public import PaperLib.LinearAlgebra.Matrix.Monomial
public import PaperLib.Combinatorics.HadamardMatrix.Equivalence

import Mathlib.GroupTheory.Index

/-!
# Monomial Groups, Hadamard Automorphisms, and Strong Equivalence

This module formalizes Section 3.1 (lines 202–221, 275–285, 311–330), the divisibility chain of
Section 3.3.2, and the Section 7 group-order count `(v! * 2^v)^2` at `v = 4` from Shi et al.,
"Self-dual Hadamard bent sequences" (`arXiv:2203.16439v1`):

1. **Signed permutation (monomial) group `M(v)`, sign-diagonal subgroup `S(v)`, and permutation
   subgroup `P(v)`**: `monomialSubgroup`, `signDiagSubgroup` (`≃* (n → ℤˣ)`), `permMatSubgroup`
   (`Equiv.Perm n ≃* permMatSubgroup n`), generation `signDiagSubgroup n ⊔ permMatSubgroup n = ⊤`,
   normality `Normal (signDiagSubgroup n)`, trivial intersection `⊓ = ⊥`, product bijection
   `monomialSubgroupEquivProd`, and exact order `|n|! * 2 ^ |n|`.
2. **Hadamard equivalence group `G(v)`**: `hadamardGroup n`, its action on `Matrix n n ℝ`,
   equivalence to `Matrix.IsHadamardEquiv` (`isHadamardEquiv_iff_exists_smul`), exact order
   `(|n|! * 2 ^ |n|) ^ 2`, and `Nat.card (hadamardGroup (Fin 4)) = 147456`.
3. **Automorphism hierarchy and divisibility chain**: `hadamardAut`, `hadamardSAut`,
   `hadamardPermCentralizerMat`, `hadamardPermCentralizer` (with `MulEquiv` between them),
   `hadamardPermInvolutionSet` (`C₂(H)`), injective homomorphisms `permCentralizerToSAut` and
   `sAutToAut`, and exact order divisibility `|C(H)| ∣ |SAut(H)| ∣ |Aut(H)|`.
4. **Strong equivalence and self-dual bent sequences**: `IsStrongEquiv`, Proposition 1
   (`propOne_sAut_preserves_selfDualBentSeq` and `MulAction` of `hadamardSAut H`), Proposition 2
   (`propTwo_strongEquiv_selfDualBentSet`), the `H` vs. `-H` remark
   (`neg_hadamardEquiv_and_disjoint_selfDualBentSet`), and Proposition 3
   (`propThree_bentSeq_selfDual_of_signDiag`).

## Verification

All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2203_16439

open scoped Matrix Nat

section UnitaryHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over `ℝ`, the inverse of a unitary matrix equals its transpose. -/
theorem coe_inv_eq_transpose (U : Matrix.unitaryGroup n ℝ) :
    ((U⁻¹ : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = (U : Matrix n n ℝ)ᵀ := by
  rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Every real unitary matrix `U` satisfies `U * Uᵀ = 1`. -/
theorem coe_unitaryGroup_mul_transpose (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp U.2
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Every real unitary matrix `U` satisfies `Uᵀ * U = 1`. -/
theorem coe_unitaryGroup_transpose_mul (U : Matrix.unitaryGroup n ℝ) :
    (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

end UnitaryHelpers

section MonomialGroups

private lemma real_norm_eq_one_iff {x : ℝ} : ‖x‖ = 1 ↔ x = 1 ∨ x = -1 := by
  rw [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]

private lemma real_mem_unitary_iff {x : ℝ} : x ∈ unitary ℝ ↔ x = 1 ∨ x = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one

private lemma real_mem_unitary_iff_norm_eq_one {x : ℝ} : x ∈ unitary ℝ ↔ ‖x‖ = 1 :=
  real_mem_unitary_iff.trans real_norm_eq_one_iff.symm

/-- The group `M(n)` of real unitary generalized permutation (monomial) matrices of order `n`,
realized as a subgroup of `Matrix.unitaryGroup n ℝ`. -/
def monomialSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Subgroup (Matrix.unitaryGroup n ℝ) where
  carrier := {U | (U : Matrix n n ℝ).IsGeneralizedPermutation}
  one_mem' := by
    change ((1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ).IsGeneralizedPermutation
    rw [Matrix.UnitaryGroup.one_val]
    exact Matrix.IsGeneralizedPermutation.one
  mul_mem' hU hV := by
    change ((_ * _ : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ).IsGeneralizedPermutation
    rw [Matrix.UnitaryGroup.mul_val]
    exact hU.mul hV
  inv_mem' hU := by
    change (((_⁻¹ : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)).IsGeneralizedPermutation
    rw [coe_inv_eq_transpose]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU.conjTranspose

section MonomialSubgroupAPI

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Membership characterization for `monomialSubgroup`. -/
@[simp, grind =]
theorem mem_monomialSubgroup {U : Matrix.unitaryGroup n ℝ} :
    U ∈ monomialSubgroup n ↔ (U : Matrix n n ℝ).IsGeneralizedPermutation := Iff.rfl

/-- Constructs an element of `monomialSubgroup n` from a generalized permutation matrix. -/
def mkMonomial (U : Matrix n n ℝ) (hU : U.IsGeneralizedPermutation) : monomialSubgroup n :=
  ⟨⟨U, hU.mem_unitaryGroup⟩, hU⟩

/-- Underlying matrix of `mkMonomial U hU`. -/
@[simp]
theorem coe_mkMonomial (U : Matrix n n ℝ) (hU : U.IsGeneralizedPermutation) :
    ((mkMonomial U hU : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = U := by
  rfl

/-- The underlying matrix of `1 : monomialSubgroup n` is `1`. -/
@[simp]
theorem coe_monomialSubgroup_one :
    (((1 : monomialSubgroup n) : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = 1 :=
  Matrix.UnitaryGroup.one_val

/-- The underlying matrix of a product in `monomialSubgroup n` is the matrix product. -/
@[simp]
theorem coe_monomialSubgroup_mul (P Q : monomialSubgroup n) :
    (((P * Q : monomialSubgroup n) : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) =
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *
        ((Q : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) :=
  Matrix.UnitaryGroup.mul_val (P : Matrix.unitaryGroup n ℝ) (Q : Matrix.unitaryGroup n ℝ)

/-- The underlying matrix of `P⁻¹` in `monomialSubgroup n` is the transpose of `P`. -/
theorem coe_monomialSubgroup_inv (P : monomialSubgroup n) :
    (((P⁻¹ : monomialSubgroup n) : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) =
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ :=
  coe_inv_eq_transpose (P : Matrix.unitaryGroup n ℝ)

/-- Every element of `monomialSubgroup n` has a generalized permutation underlying matrix. -/
theorem monomialSubgroup_isGeneralizedPermutation (P : monomialSubgroup n) :
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ).IsGeneralizedPermutation :=
  P.2

/-- Every element `P` of `monomialSubgroup n` satisfies `P * Pᵀ = 1`. -/
theorem monomialSubgroup_mul_transpose (P : monomialSubgroup n) :
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ = 1 :=
  coe_unitaryGroup_mul_transpose (P : Matrix.unitaryGroup n ℝ)

/-- Every element `P` of `monomialSubgroup n` satisfies `Pᵀ * P = 1`. -/
theorem monomialSubgroup_transpose_mul (P : monomialSubgroup n) :
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = 1 :=
  coe_unitaryGroup_transpose_mul (P : Matrix.unitaryGroup n ℝ)

/-- Extensionality for `monomialSubgroup n` via underlying real matrices. -/
theorem monomialSubgroup_ext {P Q : monomialSubgroup n}
    (h : ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) =
      ((Q : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) : P = Q :=
  Subtype.ext (Subtype.ext h)

/-- Left multiplication by a monomial matrix preserves `Discrepancy.IsSignVector`. -/
theorem isSignVector_monomialSubgroup_mulVec (P : monomialSubgroup n) {X : n → ℝ}
    (hX : Discrepancy.IsSignVector X) :
    Discrepancy.IsSignVector (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X) := by
  obtain ⟨σ, w, hw, hP⟩ := monomialSubgroup_isGeneralizedPermutation P
  rw [Discrepancy.isSignVector_iff]
  intro i
  have hsum : (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X) i = w i * X (σ⁻¹ i) := by
    have hzero : ∀ j : n, j ≠ σ⁻¹ i →
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) i j * X j = 0 := by
      intro j hj
      have hne : σ j ≠ i := fun h ↦ hj (by rw [← h]; exact (σ.symm_apply_apply j).symm)
      simp [hP i j, hne]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (σ⁻¹ i) hzero, hP i (σ⁻¹ i)]
    simp
  rw [hsum]
  rcases real_norm_eq_one_iff.mp (hw i) with hw1 | hw1 <;>
    rcases hX.eq_one_or_neg_one (σ⁻¹ i) with hx1 | hx1 <;>
    rw [hw1, hx1] <;> norm_num

end MonomialSubgroupAPI

/-- The subgroup `S(n)` of diagonal sign matrices in `monomialSubgroup n`. -/
def signDiagSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Subgroup (monomialSubgroup n) where
  carrier :=
    {P | ∃ w : n → ℝ, (∀ i, w i = 1 ∨ w i = -1) ∧
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = Matrix.diagonal w}
  one_mem' := ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by simp⟩
  mul_mem' := by
    rintro P Q ⟨w₁, hw₁, hP⟩ ⟨w₂, hw₂, hQ⟩
    refine ⟨fun i ↦ w₁ i * w₂ i, fun i ↦ ?_, ?_⟩
    · rcases hw₁ i with h1 | h1 <;> rcases hw₂ i with h2 | h2 <;> simp [h1, h2]
    · rw [coe_monomialSubgroup_mul, hP, hQ, Matrix.diagonal_mul_diagonal]
  inv_mem' := by
    rintro P ⟨w, hw, hP⟩
    refine ⟨w, hw, ?_⟩
    rw [coe_monomialSubgroup_inv, hP, Matrix.diagonal_transpose]

variable {n : Type*} [Fintype n] [DecidableEq n] in
/-- Membership characterization for `signDiagSubgroup`. -/
@[simp, grind =]
theorem mem_signDiagSubgroup {P : monomialSubgroup n} :
    P ∈ signDiagSubgroup n ↔
      ∃ w : n → ℝ, (∀ i, w i = 1 ∨ w i = -1) ∧
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = Matrix.diagonal w := Iff.rfl

private def unitsIntEquivBool : ℤˣ ≃ Bool where
  toFun u := decide (u = -1)
  invFun b := if b then -1 else 1
  left_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv b := by
    cases b <;> decide

private noncomputable def signDiagOfUnits (n : Type*) [Fintype n] [DecidableEq n] :
    (n → ℤˣ) →* signDiagSubgroup n where
  toFun u :=
    let w : n → ℝ := fun i ↦ ((u i : ℤ) : ℝ)
    have hw : ∀ i, w i = 1 ∨ w i = -1 := fun i ↦ by
      rcases Int.units_eq_one_or (u i) with h | h <;> simp [w, h]
    have hgp : (Matrix.diagonal w).IsGeneralizedPermutation :=
      Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mpr
        ⟨1, w, fun i ↦ real_norm_eq_one_iff.mpr (hw i), by simp⟩
    ⟨mkMonomial (Matrix.diagonal w) hgp, w, hw, by simp⟩
  map_one' := by
    apply Subtype.ext
    apply monomialSubgroup_ext
    simp [Matrix.diagonal_one]
  map_mul' u v := by
    apply Subtype.ext
    apply monomialSubgroup_ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, coe_mkMonomial,
      coe_mkMonomial, coe_mkMonomial, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij]

private lemma signDiagOfUnits_bijective (n : Type*) [Fintype n] [DecidableEq n] :
    Function.Bijective (signDiagOfUnits n) := by
  constructor
  · intro u v huv
    have hmat : Matrix.diagonal (fun i ↦ ((u i : ℤ) : ℝ)) =
        Matrix.diagonal (fun i ↦ ((v i : ℤ) : ℝ)) := by
      simpa [signDiagOfUnits] using
        congrArg (fun P : signDiagSubgroup n ↦
          ((P.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) huv
    ext i
    have hi := congrFun (congrFun hmat i) i
    simp only [Matrix.diagonal_apply_eq] at hi
    exact Int.cast_injective hi
  · rintro ⟨P, w, hw, hP⟩
    let u : n → ℤˣ := fun i ↦ if w i = 1 then 1 else -1
    refine ⟨u, Subtype.ext (monomialSubgroup_ext ?_)⟩
    rw [hP]
    simp only [signDiagOfUnits]
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases hw i with h1 | h1
      · simp [u, h1]
      · simp [u, h1, show (-1 : ℝ) ≠ 1 by norm_num]
    · simp [Matrix.diagonal_apply_ne _ hij]

/-- Group isomorphism between `signDiagSubgroup n` and `n → ℤˣ`. -/
noncomputable def signDiagSubgroupEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    signDiagSubgroup n ≃* (n → ℤˣ) :=
  (MulEquiv.ofBijective (signDiagOfUnits n) (signDiagOfUnits_bijective n)).symm

variable {n : Type*} [Fintype n] [DecidableEq n] in
/-- Underlying real matrix of `signDiagSubgroupEquiv.symm u`. -/
@[simp]
theorem coe_signDiagSubgroupEquiv_symm (u : n → ℤˣ) :
    ((((signDiagSubgroupEquiv n).symm u : signDiagSubgroup n) : monomialSubgroup n) :
      Matrix.unitaryGroup n ℝ).1 = Matrix.diagonal (fun i ↦ ((u i : ℤ) : ℝ)) := by
  rfl

/-- Exact cardinality of `signDiagSubgroup n`: `2 ^ |n|`. -/
theorem card_signDiagSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (signDiagSubgroup n) = 2 ^ Fintype.card n := by
  have heq : signDiagSubgroup n ≃ (n → Bool) :=
    (signDiagSubgroupEquiv n).toEquiv.trans (Equiv.piCongrRight fun _ ↦ unitsIntEquivBool)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

/-- The subgroup `P(n)` of permutation matrices in `monomialSubgroup n`. -/
def permMatSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Subgroup (monomialSubgroup n) where
  carrier := {P | ∃ σ : Equiv.Perm n,
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = Equiv.Perm.permMatrix ℝ σ}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro P Q ⟨σ, hP⟩ ⟨τ, hQ⟩
    refine ⟨τ * σ, ?_⟩
    rw [coe_monomialSubgroup_mul, hP, hQ, Matrix.permMatrix_mul]
  inv_mem' := by
    rintro P ⟨σ, hP⟩
    refine ⟨σ⁻¹, ?_⟩
    rw [coe_monomialSubgroup_inv, hP, Matrix.transpose_permMatrix]

variable {n : Type*} [Fintype n] [DecidableEq n] in
/-- Membership characterization for `permMatSubgroup`. -/
@[simp, grind =]
theorem mem_permMatSubgroup {P : monomialSubgroup n} :
    P ∈ permMatSubgroup n ↔
      ∃ σ : Equiv.Perm n,
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = Equiv.Perm.permMatrix ℝ σ := Iff.rfl

private def permMatHom (n : Type*) [Fintype n] [DecidableEq n] :
    Equiv.Perm n →* permMatSubgroup n where
  toFun σ :=
    have hgp : (Equiv.Perm.permMatrix ℝ σ⁻¹).IsGeneralizedPermutation :=
      Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mpr
        ⟨σ⁻¹, fun _ ↦ 1, fun _ ↦ norm_one, by simp⟩
    ⟨mkMonomial (Equiv.Perm.permMatrix ℝ σ⁻¹) hgp, σ⁻¹, by simp⟩
  map_one' := by
    apply Subtype.ext
    apply monomialSubgroup_ext
    simp
  map_mul' σ τ := by
    apply Subtype.ext
    apply monomialSubgroup_ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, coe_mkMonomial,
      coe_mkMonomial, coe_mkMonomial, mul_inv_rev, Matrix.permMatrix_mul]

private lemma permMatHom_bijective (n : Type*) [Fintype n] [DecidableEq n] :
    Function.Bijective (permMatHom n) := by
  constructor
  · intro σ τ hστ
    have hmat : Equiv.Perm.permMatrix ℝ σ⁻¹ = Equiv.Perm.permMatrix ℝ τ⁻¹ := by
      simpa [permMatHom] using
        congrArg (fun P : permMatSubgroup n ↦
          ((P.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) hστ
    have hinv : σ⁻¹ = τ⁻¹ := by
      ext i
      have hvec := congrFun (congrArg (fun M : Matrix n n ℝ ↦
        M *ᵥ Pi.single (σ⁻¹ i) (1 : ℝ)) hmat) i
      rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec] at hvec
      simp only [Function.comp_apply, Pi.single_apply, ite_true] at hvec
      have hti : τ⁻¹ i = σ⁻¹ i := by simpa [Equiv.Perm.inv_def] using hvec
      exact hti.symm
    exact inv_injective hinv
  · rintro ⟨P, σ, hP⟩
    refine ⟨σ⁻¹, Subtype.ext (monomialSubgroup_ext ?_)⟩
    simpa [permMatHom] using hP.symm

/-- Group isomorphism `Equiv.Perm n ≃* permMatSubgroup n` sending `σ` to `(σ⁻¹).permMatrix ℝ`,
matching Mathlib's `Matrix.permMatrixHom` convention where
`(σ * τ).permMatrix ℝ = τ.permMatrix ℝ * σ.permMatrix ℝ`. -/
noncomputable def permMatSubgroupEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    Equiv.Perm n ≃* permMatSubgroup n :=
  MulEquiv.ofBijective (permMatHom n) (permMatHom_bijective n)

variable {n : Type*} [Fintype n] [DecidableEq n] in
/-- Underlying real matrix of `permMatSubgroupEquiv n σ`. -/
@[simp]
theorem coe_permMatSubgroupEquiv (σ : Equiv.Perm n) :
    (((permMatSubgroupEquiv n σ : permMatSubgroup n) : monomialSubgroup n) :
      Matrix.unitaryGroup n ℝ).1 = Equiv.Perm.permMatrix ℝ σ⁻¹ := by
  rfl

/-- Exact cardinality of `permMatSubgroup n`: `|n|!`. -/
theorem card_permMatSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (permMatSubgroup n) = (Fintype.card n)! := by
  rw [Nat.card_congr (permMatSubgroupEquiv n).toEquiv.symm, Nat.card_eq_fintype_card,
    Fintype.card_perm]

section SemidirectStructure

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `signDiagSubgroup n` and `permMatSubgroup n` generate `monomialSubgroup n`. -/
theorem signDiagSubgroup_sup_permMatSubgroup :
    signDiagSubgroup n ⊔ permMatSubgroup n = ⊤ := by
  rw [eq_top_iff]
  intro P _
  obtain ⟨σ, w, hw, hP⟩ :=
    Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mp
      (monomialSubgroup_isGeneralizedPermutation P)
  have hw_sign : ∀ i, w i = 1 ∨ w i = -1 := fun i ↦ real_norm_eq_one_iff.mp (hw i)
  have hD_gp : (Matrix.diagonal w).IsGeneralizedPermutation :=
    Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mpr ⟨1, w, hw, by simp⟩
  have hQ_gp : (Equiv.Perm.permMatrix ℝ σ).IsGeneralizedPermutation :=
    Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mpr
      ⟨σ, fun _ ↦ 1, fun _ ↦ norm_one, by simp⟩
  let D : monomialSubgroup n := mkMonomial (Matrix.diagonal w) hD_gp
  let Q : monomialSubgroup n := mkMonomial (Equiv.Perm.permMatrix ℝ σ) hQ_gp
  have hPQ : P = D * Q := by
    apply monomialSubgroup_ext
    rw [coe_monomialSubgroup_mul, hP]
    simp [D, Q]
  have hD_mem : D ∈ signDiagSubgroup n := ⟨w, hw_sign, by simp [D]⟩
  have hQ_mem : Q ∈ permMatSubgroup n := ⟨σ, by simp [Q]⟩
  rw [hPQ]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hD_mem) (Subgroup.mem_sup_right hQ_mem)

private lemma permMatrix_mul_diagonal_mul_permMatrix_inv
    (σ : Equiv.Perm n) (w : n → ℝ) :
    Equiv.Perm.permMatrix ℝ σ * Matrix.diagonal w * Equiv.Perm.permMatrix ℝ σ⁻¹ =
      Matrix.diagonal (w ∘ σ) := by
  ext i j
  rw [Matrix.mul_apply]
  have hcol : ∀ k : n,
      (Equiv.Perm.permMatrix ℝ σ * Matrix.diagonal w) i k =
        if σ i = k then w k else 0 := fun k ↦ by
    rw [Matrix.mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp only [Option.mem_def, Option.some.injEq]
    split_ifs <;> simp
  have hrow : ∀ k : n, k ≠ σ i →
      (Equiv.Perm.permMatrix ℝ σ * Matrix.diagonal w) i k *
        Equiv.Perm.permMatrix ℝ σ⁻¹ k j = 0 := fun k hk ↦ by
    simp [hcol k, hk.symm]
  rw [Fintype.sum_eq_single (σ i) hrow, hcol (σ i), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- `signDiagSubgroup n` is a normal subgroup of `monomialSubgroup n`. -/
theorem normal_signDiagSubgroup : (signDiagSubgroup n).Normal where
  conj_mem D hD P := by
    rcases mem_signDiagSubgroup.mp hD with ⟨w, hw, hDw⟩
    obtain ⟨σ, u, hu, hP⟩ :=
      Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mp
        (monomialSubgroup_isGeneralizedPermutation P)
    have hu_sign : ∀ i, u i = 1 ∨ u i = -1 := fun i ↦ real_norm_eq_one_iff.mp (hu i)
    refine mem_signDiagSubgroup.mpr ⟨w ∘ σ, fun i ↦ hw (σ i), ?_⟩
    rw [coe_monomialSubgroup_mul, coe_monomialSubgroup_mul, coe_monomialSubgroup_inv,
      hP, hDw, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_permMatrix]
    have hconj :
        Matrix.diagonal u * Equiv.Perm.permMatrix ℝ σ * Matrix.diagonal w *
          (Equiv.Perm.permMatrix ℝ σ⁻¹ * Matrix.diagonal u) =
          Matrix.diagonal u *
            (Equiv.Perm.permMatrix ℝ σ * Matrix.diagonal w * Equiv.Perm.permMatrix ℝ σ⁻¹) *
            Matrix.diagonal u := by
      simp only [Matrix.mul_assoc]
    rw [hconj, permMatrix_mul_diagonal_mul_permMatrix_inv, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rcases hu_sign i with h1 | h1 <;> simp [h1]

/-- `signDiagSubgroup n` and `permMatSubgroup n` intersect trivially. -/
theorem signDiagSubgroup_inf_permMatSubgroup :
    signDiagSubgroup n ⊓ permMatSubgroup n = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rcases hP with ⟨⟨w, hw, hDw⟩, ⟨σ, hPσ⟩⟩
  have hmat : Matrix.diagonal w = Equiv.Perm.permMatrix ℝ σ := hDw.symm.trans hPσ
  have hw1 : ∀ i : n, w i = 1 ∧ σ i = i := fun i ↦ by
    have hij := congrFun (congrFun hmat i) (σ i)
    have hr : Equiv.Perm.permMatrix ℝ σ i (σ i) = 1 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [hr] at hij
    by_cases h : i = σ i
    · rw [← h, Matrix.diagonal_apply_eq] at hij
      exact ⟨hij, h.symm⟩
    · rw [Matrix.diagonal_apply_ne _ h] at hij
      exact False.elim (zero_ne_one hij)
  apply Subgroup.mem_bot.mpr
  apply monomialSubgroup_ext
  rw [coe_monomialSubgroup_one, hDw]
  ext i j
  by_cases h : i = j
  · subst h; simp [(hw1 i).1]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

end SemidirectStructure

/-- Canonical bijection between `monomialSubgroup n` and `(n → Bool) × Equiv.Perm n`. -/
noncomputable def monomialSubgroupEquivProd (n : Type*) [Fintype n] [DecidableEq n] :
    monomialSubgroup n ≃ (n → Bool) × Equiv.Perm n := by
  let ψ : (n → Bool) × Equiv.Perm n → monomialSubgroup n := fun p ↦
    (((signDiagSubgroupEquiv n).symm (fun i ↦ unitsIntEquivBool.symm (p.1 i)) :
      signDiagSubgroup n) : monomialSubgroup n) *
    ((permMatSubgroupEquiv n p.2 : permMatSubgroup n) : monomialSubgroup n)
  have hbij : Function.Bijective ψ := by
    constructor
    · rintro ⟨b₁, σ₁⟩ ⟨b₂, σ₂⟩ heq
      let D₁ := (signDiagSubgroupEquiv n).symm (fun i ↦ unitsIntEquivBool.symm (b₁ i))
      let D₂ := (signDiagSubgroupEquiv n).symm (fun i ↦ unitsIntEquivBool.symm (b₂ i))
      let Q₁ := permMatSubgroupEquiv n σ₁
      let Q₂ := permMatSubgroupEquiv n σ₂
      have hDQ : (D₂ : monomialSubgroup n)⁻¹ * (D₁ : monomialSubgroup n) =
          (Q₂ : monomialSubgroup n) * (Q₁ : monomialSubgroup n)⁻¹ := by
        have h1 : (D₁ : monomialSubgroup n) * (Q₁ : monomialSubgroup n) =
            (D₂ : monomialSubgroup n) * (Q₂ : monomialSubgroup n) := heq
        calc
          (D₂ : monomialSubgroup n)⁻¹ * (D₁ : monomialSubgroup n) =
              (D₂ : monomialSubgroup n)⁻¹ *
                ((D₁ : monomialSubgroup n) * (Q₁ : monomialSubgroup n)) *
                (Q₁ : monomialSubgroup n)⁻¹ := by group
          _ = (D₂ : monomialSubgroup n)⁻¹ *
                ((D₂ : monomialSubgroup n) * (Q₂ : monomialSubgroup n)) *
                (Q₁ : monomialSubgroup n)⁻¹ := by rw [h1]
          _ = (Q₂ : monomialSubgroup n) * (Q₁ : monomialSubgroup n)⁻¹ := by group
      have hmemD : (D₂ : monomialSubgroup n)⁻¹ * (D₁ : monomialSubgroup n) ∈
          signDiagSubgroup n :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ D₂.2) D₁.2
      have hmemQ : (D₂ : monomialSubgroup n)⁻¹ * (D₁ : monomialSubgroup n) ∈
          permMatSubgroup n := by
        rw [hDQ]
        exact Subgroup.mul_mem _ Q₂.2 (Subgroup.inv_mem _ Q₁.2)
      have hbot : (D₂ : monomialSubgroup n)⁻¹ * (D₁ : monomialSubgroup n) = 1 := by
        rw [← Subgroup.mem_bot, ← signDiagSubgroup_inf_permMatSubgroup]
        exact ⟨hmemD, hmemQ⟩
      have hD_eq : D₁ = D₂ := Subtype.ext (eq_of_inv_mul_eq_one hbot).symm
      have hQ_eq : Q₁ = Q₂ := by
        rw [hDQ] at hbot
        exact Subtype.ext (eq_of_mul_inv_eq_one hbot).symm
      have hb : b₁ = b₂ := by
        ext i
        have hu := congrFun ((signDiagSubgroupEquiv n).symm.injective hD_eq) i
        exact unitsIntEquivBool.symm.injective hu
      have hσ : σ₁ = σ₂ := (permMatSubgroupEquiv n).injective hQ_eq
      exact Prod.ext hb hσ
    · intro P
      obtain ⟨σ, w, hw, hP⟩ :=
        Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mp
          (monomialSubgroup_isGeneralizedPermutation P)
      let u : n → ℤˣ := fun i ↦ if w i = 1 then 1 else -1
      let b : n → Bool := fun i ↦ unitsIntEquivBool (u i)
      refine ⟨(b, σ⁻¹), monomialSubgroup_ext ?_⟩
      rw [hP]
      have hD_mat :
          ((((signDiagSubgroupEquiv n).symm (fun i ↦ unitsIntEquivBool.symm (b i)) :
            signDiagSubgroup n) : monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1 =
            Matrix.diagonal w := by
        rw [coe_signDiagSubgroupEquiv_symm]
        ext i j
        by_cases hij : i = j
        · subst hij
          rcases real_norm_eq_one_iff.mp (hw i) with h1 | h1
          · simp [b, u, h1]
          · simp [b, u, h1, show (-1 : ℝ) ≠ 1 by norm_num]
        · simp [Matrix.diagonal_apply_ne _ hij]
      have hQ_mat :
          (((permMatSubgroupEquiv n σ⁻¹ : permMatSubgroup n) : monomialSubgroup n) :
            Matrix.unitaryGroup n ℝ).1 = Equiv.Perm.permMatrix ℝ σ := by
        rw [coe_permMatSubgroupEquiv, inv_inv]
      dsimp only [ψ]
      rw [coe_monomialSubgroup_mul, hD_mat, hQ_mat]
  exact (Equiv.ofBijective ψ hbij).symm

/-- `monomialSubgroup n` is finite for any finite `n`. -/
instance instFiniteMonomialSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Finite (monomialSubgroup n) :=
  Finite.of_equiv _ (monomialSubgroupEquivProd n).symm

/-- Exact cardinality of `monomialSubgroup n`: `|n|! * 2 ^ |n|`. -/
theorem card_monomialSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (monomialSubgroup n) = (Fintype.card n)! * 2 ^ Fintype.card n := by
  rw [Nat.card_congr (monomialSubgroupEquivProd n), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_perm, mul_comm]

end MonomialGroups

section HadamardGroupAction

/-- The Hadamard equivalence group `G(n) = M(n) × M(n)ᵐᵒᵖ` acting on `n × n` real matrices via
`(P, op Q) • H = P * H * Q`. -/
abbrev hadamardGroup (n : Type*) [Fintype n] [DecidableEq n] :=
  monomialSubgroup n × (monomialSubgroup n)ᵐᵒᵖ

/-- Left action of `hadamardGroup n` on `Matrix n n ℝ` by `(P, op Q) • H = P * H * Q`. -/
instance instMulActionHadamardGroup (n : Type*) [Fintype n] [DecidableEq n] :
    MulAction (hadamardGroup n) (Matrix n n ℝ) where
  smul g H :=
    ((g.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
      ((g.2.unop : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)
  one_smul H := by
    change (((1 : monomialSubgroup n) : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
      (((1 : monomialSubgroup n) : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = H
    simp
  mul_smul g₁ g₂ H := by
    change (((g₁.1 * g₂.1 : monomialSubgroup n) : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
      (((g₂.2.unop * g₁.2.unop : monomialSubgroup n) : Matrix.unitaryGroup n ℝ) :
        Matrix n n ℝ) =
      ((g₁.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *
        (((g₂.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
          ((g₂.2.unop : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) *
        ((g₁.2.unop : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)
    simp only [coe_monomialSubgroup_mul, Matrix.mul_assoc]

section HadamardGroupSmulAPI

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Action of a general element `g : hadamardGroup n` on a matrix `H`. -/
@[simp]
theorem hadamardGroup_smul_apply (g : hadamardGroup n) (H : Matrix n n ℝ) :
    g • H =
      ((g.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
        ((g.2.unop : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := by
  rfl

/-- Action of a pair `(P, MulOpposite.op Q) : hadamardGroup n` on a matrix `H`. -/
theorem hadamardGroup_pair_smul (P Q : monomialSubgroup n) (H : Matrix n n ℝ) :
    ((P, MulOpposite.op Q) : hadamardGroup n) • H =
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
        ((Q : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := by
  rfl

/-- Every element of `hadamardGroup n` transforms `H` to a Hadamard-equivalent matrix. -/
theorem smul_isHadamardEquiv (g : hadamardGroup n) (H : Matrix n n ℝ) :
    (g • H).IsHadamardEquiv H := by
  obtain ⟨σ₁, u, hu, hP⟩ :=
    Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mp
      (monomialSubgroup_isGeneralizedPermutation g.1)
  obtain ⟨τ, w, hw, hQ⟩ :=
    Matrix.isGeneralizedPermutation_iff_permMatrix_mul_diagonal.mp
      (monomialSubgroup_isGeneralizedPermutation g.2.unop)
  rw [Matrix.isHadamardEquiv_trivialStar_iff]
  refine ⟨σ₁, τ.symm, u, w,
    fun i ↦ real_mem_unitary_iff_norm_eq_one.mpr (hu i),
    fun j ↦ real_mem_unitary_iff_norm_eq_one.mpr (hw j), fun i j ↦ ?_⟩
  rw [hadamardGroup_smul_apply, hP, hQ]
  have hL : ∀ k : n,
      (Matrix.diagonal u * Equiv.Perm.permMatrix ℝ σ₁) i k =
        if σ₁ i = k then u i else 0 := fun k ↦ by
    rw [Matrix.diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp only [Option.mem_def, Option.some.injEq]
    split_ifs <;> simp
  have hR : ∀ l : n,
      (Equiv.Perm.permMatrix ℝ τ * Matrix.diagonal w) l j =
        if l = τ.symm j then w j else 0 := fun l ↦ by
    rw [Matrix.mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp only [Option.mem_def, Option.some.injEq]
    have hiff : τ l = j ↔ l = τ.symm j := (Equiv.eq_symm_apply τ).symm
    split_ifs with h1 h2 h2
    · simp
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · simp
  rw [Matrix.mul_apply, Fintype.sum_eq_single (τ.symm j) (fun l hl ↦ by simp [hR l, hl])]
  rw [hR (τ.symm j), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ₁ i) (fun k hk ↦ by simp [hL k, hk.symm])]
  simp [hL (σ₁ i), mul_assoc]

/-- The action of `hadamardGroup n` preserves the property of being a real Hadamard matrix. -/
theorem smul_isHadamard_iff (g : hadamardGroup n) (H : Matrix n n ℝ) :
    (g • H).IsHadamard ↔ H.IsHadamard :=
  (smul_isHadamardEquiv g H).isHadamard_iff

/-- Two `n × n` real matrices are Hadamard-equivalent if and only if they lie in the same orbit
of `hadamardGroup n`. -/
theorem isHadamardEquiv_iff_exists_smul {H K : Matrix n n ℝ} :
    H.IsHadamardEquiv K ↔ ∃ g : hadamardGroup n, g • H = K := by
  constructor
  · intro hHK
    obtain ⟨e₁, e₂, u, w, hu, hw, hK⟩ :=
      Matrix.isHadamardEquiv_trivialStar_iff.mp hHK.symm
    let P := Matrix.diagonal u * Equiv.Perm.permMatrix ℝ e₁
    let Q := Equiv.Perm.permMatrix ℝ e₂.symm * Matrix.diagonal w
    have hP_gp : P.IsGeneralizedPermutation :=
      Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mpr
        ⟨e₁, u, fun i ↦ real_mem_unitary_iff_norm_eq_one.mp (hu i), rfl⟩
    have hQ_gp : Q.IsGeneralizedPermutation :=
      Matrix.isGeneralizedPermutation_iff_permMatrix_mul_diagonal.mpr
        ⟨e₂.symm, w, fun j ↦ real_mem_unitary_iff_norm_eq_one.mp (hw j), rfl⟩
    refine ⟨(mkMonomial P hP_gp, MulOpposite.op (mkMonomial Q hQ_gp)), ?_⟩
    rw [hadamardGroup_pair_smul, coe_mkMonomial, coe_mkMonomial]
    ext i j
    have hL : ∀ k : n, P i k = if e₁ i = k then u i else 0 := fun k ↦ by
      dsimp [P]
      rw [Matrix.diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      simp only [Option.mem_def, Option.some.injEq]
      split_ifs <;> simp
    have hR : ∀ l : n, Q l j = if l = e₂ j then w j else 0 := fun l ↦ by
      dsimp [Q]
      rw [Matrix.mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      simp only [Option.mem_def, Option.some.injEq]
      have hiff : e₂.symm l = j ↔ l = e₂ j := Equiv.symm_apply_eq e₂
      split_ifs with h1 h2 h2
      · simp
      · exact False.elim (h2 (hiff.mp h1))
      · exact False.elim (h1 (hiff.mpr h2))
      · simp
    rw [Matrix.mul_apply, Fintype.sum_eq_single (e₂ j) (fun l hl ↦ by simp [hR l, hl])]
    rw [hR (e₂ j), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    rw [Matrix.mul_apply, Fintype.sum_eq_single (e₁ i) (fun k hk ↦ by simp [hL k, hk.symm])]
    rw [hL (e₁ i), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    rw [hK i j, mul_assoc]
  · rintro ⟨g, rfl⟩
    exact (smul_isHadamardEquiv g H).symm

end HadamardGroupSmulAPI

/-- Exact cardinality of `hadamardGroup n`: `(|n|! * 2 ^ |n|) ^ 2`. -/
theorem card_hadamardGroup (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (hadamardGroup n) = ((Fintype.card n)! * 2 ^ Fintype.card n) ^ 2 := by
  have hop : Nat.card (monomialSubgroup n)ᵐᵒᵖ = Nat.card (monomialSubgroup n) :=
    Nat.card_congr MulOpposite.opEquiv.symm
  rw [Nat.card_prod, hop, card_monomialSubgroup, sq]

/-- Section 7 group-order count at `v = 4`: `|G(4)| = (4! * 2^4)^2 = 147456`. -/
theorem card_hadamardGroup_fin_four :
    Nat.card (hadamardGroup (Fin 4)) = 147456 := by
  rw [card_hadamardGroup, Fintype.card_fin]
  decide

end HadamardGroupAction

section AutomorphismGroups

section PermCentralizerDef

variable {n : Type*}

/-- The permutation centralizer `C(H)` as a subgroup of `Equiv.Perm n`, consisting of permutations
`σ` satisfying `H (σ i) (σ j) = H i j` for all `i, j`. -/
def hadamardPermCentralizer (H : Matrix n n ℝ) : Subgroup (Equiv.Perm n) where
  carrier := {σ | ∀ i j, H (σ i) (σ j) = H i j}
  one_mem' _ _ := rfl
  mul_mem' hσ hτ i j := by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ, hτ]
  inv_mem' {σ} hσ i j := by
    have h := hσ (σ⁻¹ i) (σ⁻¹ j)
    simpa using h.symm

/-- Membership characterization for `hadamardPermCentralizer`. -/
@[simp, grind =]
theorem mem_hadamardPermCentralizer_iff {H : Matrix n n ℝ} {σ : Equiv.Perm n} :
    σ ∈ hadamardPermCentralizer H ↔ ∀ i j, H (σ i) (σ j) = H i j := Iff.rfl

end PermCentralizerDef

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The automorphism group `Aut(H)` of a real matrix `H`, defined as its stabilizer under the
action of `hadamardGroup n`. -/
def hadamardAut (H : Matrix n n ℝ) : Subgroup (hadamardGroup n) :=
  MulAction.stabilizer (hadamardGroup n) H

/-- Definitional unfolding of `hadamardAut`. -/
theorem hadamardAut_def (H : Matrix n n ℝ) :
    hadamardAut H = MulAction.stabilizer (hadamardGroup n) H := by
  ext g
  rfl

/-- Membership characterization for `hadamardAut H` in terms of group action. -/
theorem mem_hadamardAut_iff_smul {H : Matrix n n ℝ} {g : hadamardGroup n} :
    g ∈ hadamardAut H ↔ g • H = H := Iff.rfl

/-- Membership characterization for `hadamardAut H` on pairs `(P, MulOpposite.op Q)`. -/
@[simp, grind =]
theorem mem_hadamardAut_iff {H : Matrix n n ℝ} {P Q : monomialSubgroup n} :
    (P, MulOpposite.op Q) ∈ hadamardAut H ↔
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
        ((Q : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) = H := Iff.rfl

/-- The strong automorphism group `SAut(H)` consisting of monomial matrices `P ∈ M(n)` commuting
with `H`: `P * H = H * P`. -/
def hadamardSAut (H : Matrix n n ℝ) : Subgroup (monomialSubgroup n) where
  carrier :=
    {P | ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H =
      H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)}
  one_mem' := by simp
  mul_mem' {P Q} hP hQ := by
    change ((P * Q : monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1 * H =
      H * ((P * Q : monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1
    rw [coe_monomialSubgroup_mul, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, hP, Matrix.mul_assoc]
  inv_mem' {P} hP := by
    change ((P⁻¹ : monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1 * H =
      H * ((P⁻¹ : monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1
    rw [coe_monomialSubgroup_inv]
    calc
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ * H
          = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ * H *
              (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *
                ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ) := by
              rw [monomialSubgroup_mul_transpose P, Matrix.mul_one]
      _ = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
            (H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) *
            ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
            (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H) *
            ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ := by rw [← hP]
      _ = H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ := by
            rw [← Matrix.mul_assoc, monomialSubgroup_transpose_mul P, Matrix.one_mul]

/-- Membership characterization for `hadamardSAut H`. -/
@[simp, grind =]
theorem mem_hadamardSAut_iff {H : Matrix n n ℝ} {P : monomialSubgroup n} :
    P ∈ hadamardSAut H ↔
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H =
        H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := Iff.rfl

/-- Conjugation characterization of `hadamardSAut H`: `P ∈ hadamardSAut H` iff `P * H * Pᵀ = H`.
-/
theorem mem_hadamardSAut_iff_conj {H : Matrix n n ℝ} {P : monomialSubgroup n} :
    P ∈ hadamardSAut H ↔
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ = H := by
  rw [mem_hadamardSAut_iff]
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, monomialSubgroup_mul_transpose P, Matrix.mul_one]
  · intro h
    calc
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H
          = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
              (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
                ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) := by
              rw [monomialSubgroup_transpose_mul P, Matrix.mul_one]
      _ = (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
            ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ) *
            ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := by
            simp only [Matrix.mul_assoc]
      _ = H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := by rw [h]

/-- The permutation part `C(H)` of `SAut(H)` inside `monomialSubgroup n`, defined as
`permMatSubgroup n ⊓ hadamardSAut H`. -/
def hadamardPermCentralizerMat (H : Matrix n n ℝ) : Subgroup (monomialSubgroup n) :=
  permMatSubgroup n ⊓ hadamardSAut H

/-- Definitional unfolding of `hadamardPermCentralizerMat`. -/
theorem hadamardPermCentralizerMat_def (H : Matrix n n ℝ) :
    hadamardPermCentralizerMat H = permMatSubgroup n ⊓ hadamardSAut H := by
  ext P
  rfl

/-- Membership characterization for `hadamardPermCentralizerMat`. -/
@[simp, grind =]
theorem mem_hadamardPermCentralizerMat_iff {H : Matrix n n ℝ} {P : monomialSubgroup n} :
    P ∈ hadamardPermCentralizerMat H ↔
      P ∈ permMatSubgroup n ∧
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H =
          H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := Iff.rfl

private lemma permMatrix_comm_iff (H : Matrix n n ℝ) (σ : Equiv.Perm n) :
    Equiv.Perm.permMatrix ℝ σ * H = H * Equiv.Perm.permMatrix ℝ σ ↔
      ∀ i j, H (σ i) (σ j) = H i j := by
  have hL (i j : n) : (Equiv.Perm.permMatrix ℝ σ * H) i j = H (σ i) j := by
    rw [Matrix.mul_apply, Equiv.Perm.permMatrix]
    have hzero : ∀ k : n, k ≠ σ i → (σ.toPEquiv.toMatrix i k) * H k j = 0 := fun k hk ↦ by
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
    rw [Fintype.sum_eq_single (σ i) hzero]
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hR (i j : n) : (H * Equiv.Perm.permMatrix ℝ σ) i j = H i (σ⁻¹ j) := by
    rw [Matrix.mul_apply, Equiv.Perm.permMatrix]
    have hzero : ∀ k : n, k ≠ σ⁻¹ j → H i k * (σ.toPEquiv.toMatrix k j) = 0 := fun k hk ↦ by
      have hne : σ k ≠ j := fun h ↦ hk (by rw [← h]; exact (σ.symm_apply_apply k).symm)
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    rw [Fintype.sum_eq_single (σ⁻¹ j) hzero]
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) (σ j)
    rw [hL, hR, Equiv.Perm.inv_def, σ.symm_apply_apply] at hij
    exact hij
  · intro h
    ext i j
    rw [hL, hR]
    simpa using h i (σ⁻¹ j)

/-- `σ ∈ hadamardPermCentralizer H` iff `σ.permMatrix ℝ` commutes with `H`. -/
theorem mem_hadamardPermCentralizer_iff_permMatrix_comm {H : Matrix n n ℝ} {σ : Equiv.Perm n} :
    σ ∈ hadamardPermCentralizer H ↔
      Equiv.Perm.permMatrix ℝ σ * H = H * Equiv.Perm.permMatrix ℝ σ :=
  (permMatrix_comm_iff H σ).symm

/-- `σ ∈ hadamardPermCentralizer H` iff `σ⁻¹.permMatrix ℝ` commutes with `H`. -/
theorem mem_hadamardPermCentralizer_iff_inv_permMatrix_comm {H : Matrix n n ℝ}
    {σ : Equiv.Perm n} :
    σ ∈ hadamardPermCentralizer H ↔
      Equiv.Perm.permMatrix ℝ σ⁻¹ * H = H * Equiv.Perm.permMatrix ℝ σ⁻¹ := by
  have hinv : σ ∈ hadamardPermCentralizer H ↔ σ⁻¹ ∈ hadamardPermCentralizer H :=
    ⟨fun h ↦ Subgroup.inv_mem _ h, fun h ↦ by simpa using Subgroup.inv_mem _ h⟩
  exact hinv.trans mem_hadamardPermCentralizer_iff_permMatrix_comm

/-- Canonical group isomorphism `hadamardPermCentralizer H ≃* hadamardPermCentralizerMat H`. -/
noncomputable def hadamardPermCentralizerEquiv (H : Matrix n n ℝ) :
    hadamardPermCentralizer H ≃* hadamardPermCentralizerMat H where
  toFun σ :=
    ⟨((permMatSubgroupEquiv n σ.1 : permMatSubgroup n) : monomialSubgroup n),
      (permMatSubgroupEquiv n σ.1).2,
      mem_hadamardSAut_iff.mpr <| by
        simpa using mem_hadamardPermCentralizer_iff_inv_permMatrix_comm.mp σ.2⟩
  invFun P :=
    ⟨(permMatSubgroupEquiv n).symm ⟨P.1, P.2.1⟩, by
      rw [mem_hadamardPermCentralizer_iff_inv_permMatrix_comm]
      have hcoe :
          ((((permMatSubgroupEquiv n) ((permMatSubgroupEquiv n).symm ⟨P.1, P.2.1⟩) :
            permMatSubgroup n) : monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1 =
            ((P.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := by
        simp
      rw [coe_permMatSubgroupEquiv] at hcoe
      rw [hcoe]
      exact mem_hadamardSAut_iff.mp P.2.2⟩
  left_inv σ := Subtype.ext ((permMatSubgroupEquiv n).symm_apply_apply σ.1)
  right_inv P := Subtype.ext <| by
    exact congrArg (fun x : permMatSubgroup n ↦ (x : monomialSubgroup n))
      ((permMatSubgroupEquiv n).apply_symm_apply ⟨P.1, P.2.1⟩)
  map_mul' σ τ := Subtype.ext <| by
    change (((permMatSubgroupEquiv n (σ.1 * τ.1) : permMatSubgroup n) : monomialSubgroup n)) = _
    rw [map_mul]
    rfl

/-- Exact cardinality equality `|hadamardPermCentralizer H| = |hadamardPermCentralizerMat H|`. -/
theorem card_hadamardPermCentralizer_eq (H : Matrix n n ℝ) :
    Nat.card (hadamardPermCentralizer H) = Nat.card (hadamardPermCentralizerMat H) :=
  Nat.card_congr (hadamardPermCentralizerEquiv H).toEquiv

/-- The set `C₂(H)` of involutions (elements of order dividing `2`) in
`hadamardPermCentralizerMat H`. -/
def hadamardPermInvolutionSet (H : Matrix n n ℝ) : Set (monomialSubgroup n) :=
  {P | P ∈ hadamardPermCentralizerMat H ∧ P ^ 2 = 1}

/-- Membership characterization for `hadamardPermInvolutionSet`. -/
@[simp, grind =]
theorem mem_hadamardPermInvolutionSet_iff {H : Matrix n n ℝ} {P : monomialSubgroup n} :
    P ∈ hadamardPermInvolutionSet H ↔ P ∈ hadamardPermCentralizerMat H ∧ P ^ 2 = 1 := Iff.rfl

/-- Canonical injective embedding `C(H) →* SAut(H)`. -/
def permCentralizerToSAut (H : Matrix n n ℝ) :
    hadamardPermCentralizerMat H →* hadamardSAut H where
  toFun P := ⟨P.1, P.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `permCentralizerToSAut H` is injective. -/
theorem permCentralizerToSAut_injective (H : Matrix n n ℝ) :
    Function.Injective (permCentralizerToSAut H) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun p : hadamardSAut H ↦ (p : monomialSubgroup n)) h)

/-- Canonical injective embedding `SAut(H) →* Aut(H)` given by `P ↦ (P, op P⁻¹)`. -/
def sAutToAut (H : Matrix n n ℝ) : hadamardSAut H →* hadamardAut H where
  toFun P :=
    ⟨(P.1, MulOpposite.op P.1⁻¹), by
      rw [mem_hadamardAut_iff, coe_monomialSubgroup_inv]
      exact mem_hadamardSAut_iff_conj.mp P.2⟩
  map_one' := by
    apply Subtype.ext
    ext <;> simp
  map_mul' P Q := by
    apply Subtype.ext
    ext <;> simp [mul_inv_rev]

/-- `sAutToAut H` is injective. -/
theorem sAutToAut_injective (H : Matrix n n ℝ) :
    Function.Injective (sAutToAut H) := by
  intro P Q h
  have h1 := congrArg (fun g : hadamardAut H ↦ g.1.1) h
  exact Subtype.ext h1

private lemma card_dvd_of_injective_hom {G K : Type*} [Group G] [Group K]
    (f : K →* G) (hf : Function.Injective f) : Nat.card K ∣ Nat.card G := by
  have hcard : Nat.card K = Nat.card f.range :=
    Nat.card_congr (Equiv.ofInjective f hf)
  rw [hcard]
  exact Subgroup.card_subgroup_dvd_card f.range

/-- Section 3.3.2 divisibility: `|C(H)| ∣ |SAut(H)|`. -/
theorem card_permCentralizer_dvd_card_sAut (H : Matrix n n ℝ) :
    Nat.card (hadamardPermCentralizerMat H) ∣ Nat.card (hadamardSAut H) :=
  card_dvd_of_injective_hom (permCentralizerToSAut H) (permCentralizerToSAut_injective H)

/-- Section 3.3.2 divisibility: `|SAut(H)| ∣ |Aut(H)|`. -/
theorem card_sAut_dvd_card_aut (H : Matrix n n ℝ) :
    Nat.card (hadamardSAut H) ∣ Nat.card (hadamardAut H) :=
  card_dvd_of_injective_hom (sAutToAut H) (sAutToAut_injective H)

/-- Section 3.3.2 divisibility: `|C(H)| ∣ |Aut(H)|`. -/
theorem card_permCentralizer_dvd_card_aut (H : Matrix n n ℝ) :
    Nat.card (hadamardPermCentralizerMat H) ∣ Nat.card (hadamardAut H) :=
  (card_permCentralizer_dvd_card_sAut H).trans (card_sAut_dvd_card_aut H)

end AutomorphismGroups

section StrongEquivalenceAndProps

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two `n × n` real matrices `H` and `K` are *strongly equivalent* if `P * H * Pᵀ = K` for
some monomial matrix `P ∈ monomialSubgroup n`. -/
def IsStrongEquiv (H K : Matrix n n ℝ) : Prop :=
  ∃ P : monomialSubgroup n,
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ = K

/-- Logical characterization of `IsStrongEquiv`. -/
@[simp, grind =]
theorem isStrongEquiv_iff {H K : Matrix n n ℝ} :
    IsStrongEquiv H K ↔
      ∃ P : monomialSubgroup n,
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
          ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ = K := Iff.rfl

/-- Reflexivity of `IsStrongEquiv`. -/
theorem IsStrongEquiv.refl (H : Matrix n n ℝ) : IsStrongEquiv H H :=
  ⟨1, by simp⟩

/-- Symmetry of `IsStrongEquiv`. -/
theorem IsStrongEquiv.symm {H K : Matrix n n ℝ} (h : IsStrongEquiv H K) :
    IsStrongEquiv K H := by
  rcases h with ⟨P, rfl⟩
  refine ⟨P⁻¹, ?_⟩
  rw [coe_monomialSubgroup_inv, Matrix.transpose_transpose]
  calc
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
        (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
          ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ) *
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)
        = (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
            ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) * H *
            (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
              ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) := by
            simp only [Matrix.mul_assoc]
    _ = H := by
          rw [monomialSubgroup_transpose_mul P, Matrix.one_mul, Matrix.mul_one]

/-- Transitivity of `IsStrongEquiv`. -/
theorem IsStrongEquiv.trans {H K L : Matrix n n ℝ}
    (hHK : IsStrongEquiv H K) (hKL : IsStrongEquiv K L) : IsStrongEquiv H L := by
  rcases hHK with ⟨P, rfl⟩
  rcases hKL with ⟨Q, rfl⟩
  refine ⟨Q * P, ?_⟩
  rw [coe_monomialSubgroup_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Strong equivalence is an equivalence relation on `Matrix n n ℝ`. -/
theorem equivalence_isStrongEquiv : Equivalence (IsStrongEquiv (n := n)) where
  refl := IsStrongEquiv.refl
  symm := IsStrongEquiv.symm
  trans := IsStrongEquiv.trans

/-- Strongly equivalent matrices are Hadamard-equivalent. -/
theorem IsStrongEquiv.isHadamardEquiv {H K : Matrix n n ℝ} (h : IsStrongEquiv H K) :
    H.IsHadamardEquiv K := by
  rcases h with ⟨P, rfl⟩
  exact isHadamardEquiv_iff_exists_smul.mpr
    ⟨(P, MulOpposite.op P⁻¹), by rw [hadamardGroup_pair_smul, coe_monomialSubgroup_inv]⟩

/-- Strongly equivalent matrices preserve `Matrix.IsHadamard`. -/
theorem IsStrongEquiv.isHadamard_iff {H K : Matrix n n ℝ} (h : IsStrongEquiv H K) :
    H.IsHadamard ↔ K.IsHadamard :=
  h.isHadamardEquiv.isHadamard_iff

/-- **Proposition 1**: If `X` is a self-dual bent sequence for `H` and `P ∈ hadamardSAut H`,
then `P *ᵥ X` is also a self-dual bent sequence for `H`. -/
theorem propOne_sAut_preserves_selfDualBentSeq {H : Matrix n n ℝ} {X : n → ℝ}
    (hX : H.IsSelfDualBentSeq X) {P : monomialSubgroup n} (hP : P ∈ hadamardSAut H) :
    H.IsSelfDualBentSeq (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X) := by
  rw [Matrix.isSelfDualBentSeq_iff_mulVec] at hX ⊢
  rcases hX with ⟨hH, hsv, hmv⟩
  refine ⟨hH, isSignVector_monomialSubgroup_mulVec P hsv, ?_⟩
  calc
    H *ᵥ (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X)
        = (H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) *ᵥ X := by
            rw [Matrix.mulVec_mulVec]
    _ = (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H) *ᵥ X := by
            rw [← mem_hadamardSAut_iff.mp hP]
    _ = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ (H *ᵥ X) := by
            rw [Matrix.mulVec_mulVec]
    _ = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ
          (Real.sqrt (Fintype.card n : ℝ) • X) := by rw [hmv]
    _ = Real.sqrt (Fintype.card n : ℝ) •
          (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X) := by
            rw [Matrix.mulVec_smul]

/-- Left group action of `hadamardSAut H` on the subtype of self-dual bent sequences for `H`. -/
instance instMulActionHadamardSAutSelfDual (H : Matrix n n ℝ) :
    MulAction (hadamardSAut H) {X : n → ℝ // H.IsSelfDualBentSeq X} where
  smul P X :=
    ⟨((P.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X.1,
      propOne_sAut_preserves_selfDualBentSeq X.2 P.2⟩
  one_smul X := Subtype.ext <| by
    change (((1 : monomialSubgroup n) : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X.1 = X.1
    simp
  mul_smul P Q X := Subtype.ext <| by
    change (((P.1 * Q.1 : monomialSubgroup n) : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X.1 =
      ((P.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ
        (((Q.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X.1)
    simp [Matrix.mulVec_mulVec]

/-- Underlying vector of `P • X` for `P : hadamardSAut H` and `X` self-dual bent for `H`. -/
@[simp]
theorem hadamardSAut_smul_selfDual_coe {H : Matrix n n ℝ} (P : hadamardSAut H)
    (X : {X : n → ℝ // H.IsSelfDualBentSeq X}) :
    ((P • X : {X : n → ℝ // H.IsSelfDualBentSeq X}) : n → ℝ) =
      ((P.1 : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X.1 := by
  rfl

private lemma strongEquiv_isSelfDualBentSeq_of {H K : Matrix n n ℝ}
    {P : monomialSubgroup n}
    (hPK : ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ = K)
    {Y : n → ℝ} (hY : K.IsSelfDualBentSeq Y) :
    H.IsSelfDualBentSeq (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ Y) := by
  have hstrong : IsStrongEquiv H K := ⟨P, hPK⟩
  rw [Matrix.isSelfDualBentSeq_iff_mulVec] at hY ⊢
  rcases hY with ⟨hK, hsv, hmv⟩
  have hH : H.IsHadamard := hstrong.isHadamard_iff.mpr hK
  have hsv' :
      Discrepancy.IsSignVector (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ Y) := by
    rw [← coe_monomialSubgroup_inv P]
    exact isSignVector_monomialSubgroup_mulVec P⁻¹ hsv
  have hHP : H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ =
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ * K := by
    calc
      H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ
          = (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
              ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) *
              (H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ) := by
              rw [monomialSubgroup_transpose_mul P, Matrix.one_mul]
      _ = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
            (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
              ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ * K := by rw [hPK]
  refine ⟨hH, hsv', ?_⟩
  calc
    H *ᵥ (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ Y)
        = (H * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ) *ᵥ Y := by
            rw [Matrix.mulVec_mulVec]
    _ = (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ * K) *ᵥ Y := by rw [hHP]
    _ = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ (K *ᵥ Y) := by
            rw [Matrix.mulVec_mulVec]
    _ = ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ
          (Real.sqrt (Fintype.card n : ℝ) • Y) := by rw [hmv]
    _ = Real.sqrt (Fintype.card n : ℝ) •
          (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ Y) := by
            rw [Matrix.mulVec_smul]

/-- Pointwise self-dual bent characterization under strong equivalence `P * H * Pᵀ = K`. -/
theorem strongEquiv_isSelfDualBentSeq_iff {H K : Matrix n n ℝ} {P : monomialSubgroup n}
    (hPK : ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ = K)
    (Y : n → ℝ) :
    H.IsSelfDualBentSeq (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ Y) ↔
      K.IsSelfDualBentSeq Y := by
  refine ⟨fun h ↦ ?_, strongEquiv_isSelfDualBentSeq_of hPK⟩
  have hPinv : ((P⁻¹ : monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1 * K *
      ((P⁻¹ : monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1ᵀ = H := by
    rw [coe_monomialSubgroup_inv, Matrix.transpose_transpose, ← hPK]
    calc
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
          (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
            ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ) *
          ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)
          = (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
              ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) * H *
              (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *
                ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)) := by
              simp only [Matrix.mul_assoc]
      _ = H := by rw [monomialSubgroup_transpose_mul P, Matrix.one_mul, Matrix.mul_one]
  have hK := strongEquiv_isSelfDualBentSeq_of hPinv h
  have hrec : ((P⁻¹ : monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1ᵀ *ᵥ
      (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ Y) = Y := by
    rw [coe_monomialSubgroup_inv, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      monomialSubgroup_mul_transpose P, Matrix.one_mulVec]
  rwa [hrec] at hK

/-- **Proposition 2**: If `P ∈ monomialSubgroup n` satisfies `P * H * Pᵀ = K`, then
`selfDualBentSet H = (fun Y ↦ Pᵀ *ᵥ Y) '' selfDualBentSet K`. -/
theorem propTwo_strongEquiv_selfDualBentSet {H K : Matrix n n ℝ} {P : monomialSubgroup n}
    (hPK : ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ = K) :
    selfDualBentSet H =
      (fun Y ↦ ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ Y) '' selfDualBentSet K := by
  ext X
  simp only [mem_selfDualBentSet, Set.mem_image]
  constructor
  · intro hX
    refine ⟨((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X, ?_, ?_⟩
    · have hrec : ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ *ᵥ
          (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ X) = X := by
        rw [Matrix.mulVec_mulVec, monomialSubgroup_transpose_mul P, Matrix.one_mulVec]
      exact (strongEquiv_isSelfDualBentSeq_iff hPK _).mp (by rwa [hrec])
    · rw [Matrix.mulVec_mulVec, monomialSubgroup_transpose_mul P, Matrix.one_mulVec]
  · rintro ⟨Y, hY, rfl⟩
    exact (strongEquiv_isSelfDualBentSeq_iff hPK Y).mpr hY

/-- **Remark (Hadamard equivalence vs. self-dual bent sets for `H` and `-H`)**: `H` and `-H`
are always Hadamard-equivalent, yet on any nonempty index type `n` they share no common self-dual
bent sequence. -/
theorem neg_hadamardEquiv_and_disjoint_selfDualBentSet [Nonempty n] (H : Matrix n n ℝ) :
    H.IsHadamardEquiv (-H) ∧ Disjoint (selfDualBentSet H) (selfDualBentSet (-H)) := by
  refine ⟨(Matrix.IsHadamardEquiv.neg H).symm, Set.disjoint_left.mpr fun X hXH hXneg ↦ ?_⟩
  rw [mem_selfDualBentSet] at hXH hXneg
  have h1 : Matrix.dualBentSeq H X = X := hXH.dualBentSeq_eq
  have h2 : Matrix.dualBentSeq (-H) X = X := hXneg.dualBentSeq_eq
  rw [Matrix.dualBentSeq_neg_matrix, h1] at h2
  obtain ⟨i⟩ := ‹Nonempty n›
  have hi : -X i = X i := congrFun h2 i
  have hzero : X i = 0 := by linarith
  rcases hXH.isSignVector.eq_one_or_neg_one i with hpos | hneg <;> linarith

/-- **Proposition 3**: If `X` is a bent sequence for `H`, then there exists a diagonal sign
matrix `S ∈ signDiagSubgroup n` such that `S * H` is Hadamard-equivalent to `H` and `X` is a
self-dual bent sequence for `S * H`. -/
theorem propThree_bentSeq_selfDual_of_signDiag {H : Matrix n n ℝ} {X : n → ℝ}
    (hHX : H.IsBentSeq X) :
    ∃ S ∈ signDiagSubgroup n,
      (((S : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H).IsHadamardEquiv H ∧
        (((S : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H).IsSelfDualBentSeq X := by
  let Y : n → ℝ := Matrix.dualBentSeq H X
  let w : n → ℝ := fun i ↦ if X i = Y i then 1 else -1
  have hw_sign : ∀ i, w i = 1 ∨ w i = -1 := fun i ↦ by
    dsimp [w]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hw_unit : ∀ i, w i ∈ unitary ℝ := fun i ↦ real_mem_unitary_iff.mpr (hw_sign i)
  have hS_gp : (Matrix.diagonal w).IsGeneralizedPermutation :=
    Matrix.isGeneralizedPermutation_iff_diagonal_mul_permMatrix.mpr
      ⟨1, w, fun i ↦ real_norm_eq_one_iff.mpr (hw_sign i), by simp⟩
  let S : monomialSubgroup n := mkMonomial (Matrix.diagonal w) hS_gp
  have hS_mem : S ∈ signDiagSubgroup n := ⟨w, hw_sign, by simp [S]⟩
  have hHeq : (((S : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H).IsHadamardEquiv H := by
    change (Matrix.diagonal w * H).IsHadamardEquiv H
    exact Matrix.IsHadamardEquiv.diagonal_mul H hw_unit
  have hSY : Matrix.diagonal w *ᵥ Y = X := by
    ext i
    rw [Matrix.mulVec_diagonal]
    dsimp [w]
    split_ifs with hxy
    · rw [one_mul, hxy]
    · rcases hHX.isSignVector.eq_one_or_neg_one i with hx1 | hx1 <;>
        rcases hHX.isSignVector_dual.eq_one_or_neg_one i with hy1 | hy1
      · exact False.elim (hxy (hx1.trans hy1.symm))
      · change (-1 : ℝ) * Y i = X i; dsimp only [Y]; rw [hx1, hy1]; norm_num
      · change (-1 : ℝ) * Y i = X i; dsimp only [Y]; rw [hx1, hy1]; norm_num
      · exact False.elim (hxy (hx1.trans hy1.symm))
  refine ⟨S, hS_mem, hHeq, ?_⟩
  rw [Matrix.isSelfDualBentSeq_iff_mulVec]
  refine ⟨hHeq.isHadamard hHX.isHadamard, hHX.isSignVector, ?_⟩
  change (Matrix.diagonal w * H) *ᵥ X = Real.sqrt (Fintype.card n : ℝ) • X
  rcases isEmpty_or_nonempty n with hE | hN
  · ext i; exact isEmptyElim i
  · have hpos : Real.sqrt (Fintype.card n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    have hHX_mv : H *ᵥ X = Real.sqrt (Fintype.card n : ℝ) • Y := by
      ext i
      have hi : Y i = (Real.sqrt (Fintype.card n : ℝ))⁻¹ * (H *ᵥ X) i :=
        Matrix.dualBentSeq_apply H X i
      have h' := congrArg (fun t ↦ Real.sqrt (Fintype.card n : ℝ) * t) hi
      simpa [mul_inv_cancel_left₀ hpos] using h'.symm
    rw [← Matrix.mulVec_mulVec, hHX_mv, Matrix.mulVec_smul, hSY]

end StrongEquivalenceAndProps

end Papers.arxiv_2203_16439
