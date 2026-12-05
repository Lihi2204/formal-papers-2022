/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. S. Hamilton, "The Supergeometric
   Algebra", arXiv:2212.11998, https://arxiv.org/abs/2212.11998, DOI:
   https://doi.org/10.1007/s00006-022-01256-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11998.Superalgebra
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.EvenUnitary
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Rotation

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.LowRank.Five
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.LowRank.Six.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.LowRank.Zero

/-!
# Even Chiral Representation, Brauer–Weyl Theorem, and Rotor Action

This module establishes the complex `2^n × 2^n` chiral matrix algebra isomorphism
(the Brauer–Weyl theorem in even dimension `2n`), matrix-dimension minimality,
properties of orthonormal basis `p`-vectors, Spin-group rotor representations,
spinor metric invariance, plane rotations with conserved `k`-charges, and the
low-rank comparison between unimodular even multivectors and `Spin(N)`
(Hamilton, *The Supergeometric Algebra*, arXiv:2212.11998, Sections 2 and 3.1--3.3).

## Main declarations

- `Papers.arxiv_2212_11998.evenRepHom`, `Papers.arxiv_2212_11998.evenRealRepHom`,
  `Papers.arxiv_2212_11998.chiralEvenAlgEquiv`: chiral representations of the
  complex and compact real Clifford algebras in `2n` dimensions, and the
  Brauer–Weyl algebra isomorphism.
- `Papers.arxiv_2212_11998.evenRepHom_minimal_dim`: minimality of the `2^n × 2^n`
  matrix representation.
- `Papers.arxiv_2212_11998.evenMultivectorMat_mem_unitary`,
  `Papers.arxiv_2212_11998.evenMultivectorMat_conjTranspose`,
  `Papers.arxiv_2212_11998.evenMultivectorMat_det`: unitarity, Hermitian/skew-Hermitian
  sign `(-1)^[p/2]`, and determinant `1` (except `-1` at `N = 2, p = 1`).
- `Papers.arxiv_2212_11998.evenSpinMatrixRep`: unitary spinor representation of
  `spinGroup (TauCeti.realCliffordForm (2 * n) 0)`, rotor conjugation, metric
  invariance, and row/scalar/outer-product covariance.
- `Papers.arxiv_2212_11998.planeSpinRotation`,
  `Papers.arxiv_2212_11998.spinorBitCharge`:
  plane rotations by angle `θ` in the `(γ_k^+, γ_k^-)` plane and `k`-charge phase
  laws on chiral vectors, basis spinors, and outer products.
- `Papers.arxiv_2212_11998.mem_spinGroup_toUnits_range_of_even_mul_reverse`,
  `Papers.arxiv_2212_11998.exists_even_mul_reverse_notMem_spinGroup_toUnits_range`:
  equivalence of even unimodular units and `Spin(N)` for `1 ≤ N ≤ 5` and strict
  failure for `N ≥ 6` (as well as `N = 0`).

## Source correspondence

- Section 3.1 (Brauer–Weyl theorem & minimality): `evenRepHom`, `chiralEvenAlgEquiv`,
  `chiralEvenAlgEquiv_symm_spinorOuter`, `evenRepHom_minimal_dim`.
- Section 3.3 (orthonormal `p`-vector properties): `evenMultivectorMat_mem_unitary`,
  `evenMultivectorMat_trace`, `evenMultivectorMat_conjTranspose`,
  `evenBasisVecMat_det`, `evenMultivectorMat_det`.
- `\label{rotormultivector}`, `\label{pspinormetrictensorN}`:
  `evenRealRepHom_rotor_conj`, `evenSpinMatrixRep_transpose_mul_evenSpinorMetric`,
  `evenSpinMatrixRep_transpose_mul_evenAltSpinorMetric`, `rowSpinor_rotor_mulVec`,
  `spinorScalar_rotor_mulVec`, `spinorOuter_rotor_mulVec`.
- Figure 1, `\label{kchargespinor}`:
  `planeSpinRotation`, `spinVectorAction_planeSpinRotation_plus`,
  `planeSpinRotation_mulVec_basisSpinor_true`, `planeSpinRotation_mulVec_basisSpinor_false`,
  `planeSpinRotation_conj_chiralVecMat`, `planeSpinRotation_conj_chiralBarVecMat`,
  `planeSpinRotation_conj_spinorOuter_basisSpinor`.
- Section 2.3 (even unimodular multivectors vs rotors): `spinGroup_mem_even_and_mul_reverse`,
  `mem_spinGroup_toUnits_range_of_even_mul_reverse`,
  `exists_even_mul_reverse_notMem_spinGroup_toUnits_range`,
  `neg_one_even_mul_reverse_notMem_spinGroup_toUnits_range_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate TensorProduct

/-! ### 1. Even Chiral Representation and Brauer–Weyl Theorem -/

/-- Linear map sending coordinate vectors in `Fin (2 * n) → ℂ` to linear combinations of the
chiral orthonormal basis gamma matrices `\bgamma_a`. -/
def evenVecLinear (n : ℕ) :
    (Fin (2 * n) → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ where
  toFun v := ∑ a : Fin (2 * n), v a • evenBasisVecMat n a
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Unfolding lemma for `evenVecLinear`. -/
theorem evenVecLinear_def (n : ℕ) (v : Fin (2 * n) → ℂ) :
    evenVecLinear n v = ∑ a : Fin (2 * n), v a • evenBasisVecMat n a := rfl

@[simp]
theorem evenVecLinear_single (n : ℕ) (a : Fin (2 * n)) (c : ℂ) :
    evenVecLinear n (Pi.single a c) = c • evenBasisVecMat n a := by
  rw [evenVecLinear_def, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Clifford squaring identity for `evenVecLinear n`. -/
theorem evenVecLinear_mul_self (n : ℕ) (v : Fin (2 * n) → ℂ) :
    evenVecLinear n v * evenVecLinear n v =
      algebraMap ℂ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (euclidComplexForm (2 * n) v) := by
  rw [evenVecLinear_def, Algebra.algebraMap_eq_smul_one, euclidComplexForm_apply]
  have hsq : (∑ a : Fin (2 * n), v a • evenBasisVecMat n a) *
      (∑ b : Fin (2 * n), v b • evenBasisVecMat n b) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (v a * v b) • (evenBasisVecMat n a * evenBasisVecMat n b) := by
    rw [Finset.sum_mul]; simp only [Finset.mul_sum, smul_mul_smul_comm]
  have hswap : ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      (v a * v b) • (evenBasisVecMat n a * evenBasisVecMat n b) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (v a * v b) • (evenBasisVecMat n b * evenBasisVecMat n a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm]
  have hadd : ∀ M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, (2 : ℂ) • M = M + M := fun M ↦ by
    module
  have htwo : (2 : ℂ) • ((∑ a : Fin (2 * n), v a • evenBasisVecMat n a) *
      (∑ b : Fin (2 * n), v b • evenBasisVecMat n b)) =
      (2 : ℂ) • ((∑ i : Fin (2 * n), v i * v i) •
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) := by
    rw [hadd, hsq]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib, smul_comm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single a]
    · simp only [← smul_add, evenBasisVecMat_mul_self, hadd]
    · intro b _ hba
      rw [← smul_add, evenBasisVecMat_anticomm n hba.symm, neg_add_cancel, smul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simpa [smul_smul] using congrArg ((1 / 2 : ℂ) • ·) htwo

/-- Complex chiral algebra homomorphism from `CliffordAlgebra (euclidComplexForm (2 * n))` into
`2^n × 2^n` complex matrices. -/
noncomputable def evenRepHom (n : ℕ) :
    CliffordAlgebra (euclidComplexForm (2 * n)) →ₐ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  CliffordAlgebra.lift (euclidComplexForm (2 * n)) ⟨evenVecLinear n, evenVecLinear_mul_self n⟩

/-- Unfolding lemma for `evenRepHom`. -/
theorem evenRepHom_def (n : ℕ) :
    evenRepHom n = CliffordAlgebra.lift (euclidComplexForm (2 * n))
      ⟨evenVecLinear n, evenVecLinear_mul_self n⟩ := rfl

/-- Evaluation of `evenRepHom` on a Clifford vector `ι _ v`. -/
theorem evenRepHom_ι (n : ℕ) (v : Fin (2 * n) → ℂ) :
    evenRepHom n (CliffordAlgebra.ι (euclidComplexForm (2 * n)) v) =
      ∑ a : Fin (2 * n), v a • evenBasisVecMat n a := by
  rw [evenRepHom_def, CliffordAlgebra.lift_ι_apply, evenVecLinear_def]

@[simp]
theorem evenRepHom_ι_single (n : ℕ) (a : Fin (2 * n)) :
    evenRepHom n (CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single a 1)) =
      evenBasisVecMat n a := by
  rw [evenRepHom_def, CliffordAlgebra.lift_ι_apply, evenVecLinear_single, one_smul]

/-- The chiral vector `\bgamma_k = (\bgamma_k^+ + i \bgamma_k^-) / \sqrt{2}` inside
`CliffordAlgebra (euclidComplexForm (2 * n))`. -/
noncomputable def chiralPlusVec (n : ℕ) (k : Fin n) :
    CliffordAlgebra (euclidComplexForm (2 * n)) :=
  (1 / (Real.sqrt 2 : ℂ)) •
    (CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single ⟨2 * k.val, by omega⟩ 1) +
      Complex.I •
        CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single ⟨2 * k.val + 1, by omega⟩ 1))

/-- Unfolding lemma for `chiralPlusVec`. -/
theorem chiralPlusVec_def (n : ℕ) (k : Fin n) :
    chiralPlusVec n k =
      (1 / (Real.sqrt 2 : ℂ)) •
        (CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single ⟨2 * k.val, by omega⟩ 1) +
          Complex.I • CliffordAlgebra.ι (euclidComplexForm (2 * n))
            (Pi.single ⟨2 * k.val + 1, by omega⟩ 1)) := rfl

/-- The conjugate chiral vector `\bgamma_{\bar k} = (\bgamma_k^+ - i \bgamma_k^-) / \sqrt{2}`
inside `CliffordAlgebra (euclidComplexForm (2 * n))`. -/
noncomputable def chiralMinusVec (n : ℕ) (k : Fin n) :
    CliffordAlgebra (euclidComplexForm (2 * n)) :=
  (1 / (Real.sqrt 2 : ℂ)) •
    (CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single ⟨2 * k.val, by omega⟩ 1) -
      Complex.I •
        CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single ⟨2 * k.val + 1, by omega⟩ 1))

/-- Unfolding lemma for `chiralMinusVec`. -/
theorem chiralMinusVec_def (n : ℕ) (k : Fin n) :
    chiralMinusVec n k =
      (1 / (Real.sqrt 2 : ℂ)) •
        (CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single ⟨2 * k.val, by omega⟩ 1) -
          Complex.I • CliffordAlgebra.ι (euclidComplexForm (2 * n))
            (Pi.single ⟨2 * k.val + 1, by omega⟩ 1)) := rfl

/-- Ordered basis `p`-vector `\bgamma_A` in `CliffordAlgebra (euclidComplexForm (2 * n))`. -/
def orderedMultivector (n : ℕ) (s : Finset (Fin (2 * n))) :
    CliffordAlgebra (euclidComplexForm (2 * n)) :=
  ((s.sort (· ≤ ·)).map fun a ↦
    CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single a 1)).prod

/-- Unfolding lemma for `orderedMultivector`. -/
theorem orderedMultivector_def (n : ℕ) (s : Finset (Fin (2 * n))) :
    orderedMultivector n s = ((s.sort (· ≤ ·)).map fun a ↦
      CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single a 1)).prod := rfl

/-- Clifford-algebra element corresponding to the standard spinor metric `\prod_k \bgamma_k^+`
in `2n` dimensions. -/
def evenSpinorMetricElem (n : ℕ) : CliffordAlgebra (euclidComplexForm (2 * n)) :=
  (List.ofFn fun k : Fin n ↦
    CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single ⟨2 * k.val, by omega⟩ 1)).prod

/-- Unfolding lemma for `evenSpinorMetricElem`. -/
theorem evenSpinorMetricElem_def (n : ℕ) :
    evenSpinorMetricElem n = (List.ofFn fun k : Fin n ↦
      CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single ⟨2 * k.val, by omega⟩ 1)).prod :=
  rfl

/-- Clifford-algebra element corresponding to the alternative spinor metric
`\prod_k i \bgamma_k^-` in `2n` dimensions. -/
def evenAltSpinorMetricElem (n : ℕ) : CliffordAlgebra (euclidComplexForm (2 * n)) :=
  (List.ofFn fun k : Fin n ↦ Complex.I •
    CliffordAlgebra.ι (euclidComplexForm (2 * n)) (Pi.single ⟨2 * k.val + 1, by omega⟩ 1)).prod

/-- Unfolding lemma for `evenAltSpinorMetricElem`. -/
theorem evenAltSpinorMetricElem_def (n : ℕ) :
    evenAltSpinorMetricElem n = (List.ofFn fun k : Fin n ↦ Complex.I •
      CliffordAlgebra.ι (euclidComplexForm (2 * n))
        (Pi.single ⟨2 * k.val + 1, by omega⟩ 1)).prod := rfl

/-- Pseudoscalar volume element `I_{2n}` in `CliffordAlgebra (euclidComplexForm (2 * n))`. -/
def volumeElem (n : ℕ) : CliffordAlgebra (euclidComplexForm (2 * n)) :=
  orderedMultivector n Finset.univ

/-- Unfolding lemma for `volumeElem`. -/
theorem volumeElem_def (n : ℕ) : volumeElem n = orderedMultivector n Finset.univ := rfl

/-- Chiral element `\varkappa_{2n} = (-i)^n I_{2n}` in
`CliffordAlgebra (euclidComplexForm (2 * n))`. -/
def chiralElem (n : ℕ) : CliffordAlgebra (euclidComplexForm (2 * n)) :=
  (-Complex.I) ^ n • volumeElem n

/-- Unfolding lemma for `chiralElem`. -/
theorem chiralElem_def (n : ℕ) : chiralElem n = (-Complex.I) ^ n • volumeElem n := rfl

@[simp]
theorem evenRepHom_chiralPlusVec (n : ℕ) (k : Fin n) :
    evenRepHom n (chiralPlusVec n k) = chiralVecMat n k := by
  rw [chiralPlusVec_def, chiralVecMat_def, map_smul, map_add, map_smul, evenRepHom_ι_single,
    evenRepHom_ι_single, evenBasisVecMat_two_mul, evenBasisVecMat_two_mul_add_one]

@[simp]
theorem evenRepHom_chiralMinusVec (n : ℕ) (k : Fin n) :
    evenRepHom n (chiralMinusVec n k) = chiralBarVecMat n k := by
  rw [chiralMinusVec_def, chiralBarVecMat_def, map_smul, map_sub, map_smul, evenRepHom_ι_single,
    evenRepHom_ι_single, evenBasisVecMat_two_mul, evenBasisVecMat_two_mul_add_one]

@[simp]
theorem evenRepHom_orderedMultivector (n : ℕ) (s : Finset (Fin (2 * n))) :
    evenRepHom n (orderedMultivector n s) = evenMultivectorMat n s := by
  rw [orderedMultivector_def, map_list_prod, List.map_map, evenMultivectorMat_def]
  exact congrArg List.prod (congrArg (fun f ↦ List.map f _) (funext fun _ ↦ by simp))

@[simp]
theorem evenRepHom_evenSpinorMetric (n : ℕ) :
    evenRepHom n (evenSpinorMetricElem n) = evenSpinorMetric n := by
  rw [evenSpinorMetricElem_def, evenSpinorMetric_def, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun _ ↦ by simp))

@[simp]
theorem evenRepHom_evenAltSpinorMetric (n : ℕ) :
    evenRepHom n (evenAltSpinorMetricElem n) = evenAltSpinorMetric n := by
  rw [evenAltSpinorMetricElem_def, evenAltSpinorMetric_def, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun _ ↦ by simp))

@[simp]
theorem evenRepHom_volumeElem (n : ℕ) :
    evenRepHom n (volumeElem n) = evenPseudoscalarMat n := by
  rw [volumeElem_def, evenPseudoscalarMat_def, evenRepHom_orderedMultivector]

@[simp]
theorem evenRepHom_chiralElem (n : ℕ) :
    evenRepHom n (chiralElem n) = evenChiralOpMat n := by
  rw [chiralElem_def, evenChiralOpMat_def, map_smul, evenRepHom_volumeElem]

private theorem ofBaseChangeAux_algebraMap_generic {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Invertible (2 : R)]
    (Q : QuadraticForm R M) (r : R) :
    CliffordAlgebra.ofBaseChangeAux A Q (algebraMap R (CliffordAlgebra Q) r) =
      algebraMap A (CliffordAlgebra (Q.baseChange A)) (algebraMap R A r) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R A (CliffordAlgebra (Q.baseChange A))]

/-- Real chiral representation of the compact Clifford algebra
`CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0)` into `2^n × 2^n` complex matrices. -/
noncomputable def evenRealRepHom (n : ℕ) :
    CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0) →ₐ[ℝ]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ where
  toRingHom :=
    (evenRepHom n).toRingHom.comp
      ((CliffordAlgebra.map (euclidRealToComplexIsometry (2 * n)).toIsometry).toRingHom.comp
        (CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm (2 * n) 0)).toRingHom)
  commutes' r := by
    change evenRepHom n (CliffordAlgebra.map (euclidRealToComplexIsometry (2 * n)).toIsometry
      (CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm (2 * n) 0)
        (algebraMap ℝ _ r))) = algebraMap ℝ _ r
    rw [ofBaseChangeAux_algebraMap_generic, AlgHom.commutes, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply ℝ ℂ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)]

/-- Unfolding lemma for `evenRealRepHom`. -/
theorem evenRealRepHom_apply (n : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0)) :
    evenRealRepHom n x =
      evenRepHom n
        (CliffordAlgebra.map (euclidRealToComplexIsometry (2 * n)).toIsometry
          (CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm (2 * n) 0) x)) := rfl

/-- Evaluation of `evenRealRepHom` on a real Clifford vector `ι _ v`. -/
theorem evenRealRepHom_ι (n : ℕ) (v : Fin (2 * n) → ℝ) :
    evenRealRepHom n (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n) 0) v) =
      ∑ a : Fin (2 * n), (v a : ℂ) • evenBasisVecMat n a := by
  rw [evenRealRepHom_apply, CliffordAlgebra.ofBaseChangeAux_ι, CliffordAlgebra.map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, euclidRealToComplexIsometry_tmul, evenRepHom_ι]
  simp

@[simp]
theorem evenRealRepHom_ι_single (n : ℕ) (a : Fin (2 * n)) :
    evenRealRepHom n (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n) 0) (Pi.single a 1)) =
      evenBasisVecMat n a := by
  rw [evenRealRepHom_ι, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Reversal in the real Clifford algebra corresponds to conjugate transpose under
`evenRealRepHom`. -/
@[simp]
theorem evenRealRepHom_reverse (n : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0)) :
    evenRealRepHom n (CliffordAlgebra.reverse x) = (evenRealRepHom n x)ᴴ := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℝ ℂ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      Algebra.algebraMap_eq_smul_one]
    simp
  | ι v =>
    rw [CliffordAlgebra.reverse_ι, evenRealRepHom_ι, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp
  | add x y hx hy => rw [map_add, map_add, map_add, Matrix.conjTranspose_add, hx, hy]
  | mul x y hx hy =>
    rw [CliffordAlgebra.reverse.map_mul, map_mul, map_mul, Matrix.conjTranspose_mul, hx, hy]

/-- Surjectivity of `evenRepHom n` onto `Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`. -/
theorem evenRepHom_surjective (n : ℕ) : Function.Surjective (evenRepHom n) := by
  change Function.Surjective (evenRepHom n).toLinearMap
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← evenMultivectorMat_span_eq_top n,
    Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  exact ⟨orderedMultivector n s, evenRepHom_orderedMultivector n s⟩

/-- Bijectivity of `evenRepHom n` (Brauer–Weyl theorem in even dimensions). -/
theorem evenRepHom_bijective (n : ℕ) : Function.Bijective (evenRepHom n) := by
  refine OrzechProperty.bijective_of_surjective_of_finrank_le
    (evenRepHom n).toLinearMap (evenRepHom_surjective n) ?_
  rw [CliffordAlgebra.finrank_eq_two_pow, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← pow_add, two_mul]

/-- The Brauer–Weyl algebra isomorphism identifying `CliffordAlgebra (euclidComplexForm (2 * n))`
with `Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`. -/
noncomputable def chiralEvenAlgEquiv (n : ℕ) :
    CliffordAlgebra (euclidComplexForm (2 * n)) ≃ₐ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  AlgEquiv.ofBijective (evenRepHom n) (evenRepHom_bijective n)

@[simp]
theorem chiralEvenAlgEquiv_apply (n : ℕ) (x : CliffordAlgebra (euclidComplexForm (2 * n))) :
    chiralEvenAlgEquiv n x = evenRepHom n x := rfl

@[simp]
theorem chiralEvenAlgEquiv_symm_evenMultivectorMat (n : ℕ) (s : Finset (Fin (2 * n))) :
    (chiralEvenAlgEquiv n).symm (evenMultivectorMat n s) = orderedMultivector n s := by
  apply (chiralEvenAlgEquiv n).injective
  rw [AlgEquiv.apply_symm_apply, chiralEvenAlgEquiv_apply, evenRepHom_orderedMultivector]

/-- Expansion of a basis spinor outer product inside `CliffordAlgebra (euclidComplexForm (2 * n))`
via `gammaCoeffUpper` and `orderedMultivector`. -/
theorem chiralEvenAlgEquiv_symm_spinorOuter {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a b : Fin n → Bool) :
    (chiralEvenAlgEquiv n).symm (spinorOuter E (basisSpinor n a) (basisSpinor n b)) =
      ∑ s : Finset (Fin (2 * n)), gammaCoeffUpper E s a b • orderedMultivector n s := by
  rw [spinorOuter_eq_sum_evenMultivectorMat E a b, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [map_smul, chiralEvenAlgEquiv_symm_evenMultivectorMat]

/-- Inverse Brauer–Weyl expansion of `orderedMultivector n s` as a linear combination of outer
products of chiral basis spinors when `Eᵀ * E = 1` and `E * E = s_sq • 1`. -/
theorem chiralEvenAlgEquiv_orderedMultivector_eq_sum_spinorOuter {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s_sq : ℂ) (hE : Eᵀ * E = 1)
    (hsq : E * E = s_sq • 1) (hs : s_sq * s_sq = 1) (s : Finset (Fin (2 * n))) :
    chiralEvenAlgEquiv n (orderedMultivector n s) =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        gammaCoeffLower E s_sq s a b • spinorOuter E (basisSpinor n a) (basisSpinor n b) := by
  rw [chiralEvenAlgEquiv_apply, evenRepHom_orderedMultivector]
  exact evenMultivectorMat_eq_sum_spinorOuter E s_sq hE hsq hs s

/-- Minimality of the `2^n × 2^n` matrix representation: any unital `ℂ`-algebra homomorphism from
`CliffordAlgebra (euclidComplexForm (2 * n))` to `d × d` matrices with `0 < d` satisfies
`2 ^ n ≤ d`. -/
theorem evenRepHom_minimal_dim (n d : ℕ) (hd : 0 < d)
    (f : CliffordAlgebra (euclidComplexForm (2 * n)) →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    2 ^ n ≤ d := by
  have hne1 : Nonempty (Fin (2 ^ n)) := ⟨⟨0, pow_pos (by decide) n⟩⟩
  have hne2 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let g : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    f.comp (chiralEvenAlgEquiv n).symm.toAlgHom
  have hinj : Function.Injective g.toLinearMap := RingHom.injective g.toRingHom
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_matrix, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self, mul_one, mul_one, ← sq, ← sq] at hle
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hle

/-! ### 2. Properties of Orthonormal Basis p-Vectors -/

/-- Every orthonormal basis `p`-vector matrix `\bgamma_A` is unitary. -/
theorem evenMultivectorMat_mem_unitary (n : ℕ) (s : Finset (Fin (2 * n))) :
    evenMultivectorMat n s ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [evenMultivectorMat_def]
  refine list_prod_mem fun M hM ↦ ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hM
  exact evenBasisVecMat_mem_unitary n a

private theorem list_prod_conjTranspose_eq_reverse {n : ℕ} (l : List (Fin (2 * n))) :
    ((l.map (evenBasisVecMat n)).prod)ᴴ = (l.reverse.map (evenBasisVecMat n)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul,
      evenBasisVecMat_conjTranspose, ih, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one]

/-- Conjugate transpose of `\bgamma_A` equals its reverse `\tilde{\bgamma}_A`. -/
theorem evenMultivectorMat_conjTranspose_eq_rev (n : ℕ) (s : Finset (Fin (2 * n))) :
    (evenMultivectorMat n s)ᴴ = evenMultivectorRevMat n s := by
  rw [evenMultivectorMat_def, evenMultivectorRevMat_def, list_prod_conjTranspose_eq_reverse]

/-- Conjugate transpose of `\bgamma_A` is `(-1) ^ (s.card / 2) • \bgamma_A`. -/
theorem evenMultivectorMat_conjTranspose (n : ℕ) (s : Finset (Fin (2 * n))) :
    (evenMultivectorMat n s)ᴴ = (-1 : ℂ) ^ (s.card / 2) • evenMultivectorMat n s := by
  rw [evenMultivectorMat_conjTranspose_eq_rev, evenMultivectorRevMat_eq]

/-- An orthonormal basis `p`-vector `\bgamma_A` is Hermitian when `[p / 2]` is even. -/
theorem evenMultivectorMat_isHermitian_of_even {n : ℕ} {s : Finset (Fin (2 * n))}
    (hs : Even (s.card / 2)) : (evenMultivectorMat n s).IsHermitian := by
  change (evenMultivectorMat n s)ᴴ = evenMultivectorMat n s
  rw [evenMultivectorMat_conjTranspose, hs.neg_one_pow, one_smul]

/-- An orthonormal basis `p`-vector `\bgamma_A` is skew-Hermitian when `[p / 2]` is odd. -/
theorem evenMultivectorMat_conjTranspose_of_odd {n : ℕ} {s : Finset (Fin (2 * n))}
    (hs : Odd (s.card / 2)) : (evenMultivectorMat n s)ᴴ = -evenMultivectorMat n s := by
  rw [evenMultivectorMat_conjTranspose, hs.neg_one_pow, neg_one_smul]

/-- Trace of an orthonormal basis `p`-vector matrix `\bgamma_A`: `2^n` for `∅` and `0`
otherwise. -/
theorem evenMultivectorMat_trace (n : ℕ) (s : Finset (Fin (2 * n))) :
    (evenMultivectorMat n s).trace = if s = ∅ then (2 : ℂ) ^ n else 0 := by
  by_cases hs : s = ∅
  · subst hs; rw [ite_eq_left rfl, evenMultivectorMat_empty, Matrix.trace_one, Fintype.card_fin]
    norm_cast
  · rw [ite_eq_right hs]
    exact evenMultivectorMat_trace_eq_zero_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hs)

private theorem neg_one_pow_two_pow_eq (n : ℕ) :
    (-1 : ℂ) ^ (2 ^ n) = if n = 0 then -1 else 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right hn]; exact (Nat.even_pow.mpr ⟨even_two, hn⟩).neg_one_pow

/-- Determinant of every orthonormal basis vector matrix `\bgamma_a` in `2n` dimensions:
`-1` when `n = 1` (`N = 2`) and `1` for all `n ≥ 2`. -/
theorem evenBasisVecMat_det (n : ℕ) (a : Fin (2 * n)) :
    (evenBasisVecMat n a).det = if n = 1 then -1 else 1 := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    by_cases ha : a.val < 2 * n
    · have hne1 : n + 1 ≠ 1 := by omega
      let a0 : Fin (2 * n) := ⟨a.val, ha⟩
      have ha' : a = ⟨a0.val, by omega⟩ := Fin.ext rfl
      rw [ite_eq_right hne1, ha', evenBasisVecMat_succ_castAdd a0, liftSignedMat_det,
        (Nat.even_pow.mpr ⟨even_two, by omega⟩).neg_one_pow, one_mul, ih a0]
      split_ifs <;> norm_num
    · have ha' : a.val = 2 * n ∨ a.val = 2 * n + 1 := by omega
      rcases ha' with h | h
      · rw [show a = ⟨2 * n, by omega⟩ from Fin.ext h, evenBasisVecMat_succ_two_mul_last,
          gammaPlusMat_succ_last, blockMat_det_antiDiag, Matrix.det_one, mul_one, mul_one,
          neg_one_pow_two_pow_eq]
        by_cases hn : n = 0 <;> simp [hn]
      · rw [show a = ⟨2 * n + 1, by omega⟩ from Fin.ext h,
          evenBasisVecMat_succ_two_mul_last_add_one, gammaMinusMat_succ_last,
          blockMat_det_antiDiag, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, mul_one,
          Fintype.card_fin, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow, mul_one,
          neg_one_pow_two_pow_eq]
        by_cases hn : n = 0 <;> simp [hn]

/-- Determinant of an orthonormal basis `p`-vector `\bgamma_A` in `2n` dimensions:
`1`, except `-1` when `n = 1` (`N = 2`) and `p = 1`. -/
theorem evenMultivectorMat_det (n : ℕ) (s : Finset (Fin (2 * n))) :
    (evenMultivectorMat n s).det = if n = 1 ∧ s.card = 1 then -1 else 1 := by
  rw [evenMultivectorMat_def]
  have hprod : ∀ l : List (Fin (2 * n)),
      ((l.map (evenBasisVecMat n)).prod).det = (if n = 1 then (-1 : ℂ) else 1) ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, ih, evenBasisVecMat_det n a,
        List.length_cons, pow_succ']
  rw [hprod, Finset.length_sort]
  by_cases hn : n = 1
  · subst hn; have hcard : s.card ≤ 2 := by simpa using s.card_le_univ
    interval_cases h : s.card <;> simp
  · simp [hn]

/-! ### 3. Rotor Action and Spinor Metric Invariance -/

/-- Spinor representation matrix of a rotor `R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)`.
-/
noncomputable def evenSpinMatrixRep (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  evenRealRepHom n (R : CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0))

/-- Unfolding lemma for `evenSpinMatrixRep`. -/
theorem evenSpinMatrixRep_def (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    evenSpinMatrixRep n R =
      evenRealRepHom n (R : CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0)) := rfl

@[simp]
theorem evenSpinMatrixRep_one (n : ℕ) : evenSpinMatrixRep n 1 = 1 := by
  rw [evenSpinMatrixRep_def, OneMemClass.coe_one, map_one]

@[simp]
theorem evenSpinMatrixRep_mul (n : ℕ) (R₁ R₂ : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    evenSpinMatrixRep n (R₁ * R₂) = evenSpinMatrixRep n R₁ * evenSpinMatrixRep n R₂ := by
  rw [evenSpinMatrixRep_def, Submonoid.coe_mul, map_mul]; rfl

private theorem spinGroup_reverse_eq_star {N : ℕ}
    (R : spinGroup (TauCeti.realCliffordForm N 0)) :
    CliffordAlgebra.reverse (R : CliffordAlgebra (TauCeti.realCliffordForm N 0)) =
      star (R : CliffordAlgebra (TauCeti.realCliffordForm N 0)) :=
  CliffordAlgebra.reverse_eq_star_of_mem_even
    ⟨(R : CliffordAlgebra (TauCeti.realCliffordForm N 0)), spinGroup.mem_even R.2⟩

/-- Right product of `evenSpinMatrixRep n R` and the matrix of `\reverse{R}` is `1`. -/
theorem evenSpinMatrixRep_mul_reverse (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    evenSpinMatrixRep n R *
        evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) = 1 := by
  rw [evenSpinMatrixRep_def, ← map_mul, spinGroup_reverse_eq_star,
    spinGroup.mul_star_self_of_mem R.2, map_one]

/-- Left product of the matrix of `\reverse{R}` and `evenSpinMatrixRep n R` is `1`. -/
theorem evenSpinMatrixRep_reverse_mul (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) *
        evenSpinMatrixRep n R = 1 := by
  rw [evenSpinMatrixRep_def, ← map_mul, spinGroup_reverse_eq_star,
    spinGroup.star_mul_self_of_mem R.2, map_one]

@[simp]
theorem evenSpinMatrixRep_inv (n : ℕ) (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    evenSpinMatrixRep n R⁻¹ =
      evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  rw [evenSpinMatrixRep_def, ← spinGroup.star_eq_inv, spinGroup.coe_star,
    spinGroup_reverse_eq_star]

/-- Every rotor matrix `evenSpinMatrixRep n R` is unitary. -/
theorem evenSpinMatrixRep_mem_unitary (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    evenSpinMatrixRep n R ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, evenSpinMatrixRep_def,
    ← evenRealRepHom_reverse]
  exact evenSpinMatrixRep_mul_reverse n R

/-- Rotor conjugation on multivectors:
`evenRealRepHom n (R * a * \reverse{R}) = R_mat * evenRealRepHom n a * \reverse{R}_mat`. -/
theorem evenRealRepHom_rotor_conj (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0))
    (a : CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0)) :
    evenRealRepHom n
        ((R : CliffordAlgebra _) * a * CliffordAlgebra.reverse (R : CliffordAlgebra _)) =
      evenSpinMatrixRep n R * evenRealRepHom n a *
        evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  rw [map_mul, map_mul, evenSpinMatrixRep_def]

private theorem evenRealRepHom_ι_transpose_mul_metric {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ)
    (hE : ∀ a : Fin (2 * n), (evenBasisVecMat n a)ᵀ * E = s • (E * evenBasisVecMat n a))
    (v : Fin (2 * n) → ℝ) :
    (evenRealRepHom n (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n) 0) v))ᵀ * E =
      s • (E * evenRealRepHom n (CliffordAlgebra.ι (TauCeti.realCliffordForm (2 * n) 0) v)) := by
  rw [evenRealRepHom_ι, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Matrix.transpose_smul, Matrix.smul_mul, hE a, Matrix.mul_smul, smul_comm]

/-- Any even element `x` of `CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0)` satisfies
`(evenRealRepHom n x)ᵀ * E = E * evenRealRepHom n (CliffordAlgebra.reverse x)` whenever `E`
satisfies the signed generator-commutation law with `s * s = 1`. -/
theorem evenRealRepHom_even_transpose_mul_metric {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ) (hs : s * s = 1)
    (hE : ∀ a : Fin (2 * n), (evenBasisVecMat n a)ᵀ * E = s • (E * evenBasisVecMat n a))
    {x : CliffordAlgebra (TauCeti.realCliffordForm (2 * n) 0)}
    (hx : x ∈ CliffordAlgebra.even (TauCeti.realCliffordForm (2 * n) 0)) :
    (evenRealRepHom n x)ᵀ * E = E * evenRealRepHom n (CliffordAlgebra.reverse x) := by
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℝ ℂ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  | add x y _ _ ihx ihy =>
    rw [map_add, map_add, map_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    have hpair : (evenRealRepHom n (CliffordAlgebra.ι _ m₁ * CliffordAlgebra.ι _ m₂))ᵀ * E =
        E * evenRealRepHom n (CliffordAlgebra.ι _ m₂ * CliffordAlgebra.ι _ m₁) := by
      rw [map_mul, Matrix.transpose_mul, Matrix.mul_assoc,
        evenRealRepHom_ι_transpose_mul_metric E s hE m₁, Matrix.mul_smul, ← Matrix.mul_assoc,
        evenRealRepHom_ι_transpose_mul_metric E s hE m₂, Matrix.smul_mul, smul_smul, hs,
        one_smul, Matrix.mul_assoc, map_mul]
    rw [map_mul, Matrix.transpose_mul, Matrix.mul_assoc, hpair, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, ← map_mul, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι]

/-- Invariance identity for the standard spinor metric `\varepsilon_{2n}` under any rotor:
`Rᵀ \varepsilon_{2n} = \varepsilon_{2n} \reverse{R}`. -/
theorem evenSpinMatrixRep_transpose_mul_evenSpinorMetric (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    (evenSpinMatrixRep n R)ᵀ * evenSpinorMetric n =
      evenSpinorMetric n * evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) :=
  evenRealRepHom_even_transpose_mul_metric (evenSpinorMetric n) ((-1 : ℂ) ^ ((2 * n + 3) / 2))
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (evenBasisVecMat_transpose_mul_evenSpinorMetric n) (spinGroup.mem_even R.2)

/-- Invariance identity for the alternative spinor metric `\varepsilon_{\mathrm{alt}, 2n}` under
any rotor: `Rᵀ \varepsilon_{\mathrm{alt}, 2n} = \varepsilon_{\mathrm{alt}, 2n} \reverse{R}`. -/
theorem evenSpinMatrixRep_transpose_mul_evenAltSpinorMetric (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    (evenSpinMatrixRep n R)ᵀ * evenAltSpinorMetric n =
      evenAltSpinorMetric n *
        evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) :=
  evenRealRepHom_even_transpose_mul_metric (evenAltSpinorMetric n) ((-1 : ℂ) ^ ((2 * n) / 2))
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (evenBasisVecMat_transpose_mul_evenAltSpinorMetric n) (spinGroup.mem_even R.2)

/-- Direct metric invariance `Rᵀ \varepsilon_{2n} R = \varepsilon_{2n}`. -/
theorem evenSpinMatrixRep_transpose_mul_evenSpinorMetric_mul (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    (evenSpinMatrixRep n R)ᵀ * evenSpinorMetric n * evenSpinMatrixRep n R =
      evenSpinorMetric n := by
  rw [evenSpinMatrixRep_transpose_mul_evenSpinorMetric, Matrix.mul_assoc,
    evenSpinMatrixRep_reverse_mul, Matrix.mul_one]

/-- Direct metric invariance `Rᵀ \varepsilon_{\mathrm{alt}, 2n} R = \varepsilon_{\mathrm{alt}, 2n}`.
-/
theorem evenSpinMatrixRep_transpose_mul_evenAltSpinorMetric_mul (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) :
    (evenSpinMatrixRep n R)ᵀ * evenAltSpinorMetric n * evenSpinMatrixRep n R =
      evenAltSpinorMetric n := by
  rw [evenSpinMatrixRep_transpose_mul_evenAltSpinorMetric, Matrix.mul_assoc,
    evenSpinMatrixRep_reverse_mul, Matrix.mul_one]

/-- Transformation of a row spinor under a rotor: `(R \psi) \cdot = \psi \cdot \reverse{R}`. -/
theorem rowSpinor_rotor_mulVec {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0))
    (hE : (evenSpinMatrixRep n R)ᵀ * E =
      E * evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)))
    (ψ : Fin (2 ^ n) → ℂ) :
    rowSpinor E (evenSpinMatrixRep n R *ᵥ ψ) =
      rowSpinor E ψ ᵥ* evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  rw [rowSpinor_def, rowSpinor_def, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hE,
    ← Matrix.vecMul_vecMul]

/-- Row-spinor transformation under a rotor for `\varepsilon_{2n}`. -/
theorem rowSpinor_evenSpinorMetric_rotor_mulVec (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) (ψ : Fin (2 ^ n) → ℂ) :
    rowSpinor (evenSpinorMetric n) (evenSpinMatrixRep n R *ᵥ ψ) =
      rowSpinor (evenSpinorMetric n) ψ ᵥ*
        evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) :=
  rowSpinor_rotor_mulVec (evenSpinorMetric n) R
    (evenSpinMatrixRep_transpose_mul_evenSpinorMetric n R) ψ

/-- Row-spinor transformation under a rotor for `\varepsilon_{\mathrm{alt}, 2n}`. -/
theorem rowSpinor_evenAltSpinorMetric_rotor_mulVec (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) (ψ : Fin (2 ^ n) → ℂ) :
    rowSpinor (evenAltSpinorMetric n) (evenSpinMatrixRep n R *ᵥ ψ) =
      rowSpinor (evenAltSpinorMetric n) ψ ᵥ*
        evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) :=
  rowSpinor_rotor_mulVec (evenAltSpinorMetric n) R
    (evenSpinMatrixRep_transpose_mul_evenAltSpinorMetric n R) ψ

/-- Invariance of the spinor scalar product under rotors:
`(R \psi) \cdot (R \chi) = \psi \cdot \chi`. -/
theorem spinorScalar_rotor_mulVec {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0))
    (hE : (evenSpinMatrixRep n R)ᵀ * E =
      E * evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)))
    (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E (evenSpinMatrixRep n R *ᵥ ψ) (evenSpinMatrixRep n R *ᵥ χ) =
      spinorScalar E ψ χ := by
  rw [spinorScalar_def, rowSpinor_rotor_mulVec E R hE ψ, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, evenSpinMatrixRep_reverse_mul, Matrix.vecMul_one, ← spinorScalar_def]

/-- Invariance of the `\varepsilon_{2n}` scalar product under rotors. -/
theorem spinorScalar_evenSpinorMetric_rotor_mulVec (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar (evenSpinorMetric n)
        (evenSpinMatrixRep n R *ᵥ ψ) (evenSpinMatrixRep n R *ᵥ χ) =
      spinorScalar (evenSpinorMetric n) ψ χ :=
  spinorScalar_rotor_mulVec (evenSpinorMetric n) R
    (evenSpinMatrixRep_transpose_mul_evenSpinorMetric n R) ψ χ

/-- Invariance of the `\varepsilon_{\mathrm{alt}, 2n}` scalar product under rotors. -/
theorem spinorScalar_evenAltSpinorMetric_rotor_mulVec (n : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0)) (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar (evenAltSpinorMetric n)
        (evenSpinMatrixRep n R *ᵥ ψ) (evenSpinMatrixRep n R *ᵥ χ) =
      spinorScalar (evenAltSpinorMetric n) ψ χ :=
  spinorScalar_rotor_mulVec (evenAltSpinorMetric n) R
    (evenSpinMatrixRep_transpose_mul_evenAltSpinorMetric n R) ψ χ

/-- Covariance of a spinor outer product under rotors:
`(R \chi)(R \psi) \cdot = R (\chi \psi \cdot) \reverse{R}`. -/
theorem spinorOuter_rotor_mulVec {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (R : spinGroup (TauCeti.realCliffordForm (2 * n) 0))
    (hE : (evenSpinMatrixRep n R)ᵀ * E =
      E * evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)))
    (χ ψ : Fin (2 ^ n) → ℂ) :
    spinorOuter E (evenSpinMatrixRep n R *ᵥ χ) (evenSpinMatrixRep n R *ᵥ ψ) =
      evenSpinMatrixRep n R * spinorOuter E χ ψ *
        evenRealRepHom n (CliffordAlgebra.reverse (R : CliffordAlgebra _)) := by
  rw [spinorOuter_def, rowSpinor_rotor_mulVec E R hE ψ, ← Matrix.vecMulVec_mul,
    ← Matrix.mul_vecMulVec, spinorOuter_def]

/-! ### 4. Plane Rotations and k-Charges -/

/-- Orthogonality of the `k`-th orthonormal generator pair `(e_k^+, e_k^-)` in
`TauCeti.realCliffordForm (2 * n) 0`. -/
theorem planeSpinRotation_isOrtho (n : ℕ) (k : Fin n) :
    (TauCeti.realCliffordForm (2 * n) 0).IsOrtho
      (Pi.single ⟨2 * k.val, by omega⟩ 1) (Pi.single ⟨2 * k.val + 1, by omega⟩ 1) :=
  TauCeti.isOrtho_realCliffordForm_single
    (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega) 1 1

/-- Spin rotation by angle `θ` in the `(\bgamma_k^+, \bgamma_k^-)` plane, realized as
`CliffordAlgebra.spinRotation` at angle `-θ / 2`. -/
noncomputable def planeSpinRotation (n : ℕ) (k : Fin n) (θ : ℝ) :
    spinGroup (TauCeti.realCliffordForm (2 * n) 0) :=
  CliffordAlgebra.spinRotation (TauCeti.realCliffordForm (2 * n) 0)
    (Pi.single ⟨2 * k.val, by omega⟩ 1) (Pi.single ⟨2 * k.val + 1, by omega⟩ 1)
    (TauCeti.realCliffordForm_zero_single_one (2 * n) ⟨2 * k.val, by omega⟩)
    (TauCeti.realCliffordForm_zero_single_one (2 * n) ⟨2 * k.val + 1, by omega⟩)
    (planeSpinRotation_isOrtho n k) (-θ / 2)

/-- Unfolding lemma for `planeSpinRotation`. -/
theorem planeSpinRotation_def (n : ℕ) (k : Fin n) (θ : ℝ) :
    planeSpinRotation n k θ =
      CliffordAlgebra.spinRotation (TauCeti.realCliffordForm (2 * n) 0)
        (Pi.single ⟨2 * k.val, by omega⟩ 1) (Pi.single ⟨2 * k.val + 1, by omega⟩ 1)
        (TauCeti.realCliffordForm_zero_single_one (2 * n) ⟨2 * k.val, by omega⟩)
        (TauCeti.realCliffordForm_zero_single_one (2 * n) ⟨2 * k.val + 1, by omega⟩)
        (planeSpinRotation_isOrtho n k) (-θ / 2) := rfl

/-- Matrix representation of the plane rotation `planeSpinRotation n k θ`. -/
theorem evenSpinMatrixRep_planeSpinRotation (n : ℕ) (k : Fin n) (θ : ℝ) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) =
      (Real.cos (θ / 2) : ℂ) • 1 -
        (Real.sin (θ / 2) : ℂ) • (gammaPlusMat n k * gammaMinusMat n k) := by
  have hsmul : ∀ (r : ℝ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), r • M = (r : ℂ) • M :=
    fun r M ↦ by rw [← algebraMap_smul ℂ, Complex.coe_algebraMap]
  rw [evenSpinMatrixRep_def, planeSpinRotation_def, CliffordAlgebra.coe_spinRotation,
    map_mul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    evenRealRepHom_ι_single, evenRealRepHom_ι_single,
    evenBasisVecMat_two_mul, evenBasisVecMat_two_mul_add_one, mul_add, mul_smul_comm,
    mul_smul_comm, gammaPlusMat_mul_self, hsmul, hsmul, neg_div, Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]

/-- Matrix representation of `\reverse{planeSpinRotation n k θ}`. -/
theorem evenRealRepHom_reverse_planeSpinRotation (n : ℕ) (k : Fin n) (θ : ℝ) :
    evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      (Real.cos (θ / 2) : ℂ) • 1 +
        (Real.sin (θ / 2) : ℂ) • (gammaPlusMat n k * gammaMinusMat n k) := by
  have hMP : gammaMinusMat n k * gammaPlusMat n k = -(gammaPlusMat n k * gammaMinusMat n k) := by
    rw [gammaPlusMat_mul_gammaMinusMat_anticomm n k k, neg_neg]
  rw [evenRealRepHom_reverse, ← evenSpinMatrixRep_def, evenSpinMatrixRep_planeSpinRotation,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_mul, gammaPlusMat_conjTranspose,
    gammaMinusMat_conjTranspose, hMP, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    smul_neg, sub_neg_eq_add]

/-- Action of the orthonormal bivector `\bgamma_k^+ \bgamma_k^-` on a chiral basis spinor
`\bepsilon_a`: `i` when bit `k` is up (`true`) and `-i` when bit `k` is down (`false`). -/
theorem gammaPlusMat_mul_gammaMinusMat_mulVec_basisSpinor (n : ℕ) (k : Fin n) (a : Fin n → Bool) :
    (gammaPlusMat n k * gammaMinusMat n k) *ᵥ basisSpinor n a =
      (if a k then Complex.I else -Complex.I) • basisSpinor n a := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [gammaPlusMat_succ_last, gammaMinusMat_succ_last, blockMat_mul]
      simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
      cases hlast : a (Fin.last n)
      · rw [basisSpinor_succ_false a hlast, blockMat_mulVec_stackVec]
        simp only [zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_zero, add_zero,
          zero_add, ite_false, Bool.false_eq_true, ← stackVec_smul]
      · rw [basisSpinor_succ_true a hlast, blockMat_mulVec_stackVec]
        simp only [zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_zero, add_zero,
          ite_true, ← stackVec_smul]
    | cast j =>
      rw [gammaPlusMat_succ_castSucc, gammaMinusMat_succ_castSucc, liftSignedMat_mul,
        neg_one_mul, neg_neg]
      have hih := ih j (fun i ↦ a i.castSucc)
      cases hlast : a (Fin.last n)
      · rw [basisSpinor_succ_false a hlast, liftSignedMat_mulVec_stackVec, mulVec_zero, one_smul,
          hih, ← stackVec_smul, smul_zero]
      · rw [basisSpinor_succ_true a hlast, liftSignedMat_mulVec_stackVec, mulVec_zero, smul_zero,
          hih, ← stackVec_smul, smul_zero]

/-- The `k`-charge of a chiral basis spinor `\bepsilon_a`: `+1/2` if `a k = true` (`↑`) and
`-1/2` if `a k = false` (`↓`). -/
noncomputable def spinorBitCharge {n : ℕ} (a : Fin n → Bool) (k : Fin n) : ℝ :=
  if a k then 1 / 2 else -1 / 2

/-- Unfolding lemma for `spinorBitCharge`. -/
theorem spinorBitCharge_def {n : ℕ} (a : Fin n → Bool) (k : Fin n) :
    spinorBitCharge a k = if a k then 1 / 2 else -1 / 2 := rfl

@[simp]
theorem spinorBitCharge_true {n : ℕ} {a : Fin n → Bool} {k : Fin n} (h : a k = true) :
    spinorBitCharge a k = 1 / 2 := by rw [spinorBitCharge_def, ite_eq_left h]

@[simp]
theorem spinorBitCharge_false {n : ℕ} {a : Fin n → Bool} {k : Fin n} (h : a k = false) :
    spinorBitCharge a k = -1 / 2 := by rw [spinorBitCharge_def, ite_eq_right (by simp [h])]

private theorem exp_neg_mul_half_I (θ : ℝ) :
    Complex.exp (-(θ / 2 : ℂ) * Complex.I) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
  have h : -(θ / 2 : ℂ) * Complex.I = ((-θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, neg_div, Real.cos_neg, Real.sin_neg]; push_cast; ring

private theorem exp_pos_mul_half_I (θ : ℝ) :
    Complex.exp ((θ / 2 : ℂ) * Complex.I) =
      (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
  have h : (θ / 2 : ℂ) * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  rw [h, Complex.exp_ofReal_mul_I]

/-- Action of a plane rotation on any chiral basis spinor. -/
theorem planeSpinRotation_mulVec_basisSpinor (n : ℕ) (k : Fin n) (θ : ℝ) (a : Fin n → Bool) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) *ᵥ basisSpinor n a =
      Complex.exp (-((spinorBitCharge a k * θ : ℝ) : ℂ) * Complex.I) • basisSpinor n a := by
  rw [evenSpinMatrixRep_planeSpinRotation, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, gammaPlusMat_mul_gammaMinusMat_mulVec_basisSpinor,
    smul_smul, ← sub_smul]
  cases ha : a k
  · simp only [Bool.false_eq_true, ↓reduceIte, spinorBitCharge_false ha]
    rw [show Complex.exp (-((-1 / 2 * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ / 2 : ℂ) * Complex.I) from by congr 1; push_cast; ring, exp_pos_mul_half_I]
    congr 1; ring
  · simp only [↓reduceIte, spinorBitCharge_true ha]
    rw [show Complex.exp (-((1 / 2 * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(θ / 2 : ℂ) * Complex.I) from by congr 1; push_cast; ring, exp_neg_mul_half_I]

/-- Transformation of an up-bit basis spinor (`a k = true`) under a plane rotation. -/
theorem planeSpinRotation_mulVec_basisSpinor_true (n : ℕ) (k : Fin n) (θ : ℝ)
    {a : Fin n → Bool} (ha : a k = true) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) *ᵥ basisSpinor n a =
      Complex.exp (-(θ / 2 : ℂ) * Complex.I) • basisSpinor n a := by
  rw [planeSpinRotation_mulVec_basisSpinor, spinorBitCharge_true ha]; congr 2; push_cast; ring

/-- Transformation of a down-bit basis spinor (`a k = false`) under a plane rotation. -/
theorem planeSpinRotation_mulVec_basisSpinor_false (n : ℕ) (k : Fin n) (θ : ℝ)
    {a : Fin n → Bool} (ha : a k = false) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) *ᵥ basisSpinor n a =
      Complex.exp ((θ / 2 : ℂ) * Complex.I) • basisSpinor n a := by
  rw [planeSpinRotation_mulVec_basisSpinor, spinorBitCharge_false ha]; congr 2; push_cast; ring

private theorem planeSpinRotation_conj_eigen {n : ℕ} (k : Fin n) (θ : ℝ) (μ : ℂ)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hL : (gammaPlusMat n k * gammaMinusMat n k) * X = μ • X)
    (hR : X * (gammaPlusMat n k * gammaMinusMat n k) = (-μ) • X) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) * X *
        evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      ((Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * μ) ^ 2 • X := by
  rw [evenSpinMatrixRep_planeSpinRotation, evenRealRepHom_reverse_planeSpinRotation,
    sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hL, smul_smul, ← sub_smul,
    mul_add, smul_mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm, hR]
  simp only [smul_smul, ← add_smul]; congr 1; ring

/-- Transformation of the chiral basis vector `\bgamma_k` under a rotation by `θ` in the
`(\bgamma_k^+, \bgamma_k^-)` plane: `R \bgamma_k \reverse{R} = e^{-iθ} \bgamma_k`. -/
theorem planeSpinRotation_conj_chiralVecMat (n : ℕ) (k : Fin n) (θ : ℝ) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) * chiralVecMat n k *
        evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      Complex.exp (-(θ : ℂ) * Complex.I) • chiralVecMat n k := by
  have hMP : gammaMinusMat n k * gammaPlusMat n k = -(gammaPlusMat n k * gammaMinusMat n k) := by
    rw [gammaPlusMat_mul_gammaMinusMat_anticomm n k k, neg_neg]
  have hJL : (gammaPlusMat n k * gammaMinusMat n k) * chiralVecMat n k =
      Complex.I • chiralVecMat n k := by
    rw [chiralVecMat_def, mul_smul_comm, smul_comm Complex.I (1 / (Real.sqrt 2 : ℂ)), mul_add,
      mul_smul_comm, mul_assoc, hMP, mul_neg, ← mul_assoc, gammaPlusMat_mul_self, one_mul,
      mul_assoc, gammaMinusMat_mul_self, mul_one]
    congr 1; simp only [smul_add, smul_smul, Complex.I_mul_I]; module
  have hJR : chiralVecMat n k * (gammaPlusMat n k * gammaMinusMat n k) =
      (-Complex.I) • chiralVecMat n k := by
    rw [chiralVecMat_def, smul_mul_assoc, smul_comm (-Complex.I) (1 / (Real.sqrt 2 : ℂ)), add_mul,
      smul_mul_assoc, ← mul_assoc, gammaPlusMat_mul_self, one_mul, ← mul_assoc, hMP, neg_mul,
      mul_assoc, gammaMinusMat_mul_self, mul_one]
    congr 1; simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I]; module
  rw [planeSpinRotation_conj_eigen k θ Complex.I (chiralVecMat n k) hJL hJR,
    ← exp_neg_mul_half_I, sq, ← Complex.exp_add]
  congr 2; ring

/-- Transformation of the conjugate chiral basis vector `\bgamma_{\bar k}` under a rotation by
`θ` in the `(\bgamma_k^+, \bgamma_k^-)` plane:
`R \bgamma_{\bar k} \reverse{R} = e^{iθ} \bgamma_{\bar k}`. -/
theorem planeSpinRotation_conj_chiralBarVecMat (n : ℕ) (k : Fin n) (θ : ℝ) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) * chiralBarVecMat n k *
        evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      Complex.exp ((θ : ℂ) * Complex.I) • chiralBarVecMat n k := by
  have hMP : gammaMinusMat n k * gammaPlusMat n k = -(gammaPlusMat n k * gammaMinusMat n k) := by
    rw [gammaPlusMat_mul_gammaMinusMat_anticomm n k k, neg_neg]
  have hJL : (gammaPlusMat n k * gammaMinusMat n k) * chiralBarVecMat n k =
      (-Complex.I) • chiralBarVecMat n k := by
    rw [chiralBarVecMat_def, mul_smul_comm, smul_comm (-Complex.I) (1 / (Real.sqrt 2 : ℂ)),
      mul_sub, mul_smul_comm, mul_assoc, hMP, mul_neg, ← mul_assoc, gammaPlusMat_mul_self,
      one_mul, mul_assoc, gammaMinusMat_mul_self, mul_one]
    congr 1; simp only [smul_sub, smul_smul, neg_mul, Complex.I_mul_I]; module
  have hJR : chiralBarVecMat n k * (gammaPlusMat n k * gammaMinusMat n k) =
      Complex.I • chiralBarVecMat n k := by
    rw [chiralBarVecMat_def, smul_mul_assoc, smul_comm Complex.I (1 / (Real.sqrt 2 : ℂ)), sub_mul,
      smul_mul_assoc, ← mul_assoc, gammaPlusMat_mul_self, one_mul, ← mul_assoc, hMP, neg_mul,
      mul_assoc, gammaMinusMat_mul_self, mul_one]
    congr 1; simp only [smul_sub, smul_smul, Complex.I_mul_I]; module
  rw [planeSpinRotation_conj_eigen k θ (-Complex.I) (chiralBarVecMat n k) hJL
    (by rw [hJR, neg_neg])]
  have h1 : (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * -Complex.I =
      Complex.exp ((θ / 2 : ℂ) * Complex.I) := by rw [exp_pos_mul_half_I]; ring
  rw [h1, sq, ← Complex.exp_add]; congr 2; ring

private theorem planeSpinRotation_conj_of_comm {n : ℕ} {k : Fin n} (θ : ℝ)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hcomm : Commute (gammaPlusMat n k * gammaMinusMat n k) X) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) * X *
        evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      X := by
  have hcommR : Commute (evenSpinMatrixRep n (planeSpinRotation n k θ)) X := by
    rw [evenSpinMatrixRep_planeSpinRotation]
    exact ((Commute.one_left _).smul_left _).sub_left (hcomm.smul_left _)
  rw [hcommR.eq, mul_assoc, evenSpinMatrixRep_mul_reverse, mul_one]

private theorem gammaBivec_comm_gammaPlus_and_gammaMinus {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    Commute (gammaPlusMat n k * gammaMinusMat n k) (gammaPlusMat n l) ∧
      Commute (gammaPlusMat n k * gammaMinusMat n k) (gammaMinusMat n l) := by
  have hMP : gammaMinusMat n k * gammaPlusMat n l = -(gammaPlusMat n l * gammaMinusMat n k) := by
    rw [gammaPlusMat_mul_gammaMinusMat_anticomm n l k, neg_neg]
  exact ⟨by
    change (gammaPlusMat n k * gammaMinusMat n k) * gammaPlusMat n l =
      gammaPlusMat n l * (gammaPlusMat n k * gammaMinusMat n k)
    rw [mul_assoc, hMP, mul_neg, ← mul_assoc, gammaPlusMat_anticomm n hkl, neg_mul, neg_neg,
      mul_assoc], by
    change (gammaPlusMat n k * gammaMinusMat n k) * gammaMinusMat n l =
      gammaMinusMat n l * (gammaPlusMat n k * gammaMinusMat n k)
    rw [mul_assoc, gammaMinusMat_anticomm n hkl, mul_neg, ← mul_assoc,
      gammaPlusMat_mul_gammaMinusMat_anticomm n k l, neg_mul, neg_neg, mul_assoc]⟩

/-- Chiral vectors `\bgamma_l` with `l ≠ k` have zero `k`-charge (remain invariant under a
rotation in the `k`-plane). -/
theorem planeSpinRotation_conj_chiralVecMat_of_ne (n : ℕ) {k l : Fin n} (hkl : k ≠ l) (θ : ℝ) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) * chiralVecMat n l *
        evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      chiralVecMat n l := by
  obtain ⟨hP, hM⟩ := gammaBivec_comm_gammaPlus_and_gammaMinus hkl
  exact planeSpinRotation_conj_of_comm θ _
    (by rw [chiralVecMat_def]; exact (hP.add_right (hM.smul_right _)).smul_right _)

/-- Conjugate chiral vectors `\bgamma_{\bar l}` with `l ≠ k` have zero `k`-charge. -/
theorem planeSpinRotation_conj_chiralBarVecMat_of_ne (n : ℕ) {k l : Fin n} (hkl : k ≠ l)
    (θ : ℝ) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) * chiralBarVecMat n l *
        evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      chiralBarVecMat n l := by
  obtain ⟨hP, hM⟩ := gammaBivec_comm_gammaPlus_and_gammaMinus hkl
  exact planeSpinRotation_conj_of_comm θ _
    (by rw [chiralBarVecMat_def]; exact (hP.sub_right (hM.smul_right _)).smul_right _)

/-- Transformation of a basis spinor outer product under a `k`-plane rotation: its `k`-charge
is `spinorBitCharge a k + spinorBitCharge b k`. -/
theorem planeSpinRotation_conj_spinorOuter_basisSpinor {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (k : Fin n) (θ : ℝ)
    (hE : (evenSpinMatrixRep n (planeSpinRotation n k θ))ᵀ * E =
      E * evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)))
    (a b : Fin n → Bool) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) *
        spinorOuter E (basisSpinor n a) (basisSpinor n b) *
        evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      Complex.exp (-(((spinorBitCharge a k + spinorBitCharge b k) * θ : ℝ) : ℂ) * Complex.I) •
        spinorOuter E (basisSpinor n a) (basisSpinor n b) := by
  rw [← spinorOuter_rotor_mulVec E (planeSpinRotation n k θ) hE,
    planeSpinRotation_mulVec_basisSpinor, planeSpinRotation_mulVec_basisSpinor,
    spinorOuter_smul_left, spinorOuter_smul_right, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Transformation of a `\varepsilon_{2n}` basis spinor outer product under a `k`-plane
rotation. -/
theorem planeSpinRotation_conj_spinorOuter_evenSpinorMetric (n : ℕ) (k : Fin n) (θ : ℝ)
    (a b : Fin n → Bool) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) *
        spinorOuter (evenSpinorMetric n) (basisSpinor n a) (basisSpinor n b) *
        evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      Complex.exp (-(((spinorBitCharge a k + spinorBitCharge b k) * θ : ℝ) : ℂ) * Complex.I) •
        spinorOuter (evenSpinorMetric n) (basisSpinor n a) (basisSpinor n b) :=
  planeSpinRotation_conj_spinorOuter_basisSpinor (evenSpinorMetric n) k θ
    (evenSpinMatrixRep_transpose_mul_evenSpinorMetric n _) a b

/-- Transformation of a `\varepsilon_{\mathrm{alt}, 2n}` basis spinor outer product under a
`k`-plane rotation. -/
theorem planeSpinRotation_conj_spinorOuter_evenAltSpinorMetric (n : ℕ) (k : Fin n) (θ : ℝ)
    (a b : Fin n → Bool) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) *
        spinorOuter (evenAltSpinorMetric n) (basisSpinor n a) (basisSpinor n b) *
        evenRealRepHom n (CliffordAlgebra.reverse (planeSpinRotation n k θ : CliffordAlgebra _)) =
      Complex.exp (-(((spinorBitCharge a k + spinorBitCharge b k) * θ : ℝ) : ℂ) * Complex.I) •
        spinorOuter (evenAltSpinorMetric n) (basisSpinor n a) (basisSpinor n b) :=
  planeSpinRotation_conj_spinorOuter_basisSpinor (evenAltSpinorMetric n) k θ
    (evenSpinMatrixRep_transpose_mul_evenAltSpinorMetric n _) a b

/-- Charge conservation in the spinor scalar product: if `\bepsilon_a \cdot \bepsilon_b \neq 0`
for `\varepsilon_{2n}`, then `a` and `b` have opposite `k`-charges in every plane `k`. -/
theorem spinorBitCharge_add_eq_zero_of_scalar_ne_zero {n : ℕ} {a b : Fin n → Bool}
    (h : spinorScalar (evenSpinorMetric n) (basisSpinor n a) (basisSpinor n b) ≠ 0)
    (k : Fin n) :
    spinorBitCharge a k + spinorBitCharge b k = 0 := by
  rw [spinorScalar_basisSpinor_evenSpinorMetric] at h
  have hab : a = bitFlip b := by
    by_contra hne; rw [ite_eq_right hne] at h; exact h rfl
  subst hab; rw [spinorBitCharge_def, spinorBitCharge_def, bitFlip_apply]
  cases b k <;> norm_num

/-! ### 5. Unimodular Even Multivectors vs Rotors -/

/-- Every rotor `R : spinGroup (TauCeti.realCliffordForm N 0)` is an even unimodular multivector:
`R ∈ CliffordAlgebra.even _` and `R * \reverse{R} = 1`. -/
theorem spinGroup_mem_even_and_mul_reverse (N : ℕ)
    (R : spinGroup (TauCeti.realCliffordForm N 0)) :
    (R : CliffordAlgebra (TauCeti.realCliffordForm N 0)) ∈
        CliffordAlgebra.even (TauCeti.realCliffordForm N 0) ∧
      (R : CliffordAlgebra (TauCeti.realCliffordForm N 0)) *
        CliffordAlgebra.reverse (R : CliffordAlgebra (TauCeti.realCliffordForm N 0)) = 1 :=
  ⟨spinGroup.mem_even R.2, by
    rw [spinGroup_reverse_eq_star, spinGroup.mul_star_self_of_mem R.2]⟩

private theorem mem_evenUnitaryGroup_of_even_mul_reverse {R : Type*} {M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
    {u : (CliffordAlgebra Q)ˣ} (heven : (u : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q)
    (hrev : (u : CliffordAlgebra Q) * CliffordAlgebra.reverse (u : CliffordAlgebra Q) = 1) :
    u ∈ CliffordAlgebra.evenUnitaryGroup Q := by
  rw [CliffordAlgebra.evenUnitaryGroup.mem_iff_reverse_mul_self_eq_one]
  have hinv : CliffordAlgebra.reverse (u : CliffordAlgebra Q) = ↑u⁻¹ :=
    (Units.inv_eq_of_mul_eq_one_right hrev).symm
  exact ⟨heven, by rw [hinv, Units.inv_mul]⟩

/-- For `1 ≤ N` and `N ≤ 5`, every even unimodular Clifford unit lies in the Spin group image. -/
theorem mem_spinGroup_toUnits_range_of_even_mul_reverse {N : ℕ} (hN1 : 1 ≤ N) (hN5 : N ≤ 5)
    (u : (CliffordAlgebra (TauCeti.realCliffordForm N 0))ˣ)
    (heven : (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) ∈
      CliffordAlgebra.even (TauCeti.realCliffordForm N 0))
    (hrev : (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) *
      CliffordAlgebra.reverse (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) = 1) :
    u ∈ (spinGroup.toUnits (Q := TauCeti.realCliffordForm N 0)).range := by
  have hrng := CliffordAlgebra.range_spinGroup_toUnits_eq_evenUnitaryGroup
    (TauCeti.realCliffordForm N 0) (TauCeti.nondegenerate_realCliffordForm N 0)
    (by rw [Module.finrank_pi, Fintype.card_fin]; exact hN1)
    (by rw [Module.finrank_pi, Fintype.card_fin]; exact hN5)
  rw [hrng]
  exact mem_evenUnitaryGroup_of_even_mul_reverse heven hrev

/-- For `1 ≤ N` and `N ≤ 5`, every even element `x` satisfying `x * \reverse{x} = 1` belongs
to `spinGroup (TauCeti.realCliffordForm N 0)`. -/
theorem mem_spinGroup_of_even_mul_reverse {N : ℕ} (hN1 : 1 ≤ N) (hN5 : N ≤ 5)
    {x : CliffordAlgebra (TauCeti.realCliffordForm N 0)}
    (heven : x ∈ CliffordAlgebra.even (TauCeti.realCliffordForm N 0))
    (hrev : x * CliffordAlgebra.reverse x = 1) :
    x ∈ spinGroup (TauCeti.realCliffordForm N 0) := by
  have hsurj : Function.Surjective (LinearMap.mulRight ℝ (CliffordAlgebra.reverse x)) :=
    fun y ↦ ⟨y * x, by simp [mul_assoc, hrev]⟩
  have hinj : Function.Injective (LinearMap.mulRight ℝ (CliffordAlgebra.reverse x)) :=
    (OrzechProperty.bijective_of_surjective_of_finrank_le _ hsurj le_rfl).1
  have hrevL : CliffordAlgebra.reverse x * x = 1 := by
    apply hinj; simp only [LinearMap.mulRight_apply]; rw [mul_assoc, hrev, mul_one, one_mul]
  exact (CliffordAlgebra.mem_spinGroup_toUnits_range_iff
    ⟨x, CliffordAlgebra.reverse x, hrev, hrevL⟩).mp
      (mem_spinGroup_toUnits_range_of_even_mul_reverse hN1 hN5 _ heven hrev)

/-- For `6 ≤ N`, there exists an even unimodular Clifford unit that is not in the Spin group. -/
theorem exists_even_mul_reverse_notMem_spinGroup_toUnits_range {N : ℕ} (hN : 6 ≤ N) :
    ∃ u : (CliffordAlgebra (TauCeti.realCliffordForm N 0))ˣ,
      (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) ∈
        CliffordAlgebra.even (TauCeti.realCliffordForm N 0) ∧
      (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) *
        CliffordAlgebra.reverse (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) = 1 ∧
      u ∉ (spinGroup.toUnits (Q := TauCeti.realCliffordForm N 0)).range := by
  have hne := CliffordAlgebra.range_spinGroup_toUnits_ne_evenUnitaryGroup_of_six_le_finrank
    (TauCeti.realCliffordForm N 0)
    (Cardinal.ofNat_lt_aleph0.trans_le (Cardinal.aleph0_le_mk ℝ))
    (TauCeti.nondegenerate_realCliffordForm N 0)
    (by rw [Module.finrank_pi, Fintype.card_fin]; exact hN)
  have hle : (spinGroup.toUnits (Q := TauCeti.realCliffordForm N 0)).range ≤
      CliffordAlgebra.evenUnitaryGroup (TauCeti.realCliffordForm N 0) := by
    rw [CliffordAlgebra.range_spinGroup_toUnits]; exact inf_le_right
  have hnle : ¬ CliffordAlgebra.evenUnitaryGroup (TauCeti.realCliffordForm N 0) ≤
      (spinGroup.toUnits (Q := TauCeti.realCliffordForm N 0)).range :=
    fun h ↦ hne (le_antisymm hle h)
  rw [IsConcreteLE.not_le_iff_exists] at hnle
  obtain ⟨u, huE, huNot⟩ := hnle
  exact ⟨u, ((CliffordAlgebra.evenUnitaryGroup.mem_iff _).mp huE).1,
    CliffordAlgebra.evenUnitaryGroup.self_mul_reverse _ ⟨u, huE⟩, huNot⟩

/-- Dimension-zero nuance (`N = 0`): the even unitary group strictly contains the trivial
Spin group. -/
theorem range_spinGroup_toUnits_ne_evenUnitaryGroup_zero :
    (spinGroup.toUnits (Q := TauCeti.realCliffordForm 0 0)).range ≠
      CliffordAlgebra.evenUnitaryGroup (TauCeti.realCliffordForm 0 0) := by
  have hsub : Subsingleton (Fin (0 + 0) → ℝ) :=
    ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 (Fin.cast rfl i)⟩
  exact CliffordAlgebra.range_spinGroup_toUnits_ne_evenUnitaryGroup_of_subsingleton
    (TauCeti.realCliffordForm 0 0) two_ne_zero

/-- Explicit dimension-zero witness: `-1` is an even unimodular unit in `Cl(0, 0)` that does not
belong to `Spin(0)`. -/
theorem neg_one_even_mul_reverse_notMem_spinGroup_toUnits_range_zero :
    ((-1 : (CliffordAlgebra (TauCeti.realCliffordForm 0 0))ˣ) :
        CliffordAlgebra (TauCeti.realCliffordForm 0 0)) ∈
        CliffordAlgebra.even (TauCeti.realCliffordForm 0 0) ∧
      ((-1 : (CliffordAlgebra (TauCeti.realCliffordForm 0 0))ˣ) :
        CliffordAlgebra (TauCeti.realCliffordForm 0 0)) *
        CliffordAlgebra.reverse ((-1 : (CliffordAlgebra (TauCeti.realCliffordForm 0 0))ˣ) :
          CliffordAlgebra (TauCeti.realCliffordForm 0 0)) = 1 ∧
      (-1 : (CliffordAlgebra (TauCeti.realCliffordForm 0 0))ˣ) ∉
        (spinGroup.toUnits (Q := TauCeti.realCliffordForm 0 0)).range := by
  have hsub : Subsingleton (Fin (0 + 0) → ℝ) :=
    ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 (Fin.cast rfl i)⟩
  refine ⟨by simp, by simp, fun hmem ↦ ?_⟩
  rw [CliffordAlgebra.range_spinGroup_toUnits_eq_bot_of_subsingleton, Subgroup.mem_bot] at hmem
  have h1 := congrArg (fun u : (CliffordAlgebra (TauCeti.realCliffordForm 0 0))ˣ ↦
    CliffordAlgebra.equivOfSubsingleton (TauCeti.realCliffordForm 0 0)
      (u : CliffordAlgebra (TauCeti.realCliffordForm 0 0))) hmem
  simp only [Units.val_neg, Units.val_one, map_neg, map_one] at h1
  norm_num at h1

/-! ### 6. Vector Action of Plane Rotations (Figure 1) and General k-Charge Law -/

/-- The plane rotation `planeSpinRotation n k θ` equals `CliffordAlgebra.spinCircle` evaluated
at `Circle.exp (-θ / 2)` (Figure 1). -/
theorem planeSpinRotation_eq_spinCircle (n : ℕ) (k : Fin n) (θ : ℝ) :
    planeSpinRotation n k θ =
      CliffordAlgebra.spinCircle (TauCeti.realCliffordForm (2 * n) 0)
        (Pi.single ⟨2 * k.val, by omega⟩ 1) (Pi.single ⟨2 * k.val + 1, by omega⟩ 1)
        (planeSpinRotation_isOrtho n k)
        (by rw [TauCeti.realCliffordForm_zero_single_one,
          TauCeti.realCliffordForm_zero_single_one, mul_one])
        (Circle.exp (-θ / 2)) := by
  rw [planeSpinRotation_def, CliffordAlgebra.spinRotation_eq_spinCircle]

private lemma circle_exp_neg_half_sq (θ : ℝ) :
    ((Circle.exp (-θ / 2) : Circle) : ℂ) ^ 2 = Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma exp_neg_I_re_im (θ : ℝ) :
    (Complex.exp (-(θ : ℂ) * Complex.I)).re = Real.cos θ ∧
      (Complex.exp (-(θ : ℂ) * Complex.I)).im = -Real.sin θ := by
  have hexp : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_neg, Real.sin_neg]

/-- Right-handed rotation by angle `θ` in the `(\bgamma_k^+, \bgamma_k^-)` plane on the vector
`e_k^+` via `CliffordAlgebra.spinVectorAction`: `e_k^+ ↦ cos θ • e_k^+ + sin θ • e_k^-`
(Figure 1). -/
theorem spinVectorAction_planeSpinRotation_plus (n : ℕ) (k : Fin n) (θ : ℝ) :
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm (2 * n) 0)
        (planeSpinRotation n k θ) (Pi.single ⟨2 * k.val, by omega⟩ 1) =
      Real.cos θ • Pi.single ⟨2 * k.val, by omega⟩ 1 +
        Real.sin θ • Pi.single ⟨2 * k.val + 1, by omega⟩ 1 := by
  rw [planeSpinRotation_eq_spinCircle, CliffordAlgebra.spinVectorAction_spinCircle_left,
    circle_exp_neg_half_sq, TauCeti.realCliffordForm_zero_single_one, mul_one,
    (exp_neg_I_re_im θ).1, (exp_neg_I_re_im θ).2]
  simp [sub_neg_eq_add]

/-- Right-handed rotation by angle `θ` in the `(\bgamma_k^+, \bgamma_k^-)` plane on the vector
`e_k^-` via `CliffordAlgebra.spinVectorAction`: `e_k^- ↦ cos θ • e_k^- - sin θ • e_k^+`
(Figure 1). -/
theorem spinVectorAction_planeSpinRotation_minus (n : ℕ) (k : Fin n) (θ : ℝ) :
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm (2 * n) 0)
        (planeSpinRotation n k θ) (Pi.single ⟨2 * k.val + 1, by omega⟩ 1) =
      Real.cos θ • Pi.single ⟨2 * k.val + 1, by omega⟩ 1 -
        Real.sin θ • Pi.single ⟨2 * k.val, by omega⟩ 1 := by
  rw [planeSpinRotation_eq_spinCircle, CliffordAlgebra.spinVectorAction_spinCircle_right,
    circle_exp_neg_half_sq, TauCeti.realCliffordForm_zero_single_one, mul_one,
    (exp_neg_I_re_im θ).1, (exp_neg_I_re_im θ).2]
  simp [sub_eq_add_neg]

/-- Orthonormal basis vectors outside the `k`-th plane are fixed by `planeSpinRotation n k θ`. -/
theorem spinVectorAction_planeSpinRotation_of_ne (n : ℕ) (k : Fin n) (θ : ℝ)
    {a : Fin (2 * n)} (ha1 : a.val ≠ 2 * k.val) (ha2 : a.val ≠ 2 * k.val + 1) :
    CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm (2 * n) 0)
        (planeSpinRotation n k θ) (Pi.single a 1) =
      Pi.single a 1 := by
  rw [planeSpinRotation_eq_spinCircle]
  exact CliffordAlgebra.spinVectorAction_spinCircle_of_isOrtho
    (huw := planeSpinRotation_isOrtho n k)
    (h := by rw [TauCeti.realCliffordForm_zero_single_one,
      TauCeti.realCliffordForm_zero_single_one, mul_one])
    (TauCeti.isOrtho_realCliffordForm_single (fun h ↦ ha1 (congrArg Fin.val h).symm) 1 1)
    (TauCeti.isOrtho_realCliffordForm_single (fun h ↦ ha2 (congrArg Fin.val h).symm) 1 1) _

/-- Net `k`-charge of a word of covariant chiral vector indices `(l, isPlus)` (`true` for
`\bgamma_l`, `false` for `\bgamma_{\bar l}`): `#(k, true) - #(k, false)`. -/
def chiralListCharge {n : ℕ} (L : List (Fin n × Bool)) (k : Fin n) : ℤ :=
  ((L.filter fun p ↦ p.1 = k ∧ p.2 = true).length : ℤ) -
    ((L.filter fun p ↦ p.1 = k ∧ p.2 = false).length : ℤ)

/-- Unfolding lemma for `chiralListCharge`. -/
theorem chiralListCharge_def {n : ℕ} (L : List (Fin n × Bool)) (k : Fin n) :
    chiralListCharge L k = ((L.filter fun p ↦ p.1 = k ∧ p.2 = true).length : ℤ) -
      ((L.filter fun p ↦ p.1 = k ∧ p.2 = false).length : ℤ) := rfl

private theorem planeSpinRotation_conj_chiral_single (n : ℕ) (k : Fin n) (θ : ℝ)
    (p : Fin n × Bool) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) *
        (if p.2 then chiralVecMat n p.1 else chiralBarVecMat n p.1) *
        evenRealRepHom n (CliffordAlgebra.reverse
          (planeSpinRotation n k θ : CliffordAlgebra _)) =
      Complex.exp (-((if p.1 = k then (if p.2 then (1 : ℤ) else -1) else 0 : ℤ) : ℂ) *
          (θ : ℂ) * Complex.I) •
        (if p.2 then chiralVecMat n p.1 else chiralBarVecMat n p.1) := by
  rcases p with ⟨l, b⟩
  dsimp only
  by_cases hlk : l = k
  · subst hlk
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [planeSpinRotation_conj_chiralBarVecMat]; congr 2; push_cast; ring
    · rw [planeSpinRotation_conj_chiralVecMat]; congr 2; push_cast; ring
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hlk, Int.cast_zero,
      neg_zero, zero_mul, Complex.exp_zero, one_smul]
    · exact planeSpinRotation_conj_chiralBarVecMat_of_ne n (Ne.symm hlk) θ
    · exact planeSpinRotation_conj_chiralVecMat_of_ne n (Ne.symm hlk) θ

/-- General `k`-charge transformation law for any product of chiral basis vectors: conjugating a
product of `\bgamma_{l_j}` / `\bgamma_{\bar{l}_j}` by
`planeSpinRotation n k θ` multiplies it by `exp (-i * (k-charge) * θ)`. -/
theorem planeSpinRotation_conj_chiral_prod (n : ℕ) (k : Fin n) (θ : ℝ)
    (L : List (Fin n × Bool)) :
    evenSpinMatrixRep n (planeSpinRotation n k θ) *
        (L.map fun p ↦ if p.2 then chiralVecMat n p.1 else chiralBarVecMat n p.1).prod *
        evenRealRepHom n (CliffordAlgebra.reverse
          (planeSpinRotation n k θ : CliffordAlgebra _)) =
      Complex.exp (-((chiralListCharge L k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
        (L.map fun p ↦ if p.2 then chiralVecMat n p.1 else chiralBarVecMat n p.1).prod := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, evenSpinMatrixRep_mul_reverse,
      chiralListCharge_def, List.filter_nil, List.length_nil, Int.cast_zero, sub_self,
      neg_zero, zero_mul, Complex.exp_zero, one_smul]
  | cons p L ih =>
    have hconj : evenSpinMatrixRep n (planeSpinRotation n k θ) *
        ((if p.2 then chiralVecMat n p.1 else chiralBarVecMat n p.1) *
          (L.map fun q ↦ if q.2 then chiralVecMat n q.1 else chiralBarVecMat n q.1).prod) *
        evenRealRepHom n (CliffordAlgebra.reverse
          (planeSpinRotation n k θ : CliffordAlgebra _)) =
        (evenSpinMatrixRep n (planeSpinRotation n k θ) *
          (if p.2 then chiralVecMat n p.1 else chiralBarVecMat n p.1) *
          evenRealRepHom n (CliffordAlgebra.reverse
            (planeSpinRotation n k θ : CliffordAlgebra _))) *
        (evenSpinMatrixRep n (planeSpinRotation n k θ) *
          (L.map fun q ↦ if q.2 then chiralVecMat n q.1 else chiralBarVecMat n q.1).prod *
          evenRealRepHom n (CliffordAlgebra.reverse
            (planeSpinRotation n k θ : CliffordAlgebra _))) := by
      simp only [mul_assoc]
      congr 1; congr 1
      rw [← mul_assoc (evenRealRepHom n _), evenSpinMatrixRep_reverse_mul, one_mul]
    rw [List.map_cons, List.prod_cons, hconj, planeSpinRotation_conj_chiral_single, ih,
      smul_mul_smul_comm, ← Complex.exp_add]
    congr 2
    rw [chiralListCharge_def, chiralListCharge_def, List.filter_cons, List.filter_cons]
    rcases p with ⟨l, b⟩
    by_cases hlk : l = k
    · cases b <;> simp [hlk] <;> ring
    · simp [hlk]

end Papers.arxiv_2212_11998
