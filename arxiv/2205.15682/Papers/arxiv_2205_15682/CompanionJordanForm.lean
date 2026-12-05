module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert Groenewald, Dawie Janse van
   Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron, "Solutions of the matrix equation
   $p(X)=A$, with polynomial function $p(\lambda)$ over field extensions of $\mathbb{Q}$",
   arXiv:2205.15682, https://arxiv.org/abs/2205.15682. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15682.CompanionJordan

import PaperLib.LinearAlgebra.End.Cyclic
import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.AdjoinRoot

/-!
# Global Companion-Jordan Canonical Form (Existence and Uniqueness)

This module formalizes Theorem 2.1 of
Groenewald, Janse van Rensburg, Ran, Theron, and van Straaten (`arXiv:2205.15682`):

- Definition of the block-diagonal companion-Jordan form `companionJordanForm` and its `Fin n`
  reindexing `companionJordanFormFin`, together with its characteristic polynomial formula
  `charpoly_companionJordanFormFin`.
- Proof of existence (`companionJordanForm_exists`) over any field of characteristic zero via
  primary decomposition (`Module.equiv_directSum_of_isTorsion`), `AdjoinRoot` power bases, the
  Hankel-Bezout transpose similarity (`rowCompanion_transpose_mul_hankelBezout`), and the
  single-block intertwiner (`rowCompanion_pow_mul_intertwiner`).
- Proof of uniqueness up to block permutation (`companionJordanForm_unique`) via kernel dimension
  counts of `(g(A))^s`.

## Main declarations

- `companionJordanForm`, `companionJordanFormFin`, `charpoly_companionJordanFormFin`:
  companion-Jordan canonical form matrix and its characteristic polynomial.
- `companionJordanForm_exists`, `companionJordanForm_unique`: Theorem 2.1.

## Source correspondence

- `main.tex`, Section 2 (, Theorem 2.1,
  , , lines 145--163 and 295--309):
  `companionJordanForm`, `companionJordanFormFin`, `companionJordanForm_exists`,
  `companionJordanForm_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15682

open Matrix Polynomial
open scoped DirectSum

section GlobalCanonicalForm

/-- The companion-Jordan canonical form block-diagonal matrix `C_1 ⊕ C_2 ⊕ ⋯ ⊕ C_r` indexed by
`Σ j : Fin r, Fin (d j * (g j).natDegree)` (Theorem 2.1, ). -/
def companionJordanForm {R : Type*} [CommRing R] {r : ℕ} (g : Fin r → R[X]) (d : Fin r → ℕ) :
    Matrix (Σ j : Fin r, Fin (d j * (g j).natDegree))
      (Σ j : Fin r, Fin (d j * (g j).natDegree)) R :=
  Matrix.blockDiagonal' fun j ↦ companionJordanBlockFin (g j) (d j)

/-- Definitional expansion of `companionJordanForm`. -/
theorem companionJordanForm_def {R : Type*} [CommRing R] {r : ℕ} (g : Fin r → R[X])
    (d : Fin r → ℕ) :
    companionJordanForm g d =
      Matrix.blockDiagonal' fun j ↦ companionJordanBlockFin (g j) (d j) := rfl

/-- The `n × n` companion-Jordan canonical form matrix `companionJordanFormFin g d hn` on
`Fin n × Fin n` when `∑ j : Fin r, d j * (g j).natDegree = n`. -/
def companionJordanFormFin {R : Type*} [CommRing R] {r n : ℕ} (g : Fin r → R[X]) (d : Fin r → ℕ)
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n) :
    Matrix (Fin n) (Fin n) R :=
  let e : (Σ j : Fin r, Fin (d j * (g j).natDegree)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hn)
  (companionJordanForm g d).reindex e e

/-- Definitional expansion of `companionJordanFormFin`. -/
theorem companionJordanFormFin_def {R : Type*} [CommRing R] {r n : ℕ} (g : Fin r → R[X])
    (d : Fin r → ℕ) (hn : ∑ j : Fin r, d j * (g j).natDegree = n) :
    companionJordanFormFin g d hn =
      (companionJordanForm g d).reindex (finSigmaFinEquiv.trans (finCongr hn))
        (finSigmaFinEquiv.trans (finCongr hn)) := rfl

/-- Characteristic polynomial of `companionJordanFormFin g d hn` when each `g j` is monic. -/
theorem charpoly_companionJordanFormFin {F : Type*} [Field F] [CharZero F] {r n : ℕ}
    {g : Fin r → F[X]} {d : Fin r → ℕ} (hg : ∀ j, (g j).Monic)
    (hirr : ∀ j, Irreducible (g j)) (hd : ∀ j, 1 ≤ d j)
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n) :
    (companionJordanFormFin g d hn).charpoly = ∏ j : Fin r, (g j) ^ (d j) := by
  rw [companionJordanFormFin, Matrix.charpoly_reindex, companionJordanForm_def]
  let B : ∀ j : Fin r, Matrix (Fin (d j * (g j).natDegree)) (Fin (d j * (g j).natDegree)) F :=
    fun j ↦ companionJordanBlockFin (g j) (d j)
  have hBT : (Matrix.blockDiagonal' B).charmatrix.BlockTriangular Sigma.fst := by
    rw [Matrix.charmatrix]
    exact (Matrix.blockTriangular_diagonal _).sub
      ((Matrix.blockTriangular_blockDiagonal' B).map Polynomial.C)
  rw [Matrix.charpoly, hBT.det_fintype]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let ej : Fin (d j * (g j).natDegree) ≃
      { x : Σ i : Fin r, Fin (d i * (g i).natDegree) // x.1 = j } :=
    { toFun := fun c ↦ ⟨⟨j, c⟩, rfl⟩
      invFun := fun x ↦ x.2 ▸ x.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, c⟩, h⟩ ↦ by cases h; rfl }
  have hsub_eq : ((Matrix.blockDiagonal' B).charmatrix.toSquareBlock Sigma.fst j).reindex
      ej.symm ej.symm = (B j).charmatrix := by
    ext c₁ c₂
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, ej, Matrix.charmatrix_apply,
      Matrix.blockDiagonal'_apply, Matrix.diagonal_apply]
  rw [← Matrix.det_reindex_self ej.symm, hsub_eq, ← Matrix.charpoly]
  have hunit := isUnit_companionJordanIntertwiner (hg j) (hirr j) (hd j)
  have hinter := rowCompanion_pow_mul_intertwiner (hg j) (hirr j) (hd j)
  rcases hunit with ⟨u, hu⟩
  have hsim : B j =
      (u⁻¹ : (Matrix _ _ F)ˣ).val *
        rowCompanion (d j * (g j).natDegree) ((g j) ^ (d j)) * u.val := by
    have h1 : (u⁻¹ : (Matrix _ _ F)ˣ).val *
        (rowCompanion (d j * (g j).natDegree) ((g j) ^ (d j)) * u.val) = B j := by
      rw [hu, hinter, ← hu, ← Matrix.mul_assoc, u.inv_mul, Matrix.one_mul]
    rw [← h1, Matrix.mul_assoc]
  rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, u.mul_inv, Matrix.one_mul,
    charpoly_rowCompanion ((hg j).pow (d j)) (by rw [Polynomial.natDegree_pow, mul_comm])]

private noncomputable def adjoinRootBasisFin {F : Type*} [Field F] {q : F[X]} (hq : q.Monic)
    {m : ℕ} (hm : q.natDegree = m) :
    Module.Basis (Fin m) F (AdjoinRoot q) :=
  (AdjoinRoot.powerBasis hq.ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim hq.ne_zero).trans hm))

private lemma toMatrix_mulLeft_root_adjoinRootBasisFin {F : Type*} [Field F] {q : F[X]}
    (hq : q.Monic) {m : ℕ} (hm : q.natDegree = m) :
    LinearMap.toMatrix (adjoinRootBasisFin hq hm) (adjoinRootBasisFin hq hm)
        (LinearMap.mulLeft F (AdjoinRoot.root q)) =
      (rowCompanion m q)ᵀ := by
  let b := adjoinRootBasisFin hq hm
  have hb_apply : ∀ c : Fin m, b c = (AdjoinRoot.root q) ^ c.val := by
    intro c
    simp only [b, adjoinRootBasisFin, Module.Basis.reindex_apply, finCongr_symm,
      finCongr_apply, Fin.val_cast, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  ext r c
  have hcol : LinearMap.toMatrix b b (LinearMap.mulLeft F (AdjoinRoot.root q)) *ᵥ Pi.single c 1 =
      (rowCompanion m q)ᵀ *ᵥ Pi.single c 1 := by
    have hmul_lhs : (LinearMap.toMatrix b b (LinearMap.mulLeft F (AdjoinRoot.root q)) *ᵥ
        Pi.single c 1) = b.repr (AdjoinRoot.root q * b c) := by
      have h1 := LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulLeft F (AdjoinRoot.root q)) (b c)
      rw [b.repr_self] at h1
      have hsingle : (⇑(Finsupp.single c (1 : F)) : Fin m → F) = Pi.single c 1 := by
        ext i; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [hsingle] at h1
      exact h1
    rw [hmul_lhs, hb_apply c, ← pow_succ']
    by_cases hlt : c.val + 1 < m
    · have hpow : (AdjoinRoot.root q) ^ (c.val + 1) = b ⟨c.val + 1, hlt⟩ :=
        (hb_apply ⟨c.val + 1, hlt⟩).symm
      rw [hpow, b.repr_self]
      ext i
      rw [mulVec, dotProduct, Finset.sum_eq_single c
        (fun c' _ hne ↦ by rw [Pi.single_eq_of_ne hne, mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
        Pi.single_eq_same, mul_one, Matrix.transpose_apply, rowCompanion_apply]
      by_cases hrc : c.val + 1 = i.val
      · have hr_eq : (⟨c.val + 1, hlt⟩ : Fin m) = i := Fin.ext hrc
        rw [hr_eq, Finsupp.single_eq_same, ite_eq_left hrc]
      · have hr_ne : i ≠ ⟨c.val + 1, hlt⟩ := fun h ↦ hrc (congr_arg Fin.val h).symm
        rw [Finsupp.single_eq_of_ne hr_ne, ite_eq_right hrc,
          ite_eq_right (by omega : ¬ c.val + 1 = m)]
    · have heq_m : c.val + 1 = m := by omega
      have hroot_eq : Polynomial.aeval (AdjoinRoot.root q) q = 0 :=
        (AdjoinRoot.aeval_eq (p := q)).trans AdjoinRoot.mk_self
      have hsum_raw : (AdjoinRoot.root q) ^ m +
          ∑ i : Fin m, q.coeff i.val • b i = 0 := by
        have h1 : Polynomial.aeval (AdjoinRoot.root q)
            (X ^ m + ∑ i ∈ Finset.range m, C (q.coeff i) * X ^ i) = 0 := by
          rw [← hm, ← hq.as_sum]
          exact hroot_eq
        rw [map_add, map_sum, Polynomial.aeval_X_pow, ← Fin.sum_univ_eq_sum_range] at h1
        convert h1 using 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hb_apply i]
      have hpow_m : (AdjoinRoot.root q) ^ m = -∑ i : Fin m, q.coeff i.val • b i :=
        eq_neg_of_add_eq_zero_left hsum_raw
      rw [heq_m, hpow_m, map_neg, map_sum]
      simp_rw [map_smul, b.repr_self]
      ext i
      have h_lhs : (-(∑ x : Fin m, q.coeff x.val • Finsupp.single x (1 : F))) i =
          -q.coeff i.val := by
        simp [Finsupp.single_apply]
      rw [h_lhs, mulVec, dotProduct,
        Finset.sum_eq_single c
          (fun c' _ hne ↦ by rw [Pi.single_eq_of_ne hne, mul_zero])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
        Pi.single_eq_same, mul_one, Matrix.transpose_apply, rowCompanion_apply,
        ite_eq_right (by omega : ¬ c.val + 1 = i.val), ite_eq_left heq_m]
  have hr := congr_fun hcol r
  simpa [Matrix.mulVec_single] using hr

/-- **Theorem 2.1 (Existence of the companion-Jordan form, ).**
For every matrix `A : Matrix (Fin n) (Fin n) F` over a field `F` of characteristic zero, there
exist `r : ℕ`, monic irreducible polynomials `g : Fin r → F[X]`, positive multiplicities
`d : Fin r → ℕ` with `∑ j, d j * (g j).natDegree = n`, and an invertible matrix
`T : Matrix (Fin n) (Fin n) F` such that `A = T⁻¹ * companionJordanFormFin g d hn * T` and
`A.charpoly = ∏ j, (g j) ^ (d j)`. -/
theorem companionJordanForm_exists {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    ∃ (r : ℕ) (g : Fin r → F[X]) (d : Fin r → ℕ)
      (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
      (T : Matrix (Fin n) (Fin n) F),
      (∀ j, (g j).Monic) ∧
      (∀ j, Irreducible (g j)) ∧
      (∀ j, 1 ≤ d j) ∧
      IsUnit T ∧
      A = T⁻¹ * companionJordanFormFin g d hn * T ∧
      A.charpoly = ∏ j : Fin r, (g j) ^ (d j) := by
  classical
  let M := Module.AEval' A.mulVecLin
  have hfin : Module.Finite F[X] M := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := Fin n → F)
    let emb : (Fin n → F) ↪ M :=
      { toFun := Module.AEval'.of A.mulVecLin
        inj' := (Module.AEval'.of A.mulVecLin).injective }
    have hfg : (⊤ : Submodule F[X] M).FG := by
      refine ⟨s.map emb, ?_⟩
      rw [Finset.coe_map, Submodule.eq_top_iff']
      intro x
      have hx : (Module.AEval'.of A.mulVecLin).symm x ∈ Submodule.span F (s : Set (Fin n → F)) := by
        rw [hs]; exact Submodule.mem_top
      have hx' : Module.AEval'.of A.mulVecLin ((Module.AEval'.of A.mulVecLin).symm x) ∈
          Submodule.span F[X] (emb '' (s : Set (Fin n → F))) := by
        generalize (Module.AEval'.of A.mulVecLin).symm x = y₀ at hx ⊢
        induction hx using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
        | zero => simp
        | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
        | smul a y _ hy =>
          have hsmul : (Module.AEval'.of A.mulVecLin) (a • y) =
              (C a : F[X]) • (Module.AEval'.of A.mulVecLin) y := by
            apply (Module.AEval'.of A.mulVecLin).symm.injective
            rw [LinearEquiv.symm_apply_apply, ← Module.AEval.of_aeval_smul,
              LinearEquiv.symm_apply_apply, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
            simp
          rw [hsmul]
          exact Submodule.smul_mem _ (C a) hy
      rwa [LinearEquiv.apply_symm_apply] at hx'
    have : Module.Finite F[X] ↥(⊤ : Submodule F[X] M) := Module.Finite.iff_fg.mpr hfg
    exact Module.Finite.equiv (Submodule.topEquiv (R := F[X]) (M := M))
  have htor : Module.IsTorsion F[X] M := by
    intro x
    refine ⟨⟨minpoly F A.mulVecLin, mem_nonZeroDivisors_of_ne_zero
      (minpoly.ne_zero (LinearMap.isIntegral _))⟩, ?_⟩
    apply (Module.AEval'.of A.mulVecLin).symm.injective
    have hx_eq : x = Module.AEval'.of A.mulVecLin ((Module.AEval'.of A.mulVecLin).symm x) :=
      (LinearEquiv.apply_symm_apply _ _).symm
    conv_lhs => rw [hx_eq]
    rw [Submonoid.smul_def, ← Module.AEval.of_aeval_smul, LinearEquiv.symm_apply_apply,
      minpoly.aeval]
    simp
  obtain ⟨ι, hfinι, p, hp_irr, e, ⟨e₁⟩⟩ := Module.equiv_directSum_of_isTorsion (R := F[X]) htor
  let ι' := {i : ι // e i ≠ 0}
  have hsub : ∀ i : ι, e i = 0 → Subsingleton (F[X] ⧸ (F[X] ∙ p i ^ e i)) := by
    intro i hi
    rw [hi, pow_zero, Ideal.submodule_span_eq, Ideal.span_singleton_one]
    exact Ideal.Quotient.subsingleton_iff.mpr rfl
  let e₂ : (⨁ i : ι, F[X] ⧸ (F[X] ∙ p i ^ e i)) ≃ₗ[F[X]]
      ⨁ j : ι', F[X] ⧸ (F[X] ∙ p j.1 ^ e j.1) :=
    { toFun := fun x ↦ DFinsupp.mk Finset.univ fun j ↦ x j.1
      invFun := fun y ↦ DFinsupp.mk Finset.univ fun i ↦
        if hi : e i = 0 then 0 else y ⟨i, hi⟩
      left_inv := fun x ↦ by
        ext i
        simp only [DFinsupp.mk_apply, Finset.mem_univ, ↓reduceDIte]
        by_cases hi : e i = 0
        · rw [dite_eq_left hi]; exact @Subsingleton.elim _ (hsub i hi) _ _
        · rw [dite_eq_right hi]
      right_inv := fun y ↦ by
        ext j
        simp only [DFinsupp.mk_apply, Finset.mem_univ, ↓reduceDIte, dite_eq_right j.2]
        change y ⟨j.1, j.2⟩ = y j
        rfl
      map_add' := fun x₁ x₂ ↦ by
        ext j
        simp [DFinsupp.mk_apply, DirectSum.add_apply]
      map_smul' := fun c x ↦ by
        ext j
        simp [DFinsupp.mk_apply, DirectSum.smul_apply] }
  let σ : Fin (Fintype.card ι') ≃ ι' := (Fintype.equivFin ι').symm
  let r := Fintype.card ι'
  let g : Fin r → F[X] := fun j ↦ C (p (σ j).1).leadingCoeff⁻¹ * p (σ j).1
  let d : Fin r → ℕ := fun j ↦ e (σ j).1
  have hg_eq : ∀ j, g j = p (σ j).1 * C (p (σ j).1).leadingCoeff⁻¹ := fun j ↦ mul_comm _ _
  have hg_monic : ∀ j, (g j).Monic := fun j ↦
    hg_eq j ▸ Polynomial.monic_mul_leadingCoeff_inv (hp_irr (σ j).1).ne_zero
  have hg_irr : ∀ j, Irreducible (g j) := by
    intro j
    have hu : IsUnit (C (p (σ j).1).leadingCoeff⁻¹ : F[X]) :=
      isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero
        (Polynomial.leadingCoeff_ne_zero.mpr (hp_irr (σ j).1).ne_zero)))
    exact (Associated.irreducible_iff ⟨hu.unit, mul_comm _ _⟩).mp (hp_irr (σ j).1)
  have hd_pos : ∀ j, 1 ≤ d j := fun j ↦ Nat.one_le_iff_ne_zero.mpr (σ j).2
  have hideal_eq : ∀ j : Fin r, (F[X] ∙ p (σ j).1 ^ e (σ j).1) = Ideal.span {g j ^ d j} := by
    intro j
    have hu : IsUnit (C (p (σ j).1).leadingCoeff⁻¹ : F[X]) :=
      isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero
        (Polynomial.leadingCoeff_ne_zero.mpr (hp_irr (σ j).1).ne_zero)))
    have hassoc : Associated (p (σ j).1 ^ d j) (g j ^ d j) := by
      refine ⟨hu.unit ^ d j, ?_⟩
      dsimp [g]
      rw [mul_pow, mul_comm]
    rw [Ideal.submodule_span_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr hassoc
  let φ_quot : ∀ j : Fin r,
      AdjoinRoot (g j ^ d j) ≃ₗ[F] (F[X] ⧸ (F[X] ∙ p (σ j).1 ^ e (σ j).1)) := fun j ↦
    (Submodule.quotEquivOfEq (Ideal.span {g j ^ d j}) (F[X] ∙ p (σ j).1 ^ e (σ j).1)
      (hideal_eq j).symm).restrictScalars F
  have hφ_X : ∀ (j : Fin r) (z : AdjoinRoot (g j ^ d j)),
      φ_quot j (AdjoinRoot.root (g j ^ d j) * z) = (X : F[X]) • φ_quot j z := by
    intro j z
    induction z using AdjoinRoot.induction_on with
    | ih q =>
      change Submodule.Quotient.mk (X * q) = (X : F[X]) • Submodule.Quotient.mk q
      rfl
  let e₃ : (⨁ k : ι', F[X] ⧸ (F[X] ∙ p k.1 ^ e k.1)) ≃ₗ[F]
      ⨁ j : Fin r, AdjoinRoot (g j ^ d j) :=
    { toFun := fun y ↦ DFinsupp.mk Finset.univ fun j ↦ (φ_quot j).symm (y (σ j))
      invFun := fun z ↦ DFinsupp.mk Finset.univ fun k ↦
        cast (congr_arg (fun u : ι' ↦ F[X] ⧸ (F[X] ∙ p u.1 ^ e u.1)) (σ.apply_symm_apply k.1))
          (φ_quot (σ.symm k.1) (z (σ.symm k.1)))
      left_inv := fun y ↦ by
        ext k
        simp only [DFinsupp.mk_apply, Finset.mem_univ, ↓reduceDIte]
        have h : σ (σ.symm k) = k := σ.apply_symm_apply k
        rw [cast_eq_iff_heq]
        have heq1 : (φ_quot (σ.symm k)) ((φ_quot (σ.symm k)).symm (y (σ (σ.symm k)))) =
            y (σ (σ.symm k)) := (φ_quot (σ.symm k)).apply_symm_apply _
        rw [heq1, h]
      right_inv := fun z ↦ by
        ext j
        simp only [DFinsupp.mk_apply, Finset.mem_univ, ↓reduceDIte]
        apply (φ_quot j).injective
        rw [LinearEquiv.apply_symm_apply]
        have h : σ.symm (σ j) = j := σ.symm_apply_apply j
        rw [cast_eq_iff_heq]
        revert h
        generalize σ.symm (σ j) = j'
        rintro rfl
        rfl
      map_add' := fun y₁ y₂ ↦ by
        ext j
        simp [DFinsupp.mk_apply, DirectSum.add_apply]
      map_smul' := fun c y ↦ by
        ext j
        simp [DFinsupp.mk_apply, DirectSum.smul_apply] }
  let e_sum : M ≃ₗ[F] ⨁ j : Fin r, AdjoinRoot (g j ^ d j) :=
    (e₁.restrictScalars F).trans ((e₂.restrictScalars F).trans e₃)
  let b_block : ∀ j : Fin r,
      Module.Basis (Fin (d j * (g j).natDegree)) F (AdjoinRoot (g j ^ d j)) :=
    fun j ↦ adjoinRootBasisFin ((hg_monic j).pow (d j))
      (by rw [Polynomial.natDegree_pow, mul_comm])
  let b_total : Module.Basis (Σ j : Fin r, Fin (d j * (g j).natDegree)) F
      (⨁ j : Fin r, AdjoinRoot (g j ^ d j)) :=
    Module.Basis.ofRepr
      ((DFinsupp.mapRange.linearEquiv fun j ↦ (b_block j).repr).trans
        (sigmaFinsuppLequivDFinsupp F).symm)
  have hn : ∑ j : Fin r, d j * (g j).natDegree = n := by
    have hcard_eq := Module.finrank_eq_card_basis b_total
    rw [Fintype.card_sigma] at hcard_eq
    simp only [Fintype.card_fin] at hcard_eq
    have hfr1 : Module.finrank F M = n := by
      have he0 : M ≃ₗ[F] (Fin n → F) := (Module.AEval'.of A.mulVecLin).symm
      rw [he0.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    rw [← e_sum.finrank_eq, hfr1] at hcard_eq
    exact hcard_eq.symm
  let idxEquiv : (Σ j : Fin r, Fin (d j * (g j).natDegree)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hn)
  let bFin : Module.Basis (Fin n) F (Fin n → F) :=
    (b_total.reindex idxEquiv).map (e_sum.symm.trans (Module.AEval'.of A.mulVecLin).symm)
  let bStd := Pi.basisFun F (Fin n)
  let T : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix bFin bStd LinearMap.id
  let Tinv : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix bStd bFin LinearMap.id
  have hT_unit : IsUnit T :=
    ⟨⟨T, Tinv,
      by rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id],
      by rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]⟩, rfl⟩
  have hb_total_apply : ∀ (j : Fin r) (c : Fin (d j * (g j).natDegree)),
      b_total ⟨j, c⟩ = DirectSum.lof F _ _ j (b_block j c) := by
    intro j c
    apply b_total.repr.injective
    ext ⟨j', c'⟩
    rw [b_total.repr_self]
    change (Finsupp.single (⟨j, c⟩ : Σ j : Fin r, Fin (d j * (g j).natDegree)) (1 : F)) ⟨j', c'⟩ =
      ((DFinsupp.mapRange.linearEquiv fun j ↦ (b_block j).repr)
        (DirectSum.lof F _ _ j (b_block j c))) j' c'
    simp only [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_apply,
      Finsupp.single_apply, DirectSum.lof_eq_of]
    by_cases hj : j = j'
    · subst hj
      simp only [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hc : c = c'
      · subst hc; simp
      · have hne : (⟨j, c⟩ : Σ j : Fin r, Fin (d j * (g j).natDegree)) ≠ ⟨j, c'⟩ :=
          fun h ↦ hc (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        simp [hc, hne]
    · have hne : (⟨j, c⟩ : Σ j : Fin r, Fin (d j * (g j).natDegree)) ≠ ⟨j', c'⟩ :=
        fun h ↦ hj (Sigma.mk.inj_iff.mp h).1
      rw [ite_eq_right hne, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), map_zero,
        Finsupp.coe_zero, Pi.zero_apply]
  have hA_toMat : LinearMap.toMatrix bFin bFin A.mulVecLin =
      (Matrix.blockDiagonal' fun j : Fin r ↦
        (rowCompanion (d j * (g j).natDegree) ((g j) ^ (d j)))ᵀ).reindex idxEquiv idxEquiv := by
    ext idx₁ idx₂
    obtain ⟨⟨j₁, c₁⟩, rfl⟩ := idxEquiv.surjective idx₁
    obtain ⟨⟨j₂, c₂⟩, rfl⟩ := idxEquiv.surjective idx₂
    simp only [bFin, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal'_apply, hb_total_apply, LinearEquiv.trans_apply]
    have hact : A.mulVecLin ((Module.AEval'.of A.mulVecLin).symm
        (e_sum.symm (DirectSum.lof F _ _ j₂ (b_block j₂ c₂)))) =
        (Module.AEval'.of A.mulVecLin).symm
          (e_sum.symm (DirectSum.lof F _ _ j₂
            (AdjoinRoot.root (g j₂ ^ d j₂) * b_block j₂ c₂))) := by
      apply (Module.AEval'.of A.mulVecLin).injective
      rw [(Module.AEval'.of A.mulVecLin).apply_symm_apply]
      have hX_act : (X : F[X]) • (Module.AEval'.of A.mulVecLin)
          ((Module.AEval'.of A.mulVecLin).symm
            (e_sum.symm (DirectSum.lof F _ _ j₂ (b_block j₂ c₂)))) =
          (Module.AEval'.of A.mulVecLin) (A.mulVecLin ((Module.AEval'.of A.mulVecLin).symm
            (e_sum.symm (DirectSum.lof F _ _ j₂ (b_block j₂ c₂))))) := by
        apply (Module.AEval'.of A.mulVecLin).symm.injective
        rw [← Module.AEval.of_aeval_smul, LinearEquiv.symm_apply_apply, Polynomial.aeval_X,
          (Module.AEval'.of A.mulVecLin).symm_apply_apply]
        rfl
      rw [(Module.AEval'.of A.mulVecLin).apply_symm_apply] at hX_act
      rw [← hX_act]
      let z₀ : ⨁ j : Fin r, AdjoinRoot (g j ^ d j) := DirectSum.lof F _ _ j₂ (b_block j₂ c₂)
      have hcomm_X :
          e_sum.symm (DirectSum.lof F _ _ j₂ (AdjoinRoot.root (g j₂ ^ d j₂) * b_block j₂ c₂)) =
            (X : F[X]) • e_sum.symm z₀ := by
        apply e_sum.injective
        rw [LinearEquiv.apply_symm_apply]
        have he_expand : ∀ m : M, e_sum m = e₃ (e₂ (e₁ m)) := fun _ ↦ rfl
        have he_symm_expand : ∀ z : ⨁ j : Fin r, AdjoinRoot (g j ^ d j),
            e_sum.symm z = e₁.symm (e₂.symm (e₃.symm z)) := fun _ ↦ rfl
        rw [he_expand, he_symm_expand, map_smul, e₁.apply_symm_apply, map_smul,
          e₂.apply_symm_apply]
        ext j
        have he3_j : ∀ v : ⨁ k : ι', F[X] ⧸ (F[X] ∙ p k.1 ^ e k.1),
            (e₃ v) j = (φ_quot j).symm (v (σ j)) := by
          intro v; simp [e₃, DFinsupp.mk_apply]
        rw [he3_j, DFinsupp.smul_apply]
        have hv_sig : (e₃.symm z₀) (σ j) = φ_quot j (z₀ j) := by
          have h := congr_arg (fun w ↦ w j) (e₃.apply_symm_apply z₀)
          rw [he3_j] at h
          exact (φ_quot j).symm.injective (h.trans ((φ_quot j).symm_apply_apply (z₀ j)).symm)
        rw [hv_sig]
        apply (φ_quot j).injective
        simp only [DirectSum.lof_eq_of]
        by_cases hj : j = j₂
        · subst hj
          simp only [z₀, DirectSum.lof_eq_of, DirectSum.of_eq_same]
          rw [LinearEquiv.apply_symm_apply, hφ_X]
        · simp [z₀, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]
      exact hcomm_X.symm
    rw [hact]
    have hrepr :
        ((b_total.reindex idxEquiv).map
            (e_sum.symm.trans (Module.AEval'.of A.mulVecLin).symm)).repr
          ((Module.AEval'.of A.mulVecLin).symm
            (e_sum.symm (DirectSum.lof F _ _ j₂
              (AdjoinRoot.root (g j₂ ^ d j₂) * b_block j₂ c₂))))
          (idxEquiv ⟨j₁, c₁⟩) =
        b_total.repr (DirectSum.lof F _ _ j₂ (AdjoinRoot.root (g j₂ ^ d j₂) * b_block j₂ c₂))
          ⟨j₁, c₁⟩ := by
      simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
        LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, e_sum.apply_symm_apply,
        Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    rw [hrepr]
    change ((DFinsupp.mapRange.linearEquiv fun j ↦ (b_block j).repr)
      (DirectSum.lof F _ _ j₂ (AdjoinRoot.root (g j₂ ^ d j₂) * b_block j₂ c₂))) j₁ c₁ = _
    simp only [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_apply, DirectSum.lof_eq_of]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [DirectSum.of_eq_same, ↓reduceDIte, cast_eq]
      have hmat := congr_fun₂ (toMatrix_mulLeft_root_adjoinRootBasisFin ((hg_monic j₁).pow (d j₁))
        (by rw [Polynomial.natDegree_pow, mul_comm])) c₁ c₂
      rw [← hmat]
      simp [b_block, LinearMap.toMatrix_apply]
    · simp [DirectSum.of_eq_of_ne, hj]
  let P_block : ∀ j : Fin r, Matrix (Fin (d j * (g j).natDegree))
      (Fin (d j * (g j).natDegree)) F := fun j ↦
    hankelBezoutMat (d j * (g j).natDegree) ((g j) ^ (d j)) * companionJordanIntertwiner (g j) (d j)
  have hP_unit : ∀ j : Fin r, IsUnit (P_block j) := fun j ↦
    (isUnit_hankelBezoutMat ((hg_monic j).pow (d j))
      (by rw [Polynomial.natDegree_pow, mul_comm])).mul
      (isUnit_companionJordanIntertwiner (hg_monic j) (hg_irr j) (hd_pos j))
  have hP_inter : ∀ j : Fin r,
      (rowCompanion (d j * (g j).natDegree) ((g j) ^ (d j)))ᵀ * P_block j =
        P_block j * companionJordanBlockFin (g j) (d j) := by
    intro j
    dsimp [P_block]
    rw [← Matrix.mul_assoc,
      rowCompanion_transpose_mul_hankelBezout ((hg_monic j).pow (d j))
        (by rw [Polynomial.natDegree_pow, mul_comm]),
      Matrix.mul_assoc, rowCompanion_pow_mul_intertwiner (hg_monic j) (hg_irr j) (hd_pos j),
      ← Matrix.mul_assoc]
  let P_tot : Matrix (Fin n) (Fin n) F :=
    (Matrix.blockDiagonal' P_block).reindex idxEquiv idxEquiv
  have hP_tot_unit : IsUnit P_tot := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_reindex_self,
      (Matrix.blockTriangular_blockDiagonal' P_block).det_fintype]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    let ej : Fin (d j * (g j).natDegree) ≃
        { x : Σ i : Fin r, Fin (d i * (g i).natDegree) // x.1 = j } :=
      { toFun := fun c ↦ ⟨⟨j, c⟩, rfl⟩
        invFun := fun x ↦ x.2 ▸ x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨i, c⟩, h⟩ ↦ by cases h; rfl }
    have hsub_eq : ((Matrix.blockDiagonal' P_block).toSquareBlock Sigma.fst j).reindex
        ej.symm ej.symm = P_block j := by
      ext c₁ c₂
      simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, ej, Matrix.blockDiagonal'_apply]
    rw [← Matrix.det_reindex_self ej.symm, hsub_eq]
    exact ((Matrix.isUnit_iff_isUnit_det (A := P_block j)).mp (hP_unit j)).ne_zero
  obtain ⟨uP, huP⟩ := hP_tot_unit
  let T_step : Matrix (Fin n) (Fin n) F := T * P_tot
  have hT_step_unit : IsUnit T_step := hT_unit.mul ⟨uP, huP⟩
  have hconj_A : A * T_step = T_step * companionJordanFormFin g d hn := by
    have hA_std : A = LinearMap.toMatrix bStd bStd A.mulVecLin := by
      ext i j; simp [bStd]
    have hA_T : A * T = T * LinearMap.toMatrix bFin bFin A.mulVecLin := by
      conv_lhs => rw [hA_std]
      dsimp [T]
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp,
        LinearMap.comp_id, LinearMap.id_comp]
    have hP_diag : LinearMap.toMatrix bFin bFin A.mulVecLin * P_tot =
        P_tot * companionJordanFormFin g d hn := by
      have hform_eq : companionJordanFormFin g d hn =
          (Matrix.blockDiagonal' fun j : Fin r ↦
            companionJordanBlockFin (g j) (d j)).reindex idxEquiv idxEquiv := rfl
      have hbd_mul : ∀ (M₁ M₂ : ∀ j : Fin r,
          Matrix (Fin (d j * (g j).natDegree)) (Fin (d j * (g j).natDegree)) F),
          (Matrix.blockDiagonal' M₁).reindex idxEquiv idxEquiv *
            (Matrix.blockDiagonal' M₂).reindex idxEquiv idxEquiv =
          (Matrix.blockDiagonal' fun j ↦ M₁ j * M₂ j).reindex idxEquiv idxEquiv := by
        intro M₁ M₂
        simp only [Matrix.reindex_apply]
        refine (Matrix.submatrix_mul_equiv (Matrix.blockDiagonal' M₁) (Matrix.blockDiagonal' M₂)
          idxEquiv.symm idxEquiv.symm idxEquiv.symm).trans ?_
        congr 1
        ext ⟨j₁, c₁⟩ ⟨j₂, c₂⟩
        simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma]
        by_cases hj : j₁ = j₂
        · subst hj
          rw [Finset.sum_eq_single j₁]
          · simp
          · intro j' _ hne
            refine Finset.sum_eq_zero fun c' _ ↦ ?_
            simp [Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hj, ↓reduceDIte]
          apply Finset.sum_eq_zero
          intro j' _
          apply Finset.sum_eq_zero
          intro c' _
          by_cases hj' : j' = j₁
          · subst hj'; simp [hj]
          · simp [Ne.symm hj']
      rw [hA_toMat, hform_eq]
      change (Matrix.blockDiagonal' fun j : Fin r ↦
            (rowCompanion (d j * (g j).natDegree) ((g j) ^ (d j)))ᵀ).reindex idxEquiv idxEquiv *
          (Matrix.blockDiagonal' P_block).reindex idxEquiv idxEquiv =
        (Matrix.blockDiagonal' P_block).reindex idxEquiv idxEquiv *
          (Matrix.blockDiagonal' fun j : Fin r ↦
            companionJordanBlockFin (g j) (d j)).reindex idxEquiv idxEquiv
      rw [hbd_mul, hbd_mul]
      congr 2
      ext j i₁ i₂
      exact congr_fun₂ (hP_inter j) i₁ i₂
    dsimp [T_step]
    rw [← Matrix.mul_assoc, hA_T, Matrix.mul_assoc, hP_diag, ← Matrix.mul_assoc]
  rcases hT_step_unit with ⟨uS, huS⟩
  let uT : (Matrix (Fin n) (Fin n) F)ˣ := uS⁻¹
  let T_final : Matrix (Fin n) (Fin n) F := uT.val
  have hT_final_inv : T_final⁻¹ = T_step :=
    Matrix.inv_eq_left_inv (by
      dsimp [T_final, uT]
      rw [← huS]
      exact uS.mul_inv)
  have hA_eq : A = T_final⁻¹ * companionJordanFormFin g d hn * T_final := by
    rw [hT_final_inv, ← hconj_A, Matrix.mul_assoc]
    dsimp [T_final, uT]
    rw [← huS, uS.mul_inv, Matrix.mul_one]
  have hcp_A : A.charpoly = ∏ j : Fin r, (g j) ^ (d j) := by
    rw [hA_eq, hT_final_inv, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    dsimp [T_final, uT]
    rw [← huS, uS.inv_mul, Matrix.one_mul,
      charpoly_companionJordanFormFin hg_monic hg_irr hd_pos hn]
  exact ⟨r, g, d, hn, T_final, hg_monic, hg_irr, hd_pos, ⟨uT, rfl⟩, hA_eq, hcp_A⟩

private lemma finrank_ker_mulLeft_adjoinRoot_pow {F : Type*} [Field F] {f : F[X]}
    (hf_monic : f.Monic) (hf_irr : Irreducible f) {d s : ℕ} (hsd : s ≤ d) :
    Module.finrank F (LinearMap.ker
      (LinearMap.mulLeft F (AdjoinRoot.mk (f ^ d) (f ^ s)))) = f.natDegree * s := by
  let b := adjoinRootBasisFin (hf_monic.pow d) (by rw [Polynomial.natDegree_pow, mul_comm])
  have hdim_d : Module.finrank F (AdjoinRoot (f ^ d)) = d * f.natDegree := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin, mul_comm]
  by_cases hsd_eq : d ≤ s
  · have hds : s = d := Nat.le_antisymm hsd hsd_eq
    subst hds
    have hmul0 : LinearMap.mulLeft F (AdjoinRoot.mk (f ^ s) (f ^ s)) = 0 := by
      ext z; simp [AdjoinRoot.mk_self]
    rw [hmul0, LinearMap.ker_zero, finrank_top, hdim_d, mul_comm]
  · let bs := adjoinRootBasisFin (hf_monic.pow s) (by rw [Polynomial.natDegree_pow, mul_comm])
    have hdim_s : Module.finrank F (AdjoinRoot (f ^ s)) = s * f.natDegree := by
      rw [Module.finrank_eq_card_basis bs, Fintype.card_fin, mul_comm]
    have hfd_eq : f ^ d = f ^ (d - s) * f ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsd]
    let g₀ : F[X] →ₗ[F] LinearMap.ker
        (LinearMap.mulLeft F (AdjoinRoot.mk (f ^ d) (f ^ s))) :=
      { toFun := fun q ↦
          ⟨AdjoinRoot.mk (f ^ d) (f ^ (d - s) * q), by
            rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← map_mul, ← mul_assoc,
              mul_comm (f ^ s), ← hfd_eq, AdjoinRoot.mk_eq_zero.mpr (dvd_mul_right _ _)]⟩
        map_add' := fun q₁ q₂ ↦ Subtype.ext (by simp [mul_add, map_add])
        map_smul' := fun c q ↦ Subtype.ext (by
          change AdjoinRoot.mk (f ^ d) (f ^ (d - s) * (c • q)) =
            c • AdjoinRoot.mk (f ^ d) (f ^ (d - s) * q)
          rw [mul_smul_comm, Algebra.smul_def, Algebra.smul_def, map_mul]
          rfl) }
    let φ : AdjoinRoot (f ^ s) →ₗ[F] LinearMap.ker
        (LinearMap.mulLeft F (AdjoinRoot.mk (f ^ d) (f ^ s))) :=
      Submodule.liftQ ((Ideal.span {f ^ s}).restrictScalars F) g₀ (fun q hq ↦ by
        rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hq
        rcases hq with ⟨r, rfl⟩
        apply Subtype.ext
        change AdjoinRoot.mk (f ^ d) (f ^ (d - s) * (f ^ s * r)) = 0
        rw [← mul_assoc, ← hfd_eq]
        exact AdjoinRoot.mk_eq_zero.mpr (dvd_mul_right _ _))
    have hφ_mk : ∀ q : F[X],
        (φ (AdjoinRoot.mk (f ^ s) q) : AdjoinRoot (f ^ d)) =
          AdjoinRoot.mk (f ^ d) (f ^ (d - s) * q) :=
      fun _ ↦ rfl
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro z₁ z₂ heq
        obtain ⟨q₁, rfl⟩ := AdjoinRoot.mk_surjective z₁
        obtain ⟨q₂, rfl⟩ := AdjoinRoot.mk_surjective z₂
        have h1 := congr_arg Subtype.val heq
        rw [hφ_mk, hφ_mk, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero, ← mul_sub, hfd_eq] at h1
        have hdvd : f ^ s ∣ q₁ - q₂ :=
          (mul_dvd_mul_iff_left (pow_ne_zero (d - s) hf_irr.ne_zero)).mp h1
        rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
        exact hdvd
      · rintro ⟨w, hw⟩
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
        rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← map_mul, AdjoinRoot.mk_eq_zero,
          hfd_eq, mul_comm (f ^ (d - s))] at hw
        obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_left (pow_ne_zero s hf_irr.ne_zero)).mp hw
        refine ⟨AdjoinRoot.mk (f ^ s) q, Subtype.ext ?_⟩
        rw [hφ_mk, ← hq]
    have heq_lin : AdjoinRoot (f ^ s) ≃ₗ[F]
        LinearMap.ker (LinearMap.mulLeft F (AdjoinRoot.mk (f ^ d) (f ^ s))) :=
      LinearEquiv.ofBijective φ hφ_bij
    rw [← heq_lin.finrank_eq, hdim_s, mul_comm]

/-- **Theorem 2.1 (Uniqueness up to block permutation, ).**
If `A` is similar to two companion-Jordan forms `companionJordanFormFin g₁ d₁ hn₁` and
`companionJordanFormFin g₂ d₂ hn₂` with monic irreducible `g₁ j`, `g₂ j` and `1 ≤ d₁ j`, `1 ≤ d₂ j`,
then there is a permutation `σ : Fin r₁ ≃ Fin r₂` such that `g₂ (σ j) = g₁ j` and
`d₂ (σ j) = d₁ j` for all `j`. -/
theorem companionJordanForm_unique {F : Type*} [Field F] [CharZero F] {n r₁ r₂ : ℕ}
    {A T₁ T₂ : Matrix (Fin n) (Fin n) F}
    {g₁ : Fin r₁ → F[X]} {d₁ : Fin r₁ → ℕ}
    {g₂ : Fin r₂ → F[X]} {d₂ : Fin r₂ → ℕ}
    (hg₁ : ∀ j, (g₁ j).Monic) (hirr₁ : ∀ j, Irreducible (g₁ j)) (hd₁ : ∀ j, 1 ≤ d₁ j)
    (hn₁ : ∑ j : Fin r₁, d₁ j * (g₁ j).natDegree = n)
    (hg₂ : ∀ j, (g₂ j).Monic) (hirr₂ : ∀ j, Irreducible (g₂ j)) (hd₂ : ∀ j, 1 ≤ d₂ j)
    (hn₂ : ∑ j : Fin r₂, d₂ j * (g₂ j).natDegree = n)
    (hT₁ : IsUnit T₁) (hT₂ : IsUnit T₂)
    (hA₁ : A = T₁⁻¹ * companionJordanFormFin g₁ d₁ hn₁ * T₁)
    (hA₂ : A = T₂⁻¹ * companionJordanFormFin g₂ d₂ hn₂ * T₂) :
    ∃ σ : Fin r₁ ≃ Fin r₂, ∀ j : Fin r₁, g₂ (σ j) = g₁ j ∧ d₂ (σ j) = d₁ j := by
  classical
  have hker_block : ∀ (g : F[X]) (hg : g.Monic) (hirr : Irreducible g) (d : ℕ) (hd : 1 ≤ d)
      (f : F[X]) (hf_monic : f.Monic) (hf_irr : Irreducible f) (s : ℕ),
      Module.finrank F (LinearMap.ker
        (aeval (companionJordanBlockFin g d) (f ^ s)).mulVecLin) =
        if f = g then g.natDegree * min s d else 0 := by
    intro g hg hirr d hd f hf_monic hf_irr s
    let m := d * g.natDegree
    have hdeg_gd : (g ^ d).natDegree = m := by dsimp [m]; rw [Polynomial.natDegree_pow, mul_comm]
    have hunit := isUnit_companionJordanIntertwiner hg hirr hd
    have hinter := rowCompanion_pow_mul_intertwiner hg hirr hd
    rcases hunit with ⟨u, hu⟩
    have hsim : companionJordanBlockFin g d =
        (u⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * rowCompanion m (g ^ d) * u.val := by
      have h1 : (u⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val *
          (rowCompanion m (g ^ d) * u.val) = companionJordanBlockFin g d := by
        rw [hu, hinter, ← hu, ← Matrix.mul_assoc, u.inv_mul, Matrix.one_mul]
      rw [← h1, Matrix.mul_assoc]
    have haeval_conj : ∀ (P : (Matrix (Fin m) (Fin m) F)ˣ) (M : Matrix (Fin m) (Fin m) F)
        (p : F[X]),
        aeval ((P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * M * P.val) p =
          (P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * aeval M p * P.val := by
      intro P M p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, hp, hq, map_add, Matrix.mul_add, Matrix.add_mul]
      | monomial k c =>
        have hpow : ∀ r : ℕ, ((P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * M * P.val) ^ r =
            (P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * M ^ r * P.val := by
          intro r; induction r with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ, ihr]
            calc (P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * M ^ r * P.val *
                  ((P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * M * P.val)
                = (P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * M ^ r *
                    (P.val * (P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val) * M * P.val := by
                    simp [Matrix.mul_assoc]
              _ = (P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * (M ^ r * M) * P.val := by
                    rw [P.mul_inv]; simp [Matrix.mul_assoc]
              _ = (P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * M ^ (r + 1) * P.val := by
                    rw [← pow_succ]
        simp only [aeval_monomial, hpow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul]
    have hker_conj : ∀ (P : (Matrix (Fin m) (Fin m) F)ˣ) (M : Matrix (Fin m) (Fin m) F),
        Module.finrank F
            (LinearMap.ker ((P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * M * P.val).mulVecLin) =
          Module.finrank F (LinearMap.ker M.mulVecLin) := by
      intro P M
      refine LinearEquiv.finrank_eq
        { toFun := fun ⟨v, hv⟩ ↦ ⟨P.val *ᵥ v, ?_⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨(P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val *ᵥ w, ?_⟩
          left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
          right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
          map_add' := fun ⟨v₁, _⟩ ⟨v₂, _⟩ ↦ Subtype.ext (Matrix.mulVec_add P.val v₁ v₂)
          map_smul' := fun c ⟨v, _⟩ ↦ Subtype.ext (Matrix.mulVec_smul P.val c v) }
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
        have hv' := congr_arg (P.val *ᵥ ·) hv
        rw [Matrix.mulVec_mulVec, P.mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at hv'
        exact hv'
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec w P.val (P⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val,
          P.mul_inv, Matrix.one_mulVec, hw, Matrix.mulVec_zero]
    have hH_unit := isUnit_hankelBezoutMat (hg.pow d) hdeg_gd
    have hH_inter := rowCompanion_transpose_mul_hankelBezout (hg.pow d) hdeg_gd
    rcases hH_unit with ⟨uH, huH⟩
    have hsimT : rowCompanion m (g ^ d) =
        (uH⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val * (rowCompanion m (g ^ d))ᵀ * uH.val := by
      have h1 : (uH⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).val *
          ((rowCompanion m (g ^ d))ᵀ * uH.val) = rowCompanion m (g ^ d) := by
        rw [huH, hH_inter, ← huH, ← Matrix.mul_assoc, uH.inv_mul, Matrix.one_mul]
      conv_lhs => rw [← h1]
      rw [Matrix.mul_assoc]
    let b := adjoinRootBasisFin (hg.pow d) hdeg_gd
    have hmat_root := toMatrix_mulLeft_root_adjoinRootBasisFin (hg.pow d) hdeg_gd
    have hroot_vec : ∀ z : AdjoinRoot (g ^ d),
        b.equivFun (AdjoinRoot.root (g ^ d) * z) =
          (rowCompanion m (g ^ d))ᵀ *ᵥ b.equivFun z := by
      intro z
      rw [← hmat_root]
      dsimp only [b, Module.Basis.equivFun_apply]
      ext i
      have h1 := LinearMap.toMatrix_mulVec_repr
        (adjoinRootBasisFin (hg.pow d) hdeg_gd) (adjoinRootBasisFin (hg.pow d) hdeg_gd)
        (LinearMap.mulLeft F (AdjoinRoot.root (g ^ d))) z
      exact (congr_fun h1 i).symm
    have haeval_vec : ∀ (p : F[X]) (z : AdjoinRoot (g ^ d)),
        b.equivFun (AdjoinRoot.mk (g ^ d) p * z) =
          aeval ((rowCompanion m (g ^ d))ᵀ) p *ᵥ b.equivFun z := by
      intro p
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        intro z
        rw [map_add, add_mul, map_add, hp, hq, map_add, Matrix.add_mulVec]
      | monomial k c =>
        have hpow_vec : ∀ (r : ℕ) (z : AdjoinRoot (g ^ d)),
            b.equivFun ((AdjoinRoot.root (g ^ d)) ^ r * z) =
              ((rowCompanion m (g ^ d))ᵀ) ^ r *ᵥ b.equivFun z := by
          intro r; induction r with
          | zero => intro z; simp
          | succ r ihr =>
            intro z
            rw [pow_succ', mul_assoc, hroot_vec, ihr, Matrix.mulVec_mulVec, ← pow_succ']
        intro z
        rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, map_smul, hpow_vec,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
    have hker_eq : Module.finrank F (LinearMap.ker
        (aeval (companionJordanBlockFin g d) (f ^ s)).mulVecLin) =
        Module.finrank F (LinearMap.ker
          (LinearMap.mulLeft F (AdjoinRoot.mk (g ^ d) (f ^ s)))) := by
      have h1 : Module.finrank F (LinearMap.ker
          (aeval (companionJordanBlockFin g d) (f ^ s)).mulVecLin) =
          Module.finrank F (LinearMap.ker (aeval (rowCompanion m (g ^ d)) (f ^ s)).mulVecLin) := by
        rw [hsim, haeval_conj]
        exact hker_conj u (aeval (rowCompanion m (g ^ d)) (f ^ s))
      have h2 : Module.finrank F
          (LinearMap.ker (aeval (rowCompanion m (g ^ d)) (f ^ s)).mulVecLin) =
          Module.finrank F
            (LinearMap.ker (aeval (rowCompanion m (g ^ d))ᵀ (f ^ s)).mulVecLin) := by
        conv_lhs => rw [hsimT, haeval_conj]
        exact hker_conj uH (aeval (rowCompanion m (g ^ d))ᵀ (f ^ s))
      rw [h1, h2]
      refine LinearEquiv.finrank_eq
        { toFun := fun ⟨v, hv⟩ ↦ ⟨b.equivFun.symm v, ?_⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨b.equivFun z, ?_⟩
          left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (b.equivFun.apply_symm_apply v)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (b.equivFun.symm_apply_apply z)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
        rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]
        apply b.equivFun.injective
        rw [map_zero, haeval_vec, b.equivFun.apply_symm_apply]
        exact hv
      · rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hz
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← haeval_vec, hz, map_zero]
    rw [hker_eq]
    by_cases hfg : f = g
    · subst hfg
      rw [ite_eq_left rfl]
      by_cases hsd : s ≤ d
      · rw [Nat.min_eq_left hsd]
        exact finrank_ker_mulLeft_adjoinRoot_pow hf_monic hf_irr hsd
      · have hds : d ≤ s := Nat.le_of_not_ge hsd
        rw [Nat.min_eq_right hds]
        have heq_zero : AdjoinRoot.mk (f ^ d) (f ^ s) = AdjoinRoot.mk (f ^ d) (f ^ d) := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hds
          rw [pow_add, map_mul, AdjoinRoot.mk_self, zero_mul]
        rw [heq_zero]
        exact finrank_ker_mulLeft_adjoinRoot_pow hf_monic hf_irr le_rfl
    · rw [ite_eq_right hfg]
      have hcop : IsCoprime (f ^ s) (g ^ d) := by
        have hcop1 : IsCoprime f g :=
          hf_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ hfg
            (Polynomial.eq_of_monic_of_associated hf_monic hg
              (Irreducible.associated_of_dvd hf_irr hirr hdvd))
        exact (hcop1.pow_left).pow_right
      rcases hcop with ⟨a, _, hab⟩
      have hunit_elem : IsUnit (AdjoinRoot.mk (g ^ d) (f ^ s)) := by
        refine ⟨⟨AdjoinRoot.mk (g ^ d) (f ^ s), AdjoinRoot.mk (g ^ d) a, ?_, ?_⟩, rfl⟩
        · have h := congr_arg (AdjoinRoot.mk (g ^ d)) hab
          simp only [map_add, map_mul, map_one, AdjoinRoot.mk_self, mul_zero, add_zero] at h
          rwa [mul_comm]
        · have h := congr_arg (AdjoinRoot.mk (g ^ d)) hab
          simp only [map_add, map_mul, map_one, AdjoinRoot.mk_self, mul_zero, add_zero] at h
          exact h
      rw [LinearMap.ker_eq_bot.mpr (hunit_elem.mul_right_injective), finrank_bot]
  have hker_form : ∀ {r : ℕ} (g : Fin r → F[X]) (d : Fin r → ℕ)
      (hg : ∀ j, (g j).Monic) (hirr : ∀ j, Irreducible (g j)) (hd : ∀ j, 1 ≤ d j)
      (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
      (f : F[X]) (hf_monic : f.Monic) (hf_irr : Irreducible f) (s : ℕ),
      Module.finrank F (LinearMap.ker (aeval (companionJordanFormFin g d hn) (f ^ s)).mulVecLin) =
        f.natDegree * ∑ j : Fin r, if g j = f then min s (d j) else 0 := by
    intro r g d hg hirr hd hn f hf_monic hf_irr s
    let e : (Σ j : Fin r, Fin (d j * (g j).natDegree)) ≃ Fin n :=
      finSigmaFinEquiv.trans (finCongr hn)
    have haeval_re : aeval (companionJordanFormFin g d hn) (f ^ s) =
        (Matrix.blockDiagonal' fun j : Fin r ↦
          aeval (companionJordanBlockFin (g j) (d j)) (f ^ s)).reindex e e := by
      have hform_eq : companionJordanFormFin g d hn =
          (Matrix.blockDiagonal' fun j : Fin r ↦
            companionJordanBlockFin (g j) (d j)).reindex e e := rfl
      rw [hform_eq]
      induction (f ^ s) using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, hp, hq]
        ext idx₁ idx₂
        obtain ⟨⟨j₁, c₁⟩, rfl⟩ := e.surjective idx₁
        obtain ⟨⟨j₂, c₂⟩, rfl⟩ := e.surjective idx₂
        simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply, map_add]
        split_ifs <;> simp
      | monomial k c =>
        have hpow : ∀ t : ℕ, ((Matrix.blockDiagonal' fun j : Fin r ↦
            companionJordanBlockFin (g j) (d j)).reindex e e) ^ t =
            (Matrix.blockDiagonal' fun j : Fin r ↦
              (companionJordanBlockFin (g j) (d j)) ^ t).reindex e e := by
          intro t; induction t with
          | zero =>
            ext idx₁ idx₂
            obtain ⟨⟨j₁, c₁⟩, rfl⟩ := e.surjective idx₁
            obtain ⟨⟨j₂, c₂⟩, rfl⟩ := e.surjective idx₂
            simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply, Matrix.one_apply]
            by_cases hj : j₁ = j₂
            · subst hj; simp
            · simp [hj]
          | succ t iht =>
            conv_lhs => rw [pow_succ, iht]
            simp_rw [pow_succ]
            ext idx₁ idx₂
            obtain ⟨⟨j₁, c₁⟩, rfl⟩ := e.surjective idx₁
            obtain ⟨⟨j₂, c₂⟩, rfl⟩ := e.surjective idx₂
            simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply]
            rw [← e.sum_comp, Fintype.sum_sigma]
            by_cases hj : j₁ = j₂
            · subst hj
              rw [Finset.sum_eq_single j₁
                (fun l _ hne ↦ Finset.sum_eq_zero fun u _ ↦ by
                  simp only [e.symm_apply_apply, dite_eq_right (Ne.symm hne), zero_mul])
                (fun h ↦ absurd (Finset.mem_univ _) h),
                dite_eq_left rfl]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [e.symm_apply_apply]
              simp only [↓reduceDIte]
              rfl
            · rw [dite_eq_right hj]
              refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
              by_cases hjl : j₁ = l
              · subst hjl; simp [hj]
              · simp [hjl]
        have hpow_k := hpow k
        rw [aeval_monomial, hpow_k]
        ext idx₁ idx₂
        obtain ⟨⟨j₁, c₁⟩, rfl⟩ := e.surjective idx₁
        obtain ⟨⟨j₂, c₂⟩, rfl⟩ := e.surjective idx₂
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply, smul_eq_mul]
        by_cases hj : j₁ = j₂
        · subst hj; simp [Algebra.algebraMap_eq_smul_one]
        · simp [hj]
    rw [haeval_re]
    let K_tot := LinearMap.ker ((Matrix.blockDiagonal' fun j : Fin r ↦
      aeval (companionJordanBlockFin (g j) (d j)) (f ^ s)).reindex e e).mulVecLin
    let K_sum := ∀ j : Fin r, LinearMap.ker
      (aeval (companionJordanBlockFin (g j) (d j)) (f ^ s)).mulVecLin
    have hK_equiv : K_tot ≃ₗ[F] K_sum :=
      { toFun := fun ⟨v, hv⟩ j ↦
          ⟨fun c ↦ v (e ⟨j, c⟩), by
            rw [LinearMap.mem_ker] at hv ⊢
            ext c
            have h0 := congr_fun hv (e ⟨j, c⟩)
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply,
              Pi.zero_apply] at h0 ⊢
            rw [← e.sum_comp, Fintype.sum_sigma,
              Finset.sum_eq_single j
                (fun l _ hne ↦ Finset.sum_eq_zero fun u _ ↦ by
                  rw [e.symm_apply_apply, dite_eq_right (Ne.symm hne), zero_mul])
                (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
            have h0' : ∑ x : Fin (d j * (g j).natDegree),
                (aeval (companionJordanBlockFin (g j) (d j)) (f ^ s)) c x * v (e ⟨j, x⟩) = 0 := by
              rw [← h0]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [e.symm_apply_apply]
              simp
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0'⟩
        invFun := fun y ↦
          ⟨fun idx ↦ (y (e.symm idx).1).1 (e.symm idx).2, by
            rw [LinearMap.mem_ker]
            ext idx
            obtain ⟨⟨j, c⟩, rfl⟩ := e.surjective idx
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply,
              Pi.zero_apply]
            rw [← e.sum_comp, Fintype.sum_sigma,
              Finset.sum_eq_single j
                (fun l _ hne ↦ Finset.sum_eq_zero fun u _ ↦ by
                  rw [e.symm_apply_apply, dite_eq_right (Ne.symm hne), zero_mul])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
            have hy := LinearMap.mem_ker.mp (y j).2
            have hyc := congr_fun hy c
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hyc
            rw [← hyc]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [e.symm_apply_apply]
            simp⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by
          dsimp only; ext idx; obtain ⟨⟨j, c⟩, rfl⟩ := e.surjective idx; rw [e.symm_apply_apply])
        right_inv := fun y ↦ funext fun j ↦ Subtype.ext (funext fun c ↦ by
          dsimp only; rw [e.symm_apply_apply])
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [hK_equiv.finrank_eq, Module.finrank_pi_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hker_block (g j) (hg j) (hirr j) (d j) (hd j) f hf_monic hf_irr s]
    by_cases hgf : g j = f
    · rw [ite_eq_left hgf, ite_eq_left hgf.symm, hgf]
    · rw [ite_eq_right hgf, ite_eq_right (Ne.symm hgf), mul_zero]
  rcases hT₁ with ⟨u₁, hu₁⟩
  rcases hT₂ with ⟨u₂, hu₂⟩
  have hT₁inv : T₁⁻¹ = (u₁⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val := by
    rw [← hu₁]; exact Matrix.inv_eq_right_inv u₁.mul_inv
  have hT₂inv : T₂⁻¹ = (u₂⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val := by
    rw [← hu₂]; exact Matrix.inv_eq_right_inv u₂.mul_inv
  let P : (Matrix (Fin n) (Fin n) F)ˣ := u₂ * u₁⁻¹
  have hC₁_C₂ : companionJordanFormFin g₁ d₁ hn₁ =
      (P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val * companionJordanFormFin g₂ d₂ hn₂ * P.val := by
    have hC₁ : companionJordanFormFin g₁ d₁ hn₁ = T₁ * A * T₁⁻¹ := by
      rw [hA₁, hT₁inv, ← hu₁]
      simp only [Matrix.mul_assoc]
      rw [u₁.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc u₁.val, u₁.mul_inv, Matrix.one_mul]
    have hC₂ : companionJordanFormFin g₂ d₂ hn₂ = T₂ * A * T₂⁻¹ := by
      rw [hA₂, hT₂inv, ← hu₂]
      simp only [Matrix.mul_assoc]
      rw [u₂.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc u₂.val, u₂.mul_inv, Matrix.one_mul]
    dsimp [P]
    rw [hC₁, hC₂, hT₁inv, hT₂inv, ← hu₁, ← hu₂, _root_.mul_inv_rev, inv_inv, Units.val_mul]
    calc u₁.val * A * (u₁⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val
        = u₁.val * ((u₂⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val * u₂.val) * A *
            (((u₂⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val * u₂.val) *
              (u₁⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val) := by
            rw [u₂.inv_mul, Matrix.mul_one, Matrix.one_mul]
      _ = u₁.val * (u₂⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *
            (u₂.val * A * (u₂⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val) *
            (u₂.val * (u₁⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val) := by
            simp only [Matrix.mul_assoc]
  have hsum_min_eq : ∀ (f : F[X]) (hf_monic : f.Monic) (hf_irr : Irreducible f) (s : ℕ),
      (∑ j : Fin r₁, if g₁ j = f then min s (d₁ j) else 0) =
      (∑ j : Fin r₂, if g₂ j = f then min s (d₂ j) else 0) := by
    intro f hf_monic hf_irr s
    have hdim_eq : Module.finrank F (LinearMap.ker
        (aeval (companionJordanFormFin g₁ d₁ hn₁) (f ^ s)).mulVecLin) =
        Module.finrank F (LinearMap.ker
          (aeval (companionJordanFormFin g₂ d₂ hn₂) (f ^ s)).mulVecLin) := by
      rw [hC₁_C₂]
      have haeval_P : aeval ((P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *
          companionJordanFormFin g₂ d₂ hn₂ * P.val) (f ^ s) =
          (P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *
            aeval (companionJordanFormFin g₂ d₂ hn₂) (f ^ s) * P.val := by
        induction (f ^ s) using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, hp, hq, map_add, Matrix.mul_add, Matrix.add_mul]
        | monomial k c =>
          have hpow : ∀ r : ℕ, ((P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *
              companionJordanFormFin g₂ d₂ hn₂ * P.val) ^ r =
              (P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *
                (companionJordanFormFin g₂ d₂ hn₂) ^ r * P.val := by
            intro r; induction r with
            | zero => simp
            | succ r ihr =>
              rw [pow_succ, ihr]
              calc (P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *
                    (companionJordanFormFin g₂ d₂ hn₂) ^ r * P.val *
                    ((P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *
                      companionJordanFormFin g₂ d₂ hn₂ * P.val)
                  = (P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *
                      (companionJordanFormFin g₂ d₂ hn₂) ^ r *
                      (P.val * (P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val) *
                      companionJordanFormFin g₂ d₂ hn₂ * P.val := by simp [Matrix.mul_assoc]
                _ = (P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *
                      (companionJordanFormFin g₂ d₂ hn₂) ^ (r + 1) * P.val := by
                      rw [P.mul_inv]; simp [Matrix.mul_assoc, pow_succ]
          simp only [aeval_monomial, hpow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul]
      rw [haeval_P]
      refine LinearEquiv.finrank_eq
        { toFun := fun ⟨v, hv⟩ ↦ ⟨P.val *ᵥ v, ?_⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨(P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val *ᵥ w, ?_⟩
          left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
          right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
          map_add' := fun ⟨v₁, _⟩ ⟨v₂, _⟩ ↦ Subtype.ext (by simp [Matrix.mulVec_add])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [Matrix.mulVec_smul]) }
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
        have hv' := congr_arg (P.val *ᵥ ·) hv
        rw [Matrix.mulVec_mulVec, P.mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at hv'
        exact hv'
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec w P.val (P⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).val,
          P.mul_inv, Matrix.one_mulVec, hw, Matrix.mulVec_zero]
    rw [hker_form g₁ d₁ hg₁ hirr₁ hd₁ hn₁ f hf_monic hf_irr s,
      hker_form g₂ d₂ hg₂ hirr₂ hd₂ hn₂ f hf_monic hf_irr s] at hdim_eq
    exact Nat.eq_of_mul_eq_mul_left hf_irr.natDegree_pos hdim_eq
  have hfiber_card : ∀ (p : F[X] × ℕ),
      Fintype.card {j : Fin r₁ // (g₁ j, d₁ j) = p} =
      Fintype.card {j : Fin r₂ // (g₂ j, d₂ j) = p} := by
    rintro ⟨f, t⟩
    by_cases hf : f.Monic ∧ Irreducible f
    · rcases hf with ⟨hf_monic, hf_irr⟩
      cases t with
      | zero =>
        have h1 : IsEmpty {j : Fin r₁ // g₁ j = f ∧ d₁ j = 0} :=
          ⟨fun j ↦ by have := hd₁ j.1; omega⟩
        have h2 : IsEmpty {j : Fin r₂ // g₂ j = f ∧ d₂ j = 0} :=
          ⟨fun j ↦ by have := hd₂ j.1; omega⟩
        simp
      | succ t =>
        have hgt : ∀ (s : ℕ) {r : ℕ} (g : Fin r → F[X]) (d : Fin r → ℕ),
            (∑ j : Fin r, if g j = f then min (s + 1) (d j) else 0) =
            (∑ j : Fin r, if g j = f then min s (d j) else 0) +
              (Finset.univ.filter fun j : Fin r ↦ g j = f ∧ s < d j).card := by
          intro s r g d
          rw [Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hgf : g j = f
          · rw [ite_eq_left hgf, ite_eq_left hgf]
            by_cases hsd : s < d j
            · rw [ite_eq_left ⟨hgf, hsd⟩]; omega
            · rw [ite_eq_right (fun h ↦ hsd h.2)]; omega
          · rw [ite_eq_right hgf, ite_eq_right hgf, ite_eq_right (fun h ↦ hgf h.1), add_zero]
        have hgt_eq : ∀ s : ℕ,
            (Finset.univ.filter fun j : Fin r₁ ↦ g₁ j = f ∧ s < d₁ j).card =
            (Finset.univ.filter fun j : Fin r₂ ↦ g₂ j = f ∧ s < d₂ j).card := by
          intro s
          have h1 := hgt s g₁ d₁
          have h2 := hgt s g₂ d₂
          rw [hsum_min_eq f hf_monic hf_irr (s + 1), hsum_min_eq f hf_monic hf_irr s] at h1
          omega
        have heq_split : ∀ {r : ℕ} (g : Fin r → F[X]) (d : Fin r → ℕ),
            (Finset.univ.filter fun j : Fin r ↦ g j = f ∧ t < d j).card =
            (Finset.univ.filter fun j : Fin r ↦ g j = f ∧ t + 1 < d j).card +
              (Finset.univ.filter fun j : Fin r ↦ (g j, d j) = (f, t + 1)).card := by
          intro r g d
          simp only [Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hgf : g j = f
          · by_cases h1 : t < d j <;> by_cases h2 : t + 1 < d j
            · have hne : (g j, d j) ≠ (f, t + 1) := by intro h; have := congr_arg Prod.snd h; omega
              rw [ite_eq_left ⟨hgf, h1⟩, ite_eq_left ⟨hgf, h2⟩, ite_eq_right hne]
            · have heq : (g j, d j) = (f, t + 1) := Prod.ext hgf (by omega)
              rw [ite_eq_left ⟨hgf, h1⟩, ite_eq_right (fun h ↦ h2 h.2), ite_eq_left heq]
            · omega
            · have hne : (g j, d j) ≠ (f, t + 1) := by intro h; have := congr_arg Prod.snd h; omega
              rw [ite_eq_right (fun h ↦ h1 h.2), ite_eq_right (fun h ↦ h2 h.2), ite_eq_right hne]
          · rw [ite_eq_right (fun h ↦ hgf h.1), ite_eq_right (fun h ↦ hgf h.1),
              ite_eq_right (fun h ↦ hgf (congr_arg Prod.fst h))]
        have hcard1 := heq_split g₁ d₁
        have hcard2 := heq_split g₂ d₂
        rw [hgt_eq t, hgt_eq (t + 1)] at hcard1
        simp only [Fintype.card_subtype]
        omega
    · have h1 : IsEmpty {j : Fin r₁ // g₁ j = f ∧ d₁ j = t} :=
        ⟨fun j ↦ hf ⟨j.2.1 ▸ hg₁ j.1, j.2.1 ▸ hirr₁ j.1⟩⟩
      have h2 : IsEmpty {j : Fin r₂ // g₂ j = f ∧ d₂ j = t} :=
        ⟨fun j ↦ hf ⟨j.2.1 ▸ hg₂ j.1, j.2.1 ▸ hirr₂ j.1⟩⟩
      simp
  let σ : Fin r₁ ≃ Fin r₂ :=
    (Equiv.sigmaFiberEquiv fun j : Fin r₁ ↦ (g₁ j, d₁ j)).symm.trans <|
      (Equiv.sigmaCongrRight fun p ↦ Fintype.equivOfCardEq (hfiber_card p)).trans
        (Equiv.sigmaFiberEquiv fun j : Fin r₂ ↦ (g₂ j, d₂ j))
  refine ⟨σ, fun j ↦ ?_⟩
  have hp : (g₂ (σ j), d₂ (σ j)) = (g₁ j, d₁ j) :=
    ((Fintype.equivOfCardEq (hfiber_card (g₁ j, d₁ j))) ⟨j, rfl⟩).2
  exact ⟨congr_arg Prod.fst hp, congr_arg Prod.snd hp⟩

end GlobalCanonicalForm

end Papers.arxiv_2205_15682
