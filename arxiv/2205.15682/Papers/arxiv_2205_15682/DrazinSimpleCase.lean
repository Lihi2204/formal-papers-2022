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

public import Papers.arxiv_2205_15682.BlockDivDiffAndToeplitz
public import PaperLib.LinearAlgebra.End.Cyclic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Nonderogatory and Simple Matrices, Drazin's Construction, and Proposition 6.1

This module formalizes Section 6 of Groenewald, Janse van Rensburg, Ran,
Theron, and van Straaten (`arXiv:2205.15682`):

- Definitions and characterizations of nonderogatory matrices (`IsNonderogatory`, minimal polynomial
  equals characteristic polynomial, equivalently geometric multiplicity `≤ 1` for every
  eigenvalue in
  `AlgebraicClosure F`, equivalently pairwise coprime elementary factors in the companion-Jordan
  form) and simple matrices (`IsSimpleMatrix`, squarefree characteristic polynomial over
  `AlgebraicClosure F`).
- Proof of Proposition 6.1(i) (`prop_Drazin_i`): if `A` is nonderogatory over `F` and
  `aeval X p = A` for some `X` over `F`, then `p(μ) = λ₀` has a solution `μ ∈ F(λ₀)` for every
  eigenvalue `λ₀` of `A`.
- Drazin's explicit companion-block construction `drazinCompanionMat` and exact solution bijection
  `drazinCompanionSolEquiv` (`{μ ∈ F(λ₀) // p(μ) = λ₀} ≃ {X₁ // p(X₁) = C_g}`) for a monic
  irreducible `g : F[X]`.
- Proof of Proposition 6.1(ii)-(iii) (`prop_Drazin_simple`): existence and explicit construction
  of `X` over `F` solving `aeval X p = A` when `A` is simple.

## Main declarations

- `IsNonderogatory`, `isNonderogatory_iff_isCyclicEnd`,
  `IsNonderogatory.finrank_eigenspace_le_one`, `isNonderogatory_iff_pairwise_coprime_factors`:
  nonderogatory matrices and their spectral/canonical-form characterizations.
- `IsSimpleMatrix`, `isSimpleMatrix_of_irreducible_charpoly`, `isSimpleMatrix_iff_all_d_eq_one`:
  simple matrices and elementary-divisor characterization.
- `prop_Drazin_i`: necessity of fiber solvability in `F(λ₀)` for nonderogatory `A`.
- `drazinCompanionMat`, `drazinCompanionMat_mulVec_powerVec`, `drazinCompanionMat_commute`,
  `aeval_drazinCompanionMat_eq_iff`, `drazinCompanionSolEquiv`: Drazin's explicit construction
  and bijection on companion blocks.
- `prop_Drazin_simple`: Proposition 6.1(ii)-(iii).

## Source correspondence

- `main.tex`, Section 6 (, lines 646--676):
  - Proposition 6.1: `prop_Drazin_i`, `prop_Drazin_simple`.
  - Drazin's construction (lines 662--675): `drazinCompanionMat`, `drazinCompanionSolEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15682

open Matrix Polynomial

/-! ### Nonderogatory and simple matrices -/

section NonderogatoryAndSimple

/-- A square matrix `A : Matrix (Fin n) (Fin n) F` over a field `F` is *nonderogatory* if its
minimal polynomial equals its characteristic polynomial (`minpoly F A = A.charpoly`). -/
def IsNonderogatory {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) : Prop :=
  minpoly F A = A.charpoly

/-- Definitional expansion of `IsNonderogatory`. -/
theorem isNonderogatory_def {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) :
    IsNonderogatory A ↔ minpoly F A = A.charpoly := Iff.rfl

/-- `IsNonderogatory A` is equivalent to `A.mulVecLin` being a cyclic endomorphism of `Fin n → F`.
-/
theorem isNonderogatory_iff_isCyclicEnd {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) :
    IsNonderogatory A ↔ Module.End.IsCyclicEnd A.mulVecLin := by
  rw [isNonderogatory_def, ← Matrix.minpoly_toLin', ← Matrix.charpoly_mulVecLin]
  exact Module.End.isCyclicEnd_iff_minpoly_eq_charpoly.symm

/-- Over any field extension `E / F`, `IsNonderogatory A` implies
`IsNonderogatory (A.map (algebraMap F E))`. -/
theorem IsNonderogatory.map {n : ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsNonderogatory A) :
    IsNonderogatory (A.map (algebraMap F E)) := by
  rw [isNonderogatory_iff_isCyclicEnd, Module.End.isCyclicEnd_iff] at hA ⊢
  rcases hA with ⟨v, hv⟩
  refine ⟨algebraMap F E ∘ v, ?_⟩
  rw [Module.End.isCyclicVector_iff_span_eq_top, Submodule.eq_top_iff']
  intro w
  let bStd := Pi.basisFun F (Fin n)
  have hw_sum : w = ∑ i : Fin n, w i • (algebraMap F E ∘ bStd i) := by
    ext j
    simp [bStd, Pi.single_apply]
  rw [hw_sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (w i) ?_
  have hi_mem : bStd i ∈ Submodule.span F (Set.range fun k : ℕ ↦ (A.mulVecLin ^ k) v) := by
    rw [Module.End.isCyclicVector_iff_span_eq_top.mp hv]; exact Submodule.mem_top
  have hzero_comp : algebraMap F E ∘ (0 : Fin n → F) = 0 := by ext j; simp
  refine Submodule.span_induction (fun y hy ↦ ?_) (hzero_comp ▸ zero_mem _)
    (fun y₁ y₂ _ _ ha hb ↦
      (show algebraMap F E ∘ (y₁ + y₂) = algebraMap F E ∘ y₁ + algebraMap F E ∘ y₂ from
        by ext j; simp) ▸ add_mem ha hb)
    (fun a y _ hy ↦ ?_) hi_mem
  · rcases hy with ⟨k, rfl⟩
    refine Submodule.subset_span ⟨k, ?_⟩
    have hpow : ∀ r : ℕ, ((A.map (algebraMap F E)).mulVecLin ^ r) (algebraMap F E ∘ v) =
        algebraMap F E ∘ ((A.mulVecLin ^ r) v) := by
      intro r; induction r with
      | zero => rfl
      | succ r ihr =>
        rw [pow_succ', mul_apply_eq_comp, ihr, pow_succ', mul_apply_eq_comp]
        ext j; simp [Matrix.mulVec, dotProduct]
    exact hpow k
  · have hcomp : algebraMap F E ∘ (a • y) = algebraMap F E a • (algebraMap F E ∘ y) := by
      ext j; simp [Algebra.smul_def]
    rw [hcomp]
    exact Submodule.smul_mem _ (algebraMap F E a) hy

/-- If `A : Matrix (Fin n) (Fin n) F` is nonderogatory over a field `F`, then for every scalar
`lam : F`, the eigenspace `LinearMap.ker (A - lam • 1).mulVecLin` has `F`-dimension at most `1`. -/
theorem IsNonderogatory.finrank_eigenspace_le_one {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsNonderogatory A) (lam : F) :
    Module.finrank F (LinearMap.ker (A - lam • 1).mulVecLin) ≤ 1 := by
  let f : Module.End F (Fin n → F) := A.mulVecLin
  have hcyc : Module.End.IsCyclicEnd f := (isNonderogatory_iff_isCyclicEnd A).mp hA
  rw [Module.End.isCyclicEnd_iff] at hcyc
  rcases hcyc with ⟨v, hv⟩
  let T : Module.End F (Fin n → F) := (A - lam • 1).mulVecLin
  let w₀ : Fin n → F := T v
  have hcomm_T : Commute T f := by
    ext x
    simp [T, f, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hrange_le : LinearMap.range T ≤ f.krylovSubmodule w₀ := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ f.krylovSubmodule v := by
      rw [hv.krylovSubmodule_eq_top]; exact Submodule.mem_top
    rw [Module.End.mem_krylovSubmodule_iff_exists_aeval] at hx ⊢
    rcases hx with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    have hcomm_q : Commute T (aeval f q) := by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
      | monomial k c =>
        rw [aeval_monomial, Algebra.algebraMap_eq_smul_one]
        exact ((hcomm_T.pow_right k).smul_right c)
    exact (LinearMap.congr_fun hcomm_q.eq v).symm
  have hdim_range : n ≤ 1 + Module.finrank F (LinearMap.range T) := by
    by_cases hw0 : w₀ = 0
    · have hT0 : T = 0 := by
        rw [← LinearMap.range_eq_bot]
        refine le_bot_iff.mp (hrange_le.trans ?_)
        rw [hw0, Module.End.krylovSubmodule_zero_right]
      have hA_eq : A = lam • 1 := by
        ext i j
        have h1 := congr_fun (LinearMap.congr_fun hT0 (Pi.single j 1)) i
        simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          LinearMap.zero_apply, Pi.zero_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, sub_eq_zero] at h1
        simp [Matrix.smul_apply, Matrix.one_apply, h1]
      have hmin_deg : (minpoly F A).natDegree ≤ 1 := by
        have hdvd : minpoly F A ∣ X - C lam := by
          refine minpoly.dvd F A ?_
          rw [map_sub, aeval_X, aeval_C, hA_eq, Algebra.algebraMap_eq_smul_one, sub_self]
        have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero lam)
        simpa using hle
      have hdeg_n : (minpoly F A).natDegree = n := by
        rw [hA, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      omega
    · let invtW := f.krylovSubmodule_mem_invtSubmodule w₀
      let f_res : Module.End F (f.krylovSubmodule w₀) := f.restrict invtW
      let q₀ : F[X] := minpoly F f_res
      have hq₀_ne : q₀ ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral f_res)
      have hcoe : ∀ (p : F[X]) (z : f.krylovSubmodule w₀),
          ((aeval f_res p z : f.krylovSubmodule w₀) : Fin n → F) =
            aeval f p (z : Fin n → F) := by
        intro p z
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | monomial k c =>
          have hpow : ∀ r : ℕ,
              ((f_res ^ r) z : Fin n → F) = (f ^ r) (z : Fin n → F) := by
            intro r; induction r with
            | zero => rfl
            | succ r ihr =>
              rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ihr]; rfl
          simp [aeval_monomial, hpow]
      have hq₀_w₀ : aeval f q₀ w₀ = 0 := by
        have h1 := LinearMap.congr_fun (minpoly.aeval F f_res)
          ⟨w₀, f.mem_krylovSubmodule_self w₀⟩
        have h2 := congr_arg Subtype.val h1
        rw [hcoe] at h2
        exact h2
      have hann_v : aeval f ((X - C lam) * q₀) v = 0 := by
        rw [map_mul, mul_apply_eq_comp]
        have hcomm_q₀ : aeval f (X - C lam) * aeval f q₀ = aeval f q₀ * aeval f (X - C lam) := by
          rw [← map_mul, mul_comm, map_mul]
        have hX_sub : aeval f (X - C lam) = T := by
          ext x
          simp [T, f, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
        rw [hX_sub] at hcomm_q₀
        have hstep := LinearMap.congr_fun hcomm_q₀ v
        rw [mul_apply_eq_comp, mul_apply_eq_comp] at hstep
        rw [hX_sub, hstep, hq₀_w₀]
      have hann_all : aeval f ((X - C lam) * q₀) = 0 := by
        rw [← Module.End.krylovEval_apply] at hann_v
        exact (hv.aeval_eq_zero_iff_krylovEval_eq_zero).mpr hann_v
      have hdvd : minpoly F f ∣ (X - C lam) * q₀ :=
        minpoly.dvd F f hann_all
      have hdeg_le : (minpoly F f).natDegree ≤ ((X - C lam) * q₀).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd (mul_ne_zero (Polynomial.X_sub_C_ne_zero lam) hq₀_ne)
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lam) hq₀_ne,
        Polynomial.natDegree_X_sub_C] at hdeg_le
      have hmin_n : (minpoly F f).natDegree = n := by
        change (minpoly F A.toLin').natDegree = n
        rw [Matrix.minpoly_toLin']
        rw [hA, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hq₀_le_finrank : q₀.natDegree ≤ Module.finrank F (f.krylovSubmodule w₀) := by
        have hcyc_w₀ : f_res.IsCyclicVector ⟨w₀, f.mem_krylovSubmodule_self w₀⟩ := by
          rw [Module.End.isCyclicVector_iff_span_eq_top, Submodule.eq_top_iff']
          have hmem_poly : ∀ q : F[X], aeval f_res q ⟨w₀, f.mem_krylovSubmodule_self w₀⟩ ∈
              Submodule.span F (Set.range fun k : ℕ ↦
                (f_res ^ k) ⟨w₀, f.mem_krylovSubmodule_self w₀⟩) := by
            intro q
            induction q using Polynomial.induction_on' with
            | add p₁ p₂ h₁ h₂ =>
              rw [map_add, LinearMap.add_apply]
              exact add_mem h₁ h₂
            | monomial k c =>
              rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
                LinearMap.smul_apply, one_apply_eq_self]
              exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
          rintro ⟨y, hy⟩
          obtain ⟨p, rfl⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp hy
          have hy_eq : (⟨aeval f p w₀, hy⟩ : f.krylovSubmodule w₀) =
              aeval f_res p ⟨w₀, f.mem_krylovSubmodule_self w₀⟩ :=
            Subtype.ext (hcoe p ⟨w₀, f.mem_krylovSubmodule_self w₀⟩).symm
          rw [hy_eq]
          exact hmem_poly p
        rw [hcyc_w₀.natDegree_minpoly_eq_finrank]
      have hfin_le : Module.finrank F (f.krylovSubmodule w₀) ≤
          Module.finrank F (LinearMap.range T) := by
        have hle_eq : f.krylovSubmodule w₀ ≤ LinearMap.range T := by
          rw [Module.End.krylovSubmodule_def, Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          refine ⟨(f ^ k) v, ?_⟩
          exact LinearMap.congr_fun (hcomm_T.pow_right k).eq v
        exact Submodule.finrank_mono (le_antisymm hle_eq hrange_le ▸ le_rfl)
      omega
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_pi, Fintype.card_fin] at hrk
  change Module.finrank F (LinearMap.ker T) ≤ 1
  omega

/-- A square matrix `A : Matrix (Fin n) (Fin n) F` over a field `F` is *simple* if its
characteristic polynomial has no repeated roots in `AlgebraicClosure F` (equivalently
`Squarefree A.charpoly` in characteristic zero). -/
def IsSimpleMatrix {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) : Prop :=
  (A.charpoly.map (algebraMap F (AlgebraicClosure F))).roots.Nodup

/-- Every matrix with an irreducible characteristic polynomial over a field of characteristic zero
is simple (Section 6, line 663, citing Pinter Ch. 31 Thm. 1). -/
theorem isSimpleMatrix_of_irreducible_charpoly {n : ℕ} {F : Type*} [Field F] [CharZero F]
    {A : Matrix (Fin n) (Fin n) F} (hirr : Irreducible A.charpoly) :
    IsSimpleMatrix A :=
  Polynomial.nodup_roots hirr.separable.map

/-- Every simple matrix is nonderogatory. -/
theorem IsSimpleMatrix.isNonderogatory {n : ℕ} {F : Type*} [Field F] [CharZero F]
    {A : Matrix (Fin n) (Fin n) F} (hA : IsSimpleMatrix A) :
    IsNonderogatory A := by
  classical
  let K := AlgebraicClosure F
  have hsplit : (A.charpoly.map (algebraMap F K)).Splits := IsAlgClosed.splits _
  have hsep : (A.charpoly.map (algebraMap F K)).Separable :=
    (Polynomial.nodup_roots_iff_of_splits
      (Polynomial.map_ne_zero (Matrix.charpoly_monic A).ne_zero) hsplit).mp hA
  have hmin_dvd : minpoly F A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  have hmin_map_dvd : (minpoly F A).map (algebraMap F K) ∣ A.charpoly.map (algebraMap F K) :=
    Polynomial.map_dvd (algebraMap F K) hmin_dvd
  have hsep_min : ((minpoly F A).map (algebraMap F K)).Separable :=
    hsep.of_dvd hmin_map_dvd
  have hcp_K : (A.map (algebraMap F K)).charpoly = A.charpoly.map (algebraMap F K) :=
    Matrix.charpoly_map A (algebraMap F K)
  have hmin_ann_K : aeval (A.map (algebraMap F K)) ((minpoly F A).map (algebraMap F K)) = 0 := by
    have hmap_aeval : ∀ q : F[X],
        aeval (A.map (algebraMap F K)) (q.map (algebraMap F K)) =
          (aeval A q).map (algebraMap F K) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        rw [Polynomial.map_add, map_add, h₁, h₂, map_add]
        ext i j; simp
      | monomial k c =>
        have hpow : ∀ s : ℕ, (A.map (algebraMap F K)) ^ s = (A ^ s).map (algebraMap F K) := by
          intro s; induction s with
          | zero => ext i j; simp [Matrix.one_apply]
          | succ s ihs => rw [pow_succ, ihs, pow_succ, Matrix.map_mul]
        rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, hpow,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
        ext i j
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, smul_eq_mul, smul_smul, mul_comm]
    rw [hmap_aeval, minpoly.aeval F A]
    ext i j; simp
  have hroots_eq : (A.charpoly.map (algebraMap F K)).roots =
      ((minpoly F A).map (algebraMap F K)).roots := by
    refine le_antisymm ?_ (Polynomial.roots.le_of_dvd
      (Polynomial.map_ne_zero (Matrix.charpoly_monic A).ne_zero) hmin_map_dvd)
    refine Multiset.le_iff_count.mpr fun lam ↦ ?_
    by_cases hlam : lam ∈ (A.charpoly.map (algebraMap F K)).roots
    · have hcnt_le : (A.charpoly.map (algebraMap F K)).roots.count lam ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hA lam
      have hroot_cp : (A.charpoly.map (algebraMap F K)).IsRoot lam :=
        Polynomial.isRoot_of_mem_roots hlam
      rw [← hcp_K] at hroot_cp
      have hmem_min : lam ∈ ((minpoly F A).map (algebraMap F K)).roots := by
        rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero
          (Algebra.IsIntegral.isIntegral A))), Polynomial.IsRoot]
        by_contra hne0
        have hcop : IsCoprime (X - C lam) ((minpoly F A).map (algebraMap F K)) :=
          (Polynomial.irreducible_X_sub_C lam).coprime_iff_not_dvd.mpr fun hdvd ↦
            hne0 (Polynomial.dvd_iff_isRoot.mp hdvd)
        have hunit_poly : IsUnit (aeval (A.map (algebraMap F K)) (X - C lam)) := by
          rcases hcop with ⟨a, b, hab⟩
          have hev := congr_arg (aeval (A.map (algebraMap F K))) hab
          simp only [map_add, map_mul, map_one, hmin_ann_K, mul_zero, add_zero] at hev
          refine ⟨⟨aeval (A.map (algebraMap F K)) (X - C lam),
            aeval (A.map (algebraMap F K)) a, ?_, hev⟩, rfl⟩
          rw [← map_mul, mul_comm, map_mul]
          exact hev
        have hdet_ne : ((A.map (algebraMap F K)) - lam • 1).det ≠ 0 := by
          have h1 : aeval (A.map (algebraMap F K)) (X - C lam) =
              (A.map (algebraMap F K)) - lam • 1 := by
            simp [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
          rw [h1] at hunit_poly
          exact (Matrix.isUnit_iff_isUnit_det _).mp hunit_poly |>.ne_zero
        have hdet_zero : ((A.map (algebraMap F K)) - lam • 1).det = 0 := by
          have hsc : (Matrix.scalar (Fin n) lam - A.map (algebraMap F K)).det = 0 := by
            rw [← Matrix.eval_charpoly]
            exact hroot_cp
          have hneg : A.map (algebraMap F K) - lam • 1 =
              -(Matrix.scalar (Fin n) lam - A.map (algebraMap F K)) := by
            ext i j
            by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
          rw [hneg, Matrix.det_neg, hsc, mul_zero]
        exact hdet_ne hdet_zero
      exact hcnt_le.trans (Multiset.one_le_count_iff_mem.mpr hmem_min)
    · rw [Multiset.count_eq_zero.mpr hlam]
      exact Nat.zero_le _
  have hdeg_eq : (minpoly F A).natDegree = A.charpoly.natDegree := by
    have h1 := hsplit.natDegree_eq_card_roots
    have hsplit_min : ((minpoly F A).map (algebraMap F K)).Splits :=
      hsplit.of_dvd (Polynomial.map_ne_zero (Matrix.charpoly_monic A).ne_zero) hmin_map_dvd
    have h2 := hsplit_min.natDegree_eq_card_roots
    rw [Polynomial.natDegree_map] at h1 h2
    rw [h2, ← hroots_eq, ← h1]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral A)) (Matrix.charpoly_monic A)
    hmin_dvd (le_of_eq hdeg_eq.symm)).symm

end NonderogatoryAndSimple

/-! ### Proposition 6.1(i): Necessity of fiber solvability for nonderogatory matrices -/

section PropositionDrazinNecessity

/-- **Proposition 6.1(i) ((i)).** Suppose `A : Matrix (Fin n) (Fin n) F` is
nonderogatory over a field `F`, `p : F[X]`, and `aeval X p = A` for some `X : Matrix (Fin n)
(Fin n) F`.
Then for every eigenvalue `λ₀ : AlgebraicClosure F` of `A`, there exists
`μ : IntermediateField.adjoin F ({λ₀} : Set (AlgebraicClosure F))` such that
`p.eval₂ (algebraMap F _) μ = ⟨λ₀, IntermediateField.mem_adjoin_simple_self F λ₀⟩`. -/
theorem prop_Drazin_i {n : ℕ} {F : Type*} [Field F]
    {A X : Matrix (Fin n) (Fin n) F} (hA : IsNonderogatory A)
    {p : F[X]} (hX : aeval X p = A)
    {lam₀ : AlgebraicClosure F}
    (hlam₀ : (A.charpoly.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀) :
    ∃ μ : IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F)),
      p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F)))) μ =
        ⟨lam₀, IntermediateField.mem_adjoin_simple_self F lam₀⟩ := by
  let K := AlgebraicClosure F
  let E := IntermediateField.adjoin F ({lam₀} : Set K)
  let lamE : E := ⟨lam₀, IntermediateField.mem_adjoin_simple_self F lam₀⟩
  let AE : Matrix (Fin n) (Fin n) E := A.map (algebraMap F E)
  let XE : Matrix (Fin n) (Fin n) E := X.map (algebraMap F E)
  have hAE_nonderog : IsNonderogatory AE := hA.map
  have hXE_eq : aeval XE p = AE := by
    have hmap : ∀ q : F[X],
        aeval (X.map (algebraMap F E)) q = (aeval X q).map (algebraMap F E) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        rw [map_add, h₁, h₂, map_add]
        ext i j; simp
      | monomial k c =>
        have hpow : ∀ s : ℕ, (X.map (algebraMap F E)) ^ s = (X ^ s).map (algebraMap F E) := by
          intro s; induction s with
          | zero => ext i j; simp [Matrix.one_apply]
          | succ s ihs => rw [pow_succ, ihs, pow_succ, Matrix.map_mul]
        simp only [aeval_monomial, hpow]
        ext i j; simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, smul_smul, E]
    rw [hmap p, hX]
  -- `lamE` is an eigenvalue of `AE`, so `ker (AE - lamE • 1).mulVecLin ≠ ⊥`
  have hdet_zero : (AE - lamE • 1).det = 0 := by
    have hdet_scalar : (Matrix.scalar (Fin n) lam₀ - A.map (algebraMap F K)).det = 0 := by
      rw [← Matrix.eval_charpoly, Matrix.charpoly_map A (algebraMap F K)]
      exact hlam₀
    have hdet_lamE : (lamE • (1 : Matrix (Fin n) (Fin n) E) - AE).det = 0 := by
      apply (algebraMap E K).injective
      rw [map_zero, RingHom.map_det]
      have hmat : (algebraMap E K).mapMatrix (lamE • (1 : Matrix (Fin n) (Fin n) E) - AE) =
          Matrix.scalar (Fin n) lam₀ - A.map (algebraMap F K) := by
        ext i j
        by_cases hij : i = j <;>
          simp [AE, lamE, Matrix.scalar_apply, hij, E]
      rw [hmat, hdet_scalar]
    have hneg : AE - lamE • (1 : Matrix (Fin n) (Fin n) E) =
        -(lamE • (1 : Matrix (Fin n) (Fin n) E) - AE) := by
      rw [neg_sub]
    rw [hneg, Matrix.det_neg, hdet_lamE, mul_zero]
  have hker_ne_bot : LinearMap.ker (AE - lamE • 1).mulVecLin ≠ ⊥ := by
    intro hbot
    rw [LinearMap.ker_eq_bot] at hbot
    have hunit : IsUnit (AE - lamE • 1) := Matrix.mulVec_injective_iff_isUnit.mp hbot
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero hdet_zero
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hv₀_eig : AE *ᵥ v₀ = lamE • v₀ := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv₀_mem
    exact hv₀_mem
  have hdim_le : Module.finrank E (LinearMap.ker (AE - lamE • 1).mulVecLin) ≤ 1 :=
    hAE_nonderog.finrank_eigenspace_le_one lamE
  -- Since `XE` commutes with `AE`, `XE *ᵥ v₀` lies in the 1-dimensional eigenspace spanned by `v₀`
  have hXE_comm : Commute XE AE := by
    have hcomm_q : ∀ q : F[X], Commute XE (aeval XE q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => rw [map_add]; exact hq₁.add_right hq₂
      | monomial k c =>
        induction k with
        | zero => simp [Commute, SemiconjBy, Algebra.commutes]
        | succ k ihk =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
          have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
              (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
          rw [hstep, map_mul, aeval_X]
          exact ihk.mul_right rfl
    have h1 := hcomm_q p
    rwa [hXE_eq] at h1
  have hXEv₀_mem : XE *ᵥ v₀ ∈ LinearMap.ker (AE - lamE • 1).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero, Matrix.mulVec_mulVec, ← hXE_comm.eq,
      ← Matrix.mulVec_mulVec, hv₀_eig, Matrix.mulVec_smul]
  have hspan_top :
      Submodule.span E ({⟨v₀, hv₀_mem⟩} : Set (LinearMap.ker (AE - lamE • 1).mulVecLin)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hne_sub : (⟨v₀, hv₀_mem⟩ : LinearMap.ker (AE - lamE • 1).mulVecLin) ≠ 0 :=
      Subtype.ext_iff.not.mpr hv₀_ne
    have hfr1 : Module.finrank E (Submodule.span E
        ({⟨v₀, hv₀_mem⟩} : Set (LinearMap.ker (AE - lamE • 1).mulVecLin))) = 1 :=
      finrank_span_singleton hne_sub
    have hle : Module.finrank E (Submodule.span E
        ({⟨v₀, hv₀_mem⟩} : Set (LinearMap.ker (AE - lamE • 1).mulVecLin))) ≤
        Module.finrank E (LinearMap.ker (AE - lamE • 1).mulVecLin) :=
      Submodule.finrank_le _
    omega
  have hmem_span : (⟨XE *ᵥ v₀, hXEv₀_mem⟩ : LinearMap.ker (AE - lamE • 1).mulVecLin) ∈
      Submodule.span E ({⟨v₀, hv₀_mem⟩} : Set (LinearMap.ker (AE - lamE • 1).mulVecLin)) := by
    rw [hspan_top]; exact Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hmem_span
  rcases hmem_span with ⟨μ, hμ⟩
  have hXEv₀_eig : XE *ᵥ v₀ = μ • v₀ := (congr_arg Subtype.val hμ).symm
  refine ⟨μ, ?_⟩
  have haeval_v₀ : ∀ q : F[X], (aeval XE q) *ᵥ v₀ = (q.eval₂ (algebraMap F E) μ) • v₀ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add, Matrix.add_mulVec, h₁, h₂, Polynomial.eval₂_add, add_smul]
    | monomial k c =>
      have hpow : ∀ s : ℕ, (XE ^ s) *ᵥ v₀ = (μ ^ s) • v₀ := by
        intro s; induction s with
        | zero => simp
        | succ s ihs =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, hXEv₀_eig, Matrix.mulVec_smul, ihs,
            smul_smul, mul_comm, ← pow_succ]
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mulVec, hpow k, Polynomial.eval₂_monomial]
      ext i
      simp [Algebra.smul_def, mul_assoc]
  have h1 := haeval_v₀ p
  rw [hXE_eq, hv₀_eig] at h1
  have hsub : (p.eval₂ (algebraMap F E) μ - lamE) • v₀ = 0 := by
    rw [sub_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp hsub with hzero | hv0
  · exact sub_eq_zero.mp hzero
  · exact absurd hv0 hv₀_ne

end PropositionDrazinNecessity

/-! ### Drazin's explicit construction and bijection on irreducible companion blocks -/

section DrazinCompanionConstruction

/-- Dimension of the simple algebraic extension `F(λ₀)` equals `g.natDegree` when `λ₀` is a root
of monic irreducible `g : F[X]`. -/
lemma adjoinSimple_powerBasis_dim {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀) :
    (IntermediateField.adjoin.powerBasis
      (Algebra.IsIntegral.isIntegral (R := F) lam₀)).dim = g.natDegree := by
  have hmin : minpoly F lam₀ = g :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by simpa [Polynomial.aeval_def, Polynomial.IsRoot, Polynomial.eval_map] using hroot)
      hg).symm
  exact (IntermediateField.adjoin.powerBasis_dim _).trans (congr_arg Polynomial.natDegree hmin)

/-- The canonical `F`-basis `{1, λ₀, …, λ₀^{k-1}}` of `F(λ₀)` indexed by `Fin g.natDegree`, where
`g : F[X]` is the monic irreducible minimal polynomial of `λ₀`. -/
noncomputable def adjoinSimpleBasisFin {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀) :
    Module.Basis (Fin g.natDegree) F
      (IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F))) :=
  (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) lam₀)).basis.reindex
    (finCongr (adjoinSimple_powerBasis_dim hg hirr hroot))

lemma adjoinSimpleBasisFin_apply {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀)
    (c : Fin g.natDegree) :
    adjoinSimpleBasisFin hg hirr hroot c =
      (⟨lam₀, IntermediateField.mem_adjoin_simple_self F lam₀⟩ :
        IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F))) ^ c.val := by
  simp only [adjoinSimpleBasisFin, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
    PowerBasis.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen]
  rfl

/-- Drazin's explicit `k × k` matrix `M = [c_{j,0}  c_{j,1}  ⋯  c_{j,k-1}]` over `F` associated
to a root `λ₀` of monic irreducible `g : F[X]` and an element `μ ∈ F(λ₀)` (Section 6, lines
668--675), defined by `μ * λ₀^r = ∑ c, M r c • λ₀^c`. -/
noncomputable def drazinCompanionMat {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀)
    (μ : IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F))) :
    Matrix (Fin g.natDegree) (Fin g.natDegree) F :=
  let b := adjoinSimpleBasisFin hg hirr hroot
  Matrix.of fun r c ↦ b.repr (μ * b r) c

/-- Over `AlgebraicClosure F`, `drazinCompanionMat` has `powerVec k lam₀` as an eigenvector with
eigenvalue `μ` (Section 6, line 670). -/
theorem drazinCompanionMat_mulVec_powerVec {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀)
    (μ : IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F))) :
    (drazinCompanionMat hg hirr hroot μ).map (algebraMap F (AlgebraicClosure F)) *ᵥ
      powerVec g.natDegree lam₀ =
      (μ : AlgebraicClosure F) • powerVec g.natDegree lam₀ := by
  let E := IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F))
  let b := adjoinSimpleBasisFin hg hirr hroot
  ext r
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, powerVec_apply]
  have hsum : (∑ c : Fin g.natDegree, b.repr (μ * b r) c • b c) = μ * b r :=
    b.sum_repr (μ * b r)
  have hcoe : E.val (∑ c : Fin g.natDegree, b.repr (μ * b r) c • b c) = E.val (μ * b r) :=
    congr_arg E.val hsum
  rw [map_sum E.val, map_mul E.val] at hcoe
  have hterm : ∀ c : Fin g.natDegree,
      E.val (b.repr (μ * b r) c • b c) =
        algebraMap F (AlgebraicClosure F) (b.repr (μ * b r) c) * lam₀ ^ c.val := by
    intro c
    simp [Algebra.smul_def, b, adjoinSimpleBasisFin_apply]
  simp_rw [hterm] at hcoe
  have hrhs : E.val (b r) = lam₀ ^ r.val := by simp [b, adjoinSimpleBasisFin_apply]
  rw [hrhs] at hcoe
  exact hcoe

/-- Any `F`-matrix `N : Matrix (Fin g.natDegree) (Fin g.natDegree) F` satisfying
`N.map (algebraMap F K) *ᵥ powerVec g.natDegree lam₀ = 0` must be `0`. -/
theorem eq_zero_of_map_mulVec_powerVec_eq_zero {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀)
    {N : Matrix (Fin g.natDegree) (Fin g.natDegree) F}
    (hN : N.map (algebraMap F (AlgebraicClosure F)) *ᵥ powerVec g.natDegree lam₀ = 0) :
    N = 0 := by
  let E := IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F))
  let b := adjoinSimpleBasisFin hg hirr hroot
  ext r c
  have hr := congr_fun hN r
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
  have hsumE : (∑ c' : Fin g.natDegree, N r c' • b c') = 0 := by
    apply Subtype.ext
    change E.val (∑ c' : Fin g.natDegree, N r c' • b c') = 0
    rw [map_sum E.val]
    have hterm : ∀ c' : Fin g.natDegree,
        E.val (N r c' • b c') = algebraMap F (AlgebraicClosure F) (N r c') * lam₀ ^ c'.val := by
      intro c'
      simp [Algebra.smul_def, b, adjoinSimpleBasisFin_apply]
    simp_rw [hterm]
    exact hr
  exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun c' ↦ N r c') hsumE c

/-- Drazin's matrix `drazinCompanionMat hg hirr hroot μ` commutes with `rowCompanion g.natDegree g`
for every `μ ∈ F(λ₀)`. -/
theorem drazinCompanionMat_commute {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀)
    (μ : IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F))) :
    Commute (drazinCompanionMat hg hirr hroot μ) (rowCompanion g.natDegree g) := by
  let K := AlgebraicClosure F
  let M := drazinCompanionMat hg hirr hroot μ
  let Cg := rowCompanion g.natDegree g
  have hmap_sub : ∀ A B : Matrix (Fin g.natDegree) (Fin g.natDegree) F,
      (A - B).map (algebraMap F K) = A.map (algebraMap F K) - B.map (algebraMap F K) :=
    fun A B ↦ by ext i j; simp
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  refine eq_zero_of_map_mulVec_powerVec_eq_zero hg hirr hroot ?_
  rw [hmap_sub, Matrix.map_mul, Matrix.map_mul, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hk_pos : 0 < g.natDegree := hirr.natDegree_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
  have hdeg_gK : (g.map (algebraMap F K)).natDegree = m + 1 := by
    rw [hg.natDegree_map]; exact hm
  have hroot_K : (g.map (algebraMap F K)).eval lam₀ = 0 := hroot
  have hCg_eig : Cg.map (algebraMap F K) *ᵥ powerVec g.natDegree lam₀ =
      lam₀ • powerVec g.natDegree lam₀ := by
    rw [rowCompanion_map]
    have heig := rowCompanion_mulVec_powerVec_of_root (hg.map (algebraMap F K)) hdeg_gK hroot_K
    revert heig
    generalize hk_gen : g.natDegree = n_gen
    rw [hm] at hk_gen
    subst hk_gen
    intro heig
    exact heig
  rw [hCg_eig, Matrix.mulVec_smul, drazinCompanionMat_mulVec_powerVec hg hirr hroot μ,
    Matrix.mulVec_smul, hCg_eig, smul_smul, smul_smul, mul_comm (μ : K) lam₀, sub_self]

/-- Polynomial evaluation criterion for Drazin's matrix: `aeval (drazinCompanionMat hg hirr
hroot μ) p = rowCompanion g.natDegree g`
if and only if `p.eval₂ (algebraMap F _) μ = ⟨lam₀, _⟩`. -/
theorem aeval_drazinCompanionMat_eq_iff {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀)
    (p : F[X])
    (μ : IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F))) :
    aeval (drazinCompanionMat hg hirr hroot μ) p = rowCompanion g.natDegree g ↔
      p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F)))) μ =
        ⟨lam₀, IntermediateField.mem_adjoin_simple_self F lam₀⟩ := by
  let K := AlgebraicClosure F
  let E := IntermediateField.adjoin F ({lam₀} : Set K)
  let M := drazinCompanionMat hg hirr hroot μ
  let Cg := rowCompanion g.natDegree g
  have hmap_sub : ∀ A B : Matrix (Fin g.natDegree) (Fin g.natDegree) F,
      (A - B).map (algebraMap F K) = A.map (algebraMap F K) - B.map (algebraMap F K) :=
    fun A B ↦ by ext i j; simp
  have hmap_add : ∀ A B : Matrix (Fin g.natDegree) (Fin g.natDegree) F,
      (A + B).map (algebraMap F K) = A.map (algebraMap F K) + B.map (algebraMap F K) :=
    fun A B ↦ by ext i j; simp
  have hk_pos : 0 < g.natDegree := hirr.natDegree_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
  have hdeg_gK : (g.map (algebraMap F K)).natDegree = m + 1 := by
    rw [hg.natDegree_map]; exact hm
  have hroot_K : (g.map (algebraMap F K)).eval lam₀ = 0 := hroot
  have hCg_eig : Cg.map (algebraMap F K) *ᵥ powerVec g.natDegree lam₀ =
      lam₀ • powerVec g.natDegree lam₀ := by
    rw [rowCompanion_map]
    have heig := rowCompanion_mulVec_powerVec_of_root (hg.map (algebraMap F K)) hdeg_gK hroot_K
    revert heig
    generalize hk_gen : g.natDegree = n_gen
    rw [hm] at hk_gen
    subst hk_gen
    intro heig
    exact heig
  have haeval_eig_all : ∀ q : F[X],
      (aeval M q).map (algebraMap F K) *ᵥ powerVec g.natDegree lam₀ =
      ((q.eval₂ (algebraMap F E) μ : E) : K) • powerVec g.natDegree lam₀ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, hmap_add, Matrix.add_mulVec, h₁, h₂, Polynomial.eval₂_add,
        IntermediateField.coe_add, add_smul]
    | monomial k c =>
      have hpow : ∀ s : ℕ, ((M ^ s).map (algebraMap F K)) *ᵥ powerVec g.natDegree lam₀ =
          ((μ : K) ^ s) • powerVec g.natDegree lam₀ := by
        intro s; induction s with
        | zero =>
          have h1 :
              ((1 : Matrix (Fin g.natDegree) (Fin g.natDegree) F).map (algebraMap F K)) = 1 := by
            ext i j; simp [Matrix.one_apply]
          simp [h1]
        | succ s ihs =>
          rw [pow_succ, Matrix.map_mul, ← Matrix.mulVec_mulVec,
            drazinCompanionMat_mulVec_powerVec hg hirr hroot μ, Matrix.mulVec_smul, ihs,
            smul_smul, mul_comm, ← pow_succ]
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
      have hsmul_map : (c • M ^ k).map (algebraMap F K) =
          algebraMap F K c • (M ^ k).map (algebraMap F K) := by
        ext i j; simp [Matrix.algebraMap_eq_diagonal, Algebra.smul_def]
      rw [hsmul_map, Matrix.smul_mulVec, hpow k, smul_smul, Polynomial.eval₂_monomial,
        IntermediateField.coe_mul, IntermediateField.coe_pow]
      rfl
  have haeval_eig := haeval_eig_all p
  constructor
  · intro hM_eq
    have h1 := congr_arg (fun N ↦ N.map (algebraMap F K) *ᵥ powerVec g.natDegree lam₀) hM_eq
    rw [haeval_eig, hCg_eig] at h1
    have h0 := congr_fun h1 ⟨0, hk_pos⟩
    simp only [Pi.smul_apply, smul_eq_mul, powerVec_apply, pow_zero, mul_one] at h0
    exact Subtype.ext h0
  · intro hμ_eq
    rw [← sub_eq_zero]
    refine eq_zero_of_map_mulVec_powerVec_eq_zero hg hirr hroot ?_
    rw [hmap_sub, Matrix.sub_mulVec, haeval_eig, hCg_eig,
      congr_arg Subtype.val hμ_eq, sub_self]

/-- Inverse construction for Drazin's bijection: recovers `μ ∈ F(λ₀)` with `p(μ) = λ₀` and
`X₁ = drazinCompanionMat hg hirr hroot μ` from any solution `X₁` of `p(X₁) = C_g`. -/
noncomputable def drazinCompanionSolAux {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀)
    (p : F[X])
    (X₁ : {X₁ : Matrix (Fin g.natDegree) (Fin g.natDegree) F //
      aeval X₁ p = rowCompanion g.natDegree g}) :
    {μ : IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F)) //
      p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F)))) μ =
        ⟨lam₀, IntermediateField.mem_adjoin_simple_self F lam₀⟩ ∧
      X₁.1 = drazinCompanionMat hg hirr hroot μ} := by
  let K := AlgebraicClosure F
  let E := IntermediateField.adjoin F ({lam₀} : Set K)
  let Cg := rowCompanion g.natDegree g
  have hk_pos : 0 < g.natDegree := hirr.natDegree_pos
  have : Nonempty (Fin g.natDegree) := ⟨⟨0, hk_pos⟩⟩
  have hX₁_comm : Commute X₁.1 Cg := by
    have hcomm_aeval : ∀ q : F[X], Commute X₁.1 (aeval X₁.1 q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => rw [map_add]; exact hq₁.add_right hq₂
      | monomial k c =>
        induction k with
        | zero => simp [Commute, SemiconjBy, Algebra.commutes]
        | succ k ihk =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
          have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
              (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
          rw [hstep, map_mul, aeval_X]
          exact ihk.mul_right rfl
    have h1 := hcomm_aeval p
    rwa [X₁.2] at h1
  let lamE : E := ⟨lam₀, IntermediateField.mem_adjoin_simple_self F lam₀⟩
  let CgE : Matrix (Fin g.natDegree) (Fin g.natDegree) E := Cg.map (algebraMap F E)
  let X₁E : Matrix (Fin g.natDegree) (Fin g.natDegree) E := X₁.1.map (algebraMap F E)
  have hCg_nonderog : IsNonderogatory Cg := by
    rw [isNonderogatory_def, charpoly_rowCompanion hg rfl]
    have hmp_int : IsIntegral F Cg := Algebra.IsIntegral.isIntegral Cg
    have haeval_g : aeval Cg g = 0 := by
      have h1 := Matrix.aeval_self_charpoly Cg
      rwa [charpoly_rowCompanion hg rfl] at h1
    have hdvd_mp : minpoly F Cg ∣ g := minpoly.dvd F Cg haeval_g
    have hnot_unit : ¬ IsUnit (minpoly F Cg) := by
      intro hu
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg_pos := minpoly.natDegree_pos hmp_int
      omega
    have hdvd_g : g ∣ minpoly F Cg := ((hirr.dvd_iff.mp hdvd_mp).resolve_left hnot_unit).dvd
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg (minpoly.monic hmp_int) hdvd_g
      (Polynomial.natDegree_le_of_dvd hdvd_mp hg.ne_zero)
  have hCgE_nonderog : IsNonderogatory CgE := hCg_nonderog.map
  have hroot_E : (g.map (algebraMap F E)).eval lamE = 0 := by
    apply Subtype.ext
    have h1 : E.val ((g.map (algebraMap F E)).eval lamE) = (g.map (algebraMap F K)).eval lam₀ := by
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum E.val]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [lamE]
    exact h1.trans hroot
  have hv_eig : CgE *ᵥ powerVec g.natDegree lamE = lamE • powerVec g.natDegree lamE := by
    have hv_gen : ∀ (n₀ : ℕ) (hn₀ : g.natDegree = n₀),
        (rowCompanion n₀ (g.map (algebraMap F E))) *ᵥ powerVec n₀ lamE =
          lamE • powerVec n₀ lamE := by
      rintro (_ | m) hn₀
      · omega
      · exact rowCompanion_mulVec_powerVec_of_root (hg.map (algebraMap F E))
          (by rw [hg.natDegree_map]; exact hn₀) hroot_E
    dsimp only [CgE, Cg]
    rw [rowCompanion_map]
    exact hv_gen g.natDegree rfl
  have hv_mem : powerVec g.natDegree lamE ∈ LinearMap.ker (CgE - lamE • 1).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    exact hv_eig
  have hv_ne : powerVec g.natDegree lamE ≠ 0 := by
    intro h0
    have h := congr_fun h0 ⟨0, hk_pos⟩
    simp [powerVec_apply] at h
  have hX₁_commE : Commute X₁E CgE := by
    have h1 := congr_arg (Matrix.map · (algebraMap F E)) hX₁_comm.eq
    rw [Matrix.map_mul, Matrix.map_mul] at h1
    exact h1
  have hX₁v_mem : X₁E *ᵥ powerVec g.natDegree lamE ∈
      LinearMap.ker (CgE - lamE • 1).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero, Matrix.mulVec_mulVec, ← hX₁_commE.eq,
      ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul]
  have hdim_le := hCgE_nonderog.finrank_eigenspace_le_one lamE
  have hspan_top : Submodule.span E
      ({⟨powerVec g.natDegree lamE, hv_mem⟩} :
        Set (LinearMap.ker (CgE - lamE • 1).mulVecLin)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hne_sub : (⟨powerVec g.natDegree lamE, hv_mem⟩ :
        LinearMap.ker (CgE - lamE • 1).mulVecLin) ≠ 0 :=
      Subtype.ext_iff.not.mpr hv_ne
    have hfr1 : Module.finrank E (Submodule.span E
        ({⟨powerVec g.natDegree lamE, hv_mem⟩} :
          Set (LinearMap.ker (CgE - lamE • 1).mulVecLin))) = 1 :=
      finrank_span_singleton hne_sub
    have hle : Module.finrank E (Submodule.span E
        ({⟨powerVec g.natDegree lamE, hv_mem⟩} :
          Set (LinearMap.ker (CgE - lamE • 1).mulVecLin))) ≤
        Module.finrank E (LinearMap.ker (CgE - lamE • 1).mulVecLin) :=
      Submodule.finrank_le _
    omega
  have hmem_span : (⟨X₁E *ᵥ powerVec g.natDegree lamE, hX₁v_mem⟩ :
      LinearMap.ker (CgE - lamE • 1).mulVecLin) ∈
      Submodule.span E ({⟨powerVec g.natDegree lamE, hv_mem⟩} :
        Set (LinearMap.ker (CgE - lamE • 1).mulVecLin)) := by
    rw [hspan_top]; exact Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hmem_span
  let μ : E := Classical.choose hmem_span
  have hμ_eig : X₁E *ᵥ powerVec g.natDegree lamE = μ • powerVec g.natDegree lamE :=
    (congr_arg Subtype.val (Classical.choose_spec hmem_span)).symm
  have hX₁_eq_M : X₁.1 = drazinCompanionMat hg hirr hroot μ := by
    have hmap_sub : ∀ A B : Matrix (Fin g.natDegree) (Fin g.natDegree) F,
        (A - B).map (algebraMap F K) = A.map (algebraMap F K) - B.map (algebraMap F K) :=
      fun A B ↦ by ext i j; simp
    rw [← sub_eq_zero]
    refine eq_zero_of_map_mulVec_powerVec_eq_zero hg hirr hroot ?_
    rw [hmap_sub, Matrix.sub_mulVec, drazinCompanionMat_mulVec_powerVec hg hirr hroot μ,
      sub_eq_zero]
    ext r
    have hr := congr_arg Subtype.val (congr_fun hμ_eig r)
    simpa [X₁E, Matrix.mulVec, dotProduct, Matrix.map_apply, powerVec_apply, lamE] using hr
  exact ⟨μ, (aeval_drazinCompanionMat_eq_iff hg hirr hroot p μ).mp (hX₁_eq_M ▸ X₁.2), hX₁_eq_M⟩

/-- **Drazin's Theorem 4.1 bijection on irreducible companion blocks (Section 6, lines 667--675).**
For a monic irreducible `g : F[X]` (`[Field F]`) and a root `λ₀ : AlgebraicClosure F` of `g`,
`μ ↦ drazinCompanionMat hg hirr hroot μ` is an explicit bijection between
`{μ : F(λ₀) // p(μ) = λ₀}` and `{X₁ : Matrix (Fin g.natDegree) (Fin g.natDegree) F // aeval X₁ p
= rowCompanion g.natDegree g}`. -/
noncomputable def drazinCompanionSolEquiv {F : Type*} [Field F] {g : F[X]}
    (hg : g.Monic) (hirr : Irreducible g) {lam₀ : AlgebraicClosure F}
    (hroot : (g.map (algebraMap F (AlgebraicClosure F))).IsRoot lam₀)
    (p : F[X]) :
    {μ : IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F)) //
      p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam₀} : Set (AlgebraicClosure F)))) μ =
        ⟨lam₀, IntermediateField.mem_adjoin_simple_self F lam₀⟩} ≃
    {X₁ : Matrix (Fin g.natDegree) (Fin g.natDegree) F //
      aeval X₁ p = rowCompanion g.natDegree g} where
  toFun μ := ⟨drazinCompanionMat hg hirr hroot μ.1,
    (aeval_drazinCompanionMat_eq_iff hg hirr hroot p μ.1).mpr μ.2⟩
  invFun X₁ :=
    let res := drazinCompanionSolAux hg hirr hroot p X₁
    ⟨res.1, res.2.1⟩
  left_inv := by
    rintro ⟨μ, hμ⟩
    apply Subtype.ext
    dsimp only
    let res := drazinCompanionSolAux hg hirr hroot p
      ⟨drazinCompanionMat hg hirr hroot μ,
        (aeval_drazinCompanionMat_eq_iff hg hirr hroot p μ).mpr hμ⟩
    have hM_eq : drazinCompanionMat hg hirr hroot μ = drazinCompanionMat hg hirr hroot res.1 :=
      res.2.2
    have hv := congr_arg
      (fun M ↦ M.map (algebraMap F (AlgebraicClosure F)) *ᵥ powerVec g.natDegree lam₀) hM_eq
    rw [drazinCompanionMat_mulVec_powerVec hg hirr hroot μ,
      drazinCompanionMat_mulVec_powerVec hg hirr hroot res.1] at hv
    have h0 := congr_fun hv ⟨0, hirr.natDegree_pos⟩
    simp only [Pi.smul_apply, smul_eq_mul, powerVec_apply, pow_zero, mul_one] at h0
    exact Subtype.ext h0.symm
  right_inv := by
    rintro ⟨X₁, hX₁⟩
    apply Subtype.ext
    dsimp only
    exact (drazinCompanionSolAux hg hirr hroot p ⟨X₁, hX₁⟩).2.2.symm

end DrazinCompanionConstruction

/-! ### Proposition 6.1(ii)-(iii): Sufficient condition and explicit solution for simple matrices -/

section PropositionDrazinSimple

private theorem aeval_reindex_eq {m₁ m₂ R : Type*} [CommRing R]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (M : Matrix m₁ m₁ R) (e₀ : m₁ ≃ m₂) (q : R[X]) :
    aeval (M.reindex e₀ e₀) q = (aeval M q).reindex e₀ e₀ := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, map_add]
    ext i₁ i₂; simp
  | monomial k c =>
    induction k with
    | zero =>
      simp only [Polynomial.monomial_zero_left, aeval_C]
      ext i₁ i₂; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    | succ k ihk =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
      have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
          (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
      rw [hstep, map_mul (aeval _) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
        map_mul (aeval M) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
        ihk, aeval_X, aeval_X]
      simp only [Matrix.reindex_apply]
      exact Matrix.submatrix_mul_equiv
        (aeval M (Polynomial.C c * Polynomial.X ^ k)) M e₀.symm e₀.symm e₀.symm

/-- **Proposition 6.1(ii)-(iii) ((ii)-(iii)).** Let `A : Matrix (Fin n)
(Fin n) F`
be a simple matrix over a field `F` with companion-Jordan decomposition
`A = T⁻¹ * companionJordanFormFin g d hn * T` where every `d j = 1` (equivalently
`companionJordanBlockFin (g j) 1` is `rowCompanion (g j).natDegree (g j)`). If for each `j : Fin r`,
choosing a root `λ_j : AlgebraicClosure F` of `g j`, there exists `μ_j ∈ F(λ_j)` with
`p(μ_j) = λ_j`, then `aeval X p = A` has an explicit solution `X : Matrix (Fin n) (Fin n) F` built
from Drazin's companion blocks `drazinCompanionMat`. -/
theorem prop_Drazin_simple {F : Type*} [Field F] {n r : ℕ}
    {A T : Matrix (Fin n) (Fin n) F}
    {g : Fin r → F[X]} {d : Fin r → ℕ}
    (hg : ∀ j, (g j).Monic) (hirr : ∀ j, Irreducible (g j))
    (hd1 : ∀ j, d j = 1)
    (hn : ∑ j : Fin r, d j * (g j).natDegree = n)
    (hT : IsUnit T)
    (hA : A = T⁻¹ * companionJordanFormFin g d hn * T)
    (p : F[X])
    (lam : Fin r → AlgebraicClosure F)
    (hroot : ∀ j : Fin r, ((g j).map (algebraMap F (AlgebraicClosure F))).IsRoot (lam j))
    (hsol : ∀ j : Fin r,
      ∃ μ : IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)),
        p.eval₂ (algebraMap F (IntermediateField.adjoin F ({lam j} : Set (AlgebraicClosure F)))) μ =
          ⟨lam j, IntermediateField.mem_adjoin_simple_self F (lam j)⟩) :
    ∃ X : Matrix (Fin n) (Fin n) F, aeval X p = A := by
  choose μ hμ using hsol
  let e : (Σ j : Fin r, Fin (d j * (g j).natDegree)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hn)
  let Mblock : ∀ j : Fin r,
      Matrix (Fin (d j * (g j).natDegree)) (Fin (d j * (g j).natDegree)) F := fun j ↦
    (drazinCompanionMat (hg j) (hirr j) (hroot j) (μ j)).reindex
      (finCongr (by rw [hd1 j, one_mul])) (finCongr (by rw [hd1 j, one_mul]))
  have hMblock_aeval : ∀ j : Fin r,
      aeval (Mblock j) p = companionJordanBlockFin (g j) (d j) := by
    intro j
    have haeval_re : aeval (Mblock j) p =
        (aeval (drazinCompanionMat (hg j) (hirr j) (hroot j) (μ j)) p).reindex
          (finCongr (by rw [hd1 j, one_mul])) (finCongr (by rw [hd1 j, one_mul])) :=
      aeval_reindex_eq _ _ p
    rw [haeval_re, (aeval_drazinCompanionMat_eq_iff (hg j) (hirr j) (hroot j) p (μ j)).mpr (hμ j)]
    ext a b
    simp only [companionJordanBlockFin_def, companionJordanBlock_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    have hd1j : d j * (g j).natDegree = (g j).natDegree := by rw [hd1 j, one_mul]
    have ha_lt : a.val < (g j).natDegree := calc
      a.val < d j * (g j).natDegree := a.isLt
      _ = (g j).natDegree := hd1j
    have hb_lt : b.val < (g j).natDegree := calc
      b.val < d j * (g j).natDegree := b.isLt
      _ = (g j).natDegree := hd1j
    have hq1 : ((finProdFinEquiv : Fin (d j) × Fin (g j).natDegree ≃
        Fin (d j * (g j).natDegree)).symm a).1 =
        ((finProdFinEquiv : Fin (d j) × Fin (g j).natDegree ≃
        Fin (d j * (g j).natDegree)).symm b).1 := by
      have ha1 := ((finProdFinEquiv : Fin (d j) × Fin (g j).natDegree ≃
        Fin (d j * (g j).natDegree)).symm a).1.isLt
      have hb1 := ((finProdFinEquiv : Fin (d j) × Fin (g j).natDegree ≃
        Fin (d j * (g j).natDegree)).symm b).1.isLt
      have ha0 : ((finProdFinEquiv : Fin (d j) × Fin (g j).natDegree ≃
          Fin (d j * (g j).natDegree)).symm a).1.val = 0 := by
        have := hd1 j; omega
      have hb0 : ((finProdFinEquiv : Fin (d j) × Fin (g j).natDegree ≃
          Fin (d j * (g j).natDegree)).symm b).1.val = 0 := by
        have := hd1 j; omega
      ext; exact ha0.trans hb0.symm
    rw [ite_eq_left hq1]
    congr 1 <;> (ext; simp [finProdFinEquiv, Nat.mod_eq_of_lt, ha_lt, hb_lt])
  let X_core : Matrix (Fin n) (Fin n) F := (Matrix.blockDiagonal' Mblock).reindex e e
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTinv_mul : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT_det
  have hT_mul_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  refine ⟨T⁻¹ * X_core * T, ?_⟩
  have hconj : aeval (T⁻¹ * X_core * T) p = T⁻¹ * aeval X_core p * T := by
    have hconj_q : ∀ q : F[X], aeval (T⁻¹ * X_core * T) q = T⁻¹ * aeval X_core q * T := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, Matrix.mul_add, Matrix.add_mul]
      | monomial k c =>
        induction k with
        | zero =>
          simp only [Polynomial.monomial_zero_left, aeval_C]
          rw [← Algebra.commutes c (T⁻¹), Matrix.mul_assoc, hTinv_mul, Matrix.mul_one]
        | succ k ihk =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
          have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
              (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
          rw [hstep, map_mul (aeval _) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
            map_mul (aeval X_core) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
            ihk, aeval_X, aeval_X]
          calc T⁻¹ * aeval X_core (Polynomial.C c * Polynomial.X ^ k) * T * (T⁻¹ * X_core * T)
              = T⁻¹ * (aeval X_core (Polynomial.C c * Polynomial.X ^ k) *
                  (T * T⁻¹) * X_core) * T := by
                  simp [Matrix.mul_assoc]
            _ = T⁻¹ * (aeval X_core (Polynomial.C c * Polynomial.X ^ k) * X_core) * T := by
                  rw [hT_mul_inv, Matrix.mul_one]
    exact hconj_q p
  have haeval_core : aeval X_core p = companionJordanFormFin g d hn := by
    rw [companionJordanFormFin_def, companionJordanForm_def]
    have hre : aeval X_core p = (aeval (Matrix.blockDiagonal' Mblock) p).reindex e e :=
      aeval_reindex_eq (Matrix.blockDiagonal' Mblock) e p
    rw [hre]
    congr 1
    have haeval_bd : ∀ q : F[X], aeval (Matrix.blockDiagonal' Mblock) q =
        Matrix.blockDiagonal' fun j : Fin r ↦ aeval (Mblock j) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, h₁, h₂]
        ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
        simp only [Matrix.add_apply, Matrix.blockDiagonal'_apply, map_add]
        split_ifs <;> simp
      | monomial k c =>
        induction k with
        | zero =>
          simp only [Polynomial.monomial_zero_left, aeval_C]
          ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
          simp only [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
            Matrix.blockDiagonal'_apply]
          by_cases hi : i₁ = i₂
          · subst hi; simp
          · rw [dite_eq_right hi, ite_eq_right (fun h ↦ hi (congr_arg Sigma.fst h))]
        | succ k ihk =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial] at ihk ⊢
          have hstep : Polynomial.C c * Polynomial.X ^ (k + 1) =
              (Polynomial.C c * Polynomial.X ^ k) * Polynomial.X := by ring
          simp only [hstep, map_mul, aeval_X, ihk]
          ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
          simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply, Fintype.sum_sigma]
          by_cases hi : i₁ = i₂
          · subst hi
            rw [Finset.sum_eq_single i₁
              (fun l _ hne ↦ Finset.sum_eq_zero fun u _ ↦ by simp [Ne.symm hne])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          · rw [dite_eq_right hi]
            refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
            by_cases hil : i₁ = l
            · subst hil; simp [hi]
            · simp [hil]
    rw [haeval_bd p]
    ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
    simp only [Matrix.blockDiagonal'_apply, hMblock_aeval]
  rw [hconj, haeval_core, ← hA]

end PropositionDrazinSimple

end Papers.arxiv_2205_15682
