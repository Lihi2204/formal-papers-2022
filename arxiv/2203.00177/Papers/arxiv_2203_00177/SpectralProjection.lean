module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd Nesbitt, "Leveraging the Cayley
   Hamilton Theorem for Efficiently Solving the Jordan Canonical Form Problem",
   arXiv:2203.00177, https://arxiv.org/abs/2203.00177. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00177.JordanChains
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.End.JordanChain.Basic

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Cayley–Hamilton Spectral Projection and Main Theorem

This module formalizes the Cayley–Hamilton complementary spectral filter, the matrix-vector
iteration loop, generalized eigenspace direct-sum decomposition, exact nilpotency-exponent
preservation (Lemmas 1–4 and Main Theorem 5), and maximal Jordan chain extraction of Lloyd
Nesbitt, *Leveraging the Cayley Hamilton Theorem for Efficiently Solving the Jordan Canonical Form
Problem* (`arXiv:2203.00177`), under standard Lean axioms.

## Main declarations

* Scalar-shift commutativity, invariance, and Cayley–Hamilton filter:
  `commute_end_sub_algebraMap`, `commute_sub_algebraMap`, `invariant_sub_algebraMap_and_pow`,
  `invariant_sub_algebraMap_pow`, `invariant_matrix_sub_algebraMap_and_pow`,
  `complementaryCharFactor`, `complementaryCharFactor_def`, `complementaryCharFactor_eq_list_prod`,
  `complementaryCharFactor_eq_aeval_prod`, `iterate_sub_algebraMap_mulVec`,
  `foldr_iterate_eq_complementaryCharFactor_mulVec`,
  `foldl_iterate_eq_complementaryCharFactor_mulVec`, `pow_sub_mul_complementaryCharFactor_eq_zero`,
  `complementaryCharFactor_mulVec_mem_genEigenspace`.
* Spectral decomposition, exponent preservation, and Main Theorem:
  `iSup_maxGenEigenspace_eq_top_of_hasEigenvalue`, `iSup_maxGenEigenspace_eq_top_of_eigenvalues`,
  `directSum_isInternal_maxGenEigenspace_of_iSup_eq_top`,
  `directSum_isInternal_maxGenEigenspace_end`, `directSum_isInternal_maxGenEigenspace`,
  `mapsTo_maxGenEigenspace`, `one_le_of_mem_genEigenspace_of_notMem_pred`,
  `mem_genEigenspace_and_notMem_pred_of_ne`, `genEigenspace_eq_maxGenEigenspace_of_finrank_eq`,
  `complementaryCharFactor_mulVec_eq_zero_of_ne`, `complementaryCharFactor_mulVec_sum_eq`,
  `complementaryCharFactor_mapsTo_maxGenEigenspace`,
  `pow_sub_mulVec_complementaryCharFactor_eq_zero_iff`, `main_theorem`,
  `isJordanChain_complementaryCharFactor_of_min_pos`, `main_theorem_basis`,
  `isMaximalJordanChain_complementaryCharFactor_of_coord_ne_zero`.

## Source correspondence

Corresponds to `jordPap.tex`:
* Section 4, Step A.2 & Section 5 Implementation Notes (lines 80, 179): `complementaryCharFactor`
  and loop evaluation `iterate_sub_algebraMap_mulVec`,
  `foldr_iterate_eq_complementaryCharFactor_mulVec`,
  `foldl_iterate_eq_complementaryCharFactor_mulVec`.
* Section 6, Lemmas 1–4 and Theorem 5 ("Main Theorem", lines 186–236):
  `directSum_isInternal_maxGenEigenspace`, `mapsTo_maxGenEigenspace`,
  `invariant_sub_algebraMap_and_pow`, `commute_sub_algebraMap`,
  `mem_genEigenspace_and_notMem_pred_of_ne`, `main_theorem`, `main_theorem_basis`, and
  `isMaximalJordanChain_complementaryCharFactor_of_coord_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2203_00177

private theorem sub_algebraMap_pow_mulVec_eq_pow_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : R) (k : ℕ) (v : Fin n → R) :
    ((A - algebraMap R (Matrix (Fin n) (Fin n) R) lam) ^ k) *ᵥ v =
      (((A.mulVecLin : Module.End R (Fin n → R)) -
        lam • (1 : Module.End R (Fin n → R))) ^ k) v := by
  have hlin :
      Matrix.toLinAlgEquiv' ((A - algebraMap R (Matrix (Fin n) (Fin n) R) lam) ^ k) =
        ((A.mulVecLin : Module.End R (Fin n → R)) - lam • (1 : Module.End R (Fin n → R))) ^ k := by
    rw [map_pow, map_sub, AlgEquiv.commutes]; rfl
  exact DFunLike.congr_fun hlin v

private theorem enat_coe_pred_add_one {t : ℕ} (ht : 0 < t) :
    ((t - 1 : ℕ) : ℕ∞) + 1 = (t : ℕ∞) :=
  (Nat.cast_succ (t - 1)).symm.trans (congrArg Nat.cast (Nat.sub_add_cancel ht))

private theorem enat_coe_sub_one (t : ℕ) : (t : ℕ∞) - 1 = ((t - 1 : ℕ) : ℕ∞) := by simp

private theorem coe_restrict_pow_apply {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (g : Module.End R V) (p : Submodule R V) (hg : ∀ x ∈ p, g x ∈ p) (d : ℕ) (u : p) :
    (((g.restrict hg) ^ d) u : V) = (g ^ d) (u : V) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [pow_succ', mul_apply_eq_comp, LinearMap.restrict_apply, ih]

/-! ### 1. Scalar-shift commutativity, subspace invariance, and Cayley–Hamilton filter -/

section CayleyHamiltonFilter

/-- Scalar shifts `f - algebraMap R _ lam` and `f - algebraMap R _ gam` of any module endomorphism
commute. -/
theorem commute_end_sub_algebraMap {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : Module.End R V) (lam gam : R) :
    Commute (f - algebraMap R (Module.End R V) lam) (f - algebraMap R (Module.End R V) gam) :=
  ((Commute.refl f).sub_right (Algebra.commute_algebraMap_right gam f)).sub_left
    (Algebra.commute_algebraMap_left lam _)

/-- Scalar shifts `A - algebraMap R _ lam` and `A - algebraMap R _ gam` of any square matrix over a
commutative ring commute. -/
theorem commute_sub_algebraMap {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam gam : R) :
    Commute (A - algebraMap R (Matrix (Fin n) (Fin n) R) lam)
      (A - algebraMap R (Matrix (Fin n) (Fin n) R) gam) :=
  ((Commute.refl A).sub_right (Algebra.commute_algebraMap_right gam A)).sub_left
    (Algebra.commute_algebraMap_left lam _)

/-- If a submodule `W` is invariant under a linear endomorphism `f`, then `W` is invariant under
every scalar shift `f - algebraMap R _ lam` and under every positive power `f ^ j`. -/
theorem invariant_sub_algebraMap_and_pow {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : Module.End R V) (W : Submodule R V) (hW : ∀ w ∈ W, f w ∈ W) :
    (∀ lam : R, ∀ w ∈ W, (f - algebraMap R (Module.End R V) lam) w ∈ W) ∧
      (∀ j : ℕ, 0 < j → ∀ w ∈ W, (f ^ j) w ∈ W) := by
  refine ⟨fun lam w hw ↦ ?_, fun j _ w hw ↦ ?_⟩
  · rw [LinearMap.sub_apply, Module.algebraMap_end_apply]
    exact W.sub_mem (hW w hw) (W.smul_mem lam hw)
  · rw [_root_.pow_apply_eq_iterate]; exact (Set.MapsTo.iterate hW j) hw

/-- If a submodule `W` is invariant under `f`, then `W` is invariant under
`(f - algebraMap R _ lam) ^ j` for every scalar `lam` and every `j : ℕ`. -/
theorem invariant_sub_algebraMap_pow {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : Module.End R V) (W : Submodule R V) (hW : ∀ w ∈ W, f w ∈ W) (lam : R) (j : ℕ) :
    ∀ w ∈ W, ((f - algebraMap R (Module.End R V) lam) ^ j) w ∈ W := by
  intro w hw
  have hsub : Set.MapsTo (f - algebraMap R (Module.End R V) lam) W W :=
    fun x hx ↦ (invariant_sub_algebraMap_and_pow f W hW).1 lam x hx
  rw [_root_.pow_apply_eq_iterate]; exact (hsub.iterate j) hw

/-- Matrix `mulVec` specialization: if `W ≤ (Fin n → R)` is invariant under `A *ᵥ ·`, then `W` is
invariant under `(A - algebraMap R _ lam) *ᵥ ·` and under `(A ^ j) *ᵥ ·` for `0 < j`. -/
theorem invariant_matrix_sub_algebraMap_and_pow {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (W : Submodule R (Fin n → R))
    (hW : ∀ w ∈ W, A *ᵥ w ∈ W) :
    (∀ lam : R, ∀ w ∈ W, (A - algebraMap R (Matrix (Fin n) (Fin n) R) lam) *ᵥ w ∈ W) ∧
      (∀ j : ℕ, 0 < j → ∀ w ∈ W, (A ^ j) *ᵥ w ∈ W) := by
  have hlin := invariant_sub_algebraMap_and_pow (A.mulVecLin : Module.End R (Fin n → R)) W hW
  refine ⟨fun lam w hw ↦ ?_, fun j hj w hw ↦ ?_⟩
  · simpa [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec] using
      hlin.1 lam w hw
  · change (Matrix.toLinAlgEquiv' (A ^ j)) w ∈ W
    rw [map_pow]; exact hlin.2 j hj w hw

/-- Complementary Cayley–Hamilton spectral filter matrix
`∏_{i ≠ k} (A - lam i • I) ^ (j i)` formed as the product of the commuting matrix factors over
`Finset.univ.erase k`. -/
def complementaryCharFactor {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : Fin m → R) (j : Fin m → ℕ) (k : Fin m) :
    Matrix (Fin n) (Fin n) R :=
  (Finset.univ.erase k).noncommProd
    (fun i ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) ^ (j i))
    (fun i₁ _ i₂ _ _ ↦ (commute_sub_algebraMap A (lam i₁) (lam i₂)).pow_pow (j i₁) (j i₂))

/-- Definitional expansion of `complementaryCharFactor`. -/
theorem complementaryCharFactor_def {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : Fin m → R) (j : Fin m → ℕ) (k : Fin m) :
    complementaryCharFactor A lam j k =
      (Finset.univ.erase k).noncommProd
        (fun i ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) ^ (j i))
        (fun i₁ _ i₂ _ _ ↦
          (commute_sub_algebraMap A (lam i₁) (lam i₂)).pow_pow (j i₁) (j i₂)) := by
  rfl

private theorem notMem_erase_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (a : α) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    obtain ⟨hb, htl⟩ := List.nodup_cons.mp hl
    by_cases hab : b = a
    · subst hab; simpa using hb
    · simp [hab, Ne.symm hab, ih htl]

private theorem toFinset_finRange_erase {m : ℕ} (k : Fin m) :
    ((List.finRange m).erase k).toFinset = Finset.univ.erase k := by
  ext i; simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases hik : i = k
  · subst hik; simp [notMem_erase_of_nodup (List.nodup_finRange m) i]
  · simp [hik, List.mem_erase_of_ne hik]

/-- `complementaryCharFactor A lam j k` agrees with the ordered list product over
`(List.finRange m).erase k`. -/
theorem complementaryCharFactor_eq_list_prod {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : Fin m → R) (j : Fin m → ℕ) (k : Fin m) :
    complementaryCharFactor A lam j k =
      (((List.finRange m).erase k).map fun i ↦
        (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) ^ (j i)).prod := by
  rw [complementaryCharFactor_def, ← toFinset_finRange_erase k]
  exact Finset.noncommProd_toFinset ((List.finRange m).erase k)
    (fun i ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) ^ (j i)) _
    ((List.nodup_finRange m).erase k)

/-- `complementaryCharFactor A lam j k` equals `Polynomial.aeval A` evaluated on the complementary
polynomial factor `∏ i ∈ Finset.univ.erase k, (X - C (lam i)) ^ (j i)`. -/
theorem complementaryCharFactor_eq_aeval_prod {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : Fin m → R) (j : Fin m → ℕ) (k : Fin m) :
    complementaryCharFactor A lam j k =
      Polynomial.aeval A
        (∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (lam i)) ^ (j i)) := by
  rw [complementaryCharFactor_eq_list_prod, ← toFinset_finRange_erase k,
    List.prod_toFinset _ ((List.nodup_finRange m).erase k), map_list_prod, List.map_map]
  congr 1; apply List.map_congr_left
  intro i _; simp

/-- Iterating the matrix-vector multiplication `v ↦ (A - μ • I) *ᵥ v` `d` times computes
`((A - μ • I) ^ d) *ᵥ w` without forming matrix powers. -/
theorem iterate_sub_algebraMap_mulVec {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (μ : R) (d : ℕ) (w : Fin n → R) :
    (fun v ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) μ) *ᵥ v)^[d] w =
      ((A - algebraMap R (Matrix (Fin n) (Fin n) R) μ) ^ d) *ᵥ w := by
  induction d with
  | zero => simp
  | succ d ih => rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, ← pow_succ']

private theorem foldr_iterate_list_eq {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : Fin m → R) (j : Fin m → ℕ) (w : Fin n → R)
    (l : List (Fin m)) :
    l.foldr
        (fun i v ↦ (fun u ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) *ᵥ u)^[j i] v)
        w =
      (l.map fun i ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) ^ (j i)).prod *ᵥ w := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.foldr_cons, List.map_cons, List.prod_cons, ih, iterate_sub_algebraMap_mulVec,
      Matrix.mulVec_mulVec]

/-- Right-folding the inner matrix-vector loop across `(List.finRange m).erase k` computes
`complementaryCharFactor A lam j k *ᵥ w` using only matrix-vector multiplications. -/
theorem foldr_iterate_eq_complementaryCharFactor_mulVec {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : Fin m → R) (j : Fin m → ℕ) (k : Fin m)
    (w : Fin n → R) :
    ((List.finRange m).erase k).foldr
        (fun i v ↦ (fun u ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) *ᵥ u)^[j i] v)
        w =
      complementaryCharFactor A lam j k *ᵥ w := by
  rw [complementaryCharFactor_eq_list_prod, foldr_iterate_list_eq]

/-- Imperative left-folding across `(List.finRange m).erase k` of the inner matrix-vector loop
also equals `complementaryCharFactor A lam j k *ᵥ w` by commutativity of the shifted factors. -/
theorem foldl_iterate_eq_complementaryCharFactor_mulVec {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : Fin m → R) (j : Fin m → ℕ) (k : Fin m)
    (w : Fin n → R) :
    ((List.finRange m).erase k).foldl
        (fun v i ↦ (fun u ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) *ᵥ u)^[j i] v)
        w =
      complementaryCharFactor A lam j k *ᵥ w := by
  let l : List (Fin m) := ((List.finRange m).erase k).reverse
  have hnodup : l.Nodup := List.nodup_reverse.mpr ((List.nodup_finRange m).erase k)
  have hfinset : l.toFinset = Finset.univ.erase k := by
    rw [List.toFinset_reverse]; exact toFinset_finRange_erase k
  have hprod : complementaryCharFactor A lam j k =
      (l.map fun i ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) ^ (j i)).prod := by
    rw [complementaryCharFactor_def, ← hfinset]
    exact Finset.noncommProd_toFinset l
      (fun i ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) ^ (j i)) _ hnodup
  rw [hprod, ← List.foldr_reverse, foldr_iterate_list_eq]

/-- **Cayley–Hamilton annihilation identity**: when `A.charpoly` factors as
`∏ i : Fin m, (X - C (lam i)) ^ (j i)`, multiplying `(A - lam k • I) ^ (j k)` by
`complementaryCharFactor A lam j k` yields `0`. -/
theorem pow_sub_mul_complementaryCharFactor_eq_zero {n m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {lam : Fin m → R} {j : Fin m → ℕ}
    (hchar : A.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (lam i)) ^ (j i))
    (k : Fin m) :
    ((A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam k)) ^ (j k)) *
        complementaryCharFactor A lam j k = 0 := by
  have hsplit := (Finset.mul_prod_erase Finset.univ
    (fun i ↦ (Polynomial.X - Polynomial.C (lam i)) ^ (j i)) (Finset.mem_univ k)).symm
  have hch := Matrix.aeval_self_charpoly A
  rw [hchar, hsplit, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    ← complementaryCharFactor_eq_aeval_prod] at hch
  exact hch

/-- When `A.charpoly = ∏ i : Fin m, (X - C (lam i)) ^ (j i)`, for every vector `w : Fin n → R`,
`complementaryCharFactor A lam j k *ᵥ w` lies in
`Module.End.genEigenspace A.mulVecLin (lam k) (j k)`. -/
theorem complementaryCharFactor_mulVec_mem_genEigenspace {n m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {lam : Fin m → R} {j : Fin m → ℕ}
    (hchar : A.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (lam i)) ^ (j i))
    (k : Fin m) (w : Fin n → R) :
    complementaryCharFactor A lam j k *ᵥ w ∈
      Module.End.genEigenspace A.mulVecLin (lam k) (j k) := by
  rw [mem_genEigenspace_mulVecLin_iff, Matrix.mulVec_mulVec,
    pow_sub_mul_complementaryCharFactor_eq_zero hchar k, Matrix.zero_mulVec]

end CayleyHamiltonFilter

/-! ### 2. Direct sum decomposition, exponent preservation, and Main Theorem -/

section MainTheorem

/-- Over any field, if `⨆ μ : K, f.maxGenEigenspace μ = ⊤` and every eigenvalue of `f` appears in
`lam : Fin m → K`, then `⨆ i : Fin m, f.maxGenEigenspace (lam i) = ⊤`. -/
theorem iSup_maxGenEigenspace_eq_top_of_hasEigenvalue {m : ℕ} {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f : Module.End K V} {lam : Fin m → K}
    (hsplit : ⨆ μ : K, f.maxGenEigenspace μ = ⊤)
    (hlam_eig : ∀ μ : K, f.HasEigenvalue μ → ∃ i, lam i = μ) :
    ⨆ i : Fin m, f.maxGenEigenspace (lam i) = ⊤ := by
  rw [eq_top_iff, ← hsplit]
  refine iSup_le fun μ ↦ ?_
  by_cases hbot : f.maxGenEigenspace μ = ⊥
  · rw [hbot]; exact bot_le
  · obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨d, hd⟩ := (Module.End.mem_maxGenEigenspace f μ v).mp hv_mem
    have hgen : f.HasGenEigenvalue μ d :=
      Module.End.HasUnifEigenvector.hasUnifEigenvalue
        ⟨Module.End.mem_genEigenspace_nat.mpr hd, hv_ne⟩
    obtain ⟨i, rfl⟩ := hlam_eig μ (Module.End.hasEigenvalue_of_hasGenEigenvalue hgen)
    exact le_iSup (fun i ↦ f.maxGenEigenspace (lam i)) i

/-- Over an algebraically closed field, if `lam` enumerates the eigenvalues of `A.mulVecLin`,
then `⨆ i : Fin m, Module.End.maxGenEigenspace A.mulVecLin (lam i) = ⊤`. -/
theorem iSup_maxGenEigenspace_eq_top_of_eigenvalues {n m : ℕ} {K : Type*} [Field K]
    [IsAlgClosed K] (A : Matrix (Fin n) (Fin n) K) (lam : Fin m → K)
    (hlam_eig : ∀ μ : K, Module.End.HasEigenvalue A.mulVecLin μ ↔ ∃ i, lam i = μ) :
    ⨆ i : Fin m, Module.End.maxGenEigenspace A.mulVecLin (lam i) = ⊤ :=
  iSup_maxGenEigenspace_eq_top_of_hasEigenvalue
    (Module.End.iSup_maxGenEigenspace_eq_top (A.mulVecLin : Module.End K (Fin n → K)))
    (fun μ h ↦ (hlam_eig μ).mp h)

/-- Over any field, if `⨆ μ, maxGenEigenspace μ = ⊤` and `lam` is injective and covers all
eigenvalues, then `maxGenEigenspace (lam i)` forms an internal direct sum. -/
theorem directSum_isInternal_maxGenEigenspace_of_iSup_eq_top {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) {lam : Fin m → K}
    (hsplit : ⨆ μ : K, Module.End.maxGenEigenspace A.mulVecLin μ = ⊤)
    (hlam_inj : Function.Injective lam)
    (hlam_eig : ∀ μ : K, Module.End.HasEigenvalue A.mulVecLin μ → ∃ i, lam i = μ) :
    DirectSum.IsInternal (fun i : Fin m ↦ Module.End.maxGenEigenspace A.mulVecLin (lam i)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.independent_maxGenEigenspace (A.mulVecLin : Module.End K (Fin n → K))).comp
      hlam_inj) (iSup_maxGenEigenspace_eq_top_of_hasEigenvalue hsplit hlam_eig)

/-- Endomorphism form on finite-dimensional `V` over an algebraically closed field: if `lam` lists
the distinct eigenvalues of `f`, then `V` is the internal direct sum of `f.maxGenEigenspace`. -/
theorem directSum_isInternal_maxGenEigenspace_end {m : ℕ} {K V : Type*} [Field K]
    [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) {lam : Fin m → K} (hlam_inj : Function.Injective lam)
    (hlam_eig : ∀ μ : K, f.HasEigenvalue μ ↔ ∃ i, lam i = μ) :
    DirectSum.IsInternal (fun i : Fin m ↦ f.maxGenEigenspace (lam i)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.independent_maxGenEigenspace f).comp hlam_inj)
    (iSup_maxGenEigenspace_eq_top_of_hasEigenvalue
      (Module.End.iSup_maxGenEigenspace_eq_top f) (fun μ h ↦ (hlam_eig μ).mp h))

/-- Over an algebraically closed field, if `lam` lists the distinct eigenvalues of `A`, then
`Fin n → K` is the internal direct sum of `Module.End.maxGenEigenspace A.mulVecLin (lam i)`. -/
theorem directSum_isInternal_maxGenEigenspace {n m : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) {lam : Fin m → K} (hlam_inj : Function.Injective lam)
    (hlam_eig : ∀ μ : K, Module.End.HasEigenvalue A.mulVecLin μ ↔ ∃ i, lam i = μ) :
    DirectSum.IsInternal (fun i : Fin m ↦ Module.End.maxGenEigenspace A.mulVecLin (lam i)) :=
  directSum_isInternal_maxGenEigenspace_end (A.mulVecLin : Module.End K (Fin n → K)) hlam_inj
    hlam_eig

/-- `Module.End.maxGenEigenspace A.mulVecLin lam` is invariant under `A.mulVecLin`. -/
theorem mapsTo_maxGenEigenspace {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : R) :
    ∀ v ∈ Module.End.maxGenEigenspace A.mulVecLin lam,
      A.mulVecLin v ∈ Module.End.maxGenEigenspace A.mulVecLin lam :=
  fun _ hv ↦ Module.End.mapsTo_maxGenEigenspace_of_comm
    (Commute.refl (A.mulVecLin : Module.End R (Fin n → R))) lam hv

/-- If `u ∈ Module.End.genEigenspace A.mulVecLin lam_i t` and
`u ∉ Module.End.genEigenspace A.mulVecLin lam_i (t - 1)`, then `1 ≤ t`. -/
theorem one_le_of_mem_genEigenspace_of_notMem_pred {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {u : Fin n → R} {lam_i : R} {t : ℕ}
    (hu : u ∈ Module.End.genEigenspace A.mulVecLin lam_i t)
    (hu_prev : u ∉ Module.End.genEigenspace A.mulVecLin lam_i (t - 1)) :
    1 ≤ t := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · exact False.elim (hu_prev (by simpa using hu))
  · exact hpos

/-- Applying `((A - algebraMap K _ lam_h) ^ r)` for any `lam_h ≠ lam_i` and any `r : ℕ` preserves
both membership in `Module.End.genEigenspace A.mulVecLin lam_i t` and non-membership in
`Module.End.genEigenspace A.mulVecLin lam_i (t - 1)`. -/
theorem mem_genEigenspace_and_notMem_pred_of_ne {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) {u : Fin n → K} {lam_i lam_h : K} {t : ℕ}
    (hu : u ∈ Module.End.genEigenspace A.mulVecLin lam_i t)
    (hu_prev : u ∉ Module.End.genEigenspace A.mulVecLin lam_i (t - 1))
    (hne : lam_h ≠ lam_i) (r : ℕ) :
    (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam_h) ^ r) *ᵥ u ∈
        Module.End.genEigenspace A.mulVecLin lam_i t) ∧
      (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam_h) ^ r) *ᵥ u ∉
        Module.End.genEigenspace A.mulVecLin lam_i (t - 1)) := by
  have ht_pos : 1 ≤ t := one_le_of_mem_genEigenspace_of_notMem_pred hu hu_prev
  rw [enat_coe_sub_one t] at hu_prev ⊢
  let N_i : Matrix (Fin n) (Fin n) K := A - algebraMap K (Matrix (Fin n) (Fin n) K) lam_i
  let N_h : Matrix (Fin n) (Fin n) K := A - algebraMap K (Matrix (Fin n) (Fin n) K) lam_h
  have hu_ker : (N_i ^ t) *ᵥ u = 0 := (mem_genEigenspace_mulVecLin_iff A lam_i t u).mp hu
  refine ⟨?_, ?_⟩
  · rw [mem_genEigenspace_mulVecLin_iff, Matrix.mulVec_mulVec,
      ((commute_sub_algebraMap A lam_i lam_h).pow_pow t r).eq, ← Matrix.mulVec_mulVec, hu_ker,
      Matrix.mulVec_zero]
  · intro hmem
    rw [mem_genEigenspace_mulVecLin_iff, Matrix.mulVec_mulVec,
      ((commute_sub_algebraMap A lam_i lam_h).pow_pow (t - 1) r).eq, ← Matrix.mulVec_mulVec] at hmem
    let z : Fin n → K := (N_i ^ (t - 1)) *ᵥ u
    have hz_h : z ∈ Module.End.maxGenEigenspace A.mulVecLin lam_h :=
      Module.End.genEigenspace_le_maximal A.mulVecLin lam_h r
        ((mem_genEigenspace_mulVecLin_iff A lam_h r z).mpr hmem)
    have hz_i : z ∈ Module.End.maxGenEigenspace A.mulVecLin lam_i := by
      refine Module.End.genEigenspace_le_maximal A.mulVecLin lam_i t ?_
      rw [mem_genEigenspace_mulVecLin_iff, Matrix.mulVec_mulVec, ← pow_add, add_comm, pow_add,
        ← Matrix.mulVec_mulVec, hu_ker, Matrix.mulVec_zero]
    have hdisj :=
      Module.End.disjoint_genEigenspace (A.mulVecLin : Module.End K (Fin n → K)) hne ⊤ ⊤
    have hz0 : z = 0 := (Submodule.mem_bot K).mp (hdisj.le_bot ⟨hz_h, hz_i⟩)
    exact hu_prev ((mem_genEigenspace_mulVecLin_iff A lam_i (t - 1) u).mpr hz0)

/-- Over a field, `Module.End.genEigenspace A.mulVecLin μ d` stabilizes at
`Module.End.maxGenEigenspace A.mulVecLin μ` whenever
`d = Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin μ)`. -/
theorem genEigenspace_eq_maxGenEigenspace_of_finrank_eq {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (μ : K) {d : ℕ}
    (hd : Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin μ) = d) :
    Module.End.genEigenspace A.mulVecLin μ d = Module.End.maxGenEigenspace A.mulVecLin μ := by
  let f : Module.End K (Fin n → K) := A.mulVecLin
  apply le_antisymm (f.genEigenspace_le_maximal μ d)
  let W := f.maxGenEigenspace μ
  have hmap : Set.MapsTo (f - algebraMap K (Module.End K (Fin n → K)) μ) W W :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ
  let N_res : Module.End K W := (f - algebraMap K (Module.End K (Fin n → K)) μ).restrict hmap
  have hnil : IsNilpotent N_res :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ hmap
  have hcp : N_res.charpoly = Polynomial.X ^ Module.finrank K W := hnil.charpoly_eq_X_pow_finrank
  have hpow : N_res ^ d = 0 := by rw [← hd]; simpa [hcp] using N_res.aeval_self_charpoly
  intro u hu; rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
  have hres : (((N_res ^ d) ⟨u, hu⟩ : W) : Fin n → K) = 0 := by
    rw [DFunLike.congr_fun hpow ⟨u, hu⟩, LinearMap.zero_apply, Submodule.coe_zero]
  rw [coe_restrict_pow_apply _ W hmap d ⟨u, hu⟩] at hres
  rwa [show f - μ • (1 : Module.End K (Fin n → K)) =
    f - algebraMap K (Module.End K (Fin n → K)) μ by rw [Algebra.algebraMap_eq_smul_one]]

/-- When `j i = Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin (lam i))` for all `i`,
`complementaryCharFactor A lam j k` annihilates `maxGenEigenspace (lam i)` for `i ≠ k`. -/
theorem complementaryCharFactor_mulVec_eq_zero_of_ne {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (lam : Fin m → K) (j : Fin m → ℕ)
    (hj : ∀ i : Fin m, Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin (lam i)) = j i)
    {k i : Fin m} (hik : i ≠ k) {u : Fin n → K}
    (hu : u ∈ Module.End.maxGenEigenspace A.mulVecLin (lam i)) :
    complementaryCharFactor A lam j k *ᵥ u = 0 := by
  have hu_gen : u ∈ Module.End.genEigenspace A.mulVecLin (lam i) (j i) := by
    rwa [genEigenspace_eq_maxGenEigenspace_of_finrank_eq A (lam i) (hj i)]
  have hkill : ((A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam i)) ^ (j i)) *ᵥ u = 0 :=
    (mem_genEigenspace_mulVecLin_iff A (lam i) (j i) u).mp hu_gen
  have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
  have hfac := (Finset.univ.erase k).noncommProd_erase_mul hi_mem
    (fun idx ↦ (A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam idx)) ^ (j idx))
    (fun i₁ _ i₂ _ _ ↦ (commute_sub_algebraMap A (lam i₁) (lam i₂)).pow_pow (j i₁) (j i₂))
  rw [complementaryCharFactor_def, ← hfac, ← Matrix.mulVec_mulVec, hkill, Matrix.mulVec_zero]

/-- On `∑ i, w_comp i` with `w_comp i ∈ maxGenEigenspace (lam i)`, `complementaryCharFactor`
annihilates all summands `i ≠ k` and leaves `complementaryCharFactor A lam j k *ᵥ w_comp k`. -/
theorem complementaryCharFactor_mulVec_sum_eq {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (lam : Fin m → K) (j : Fin m → ℕ)
    (hj : ∀ i : Fin m, Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin (lam i)) = j i)
    (w_comp : Fin m → Fin n → K)
    (hw_comp : ∀ i : Fin m, w_comp i ∈ Module.End.maxGenEigenspace A.mulVecLin (lam i))
    (k : Fin m) :
    complementaryCharFactor A lam j k *ᵥ (∑ i : Fin m, w_comp i) =
      complementaryCharFactor A lam j k *ᵥ w_comp k := by
  rw [Matrix.mulVec_sum, Finset.sum_eq_single k]
  · exact fun i _ hik ↦ complementaryCharFactor_mulVec_eq_zero_of_ne A lam j hj hik (hw_comp i)
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ k))

/-- Every `Module.End.maxGenEigenspace A.mulVecLin μ` is invariant under
`complementaryCharFactor A lam j k *ᵥ ·`. -/
theorem complementaryCharFactor_mapsTo_maxGenEigenspace {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (lam : Fin m → R) (j : Fin m → ℕ) (k : Fin m) (μ : R) :
    ∀ u ∈ Module.End.maxGenEigenspace A.mulVecLin μ,
      complementaryCharFactor A lam j k *ᵥ u ∈ Module.End.maxGenEigenspace A.mulVecLin μ := by
  rw [complementaryCharFactor_def]
  refine Finset.noncommProd_induction (Finset.univ.erase k)
    (fun i ↦ (A - algebraMap R (Matrix (Fin n) (Fin n) R) (lam i)) ^ (j i))
    (fun i₁ _ i₂ _ _ ↦ (commute_sub_algebraMap A (lam i₁) (lam i₂)).pow_pow (j i₁) (j i₂))
    (fun M : Matrix (Fin n) (Fin n) R ↦ ∀ u ∈ Module.End.maxGenEigenspace A.mulVecLin μ,
      M *ᵥ u ∈ Module.End.maxGenEigenspace A.mulVecLin μ)
    (fun M₁ M₂ h₁ h₂ u hu ↦ by rw [← Matrix.mulVec_mulVec]; exact h₁ _ (h₂ u hu))
    (fun u hu ↦ by simpa using hu) (fun i _ u hu ↦ ?_)
  rw [sub_algebraMap_pow_mulVec_eq_pow_apply, ← Algebra.algebraMap_eq_smul_one]
  exact invariant_sub_algebraMap_pow (A.mulVecLin : Module.End R (Fin n → R))
    (Module.End.maxGenEigenspace A.mulVecLin μ) (mapsTo_maxGenEigenspace A μ) (lam i) (j i) u hu

/-- Under `DirectSum.IsInternal` and `hj : ∀ i, finrank K (maxGenEigenspace (lam i)) = j i`, for
every `u ∈ maxGenEigenspace (lam k)` and `s : ℕ`, `complementaryCharFactor A lam j k` preserves
exact annihilation by `(A - lam k • I) ^ s`. -/
theorem pow_sub_mulVec_complementaryCharFactor_eq_zero_iff {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {lam : Fin m → K} {j : Fin m → ℕ}
    (hds : DirectSum.IsInternal (fun i : Fin m ↦ Module.End.maxGenEigenspace A.mulVecLin (lam i)))
    (hj : ∀ i : Fin m, Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin (lam i)) = j i)
    (k : Fin m) {u : Fin n → K} (hu : u ∈ Module.End.maxGenEigenspace A.mulVecLin (lam k))
    (s : ℕ) :
    ((A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam k)) ^ s) *ᵥ
        (complementaryCharFactor A lam j k *ᵥ u) = 0 ↔
      ((A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam k)) ^ s) *ᵥ u = 0 := by
  let f : Module.End K (Fin n → K) := A.mulVecLin
  simp_rw [← mem_genEigenspace_mulVecLin_iff]
  let P (M : Matrix (Fin n) (Fin n) K) : Prop :=
    ∀ v ∈ f.maxGenEigenspace (lam k), M *ᵥ v ∈ f.maxGenEigenspace (lam k) ∧
      ∀ q : ℕ, M *ᵥ v ∈ f.genEigenspace (lam k) q ↔ v ∈ f.genEigenspace (lam k) q
  suffices hP : P (complementaryCharFactor A lam j k) from (hP u hu).2 s
  rw [complementaryCharFactor_def]
  refine Finset.noncommProd_induction (Finset.univ.erase k)
    (fun i ↦ (A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam i)) ^ (j i))
    (fun i₁ _ i₂ _ _ ↦ (commute_sub_algebraMap A (lam i₁) (lam i₂)).pow_pow (j i₁) (j i₂)) P
    (fun M₁ M₂ h₁ h₂ v hv ↦ by
      rw [← Matrix.mulVec_mulVec]
      exact ⟨(h₁ _ (h₂ v hv).1).1, fun q ↦ ((h₁ _ (h₂ v hv).1).2 q).trans ((h₂ v hv).2 q)⟩)
    (fun v hv ↦ by simp [hv]) (fun i hi v hv ↦ ?_)
  have hik : i ≠ k := (Finset.mem_erase.mp hi).1
  have hinv : ((A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam i)) ^ (j i)) *ᵥ v ∈
      f.maxGenEigenspace (lam k) := by
    rw [sub_algebraMap_pow_mulVec_eq_pow_apply, ← Algebra.algebraMap_eq_smul_one]
    exact invariant_sub_algebraMap_pow f (f.maxGenEigenspace (lam k))
      (mapsTo_maxGenEigenspace A (lam k)) (lam i) (j i) v hv
  refine ⟨hinv, fun q ↦ ?_⟩
  by_cases hlam : lam i = lam k
  · have hdisj : Disjoint (f.maxGenEigenspace (lam i)) (f.maxGenEigenspace (lam k)) :=
      hds.submodule_iSupIndep.pairwiseDisjoint hik
    rw [hlam, disjoint_self] at hdisj
    have hji : j i = 0 := by
      have hj' : Module.finrank K (f.maxGenEigenspace (lam i)) = j i := hj i
      rw [← hj', hlam, hdisj, finrank_bot]
    simp [hji]
  · refine ⟨fun hmem ↦ ?_, fun hvq ↦ ?_⟩
    · by_contra hv_not
      classical
      have hex : ∃ d : ℕ, v ∈ f.genEigenspace (lam k) d := by
        obtain ⟨d, hd⟩ := (Module.End.mem_maxGenEigenspace f (lam k) v).mp hv
        exact ⟨d, Module.End.mem_genEigenspace_nat.mpr hd⟩
      let t : ℕ := Nat.find hex
      have ht_spec : v ∈ f.genEigenspace (lam k) t := Nat.find_spec hex
      have hqt : q < t := by
        by_contra! hle
        exact hv_not ((f.genEigenspace (lam k)).monotone (by exact_mod_cast hle) ht_spec)
      have ht_prev' : v ∉ f.genEigenspace (lam k) ((t : ℕ∞) - 1) := by
        rw [enat_coe_sub_one t]; exact Nat.find_min hex (by omega)
      have hlem4 := (mem_genEigenspace_and_notMem_pred_of_ne A ht_spec ht_prev' hlam (j i)).2
      change _ ∉ f.genEigenspace (lam k) ((t : ℕ∞) - 1) at hlem4
      rw [enat_coe_sub_one t] at hlem4
      exact hlem4
        ((f.genEigenspace (lam k)).monotone (by exact_mod_cast (by omega : q ≤ t - 1)) hmem)
    · change _ ∈ Module.End.genEigenspace A.mulVecLin (lam k) q at hvq ⊢
      rw [mem_genEigenspace_mulVecLin_iff] at hvq ⊢
      rw [Matrix.mulVec_mulVec, ((commute_sub_algebraMap A (lam k) (lam i)).pow_pow q (j i)).eq,
        ← Matrix.mulVec_mulVec, hvq, Matrix.mulVec_zero]

/-- **Main Theorem (component formulation)**: under an internal direct sum decomposition of
`Fin n → K` into `Module.End.maxGenEigenspace A.mulVecLin (lam i)` of dimensions `j i`,
`B = complementaryCharFactor A lam j k` stabilizes `genEigenspace (lam i) (j i)`, annihilates
off-`k` components `w_comp i` (`i ≠ k`), maps `maxGenEigenspace (lam k)` into itself, sends
`w = ∑ i, w_comp i` into `genEigenspace (lam k) (j k)`, and preserves exact and minimal positive
annihilating exponents of `w_comp k`. -/
theorem main_theorem {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (lam : Fin m → K) (j : Fin m → ℕ)
    (hds : DirectSum.IsInternal (fun i : Fin m ↦ Module.End.maxGenEigenspace A.mulVecLin (lam i)))
    (hj : ∀ i : Fin m, Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin (lam i)) = j i)
    (w_comp : Fin m → Fin n → K)
    (hw_comp : ∀ i : Fin m, w_comp i ∈ Module.End.maxGenEigenspace A.mulVecLin (lam i))
    (k : Fin m) :
    let w : Fin n → K := ∑ i : Fin m, w_comp i
    let B : Matrix (Fin n) (Fin n) K := complementaryCharFactor A lam j k
    let N : Matrix (Fin n) (Fin n) K := A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam k)
    (∀ i : Fin m, Module.End.genEigenspace A.mulVecLin (lam i) (j i) =
        Module.End.maxGenEigenspace A.mulVecLin (lam i)) ∧
      ((∀ i : Fin m, i ≠ k → B *ᵥ w_comp i = 0) ∧ B *ᵥ w = B *ᵥ w_comp k) ∧
      ((∀ u ∈ Module.End.maxGenEigenspace A.mulVecLin (lam k),
          B *ᵥ u ∈ Module.End.maxGenEigenspace A.mulVecLin (lam k)) ∧
        B *ᵥ w ∈ Module.End.genEigenspace A.mulVecLin (lam k) (j k)) ∧
      (∀ s : ℕ, (N ^ s) *ᵥ (B *ᵥ w) = 0 ↔ (N ^ s) *ᵥ (w_comp k) = 0) ∧
      (∀ t : ℕ,
        (0 < t ∧ (N ^ t) *ᵥ (w_comp k) = 0 ∧ ∀ s : ℕ, 0 < s → s < t → (N ^ s) *ᵥ (w_comp k) ≠ 0) ↔
        (0 < t ∧ (N ^ t) *ᵥ (B *ᵥ w) = 0 ∧ ∀ s : ℕ, 0 < s → s < t → (N ^ s) *ᵥ (B *ᵥ w) ≠ 0)) := by
  intro w B N
  have hstab := fun i ↦ genEigenspace_eq_maxGenEigenspace_of_finrank_eq A (lam i) (hj i)
  have hoff : ∀ i : Fin m, i ≠ k → B *ᵥ w_comp i = 0 :=
    fun i hik ↦ complementaryCharFactor_mulVec_eq_zero_of_ne A lam j hj hik (hw_comp i)
  have hBw := complementaryCharFactor_mulVec_sum_eq A lam j hj w_comp hw_comp k
  have hinv := complementaryCharFactor_mapsTo_maxGenEigenspace A lam j k (lam k)
  have hmem_jk : B *ᵥ w ∈ Module.End.genEigenspace A.mulVecLin (lam k) (j k) := by
    rw [hstab k, hBw]; exact hinv (w_comp k) (hw_comp k)
  have hexp : ∀ s : ℕ, (N ^ s) *ᵥ (B *ᵥ w) = 0 ↔ (N ^ s) *ᵥ (w_comp k) = 0 := fun s ↦ by
    rw [hBw]; exact pow_sub_mulVec_complementaryCharFactor_eq_zero_iff hds hj k (hw_comp k) s
  refine ⟨hstab, ⟨hoff, hBw⟩, ⟨hinv, hmem_jk⟩, hexp, fun t ↦ ?_⟩
  simp_rw [ne_eq, hexp]

/-- Jordan-chain consequence of the Main Theorem: when `w_comp k ≠ 0` and `t` is the minimal
positive integer annihilating `w_comp k` under `(A - lam k • I) ^ t`, `B *ᵥ w` generates a Jordan
chain of index `t - 1` (length `t`). -/
theorem isJordanChain_complementaryCharFactor_of_min_pos {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {lam : Fin m → K} {j : Fin m → ℕ}
    (hds : DirectSum.IsInternal (fun i : Fin m ↦ Module.End.maxGenEigenspace A.mulVecLin (lam i)))
    (hj : ∀ i : Fin m, Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin (lam i)) = j i)
    {w_comp : Fin m → Fin n → K}
    (hw_comp : ∀ i : Fin m, w_comp i ∈ Module.End.maxGenEigenspace A.mulVecLin (lam i))
    {k : Fin m} (hw_ne : w_comp k ≠ 0) {t : ℕ} (ht_pos : 0 < t)
    (ht_zero : ((A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam k)) ^ t) *ᵥ (w_comp k) = 0)
    (ht_min : ∀ s : ℕ, 0 < s → s < t →
      ((A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam k)) ^ s) *ᵥ (w_comp k) ≠ 0) :
    IsJordanChain A (lam k)
      (complementaryCharFactor A lam j k *ᵥ (∑ i : Fin m, w_comp i)) (t - 1) := by
  obtain ⟨_, _, _, hexp, _⟩ := main_theorem A lam j hds hj w_comp hw_comp k
  rw [isJordanChain_def, Nat.sub_add_cancel ht_pos]
  refine ⟨fun s hs ↦ ?_, (hexp t).mpr ht_zero⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · intro h0
    have hw0 := (hexp 0).mp h0
    simp only [pow_zero, Matrix.one_mulVec] at hw0; exact hw_ne hw0
  · exact fun h0 ↦ ht_min s hs_pos (by omega) ((hexp s).mp h0)

/-- **Main Theorem (basis expansion formulation)**: given bases `g i` of
`Module.End.maxGenEigenspace A.mulVecLin (lam i)` indexed by `Fin (j i)` and coordinates
`a : ∀ i, Fin (j i) → K`, letting `w_comp i = ∑ r, a i r • g i r`, `w = ∑ i, w_comp i`, and
`B = complementaryCharFactor A lam j k`, all six conclusions of the Main Theorem hold. -/
theorem main_theorem_basis {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (lam : Fin m → K) (j : Fin m → ℕ)
    (hds : DirectSum.IsInternal (fun i : Fin m ↦ Module.End.maxGenEigenspace A.mulVecLin (lam i)))
    (g : ∀ i : Fin m, Module.Basis (Fin (j i)) K (Module.End.maxGenEigenspace A.mulVecLin (lam i)))
    (a : ∀ i : Fin m, Fin (j i) → K) (k : Fin m) :
    let w_comp : Fin m → Fin n → K := fun i ↦ ∑ r : Fin (j i), a i r • (g i r : Fin n → K)
    let w : Fin n → K := ∑ i : Fin m, w_comp i
    let B : Matrix (Fin n) (Fin n) K := complementaryCharFactor A lam j k
    let N : Matrix (Fin n) (Fin n) K := A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam k)
    (∀ i : Fin m, Module.End.genEigenspace A.mulVecLin (lam i) (j i) =
        Module.End.maxGenEigenspace A.mulVecLin (lam i)) ∧
      ((∀ i : Fin m, i ≠ k → B *ᵥ w_comp i = 0) ∧ B *ᵥ w = B *ᵥ w_comp k) ∧
      ((∀ u ∈ Module.End.maxGenEigenspace A.mulVecLin (lam k),
          B *ᵥ u ∈ Module.End.maxGenEigenspace A.mulVecLin (lam k)) ∧
        B *ᵥ w ∈ Module.End.genEigenspace A.mulVecLin (lam k) (j k)) ∧
      (∀ s : ℕ, (N ^ s) *ᵥ (B *ᵥ w) = 0 ↔ (N ^ s) *ᵥ (w_comp k) = 0) ∧
      (∀ t : ℕ,
        (0 < t ∧ (N ^ t) *ᵥ (w_comp k) = 0 ∧ ∀ s : ℕ, 0 < s → s < t → (N ^ s) *ᵥ (w_comp k) ≠ 0) ↔
        (0 < t ∧ (N ^ t) *ᵥ (B *ᵥ w) = 0 ∧ ∀ s : ℕ, 0 < s → s < t → (N ^ s) *ᵥ (B *ᵥ w) ≠ 0)) ∧
      (∀ t : ℕ, w_comp k ≠ 0 → 0 < t → (N ^ t) *ᵥ (w_comp k) = 0 →
        (∀ s : ℕ, 0 < s → s < t → (N ^ s) *ᵥ (w_comp k) ≠ 0) →
        IsJordanChain A (lam k) (B *ᵥ w) (t - 1)) := by
  intro w_comp w B N
  have hj : ∀ i : Fin m,
      Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin (lam i)) = j i :=
    fun i ↦ (Module.finrank_eq_card_basis (g i)).trans (Fintype.card_fin (j i))
  have hw_comp : ∀ i : Fin m, w_comp i ∈ Module.End.maxGenEigenspace A.mulVecLin (lam i) :=
    fun i ↦ Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ (a i r) (g i r).2
  obtain ⟨h1, h2, h3, h4, h5⟩ := main_theorem A lam j hds hj w_comp hw_comp k
  exact ⟨h1, h2, h3, h4, h5, fun _ hne hpos hz hmin ↦
    isJordanChain_complementaryCharFactor_of_min_pos hds hj hw_comp hne hpos hz hmin⟩

private theorem jordanChainBasis_pow_eq_zero_and_pred_ne_zero {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] {g : Module.End K V} (c : g.JordanChainBasis ι) {i_max : ι}
    (hmax : ∀ idx : ι, c.len idx ≤ c.len i_max) {uk : V}
    (hcoord : c.basis.repr uk ⟨i_max, ⟨0, c.len_pos i_max⟩⟩ ≠ 0) :
    g ^ c.len i_max = 0 ∧ (g ^ (c.len i_max - 1)) uk ≠ 0 := by
  classical
  let r_max : ℕ := c.len i_max
  have hr_pos : 0 < r_max := c.len_pos i_max
  refine ⟨c.basis.ext fun ⟨idx, q⟩ ↦ ?_, fun hzero ↦ ?_⟩
  · have hlen_le : c.len idx ≤ r_max := hmax idx
    rw [c.pow_apply_basis, LinearMap.zero_apply, dite_eq_right_iff]; intro hlt; omega
  · let p₀ : Σ idx : ι, Fin (c.len idx) := ⟨i_max, ⟨0, hr_pos⟩⟩
    let p_end : Σ idx : ι, Fin (c.len idx) := ⟨i_max, ⟨r_max - 1, by omega⟩⟩
    have hφ : (c.basis.coord p_end).comp (g ^ (r_max - 1)) = c.basis.coord p₀ := by
      refine c.basis.ext fun ⟨idx, q⟩ ↦ ?_
      rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
        c.pow_apply_basis (r_max - 1) idx q, c.basis.repr_self]
      have hlen_le : c.len idx ≤ r_max := hmax idx
      split_ifs with hlt
      · rw [c.basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hidx : idx = i_max
        · subst hidx
          have hq0 : (q : ℕ) = 0 := by omega
          have heq1 : (⟨idx, ⟨(q : ℕ) + (r_max - 1), hlt⟩⟩ : Σ j : ι, Fin (c.len j)) = p_end := by
            dsimp [p_end]; congr 1; exact Fin.ext (by dsimp; omega)
          have heq2 : (⟨idx, q⟩ : Σ j : ι, Fin (c.len j)) = p₀ := by
            dsimp [p₀]; congr 1; exact Fin.ext hq0
          simp [heq1, heq2]
        · have hne1 : (⟨idx, ⟨(q : ℕ) + (r_max - 1), hlt⟩⟩ : Σ j : ι, Fin (c.len j)) ≠ p_end :=
            fun h ↦ hidx (congrArg Sigma.fst h)
          have hne2 : (⟨idx, q⟩ : Σ j : ι, Fin (c.len j)) ≠ p₀ :=
            fun h ↦ hidx (congrArg Sigma.fst h)
          simp [hne1, hne2]
      · rw [map_zero, Finsupp.zero_apply, Finsupp.single_apply]
        have hne2 : (⟨idx, q⟩ : Σ j : ι, Fin (c.len j)) ≠ p₀ := by
          intro heq
          have hfst : idx = i_max := congrArg Sigma.fst heq
          subst hfst
          have hsnd : (q : ℕ) = 0 := congrArg (fun x : Σ j : ι, Fin (c.len j) ↦ (x.2 : ℕ)) heq
          dsimp [r_max] at hlt; omega
        simp [hne2]
    have heval := DFunLike.congr_fun hφ uk
    rw [LinearMap.comp_apply, hzero, map_zero, Module.Basis.coord_apply] at heval
    exact hcoord heval.symm

/-- **Maximal Jordan Chain Extraction Theorem**: if `c` is a `Module.End.JordanChainBasis` for the
restriction of `A.mulVecLin - lam k • 1` to `Module.End.maxGenEigenspace A.mulVecLin (lam k)`,
`i_max` is a chain index of maximal length in `c`, and `w_comp k` has non-zero coordinate on the
chain head `c.basis ⟨i_max, 0⟩`, then `complementaryCharFactor A lam j k *ᵥ (∑ i, w_comp i)`
generates a maximal Jordan chain of index `c.len i_max - 1` (length `c.len i_max`). -/
theorem isMaximalJordanChain_complementaryCharFactor_of_coord_ne_zero {n m : ℕ} {K : Type*}
    [Field K] {A : Matrix (Fin n) (Fin n) K} {lam : Fin m → K} {j : Fin m → ℕ}
    (hds : DirectSum.IsInternal (fun i : Fin m ↦ Module.End.maxGenEigenspace A.mulVecLin (lam i)))
    (hj : ∀ i : Fin m, Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin (lam i)) = j i)
    (k : Fin m)
    {hmap : ∀ x ∈ Module.End.maxGenEigenspace A.mulVecLin (lam k),
      ((A.mulVecLin : Module.End K (Fin n → K)) -
        algebraMap K (Module.End K (Fin n → K)) (lam k)) x ∈
        Module.End.maxGenEigenspace A.mulVecLin (lam k)}
    {ι : Type*}
    (c : Module.End.JordanChainBasis
      (((A.mulVecLin : Module.End K (Fin n → K)) -
        algebraMap K (Module.End K (Fin n → K)) (lam k)).restrict hmap) ι)
    {i_max : ι} (hmax : ∀ idx : ι, c.len idx ≤ c.len i_max) {w_comp : Fin m → Fin n → K}
    (hw_comp : ∀ i : Fin m, w_comp i ∈ Module.End.maxGenEigenspace A.mulVecLin (lam i))
    (hcoord : c.basis.repr ⟨w_comp k, hw_comp k⟩ ⟨i_max, ⟨0, c.len_pos i_max⟩⟩ ≠ 0) :
    IsMaximalJordanChain A (lam k)
      (complementaryCharFactor A lam j k *ᵥ (∑ i : Fin m, w_comp i)) (c.len i_max - 1) := by
  obtain ⟨hNk_pow, hNk_ne⟩ := jordanChainBasis_pow_eq_zero_and_pred_ne_zero c hmax hcoord
  have hr_pos : 0 < c.len i_max := c.len_pos i_max
  let f : Module.End K (Fin n → K) := A.mulVecLin
  let W : Submodule K (Fin n → K) := f.maxGenEigenspace (lam k)
  let N_res : Module.End K W :=
    (f - algebraMap K (Module.End K (Fin n → K)) (lam k)).restrict hmap
  have hstab : f.genEigenspace (lam k) (c.len i_max : ℕ) = W := by
    apply le_antisymm (f.genEigenspace_le_maximal (lam k) (c.len i_max))
    intro u hu
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
    have hres : (((N_res ^ c.len i_max) ⟨u, hu⟩ : W) : Fin n → K) = 0 := by
      have hpow0 : (N_res ^ c.len i_max) ⟨u, hu⟩ = 0 := DFunLike.congr_fun hNk_pow ⟨u, hu⟩
      rw [hpow0, Submodule.coe_zero]
    rw [coe_restrict_pow_apply _ W hmap (c.len i_max) ⟨u, hu⟩] at hres
    rwa [show f - lam k • (1 : Module.End K (Fin n → K)) =
      f - algebraMap K (Module.End K (Fin n → K)) (lam k) by rw [Algebra.algebraMap_eq_smul_one]]
  have hdk_not : w_comp k ∉ f.genEigenspace (lam k) ((c.len i_max - 1 : ℕ) : ℕ∞) := by
    intro hmem
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker,
      show f - lam k • (1 : Module.End K (Fin n → K)) =
        f - algebraMap K (Module.End K (Fin n → K)) (lam k) by
        rw [Algebra.algebraMap_eq_smul_one]] at hmem
    refine hNk_ne (Subtype.ext ?_)
    rw [coe_restrict_pow_apply _ W hmap (c.len i_max - 1) ⟨w_comp k, hw_comp k⟩]
    exact hmem
  let v_proj : Fin n → K := complementaryCharFactor A lam j k *ᵥ w_comp k
  have hv_mem : v_proj ∈ Module.End.maxGenEigenspace A.mulVecLin (lam k) :=
    complementaryCharFactor_mapsTo_maxGenEigenspace A lam j k (lam k) (w_comp k) (hw_comp k)
  have hv_not : v_proj ∉ Module.End.genEigenspace A.mulVecLin (lam k) (c.len i_max - 1) := by
    intro hmem
    rw [enat_coe_sub_one, mem_genEigenspace_mulVecLin_iff] at hmem
    have hzero' : ((A - algebraMap K (Matrix (Fin n) (Fin n) K) (lam k)) ^ (c.len i_max - 1)) *ᵥ
        (w_comp k) = 0 :=
      (pow_sub_mulVec_complementaryCharFactor_eq_zero_iff hds hj k (hw_comp k)
        (c.len i_max - 1)).mp hmem
    exact hdk_not ((mem_genEigenspace_mulVecLin_iff A (lam k) (c.len i_max - 1) (w_comp k)).mpr
      hzero')
  have hstab_succ :
      Module.End.genEigenspace A.mulVecLin (lam k) (((c.len i_max - 1 : ℕ) : ℕ∞) + 1) =
        Module.End.maxGenEigenspace A.mulVecLin (lam k) := by
    rw [enat_coe_pred_add_one hr_pos]
    exact hstab
  rw [isMaximalJordanChain_iff, complementaryCharFactor_mulVec_sum_eq A lam j hj w_comp hw_comp k]
  exact ⟨hv_mem, hv_not, hstab_succ⟩

end MainTheorem

end Papers.arxiv_2203_00177
