module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v2),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.HypergraphCyclomatic
public import TauCeti.Analysis.Matrix.HermitianSignature.Basic

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Inertia and Cauchy Interlacing for Signed Hypergraphs

This module formalizes Hermitian inertia indices, Fiedler's partitioned matrix inertia lemma
(Lemma 5.7, repaired with `u ⬝ᵥ a ≠ 0`, plus a concrete `2 × 2` counterexample showing `a ≠ 0`
alone is insufficient), and principal-submatrix Cauchy interlacing for `normLaplacian` (Lemma 5.9,
together with a `4`-vertex rank-`3` counterexample showing weak vertex deletion of Definition 5.5
does not satisfy interlacing in general).

## Main declarations

- `SignedHypergraph.posInertia`, `SignedHypergraph.negInertia`,
  `SignedHypergraph.posInertia_congr`, `SignedHypergraph.posInertia_fromBlocks_zero`:
  positive and negative Hermitian inertia indices, Sylvester's law of inertia, and block
  additivity.
- `SignedHypergraph.fiedler_partitioned_inertia`,
  `SignedHypergraph.fiedler_partitioned_inertia_counterexample`: Fiedler's partitioned matrix
  inertia lemma (Lemma 5.7, repaired with `u ⬝ᵥ a ≠ 0`, plus a `2 × 2` counterexample).
- `SignedHypergraph.eigenvalues_submatrix_interlace`,
  `SignedHypergraph.weakDelete_interlace_counterexample`: Cauchy interlacing for principal
  submatrices of `normLaplacian` (Lemma 5.9) and a rank-`3` counterexample for weak deletion.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v2`):
  - Lemma 5.7: `SignedHypergraph.fiedler_partitioned_inertia`,
    `SignedHypergraph.fiedler_partitioned_inertia_counterexample`.
  - Lemma 5.9: `SignedHypergraph.eigenvalues_submatrix_interlace`,
    `SignedHypergraph.weakDelete_interlace_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for verified counterexamples and repairs to Lemma 5.7
(`aᵀ u ≠ 0` hypothesis) and Lemma 5.9 (weak vertex deletion in rank `≥ 3` via Definition 5.5).
-/

@[expose] public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset InnerProductSpace Matrix

namespace SignedHypergraph

/-! ### 1. Hermitian Inertia Indices, Sylvester's Law, and Block Sums -/

section Inertia

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Positive index of inertia of a real Hermitian matrix `A`: number of strictly positive
eigenvalues counted with multiplicity. -/
noncomputable def posInertia {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℕ := by
  classical exact #{i : ι | 0 < hA.eigenvalues i}

/-- Negative index of inertia of a real Hermitian matrix `A`: number of strictly negative
eigenvalues counted with multiplicity. -/
noncomputable def negInertia {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℕ := by
  classical exact #{i : ι | hA.eigenvalues i < 0}

lemma posInertia_def [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posInertia hA = #{i : ι | 0 < hA.eigenvalues i} := by
  rw [posInertia]; congr!

lemma negInertia_def [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    negInertia hA = #{i : ι | hA.eigenvalues i < 0} := by
  rw [negInertia]; congr!

theorem signature_eq_posInertia_sub_negInertia {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    hA.signature = (posInertia hA : ℤ) - (negInertia hA : ℤ) := by
  classical
  rw [hA.signature_def, posInertia_def, negInertia_def, Finset.card_filter, Finset.card_filter,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
  · simp [h, asymm h]
  · simp [h]
  · simp [h, h.not_gt]

theorem posInertia_add_negInertia_eq_rank {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    posInertia hA + negInertia hA = A.rank := by
  classical
  rw [posInertia_def, negInertia_def, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  · rw [Finset.disjoint_filter]
    exact fun _ _ hpos hneg ↦ lt_asymm hpos hneg

theorem two_mul_posInertia {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (2 * posInertia hA : ℤ) = A.rank + hA.signature := by
  have hsig := signature_eq_posInertia_sub_negInertia hA
  have hrk := posInertia_add_negInertia_eq_rank hA
  omega

theorem two_mul_negInertia {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (2 * negInertia hA : ℤ) = A.rank - hA.signature := by
  have hsig := signature_eq_posInertia_sub_negInertia hA
  have hrk := posInertia_add_negInertia_eq_rank hA
  omega

theorem posInertia_congr_eq {A B : Matrix ι ι ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posInertia hA = posInertia hB := by
  subst h; rfl

theorem negInertia_congr_eq {A B : Matrix ι ι ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    negInertia hA = negInertia hB := by
  subst h; rfl

theorem posInertia_neg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posInertia hA.neg = negInertia hA := by
  have h1 := two_mul_posInertia hA.neg
  have h2 := two_mul_negInertia hA
  rw [Matrix.rank_neg, hA.signature_neg] at h1
  omega

theorem negInertia_neg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    negInertia hA.neg = posInertia hA := by
  have h1 := two_mul_negInertia hA.neg
  have h2 := two_mul_posInertia hA
  rw [Matrix.rank_neg, hA.signature_neg] at h1
  omega

/-- **Sylvester's law of inertia**: congruence `P * A * Pᴴ` by an invertible matrix `P` preserves
`posInertia`. -/
theorem posInertia_congr [DecidableEq ι] {A P : Matrix ι ι ℝ} (hP : IsUnit P.det)
    (hA : A.IsHermitian) :
    posInertia (Matrix.isHermitian_mul_mul_conjTranspose P hA) = posInertia hA := by
  have hPH : IsUnit Pᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP.star
  have hrk : (P * A * Pᴴ).rank = A.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hPH,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]
  have hsig : (Matrix.isHermitian_mul_mul_conjTranspose P hA).signature = hA.signature :=
    hA.signature_congr hP
  have h1 := two_mul_posInertia (Matrix.isHermitian_mul_mul_conjTranspose P hA)
  have h2 := two_mul_posInertia hA
  omega

theorem posInertia_congr_left_transpose [DecidableEq ι] {A P : Matrix ι ι ℝ} (hP : IsUnit P.det)
    (hA : A.IsHermitian) :
    posInertia (Matrix.isHermitian_conjTranspose_mul_mul P hA) = posInertia hA := by
  have hPT : IsUnit Pᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP.star
  have heq : Pᴴ * A * P = Pᴴ * A * (Pᴴ)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [posInertia_congr_eq heq _ (Matrix.isHermitian_mul_mul_conjTranspose Pᴴ hA)]
  exact posInertia_congr hPT hA

theorem posInertia_submatrix_equiv (e : ι ≃ κ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posInertia (hA.submatrix e.symm) = posInertia hA := by
  classical
  have hrk : (A.submatrix e.symm e.symm).rank = A.rank := Matrix.rank_submatrix A e.symm e.symm
  have hsig : (hA.submatrix e.symm).signature = hA.signature :=
    hA.signature_submatrix_equiv_self e
  have h1 := two_mul_posInertia (hA.submatrix e.symm)
  have h2 := two_mul_posInertia hA
  omega

private lemma rank_fromBlocks_zero {l m n o : Type*} [Fintype n] [Fintype o]
    (A : Matrix l n ℝ) (B : Matrix m o ℝ) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let eKer : LinearMap.ker (Matrix.fromBlocks A 0 0 B).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker A.mulVecLin × LinearMap.ker B.mulVecLin :=
    { toFun := fun ⟨x, hx⟩ ↦
        (⟨x ∘ Sum.inl, by
          rw [LinearMap.mem_ker, ← Sum.elim_comp_inl_inr x, Matrix.mulVecLin_apply,
            Matrix.fromBlocks_mulVec] at hx
          rw [LinearMap.mem_ker]
          ext i
          simpa using congrFun hx (.inl i)⟩,
         ⟨x ∘ Sum.inr, by
          rw [LinearMap.mem_ker, ← Sum.elim_comp_inl_inr x, Matrix.mulVecLin_apply,
            Matrix.fromBlocks_mulVec] at hx
          rw [LinearMap.mem_ker]
          ext j
          simpa using congrFun hx (.inr j)⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨Sum.elim u v, by
        rw [LinearMap.mem_ker] at hu hv ⊢
        rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec]
        change A *ᵥ u = 0 at hu
        change B *ᵥ v = 0 at hv
        simp [hu, hv]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Sum.elim_comp_inl_inr x)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> rfl }
  have hnull : Module.finrank ℝ (LinearMap.ker (Matrix.fromBlocks A 0 0 B).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker B.mulVecLin) := by
    rw [eKer.finrank_eq, Module.finrank_prod]
  have hsumAB := LinearMap.finrank_range_add_finrank_ker (Matrix.fromBlocks A 0 0 B).mulVecLin
  have hsumA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hsumB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrkAB : (Matrix.fromBlocks A 0 0 B).rank =
      Module.finrank ℝ (LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin) := rfl
  have hrkA : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
  have hrkB : B.rank = Module.finrank ℝ (LinearMap.range B.mulVecLin) := rfl
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at hsumAB hsumA hsumB
  omega

end Inertia

section InertiaFromBlocks

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem posInertia_fromBlocks_zero
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posInertia (hA.fromBlocks Matrix.conjTranspose_zero hB) = posInertia hA + posInertia hB := by
  classical
  have h1 := two_mul_posInertia (hA.fromBlocks Matrix.conjTranspose_zero hB)
  have h2 := two_mul_posInertia hA
  have h3 := two_mul_posInertia hB
  rw [rank_fromBlocks_zero, hA.signature_fromBlocks_zero hB] at h1
  omega

end InertiaFromBlocks

section InertiaEigen

variable {ι : Type*} [Fintype ι]

theorem posInertia_eq_card_eigenvaluesInc [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    posInertia hA = #{i : Fin (Fintype.card ι) | 0 < hA.eigenvaluesInc i} := by
  rw [posInertia_def]
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine Finset.card_bij (fun i _ ↦ (e.symm i).rev) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective (Fin.rev_injective h)) (fun k hk ↦ ⟨e k.rev, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev]
    exact hi
  · have hk' : 0 < hA.eigenvalues₀ k.rev := by
      have hmem := (Finset.mem_filter.mp hk).2
      rwa [Matrix.IsHermitian.eigenvaluesInc_def] at hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Matrix.IsHermitian.eigenvalues, e]⟩

end InertiaEigen

section InertiaMore

variable {ι : Type*} [Fintype ι]

theorem posInertia_diagonal_one_by_one (c : ℝ)
    (hC : (Matrix.of (fun _ _ : Fin 1 ↦ c)).IsHermitian) :
    posInertia hC = if 0 < c then 1 else 0 := by
  have heq : Matrix.of (fun _ _ : Fin 1 ↦ c) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    ext i j; fin_cases i; fin_cases j; simp
  have hD : (Matrix.diagonal (fun _ : Fin 1 ↦ c)).IsHermitian := Matrix.isHermitian_diagonal _
  rw [posInertia_congr_eq heq hC hD, posInertia_eq_card_eigenvaluesInc]
  have hd : Monotone (fun _ : Fin 1 ↦ c) := fun _ _ _ ↦ le_rfl
  have hinc : ∀ i : Fin (Fintype.card (Fin 1)), hD.eigenvaluesInc i = c := fun i ↦ by
    simpa using hD.eigenvaluesInc_diagonal hd i
  by_cases hc : 0 < c
  · simp [hc, hinc]
  · simp [hc, hinc]

private lemma posInertia_zero_fin_one :
    posInertia (Matrix.isHermitian_zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian) = 0 := by
  let hC : (Matrix.of (fun _ _ : Fin 1 ↦ (0 : ℝ))).IsHermitian := by ext _ _; simp
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of (fun _ _ : Fin 1 ↦ (0 : ℝ)) := by
    ext _ _; simp
  rw [posInertia_congr_eq h0 Matrix.isHermitian_zero hC, posInertia_diagonal_one_by_one 0 hC]
  simp

theorem posInertia_fromBlocks_fin_two (x y : ℝ)
    (hH : (Matrix.fromBlocks (Matrix.of (fun _ _ : Fin 1 ↦ x))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of (fun _ _ : Fin 1 ↦ y))).IsHermitian)
    (hdet : x * y - 1 < 0) :
    posInertia hH = 1 := by
  let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.of (fun _ _ : Fin 1 ↦ x)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of (fun _ _ : Fin 1 ↦ y))
  have hM_det : M.det = x * y - 1 := by
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    have hs0 : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr rfl
    have hs1 : e.symm 1 = Sum.inr 0 := e.symm_apply_eq.mpr rfl
    have hre : (M.reindex e e).det = x * y - 1 := by
      rw [Matrix.det_fin_two]
      have h00 : (M.reindex e e) 0 0 = x := by
        simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, hs0]
      have h01 : (M.reindex e e) 0 1 = 1 := by
        simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, hs0, hs1]
      have h10 : (M.reindex e e) 1 0 = 1 := by
        simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, hs0, hs1]
      have h11 : (M.reindex e e) 1 1 = y := by
        simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, hs1]
      rw [h00, h01, h10, h11, mul_one]
    rw [← Matrix.det_reindex_self e]
    exact hre
  have hnegM_det : (-M).det = x * y - 1 := by
    rw [Matrix.det_neg, Fintype.card_sum, Fintype.card_fin, hM_det]
    norm_num
  have hrank : M.rank = 2 := by
    have hdet_ne : M.det ≠ 0 := by rw [hM_det]; linarith
    rw [Matrix.rank_of_det_ne_zero hdet_ne, Fintype.card_sum, Fintype.card_fin]
  have hneg_pos : 0 < negInertia hH := by
    by_contra hneg0
    have hneg_zero : negInertia hH = 0 := Nat.eq_zero_of_le_zero (by omega)
    have hp := posInertia_add_negInertia_eq_rank hH
    have hev_nonneg : ∀ i : Fin 1 ⊕ Fin 1, 0 ≤ hH.eigenvalues i := fun i ↦ by
      by_contra hlt
      push Not at hlt
      have hcard : 0 < #{j : Fin 1 ⊕ Fin 1 | hH.eigenvalues j < 0} :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      rw [← negInertia_def hH] at hcard
      omega
    have hpsd : M.PosSemidef := hH.posSemidef_iff_eigenvalues_nonneg.mpr hev_nonneg
    have hdet_nonneg : 0 ≤ M.det := hpsd.det_nonneg
    rw [hM_det] at hdet_nonneg
    linarith
  have hpos_pos : 0 < posInertia hH := by
    by_contra hpos0
    have hpos_zero : posInertia hH = 0 := Nat.eq_zero_of_le_zero (by omega)
    have hneg_zero_neg : negInertia hH.neg = 0 := (negInertia_neg hH).trans hpos_zero
    have hev_nonneg : ∀ i : Fin 1 ⊕ Fin 1, 0 ≤ hH.neg.eigenvalues i := fun i ↦ by
      by_contra hlt
      push Not at hlt
      have hcard : 0 < #{j : Fin 1 ⊕ Fin 1 | hH.neg.eigenvalues j < 0} :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      rw [← negInertia_def hH.neg] at hcard
      omega
    have hpsd : (-M).PosSemidef := hH.neg.posSemidef_iff_eigenvalues_nonneg.mpr hev_nonneg
    have hdet_nonneg : 0 ≤ (-M).det := hpsd.det_nonneg
    rw [hnegM_det] at hdet_nonneg
    linarith
  have hp := posInertia_add_negInertia_eq_rank hH
  change posInertia hH + negInertia hH = M.rank at hp
  omega

/-- **Lemma 5.7 (repaired)**: For a partitioned real symmetric matrix
`A = [B, a; aᵀ, b]`, if there exists `u` with `B *ᵥ u = 0` and `u ⬝ᵥ a ≠ 0`, then
`p_A = p_B + 1`. -/
theorem fiedler_partitioned_inertia {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (a : ι → ℝ) (b : ℝ) {u : ι → ℝ} (hBu : B *ᵥ u = 0) (hau : u ⬝ᵥ a ≠ 0) :
    let A : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) a) (Matrix.replicateRow (Fin 1) a)
        (Matrix.of fun _ _ ↦ b)
    have hA : A.IsHermitian := by
      refine Matrix.IsHermitian.fromBlocks hB ?_ (by ext _ _; simp)
      ext i j; simp
    posInertia hA = posInertia hB + 1 := by
  classical
  intro A hA
  let s : ℝ := u ⬝ᵥ a
  let v₀ : ι → ℝ := (1 / s) • u
  have hBt : Bᵀ = B := Matrix.conjTranspose_eq_transpose_of_trivial B ▸ hB.eq
  have hv₀B : B *ᵥ v₀ = 0 := by rw [Matrix.mulVec_smul, hBu, smul_zero]
  have hBv₀ : Matrix.vecMul v₀ B = 0 := by
    rw [← Matrix.mulVec_transpose, hBt, hv₀B]
  have hv₀a : v₀ ⬝ᵥ a = 1 := by
    rw [smul_dotProduct, smul_eq_mul, one_div, inv_mul_cancel₀ hau]
  have hav₀ : a ⬝ᵥ v₀ = 1 := by rw [dotProduct_comm, hv₀a]
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x ⬝ᵥ a
      map_add' := fun x y ↦ add_dotProduct x y a
      map_smul' := fun c x ↦ smul_dotProduct c x a }
  let K : Submodule ℝ (ι → ℝ) := LinearMap.ker φ
  have hφ_surj : Function.Surjective φ := fun r ↦
    ⟨r • v₀, by change (r • v₀) ⬝ᵥ a = r; rw [smul_dotProduct, smul_eq_mul, hv₀a, mul_one]⟩
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker φ
  have hrange_top : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
  rw [hrange_top, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at hdim_sum
  let m : ℕ := Module.finrank ℝ K
  let bK : Module.Basis (Fin m) ℝ K := Module.finBasis ℝ K
  let Qmat : Matrix ι (Fin m ⊕ Fin 1) ℝ := Matrix.of fun i j ↦
    match j with
    | Sum.inl k => (bK k).1 i
    | Sum.inr _ => v₀ i
  have hQ_inj : Function.Injective Qmat.mulVec := by
    change Function.Injective Qmat.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    let y₁ : Fin m → ℝ := fun k ↦ y (Sum.inl k)
    let y₂ : ℝ := y (Sum.inr 0)
    have hlin : (∑ k : Fin m, y₁ k • (bK k).1) + y₂ • v₀ = 0 := by
      ext i
      have hi := congrFun hy i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        Matrix.of_apply, Qmat] at hi
      simpa [y₁, y₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
    have hy₂ : y₂ = 0 := by
      have hdot : φ ((∑ k : Fin m, y₁ k • (bK k).1) + y₂ • v₀) = 0 := by rw [hlin, map_zero]
      rw [map_add, map_sum, map_smul] at hdot
      have hker : ∀ k : Fin m, φ (bK k).1 = 0 := fun k ↦ LinearMap.mem_ker.mp (bK k).2
      have hv₀_1 : φ v₀ = 1 := hv₀a
      simpa [hker, hv₀_1] using hdot
    have hlin₁ : ∑ k : Fin m, y₁ k • (bK k).1 = 0 := by simpa [hy₂] using hlin
    have hlinK : ∑ k : Fin m, y₁ k • bK k = 0 := Subtype.ext (by simpa using hlin₁)
    have hy₁ : y₁ = 0 := funext (Fintype.linearIndependent_iff.mp bK.linearIndependent y₁ hlinK)
    ext (k | j)
    · exact congrFun hy₁ k
    · fin_cases j; exact hy₂
  have hm_eq : 1 + m = Fintype.card ι := hdim_sum
  have hcard_eq : Fintype.card (Fin m ⊕ Fin 1) = Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  let eIdx : Fin m ⊕ Fin 1 ≃ ι := Fintype.equivOfCardEq hcard_eq
  let Q : Matrix ι ι ℝ := Qmat.reindex (Equiv.refl ι) eIdx
  have hQ_unit : IsUnit Q.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    have hmul_inj : Function.Injective Q.mulVec := fun x₁ x₂ h ↦ by
      have heq : Qmat.mulVec (fun k ↦ x₁ (eIdx k)) = Qmat.mulVec (fun k ↦ x₂ (eIdx k)) := by
        ext i
        have hi := congrFun h i
        simp only [Matrix.mulVec, dotProduct, Q, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.refl_symm, Equiv.coe_refl, id_eq] at hi ⊢
        have hsum : ∀ z : ι → ℝ,
            ∑ x, Qmat i x * z (eIdx x) = ∑ y, Qmat i (eIdx.symm y) * z y := fun z ↦ by
          rw [← Equiv.sum_comp eIdx (fun y ↦ Qmat i (eIdx.symm y) * z y)]
          simp only [Equiv.symm_apply_apply]
        rw [hsum x₁, hsum x₂]
        exact hi
      have hinj := hQ_inj heq
      ext i
      simpa [eIdx.apply_symm_apply] using congrFun hinj (eIdx.symm i)
    have hmul_lin : Function.Bijective Q.mulVecLin :=
      ⟨hmul_inj, LinearMap.injective_iff_surjective.mp hmul_inj⟩
    let equiv : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective Q.mulVecLin hmul_lin
    have hinv : ∃ Qinv : Matrix ι ι ℝ, Q * Qinv = 1 ∧ Qinv * Q = 1 := by
      refine ⟨LinearMap.toMatrix' equiv.symm.toLinearMap, ?_, ?_⟩
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v ↦ equiv.apply_symm_apply v
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun v ↦ equiv.symm_apply_apply v
    obtain ⟨Qinv, h1, h2⟩ := hinv
    exact ⟨⟨Q, Qinv, h1, h2⟩, rfl⟩
  let B₀ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun k l ↦ (bK k).1 ⬝ᵥ (B *ᵥ (bK l).1)
  have hB₀ : B₀.IsHermitian := by
    ext k l
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, B₀]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBt, dotProduct_comm]
  have hQBQ_mat : Qmatᵀ * B * Qmat = Matrix.fromBlocks B₀ (0 : Matrix (Fin m) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin m) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext (k | i) (l | j)
    · simp only [Matrix.fromBlocks_apply₁₁, B₀, Matrix.of_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Qmat]
      rw [Matrix.dotProduct_mulVec, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Matrix.vecMul, dotProduct]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Qmat, Matrix.of_apply]
      change (∑ x : ι, (∑ y : ι, (bK k).1 y * B y x) * v₀ x) = 0
      have hsum : (∑ x : ι, (∑ y : ι, (bK k).1 y * B y x) * v₀ x) =
          (bK k).1 ⬝ᵥ B *ᵥ v₀ := by
        rw [Matrix.dotProduct_mulVec, dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [Matrix.vecMul, dotProduct]
      rw [hsum, hv₀B, dotProduct_zero]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Qmat, Matrix.of_apply]
      change (∑ x : ι, (∑ y : ι, v₀ y * B y x) * (bK l).1 x) = 0
      have hsum : (∑ x : ι, (∑ y : ι, v₀ y * B y x) * (bK l).1 x) =
          Matrix.vecMul v₀ B ⬝ᵥ (bK l).1 := rfl
      rw [hsum, hBv₀, zero_dotProduct]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Qmat, Matrix.of_apply]
      change (∑ x : ι, (∑ y : ι, v₀ y * B y x) * v₀ x) = 0
      have hsum : (∑ x : ι, (∑ y : ι, v₀ y * B y x) * v₀ x) =
          Matrix.vecMul v₀ B ⬝ᵥ v₀ := rfl
      rw [hsum, hBv₀, zero_dotProduct]
  have hQBQ_eq : Qᵀ * B * Q = (Matrix.fromBlocks B₀ (0 : Matrix (Fin m) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin m) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)).reindex eIdx eIdx := by
    ext x y
    simpa [Q, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply] using congrFun (congrFun hQBQ_mat (eIdx.symm x)) (eIdx.symm y)
  have hpB_eq : posInertia hB = posInertia hB₀ := by
    have hcon := posInertia_congr_left_transpose hQ_unit hB
    have hHerm := (hB₀.fromBlocks Matrix.conjTranspose_zero
      (Matrix.isHermitian_zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian))
    have hconj_eq : Qᴴ * B * Q = Qᵀ * B * Q := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hre_eq : Qᴴ * B * Q =
        (Matrix.fromBlocks B₀ (0 : Matrix (Fin m) (Fin 1) ℝ)
          (0 : Matrix (Fin 1) (Fin m) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
          eIdx.symm eIdx.symm :=
      hconj_eq.trans hQBQ_eq
    have hstep1 := posInertia_congr_eq hre_eq
      (Matrix.isHermitian_conjTranspose_mul_mul Q hB) (hHerm.submatrix eIdx.symm)
    rw [← hcon, hstep1, posInertia_submatrix_equiv eIdx hHerm, posInertia_fromBlocks_zero hB₀
      (Matrix.isHermitian_zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian)]
    have hz0 : posInertia (Matrix.isHermitian_zero :
        (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian) = 0 := posInertia_zero_fin_one
    omega
  let P₁ : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks Q 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hP₁_unit : IsUnit P₁.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hQ_unit
  let H₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ ↦ b)
  have hH₀ : H₀.IsHermitian := by
    refine Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero ?_ (by ext _ _; simp)
    ext i j; simp [Matrix.one_apply, eq_comm]
  let eSum : (Fin m ⊕ Fin 1) ⊕ Fin 1 ≃ Fin m ⊕ (Fin 1 ⊕ Fin 1) :=
    Equiv.sumAssoc (Fin m) (Fin 1) (Fin 1)
  let eTot : (Fin m ⊕ Fin 1) ⊕ Fin 1 ≃ ι ⊕ Fin 1 := Equiv.sumCongr eIdx (Equiv.refl (Fin 1))
  let eAll : Fin m ⊕ (Fin 1 ⊕ Fin 1) ≃ ι ⊕ Fin 1 := eSum.symm.trans eTot
  let Pmat : Matrix (ι ⊕ Fin 1) ((Fin m ⊕ Fin 1) ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks Qmat 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hQa : Qmatᵀ * Matrix.replicateCol (Fin 1) a =
      Matrix.of fun (r : Fin m ⊕ Fin 1) (_ : Fin 1) ↦
        match r with | Sum.inl _ => 0 | Sum.inr _ => 1 := by
    ext (k | i) j
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply, Qmat,
        Matrix.of_apply]
      have hk := LinearMap.mem_ker.mp (bK k).2
      change ∑ x : ι, (bK k).1 x * a x = 0
      exact hk
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply, Qmat,
        Matrix.of_apply]
      change v₀ ⬝ᵥ a = 1
      exact hv₀a
  have haQ : Matrix.replicateRow (Fin 1) a * Qmat =
      Matrix.of fun (_ : Fin 1) (c : Fin m ⊕ Fin 1) ↦
        match c with | Sum.inl _ => 0 | Sum.inr _ => 1 := by
    ext i (k | j)
    · simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Qmat, Matrix.of_apply]
      have hk := LinearMap.mem_ker.mp (bK k).2
      change a ⬝ᵥ (bK k).1 = 0
      rw [dotProduct_comm]
      exact hk
    · simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Qmat, Matrix.of_apply]
      change a ⬝ᵥ v₀ = 1
      exact hav₀
  have hPmat_A : Pmatᵀ * A * Pmat =
      (Matrix.fromBlocks B₀ 0 0 H₀).reindex eSum.symm eSum.symm := by
    have hPmul : Pmatᵀ * A * Pmat = Matrix.fromBlocks (Qmatᵀ * B * Qmat)
        (Qmatᵀ * Matrix.replicateCol (Fin 1) a) (Matrix.replicateRow (Fin 1) a * Qmat)
        (Matrix.of fun _ _ ↦ b) := by
      simp only [Pmat, A, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.one_mul, Matrix.mul_one]
    rw [hPmul, hQBQ_mat, hQa, haQ]
    ext ((k₁ | i₁) | j₁) ((k₂ | i₂) | j₂)
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, eSum]
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, eSum]
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, eSum]
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, eSum]
    · fin_cases i₁; fin_cases i₂
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, eSum, H₀]
    · fin_cases i₁; fin_cases j₂
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, eSum, H₀]
    · fin_cases j₁
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, eSum, H₀]
    · fin_cases j₁; fin_cases i₂
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, eSum, H₀]
    · fin_cases j₁; fin_cases j₂
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, eSum, H₀]
  have hP₁_eq : P₁ᴴ * A * P₁ =
      (Matrix.fromBlocks B₀ 0 0 H₀).reindex eAll eAll := by
    have h1 : P₁ᴴ * A * P₁ = P₁ᵀ * A * P₁ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [h1]
    ext (x₁ | y₁) (x₂ | y₂)
    · simpa [P₁, Pmat, Q, Matrix.reindex_apply, Matrix.submatrix_apply, eAll, eTot, eSum,
        Matrix.mul_apply, Matrix.transpose_apply] using
        congrFun (congrFun hPmat_A (Sum.inl (eIdx.symm x₁))) (Sum.inl (eIdx.symm x₂))
    · simpa [P₁, Pmat, Q, Matrix.reindex_apply, Matrix.submatrix_apply, eAll, eTot, eSum,
        Matrix.mul_apply, Matrix.transpose_apply] using
        congrFun (congrFun hPmat_A (Sum.inl (eIdx.symm x₁))) (Sum.inr y₂)
    · simpa [P₁, Pmat, Q, Matrix.reindex_apply, Matrix.submatrix_apply, eAll, eTot, eSum,
        Matrix.mul_apply, Matrix.transpose_apply] using
        congrFun (congrFun hPmat_A (Sum.inr y₁)) (Sum.inl (eIdx.symm x₂))
    · simpa [P₁, Pmat, Q, Matrix.reindex_apply, Matrix.submatrix_apply, eAll, eTot, eSum,
        Matrix.mul_apply, Matrix.transpose_apply] using
        congrFun (congrFun hPmat_A (Sum.inr y₁)) (Sum.inr y₂)
  have hBH₀ := hB₀.fromBlocks Matrix.conjTranspose_zero hH₀
  have hpA_eq : posInertia hA = posInertia hB₀ + posInertia hH₀ := by
    have hcon := posInertia_congr_left_transpose hP₁_unit hA
    have hre_eq : P₁ᴴ * A * P₁ =
        (Matrix.fromBlocks B₀ 0 0 H₀).submatrix eAll.symm eAll.symm := hP₁_eq
    have hstep1 := posInertia_congr_eq hre_eq
      (Matrix.isHermitian_conjTranspose_mul_mul P₁ hA) (hBH₀.submatrix eAll.symm)
    rw [← hcon, hstep1, posInertia_submatrix_equiv eAll hBH₀, posInertia_fromBlocks_zero hB₀ hH₀]
  have hpH₀ : posInertia hH₀ = 1 := by
    have hdet : (0 : ℝ) * b - 1 < 0 := by norm_num
    exact posInertia_fromBlocks_fin_two 0 b hH₀ hdet
  omega

/-- **Lemma 5.7 counterexample**: Requiring only `a ≠ 0` (without `u ⬝ᵥ a ≠ 0` or `u` spanning
`ker B`) fails: for `B = diag(0, 1)`, `a = (0, 1)ᵀ ≠ 0`, `b = 0`, we have `B *ᵥ u = 0` for
`u = (1, 0)ᵀ ≠ 0`, yet `p_A = 1 = p_B ≠ p_B + 1`. -/
theorem fiedler_partitioned_inertia_counterexample :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (a u : Fin 2 → ℝ) (b : ℝ)
      (hB : B.IsHermitian)
      (hA : (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) a) (Matrix.replicateRow (Fin 1) a)
        (Matrix.of fun _ _ ↦ b)).IsHermitian),
      B *ᵥ u = 0 ∧ u ≠ 0 ∧ a ≠ 0 ∧
      posInertia hA ≠ posInertia hB + 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  let a : Fin 2 → ℝ := ![0, 1]
  let u : Fin 2 → ℝ := ![1, 0]
  have hB : B.IsHermitian := Matrix.isHermitian_diagonal _
  let A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) a) (Matrix.replicateRow (Fin 1) a)
      (Matrix.of fun _ _ ↦ (0 : ℝ))
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.fromBlocks hB ?_ (by ext _ _; simp)
    ext i j; simp
  refine ⟨B, a, u, 0, hB, hA, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [B, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h; have h0 := congrFun h 0; simp [u] at h0
  · intro h; have h1 := congrFun h 1; simp [a] at h1
  · have hpB : posInertia hB = 1 := by
      rw [posInertia_eq_card_eigenvaluesInc]
      have hd : Monotone (![0, 1] : Fin 2 → ℝ) := Fin.monotone_iff_le_succ.mpr fun i ↦ by
        fin_cases i; norm_num
      have hinc : ∀ i : Fin (Fintype.card (Fin 2)),
          hB.eigenvaluesInc i = ![0, 1] (Fin.cast (Fintype.card_fin 2) i) :=
        hB.eigenvaluesInc_diagonal hd
      have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦
          0 < hB.eigenvaluesInc i) = {⟨1, by decide⟩} := by
        ext i
        fin_cases i
        · simp [hinc]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            iff_true, hinc]
          change (0 : ℝ) < (![0, 1] : Fin 2 → ℝ) 1
          norm_num
      rw [hfilt, Finset.card_singleton]
    let H₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ))
    have hH₁ : H₁.IsHermitian := by
      refine Matrix.IsHermitian.fromBlocks (by ext _ _; simp) ?_ (by ext _ _; simp)
      ext i j; fin_cases i; fin_cases j; simp
    let ePerm : Fin 2 ⊕ Fin 1 ≃ Fin 1 ⊕ (Fin 1 ⊕ Fin 1) :=
      { toFun
          | Sum.inl ⟨0, _⟩ => Sum.inl 0
          | Sum.inl ⟨1, _⟩ => Sum.inr (Sum.inl 0)
          | Sum.inr _ => Sum.inr (Sum.inr 0)
        invFun
          | Sum.inl _ => Sum.inl 0
          | Sum.inr (Sum.inl _) => Sum.inl 1
          | Sum.inr (Sum.inr _) => Sum.inr 0
        left_inv := fun x ↦ by
          cases x with
          | inl i => fin_cases i <;> rfl
          | inr j => fin_cases j; rfl
        right_inv := fun y ↦ by
          cases y with
          | inl i => fin_cases i; rfl
          | inr y' =>
            cases y' with
            | inl j => fin_cases j; rfl
            | inr k => fin_cases k; rfl }
    have hA_eq : A = (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 H₁).submatrix
        ePerm ePerm := by
      ext (x₁ | y₁) (x₂ | y₂) <;>
        [fin_cases x₁ <;> fin_cases x₂;
         fin_cases x₁ <;> fin_cases y₂;
         (fin_cases y₁; fin_cases x₂);
         (fin_cases y₁; fin_cases y₂)] <;>
        simp [A, B, a, H₁, ePerm, Matrix.submatrix_apply]
    have hZ0 : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 H₁).IsHermitian :=
      Matrix.isHermitian_zero.fromBlocks Matrix.conjTranspose_zero hH₁
    have hpA : posInertia hA = 1 := by
      have hre' : A = (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 H₁).submatrix
          ePerm.symm.symm ePerm.symm.symm := hA_eq
      rw [posInertia_congr_eq hre' hA (hZ0.submatrix ePerm.symm.symm),
        posInertia_submatrix_equiv ePerm.symm hZ0, posInertia_fromBlocks_zero
        Matrix.isHermitian_zero hH₁]
      have hp0 : posInertia (Matrix.isHermitian_zero :
          (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian) = 0 := posInertia_zero_fin_one
      have hpH₁ : posInertia hH₁ = 1 := posInertia_fromBlocks_fin_two 1 0 hH₁ (by norm_num)
      omega
    omega

end InertiaMore

/-! ### 2. Cauchy Interlacing (Lemma 5.9) and Weak-Deletion Rank-3 Counterexample -/

section InterlacingSection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 5.9 (Principal-submatrix Cauchy interlacing)**: For any subset `S : Finset V` of
`r = |V| - |S|` deleted vertices, the ascending eigenvalues of the principal submatrix
`Γ.symmNormLaplacian.submatrix (Subtype.val : S → V) Subtype.val` interlace those of
`Γ.normLaplacian`. -/
theorem eigenvalues_submatrix_interlace (Γ : SignedHypergraph V) (S : Finset V)
    (i : Fin (Fintype.card S)) :
    let hSub := Γ.isHermitian_symmNormLaplacian.submatrix (Function.Embedding.subtype (· ∈ S))
    Γ.eigenvalues (Fin.castLE (Fintype.card_le_of_embedding
      (Function.Embedding.subtype (· ∈ S))) i) ≤ hSub.eigenvaluesInc i ∧
    hSub.eigenvaluesInc i ≤
      Γ.eigenvalues ⟨i.1 + (Fintype.card V - Fintype.card S), by
        have := i.2; have := Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ S))
        omega⟩ := by
  have hinter := Matrix.Interlaces.submatrix Γ.isHermitian_symmNormLaplacian
    (Function.Embedding.subtype (· ∈ S))
  exact ⟨hinter.le_eigenvaluesInc i, hinter.eigenvaluesInc_le i⟩

private lemma eigenvalues_fin_three_of_adjMatrix (Γ' : SignedHypergraph (Fin 3))
    (hdegΓ' : ∀ v : Fin 3, Γ'.degree v = 2)
    (hA' : ∀ i j : Fin 3, Γ'.adjMatrix i j =
      if i = j then 0 else if ({i, j} : Finset (Fin 3)) = {0, 1} then -1 else 1) :
    Γ'.eigenvalues ⟨1, by decide⟩ = 1 / 2 := by
  have h10 : ({1, 0} : Finset (Fin 3)) = {0, 1} := by decide
  have h02 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h12 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h20 : ({2, 0} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h21 : ({2, 1} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have hdegΓ'_pos : ∀ v : Fin 3, 0 < Γ'.degree v := fun v ↦ by rw [hdegΓ' v]; decide
  have hL' : ∀ (w : Fin 3 → ℝ) (μ : ℝ),
      (w = ![1, -1, 0] ∧ μ = 1 / 2) ∨ (w = ![1, 1, 2] ∧ μ = 1 / 2) ∨
        (w = ![1, 1, -1] ∧ μ = 2) →
      Γ'.normLaplacian *ᵥ w = μ • w := fun w μ hw ↦ by
    ext i
    rw [normLaplacian_mulVec_apply]
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases i
      · simp [Fin.sum_univ_three, hdegΓ', hA', h02]; norm_num
      · simp [Fin.sum_univ_three, hdegΓ', hA', h10, h12]; norm_num
      · simp [Fin.sum_univ_three, hdegΓ', hA', h20, h21]
    · fin_cases i
      · simp [Fin.sum_univ_three, hdegΓ', hA', h02]; norm_num
      · simp [Fin.sum_univ_three, hdegΓ', hA', h10, h12]; norm_num
      · simp [Fin.sum_univ_three, hdegΓ', hA', h20, h21]; norm_num
    · fin_cases i
      · simp [Fin.sum_univ_three, hdegΓ', hA', h02]; norm_num
      · simp [Fin.sum_univ_three, hdegΓ', hA', h10, h12]; norm_num
      · simp [Fin.sum_univ_three, hdegΓ', hA', h20, h21]; norm_num
  let u₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • ![1, -1, 0])
  let u₁ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ((Real.sqrt 6)⁻¹ • ![1, 1, 2])
  let u₂ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ((Real.sqrt 3)⁻¹ • ![1, 1, -1])
  let us : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![u₂, u₁, u₀]
  have hus_on : Orthonormal ℝ us := by
    rw [orthonormal_iff_ite]
    have hsq : ∀ c d : ℝ, ∀ x y : Fin 3 → ℝ,
        ⟪WithLp.toLp 2 (c • x), WithLp.toLp 2 (d • y)⟫_ℝ =
          (c * d) * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := fun c d x y ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      ring
    have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hinv6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hinv3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp only [us, Matrix.cons_val_zero', Matrix.cons_val_succ']
    all_goals dsimp only [u₀, u₁, u₂]
    all_goals rw [hsq]
    all_goals simp [hinv2, hinv6, hinv3]
    all_goals norm_num
  let ob' : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hus_on (by
      have htop : Submodule.span ℝ (Set.range us) = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hus_on.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace, Fintype.card_fin])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  let μ' : Fin 3 → ℝ := ![2, 1 / 2, 1 / 2]
  have hμ' : Antitone μ' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [μ']
  have hT' := Matrix.isSymmetric_toEuclideanLin_iff.mpr Γ'.isHermitian_symmNormLaplacian
  have hscale : ∀ (c : ℝ) (w : Fin 3 → ℝ) (μ : ℝ),
      Γ'.normLaplacian *ᵥ w = μ • w →
      Γ'.symmNormLaplacian *ᵥ (c • w) = μ • (c • w) := fun c w μ hLw ↦ by
    have hsc : Γ'.scaleToSymm w = Real.sqrt 2 • w := by
      ext k; simp [scaleToSymm_def, hdegΓ' k]
    have hsne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hcw : c • w = (c / Real.sqrt 2) • Γ'.scaleToSymm w := by
      rw [hsc, smul_smul, div_mul_cancel₀ _ hsne]
    rw [hcw, Matrix.mulVec_smul, symmNormLaplacian_mulVec_scaleToSymm _ hdegΓ'_pos,
      hLw, scaleToSymm_smul, smul_comm]
  have hw_ev : ∀ i : Fin 3, Γ'.symmNormLaplacian.toEuclideanLin (ob' i) = μ' i • ob' i := by
    intro i
    have hob : ob' i = us i := by simp [ob']
    rw [hob]
    apply WithLp.ofLp_injective 2
    change Γ'.symmNormLaplacian *ᵥ (us i).ofLp = μ' i • (us i).ofLp
    fin_cases i
    · exact hscale _ _ _ (hL' ![1, 1, -1] 2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact hscale _ _ _ (hL' ![1, 1, 2] (1 / 2) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact hscale _ _ _ (hL' ![1, -1, 0] (1 / 2) (Or.inl ⟨rfl, rfl⟩))
  have heq := hT'.eigenvalues_eq_of_eigenbasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 3)) ob' hμ' hw_ev
  have h1 : Γ'.eigenvalues ⟨1, by decide⟩ = hT'.eigenvalues
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 3)) 1 := rfl
  rw [h1, heq]
  change (![2, 1 / 2, 1 / 2] : Fin 3 → ℝ) 1 = 1 / 2
  norm_num

private lemma eigenvalues_fin_four_of_adjMatrix (Γ : SignedHypergraph (Fin 4))
    (hdegΓ : ∀ v : Fin 4, Γ.degree v = if v = 0 then 1 else 2)
    (hA4 : ∀ i j : Fin 4, Γ.adjMatrix i j =
      if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2)) ∨
         (i ≠ j ∧ i ≠ 0 ∧ j ≠ 0) then 1 else 0) :
    Γ.eigenvalues ⟨1, by decide⟩ = 1 := by
  have hdegΓ_pos : ∀ v : Fin 4, 0 < Γ.degree v := fun v ↦ by rw [hdegΓ v]; split_ifs <;> decide
  have hL4 : ∀ (w : Fin 4 → ℝ) (μ : ℝ),
      (w = ![4, 3, 3, 2] ∧ μ = -1 / 2) ∨ (w = ![1, 0, 0, -1] ∧ μ = 1) ∨
        (w = ![0, 1, -1, 0] ∧ μ = 3 / 2) ∨ (w = ![2, -1, -1, 1] ∧ μ = 2) →
      Γ.normLaplacian *ᵥ w = μ • w := fun w μ hw ↦ by
    ext i
    rw [normLaplacian_mulVec_apply]
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;>
      simp [Fin.sum_univ_four, hdegΓ, hA4] <;> norm_num
  let v₀ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ((Real.sqrt 60)⁻¹ • Γ.scaleToSymm ![4, 3, 3, 2])
  let v₁ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ((Real.sqrt 3)⁻¹ • Γ.scaleToSymm ![1, 0, 0, -1])
  let v₂ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ((Real.sqrt 4)⁻¹ • Γ.scaleToSymm ![0, 1, -1, 0])
  let v₃ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ((Real.sqrt 10)⁻¹ • Γ.scaleToSymm ![2, -1, -1, 1])
  let vs : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![v₃, v₂, v₁, v₀]
  have hvs_on : Orthonormal ℝ vs := by
    rw [orthonormal_iff_ite]
    have hdot : ∀ c₁ c₂ : ℝ, ∀ x₁ x₂ : Fin 4 → ℝ,
        ⟪WithLp.toLp 2 (c₁ • Γ.scaleToSymm x₁),
            WithLp.toLp 2 (c₂ • Γ.scaleToSymm x₂)⟫_ℝ =
          (c₁ * c₂) * (x₁ 0 * x₂ 0 + 2 * x₁ 1 * x₂ 1 + 2 * x₁ 2 * x₂ 2 + 2 * x₁ 3 * x₂ 3) := by
      intro c₁ c₂ x₁ x₂
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_smul, smul_dotProduct, smul_eq_mul,
        Γ.dotProduct_scaleToSymm, weightedInner_def, Fin.sum_univ_four, hdegΓ]
      norm_num
      ring
    have hinv60 : (Real.sqrt 60)⁻¹ * (Real.sqrt 60)⁻¹ = 1 / 60 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hinv3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hinv4 : (Real.sqrt 4)⁻¹ * (Real.sqrt 4)⁻¹ = 1 / 4 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hinv10 : (Real.sqrt 10)⁻¹ * (Real.sqrt 10)⁻¹ = 1 / 10 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp only [vs, Matrix.cons_val_zero', Matrix.cons_val_succ']
    all_goals dsimp only [v₀, v₁, v₂, v₃]
    all_goals rw [hdot]
    all_goals simp [hinv60, hinv3, hinv4, hinv10]
    all_goals norm_num
  let ob : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hvs_on (by
      have htop : Submodule.span ℝ (Set.range vs) = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hvs_on.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace, Fintype.card_fin])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  let μ : Fin 4 → ℝ := ![2, 3 / 2, 1, -1 / 2]
  have hμ : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [μ]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr Γ.isHermitian_symmNormLaplacian
  have hsc4 : ∀ (c : ℝ) (w : Fin 4 → ℝ) (μ : ℝ),
      Γ.normLaplacian *ᵥ w = μ • w →
      Γ.symmNormLaplacian *ᵥ (c • Γ.scaleToSymm w) = μ • (c • Γ.scaleToSymm w) := by
    intro c w μ hLw
    rw [Matrix.mulVec_smul, symmNormLaplacian_mulVec_scaleToSymm _ hdegΓ_pos, hLw,
      scaleToSymm_smul, smul_comm]
  have hw_ev : ∀ i : Fin 4, Γ.symmNormLaplacian.toEuclideanLin (ob i) = μ i • ob i := by
    intro i
    have hob : ob i = vs i := by simp [ob]
    rw [hob]
    apply WithLp.ofLp_injective 2
    change Γ.symmNormLaplacian *ᵥ (vs i).ofLp = μ i • (vs i).ofLp
    fin_cases i
    · exact hsc4 _ _ _ (hL4 ![2, -1, -1, 1] 2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact hsc4 _ _ _ (hL4 ![0, 1, -1, 0] (3 / 2) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact hsc4 _ _ _ (hL4 ![1, 0, 0, -1] 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact hsc4 _ _ _ (hL4 ![4, 3, 3, 2] (-1 / 2) (Or.inl ⟨rfl, rfl⟩))
  have heq := hT.eigenvalues_eq_of_eigenbasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 4)) ob hμ hw_ev
  have h1 : Γ.eigenvalues ⟨1, by decide⟩ = hT.eigenvalues
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 4)) 2 := rfl
  rw [h1, heq]
  change (![2, 3 / 2, 1, -1 / 2] : Fin 4 → ℝ) 2 = 1
  norm_num

/-- **Lemma 5.9 counterexample (weak vertex deletion in rank ≥ 3)**: Under Definition 5.5
(`weakDeleteEdges`, even preserving vertex degrees), weak-deleting vertex `0` from the `4`-vertex
hypergraph with hyperedges `{0,1,2}` (`sgn = +1`), `{1,3}` (`sgn = +1`), and `{2,3}` (`sgn = +1`)
yields `λ₁(Γ - {0}) = 1/2 < 1 = λ₁(Γ)`, violating `λ_k(Γ) ≤ λ_k(Γ - v)`. -/
theorem weakDelete_interlace_counterexample :
    ∃ (Γ : SignedHypergraph (Fin 4)) (Γ' : SignedHypergraph (Fin 3)),
      (∀ e ∈ Γ'.edges, (Finset.image Fin.succ e) ∈ Γ.weakDeleteEdges 0) ∧
      (∀ v : Fin 3, Γ'.degree v = Γ.degree v.succ) ∧
      (∀ e ∈ Γ'.edges, Γ'.edgeSign e = if e = {0, 1} then -1 else 1) ∧
      (∀ v : Fin 4, 0 < Γ.degree v) ∧
      (∀ v : Fin 3, 0 < Γ'.degree v) ∧
      Γ'.eigenvalues ⟨1, by decide⟩ < Γ.eigenvalues ⟨1, by decide⟩ := by
  let e₀ : Finset (Fin 4) := {0, 1, 2}
  let e₁ : Finset (Fin 4) := {1, 3}
  let e₂ : Finset (Fin 4) := {2, 3}
  have he01 : e₀ ≠ e₁ := by decide
  have he02 : e₀ ≠ e₂ := by decide
  have he12 : e₁ ≠ e₂ := by decide
  let Γ : SignedHypergraph (Fin 4) :=
    { edges := {e₀, e₁, e₂}
      incidenceSign := fun v e ↦
        if e = e₀ ∧ v ∈ e₀ then 1
        else if (e = e₁ ∧ v = 1) ∨ (e = e₂ ∧ v = 2) then 1
        else if (e = e₁ ∧ v = 3) ∨ (e = e₂ ∧ v = 3) then -1
        else 0
      incidenceSign_mem := fun e he v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · left; simp [hv]
        · have hv' : v = 1 ∨ v = 3 := by simpa [e₁] using hv
          rcases hv' with rfl | rfl
          · left; simp [he01.symm]
          · right; simp [he01.symm]
        · have hv' : v = 2 ∨ v = 3 := by simpa [e₂] using hv
          rcases hv' with rfl | rfl
          · left; simp [he02.symm, he12.symm]
          · right; simp [he02.symm, he12.symm]
      incidenceSign_eq_zero_of_notMem := fun e v h ↦ by
        by_cases he0 : e = e₀
        · subst he0
          have hv0 : v ∉ e₀ := fun hv ↦ h ⟨by simp, hv⟩
          fin_cases v <;> simp_all [e₀, e₁, e₂]
        · by_cases he1 : e = e₁
          · subst he1
            have hv1 : v ∉ e₁ := fun hv ↦ h ⟨by simp, hv⟩
            fin_cases v <;> simp_all [e₁, e₂, e₀]
          · by_cases he2 : e = e₂
            · subst he2
              have hv2 : v ∉ e₂ := fun hv ↦ h ⟨by simp, hv⟩
              fin_cases v <;> simp_all [e₁, e₂, e₀]
            · simp [he0, he1, he2] }
  let f₀ : Finset (Fin 3) := {0, 1}
  let f₁ : Finset (Fin 3) := {0, 2}
  let f₂ : Finset (Fin 3) := {1, 2}
  have hf01 : f₀ ≠ f₁ := by decide
  have hf02 : f₀ ≠ f₂ := by decide
  have hf12 : f₁ ≠ f₂ := by decide
  let Γ' : SignedHypergraph (Fin 3) :=
    { edges := {f₀, f₁, f₂}
      incidenceSign := fun v e ↦
        if e = f₀ ∧ v ∈ f₀ then 1
        else if (e = f₁ ∧ v = 0) ∨ (e = f₂ ∧ v = 1) then 1
        else if (e = f₁ ∧ v = 2) ∨ (e = f₂ ∧ v = 2) then -1
        else 0
      incidenceSign_mem := fun e he v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · left; simp [hv]
        · have hv' : v = 0 ∨ v = 2 := by simpa [f₁] using hv
          rcases hv' with rfl | rfl
          · left; simp [hf01.symm]
          · right; simp [hf01.symm]
        · have hv' : v = 1 ∨ v = 2 := by simpa [f₂] using hv
          rcases hv' with rfl | rfl
          · left; simp [hf02.symm, hf12.symm]
          · right; simp [hf02.symm, hf12.symm]
      incidenceSign_eq_zero_of_notMem := fun e v h ↦ by
        by_cases he0 : e = f₀
        · subst he0
          have hv0 : v ∉ f₀ := fun hv ↦ h ⟨by simp, hv⟩
          fin_cases v <;> simp_all [f₀, f₁, f₂]
        · by_cases he1 : e = f₁
          · subst he1
            have hv1 : v ∉ f₁ := fun hv ↦ h ⟨by simp, hv⟩
            fin_cases v <;> simp_all [f₁, f₂, f₀]
          · by_cases he2 : e = f₂
            · subst he2
              have hv2 : v ∉ f₂ := fun hv ↦ h ⟨by simp, hv⟩
              fin_cases v <;> simp_all [f₁, f₂, f₀]
            · simp [he0, he1, he2] }
  have hdegΓ : ∀ v : Fin 4, Γ.degree v = if v = 0 then 1 else 2 := by
    have h0 : Γ.degree 0 = 1 := by
      rw [degree_def]
      have hf : Γ.edges.filter ((0 : Fin 4) ∈ ·) = {e₀} := by
        ext e; simp only [Γ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h0⟩
          · rfl
          · simp [e₁] at h0
          · simp [e₂] at h0
        · rintro rfl; exact ⟨Or.inl rfl, by simp [e₀]⟩
      exact (congrArg Finset.card (by convert hf)).trans (Finset.card_singleton e₀)
    have h1 : Γ.degree 1 = 2 := by
      rw [degree_def]
      have hf : Γ.edges.filter ((1 : Fin 4) ∈ ·) = {e₀, e₁} := by
        ext e; simp only [Γ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h1⟩
          · left; rfl
          · right; rfl
          · simp [e₂] at h1
        · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, by simp [e₀]⟩;
            exact ⟨Or.inr (Or.inl rfl), by simp [e₁]⟩]
      exact (congrArg Finset.card (by convert hf)).trans (Finset.card_pair he01)
    have h2 : Γ.degree 2 = 2 := by
      rw [degree_def]
      have hf : Γ.edges.filter ((2 : Fin 4) ∈ ·) = {e₀, e₂} := by
        ext e; simp only [Γ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · left; rfl
          · simp [e₁] at h2
          · right; rfl
        · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, by simp [e₀]⟩;
            exact ⟨Or.inr (Or.inr rfl), by simp [e₂]⟩]
      exact (congrArg Finset.card (by convert hf)).trans (Finset.card_pair he02)
    have h3 : Γ.degree 3 = 2 := by
      rw [degree_def]
      have hf : Γ.edges.filter ((3 : Fin 4) ∈ ·) = {e₁, e₂} := by
        ext e; simp only [Γ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h3⟩
          · simp [e₀] at h3
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl) <;> [exact ⟨Or.inr (Or.inl rfl), by simp [e₁]⟩;
            exact ⟨Or.inr (Or.inr rfl), by simp [e₂]⟩]
      exact (congrArg Finset.card (by convert hf)).trans (Finset.card_pair he12)
    intro v
    fin_cases v
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hdegΓ' : ∀ v : Fin 3, Γ'.degree v = 2 := by
    have h0 : Γ'.degree 0 = 2 := by
      rw [degree_def]
      have hf : Γ'.edges.filter ((0 : Fin 3) ∈ ·) = {f₀, f₁} := by
        ext e; simp only [Γ', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h0⟩
          · left; rfl
          · right; rfl
          · simp [f₂] at h0
        · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, by simp [f₀]⟩;
            exact ⟨Or.inr (Or.inl rfl), by simp [f₁]⟩]
      exact (congrArg Finset.card (by convert hf)).trans (Finset.card_pair hf01)
    have h1 : Γ'.degree 1 = 2 := by
      rw [degree_def]
      have hf : Γ'.edges.filter ((1 : Fin 3) ∈ ·) = {f₀, f₂} := by
        ext e; simp only [Γ', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h1⟩
          · left; rfl
          · simp [f₁] at h1
          · right; rfl
        · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, by simp [f₀]⟩;
            exact ⟨Or.inr (Or.inr rfl), by simp [f₂]⟩]
      exact (congrArg Finset.card (by convert hf)).trans (Finset.card_pair hf02)
    have h2 : Γ'.degree 2 = 2 := by
      rw [degree_def]
      have hf : Γ'.edges.filter ((2 : Fin 3) ∈ ·) = {f₁, f₂} := by
        ext e; simp only [Γ', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · simp [f₀] at h2
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl) <;> [exact ⟨Or.inr (Or.inl rfl), by simp [f₁]⟩;
            exact ⟨Or.inr (Or.inr rfl), by simp [f₂]⟩]
      exact (congrArg Finset.card (by convert hf)).trans (Finset.card_pair hf12)
    intro v
    fin_cases v
    · exact h0
    · exact h1
    · exact h2
  have hsgnΓ : Γ.edgeSign e₀ = 1 ∧ Γ.edgeSign e₁ = 1 ∧ Γ.edgeSign e₂ = 1 := by
    have he₀ : Γ.edgeSign e₀ = 1 := by
      rw [edgeSign_def, ite_eq_left_iff.mpr fun h ↦ absurd (by simp [Γ] : e₀ ∈ Γ.edges) h,
        show e₀.card = 3 by decide]
      have hprod : ∏ v ∈ e₀, (Γ.incidenceSign v e₀ : ℝ) = 1 := by
        rw [show e₀ = {0, 1, 2} from rfl, Finset.prod_insert (by decide),
          Finset.prod_pair (by decide)]
        simp [Γ, e₀]
      rw [hprod]; norm_num
    have he₁ : Γ.edgeSign e₁ = 1 := by
      rw [edgeSign_pair Γ (by decide : (1 : Fin 4) ≠ 3) (by simp [Γ, e₁])]
      have h1 : Γ.incidenceSign 1 e₁ = 1 := by simp [Γ, he01.symm]
      have h3 : Γ.incidenceSign 3 e₁ = -1 := by simp [Γ, he01.symm, show (3 : Fin 4) ≠ 1 by decide]
      change -((Γ.incidenceSign 1 e₁ : ℝ) * (Γ.incidenceSign 3 e₁ : ℝ)) = 1
      rw [h1, h3]; norm_num
    have he₂ : Γ.edgeSign e₂ = 1 := by
      rw [edgeSign_pair Γ (by decide : (2 : Fin 4) ≠ 3) (by simp [Γ, e₂])]
      have h2 : Γ.incidenceSign 2 e₂ = 1 := by simp [Γ, he02.symm, he12.symm]
      have h3 : Γ.incidenceSign 3 e₂ = -1 := by
        simp [Γ, he02.symm, he12.symm, show (3 : Fin 4) ≠ 2 by decide]
      change -((Γ.incidenceSign 2 e₂ : ℝ) * (Γ.incidenceSign 3 e₂ : ℝ)) = 1
      rw [h2, h3]; norm_num
    exact ⟨he₀, he₁, he₂⟩
  have hsgnΓ' : Γ'.edgeSign f₀ = -1 ∧ Γ'.edgeSign f₁ = 1 ∧ Γ'.edgeSign f₂ = 1 := by
    have hf₀ : Γ'.edgeSign f₀ = -1 := by
      rw [edgeSign_pair Γ' (by decide : (0 : Fin 3) ≠ 1) (by simp [Γ', f₀])]
      have h0 : Γ'.incidenceSign 0 f₀ = 1 := by simp [Γ', f₀]
      have h1 : Γ'.incidenceSign 1 f₀ = 1 := by simp [Γ', f₀]
      change -((Γ'.incidenceSign 0 f₀ : ℝ) * (Γ'.incidenceSign 1 f₀ : ℝ)) = -1
      rw [h0, h1]; norm_num
    have hf₁ : Γ'.edgeSign f₁ = 1 := by
      rw [edgeSign_pair Γ' (by decide : (0 : Fin 3) ≠ 2) (by simp [Γ', f₁])]
      have h0 : Γ'.incidenceSign 0 f₁ = 1 := by simp [Γ', hf01.symm]
      have h2 : Γ'.incidenceSign 2 f₁ = -1 := by
        simp [Γ', hf01.symm, show (2 : Fin 3) ≠ 0 by decide]
      change -((Γ'.incidenceSign 0 f₁ : ℝ) * (Γ'.incidenceSign 2 f₁ : ℝ)) = 1
      rw [h0, h2]; norm_num
    have hf₂ : Γ'.edgeSign f₂ = 1 := by
      rw [edgeSign_pair Γ' (by decide : (1 : Fin 3) ≠ 2) (by simp [Γ', f₂])]
      have h1 : Γ'.incidenceSign 1 f₂ = 1 := by simp [Γ', hf02.symm, hf12.symm]
      have h2 : Γ'.incidenceSign 2 f₂ = -1 := by
        simp [Γ', hf02.symm, hf12.symm, show (2 : Fin 3) ≠ 1 by decide]
      change -((Γ'.incidenceSign 1 f₂ : ℝ) * (Γ'.incidenceSign 2 f₂ : ℝ)) = 1
      rw [h1, h2]; norm_num
    exact ⟨hf₀, hf₁, hf₂⟩
  have hdegΓ_pos : ∀ v : Fin 4, 0 < Γ.degree v := fun v ↦ by rw [hdegΓ v]; split_ifs <;> decide
  have hdegΓ'_pos : ∀ v : Fin 3, 0 < Γ'.degree v := fun v ↦ by rw [hdegΓ' v]; decide
  refine ⟨Γ, Γ', ?_, ?_, ?_, hdegΓ_pos, hdegΓ'_pos, ?_⟩
  · intro e he
    rw [weakDeleteEdges_def, Finset.mem_image]
    simp only [Γ', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨e₀, by simp [Γ], by decide⟩
    · exact ⟨e₁, by simp [Γ], by decide⟩
    · exact ⟨e₂, by simp [Γ], by decide⟩
  · intro v
    rw [hdegΓ' v, hdegΓ v.succ]
    simp [Fin.succ_ne_zero]
  · intro e he
    simp only [Γ', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simp [hsgnΓ'.1, f₀]
    · simp [hsgnΓ'.2.1, show f₁ ≠ {0, 1} by decide]
    · simp [hsgnΓ'.2.2, show f₂ ≠ {0, 1} by decide]
  · -- Compute `λ₁(Γ') = 1/2` and `λ₁(Γ) = 1` via explicit eigenbases.
    have hA' : ∀ i j : Fin 3, Γ'.adjMatrix i j =
        if i = j then 0 else if ({i, j} : Finset (Fin 3)) = f₀ then -1 else 1 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · rw [adjMatrix_apply_of_ne _ hij, Finset.sum_filter]
        have hf0 : f₀ ∉ ({f₁, f₂} : Finset (Finset (Fin 3))) := by decide
        have hf1 : f₁ ∉ ({f₂} : Finset (Finset (Fin 3))) := by decide
        change (∑ e ∈ ({f₀, f₁, f₂} : Finset (Finset (Fin 3))),
            if i ∈ e ∧ j ∈ e then Γ'.edgeSign e else 0) = _
        rw [Finset.sum_insert hf0, Finset.sum_insert hf1, Finset.sum_singleton,
          hsgnΓ'.1, hsgnΓ'.2.1, hsgnΓ'.2.2]
        have htab : ∀ a b : Fin 3, a ≠ b →
            (if a ∈ f₀ ∧ b ∈ f₀ then (-1 : ℝ) else 0) +
              ((if a ∈ f₁ ∧ b ∈ f₁ then (1 : ℝ) else 0) +
               (if a ∈ f₂ ∧ b ∈ f₂ then (1 : ℝ) else 0)) =
            if a = b then 0 else if ({a, b} : Finset (Fin 3)) = f₀ then -1 else 1 := by
          intro a b hab
          have hmem0 : ∀ x : Fin 3, (x ∈ f₀ ↔ x = 0 ∨ x = 1) := by decide
          have hmem1 : ∀ x : Fin 3, (x ∈ f₁ ↔ x = 0 ∨ x = 2) := by decide
          have hmem2 : ∀ x : Fin 3, (x ∈ f₂ ↔ x = 1 ∨ x = 2) := by decide
          have hpair0 : ∀ x y : Fin 3,
              (({x, y} : Finset (Fin 3)) = f₀ ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by decide
          simp only [hpair0, hmem0, hmem1, hmem2]
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num
        exact htab i j hij
    have hA4 : ∀ i j : Fin 4, Γ.adjMatrix i j =
        if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2)) ∨
           (i ≠ j ∧ i ≠ 0 ∧ j ≠ 0) then 1 else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        rw [adjMatrix_apply_self]
        fin_cases i <;> simp
      · rw [adjMatrix_apply_of_ne _ hij, Finset.sum_filter]
        have he0 : e₀ ∉ ({e₁, e₂} : Finset (Finset (Fin 4))) := by decide
        have he1 : e₁ ∉ ({e₂} : Finset (Finset (Fin 4))) := by decide
        change (∑ e ∈ ({e₀, e₁, e₂} : Finset (Finset (Fin 4))),
            if i ∈ e ∧ j ∈ e then Γ.edgeSign e else 0) = _
        rw [Finset.sum_insert he0, Finset.sum_insert he1, Finset.sum_singleton,
          hsgnΓ.1, hsgnΓ.2.1, hsgnΓ.2.2]
        have htab : ∀ a b : Fin 4, a ≠ b →
            (if a ∈ e₀ ∧ b ∈ e₀ then (1 : ℝ) else 0) +
              ((if a ∈ e₁ ∧ b ∈ e₁ then (1 : ℝ) else 0) +
               (if a ∈ e₂ ∧ b ∈ e₂ then (1 : ℝ) else 0)) =
            if (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
               (a ≠ b ∧ a ≠ 0 ∧ b ≠ 0) then 1 else 0 := by
          intro a b hab
          fin_cases a <;> fin_cases b
          all_goals first | exact absurd rfl hab | simp [e₀, e₁, e₂]
        exact htab i j hij
    rw [eigenvalues_fin_three_of_adjMatrix Γ' hdegΓ' hA',
      eigenvalues_fin_four_of_adjMatrix Γ hdegΓ hA4]
    norm_num

end InterlacingSection

end SignedHypergraph

end Papers.arxiv_2207_02664

