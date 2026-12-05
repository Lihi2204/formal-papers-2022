module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Ibrahim Halil Gümüş,
   Mohammad Sababheh, "Further Properties of PPT and Hyponormal Matrices", arXiv:2212.08288,
   https://arxiv.org/abs/2212.08288v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08288.BlockPPT
public import Papers.arxiv_2212_08288.PrelimsPosMaps

import PaperLib.Analysis.Matrix.BlockMajorization
import PaperLib.Analysis.Matrix.BlockPerturbation
import PaperLib.Analysis.Matrix.UnitaryPolar

/-!
# `(α, β)`-Normal Block Characterizations and Eigenvalue/Norm Bounds (`arxiv-2212.08288`)

Formalizes the first part of the Section 3 `(α, β)`-normal matrix results of `arXiv:2212.08288v1`
(`main.tex:623-772`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Block characterizations of `(α, β)`-normality (`Theorem \ref{25}`).
* Block positivity inequalities `\eqref{11}` and `Theorem \ref{18}`, including singular matrices.
* Eigenvalue majorization and norm bounds for `2√α |T| - |T^*|` and `(2 / √β) |T^*| - |T|`
  (`Corollary \ref{27}` and `Remark` L765).

## Main declarations

* `Papers.arxiv_2212_08288.theorem_25_tfae`
* `Papers.arxiv_2212_08288.eq_11_fromBlocks_alphaBetaNormal`
* `Papers.arxiv_2212_08288.theorem_18`
* `Papers.arxiv_2212_08288.isHermitian_two_smul_sqrt_abs_sub`
* `Papers.arxiv_2212_08288.isHermitian_two_smul_div_sqrt_abs_sub`
* `Papers.arxiv_2212_08288.corollary_27`
* `Papers.arxiv_2212_08288.remark_norm_abs_sub_abs_conjTranspose_le`
* `Papers.arxiv_2212_08288.remark_norm_alphaBetaNormal`

## Source correspondence

Section 3 (`Theorem \ref{25}`, `\eqref{11}`, `Theorem \ref{18}`, `Corollary \ref{27}`,
`Remark` L765) of *Further Properties of PPT and Hyponormal Matrices* (`arXiv:2212.08288v1`,
`main.tex:623-772`). See `AlphaBetaBounds.lean` for `\eqref{21}` through `Remark` L866 and the
disproofs of `Proposition` L776 and `\eqref{22}`.

## Formalization notes

None in the results formalized in this module (see `AlphaBetaBounds.lean` and
`Papers/arxiv_2212_08288/README.md`).
-/

public section

noncomputable section

open Finset Filter Set Topology
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_08288

/-! ### 1. Private Matrix, CFC, and Spectral Norm Helpers -/

section Helpers

section FintypeOnly

local instance instNonUnitalCFCMatrixAB {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℂ) IsSelfAdjoint := by
  classical
  infer_instance

variable {n : Type*} [Fintype n]

private lemma posSemidef_conjTranspose_mul_self' (T : Matrix n n ℂ) :
    (T * Tᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Tᴴ

private lemma posSemidef_cfc_sqrt (M : Matrix n n ℂ) : (CFC.sqrt M).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)

private lemma isHermitian_cfc_sqrt (M : Matrix n n ℂ) : (CFC.sqrt M).IsHermitian :=
  (posSemidef_cfc_sqrt M).isHermitian

private lemma cfc_sqrt_abs_eq (T : Matrix n n ℂ) : CFC.sqrt (Tᴴ * T) = CFC.abs T := by
  classical
  exact Matrix.PosSemidef.eq_abs_of_mul_self_eq (posSemidef_cfc_sqrt _)
    (CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg)

private lemma cfc_sqrt_abs_conjTranspose_eq (T : Matrix n n ℂ) :
    CFC.sqrt (T * Tᴴ) = CFC.abs Tᴴ := by
  classical
  refine Matrix.PosSemidef.eq_abs_of_mul_self_eq (posSemidef_cfc_sqrt _) ?_
  rw [Matrix.conjTranspose_conjTranspose]
  exact CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self' T).nonneg

private lemma cfc_sqrt_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [CFC.sqrt_zero]
  · rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, posSemidef_rpow_smul hA hc_pos, Real.sqrt_eq_rpow]

private lemma posSemidef_fromBlocks_iff_inner_herm {A B X : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hX : X.IsHermitian) :
    (Matrix.fromBlocks A X X B).PosSemidef ↔
      ∀ x y : n → ℂ,
        ‖star y ⬝ᵥ (X *ᵥ x)‖ ^ 2 ≤
          RCLike.re (star x ⬝ᵥ (A *ᵥ x)) * RCLike.re (star y ⬝ᵥ (B *ᵥ y)) := by
  nth_rw 1 [← hX.eq]
  exact posSemidef_fromBlocks_iff_inner hA hB

omit [Fintype n] in
private lemma posSemidef_fromBlocks_same' [Finite n] {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    (Matrix.fromBlocks M M M M).PosSemidef := by
  have := Fintype.ofFinite n
  have hM_herm := hM.isHermitian
  refine posSemidef_of_re_dotProduct_nonneg
    (Matrix.IsHermitian.fromBlocks hM_herm hM_herm.eq hM_herm) fun v ↦ ?_
  let u : n → ℂ := v ∘ Sum.inl + v ∘ Sum.inr
  have hm_l : ∀ i, (Matrix.fromBlocks M M M M *ᵥ v) (Sum.inl i) = (M *ᵥ u) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, u, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rfl
  have hm_r : ∀ i, (Matrix.fromBlocks M M M M *ᵥ v) (Sum.inr i) = (M *ᵥ u) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, u, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rfl
  have hv_eq : star v ⬝ᵥ (Matrix.fromBlocks M M M M *ᵥ v) = star u ⬝ᵥ (M *ᵥ u) := by
    simp only [dotProduct, Fintype.sum_sum_type, hm_l, hm_r, u, Pi.star_apply, Pi.add_apply,
      star_add, add_mul, Finset.sum_add_distrib]
    rfl
  rw [hv_eq]
  exact hM.re_dotProduct_nonneg u

private lemma inner_sq_le_of_posSemidef {M : Matrix n n ℂ} (hM : M.PosSemidef) (x y : n → ℂ) :
    ‖star y ⬝ᵥ (M *ᵥ x)‖ ^ 2 ≤
      RCLike.re (star x ⬝ᵥ (M *ᵥ x)) * RCLike.re (star y ⬝ᵥ (M *ᵥ y)) :=
  (posSemidef_fromBlocks_iff_inner_herm hM hM hM.isHermitian).mp
    (posSemidef_fromBlocks_same' hM) x y

private lemma inner_abs_le_abs (T : Matrix n n ℂ) (x y : n → ℂ) :
    ‖star y ⬝ᵥ (T *ᵥ x)‖ ^ 2 ≤
      RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x)) *
        RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y)) := by
  classical
  have hblk : (Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) Tᴴ T (CFC.sqrt (T * Tᴴ))).PosSemidef := by
    have h0 := Matrix.PosSemidef.fromBlocks_swap
      (Matrix.posSemidef_fromBlocks_abs_conjTranspose_abs T)
    rwa [← cfc_sqrt_abs_eq T, ← cfc_sqrt_abs_conjTranspose_eq T] at h0
  exact (posSemidef_fromBlocks_iff_inner (posSemidef_cfc_sqrt _)
    (posSemidef_cfc_sqrt _)).mp hblk x y

private lemma re_dotProduct_smul_real {c : ℝ} {M : Matrix n n ℂ} (x : n → ℂ) :
    RCLike.re (star x ⬝ᵥ ((c • M) *ᵥ x)) = c * RCLike.re (star x ⬝ᵥ (M *ᵥ x)) := by
  simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]

private lemma re_quad_fromBlocks_elim_neg_smul (A X B : Matrix n n ℂ) (c : ℝ) (x : n → ℂ) :
    RCLike.re (star (Sum.elim x (-((c : ℂ) • x))) ⬝ᵥ
      (Matrix.fromBlocks A X X B *ᵥ Sum.elim x (-((c : ℂ) • x)))) =
      RCLike.re (star x ⬝ᵥ (A *ᵥ x)) -
        2 * c * RCLike.re (star x ⬝ᵥ (X *ᵥ x)) +
        c ^ 2 * RCLike.re (star x ⬝ᵥ (B *ᵥ x)) := by
  let y : n → ℂ := -((c : ℂ) • x)
  have hinl : Sum.elim x y ∘ Sum.inl = x := rfl
  have hinr : Sum.elim x y ∘ Sum.inr = y := rfl
  have h12 : star x ⬝ᵥ (X *ᵥ y) = ((-c : ℝ) : ℂ) * (star x ⬝ᵥ (X *ᵥ x)) := by
    simp only [y, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg, dotProduct_smul,
      smul_eq_mul]
    push_cast; ring
  have h21 : star y ⬝ᵥ (X *ᵥ x) = ((-c : ℝ) : ℂ) * (star x ⬝ᵥ (X *ᵥ x)) := by
    simp only [y, star_neg, star_smul, Complex.star_def, Complex.conj_ofReal, neg_dotProduct,
      smul_dotProduct, smul_eq_mul]
    push_cast; ring
  have h22 : star y ⬝ᵥ (B *ᵥ y) = ((c ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ (B *ᵥ x)) := by
    simp only [y, star_neg, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_neg,
      Matrix.mulVec_smul, neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    push_cast; ring
  have hsum : star (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks A X X B *ᵥ Sum.elim x y) =
      star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (X *ᵥ y) + star y ⬝ᵥ (X *ᵥ x) + star y ⬝ᵥ (B *ᵥ y) := by
    rw [Matrix.fromBlocks_mulVec, hinl, hinr, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, dotProduct]
    ring
  rw [hsum, h12, h21, h22]
  simp only [map_add, RCLike.re_to_complex, Complex.re_ofReal_mul]
  ring

end FintypeOnly

private lemma posSemidef_fromBlocks_swap_left {n : Type*} {A B X : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef) :
    (Matrix.fromBlocks B X Xᴴ A).PosSemidef := by
  have hM' : (Matrix.fromBlocks A (Xᴴ) (Xᴴ)ᴴ B).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hM
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.PosSemidef.fromBlocks_swap hM'

private lemma posSemidef_fromBlocks_diag_one_submatrix {n : Type*} [Finite n]
    {P Q : Matrix n n ℂ} (h : (Matrix.fromBlocks P Q Q P).PosSemidef) :
    Q ≤ P := by
  have := Fintype.ofFinite n
  have h_herm : (P - Q).IsHermitian := by
    have hP := (h.submatrix (Sum.inl : n → n ⊕ n)).isHermitian
    have hQ : Q.IsHermitian := by
      have heq := h.isHermitian
      ext i j
      exact congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℂ ↦ M (Sum.inr i) (Sum.inl j)) heq
    have hP' : P.IsHermitian := by
      ext i j
      exact hP.apply i j
    exact hP'.sub hQ
  rw [Matrix.le_iff]
  refine posSemidef_of_re_dotProduct_nonneg h_herm fun x ↦ ?_
  have hnn := h.re_dotProduct_nonneg (Sum.elim x (-x))
  have hquad : star (Sum.elim x (-x)) ⬝ᵥ (Matrix.fromBlocks P Q Q P *ᵥ Sum.elim x (-x)) =
      2 * (star x ⬝ᵥ ((P - Q) *ᵥ x)) := by
    have hinl : Sum.elim x (-x) ∘ Sum.inl = x := rfl
    have hinr : Sum.elim x (-x) ∘ Sum.inr = -x := rfl
    rw [Matrix.fromBlocks_mulVec, hinl, hinr, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Pi.add_apply, Pi.neg_apply,
      Pi.sub_apply, star_neg, Matrix.mulVec_neg, Matrix.sub_mulVec, dotProduct, mul_add,
      mul_sub, mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    ring
  rw [hquad, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, RCLike.re_to_complex,
    Complex.re_ofReal_mul] at hnn
  change 0 ≤ (star x ⬝ᵥ ((P - Q) *ᵥ x)).re
  linarith

section DecidableHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma l2_opNorm_cfc_sqrt_abs (T : Matrix n n ℂ) :
    ‖CFC.sqrt (Tᴴ * T)‖ = ‖T‖ := by
  have hS := posSemidef_cfc_sqrt (Tᴴ * T)
  have hsq : ‖CFC.sqrt (Tᴴ * T)‖ ^ 2 = ‖T‖ ^ 2 := by
    calc ‖CFC.sqrt (Tᴴ * T)‖ ^ 2
        = ‖(CFC.sqrt (Tᴴ * T))ᴴ * CFC.sqrt (Tᴴ * T)‖ := by
          rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
      _ = ‖CFC.sqrt (Tᴴ * T) * CFC.sqrt (Tᴴ * T)‖ := by rw [hS.isHermitian.eq]
      _ = ‖Tᴴ * T‖ := by
          rw [CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg]
      _ = ‖T‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma l2_opNorm_cfc_sqrt_abs_conjTranspose (T : Matrix n n ℂ) :
    ‖CFC.sqrt (T * Tᴴ)‖ = ‖T‖ := by
  have hS := posSemidef_cfc_sqrt (T * Tᴴ)
  have hsq : ‖CFC.sqrt (T * Tᴴ)‖ ^ 2 = ‖T‖ ^ 2 := by
    calc ‖CFC.sqrt (T * Tᴴ)‖ ^ 2
        = ‖(CFC.sqrt (T * Tᴴ))ᴴ * CFC.sqrt (T * Tᴴ)‖ := by
          rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
      _ = ‖CFC.sqrt (T * Tᴴ) * CFC.sqrt (T * Tᴴ)‖ := by rw [hS.isHermitian.eq]
      _ = ‖T * Tᴴ‖ := by
          rw [CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self' T).nonneg]
      _ = ‖Tᴴ‖ ^ 2 := by
          simpa only [Matrix.conjTranspose_conjTranspose, sq] using
            Matrix.l2_opNorm_conjTranspose_mul_self Tᴴ
      _ = ‖T‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma l2_opNorm_le_of_neg_smul_one_le_and_eigenvalues₀_le {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {r : ℝ} (hr : 0 ≤ r) (hlow : -(r • (1 : Matrix n n ℂ)) ≤ H)
    (hhigh : ∀ j : Fin (Fintype.card n), hH.eigenvalues₀ j ≤ r) : ‖H‖ ≤ r := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim H 0, hr]
  · rw [hH.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have hup : hH.eigenvalues i ≤ r := by
      have hi : hH.eigenvalues i = hH.eigenvalues₀ (e.symm i) := by
        rw [← hH.eigenvalues_apply_equivOfCardEq (e.symm i), Equiv.apply_symm_apply]
      rw [hi]
      exact hhigh (e.symm i)
    have hlow_i : -r ≤ hH.eigenvalues i := by
      have hpos : (H + r • (1 : Matrix n n ℂ)).PosSemidef := by
        have := Matrix.le_iff.mp hlow
        simpa only [sub_neg_eq_add] using this
      let v : EuclideanSpace ℂ n := hH.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
      have hvv : star v.ofLp ⬝ᵥ v.ofLp = (1 : ℂ) := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K, hv_norm]
        simp
      have heig : H *ᵥ v.ofLp = hH.eigenvalues i • v.ofLp := hH.mulVec_eigenvectorBasis i
      have hre := hpos.re_dotProduct_nonneg v.ofLp
      have hval : RCLike.re (star v.ofLp ⬝ᵥ ((H + r • (1 : Matrix n n ℂ)) *ᵥ v.ofLp)) =
          hH.eigenvalues i + r := by
        rw [Matrix.add_mulVec, dotProduct_add, heig, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, dotProduct_smul, hvv, Complex.real_smul, Complex.real_smul,
          mul_one, mul_one]
        simp
      linarith
    exact ⟨hlow_i, hup⟩

end DecidableHelpers

end Helpers

/-! ### 2. Block Characterizations of `(α, β)`-Normality (`Theorem \ref{25}`) -/

section Theorem25

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Block-matrix characterization of `(α, β)`-normality (`Theorem \ref{25}`): for `0 < α ≤ 1 ≤ β`,
`IsAlphaBetaNormal α β T` is equivalent to both the `(α⁻¹, β)` and `(α⁻², β²)` block positivity
conditions (valid for all square matrices `T`, including singular ones). -/
theorem theorem_25_tfae (T : Matrix n n ℂ) {α β : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ1 : 1 ≤ β) :
    List.TFAE [
      IsAlphaBetaNormal α β T,
      (Matrix.fromBlocks (α⁻¹ • (T * Tᴴ)) (Tᴴ * T) (Tᴴ * T) (α⁻¹ • (Tᴴ * T))).PosSemidef ∧
        (Matrix.fromBlocks (β • (Tᴴ * T)) (T * Tᴴ) (T * Tᴴ) (β • (T * Tᴴ))).PosSemidef,
      (Matrix.fromBlocks ((α ^ 2)⁻¹ • (T * Tᴴ)) (Tᴴ * T) (Tᴴ * T)
        ((α ^ 2)⁻¹ • (T * Tᴴ))).PosSemidef ∧
        (Matrix.fromBlocks ((β ^ 2) • (Tᴴ * T)) (T * Tᴴ) (T * Tᴴ)
          ((β ^ 2) • (Tᴴ * T))).PosSemidef
    ] := by
  have hA_psd : (Tᴴ * T).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self T
  have hB_psd : (T * Tᴴ).PosSemidef := posSemidef_conjTranspose_mul_self' T
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  tfae_have 1 → 2 := fun hT ↦ by
    obtain ⟨_, _, _, h1, h2⟩ := isAlphaBetaNormal_iff.mp hT
    refine ⟨?_, ?_⟩
    · rw [posSemidef_fromBlocks_iff_inner_herm (hB_psd.smul (inv_nonneg.mpr hα.le))
        (hA_psd.smul (inv_nonneg.mpr hα.le)) hA_psd.isHermitian]
      intro x y
      have hcs := inner_sq_le_of_posSemidef hA_psd x y
      have hle_x : α ^ 2 * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) ≤
          RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) := by
        have hpos := (Matrix.le_iff.mp h1).re_dotProduct_nonneg x
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg,
          re_dotProduct_smul_real] at hpos
        exact hpos
      have hx' : RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) ≤
          (α⁻¹ ^ 2) * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) := by
        have hmul := mul_le_mul_of_nonneg_left hle_x (sq_nonneg α⁻¹)
        have hinv : α⁻¹ ^ 2 * α ^ 2 = 1 := by field_simp [hα.ne']
        rw [← mul_assoc, hinv, one_mul] at hmul
        exact hmul
      have hy_nn : 0 ≤ RCLike.re (star y ⬝ᵥ ((Tᴴ * T) *ᵥ y)) := hA_psd.re_dotProduct_nonneg y
      rw [re_dotProduct_smul_real, re_dotProduct_smul_real]
      calc ‖star y ⬝ᵥ ((Tᴴ * T) *ᵥ x)‖ ^ 2
          ≤ RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) *
              RCLike.re (star y ⬝ᵥ ((Tᴴ * T) *ᵥ y)) := hcs
        _ ≤ (α⁻¹ ^ 2 * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x))) *
              RCLike.re (star y ⬝ᵥ ((Tᴴ * T) *ᵥ y)) :=
            mul_le_mul_of_nonneg_right hx' hy_nn
        _ = (α⁻¹ * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x))) *
              (α⁻¹ * RCLike.re (star y ⬝ᵥ ((Tᴴ * T) *ᵥ y))) := by ring
    · rw [posSemidef_fromBlocks_iff_inner_herm (hA_psd.smul hβ.le) (hB_psd.smul hβ.le)
        hB_psd.isHermitian]
      intro x y
      have hcs := inner_sq_le_of_posSemidef hB_psd x y
      have hle_x : RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) ≤
          β ^ 2 * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) := by
        have hpos := (Matrix.le_iff.mp h2).re_dotProduct_nonneg x
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg,
          re_dotProduct_smul_real] at hpos
        exact hpos
      have hy_nn : 0 ≤ RCLike.re (star y ⬝ᵥ ((T * Tᴴ) *ᵥ y)) := hB_psd.re_dotProduct_nonneg y
      rw [re_dotProduct_smul_real, re_dotProduct_smul_real]
      calc ‖star y ⬝ᵥ ((T * Tᴴ) *ᵥ x)‖ ^ 2
          ≤ RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) *
              RCLike.re (star y ⬝ᵥ ((T * Tᴴ) *ᵥ y)) := hcs
        _ ≤ (β ^ 2 * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x))) *
              RCLike.re (star y ⬝ᵥ ((T * Tᴴ) *ᵥ y)) :=
            mul_le_mul_of_nonneg_right hle_x hy_nn
        _ = (β * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x))) *
              (β * RCLike.re (star y ⬝ᵥ ((T * Tᴴ) *ᵥ y))) := by ring
  tfae_have 2 → 1 := fun ⟨hM₁, hM₂⟩ ↦ by
    refine isAlphaBetaNormal_iff.mpr ⟨hα.le, hα1, hβ1, ?_, ?_⟩
    · rw [Matrix.le_iff]
      refine posSemidef_of_re_dotProduct_nonneg
        (hB_psd.isHermitian.sub (hA_psd.isHermitian.smul (star_trivial _))) fun x ↦ ?_
      have hnn := hM₁.re_dotProduct_nonneg (Sum.elim x (-((α : ℂ) • x)))
      rw [re_quad_fromBlocks_elim_neg_smul, re_dotProduct_smul_real,
        re_dotProduct_smul_real] at hnn
      have h1 : α ^ 2 * α⁻¹ = α := by field_simp [hα.ne']
      have hcancel : α ^ 2 * (α⁻¹ * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x))) =
          α * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) := by
        rw [← mul_assoc, h1]
      rw [hcancel] at hnn
      have hnn' : 0 ≤ α⁻¹ * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) -
          α * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hnn') hα.le
      have hre : RCLike.re (star x ⬝ᵥ ((T * Tᴴ - (α ^ 2) • (Tᴴ * T)) *ᵥ x)) =
          RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) -
            α ^ 2 * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, re_dotProduct_smul_real]
      have hid1 : α * (α * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x))) =
          α ^ 2 * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) := by ring
      have hid2 : α * (α⁻¹ * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x))) =
          RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      linarith
    · rw [Matrix.le_iff]
      refine posSemidef_of_re_dotProduct_nonneg
        ((hA_psd.isHermitian.smul (star_trivial _)).sub hB_psd.isHermitian) fun x ↦ ?_
      have hnn := hM₂.re_dotProduct_nonneg (Sum.elim x (-(((β⁻¹ : ℝ) : ℂ) • x)))
      rw [re_quad_fromBlocks_elim_neg_smul, re_dotProduct_smul_real,
        re_dotProduct_smul_real] at hnn
      have h1 : (β⁻¹) ^ 2 * β = β⁻¹ := by field_simp [hβ.ne']
      have hcancel : (β⁻¹) ^ 2 * (β * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x))) =
          β⁻¹ * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) := by
        rw [← mul_assoc, h1]
      rw [hcancel] at hnn
      have hnn' : 0 ≤ β * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) -
          β⁻¹ * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hnn') hβ.le
      have hre : RCLike.re (star x ⬝ᵥ (((β ^ 2) • (Tᴴ * T) - T * Tᴴ) *ᵥ x)) =
          β ^ 2 * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) -
            RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, re_dotProduct_smul_real]
      have hid1 : β * (β * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x))) =
          β ^ 2 * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) := by ring
      have hid2 : β * (β⁻¹ * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x))) =
          RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
      linarith
  tfae_have 1 → 3 := fun hT ↦ by
    obtain ⟨_, _, _, h1, h2⟩ := isAlphaBetaNormal_iff.mp hT
    have h1' : Tᴴ * T ≤ (α ^ 2)⁻¹ • (T * Tᴴ) := by
      have hsm := smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg α))
      rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hα.ne'), one_smul] at hsm
    refine ⟨?_, ?_⟩
    · rw [posSemidef_fromBlocks_iff_inner_herm (hB_psd.smul (inv_nonneg.mpr (sq_nonneg α)))
        (hB_psd.smul (inv_nonneg.mpr (sq_nonneg α))) hA_psd.isHermitian]
      intro x y
      have hcs := inner_sq_le_of_posSemidef hA_psd x y
      have hle_x : RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) ≤
          (α ^ 2)⁻¹ * RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) := by
        have hpos := (Matrix.le_iff.mp h1').re_dotProduct_nonneg x
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg,
          re_dotProduct_smul_real] at hpos
        exact hpos
      have hle_y : RCLike.re (star y ⬝ᵥ ((Tᴴ * T) *ᵥ y)) ≤
          (α ^ 2)⁻¹ * RCLike.re (star y ⬝ᵥ ((T * Tᴴ) *ᵥ y)) := by
        have hpos := (Matrix.le_iff.mp h1').re_dotProduct_nonneg y
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg,
          re_dotProduct_smul_real] at hpos
        exact hpos
      rw [re_dotProduct_smul_real, re_dotProduct_smul_real]
      exact hcs.trans (mul_le_mul hle_x hle_y (hA_psd.re_dotProduct_nonneg y)
        (mul_nonneg (inv_nonneg.mpr (sq_nonneg α)) (hB_psd.re_dotProduct_nonneg x)))
    · rw [posSemidef_fromBlocks_iff_inner_herm (hA_psd.smul (sq_nonneg β))
        (hA_psd.smul (sq_nonneg β)) hB_psd.isHermitian]
      intro x y
      have hcs := inner_sq_le_of_posSemidef hB_psd x y
      have hle_x : RCLike.re (star x ⬝ᵥ ((T * Tᴴ) *ᵥ x)) ≤
          β ^ 2 * RCLike.re (star x ⬝ᵥ ((Tᴴ * T) *ᵥ x)) := by
        have hpos := (Matrix.le_iff.mp h2).re_dotProduct_nonneg x
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg,
          re_dotProduct_smul_real] at hpos
        exact hpos
      have hle_y : RCLike.re (star y ⬝ᵥ ((T * Tᴴ) *ᵥ y)) ≤
          β ^ 2 * RCLike.re (star y ⬝ᵥ ((Tᴴ * T) *ᵥ y)) := by
        have hpos := (Matrix.le_iff.mp h2).re_dotProduct_nonneg y
        rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg,
          re_dotProduct_smul_real] at hpos
        exact hpos
      rw [re_dotProduct_smul_real, re_dotProduct_smul_real]
      exact hcs.trans (mul_le_mul hle_x hle_y (hB_psd.re_dotProduct_nonneg y)
        (mul_nonneg (sq_nonneg β) (hA_psd.re_dotProduct_nonneg x)))
  tfae_have 3 → 1 := fun ⟨hM₁, hM₂⟩ ↦ by
    refine isAlphaBetaNormal_iff.mpr ⟨hα.le, hα1, hβ1, ?_, ?_⟩
    · have hle : Tᴴ * T ≤ (α ^ 2)⁻¹ • (T * Tᴴ) := posSemidef_fromBlocks_diag_one_submatrix hM₁
      have hsm := smul_le_smul_of_nonneg_left hle (sq_nonneg α)
      rwa [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hα.ne'), one_smul] at hsm
    · exact posSemidef_fromBlocks_diag_one_submatrix hM₂
  tfae_finish

end Theorem25

/-! ### 3. Block Positivity `\eqref{11}`, `Theorem \ref{18}`, `Corollary \ref{27}`,
    and `Remark` L765 -/

section Theorem18AndCorollary27

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma eq_11_second_of_alphaBetaNormal {α β : ℝ} {T : Matrix n n ℂ}
    (hT : IsAlphaBetaNormal α β T) :
    (Matrix.fromBlocks (Real.sqrt β • CFC.sqrt (Tᴴ * T)) Tᴴ T
      (Real.sqrt β • CFC.sqrt (Tᴴ * T))).PosSemidef := by
  have hβ1 : 1 ≤ β := (isAlphaBetaNormal_iff.mp hT).2.2.1
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ1
  have hS_psd := posSemidef_cfc_sqrt (Tᴴ * T)
  rw [posSemidef_fromBlocks_iff_inner (hS_psd.smul (Real.sqrt_nonneg β))
    (hS_psd.smul (Real.sqrt_nonneg β))]
  intro x y
  have hcs := inner_abs_le_abs T x y
  have hle_y : RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y)) ≤
      β * RCLike.re (star y ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ y)) := by
    have hpos := (Matrix.le_iff.mp hT.abs_le.2).re_dotProduct_nonneg y
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, re_dotProduct_smul_real] at hpos
    exact hpos
  have hx_nn : 0 ≤ RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x)) :=
    hS_psd.re_dotProduct_nonneg x
  rw [re_dotProduct_smul_real, re_dotProduct_smul_real]
  calc ‖star y ⬝ᵥ (T *ᵥ x)‖ ^ 2
      ≤ RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x)) *
          RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y)) := hcs
    _ ≤ RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x)) *
          (β * RCLike.re (star y ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ y))) :=
        mul_le_mul_of_nonneg_left hle_y hx_nn
    _ = (Real.sqrt β * RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x))) *
          (Real.sqrt β * RCLike.re (star y ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ y))) := by
        calc RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x)) *
              (β * RCLike.re (star y ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ y)))
            = RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x)) *
                ((Real.sqrt β * Real.sqrt β) *
                  RCLike.re (star y ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ y))) := by
              rw [Real.mul_self_sqrt hβ0]
          _ = (Real.sqrt β * RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x))) *
                (Real.sqrt β * RCLike.re (star y ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ y))) := by ring

/-- Block positivity inequalities `\eqref{11}` for `(α, β)`-normal matrices (`0 < α`). -/
theorem eq_11_fromBlocks_alphaBetaNormal {α β : ℝ} {T : Matrix n n ℂ}
    (hα : 0 < α) (hT : IsAlphaBetaNormal α β T) :
    (Matrix.fromBlocks ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ)) Tᴴ T
      ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ))).PosSemidef ∧
    (Matrix.fromBlocks (Real.sqrt β • CFC.sqrt (Tᴴ * T)) Tᴴ T
      (Real.sqrt β • CFC.sqrt (Tᴴ * T))).PosSemidef := by
  refine ⟨?_, eq_11_second_of_alphaBetaNormal hT⟩
  have hS'_psd := posSemidef_cfc_sqrt (T * Tᴴ)
  rw [posSemidef_fromBlocks_iff_inner (hS'_psd.smul (inv_nonneg.mpr (Real.sqrt_nonneg α)))
    (hS'_psd.smul (inv_nonneg.mpr (Real.sqrt_nonneg α)))]
  intro x y
  have hcs := inner_abs_le_abs T x y
  have hle_x : RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x)) ≤
      α⁻¹ * RCLike.re (star x ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ x)) := by
    have h1 := smul_le_smul_of_nonneg_left hT.abs_le.1 (inv_nonneg.mpr hα.le)
    rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at h1
    have hpos := (Matrix.le_iff.mp h1).re_dotProduct_nonneg x
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, re_dotProduct_smul_real] at hpos
    exact hpos
  have hy_nn : 0 ≤ RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y)) :=
    hS'_psd.re_dotProduct_nonneg y
  have hinv_sq : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hα.le]
  rw [re_dotProduct_smul_real, re_dotProduct_smul_real]
  calc ‖star y ⬝ᵥ (T *ᵥ x)‖ ^ 2
      ≤ RCLike.re (star x ⬝ᵥ (CFC.sqrt (Tᴴ * T) *ᵥ x)) *
          RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y)) := hcs
    _ ≤ (α⁻¹ * RCLike.re (star x ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ x))) *
          RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y)) :=
        mul_le_mul_of_nonneg_right hle_x hy_nn
    _ = ((Real.sqrt α)⁻¹ * RCLike.re (star x ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ x))) *
          ((Real.sqrt α)⁻¹ * RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y))) := by
        calc (α⁻¹ * RCLike.re (star x ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ x))) *
              RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y))
            = (((Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹) *
                RCLike.re (star x ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ x))) *
                RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y)) := by rw [hinv_sq]
          _ = ((Real.sqrt α)⁻¹ * RCLike.re (star x ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ x))) *
                ((Real.sqrt α)⁻¹ * RCLike.re (star y ⬝ᵥ (CFC.sqrt (T * Tᴴ) *ᵥ y))) := by ring

/-- Second block positivity inequality of `Theorem \ref{18}` for `(α, β)`-normal matrices. -/
theorem theorem_18_second {α β : ℝ} {T : Matrix n n ℂ}
    (hT : IsAlphaBetaNormal α β T) :
    (Matrix.fromBlocks (Real.sqrt β • CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ))
      (CFC.sqrt (T * Tᴴ)) (Real.sqrt β • CFC.sqrt (T * Tᴴ))).PosSemidef := by
  obtain ⟨U, hU, hTU⟩ := exists_unitary_polar_decomp T
  have h11 := posSemidef_fromBlocks_swap_left (eq_11_second_of_alphaBetaNormal hT)
  let Q : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 1 0 0 Uᴴ
  have hQh : Qᴴ = Matrix.fromBlocks 1 0 0 U := by
    simp [Q, Matrix.fromBlocks_conjTranspose]
  have hconj : Qᴴ * Matrix.fromBlocks (Real.sqrt β • CFC.sqrt (Tᴴ * T)) T Tᴴ
      (Real.sqrt β • CFC.sqrt (Tᴴ * T)) * Q =
      Matrix.fromBlocks (Real.sqrt β • CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ))
        (CFC.sqrt (T * Tᴴ)) (Real.sqrt β • CFC.sqrt (T * Tᴴ)) := by
    have h1 : T * Uᴴ = CFC.sqrt (T * Tᴴ) := self_mul_conjTranspose_unitary_of_polar hU hTU
    have h2 : U * Tᴴ = CFC.sqrt (T * Tᴴ) := unitary_mul_conjTranspose_of_polar hU hTU
    have h3 : U * (Real.sqrt β • CFC.sqrt (Tᴴ * T)) * Uᴴ = Real.sqrt β • CFC.sqrt (T * Tᴴ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← abs_conjTranspose_eq_unitary_conj hU hTU]
    simp only [Q, hQh, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1, h2, h3]
  rw [← hconj]
  exact h11.conjTranspose_mul_mul_same Q

/-- Modulus block positivity (`Theorem \ref{18}`) for `(α, β)`-normal matrices (`0 < α`). -/
theorem theorem_18 {α β : ℝ} {T : Matrix n n ℂ}
    (hα : 0 < α) (hT : IsAlphaBetaNormal α β T) :
    (Matrix.fromBlocks ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ)) (CFC.sqrt (Tᴴ * T))
      (CFC.sqrt (Tᴴ * T)) ((Real.sqrt α)⁻¹ • CFC.sqrt (Tᴴ * T))).PosSemidef ∧
    (Matrix.fromBlocks (Real.sqrt β • CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ))
      (CFC.sqrt (T * Tᴴ)) (Real.sqrt β • CFC.sqrt (T * Tᴴ))).PosSemidef := by
  refine ⟨?_, theorem_18_second hT⟩
  obtain ⟨U, hU, hTU⟩ := exists_unitary_polar_decomp T
  have h11 := (eq_11_fromBlocks_alphaBetaNormal hα hT).1
  let Q : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 1 0 0 U
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj : Qᴴ * Matrix.fromBlocks ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ)) Tᴴ T
      ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ)) * Q =
      Matrix.fromBlocks ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ)) (CFC.sqrt (Tᴴ * T))
        (CFC.sqrt (Tᴴ * T)) ((Real.sqrt α)⁻¹ • CFC.sqrt (Tᴴ * T)) := by
    have h1 : Tᴴ * U = CFC.sqrt (Tᴴ * T) := conjTranspose_mul_unitary_of_polar hU hTU
    have h2 : Uᴴ * T = CFC.sqrt (Tᴴ * T) := conjTranspose_unitary_mul_polar hU hTU
    have h3 : Uᴴ * ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ)) * U =
        (Real.sqrt α)⁻¹ • CFC.sqrt (Tᴴ * T) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, abs_conjTranspose_eq_unitary_conj hU hTU,
        ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul,
        Matrix.mul_assoc (CFC.sqrt (Tᴴ * T)), hUU, Matrix.mul_one]
    simp only [Q, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1, h2, h3]
  rw [← hconj]
  exact h11.conjTranspose_mul_mul_same Q

end Theorem18AndCorollary27

section HermitianWitnesses

local instance instNonUnitalCFCMatrixWitness {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℂ) IsSelfAdjoint := by
  classical
  infer_instance

/-- Hermitian witness for `(2 * Real.sqrt α) • |T| - |T^*|`. -/
lemma isHermitian_two_smul_sqrt_abs_sub {m : Type*} [Fintype m]
    (α : ℝ) (T : Matrix m m ℂ) :
    ((2 * Real.sqrt α) • CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ)).IsHermitian :=
  ((isHermitian_cfc_sqrt _).smul (star_trivial _)).sub (isHermitian_cfc_sqrt _)

/-- Hermitian witness for `(2 / Real.sqrt β) • |T^*| - |T|`. -/
lemma isHermitian_two_smul_div_sqrt_abs_sub {m : Type*} [Fintype m]
    (β : ℝ) (T : Matrix m m ℂ) :
    ((2 / Real.sqrt β) • CFC.sqrt (T * Tᴴ) - CFC.sqrt (Tᴴ * T)).IsHermitian :=
  ((isHermitian_cfc_sqrt _).smul (star_trivial _)).sub (isHermitian_cfc_sqrt _)

end HermitianWitnesses

section Corollary27AndRemark

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma corollary_27_first {α β : ℝ} {T : Matrix n n ℂ} (hT : IsAlphaBetaNormal α β T)
    (j : Fin (Fintype.card n)) :
    (isHermitian_two_smul_sqrt_abs_sub α T).eigenvalues₀ j ≤
      (isHermitian_cfc_sqrt (T * Tᴴ)).eigenvalues₀ j := by
  have hα0 : 0 ≤ α := (isAlphaBetaNormal_iff.mp hT).1
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hL_eq : (2 * Real.sqrt 0) • CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ) =
        -CFC.sqrt (T * Tᴴ) := by
      simp
    have hle : -CFC.sqrt (T * Tᴴ) ≤ CFC.sqrt (T * Tᴴ) := by
      rw [Matrix.le_iff, sub_neg_eq_add, ← two_smul ℝ]
      exact (posSemidef_cfc_sqrt _).smul (by norm_num)
    have hstep := Matrix.IsHermitian.eigenvalues₀_le_of_le (isHermitian_cfc_sqrt (T * Tᴴ)).neg
      (isHermitian_cfc_sqrt (T * Tᴴ)) hle j
    have hcongr := Matrix.IsHermitian.eigenvalues₀_congr hL_eq
      (isHermitian_two_smul_sqrt_abs_sub 0 T) (isHermitian_cfc_sqrt (T * Tᴴ)).neg
    rw [congrFun hcongr j]
    exact hstep
  · have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    have hM1 := (eq_11_fromBlocks_alphaBetaNormal hα_pos hT).1
    have hsc : (Matrix.fromBlocks (CFC.sqrt (T * Tᴴ)) (Real.sqrt α • T)ᴴ (Real.sqrt α • T)
        (CFC.sqrt (T * Tᴴ))).PosSemidef := by
      have heq : Matrix.fromBlocks (CFC.sqrt (T * Tᴴ)) (Real.sqrt α • T)ᴴ (Real.sqrt α • T)
          (CFC.sqrt (T * Tᴴ)) =
          Real.sqrt α • Matrix.fromBlocks ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ)) Tᴴ T
            ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ)) := by
        rw [Matrix.fromBlocks_smul, smul_smul, mul_inv_cancel₀ hsα.ne', one_smul]
        congr 1
        rw [Matrix.conjTranspose_smul, star_trivial]
      rw [heq]
      exact hM1.smul hsα.le
    have hsc_swap : (Matrix.fromBlocks (CFC.sqrt (T * Tᴴ)) (Real.sqrt α • T)
        (Real.sqrt α • T)ᴴ (CFC.sqrt (T * Tᴴ))).PosSemidef :=
      posSemidef_fromBlocks_swap_left hsc
    have hppt : IsPPTBlock (CFC.sqrt (T * Tᴴ)) (CFC.sqrt (T * Tᴴ)) (Real.sqrt α • T) :=
      IsPPTBlock.of_posSemidef hsc hsc_swap
    have hcor := (corollary_26 hppt (t := 1 / 2) ⟨by norm_num, by norm_num⟩ j).1
    have hmean_1 : Matrix.posSemidefWeightedGeometricMean (1 / 2 : ℝ)
        (CFC.sqrt (T * Tᴴ)) (CFC.sqrt (T * Tᴴ)) = CFC.sqrt (T * Tᴴ) :=
      (posSemidef_cfc_sqrt _).posSemidefWeightedGeometricMean_self ⟨by norm_num, by norm_num⟩
    have hmean_2 : Matrix.posSemidefWeightedGeometricMean (1 - (1 / 2 : ℝ))
        (CFC.sqrt (T * Tᴴ)) (CFC.sqrt (T * Tᴴ)) = CFC.sqrt (T * Tᴴ) :=
      (posSemidef_cfc_sqrt _).posSemidefWeightedGeometricMean_self ⟨by norm_num, by norm_num⟩
    have habs_s : CFC.sqrt ((Real.sqrt α • T)ᴴ * (Real.sqrt α • T)) =
        Real.sqrt α • CFC.sqrt (Tᴴ * T) := by
      have hprod : (Real.sqrt α • T)ᴴ * (Real.sqrt α • T) = (Real.sqrt α ^ 2) • (Tᴴ * T) := by
        rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, sq]
      rw [hprod, cfc_sqrt_smul_of_nonneg (sq_nonneg _) (Matrix.posSemidef_conjTranspose_mul_self T),
        Real.sqrt_sq hsα.le]
    have hL_eq : (2 : ℝ) • CFC.sqrt ((Real.sqrt α • T)ᴴ * (Real.sqrt α • T)) -
        Matrix.posSemidefWeightedGeometricMean (1 / 2 : ℝ) (CFC.sqrt (T * Tᴴ))
          (CFC.sqrt (T * Tᴴ)) =
        (2 * Real.sqrt α) • CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ) := by
      rw [hmean_1, habs_s, smul_smul]
    have hL_congr := Matrix.IsHermitian.eigenvalues₀_congr hL_eq
      (isHermitian_two_smul_abs_sub (CFC.sqrt (T * Tᴴ)) (CFC.sqrt (T * Tᴴ))
        (Real.sqrt α • T) (1 / 2))
      (isHermitian_two_smul_sqrt_abs_sub α T)
    have hR_congr := Matrix.IsHermitian.eigenvalues₀_congr hmean_2
      (Matrix.isHermitian_posSemidefWeightedGeometricMean (1 - (1 / 2 : ℝ))
        (CFC.sqrt (T * Tᴴ)) (CFC.sqrt (T * Tᴴ)))
      (isHermitian_cfc_sqrt (T * Tᴴ))
    rw [congrFun hL_congr j, congrFun hR_congr j] at hcor
    exact hcor

private lemma corollary_27_second {α β : ℝ} {T : Matrix n n ℂ} (hT : IsAlphaBetaNormal α β T)
    (j : Fin (Fintype.card n)) :
    (isHermitian_two_smul_div_sqrt_abs_sub β T).eigenvalues₀ j ≤
      (isHermitian_cfc_sqrt (Tᴴ * T)).eigenvalues₀ j := by
  have hβ1 : 1 ≤ β := (isAlphaBetaNormal_iff.mp hT).2.2.1
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hβ1)
  let c : ℝ := (Real.sqrt β)⁻¹
  have hc : 0 < c := inv_pos.mpr hsβ
  have hM2 := eq_11_second_of_alphaBetaNormal hT
  have hsc : (Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) (c • T)ᴴ (c • T)
      (CFC.sqrt (Tᴴ * T))).PosSemidef := by
    have heq : Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) (c • T)ᴴ (c • T) (CFC.sqrt (Tᴴ * T)) =
        c • Matrix.fromBlocks (Real.sqrt β • CFC.sqrt (Tᴴ * T)) Tᴴ T
          (Real.sqrt β • CFC.sqrt (Tᴴ * T)) := by
      rw [Matrix.fromBlocks_smul, smul_smul, inv_mul_cancel₀ hsβ.ne', one_smul]
      congr 1
      rw [Matrix.conjTranspose_smul, star_trivial]
    rw [heq]
    exact hM2.smul hc.le
  have hsc_swap : (Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) (c • T) (c • T)ᴴ
      (CFC.sqrt (Tᴴ * T))).PosSemidef := posSemidef_fromBlocks_swap_left hsc
  have hppt : IsPPTBlock (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T)) (c • T) :=
    IsPPTBlock.of_posSemidef hsc hsc_swap
  have hcor := (corollary_26 hppt (t := 1 / 2) ⟨by norm_num, by norm_num⟩ j).2
  have hmean_1 : Matrix.posSemidefWeightedGeometricMean (1 - (1 / 2 : ℝ))
      (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T)) = CFC.sqrt (Tᴴ * T) :=
    (posSemidef_cfc_sqrt _).posSemidefWeightedGeometricMean_self ⟨by norm_num, by norm_num⟩
  have hmean_2 : Matrix.posSemidefWeightedGeometricMean (1 / 2 : ℝ)
      (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T)) = CFC.sqrt (Tᴴ * T) :=
    (posSemidef_cfc_sqrt _).posSemidefWeightedGeometricMean_self ⟨by norm_num, by norm_num⟩
  have habs_c : CFC.sqrt ((c • T) * (c • T)ᴴ) = c • CFC.sqrt (T * Tᴴ) := by
    have hprod : (c • T) * (c • T)ᴴ = (c ^ 2) • (T * Tᴴ) := by
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, sq]
    rw [hprod, cfc_sqrt_smul_of_nonneg (sq_nonneg c) (posSemidef_conjTranspose_mul_self' T),
      Real.sqrt_sq hc.le]
  have hL_eq : (2 : ℝ) • CFC.sqrt ((c • T) * (c • T)ᴴ) -
      Matrix.posSemidefWeightedGeometricMean (1 - (1 / 2 : ℝ)) (CFC.sqrt (Tᴴ * T))
        (CFC.sqrt (Tᴴ * T)) =
      (2 / Real.sqrt β) • CFC.sqrt (T * Tᴴ) - CFC.sqrt (Tᴴ * T) := by
    rw [hmean_1, habs_c, smul_smul, div_eq_mul_inv]
  have hL_congr := Matrix.IsHermitian.eigenvalues₀_congr hL_eq
    (isHermitian_two_smul_abs_conjTranspose_sub (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T))
      (c • T) (1 / 2))
    (isHermitian_two_smul_div_sqrt_abs_sub β T)
  have hR_congr := Matrix.IsHermitian.eigenvalues₀_congr hmean_2
    (Matrix.isHermitian_posSemidefWeightedGeometricMean (1 / 2 : ℝ)
      (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (Tᴴ * T)))
    (isHermitian_cfc_sqrt (Tᴴ * T))
  rw [congrFun hL_congr j, congrFun hR_congr j] at hcor
  exact hcor

/-- Eigenvalue majorization bounds (`Corollary \ref{27}`) for `(α, β)`-normal matrices:
`λ_j(2√α |T| - |T^*|) ≤ λ_j(|T^*|)` and `λ_j((2 / √β) |T^*| - |T|) ≤ λ_j(|T|)`
for every index `j`. -/
theorem corollary_27 {α β : ℝ} {T : Matrix n n ℂ} (hT : IsAlphaBetaNormal α β T) :
    ∀ j : Fin (Fintype.card n),
      (isHermitian_two_smul_sqrt_abs_sub α T).eigenvalues₀ j ≤
        (Matrix.nonneg_iff_posSemidef.mp
          (CFC.sqrt_nonneg (T * Tᴴ))).isHermitian.eigenvalues₀ j ∧
      (isHermitian_two_smul_div_sqrt_abs_sub β T).eigenvalues₀ j ≤
        (Matrix.nonneg_iff_posSemidef.mp
          (CFC.sqrt_nonneg (Tᴴ * T))).isHermitian.eigenvalues₀ j :=
  fun j ↦ ⟨corollary_27_first hT j, corollary_27_second hT j⟩

/-- For any square complex matrix `T`, `‖|T| - |T^*|‖ ≤ ‖T‖` (`Remark` L765). -/
theorem remark_norm_abs_sub_abs_conjTranspose_le (T : Matrix n n ℂ) :
    ‖CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ)‖ ≤ ‖T‖ := by
  have hS := posSemidef_cfc_sqrt (Tᴴ * T)
  have hS' := posSemidef_cfc_sqrt (T * Tᴴ)
  have hS_le : CFC.sqrt (Tᴴ * T) ≤ ‖T‖ • (1 : Matrix n n ℂ) := by
    simpa only [l2_opNorm_cfc_sqrt_abs] using posSemidef_le_l2_opNorm_smul_one hS
  have hS'_le : CFC.sqrt (T * Tᴴ) ≤ ‖T‖ • (1 : Matrix n n ℂ) := by
    simpa only [l2_opNorm_cfc_sqrt_abs_conjTranspose] using posSemidef_le_l2_opNorm_smul_one hS'
  have hH : (CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ)).IsHermitian :=
    hS.isHermitian.sub hS'.isHermitian
  have hlow : -(‖T‖ • (1 : Matrix n n ℂ)) ≤ CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ) := by
    rw [Matrix.le_iff, sub_neg_eq_add]
    have h2 : (‖T‖ • (1 : Matrix n n ℂ) - CFC.sqrt (T * Tᴴ)).PosSemidef := Matrix.le_iff.mp hS'_le
    rw [show CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ) + ‖T‖ • (1 : Matrix n n ℂ) =
        CFC.sqrt (Tᴴ * T) + (‖T‖ • (1 : Matrix n n ℂ) - CFC.sqrt (T * Tᴴ)) by abel]
    exact hS.add h2
  have hhigh : CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ) ≤ ‖T‖ • (1 : Matrix n n ℂ) := by
    rw [Matrix.le_iff]
    have h1 : (‖T‖ • (1 : Matrix n n ℂ) - CFC.sqrt (Tᴴ * T)).PosSemidef := Matrix.le_iff.mp hS_le
    rw [show ‖T‖ • (1 : Matrix n n ℂ) - (CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ)) =
        (‖T‖ • (1 : Matrix n n ℂ) - CFC.sqrt (Tᴴ * T)) + CFC.sqrt (T * Tᴴ) by abel]
    exact h1.add hS'
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim (CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ)) 0]
  · refine l2_opNorm_le_of_neg_smul_one_le_and_eigenvalues₀_le hH (norm_nonneg T) hlow fun j ↦ ?_
    have heig := Matrix.IsHermitian.eigenvalues₀_le_of_le hH
      ((Matrix.PosSemidef.one.smul (norm_nonneg T)).isHermitian) hhigh j
    have h1_le : ((Matrix.PosSemidef.one (n := n) (R := ℂ)).smul
        (norm_nonneg T)).isHermitian.eigenvalues₀ j ≤ ‖T‖ := by
      have hpos : (‖T‖ • (1 : Matrix n n ℂ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (norm_nonneg T)
      calc hpos.isHermitian.eigenvalues₀ j
          ≤ hpos.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
            hpos.isHermitian.eigenvalues₀_antitone (Fin.zero_le j)
        _ = ‖‖T‖ • (1 : Matrix n n ℂ)‖ := hpos.l2_opNorm_eq_eigenvalues₀_zero.symm
        _ = ‖T‖ := by
            rw [norm_smul, Real.norm_of_nonneg (norm_nonneg T), norm_one, mul_one]
    exact heig.trans h1_le

/-- Norm bounds for `(α, β)`-normal matrices (`Remark` L765):
`‖2√α |T| - |T^*|‖ ≤ ‖T‖` and `‖(2 / √β) |T^*| - |T|‖ ≤ ‖T‖`. -/
theorem remark_norm_alphaBetaNormal {α β : ℝ} {T : Matrix n n ℂ}
    (hT : IsAlphaBetaNormal α β T) :
    ‖(2 * Real.sqrt α) • CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ)‖ ≤ ‖T‖ ∧
      ‖(2 / Real.sqrt β) • CFC.sqrt (T * Tᴴ) - CFC.sqrt (Tᴴ * T)‖ ≤ ‖T‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim _ (0 : Matrix n n ℂ)]
  · have hS := posSemidef_cfc_sqrt (Tᴴ * T)
    have hS' := posSemidef_cfc_sqrt (T * Tᴴ)
    have hS_le : CFC.sqrt (Tᴴ * T) ≤ ‖T‖ • (1 : Matrix n n ℂ) := by
      simpa only [l2_opNorm_cfc_sqrt_abs] using posSemidef_le_l2_opNorm_smul_one hS
    have hS'_le : CFC.sqrt (T * Tᴴ) ≤ ‖T‖ • (1 : Matrix n n ℂ) := by
      simpa only [l2_opNorm_cfc_sqrt_abs_conjTranspose] using posSemidef_le_l2_opNorm_smul_one hS'
    refine ⟨?_, ?_⟩
    · have hlow : -(‖T‖ • (1 : Matrix n n ℂ)) ≤
          (2 * Real.sqrt α) • CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ) := by
        rw [Matrix.le_iff, sub_neg_eq_add]
        have h1 := hS.smul (mul_nonneg zero_le_two (Real.sqrt_nonneg α))
        have h2 : (‖T‖ • (1 : Matrix n n ℂ) - CFC.sqrt (T * Tᴴ)).PosSemidef :=
          Matrix.le_iff.mp hS'_le
        rw [show (2 * Real.sqrt α) • CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ) +
            ‖T‖ • (1 : Matrix n n ℂ) =
            (2 * Real.sqrt α) • CFC.sqrt (Tᴴ * T) +
              (‖T‖ • (1 : Matrix n n ℂ) - CFC.sqrt (T * Tᴴ)) by abel]
        exact h1.add h2
      refine l2_opNorm_le_of_neg_smul_one_le_and_eigenvalues₀_le
        (isHermitian_two_smul_sqrt_abs_sub α T) (norm_nonneg T) hlow fun j ↦ ?_
      have hc := (corollary_27 hT j).1
      calc (isHermitian_two_smul_sqrt_abs_sub α T).eigenvalues₀ j
          ≤ (isHermitian_cfc_sqrt (T * Tᴴ)).eigenvalues₀ j := hc
        _ ≤ (isHermitian_cfc_sqrt (T * Tᴴ)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
            (isHermitian_cfc_sqrt (T * Tᴴ)).eigenvalues₀_antitone (Fin.zero_le j)
        _ = ‖CFC.sqrt (T * Tᴴ)‖ := hS'.l2_opNorm_eq_eigenvalues₀_zero.symm
        _ = ‖T‖ := l2_opNorm_cfc_sqrt_abs_conjTranspose T
    · have hlow : -(‖T‖ • (1 : Matrix n n ℂ)) ≤
          (2 / Real.sqrt β) • CFC.sqrt (T * Tᴴ) - CFC.sqrt (Tᴴ * T) := by
        rw [Matrix.le_iff, sub_neg_eq_add]
        have h1 := hS'.smul (div_nonneg zero_le_two (Real.sqrt_nonneg β))
        have h2 : (‖T‖ • (1 : Matrix n n ℂ) - CFC.sqrt (Tᴴ * T)).PosSemidef :=
          Matrix.le_iff.mp hS_le
        rw [show (2 / Real.sqrt β) • CFC.sqrt (T * Tᴴ) - CFC.sqrt (Tᴴ * T) +
            ‖T‖ • (1 : Matrix n n ℂ) =
            (2 / Real.sqrt β) • CFC.sqrt (T * Tᴴ) +
              (‖T‖ • (1 : Matrix n n ℂ) - CFC.sqrt (Tᴴ * T)) by abel]
        exact h1.add h2
      refine l2_opNorm_le_of_neg_smul_one_le_and_eigenvalues₀_le
        (isHermitian_two_smul_div_sqrt_abs_sub β T) (norm_nonneg T) hlow fun j ↦ ?_
      have hc := (corollary_27 hT j).2
      calc (isHermitian_two_smul_div_sqrt_abs_sub β T).eigenvalues₀ j
          ≤ (isHermitian_cfc_sqrt (Tᴴ * T)).eigenvalues₀ j := hc
        _ ≤ (isHermitian_cfc_sqrt (Tᴴ * T)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
            (isHermitian_cfc_sqrt (Tᴴ * T)).eigenvalues₀_antitone (Fin.zero_le j)
        _ = ‖CFC.sqrt (Tᴴ * T)‖ := hS.l2_opNorm_eq_eigenvalues₀_zero.symm
        _ = ‖T‖ := l2_opNorm_cfc_sqrt_abs T

end Corollary27AndRemark

end Papers.arxiv_2212_08288
