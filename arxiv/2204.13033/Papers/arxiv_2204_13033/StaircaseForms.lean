module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v3), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13033.KalmanDefiniteness

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Continuous-Time Staircase Form and Hypocoercivity Index

Block-matrix partition infrastructure, iterative singular-value staircase assembly, continuous-time
`(J, R)` staircase form, compiled-source discrepancy counterexample, and exact
hypocoercivity index characterization from Appendix A of
`arXiv:2204.13033v3` (`AAM-2022-HCIndex_rev.tex`), proved under standard Lean axioms.

## Main declarations

- Block representation and staircase engine: `staircaseBlock`, `conjTranspose_staircaseBlock`,
  `submatrix_equiv_mem_unitaryGroup`, `conjTranspose_mulVec_injective_of_isUnit_left_subblock`,
  `rank_eq_of_isUnit_left_subblock`, `exists_hermitian_eigensplit`, `exists_assembled_staircase`,
  `staircaseBlock_mulVec_eq_sum`, `exists_mulVec_eq_single`, `ker_eq_zero_block_of_isUnit_topLeft`,
  `lower_hessenberg_filtration`.
- Continuous-time staircase form and hypocoercivity index: `IsJRStaircaseForm`,
  `IsJRStaircaseForm.rank_subdiagonal`, `IsJRStaircaseForm.cases`,
  `isJRStaircaseForm_one_of_isUnit`, `counterexample_lem_sf_singular_invariant`,
  `lem_staircase_jr`, `isHypocoercive_and_index_of_isJRStaircaseForm`,
  `isHypocoercive_iff_of_isJRStaircaseForm`, `hypocoercivityIndex_eq_of_isJRStaircaseForm`.

## Source correspondence

- `arXiv:2204.13033v3`, `\eqref{matrices:staircase:J-R}`,
  L2335: `staircaseBlock`, `IsJRStaircaseForm`, `counterexample_lem_sf_singular_invariant`,
  `lem_staircase_jr`, `isHypocoercive_and_index_of_isJRStaircaseForm`,
  `isHypocoercive_iff_of_isJRStaircaseForm`, `hypocoercivityIndex_eq_of_isJRStaircaseForm`.

## Formalization Notes

- `\label{lem:SF}` (`arXiv:2204.13033v3`): when `R` is singular and nonzero with `J`-invariant
  `ker R`, the staircase form terminates at `s = 2` with `n₂ > 0` rather than `s ≥ 3`
  (`counterexample_lem_sf_singular_invariant`, `lem_staircase_jr`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-! ### 1. Genuine Block-Matrix Representation and Iterative SVD Engine -/

section StaircaseEngine

/-- The `(i, j)` subblock of `V * M * Vᴴ` under an index partition `e : (Σ k, Fin (blk k)) ≃ n`. -/
def staircaseBlock {s : ℕ} {blk : Fin s → ℕ} {n : Type*} [Fintype n]
    (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V M : Matrix n n ℂ) (i j : Fin s) :
    Matrix (Fin (blk i)) (Fin (blk j)) ℂ :=
  (V * M * Vᴴ).submatrix (fun r ↦ e ⟨i, r⟩) (fun c ↦ e ⟨j, c⟩)

theorem staircaseBlock_def {s : ℕ} {blk : Fin s → ℕ} {n : Type*} [Fintype n]
    (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V M : Matrix n n ℂ) (i j : Fin s) :
    staircaseBlock e V M i j = (V * M * Vᴴ).submatrix (fun r ↦ e ⟨i, r⟩) (fun c ↦ e ⟨j, c⟩) := rfl

@[simp, grind =] theorem staircaseBlock_apply {s : ℕ} {blk : Fin s → ℕ} {n : Type*} [Fintype n]
    (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V M : Matrix n n ℂ) (i j : Fin s)
    (r : Fin (blk i)) (c : Fin (blk j)) :
    staircaseBlock e V M i j r c = (V * M * Vᴴ) (e ⟨i, r⟩) (e ⟨j, c⟩) := rfl

/-- Conjugate transpose of `staircaseBlock e V M i j` swaps block indices and conjugates `M`. -/
theorem conjTranspose_staircaseBlock {s : ℕ} {blk : Fin s → ℕ} {n : Type*} [Fintype n]
    (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V M : Matrix n n ℂ) (i j : Fin s) :
    (staircaseBlock e V M i j)ᴴ = staircaseBlock e V Mᴴ j i := by
  have h : (V * M * Vᴴ)ᴴ = V * Mᴴ * Vᴴ := by simp [Matrix.mul_assoc]
  ext r c; simpa [staircaseBlock_apply, conjTranspose_apply] using
    congrFun (congrFun h (e ⟨j, r⟩)) (e ⟨i, c⟩)

/-- Reindexing a unitary matrix along a bijection preserves membership in `unitaryGroup`. -/
theorem submatrix_equiv_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : β ≃ α) {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    U.submatrix e e ∈ unitaryGroup β ℂ := by
  rw [mem_unitaryGroup_iff] at hU ⊢
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv U Uᴴ e e e,
    ← star_eq_conjTranspose, hU]
  exact submatrix_one_equiv e

private lemma fromBlocks_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U₁ : Matrix α α ℂ} {U₂ : Matrix β β ℂ}
    (h₁ : U₁ ∈ unitaryGroup α ℂ) (h₂ : U₂ ∈ unitaryGroup β ℂ) :
    fromBlocks U₁ 0 0 U₂ ∈ unitaryGroup (α ⊕ β) ℂ := by
  rw [mem_unitaryGroup_iff] at h₁ h₂ ⊢
  rw [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    ← star_eq_conjTranspose, h₁, h₂, fromBlocks_one]

/-- If the leading square `r × r` subblock of an `r × q` matrix `M` (`r ≤ q`) is nonsingular, then
`Mᴴ.mulVec` has trivial kernel. -/
theorem conjTranspose_mulVec_injective_of_isUnit_left_subblock {r q : ℕ} (h_le : r ≤ q)
    {M : Matrix (Fin r) (Fin q) ℂ} (hM : IsUnit (M.submatrix id (Fin.castLE h_le))) :
    ∀ v : Fin r → ℂ, Mᴴ *ᵥ v = 0 → v = 0 := fun v hv ↦ by
  have hS : IsUnit (M.submatrix id (Fin.castLE h_le))ᴴ := by
    rw [← star_eq_conjTranspose]; exact hM.star
  refine mulVec_injective_of_isUnit hS (funext fun i ↦ ?_)
  simpa [mulVec, dotProduct, conjTranspose_apply] using congrFun hv (Fin.castLE h_le i)

/-- If the leading square `r × r` subblock of an `r × q` matrix `M` (`r ≤ q`) is nonsingular, then
`M` has full row rank `r`. -/
theorem rank_eq_of_isUnit_left_subblock {r q : ℕ} (h_le : r ≤ q)
    {M : Matrix (Fin r) (Fin q) ℂ} (hM : IsUnit (M.submatrix id (Fin.castLE h_le))) :
    M.rank = r := by
  have hcard : M.rank = Fintype.card (Fin r) := by
    rw [← rank_conjTranspose_of_field, rank_eq_card_iff_mulVec_injective]; intro u v huv
    exact sub_eq_zero.mp (conjTranspose_mulVec_injective_of_isUnit_left_subblock h_le hM _
      (by rw [mulVec_sub, sub_eq_zero]; exact huv))
  simpa using hcard

private lemma exists_rect_svd {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℂ) (hB : B ≠ 0) :
    ∃ (r : ℕ) (_hr_pos : 0 < r) (hr_p : r ≤ p) (hr_q : r ≤ q)
      (W₁ : Matrix (Fin p) (Fin p) ℂ) (V₁ : Matrix (Fin q) (Fin q) ℂ) (d : Fin r → ℝ),
      W₁ ∈ unitaryGroup (Fin p) ℂ ∧ V₁ ∈ unitaryGroup (Fin q) ℂ ∧ (∀ i, 0 < d i) ∧
      (∀ i₁ i₂ : Fin r, (W₁ᴴ * B * V₁ᴴ) (Fin.castLE hr_p i₁) (Fin.castLE hr_q i₂) =
        diagonal (fun i ↦ (d i : ℂ)) i₁ i₂) ∧
      (∀ (i : Fin r) (j : Fin q), r ≤ j.1 → (W₁ᴴ * B * V₁ᴴ) (Fin.castLE hr_p i) j = 0) ∧
      (∀ (i : Fin p) (j : Fin q), r ≤ i.1 → (W₁ᴴ * B * V₁ᴴ) i j = 0) := by
  obtain ⟨U_op, V_op, h_op⟩ := B.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp
    (EuclideanSpace.basisFun (Fin q) ℂ) (EuclideanSpace.basisFun (Fin p) ℂ)
  obtain ⟨W₁, hW₁⟩ := UnitaryGroup.toLinearIsometryEquiv_surjective U_op
  obtain ⟨V₁, hV₁⟩ := UnitaryGroup.toLinearIsometryEquiv_surjective V_op
  let W_m : Matrix (Fin p) (Fin p) ℂ := W₁; let V_m : Matrix (Fin q) (Fin q) ℂ := V₁
  let D : Matrix (Fin p) (Fin q) ℂ :=
    Matrix.of fun j i ↦ if (j : ℕ) = i then (B.toEuclideanLin.singularValues i : ℂ) else 0
  rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at h_op
  have hB_eq : B = W_m * D * V_m := toEuclideanLin.injective <| LinearMap.ext fun x ↦
    WithLp.ofLp_injective 2 <| by
      have hx := LinearMap.congr_fun h_op x
      simp only [LinearMap.coe_comp, Function.comp_apply, ← hW₁, ← hV₁] at hx
      simpa [W_m, V_m, D, toEuclideanLin, toLpLin_apply, mulVec_mulVec, Matrix.mul_assoc,
        mulVec, dotProduct] using congrArg WithLp.ofLp hx
  have hD_eq : W_mᴴ * B * V_mᴴ = D := by
    rw [hB_eq, show W_mᴴ * (W_m * D * V_m) * V_mᴴ = (W_mᴴ * W_m) * D * (V_m * V_mᴴ) by
      simp only [Matrix.mul_assoc], ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp W₁.2,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp V₁.2, Matrix.one_mul, Matrix.mul_one]
  let r : ℕ := Module.finrank ℂ (LinearMap.range B.toEuclideanLin)
  have hr_p : r ≤ p := by
    simpa [r, finrank_euclideanSpace] using Submodule.finrank_le (LinearMap.range B.toEuclideanLin)
  have hr_q : r ≤ q := by simpa [r, finrank_euclideanSpace] using B.toEuclideanLin.finrank_range_le
  have hzero_iff (k : ℕ) : B.toEuclideanLin.singularValues k = 0 ↔ r ≤ k :=
    B.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hB <| by
    have hD0 : D = 0 := by
      ext i j; simp only [D, of_apply]; split_ifs <;> [simp [(hzero_iff j).mpr (by omega)]; rfl]
    rw [hB_eq, hD0, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨r, hr_pos, hr_p, hr_q, W_m, V_m, fun i ↦ B.toEuclideanLin.singularValues i.1, W₁.2, V₁.2,
    fun i ↦ lt_of_le_of_ne (B.toEuclideanLin.singularValues_nonneg i.1) fun h0 ↦
      (not_le_of_gt i.2) ((hzero_iff i.1).mp h0.symm), fun i₁ i₂ ↦ ?_, fun i j hj ↦ ?_,
    fun i j hi ↦ ?_⟩
  · rw [hD_eq]; rcases eq_or_ne i₁ i₂ with rfl | hne
    · simp [D]
    · have hval : (i₁ : ℕ) ≠ (i₂ : ℕ) := Fin.val_ne_of_ne hne; simp [D, hval, hne]
  · rw [hD_eq]; have hval : (i : ℕ) ≠ (j : ℕ) := by omega
    simp [D, hval]
  · rw [hD_eq]; simp only [D, of_apply]; split_ifs <;> [simp [(hzero_iff j.1).mpr (by omega)]; rfl]

private abbrev predFin {t : ℕ} (k : ℕ) (hk : k + 1 < t + 1) : Fin t :=
  ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private abbrev consBlk {t : ℕ} (r : ℕ) (tblk : Fin t → ℕ) (k : Fin (t + 1)) : ℕ :=
  Nat.casesOn (motive := fun n ↦ n < t + 1 → ℕ) k.1 (fun _ ↦ r) (fun k' hk ↦ tblk (predFin k' hk))
    k.2

private def sigmaFinConsEquiv {t r : ℕ} (tblk : Fin t → ℕ) :
    (Σ k : Fin (t + 1), Fin (consBlk r tblk k)) ≃ Fin r ⊕ (Σ k : Fin t, Fin (tblk k)) where
  toFun | ⟨⟨0, _⟩, y⟩ => Sum.inl y | ⟨⟨k' + 1, hk⟩, y⟩ => Sum.inr ⟨predFin k' hk, y⟩
  invFun | Sum.inl y => ⟨⟨0, Nat.zero_lt_succ t⟩, y⟩
         | Sum.inr ⟨⟨k', hk⟩, y⟩ => ⟨⟨k' + 1, Nat.succ_lt_succ hk⟩, y⟩
  left_inv | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨_ + 1, _⟩, _⟩ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr ⟨⟨_, _⟩, _⟩ => rfl

private def sigmaSumEquiv {t q p : ℕ} {tblk : Fin t → ℕ}
    (ep : (Σ k : Fin t, Fin (tblk k)) ≃ Fin p) :
    (Σ k : Fin (t + 1), Fin (consBlk q tblk k)) ≃ Fin q ⊕ Fin p :=
  (sigmaFinConsEquiv tblk).trans (Equiv.sumCongr (Equiv.refl (Fin q)) ep)

private lemma exists_sum_staircase :
    ∀ (p : ℕ) {q : ℕ} (_hq : 0 < q) (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℂ),
    ∃ (t : ℕ) (_ht : 1 ≤ t) (tblk : Fin t → ℕ) (ep : (Σ k : Fin t, Fin (tblk k)) ≃ Fin p)
      (U₀ : Matrix (Fin q) (Fin q) ℂ) (W : Matrix (Fin p) (Fin p) ℂ),
      U₀ ∈ unitaryGroup (Fin q) ℂ ∧ W ∈ unitaryGroup (Fin p) ℂ ∧
      (M.submatrix Sum.inr Sum.inl = 0 → t = 1 ∧ U₀ = 1) ∧
      (M.submatrix Sum.inr Sum.inl ≠ 0 → 2 ≤ t) ∧
      (∀ i j : Fin (t + 1), i ≤ j → j.1 + 1 < t + 1 → consBlk q tblk j ≤ consBlk q tblk i) ∧
      (∀ i : Fin (t + 1), i.1 + 1 < t + 1 → 0 < consBlk q tblk i) ∧
      (∀ i j : Fin (t + 1), j.1 + 1 < i.1 →
        staircaseBlock (sigmaSumEquiv ep) (fromBlocks U₀ 0 0 W) M i j = 0) ∧
      (∀ j : Fin (t + 1), j.1 + 1 < t + 1 →
        staircaseBlock (sigmaSumEquiv ep) (fromBlocks U₀ 0 0 W) M ⟨t, Nat.lt_succ_self t⟩ j = 0) ∧
      (∀ (k : ℕ) (_hk : k + 2 < t + 1)
          (h_le : consBlk q tblk ⟨k + 1, by omega⟩ ≤ consBlk q tblk ⟨k, by omega⟩),
        IsUnit ((staircaseBlock (sigmaSumEquiv ep) (fromBlocks U₀ 0 0 W) M
          ⟨k + 1, by omega⟩ ⟨k, by omega⟩).submatrix id (Fin.castLE h_le)) ∧
        ∀ (r : Fin (consBlk q tblk ⟨k + 1, by omega⟩)) (col : Fin (consBlk q tblk ⟨k, by omega⟩)),
          consBlk q tblk ⟨k + 1, by omega⟩ ≤ col.1 → staircaseBlock (sigmaSumEquiv ep)
            (fromBlocks U₀ 0 0 W) M ⟨k + 1, by omega⟩ ⟨k, by omega⟩ r col = 0) ∧
      (∀ (_hs3 : 3 ≤ t + 1)
          (h_le : consBlk q tblk ⟨t - 1, by omega⟩ ≤ consBlk q tblk ⟨t - 2, by omega⟩),
        ∃ d : Fin (consBlk q tblk ⟨t - 1, by omega⟩) → ℝ, (∀ r, 0 < d r) ∧
          (staircaseBlock (sigmaSumEquiv ep) (fromBlocks U₀ 0 0 W) M
            ⟨t - 1, by omega⟩ ⟨t - 2, by omega⟩).submatrix id (Fin.castLE h_le) =
            diagonal (fun r ↦ (d r : ℂ))) := by
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro q hq M; let B := M.submatrix Sum.inr Sum.inl
    by_cases hB0 : B = 0
    · let ep : (Σ k : Fin 1, Fin ((fun _ : Fin 1 ↦ p) k)) ≃ Fin p :=
        { toFun := fun x ↦ x.2, invFun := fun y ↦ ⟨0, y⟩
          left_inv := fun ⟨k, _⟩ ↦ by rw [Fin.fin_one_eq_zero k]
          right_inv := fun _ ↦ rfl }
      refine ⟨1, le_rfl, fun _ ↦ p, ep, 1, 1, Submonoid.one_mem _, Submonoid.one_mem _,
        fun _ ↦ ⟨rfl, rfl⟩, fun hne ↦ absurd hB0 hne, ?_, ?_, fun _ _ hij ↦ by omega, ?_,
        fun _ hk ↦ by omega, fun hs3 ↦ by omega⟩
      · intro i j _ hj
        rw [show i = 0 by ext; dsimp at hj ⊢; omega, show j = 0 by ext; dsimp at hj ⊢; omega]
      · intro i hi; rw [show i = 0 by ext; dsimp at hi ⊢; omega]; exact hq
      · intro j hj; rw [show j = 0 by ext; dsimp at hj ⊢; omega]; ext x y
        simpa [B, staircaseBlock_apply, sigmaSumEquiv, sigmaFinConsEquiv,
          fromBlocks_one] using congrFun (congrFun hB0 (ep ⟨0, x⟩)) y
    · obtain ⟨r, hr_pos, hr_p, hr_q, W₁, V₁, d, hW₁, hV₁, hd_pos, hd_diag, hd_right, hd_bot⟩ :=
        exists_rect_svd B hB0
      let φ : Fin r ⊕ Fin (p - r) ≃ Fin p :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr_p))
      have hφ_inl (i : Fin r) : φ (Sum.inl i) = Fin.castLE hr_p i := by ext; simp [φ]
      have hW₁_star : W₁ᴴ ∈ unitaryGroup (Fin p) ℂ := by
        rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW₁
      let M_p := W₁ᴴ * M.submatrix Sum.inr Sum.inr * W₁
      let M' : Matrix (Fin r ⊕ Fin (p - r)) (Fin r ⊕ Fin (p - r)) ℂ := M_p.submatrix φ φ
      obtain ⟨t', ht', tblk', ep', U_r, W', hU_r, hW', hM'_0, hM'_ne, hmono', hpos', hlow', hbot',
        hsub', hdiag'⟩ := ih (p - r) (Nat.sub_lt (by omega) hr_pos) hr_pos M'
      let ep : (Σ k : Fin (t' + 1), Fin (consBlk r tblk' k)) ≃ Fin p :=
        (sigmaSumEquiv ep').trans φ
      let D_r := fromBlocks U_r 0 0 W'
      let D_p : Matrix (Fin p) (Fin p) ℂ := D_r.submatrix φ.symm φ.symm
      have hD_p : D_p ∈ unitaryGroup (Fin p) ℂ :=
        submatrix_equiv_mem_unitaryGroup φ.symm (fromBlocks_mem_unitaryGroup hU_r hW')
      let W : Matrix (Fin p) (Fin p) ℂ := D_p * W₁ᴴ
      let B_hat : Matrix (Fin p) (Fin q) ℂ := W₁ᴴ * B * V₁ᴴ
      have hWB : (W * B * V₁ᴴ).submatrix φ id = D_r * B_hat.submatrix φ id := by
        have hDp_φ : D_p.submatrix φ φ = D_r := by ext x y; simp [D_p]
        rw [show W * B * V₁ᴴ = D_p * B_hat by simp [W, B_hat, Matrix.mul_assoc], ← hDp_φ]
        exact (submatrix_mul_equiv D_p B_hat φ φ id).symm
      have hB21 : M.toBlocks₂₁ = B := Matrix.ext fun _ _ ↦ rfl
      have hM22 : M.toBlocks₂₂ = M.submatrix Sum.inr Sum.inr := Matrix.ext fun _ _ ↦ rfl
      have hVWM : fromBlocks V₁ 0 0 W * M * (fromBlocks V₁ 0 0 W)ᴴ =
          fromBlocks (V₁ * M.toBlocks₁₁ * V₁ᴴ) (V₁ * M.toBlocks₁₂ * Wᴴ)
            (W * B * V₁ᴴ) (W * M.submatrix Sum.inr Sum.inr * Wᴴ) := by
        conv_lhs => rw [← fromBlocks_toBlocks M]
        simp [hB21, hM22, fromBlocks_conjTranspose, fromBlocks_multiply]
      have hcol0 (i' : ℕ) (hi : i' + 1 < t' + 2) (hj : 0 < t' + 2) :
          staircaseBlock (sigmaSumEquiv ep) (fromBlocks V₁ 0 0 W) M ⟨i' + 1, hi⟩ ⟨0, hj⟩ =
            (D_r * B_hat.submatrix φ id).submatrix
              (fun x ↦ sigmaSumEquiv ep' ⟨predFin i' hi, x⟩) id := by
        ext x y; have h := congrFun (congrFun hWB (sigmaSumEquiv ep' ⟨predFin i' hi, x⟩)) y
        dsimp only [staircaseBlock_apply, submatrix_apply, id_eq] at h ⊢
        rw [show sigmaSumEquiv ep ⟨⟨i' + 1, hi⟩, x⟩ =
            Sum.inr (φ (sigmaSumEquiv ep' ⟨predFin i' hi, x⟩)) from rfl,
          show sigmaSumEquiv ep ⟨⟨0, hj⟩, y⟩ = Sum.inl y from rfl, hVWM]; exact h
      have hcol0_gt (k' : ℕ) (hk : k' + 2 < t' + 2) (hj : 0 < t' + 2) :
          staircaseBlock (sigmaSumEquiv ep) (fromBlocks V₁ 0 0 W) M ⟨k' + 2, hk⟩ ⟨0, hj⟩ = 0 := by
        rw [hcol0 (k' + 1) hk hj]; ext x y
        have hz (z : Fin (p - r)) : B_hat (φ (Sum.inr z)) y = 0 := hd_bot _ y (by simp [φ])
        change (D_r * B_hat.submatrix φ id)
          (Sum.inr (ep' ⟨predFin k' (Nat.lt_of_succ_lt_succ hk), x⟩)) y = 0
        simp [D_r, Matrix.mul_apply, Fintype.sum_sum_type, hz]
      have hcol_ss (i' j' : ℕ) (hi : i' + 1 < t' + 2) (hj : j' + 1 < t' + 2) :
          staircaseBlock (sigmaSumEquiv ep) (fromBlocks V₁ 0 0 W) M ⟨i' + 1, hi⟩ ⟨j' + 1, hj⟩ =
            staircaseBlock (sigmaSumEquiv ep') D_r M' (predFin i' hi) (predFin j' hj) := by
        have hWM : (W * M.submatrix Sum.inr Sum.inr * Wᴴ).submatrix φ φ = D_r * M' * D_rᴴ := by
          have h1 : W * M.submatrix Sum.inr Sum.inr * Wᴴ = D_p * M_p * D_pᴴ := by
            simp only [W, M_p, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
          have hDp : D_p.submatrix φ φ = D_r := by ext x y; simp [D_p]
          rw [h1, ← submatrix_mul_equiv (D_p * M_p) D_pᴴ φ φ φ,
            ← submatrix_mul_equiv D_p M_p φ φ φ, ← conjTranspose_submatrix, hDp]
        ext x y; have h := congrFun (congrFun hWM (sigmaSumEquiv ep' ⟨predFin i' hi, x⟩))
          (sigmaSumEquiv ep' ⟨predFin j' hj, y⟩)
        dsimp only [staircaseBlock_apply, submatrix_apply] at h ⊢
        rw [show sigmaSumEquiv ep ⟨⟨i' + 1, hi⟩, x⟩ =
            Sum.inr (φ (sigmaSumEquiv ep' ⟨predFin i' hi, x⟩)) from rfl,
          show sigmaSumEquiv ep ⟨⟨j' + 1, hj⟩, y⟩ =
            Sum.inr (φ (sigmaSumEquiv ep' ⟨predFin j' hj, y⟩)) from rfl, hVWM]; exact h
      have h10_sub (h_le : r ≤ q) :
          (staircaseBlock (sigmaSumEquiv ep) (fromBlocks V₁ 0 0 W) M
            ⟨1, by omega⟩ ⟨0, by omega⟩).submatrix id (Fin.castLE h_le) =
            U_r * diagonal (fun i ↦ (d i : ℂ)) := by
        rw [hcol0 0 (by omega) (by omega)]; ext i₁ i₂
        have hB_diag : B_hat.submatrix (fun x ↦ φ (Sum.inl x)) (Fin.castLE h_le) =
            diagonal (fun i ↦ (d i : ℂ)) := by ext a b; simpa [hφ_inl] using hd_diag a b
        rw [← hB_diag]; change (D_r * B_hat.submatrix φ id) (Sum.inl i₁) (Fin.castLE h_le i₂) = _
        simp [D_r, Matrix.mul_apply, Fintype.sum_sum_type]
      refine ⟨t' + 1, by omega, consBlk r tblk', ep, V₁, W, hV₁, Submonoid.mul_mem _ hD_p hW₁_star,
        fun h0 ↦ absurd h0 hB0, fun _ ↦ by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨_ | i', hi⟩ ⟨_ | j', hj⟩ hij hj_lt
        · exact le_rfl
        · exact (hmono' ⟨0, by omega⟩ (predFin j' hj)
            (by rw [Fin.le_iff_val_le_val]; dsimp; omega) (by dsimp at hj_lt ⊢; omega)).trans hr_q
        · simp at hij
        · exact hmono' (predFin i' hi) (predFin j' hj)
            (by rw [Fin.le_iff_val_le_val] at hij ⊢; dsimp at hij ⊢; omega)
            (by dsimp at hj_lt ⊢; omega)
      · rintro ⟨_ | i', hi⟩ hi_lt; · exact hq
        · exact hpos' (predFin i' hi) (by dsimp at hi_lt ⊢; omega)
      · intro i j hij; rcases hi : i.1 with _ | _ | i'' <;> try omega
        rcases hj : j.1 with _ | j'
        · rw [show i = ⟨i'' + 2, hi ▸ i.2⟩ from Fin.ext hi,
            show j = ⟨0, hj ▸ j.2⟩ from Fin.ext hj]; exact hcol0_gt i'' _ _
        · rw [show i = ⟨(i'' + 1) + 1, hi ▸ i.2⟩ from Fin.ext hi,
            show j = ⟨j' + 1, hj ▸ j.2⟩ from Fin.ext hj, hcol_ss (i'' + 1) j']
          exact hlow' _ _ (by dsimp [predFin]; omega)
      · rintro ⟨_ | j', hj⟩ hj_lt
        · obtain ⟨k', rfl⟩ : ∃ k', t' = k' + 1 := ⟨t' - 1, by omega⟩
          exact hcol0_gt k' (Nat.lt_succ_self _) hj
        · rw [hcol_ss t' j' (Nat.lt_succ_self _) hj]
          exact hbot' (predFin j' hj) (by dsimp at hj_lt ⊢; omega)
      · rintro (_ | k') hk h_le
        · rw [h10_sub h_le]
          have hU_u : IsUnit U_r := isUnit_iff_exists_inv.mpr ⟨U_rᴴ, by
            rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hU_r⟩
          refine ⟨hU_u.mul (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
            (Complex.ofReal_ne_zero.mpr (hd_pos i).ne').isUnit)), fun x col hcol ↦ ?_⟩
          rw [hcol0 0 (by omega) (by omega)]
          change (D_r * B_hat.submatrix φ id) (Sum.inl x) col = 0
          have hz (y : Fin r) : B_hat (φ (Sum.inl y)) col = 0 := hφ_inl y ▸ hd_right y col hcol
          simp [D_r, Matrix.mul_apply, Fintype.sum_sum_type, hz]
        · rw [hcol_ss (k' + 1) k' (by omega) (by omega)]; exact hsub' k' (by omega) h_le
      · rcases eq_or_ne t' 1 with rfl | ht'ne
        · intro _ h_le
          have hM'21 : M'.submatrix Sum.inr Sum.inl = 0 := by
            by_contra hne; have := hM'_ne hne; omega
          exact ⟨d, hd_pos, by rw [h10_sub h_le, (hM'_0 hM'21).2, Matrix.one_mul]; rfl⟩
        · obtain ⟨k', rfl⟩ : ∃ k', t' = k' + 2 := ⟨t' - 2, by omega⟩
          intro _ h_le; obtain ⟨d', hd'_pos, hd'_eq⟩ := hdiag' (by omega) h_le
          exact ⟨d', hd'_pos, (congrArg (fun X ↦ X.submatrix id (Fin.castLE h_le))
            (hcol_ss (k' + 1) k' (by omega) (by omega))).trans hd'_eq⟩

/-- Spectral eigenspace splitting of a Hermitian matrix `H ≠ (c : ℂ) • 1` into a nonempty diagonal
block of eigenvalues distinct from `c` and a complementary scalar block `(c : ℂ) • 1`. -/
theorem exists_hermitian_eigensplit {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℝ) (h_ne : H ≠ (c : ℂ) • 1) :
    ∃ (q p : ℕ) (e₀ : Fin q ⊕ Fin p ≃ n) (V₀ : Matrix n n ℂ) (d₀ : Fin q → ℝ),
      0 < q ∧ V₀ ∈ unitaryGroup n ℂ ∧ (∀ i : Fin q, d₀ i ∈ Set.range hH.eigenvalues ∧ d₀ i ≠ c) ∧
      (V₀ * H * V₀ᴴ).submatrix e₀ e₀ =
        fromBlocks (diagonal fun i ↦ (d₀ i : ℂ)) 0 0 ((c : ℂ) • 1) := by
  classical
  let V₀ : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ
  have hV₀ : V₀ ∈ unitaryGroup n ℂ := by
    dsimp only [V₀]; rw [← star_eq_conjTranspose]; exact Unitary.star_mem hH.eigenvectorUnitary.2
  have hdiag : V₀ * H * V₀ᴴ = diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    simpa [V₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hex : ∃ i : n, hH.eigenvalues i ≠ c := by
    by_contra hall; push Not at hall; apply h_ne
    have hD : diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) = (c : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, hall]
    have hconj : V₀ᴴ * (V₀ * H * V₀ᴴ) * V₀ = H := by
      rw [show V₀ᴴ * (V₀ * H * V₀ᴴ) * V₀ = (V₀ᴴ * V₀) * H * (V₀ᴴ * V₀) by simp [Matrix.mul_assoc],
        ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hV₀, Matrix.one_mul, Matrix.mul_one]
    rw [← hconj, hdiag, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hV₀]
  let P : n → Prop := fun i ↦ hH.eigenvalues i ≠ c
  let eq_q : Fin (Fintype.card {i : n // P i}) ≃ {i : n // P i} := (Fintype.equivFin _).symm
  let eq_p : Fin (Fintype.card {i : n // ¬ P i}) ≃ {i : n // ¬ P i} := (Fintype.equivFin _).symm
  let e₀ := (Equiv.sumCongr eq_q eq_p).trans (Equiv.sumCompl P); obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨_, _, e₀, V₀, fun i ↦ hH.eigenvalues (e₀ (Sum.inl i)),
    Fintype.card_pos_iff.mpr ⟨⟨i₀, hi₀⟩⟩, hV₀,
    fun i ↦ ⟨⟨e₀ (Sum.inl i), rfl⟩, by simpa [e₀, P] using (eq_q i).2⟩, ?_⟩
  rw [hdiag]; ext (x | x) (y | y)
  · by_cases hxy : x = y <;> simp [hxy, e₀.injective.eq_iff]
  · simp [e₀.injective.eq_iff]
  · simp [e₀.injective.eq_iff]
  · by_cases hxy : x = y
    · subst hxy; simp [not_ne_iff.mp (by simpa [e₀] using (eq_p x).2 : ¬ P (e₀ (Sum.inr x)))]
    · simp [hxy, e₀.injective.eq_iff]

/-- Iterative SVD assembly of a block upper-Hessenberg staircase form for `(M, N)` from an initial
block-diagonal split `V₀ * N * V₀ᴴ = diag(N₀, c • 1)`. -/
theorem exists_assembled_staircase {n : Type*} [Fintype n] [DecidableEq n] {q p : ℕ} (hq : 0 < q)
    (e₀ : Fin q ⊕ Fin p ≃ n) {V₀ M N : Matrix n n ℂ} (hV₀ : V₀ ∈ unitaryGroup n ℂ)
    {N₀ : Matrix (Fin q) (Fin q) ℂ} (c : ℂ)
    (hN₀ : (V₀ * N * V₀ᴴ).submatrix e₀ e₀ = fromBlocks N₀ 0 0 (c • 1)) :
    ∃ (s : ℕ) (hs : 2 ≤ s) (blk : Fin s → ℕ) (e : (Σ k : Fin s, Fin (blk k)) ≃ n)
      (V : Matrix n n ℂ),
      V ∈ unitaryGroup n ℂ ∧ (∀ i j : Fin s, i ≤ j → j.1 + 1 < s → blk j ≤ blk i) ∧
      (∀ i : Fin s, i.1 + 1 < s → 0 < blk i) ∧
      (IsUnit N₀ → IsUnit (staircaseBlock e V N ⟨0, by omega⟩ ⟨0, by omega⟩)) ∧
      (N₀.IsHermitian → (staircaseBlock e V N ⟨0, by omega⟩ ⟨0, by omega⟩).IsHermitian) ∧
      (IsContractive N₀ → IsContractive (staircaseBlock e V N ⟨0, by omega⟩ ⟨0, by omega⟩)) ∧
      (∀ i : Fin s, 0 < i.1 → staircaseBlock e V N i i = c • 1) ∧
      (∀ i j : Fin s, i ≠ j → staircaseBlock e V N i j = 0) ∧
      (∀ i j : Fin s, j.1 + 1 < i.1 → staircaseBlock e V M i j = 0) ∧
      (∀ j : Fin s, j.1 + 1 < s → staircaseBlock e V M ⟨s - 1, by omega⟩ j = 0) ∧
      (∀ (k : ℕ) (_hk : k + 2 < s) (h_le : blk ⟨k + 1, by omega⟩ ≤ blk ⟨k, by omega⟩),
        IsUnit ((staircaseBlock e V M ⟨k + 1, by omega⟩ ⟨k, by omega⟩).submatrix
          id (Fin.castLE h_le)) ∧
        ∀ (r : Fin (blk ⟨k + 1, by omega⟩)) (col : Fin (blk ⟨k, by omega⟩)),
          blk ⟨k + 1, by omega⟩ ≤ col.1 →
            staircaseBlock e V M ⟨k + 1, by omega⟩ ⟨k, by omega⟩ r col = 0) ∧
      (∀ (_hs3 : 3 ≤ s) (h_le : blk ⟨s - 2, by omega⟩ ≤ blk ⟨s - 3, by omega⟩),
        ∃ d : Fin (blk ⟨s - 2, by omega⟩) → ℝ, (∀ r, 0 < d r) ∧
          (staircaseBlock e V M ⟨s - 2, by omega⟩ ⟨s - 3, by omega⟩).submatrix
            id (Fin.castLE h_le) = diagonal (fun r ↦ (d r : ℂ))) := by
  let M_sum := (V₀ * M * V₀ᴴ).submatrix e₀ e₀
  obtain ⟨t, ht, tblk, ep, U₀, W, hU₀, hW, _, _, hmono, hpos, hlow, hbot, hsub, hdiag⟩ :=
    exists_sum_staircase p hq M_sum
  let e : (Σ k : Fin (t + 1), Fin (consBlk q tblk k)) ≃ n := (sigmaSumEquiv ep).trans e₀
  let D_sum := fromBlocks U₀ 0 0 W
  let D_n : Matrix n n ℂ := D_sum.submatrix e₀.symm e₀.symm
  have hD_n : D_n ∈ unitaryGroup n ℂ :=
    submatrix_equiv_mem_unitaryGroup e₀.symm (fromBlocks_mem_unitaryGroup hU₀ hW)
  let V : Matrix n n ℂ := D_n * V₀
  have hconj (X : Matrix n n ℂ) :
      (V * X * Vᴴ).submatrix e₀ e₀ = D_sum * (V₀ * X * V₀ᴴ).submatrix e₀ e₀ * D_sumᴴ := by
    have hDn : D_n.submatrix e₀ e₀ = D_sum := by ext x y; simp [D_n]
    rw [show V * X * Vᴴ = D_n * (V₀ * X * V₀ᴴ) * D_nᴴ by simp [V, conjTranspose_mul,
      Matrix.mul_assoc], ← submatrix_mul_equiv (D_n * (V₀ * X * V₀ᴴ)) D_nᴴ e₀ e₀ e₀,
      ← submatrix_mul_equiv D_n (V₀ * X * V₀ᴴ) e₀ e₀ e₀, ← conjTranspose_submatrix, hDn]
  have hM_eq (i j : Fin (t + 1)) :
      staircaseBlock e V M i j = staircaseBlock (sigmaSumEquiv ep) D_sum M_sum i j :=
    Matrix.ext fun x y ↦ congrFun (congrFun (hconj M) (sigmaSumEquiv ep ⟨i, x⟩))
      (sigmaSumEquiv ep ⟨j, y⟩)
  have hN_sum : (V * N * Vᴴ).submatrix e₀ e₀ = fromBlocks (U₀ * N₀ * U₀ᴴ) 0 0 (c • 1) := by
    rw [hconj N, hN₀, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      fromBlocks_multiply]
    have hWW : W * Wᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hW
    simp [Matrix.mul_smul, hWW]
  have h00 (hz : 0 < t + 1) : staircaseBlock e V N ⟨0, hz⟩ ⟨0, hz⟩ = U₀ * N₀ * U₀ᴴ :=
    Matrix.ext fun x y ↦ congrFun (congrFun hN_sum (Sum.inl x)) (Sum.inl y)
  have hU₀_mul : U₀ * U₀ᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hU₀
  have hU₀H_mul : U₀ᴴ * U₀ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hU₀
  have hU₀_unit : IsUnit U₀ := isUnit_iff_exists_inv.mpr ⟨U₀ᴴ, hU₀_mul⟩
  have hU₀H_unit : IsUnit U₀ᴴ := by rw [← star_eq_conjTranspose]; exact hU₀_unit.star
  refine ⟨t + 1, by omega, consBlk q tblk, e, V, Submonoid.mul_mem _ hD_n hV₀, hmono, hpos,
    fun hNu ↦ h00 _ ▸ (hU₀_unit.mul hNu).mul hU₀H_unit,
    fun hNh ↦ by rw [h00]; exact isHermitian_mul_mul_conjTranspose U₀ hNh,
    fun hNc ↦ ?_, ?_, ?_, fun i j hij ↦ hM_eq i j ▸ hlow i j hij,
    fun j hj ↦ hM_eq _ j ▸ hbot j hj, fun k hk h_le ↦ by rw [hM_eq]; exact hsub k hk h_le,
    fun hs3 h_le ↦ by rw [hM_eq]; exact hdiag hs3 h_le⟩
  · rw [h00, isContractive_iff_posDef_one_sub_conjTranspose_mul_self]
    have hid : 1 - (U₀ * N₀ * U₀ᴴ)ᴴ * (U₀ * N₀ * U₀ᴴ) = U₀ * (1 - N₀ᴴ * N₀) * U₀ᴴ := by
      calc 1 - (U₀ * N₀ * U₀ᴴ)ᴴ * (U₀ * N₀ * U₀ᴴ)
          = U₀ * U₀ᴴ - U₀ * N₀ᴴ * (U₀ᴴ * U₀) * N₀ * U₀ᴴ := by
              rw [hU₀_mul]; simp only [conjTranspose_mul, conjTranspose_conjTranspose,
                Matrix.mul_assoc]
        _ = U₀ * (1 - N₀ᴴ * N₀) * U₀ᴴ := by
              rw [hU₀H_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hid]
    exact (isContractive_iff_posDef_one_sub_conjTranspose_mul_self.mp
      hNc).mul_mul_conjTranspose_same fun x y hxy ↦ by
        have h := congrArg (· ᵥ* U₀ᴴ) hxy
        rwa [vecMul_vecMul, vecMul_vecMul, hU₀_mul, vecMul_one, vecMul_one] at h
  · rintro ⟨_ | i', hi_lt⟩ hi; · dsimp at hi; omega
    · ext x y
      have h := congrFun (congrFun hN_sum (Sum.inr (ep ⟨predFin i' hi_lt, x⟩)))
        (Sum.inr (ep ⟨predFin i' hi_lt, y⟩))
      dsimp only [staircaseBlock_apply, submatrix_apply] at h ⊢
      rw [show e ⟨⟨i' + 1, hi_lt⟩, x⟩ = e₀ (Sum.inr (ep ⟨predFin i' hi_lt, x⟩)) from rfl,
        show e ⟨⟨i' + 1, hi_lt⟩, y⟩ = e₀ (Sum.inr (ep ⟨predFin i' hi_lt, y⟩)) from rfl, h]
      by_cases hxy : x = y <;> simp [hxy, ep.injective.eq_iff]
  · rintro ⟨_ | i', hi_lt⟩ ⟨_ | j', hj_lt⟩ hne
    · exact absurd rfl hne
    · exact Matrix.ext fun x y ↦ congrFun (congrFun hN_sum (Sum.inl x))
        (Sum.inr (ep ⟨predFin j' hj_lt, y⟩))
    · exact Matrix.ext fun x y ↦ congrFun (congrFun hN_sum
        (Sum.inr (ep ⟨predFin i' hi_lt, x⟩))) (Sum.inl y)
    · ext x y
      have h := congrFun (congrFun hN_sum (Sum.inr (ep ⟨predFin i' hi_lt, x⟩)))
        (Sum.inr (ep ⟨predFin j' hj_lt, y⟩))
      dsimp only [staircaseBlock_apply, submatrix_apply] at h ⊢
      rw [show e ⟨⟨i' + 1, hi_lt⟩, x⟩ = e₀ (Sum.inr (ep ⟨predFin i' hi_lt, x⟩)) from rfl,
        show e ⟨⟨j' + 1, hj_lt⟩, y⟩ = e₀ (Sum.inr (ep ⟨predFin j' hj_lt, y⟩)) from rfl, h]
      have hidx : (⟨predFin i' hi_lt, x⟩ : Σ k, Fin (tblk k)) ≠ ⟨predFin j' hj_lt, y⟩ :=
        fun heq ↦ hne (by ext; dsimp; exact congrArg (· + 1) (congrArg (fun z ↦ z.1.1) heq))
      simp [ep.injective.ne hidx]

/-- Block-matrix expansion of `(V *ᵥ (X *ᵥ w)) (e ⟨i, r⟩)` in terms of `staircaseBlock e V X i p`.
-/
theorem staircaseBlock_mulVec_eq_sum {s : ℕ} {blk : Fin s → ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (e : (Σ k : Fin s, Fin (blk k)) ≃ n)
    {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ)
    (w : n → ℂ) (i : Fin s) (r : Fin (blk i)) :
    (V *ᵥ (X *ᵥ w)) (e ⟨i, r⟩) =
      (∑ p : Fin s, staircaseBlock e V X i p *ᵥ fun c ↦ (V *ᵥ w) (e ⟨p, c⟩)) r := by
  have hVXw : V *ᵥ (X *ᵥ w) = (V * X * Vᴴ) *ᵥ (V *ᵥ w) := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hV, Matrix.mul_one]
  rw [hVXw, mulVec, dotProduct, ← e.sum_comp]
  simp only [Fintype.sum_sigma, Finset.sum_apply, mulVec, dotProduct, staircaseBlock_apply]

/-- Construction of a nonzero vector `x` whose rotated image `V *ᵥ x` is the standard basis vector
at `e ⟨k, r₀⟩`, extracting the `r₀`-th column of `staircaseBlock e V X i k`. -/
theorem exists_mulVec_eq_single {s : ℕ} {blk : Fin s → ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (e : (Σ k : Fin s, Fin (blk k)) ≃ n)
    {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (k : Fin s) (r₀ : Fin (blk k)) :
    ∃ x : n → ℂ, x ≠ 0 ∧ V *ᵥ x = Pi.single (e ⟨k, r₀⟩) 1 ∧
      ∀ (X : Matrix n n ℂ) (i : Fin s),
        (fun r ↦ (V *ᵥ (X *ᵥ x)) (e ⟨i, r⟩)) = staircaseBlock e V X i k *ᵥ Pi.single r₀ 1 := by
  have hVVH : V * Vᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hV
  let x : n → ℂ := Vᴴ *ᵥ Pi.single (e ⟨k, r₀⟩) 1
  have hVx : V *ᵥ x = Pi.single (e ⟨k, r₀⟩) 1 := by rw [mulVec_mulVec, hVVH, one_mulVec]
  refine ⟨x, fun hx0 ↦ ?_, hVx, fun X i ↦ ?_⟩
  · have h1 : (V *ᵥ x) (e ⟨k, r₀⟩) = 1 := by simp [hVx]
    simp [hx0] at h1
  · ext r
    rw [staircaseBlock_mulVec_eq_sum e hV X x i r, Finset.sum_apply,
      Finset.sum_eq_single k (fun p _ hp_ne ↦ ?_) (by simp)]
    · congr 1; ext y; rw [hVx]; by_cases hy : y = r₀
      · subst hy; simp
      · have hne : e ⟨k, y⟩ ≠ e ⟨k, r₀⟩ :=
          e.injective.ne fun heq ↦ hy (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hy]
    · have hz : (fun c ↦ (V *ᵥ x) (e ⟨p, c⟩)) = 0 := funext fun c ↦ by
        rw [Pi.zero_apply, hVx, Pi.single_eq_of_ne
          (e.injective.ne fun heq ↦ hp_ne (congrArg Sigma.fst heq))]
      rw [hz, mulVec_zero]; rfl

/-- If `D` has nonsingular `(0, 0)` block and vanishing `(i, j)` blocks for `j ≠ 0` under unitary
congruence by `V`, then `D *ᵥ w = 0` iff the `0`-th block of `V *ᵥ w` vanishes. -/
theorem ker_eq_zero_block_of_isUnit_topLeft {s : ℕ} (hs : 1 ≤ s) {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : (Σ k : Fin s, Fin (blk k)) ≃ n)
    {V D : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (hD00 : IsUnit (staircaseBlock e V D ⟨0, by omega⟩ ⟨0, by omega⟩))
    (hD_off : ∀ i j : Fin s, j.1 ≠ 0 → staircaseBlock e V D i j = 0) (w : n → ℂ) :
    D *ᵥ w = 0 ↔ ∀ r : Fin (blk ⟨0, by omega⟩), (V *ᵥ w) (e ⟨⟨0, by omega⟩, r⟩) = 0 := by
  have hVHV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hV
  have hVDw : D *ᵥ w = 0 ↔ V *ᵥ (D *ᵥ w) = 0 := ⟨fun h ↦ by rw [h, mulVec_zero], fun h ↦ by
    calc D *ᵥ w = (Vᴴ * V) *ᵥ (D *ᵥ w) := by rw [hVHV, one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ (D *ᵥ w)) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h, mulVec_zero]⟩
  rw [hVDw]; refine ⟨fun hw r ↦ ?_, fun hw ↦ ?_⟩
  · have hvec : staircaseBlock e V D ⟨0, by omega⟩ ⟨0, by omega⟩ *ᵥ
        (fun c ↦ (V *ᵥ w) (e ⟨⟨0, by omega⟩, c⟩)) = 0 := by
      ext r'; have hr' := congrFun hw (e ⟨⟨0, by omega⟩, r'⟩)
      rw [Pi.zero_apply, staircaseBlock_mulVec_eq_sum e hV D w ⟨0, by omega⟩ r',
        Finset.sum_apply] at hr'
      rw [Pi.zero_apply, ← hr']; symm
      refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin s) (fun p _ hp_ne ↦ ?_) (by simp)
      rw [hD_off ⟨0, by omega⟩ p (fun hval ↦ hp_ne (Fin.ext hval)), zero_mulVec]; rfl
    exact congrFun (mulVec_injective_of_isUnit hD00 (hvec.trans (mulVec_zero _).symm)) r
  · ext idx; obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective idx
    rw [Pi.zero_apply, staircaseBlock_mulVec_eq_sum e hV D w i r, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp0 : p.1 = 0
    · have hp_eq : p = ⟨0, hs⟩ := Fin.ext hp0; subst hp_eq
      have hz : (fun c ↦ (V *ᵥ w) (e ⟨⟨0, hs⟩, c⟩)) = 0 := funext hw
      rw [hz, mulVec_zero]; rfl
    · rw [hD_off i p hp0, zero_mulVec]; rfl

/-- Universal kernel-filtration engine for a block lower-Hessenberg matrix `X` paired with a
kernel-aligned matrix `D` (`ker D` equal to the complement of block `0`):
1. If `0 < blk (s - 1)`, a nonzero vector in the decoupled tail remains in `ker (D * X^j)` for all
   `j`.
2. If `blk (s - 1) = 0`, the `(s - 2)`-step kernel filtration is trivial.
3. If `3 ≤ s`, a nonzero vector in block `s - 2` lies in `ker (D * X^j)` for all `j ≤ s - 3`. -/
theorem lower_hessenberg_filtration {s : ℕ} (hs : 2 ≤ s) {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : (Σ k : Fin s, Fin (blk k)) ≃ n)
    {V X D : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (hD_ker : ∀ w : n → ℂ, D *ᵥ w = 0 ↔
      ∀ r : Fin (blk ⟨0, by omega⟩), (V *ᵥ w) (e ⟨⟨0, by omega⟩, r⟩) = 0)
    (hblk_pos : ∀ k : Fin s, k.1 + 1 < s → 0 < blk k)
    (hX_hess : ∀ i p : Fin s, i.1 + 1 < p.1 → staircaseBlock e V X i p = 0)
    (hX_tail : ∀ i : Fin s, i.1 + 1 < s → staircaseBlock e V X i ⟨s - 1, by omega⟩ = 0)
    (hX_inj : ∀ (k : ℕ) (_hk : k + 2 < s) (u : Fin (blk ⟨k + 1, by omega⟩) → ℂ),
      staircaseBlock e V X ⟨k, by omega⟩ ⟨k + 1, by omega⟩ *ᵥ u = 0 → u = 0) :
    (0 < blk ⟨s - 1, by omega⟩ → ∃ v : n → ℂ, v ≠ 0 ∧ ∀ j : ℕ, D *ᵥ ((X ^ j) *ᵥ v) = 0) ∧
    (blk ⟨s - 1, by omega⟩ = 0 → ∀ v : n → ℂ, (∀ j ≤ s - 2, D *ᵥ ((X ^ j) *ᵥ v) = 0) → v = 0) ∧
    (3 ≤ s → ∃ v : n → ℂ, v ≠ 0 ∧ ∀ j ≤ s - 3, D *ᵥ ((X ^ j) *ᵥ v) = 0) := by
  have hVHV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hV
  refine ⟨fun hlast ↦ ?_, fun hlast0 v hv ↦ ?_, fun hs3 ↦ ?_⟩
  · obtain ⟨v, hv_ne, hVv, _⟩ := exists_mulVec_eq_single e hV ⟨s - 1, by omega⟩ ⟨0, hlast⟩
    have hsupp : ∀ (j : ℕ) (i : Fin s), i.1 + 1 < s →
        ∀ r : Fin (blk i), (V *ᵥ ((X ^ j) *ᵥ v)) (e ⟨i, r⟩) = 0 := by
      intro j; induction j with
      | zero =>
        intro i hi r
        have hne : (⟨i, r⟩ : Σ k, Fin (blk k)) ≠ ⟨⟨s - 1, by omega⟩, ⟨0, hlast⟩⟩ := fun heq ↦ by
          have := congrArg (fun z ↦ z.1.1) heq; dsimp at this; omega
        simp [one_mulVec, hVv, Pi.single_eq_of_ne (e.injective.ne hne)]
      | succ j ih =>
        intro i hi r
        rw [pow_succ', ← mulVec_mulVec, staircaseBlock_mulVec_eq_sum e hV X _ i r, Finset.sum_apply]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hp : p.1 + 1 < s
        · have hz : (fun c ↦ (V *ᵥ ((X ^ j) *ᵥ v)) (e ⟨p, c⟩)) = 0 := funext (ih p hp)
          rw [hz, mulVec_zero]; rfl
        · rw [show p = ⟨s - 1, by omega⟩ by ext; dsimp; omega, hX_tail i hi, zero_mulVec]; rfl
    exact ⟨v, hv_ne, fun j ↦ (hD_ker _).mpr (hsupp j ⟨0, by omega⟩ (by dsimp; omega))⟩
  · have hblk_zero : ∀ (k : ℕ) (_hk : k + 1 < s) (j : ℕ), j ≤ s - 2 - k →
        ∀ r : Fin (blk ⟨k, by omega⟩), (V *ᵥ ((X ^ j) *ᵥ v)) (e ⟨⟨k, by omega⟩, r⟩) = 0 := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk j hj r; rcases k with _ | k'
        · exact (hD_ker _).mp (hv j (by omega)) r
        · have hprev := ih k' (Nat.lt_succ_self k') (by omega) (j + 1) (by omega)
          have hvec : staircaseBlock e V X ⟨k', by omega⟩ ⟨k' + 1, by omega⟩ *ᵥ
              (fun c ↦ (V *ᵥ ((X ^ j) *ᵥ v)) (e ⟨⟨k' + 1, by omega⟩, c⟩)) = 0 := by
            ext r'; have hr' := hprev r'
            rw [pow_succ', ← mulVec_mulVec,
              staircaseBlock_mulVec_eq_sum e hV X _ ⟨k', by omega⟩ r', Finset.sum_apply] at hr'
            rw [Pi.zero_apply, ← hr']; symm
            refine Finset.sum_eq_single (⟨k' + 1, by omega⟩ : Fin s) (fun p _ hp_ne ↦ ?_) (by simp)
            by_cases hp_le : p.1 ≤ k'
            · have hz : (fun c ↦ (V *ᵥ ((X ^ j) *ᵥ v)) (e ⟨p, c⟩)) = 0 :=
                funext (ih p.1 (by omega) (by omega) j (by omega))
              rw [hz, mulVec_zero]; rfl
            · have hp_gt : k' + 1 < p.1 := by
                have : p.1 ≠ k' + 1 := fun hval ↦ hp_ne (Fin.ext hval); omega
              rw [hX_hess ⟨k', by omega⟩ p hp_gt, zero_mulVec]; rfl
          exact congrFun (hX_inj k' (by omega) _ hvec) r
    have hVv0 : V *ᵥ v = 0 := by
      ext idx; obtain ⟨⟨k, r⟩, rfl⟩ := e.surjective idx
      by_cases hk : k.1 + 1 < s
      · rw [Pi.zero_apply]; simpa using hblk_zero k.1 hk 0 (by omega) r
      · have hbk : blk k = 0 := by rw [show k = ⟨s - 1, by omega⟩ by ext; dsimp; omega, hlast0]
        exact absurd r.2 (by omega)
    calc v = (Vᴴ * V) *ᵥ v := by rw [hVHV, one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hVv0, mulVec_zero]
  · let r₀ : Fin (blk ⟨s - 2, by omega⟩) := ⟨0, hblk_pos ⟨s - 2, by omega⟩ (by dsimp; omega)⟩
    obtain ⟨v, hv_ne, hVv, _⟩ := exists_mulVec_eq_single e hV ⟨s - 2, by omega⟩ r₀
    have hsupp : ∀ (j : ℕ) (i : Fin s), i.1 + j < s - 2 →
        ∀ r : Fin (blk i), (V *ᵥ ((X ^ j) *ᵥ v)) (e ⟨i, r⟩) = 0 := by
      intro j; induction j with
      | zero =>
        intro i hi r
        have hne : (⟨i, r⟩ : Σ k, Fin (blk k)) ≠ ⟨⟨s - 2, by omega⟩, r₀⟩ := fun heq ↦ by
          have := congrArg (fun z ↦ z.1.1) heq; dsimp at this; omega
        simp [one_mulVec, hVv, Pi.single_eq_of_ne (e.injective.ne hne)]
      | succ j ih =>
        intro i hi r
        rw [pow_succ', ← mulVec_mulVec, staircaseBlock_mulVec_eq_sum e hV X _ i r, Finset.sum_apply]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hp : i.1 + 1 < p.1
        · rw [hX_hess i p hp, zero_mulVec]; rfl
        · have hz : (fun c ↦ (V *ᵥ ((X ^ j) *ᵥ v)) (e ⟨p, c⟩)) = 0 := funext (ih p (by omega))
          rw [hz, mulVec_zero]; rfl
    exact ⟨v, hv_ne, fun j hj ↦ (hD_ker _).mpr (hsupp j ⟨0, by omega⟩ (by dsimp; omega))⟩

end StaircaseEngine

/-! ### 2. Continuous-Time Staircase Form and Hypocoercivity Index -/

section ContinuousTimeStaircase

/-- Block-tridiagonal staircase form for a skew-Hermitian matrix `J` and a Hermitian matrix `R`
under unitary congruence by `V` with block sizes `blk : Fin s → ℕ` (`2 ≤ s`) and index partition
`e : (Σ k : Fin s, Fin (blk k)) ≃ n`. -/
def IsJRStaircaseForm {s : ℕ} (hs : 2 ≤ s) (blk : Fin s → ℕ) {n : Type*} [Fintype n]
    (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V J R : Matrix n n ℂ) : Prop :=
  (∀ i j : Fin s, i ≤ j → j.1 + 1 < s → blk j ≤ blk i) ∧ (∀ i : Fin s, i.1 + 1 < s → 0 < blk i) ∧
  IsUnit (staircaseBlock e V R ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
  (∀ i j : Fin s, (i.1 ≠ 0 ∨ j.1 ≠ 0) → staircaseBlock e V R i j = 0) ∧
  (∀ i j : Fin s, i.1 + 1 < j.1 → staircaseBlock e V J i j = 0) ∧
  (∀ i j : Fin s, j.1 + 1 < i.1 → staircaseBlock e V J i j = 0) ∧
  (∀ i : Fin s, i.1 + 1 < s → staircaseBlock e V J i ⟨s - 1, by omega⟩ = 0 ∧
    staircaseBlock e V J ⟨s - 1, by omega⟩ i = 0) ∧
  (∀ (k : ℕ) (_hk : k + 2 < s), staircaseBlock e V J ⟨k, by omega⟩ ⟨k + 1, by omega⟩ =
    -(staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩)ᴴ) ∧
  (∀ (k : ℕ) (_hk : k + 2 < s) (h_le : blk ⟨k + 1, by omega⟩ ≤ blk ⟨k, by omega⟩),
    IsUnit ((staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩).submatrix id (Fin.castLE h_le)) ∧
    ∀ (r : Fin (blk ⟨k + 1, by omega⟩)) (c : Fin (blk ⟨k, by omega⟩)), blk ⟨k + 1, by omega⟩ ≤ c.1 →
      staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩ r c = 0) ∧
  (∀ (_hs3 : 3 ≤ s) (h_le : blk ⟨s - 2, by omega⟩ ≤ blk ⟨s - 3, by omega⟩),
    ∃ d : Fin (blk ⟨s - 2, by omega⟩) → ℝ, (∀ r, 0 < d r) ∧
      (staircaseBlock e V J ⟨s - 2, by omega⟩ ⟨s - 3, by omega⟩).submatrix id (Fin.castLE h_le) =
        diagonal (fun r ↦ (d r : ℂ)))

theorem isJRStaircaseForm_def {s : ℕ} (hs : 2 ≤ s) (blk : Fin s → ℕ) {n : Type*} [Fintype n]
    (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V J R : Matrix n n ℂ) :
    IsJRStaircaseForm hs blk e V J R =
      ((∀ i j : Fin s, i ≤ j → j.1 + 1 < s → blk j ≤ blk i) ∧
      (∀ i : Fin s, i.1 + 1 < s → 0 < blk i) ∧
      IsUnit (staircaseBlock e V R ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ i j : Fin s, (i.1 ≠ 0 ∨ j.1 ≠ 0) → staircaseBlock e V R i j = 0) ∧
      (∀ i j : Fin s, i.1 + 1 < j.1 → staircaseBlock e V J i j = 0) ∧
      (∀ i j : Fin s, j.1 + 1 < i.1 → staircaseBlock e V J i j = 0) ∧
      (∀ i : Fin s, i.1 + 1 < s → staircaseBlock e V J i ⟨s - 1, by omega⟩ = 0 ∧
        staircaseBlock e V J ⟨s - 1, by omega⟩ i = 0) ∧
      (∀ (k : ℕ) (_hk : k + 2 < s), staircaseBlock e V J ⟨k, by omega⟩ ⟨k + 1, by omega⟩ =
        -(staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩)ᴴ) ∧
      (∀ (k : ℕ) (_hk : k + 2 < s) (h_le : blk ⟨k + 1, by omega⟩ ≤ blk ⟨k, by omega⟩),
        IsUnit ((staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩).submatrix
          id (Fin.castLE h_le)) ∧
        ∀ (r : Fin (blk ⟨k + 1, by omega⟩)) (c : Fin (blk ⟨k, by omega⟩)),
          blk ⟨k + 1, by omega⟩ ≤ c.1 →
            staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩ r c = 0) ∧
      (∀ (_hs3 : 3 ≤ s) (h_le : blk ⟨s - 2, by omega⟩ ≤ blk ⟨s - 3, by omega⟩),
        ∃ d : Fin (blk ⟨s - 2, by omega⟩) → ℝ, (∀ r, 0 < d r) ∧
          (staircaseBlock e V J ⟨s - 2, by omega⟩ ⟨s - 3, by omega⟩).submatrix
            id (Fin.castLE h_le) = diagonal (fun r ↦ (d r : ℂ)))) := rfl

@[simp, grind =] theorem isJRStaircaseForm_iff {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n} {V J R : Matrix n n ℂ} :
    IsJRStaircaseForm hs blk e V J R ↔
      (∀ i j : Fin s, i ≤ j → j.1 + 1 < s → blk j ≤ blk i) ∧
      (∀ i : Fin s, i.1 + 1 < s → 0 < blk i) ∧
      IsUnit (staircaseBlock e V R ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ i j : Fin s, (i.1 ≠ 0 ∨ j.1 ≠ 0) → staircaseBlock e V R i j = 0) ∧
      (∀ i j : Fin s, i.1 + 1 < j.1 → staircaseBlock e V J i j = 0) ∧
      (∀ i j : Fin s, j.1 + 1 < i.1 → staircaseBlock e V J i j = 0) ∧
      (∀ i : Fin s, i.1 + 1 < s → staircaseBlock e V J i ⟨s - 1, by omega⟩ = 0 ∧
        staircaseBlock e V J ⟨s - 1, by omega⟩ i = 0) ∧
      (∀ (k : ℕ) (_hk : k + 2 < s), staircaseBlock e V J ⟨k, by omega⟩ ⟨k + 1, by omega⟩ =
        -(staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩)ᴴ) ∧
      (∀ (k : ℕ) (_hk : k + 2 < s) (h_le : blk ⟨k + 1, by omega⟩ ≤ blk ⟨k, by omega⟩),
        IsUnit ((staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩).submatrix
          id (Fin.castLE h_le)) ∧
        ∀ (r : Fin (blk ⟨k + 1, by omega⟩)) (c : Fin (blk ⟨k, by omega⟩)),
          blk ⟨k + 1, by omega⟩ ≤ c.1 →
            staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩ r c = 0) ∧
      (∀ (_hs3 : 3 ≤ s) (h_le : blk ⟨s - 2, by omega⟩ ≤ blk ⟨s - 3, by omega⟩),
        ∃ d : Fin (blk ⟨s - 2, by omega⟩) → ℝ, (∀ r, 0 < d r) ∧
          (staircaseBlock e V J ⟨s - 2, by omega⟩ ⟨s - 3, by omega⟩).submatrix
            id (Fin.castLE h_le) = diagonal (fun r ↦ (d r : ℂ))) := Iff.rfl

/-- Every active subdiagonal block `J_{k+1, k}` (`k + 2 < s`) in a `(J, R)` staircase form has full
row rank `blk ⟨k + 1, _⟩`. -/
theorem IsJRStaircaseForm.rank_subdiagonal {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n} {V J R : Matrix n n ℂ}
    (hSF : IsJRStaircaseForm hs blk e V J R) {k : ℕ} (hk : k + 2 < s) :
    (staircaseBlock e V J ⟨k + 1, by omega⟩ ⟨k, by omega⟩).rank = blk ⟨k + 1, by omega⟩ := by
  have h_le := hSF.1 ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    (by rw [Fin.le_iff_val_le_val]; dsimp; omega) (by dsimp; omega)
  exact rank_eq_of_isUnit_left_subblock h_le (hSF.2.2.2.2.2.2.2.2.1 k hk h_le).1

private lemma ker_eq_zero_block_of_isJRStaircaseForm {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V J R : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (hSF : IsJRStaircaseForm hs blk e V J R) (w : n → ℂ) :
    R *ᵥ w = 0 ↔ ∀ r : Fin (blk ⟨0, by omega⟩), (V *ᵥ w) (e ⟨⟨0, by omega⟩, r⟩) = 0 :=
  ker_eq_zero_block_of_isUnit_topLeft (by omega) e hV hSF.2.2.1
    (fun i j hj ↦ hSF.2.2.2.1 i j (Or.inr hj)) w

/-- Sharp three-way structural classification for any `(J, R)` staircase form of a skew-Hermitian
matrix `J` and a Hermitian matrix `R`:
1. If `R` is nonsingular, then `s = 2` and `blk 1 = 0`.
2. If `R` is singular and `ker R` is `J`-invariant, then `s = 2` and `0 < blk 1`.
3. If `R` is singular and `ker R` is not `J`-invariant, then `3 ≤ s`. -/
theorem IsJRStaircaseForm.cases {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V J R : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (hSF : IsJRStaircaseForm hs blk e V J R) :
    (IsUnit R → s = 2 ∧ blk ⟨1, by omega⟩ = 0) ∧
    (¬ IsUnit R → (∀ x, R *ᵥ x = 0 → R *ᵥ (J *ᵥ x) = 0) → s = 2 ∧ 0 < blk ⟨1, by omega⟩) ∧
    (¬ IsUnit R → (∃ x, R *ᵥ x = 0 ∧ R *ᵥ (J *ᵥ x) ≠ 0) → 3 ≤ s) := by
  have hVHV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hV
  have hker := ker_eq_zero_block_of_isJRStaircaseForm hV hSF
  refine ⟨fun hRu ↦ ?_, fun hRn hinv ↦ ?_, fun _ ⟨x, hx0, hJx⟩ ↦ ?_⟩
  · have hzero_pos (k : Fin s) (hk0 : k.1 ≠ 0) : blk k = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ by
      obtain ⟨w, hw_ne, hVw, _⟩ := exists_mulVec_eq_single e hV k ⟨0, hpos⟩
      have hw0 : R *ᵥ w = 0 := (hker w).mpr fun r ↦ by
        rw [hVw, Pi.single_eq_of_ne
          (e.injective.ne fun heq ↦ hk0 (congrArg (fun z ↦ z.1.1) heq).symm)]
      exact hw_ne (mulVec_injective_of_isUnit hRu (by rw [hw0, mulVec_zero]))
    have hs2 : s = 2 := by
      by_contra hne2
      have hpos := hSF.2.1 ⟨1, by omega⟩ (by dsimp; omega)
      have hz := hzero_pos ⟨1, by omega⟩ (by dsimp; omega); omega
    exact ⟨hs2, hzero_pos ⟨1, by omega⟩ (by dsimp; omega)⟩
  · have hs2 : s = 2 := by
      by_contra hne2
      let r₀ : Fin (blk ⟨1, by omega⟩) := ⟨0, hSF.2.1 ⟨1, by omega⟩ (by dsimp; omega)⟩
      have h_le := hSF.1 ⟨0, by omega⟩ ⟨1, by omega⟩
        (by rw [Fin.le_iff_val_le_val]; dsimp; omega) (by dsimp; omega)
      obtain ⟨x, _, hVx, hVXx⟩ := exists_mulVec_eq_single e hV ⟨1, by omega⟩ r₀
      have hx_ker : R *ᵥ x = 0 := (hker x).mpr fun r ↦ by
        have hne : (⟨⟨0, by omega⟩, r⟩ : Σ i, Fin (blk i)) ≠ ⟨⟨1, by omega⟩, r₀⟩ := fun heq ↦ by
          have := congrArg (fun z ↦ z.1.1) heq; dsimp at this; omega
        rw [hVx, Pi.single_eq_of_ne (e.injective.ne hne)]
      have hvec0 : (staircaseBlock e V J ⟨1, by omega⟩ ⟨0, by omega⟩)ᴴ *ᵥ Pi.single r₀ 1 = 0 := by
        have h0 : (fun c ↦ (V *ᵥ (J *ᵥ x)) (e ⟨⟨0, by omega⟩, c⟩)) = 0 :=
          funext ((hker (J *ᵥ x)).mp (hinv x hx_ker))
        rwa [hVXx J ⟨0, by omega⟩, hSF.2.2.2.2.2.2.2.1 0 (by omega), neg_mulVec, neg_eq_zero] at h0
      have h1 := congrFun (conjTranspose_mulVec_injective_of_isUnit_left_subblock h_le
        (hSF.2.2.2.2.2.2.2.2.1 0 (by omega) h_le).1 _ hvec0) r₀
      rw [Pi.single_eq_same, Pi.zero_apply] at h1; exact one_ne_zero h1
    refine ⟨hs2, Nat.pos_of_ne_zero fun hblk1_0 ↦ hRn ?_⟩
    by_contra hnu; rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu
    obtain ⟨w, hw_ne, hw0⟩ := exists_mulVec_eq_zero_iff.mpr hnu
    have hVw0 : V *ᵥ w = 0 := by
      ext idx; obtain ⟨⟨k, r⟩, rfl⟩ := e.surjective idx
      rcases eq_or_ne k.1 0 with hk0 | hk_ne0
      · have hk_eq : k = ⟨0, Nat.zero_lt_of_lt hs⟩ := Fin.ext hk0; subst hk_eq
        exact (hker w).mp hw0 r
      · have hbk : blk k = 0 := by rw [show k = ⟨1, by omega⟩ by ext; dsimp; omega, hblk1_0]
        exact absurd r.2 (by omega)
    exact hw_ne (by calc w = (Vᴴ * V) *ᵥ w := by rw [hVHV, one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hVw0, mulVec_zero])
  · by_contra hlt3; apply hJx; refine (hker (J *ᵥ x)).mpr fun r ↦ ?_
    rw [staircaseBlock_mulVec_eq_sum e hV J x ⟨0, by omega⟩ r, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rcases eq_or_ne p.1 0 with hp0 | hp_ne0
    · have hp_eq : p = ⟨0, Nat.zero_lt_of_lt hs⟩ := Fin.ext hp0; subst hp_eq
      have hz : (fun c ↦ (V *ᵥ x) (e ⟨⟨0, by omega⟩, c⟩)) = 0 := funext ((hker x).mp hx0)
      rw [hz, mulVec_zero]; rfl
    · rw [show p = ⟨s - 1, by omega⟩ by ext; dsimp; omega,
        (hSF.2.2.2.2.2.2.1 ⟨0, by omega⟩ (by dsimp; omega)).1, zero_mulVec]; rfl

/-- When `R` is nonsingular and nonzero, `V = 1` with `s = 2` and `blk = ![Fintype.card n, 0]` gives
an admissible `(J, R)` staircase form. -/
theorem isJRStaircaseForm_one_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {J R : Matrix n n ℂ} (hR : IsUnit R) (hR0 : R ≠ 0) :
    ∃ e : (Σ k : Fin 2, Fin (![Fintype.card n, 0] k)) ≃ n,
      IsJRStaircaseForm (le_rfl : 2 ≤ 2) ![Fintype.card n, 0] e 1 J R := by
  have hcard_pos : 0 < Fintype.card n := Nat.pos_of_ne_zero fun hc ↦ by
    have : IsEmpty n := Fintype.card_eq_zero_iff.mp hc; exact hR0 (Subsingleton.elim R 0)
  let σ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let e_sig : (Σ k : Fin 2, Fin (![Fintype.card n, 0] k)) ≃ Fin (Fintype.card n) :=
    { toFun | ⟨⟨0, _⟩, r⟩ => r | ⟨⟨1, _⟩, r⟩ => absurd r.2 (Nat.not_lt_zero _)
      invFun := fun r ↦ ⟨0, r⟩
      left_inv | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, r⟩ => absurd r.2 (Nat.not_lt_zero _)
      right_inv := fun _ ↦ rfl }
  refine ⟨e_sig.trans σ, ?_, ?_, ?_, ?_, fun _ _ _ ↦ by omega, fun _ _ _ ↦ by omega, ?_,
    fun _ _ ↦ by omega, fun _ _ ↦ by omega, fun _ ↦ by omega⟩
  · intro i j _ hj
    rw [show i = 0 by ext; dsimp at hj ⊢; omega, show j = 0 by ext; dsimp at hj ⊢; omega]
  · intro i hi; rw [show i = 0 by ext; dsimp at hi ⊢; omega]; simpa using hcard_pos
  · obtain ⟨M_inv, hM_inv⟩ := isUnit_iff_exists_inv.mp hR
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, staircaseBlock_def,
      show (1 : Matrix n n ℂ) * R * (1 : Matrix n n ℂ)ᴴ = R by simp]
    change IsUnit (R.submatrix σ σ)
    exact isUnit_iff_exists_inv.mpr ⟨M_inv.submatrix σ σ, by
      rw [submatrix_mul_equiv R M_inv σ σ σ, hM_inv, submatrix_one_equiv]⟩
  · intro i j hij; rcases hij with hi | hj
    · rw [show i = 1 by ext; omega]; ext r _; exact absurd r.2 (Nat.not_lt_zero _)
    · rw [show j = 1 by ext; omega]; ext _ c; exact absurd c.2 (Nat.not_lt_zero _)
  · intro _ _; exact ⟨by ext _ c; exact absurd c.2 (Nat.not_lt_zero _),
      by ext r _; exact absurd r.2 (Nat.not_lt_zero _)⟩

/-- Counterexample showing that for singular nonzero Hermitian `R` whose kernel is `J`-invariant,
no `s ≥ 3` staircase form with full-row-rank subdiagonal block `J_{1, 0}` exists. -/
theorem counterexample_lem_sf_singular_invariant :
    let J : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, Complex.I]
    let R : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 0]
    Jᴴ = -J ∧ R.IsHermitian ∧ R ≠ 0 ∧ ¬ IsUnit R ∧
      ¬ ∃ (s : ℕ) (_hs : 3 ≤ s) (blk : Fin s → ℕ) (e : (Σ k : Fin s, Fin (blk k)) ≃ Fin 2)
          (V : Matrix (Fin 2) (Fin 2) ℂ),
          V ∈ unitaryGroup (Fin 2) ℂ ∧ (∀ k : Fin s, k.1 + 1 < s → 0 < blk k) ∧
          IsUnit (staircaseBlock e V R ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
          (∀ i j : Fin s, (i.1 ≠ 0 ∨ j.1 ≠ 0) → staircaseBlock e V R i j = 0) ∧
          (staircaseBlock e V J ⟨1, by omega⟩ ⟨0, by omega⟩).rank = blk ⟨1, by omega⟩ := by
  dsimp only
  let J : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, Complex.I]
  let R : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 0]
  have hJ : Jᴴ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J, conjTranspose_apply]
  have hR : R.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, conjTranspose_apply]
  have hR0 : R ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 0) 0; simp [R] at this
  have hRn : ¬ IsUnit R := fun hu ↦
    not_isUnit_zero ((by simp [R] : R.det = 0) ▸ (isUnit_iff_isUnit_det R).mp hu)
  refine ⟨hJ, hR, hR0, hRn, fun ⟨s, hs, blk, e, V, hV, hblk_pos, hR00, hR_off, hrank⟩ ↦ ?_⟩
  let r₀ : Fin (blk ⟨1, by omega⟩) := ⟨0, hblk_pos ⟨1, by omega⟩ (by dsimp; omega)⟩
  have hinj : Function.Injective (staircaseBlock e V J ⟨1, by omega⟩ ⟨0, by omega⟩)ᴴ.mulVec := by
    rwa [← rank_eq_card_iff_mulVec_injective, rank_conjTranspose_of_field, Fintype.card_fin]
  have hJ01 : staircaseBlock e V J ⟨0, by omega⟩ ⟨1, by omega⟩ =
      -(staircaseBlock e V J ⟨1, by omega⟩ ⟨0, by omega⟩)ᴴ := by
    rw [conjTranspose_staircaseBlock, hJ]; ext r c; simp [staircaseBlock_apply]
  obtain ⟨x, _, _, hVXx⟩ := exists_mulVec_eq_single e hV ⟨1, by omega⟩ r₀
  have hRJx : R *ᵥ (J *ᵥ x) = 0 := by
    rw [mulVec_mulVec, show R * J = 0 by ext i j; fin_cases i <;> fin_cases j <;> simp [R, J],
      zero_mulVec]
  have hJx0 : (fun c ↦ (V *ᵥ (J *ᵥ x)) (e ⟨⟨0, by omega⟩, c⟩)) = 0 := funext
    ((ker_eq_zero_block_of_isUnit_topLeft (by omega) e hV hR00
      (fun i j hj ↦ hR_off i j (Or.inr hj)) (J *ᵥ x)).mp hRJx)
  rw [hVXx J ⟨0, by omega⟩, hJ01, neg_mulVec, neg_eq_zero] at hJx0
  have h1 := congrFun (hinj (hJx0.trans (mulVec_zero _).symm)) r₀
  rw [Pi.single_eq_same, Pi.zero_apply] at h1; exact one_ne_zero h1

/-- Sharp continuous-time staircase form for skew-Hermitian `J` and nonzero Hermitian `R`, with
three-way classification distinguishing nonsingular `R`, singular `R` with `J`-invariant `ker R`,
and singular `R` with non-`J`-invariant `ker R`. -/
theorem lem_staircase_jr {n : Type*} [Fintype n] [DecidableEq n]
    {J R : Matrix n n ℂ} (hJ : Jᴴ = -J) (hR : R.IsHermitian) (hR0 : R ≠ 0) :
    ∃ (s : ℕ) (hs : 2 ≤ s) (blk : Fin s → ℕ)
      (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V : Matrix n n ℂ),
      V ∈ unitaryGroup n ℂ ∧ IsJRStaircaseForm hs blk e V J R ∧
      (IsUnit R → s = 2 ∧ blk ⟨1, by omega⟩ = 0 ∧ V = 1) ∧
      (¬ IsUnit R → (∀ x, R *ᵥ x = 0 → R *ᵥ (J *ᵥ x) = 0) → s = 2 ∧ 0 < blk ⟨1, by omega⟩) ∧
      (¬ IsUnit R → (∃ x, R *ᵥ x = 0 ∧ R *ᵥ (J *ᵥ x) ≠ 0) → 3 ≤ s) := by
  by_cases hRu : IsUnit R
  · obtain ⟨e, hSF⟩ := isJRStaircaseForm_one_of_isUnit (J := J) hRu hR0
    have hV1 : (1 : Matrix n n ℂ) ∈ unitaryGroup n ℂ := Submonoid.one_mem _
    obtain ⟨hc1, hc2, hc3⟩ := hSF.cases hV1
    exact ⟨2, le_rfl, ![Fintype.card n, 0], e, 1, hV1, hSF,
      fun h ↦ ⟨(hc1 h).1, (hc1 h).2, rfl⟩, hc2, hc3⟩
  · obtain ⟨q, p, e₀, V₀, d₀, hq, hV₀, hd₀, hR_split⟩ :=
      exists_hermitian_eigensplit hR 0 (by simpa using hR0)
    obtain ⟨s, hs, blk, e, V, hV, hmono, hpos, h00_unit, _, _, hR_diag, hR_neq, hJ_lower, hJ_bot,
      hJ_sub, hJ_diag⟩ := exists_assembled_staircase (M := J) hq e₀ hV₀ 0 hR_split
    have hN₀_unit : IsUnit (diagonal fun i : Fin q ↦ (d₀ i : ℂ)) :=
      isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (Complex.ofReal_ne_zero.mpr (hd₀ i).2).isUnit)
    have hJ_skew (i j : Fin s) : staircaseBlock e V J i j = -(staircaseBlock e V J j i)ᴴ := by
      rw [conjTranspose_staircaseBlock, hJ]; ext r c; simp [staircaseBlock_apply]
    have hSF : IsJRStaircaseForm hs blk e V J R := by
      refine ⟨hmono, hpos, h00_unit hN₀_unit, fun i j hij ↦ ?_,
        fun i j hij ↦ by rw [hJ_skew i j, hJ_lower j i hij, conjTranspose_zero, neg_zero],
        hJ_lower, fun i hi ↦ ⟨by
          rw [hJ_skew i ⟨s - 1, by omega⟩, hJ_bot i hi, conjTranspose_zero, neg_zero], hJ_bot i hi⟩,
        fun _ _ ↦ hJ_skew _ _, hJ_sub, hJ_diag⟩
      by_cases hne : i = j
      · subst hne; simpa using hR_diag i (by rcases hij with h | h <;> omega)
      · exact hR_neq i j hne
    obtain ⟨_, hc2, hc3⟩ := hSF.cases hV
    exact ⟨s, hs, blk, e, V, hV, hSF, fun hu ↦ absurd hu hRu, hc2, hc3⟩

/-- Hypocoercivity and exact hypocoercivity index characterization from any `(B_S, B_H)` staircase
form of an accretive matrix `B`: `B` is hypocoercive iff the decoupled tail block size `blk (s - 1)`
vanishes, in which case `hypocoercivityIndex B = s - 2`. -/
theorem isHypocoercive_and_index_of_isJRStaircaseForm {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V B : Matrix n n ℂ} (hB : B.IsAccretive) (hV : V ∈ unitaryGroup n ℂ)
    (hSF : IsJRStaircaseForm hs blk e V (skewAdjointPart ℝ B : Matrix n n ℂ)
      (selfAdjointPart ℝ B : Matrix n n ℂ)) :
    (IsHypocoercive B ↔ blk ⟨s - 1, by omega⟩ = 0) ∧
      (blk ⟨s - 1, by omega⟩ = 0 → hypocoercivityIndex B = s - 2) := by
  let J : Matrix n n ℂ := (skewAdjointPart ℝ B : Matrix n n ℂ)
  let R : Matrix n n ℂ := (selfAdjointPart ℝ B : Matrix n n ℂ)
  have hR_psd : R.PosSemidef := isAccretive_iff_posSemidef_selfAdjointPart.mp hB
  have hB_decomp : R + J = B := StarModule.selfAdjointPart_add_skewAdjointPart ℝ B
  have hHC_iff_gram : IsHypocoercive B ↔ ∃ m : ℕ, (hypocoercivityGram B m).PosDef := by
    have htfae := (kalman_gramian_pbh_tfae (C := J) hR_psd).out 2 3
    dsimp only [J, R] at htfae; simp only [← hypocoercivityGram_eq_kalmanGramianSum] at htfae
    rw [isHypocoercive_iff, htfae]
    have hskew_re (w : n → ℂ) : (star w ⬝ᵥ (J *ᵥ w)).re = 0 := by
      have hst : star (star w ⬝ᵥ (J *ᵥ w)) = -(star w ⬝ᵥ (J *ᵥ w)) := by
        calc star (star w ⬝ᵥ (J *ᵥ w)) = star (J *ᵥ w) ⬝ᵥ w := by rw [star_dotProduct, star_star]
          _ = (star w ᵥ* (-J)) ⬝ᵥ w := by rw [star_mulVec, conjTranspose_skewAdjointPart B]
          _ = -(star w ⬝ᵥ (J *ᵥ w)) := by rw [vecMul_neg, neg_dotProduct, dotProduct_mulVec]
      have := congrArg Complex.re hst
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this; linarith
    refine ⟨fun hpos ⟨lam, v, hv_ne, hJv, hRv⟩ ↦ ?_, fun hno μ hμ ↦ ?_⟩
    · have hJv' : J *ᵥ v = (-lam) • v := by
        rw [conjTranspose_skewAdjointPart, neg_mulVec] at hJv
        rw [neg_smul]; exact neg_eq_iff_eq_neg.mp hJv
      have hBv : B *ᵥ v = (-lam) • v := by rw [← hB_decomp, add_mulVec, hRv, zero_add, hJv']
      have hre0 : (star v ⬝ᵥ (B *ᵥ v)).re = 0 := by
        rw [← hB_decomp, add_mulVec, dotProduct_add, hRv, dotProduct_zero, zero_add]
        exact hskew_re v
      have hnn := dotProduct_star_self_nonneg v
      have him0 : (star v ⬝ᵥ v).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
      have hv_pos : 0 < (star v ⬝ᵥ v).re := lt_of_le_of_ne (Complex.nonneg_iff.mp hnn).1 fun h0 ↦
        mt dotProduct_star_self_eq_zero.mp hv_ne (Complex.ext h0.symm him0)
      rw [hBv, dotProduct_smul, smul_eq_mul, Complex.mul_re, him0, mul_zero, sub_zero] at hre0
      exact (hpos (-lam) (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hBv⟩)).ne'
        ((mul_eq_zero.mp hre0).resolve_right hv_pos.ne')
    · obtain ⟨v, hv_ne, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      obtain ⟨u, _, hu_inner⟩ :=
        mem_numericalRange_iff.mp (mem_numericalRange_of_mulVec_eq_smul hBv hv_ne)
      refine lt_of_le_of_ne (hu_inner ▸ isAccretive_iff.mp hB u) fun hre0 ↦ hno ?_
      have him0 := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2.symm
      have hRv_re0 : (star v ⬝ᵥ (R *ᵥ v)).re = 0 := by
        rw [← show (star v ⬝ᵥ (B *ᵥ v)).re = (star v ⬝ᵥ (R *ᵥ v)).re by
          rw [← hB_decomp, add_mulVec, dotProduct_add, Complex.add_re, hskew_re v, add_zero],
          hBv, dotProduct_smul, smul_eq_mul, Complex.mul_re, ← hre0, zero_mul, him0, mul_zero,
          sub_zero]
      have hRv0 : R *ᵥ v = 0 := hR_psd.dotProduct_mulVec_zero_iff.mp
        (Complex.ext hRv_re0 (Complex.nonneg_iff.mp (hR_psd.dotProduct_mulVec_nonneg v)).2.symm)
      have hJv : J *ᵥ v = μ • v := by rwa [← hB_decomp, add_mulVec, hRv0, zero_add] at hBv
      exact ⟨-μ, v, hv_ne, by rw [conjTranspose_skewAdjointPart, neg_mulVec, hJv, neg_smul], hRv0⟩
  have hX_inj : ∀ (k : ℕ) (_hk : k + 2 < s) (u : Fin (blk ⟨k + 1, by omega⟩) → ℂ),
      staircaseBlock e V J ⟨k, by omega⟩ ⟨k + 1, by omega⟩ *ᵥ u = 0 → u = 0 := by
    intro k hk u hu
    have h_le := hSF.1 ⟨k, by omega⟩ ⟨k + 1, by omega⟩
      (by rw [Fin.le_iff_val_le_val]; dsimp; omega) (by dsimp; omega)
    rw [hSF.2.2.2.2.2.2.2.1 k hk, neg_mulVec, neg_eq_zero] at hu
    exact conjTranspose_mulVec_injective_of_isUnit_left_subblock h_le
      (hSF.2.2.2.2.2.2.2.2.1 k hk h_le).1 u hu
  obtain ⟨hfilt_pos, hfilt_zero, hfilt_sub⟩ := lower_hessenberg_filtration hs e hV
    (ker_eq_zero_block_of_isJRStaircaseForm hV hSF) hSF.2.1 hSF.2.2.2.2.1
    (fun i hi ↦ (hSF.2.2.2.2.2.2.1 i hi).1) hX_inj
  have hposDef_s2 (hz : blk ⟨s - 1, by omega⟩ = 0) : (hypocoercivityGram B (s - 2)).PosDef :=
    (posDef_hypocoercivityGram_iff_forall_skewAdjointPart hB (s - 2)).mpr (hfilt_zero hz)
  refine ⟨⟨fun hHC ↦ Nat.eq_zero_of_not_pos fun hpos ↦ ?_,
      fun hz ↦ hHC_iff_gram.mpr ⟨s - 2, hposDef_s2 hz⟩⟩, fun hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hHC_iff_gram.mp hHC; obtain ⟨v, hv_ne, hv_ker⟩ := hfilt_pos hpos
    exact hv_ne ((posDef_hypocoercivityGram_iff_forall_skewAdjointPart hB m).mp hm v
      fun j _ ↦ hv_ker j)
  · rw [hypocoercivityIndex_eq_iff ⟨s - 2, hposDef_s2 hz⟩]
    refine ⟨hposDef_s2 hz, fun j hj hpd ↦ ?_⟩
    obtain ⟨v, hv_ne, hv_ker⟩ := hfilt_sub (by omega)
    exact hv_ne ((posDef_hypocoercivityGram_iff_forall_skewAdjointPart hB j).mp hpd v
      fun i hi ↦ hv_ker i (by omega))

/-- Equivalence `IsHypocoercive B ↔ blk (s - 1) = 0` for any `(B_S, B_H)` staircase form of an
accretive matrix `B`. -/
theorem isHypocoercive_iff_of_isJRStaircaseForm {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V B : Matrix n n ℂ} (hB : B.IsAccretive) (hV : V ∈ unitaryGroup n ℂ)
    (hSF : IsJRStaircaseForm hs blk e V (skewAdjointPart ℝ B : Matrix n n ℂ)
      (selfAdjointPart ℝ B : Matrix n n ℂ)) :
    IsHypocoercive B ↔ blk ⟨s - 1, by omega⟩ = 0 :=
  (isHypocoercive_and_index_of_isJRStaircaseForm hB hV hSF).1

/-- Exact formula `hypocoercivityIndex B = s - 2` when `blk (s - 1) = 0` in any `(B_S, B_H)`
staircase form of an accretive matrix `B`. -/
theorem hypocoercivityIndex_eq_of_isJRStaircaseForm {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V B : Matrix n n ℂ} (hB : B.IsAccretive) (hV : V ∈ unitaryGroup n ℂ)
    (hSF : IsJRStaircaseForm hs blk e V (skewAdjointPart ℝ B : Matrix n n ℂ)
      (selfAdjointPart ℝ B : Matrix n n ℂ)) (hz : blk ⟨s - 1, by omega⟩ = 0) :
    hypocoercivityIndex B = s - 2 :=
  (isHypocoercive_and_index_of_isJRStaircaseForm hB hV hSF).2 hz

end ContinuousTimeStaircase

end Papers.arxiv_2204_13033

end
