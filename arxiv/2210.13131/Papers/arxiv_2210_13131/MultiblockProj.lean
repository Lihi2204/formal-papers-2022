module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Eriksson, Jonatan Werpers, David
   Niemelä, Niklas Wik, Valter Zethrin, Ken Mattsson, "Boundary and interface methods for energy
   stable finite difference discretizations of the dynamic beam equation", arXiv:2210.13131,
   https://arxiv.org/abs/2210.13131, DOI: https://doi.org/10.1016/j.jcp.2023.111907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13131.MultiblockSat

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multiblock Interface Projection (SBP-P) and Hybrid (SBP-SAT-P) Stability

Semi-discrete dual-block projection (SBP-P) and hybrid simultaneous-approximation-term / projection
(SBP-SAT-P) formulations and energy-stability theorems for the piecewise homogeneous
Euler--Bernoulli dynamic beam equation across $x = 0$ and on periodic two-interface rings.

## Main declarations

- **Interface SBP-P**:
  `dualProj`, `dualProjSystemMat`, `dualProjEnergy`, `dualProjEnergy_nonneg`,
  `dualProj_interface_energy_hasDerivAt`, `dualProj_energy_hasDerivAt_zero`,
  `dualProjSystemMat_isSelfAdjoint_negSemidef`, `dualRingProj`, `dualRingProjSystemMat`,
  `dualRingProjSystemMat_isSelfAdjoint_negSemidef`.
- **Hybrid Interface SBP-SAT-P**:
  `dualHybridProj`, `dualHybridSat1`, `dualHybridSat2`, `dualHybridSystemMat`,
  `dualHybrid_interface_energy_hasDerivAt`, `dualHybrid_energy_hasDerivAt_zero`,
  `dualHybridSystemMat_isSelfAdjoint_negSemidef`, `dualRingHybridProj`, `dualRingHybridSat1`,
  `dualRingHybridSat2`, `dualRingHybridSystemMat`,
  `dualRingHybridSystemMat_isSelfAdjoint_negSemidef`.

## Source correspondence

- `report.tex` (`arXiv:2210.13131v1`):
  - Section `\label{sec: proj_multiblock_proj}` (`\label{eq: disc_system_ode_proj}`,
    `\label{eq: disc_syst_P}`, `\label{eq: disc_system_enest_proj}`):
    `dualProj`, `dualProjSystemMat`, `dualProjEnergy`, `dualProj_interface_energy_hasDerivAt`,
    `dualProj_energy_hasDerivAt_zero`, `dualProjSystemMat_isSelfAdjoint_negSemidef`.
  - Section `\label{sec: proj_multiblock_hybrid}` (`\label{eq: disc_system_ode_projhybrid}`,
    `\label{eq: disc_projhybrid_sats}`, `\label{eq: disc_syst_Phyb}`,
    `\label{eq: disc_syst_projhyb_enest}`):
    `dualHybridProj`, `dualHybridSat1`, `dualHybridSat2`, `dualHybridSystemMat`,
    `dualHybrid_interface_energy_hasDerivAt`, `dualHybrid_energy_hasDerivAt_zero`,
    `dualHybridSystemMat_isSelfAdjoint_negSemidef`.
  - Section `\label{sec: num_exp}` (periodic two-interface ring):
    `dualRingProj`, `dualRingProjSystemMat`, `dualRingProjSystemMat_isSelfAdjoint_negSemidef`,
    `dualRingHybridProj`, `dualRingHybridSat1`, `dualRingHybridSat2`, `dualRingHybridSystemMat`,
    `dualRingHybridSystemMat_isSelfAdjoint_negSemidef`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13131

open scoped Matrix

section Helpers

private lemma dotProduct_sumElim {m : ℕ} (a b : Fin m → ℝ) (u : Fin m ⊕ Fin m → ℝ) :
    dotProduct (Sum.elim a b) u = dotProduct a (u ∘ Sum.inl) + dotProduct b (u ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_submatrix_swap_row {κ : Type*} {m : ℕ}
    (M : Matrix κ (Fin m ⊕ Fin m) ℝ) (i : κ) (x : Fin m ⊕ Fin m → ℝ) :
    dotProduct (M.submatrix id (Equiv.sumComm (Fin m) (Fin m)) i) x =
      dotProduct (M i) (x ∘ Equiv.sumComm (Fin m) (Fin m)) := by
  simp only [dotProduct, Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type,
    Function.comp_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]; exact add_comm _ _

private lemma hInner_blockNormMatrix_mulVec {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix H) u (M *ᵥ v) = dotProduct u ((blockNormMatrix H * M) *ᵥ v) := by
  rw [hInner_def, Matrix.mulVec_mulVec]

private lemma hInner_blockNormMatrix_submatrix_swap {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix H) u ((M.submatrix (Equiv.sumComm (Fin m) (Fin m))
        (Equiv.sumComm (Fin m) (Fin m))) *ᵥ v) =
      hInner (blockNormMatrix H) (u ∘ Equiv.sumComm (Fin m) (Fin m))
        (M *ᵥ (v ∘ Equiv.sumComm (Fin m) (Fin m))) := by
  have h1 : ((M.submatrix (Equiv.sumComm (Fin m) (Fin m))
      (Equiv.sumComm (Fin m) (Fin m))) *ᵥ v) ∘ Sum.inl =
      (M *ᵥ (v ∘ Equiv.sumComm (Fin m) (Fin m))) ∘ Sum.inr := by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
  have h2 : ((M.submatrix (Equiv.sumComm (Fin m) (Fin m))
      (Equiv.sumComm (Fin m) (Fin m))) *ᵥ v) ∘ Sum.inr =
      (M *ᵥ (v ∘ Equiv.sumComm (Fin m) (Fin m))) ∘ Sum.inl := by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
  rw [hInner_blockNormMatrix, hInner_blockNormMatrix, h1, h2]
  simp only [Function.comp_def, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]; exact add_comm _ _

private lemma hasDerivAt_mulVec_local {ι κ : Type*} [Fintype ι] (Q : Matrix κ ι ℝ)
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {t : ℝ} (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (v' j) t)
    (i : κ) : HasDerivAt (fun s ↦ (Q *ᵥ v s) i) ((Q *ᵥ v') i) t := by
  simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hv j).const_mul (Q i j)

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (u v : ι → ℝ) : dotProduct u (Q *ᵥ v) = dotProduct v (Q *ᵥ u) :=
  hInner_symm hQ u v

private lemma isSymm_and_neg_posSemidef_of_hInner {ι : Type*} [Fintype ι] {M D : Matrix ι ι ℝ}
    (hsymm : ∀ u v : ι → ℝ, hInner M u (D *ᵥ v) = hInner M v (D *ᵥ u))
    (hnonpos : ∀ v : ι → ℝ, hInner M v (D *ᵥ v) ≤ 0) :
    (M * D).IsSymm ∧ (-(M * D)).PosSemidef := by
  classical
  have hQsymm : (M * D).IsSymm := by
    ext i j; have h := (hsymm (Pi.single j 1) (Pi.single i 1)).symm
    rw [hInner_def, hInner_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one, single_dotProduct, single_dotProduct,
      one_mul, one_mul] at h
    simpa [Matrix.transpose_apply] using h.symm
  refine ⟨hQsymm, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg, hQsymm.eq])
    fun v ↦ ?_⟩
  have hv := hnonpos v; rw [hInner_def, Matrix.mulVec_mulVec] at hv
  simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using neg_nonneg.mpr hv

private lemma posSemidef_quad_nonneg {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (v : ι → ℝ) : 0 ≤ dotProduct v (Q *ᵥ v) := by
  simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg v

private lemma ring_row_dotProduct_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ}
    (S : FourthDerivSbpOp m) (L₁ L₂ : Matrix κ (Fin m ⊕ Fin m) ℝ)
    (hL : Function.Injective (fun y : κ ⊕ κ → ℝ ↦
      (Sum.elim L₁ (L₂.submatrix id (Equiv.sumComm (Fin m) (Fin m))))ᵀ *ᵥ y))
    (u : Fin m ⊕ Fin m → ℝ) (i : κ) :
    dotProduct (L₁ i) (sbpProj (blockNormMatrix S.H)
      (Sum.elim L₁ (L₂.submatrix id (Equiv.sumComm (Fin m) (Fin m)))) *ᵥ u) = 0 ∧
    dotProduct (L₂ i) ((sbpProj (blockNormMatrix S.H)
      (Sum.elim L₁ (L₂.submatrix id (Equiv.sumComm (Fin m) (Fin m)))) *ᵥ u) ∘
        Equiv.sumComm (Fin m) (Fin m)) = 0 := by
  have hM := blockNormMatrix_posDef S.H_posDef
  have hLrow := row_dotProduct_sbpProj_eq_zero hM hL u (Sum.inl i)
  have hRrow := row_dotProduct_sbpProj_eq_zero hM hL u (Sum.inr i)
  change dotProduct (L₁ i) _ = 0 at hLrow
  change dotProduct (L₂.submatrix id (Equiv.sumComm (Fin m) (Fin m)) i) _ = 0 at hRrow
  rw [dotProduct_submatrix_swap_row] at hRrow; exact ⟨hLrow, hRrow⟩

end Helpers

/-! ### Interface SBP-P Formulation and Stability -/

section InterfaceProjection

/-- Dual-block $\bar{H}$-orthogonal projection $P$ onto the four-condition interface subspace. -/
noncomputable def dualProj {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  sbpProj (blockNormMatrix S.H) (dualInterfaceConstraintMat S a₁ a₂)
theorem dualProj_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualProj S a₁ a₂ = sbpProj (blockNormMatrix S.H) (dualInterfaceConstraintMat S a₁ a₂) := rfl

/-- Single-interface SBP-P ODE system matrix $-(B \otimes I_m)^{-1} P (A \otimes D_4) P$. -/
noncomputable def dualProjSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (dualMassMat b₁ b₂ m)⁻¹ * (-(dualProj S a₁ a₂ * dualDiffMat a₁ a₂ S.D4 * dualProj S a₁ a₂))
theorem dualProjSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ) :
    dualProjSystemMat S a₁ a₂ b₁ b₂ = (dualMassMat b₁ b₂ m)⁻¹ *
      (-(dualProj S a₁ a₂ * dualDiffMat a₁ a₂ S.D4 * dualProj S a₁ a₂)) := rfl

/-- Semi-discrete projection/hybrid energy $b_1 \|v_t^{(1)}\|_H^2 + b_2 \|v_t^{(2)}\|_H^2 +
a_1 (\tilde{v}^{(1)})^\top N \tilde{v}^{(1)} + a_2 (\tilde{v}^{(2)})^\top N \tilde{v}^{(2)}$. -/
noncomputable def dualProjEnergy {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ)
    (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (w wt : Fin m ⊕ Fin m → ℝ) : ℝ :=
  hNormSq (dualMassNormMat b₁ b₂ S.H) wt +
    a₁ * dotProduct ((P *ᵥ w) ∘ Sum.inl) (S.N *ᵥ ((P *ᵥ w) ∘ Sum.inl)) +
    a₂ * dotProduct ((P *ᵥ w) ∘ Sum.inr) (S.N *ᵥ ((P *ᵥ w) ∘ Sum.inr))
theorem dualProjEnergy_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ)
    (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (w wt : Fin m ⊕ Fin m → ℝ) :
    dualProjEnergy S a₁ a₂ b₁ b₂ P w wt = hNormSq (dualMassNormMat b₁ b₂ S.H) wt +
      a₁ * dotProduct ((P *ᵥ w) ∘ Sum.inl) (S.N *ᵥ ((P *ᵥ w) ∘ Sum.inl)) +
      a₂ * dotProduct ((P *ᵥ w) ∘ Sum.inr) (S.N *ᵥ ((P *ᵥ w) ∘ Sum.inr)) := rfl

/-- Nonnegativity of `dualProjEnergy` for $a_1, a_2, b_1, b_2 \ge 0$. -/
theorem dualProjEnergy_nonneg {m : ℕ} {S : FourthDerivSbpOp m} {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (w wt : Fin m ⊕ Fin m → ℝ) :
    0 ≤ dualProjEnergy S a₁ a₂ b₁ b₂ P w wt := by
  have hH1 := hNormSq_nonneg S.H_posDef.posSemidef (wt ∘ Sum.inl)
  have hH2 := hNormSq_nonneg S.H_posDef.posSemidef (wt ∘ Sum.inr)
  have hN1 := posSemidef_quad_nonneg S.N_posSemidef ((P *ᵥ w) ∘ Sum.inl)
  have hN2 := posSemidef_quad_nonneg S.N_posSemidef ((P *ᵥ w) ∘ Sum.inr)
  rw [dualProjEnergy_def, hNormSq_dualMassNormMat]; positivity

private def interfaceD4Bilin {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) : ℝ :=
  a₁ * (dotProduct (boundaryRightVec m) (u ∘ Sum.inl) * dotProduct S.d3R (v ∘ Sum.inl) -
      dotProduct S.d1R (u ∘ Sum.inl) * dotProduct S.d2R (v ∘ Sum.inl)) +
    a₂ * (dotProduct (boundaryLeftVec m) (u ∘ Sum.inr) * dotProduct S.d3L (v ∘ Sum.inr) +
      dotProduct S.d1L (u ∘ Sum.inr) * dotProduct S.d2L (v ∘ Sum.inr))

private lemma diffMat_bilinear {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u (-dualDiffMat a₁ a₂ S.D4 *ᵥ v) =
      -(a₁ * dotProduct (u ∘ Sum.inl) (S.N *ᵥ (v ∘ Sum.inl)) +
          a₂ * dotProduct (u ∘ Sum.inr) (S.N *ᵥ (v ∘ Sum.inr))) -
        interfaceD4Bilin S a₁ a₂ u v - dualOuterWork S a₁ a₂ u v := by
  rw [hInner_dualDiffMat, S.hInner_H_D4 (u ∘ Sum.inl) (v ∘ Sum.inl),
    S.hInner_H_D4 (u ∘ Sum.inr) (v ∘ Sum.inr)]
  simp only [interfaceD4Bilin, dualOuterWork_def]; ring

private lemma interfaceD4Bilin_eq_zero_of_constraints {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    {u v : Fin m ⊕ Fin m → ℝ}
    (hu0 : dotProduct (dualInterfaceConstraintMat S a₁ a₂ 0) u = 0)
    (hu1 : dotProduct (dualInterfaceConstraintMat S a₁ a₂ 1) u = 0)
    (hv2 : dotProduct (dualInterfaceConstraintMat S a₁ a₂ 2) v = 0)
    (hv3 : dotProduct (dualInterfaceConstraintMat S a₁ a₂ 3) v = 0) :
    interfaceD4Bilin S a₁ a₂ u v = 0 := by
  have he : dotProduct (boundaryRightVec m) (u ∘ Sum.inl) -
      dotProduct (boundaryLeftVec m) (u ∘ Sum.inr) = 0 := by
    change dotProduct (Sum.elim (boundaryRightVec m) (-boundaryLeftVec m)) u = 0 at hu0
    rw [dotProduct_sumElim, neg_dotProduct] at hu0; linarith
  have hd1 : dotProduct S.d1R (u ∘ Sum.inl) + dotProduct S.d1L (u ∘ Sum.inr) = 0 := by
    change dotProduct (Sum.elim S.d1R S.d1L) u = 0 at hu1; rwa [dotProduct_sumElim] at hu1
  have hd2 : a₁ * dotProduct S.d2R (v ∘ Sum.inl) + a₂ * dotProduct S.d2L (v ∘ Sum.inr) = 0 := by
    change dotProduct (Sum.elim (a₁ • S.d2R) (a₂ • S.d2L)) v = 0 at hv2
    simpa only [dotProduct_sumElim, smul_dotProduct, smul_eq_mul] using hv2
  have hd3 : a₁ * dotProduct S.d3R (v ∘ Sum.inl) + a₂ * dotProduct S.d3L (v ∘ Sum.inr) = 0 := by
    change dotProduct (Sum.elim (a₁ • S.d3R) (a₂ • S.d3L)) v = 0 at hv3
    simpa only [dotProduct_sumElim, smul_dotProduct, smul_eq_mul] using hv3
  simp only [interfaceD4Bilin]
  linear_combination (dotProduct (boundaryLeftVec m) (u ∘ Sum.inr)) * hd3 +
    (a₁ * dotProduct S.d3R (v ∘ Sum.inl)) * he - (dotProduct S.d1R (u ∘ Sum.inl)) * hd2 +
    (a₂ * dotProduct S.d2L (v ∘ Sum.inr)) * hd1

private lemma hasDerivAt_dualProjEnergy_rhs {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ)
    (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    {w wt : ℝ → Fin m ⊕ Fin m → ℝ} {wtt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt t i) t)
    (hwt : ∀ i, HasDerivAt (fun s ↦ wt s i) (wtt i) t) :
    HasDerivAt (fun s ↦ dualProjEnergy S a₁ a₂ b₁ b₂ P (w s) (wt s))
      (2 * (hInner (blockNormMatrix S.H) (wt t) (dualMassMat b₁ b₂ m *ᵥ wtt) +
        a₁ * dotProduct ((P *ᵥ wt t) ∘ Sum.inl) (S.N *ᵥ ((P *ᵥ w t) ∘ Sum.inl)) +
        a₂ * dotProduct ((P *ᵥ wt t) ∘ Sum.inr) (S.N *ᵥ ((P *ᵥ w t) ∘ Sum.inr)))) t := by
  have hd0 := hasDerivAt_hNormSq (dualMassNormMat_isSymm b₁ b₂ S.H_isSymm) hwt
  have hPw := hasDerivAt_mulVec_local P hw
  have hd1 := (hasDerivAt_quadForm S.N_isSymm fun i ↦ hPw (Sum.inl i)).const_mul a₁
  have hd2 := (hasDerivAt_quadForm S.N_isSymm fun i ↦ hPw (Sum.inr i)).const_mul a₂
  have hsum := (hd0.add hd1).add hd2
  rw [hInner_symm (dualMassNormMat_isSymm b₁ b₂ S.H_isSymm) wtt (wt t),
    ← hInner_blockNormMatrix_dualMassMat] at hsum
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Function.comp_def]; ring

private lemma projSystem_subspace_symm_nonpos {m : ℕ} (S : FourthDerivSbpOp m)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (P D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hbilin : ∀ u v : Fin m ⊕ Fin m → ℝ,
      hInner (dualMassNormMat b₁ b₂ S.H) u (D *ᵥ v) =
        -(a₁ * dotProduct ((P *ᵥ u) ∘ Sum.inl) (S.N *ᵥ ((P *ᵥ v) ∘ Sum.inl)) +
          a₂ * dotProduct ((P *ᵥ u) ∘ Sum.inr) (S.N *ᵥ ((P *ᵥ v) ∘ Sum.inr))) -
          dualOuterWork S a₁ a₂ (P *ᵥ u) (P *ᵥ v)) :
    (∀ u v : Fin m ⊕ Fin m → ℝ, dualOuterWork S a₁ a₂ (P *ᵥ u) (P *ᵥ v) = 0 →
      dualOuterWork S a₁ a₂ (P *ᵥ v) (P *ᵥ u) = 0 →
      hInner (dualMassNormMat b₁ b₂ S.H) u (D *ᵥ v) =
        hInner (dualMassNormMat b₁ b₂ S.H) (D *ᵥ u) v) ∧
    (∀ v : Fin m ⊕ Fin m → ℝ, dualOuterWork S a₁ a₂ (P *ᵥ v) (P *ᵥ v) = 0 →
      hInner (dualMassNormMat b₁ b₂ S.H) v (D *ᵥ v) ≤ 0) := by
  refine ⟨fun u v h1 h2 ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hbilin u v, h1, hInner_symm (dualMassNormMat_isSymm b₁ b₂ S.H_isSymm), hbilin v u, h2,
      dotProduct_mulVec_symm S.N_isSymm ((P *ᵥ u) ∘ Sum.inl),
      dotProduct_mulVec_symm S.N_isSymm ((P *ᵥ u) ∘ Sum.inr)]
  · rw [hbilin v v, hv]
    have hN1 := posSemidef_quad_nonneg S.N_posSemidef ((P *ᵥ v) ∘ Sum.inl)
    have hN2 := posSemidef_quad_nonneg S.N_posSemidef ((P *ᵥ v) ∘ Sum.inr)
    linarith [mul_nonneg ha₁ hN1, mul_nonneg ha₂ hN2]

private lemma hInner_proj_diffMat {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ}
    (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (L : Matrix κ (Fin m ⊕ Fin m) ℝ) (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y))
    (u v : Fin m ⊕ Fin m → ℝ) :
    let P := sbpProj (blockNormMatrix S.H) L
    hInner (dualMassNormMat b₁ b₂ S.H) u
        (((dualMassMat b₁ b₂ m)⁻¹ * (-(P * dualDiffMat a₁ a₂ S.D4 * P))) *ᵥ v) =
      -(a₁ * dotProduct ((P *ᵥ u) ∘ Sum.inl) (S.N *ᵥ ((P *ᵥ v) ∘ Sum.inl)) +
          a₂ * dotProduct ((P *ᵥ u) ∘ Sum.inr) (S.N *ᵥ ((P *ᵥ v) ∘ Sum.inr))) -
        interfaceD4Bilin S a₁ a₂ (P *ᵥ u) (P *ᵥ v) - dualOuterWork S a₁ a₂ (P *ᵥ u) (P *ᵥ v) := by
  dsimp only
  rw [hInner_def, Matrix.mulVec_mulVec, dualMassNormMat_mul_inv_dualMassMat hb₁ hb₂,
    ← hInner_blockNormMatrix_mulVec, Matrix.neg_mulVec, hInner_neg_right]
  simp only [← Matrix.mulVec_mulVec]
  rw [← hInner_sbpProj_left (blockNormMatrix_posDef S.H_posDef) hL, ← hInner_neg_right,
    ← Matrix.neg_mulVec, diffMat_bilinear]

private lemma projSystem_isSelfAdjoint_negSemidef {m : ℕ} (S : FourthDerivSbpOp m)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (P D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hbilin : ∀ u v : Fin m ⊕ Fin m → ℝ,
      hInner (dualMassNormMat b₁ b₂ S.H) u (D *ᵥ v) =
        -(a₁ * dotProduct ((P *ᵥ u) ∘ Sum.inl) (S.N *ᵥ ((P *ᵥ v) ∘ Sum.inl)) +
          a₂ * dotProduct ((P *ᵥ u) ∘ Sum.inr) (S.N *ᵥ ((P *ᵥ v) ∘ Sum.inr)))) :
    (dualMassNormMat b₁ b₂ S.H * D).IsSymm ∧ (-(dualMassNormMat b₁ b₂ S.H * D)).PosSemidef := by
  refine isSymm_and_neg_posSemidef_of_hInner (fun u v ↦ ?_) (fun v ↦ ?_)
  · rw [hbilin u v, hbilin v u, dotProduct_mulVec_symm S.N_isSymm ((P *ᵥ u) ∘ Sum.inl),
      dotProduct_mulVec_symm S.N_isSymm ((P *ᵥ u) ∘ Sum.inr)]
  · rw [hbilin v v]
    have hN1 := posSemidef_quad_nonneg S.N_posSemidef ((P *ᵥ v) ∘ Sum.inl)
    have hN2 := posSemidef_quad_nonneg S.N_posSemidef ((P *ᵥ v) ∘ Sum.inr)
    linarith [mul_nonneg ha₁ hN1, mul_nonneg ha₂ hN2]

/-- Exact time derivative of `dualProjEnergy` for the single-interface SBP-P system before
substituting $L \tilde{w} = 0$, together with outer boundary terms. -/
theorem dualProj_interface_energy_hasDerivAt {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ)
    (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (dualInterfaceConstraintMat S a₁ a₂)ᵀ *ᵥ y))
    {w wt : ℝ → Fin m ⊕ Fin m → ℝ} {wtt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt t i) t)
    (hwt : ∀ i, HasDerivAt (fun s ↦ wt s i) (wtt i) t)
    (hode : dualMassMat b₁ b₂ m *ᵥ wtt =
      -(dualProj S a₁ a₂ * dualDiffMat a₁ a₂ S.D4 * dualProj S a₁ a₂) *ᵥ w t) :
    let P := dualProj S a₁ a₂
    let wtilde := P *ᵥ w t
    let wt_tilde := P *ᵥ wt t
    HasDerivAt (fun s ↦ dualProjEnergy S a₁ a₂ b₁ b₂ P (w s) (wt s))
      (-2 * a₁ * (dotProduct (boundaryRightVec m) (wt_tilde ∘ Sum.inl) *
            dotProduct S.d3R (wtilde ∘ Sum.inl) -
          dotProduct S.d1R (wt_tilde ∘ Sum.inl) * dotProduct S.d2R (wtilde ∘ Sum.inl)) -
        2 * a₂ * (dotProduct (boundaryLeftVec m) (wt_tilde ∘ Sum.inr) *
            dotProduct S.d3L (wtilde ∘ Sum.inr) +
          dotProduct S.d1L (wt_tilde ∘ Sum.inr) * dotProduct S.d2L (wtilde ∘ Sum.inr)) -
        2 * a₁ * (dotProduct (boundaryLeftVec m) (wt_tilde ∘ Sum.inl) *
            dotProduct S.d3L (wtilde ∘ Sum.inl) +
          dotProduct S.d1L (wt_tilde ∘ Sum.inl) * dotProduct S.d2L (wtilde ∘ Sum.inl)) -
        2 * a₂ * (dotProduct (boundaryRightVec m) (wt_tilde ∘ Sum.inr) *
            dotProduct S.d3R (wtilde ∘ Sum.inr) -
          dotProduct S.d1R (wt_tilde ∘ Sum.inr) * dotProduct S.d2R (wtilde ∘ Sum.inr))) t := by
  have hder := hasDerivAt_dualProjEnergy_rhs S a₁ a₂ b₁ b₂ (dualProj S a₁ a₂) hw hwt
  rw [hode, Matrix.neg_mulVec, hInner_neg_right] at hder
  simp only [← Matrix.mulVec_mulVec] at hder
  rw [dualProj_def, ← hInner_sbpProj_left (blockNormMatrix_posDef S.H_posDef) hL, ← dualProj_def,
    ← hInner_neg_right, ← Matrix.neg_mulVec, diffMat_bilinear] at hder
  refine hder.congr_deriv ?_; simp only [interfaceD4Bilin, dualOuterWork_def]; ring

/-- Energy conservation $\frac{d}{dt} E = 0$ for the single-interface SBP-P system. -/
theorem dualProj_energy_hasDerivAt_zero {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ)
    (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (dualInterfaceConstraintMat S a₁ a₂)ᵀ *ᵥ y))
    {w wt : ℝ → Fin m ⊕ Fin m → ℝ} {wtt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt t i) t)
    (hwt : ∀ i, HasDerivAt (fun s ↦ wt s i) (wtt i) t)
    (hode : dualMassMat b₁ b₂ m *ᵥ wtt =
      -(dualProj S a₁ a₂ * dualDiffMat a₁ a₂ S.D4 * dualProj S a₁ a₂) *ᵥ w t)
    (houter : dualOuterWork S a₁ a₂ (dualProj S a₁ a₂ *ᵥ wt t) (dualProj S a₁ a₂ *ᵥ w t) = 0) :
    HasDerivAt (fun s ↦ dualProjEnergy S a₁ a₂ b₁ b₂ (dualProj S a₁ a₂) (w s) (wt s)) 0 t := by
  have hM := blockNormMatrix_posDef S.H_posDef
  have h0 := interfaceD4Bilin_eq_zero_of_constraints S a₁ a₂
    (row_dotProduct_sbpProj_eq_zero hM hL (wt t) 0) (row_dotProduct_sbpProj_eq_zero hM hL (wt t) 1)
    (row_dotProduct_sbpProj_eq_zero hM hL (w t) 2) (row_dotProduct_sbpProj_eq_zero hM hL (w t) 3)
  rw [← dualProj_def] at h0; simp only [interfaceD4Bilin] at h0; rw [dualOuterWork_def] at houter
  refine (dualProj_interface_energy_hasDerivAt S a₁ a₂ b₁ b₂ hL hw hwt hode).congr_deriv ?_
  linear_combination (-2) * h0 - 2 * houter

/-- $(B \otimes H)$-self-adjointness and negative semidefiniteness of `dualProjSystemMat` on vectors
whose projected images satisfy `dualOuterWork = 0`. -/
theorem dualProjSystemMat_isSelfAdjoint_negSemidef {m : ℕ} (S : FourthDerivSbpOp m)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (dualInterfaceConstraintMat S a₁ a₂)ᵀ *ᵥ y)) :
    (∀ u v : Fin m ⊕ Fin m → ℝ,
      dualOuterWork S a₁ a₂ (dualProj S a₁ a₂ *ᵥ u) (dualProj S a₁ a₂ *ᵥ v) = 0 →
      dualOuterWork S a₁ a₂ (dualProj S a₁ a₂ *ᵥ v) (dualProj S a₁ a₂ *ᵥ u) = 0 →
      hInner (dualMassNormMat b₁ b₂ S.H) u (dualProjSystemMat S a₁ a₂ b₁ b₂ *ᵥ v) =
        hInner (dualMassNormMat b₁ b₂ S.H) (dualProjSystemMat S a₁ a₂ b₁ b₂ *ᵥ u) v) ∧
    (∀ v : Fin m ⊕ Fin m → ℝ,
      dualOuterWork S a₁ a₂ (dualProj S a₁ a₂ *ᵥ v) (dualProj S a₁ a₂ *ᵥ v) = 0 →
      hInner (dualMassNormMat b₁ b₂ S.H) v (dualProjSystemMat S a₁ a₂ b₁ b₂ *ᵥ v) ≤ 0) := by
  have hM := blockNormMatrix_posDef S.H_posDef
  refine projSystem_subspace_symm_nonpos S ha₁ ha₂ (dualProj S a₁ a₂)
    (dualProjSystemMat S a₁ a₂ b₁ b₂) fun u v ↦ ?_
  rw [dualProjSystemMat_def, dualProj_def, hInner_proj_diffMat S a₁ a₂ b₁ b₂ hb₁ hb₂ _ hL]
  have h0 := interfaceD4Bilin_eq_zero_of_constraints S a₁ a₂
    (row_dotProduct_sbpProj_eq_zero hM hL u 0) (row_dotProduct_sbpProj_eq_zero hM hL u 1)
    (row_dotProduct_sbpProj_eq_zero hM hL v 2) (row_dotProduct_sbpProj_eq_zero hM hL v 3)
  rw [h0, sub_zero]

/-- Periodic two-interface projection operator. -/
noncomputable def dualRingProj {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  sbpProj (blockNormMatrix S.H) (dualRingInterfaceConstraintMat S a₁ a₂)
theorem dualRingProj_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualRingProj S a₁ a₂ = sbpProj (blockNormMatrix S.H) (dualRingInterfaceConstraintMat S a₁ a₂) :=
  rfl

/-- Periodic two-interface SBP-P system matrix. -/
noncomputable def dualRingProjSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (dualMassMat b₁ b₂ m)⁻¹ *
    (-(dualRingProj S a₁ a₂ * dualDiffMat a₁ a₂ S.D4 * dualRingProj S a₁ a₂))
theorem dualRingProjSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ) :
    dualRingProjSystemMat S a₁ a₂ b₁ b₂ = (dualMassMat b₁ b₂ m)⁻¹ *
      (-(dualRingProj S a₁ a₂ * dualDiffMat a₁ a₂ S.D4 * dualRingProj S a₁ a₂)) := rfl

/-- Unconditional $(B \otimes H)$-self-adjointness and negative semidefiniteness of
`dualRingProjSystemMat` (valid even when $b_1 \ne b_2$). -/
theorem dualRingProjSystemMat_isSelfAdjoint_negSemidef {m : ℕ} (S : FourthDerivSbpOp m)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hL : Function.Injective (fun y : Fin 4 ⊕ Fin 4 → ℝ ↦
      (dualRingInterfaceConstraintMat S a₁ a₂)ᵀ *ᵥ y)) :
    (dualMassNormMat b₁ b₂ S.H * dualRingProjSystemMat S a₁ a₂ b₁ b₂).IsSymm ∧
      (-(dualMassNormMat b₁ b₂ S.H * dualRingProjSystemMat S a₁ a₂ b₁ b₂)).PosSemidef := by
  refine projSystem_isSelfAdjoint_negSemidef S ha₁ ha₂ (dualRingProj S a₁ a₂)
    (dualRingProjSystemMat S a₁ a₂ b₁ b₂) fun u v ↦ ?_
  rw [dualRingProjSystemMat_def, dualRingProj_def,
    hInner_proj_diffMat S a₁ a₂ b₁ b₂ hb₁.ne' hb₂.ne' _ hL]
  have hr : ∀ x i,
      dotProduct (dualInterfaceConstraintMat S a₁ a₂ i) (dualRingProj S a₁ a₂ *ᵥ x) = 0 ∧
      dotProduct (dualInterfaceConstraintMat S a₂ a₁ i)
        ((dualRingProj S a₁ a₂ *ᵥ x) ∘ Equiv.sumComm (Fin m) (Fin m)) = 0 :=
    fun x i ↦ ring_row_dotProduct_zero S _ _ hL x i
  have hZ1 := interfaceD4Bilin_eq_zero_of_constraints S a₁ a₂
    (hr u 0).1 (hr u 1).1 (hr v 2).1 (hr v 3).1
  have hZ2 := interfaceD4Bilin_eq_zero_of_constraints S a₂ a₁
    (hr u 0).2 (hr u 1).2 (hr v 2).2 (hr v 3).2
  simp only [interfaceD4Bilin, Function.comp_def, Equiv.sumComm_apply, Sum.swap_inl,
    Sum.swap_inr] at hZ2
  have hZ2' :
      dualOuterWork S a₁ a₂ (dualRingProj S a₁ a₂ *ᵥ u) (dualRingProj S a₁ a₂ *ᵥ v) = 0 := by
    rw [dualOuterWork_def, add_comm]; exact hZ2
  rw [← dualRingProj_def, hZ1, hZ2']; ring

end InterfaceProjection

/-! ### Hybrid Interface SBP-SAT-P Formulation and Stability -/

section InterfaceHybrid

/-- Hybrid $\bar{H}$-orthogonal projection onto the two-condition interface subspace. -/
noncomputable def dualHybridProj {m : ℕ} (S : FourthDerivSbpOp m) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  sbpProj (blockNormMatrix S.H) (dualHybridConstraintMat S)
theorem dualHybridProj_def {m : ℕ} (S : FourthDerivSbpOp m) :
    dualHybridProj S = sbpProj (blockNormMatrix S.H) (dualHybridConstraintMat S) := rfl

/-- First projected SAT operator $SAT_1 = P \cdot SAT_3 \cdot P$ for the hybrid scheme. -/
noncomputable def dualHybridSat1 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  dualHybridProj S * dualSat3 S a₁ a₂ * dualHybridProj S
theorem dualHybridSat1_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualHybridSat1 S a₁ a₂ = dualHybridProj S * dualSat3 S a₁ a₂ * dualHybridProj S := rfl

/-- Second projected SAT operator $SAT_2 = P \cdot SAT_4 \cdot P$ for the hybrid scheme. -/
noncomputable def dualHybridSat2 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  dualHybridProj S * dualSat4 S a₁ a₂ * dualHybridProj S
theorem dualHybridSat2_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualHybridSat2 S a₁ a₂ = dualHybridProj S * dualSat4 S a₁ a₂ * dualHybridProj S := rfl

/-- Single-interface hybrid SBP-SAT-P ODE system matrix. -/
noncomputable def dualHybridSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (dualMassMat b₁ b₂ m)⁻¹ * (-(dualHybridProj S * dualDiffMat a₁ a₂ S.D4 * dualHybridProj S) +
    dualHybridSat1 S a₁ a₂ + dualHybridSat2 S a₁ a₂)
theorem dualHybridSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ) :
    dualHybridSystemMat S a₁ a₂ b₁ b₂ = (dualMassMat b₁ b₂ m)⁻¹ *
      (-(dualHybridProj S * dualDiffMat a₁ a₂ S.D4 * dualHybridProj S) +
        dualHybridSat1 S a₁ a₂ + dualHybridSat2 S a₁ a₂) := rfl

private noncomputable def hybridInterfaceBilin {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) : ℝ :=
  (a₁ / 2) * (dotProduct (boundaryLeftVec m) (u ∘ Sum.inr) -
        dotProduct (boundaryRightVec m) (u ∘ Sum.inl)) * dotProduct S.d3R (v ∘ Sum.inl) +
    (a₁ / 2) * (dotProduct S.d1L (u ∘ Sum.inr) + dotProduct S.d1R (u ∘ Sum.inl)) *
      dotProduct S.d2R (v ∘ Sum.inl) -
    (a₂ / 2) * (dotProduct (boundaryLeftVec m) (u ∘ Sum.inr) -
        dotProduct (boundaryRightVec m) (u ∘ Sum.inl)) * dotProduct S.d3L (v ∘ Sum.inr) -
    (a₂ / 2) * (dotProduct S.d1L (u ∘ Sum.inr) + dotProduct S.d1R (u ∘ Sum.inl)) *
      dotProduct S.d2L (v ∘ Sum.inr)

private lemma hybrid_interface_bilinear {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u ((dualSat3 S a₁ a₂ + dualSat4 S a₁ a₂) *ᵥ v) -
        interfaceD4Bilin S a₁ a₂ u v = hybridInterfaceBilin S a₁ a₂ u v := by
  rw [Matrix.add_mulVec, hInner_add_right, hInner_dualSat3, hInner_dualSat4]
  simp only [interfaceD4Bilin, hybridInterfaceBilin]; ring

private lemma hybridInterfaceBilin_eq_zero {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    {u v : Fin m ⊕ Fin m → ℝ}
    (hu0 : dotProduct (dualHybridConstraintMat S 0) u = 0)
    (hu1 : dotProduct (dualHybridConstraintMat S 1) u = 0) :
    hybridInterfaceBilin S a₁ a₂ u v = 0 := by
  have he : dotProduct (boundaryLeftVec m) (u ∘ Sum.inr) -
      dotProduct (boundaryRightVec m) (u ∘ Sum.inl) = 0 := by
    change dotProduct (Sum.elim (boundaryRightVec m) (-boundaryLeftVec m)) u = 0 at hu0
    rw [dotProduct_sumElim, neg_dotProduct] at hu0; linarith
  have hd1 : dotProduct S.d1L (u ∘ Sum.inr) + dotProduct S.d1R (u ∘ Sum.inl) = 0 := by
    change dotProduct (Sum.elim S.d1R S.d1L) u = 0 at hu1; rw [dotProduct_sumElim] at hu1; linarith
  simp only [hybridInterfaceBilin, he, hd1, mul_zero, zero_mul, add_zero, sub_zero]

private lemma hybrid_inner_expand {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    (hL : Function.Injective (fun y : Fin 2 → ℝ ↦ (dualHybridConstraintMat S)ᵀ *ᵥ y))
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix S.H) u
        ((-(dualHybridProj S * dualDiffMat a₁ a₂ S.D4 * dualHybridProj S) +
          dualHybridSat1 S a₁ a₂ + dualHybridSat2 S a₁ a₂) *ᵥ v) =
      -(a₁ * dotProduct ((dualHybridProj S *ᵥ u) ∘ Sum.inl)
          (S.N *ᵥ ((dualHybridProj S *ᵥ v) ∘ Sum.inl)) +
        a₂ * dotProduct ((dualHybridProj S *ᵥ u) ∘ Sum.inr)
          (S.N *ᵥ ((dualHybridProj S *ᵥ v) ∘ Sum.inr))) +
        hybridInterfaceBilin S a₁ a₂ (dualHybridProj S *ᵥ u) (dualHybridProj S *ᵥ v) -
        dualOuterWork S a₁ a₂ (dualHybridProj S *ᵥ u) (dualHybridProj S *ᵥ v) := by
  have hM := blockNormMatrix_posDef S.H_posDef
  have hsat : hInner (blockNormMatrix S.H) u
      ((-(dualHybridProj S * dualDiffMat a₁ a₂ S.D4 * dualHybridProj S) +
        dualHybridSat1 S a₁ a₂ + dualHybridSat2 S a₁ a₂) *ᵥ v) =
      hInner (blockNormMatrix S.H) (dualHybridProj S *ᵥ u)
          (-dualDiffMat a₁ a₂ S.D4 *ᵥ (dualHybridProj S *ᵥ v)) +
        hInner (blockNormMatrix S.H) (dualHybridProj S *ᵥ u)
          ((dualSat3 S a₁ a₂ + dualSat4 S a₁ a₂) *ᵥ (dualHybridProj S *ᵥ v)) := by
    simp only [Matrix.add_mulVec, hInner_add_right, dualHybridSat1_def, dualHybridSat2_def,
      Matrix.neg_mulVec, hInner_neg_right, ← Matrix.mulVec_mulVec]
    rw [dualHybridProj_def, ← hInner_sbpProj_left hM hL, ← hInner_sbpProj_left hM hL,
      ← hInner_sbpProj_left hM hL, ← dualHybridProj_def]; ring
  rw [hsat, diffMat_bilinear]
  have hhyb := hybrid_interface_bilinear S a₁ a₂ (dualHybridProj S *ᵥ u) (dualHybridProj S *ᵥ v)
  linarith

/-- Exact time derivative of `dualProjEnergy` for the single-interface hybrid SBP-SAT-P system
before substituting $L \tilde{w} = 0$, together with outer boundary terms. -/
theorem dualHybrid_interface_energy_hasDerivAt {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ)
    (hL : Function.Injective (fun y : Fin 2 → ℝ ↦ (dualHybridConstraintMat S)ᵀ *ᵥ y))
    {w wt : ℝ → Fin m ⊕ Fin m → ℝ} {wtt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt t i) t)
    (hwt : ∀ i, HasDerivAt (fun s ↦ wt s i) (wtt i) t)
    (hode : dualMassMat b₁ b₂ m *ᵥ wtt =
      (-(dualHybridProj S * dualDiffMat a₁ a₂ S.D4 * dualHybridProj S) +
        dualHybridSat1 S a₁ a₂ + dualHybridSat2 S a₁ a₂) *ᵥ w t) :
    let P := dualHybridProj S
    let wtilde := P *ᵥ w t
    let wt_tilde := P *ᵥ wt t
    HasDerivAt (fun s ↦ dualProjEnergy S a₁ a₂ b₁ b₂ P (w s) (wt s))
      (a₁ * (dotProduct (boundaryLeftVec m) (wt_tilde ∘ Sum.inr) -
            dotProduct (boundaryRightVec m) (wt_tilde ∘ Sum.inl)) *
          dotProduct S.d3R (wtilde ∘ Sum.inl) +
        a₁ * (dotProduct S.d1L (wt_tilde ∘ Sum.inr) + dotProduct S.d1R (wt_tilde ∘ Sum.inl)) *
          dotProduct S.d2R (wtilde ∘ Sum.inl) -
        a₂ * (dotProduct (boundaryLeftVec m) (wt_tilde ∘ Sum.inr) -
            dotProduct (boundaryRightVec m) (wt_tilde ∘ Sum.inl)) *
          dotProduct S.d3L (wtilde ∘ Sum.inr) -
        a₂ * (dotProduct S.d1L (wt_tilde ∘ Sum.inr) + dotProduct S.d1R (wt_tilde ∘ Sum.inl)) *
          dotProduct S.d2L (wtilde ∘ Sum.inr) -
        2 * a₁ * (dotProduct (boundaryLeftVec m) (wt_tilde ∘ Sum.inl) *
            dotProduct S.d3L (wtilde ∘ Sum.inl) +
          dotProduct S.d1L (wt_tilde ∘ Sum.inl) * dotProduct S.d2L (wtilde ∘ Sum.inl)) -
        2 * a₂ * (dotProduct (boundaryRightVec m) (wt_tilde ∘ Sum.inr) *
            dotProduct S.d3R (wtilde ∘ Sum.inr) -
          dotProduct S.d1R (wt_tilde ∘ Sum.inr) * dotProduct S.d2R (wtilde ∘ Sum.inr))) t := by
  have hder := hasDerivAt_dualProjEnergy_rhs S a₁ a₂ b₁ b₂ (dualHybridProj S) hw hwt
  rw [hode, hybrid_inner_expand S a₁ a₂ hL] at hder
  refine hder.congr_deriv ?_; simp only [hybridInterfaceBilin, dualOuterWork_def]; ring

/-- Energy conservation $\frac{d}{dt} E = 0$ for the single-interface hybrid SBP-SAT-P system. -/
theorem dualHybrid_energy_hasDerivAt_zero {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ)
    (hL : Function.Injective (fun y : Fin 2 → ℝ ↦ (dualHybridConstraintMat S)ᵀ *ᵥ y))
    {w wt : ℝ → Fin m ⊕ Fin m → ℝ} {wtt : Fin m ⊕ Fin m → ℝ} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (wt t i) t)
    (hwt : ∀ i, HasDerivAt (fun s ↦ wt s i) (wtt i) t)
    (hode : dualMassMat b₁ b₂ m *ᵥ wtt =
      (-(dualHybridProj S * dualDiffMat a₁ a₂ S.D4 * dualHybridProj S) +
        dualHybridSat1 S a₁ a₂ + dualHybridSat2 S a₁ a₂) *ᵥ w t)
    (houter : dualOuterWork S a₁ a₂ (dualHybridProj S *ᵥ wt t) (dualHybridProj S *ᵥ w t) = 0) :
    HasDerivAt (fun s ↦ dualProjEnergy S a₁ a₂ b₁ b₂ (dualHybridProj S) (w s) (wt s)) 0 t := by
  have hM := blockNormMatrix_posDef S.H_posDef
  have h0 := hybridInterfaceBilin_eq_zero S a₁ a₂ (v := dualHybridProj S *ᵥ w t)
    (row_dotProduct_sbpProj_eq_zero hM hL (wt t) 0) (row_dotProduct_sbpProj_eq_zero hM hL (wt t) 1)
  rw [← dualHybridProj_def] at h0; simp only [hybridInterfaceBilin] at h0
  rw [dualOuterWork_def] at houter
  refine (dualHybrid_interface_energy_hasDerivAt S a₁ a₂ b₁ b₂ hL hw hwt hode).congr_deriv ?_
  linear_combination 2 * h0 - 2 * houter

/-- $(B \otimes H)$-self-adjointness and negative semidefiniteness of `dualHybridSystemMat` on
vectors whose projected images satisfy `dualOuterWork = 0`. -/
theorem dualHybridSystemMat_isSelfAdjoint_negSemidef {m : ℕ} (S : FourthDerivSbpOp m)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hL : Function.Injective (fun y : Fin 2 → ℝ ↦ (dualHybridConstraintMat S)ᵀ *ᵥ y)) :
    (∀ u v : Fin m ⊕ Fin m → ℝ,
      dualOuterWork S a₁ a₂ (dualHybridProj S *ᵥ u) (dualHybridProj S *ᵥ v) = 0 →
      dualOuterWork S a₁ a₂ (dualHybridProj S *ᵥ v) (dualHybridProj S *ᵥ u) = 0 →
      hInner (dualMassNormMat b₁ b₂ S.H) u (dualHybridSystemMat S a₁ a₂ b₁ b₂ *ᵥ v) =
        hInner (dualMassNormMat b₁ b₂ S.H) (dualHybridSystemMat S a₁ a₂ b₁ b₂ *ᵥ u) v) ∧
    (∀ v : Fin m ⊕ Fin m → ℝ,
      dualOuterWork S a₁ a₂ (dualHybridProj S *ᵥ v) (dualHybridProj S *ᵥ v) = 0 →
      hInner (dualMassNormMat b₁ b₂ S.H) v (dualHybridSystemMat S a₁ a₂ b₁ b₂ *ᵥ v) ≤ 0) := by
  have hM := blockNormMatrix_posDef S.H_posDef
  refine projSystem_subspace_symm_nonpos S ha₁ ha₂ (dualHybridProj S)
    (dualHybridSystemMat S a₁ a₂ b₁ b₂) fun u v ↦ ?_
  rw [hInner_def, Matrix.mulVec_mulVec, dualHybridSystemMat_def,
    dualMassNormMat_mul_inv_dualMassMat hb₁ hb₂, ← hInner_blockNormMatrix_mulVec,
    hybrid_inner_expand S a₁ a₂ hL]
  have h0 := hybridInterfaceBilin_eq_zero S a₁ a₂ (v := dualHybridProj S *ᵥ v)
    (row_dotProduct_sbpProj_eq_zero hM hL u 0) (row_dotProduct_sbpProj_eq_zero hM hL u 1)
  rw [← dualHybridProj_def] at h0; rw [h0, add_zero]

/-- Periodic two-interface hybrid projection operator. -/
noncomputable def dualRingHybridProj {m : ℕ} (S : FourthDerivSbpOp m) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  sbpProj (blockNormMatrix S.H) (dualRingHybridConstraintMat S)
theorem dualRingHybridProj_def {m : ℕ} (S : FourthDerivSbpOp m) :
    dualRingHybridProj S = sbpProj (blockNormMatrix S.H) (dualRingHybridConstraintMat S) := rfl

/-- First periodic two-interface hybrid SAT operator coupling $(d_1, d_2)$ traces. -/
noncomputable def dualRingHybridSat1 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  dualRingHybridProj S * (dualSat3 S a₁ a₂ + (dualSat3 S a₂ a₁).submatrix
    (Equiv.sumComm (Fin m) (Fin m)) (Equiv.sumComm (Fin m) (Fin m))) * dualRingHybridProj S
theorem dualRingHybridSat1_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualRingHybridSat1 S a₁ a₂ = dualRingHybridProj S * (dualSat3 S a₁ a₂ +
      (dualSat3 S a₂ a₁).submatrix (Equiv.sumComm (Fin m) (Fin m))
        (Equiv.sumComm (Fin m) (Fin m))) * dualRingHybridProj S := rfl

/-- Second periodic two-interface hybrid SAT operator coupling $(e, d_3)$ traces. -/
noncomputable def dualRingHybridSat2 {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  dualRingHybridProj S * (dualSat4 S a₁ a₂ + (dualSat4 S a₂ a₁).submatrix
    (Equiv.sumComm (Fin m) (Fin m)) (Equiv.sumComm (Fin m) (Fin m))) * dualRingHybridProj S
theorem dualRingHybridSat2_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ) :
    dualRingHybridSat2 S a₁ a₂ = dualRingHybridProj S * (dualSat4 S a₁ a₂ +
      (dualSat4 S a₂ a₁).submatrix (Equiv.sumComm (Fin m) (Fin m))
        (Equiv.sumComm (Fin m) (Fin m))) * dualRingHybridProj S := rfl

/-- Periodic two-interface hybrid SBP-SAT-P system matrix. -/
noncomputable def dualRingHybridSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (dualMassMat b₁ b₂ m)⁻¹ * (-(dualRingHybridProj S * dualDiffMat a₁ a₂ S.D4 *
    dualRingHybridProj S) + dualRingHybridSat1 S a₁ a₂ + dualRingHybridSat2 S a₁ a₂)
theorem dualRingHybridSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ b₁ b₂ : ℝ) :
    dualRingHybridSystemMat S a₁ a₂ b₁ b₂ = (dualMassMat b₁ b₂ m)⁻¹ *
      (-(dualRingHybridProj S * dualDiffMat a₁ a₂ S.D4 * dualRingHybridProj S) +
        dualRingHybridSat1 S a₁ a₂ + dualRingHybridSat2 S a₁ a₂) := rfl

/-- Unconditional $(B \otimes H)$-self-adjointness and negative semidefiniteness of
`dualRingHybridSystemMat` (valid even when $b_1 \ne b_2$). -/
theorem dualRingHybridSystemMat_isSelfAdjoint_negSemidef {m : ℕ} (S : FourthDerivSbpOp m)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hL : Function.Injective (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦
      (dualRingHybridConstraintMat S)ᵀ *ᵥ y)) :
    (dualMassNormMat b₁ b₂ S.H * dualRingHybridSystemMat S a₁ a₂ b₁ b₂).IsSymm ∧
      (-(dualMassNormMat b₁ b₂ S.H * dualRingHybridSystemMat S a₁ a₂ b₁ b₂)).PosSemidef := by
  have hM := blockNormMatrix_posDef S.H_posDef
  refine projSystem_isSelfAdjoint_negSemidef S ha₁ ha₂ (dualRingHybridProj S)
    (dualRingHybridSystemMat S a₁ a₂ b₁ b₂) fun u v ↦ ?_
  rw [hInner_def, Matrix.mulVec_mulVec, dualRingHybridSystemMat_def,
    dualMassNormMat_mul_inv_dualMassMat hb₁.ne' hb₂.ne', ← hInner_blockNormMatrix_mulVec]
  have hr : ∀ i : Fin 2, dotProduct (dualHybridConstraintMat S i) (dualRingHybridProj S *ᵥ u) = 0 ∧
      dotProduct (dualHybridConstraintMat S i)
        ((dualRingHybridProj S *ᵥ u) ∘ Equiv.sumComm (Fin m) (Fin m)) = 0 :=
    fun i ↦ ring_row_dotProduct_zero S _ _ hL u i
  have hhyb1 := hybrid_interface_bilinear S a₁ a₂ (dualRingHybridProj S *ᵥ u)
    (dualRingHybridProj S *ᵥ v)
  have hhyb2 := hybrid_interface_bilinear S a₂ a₁
    ((dualRingHybridProj S *ᵥ u) ∘ Equiv.sumComm (Fin m) (Fin m))
    ((dualRingHybridProj S *ᵥ v) ∘ Equiv.sumComm (Fin m) (Fin m))
  rw [hybridInterfaceBilin_eq_zero S a₁ a₂ (hr 0).1 (hr 1).1] at hhyb1
  rw [hybridInterfaceBilin_eq_zero S a₂ a₁ (hr 0).2 (hr 1).2] at hhyb2
  have hsat2 : hInner (blockNormMatrix S.H)
      ((dualRingHybridProj S *ᵥ u) ∘ Equiv.sumComm (Fin m) (Fin m))
      ((dualSat3 S a₂ a₁ + dualSat4 S a₂ a₁) *ᵥ
        ((dualRingHybridProj S *ᵥ v) ∘ Equiv.sumComm (Fin m) (Fin m))) =
      dualOuterWork S a₁ a₂ (dualRingHybridProj S *ᵥ u) (dualRingHybridProj S *ᵥ v) := by
    simp only [interfaceD4Bilin, dualOuterWork_def, Function.comp_def, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr] at hhyb2 ⊢; linarith
  have hdecomp : hInner (blockNormMatrix S.H) u
      ((-(dualRingHybridProj S * dualDiffMat a₁ a₂ S.D4 * dualRingHybridProj S) +
        dualRingHybridSat1 S a₁ a₂ + dualRingHybridSat2 S a₁ a₂) *ᵥ v) =
      hInner (blockNormMatrix S.H) (dualRingHybridProj S *ᵥ u)
          (-dualDiffMat a₁ a₂ S.D4 *ᵥ (dualRingHybridProj S *ᵥ v)) +
        hInner (blockNormMatrix S.H) (dualRingHybridProj S *ᵥ u)
          ((dualSat3 S a₁ a₂ + dualSat4 S a₁ a₂) *ᵥ (dualRingHybridProj S *ᵥ v)) +
        hInner (blockNormMatrix S.H) ((dualRingHybridProj S *ᵥ u) ∘ Equiv.sumComm (Fin m) (Fin m))
          ((dualSat3 S a₂ a₁ + dualSat4 S a₂ a₁) *ᵥ
            ((dualRingHybridProj S *ᵥ v) ∘ Equiv.sumComm (Fin m) (Fin m))) := by
    simp only [Matrix.add_mulVec, hInner_add_right, dualRingHybridSat1_def, dualRingHybridSat2_def,
      Matrix.neg_mulVec, hInner_neg_right, ← Matrix.mulVec_mulVec]
    rw [dualRingHybridProj_def, ← hInner_sbpProj_left hM hL, ← hInner_sbpProj_left hM hL,
      ← hInner_sbpProj_left hM hL, ← dualRingHybridProj_def]
    simp only [hInner_add_right, hInner_blockNormMatrix_submatrix_swap]; ring
  rw [hdecomp, diffMat_bilinear]; linarith

end InterfaceHybrid

end Papers.arxiv_2210_13131
