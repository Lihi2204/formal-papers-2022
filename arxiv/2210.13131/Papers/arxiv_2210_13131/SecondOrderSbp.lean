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

public import Papers.arxiv_2210_13131.HomogeneousSbp
public import Papers.arxiv_2210_13131.MultiblockProj
public import Papers.arxiv_2210_13131.MultiblockSat
public import Papers.arxiv_2210_13131.TimeIntegration

import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# End-to-End Spectral/CFL Stability and Concrete Second-Order SBP Instantiation

Connects the spatial summation-by-parts (SBP) discretizations of the homogeneous and piecewise
homogeneous Euler--Bernoulli dynamic beam equation to the spectral and fourth-order explicit
time-stepping CFL stability theory, establishes a unified boundary-stencil linear-independence
criterion for all projection constraint matrices, and constructs an explicit narrow-diagonal
second-order `FourthDerivSbpOp` satisfying all structural, consistency, splitting, rank, and
non-degenerate spectral-radius hypotheses simultaneously.

## Main declarations

- **Boundary-stencil linear independence and full-rank projection constraints**:
  `boundaryStencilFamily`, `HasIndepBoundaryStencils`, `HasIndepBoundaryStencils.clampedLeft_inj`,
  `HasIndepBoundaryStencils.clamped_inj`, `HasIndepBoundaryStencils.freeLeft_inj`,
  `HasIndepBoundaryStencils.free_inj`, `HasIndepBoundaryStencils.dualHybrid_inj`,
  `HasIndepBoundaryStencils.dualInterface_inj`, `HasIndepBoundaryStencils.dualRingHybrid_inj`,
  `HasIndepBoundaryStencils.dualRingInterface_inj`.
- **End-to-end spectral and fourth-order CFL stability theorems**:
  `charpoly_roots_real_nonpos_of_posDef_mul`, `HasRealNonposSpectrumAndCfl`,
  `clampedSatSystemMat_spectral_and_cfl`, `clampedProjSystemMat_spectral_and_cfl`,
  `freeSatSystemMat_spectral_and_cfl`, `freeProjSystemMat_spectral_and_cfl`,
  `dualIbvpFreeSatSystemMat_spectral_and_cfl`, `dualRingSatSystemMat_spectral_and_cfl`,
  `dualRingProjSystemMat_spectral_and_cfl`, `dualRingHybridSystemMat_spectral_and_cfl`.
- **Concrete second-order narrow-diagonal SBP operator and joint non-vacuity**:
  `secondDiffVec`, `secondOrderNormWeight`, `secondOrderH`, `secondOrderN`,
  `secondOrderD1L`, `secondOrderD1R`, `secondOrderD2L`, `secondOrderD2R`,
  `secondOrderD3L`, `secondOrderD3R`, `secondOrderSbpOp`,
  `secondOrderSbpOp_D4_interior`, `secondOrderSbpOp_D4_quartic_interior`,
  `secondOrderSbpOp_D4_quadratic_eq_zero`, `secondOrderSbpOp_hasSbpSplit`,
  `secondOrderSbpOp_hasIndepBoundaryStencils`, `secondOrderSbpOp_spectralRadius_pos`.

## Source correspondence

Formalizes the cross-section bridge from Sections 4--5 to Section 6 (`arXiv:2210.13131v1`,
`report.tex`, lines 170, 182, 633--657) together with concrete
second-order diagonal-norm fourth-derivative SBP operator instantiation and half-$N$ parameter
bounds (`report.tex`, lines 106--120, 719--724, 774--777). Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_13131

open scoped Matrix

/-! ### Boundary-Stencil Linear Independence Criterion -/

section BoundaryStencilIndependence

/-- Eight-element family of left and right boundary evaluation and normal-derivative stencils
`![e_l, d_{1;l}, d_{2;l}, d_{3;l}, e_r, d_{1;r}, d_{2;r}, d_{3;r}]` of `S`. -/
def boundaryStencilFamily {m : ℕ} (S : FourthDerivSbpOp m) : Fin 8 → Fin m → ℝ :=
  ![boundaryLeftVec m, S.d1L, S.d2L, S.d3L, boundaryRightVec m, S.d1R, S.d2R, S.d3R]

theorem boundaryStencilFamily_def {m : ℕ} (S : FourthDerivSbpOp m) :
    boundaryStencilFamily S =
      ![boundaryLeftVec m, S.d1L, S.d2L, S.d3L, boundaryRightVec m, S.d1R, S.d2R, S.d3R] := by
  rfl

@[simp]
theorem boundaryStencilFamily_apply {m : ℕ} (S : FourthDerivSbpOp m) (k : Fin 8) :
    boundaryStencilFamily S k =
      ![boundaryLeftVec m, S.d1L, S.d2L, S.d3L, boundaryRightVec m, S.d1R, S.d2R, S.d3R] k := by
  rfl

/-- Linear independence of the eight boundary stencils
`[e_l, d_{1;l}, d_{2;l}, d_{3;l}, e_r, d_{1;r}, d_{2;r}, d_{3;r}]` in `Fin m → ℝ`. -/
def HasIndepBoundaryStencils {m : ℕ} (S : FourthDerivSbpOp m) : Prop :=
  LinearIndependent ℝ (boundaryStencilFamily S)

theorem hasIndepBoundaryStencils_def {m : ℕ} (S : FourthDerivSbpOp m) :
    HasIndepBoundaryStencils S = LinearIndependent ℝ (boundaryStencilFamily S) := by
  rfl

@[simp]
theorem hasIndepBoundaryStencils_iff {m : ℕ} (S : FourthDerivSbpOp m) :
    HasIndepBoundaryStencils S ↔ LinearIndependent ℝ (boundaryStencilFamily S) := Iff.rfl

private lemma injective_transpose_mulVec_of_eq_zero {κ ι : Type*} [Fintype κ]
    (L : Matrix κ ι ℝ) (h0 : ∀ y : κ → ℝ, Lᵀ *ᵥ y = 0 → y = 0) :
    Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y) := by
  intro y₁ y₂ h
  dsimp only at h
  have hsub : Lᵀ *ᵥ (y₁ - y₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp (h0 (y₁ - y₂) hsub)

private lemma hasIndepBoundaryStencils_eq_zero {m : ℕ} {S : FourthDerivSbpOp m}
    (hS : HasIndepBoundaryStencils S) (g : Fin 8 → ℝ)
    (hg : ∀ j : Fin m,
      g 0 * boundaryLeftVec m j + g 1 * S.d1L j + g 2 * S.d2L j + g 3 * S.d3L j +
        g 4 * boundaryRightVec m j + g 5 * S.d1R j + g 6 * S.d2R j + g 7 * S.d3R j = 0) :
    ∀ k : Fin 8, g k = 0 := by
  refine Fintype.linearIndependent_iff.mp hS g ?_
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_eight]
  exact hg j

namespace HasIndepBoundaryStencils

/-- Full row rank of `clampedLeftConstraintMat S` under `HasIndepBoundaryStencils S`. -/
theorem clampedLeft_inj {m : ℕ} {S : FourthDerivSbpOp m} (hS : HasIndepBoundaryStencils S) :
    Function.Injective (fun y : Fin 2 → ℝ ↦ (clampedLeftConstraintMat S)ᵀ *ᵥ y) := by
  refine injective_transpose_mulVec_of_eq_zero _ fun y hy ↦ ?_
  have h0 := hasIndepBoundaryStencils_eq_zero hS ![y 0, y 1, 0, 0, 0, 0, 0, 0] fun j ↦ by
    have hj := congr_fun hy j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      clampedLeftConstraintMat_apply, Pi.zero_apply] at hj
    dsimp at hj ⊢
    linarith
  ext i; fin_cases i
  · exact h0 0
  · exact h0 1

/-- Full row rank of `clampedConstraintMat S` under `HasIndepBoundaryStencils S`. -/
theorem clamped_inj {m : ℕ} {S : FourthDerivSbpOp m} (hS : HasIndepBoundaryStencils S) :
    Function.Injective (fun y : Fin 4 → ℝ ↦ (clampedConstraintMat S)ᵀ *ᵥ y) := by
  refine injective_transpose_mulVec_of_eq_zero _ fun y hy ↦ ?_
  have h0 := hasIndepBoundaryStencils_eq_zero hS ![y 0, y 1, 0, 0, y 2, y 3, 0, 0] fun j ↦ by
    have hj := congr_fun hy j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four,
      clampedConstraintMat_apply, Pi.zero_apply] at hj
    dsimp at hj ⊢
    rw [boundaryRightVec_apply] at hj
    linarith
  ext i; fin_cases i
  exacts [h0 0, h0 1, h0 4, h0 5]

/-- Full row rank of `freeLeftConstraintMat S` under `HasIndepBoundaryStencils S`. -/
theorem freeLeft_inj {m : ℕ} {S : FourthDerivSbpOp m} (hS : HasIndepBoundaryStencils S) :
    Function.Injective (fun y : Fin 2 → ℝ ↦ (freeLeftConstraintMat S)ᵀ *ᵥ y) := by
  refine injective_transpose_mulVec_of_eq_zero _ fun y hy ↦ ?_
  have h0 := hasIndepBoundaryStencils_eq_zero hS ![0, 0, y 0, y 1, 0, 0, 0, 0] fun j ↦ by
    have hj := congr_fun hy j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      freeLeftConstraintMat_apply, Pi.zero_apply] at hj
    dsimp at hj ⊢; linarith
  ext i; fin_cases i
  exacts [h0 2, h0 3]

/-- Full row rank of `freeConstraintMat S` under `HasIndepBoundaryStencils S`. -/
theorem free_inj {m : ℕ} {S : FourthDerivSbpOp m} (hS : HasIndepBoundaryStencils S) :
    Function.Injective (fun y : Fin 4 → ℝ ↦ (freeConstraintMat S)ᵀ *ᵥ y) := by
  refine injective_transpose_mulVec_of_eq_zero _ fun y hy ↦ ?_
  have h0 := hasIndepBoundaryStencils_eq_zero hS ![0, 0, y 0, y 1, 0, 0, y 2, y 3] fun j ↦ by
    have hj := congr_fun hy j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four,
      freeConstraintMat_apply, Pi.zero_apply] at hj
    dsimp at hj ⊢; linarith
  ext i; fin_cases i
  exacts [h0 2, h0 3, h0 6, h0 7]

/-- Full row rank of `dualHybridConstraintMat S` under `HasIndepBoundaryStencils S`. -/
theorem dualHybrid_inj {m : ℕ} {S : FourthDerivSbpOp m} (hS : HasIndepBoundaryStencils S) :
    Function.Injective (fun y : Fin 2 → ℝ ↦ (dualHybridConstraintMat S)ᵀ *ᵥ y) := by
  refine injective_transpose_mulVec_of_eq_zero _ fun y hy ↦ ?_
  have h0 := hasIndepBoundaryStencils_eq_zero hS ![0, 0, 0, 0, y 0, y 1, 0, 0] fun j ↦ by
    have hj := congr_fun hy (Sum.inl j)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      dualHybridConstraintMat_def, Matrix.of_apply, Pi.zero_apply] at hj
    dsimp at hj ⊢; linarith
  ext i; fin_cases i
  exacts [h0 4, h0 5]

/-- Full row rank of `dualInterfaceConstraintMat S a₁ a₂` when `a₁ ≠ 0`. -/
theorem dualInterface_inj {m : ℕ} {S : FourthDerivSbpOp m} (hS : HasIndepBoundaryStencils S)
    {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ : ℝ) :
    Function.Injective (fun y : Fin 4 → ℝ ↦ (dualInterfaceConstraintMat S a₁ a₂)ᵀ *ᵥ y) := by
  refine injective_transpose_mulVec_of_eq_zero _ fun y hy ↦ ?_
  have h0 := hasIndepBoundaryStencils_eq_zero hS
      ![0, 0, 0, 0, y 0, y 1, a₁ * y 2, a₁ * y 3] fun j ↦ by
    have hj := congr_fun hy (Sum.inl j)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four,
      dualInterfaceConstraintMat_def, Matrix.of_apply, Pi.zero_apply] at hj
    dsimp at hj ⊢; linarith
  ext i; fin_cases i
  exacts [h0 4, h0 5, (mul_eq_zero.mp (h0 6)).resolve_left ha₁,
    (mul_eq_zero.mp (h0 7)).resolve_left ha₁]

private lemma sum_elim_mat_inl {α β κ R : Type*} (A : Matrix α κ R) (B : Matrix β κ R)
    (i : α) (j : κ) : (Sum.elim A B : Matrix (α ⊕ β) κ R) (Sum.inl i) j = A i j := by rfl

private lemma sum_elim_mat_inr {α β κ R : Type*} (A : Matrix α κ R) (B : Matrix β κ R)
    (i : β) (j : κ) : (Sum.elim A B : Matrix (α ⊕ β) κ R) (Sum.inr i) j = B i j := by rfl

/-- Full row rank of `dualRingHybridConstraintMat S` under `HasIndepBoundaryStencils S`. -/
theorem dualRingHybrid_inj {m : ℕ} {S : FourthDerivSbpOp m} (hS : HasIndepBoundaryStencils S) :
    Function.Injective (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦ (dualRingHybridConstraintMat S)ᵀ *ᵥ y) := by
  refine injective_transpose_mulVec_of_eq_zero _ fun y hy ↦ ?_
  have h0 := hasIndepBoundaryStencils_eq_zero hS
      ![-y (Sum.inr 0), y (Sum.inr 1), 0, 0, y (Sum.inl 0), y (Sum.inl 1), 0, 0] fun j ↦ by
    have hj := congr_fun hy (Sum.inl j)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Pi.zero_apply] at hj
    simp only [dualRingHybridConstraintMat_def, sum_elim_mat_inl, sum_elim_mat_inr,
      Matrix.submatrix_apply, id_eq, Equiv.sumComm_apply, Sum.swap_inl,
      dualHybridConstraintMat_def, Matrix.of_apply] at hj
    dsimp at hj ⊢; linarith
  ext k; rcases k with i | i <;> fin_cases i
  exacts [h0 4, h0 5, neg_eq_zero.mp (h0 0), h0 1]

/-- Full row rank of `dualRingInterfaceConstraintMat S a₁ a₂` when `a₁ ≠ 0`. -/
theorem dualRingInterface_inj {m : ℕ} {S : FourthDerivSbpOp m} (hS : HasIndepBoundaryStencils S)
    {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ : ℝ) :
    Function.Injective
      (fun y : Fin 4 ⊕ Fin 4 → ℝ ↦ (dualRingInterfaceConstraintMat S a₁ a₂)ᵀ *ᵥ y) := by
  refine injective_transpose_mulVec_of_eq_zero _ fun y hy ↦ ?_
  have h0 := hasIndepBoundaryStencils_eq_zero hS
      ![-y (Sum.inr 0), y (Sum.inr 1), a₁ * y (Sum.inr 2), a₁ * y (Sum.inr 3),
        y (Sum.inl 0), y (Sum.inl 1), a₁ * y (Sum.inl 2), a₁ * y (Sum.inl 3)] fun j ↦ by
    have hj := congr_fun hy (Sum.inl j)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fin.sum_univ_four, Pi.zero_apply] at hj
    simp only [dualRingInterfaceConstraintMat_def, sum_elim_mat_inl, sum_elim_mat_inr,
      Matrix.submatrix_apply, id_eq, Equiv.sumComm_apply, Sum.swap_inl,
      dualInterfaceConstraintMat_def, Matrix.of_apply] at hj
    dsimp at hj ⊢; linarith
  ext k; rcases k with i | i <;> fin_cases i
  exacts [h0 4, h0 5, (mul_eq_zero.mp (h0 6)).resolve_left ha₁,
    (mul_eq_zero.mp (h0 7)).resolve_left ha₁, neg_eq_zero.mp (h0 0), h0 1,
    (mul_eq_zero.mp (h0 2)).resolve_left ha₁, (mul_eq_zero.mp (h0 3)).resolve_left ha₁]

end HasIndepBoundaryStencils

end BoundaryStencilIndependence

/-! ### End-to-End Spectral and Fourth-Order CFL Stability Wiring -/

section EndToEndSpectralAndCfl

/-- For any real matrix $D$ that is symmetric negative-semidefinite with respect to a
positive-definite metric $M$, every complex root of $\det(z I - D) = 0$ is real and nonpositive. -/
theorem charpoly_roots_real_nonpos_of_posDef_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M D : Matrix ι ι ℝ} (hM : M.PosDef) (hSym : (M * D).IsSymm)
    (hNeg : (-(M * D)).PosSemidef) {z : ℂ}
    (hz : (D.map Complex.ofReal).charpoly.IsRoot z) :
    z.im = 0 ∧ z.re ≤ 0 := by
  obtain ⟨P, d, hP, _, hDiag, hd⟩ := exists_congruence_diag_neg_of_posDef_mul hM hSym hNeg
  obtain ⟨him, hre, _⟩ := complex_root_charpoly_real_nonpos_of_posDef_mul hP hDiag hd hz
  exact ⟨him, hre⟩

private lemma posDef_smul_H {m : ℕ} (S : FourthDerivSbpOp m) {b : ℝ} (hb : 0 < b) :
    (b • S.H).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (S.H_isSymm.smul b)) fun x hx ↦ ?_
  simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hb (by simpa only [star_trivial] using S.H_posDef.dotProduct_mulVec_pos hx)

/-- Bundle of real-nonpositive characteristic spectrum and fourth-order time-stepping CFL
stability (both full-range boundedness and unrestricted modal-splitting boundedness) for a
semi-discrete operator `D`. -/
def HasRealNonposSpectrumAndCfl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) : Prop :=
  (∀ z : ℂ, (D.map Complex.ofReal).charpoly.IsRoot z → z.im = 0 ∧ z.re ≤ 0) ∧
    (∀ {k : ℝ}, 0 < k → k ^ 2 * sbpSpectralRadius D < 12 →
      ∀ {f₁ f₂ : ι → ℝ}, f₁ ∈ LinearMap.range D.mulVecLin →
        f₂ ∈ LinearMap.range D.mulVecLin →
        ∃ B : ℝ, ∀ n : ℕ, ‖timeStep4thOrder D k f₁ f₂ n‖ ≤ B) ∧
    (∀ {k : ℝ}, 0 < k → k ^ 2 * sbpSpectralRadius D < 12 →
      ∀ f₁ f₂ : ι → ℝ, ∃ f₁_osc f₁_ker f₂_osc f₂_ker : ι → ℝ, ∃ B : ℝ,
        f₁ = f₁_osc + f₁_ker ∧ f₂ = f₂_osc + f₂_ker ∧
        f₁_osc ∈ LinearMap.range D.mulVecLin ∧ f₂_osc ∈ LinearMap.range D.mulVecLin ∧
        D *ᵥ f₁_ker = 0 ∧ D *ᵥ f₂_ker = 0 ∧
        (∀ n : ℕ, timeStep4thOrder D k f₁ f₂ n =
          (f₁_ker + ((n : ℝ) * k) • f₂_ker) + timeStep4thOrder D k f₁_osc f₂_osc n) ∧
        (∀ n : ℕ, ‖timeStep4thOrder D k f₁_osc f₂_osc n‖ ≤ B))

theorem hasRealNonposSpectrumAndCfl_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) :
    HasRealNonposSpectrumAndCfl D =
      ((∀ z : ℂ, (D.map Complex.ofReal).charpoly.IsRoot z → z.im = 0 ∧ z.re ≤ 0) ∧
        (∀ {k : ℝ}, 0 < k → k ^ 2 * sbpSpectralRadius D < 12 →
          ∀ {f₁ f₂ : ι → ℝ}, f₁ ∈ LinearMap.range D.mulVecLin →
            f₂ ∈ LinearMap.range D.mulVecLin →
            ∃ B : ℝ, ∀ n : ℕ, ‖timeStep4thOrder D k f₁ f₂ n‖ ≤ B) ∧
        (∀ {k : ℝ}, 0 < k → k ^ 2 * sbpSpectralRadius D < 12 →
          ∀ f₁ f₂ : ι → ℝ, ∃ f₁_osc f₁_ker f₂_osc f₂_ker : ι → ℝ, ∃ B : ℝ,
            f₁ = f₁_osc + f₁_ker ∧ f₂ = f₂_osc + f₂_ker ∧
            f₁_osc ∈ LinearMap.range D.mulVecLin ∧ f₂_osc ∈ LinearMap.range D.mulVecLin ∧
            D *ᵥ f₁_ker = 0 ∧ D *ᵥ f₂_ker = 0 ∧
            (∀ n : ℕ, timeStep4thOrder D k f₁ f₂ n =
              (f₁_ker + ((n : ℝ) * k) • f₂_ker) + timeStep4thOrder D k f₁_osc f₂_osc n) ∧
            (∀ n : ℕ, ‖timeStep4thOrder D k f₁_osc f₂_osc n‖ ≤ B))) := by
  rfl

private lemma hasRealNonposSpectrumAndCfl_of_posDef_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M D : Matrix ι ι ℝ} (hM : M.PosDef) (hd : (M * D).IsSymm ∧ (-(M * D)).PosSemidef) :
    HasRealNonposSpectrumAndCfl D :=
  ⟨fun _ ↦ charpoly_roots_real_nonpos_of_posDef_mul hM hd.1 hd.2,
    fun {_} hk hcfl {_ _} hf₁ hf₂ ↦
      timeStep4thOrder_cfl_bounded_of_mem_range hM hd.1 hd.2 hk hcfl hf₁ hf₂,
    fun {_} hk hcfl f₁ f₂ ↦
      timeStep4thOrder_cfl_split_bounded hM hd.1 hd.2 hk hcfl f₁ f₂⟩

/-- Real nonpositive spectrum and fourth-order CFL stability for homogeneous clamped SBP-SAT. -/
theorem clampedSatSystemMat_spectral_and_cfl {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {a b αII αIII τL σL τR σR : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsplit : HasSbpSplit S Ntilde αII αIII)
    (hτL : 1 / αIII ≤ τL) (hτR : 1 / αIII ≤ τR)
    (hσL : 1 / αII ≤ σL) (hσR : 1 / αII ≤ σR) :
    HasRealNonposSpectrumAndCfl (clampedSatSystemMat S a b τL σL τR σR) :=
  hasRealNonposSpectrumAndCfl_of_posDef_mul (posDef_smul_H S hb)
    (clampedSatSystemMat_isSelfAdjoint_negSemidef ha hb hsplit hτL hτR hσL hσR)

/-- Real nonpositive spectrum and fourth-order CFL stability for homogeneous clamped SBP-P. -/
theorem clampedProjSystemMat_spectral_and_cfl {m : ℕ} {S : FourthDerivSbpOp m}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (clampedConstraintMat S)ᵀ *ᵥ y)) :
    HasRealNonposSpectrumAndCfl (clampedProjSystemMat S a b (clampedProj S)) :=
  hasRealNonposSpectrumAndCfl_of_posDef_mul (posDef_smul_H S hb)
    (clampedProjSystemMat_isSelfAdjoint_negSemidef ha hb hL)

/-- Real nonpositive spectrum and fourth-order CFL stability for homogeneous free SBP-SAT. -/
theorem freeSatSystemMat_spectral_and_cfl {m : ℕ} {S : FourthDerivSbpOp m}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasRealNonposSpectrumAndCfl (freeSatSystemMat S a b 1 1 1 1) :=
  hasRealNonposSpectrumAndCfl_of_posDef_mul (posDef_smul_H S hb)
    (freeSatSystemMat_isSelfAdjoint_negSemidef ha hb)

/-- Real nonpositive spectrum and fourth-order CFL stability for homogeneous free SBP-P. -/
theorem freeProjSystemMat_spectral_and_cfl {m : ℕ} {S : FourthDerivSbpOp m}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (freeConstraintMat S)ᵀ *ᵥ y)) :
    HasRealNonposSpectrumAndCfl (freeProjSystemMat S a b (freeProj S)) :=
  hasRealNonposSpectrumAndCfl_of_posDef_mul (posDef_smul_H S hb)
    (freeProjSystemMat_isSelfAdjoint_negSemidef ha hb hL)

/-- Real nonpositive spectrum and fourth-order CFL stability for the two-block IBVP SBP-SAT
operator combining interior interface SAT with outer free-boundary SAT. -/
theorem dualIbvpFreeSatSystemMat_spectral_and_cfl {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII a₁ a₂ b₁ b₂ τ σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hsplit : HasSbpSplit S Ntilde αII αIII)
    (hτ : (a₁ + a₂) / (4 * αIII) ≤ τ) (hσ : (a₁ + a₂) / (4 * αII) ≤ σ) :
    HasRealNonposSpectrumAndCfl (dualIbvpFreeSatSystemMat S a₁ a₂ b₁ b₂ τ σ) :=
  hasRealNonposSpectrumAndCfl_of_posDef_mul (dualMassNormMat_posDef hb₁ hb₂ S.H_posDef)
    (dualIbvpFreeSatSystemMat_isSelfAdjoint_negSemidef S ha₁ ha₂ hb₁ hb₂ hsplit hτ hσ)

/-- Real nonpositive spectrum and fourth-order CFL stability for periodic ring SBP-SAT. -/
theorem dualRingSatSystemMat_spectral_and_cfl {m : ℕ} (S : FourthDerivSbpOp m)
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII a₁ a₂ b₁ b₂ τ σ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hsplit : HasSbpSplit S Ntilde αII αIII)
    (hτ : (a₁ + a₂) / (4 * αIII) ≤ τ) (hσ : (a₁ + a₂) / (4 * αII) ≤ σ) :
    HasRealNonposSpectrumAndCfl (dualRingSatSystemMat S a₁ a₂ b₁ b₂ τ σ) :=
  hasRealNonposSpectrumAndCfl_of_posDef_mul (dualMassNormMat_posDef hb₁ hb₂ S.H_posDef)
    (dualRingSatSystemMat_isSelfAdjoint_negSemidef S ha₁ ha₂ hb₁ hb₂ hsplit hτ hσ)

/-- Real nonpositive spectrum and fourth-order CFL stability for periodic ring SBP-P. -/
theorem dualRingProjSystemMat_spectral_and_cfl {m : ℕ} (S : FourthDerivSbpOp m)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hL : Function.Injective
      (fun y : Fin 4 ⊕ Fin 4 → ℝ ↦ (dualRingInterfaceConstraintMat S a₁ a₂)ᵀ *ᵥ y)) :
    HasRealNonposSpectrumAndCfl (dualRingProjSystemMat S a₁ a₂ b₁ b₂) :=
  hasRealNonposSpectrumAndCfl_of_posDef_mul (dualMassNormMat_posDef hb₁ hb₂ S.H_posDef)
    (dualRingProjSystemMat_isSelfAdjoint_negSemidef S ha₁ ha₂ hb₁ hb₂ hL)

/-- Real nonpositive spectrum and fourth-order CFL stability for periodic ring hybrid SBP-SAT-P. -/
theorem dualRingHybridSystemMat_spectral_and_cfl {m : ℕ} (S : FourthDerivSbpOp m)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hL : Function.Injective
      (fun y : Fin 2 ⊕ Fin 2 → ℝ ↦ (dualRingHybridConstraintMat S)ᵀ *ᵥ y)) :
    HasRealNonposSpectrumAndCfl (dualRingHybridSystemMat S a₁ a₂ b₁ b₂) :=
  hasRealNonposSpectrumAndCfl_of_posDef_mul (dualMassNormMat_posDef hb₁ hb₂ S.H_posDef)
    (dualRingHybridSystemMat_isSelfAdjoint_negSemidef S ha₁ ha₂ hb₁ hb₂ hL)

end EndToEndSpectralAndCfl

/-! ### Concrete Second-Order Narrow-Diagonal `FourthDerivSbpOp` and Joint Non-Vacuity -/

section ConcreteSecondOrderSbp

/-- Centered second-difference stencil $b_j = h^{-2} (e_{j-1} - 2 e_j + e_{j+1})$ on `Fin m`. -/
noncomputable def secondDiffVec (m : ℕ) (h : ℝ) (j : ℕ) : Fin m → ℝ :=
  fun i ↦ h⁻¹ ^ 2 * ((if i.1 + 1 = j then 1 else 0) -
    2 * (if i.1 = j then 1 else 0) + (if i.1 = j + 1 then 1 else 0))

theorem secondDiffVec_def (m : ℕ) (h : ℝ) (j : ℕ) :
    secondDiffVec m h j =
      fun i ↦ h⁻¹ ^ 2 * ((if i.1 + 1 = j then 1 else 0) -
        2 * (if i.1 = j then 1 else 0) + (if i.1 = j + 1 then 1 else 0)) := by
  rfl

@[simp]
theorem secondDiffVec_apply (m : ℕ) (h : ℝ) (j : ℕ) (i : Fin m) :
    secondDiffVec m h j i =
      h⁻¹ ^ 2 * ((if i.1 + 1 = j then 1 else 0) -
        2 * (if i.1 = j then 1 else 0) + (if i.1 = j + 1 then 1 else 0)) := by
  rfl

private lemma secondDiffVec_eq_zero_of_ne {m : ℕ} (h : ℝ) (j : ℕ) (i : Fin m)
    (h1 : i.1 + 1 ≠ j) (h2 : i.1 ≠ j) (h3 : i.1 ≠ j + 1) :
    secondDiffVec m h j i = 0 := by
  simp [secondDiffVec_apply, h1, h2, h3]

/-- Trapezoidal quadrature weights `1/2` at endpoints and `1` at interior nodes. -/
noncomputable def secondOrderNormWeight (m : ℕ) (i : Fin m) : ℝ :=
  if i.1 = 0 ∨ i.1 + 1 = m then 1 / 2 else 1

theorem secondOrderNormWeight_def (m : ℕ) (i : Fin m) :
    secondOrderNormWeight m i = if i.1 = 0 ∨ i.1 + 1 = m then 1 / 2 else 1 := by
  rfl

@[simp]
theorem secondOrderNormWeight_apply (m : ℕ) (i : Fin m) :
    secondOrderNormWeight m i = if i.1 = 0 ∨ i.1 + 1 = m then 1 / 2 else 1 := by
  rfl

private lemma secondOrderNormWeight_pos (m : ℕ) (i : Fin m) :
    0 < secondOrderNormWeight m i := by
  rw [secondOrderNormWeight_apply]
  split_ifs <;> norm_num

/-- Diagonal trapezoidal SBP norm matrix $H = \mathrm{diag}(h w_0, \dots, h w_{m-1})$. -/
noncomputable def secondOrderH (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ h * secondOrderNormWeight m i

theorem secondOrderH_def (m : ℕ) (h : ℝ) :
    secondOrderH m h = Matrix.diagonal fun i ↦ h * secondOrderNormWeight m i := by
  rfl

/-- Symmetric positive-semidefinite interior operator
$N = h \sum_{j=1}^{m-2} b_j b_j^\top$ built from centered second differences. -/
noncomputable def secondOrderN (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  h • ∑ j ∈ Finset.Icc 1 (m - 2), Matrix.vecMulVec (secondDiffVec m h j) (secondDiffVec m h j)

theorem secondOrderN_def (m : ℕ) (h : ℝ) :
    secondOrderN m h = h • ∑ j ∈ Finset.Icc 1 (m - 2),
      Matrix.vecMulVec (secondDiffVec m h j) (secondDiffVec m h j) := by
  rfl

/-- Left normal first-derivative stencil $d_{1;l} = h^{-1}(e_0 - e_1)$. -/
noncomputable def secondOrderD1L (m : ℕ) (h : ℝ) : Fin m → ℝ :=
  fun i ↦ h⁻¹ * ((if i.1 = 0 then 1 else 0) - (if i.1 = 1 then 1 else 0))

theorem secondOrderD1L_def (m : ℕ) (h : ℝ) :
    secondOrderD1L m h =
      fun i ↦ h⁻¹ * ((if i.1 = 0 then 1 else 0) - (if i.1 = 1 then 1 else 0)) := by
  rfl

/-- Right normal first-derivative stencil $d_{1;r} = h^{-1}(-e_{m-2} + e_{m-1})$. -/
noncomputable def secondOrderD1R (m : ℕ) (h : ℝ) : Fin m → ℝ :=
  fun i ↦ h⁻¹ * (-(if i.1 + 2 = m then 1 else 0) + (if i.1 + 1 = m then 1 else 0))

theorem secondOrderD1R_def (m : ℕ) (h : ℝ) :
    secondOrderD1R m h =
      fun i ↦ h⁻¹ * (-(if i.1 + 2 = m then 1 else 0) + (if i.1 + 1 = m then 1 else 0)) := by
  rfl

/-- Left normal second-derivative stencil $d_{2;l} = -b_1$. -/
noncomputable def secondOrderD2L (m : ℕ) (h : ℝ) : Fin m → ℝ :=
  -secondDiffVec m h 1

theorem secondOrderD2L_def (m : ℕ) (h : ℝ) :
    secondOrderD2L m h = -secondDiffVec m h 1 := by
  rfl

/-- Right normal second-derivative stencil $d_{2;r} = b_{m-2}$. -/
noncomputable def secondOrderD2R (m : ℕ) (h : ℝ) : Fin m → ℝ :=
  secondDiffVec m h (m - 2)

theorem secondOrderD2R_def (m : ℕ) (h : ℝ) :
    secondOrderD2R m h = secondDiffVec m h (m - 2) := by
  rfl

/-- Left normal third-derivative stencil $d_{3;l} = h^{-1}(b_1 - b_2)$. -/
noncomputable def secondOrderD3L (m : ℕ) (h : ℝ) : Fin m → ℝ :=
  h⁻¹ • (secondDiffVec m h 1 - secondDiffVec m h 2)

theorem secondOrderD3L_def (m : ℕ) (h : ℝ) :
    secondOrderD3L m h = h⁻¹ • (secondDiffVec m h 1 - secondDiffVec m h 2) := by
  rfl

/-- Right normal third-derivative stencil $d_{3;r} = h^{-1}(b_{m-2} - b_{m-3})$. -/
noncomputable def secondOrderD3R (m : ℕ) (h : ℝ) : Fin m → ℝ :=
  h⁻¹ • (secondDiffVec m h (m - 2) - secondDiffVec m h (m - 3))

theorem secondOrderD3R_def (m : ℕ) (h : ℝ) :
    secondOrderD3R m h = h⁻¹ • (secondDiffVec m h (m - 2) - secondDiffVec m h (m - 3)) := by
  rfl

private lemma secondOrderH_posDef (m : ℕ) {h : ℝ} (hh : 0 < h) :
    (secondOrderH m h).PosDef := by
  have hsym : (secondOrderH m h).IsHermitian := by
    rw [secondOrderH_def]; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h0; push Not at h0; exact hx (funext h0)
  simp only [star_trivial, secondOrderH_def, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hw := mul_pos hh (secondOrderNormWeight_pos m i)
    calc
      0 ≤ (h * secondOrderNormWeight m i) * x i ^ 2 := mul_nonneg hw.le (sq_nonneg _)
      _ = x i * (h * secondOrderNormWeight m i * x i) := by ring
  · have hw := mul_pos hh (secondOrderNormWeight_pos m i₀)
    calc
      0 < (h * secondOrderNormWeight m i₀) * x i₀ ^ 2 := mul_pos hw (sq_pos_of_ne_zero hi₀)
      _ = x i₀ * (h * secondOrderNormWeight m i₀ * x i₀) := by ring

private lemma vecMulVec_mulVec_apply {m : ℕ} (a b v : Fin m → ℝ) (i : Fin m) :
    (Matrix.vecMulVec a b *ᵥ v) i = a i * dotProduct b v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _

private lemma dotProduct_vecMulVec_self_eq_sq {m : ℕ} (w u : Fin m → ℝ) :
    dotProduct u (Matrix.vecMulVec w w *ᵥ u) = (dotProduct w u) ^ 2 := by
  simp only [dotProduct, vecMulVec_mulVec_apply, sq]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma posSemidef_vecMulVec_self {m : ℕ} (w : Fin m → ℝ) :
    (Matrix.vecMulVec w w).PosSemidef := by
  have hsym : (Matrix.vecMulVec w w).IsHermitian := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun u ↦ ?_
  rw [star_trivial, dotProduct_vecMulVec_self_eq_sq]
  exact sq_nonneg _

private lemma secondOrderN_posSemidef (m : ℕ) {h : ℝ} (hh : 0 < h) :
    (secondOrderN m h).PosSemidef := by
  rw [secondOrderN_def]
  have hsum : (∑ j ∈ Finset.Icc 1 (m - 2),
      Matrix.vecMulVec (secondDiffVec m h j) (secondDiffVec m h j)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (posSemidef_vecMulVec_self _).isHermitian
    · simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_nonneg fun j _ ↦ by
        simpa only [star_trivial] using
          (posSemidef_vecMulVec_self (secondDiffVec m h j)).dotProduct_mulVec_nonneg u
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hsum.isHermitian.eq])
    fun u ↦ ?_
  simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hh.le (by simpa only [star_trivial] using hsum.dotProduct_mulVec_nonneg u)

/-- Concrete second-order narrow-diagonal `FourthDerivSbpOp` on `Fin m` with grid spacing
`h > 0`. -/
noncomputable def secondOrderSbpOp (m : ℕ) (h : ℝ) (hh : 0 < h) : FourthDerivSbpOp m where
  h := h
  h_pos := hh
  H := secondOrderH m h
  H_diag := fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij
  H_posDef := secondOrderH_posDef m hh
  N := secondOrderN m h
  N_posSemidef := secondOrderN_posSemidef m hh
  d1L := secondOrderD1L m h
  d1R := secondOrderD1R m h
  d2L := secondOrderD2L m h
  d2R := secondOrderD2R m h
  d3L := secondOrderD3L m h
  d3R := secondOrderD3R m h
  D4 := (secondOrderH m h)⁻¹ *
    (secondOrderN m h +
      Matrix.vecMulVec (boundaryLeftVec m) (secondOrderD3L m h) +
      Matrix.vecMulVec (secondOrderD1L m h) (secondOrderD2L m h) +
      Matrix.vecMulVec (boundaryRightVec m) (secondOrderD3R m h) -
      Matrix.vecMulVec (secondOrderD1R m h) (secondOrderD2R m h))
  D4_eq := rfl

private lemma dotProduct_secondDiffVec {m : ℕ} (h : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < m)
    (v : Fin m → ℝ) :
    dotProduct (secondDiffVec m h j) v =
      h⁻¹ ^ 2 * (v ⟨j - 1, by omega⟩ - 2 * v ⟨j, by omega⟩ + v ⟨j + 1, by omega⟩) := by
  have hs1 : ∑ i : Fin m, (if i.1 + 1 = j then (1 : ℝ) else 0) * v i = v ⟨j - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · simp [show j - 1 + 1 = j by omega]
    · intro i _ hi
      have hne : i.1 + 1 ≠ j := fun h ↦ hi (Fin.ext (by dsimp; omega))
      simp [hne]
    · simp
  have hs2 : ∑ i : Fin m, (if i.1 = j then (1 : ℝ) else 0) * v i = v ⟨j, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨j, by omega⟩]
    · simp
    · intro i _ hi; simp [show i.1 ≠ j from fun h ↦ hi (Fin.ext h)]
    · simp
  have hs3 : ∑ i : Fin m, (if i.1 = j + 1 then (1 : ℝ) else 0) * v i =
      v ⟨j + 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨j + 1, by omega⟩]
    · simp
    · intro i _ hi; simp [show i.1 ≠ j + 1 from fun h ↦ hi (Fin.ext h)]
    · simp
  have hsum : dotProduct (secondDiffVec m h j) v =
      ∑ i : Fin m, h⁻¹ ^ 2 * ((if i.1 + 1 = j then (1 : ℝ) else 0) * v i -
        2 * ((if i.1 = j then (1 : ℝ) else 0) * v i) +
        (if i.1 = j + 1 then (1 : ℝ) else 0) * v i) := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [secondDiffVec_apply]; ring
  rw [hsum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hs1, hs2, hs3]

/-- Exact centered five-point fourth-derivative stencil at all interior nodes `2 ≤ i ≤ m - 3`:
$(D_4 v)_i = h^{-4} (v_{i-2} - 4 v_{i-1} + 6 v_i - 4 v_{i+1} + v_{i+2})$. -/
theorem secondOrderSbpOp_D4_interior {m : ℕ} {h : ℝ} (hh : 0 < h) (v : Fin m → ℝ)
    (i : Fin m) (hiL : 2 ≤ i.1) (hiR : i.1 + 3 ≤ m) :
    ((secondOrderSbpOp m h hh).D4 *ᵥ v) i =
      h⁻¹ ^ 4 * (v ⟨i.1 - 2, by omega⟩ - 4 * v ⟨i.1 - 1, by omega⟩ + 6 * v i -
        4 * v ⟨i.1 + 1, by omega⟩ + v ⟨i.1 + 2, by omega⟩) := by
  let S := secondOrderSbpOp m h hh
  have hHD4 : (S.H *ᵥ (S.D4 *ᵥ v)) i = h * (S.D4 *ᵥ v) i := by
    change (secondOrderH m h *ᵥ (S.D4 *ᵥ v)) i = _
    rw [secondOrderH_def, Matrix.mulVec_diagonal, secondOrderNormWeight_apply]
    simp [show i.1 ≠ 0 by omega, show i.1 + 1 ≠ m by omega]
  have hmul : (S.H *ᵥ (S.D4 *ᵥ v)) i = ((secondOrderN m h) *ᵥ v) i := by
    rw [Matrix.mulVec_mulVec, S.H_mul_D4]
    simp only [S, secondOrderSbpOp, Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply,
      Pi.add_apply, vecMulVec_mulVec_apply]
    have heL : boundaryLeftVec m i = 0 := by
      simp [boundaryLeftVec_apply, show i.1 ≠ 0 by omega]
    have hd1L : secondOrderD1L m h i = 0 := by
      simp [secondOrderD1L_def, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]
    have heR : boundaryRightVec m i = 0 := by
      simp [boundaryRightVec_apply, show i.1 ≠ m - 1 by omega]
    have hd1R : secondOrderD1R m h i = 0 := by
      simp [secondOrderD1R_def, show i.1 + 2 ≠ m by omega, show i.1 + 1 ≠ m by omega]
    rw [heL, hd1L, heR, hd1R]
    ring
  have hN : ((secondOrderN m h) *ᵥ v) i =
      h * (h⁻¹ ^ 2 * dotProduct (secondDiffVec m h (i.1 - 1)) v -
        2 * h⁻¹ ^ 2 * dotProduct (secondDiffVec m h i.1) v +
        h⁻¹ ^ 2 * dotProduct (secondDiffVec m h (i.1 + 1)) v) := by
    rw [secondOrderN_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.sum_mulVec, Finset.sum_apply, vecMulVec_mulVec_apply]
    have hsub : ({i.1 - 1, i.1, i.1 + 1} : Finset ℕ) ⊆ Finset.Icc 1 (m - 2) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_subset hsub]
    · have h12 : i.1 - 1 ∉ ({i.1, i.1 + 1} : Finset ℕ) := by simp; omega
      have h23 : i.1 ∉ ({i.1 + 1} : Finset ℕ) := by simp
      rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      simp only [secondDiffVec_apply]
      split_ifs <;> try omega
      ring
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [secondDiffVec_eq_zero_of_ne h j i (by omega) (by omega) (by omega), zero_mul]
  rw [hHD4] at hmul
  rw [dotProduct_secondDiffVec h (by omega) (by omega) v,
    dotProduct_secondDiffVec h (by omega) (by omega) v,
    dotProduct_secondDiffVec h (by omega) (by omega) v] at hN
  have hi_eq : (⟨i.1, i.2⟩ : Fin m) = i := rfl
  have hi1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
  have hi2 : (⟨i.1 + 1 - 1, by omega⟩ : Fin m) = i := rfl
  have hi3 : (⟨i.1 - 1 - 1, by omega⟩ : Fin m) = ⟨i.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hi3, hi1, hi_eq, hi2] at hN
  have heq : (S.D4 *ᵥ v) i = h⁻¹ * ((secondOrderN m h) *ᵥ v) i := by
    calc
      (S.D4 *ᵥ v) i = h⁻¹ * (h * (S.D4 *ᵥ v) i) := by field_simp [hh.ne']
      _ = h⁻¹ * ((secondOrderN m h) *ᵥ v) i := by rw [hmul]
  rw [heq, hN]
  field_simp [hh.ne']
  ring

/-- Interior fourth-order polynomial consistency on `equidistantGrid xL xR m`: for $x_L < x_R$,
$h = (x_R - x_L) / (m - 1)$, and any quartic polynomial
$p(x) = c_0 + c_1 x + c_2 x^2 + c_3 x^3 + c_4 x^4$ sampled on `equidistantGrid xL xR m`,
$(D_4 p)_i = 24 c_4 = p''''(x_i)$ at every interior node `2 ≤ i ≤ m - 3`. -/
theorem secondOrderSbpOp_D4_quartic_interior {m : ℕ} {xL xR : ℝ} (hx : xL < xR)
    (c₀ c₁ c₂ c₃ c₄ : ℝ) (i : Fin m) (hiL : 2 ≤ i.1) (hiR : i.1 + 3 ≤ m) :
    let h := (xR - xL) / ((m : ℝ) - 1)
    have hh : 0 < h :=
      div_pos (sub_pos.mpr hx) (sub_pos.mpr (by exact_mod_cast (by omega : 1 < m)))
    ((secondOrderSbpOp m h hh).D4 *ᵥ
        (fun k ↦ c₀ + c₁ * equidistantGrid xL xR m k +
          c₂ * (equidistantGrid xL xR m k) ^ 2 +
          c₃ * (equidistantGrid xL xR m k) ^ 3 +
          c₄ * (equidistantGrid xL xR m k) ^ 4)) i =
      24 * c₄ := by
  intro h hh
  rw [secondOrderSbpOp_D4_interior hh _ i hiL hiR]
  simp only [equidistantGrid_apply, show (xR - xL) / ((m : ℝ) - 1) = h from rfl]
  have hc1 : (((⟨i.1 - 2, by omega⟩ : Fin m).1 : ℝ)) = (i.1 : ℝ) - 2 := by
    dsimp; rw [Nat.cast_sub hiL]; norm_num
  have hc2 : (((⟨i.1 - 1, by omega⟩ : Fin m).1 : ℝ)) = (i.1 : ℝ) - 1 := by
    dsimp; rw [Nat.cast_sub (by omega)]; norm_num
  have hc3 : (((⟨i.1 + 1, by omega⟩ : Fin m).1 : ℝ)) = (i.1 : ℝ) + 1 := by
    dsimp; push_cast; ring
  have hc4 : (((⟨i.1 + 2, by omega⟩ : Fin m).1 : ℝ)) = (i.1 : ℝ) + 2 := by
    dsimp; push_cast; ring
  rw [hc1, hc2, hc3, hc4]
  field_simp [hh.ne']
  ring

/-- Global polynomial annihilation on degree $\le 2$: for $m \ge 4$, $x_L < x_R$,
$h = (x_R - x_L) / (m - 1)$, and any quadratic polynomial $p(x) = c_0 + c_1 x + c_2 x^2$ sampled
on `equidistantGrid xL xR m`, $D_4 p = 0$ at every grid point (including all boundary nodes). -/
theorem secondOrderSbpOp_D4_quadratic_eq_zero {m : ℕ} (hm : 4 ≤ m) {xL xR : ℝ} (hx : xL < xR)
    (c₀ c₁ c₂ : ℝ) :
    let h := (xR - xL) / ((m : ℝ) - 1)
    have hh : 0 < h :=
      div_pos (sub_pos.mpr hx) (sub_pos.mpr (by exact_mod_cast (by omega : 1 < m)))
    (secondOrderSbpOp m h hh).D4 *ᵥ
      (fun k ↦ c₀ + c₁ * equidistantGrid xL xR m k +
        c₂ * (equidistantGrid xL xR m k) ^ 2) = 0 := by
  intro h hh
  let S := secondOrderSbpOp m h hh
  let p : Fin m → ℝ :=
    fun k ↦ c₀ + c₁ * equidistantGrid xL xR m k + c₂ * (equidistantGrid xL xR m k) ^ 2
  suffices hHD : S.H *ᵥ (S.D4 *ᵥ p) = 0 by
    have hinv : S.D4 *ᵥ p = S.H⁻¹ *ᵥ (S.H *ᵥ (S.D4 *ᵥ p)) := by
      rw [Matrix.mulVec_mulVec, S.H_inv_mul_H, Matrix.one_mulVec]
    rw [hinv, hHD, Matrix.mulVec_zero]
  have hbj : ∀ j : ℕ, 1 ≤ j → j + 1 < m → dotProduct (secondDiffVec m h j) p = 2 * c₂ := by
    intro j hj1 hj2
    rw [dotProduct_secondDiffVec h hj1 hj2 p]
    simp only [p, equidistantGrid_apply, show (xR - xL) / ((m : ℝ) - 1) = h from rfl]
    have hc1 : (((⟨j - 1, by omega⟩ : Fin m).1 : ℝ)) = (j : ℝ) - 1 := by
      dsimp; rw [Nat.cast_sub hj1]; norm_num
    have hc2 : (((⟨j, by omega⟩ : Fin m).1 : ℝ)) = (j : ℝ) := rfl
    have hc3 : (((⟨j + 1, by omega⟩ : Fin m).1 : ℝ)) = (j : ℝ) + 1 := by
      dsimp; push_cast; ring
    rw [hc1, hc2, hc3]
    field_simp [hh.ne']
    ring
  have hd2L : dotProduct S.d2L p = -2 * c₂ := by
    change dotProduct (-secondDiffVec m h 1) p = -2 * c₂
    rw [neg_dotProduct, hbj 1 le_rfl (by omega)]; ring
  have hd2R : dotProduct S.d2R p = 2 * c₂ := by
    change dotProduct (secondDiffVec m h (m - 2)) p = 2 * c₂
    exact hbj (m - 2) (by omega) (by omega)
  have hd3L : dotProduct S.d3L p = 0 := by
    change dotProduct (h⁻¹ • (secondDiffVec m h 1 - secondDiffVec m h 2)) p = 0
    rw [smul_dotProduct, sub_dotProduct, hbj 1 le_rfl (by omega), hbj 2 (by omega) (by omega)]
    simp
  have hd3R : dotProduct S.d3R p = 0 := by
    change dotProduct (h⁻¹ • (secondDiffVec m h (m - 2) - secondDiffVec m h (m - 3))) p = 0
    rw [smul_dotProduct, sub_dotProduct, hbj (m - 2) (by omega) (by omega),
      hbj (m - 3) (by omega) (by omega)]
    simp
  rw [Matrix.mulVec_mulVec, S.H_mul_D4]
  ext i
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
    vecMulVec_mulVec_apply, hd3L, hd3R, mul_zero, add_zero]
  change (secondOrderN m h *ᵥ p) i + S.d1L i * dotProduct S.d2L p -
      S.d1R i * dotProduct S.d2R p = 0
  rw [hd2L, hd2R, secondOrderN_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.sum_mulVec, Finset.sum_apply]
  have hsum : ∑ j ∈ Finset.Icc 1 (m - 2),
      (Matrix.vecMulVec (secondDiffVec m h j) (secondDiffVec m h j) *ᵥ p) i =
      (2 * c₂) * ∑ j ∈ Finset.Icc 1 (m - 2), secondDiffVec m h j i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [vecMulVec_mulVec_apply, hbj j hj.1 (by omega), mul_comm]
  rw [hsum]
  change h * ((2 * c₂) * ∑ j ∈ Finset.Icc 1 (m - 2), secondDiffVec m h j i) +
      secondOrderD1L m h i * (-2 * c₂) - secondOrderD1R m h i * (2 * c₂) = 0
  by_cases hi0 : i.1 = 0
  · have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 (m - 2) := by
      intro j hj; simp only [Finset.mem_singleton] at hj; rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_singleton]
      simp only [secondDiffVec_apply, secondOrderD1L_def, secondOrderD1R_def]
      split_ifs <;> try omega
      field_simp [hh.ne']; ring
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      simp only [Finset.mem_singleton] at hne
      exact secondDiffVec_eq_zero_of_ne h j i (by omega) (by omega) (by omega)
  · by_cases hi1 : i.1 = 1
    · have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (m - 2) := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_Icc]; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by decide)]
        simp only [secondDiffVec_apply, secondOrderD1L_def, secondOrderD1R_def]
        split_ifs <;> try omega
        field_simp [hh.ne']; ring
      · intro j hj hne
        rw [Finset.mem_Icc] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
        exact secondDiffVec_eq_zero_of_ne h j i (by omega) (by omega) (by omega)
    · by_cases hiR1 : i.1 + 1 = m
      · have hsub : ({m - 2} : Finset ℕ) ⊆ Finset.Icc 1 (m - 2) := by
          intro j hj; simp only [Finset.mem_singleton] at hj; rw [Finset.mem_Icc]; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_singleton]
          simp only [secondDiffVec_apply, secondOrderD1L_def, secondOrderD1R_def]
          split_ifs <;> try omega
          field_simp [hh.ne']; ring
        · intro j hj hne
          rw [Finset.mem_Icc] at hj
          simp only [Finset.mem_singleton] at hne
          exact secondDiffVec_eq_zero_of_ne h j i (by omega) (by omega) (by omega)
      · by_cases hiR2 : i.1 + 2 = m
        · have hsub : ({m - 3, m - 2} : Finset ℕ) ⊆ Finset.Icc 1 (m - 2) := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rw [Finset.mem_Icc]; omega
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by omega)]
            simp only [secondDiffVec_apply, secondOrderD1L_def, secondOrderD1R_def]
            split_ifs <;> try omega
            field_simp [hh.ne']; ring
          · intro j hj hne
            rw [Finset.mem_Icc] at hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
            exact secondDiffVec_eq_zero_of_ne h j i (by omega) (by omega) (by omega)
        · have hsub : ({i.1 - 1, i.1, i.1 + 1} : Finset ℕ) ⊆ Finset.Icc 1 (m - 2) := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rw [Finset.mem_Icc]; omega
          rw [← Finset.sum_subset hsub]
          · have h12 : i.1 - 1 ∉ ({i.1, i.1 + 1} : Finset ℕ) := by simp; omega
            have h23 : i.1 ∉ ({i.1 + 1} : Finset ℕ) := by simp
            rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
            simp only [secondDiffVec_apply, secondOrderD1L_def, secondOrderD1R_def]
            split_ifs <;> first | omega | ring
          · intro j _ hne
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
            exact secondDiffVec_eq_zero_of_ne h j i (by omega) (by omega) (by omega)

private lemma quad_secondOrderN_ge_four_boundary {m : ℕ} (hm : 6 ≤ m) {h : ℝ} (hh : 0 < h)
    (u : Fin m → ℝ) :
    h * ((dotProduct (secondDiffVec m h 1) u) ^ 2 +
        (dotProduct (secondDiffVec m h 2) u) ^ 2 +
        (dotProduct (secondDiffVec m h (m - 3)) u) ^ 2 +
        (dotProduct (secondDiffVec m h (m - 2)) u) ^ 2) ≤
      dotProduct u (secondOrderN m h *ᵥ u) := by
  rw [secondOrderN_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [dotProduct_vecMulVec_self_eq_sq]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  have hsub : ({1, 2, m - 3, m - 2} : Finset ℕ) ⊆ Finset.Icc 1 (m - 2) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]; omega
  calc
    (dotProduct (secondDiffVec m h 1) u) ^ 2 + (dotProduct (secondDiffVec m h 2) u) ^ 2 +
        (dotProduct (secondDiffVec m h (m - 3)) u) ^ 2 +
        (dotProduct (secondDiffVec m h (m - 2)) u) ^ 2
      = ∑ j ∈ ({1, 2, m - 3, m - 2} : Finset ℕ), (dotProduct (secondDiffVec m h j) u) ^ 2 := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega), Finset.sum_singleton]
        ring
    _ ≤ ∑ j ∈ Finset.Icc 1 (m - 2), (dotProduct (secondDiffVec m h j) u) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- Half-$N$ `HasSbpSplit` theorem for `secondOrderSbpOp m h hh` when $m \ge 6$,
$0 < \alpha_{II} \le 1/2$, and $0 < \alpha_{III} \le 1/4$. -/
theorem secondOrderSbpOp_hasSbpSplit {m : ℕ} (hm : 6 ≤ m) {h : ℝ} (hh : 0 < h)
    {αII αIII : ℝ} (hαII : 0 < αII) (hαII_le : αII ≤ 1 / 2)
    (hαIII : 0 < αIII) (hαIII_le : αIII ≤ 1 / 4) :
    let S := secondOrderSbpOp m h hh
    HasSbpSplit S
      (((1 / 2 : ℝ) • S.N -
          (S.h * αII) • (Matrix.vecMulVec S.d2L S.d2L + Matrix.vecMulVec S.d2R S.d2R)) +
        ((1 / 2 : ℝ) • S.N -
          (S.h ^ 3 * αIII) • (Matrix.vecMulVec S.d3L S.d3L + Matrix.vecMulVec S.d3R S.d3R)))
      αII αIII := by
  let S := secondOrderSbpOp m h hh
  have hsym_v : ∀ w : Fin m → ℝ, (Matrix.vecMulVec w w).IsHermitian :=
    fun w ↦ (posSemidef_vecMulVec_self w).isHermitian
  refine hasSbpSplit_of_half_posSemidef S hαII hαIII ?_ ?_
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, star_trivial, S.N_posSemidef.isHermitian.eq,
        (hsym_v S.d2L).eq, (hsym_v S.d2R).eq]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
        dotProduct_vecMulVec_self_eq_sq]
      have hge := quad_secondOrderN_ge_four_boundary hm hh u
      have hd2L : (dotProduct S.d2L u) ^ 2 = (dotProduct (secondDiffVec m h 1) u) ^ 2 := by
        change (dotProduct (-secondDiffVec m h 1) u) ^ 2 = _; rw [neg_dotProduct]; ring
      have hd2R : (dotProduct S.d2R u) ^ 2 = (dotProduct (secondDiffVec m h (m - 2)) u) ^ 2 := rfl
      change 0 ≤ 1 / 2 * dotProduct u (secondOrderN m h *ᵥ u) -
        h * αII * ((dotProduct S.d2L u) ^ 2 + (dotProduct S.d2R u) ^ 2)
      rw [hd2L, hd2R]
      have hle1 : h * αII * ((dotProduct (secondDiffVec m h 1) u) ^ 2 +
          (dotProduct (secondDiffVec m h (m - 2)) u) ^ 2) ≤
          h * (1 / 2) * ((dotProduct (secondDiffVec m h 1) u) ^ 2 +
            (dotProduct (secondDiffVec m h (m - 2)) u) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαII_le hh.le)
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hnn : 0 ≤ h * ((dotProduct (secondDiffVec m h 2) u) ^ 2 +
          (dotProduct (secondDiffVec m h (m - 3)) u) ^ 2) :=
        mul_nonneg hh.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, star_trivial, S.N_posSemidef.isHermitian.eq,
        (hsym_v S.d3L).eq, (hsym_v S.d3R).eq]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
        dotProduct_vecMulVec_self_eq_sq]
      have hge := quad_secondOrderN_ge_four_boundary hm hh u
      set x₁ := dotProduct (secondDiffVec m h 1) u
      set x₂ := dotProduct (secondDiffVec m h 2) u
      set y₁ := dotProduct (secondDiffVec m h (m - 2)) u
      set y₂ := dotProduct (secondDiffVec m h (m - 3)) u
      have hd3L : h ^ 3 * αIII * (dotProduct S.d3L u) ^ 2 = h * αIII * (x₁ - x₂) ^ 2 := by
        change h ^ 3 * αIII * (dotProduct (h⁻¹ • (secondDiffVec m h 1 - secondDiffVec m h 2)) u) ^ 2
          = _
        rw [smul_dotProduct, sub_dotProduct, smul_eq_mul]
        field_simp [hh.ne']; ring
      have hd3R : h ^ 3 * αIII * (dotProduct S.d3R u) ^ 2 = h * αIII * (y₁ - y₂) ^ 2 := by
        change h ^ 3 * αIII *
          (dotProduct (h⁻¹ • (secondDiffVec m h (m - 2) - secondDiffVec m h (m - 3))) u) ^ 2 = _
        rw [smul_dotProduct, sub_dotProduct, smul_eq_mul]
        field_simp [hh.ne']; ring
      change 0 ≤ 1 / 2 * dotProduct u (secondOrderN m h *ᵥ u) -
        h ^ 3 * αIII * ((dotProduct S.d3L u) ^ 2 + (dotProduct S.d3R u) ^ 2)
      rw [mul_add, hd3L, hd3R]
      have hle3 : h * αIII * (x₁ - x₂) ^ 2 + h * αIII * (y₁ - y₂) ^ 2 ≤
          h * (1 / 4) * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαIII_le hh.le)
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ 2 * (x₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 + y₁ ^ 2) := by
        nlinarith [sq_nonneg (x₁ + x₂), sq_nonneg (y₁ + y₂)]
      have hle4 : h * (1 / 4) * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) ≤
          h * (1 / 2) * (x₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 + y₁ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ h * (1 / 4))
        linarith
      linarith

/-- Linear independence of the eight boundary stencils of `secondOrderSbpOp m h hh` for $m \ge 8$,
proved via triangular support separation on `{0, 1, 2, 3}` and `{m - 4, m - 3, m - 2, m - 1}`. -/
theorem secondOrderSbpOp_hasIndepBoundaryStencils {m : ℕ} (hm : 8 ≤ m) {h : ℝ} (hh : 0 < h) :
    HasIndepBoundaryStencils (secondOrderSbpOp m h hh) := by
  rw [hasIndepBoundaryStencils_iff, Fintype.linearIndependent_iff]
  intro g hg
  have heval : ∀ i : Fin m,
      g 0 * boundaryLeftVec m i + g 1 * secondOrderD1L m h i +
        g 2 * secondOrderD2L m h i + g 3 * secondOrderD3L m h i +
        g 4 * boundaryRightVec m i + g 5 * secondOrderD1R m h i +
        g 6 * secondOrderD2R m h i + g 7 * secondOrderD3R m h i = 0 := fun i ↦ by
    have hi := congr_fun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_eight]
      at hi
    exact hi
  have hh1 : h⁻¹ ≠ 0 := inv_ne_zero hh.ne'
  have hh2 : h⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 hh1
  have hh3 : h⁻¹ * h⁻¹ ^ 2 ≠ 0 := mul_ne_zero hh1 hh2
  have hr0 : ∀ i : Fin m, i.1 ≤ 3 →
      boundaryRightVec m i = 0 ∧ secondOrderD1R m h i = 0 ∧
        secondOrderD2R m h i = 0 ∧ secondOrderD3R m h i = 0 := fun i hi ↦
    ⟨by simp [boundaryRightVec_apply, show i.1 ≠ m - 1 by omega],
     by simp [secondOrderD1R_def, show i.1 + 2 ≠ m by omega, show i.1 + 1 ≠ m by omega],
      secondDiffVec_eq_zero_of_ne h (m - 2) i (by omega) (by omega) (by omega),
      by rw [secondOrderD3R_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
           secondDiffVec_eq_zero_of_ne h (m - 2) i (by omega) (by omega) (by omega),
           secondDiffVec_eq_zero_of_ne h (m - 3) i (by omega) (by omega) (by omega),
           sub_self, mul_zero]⟩
  have hg3 : g 3 = 0 := by
    have h3 := heval ⟨3, by omega⟩
    obtain ⟨hr_e, hr_1, hr_2, hr_3⟩ := hr0 ⟨3, by omega⟩ le_rfl
    rw [hr_e, hr_1, hr_2, hr_3] at h3
    simp only [boundaryLeftVec_apply, secondOrderD1L_def, secondOrderD2L_def, secondOrderD3L_def,
      Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, secondDiffVec_apply] at h3
    norm_num at h3
    exact h3.resolve_right hh.ne'
  have hg2 : g 2 = 0 := by
    have h2 := heval ⟨2, by omega⟩
    obtain ⟨hr_e, hr_1, hr_2, hr_3⟩ := hr0 ⟨2, by omega⟩ (by dsimp; omega)
    rw [hg3, hr_e, hr_1, hr_2, hr_3] at h2
    simp only [boundaryLeftVec_apply, secondOrderD1L_def, secondOrderD2L_def,
      Pi.neg_apply, secondDiffVec_apply, zero_mul, mul_zero] at h2
    norm_num at h2
    exact h2.resolve_right hh.ne'
  have hg1 : g 1 = 0 := by
    have h1 := heval ⟨1, by omega⟩
    obtain ⟨hr_e, hr_1, hr_2, hr_3⟩ := hr0 ⟨1, by omega⟩ (by dsimp; omega)
    rw [hg2, hg3, hr_e, hr_1, hr_2, hr_3] at h1
    simp only [boundaryLeftVec_apply, secondOrderD1L_def, zero_mul, mul_zero] at h1
    norm_num at h1
    exact h1.resolve_right hh.ne'
  have hg0 : g 0 = 0 := by
    have h0 := heval ⟨0, by omega⟩
    obtain ⟨hr_e, hr_1, hr_2, hr_3⟩ := hr0 ⟨0, by omega⟩ (by dsimp; omega)
    rw [hg1, hg2, hg3, hr_e, hr_1, hr_2, hr_3] at h0
    simp only [boundaryLeftVec_apply, zero_mul, mul_zero] at h0
    norm_num at h0
    exact h0
  have hg7 : g 7 = 0 := by
    have h7 := heval ⟨m - 4, by omega⟩
    rw [hg0, hg1, hg2, hg3] at h7
    have he : boundaryRightVec m ⟨m - 4, by omega⟩ = 0 := by
      simp [boundaryRightVec_apply, show m - 4 ≠ m - 1 by omega]
    have hd1 : secondOrderD1R m h ⟨m - 4, by omega⟩ = 0 := by
      simp [secondOrderD1R_def, show m - 4 + 2 ≠ m by omega, show m - 4 + 1 ≠ m by omega]
    have hd2 : secondOrderD2R m h ⟨m - 4, by omega⟩ = 0 :=
      secondDiffVec_eq_zero_of_ne h (m - 2) ⟨m - 4, by omega⟩ (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega)
    have hd3 : secondOrderD3R m h ⟨m - 4, by omega⟩ = -(h⁻¹ * h⁻¹ ^ 2) := by
      rw [secondOrderD3R_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        secondDiffVec_eq_zero_of_ne h (m - 2) ⟨m - 4, by omega⟩ (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega),
        secondDiffVec_apply]
      dsimp only
      simp only [show m - 4 + 1 = m - 3 by omega, show m - 4 ≠ m - 3 by omega,
        show m - 4 ≠ m - 3 + 1 by omega, ↓reduceIte]
      ring
    rw [he, hd1, hd2, hd3] at h7
    exact (mul_eq_zero.mp (show g 7 * (h⁻¹ * h⁻¹ ^ 2) = 0 by linarith)).resolve_right hh3
  have hg6 : g 6 = 0 := by
    have h6 := heval ⟨m - 3, by omega⟩
    rw [hg0, hg1, hg2, hg3, hg7] at h6
    have he : boundaryRightVec m ⟨m - 3, by omega⟩ = 0 := by
      simp [boundaryRightVec_apply, show m - 3 ≠ m - 1 by omega]
    have hd1 : secondOrderD1R m h ⟨m - 3, by omega⟩ = 0 := by
      simp [secondOrderD1R_def, show m - 3 + 2 ≠ m by omega, show m - 3 + 1 ≠ m by omega]
    have hd2 : secondOrderD2R m h ⟨m - 3, by omega⟩ = h⁻¹ ^ 2 := by
      rw [secondOrderD2R_def, secondDiffVec_apply]
      dsimp only
      simp only [show m - 3 + 1 = m - 2 by omega, show m - 3 ≠ m - 2 by omega,
        show m - 3 ≠ m - 2 + 1 by omega, ↓reduceIte]
      ring
    rw [he, hd1, hd2] at h6
    exact (mul_eq_zero.mp (show g 6 * h⁻¹ ^ 2 = 0 by linarith)).resolve_right hh2
  have hg5 : g 5 = 0 := by
    have h5 := heval ⟨m - 2, by omega⟩
    rw [hg0, hg1, hg2, hg3, hg6, hg7] at h5
    have he : boundaryRightVec m ⟨m - 2, by omega⟩ = 0 := by
      simp [boundaryRightVec_apply, show m - 2 ≠ m - 1 by omega]
    have hd1 : secondOrderD1R m h ⟨m - 2, by omega⟩ = -h⁻¹ := by
      rw [secondOrderD1R_def]; dsimp only
      simp only [show m - 2 + 2 = m by omega, show m - 2 + 1 ≠ m by omega, ↓reduceIte]
      ring
    rw [he, hd1] at h5
    exact (mul_eq_zero.mp (show g 5 * h⁻¹ = 0 by linarith)).resolve_right hh1
  have hg4 : g 4 = 0 := by
    have h4 := heval ⟨m - 1, by omega⟩
    rw [hg0, hg1, hg2, hg3, hg5, hg6, hg7] at h4
    have he : boundaryRightVec m ⟨m - 1, by omega⟩ = 1 := by
      simp [boundaryRightVec_apply]
    rw [he] at h4
    linarith
  intro k; fin_cases k
  exacts [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7]

private noncomputable def interiorTestVec (m : ℕ) (hm : 9 ≤ m) : Fin m → ℝ :=
  Pi.single ⟨4, by omega⟩ 1

private lemma dot_interiorTestVec_zero {m : ℕ} (hm : 9 ≤ m) {w : Fin m → ℝ}
    (hw : w ⟨4, by omega⟩ = 0) :
    dotProduct w (interiorTestVec m hm) = 0 := by
  rw [interiorTestVec, dotProduct, Finset.sum_eq_single ⟨4, by omega⟩]
  · simp [hw]
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

private lemma secondOrderN_quad_interiorTestVec_pos {m : ℕ} (hm : 9 ≤ m) {h : ℝ} (hh : 0 < h) :
    0 < dotProduct (interiorTestVec m hm) (secondOrderN m h *ᵥ interiorTestVec m hm) := by
  rw [secondOrderN_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [dotProduct_vecMulVec_self_eq_sq]
  have hb4 : dotProduct (secondDiffVec m h 4) (interiorTestVec m hm) = -2 * h⁻¹ ^ 2 := by
    rw [interiorTestVec, dotProduct, Finset.sum_eq_single ⟨4, by omega⟩]
    · simp only [secondDiffVec_apply, Pi.single_eq_same]; norm_num; ring
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  have hpos4 : 0 < (dotProduct (secondDiffVec m h 4) (interiorTestVec m hm)) ^ 2 := by
    rw [hb4]
    exact sq_pos_of_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (inv_ne_zero hh.ne')))
  have hle : (dotProduct (secondDiffVec m h 4) (interiorTestVec m hm)) ^ 2 ≤
      ∑ j ∈ Finset.Icc 1 (m - 2),
        (dotProduct (secondDiffVec m h j) (interiorTestVec m hm)) ^ 2 :=
    Finset.single_le_sum
      (f := fun j ↦ (dotProduct (secondDiffVec m h j) (interiorTestVec m hm)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact mul_pos hh (lt_of_lt_of_le hpos4 hle)

private lemma vecMulVec_mulVec_eq_zero_of_dot {m : ℕ} (x y u : Fin m → ℝ)
    (hy : dotProduct y u = 0) : Matrix.vecMulVec x y *ᵥ u = 0 := by
  ext i; rw [vecMulVec_mulVec_apply, hy, mul_zero, Pi.zero_apply]

private lemma sum_elim_zero_zero {m : ℕ} :
    Sum.elim (0 : Fin m → ℝ) (0 : Fin m → ℝ) = 0 := by
  ext k; rcases k with i | i <;> rfl

private lemma dualSat34_mulVec_eq_zero {m : ℕ} (S : FourthDerivSbpOp m) (a₁ a₂ : ℝ)
    {u₁ u₂ : Fin m → ℝ} (hd2R : dotProduct S.d2R u₁ = 0) (hd2L : dotProduct S.d2L u₂ = 0)
    (hd3R : dotProduct S.d3R u₁ = 0) (hd3L : dotProduct S.d3L u₂ = 0) :
    dualSat3 S a₁ a₂ *ᵥ Sum.elim u₁ u₂ = 0 ∧
      dualSat4 S a₁ a₂ *ᵥ Sum.elim u₁ u₂ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [dualSat3_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hd2R,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hd2L,
      Matrix.mulVec_zero, smul_zero, neg_zero, add_zero, sum_elim_zero_zero]
  · rw [dualSat4_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hd3R,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hd3L,
      Matrix.mulVec_zero, smul_zero, add_zero, sum_elim_zero_zero]

private lemma dualSatOp_mulVec_eq_zero_of_dots {m : ℕ} (S : FourthDerivSbpOp m)
    (a₁ a₂ τ σ : ℝ) {u₁ u₂ : Fin m → ℝ}
    (heR : dotProduct (boundaryRightVec m) u₁ = 0) (heL : dotProduct (boundaryLeftVec m) u₂ = 0)
    (hd1R : dotProduct S.d1R u₁ = 0) (hd1L : dotProduct S.d1L u₂ = 0)
    (hd2R : dotProduct S.d2R u₁ = 0) (hd2L : dotProduct S.d2L u₂ = 0)
    (hd3R : dotProduct S.d3R u₁ = 0) (hd3L : dotProduct S.d3L u₂ = 0) :
    dualSatOp S a₁ a₂ τ σ *ᵥ Sum.elim u₁ u₂ = 0 := by
  have hs1 : dualSat1 S a₁ a₂ τ *ᵥ Sum.elim u₁ u₂ = 0 := by
    rw [dualSat1_def]; dsimp only
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ heR,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ heL,
      Matrix.mulVec_zero, neg_zero, add_zero, sum_elim_zero_zero]
  have hs2 : dualSat2 S a₁ a₂ σ *ᵥ Sum.elim u₁ u₂ = 0 := by
    rw [dualSat2_def]; dsimp only
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hd1R,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hd1L,
      Matrix.mulVec_zero, neg_zero, add_zero, sum_elim_zero_zero]
  obtain ⟨hs3, hs4⟩ := dualSat34_mulVec_eq_zero S a₁ a₂ hd2R hd2L hd3R hd3L
  simp only [dualSatOp_def, Matrix.add_mulVec, hs1, hs2, hs3, hs4, add_zero]

private lemma submatrix_sumComm_mulVec {m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (u₁ u₂ : Fin m → ℝ) :
    M.submatrix (Equiv.sumComm (Fin m) (Fin m)) (Equiv.sumComm (Fin m) (Fin m)) *ᵥ
        Sum.elim u₁ u₂ =
      (M *ᵥ Sum.elim u₂ u₁) ∘ Equiv.sumComm (Fin m) (Fin m) := by
  have hsw : Sum.elim u₁ u₂ ∘ (Equiv.sumComm (Fin m) (Fin m)).symm = Sum.elim u₂ u₁ := by
    ext k; rcases k with i | i <;> rfl
  rw [← hsw]
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  have heq := Equiv.sum_comp (Equiv.sumComm (Fin m) (Fin m))
    (fun j ↦ M ((Equiv.sumComm (Fin m) (Fin m)) k) j *
      Sum.elim u₁ u₂ ((Equiv.sumComm (Fin m) (Fin m)).symm j))
  simpa only [Equiv.symm_apply_apply] using heq

private lemma interiorTestVec_boundary_dots {m : ℕ} (hm : 9 ≤ m) {h : ℝ} (hh : 0 < h) :
    dotProduct (boundaryLeftVec m) (interiorTestVec m hm) = 0 ∧
      dotProduct (secondOrderSbpOp m h hh).d1L (interiorTestVec m hm) = 0 ∧
      dotProduct (secondOrderSbpOp m h hh).d2L (interiorTestVec m hm) = 0 ∧
      dotProduct (secondOrderSbpOp m h hh).d3L (interiorTestVec m hm) = 0 ∧
      dotProduct (boundaryRightVec m) (interiorTestVec m hm) = 0 ∧
      dotProduct (secondOrderSbpOp m h hh).d1R (interiorTestVec m hm) = 0 ∧
      dotProduct (secondOrderSbpOp m h hh).d2R (interiorTestVec m hm) = 0 ∧
      dotProduct (secondOrderSbpOp m h hh).d3R (interiorTestVec m hm) = 0 := by
  refine ⟨dot_interiorTestVec_zero hm (by simp [boundaryLeftVec_apply]),
    dot_interiorTestVec_zero hm (by simp [secondOrderSbpOp, secondOrderD1L_def]),
    dot_interiorTestVec_zero hm
      (by simp [secondOrderSbpOp, secondOrderD2L_def, secondDiffVec_apply]),
    dot_interiorTestVec_zero hm
      (by simp [secondOrderSbpOp, secondOrderD3L_def, secondDiffVec_apply]),
    dot_interiorTestVec_zero hm
      (by simp [boundaryRightVec_apply, show (4 : ℕ) ≠ m - 1 by omega]),
    dot_interiorTestVec_zero hm
      (by simp [secondOrderSbpOp, secondOrderD1R_def,
        show (4 : ℕ) + 2 ≠ m by omega, show (4 : ℕ) + 1 ≠ m by omega]),
    dot_interiorTestVec_zero hm
      (secondDiffVec_eq_zero_of_ne h (m - 2) ⟨4, by omega⟩ (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega)),
    dot_interiorTestVec_zero hm (by
      change secondOrderD3R m h ⟨4, by omega⟩ = 0
      rw [secondOrderD3R_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        secondDiffVec_eq_zero_of_ne h (m - 2) ⟨4, by omega⟩ (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega),
        secondDiffVec_eq_zero_of_ne h (m - 3) ⟨4, by omega⟩ (by dsimp; omega)
          (by dsimp; omega) (by dsimp; omega),
        sub_self, mul_zero])⟩

private lemma secondOrderSbpOp_single_spectralRadius_pos {m : ℕ} (hm : 9 ≤ m) {h : ℝ} (hh : 0 < h)
    {a b τL σL τR σR : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτL : 4 ≤ τL) (hτR : 4 ≤ τR) (hσL : 2 ≤ σL) (hσR : 2 ≤ σR) :
    let S := secondOrderSbpOp m h hh
    0 < sbpSpectralRadius (h ^ 4 • clampedSatSystemMat S a b τL σL τR σR) ∧
      0 < sbpSpectralRadius (h ^ 4 • clampedProjSystemMat S a b (clampedProj S)) ∧
      0 < sbpSpectralRadius (h ^ 4 • freeSatSystemMat S a b 1 1 1 1) ∧
      0 < sbpSpectralRadius (h ^ 4 • freeProjSystemMat S a b (freeProj S)) := by
  let S := secondOrderSbpOp m h hh
  have hsplit := secondOrderSbpOp_hasSbpSplit (by omega : 6 ≤ m) hh
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  have hind := secondOrderSbpOp_hasIndepBoundaryStencils (by omega : 8 ≤ m) hh
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := interiorTestVec_boundary_dots hm hh
  have huN : 0 < a * dotProduct (interiorTestVec m hm) (S.N *ᵥ interiorTestVec m hm) :=
    mul_pos ha (secondOrderN_quad_interiorTestVec_pos hm hh)
  have hh4 : 0 < h ^ 4 := pow_pos hh 4
  have hscale : ∀ D : Matrix (Fin m) (Fin m) ℝ,
      0 < sbpSpectralRadius D → 0 < sbpSpectralRadius (h ^ 4 • D) := fun D hpos ↦ by
    rw [sbpSpectralRadius_smul D hh4.le]; exact mul_pos hh4 hpos
  have hHD4_u₀ : (S.H * S.D4) *ᵥ interiorTestVec m hm = S.N *ᵥ interiorTestVec m hm := by
    rw [S.H_mul_D4, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb3, vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb2,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb7, vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb6,
      add_zero, add_zero, add_zero, sub_zero]
  have hM1 := posDef_smul_H S hb
  have h4inv : (1 : ℝ) / (1 / 4) = 4 := by norm_num
  have h2inv : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  refine ⟨hscale _ ?_, hscale _ ?_, hscale _ ?_, hscale _ ?_⟩
  · have hd := clampedSatSystemMat_isSelfAdjoint_negSemidef
      (τL := τL) (σL := σL) (τR := τR) (σR := σR) ha hb hsplit
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine sbpSpectralRadius_pos_of_quad_pos hM1 hd.1 hd.2 (u := interiorTestVec m hm) ?_
    have hsat0 : clampedSatMat S τL σL τR σR *ᵥ interiorTestVec m hm = 0 := by
      rw [clampedSatMat_def, clampedSatLeftMat_def, clampedSatRightMat_def, Matrix.add_mulVec,
        Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec,
        vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb0, vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb1,
        vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb4, vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb5,
        neg_zero, sub_zero, add_zero]
    have hmat : -((b • S.H) * clampedSatSystemMat S a b τL σL τR σR) =
        a • (S.H * S.D4 - clampedSatMat S τL σL τR σR) := by
      rw [clampedSatSystemMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hb.ne', one_smul, Matrix.mul_add, Matrix.mul_smul, neg_smul,
        Matrix.mul_smul, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul]
      ext i j; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [hmat, Matrix.smul_mulVec, Matrix.sub_mulVec, hHD4_u₀, hsat0, sub_zero,
      dotProduct_smul, smul_eq_mul]
    exact huN
  · have hLc := hind.clamped_inj
    have hd := clampedProjSystemMat_isSelfAdjoint_negSemidef ha hb hLc
    refine sbpSpectralRadius_pos_of_quad_pos hM1 hd.1 hd.2 (u := interiorTestVec m hm) ?_
    have hPu : clampedProj S *ᵥ interiorTestVec m hm = interiorTestVec m hm := by
      refine sbpProj_mulVec_of_mulVec_eq_zero _ _ ?_
      ext k; fin_cases k
      exacts [hb0, hb1, hb4, hb5]
    rw [mul_clampedProjSystemMat hb hLc, neg_neg, ← Matrix.mulVec_mulVec, hPu,
      Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hPu]
    exact huN
  · have hd := freeSatSystemMat_isSelfAdjoint_negSemidef (S := S) ha hb
    refine sbpSpectralRadius_pos_of_quad_pos hM1 hd.1 hd.2 (u := interiorTestVec m hm) ?_
    have hmul : -((b • S.H) * freeSatSystemMat S a b 1 1 1 1) = a • S.N := by
      rw [freeSatSystemMat_def, freeSatMat_def]
      have hfree : S.H * (-a • S.D4 + a • (S.H⁻¹ * (freeSatLeftMat S 1 1 +
          freeSatRightMat S 1 1))) = -(a • S.N) := by
        rw [Matrix.mul_add, Matrix.mul_smul, neg_smul, S.H_mul_D4,
          Matrix.mul_smul, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul,
          freeSatLeftMat_def, freeSatRightMat_def, one_smul, one_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      rw [Matrix.smul_mul, Matrix.mul_smul, hfree, smul_smul, mul_inv_cancel₀ hb.ne',
        one_smul, neg_neg]
    rw [hmul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact huN
  · have hLf := hind.free_inj
    have hd := freeProjSystemMat_isSelfAdjoint_negSemidef ha hb hLf
    refine sbpSpectralRadius_pos_of_quad_pos hM1 hd.1 hd.2 (u := interiorTestVec m hm) ?_
    have hPu : freeProj S *ᵥ interiorTestVec m hm = interiorTestVec m hm := by
      refine sbpProj_mulVec_of_mulVec_eq_zero _ _ ?_
      ext k; fin_cases k
      exacts [hb2, hb3, hb6, hb7]
    rw [mul_freeProjSystemMat hb hLf, neg_neg, ← Matrix.mulVec_mulVec, hPu,
      Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hPu]
    exact huN

private lemma secondOrderSbpOp_dual_spectralRadius_pos {m : ℕ} (hm : 9 ≤ m) {h : ℝ} (hh : 0 < h)
    {a₁ a₂ b₁ b₂ τ σ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hτ : a₁ + a₂ ≤ τ) (hσ : (a₁ + a₂) / 2 ≤ σ) :
    let S := secondOrderSbpOp m h hh
    0 < sbpSpectralRadius (h ^ 4 • dualIbvpFreeSatSystemMat S a₁ a₂ b₁ b₂ τ σ) ∧
      0 < sbpSpectralRadius (h ^ 4 • dualRingSatSystemMat S a₁ a₂ b₁ b₂ τ σ) ∧
      0 < sbpSpectralRadius (h ^ 4 • dualRingProjSystemMat S a₁ a₂ b₁ b₂) ∧
      0 < sbpSpectralRadius (h ^ 4 • dualRingHybridSystemMat S a₁ a₂ b₁ b₂) := by
  let S := secondOrderSbpOp m h hh
  have hsplit := secondOrderSbpOp_hasSbpSplit (by omega : 6 ≤ m) hh
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  have hind := secondOrderSbpOp_hasIndepBoundaryStencils (by omega : 8 ≤ m) hh
  let w₀ : Fin m ⊕ Fin m → ℝ := Sum.elim (interiorTestVec m hm) 0
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := interiorTestVec_boundary_dots hm hh
  have huN1 : 0 < a₁ * dotProduct (interiorTestVec m hm) (S.N *ᵥ interiorTestVec m hm) :=
    mul_pos ha₁ (secondOrderN_quad_interiorTestVec_pos hm hh)
  have hh4 : 0 < h ^ 4 := pow_pos hh 4
  have hscale : ∀ D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ,
      0 < sbpSpectralRadius D → 0 < sbpSpectralRadius (h ^ 4 • D) := fun D hpos ↦ by
    rw [sbpSpectralRadius_smul D hh4.le]; exact mul_pos hh4 hpos
  have hHD4_u₀ : (S.H * S.D4) *ᵥ interiorTestVec m hm = S.N *ᵥ interiorTestVec m hm := by
    rw [S.H_mul_D4, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb3, vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb2,
      vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb7, vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb6,
      add_zero, add_zero, add_zero, sub_zero]
  have hD4_w₀ : dualDiffMat a₁ a₂ S.D4 *ᵥ w₀ =
      Sum.elim (a₁ • (S.D4 *ᵥ interiorTestVec m hm)) 0 := by
    ext k; rcases k with i | i <;>
      simp [w₀, dualDiffMat_def, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec]
  have hH_D4_w₀ : dotProduct w₀ ((blockNormMatrix S.H * dualDiffMat a₁ a₂ S.D4) *ᵥ w₀) =
      a₁ * dotProduct (interiorTestVec m hm) (S.N *ᵥ interiorTestVec m hm) := by
    rw [← Matrix.mulVec_mulVec, hD4_w₀]
    have hblk : blockNormMatrix S.H *ᵥ Sum.elim (a₁ • (S.D4 *ᵥ interiorTestVec m hm)) 0 =
        Sum.elim (a₁ • ((S.H * S.D4) *ᵥ interiorTestVec m hm)) 0 := by
      ext k; rcases k with i | i <;>
        simp [blockNormMatrix_def, Matrix.fromBlocks_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec]
    rw [hblk, hHD4_u₀]
    simp [w₀, dotProduct_smul, smul_eq_mul]
  have hsat_w₀ : dualSatOp S a₁ a₂ τ σ *ᵥ w₀ = 0 :=
    dualSatOp_mulVec_eq_zero_of_dots S a₁ a₂ τ σ hb4 (dotProduct_zero _) hb5 (dotProduct_zero _)
      hb6 (dotProduct_zero _) hb7 (dotProduct_zero _)
  have hsat_swap_w₀ : (dualSatOp S a₂ a₁ τ σ).submatrix
      (Equiv.sumComm (Fin m) (Fin m)) (Equiv.sumComm (Fin m) (Fin m)) *ᵥ w₀ = 0 := by
    rw [submatrix_sumComm_mulVec, dualSatOp_mulVec_eq_zero_of_dots S a₂ a₁ τ σ
      (dotProduct_zero _) hb0 (dotProduct_zero _) hb1
      (dotProduct_zero _) hb2 (dotProduct_zero _) hb3]
    rfl
  obtain ⟨hsat3_w₀, hsat4_w₀⟩ := dualSat34_mulVec_eq_zero S a₁ a₂
    hb6 (dotProduct_zero _) hb7 (dotProduct_zero _)
  obtain ⟨hs3_z, hs4_z⟩ := dualSat34_mulVec_eq_zero S a₂ a₁
    (dotProduct_zero _) hb2 (dotProduct_zero _) hb3
  have hs3_sw : (dualSat3 S a₂ a₁).submatrix
      (Equiv.sumComm (Fin m) (Fin m)) (Equiv.sumComm (Fin m) (Fin m)) *ᵥ w₀ = 0 := by
    rw [submatrix_sumComm_mulVec, hs3_z]; rfl
  have hs4_sw : (dualSat4 S a₂ a₁).submatrix
      (Equiv.sumComm (Fin m) (Fin m)) (Equiv.sumComm (Fin m) (Fin m)) *ᵥ w₀ = 0 := by
    rw [submatrix_sumComm_mulVec, hs4_z]; rfl
  have hM2 := dualMassNormMat_posDef hb₁ hb₂ S.H_posDef
  have hτ' : (a₁ + a₂) / (4 * (1 / 4 : ℝ)) ≤ τ := by norm_num; exact hτ
  have hσ' : (a₁ + a₂) / (4 * (1 / 2 : ℝ)) ≤ σ := by
    have : 4 * (1 / 2 : ℝ) = 2 := by norm_num
    rwa [this]
  have hsum_dot : ∀ f g : Fin m → ℝ,
      dotProduct (Sum.elim f g) w₀ = dotProduct f (interiorTestVec m hm) :=
    fun f g ↦ by simp [w₀, Fintype.sum_sum_type, dotProduct]
  have hswap_dot : ∀ f g : Fin m → ℝ,
      dotProduct (Sum.elim f g ∘ Equiv.sumComm (Fin m) (Fin m)) w₀ =
        dotProduct g (interiorTestVec m hm) :=
    fun f g ↦ by simp [w₀, Fintype.sum_sum_type, dotProduct]
  refine ⟨hscale _ ?_, hscale _ ?_, hscale _ ?_, hscale _ ?_⟩
  · have hd := dualIbvpFreeSatSystemMat_isSelfAdjoint_negSemidef S ha₁ ha₂ hb₁ hb₂ hsplit hτ' hσ'
    refine sbpSpectralRadius_pos_of_quad_pos hM2 hd.1 hd.2 (u := w₀) ?_
    have hout0 : dualOuterFreeSatOp S a₁ a₂ *ᵥ w₀ = 0 := by
      change dualOuterFreeSatOp S a₁ a₂ *ᵥ Sum.elim (interiorTestVec m hm) 0 = 0
      rw [dualOuterFreeSatOp_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero, add_zero,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, freeSatLeftMat_def, Matrix.add_mulVec,
        one_smul, one_smul, vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb2,
        vecMulVec_mulVec_eq_zero_of_dot _ _ _ hb3, add_zero, Matrix.mulVec_zero, smul_zero,
        sum_elim_zero_zero]
    rw [dualIbvpFreeSatSystemMat_def, dualMassNormMat_mul_inv_dualMassMat hb₁.ne' hb₂.ne',
      Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, hsat_w₀, hout0, add_zero, add_zero, Matrix.neg_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, dotProduct_neg, neg_neg, hH_D4_w₀]
    exact huN1
  · have hd := dualRingSatSystemMat_isSelfAdjoint_negSemidef S ha₁ ha₂ hb₁ hb₂ hsplit hτ' hσ'
    refine sbpSpectralRadius_pos_of_quad_pos hM2 hd.1 hd.2 (u := w₀) ?_
    have hring0 : dualRingSatOp S a₁ a₂ τ σ *ᵥ w₀ = 0 := by
      rw [dualRingSatOp_def, Matrix.add_mulVec, hsat_w₀, hsat_swap_w₀, add_zero]
    rw [dualRingSatSystemMat_def, dualMassNormMat_mul_inv_dualMassMat hb₁.ne' hb₂.ne',
      Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      hring0, add_zero, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      dotProduct_neg, neg_neg, hH_D4_w₀]
    exact huN1
  · have hLr := hind.dualRingInterface_inj ha₁.ne' a₂
    have hd := dualRingProjSystemMat_isSelfAdjoint_negSemidef S ha₁.le ha₂.le hb₁ hb₂ hLr
    refine sbpSpectralRadius_pos_of_quad_pos hM2 hd.1 hd.2 (u := w₀) ?_
    have hLw0 : dualRingInterfaceConstraintMat S a₁ a₂ *ᵥ w₀ = 0 := by
      ext k; rcases k with i | i <;> fin_cases i
      · change dotProduct (Sum.elim (boundaryRightVec m) (-boundaryLeftVec m)) w₀ = 0
        rw [hsum_dot, hb4]
      · change dotProduct (Sum.elim S.d1R S.d1L) w₀ = 0
        rw [hsum_dot, hb5]
      · change dotProduct (Sum.elim (a₁ • S.d2R) (a₂ • S.d2L)) w₀ = 0
        rw [hsum_dot, smul_dotProduct, hb6, smul_zero]
      · change dotProduct (Sum.elim (a₁ • S.d3R) (a₂ • S.d3L)) w₀ = 0
        rw [hsum_dot, smul_dotProduct, hb7, smul_zero]
      · change dotProduct
          (Sum.elim (boundaryRightVec m) (-boundaryLeftVec m) ∘
            Equiv.sumComm (Fin m) (Fin m)) w₀ = 0
        rw [hswap_dot, neg_dotProduct, hb0, neg_zero]
      · change dotProduct (Sum.elim S.d1R S.d1L ∘ Equiv.sumComm (Fin m) (Fin m)) w₀ = 0
        rw [hswap_dot, hb1]
      · change dotProduct
          (Sum.elim (a₂ • S.d2R) (a₁ • S.d2L) ∘ Equiv.sumComm (Fin m) (Fin m)) w₀ = 0
        rw [hswap_dot, smul_dotProduct, hb2, smul_zero]
      · change dotProduct
          (Sum.elim (a₂ • S.d3R) (a₁ • S.d3L) ∘ Equiv.sumComm (Fin m) (Fin m)) w₀ = 0
        rw [hswap_dot, smul_dotProduct, hb3, smul_zero]
    have hPw0 : dualRingProj S a₁ a₂ *ᵥ w₀ = w₀ :=
      sbpProj_mulVec_of_mulVec_eq_zero _ _ hLw0
    have hsymP := mul_sbpProj_symm (blockNormMatrix_posDef S.H_posDef) hLr
    rw [← dualRingProj_def] at hsymP
    rw [dualRingProjSystemMat_def, dualMassNormMat_mul_inv_dualMassMat hb₁.ne' hb₂.ne',
      Matrix.mul_neg, neg_neg]
    have hstep : (blockNormMatrix S.H *
        (dualRingProj S a₁ a₂ * dualDiffMat a₁ a₂ S.D4 * dualRingProj S a₁ a₂)) *ᵥ w₀ =
        (dualRingProj S a₁ a₂)ᵀ *ᵥ
          ((blockNormMatrix S.H * dualDiffMat a₁ a₂ S.D4) *ᵥ w₀) := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hPw0]
      rw [Matrix.mulVec_mulVec, hsymP, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hstep, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hPw0, hH_D4_w₀]
    exact huN1
  · have hLrh := hind.dualRingHybrid_inj
    have hd := dualRingHybridSystemMat_isSelfAdjoint_negSemidef S ha₁.le ha₂.le hb₁ hb₂ hLrh
    refine sbpSpectralRadius_pos_of_quad_pos hM2 hd.1 hd.2 (u := w₀) ?_
    have hLw0 : dualRingHybridConstraintMat S *ᵥ w₀ = 0 := by
      ext k; rcases k with i | i <;> fin_cases i
      · change dotProduct (Sum.elim (boundaryRightVec m) (-boundaryLeftVec m)) w₀ = 0
        rw [hsum_dot, hb4]
      · change dotProduct (Sum.elim S.d1R S.d1L) w₀ = 0
        rw [hsum_dot, hb5]
      · change dotProduct
          (Sum.elim (boundaryRightVec m) (-boundaryLeftVec m) ∘
            Equiv.sumComm (Fin m) (Fin m)) w₀ = 0
        rw [hswap_dot, neg_dotProduct, hb0, neg_zero]
      · change dotProduct (Sum.elim S.d1R S.d1L ∘ Equiv.sumComm (Fin m) (Fin m)) w₀ = 0
        rw [hswap_dot, hb1]
    have hPw0 : dualRingHybridProj S *ᵥ w₀ = w₀ :=
      sbpProj_mulVec_of_mulVec_eq_zero _ _ hLw0
    have hsat1_0 : dualRingHybridSat1 S a₁ a₂ *ᵥ w₀ = 0 := by
      rw [dualRingHybridSat1_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hPw0, Matrix.add_mulVec, hsat3_w₀, hs3_sw, add_zero,
        Matrix.mulVec_zero]
    have hsat2_0 : dualRingHybridSat2 S a₁ a₂ *ᵥ w₀ = 0 := by
      rw [dualRingHybridSat2_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hPw0, Matrix.add_mulVec, hsat4_w₀, hs4_sw, add_zero,
        Matrix.mulVec_zero]
    rw [dualRingHybridSystemMat_def, dualMassNormMat_mul_inv_dualMassMat hb₁.ne' hb₂.ne',
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      hsat1_0, hsat2_0, add_zero, add_zero, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
    have hsymP := mul_sbpProj_symm (blockNormMatrix_posDef S.H_posDef) hLrh
    rw [← dualRingHybridProj_def] at hsymP
    have hstep : blockNormMatrix S.H *ᵥ
        ((dualRingHybridProj S * dualDiffMat a₁ a₂ S.D4 * dualRingHybridProj S) *ᵥ w₀) =
        (dualRingHybridProj S)ᵀ *ᵥ
          ((blockNormMatrix S.H * dualDiffMat a₁ a₂ S.D4) *ᵥ w₀) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPw0,
        Matrix.mulVec_mulVec, hsymP, ← Matrix.mulVec_mulVec]
      congr 1
      exact Matrix.mulVec_mulVec _ _ _
    rw [hstep, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hPw0, hH_D4_w₀]
    exact huN1

/-- Simultaneous strict positivity of the undivided spectral radius $\rho(h^4 D) > 0$ (and hence a
non-empty positive CFL step range $0 < k < \sqrt{12 / \rho(h^4 D)}\, h^2$) across all single-block
and periodic/IBVP dual-block SBP discretizations instantiated on `secondOrderSbpOp m h hh` for
$m \ge 9$. -/
theorem secondOrderSbpOp_spectralRadius_pos {m : ℕ} (hm : 9 ≤ m) {h : ℝ} (hh : 0 < h)
    {a b a₁ a₂ b₁ b₂ τL σL τR σR τ σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hτL : 4 ≤ τL) (hτR : 4 ≤ τR) (hσL : 2 ≤ σL) (hσR : 2 ≤ σR)
    (hτ : a₁ + a₂ ≤ τ) (hσ : (a₁ + a₂) / 2 ≤ σ) :
    let S := secondOrderSbpOp m h hh
    0 < sbpSpectralRadius (h ^ 4 • clampedSatSystemMat S a b τL σL τR σR) ∧
      0 < sbpSpectralRadius (h ^ 4 • clampedProjSystemMat S a b (clampedProj S)) ∧
      0 < sbpSpectralRadius (h ^ 4 • freeSatSystemMat S a b 1 1 1 1) ∧
      0 < sbpSpectralRadius (h ^ 4 • freeProjSystemMat S a b (freeProj S)) ∧
      0 < sbpSpectralRadius (h ^ 4 • dualIbvpFreeSatSystemMat S a₁ a₂ b₁ b₂ τ σ) ∧
      0 < sbpSpectralRadius (h ^ 4 • dualRingSatSystemMat S a₁ a₂ b₁ b₂ τ σ) ∧
      0 < sbpSpectralRadius (h ^ 4 • dualRingProjSystemMat S a₁ a₂ b₁ b₂) ∧
      0 < sbpSpectralRadius (h ^ 4 • dualRingHybridSystemMat S a₁ a₂ b₁ b₂) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    secondOrderSbpOp_single_spectralRadius_pos hm hh ha hb hτL hτR hσL hσR
  obtain ⟨h5, h6, h7, h8⟩ :=
    secondOrderSbpOp_dual_spectralRadius_pos hm hh ha₁ ha₂ hb₁ hb₂ hτ hσ
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end ConcreteSecondOrderSbp

end Papers.arxiv_2210_13131
