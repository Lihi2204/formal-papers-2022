module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Optimal solution
   updating", arXiv:2210.09044 (v3), https://arxiv.org/abs/2210.09044v3, DOI:
   https://doi.org/10.1016/j.cma.2023.116082. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09044.KroneckerGSVD
public import Papers.arxiv_2210_09044.PostOptimalitySensitivity

/-!
# Closed-Form Posterior Mean, Optimal Solution Update, and Single-Point Invariance

This module formalizes Stage 3 ("Compute the posterior mean") of Section 4.3, the Kronecker-free
optimal solution update and stochastic controller pushforward of Section 4 intro, Figure 1, and
Section 4.4 (Eq. `\eqref{eqn:B_thetabar}`), and the repaired `N = 1`, `z₁ = z̃` invariance
theorems of Section 6.2 of `arXiv:2210.09044v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_09044.obsTransposeTerm` and
  `Papers.arxiv_2210_09044.obsMatrix_transpose_mulVec_stackedObs`: transpose contraction
  `Aᵀ b = ∑ ℓ, [y_ℓ ; y_ℓ ⊗ M_z z_ℓ]`.
* `Papers.arxiv_2210_09044.postWeightA`, `Papers.arxiv_2210_09044.postWeightB`,
  `Papers.arxiv_2210_09044.gsvdS_add_eq_postWeightB`, and
  `Papers.arxiv_2210_09044.postWeightB_eq_gramEigenval_mul`: scalar weights `a_ℓ` and
  `b_{i,ℓ} = λ_i g_{i,ℓ}`.
* `Papers.arxiv_2210_09044.priorStateSolve`, `Papers.arxiv_2210_09044.shiftedStateOperator`,
  `Papers.arxiv_2210_09044.shiftedStateSolve`, and
  `Papers.arxiv_2210_09044.spectral_shiftedStateResolvent_mulVec`: preconditioned state solves
  `u_ℓ = L⁻¹ y_ℓ` and `u_{i,ℓ} = (α L + λ_i I)⁻¹ u_ℓ`.
* `Papers.arxiv_2210_09044.posteriorMean_eq_closedForm` and
  `Papers.arxiv_2210_09044.posteriorMean_eq_closedForm_of_linearIndependent`: closed-form
  Kronecker expression for `θ̄`.
* `Papers.arxiv_2210_09044.mixedSensitivityMatrix_mulVec_posteriorMean_eq`,
  `Papers.arxiv_2210_09044.updatedOptimalController`,
  `Papers.arxiv_2210_09044.map_updatedController_gibbsPosterior`,
  `Papers.arxiv_2210_09044.integral_updatedController_gibbsPosterior_apply`, and
  `Papers.arxiv_2210_09044.exists_hdsa_optimal_solution_update`: Kronecker-free `B θ̄`,
  stochastic controller pushforward law `U = z̃ + ∇_θ F(0) Θ`, and end-to-end HDSA update.
* `Papers.arxiv_2210_09044.posteriorMean_inr_eq_zero_of_unique_eq_zTilde`,
  `Papers.arxiv_2210_09044.posteriorMean_inl_eq_of_unique_eq_zTilde`,
  `Papers.arxiv_2210_09044.discrepancyEval_posteriorMean_eq_of_unique_eq_zTilde`,
  `Papers.arxiv_2210_09044.mixedSensitivityMatrix_mulVec_posteriorMean_eq_of_unique_eq_zTilde`,
  and `Papers.arxiv_2210_09044.updatedOptimalController_indep_zeta_of_unique_eq_zTilde`:
  repaired `N = 1`, `z₁ = z̃` invariance theorems.

## Source correspondence

* `main.tex` (`arXiv:2210.09044v3`): Section 4 intro (lines
  193–206), Figure 1, Section 4.3 Stage 3 (lines 376–427),
  Section 4.4 Eq. `\eqref{eqn:B_thetabar}` (lines 428–438), and Section 6.2 (lines 581, 586).

## Formalization Notes

* Section 6.2 (`main.tex` line 581) asserts that `ζ` is immaterial whenever `N = 1`; this holds
  when the single sample is `z₁ = z̃` (line 586), as formalized in the `N = 1` invariance theorems
  below.
-/

public section

namespace Papers.arxiv_2210_09044

open Matrix MeasureTheory ProbabilityTheory
open scoped Topology

section PrivateHelpers

private theorem dotProduct_symm_mulVec_comm {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : S.IsSymm) (u v : κ → ℝ) :
    u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]

private theorem inv_mulVec_cancel_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosDef) (v : κ → ℝ) : S⁻¹ *ᵥ (S *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit, Matrix.one_mulVec]

private theorem mulVec_inv_cancel_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosDef) (v : κ → ℝ) : S *ᵥ (S⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS.det_pos.ne'.isUnit, Matrix.one_mulVec]

private theorem toEuclideanLin_ofLp {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A x

end PrivateHelpers

section TransposeObservationAndWeights

variable {ιm ιn ιN : Type*}

/-- Single-sample summand `[y ; y ⊗ M_z z]` of `Aᵀ b` (`main.tex` lines 378–386). -/
def obsTransposeTerm [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (y : ιm → ℝ) :
    ParamIdx ιm ιn → ℝ := Sum.elim y (fun ir ↦ y ir.1 * (M_z *ᵥ z) ir.2)

theorem obsTransposeTerm_def [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (y : ιm → ℝ) :
    obsTransposeTerm M_z z y = Sum.elim y (fun ir ↦ y ir.1 * (M_z *ᵥ z) ir.2) := by rfl

@[simp, grind =]
theorem obsTransposeTerm_apply_inl [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ)
    (y : ιm → ℝ) (r : ιm) : obsTransposeTerm M_z z y (Sum.inl r) = y r := by rfl

@[simp, grind =]
theorem obsTransposeTerm_apply_inr [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ)
    (y : ιm → ℝ) (ir : ιm × ιn) :
    obsTransposeTerm M_z z y (Sum.inr ir) = y ir.1 * (M_z *ᵥ z) ir.2 := by rfl

/-- Exact transpose contraction `Aᵀ b = ∑ l, obsTransposeTerm M_z (zData l) (yData l)`. -/
theorem obsMatrix_transpose_mulVec_stackedObs [Fintype ιm] [Fintype ιn] [Fintype ιN]
    (M_z : Matrix ιn ιn ℝ) (zData : ιN → ιn → ℝ) (yData : ιN → ιm → ℝ) :
    (obsMatrix ιm M_z zData)ᵀ *ᵥ stackedObs yData =
      ∑ l : ιN, obsTransposeTerm M_z (zData l) (yData l) := by
  classical
  ext p; rcases p with r | ⟨r, k⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
      obsMatrix_inl, stackedObs_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_apply, obsTransposeTerm_apply_inl]
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
      obsMatrix_inr, stackedObs_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_apply, obsTransposeTerm_apply_inr]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Posterior mean scalar weight `a_ℓ = 1 - ζ⁻² z̃ᵀ M_z (z_ℓ - z̃)` (`main.tex` line 420). -/
noncomputable def postWeightA [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ)
    (zData : ιN → ιn → ℝ) (ζ : ℝ) (l : ιN) : ℝ :=
  1 - ζ⁻¹ ^ 2 * (zTilde ⬝ᵥ (M_z *ᵥ (zData l - zTilde)))

theorem postWeightA_def [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ)
    (zData : ιN → ιn → ℝ) (ζ : ℝ) : postWeightA M_z zTilde zData ζ =
      fun l ↦ 1 - ζ⁻¹ ^ 2 * (zTilde ⬝ᵥ (M_z *ᵥ (zData l - zTilde))) := by rfl

@[simp, grind =]
theorem postWeightA_apply [Fintype ιn] (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ)
    (zData : ιN → ιn → ℝ) (ζ : ℝ) (l : ιN) :
    postWeightA M_z zTilde zData ζ l = 1 - ζ⁻¹ ^ 2 * (zTilde ⬝ᵥ (M_z *ᵥ (zData l - zTilde))) := by
  rfl

/-- Posterior mean scalar weight `b_{i,ℓ} = ζ⁻² (z_ℓ - z̃)ᵀ M_z Z g_i + (eᵀ g_i) a_ℓ`. -/
noncomputable def postWeightB [Fintype ιn] [Fintype ιN] [DecidableEq ιN]
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i l : ιN) : ℝ :=
  ζ⁻¹ ^ 2 * ((zData l - zTilde) ⬝ᵥ (M_z *ᵥ (controllerDataMatrix zData *ᵥ gramEigenvec hG i))) +
    (onesVec ιN ⬝ᵥ gramEigenvec hG i) * postWeightA M_z zTilde zData ζ l

theorem postWeightB_def [Fintype ιn] [Fintype ιN] [DecidableEq ιN]
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i l : ιN) :
    postWeightB hG i l = ζ⁻¹ ^ 2 *
        ((zData l - zTilde) ⬝ᵥ (M_z *ᵥ (controllerDataMatrix zData *ᵥ gramEigenvec hG i))) +
      (onesVec ιN ⬝ᵥ gramEigenvec hG i) * postWeightA M_z zTilde zData ζ l := by rfl

/-- Algebraic identity `s_i + ζ⁻² w_iᵀ M_z z_ℓ = b_{i,ℓ}` for symmetric `M_z`. -/
theorem gsvdS_add_eq_postWeightB [Fintype ιn] [Fintype ιN] [DecidableEq ιN]
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hMz : M_z.IsSymm) (i l : ιN) :
    gsvdS hG i + ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zData l)) = postWeightB hG i l := by
  have h1 : gsvdW hG i ⬝ᵥ (M_z *ᵥ zData l) - gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde) =
      gsvdW hG i ⬝ᵥ (M_z *ᵥ (zData l - zTilde)) := by rw [Matrix.mulVec_sub, dotProduct_sub]
  have h2 : gsvdW hG i ⬝ᵥ (M_z *ᵥ (zData l - zTilde)) =
      (zData l - zTilde) ⬝ᵥ (M_z *ᵥ (controllerDataMatrix zData *ᵥ gramEigenvec hG i)) -
        (onesVec ιN ⬝ᵥ gramEigenvec hG i) * (zTilde ⬝ᵥ (M_z *ᵥ (zData l - zTilde))) := by
    rw [gsvdW_def, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_symm_mulVec_comm hMz (controllerDataMatrix zData *ᵥ gramEigenvec hG i)]
  rw [gsvdS_apply, postWeightB_def, postWeightA_apply]
  linear_combination ζ⁻¹ ^ 2 * h1 + ζ⁻¹ ^ 2 * h2

/-- Spectral weight identity `b_{i,ℓ} = λ_i g_{i,ℓ}` from `G g_i = λ_i g_i`. -/
theorem postWeightB_eq_gramEigenval_mul [Fintype ιn] [Fintype ιN] [DecidableEq ιN]
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hMz : M_z.IsSymm) (i l : ιN) :
    postWeightB hG i l = gramEigenval hG i * gramEigenvec hG i l := by
  have hEig := congrFun (controllerGram_mulVec_gramEigenvec hG i) l
  rw [Pi.smul_apply, smul_eq_mul] at hEig
  have hW : ∑ l' : ιN, gramEigenvec hG i l' • (zData l' - zTilde) = gsvdW hG i := by
    rw [← centeredControllerMatrix_mulVec_gramEigenvec hG i]; ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change _ = ∑ l' : ιN, centeredControllerMatrix zTilde zData k l' * gramEigenvec hG i l'
    exact Finset.sum_congr rfl fun l' _ ↦ by
      rw [centeredControllerMatrix_apply, Pi.sub_apply, mul_comm]
  have hLHS : (controllerGram M_z zTilde zData ζ *ᵥ gramEigenvec hG i) l = postWeightB hG i l := by
    change (∑ l' : ιN, controllerGram M_z zTilde zData ζ l l' * gramEigenvec hG i l') = _
    simp only [controllerGram_apply, add_mul, one_mul, Finset.sum_add_distrib]
    have hdot : ∑ l' : ιN, ζ⁻¹ ^ 2 * ((zData l - zTilde) ⬝ᵥ (M_z *ᵥ (zData l' - zTilde))) *
        gramEigenvec hG i l' = ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ (zData l - zTilde))) := by
      rw [dotProduct_symm_mulVec_comm hMz, ← hW, Matrix.mulVec_sum, dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have h1 : ∑ l' : ιN, gramEigenvec hG i l' = onesVec ιN ⬝ᵥ gramEigenvec hG i := by
      simp [dotProduct]
    rw [hdot, h1, Matrix.mulVec_sub, dotProduct_sub, ← gsvdS_add_eq_postWeightB hG hMz i l,
      gsvdS_apply]; ring
  rw [← hLHS, hEig]

/-- Prior-preconditioned state solve `u_ℓ = L⁻¹ y_ℓ` (`main.tex` line 424). -/
noncomputable def priorStateSolve [Fintype ιm] [DecidableEq ιm]
    (L : Matrix ιm ιm ℝ) (yData : ιN → ιm → ℝ) (l : ιN) : ιm → ℝ := L⁻¹ *ᵥ yData l

theorem priorStateSolve_def [Fintype ιm] [DecidableEq ιm]
    (L : Matrix ιm ιm ℝ) (yData : ιN → ιm → ℝ) (l : ιN) :
    priorStateSolve L yData l = L⁻¹ *ᵥ yData l := by rfl

@[simp, grind =]
theorem priorStateSolve_apply [Fintype ιm] [DecidableEq ιm]
    (L : Matrix ιm ιm ℝ) (yData : ιN → ιm → ℝ) (l : ιN) (r : ιm) :
    priorStateSolve L yData l r = (L⁻¹ *ᵥ yData l) r := by rfl

/-- Shifted state operator `α L + λ_i I` (`main.tex` line 424). -/
noncomputable def shiftedStateOperator [DecidableEq ιm] [Fintype ιn]
    [Fintype ιN] [DecidableEq ιN] {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    {zData : ιN → ιn → ℝ} {ζ : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (L : Matrix ιm ιm ℝ) (α : ℝ) (i : ιN) : Matrix ιm ιm ℝ :=
  α • L + gramEigenval hG i • 1

theorem shiftedStateOperator_def [DecidableEq ιm] [Fintype ιn]
    [Fintype ιN] [DecidableEq ιN] {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    {zData : ιN → ιn → ℝ} {ζ : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (L : Matrix ιm ιm ℝ) (α : ℝ) (i : ιN) :
    shiftedStateOperator hG L α i = α • L + gramEigenval hG i • 1 := by rfl

/-- Positive definiteness of `α L + λ_i I` when `L` is positive definite and `0 ≤ α`. -/
theorem shiftedStateOperator_posDef [DecidableEq ιm] [Fintype ιn]
    [Fintype ιN] [DecidableEq ιN] {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    {zData : ιN → ιn → ℝ} {ζ : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    {L : Matrix ιm ιm ℝ} (hL : L.PosDef) {α : ℝ} (hα : 0 ≤ α) (i : ιN) :
    (shiftedStateOperator hG L α i).PosDef := by
  rw [shiftedStateOperator_def]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simpa using Matrix.PosDef.one.smul (gramEigenval_pos hG i)
  · exact (hL.smul hα_pos).add (Matrix.PosDef.one.smul (gramEigenval_pos hG i))

/-- Shifted state solve `u_{i,ℓ} = (α L + λ_i I)⁻¹ u_ℓ` (`main.tex` line 424). -/
noncomputable def shiftedStateSolve [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [Fintype ιN] [DecidableEq ιN] {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    {zData : ιN → ιn → ℝ} {ζ : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (L : Matrix ιm ιm ℝ) (yData : ιN → ιm → ℝ) (α : ℝ) (i l : ιN) : ιm → ℝ :=
  (shiftedStateOperator hG L α i)⁻¹ *ᵥ priorStateSolve L yData l

theorem shiftedStateSolve_def [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [Fintype ιN] [DecidableEq ιN] {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    {zData : ιN → ιn → ℝ} {ζ : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (L : Matrix ιm ιm ℝ) (yData : ιN → ιm → ℝ) (α : ℝ) (i l : ιN) :
    shiftedStateSolve hG L yData α i l =
      (shiftedStateOperator hG L α i)⁻¹ *ᵥ priorStateSolve L yData l := by rfl

@[simp, grind =]
theorem shiftedStateSolve_apply [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [Fintype ιN] [DecidableEq ιN] {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ}
    {zData : ιN → ιn → ℝ} {ζ : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef)
    (L : Matrix ιm ιm ℝ) (yData : ιN → ιm → ℝ) (α : ℝ) (i l : ιN) (r : ιm) :
    shiftedStateSolve hG L yData α i l r =
      ((shiftedStateOperator hG L α i)⁻¹ *ᵥ priorStateSolve L yData l) r := by rfl

end TransposeObservationAndWeights

section ClosedFormPosteriorMean

variable {ιm ιn ιN : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [Fintype ιN]

/-- Spectral resolvent identity expressing the sum over state eigenmodes `l_j` as
`(α L + λ_i I)⁻¹ L⁻¹ y`. -/
theorem spectral_shiftedStateResolvent_mulVec [DecidableEq ιN] {M_z : Matrix ιn ιn ℝ}
    {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) {L : Matrix ιm ιm ℝ} (hL : L.PosDef)
    {α : ℝ} (hα : 0 ≤ α) (i : ιN) (y : ιm → ℝ) :
    (∑ j : ιm, (1 / ((gramEigenval hG i + α * stateEigenval hL j) * stateEigenval hL j)) •
        ((stateEigenvec hL j ⬝ᵥ y) • stateEigenvec hL j)) =
      (shiftedStateOperator hG L α i)⁻¹ *ᵥ (L⁻¹ *ᵥ y) := by
  let S := shiftedStateOperator hG L α i
  let lhs : ιm → ℝ := ∑ j : ιm,
    (1 / ((gramEigenval hG i + α * stateEigenval hL j) * stateEigenval hL j)) •
      ((stateEigenvec hL j ⬝ᵥ y) • stateEigenvec hL j)
  have hS_eig : ∀ j : ιm, S *ᵥ stateEigenvec hL j =
      (gramEigenval hG i + α * stateEigenval hL j) • stateEigenvec hL j := fun j ↦ by
    rw [show S = α • L + gramEigenval hG i • 1 from shiftedStateOperator_def hG L α i,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      mulVec_stateEigenvec hL j, smul_smul, add_smul, add_comm]
  have hS_lhs : S *ᵥ lhs = ∑ j : ιm,
      (stateEigenval hL j)⁻¹ • ((stateEigenvec hL j ⬝ᵥ y) • stateEigenvec hL j) := by
    dsimp only [lhs]; rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlam := gramEigenval_pos hG i; have hrho := stateEigenval_pos hL j
    have hden : gramEigenval hG i + α * stateEigenval hL j ≠ 0 := by positivity
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hS_eig j, smul_comm, smul_smul, smul_smul,
      smul_smul (stateEigenval hL j)⁻¹]
    congr 1; field_simp [hlam.ne', hrho.ne', hden]
  have hL_S_lhs : L *ᵥ (S *ᵥ lhs) = y := by
    rw [hS_lhs, Matrix.mulVec_sum]
    rw [show ∑ j : ιm, L *ᵥ ((stateEigenval hL j)⁻¹ •
        ((stateEigenvec hL j ⬝ᵥ y) • stateEigenvec hL j)) =
        ∑ j : ιm, (stateEigenvec hL j ⬝ᵥ y) • stateEigenvec hL j from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, mulVec_stateEigenvec hL j, smul_comm,
          smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (stateEigenval_pos hL j).ne', mul_one]]
    ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ r' : ιm, (∑ j : ιm, stateEigenvec hL j r * stateEigenvec hL j r') * y r'
    · refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [sum_stateEigenvec_mul hL]
  have hS_eq : S *ᵥ lhs = L⁻¹ *ᵥ y := by rw [← hL_S_lhs, inv_mulVec_cancel_of_posDef hL]
  rw [← hS_eq, inv_mulVec_cancel_of_posDef (shiftedStateOperator_posDef hG hL hα i)]

omit [Fintype ιN] in
/-- Block action of `M_θ⁻¹` on `obsTransposeTerm M_z (zData l) (yData l)`. -/
theorem priorPrecision_inv_mulVec_obsTransposeTerm [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ} (hL : L.PosDef) (hMz : M_z.PosDef)
    (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) (yData : ιN → ιm → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0)
    (l : ιN) :
    (priorPrecision L M_z zTilde ζ)⁻¹ *ᵥ obsTransposeTerm M_z (zData l) (yData l) =
      Sum.elim (postWeightA M_z zTilde zData ζ l • priorStateSolve L yData l)
        (fun ir ↦ priorStateSolve L yData l ir.1 * (ζ⁻¹ ^ 2 * (zData l - zTilde) ir.2)) := by
  let u := priorStateSolve L yData l
  let a := postWeightA M_z zTilde zData ζ l
  let rhs : ParamIdx ιm ιn → ℝ :=
    Sum.elim (a • u) (fun ir ↦ u ir.1 * (ζ⁻¹ ^ 2 * (zData l - zTilde) ir.2))
  have hLu : L *ᵥ u = yData l := by
    dsimp only [u]; rw [priorStateSolve_def]; exact mulVec_inv_cancel_of_posDef hL _
  have ha : a + ζ⁻¹ ^ 2 * ((M_z *ᵥ zTilde) ⬝ᵥ (zData l - zTilde)) = 1 := by
    dsimp only [a]
    rw [postWeightA_apply, dotProduct_symm_mulVec_comm hMz.isHermitian.isSymm zTilde,
      dotProduct_comm (M_z *ᵥ zTilde)]
    ring
  have hmul : priorPrecision L M_z zTilde ζ *ᵥ rhs = obsTransposeTerm M_z (zData l) (yData l) := by
    ext p; change (∑ q : ParamIdx ιm ιn, priorPrecision L M_z zTilde ζ p q * rhs q) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rcases p with r | ⟨r, k⟩
    · simp only [priorPrecision_apply_inl_inl, priorPrecision_apply_inl_inr, rhs, Sum.elim_inl,
        Sum.elim_inr, Pi.smul_apply, smul_eq_mul, obsTransposeTerm_apply_inl]
      have h1 : (∑ r' : ιm, L r r' * (a * u r')) = a * (L *ᵥ u) r := by
        change _ = a * ∑ r', L r r' * u r'; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ r' : ιm, ∑ s' : ιn, L r r' * (M_z *ᵥ zTilde) s' *
          (u r' * (ζ⁻¹ ^ 2 * (zData l - zTilde) s'))) =
          (L *ᵥ u) r * (ζ⁻¹ ^ 2 * ((M_z *ᵥ zTilde) ⬝ᵥ (zData l - zTilde))) := by
        change _ = (∑ r', L r r' * u r') *
          (ζ⁻¹ ^ 2 * ∑ s', (M_z *ᵥ zTilde) s' * (zData l - zTilde) s')
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2, hLu]; linear_combination yData l r * ha
    · simp only [priorPrecision_apply_inr_inl, priorPrecision_apply_inr_inr, rhs, Sum.elim_inl,
        Sum.elim_inr, Pi.smul_apply, smul_eq_mul, obsTransposeTerm_apply_inr]
      have h1 : (∑ r' : ιm, L r r' * (M_z *ᵥ zTilde) k * (a * u r')) =
          (L *ᵥ u) r * (a * (M_z *ᵥ zTilde) k) := by
        change _ = (∑ r', L r r' * u r') * _; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2_fix : (∑ r' : ιm, ∑ s' : ιn,
          L r r' * (ζ ^ 2 * M_z k s' + (M_z *ᵥ zTilde) k * (M_z *ᵥ zTilde) s') *
            (u r' * (ζ⁻¹ ^ 2 * (zData l - zTilde) s'))) =
          (L *ᵥ u) r * ((ζ ^ 2 * ζ⁻¹ ^ 2) * (M_z *ᵥ (zData l - zTilde)) k +
            (M_z *ᵥ zTilde) k * (ζ⁻¹ ^ 2 * ((M_z *ᵥ zTilde) ⬝ᵥ (zData l - zTilde)))) := by
        change _ = (∑ r', L r r' * u r') * ((ζ ^ 2 * ζ⁻¹ ^ 2) *
            ∑ s', M_z k s' * (zData l - zTilde) s' +
          (M_z *ᵥ zTilde) k * (ζ⁻¹ ^ 2 * ∑ s', (M_z *ᵥ zTilde) s' * (zData l - zTilde) s'))
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        rw [show ∑ s' : ιn, L r _ * (ζ ^ 2 * M_z k s' + (M_z *ᵥ zTilde) k * (M_z *ᵥ zTilde) s') *
            (u _ * (ζ⁻¹ ^ 2 * (zData l - zTilde) s')) =
            ∑ s' : ιn, (L r _ * u _ * (ζ ^ 2 * ζ⁻¹ ^ 2 * (M_z k s' * (zData l - zTilde) s')) +
              L r _ * u _ * ((M_z *ᵥ zTilde) k * (ζ⁻¹ ^ 2 *
                ((M_z *ᵥ zTilde) s' * (zData l - zTilde) s')))) from
          Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
      have hζ2 : ζ ^ 2 * ζ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ, one_pow]
      have hM : (M_z *ᵥ zTilde) k + (M_z *ᵥ (zData l - zTilde)) k = (M_z *ᵥ zData l) k := by
        rw [Matrix.mulVec_sub, Pi.sub_apply, add_sub_cancel]
      rw [h1, h2_fix, hLu, hζ2, one_mul, ← mul_add]; congr 1
      linear_combination (M_z *ᵥ zTilde) k * ha + hM
  rw [← hmul]; exact inv_mulVec_cancel_of_posDef (priorPrecision_posDef hL hMz zTilde hζ) rhs

/-- Block action of the GSVD shrinkage matrix `Ψ D Ψᵀ` on `obsTransposeTerm`. -/
theorem gsvdShrinkage_mulVec_obsTransposeTerm [DecidableEq ιN] {M_z : Matrix ιn ιn ℝ}
    {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ α : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) {L : Matrix ιm ιm ℝ} (hL : L.PosDef)
    (hMz : M_z.IsSymm) (hα : 0 ≤ α) (yData : ιN → ιm → ℝ) (l : ιN) :
    (gsvdRight hG hL * gsvdWeightDiag hG hL α * (gsvdRight hG hL)ᵀ) *ᵥ
        obsTransposeTerm M_z (zData l) (yData l) =
      ∑ i : ιN, postWeightB hG i l •
        Sum.elim (gsvdS hG i • shiftedStateSolve hG L yData α i l)
          (fun ir ↦ shiftedStateSolve hG L yData α i l ir.1 * (ζ⁻¹ ^ 2 * gsvdW hG i ir.2)) := by
  let bObs := obsTransposeTerm M_z (zData l) (yData l)
  have hΨT : ∀ (i : ιN) (j : ιm), ((gsvdRight hG hL)ᵀ *ᵥ bObs) (i, j) =
      (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j)) *
        (stateEigenvec hL j ⬝ᵥ yData l) * postWeightB hG i l := fun i j ↦ by
    change (∑ p : ParamIdx ιm ιn, gsvdRight hG hL p (i, j) * bObs p) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [gsvdRight_apply_inl, gsvdRight_apply_inr, bObs, obsTransposeTerm_apply_inl,
      obsTransposeTerm_apply_inr]
    have hS_part : (∑ r : ιm, (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
          (gsvdS hG i * stateEigenvec hL j r)) * yData l r) =
        (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j)) *
          (stateEigenvec hL j ⬝ᵥ yData l) * gsvdS hG i := by
      change _ = _ * (∑ r : ιm, stateEigenvec hL j r * yData l r) * _
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hW_part : (∑ r : ιm, ∑ k : ιn,
          (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j) *
            (stateEigenvec hL j r * (ζ⁻¹ ^ 2 * gsvdW hG i k))) *
            (yData l r * (M_z *ᵥ zData l) k)) =
        (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j)) *
          (stateEigenvec hL j ⬝ᵥ yData l) * (ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zData l))) := by
      change _ = _ * (∑ r : ιm, stateEigenvec hL j r * yData l r) *
        (ζ⁻¹ ^ 2 * ∑ k : ιn, gsvdW hG i k * (M_z *ᵥ zData l) k)
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hS_part, hW_part, ← mul_add, gsvdS_add_eq_postWeightB hG hMz i l]
  have hDΨT : ∀ (i : ιN) (j : ιm),
      ((gsvdWeightDiag hG hL α * (gsvdRight hG hL)ᵀ) *ᵥ bObs) (i, j) =
        (gramEigenval hG i / (gramEigenval hG i + α * stateEigenval hL j)) *
          ((1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j)) *
            (stateEigenvec hL j ⬝ᵥ yData l) * postWeightB hG i l) := fun i j ↦ by
    rw [← Matrix.mulVec_mulVec]
    change ∑ kl : ιN × ιm, gsvdWeightDiag hG hL α (i, j) kl * ((gsvdRight hG hL)ᵀ *ᵥ bObs) kl = _
    simp only [gsvdWeightDiag_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hΨT]
  have hcoeff : ∀ (i : ιN) (j : ιm),
      (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j)) *
        ((gramEigenval hG i / (gramEigenval hG i + α * stateEigenval hL j)) *
          (1 / Real.sqrt (gramEigenval hG i * stateEigenval hL j))) =
      1 / ((gramEigenval hG i + α * stateEigenval hL j) * stateEigenval hL j) := fun i j ↦ by
    have hlam := gramEigenval_pos hG i; have hrho := stateEigenval_pos hL j
    have hden : gramEigenval hG i + α * stateEigenval hL j ≠ 0 := by positivity
    have hrt_sq := Real.mul_self_sqrt (mul_pos hlam hrho).le
    have hrt : Real.sqrt (gramEigenval hG i * stateEigenval hL j) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hlam hrho)).ne'
    field_simp [hlam.ne', hrho.ne', hden, hrt]
    rw [sq, hrt_sq]
  have hres : ∀ (i : ιN) (r : ιm),
      ∑ j : ιm, (1 / ((gramEigenval hG i + α * stateEigenval hL j) * stateEigenval hL j)) *
          ((stateEigenvec hL j ⬝ᵥ yData l) * stateEigenvec hL j r) =
        shiftedStateSolve hG L yData α i l r := fun i r ↦ by
    simpa [Finset.sum_apply, smul_eq_mul, mul_assoc, shiftedStateSolve_apply,
      priorStateSolve_def] using
      congrFun (spectral_shiftedStateResolvent_mulVec hG hL hα i (yData l)) r
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; ext p; rcases p with r | ⟨r, k⟩
  · change ∑ ij : ιN × ιm, gsvdRight hG hL (Sum.inl r) ij *
        ((gsvdWeightDiag hG hL α * (gsvdRight hG hL)ᵀ) *ᵥ bObs) ij = _
    simp only [Fintype.sum_prod_type, gsvdRight_apply_inl, hDΨT, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Sum.elim_inl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hres i r, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← hcoeff i j]; ring
  · change ∑ ij : ιN × ιm, gsvdRight hG hL (Sum.inr (r, k)) ij *
        ((gsvdWeightDiag hG hL α * (gsvdRight hG hL)ᵀ) *ᵥ bObs) ij = _
    simp only [Fintype.sum_prod_type, gsvdRight_apply_inr, hDΨT, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Sum.elim_inr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hres i r, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← hcoeff i j]; ring

/-- **Closed-Form Posterior Mean** (`main.tex` Section 4.3, line 400): expresses `θ̄` purely in
terms of the preconditioned state solves `u_ℓ = L⁻¹ y_ℓ` and `u_{i,ℓ} = (α L + λ_i I)⁻¹ u_ℓ`,
avoiding any matrix inversion in `ℝ^p`. -/
theorem posteriorMean_eq_closedForm [DecidableEq ιn] [DecidableEq ιN]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ}
    {ζ α : ℝ} (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef)
    (hMz : M_z.PosDef) (hζ : ζ ≠ 0) (hα : 0 < α) (yData : ιN → ιm → ℝ) :
    posteriorMean (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData) (stackedObs yData) α =
      α⁻¹ • ∑ l : ιN,
        (Sum.elim (postWeightA M_z zTilde zData ζ l • priorStateSolve L yData l)
          (fun ir ↦ priorStateSolve L yData l ir.1 * (ζ⁻¹ ^ 2 * (zData l - zTilde) ir.2)) -
         ∑ i : ιN, postWeightB hG i l •
           Sum.elim (gsvdS hG i • shiftedStateSolve hG L yData α i l)
             (fun ir ↦ shiftedStateSolve hG L yData α i l ir.1 *
               (ζ⁻¹ ^ 2 * gsvdW hG i ir.2))) := by
  rw [posteriorMean_def, posteriorCovariance_eq_priorInv_sub_gsvd hG hL hMz hζ hα,
    obsMatrix_transpose_mulVec_stackedObs, Matrix.sub_mulVec, Matrix.mulVec_sum,
    Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
  refine congrArg (α⁻¹ • ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [priorPrecision_inv_mulVec_obsTransposeTerm hL hMz zTilde zData yData hζ l,
    gsvdShrinkage_mulVec_obsTransposeTerm hG hL hMz.isHermitian.isSymm hα.le yData l]

/-- Closed-form posterior mean directly from Assumption 1 (`LinearIndependent ℝ zData`). -/
theorem posteriorMean_eq_closedForm_of_linearIndependent [DecidableEq ιn] [DecidableEq ιN]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ} (zTilde : ιn → ℝ) {zData : ιN → ιn → ℝ}
    {ζ α : ℝ} (hL : L.PosDef) (hMz : M_z.PosDef) (hz : LinearIndependent ℝ zData)
    (hζ : ζ ≠ 0) (hα : 0 < α) (yData : ιN → ιm → ℝ) :
    let hG := controllerGram_posDef hMz zTilde hz hζ
    posteriorMean (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData) (stackedObs yData) α =
      α⁻¹ • ∑ l : ιN,
        (Sum.elim (postWeightA M_z zTilde zData ζ l • priorStateSolve L yData l)
          (fun ir ↦ priorStateSolve L yData l ir.1 * (ζ⁻¹ ^ 2 * (zData l - zTilde) ir.2)) -
         ∑ i : ιN, postWeightB hG i l •
           Sum.elim (gsvdS hG i • shiftedStateSolve hG L yData α i l)
             (fun ir ↦ shiftedStateSolve hG L yData α i l ir.1 *
               (ζ⁻¹ ^ 2 * gsvdW hG i ir.2))) :=
  posteriorMean_eq_closedForm (controllerGram_posDef hMz zTilde hz hζ) hL hMz hζ hα yData

end ClosedFormPosteriorMean

section OptimalSolutionUpdateHelpers

variable {ιm ιn ιN : Type*} [Fintype ιm] [Fintype ιn] [Fintype ιN]

private theorem discrepancyMatrix_mulVec_priorTerm
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.IsSymm) (zTilde z : ιn → ℝ) (ζ : ℝ) (u : ιm → ℝ)
    (a : ℝ) (ha : a = 1 - ζ⁻¹ ^ 2 * (zTilde ⬝ᵥ (M_z *ᵥ (z - zTilde)))) :
    discrepancyMatrix ιm M_z zTilde *ᵥ
        Sum.elim (a • u) (fun ir ↦ u ir.1 * (ζ⁻¹ ^ 2 * (z - zTilde) ir.2)) = u := by
  ext r; rw [← discrepancyEval_def, discrepancyEval_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : ιn, (M_z *ᵥ zTilde) j * (u r * (ζ⁻¹ ^ 2 * (z - zTilde) j)) =
      (ζ⁻¹ ^ 2 * ((M_z *ᵥ zTilde) ⬝ᵥ (z - zTilde))) * u r := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, ← add_mul, ha, dotProduct_symm_mulVec_comm hMz zTilde (z - zTilde),
    dotProduct_comm (z - zTilde) (M_z *ᵥ zTilde)]; ring

private theorem discrepancyMatrix_mulVec_gsvdTerm [DecidableEq ιN]
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (i : ιN) (u : ιm → ℝ) :
    discrepancyMatrix ιm M_z zTilde *ᵥ
        Sum.elim (gsvdS hG i • u) (fun ir ↦ u ir.1 * (ζ⁻¹ ^ 2 * gsvdW hG i ir.2)) =
      (onesVec ιN ⬝ᵥ gramEigenvec hG i) • u := by
  ext r; rw [← discrepancyEval_def, discrepancyEval_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : ιn, (M_z *ᵥ zTilde) j * (u r * (ζ⁻¹ ^ 2 * gsvdW hG i j)) =
      (ζ⁻¹ ^ 2 * (gsvdW hG i ⬝ᵥ (M_z *ᵥ zTilde))) * u r := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, ← add_mul, gsvdS_apply]; ring

private theorem gradUCrossKron_mulVec_scaledTensor
    (J : (ιm → ℝ) → (ιn → ℝ) → ℝ) (M_z : Matrix ιn ιn ℝ) (u₀ : ιm → ℝ) (z : ιn → ℝ)
    (θ₀ v : ιm → ℝ) (w : ιn → ℝ) (c : ℝ) :
    gradUCrossKron J M_z u₀ z *ᵥ Sum.elim θ₀ (fun ir ↦ v ir.1 * (c * w ir.2)) =
      ((gradU J u₀ z ⬝ᵥ v) * c) • (M_z *ᵥ w) := by
  have heq : (fun ir : ιm × ιn ↦ v ir.1 * (c * w ir.2)) =
      fun ir : ιm × ιn ↦ v ir.1 * (c • w) ir.2 := rfl
  rw [heq, gradUCrossKron_mulVec_tensor J M_z u₀ z θ₀ v (c • w), Matrix.mulVec_smul, smul_smul]

end OptimalSolutionUpdateHelpers

section OptimalSolutionUpdateAndPushforward

variable {ιm ιn ιN : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
  [Fintype ιN]

/-- **Kronecker-Free Formula for `B θ̄`** (`main.tex` Section 4.4, Eq. `\eqref{eqn:B_thetabar}`,
lines 432–436): computes the mixed sensitivity action on the posterior mean solely via `ℝ^m` and
`ℝ^n` operators. -/
theorem mixedSensitivityMatrix_mulVec_posteriorMean_eq [DecidableEq ιN]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ}
    {ζ α : ℝ} (hJ : ContDiffAt ℝ 2 (Function.uncurry J) (STilde zTilde, zTilde))
    (hS : DifferentiableAt ℝ STilde zTilde) (hcross : crossZU J (STilde zTilde) zTilde = 0)
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hL : L.PosDef) (hMz : M_z.PosDef)
    (hζ : ζ ≠ 0) (hα : 0 < α) (yData : ιN → ιm → ℝ) :
    let uTilde := STilde zTilde
    mixedSensitivityMatrix J STilde M_z zTilde *ᵥ
        posteriorMean (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData)
          (stackedObs yData) α =
      α⁻¹ • ((jacZ STilde zTilde)ᵀ *ᵥ (hessUU J uTilde zTilde *ᵥ
        ∑ l : ιN, (priorStateSolve L yData l -
          ∑ i : ιN, (postWeightB hG i l * (onesVec ιN ⬝ᵥ gramEigenvec hG i)) •
            shiftedStateSolve hG L yData α i l))) +
      α⁻¹ • ∑ l : ιN, ((gradU J uTilde zTilde ⬝ᵥ priorStateSolve L yData l) * ζ⁻¹ ^ 2) •
        (M_z *ᵥ (zData l - zTilde)) -
      α⁻¹ • ∑ l : ιN, ∑ i : ιN,
        (postWeightB hG i l * (gradU J uTilde zTilde ⬝ᵥ shiftedStateSolve hG L yData α i l) *
          ζ⁻¹ ^ 2) • (M_z *ᵥ gsvdW hG i) := by
  intro uTilde
  have hMzSymm : M_z.IsSymm := hMz.isHermitian.isSymm
  let sumL : ιN → ParamIdx ιm ιn → ℝ := fun l ↦
    Sum.elim (postWeightA M_z zTilde zData ζ l • priorStateSolve L yData l)
      (fun ir ↦ priorStateSolve L yData l ir.1 * (ζ⁻¹ ^ 2 * (zData l - zTilde) ir.2)) -
    ∑ i : ιN, postWeightB hG i l •
      Sum.elim (gsvdS hG i • shiftedStateSolve hG L yData α i l)
        (fun ir ↦ shiftedStateSolve hG L yData α i l ir.1 * (ζ⁻¹ ^ 2 * gsvdW hG i ir.2))
  rw [posteriorMean_eq_closedForm hG hL hMz hζ hα yData,
    mixedSensitivityMatrix_eq_of_zero_cross hJ hS hMzSymm hcross,
    Matrix.mulVec_smul, Matrix.add_mulVec, smul_add]
  have hdisc : discrepancyMatrix ιm M_z zTilde *ᵥ ∑ l : ιN, sumL l =
      ∑ l : ιN, (priorStateSolve L yData l -
        ∑ i : ιN, (postWeightB hG i l * (onesVec ιN ⬝ᵥ gramEigenvec hG i)) •
          shiftedStateSolve hG L yData α i l) := by
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mulVec_sub, discrepancyMatrix_mulVec_priorTerm hMzSymm zTilde (zData l) ζ
      (priorStateSolve L yData l) (postWeightA M_z zTilde zData ζ l)
      (postWeightA_apply M_z zTilde zData ζ l), Matrix.mulVec_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, discrepancyMatrix_mulVec_gsvdTerm hG i, smul_smul]
  have hgrad : gradUCrossKron J M_z uTilde zTilde *ᵥ ∑ l : ιN, sumL l =
      (∑ l : ιN, ((gradU J uTilde zTilde ⬝ᵥ priorStateSolve L yData l) * ζ⁻¹ ^ 2) •
        (M_z *ᵥ (zData l - zTilde))) -
      (∑ l : ιN, ∑ i : ιN, (postWeightB hG i l *
        (gradU J uTilde zTilde ⬝ᵥ shiftedStateSolve hG L yData α i l) * ζ⁻¹ ^ 2) •
        (M_z *ᵥ gsvdW hG i)) := by
    rw [Matrix.mulVec_sum]
    have hgrad_l : ∀ l : ιN, gradUCrossKron J M_z uTilde zTilde *ᵥ sumL l =
        ((gradU J uTilde zTilde ⬝ᵥ priorStateSolve L yData l) * ζ⁻¹ ^ 2) •
          (M_z *ᵥ (zData l - zTilde)) -
        ∑ i : ιN, (postWeightB hG i l *
          (gradU J uTilde zTilde ⬝ᵥ shiftedStateSolve hG L yData α i l) * ζ⁻¹ ^ 2) •
          (M_z *ᵥ gsvdW hG i) := fun l ↦ by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sum]; congr 1
      · exact gradUCrossKron_mulVec_scaledTensor J M_z uTilde zTilde _
          (priorStateSolve L yData l) (zData l - zTilde) (ζ⁻¹ ^ 2)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_smul, gradUCrossKron_mulVec_scaledTensor, smul_smul, mul_assoc]
    simp_rw [hgrad_l]; rw [Finset.sum_sub_distrib]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdisc, hgrad, smul_sub, ← add_sub_assoc]

/-- Updated optimal controller `z̄ = z̃ - H⁻¹ (B θ̄)` (`main.tex` line 430, Figure 1). -/
noncomputable def updatedOptimalController (J : (ιm → ℝ) → (ιn → ℝ) → ℝ)
    (STilde : (ιn → ℝ) → (ιm → ℝ)) (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ)
    (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) (yData : ιN → ιm → ℝ) (ζ α : ℝ) : ιn → ℝ :=
  zTilde - (hessZZ J STilde M_z zTilde 0)⁻¹ *ᵥ
    (mixedSensitivityMatrix J STilde M_z zTilde *ᵥ
      posteriorMean (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData) (stackedObs yData) α)

theorem updatedOptimalController_def (J : (ιm → ℝ) → (ιn → ℝ) → ℝ)
    (STilde : (ιn → ℝ) → (ιm → ℝ)) (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ)
    (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) (yData : ιN → ιm → ℝ) (ζ α : ℝ) :
    updatedOptimalController J STilde L M_z zTilde zData yData ζ α =
      zTilde - (hessZZ J STilde M_z zTilde 0)⁻¹ *ᵥ
        (mixedSensitivityMatrix J STilde M_z zTilde *ᵥ
          posteriorMean (priorPrecision L M_z zTilde ζ)
            (obsMatrix ιm M_z zData) (stackedObs yData) α) := by rfl

@[simp, grind =]
theorem updatedOptimalController_apply (J : (ιm → ℝ) → (ιn → ℝ) → ℝ)
    (STilde : (ιn → ℝ) → (ιm → ℝ)) (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ)
    (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ) (yData : ιN → ιm → ℝ) (ζ α : ℝ) (j : ιn) :
    updatedOptimalController J STilde L M_z zTilde zData yData ζ α j =
      zTilde j - ((hessZZ J STilde M_z zTilde 0)⁻¹ *ᵥ
        (mixedSensitivityMatrix J STilde M_z zTilde *ᵥ
          posteriorMean (priorPrecision L M_z zTilde ζ)
            (obsMatrix ιm M_z zData) (stackedObs yData) α)) j := by rfl

/-- **Stochastic Controller Pushforward Law** (`main.tex` lines 194–198, Figure 1): pushing the
Gibbs posterior of `Θ` forward by `θ ↦ z̃ - H⁻¹ B θ` yields a multivariate Gaussian measure
centered at `updatedOptimalController` with covariance `(H⁻¹ B) Σ (H⁻¹ B)ᵀ`. -/
theorem map_updatedController_gibbsPosterior (J : (ιm → ℝ) → (ιn → ℝ) → ℝ)
    (STilde : (ιn → ℝ) → (ιm → ℝ)) {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ)
    (yData : ιN → ιm → ℝ) {ζ α : ℝ} (hζ : ζ ≠ 0) (hα : 0 < α) :
    let Mθ := priorPrecision L M_z zTilde ζ
    let A := obsMatrix ιm M_z zData
    let b := stackedObs yData
    let K := (hessZZ J STilde M_z zTilde 0)⁻¹ * mixedSensitivityMatrix J STilde M_z zTilde
    (ProbabilityTheory.gibbsPosterior (ProbabilityTheory.multivariateGaussian 0 Mθ⁻¹)
        (likelihoodPotential A b α)).map
        (fun θ ↦ WithLp.toLp 2 zTilde - Matrix.toEuclideanLin K θ) =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (updatedOptimalController J STilde L M_z zTilde zData yData ζ α))
        (K * posteriorCovariance Mθ A α * Kᵀ) := by
  intro Mθ A b K
  have hMθ : Mθ.PosDef := priorPrecision_posDef hL hMz zTilde hζ
  have hS : (posteriorCovariance Mθ A α).PosSemidef :=
    (posteriorCovariance_posDef hMθ hα A).posSemidef
  rw [gibbsPosterior_prior_eq_multivariateGaussian hMθ hα A b]
  have hfun : (fun θ : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
        WithLp.toLp 2 zTilde - Matrix.toEuclideanLin K θ) =
      fun θ ↦ Matrix.toEuclideanLin (-K) θ + WithLp.toLp 2 zTilde := by
    funext θ; rw [map_neg, LinearMap.neg_apply, sub_eq_neg_add]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ hS (-K) (WithLp.toLp 2 zTilde)]
  congr 1
  · ext j
    rw [PiLp.add_apply, map_neg, LinearMap.neg_apply, PiLp.neg_apply, toEuclideanLin_ofLp,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    dsimp only [K]; rw [← Matrix.mulVec_mulVec, updatedOptimalController_apply, sub_eq_neg_add]
  · simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg]

/-- **Posterior Expectation of the Stochastic Controller** (`main.tex` lines 196–198): the
coordinate expectation of `U = z̃ - H⁻¹ B Θ` under the Gibbs posterior equals
`updatedOptimalController`. -/
theorem integral_updatedController_gibbsPosterior_apply (J : (ιm → ℝ) → (ιn → ℝ) → ℝ)
    (STilde : (ιn → ℝ) → (ιm → ℝ)) {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) (zData : ιN → ιn → ℝ)
    (yData : ιN → ιm → ℝ) {ζ α : ℝ} (hζ : ζ ≠ 0) (hα : 0 < α) (j : ιn) :
    let Mθ := priorPrecision L M_z zTilde ζ
    let A := obsMatrix ιm M_z zData
    let b := stackedObs yData
    let K := (hessZZ J STilde M_z zTilde 0)⁻¹ * mixedSensitivityMatrix J STilde M_z zTilde
    ∫ θ, (WithLp.toLp 2 zTilde - Matrix.toEuclideanLin K θ).ofLp j
        ∂ProbabilityTheory.gibbsPosterior (ProbabilityTheory.multivariateGaussian 0 Mθ⁻¹)
          (likelihoodPotential A b α) =
      updatedOptimalController J STilde L M_z zTilde zData yData ζ α j := by
  intro Mθ A b K
  let f : EuclideanSpace ℝ (ParamIdx ιm ιn) → EuclideanSpace ℝ ιn :=
    fun θ ↦ WithLp.toLp 2 zTilde - Matrix.toEuclideanLin K θ
  have hf_meas : Measurable f :=
    (continuous_const.sub K.toEuclideanLin.toContinuousLinearMap.continuous).measurable
  have hg_int : AEStronglyMeasurable (fun u : EuclideanSpace ℝ ιn ↦ u.ofLp j)
      ((ProbabilityTheory.gibbsPosterior (ProbabilityTheory.multivariateGaussian 0 Mθ⁻¹)
        (likelihoodPotential A b α)).map f) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
  rw [← MeasureTheory.integral_map hf_meas.aemeasurable hg_int,
    map_updatedController_gibbsPosterior J STilde hL hMz zTilde zData yData hζ hα,
    TauCeti.Probability.integral_eval_multivariateGaussian]

/-- **End-to-End HDSA Optimal Solution Update Theorem** (`main.tex` Sections 3–4 & Figure 1):
under `C^2` regularity of `J` and `S̃`, first-order optimality, positive definiteness of `H`, `L`,
and `M_z`, `∇_{z,u} J = 0`, linear independence of `{z_ℓ}`, `ζ ≠ 0`, and `0 < α`, there exists a
local stationary solution map `F` around `θ = 0` whose sensitivity `∇_θ F(0) = -H⁻¹ B` pushes the
Gibbs posterior of `Θ` forward to the Gaussian optimal-controller law centered at
`updatedOptimalController`, which equals `z̃ + ∇_θ F(0) θ̄` and admits the Kronecker-free
closed-form expression of Eq. `\eqref{eqn:B_thetabar}`. -/
theorem exists_hdsa_optimal_solution_update [DecidableEq ιN]
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ}
    {ζ α : ℝ} (hJ : ContDiffAt ℝ 2 (Function.uncurry J) (STilde zTilde, zTilde))
    (hS : ContDiffAt ℝ 2 STilde zTilde) (hopt : gradZ J STilde M_z zTilde 0 = 0)
    (hH : (hessZZ J STilde M_z zTilde 0).PosDef)
    (hcross : crossZU J (STilde zTilde) zTilde = 0) (hL : L.PosDef) (hMz : M_z.PosDef)
    (hz : LinearIndependent ℝ zData) (hζ : ζ ≠ 0) (hα : 0 < α) (yData : ιN → ιm → ℝ) :
    let Mθ := priorPrecision L M_z zTilde ζ
    let A := obsMatrix ιm M_z zData
    let b := stackedObs yData
    let μPost := ProbabilityTheory.gibbsPosterior
      (ProbabilityTheory.multivariateGaussian 0 Mθ⁻¹) (likelihoodPotential A b α)
    let θbar := posteriorMean Mθ A b α
    let hG := controllerGram_posDef hMz zTilde hz hζ
    let H := hessZZ J STilde M_z zTilde 0
    let B := mixedSensitivityMatrix J STilde M_z zTilde
    let uTilde := STilde zTilde
    let rhsB := α⁻¹ • ((jacZ STilde zTilde)ᵀ *ᵥ (hessUU J uTilde zTilde *ᵥ
      ∑ l : ιN, (priorStateSolve L yData l -
        ∑ i : ιN, (postWeightB hG i l * (onesVec ιN ⬝ᵥ gramEigenvec hG i)) •
          shiftedStateSolve hG L yData α i l))) +
      α⁻¹ • ∑ l : ιN, ((gradU J uTilde zTilde ⬝ᵥ priorStateSolve L yData l) * ζ⁻¹ ^ 2) •
        (M_z *ᵥ (zData l - zTilde)) -
      α⁻¹ • ∑ l : ιN, ∑ i : ιN,
        (postWeightB hG i l * (gradU J uTilde zTilde ⬝ᵥ shiftedStateSolve hG L yData α i l) *
          ζ⁻¹ ^ 2) • (M_z *ᵥ gsvdW hG i)
    ∃ F : (ParamIdx ιm ιn → ℝ) → (ιn → ℝ), F 0 = zTilde ∧
      (∀ᶠ θ in 𝓝 0, gradZ J STilde M_z (F θ) θ = 0) ∧ jacZ F 0 = -(H⁻¹ * B) ∧
      μPost = ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 θbar)
        (posteriorCovariance Mθ A α) ∧
      μPost.map (fun θ ↦ WithLp.toLp 2 zTilde + Matrix.toEuclideanLin (jacZ F 0) θ) =
        ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 (updatedOptimalController J STilde L M_z zTilde zData yData ζ α))
          ((H⁻¹ * B) * posteriorCovariance Mθ A α * (H⁻¹ * B)ᵀ) ∧
      zTilde + jacZ F 0 *ᵥ θbar = updatedOptimalController J STilde L M_z zTilde zData yData ζ α ∧
      updatedOptimalController J STilde L M_z zTilde zData yData ζ α = zTilde - H⁻¹ *ᵥ rhsB ∧
      ∀ j : ιn, (∫ θ, (WithLp.toLp 2 zTilde + Matrix.toEuclideanLin (jacZ F 0) θ).ofLp j ∂μPost) =
        (zTilde - H⁻¹ *ᵥ rhsB) j := by
  intro Mθ A b μPost θbar hG H B uTilde rhsB
  obtain ⟨F, hF0, hFstat, _, _, hFfderiv⟩ := exists_local_optimal_solution_map
    (contDiffAt_perturbedObjectiveLp M_z hJ hS) hopt hH
  have hJac : jacZ F 0 = -(H⁻¹ * B) := fderiv_sensitivity_eq hFfderiv
  have hBθ := mixedSensitivityMatrix_mulVec_posteriorMean_eq hJ
    (hS.differentiableAt (by simp)) hcross hG hL hMz hζ hα yData
  have hupd : updatedOptimalController J STilde L M_z zTilde zData yData ζ α =
      zTilde - H⁻¹ *ᵥ rhsB := by
    rw [updatedOptimalController_def]; exact congrArg (fun v ↦ zTilde - H⁻¹ *ᵥ v) hBθ
  have hlin : (fun θ : EuclideanSpace ℝ (ParamIdx ιm ιn) ↦
        WithLp.toLp 2 zTilde + Matrix.toEuclideanLin (jacZ F 0) θ) =
      fun θ ↦ WithLp.toLp 2 zTilde - Matrix.toEuclideanLin (H⁻¹ * B) θ := by
    funext θ; rw [hJac, map_neg, LinearMap.neg_apply, sub_eq_add_neg]
  refine ⟨F, hF0, hFstat, hJac, ?_, ?_, ?_, hupd, ?_⟩
  · exact gibbsPosterior_prior_eq_multivariateGaussian (priorPrecision_posDef hL hMz zTilde hζ)
      hα A b
  · simpa only [hlin] using
      map_updatedController_gibbsPosterior J STilde hL hMz zTilde zData yData hζ hα
  · rw [hJac, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← sub_eq_add_neg,
      updatedOptimalController_def]
  · intro j
    have hlin' : ∀ θ : EuclideanSpace ℝ (ParamIdx ιm ιn),
        (WithLp.toLp 2 zTilde + Matrix.toEuclideanLin (jacZ F 0) θ).ofLp j =
          (WithLp.toLp 2 zTilde - Matrix.toEuclideanLin (H⁻¹ * B) θ).ofLp j :=
      fun θ ↦ congrArg (fun v : EuclideanSpace ℝ ιn ↦ v.ofLp j) (congrFun hlin θ)
    simp_rw [hlin']
    rw [integral_updatedController_gibbsPosterior_apply J STilde hL hMz zTilde zData yData hζ hα,
      hupd]

end OptimalSolutionUpdateAndPushforward

section OnePointInvarianceHelpers

variable {ιn ιN : Type*} [Fintype ιn] [Unique ιN]

private theorem controllerGram_eq_one_of_unique_eq_zTilde [DecidableEq ιN]
    (M_z : Matrix ιn ιn ℝ) {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ}
    (hz1 : zData default = zTilde) (ζ : ℝ) : controllerGram M_z zTilde zData ζ = 1 := by
  ext l l'; rw [Subsingleton.elim l default, Subsingleton.elim l' default]; simp [hz1]

private theorem gramEigenval_eq_one_of_unique_eq_zTilde [Fintype ιN] [DecidableEq ιN]
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hz1 : zData default = zTilde) :
    gramEigenval hG default = 1 := by
  have heig := congrFun (controllerGram_mulVec_gramEigenvec hG default) default
  rw [controllerGram_eq_one_of_unique_eq_zTilde M_z hz1 ζ, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul] at heig
  have hnorm : gramEigenvec hG default default * gramEigenvec hG default default = 1 := by
    simpa [dotProduct, Fintype.sum_unique] using gramEigenvec_dotProduct hG default default
  have hne : gramEigenvec hG default default ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hnorm; exact zero_ne_one hnorm
  exact mul_right_cancel₀ hne (by simpa [one_mul] using heig.symm)

private theorem gramEigenvec_sq_of_unique [Fintype ιN] [DecidableEq ιN]
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) :
    gramEigenvec hG default default ^ 2 = 1 := by
  simpa [dotProduct, Fintype.sum_unique, sq] using gramEigenvec_dotProduct hG default default

private theorem gsvdW_eq_zero_of_unique_eq_zTilde [Fintype ιN] [DecidableEq ιN]
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hz1 : zData default = zTilde) :
    gsvdW hG default = 0 := by
  rw [gsvdW_def, controllerDataMatrix_mulVec]; simp [dotProduct, hz1]

private theorem gsvdS_eq_gramEigenvec_of_unique_eq_zTilde [Fintype ιN] [DecidableEq ιN]
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} {ζ : ℝ}
    (hG : (controllerGram M_z zTilde zData ζ).PosDef) (hz1 : zData default = zTilde) :
    gsvdS hG default = gramEigenvec hG default default := by
  rw [gsvdS_apply, gsvdW_eq_zero_of_unique_eq_zTilde hG hz1]; simp [dotProduct]

end OnePointInvarianceHelpers

section OnePointInvarianceRepair

variable {ιm ιn ιN : Type*} [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
  [Fintype ιN] [Unique ιN]

/-- **Repaired `N = 1`, `z₁ = z̃` Slope Vanishing** (`main.tex` Section 6.2, lines 581 & 586):
when a single high-fidelity evaluation is performed at `z₁ = z̃`, all controller-interaction
parameters `θ̄_{i,j}` (`Sum.inr`) of the posterior mean vanish identically. -/
theorem posteriorMean_inr_eq_zero_of_unique_eq_zTilde {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} (hz1 : zData default = zTilde)
    (hL : L.PosDef) (hMz : M_z.PosDef) {ζ α : ℝ} (hζ : ζ ≠ 0) (hα : 0 < α)
    (yData : ιN → ιm → ℝ) (ir : ιm × ιn) :
    posteriorMean (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData)
      (stackedObs yData) α (Sum.inr ir) = 0 := by
  classical
  have hG : (controllerGram M_z zTilde zData ζ).PosDef := by
    rw [controllerGram_eq_one_of_unique_eq_zTilde M_z hz1 ζ]; exact Matrix.PosDef.one
  rw [posteriorMean_eq_closedForm hG hL hMz hζ hα yData]
  simp only [Fintype.sum_unique, Pi.smul_apply, Pi.sub_apply, Sum.elim_inr, smul_eq_mul,
    gsvdW_eq_zero_of_unique_eq_zTilde hG hz1, hz1, sub_self, Pi.zero_apply, mul_zero]

/-- **Repaired `N = 1`, `z₁ = z̃` Intercept Resolvent Identity** (`main.tex` Section 6.2,
lines 581 & 586): the intercept block of the posterior mean equals `(α L + I)⁻¹ y₁`, independent
of both `M_z` and `ζ`. -/
theorem posteriorMean_inl_eq_of_unique_eq_zTilde {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ} (hz1 : zData default = zTilde)
    (hL : L.PosDef) (hMz : M_z.PosDef) {ζ α : ℝ} (hζ : ζ ≠ 0) (hα : 0 < α)
    (yData : ιN → ιm → ℝ) (r : ιm) :
    posteriorMean (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData)
      (stackedObs yData) α (Sum.inl r) = ((α • L + 1)⁻¹ *ᵥ yData default) r := by
  classical
  have hG : (controllerGram M_z zTilde zData ζ).PosDef := by
    rw [controllerGram_eq_one_of_unique_eq_zTilde M_z hz1 ζ]; exact Matrix.PosDef.one
  have hG1 : gramEigenval hG default = 1 := gramEigenval_eq_one_of_unique_eq_zTilde hG hz1
  have hS_pos : (α • L + 1).PosDef := (hL.smul hα).add Matrix.PosDef.one
  have hb_eq : postWeightB hG default default = gramEigenvec hG default default := by
    rw [postWeightB_eq_gramEigenval_mul hG hMz.isHermitian.isSymm default default, hG1, one_mul]
  have ha_eq : postWeightA M_z zTilde zData ζ default = 1 := by simp [postWeightA_apply, hz1]
  have hShift_vec : shiftedStateSolve hG L yData α default default =
      (α • L + 1)⁻¹ *ᵥ (L⁻¹ *ᵥ yData default) := by
    rw [shiftedStateSolve_def, shiftedStateOperator_def, hG1, one_smul, priorStateSolve_def]
  have hvec : α⁻¹ • (L⁻¹ *ᵥ yData default - (α • L + 1)⁻¹ *ᵥ (L⁻¹ *ᵥ yData default)) =
      (α • L + 1)⁻¹ *ᵥ yData default := by
    rw [← inv_mulVec_cancel_of_posDef hS_pos (α⁻¹ • _)]
    congr 1; rw [Matrix.mulVec_smul, Matrix.mulVec_sub, mulVec_inv_cancel_of_posDef hS_pos,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, mulVec_inv_cancel_of_posDef hL,
      add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have hvec_r := congrFun hvec r
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hvec_r
  rw [posteriorMean_eq_closedForm hG hL hMz hζ hα yData]
  simpa only [Fintype.sum_unique, Pi.smul_apply, Pi.sub_apply, Sum.elim_inl, smul_eq_mul, ha_eq,
    one_smul, one_mul, hb_eq, gsvdS_eq_gramEigenvec_of_unique_eq_zTilde hG hz1, ← mul_assoc, ← sq,
    gramEigenvec_sq_of_unique hG, hShift_vec, priorStateSolve_def] using hvec_r

/-- **Repaired `N = 1`, `z₁ = z̃` Constant Discrepancy**: for every `z : ιn → ℝ`, the posterior
mean discrepancy `δ(z, θ̄)` equals `(α L + I)⁻¹ y₁`, exhibiting zero variation in `z` and zero
dependence on `ζ`. -/
theorem discrepancyEval_posteriorMean_eq_of_unique_eq_zTilde {L : Matrix ιm ιm ℝ}
    {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ}
    (hz1 : zData default = zTilde) (hL : L.PosDef) (hMz : M_z.PosDef)
    {ζ α : ℝ} (hζ : ζ ≠ 0) (hα : 0 < α) (yData : ιN → ιm → ℝ) (z : ιn → ℝ) :
    discrepancyEval M_z z
        (posteriorMean (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData)
          (stackedObs yData) α) =
      (α • L + 1)⁻¹ *ᵥ yData default := by
  ext r
  simp only [discrepancyEval_apply,
    posteriorMean_inl_eq_of_unique_eq_zTilde hz1 hL hMz hζ hα yData r,
    posteriorMean_inr_eq_zero_of_unique_eq_zTilde hz1 hL hMz hζ hα yData,
    mul_zero, Finset.sum_const_zero, add_zero]

/-- **Repaired `N = 1`, `z₁ = z̃` Mixed Sensitivity Formula**: `B θ̄` simplifies to
`(∇_z S̃(z̃))ᵀ (∇_{u,u} J(S̃(z̃), z̃)) (α L + I)⁻¹ y₁`, independent of `ζ`. -/
theorem mixedSensitivityMatrix_mulVec_posteriorMean_eq_of_unique_eq_zTilde
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ}
    {ζ α : ℝ} (hJ : ContDiffAt ℝ 2 (Function.uncurry J) (STilde zTilde, zTilde))
    (hS : DifferentiableAt ℝ STilde zTilde) (hcross : crossZU J (STilde zTilde) zTilde = 0)
    (hz1 : zData default = zTilde) (hL : L.PosDef) (hMz : M_z.PosDef)
    (hζ : ζ ≠ 0) (hα : 0 < α) (yData : ιN → ιm → ℝ) :
    mixedSensitivityMatrix J STilde M_z zTilde *ᵥ
        posteriorMean (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData)
          (stackedObs yData) α =
      (jacZ STilde zTilde)ᵀ *ᵥ
        (hessUU J (STilde zTilde) zTilde *ᵥ ((α • L + 1)⁻¹ *ᵥ yData default)) := by
  let θbar := posteriorMean (priorPrecision L M_z zTilde ζ) (obsMatrix ιm M_z zData)
    (stackedObs yData) α
  rw [mixedSensitivityMatrix_eq_of_zero_cross hJ hS hMz.isHermitian.isSymm hcross,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← discrepancyEval_def,
    discrepancyEval_posteriorMean_eq_of_unique_eq_zTilde hz1 hL hMz hζ hα yData zTilde,
    ← Matrix.mulVec_mulVec]
  have hinr : ∀ ir : ιm × ιn, θbar (Sum.inr ir) = 0 :=
    posteriorMean_inr_eq_zero_of_unique_eq_zTilde hz1 hL hMz hζ hα yData
  have hzero : gradUCrossKron J M_z (STilde zTilde) zTilde *ᵥ θbar = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, gradUCrossKron_inl,
      gradUCrossKron_inr, zero_mul, Finset.sum_const_zero, zero_add, hinr, mul_zero,
      Pi.zero_apply]
  rw [hzero, add_zero]

/-- **Repaired `N = 1`, `z₁ = z̃` Controller Length-Scale Invariance** (`main.tex` Section 6.2,
lines 581 & 586): for any `ζ₁ ≠ 0` and `ζ₂ ≠ 0`, `updatedOptimalController` produces the exact
same updated controller. -/
theorem updatedOptimalController_indep_zeta_of_unique_eq_zTilde
    {J : (ιm → ℝ) → (ιn → ℝ) → ℝ} {STilde : (ιn → ℝ) → (ιm → ℝ)}
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ} {zTilde : ιn → ℝ} {zData : ιN → ιn → ℝ}
    {ζ₁ ζ₂ α : ℝ} (hJ : ContDiffAt ℝ 2 (Function.uncurry J) (STilde zTilde, zTilde))
    (hS : DifferentiableAt ℝ STilde zTilde) (hcross : crossZU J (STilde zTilde) zTilde = 0)
    (hz1 : zData default = zTilde) (hL : L.PosDef) (hMz : M_z.PosDef)
    (hζ₁ : ζ₁ ≠ 0) (hζ₂ : ζ₂ ≠ 0) (hα : 0 < α) (yData : ιN → ιm → ℝ) :
    updatedOptimalController J STilde L M_z zTilde zData yData ζ₁ α =
      updatedOptimalController J STilde L M_z zTilde zData yData ζ₂ α := by
  rw [updatedOptimalController_def, updatedOptimalController_def,
    mixedSensitivityMatrix_mulVec_posteriorMean_eq_of_unique_eq_zTilde
      hJ hS hcross hz1 hL hMz hζ₁ hα yData,
    mixedSensitivityMatrix_mulVec_posteriorMean_eq_of_unique_eq_zTilde
      hJ hS hcross hz1 hL hMz hζ₂ hα yData]

end OnePointInvarianceRepair

end Papers.arxiv_2210_09044
