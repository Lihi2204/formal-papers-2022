module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.PDEParameters

/-!
# PIE Conversion Kernels and Operators $\mathcal{T}, \mathcal{R}_D, \mathcal{A}$

This module constructs the boundary-to-interior matrix kernel $B_Q$, the state-reconstruction 3-PI
operator $\mathcal{T} = \mathcal{P}_{\{G_0, G_1, G_2\}}$, the derivative-lifting 3-PI operator
$\mathcal{R}_D = \mathcal{P}_{\{U_1, R_{D, 1}, R_{D, 2}\}}$, the generator 3-PI operator
$\mathcal{A} = \mathcal{P}_{\{\hat{A}_0, \hat{A}_1, \hat{A}_2\}}$, and separability / $[\Pi_3]$
membership for $\mathcal{T}$ and $\mathcal{R}_D$.

## Main declarations

- **Boundary kernel**: `boundaryQFn`, `coeFn_boundaryQFn`.
- **State reconstruction $\mathcal{T}$**: `piTKernel0`, `piTKernel1`, `piTKernel2`, `piTOp`,
  `isSeparableKernel_piTKernel2`, `isSeparableKernel_piTKernel1`, `isThreePIOp_piTOp`.
- **Derivative lifting $\mathcal{R}_D$**: `rdKernel1`, `rdKernel2`, `rdOp`,
  `isSeparableKernel_rdKernel2`, `isSeparableKernel_rdKernel1`, `isThreePIOp_rdOp`.
- **Kernel composition and generator $\mathcal{A}$**: `mulLinftyConstRight`, `mulLinftyLeft2`,
  `mulLinfty2ConstRight`, `kernelIteratedIntegral`, `piAKernel0`, `piAKernel1`, `piAKernel2`,
  `piAOp`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Appendix: formulas for $B_Q$, $G_0, G_1, G_2$,
    $R_{D, 1}, R_{D, 2}$, and $\hat{A}_0, \hat{A}_1, \hat{A}_2$.
  - Section III: $[\Pi_3]$ membership of $\mathcal{T}$ and
    $\mathcal{R}_D$.

## Formalization Notes

- Shift-parameterized kernels $T_{\text{shift}}(s - a), Q_{\text{shift}}(\beta - \theta),
  Q_{\text{shift}}(s - \theta)$ replace the typoed arguments $T(s), Q(\beta), Q(s)$ in the
  Appendix display.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open scoped ENNReal Matrix
open MeasureTheory

private def shiftQDerivMatrix (n₀ n₁ n₂ : ℕ) :
    Matrix (Fin (nsDim n₁ n₂)) (Fin (nxDim n₀ n₁ n₂)) ℝ :=
  block2x2 0 (block2x1 0 1) 0 0

private lemma shiftQMatrix_sub (n₀ n₁ n₂ : ℕ) (β θ : ℝ) :
    shiftQMatrix n₀ n₁ n₂ (β - θ) =
      shiftQMatrix n₀ n₁ n₂ β - θ • shiftQDerivMatrix n₀ n₁ n₂ := by
  ext i j
  simp only [shiftQMatrix_def, shiftQDerivMatrix, block2x2_def, block2x1_def, block1x2_def,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply,
    smul_eq_mul]
  rcases finSumFinEquiv.surjective i with ⟨i1 | i2, rfl⟩
  · rcases finSumFinEquiv.surjective i1 with ⟨i1a | i1b, rfl⟩
    · rcases finSumFinEquiv.surjective j with ⟨j1 | j2, rfl⟩
      · rcases finSumFinEquiv.surjective j1 with ⟨j1a | j1b, rfl⟩ <;> simp
      · simp
    · rcases finSumFinEquiv.surjective j with ⟨j1 | j2, rfl⟩
      · simp
      · simp; split_ifs <;> ring
  · rcases finSumFinEquiv.surjective j with ⟨j1 | j2, rfl⟩ <;> simp

private lemma shiftQMatrix_continuous (n₀ n₁ n₂ : ℕ) :
    Continuous (shiftQMatrix n₀ n₁ n₂) := by
  have haff : shiftQMatrix n₀ n₁ n₂ =
      fun τ : ℝ ↦ shiftQMatrix n₀ n₁ n₂ 0 + τ • shiftQDerivMatrix n₀ n₁ n₂ := by
    funext τ
    have h := shiftQMatrix_sub n₀ n₁ n₂ τ τ
    rw [sub_self] at h
    exact eq_add_of_sub_eq h.symm
  rw [haff]
  exact continuous_const.add (continuous_id.smul continuous_const)

private def shiftTDerivMatrix (n₁ n₂ : ℕ) :
    Matrix (Fin (nsDim n₁ n₂)) (Fin (nsDim n₁ n₂)) ℝ :=
  block2x2 0 (block2x1 0 1) 0 0

private lemma shiftTMatrix_eq (n₁ n₂ : ℕ) (τ : ℝ) :
    shiftTMatrix n₁ n₂ τ = shiftTMatrix n₁ n₂ 0 + τ • shiftTDerivMatrix n₁ n₂ := by
  ext i j
  simp only [shiftTMatrix_def, shiftTDerivMatrix, block2x2_def, block2x1_def, block1x2_def,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply,
    smul_eq_mul]
  rcases finSumFinEquiv.surjective i with ⟨i1 | i2, rfl⟩
  · rcases finSumFinEquiv.surjective i1 with ⟨i1a | i1b, rfl⟩
    · rcases finSumFinEquiv.surjective j with ⟨j1 | j2, rfl⟩
      · rcases finSumFinEquiv.surjective j1 with ⟨j1a | j1b, rfl⟩ <;> simp
      · simp
    · rcases finSumFinEquiv.surjective j with ⟨j1 | j2, rfl⟩
      · rcases finSumFinEquiv.surjective j1 with ⟨j1a | j1b, rfl⟩ <;> simp
      · simp
  · rcases finSumFinEquiv.surjective j with ⟨j1 | j2, rfl⟩ <;> simp

private lemma shiftTMatrix_continuous (n₁ n₂ : ℕ) :
    Continuous (shiftTMatrix n₁ n₂) := by
  have haff : shiftTMatrix n₁ n₂ =
      fun τ : ℝ ↦ shiftTMatrix n₁ n₂ 0 + τ • shiftTDerivMatrix n₁ n₂ := by
    funext τ
    exact shiftTMatrix_eq n₁ n₂ τ
  rw [haff]
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma lp_top_ae_norm_le_param {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have hmeas := Lp.aestronglyMeasurable f
  filter_upwards [ae_le_eLpNormEssSup (f := (f : α → E)) (μ := μ)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top hmeas]
  have hne : eLpNormEssSup (f : α → E) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hmeas]
    exact Lp.eLpNorm_ne_top f
  exact ENNReal.toReal_mono hne hx

private lemma memLp_top_indicator_Ioo {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E}
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioo a b)))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂volume.restrict (Set.Ioo a b), ‖f x‖ ≤ C) :
    MemLp ((Set.Ioo a b).indicator f) ∞ volume := by
  have hmeas : AEStronglyMeasurable ((Set.Ioo a b).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hm
  refine memLp_top_of_bound hmeas C ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hb] with x hx
  by_cases hmem : x ∈ Set.Ioo a b
  · simp only [hmem, Set.indicator_of_mem]
    exact hx hmem
  · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
    exact hC

private lemma intervalIntegrable_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MemLp f ∞ volume) (u v : ℝ) :
    IntervalIntegrable f volume u v := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc u v)) := ⟨by simp⟩
  have hint : IntegrableOn f (Set.uIoc u v) volume :=
    ((hf.restrict (Set.uIoc u v)).mono_exponent le_top).integrable one_le_two
  exact intervalIntegrable_iff.mpr hint

private lemma continuous_intervalIntegral_of_memLp_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : MemLp f ∞ volume) (b : ℝ) :
    Continuous (fun θ : ℝ ↦ ∫ β in θ..b, f β) := by
  have hprim := intervalIntegral.continuous_primitive
    (fun u v ↦ intervalIntegrable_of_memLp_top hf u v) b
  have heq : (fun θ : ℝ ↦ ∫ β in θ..b, f β) = fun θ : ℝ ↦ -(∫ β in b..θ, f β) := by
    funext θ
    exact intervalIntegral.integral_symm b θ
  rw [heq]
  exact hprim.neg

private def boundaryQRaw (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) (θ : ℝ) :
    EuclideanSpace ℝ (Fin (nxDim n₀ n₁ n₂)) →L[ℝ] EuclideanSpace ℝ (Fin (nsDim n₁ n₂)) :=
  let BTinv := boundaryInvCLM a b Gb
  let U1 := matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)
  let U2 := matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)
  let B := matrixToEuclideanCLM Gb.B
  BTinv.comp ((Gb.BI θ).comp U1 -
    B.comp (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) +
    ∫ β in θ..b, ((Set.Ioo a b).indicator (fun t ↦ Gb.BI t) β).comp
      (U2.comp (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (β - θ)))))

private lemma memLp_top_indicator_Ioo_comp
    {M₁ M₂ M₃ : Type*} [NormedAddCommGroup M₁] [NormedSpace ℝ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℝ M₂]
    [NormedAddCommGroup M₃] [NormedSpace ℝ M₃]
    {a b : ℝ} (F : Lp (M₂ →L[ℝ] M₃) ∞ (volume.restrict (Set.Ioo a b)))
    {K : ℝ → M₁ →L[ℝ] M₂} (hK : Continuous K) :
    MemLp (fun β : ℝ ↦ ((Set.Ioo a b).indicator (fun t ↦ F t) β).comp (K β)) ∞ volume := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  rcases isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn with ⟨C0, hC0⟩
  let C : ℝ := ‖F‖ * max C0 0
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (le_max_right _ _)
  have heq : (fun β : ℝ ↦ ((Set.Ioo a b).indicator (fun t ↦ F t) β).comp (K β)) =
      (Set.Ioo a b).indicator (fun β : ℝ ↦ (F β).comp (K β)) := by
    funext β
    by_cases hmem : β ∈ Set.Ioo a b <;> simp [hmem]
  rw [heq]
  have hmeas : AEStronglyMeasurable (fun β : ℝ ↦ (F β).comp (K β)) μ :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable F).prodMk hK.aestronglyMeasurable)
  refine memLp_top_indicator_Ioo hmeas hC ?_
  filter_upwards [lp_top_ae_norm_le_param F, ae_restrict_mem measurableSet_Ioo] with β hF hβ
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  exact mul_le_mul hF (le_trans (hC0 β (Set.Ioo_subset_Icc_self hβ)) (le_max_left _ _))
    (norm_nonneg _) (norm_nonneg _)

private lemma boundaryQRaw_memLp (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    MemLp (boundaryQRaw a b Gb) ∞ (volume.restrict (Set.Ioo a b)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  let BTinv := boundaryInvCLM a b Gb
  let U1 := matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)
  let U2 := matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)
  let B := matrixToEuclideanCLM Gb.B
  have hBI_meas : AEStronglyMeasurable (fun θ ↦ (Gb.BI θ).comp U1) μ :=
    (isBoundedBilinearMap_comp.continuous.comp
      (continuous_id.prodMk continuous_const)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable Gb.BI)
  have hB_cont : Continuous (fun θ : ℝ ↦
      B.comp (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ))))) := by
    refine ((ContinuousLinearMap.compL ℝ _ _ _) B).continuous.comp ?_
    refine (matrixToEuclideanCLM.toLinearMap.continuous_of_finiteDimensional).comp ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [block2x1_def, Matrix.of_apply]
    rcases finSumFinEquiv.symm i with i1 | i2
    · simp only [Sum.elim_inl, Matrix.zero_apply]
      exact continuous_const
    · simp only [Sum.elim_inr]
      exact ((continuous_apply j).comp ((continuous_apply i2).comp
        (shiftQMatrix_continuous n₀ n₁ n₂))).comp (continuous_const.sub continuous_id)
  let K0 : ℝ → EuclideanSpace ℝ (Fin (nxDim n₀ n₁ n₂)) →L[ℝ]
      EuclideanSpace ℝ (Fin (xdDim n₀ n₁ n₂)) :=
    fun β ↦ U2.comp (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ β))
  have hK0_cont : Continuous K0 :=
    ((ContinuousLinearMap.compL ℝ _ _ _) U2).continuous.comp
      ((matrixToEuclideanCLM.toLinearMap.continuous_of_finiteDimensional).comp
        (shiftQMatrix_continuous n₀ n₁ n₂))
  let K1 : EuclideanSpace ℝ (Fin (nxDim n₀ n₁ n₂)) →L[ℝ]
      EuclideanSpace ℝ (Fin (xdDim n₀ n₁ n₂)) :=
    U2.comp (matrixToEuclideanCLM (shiftQDerivMatrix n₀ n₁ n₂))
  let f0 : ℝ → EuclideanSpace ℝ (Fin (nxDim n₀ n₁ n₂)) →L[ℝ] EuclideanSpace ℝ (Fin nBC) :=
    fun β ↦ ((Set.Ioo a b).indicator (fun t ↦ Gb.BI t) β).comp (K0 β)
  let f1 : ℝ → EuclideanSpace ℝ (Fin (nxDim n₀ n₁ n₂)) →L[ℝ] EuclideanSpace ℝ (Fin nBC) :=
    fun β ↦ ((Set.Ioo a b).indicator (fun t ↦ Gb.BI t) β).comp K1
  have hf0_mem : MemLp f0 ∞ volume := memLp_top_indicator_Ioo_comp Gb.BI hK0_cont
  have hf1_mem : MemLp f1 ∞ volume := memLp_top_indicator_Ioo_comp Gb.BI continuous_const
  have hint_eq : (fun θ : ℝ ↦ ∫ β in θ..b, ((Set.Ioo a b).indicator (fun t ↦ Gb.BI t) β).comp
      (U2.comp (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (β - θ))))) =
      fun θ : ℝ ↦ (∫ β in θ..b, f0 β) - θ • (∫ β in θ..b, f1 β) := by
    funext θ
    have hpt : (fun β : ℝ ↦ ((Set.Ioo a b).indicator (fun t ↦ Gb.BI t) β).comp
        (U2.comp (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (β - θ))))) =
        fun β : ℝ ↦ f0 β - θ • f1 β := by
      funext β
      simp only [f0, f1, K0, K1, shiftQMatrix_sub, map_sub, map_smul,
        ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul]
    rw [hpt, intervalIntegral.integral_sub (f := f0) (g := fun β ↦ θ • f1 β)
      (intervalIntegrable_of_memLp_top hf0_mem θ b)
      ((intervalIntegrable_of_memLp_top hf1_mem θ b).smul θ),
      intervalIntegral.integral_smul]
  have hint_cont : Continuous (fun θ : ℝ ↦ ∫ β in θ..b,
      ((Set.Ioo a b).indicator (fun t ↦ Gb.BI t) β).comp
        (U2.comp (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (β - θ))))) := by
    rw [hint_eq]
    exact (continuous_intervalIntegral_of_memLp_top hf0_mem b).sub
      (continuous_id.smul (continuous_intervalIntegral_of_memLp_top hf1_mem b))
  have htail_cont : Continuous (fun θ : ℝ ↦
      -B.comp (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) +
        ∫ β in θ..b, ((Set.Ioo a b).indicator (fun t ↦ Gb.BI t) β).comp
          (U2.comp (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (β - θ))))) :=
    hB_cont.neg.add hint_cont
  rcases isCompact_Icc.exists_bound_of_continuousOn htail_cont.continuousOn with ⟨Ctail, hCtail⟩
  have hmeas_all : AEStronglyMeasurable (boundaryQRaw a b Gb) μ :=
    ((ContinuousLinearMap.compL ℝ _ _ _) BTinv).continuous.comp_aestronglyMeasurable
      ((hBI_meas.sub hB_cont.aestronglyMeasurable).add hint_cont.aestronglyMeasurable)
  refine memLp_top_of_bound hmeas_all (C := ‖BTinv‖ * (‖Gb.BI‖ * ‖U1‖ + max Ctail 0)) ?_
  filter_upwards [lp_top_ae_norm_le_param Gb.BI, ae_restrict_mem measurableSet_Ioo] with θ hBI hθ
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : ‖(Gb.BI θ).comp U1‖ ≤ ‖Gb.BI‖ * ‖U1‖ :=
    le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
      (mul_le_mul_of_nonneg_right hBI (norm_nonneg _))
  have h2 := le_trans (hCtail θ (Set.Ioo_subset_Icc_self hθ)) (le_max_left Ctail (0 : ℝ))
  have hsub : (Gb.BI θ).comp U1 -
      B.comp (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) +
      ∫ β in θ..b, ((Set.Ioo a b).indicator (fun t ↦ Gb.BI t) β).comp
        (U2.comp (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (β - θ)))) =
      (Gb.BI θ).comp U1 +
        (-B.comp (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) +
          ∫ β in θ..b, ((Set.Ioo a b).indicator (fun t ↦ Gb.BI t) β).comp
            (U2.comp (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (β - θ))))) := by
    abel
  rw [hsub]
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

/-- Matrix-valued kernel $B_Q(\theta) \in L_\infty^{n_S \times n_{\mathbf{x}}}[a, b]$:
$B_Q(\theta) = B_T^{-1}\left(B_I(\theta) U_1 - B \begin{bmatrix} 0 \\ Q_{\text{shift}}(b - \theta)
\end{bmatrix} + \int_\theta^b B_I(\beta) U_2 Q_{\text{shift}}(\beta - \theta)\,d\beta\right)$. -/
def boundaryQFn (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IntervalLinfty a b (nsDim n₁ n₂) (nxDim n₀ n₁ n₂) :=
  (boundaryQRaw_memLp a b Gb).toLp _

/-- Almost-everywhere evaluation of `boundaryQFn a b Gb` on $(a, b)$. -/
theorem coeFn_boundaryQFn (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    (boundaryQFn a b Gb : ℝ → EuclideanSpace ℝ (Fin (nxDim n₀ n₁ n₂)) →L[ℝ]
      EuclideanSpace ℝ (Fin (nsDim n₁ n₂))) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun θ ↦
        (boundaryInvCLM a b Gb).comp
          ((Gb.BI θ).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) -
            (matrixToEuclideanCLM Gb.B).comp
              (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) +
            ∫ β in θ..b, (Gb.BI β).comp
              ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
                (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (β - θ))))) := by
  have hcoe := MemLp.coeFn_toLp (boundaryQRaw_memLp a b Gb)
  have hb_ae : ∀ᵐ β ∂volume, β ≠ b := by
    rw [ae_iff]
    simp
  filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioo] with θ hθ hmem
  change ((boundaryQRaw_memLp a b Gb).toLp _) θ = _
  rw [hθ]
  simp only [boundaryQRaw]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hb_ae] with β hne hβ
  rw [Set.uIoc_of_le hmem.2.le] at hβ
  have hβ_mem : β ∈ Set.Ioo a b :=
    ⟨lt_trans hmem.1 hβ.1, lt_of_le_of_ne hβ.2 hne⟩
  simp [hβ_mem]

/-! ### PIE operator $\mathcal{T} = \mathcal{P}_{\{G_0, G_1, G_2\}}$ -/

private lemma continuous_clm_of_continuous_matrix {p q : ℕ}
    {M : ℝ → Matrix (Fin p) (Fin q) ℝ} (hM : Continuous M) :
    Continuous (fun s : ℝ ↦ matrixToEuclideanCLM (M s)) :=
  (matrixToEuclideanCLM.toLinearMap.continuous_of_finiteDimensional).comp hM

private def intervalLinftyOfContinuous (a b : ℝ) {p q : ℕ}
    (M : ℝ → Matrix (Fin p) (Fin q) ℝ) (hM : Continuous M) :
    IntervalLinfty a b p q :=
  IntervalLinfty.ofContinuousOn (fun s ↦ matrixToEuclideanCLM (M s))
    ((continuous_clm_of_continuous_matrix hM).continuousOn)

private lemma coeFn_intervalLinftyOfContinuous (a b : ℝ) {p q : ℕ}
    (M : ℝ → Matrix (Fin p) (Fin q) ℝ) (hM : Continuous M) :
    (intervalLinftyOfContinuous a b M hM :
      ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      volume.restrict (Set.Ioo a b)]
      fun s ↦ matrixToEuclideanCLM (M s) :=
  IntervalLinfty.coeFn_ofContinuousOn (fun s ↦ matrixToEuclideanCLM (M s))
    ((continuous_clm_of_continuous_matrix hM).continuousOn)

private def stateShiftTMatrix (n₀ n₁ n₂ : ℕ) (τ : ℝ) :
    Matrix (Fin (nxDim n₀ n₁ n₂)) (Fin (nsDim n₁ n₂)) ℝ :=
  injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ * shiftTMatrix n₁ n₂ τ

private lemma stateShiftTMatrix_continuous (n₀ n₁ n₂ : ℕ) :
    Continuous (stateShiftTMatrix n₀ n₁ n₂) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [stateShiftTMatrix, Matrix.mul_apply]
  induction (Finset.univ : Finset (Fin (nsDim n₁ n₂))) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (continuous_const.mul ((continuous_apply j).comp ((continuous_apply k).comp
      (shiftTMatrix_continuous n₁ n₂)))).add ih

private def stateShiftQMatrix (n₀ n₁ n₂ : ℕ) (τ : ℝ) :
    Matrix (Fin (nxDim n₀ n₁ n₂)) (Fin (nxDim n₀ n₁ n₂)) ℝ :=
  injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ * shiftQMatrix n₀ n₁ n₂ τ

private lemma stateShiftQMatrix_continuous (n₀ n₁ n₂ : ℕ) :
    Continuous (stateShiftQMatrix n₀ n₁ n₂) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [stateShiftQMatrix, Matrix.mul_apply]
  induction (Finset.univ : Finset (Fin (nsDim n₁ n₂))) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (continuous_const.mul ((continuous_apply j).comp ((continuous_apply k).comp
      (shiftQMatrix_continuous n₀ n₁ n₂)))).add ih

/-- Multiplier kernel $G_0 = \mathrm{diag}(I_{n_0}, 0_{n_1 + n_2}) \in
L_\infty^{n_{\mathbf{x}} \times n_{\mathbf{x}}}[a, b]$. -/
def piTKernel0 (a b : ℝ) (n₀ n₁ n₂ : ℕ) :
    IntervalLinfty a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂) :=
  IntervalLinfty.const a b
    (matrixToEuclideanCLM
      (block2x2 (block2x2 (1 : Matrix (Fin n₀) (Fin n₀) ℝ) 0 0 (0 : Matrix (Fin n₁) (Fin n₁) ℝ))
        0 0 (0 : Matrix (Fin n₂) (Fin n₂) ℝ)))

/-- Unfolding identity for `piTKernel0`. -/
theorem piTKernel0_def (a b : ℝ) (n₀ n₁ n₂ : ℕ) :
    piTKernel0 a b n₀ n₁ n₂ =
      IntervalLinfty.const a b
        (matrixToEuclideanCLM
          (block2x2 (block2x2 (1 : Matrix (Fin n₀) (Fin n₀) ℝ) 0 0 (0 : Matrix (Fin n₁) (Fin n₁) ℝ))
            0 0 (0 : Matrix (Fin n₂) (Fin n₂) ℝ))) := by
  unfold piTKernel0
  rfl

/-- Upper Volterra kernel $G_2(s, \theta) = E_{\text{state}} P_{\text{state}}
T_{\text{shift}}(s - a) B_Q(\theta)$. -/
def piTKernel2 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂) :=
  prodKernel
    (intervalLinftyOfContinuous a b (fun s ↦ stateShiftTMatrix n₀ n₁ n₂ (s - a))
      ((stateShiftTMatrix_continuous n₀ n₁ n₂).comp (continuous_id.sub continuous_const)))
    (boundaryQFn a b Gb)

/-- Almost-everywhere evaluation of `piTKernel2 a b Gb (s, θ)`. -/
theorem coeFn_piTKernel2 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo a b),
        piTKernel2 a b Gb (s, θ) =
          (matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
            shiftTMatrix n₁ n₂ (s - a))).comp (boundaryQFn a b Gb θ) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  let H := intervalLinftyOfContinuous a b (fun s ↦ stateShiftTMatrix n₀ n₁ n₂ (s - a))
    ((stateShiftTMatrix_continuous n₀ n₁ n₂).comp (continuous_id.sub continuous_const))
  have hH_ae : ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)),
      H z.1 = matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
        shiftTMatrix n₁ n₂ (z.1 - a)) := by
    have h1 : ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
        H s = matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftTMatrix n₁ n₂ (s - a)) := by
      filter_upwards [coeFn_intervalLinftyOfContinuous a b
        (fun s ↦ stateShiftTMatrix n₀ n₁ n₂ (s - a))
        ((stateShiftTMatrix_continuous n₀ n₁ n₂).comp (continuous_id.sub continuous_const))] with
        s hs
      simpa [H, stateShiftTMatrix] using hs
    rw [ae_iff] at h1 ⊢
    have hsub : {z : ℝ × ℝ | ¬H z.1 = matrixToEuclideanCLM
        (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftTMatrix n₁ n₂ (z.1 - a))} =
        {s : ℝ | ¬H s = matrixToEuclideanCLM
          (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
            shiftTMatrix n₁ n₂ (s - a))} ×ˢ Set.univ := by
      ext z; simp
    rw [hsub, Measure.prod_prod, h1, zero_mul]
  have hprod : ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)),
      piTKernel2 a b Gb z =
        (matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftTMatrix n₁ n₂ (z.1 - a))).comp (boundaryQFn a b Gb z.2) := by
    filter_upwards [coeFn_prodKernel H (boundaryQFn a b Gb), hH_ae] with z hz1 hz2
    change prodKernel H (boundaryQFn a b Gb) z = _
    rw [hz1, hz2]
  exact Measure.ae_ae_of_ae_prod hprod

/-- Lower Volterra kernel $G_1(s, \theta) = E_{\text{state}} P_{\text{state}}
Q_{\text{shift}}(s - \theta) + G_2(s, \theta)$. -/
def piTKernel1 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂) :=
  IntervalLinfty2.ofContinuousOn
    (fun s θ ↦ stateShiftQMatrix n₀ n₁ n₂ (s - θ))
    (((stateShiftQMatrix_continuous n₀ n₁ n₂).comp
      (continuous_fst.sub continuous_snd)).continuousOn) +
    piTKernel2 a b Gb

/-- Almost-everywhere evaluation of `piTKernel1 a b Gb (s, θ)`. -/
theorem coeFn_piTKernel1 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo a b),
        piTKernel1 a b Gb (s, θ) =
          matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
            shiftQMatrix n₀ n₁ n₂ (s - θ)) +
          piTKernel2 a b Gb (s, θ) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  let Qk := IntervalLinfty2.ofContinuousOn (a := a) (b := b)
    (fun s θ ↦ stateShiftQMatrix n₀ n₁ n₂ (s - θ))
    (((stateShiftQMatrix_continuous n₀ n₁ n₂).comp
      (continuous_fst.sub continuous_snd)).continuousOn)
  have hprod : ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)),
      piTKernel1 a b Gb z =
        matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftQMatrix n₀ n₁ n₂ (z.1 - z.2)) +
        piTKernel2 a b Gb z := by
    filter_upwards [Lp.coeFn_add Qk (piTKernel2 a b Gb),
      IntervalLinfty2.coeFn_ofContinuousOn (a := a) (b := b)
        (fun s θ ↦ stateShiftQMatrix n₀ n₁ n₂ (s - θ))
        (((stateShiftQMatrix_continuous n₀ n₁ n₂).comp
          (continuous_fst.sub continuous_snd)).continuousOn)] with z hadd hQ
    change (Qk + piTKernel2 a b Gb) z = _
    rw [hadd, Pi.add_apply, hQ]
    rfl
  exact Measure.ae_ae_of_ae_prod hprod

/-- Fundamental state-reconstruction 3-PI operator $\mathcal{T} = \mathcal{P}_{\{G_0, G_1, G_2\}}
\in \mathcal{L}(L_2^{n_{\mathbf{x}}}[a, b])$. -/
def piTOp (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IntervalL2 a b (nxDim n₀ n₁ n₂) →L[ℝ] IntervalL2 a b (nxDim n₀ n₁ n₂) :=
  threePIOp (piTKernel0 a b n₀ n₁ n₂) (piTKernel1 a b Gb) (piTKernel2 a b Gb)

/-- Unfolding identity for `piTOp`. -/
theorem piTOp_def (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    piTOp a b Gb = threePIOp (piTKernel0 a b n₀ n₁ n₂) (piTKernel1 a b Gb) (piTKernel2 a b Gb) := by
  unfold piTOp
  rfl

/-! ### Derivative lifting kernels $R_{D, 1}, R_{D, 2}$ and PIE generator $\mathcal{A}$ -/

private def u2ShiftTMatrix (n₀ n₁ n₂ : ℕ) (τ : ℝ) :
    Matrix (Fin (xdDim n₀ n₁ n₂)) (Fin (nsDim n₁ n₂)) ℝ :=
  liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ τ

private lemma u2ShiftTMatrix_continuous (n₀ n₁ n₂ : ℕ) :
    Continuous (u2ShiftTMatrix n₀ n₁ n₂) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [u2ShiftTMatrix, Matrix.mul_apply]
  induction (Finset.univ : Finset (Fin (nsDim n₁ n₂))) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (continuous_const.mul ((continuous_apply j).comp ((continuous_apply k).comp
      (shiftTMatrix_continuous n₁ n₂)))).add ih

private def u2ShiftQMatrix (n₀ n₁ n₂ : ℕ) (τ : ℝ) :
    Matrix (Fin (xdDim n₀ n₁ n₂)) (Fin (nxDim n₀ n₁ n₂)) ℝ :=
  liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ τ

private lemma u2ShiftQMatrix_continuous (n₀ n₁ n₂ : ℕ) :
    Continuous (u2ShiftQMatrix n₀ n₁ n₂) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [u2ShiftQMatrix, Matrix.mul_apply]
  induction (Finset.univ : Finset (Fin (nsDim n₁ n₂))) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (continuous_const.mul ((continuous_apply j).comp ((continuous_apply k).comp
      (shiftQMatrix_continuous n₀ n₁ n₂)))).add ih

/-- Derivative lifting upper Volterra kernel $R_{D, 2}(s, \theta) = U_2 T_{\text{shift}}(s - a)
B_Q(\theta)$. -/
def rdKernel2 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IntervalLinfty2 a b (xdDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂) :=
  prodKernel
    (intervalLinftyOfContinuous a b (fun s ↦ u2ShiftTMatrix n₀ n₁ n₂ (s - a))
      ((u2ShiftTMatrix_continuous n₀ n₁ n₂).comp (continuous_id.sub continuous_const)))
    (boundaryQFn a b Gb)

/-- Almost-everywhere evaluation of `rdKernel2 a b Gb (s, θ)`. -/
theorem coeFn_rdKernel2 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo a b),
        rdKernel2 a b Gb (s, θ) =
          (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))).comp
            (boundaryQFn a b Gb θ) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  let H := intervalLinftyOfContinuous a b (fun s ↦ u2ShiftTMatrix n₀ n₁ n₂ (s - a))
    ((u2ShiftTMatrix_continuous n₀ n₁ n₂).comp (continuous_id.sub continuous_const))
  have hH_ae : ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)),
      H z.1 = matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (z.1 - a)) := by
    have h1 : ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
        H s = matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a)) := by
      filter_upwards [coeFn_intervalLinftyOfContinuous a b
        (fun s ↦ u2ShiftTMatrix n₀ n₁ n₂ (s - a))
        ((u2ShiftTMatrix_continuous n₀ n₁ n₂).comp (continuous_id.sub continuous_const))] with
        s hs
      simpa [H, u2ShiftTMatrix] using hs
    rw [ae_iff] at h1 ⊢
    have hsub : {z : ℝ × ℝ | ¬H z.1 = matrixToEuclideanCLM
        (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (z.1 - a))} =
        {s : ℝ | ¬H s = matrixToEuclideanCLM
          (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))} ×ˢ Set.univ := by
      ext z; simp
    rw [hsub, Measure.prod_prod, h1, zero_mul]
  have hprod : ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)),
      rdKernel2 a b Gb z =
        (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (z.1 - a))).comp
          (boundaryQFn a b Gb z.2) := by
    filter_upwards [coeFn_prodKernel H (boundaryQFn a b Gb), hH_ae] with z hz1 hz2
    change prodKernel H (boundaryQFn a b Gb) z = _
    rw [hz1, hz2]
  exact Measure.ae_ae_of_ae_prod hprod

/-- Derivative lifting lower Volterra kernel $R_{D, 1}(s, \theta) = R_{D, 2}(s, \theta) +
U_2 Q_{\text{shift}}(s - \theta)$. -/
def rdKernel1 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IntervalLinfty2 a b (xdDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂) :=
  rdKernel2 a b Gb +
    IntervalLinfty2.ofContinuousOn
      (fun s θ ↦ u2ShiftQMatrix n₀ n₁ n₂ (s - θ))
      (((u2ShiftQMatrix_continuous n₀ n₁ n₂).comp
        (continuous_fst.sub continuous_snd)).continuousOn)

/-- Almost-everywhere evaluation of `rdKernel1 a b Gb (s, θ)`. -/
theorem coeFn_rdKernel1 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo a b),
        rdKernel1 a b Gb (s, θ) =
          rdKernel2 a b Gb (s, θ) +
          matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  let Qk := IntervalLinfty2.ofContinuousOn (a := a) (b := b)
    (fun s θ ↦ u2ShiftQMatrix n₀ n₁ n₂ (s - θ))
    (((u2ShiftQMatrix_continuous n₀ n₁ n₂).comp
      (continuous_fst.sub continuous_snd)).continuousOn)
  have hprod : ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)),
      rdKernel1 a b Gb z =
        rdKernel2 a b Gb z +
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (z.1 - z.2)) := by
    filter_upwards [Lp.coeFn_add (rdKernel2 a b Gb) Qk,
      IntervalLinfty2.coeFn_ofContinuousOn (a := a) (b := b)
        (fun s θ ↦ u2ShiftQMatrix n₀ n₁ n₂ (s - θ))
        (((u2ShiftQMatrix_continuous n₀ n₁ n₂).comp
          (continuous_fst.sub continuous_snd)).continuousOn)] with z hadd hQ
    change (rdKernel2 a b Gb + Qk) z = _
    rw [hadd, Pi.add_apply, hQ]
    rfl
  exact Measure.ae_ae_of_ae_prod hprod

/-- Derivative lifting 3-PI operator $\mathcal{R}_D = \mathcal{P}_{\{U_1, R_{D, 1}, R_{D, 2}\}} :
L_2^{n_{\mathbf{x}}}[a, b] \to L_2^{n_{\mathbf{x}} + n_S}[a, b]$ satisfying
$\mathbf{x}_D = \mathcal{R}_D (\mathcal{D}\mathbf{x})$ for $\mathbf{x} \in X$. -/
def rdOp (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IntervalL2 a b (nxDim n₀ n₁ n₂) →L[ℝ] IntervalL2 a b (xdDim n₀ n₁ n₂) :=
  threePIOp (IntervalLinfty.const a b (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)))
    (rdKernel1 a b Gb) (rdKernel2 a b Gb)

/-- Unfolding identity for `rdOp`. -/
theorem rdOp_def (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    rdOp a b Gb =
      threePIOp (IntervalLinfty.const a b (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)))
        (rdKernel1 a b Gb) (rdKernel2 a b Gb) := by
  unfold rdOp
  rfl

private lemma ae_prod_fst_param {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {P : α → Prop}
    (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ z ∂μ.prod ν, P z.1 := by
  rw [ae_iff] at hP ⊢
  have hsub : {z : α × β | ¬P z.1} = {x : α | ¬P x} ×ˢ Set.univ := by
    ext z
    simp
  rw [hsub, Measure.prod_prod, hP, zero_mul]

private lemma ae_prod_snd_param {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {P : β → Prop}
    (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ z ∂μ.prod ν, P z.2 := by
  rw [ae_iff] at hP ⊢
  have hsub : {z : α × β | ¬P z.2} = Set.univ ×ˢ {y : β | ¬P y} := by
    ext z
    simp
  rw [hsub, Measure.prod_prod, hP, mul_zero]

lemma mulLinftyConstRight_memLp {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty a b p r)
    (M : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    MemLp (fun s ↦ (A s).comp M) ∞ (volume.restrict (Set.Ioo a b)) := by
  have hmeas : AEStronglyMeasurable (fun s ↦ (A s).comp M) (volume.restrict (Set.Ioo a b)) :=
    (isBoundedBilinearMap_comp.continuous.comp
      (continuous_id.prodMk continuous_const)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable A)
  refine memLp_top_of_bound hmeas (C := ‖A‖ * ‖M‖) ?_
  filter_upwards [lp_top_ae_norm_le_param A] with s hs
  exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

/-- Right-multiplication of an $L_\infty(a, b)$ operator function by a constant matrix operator. -/
@[expose] def mulLinftyConstRight {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty a b p r)
    (M : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    IntervalLinfty a b p q :=
  (mulLinftyConstRight_memLp A M).toLp _

/-- Almost-everywhere evaluation of `mulLinftyConstRight A M`. -/
theorem coeFn_mulLinftyConstRight {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty a b p r)
    (M : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    (mulLinftyConstRight A M : ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      volume.restrict (Set.Ioo a b)]
      fun s ↦ (A s).comp M :=
  MemLp.coeFn_toLp (mulLinftyConstRight_memLp A M)

lemma mulLinftyLeft2_memLp {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty a b p r) (R : IntervalLinfty2 a b r q) :
    MemLp (fun z : ℝ × ℝ ↦ (A z.1).comp (R z)) ∞
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ (A z.1).comp (R z))
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable A).comp_fst.prodMk (Lp.aestronglyMeasurable R))
  refine memLp_top_of_bound hmeas (C := ‖A‖ * ‖R‖) ?_
  filter_upwards [ae_prod_fst_param (μ := volume.restrict (Set.Ioo a b))
      (ν := volume.restrict (Set.Ioo a b)) (P := fun s ↦ ‖A s‖ ≤ ‖A‖)
      (lp_top_ae_norm_le_param A),
    lp_top_ae_norm_le_param R] with z hA hR
  exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (mul_le_mul hA hR (norm_nonneg _) (norm_nonneg _))

/-- Left-multiplication of a 2-variable kernel by a 1-variable multiplier $A(s)$. -/
@[expose] def mulLinftyLeft2 {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty a b p r) (R : IntervalLinfty2 a b r q) :
    IntervalLinfty2 a b p q :=
  (mulLinftyLeft2_memLp A R).toLp _

/-- Almost-everywhere evaluation of `mulLinftyLeft2 A R`. -/
theorem coeFn_mulLinftyLeft2 {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty a b p r) (R : IntervalLinfty2 a b r q) :
    (mulLinftyLeft2 A R : ℝ × ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))]
      fun z ↦ (A z.1).comp (R z) :=
  MemLp.coeFn_toLp (mulLinftyLeft2_memLp A R)

lemma mulLinfty2ConstRight_memLp {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty2 a b p r)
    (M : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    MemLp (fun z : ℝ × ℝ ↦ (A z).comp M) ∞
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ (A z).comp M)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
    (isBoundedBilinearMap_comp.continuous.comp
      (continuous_id.prodMk continuous_const)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable A)
  refine memLp_top_of_bound hmeas (C := ‖A‖ * ‖M‖) ?_
  filter_upwards [lp_top_ae_norm_le_param A] with z hA
  exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- Right-multiplication of a 2-variable kernel by a constant matrix operator. -/
@[expose] def mulLinfty2ConstRight {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty2 a b p r)
    (M : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    IntervalLinfty2 a b p q :=
  (mulLinfty2ConstRight_memLp A M).toLp _

/-- Almost-everywhere evaluation of `mulLinfty2ConstRight A M`. -/
theorem coeFn_mulLinfty2ConstRight {a b : ℝ} {p r q : ℕ}
    (A : IntervalLinfty2 a b p r)
    (M : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    (mulLinfty2ConstRight A M :
      ℝ × ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))]
      fun z ↦ (A z).comp M :=
  MemLp.coeFn_toLp (mulLinfty2ConstRight_memLp A M)

/-- Pointwise iterated kernel integral
$\int_{u(s,\theta)}^{v(s,\theta)} A(s,\beta) R(\beta,\theta)\,d\beta$. -/
@[expose] def kernelIteratedIntegralRaw (a b : ℝ) {p r q : ℕ}
    (u v : ℝ → ℝ → ℝ) (A : IntervalLinfty2 a b p r) (R : IntervalLinfty2 a b r q)
    (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  ∫ β in u z.1 z.2..v z.1 z.2,
    ((Set.Ioo a b ×ˢ Set.Ioo a b).indicator (fun w : ℝ × ℝ ↦ A w) (z.1, β)).comp
      ((Set.Ioo a b ×ˢ Set.Ioo a b).indicator (fun w : ℝ × ℝ ↦ R w) (β, z.2))

/-- Unfolding identity for `kernelIteratedIntegralRaw`. -/
theorem kernelIteratedIntegralRaw_def (a b : ℝ) {p r q : ℕ}
    (u v : ℝ → ℝ → ℝ) (A : IntervalLinfty2 a b p r) (R : IntervalLinfty2 a b r q)
    (z : ℝ × ℝ) :
    kernelIteratedIntegralRaw a b u v A R z =
      ∫ β in u z.1 z.2..v z.1 z.2,
        ((Set.Ioo a b ×ˢ Set.Ioo a b).indicator (fun w : ℝ × ℝ ↦ A w) (z.1, β)).comp
          ((Set.Ioo a b ×ˢ Set.Ioo a b).indicator (fun w : ℝ × ℝ ↦ R w) (β, z.2)) :=
  rfl

lemma kernelIteratedIntegralRaw_memLp (a b : ℝ) {p r q : ℕ}
    (u v : ℝ → ℝ → ℝ)
    (hu_meas : Measurable (Function.uncurry u))
    (hv_meas : Measurable (Function.uncurry v))
    (hu_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → u s θ ∈ Set.Icc a b)
    (hv_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → v s θ ∈ Set.Icc a b)
    (A : IntervalLinfty2 a b p r) (R : IntervalLinfty2 a b r q) :
    MemLp (kernelIteratedIntegralRaw a b u v A R) ∞
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let S2 : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo a b
  have hS2 : MeasurableSet S2 := measurableSet_Ioo.prod measurableSet_Ioo
  have hA_meas : AEStronglyMeasurable (S2.indicator fun w : ℝ × ℝ ↦ A w) (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hS2).mpr
      (by simpa [μ, Measure.prod_restrict] using Lp.aestronglyMeasurable A)
  have hR_meas : AEStronglyMeasurable (S2.indicator fun w : ℝ × ℝ ↦ R w) (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hS2).mpr
      (by simpa [μ, Measure.prod_restrict] using Lp.aestronglyMeasurable R)
  have hA_qmp : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.2))
      ((μ.prod μ).prod volume) (volume.prod volume) := by
    refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
    rw [Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply ((by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.2)) hs)]
    rw [Measure.prod_apply hs] at h0
    have hae_vol : ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' s) = 0 :=
      (lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)).mp h0
    have hae_μ : ∀ᵐ x ∂μ, volume (Prod.mk x ⁻¹' s) = 0 :=
      Measure.AbsolutelyContinuous.ae_eq Measure.restrict_le_self.absolutelyContinuous hae_vol
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left
      ((by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.2)) hs))).mpr ?_
    exact ae_prod_fst_param (μ := μ) (ν := μ) (P := fun x ↦ volume (Prod.mk x ⁻¹' s) = 0) hae_μ
  have hR_qmp : QuasiMeasurePreserving (fun p : (ℝ × ℝ) × ℝ ↦ (p.2, p.1.2))
      ((μ.prod μ).prod volume) (volume.prod volume) := by
    refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
    rw [Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply ((by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ ↦ (p.2, p.1.2)) hs)]
    have h0' : (volume.prod volume) (Prod.swap ⁻¹' s) = 0 := by
      rw [← Measure.map_apply measurable_swap hs, Measure.prod_swap]
      exact h0
    rw [Measure.prod_apply (measurable_swap hs)] at h0'
    have hae_vol : ∀ᵐ y ∂volume, volume (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)) = 0 :=
      (lintegral_eq_zero_iff (measurable_measure_prodMk_left (measurable_swap hs))).mp h0'
    have hae_μ : ∀ᵐ y ∂μ, volume (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)) = 0 :=
      Measure.AbsolutelyContinuous.ae_eq Measure.restrict_le_self.absolutelyContinuous hae_vol
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left
      ((by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ ↦ (p.2, p.1.2)) hs))).mpr ?_
    exact ae_prod_snd_param (μ := μ) (ν := μ)
      (P := fun y ↦ volume (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)) = 0) hae_μ
  have hcomp_cont : Continuous
      (fun u : (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin p)) ×
        (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r)) ↦ u.1.comp u.2) :=
    isBoundedBilinearMap_comp.continuous
  have hcomp_meas : AEStronglyMeasurable
      (fun p : (ℝ × ℝ) × ℝ ↦
        (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
          (S2.indicator (fun w ↦ R w) (p.2, p.1.2)))
      ((μ.prod μ).prod volume) :=
    hcomp_cont.comp_aestronglyMeasurable
      ((hA_meas.comp_quasiMeasurePreserving hA_qmp).prodMk
        (hR_meas.comp_quasiMeasurePreserving hR_qmp))
  let Epos : Set ((ℝ × ℝ) × ℝ) := {p | u p.1.1 p.1.2 < p.2 ∧ p.2 ≤ v p.1.1 p.1.2}
  let Eneg : Set ((ℝ × ℝ) × ℝ) := {p | v p.1.1 p.1.2 < p.2 ∧ p.2 ≤ u p.1.1 p.1.2}
  have hEpos : MeasurableSet Epos :=
    (measurableSet_lt (hu_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hv_meas.comp measurable_fst))
  have hEneg : MeasurableSet Eneg :=
    (measurableSet_lt (hv_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hu_meas.comp measurable_fst))
  have hpos_meas : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ ∫ β : ℝ, Epos.indicator
        (fun p : (ℝ × ℝ) × ℝ ↦
          (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
            (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β))
      (μ.prod μ) :=
    (hcomp_meas.indicator hEpos).integral_prod_right'
  have hneg_meas : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ ∫ β : ℝ, Eneg.indicator
        (fun p : (ℝ × ℝ) × ℝ ↦
          (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
            (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β))
      (μ.prod μ) :=
    (hcomp_meas.indicator hEneg).integral_prod_right'
  have heq : kernelIteratedIntegralRaw a b u v A R =
      fun z : ℝ × ℝ ↦
        (∫ β : ℝ, Epos.indicator
          (fun p : (ℝ × ℝ) × ℝ ↦
            (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
              (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β)) -
        (∫ β : ℝ, Eneg.indicator
          (fun p : (ℝ × ℝ) × ℝ ↦
            (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
              (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β)) := by
    funext z
    simp only [kernelIteratedIntegralRaw]
    by_cases huv : u z.1 z.2 ≤ v z.1 z.2
    · rw [intervalIntegral.integral_of_le huv]
      have h1 : (∫ β in Set.Ioc (u z.1 z.2) (v z.1 z.2),
          (S2.indicator (fun w ↦ A w) (z.1, β)).comp (S2.indicator (fun w ↦ R w) (β, z.2))) =
          ∫ β : ℝ, Epos.indicator
            (fun p : (ℝ × ℝ) × ℝ ↦
              (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
                (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β) := by
        rw [← integral_indicator measurableSet_Ioc]
        congr 1
      have h2 : (∫ β : ℝ, Eneg.indicator
          (fun p : (ℝ × ℝ) × ℝ ↦
            (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
              (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β)) = 0 := by
        have hzero : (fun β : ℝ ↦ Eneg.indicator
            (fun p : (ℝ × ℝ) × ℝ ↦
              (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
                (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β)) = 0 := by
          funext β
          have hnot : (z, β) ∉ Eneg := by
            simp only [Eneg, Set.mem_ofPred_eq, not_and_or, not_lt, not_le]
            rcases lt_or_ge (v z.1 z.2) β with hlt | hle
            · exact Or.inr (lt_of_le_of_lt huv hlt)
            · exact Or.inl hle
          simp [hnot]
        rw [hzero]
        exact integral_zero _ _
      rw [h1, h2, sub_zero]
    · push Not at huv
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le huv.le]
      have h1 : (∫ β : ℝ, Epos.indicator
          (fun p : (ℝ × ℝ) × ℝ ↦
            (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
              (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β)) = 0 := by
        have hzero : (fun β : ℝ ↦ Epos.indicator
            (fun p : (ℝ × ℝ) × ℝ ↦
              (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
                (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β)) = 0 := by
          funext β
          have hnot : (z, β) ∉ Epos := by
            simp only [Epos, Set.mem_ofPred_eq, not_and_or, not_lt, not_le]
            rcases lt_or_ge (u z.1 z.2) β with hlt | hle
            · exact Or.inr (lt_of_le_of_lt huv.le hlt)
            · exact Or.inl hle
          simp [hnot]
        rw [hzero]
        exact integral_zero _ _
      have h2 : (∫ β in Set.Ioc (v z.1 z.2) (u z.1 z.2),
          (S2.indicator (fun w ↦ A w) (z.1, β)).comp (S2.indicator (fun w ↦ R w) (β, z.2))) =
          ∫ β : ℝ, Eneg.indicator
            (fun p : (ℝ × ℝ) × ℝ ↦
              (S2.indicator (fun w ↦ A w) (p.1.1, p.2)).comp
                (S2.indicator (fun w ↦ R w) (p.2, p.1.2))) (z, β) := by
        rw [← integral_indicator measurableSet_Ioc]
        congr 1
      rw [h1, h2, zero_sub]
  have hmeas_all : AEStronglyMeasurable (kernelIteratedIntegralRaw a b u v A R) (μ.prod μ) := by
    rw [heq]
    exact hpos_meas.sub hneg_meas
  have hA_ae_s : ∀ᵐ s ∂μ, ∀ᵐ β ∂μ, ‖A (s, β)‖ ≤ ‖A‖ :=
    Measure.ae_ae_of_ae_prod (lp_top_ae_norm_le_param A)
  have hR_ae_θ : ∀ᵐ θ ∂μ, ∀ᵐ β ∂μ, ‖R (β, θ)‖ ≤ ‖R‖ := by
    have hswap : ∀ᵐ z ∂μ.prod μ, ‖R (z.2, z.1)‖ ≤ ‖R‖ :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae (lp_top_ae_norm_le_param R)
    exact Measure.ae_ae_of_ae_prod hswap
  have hprod_mem : ∀ᵐ z ∂μ.prod μ, z ∈ S2 := by
    rw [ae_iff]
    have hprod : μ.prod μ = (volume.prod volume).restrict S2 := Measure.prod_restrict _ _
    have hcompl : {z : ℝ × ℝ | z ∉ S2} = S2ᶜ := rfl
    rw [hcompl, hprod, Measure.restrict_apply hS2.compl, Set.compl_inter_self, measure_empty]
  refine memLp_top_of_bound hmeas_all (C := ‖A‖ * ‖R‖ * |b - a|) ?_
  filter_upwards [ae_prod_fst_param (μ := μ) (ν := μ) (P := fun s ↦ ∀ᵐ β ∂μ, ‖A (s, β)‖ ≤ ‖A‖)
      hA_ae_s,
    ae_prod_snd_param (μ := μ) (ν := μ) (P := fun θ ↦ ∀ᵐ β ∂μ, ‖R (β, θ)‖ ≤ ‖R‖) hR_ae_θ,
    hprod_mem] with z hzA hzR hzS2
  have hu_z := hu_mem z.1 z.2 hzS2.1 hzS2.2
  have hv_z := hv_mem z.1 z.2 hzS2.1 hzS2.2
  have hlen : |v z.1 z.2 - u z.1 z.2| ≤ |b - a| := by
    rw [abs_le]
    have hab : a ≤ b := le_trans hu_z.1 hu_z.2
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    constructor <;> linarith [hu_z.1, hu_z.2, hv_z.1, hv_z.2]
  have hae_β : ∀ᵐ β ∂volume.restrict (Set.uIoc (u z.1 z.2) (v z.1 z.2)),
      ‖((S2.indicator (fun w ↦ A w) (z.1, β)).comp
        (S2.indicator (fun w ↦ R w) (β, z.2)))‖ ≤ ‖A‖ * ‖R‖ := by
    have h1 : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b → ‖A (z.1, β)‖ ≤ ‖A‖ :=
      (ae_restrict_iff' measurableSet_Ioo).mp hzA
    have h2 : ∀ᵐ β ∂volume, β ∈ Set.Ioo a b → ‖R (β, z.2)‖ ≤ ‖R‖ :=
      (ae_restrict_iff' measurableSet_Ioo).mp hzR
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with β hb1 hb2
    by_cases hβ : β ∈ Set.Ioo a b
    · have hz1β : (z.1, β) ∈ S2 := ⟨hzS2.1, hβ⟩
      have hβz2 : (β, z.2) ∈ S2 := ⟨hβ, hzS2.2⟩
      simp only [hz1β, hβz2, Set.indicator_of_mem]
      exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (mul_le_mul (hb1 hβ) (hb2 hβ) (norm_nonneg _) (norm_nonneg _))
    · have hz1β : (z.1, β) ∉ S2 := fun h ↦ hβ h.2
      simp only [hz1β, not_false_eq_true, Set.indicator_of_notMem, ContinuousLinearMap.zero_comp,
        norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound_abs : ‖kernelIteratedIntegralRaw a b u v A R z‖ ≤
      (‖A‖ * ‖R‖) * |v z.1 z.2 - u z.1 z.2| := by
    rcases le_total (u z.1 z.2) (v z.1 z.2) with huv | hvu
    · have hae' : ∀ᵐ β ∂volume, β ∈ Set.Ioc (u z.1 z.2) (v z.1 z.2) →
          ‖((S2.indicator (fun w ↦ A w) (z.1, β)).comp
            (S2.indicator (fun w ↦ R w) (β, z.2)))‖ ≤ ‖A‖ * ‖R‖ := by
        rw [Set.uIoc_of_le huv] at hae_β
        exact (ae_restrict_iff' measurableSet_Ioc).mp hae_β
      calc
        ‖kernelIteratedIntegralRaw a b u v A R z‖
            ≤ ∫ β in u z.1 z.2..v z.1 z.2, ‖A‖ * ‖R‖ :=
              intervalIntegral.norm_integral_le_of_norm_le huv hae' intervalIntegrable_const
        _ = (‖A‖ * ‖R‖) * (v z.1 z.2 - u z.1 z.2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ (‖A‖ * ‖R‖) * |v z.1 z.2 - u z.1 z.2| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hae' : ∀ᵐ β ∂volume, β ∈ Set.Ioc (v z.1 z.2) (u z.1 z.2) →
          ‖((S2.indicator (fun w ↦ A w) (z.1, β)).comp
            (S2.indicator (fun w ↦ R w) (β, z.2)))‖ ≤ ‖A‖ * ‖R‖ := by
        rw [Set.uIoc_comm, Set.uIoc_of_le hvu] at hae_β
        exact (ae_restrict_iff' measurableSet_Ioc).mp hae_β
      calc
        ‖kernelIteratedIntegralRaw a b u v A R z‖
            = ‖∫ β in v z.1 z.2..u z.1 z.2,
                ((S2.indicator (fun w ↦ A w) (z.1, β)).comp
                  (S2.indicator (fun w ↦ R w) (β, z.2)))‖ := by
              rw [kernelIteratedIntegralRaw, intervalIntegral.integral_symm, norm_neg]
        _ ≤ ∫ β in v z.1 z.2..u z.1 z.2, ‖A‖ * ‖R‖ :=
              intervalIntegral.norm_integral_le_of_norm_le hvu hae' intervalIntegrable_const
        _ = (‖A‖ * ‖R‖) * (u z.1 z.2 - v z.1 z.2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ (‖A‖ * ‖R‖) * |v z.1 z.2 - u z.1 z.2| := by
              have habs : u z.1 z.2 - v z.1 z.2 ≤ |v z.1 z.2 - u z.1 z.2| := by
                simpa [abs_sub_comm] using le_abs_self (u z.1 z.2 - v z.1 z.2)
              exact mul_le_mul_of_nonneg_left habs (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    ‖kernelIteratedIntegralRaw a b u v A R z‖
        ≤ (‖A‖ * ‖R‖) * |v z.1 z.2 - u z.1 z.2| := hbound_abs
    _ ≤ (‖A‖ * ‖R‖) * |b - a| :=
          mul_le_mul_of_nonneg_left hlen (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖A‖ * ‖R‖ * |b - a| := by ring

/-- Iterated kernel integral as an $L_\infty((a, b)^2)$ element. -/
@[expose] def kernelIteratedIntegral (a b : ℝ) {p r q : ℕ}
    (u v : ℝ → ℝ → ℝ)
    (hu_meas : Measurable (Function.uncurry u))
    (hv_meas : Measurable (Function.uncurry v))
    (hu_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → u s θ ∈ Set.Icc a b)
    (hv_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → v s θ ∈ Set.Icc a b)
    (A : IntervalLinfty2 a b p r) (R : IntervalLinfty2 a b r q) :
    IntervalLinfty2 a b p q :=
  (kernelIteratedIntegralRaw_memLp a b u v hu_meas hv_meas hu_mem hv_mem A R).toLp _

/-- Almost-everywhere evaluation of `kernelIteratedIntegral`. -/
theorem coeFn_kernelIteratedIntegral (a b : ℝ) {p r q : ℕ}
    (u v : ℝ → ℝ → ℝ)
    (hu_meas : Measurable (Function.uncurry u))
    (hv_meas : Measurable (Function.uncurry v))
    (hu_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → u s θ ∈ Set.Icc a b)
    (hv_mem : ∀ s θ, s ∈ Set.Ioo a b → θ ∈ Set.Ioo a b → v s θ ∈ Set.Icc a b)
    (A : IntervalLinfty2 a b p r) (R : IntervalLinfty2 a b r q) :
    (kernelIteratedIntegral a b u v hu_meas hv_meas hu_mem hv_mem A R :
      ℝ × ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))]
      kernelIteratedIntegralRaw a b u v A R :=
  MemLp.coeFn_toLp (kernelIteratedIntegralRaw_memLp a b u v hu_meas hv_meas hu_mem hv_mem A R)

/-- PIE local multiplier kernel $\hat{A}_0(s) = A_0(s) U_1 \in
L_\infty^{n_{\mathbf{x}} \times n_{\mathbf{x}}}[a, b]$. -/
@[expose] def piAKernel0 (a b : ℝ) {n₀ n₁ n₂ : ℕ}
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IntervalLinfty a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂) :=
  mulLinftyConstRight Gp.A0 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂))

/-- Unfolding identity for `piAKernel0`. -/
theorem piAKernel0_def (a b : ℝ) {n₀ n₁ n₂ : ℕ}
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    piAKernel0 a b Gp =
      mulLinftyConstRight Gp.A0 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) :=
  rfl

/-- PIE lower Volterra kernel $\hat{A}_1(s, \theta) \in
L_\infty^{n_{\mathbf{x}} \times n_{\mathbf{x}}}([a, b]^2)$. -/
@[expose] def piAKernel1 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂) :=
  let U1 := matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)
  let RD1 := rdKernel1 a b Gb
  let RD2 := rdKernel2 a b Gb
  mulLinftyLeft2 Gp.A0 RD1 +
    mulLinfty2ConstRight Gp.A1 U1 +
    kernelIteratedIntegral a b (fun _ _ ↦ a) (fun _ θ ↦ θ)
      measurable_const measurable_snd
      (fun _ _θ hs _ ↦ ⟨le_rfl, le_trans hs.1.le hs.2.le⟩)
      (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
      Gp.A1 RD2 +
    kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun s _ ↦ s)
      measurable_snd measurable_fst
      (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
      (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
      Gp.A1 RD1 +
    kernelIteratedIntegral a b (fun s _ ↦ s) (fun _ _ ↦ b)
      measurable_fst measurable_const
      (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
      (fun _s _ hs _ ↦ ⟨le_trans hs.1.le hs.2.le, le_rfl⟩)
      Gp.A2 RD1

/-- Unfolding identity for `piAKernel1`. -/
theorem piAKernel1_def (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    piAKernel1 a b Gb Gp =
      mulLinftyLeft2 Gp.A0 (rdKernel1 a b Gb) +
        mulLinfty2ConstRight Gp.A1 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) +
        kernelIteratedIntegral a b (fun _ _ ↦ a) (fun _ θ ↦ θ)
          measurable_const measurable_snd
          (fun _ _θ hs _ ↦ ⟨le_rfl, le_trans hs.1.le hs.2.le⟩)
          (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
          Gp.A1 (rdKernel2 a b Gb) +
        kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun s _ ↦ s)
          measurable_snd measurable_fst
          (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
          (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
          Gp.A1 (rdKernel1 a b Gb) +
        kernelIteratedIntegral a b (fun s _ ↦ s) (fun _ _ ↦ b)
          measurable_fst measurable_const
          (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
          (fun _s _ hs _ ↦ ⟨le_trans hs.1.le hs.2.le, le_rfl⟩)
          Gp.A2 (rdKernel1 a b Gb) :=
  rfl

/-- PIE upper Volterra kernel $\hat{A}_2(s, \theta) \in
L_\infty^{n_{\mathbf{x}} \times n_{\mathbf{x}}}([a, b]^2)$. -/
@[expose] def piAKernel2 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (nxDim n₀ n₁ n₂) :=
  let U1 := matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)
  let RD1 := rdKernel1 a b Gb
  let RD2 := rdKernel2 a b Gb
  mulLinftyLeft2 Gp.A0 RD2 +
    mulLinfty2ConstRight Gp.A2 U1 +
    kernelIteratedIntegral a b (fun _ _ ↦ a) (fun s _ ↦ s)
      measurable_const measurable_fst
      (fun _s _ hs _ ↦ ⟨le_rfl, le_trans hs.1.le hs.2.le⟩)
      (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
      Gp.A1 RD2 +
    kernelIteratedIntegral a b (fun s _ ↦ s) (fun _ θ ↦ θ)
      measurable_fst measurable_snd
      (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
      (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
      Gp.A2 RD2 +
    kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun _ _ ↦ b)
      measurable_snd measurable_const
      (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
      (fun _ _θ _ hθ ↦ ⟨le_trans hθ.1.le hθ.2.le, le_rfl⟩)
      Gp.A2 RD1

/-- Unfolding identity for `piAKernel2`. -/
theorem piAKernel2_def (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    piAKernel2 a b Gb Gp =
      mulLinftyLeft2 Gp.A0 (rdKernel2 a b Gb) +
        mulLinfty2ConstRight Gp.A2 (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) +
        kernelIteratedIntegral a b (fun _ _ ↦ a) (fun s _ ↦ s)
          measurable_const measurable_fst
          (fun _s _ hs _ ↦ ⟨le_rfl, le_trans hs.1.le hs.2.le⟩)
          (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
          Gp.A1 (rdKernel2 a b Gb) +
        kernelIteratedIntegral a b (fun s _ ↦ s) (fun _ θ ↦ θ)
          measurable_fst measurable_snd
          (fun _s _ hs _ ↦ Set.Ioo_subset_Icc_self hs)
          (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
          Gp.A2 (rdKernel2 a b Gb) +
        kernelIteratedIntegral a b (fun _ θ ↦ θ) (fun _ _ ↦ b)
          measurable_snd measurable_const
          (fun _ _θ _ hθ ↦ Set.Ioo_subset_Icc_self hθ)
          (fun _ _θ _ hθ ↦ ⟨le_trans hθ.1.le hθ.2.le, le_rfl⟩)
          Gp.A2 (rdKernel1 a b Gb) :=
  rfl

/-- PIE generator 3-PI operator $\mathcal{A} = \mathcal{P}_{\{\hat{A}_0, \hat{A}_1, \hat{A}_2\}}
\in \mathcal{L}(L_2^{n_{\mathbf{x}}}[a, b])$. -/
@[expose] def piAOp (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IntervalL2 a b (nxDim n₀ n₁ n₂) →L[ℝ] IntervalL2 a b (nxDim n₀ n₁ n₂) :=
  threePIOp (piAKernel0 a b Gp) (piAKernel1 a b Gb Gp) (piAKernel2 a b Gb Gp)

/-- Unfolding identity for `piAOp`. -/
theorem piAOp_def (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    piAOp a b Gb Gp =
      threePIOp (piAKernel0 a b Gp) (piAKernel1 a b Gb Gp) (piAKernel2 a b Gb Gp) :=
  rfl

/-! ### Separability and $[\Pi_3]$ membership for $\mathcal{T}$ and $\mathcal{R}_D$ -/

private lemma isSeparableKernel_shiftQMul (a b : ℝ) {p n₀ n₁ n₂ : ℕ}
    (M : Matrix (Fin p) (Fin (nsDim n₁ n₂)) ℝ)
    {K : ℝ → ℝ → Matrix (Fin p) (Fin (nxDim n₀ n₁ n₂)) ℝ}
    (hK_eq : ∀ s θ, K s θ = M * shiftQMatrix n₀ n₁ n₂ (s - θ))
    (hcont : ContinuousOn (fun z : ℝ × ℝ ↦ K z.1 z.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    IsSeparableKernel (IntervalLinfty2.ofContinuousOn K hcont) := by
  let H1 : ℝ → Matrix (Fin p) (Fin (nxDim n₀ n₁ n₂)) ℝ :=
    fun s ↦ M * shiftQMatrix n₀ n₁ n₂ s
  have hH1_cont : Continuous H1 := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [H1, Matrix.mul_apply]
    induction (Finset.univ : Finset (Fin (nsDim n₁ n₂))) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (continuous_const.mul ((continuous_apply j).comp ((continuous_apply k).comp
        (shiftQMatrix_continuous n₀ n₁ n₂)))).add ih
  let G1 : ℝ → Matrix (Fin (nxDim n₀ n₁ n₂)) (Fin (nxDim n₀ n₁ n₂)) ℝ := fun _ ↦ 1
  let H2 : ℝ → Matrix (Fin p) (Fin (nxDim n₀ n₁ n₂)) ℝ :=
    fun _ ↦ M * shiftQDerivMatrix n₀ n₁ n₂
  let G2 : ℝ → Matrix (Fin (nxDim n₀ n₁ n₂)) (Fin (nxDim n₀ n₁ n₂)) ℝ :=
    fun θ ↦ θ • (1 : Matrix (Fin (nxDim n₀ n₁ n₂)) (Fin (nxDim n₀ n₁ n₂)) ℝ)
  have hG2_cont : ContinuousOn G2 (Set.Icc a b) := continuousOn_id.smul continuousOn_const
  have hK1_cont := continuousOn_matrix_prod (a := a) (b := b) H1 G1
    hH1_cont.continuousOn continuousOn_const
  have hK2_cont := continuousOn_matrix_prod (a := a) (b := b) H2 G2
    continuousOn_const hG2_cont
  let K1 : IntervalLinfty2 a b p (nxDim n₀ n₁ n₂) :=
    IntervalLinfty2.ofContinuousOn (a := a) (b := b) (fun s θ ↦ H1 s * G1 θ) hK1_cont
  let K2 : IntervalLinfty2 a b p (nxDim n₀ n₁ n₂) :=
    IntervalLinfty2.ofContinuousOn (a := a) (b := b) (fun s θ ↦ H2 s * G2 θ) hK2_cont
  have heq : IntervalLinfty2.ofContinuousOn K hcont = K1 - K2 := by
    apply Lp.ext_iff.mpr
    filter_upwards [IntervalLinfty2.coeFn_ofContinuousOn K hcont,
      Lp.coeFn_sub K1 K2,
      IntervalLinfty2.coeFn_ofContinuousOn (a := a) (b := b) (fun s θ ↦ H1 s * G1 θ) hK1_cont,
      IntervalLinfty2.coeFn_ofContinuousOn (a := a) (b := b) (fun s θ ↦ H2 s * G2 θ) hK2_cont] with
      z hz hsub h1 h2
    rw [hz, hsub, Pi.sub_apply, h1, h2, ← map_sub matrixToEuclideanCLM]
    refine congrArg matrixToEuclideanCLM ?_
    rw [hK_eq, shiftQMatrix_sub, Matrix.mul_sub]
    simp only [H1, G1, H2, G2, Matrix.mul_smul, Matrix.mul_one]
  rw [heq]
  exact isSeparableKernel_sub
    (isSeparableKernel_prodContinuousOn (a := a) (b := b) H1 G1 hH1_cont.continuousOn
      continuousOn_const)
    (isSeparableKernel_prodContinuousOn (a := a) (b := b) H2 G2 continuousOn_const hG2_cont)

/-- Upper Volterra kernel `piTKernel2 a b Gb` of $\mathcal{T}$ is separable. -/
theorem isSeparableKernel_piTKernel2 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IsSeparableKernel (piTKernel2 a b Gb) :=
  isSeparableKernel_prodKernel _ _

/-- Lower Volterra kernel `piTKernel1 a b Gb` of $\mathcal{T}$ is separable. -/
theorem isSeparableKernel_piTKernel1 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IsSeparableKernel (piTKernel1 a b Gb) := by
  unfold piTKernel1
  exact isSeparableKernel_add
    (isSeparableKernel_shiftQMul a b (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂)
      (fun _ _ ↦ rfl) _)
    (isSeparableKernel_piTKernel2 a b Gb)

/-- The state-reconstruction operator `piTOp a b Gb` belongs to $[\Pi_3]$. -/
theorem isThreePIOp_piTOp (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IsThreePIOp (piTOp a b Gb) :=
  isThreePIOp_threePIOp _ (isSeparableKernel_piTKernel1 a b Gb)
    (isSeparableKernel_piTKernel2 a b Gb)

/-- Upper Volterra kernel `rdKernel2 a b Gb` of $\mathcal{R}_D$ is separable. -/
theorem isSeparableKernel_rdKernel2 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IsSeparableKernel (rdKernel2 a b Gb) :=
  isSeparableKernel_prodKernel _ _

/-- Lower Volterra kernel `rdKernel1 a b Gb` of $\mathcal{R}_D$ is separable. -/
theorem isSeparableKernel_rdKernel1 (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IsSeparableKernel (rdKernel1 a b Gb) := by
  unfold rdKernel1
  exact isSeparableKernel_add (isSeparableKernel_rdKernel2 a b Gb)
    (isSeparableKernel_shiftQMul a b (liftU2Matrix n₀ n₁ n₂) (fun _ _ ↦ rfl) _)

/-- The derivative-lifting operator `rdOp a b Gb` belongs to $[\Pi_3]$. -/
theorem isThreePIOp_rdOp (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IsThreePIOp (rdOp a b Gb) :=
  isThreePIOp_threePIOp _ (isSeparableKernel_rdKernel1 a b Gb)
    (isSeparableKernel_rdKernel2 a b Gb)

end Papers.arxiv_2212_08119
