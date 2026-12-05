module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.PIEKernels

/-!
# State Reconstruction Operator $\mathcal{T}_{\text{state}}$ and Right-Inverse Identities

This module formalizes the state-space reconstruction map
$\mathcal{T}_{\text{state}} : L_2^{n_{\mathbf{x}}}[a, b] \to W^n[a, b]$ and proves its
differential and $L_2$/derivative identifications with the 3-PI operators $\mathcal{T}$ and
$\mathcal{R}_D$.

## Main declarations

- **Block matrix Euclidean actions**: `shiftT_apply_split3`, `shiftQ_apply_split3`,
  `liftU2_apply_split3`.
- **State reconstruction and operator identities**: `boundaryQIntegral`, `piState`,
  `diffOp_piState`, `contTraceAt_piState_left`, `contTraceAt_piState_right`, `toL2_piState`,
  `allDerivs_piState`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section V (`\label{thm:T_map}`, Theorem 2(b)): right-inverse identity
    $\mathcal{D}(\mathcal{T}_{\text{state}}\hat{\mathbf{x}}) = \hat{\mathbf{x}}$ and agreement
    $\iota_{L_2}(\mathcal{T}_{\text{state}}\hat{\mathbf{x}}) = \mathcal{T}\hat{\mathbf{x}}$.
  - Appendix: lifting identity
    $(\mathcal{T}_{\text{state}}\hat{\mathbf{x}})_D = \mathcal{R}_D \hat{\mathbf{x}}$.

## Formalization Notes

None (inherits the $L_\infty$ boundary-kernel representation and shift-argument corrections from
`PDEParameters.lean` and `PIEKernels.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open scoped ENNReal Matrix
open MeasureTheory

/-! ### Block matrix action identities on `EuclideanSpace` -/

/-- Identity matrix action on `EuclideanSpace`. -/
theorem matrixToEuclideanCLM_one_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    matrixToEuclideanCLM (1 : Matrix (Fin m) (Fin m) ℝ) v = v := by
  ext i
  simp

/-- Zero matrix action on `EuclideanSpace`. -/
theorem matrixToEuclideanCLM_zero_apply {m k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    matrixToEuclideanCLM (0 : Matrix (Fin m) (Fin k) ℝ) v = 0 := by
  ext i
  simp

private lemma matrixToEuclideanCLM_smul_one_apply {m : ℕ} (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matrixToEuclideanCLM (τ • (1 : Matrix (Fin m) (Fin m) ℝ)) v = τ • v := by
  ext i
  simp

private lemma euclidIncl3_sum_eq_left_right {m₀ m₁ m₂ : ℕ}
    (v0 : EuclideanSpace ℝ (Fin m₀))
    (v1 : EuclideanSpace ℝ (Fin m₁))
    (v2 : EuclideanSpace ℝ (Fin m₂)) :
    euclidIncl30 v0 + euclidIncl31 v1 + euclidIncl32 v2 =
      euclidInclLeft (euclidInclLeft v0 + euclidInclRight v1) + euclidInclRight v2 := by
  simp only [euclidIncl30_def, euclidIncl31_def, euclidIncl32_def, map_add]

/-- Action of $T_{\text{shift}}(\tau)$ on a three-block vector in $\mathbb{R}^{n_S}$. -/
theorem shiftT_apply_split3 {n₁ n₂ : ℕ} (τ : ℝ)
    (v1 : EuclideanSpace ℝ (Fin n₁))
    (v2 v3 : EuclideanSpace ℝ (Fin n₂)) :
    matrixToEuclideanCLM (shiftTMatrix n₁ n₂ τ)
      (euclidIncl30 v1 + euclidIncl31 v2 + euclidIncl32 v3) =
      euclidIncl30 v1 + euclidIncl31 (v2 + τ • v3) + euclidIncl32 v3 := by
  rw [euclidIncl3_sum_eq_left_right, shiftTMatrix_def, matrixToEuclideanCLM_block2x2_apply,
    matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block2x1_apply]
  simp only [matrixToEuclideanCLM_one_apply, zero_apply,
    matrixToEuclideanCLM_smul_one_apply, add_zero, zero_add, euclidIncl30_def, euclidIncl31_def,
    euclidIncl32_def, map_add, map_zero]
  abel_nf

/-- Action of $Q_{\text{shift}}(\tau)$ on a three-block vector in $\mathbb{R}^{n_{\mathbf{x}}}$. -/
theorem shiftQ_apply_split3 {n₀ n₁ n₂ : ℕ} (τ : ℝ)
    (w0 : EuclideanSpace ℝ (Fin n₀))
    (w1 : EuclideanSpace ℝ (Fin n₁))
    (w2 : EuclideanSpace ℝ (Fin n₂)) :
    matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ τ)
      (euclidIncl30 w0 + euclidIncl31 w1 + euclidIncl32 w2) =
      euclidIncl30 w1 + euclidIncl31 (τ • w2) + euclidIncl32 w2 := by
  rw [euclidIncl3_sum_eq_left_right, shiftQMatrix_def, matrixToEuclideanCLM_block2x2_apply,
    matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block2x1_apply]
  simp only [matrixToEuclideanCLM_one_apply, zero_apply,
    matrixToEuclideanCLM_smul_one_apply, add_zero, zero_add, euclidIncl30_def, euclidIncl31_def,
    euclidIncl32_def, map_add, map_zero]

private lemma injectState_projState_apply_split3 {n₀ n₁ n₂ : ℕ}
    (v1 : EuclideanSpace ℝ (Fin n₁))
    (v2 v3 : EuclideanSpace ℝ (Fin n₂)) :
    matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂)
      (euclidIncl30 v1 + euclidIncl31 v2 + euclidIncl32 v3) =
      euclidIncl31 v1 + euclidIncl32 v2 := by
  rw [euclidIncl3_sum_eq_left_right, matrixToEuclideanCLM_mul, ContinuousLinearMap.comp_apply,
    projStateMatrix_def, matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_one_apply,
    matrixToEuclideanCLM_zero_apply, add_zero, injectStateMatrix_def,
    matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block2x1_apply]
  simp only [matrixToEuclideanCLM_one_apply, zero_apply, add_zero, zero_add,
    euclidIncl31_def, euclidIncl32_def, map_zero]

private lemma liftU1_apply_split3 {n₀ n₁ n₂ : ℕ}
    (w0 : EuclideanSpace ℝ (Fin n₀))
    (w1 : EuclideanSpace ℝ (Fin n₁))
    (w2 : EuclideanSpace ℝ (Fin n₂)) :
    matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)
      (euclidIncl30 w0 + euclidIncl31 w1 + euclidIncl32 w2) =
      euclidInclLeft (euclidIncl30 w0) +
        euclidInclRight (euclidIncl30 w1 + euclidIncl32 w2) := by
  rw [euclidIncl3_sum_eq_left_right, liftU1Matrix_def, matrixToEuclideanCLM_block2x1_apply,
    matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block2x2_apply,
    matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block2x2_apply]
  simp only [matrixToEuclideanCLM_one_apply, zero_apply, map_zero,
    euclidIncl30_def, euclidIncl32_def, add_zero, zero_add]

/-- Action of $U_2$ on a three-block vector in $\mathbb{R}^{n_S}$. -/
theorem liftU2_apply_split3 {n₀ n₁ n₂ : ℕ}
    (v1 : EuclideanSpace ℝ (Fin n₁))
    (v2 v3 : EuclideanSpace ℝ (Fin n₂)) :
    matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)
      (euclidIncl30 v1 + euclidIncl31 v2 + euclidIncl32 v3) =
      euclidInclLeft (euclidIncl31 v1 + euclidIncl32 v2) +
        euclidInclRight (euclidIncl31 v3) := by
  rw [euclidIncl3_sum_eq_left_right, liftU2Matrix_def, matrixToEuclideanCLM_block2x1_apply,
    matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block2x2_apply,
    matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block1x2_apply,
    matrixToEuclideanCLM_block2x1_apply]
  simp only [matrixToEuclideanCLM_one_apply, zero_apply, map_zero,
    euclidIncl31_def, euclidIncl32_def, add_zero, zero_add]

/-! ### State-space reconstruction map $\mathcal{T}_{\text{state}}$ and boundary data -/

/-- Left boundary trace vector $b_Q(\hat{\mathbf{x}}) =
\int_a^b B_Q(\theta)\hat{\mathbf{x}}(\theta)\,d\theta \in \mathbb{R}^{n_S}$ induced by
$\hat{\mathbf{x}} \in L_2^{n_{\mathbf{x}}}[a, b]$. -/
def boundaryQIntegral (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    EuclideanSpace ℝ (Fin (nsDim n₁ n₂)) :=
  ∫ θ in a..b, boundaryQFn a b Gb θ (xf θ)

/-- Unfolding identity for `boundaryQIntegral`. -/
theorem boundaryQIntegral_def (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    boundaryQIntegral a b Gb xf = ∫ θ in a..b, boundaryQFn a b Gb θ (xf θ) := by
  unfold boundaryQIntegral
  rfl

/-- State-space reconstruction map $\mathcal{T}_{\text{state}} :
L_2^{n_{\mathbf{x}}}[a, b] \to W^n[a, b]$ associating to $\hat{\mathbf{x}} =
(\hat{\mathbf{x}}_0, \hat{\mathbf{x}}_1, \hat{\mathbf{x}}_2)$ the Sobolev state
$\mathbf{x} = \mathcal{T}\hat{\mathbf{x}}$ with left endpoint traces $b_Q(\hat{\mathbf{x}})$
and highest spatial derivatives $\hat{\mathbf{x}}$. -/
def piState (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) : SobolevState a b n₀ n₁ n₂ where
  x0 := IntervalL2.proj30 xf
  x1 := IntervalH1.ofPrimitive hab.le
    (euclidProj30 (boundaryQIntegral a b Gb xf)) (IntervalL2.proj31 xf)
  x2 := IntervalH2.ofPrimitive hab.le
    (euclidProj31 (boundaryQIntegral a b Gb xf))
    (euclidProj32 (boundaryQIntegral a b Gb xf))
    (IntervalL2.proj32 xf)

/-- Unfolding identity for `piState`. -/
theorem piState_def (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    piState a b hab Gb xf =
      { x0 := IntervalL2.proj30 xf
        x1 := IntervalH1.ofPrimitive hab.le
          (euclidProj30 (boundaryQIntegral a b Gb xf)) (IntervalL2.proj31 xf)
        x2 := IntervalH2.ofPrimitive hab.le
          (euclidProj31 (boundaryQIntegral a b Gb xf))
          (euclidProj32 (boundaryQIntegral a b Gb xf))
          (IntervalL2.proj32 xf) } := by
  unfold piState
  rfl

/-- Right inverse on highest derivatives:
$\mathcal{D}(\mathcal{T}_{\text{state}}\hat{\mathbf{x}}) = \hat{\mathbf{x}}$. -/
@[simp]
theorem diffOp_piState (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    SobolevState.diffOp (piState a b hab Gb xf) = xf := by
  simp only [SobolevState.diffOp_def, piState, IntervalH1.deriv_ofPrimitive,
    IntervalH2.deriv2_ofPrimitive, IntervalL2.incl3_proj3_sum]

/-- Left boundary trace of $\mathcal{T}_{\text{state}}\hat{\mathbf{x}}$ at $s = a$:
$(\mathcal{T}_{\text{state}}\hat{\mathbf{x}})_c(a) = b_Q(\hat{\mathbf{x}})$. -/
theorem contTraceAt_piState_left (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    SobolevState.contTraceAt (piState a b hab Gb xf) a = boundaryQIntegral a b Gb xf := by
  simp only [SobolevState.contTraceAt_def, piState]
  change euclidIncl30 (IntervalH1.evalLeft _) +
    euclidIncl31 (IntervalH2.evalLeft _) +
    euclidIncl32 (IntervalH2.derivEvalLeft _) = _
  rw [IntervalH1.evalLeft_ofPrimitive hab, IntervalH2.evalLeft_ofPrimitive hab,
    IntervalH2.derivEvalLeft_ofPrimitive hab, euclidIncl3_proj3_sum]

private lemma integrableOn_mulLinfty {a b : ℝ} {p q : ℕ}
    (K : IntervalLinfty a b p q) (v : IntervalL2 a b q) :
    IntegrableOn (fun θ ↦ K θ (v θ)) (Set.Ioo a b) volume := by
  refine (IntervalL2.integrableOn_Ioo (IntervalLinfty.mulCLM K v)).congr_fun_ae ?_
  exact IntervalLinfty.coeFn_mulCLM K v

/-- Interval integrability of `K θ (v θ)` for `K ∈ IntervalLinfty` and `v ∈ IntervalL2`. -/
theorem intervalIntegrable_mulLinfty {a b : ℝ} (hab : a ≤ b) {p q : ℕ}
    (K : IntervalLinfty a b p q) (v : IntervalL2 a b q) :
    IntervalIntegrable (fun θ ↦ K θ (v θ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact integrableOn_mulLinfty K v

private lemma integrableOn_continuous_clm_mulL2 {a b : ℝ} {p q : ℕ}
    {M : ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hM : ContinuousOn M (Set.Icc a b)) (v : IntervalL2 a b q) :
    IntegrableOn (fun θ ↦ M θ (v θ)) (Set.Ioo a b) volume := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hM with ⟨C, hC⟩
  have hmeas : AEStronglyMeasurable (fun θ ↦ M θ (v θ)) (volume.restrict (Set.Ioo a b)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (((hM.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).prodMk
        (Lp.aestronglyMeasurable v))
  have hb : IntegrableOn (fun θ ↦ max C 0 * ‖v θ‖) (Set.Ioo a b) volume :=
    ((IntervalL2.integrableOn_Ioo v).norm).const_mul (max C 0)
  refine hb.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  exact mul_le_mul_of_nonneg_right
    (le_trans (hC θ (Set.Ioo_subset_Icc_self hθ)) (le_max_left C (0 : ℝ))) (norm_nonneg _)

/-- Interval integrability of `M θ (v θ)` for `M` continuous on `[a, b]` and `v ∈ IntervalL2`. -/
theorem intervalIntegrable_continuous_clm_mulL2 {a b : ℝ} (hab : a ≤ b) {p q : ℕ}
    {M : ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hM : ContinuousOn M (Set.Icc a b)) (v : IntervalL2 a b q) :
    IntervalIntegrable (fun θ ↦ M θ (v θ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact integrableOn_continuous_clm_mulL2 hM v

private lemma continuous_matrixCLM {p q : ℕ} {M : ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hM : Continuous M) : Continuous (fun t ↦ matrixToEuclideanCLM (M t)) :=
  (matrixToEuclideanCLM.toLinearMap.continuous_of_finiteDimensional).comp hM

/-- Continuity of $\theta \mapsto Q_{\text{shift}}(s - \theta)$. -/
theorem continuous_shiftQ_sub (n₀ n₁ n₂ : ℕ) (s : ℝ) :
    Continuous (fun θ : ℝ ↦ matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (s - θ))) := by
  refine continuous_matrixCLM (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  obtain ⟨i1 | i2, rfl⟩ := finSumFinEquiv.surjective i
  · obtain ⟨i1a | i1b, rfl⟩ := finSumFinEquiv.surjective i1
    · obtain ⟨j1 | j2, rfl⟩ := finSumFinEquiv.surjective j
      · obtain ⟨j1a | j1b, rfl⟩ := finSumFinEquiv.surjective j1 <;>
          simp [shiftQMatrix_def, block2x2_def, block2x1_def, block1x2_def] <;>
          continuity
      · simp [shiftQMatrix_def, block2x2_def, block2x1_def, block1x2_def]
        continuity
    · obtain ⟨j1 | j2, rfl⟩ := finSumFinEquiv.surjective j
      · simp [shiftQMatrix_def, block2x2_def, block2x1_def, block1x2_def]
        continuity
      · simp [shiftQMatrix_def, block2x2_def, block2x1_def, block1x2_def]
        continuity
  · obtain ⟨j1 | j2, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp [shiftQMatrix_def, block2x2_def, block2x1_def, block1x2_def] <;>
      continuity

/-- Continuity of $s \mapsto T_{\text{shift}}(s - a)$. -/
theorem continuous_shiftT_sub (n₁ n₂ : ℕ) (a : ℝ) :
    Continuous (fun s : ℝ ↦ matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))) := by
  refine continuous_matrixCLM (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  obtain ⟨i1 | i2, rfl⟩ := finSumFinEquiv.surjective i
  · obtain ⟨i1a | i1b, rfl⟩ := finSumFinEquiv.surjective i1
    · obtain ⟨j1 | j2, rfl⟩ := finSumFinEquiv.surjective j
      · obtain ⟨j1a | j1b, rfl⟩ := finSumFinEquiv.surjective j1 <;>
          simp [shiftTMatrix_def, block2x2_def, block2x1_def, block1x2_def] <;>
          continuity
      · simp [shiftTMatrix_def, block2x2_def, block2x1_def, block1x2_def]
        continuity
    · obtain ⟨j1 | j2, rfl⟩ := finSumFinEquiv.surjective j
      · obtain ⟨j1a | j1b, rfl⟩ := finSumFinEquiv.surjective j1 <;>
          simp [shiftTMatrix_def, block2x2_def, block2x1_def, block1x2_def] <;>
          continuity
      · simp [shiftTMatrix_def, block2x2_def, block2x1_def, block1x2_def]
        continuity
  · obtain ⟨j1 | j2, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp [shiftTMatrix_def, block2x2_def, block2x1_def, block1x2_def] <;>
      continuity

private lemma intervalIntegrable_clm_comp_L2 {a b : ℝ} (hab : a ≤ b) {p q : ℕ}
    (L : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (v : IntervalL2 a b q) :
    IntervalIntegrable (fun θ ↦ L (v θ)) volume a b :=
  intervalIntegrable_continuous_clm_mulL2 hab (M := fun _ ↦ L) continuousOn_const v

private lemma intervalIntegrable_clm_comp {a b : ℝ} {p q : ℕ}
    (L : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {f : ℝ → EuclideanSpace ℝ (Fin q)} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun θ ↦ L (f θ)) volume a b :=
  ⟨(hf.1.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable hf.1.1)
      (Filter.Eventually.of_forall fun _ ↦ ContinuousLinearMap.le_opNorm _ _),
    (hf.2.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable hf.2.1)
      (Filter.Eventually.of_forall fun _ ↦ ContinuousLinearMap.le_opNorm _ _)⟩

/-- Right boundary trace of $\mathcal{T}_{\text{state}}\hat{\mathbf{x}}$ at $s = b$:
$(\mathcal{T}_{\text{state}}\hat{\mathbf{x}})_c(b) =
T_{\text{shift}}(b - a) b_Q(\hat{\mathbf{x}}) +
\int_a^b Q_{\text{shift}}(b - \theta)\hat{\mathbf{x}}(\theta)\,d\theta$. -/
theorem contTraceAt_piState_right (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    SobolevState.contTraceAt (piState a b hab Gb xf) b =
      matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (b - a)) (boundaryQIntegral a b Gb xf) +
        ∫ θ in a..b, matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (b - θ)) (xf θ) := by
  let x := piState a b hab Gb xf
  have h1 : IntervalH1.evalRight x.x1 =
      euclidProj30 (boundaryQIntegral a b Gb xf) + ∫ θ in a..b, IntervalL2.proj31 xf θ := by
    rw [IntervalH1.evalRight_eq_evalLeft_add_integral hab.le]
    simp [x, piState_def, IntervalH1.evalLeft_ofPrimitive hab]
  have h2d : IntervalH2.derivEvalRight x.x2 =
      euclidProj32 (boundaryQIntegral a b Gb xf) + ∫ θ in a..b, IntervalL2.proj32 xf θ := by
    rw [IntervalH2.derivEvalRight_def, IntervalH1.evalRight_eq_evalLeft_add_integral hab.le,
      IntervalH2.deriv_derivH1]
    change IntervalH2.derivEvalLeft x.x2 + ∫ θ in a..b, IntervalH2.deriv2 x.x2 θ = _
    simp [x, piState_def, IntervalH2.derivEvalLeft_ofPrimitive hab]
  have h2v : IntervalH2.evalRight x.x2 =
      euclidProj31 (boundaryQIntegral a b Gb xf) +
        (b - a) • euclidProj32 (boundaryQIntegral a b Gb xf) +
        ∫ θ in a..b, (b - θ) • IntervalL2.proj32 xf θ := by
    rw [IntervalH2.evalRight_def, IntervalH1.evalRight_eq_evalLeft_add_integral hab.le]
    change IntervalH2.evalLeft x.x2 + ∫ τ in a..b, IntervalH2.deriv x.x2 τ = _
    have hint_d : ∫ τ in a..b, IntervalH2.deriv x.x2 τ =
        ∫ τ in a..b,
          (IntervalH2.derivEvalLeft x.x2 + ∫ θ in a..τ, IntervalH2.deriv2 x.x2 θ) := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      exact (ae_restrict_iff' measurableSet_Ioo).mp (IntervalH2.deriv_ae_eq_taylor hab.le x.x2)
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ IntervalH2.derivEvalLeft x.x2) volume a b :=
      intervalIntegrable_const
    have hint_i :
        IntervalIntegrable (fun τ ↦ ∫ θ in a..τ, IntervalH2.deriv2 x.x2 θ) volume a b := by
      have hcont : ContinuousOn (fun τ ↦ ∫ θ in a..τ, IntervalH2.deriv2 x.x2 θ) (Set.uIcc a b) := by
        have hint_Icc : IntegrableOn (IntervalH2.deriv2 x.x2) (Set.Icc a b) volume :=
          integrableOn_Icc_of_integrableOn_Ioo (IntervalL2.integrableOn_Ioo _)
        exact intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
          (by rwa [Set.uIcc_of_le hab.le])
      exact hcont.intervalIntegrable
    rw [hint_d, intervalIntegral.integral_add hint_c hint_i, intervalIntegral.integral_const,
      iterated_integral_eq_sub_smul (Set.right_mem_Icc.mpr hab.le) (IntervalH2.deriv2 x.x2)]
    simp only [x, piState_def, IntervalH2.evalLeft_ofPrimitive hab,
      IntervalH2.derivEvalLeft_ofPrimitive hab, IntervalH2.deriv2_ofPrimitive]
    abel
  have hQ_int : ∫ θ in a..b, matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (b - θ)) (xf θ) =
      euclidIncl30 (∫ θ in a..b, IntervalL2.proj31 xf θ) +
        euclidIncl31 (∫ θ in a..b, (b - θ) • IntervalL2.proj32 xf θ) +
        euclidIncl32 (∫ θ in a..b, IntervalL2.proj32 xf θ) := by
    have hp1 : IntervalIntegrable (IntervalL2.proj31 xf) volume a b :=
      IntervalL2.intervalIntegrable hab.le _
    have hp2 : IntervalIntegrable (IntervalL2.proj32 xf) volume a b :=
      IntervalL2.intervalIntegrable hab.le _
    have hp2w : IntervalIntegrable (fun θ ↦ (b - θ) • IntervalL2.proj32 xf θ) volume a b :=
      hp2.continuousOn_smul (by fun_prop : ContinuousOn (fun θ ↦ b - θ) (Set.uIcc a b))
    have hL1 := intervalIntegrable_clm_comp_L2 hab.le
      (euclidIncl30 (m₀ := n₁) (m₁ := n₂) (m₂ := n₂)) (IntervalL2.proj31 xf)
    have hL2 : IntervalIntegrable
        (fun θ ↦ euclidIncl31 (m₀ := n₁) (m₁ := n₂) (m₂ := n₂)
          ((b - θ) • IntervalL2.proj32 xf θ)) volume a b := by
      simpa only [map_smul] using
        (intervalIntegrable_clm_comp_L2 hab.le
          (euclidIncl31 (m₀ := n₁) (m₁ := n₂) (m₂ := n₂)) (IntervalL2.proj32 xf)).continuousOn_smul
          (by fun_prop : ContinuousOn (fun θ ↦ b - θ) (Set.uIcc a b))
    have hL3 := intervalIntegrable_clm_comp_L2 hab.le
      (euclidIncl32 (m₀ := n₁) (m₁ := n₂) (m₂ := n₂)) (IntervalL2.proj32 xf)
    rw [← euclidIncl30.intervalIntegral_comp_comm hp1,
      ← euclidIncl31.intervalIntegral_comp_comm hp2w,
      ← euclidIncl32.intervalIntegral_comp_comm hp2,
      ← intervalIntegral.integral_add hL1 hL2,
      ← intervalIntegral.integral_add (hL1.add hL2) hL3]
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (IntervalL2.coeFn_proj31 xf),
      (ae_restrict_iff' measurableSet_Ioo).mp (IntervalL2.coeFn_proj32 xf)] with θ h1 h2 hθmem
    have hsplit : xf θ = euclidIncl30 (euclidProj30 (xf θ)) +
        euclidIncl31 (euclidProj31 (xf θ)) + euclidIncl32 (euclidProj32 (xf θ)) :=
      (euclidIncl3_proj3_sum (xf θ)).symm
    conv_lhs => rw [hsplit]
    rw [shiftQ_apply_split3, h1 hθmem, h2 hθmem]
  change euclidIncl30 (IntervalH1.evalRight x.x1) +
    euclidIncl31 (IntervalH2.evalRight x.x2) +
    euclidIncl32 (IntervalH2.derivEvalRight x.x2) = _
  rw [h1, h2v, h2d, hQ_int]
  conv_rhs =>
    rw [← euclidIncl3_proj3_sum (boundaryQIntegral a b Gb xf), shiftT_apply_split3]
  simp only [map_add]
  abel

/-- Embedding $\mathcal{T}_{\text{state}}\hat{\mathbf{x}}$ into $L_2^{n_{\mathbf{x}}}[a, b]$
agrees with the 3-PI operator $\mathcal{T}\hat{\mathbf{x}}$. -/
theorem toL2_piState (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    SobolevState.toL2 (piState a b hab Gb xf) = piTOp a b Gb xf := by
  let x := piState a b hab Gb xf
  apply Lp.ext_iff.mpr
  have hT := coeFn_threePIOp (piTKernel0 a b n₀ n₁ n₂) (piTKernel1 a b Gb) (piTKernel2 a b Gb) xf
  have hG0 := IntervalLinfty.coeFn_const a b
    (matrixToEuclideanCLM
      (block2x2 (block2x2 (1 : Matrix (Fin n₀) (Fin n₀) ℝ) 0 0 (0 : Matrix (Fin n₁) (Fin n₁) ℝ))
        0 0 (0 : Matrix (Fin n₂) (Fin n₂) ℝ)))
  filter_upwards [Lp.coeFn_add (IntervalL2.incl30 x.x0 + IntervalL2.incl31 (IntervalH1.value x.x1))
      (IntervalL2.incl32 (IntervalH2.value x.x2)),
    Lp.coeFn_add (IntervalL2.incl30 x.x0) (IntervalL2.incl31 (IntervalH1.value x.x1)),
    IntervalL2.coeFn_incl30 x.x0, IntervalL2.coeFn_incl31 (IntervalH1.value x.x1),
    IntervalL2.coeFn_incl32 (IntervalH2.value x.x2),
    IntervalH1.value_ae_eq_taylor hab.le x.x1, IntervalH2.value_ae_eq_taylor hab.le x.x2,
    IntervalL2.coeFn_proj30 xf,
    hT, hG0, coeFn_piTKernel2 a b Gb, coeFn_piTKernel1 a b Gb,
    ae_restrict_mem measurableSet_Ioo] with
    s ha1 ha2 hi0 hi1 hi2 ht1 ht2 hp0 hTs hG0s hG2s hG1s hs
  rw [SobolevState.toL2_def, ha1, Pi.add_apply, ha2, Pi.add_apply, hi0, hi1, hi2, ht1, ht2]
  simp only [x, piState_def, IntervalH1.evalLeft_ofPrimitive hab, IntervalH1.deriv_ofPrimitive,
    IntervalH2.evalLeft_ofPrimitive hab, IntervalH2.derivEvalLeft_ofPrimitive hab,
    IntervalH2.deriv2_ofPrimitive]
  rw [hp0, piTOp_def, hTs, piTKernel0_def, hG0s, Function.const_apply]
  have hG0_apply : matrixToEuclideanCLM
      (block2x2 (block2x2 (1 : Matrix (Fin n₀) (Fin n₀) ℝ) 0 0 (0 : Matrix (Fin n₁) (Fin n₁) ℝ))
        0 0 (0 : Matrix (Fin n₂) (Fin n₂) ℝ)) (xf s) =
      euclidIncl30 (euclidProj30 (xf s)) := by
    have hsp : xf s = euclidIncl30 (euclidProj30 (xf s)) +
        euclidIncl31 (euclidProj31 (xf s)) + euclidIncl32 (euclidProj32 (xf s)) :=
      (euclidIncl3_proj3_sum (xf s)).symm
    have h1 : euclidIncl30 (m₁ := n₁) (m₂ := n₂) (euclidProj30 (xf s)) +
        euclidIncl31 (m₀ := n₀) (m₂ := n₂) (euclidProj31 (xf s)) +
        euclidIncl32 (m₀ := n₀) (m₁ := n₁) (euclidProj32 (xf s)) =
        euclidInclLeft (euclidInclLeft (euclidProj30 (xf s)) +
          euclidInclRight (euclidProj31 (xf s))) + euclidInclRight (euclidProj32 (xf s)) := by
      simp only [euclidIncl30_def, euclidIncl31_def, euclidIncl32_def, map_add]
    conv_rhs => rw [euclidIncl30_def]
    rw [hsp, h1]
    rw [matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_block2x2_apply]
    simp only [matrixToEuclideanCLM_one_apply, zero_apply, map_zero, add_zero]
    congr 2
    ext i
    simp
  have hQ_cont : Continuous (fun θ : ℝ ↦
      matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
        shiftQMatrix n₀ n₁ n₂ (s - θ))) := by
    have heq : (fun θ : ℝ ↦
        matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftQMatrix n₀ n₁ n₂ (s - θ))) =
        fun θ : ℝ ↦
          (matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂)).comp
            (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (s - θ))) := by
      funext θ; rw [matrixToEuclideanCLM_mul]
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ _ _ _) _).continuous.comp (continuous_shiftQ_sub n₀ n₁ n₂ s)
  have hG1_split : ∫ θ in a..s, piTKernel1 a b Gb (s, θ) (xf θ) =
      (∫ θ in a..s, matrixToEuclideanCLM
        (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ))
        (xf θ)) +
      ∫ θ in a..s, piTKernel2 a b Gb (s, θ) (xf θ) := by
    have hint1 : IntervalIntegrable
        (fun θ ↦ matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)) volume a s :=
      (intervalIntegrable_continuous_clm_mulL2 hab.le hQ_cont.continuousOn xf).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    have hint2 : IntervalIntegrable (fun θ ↦ piTKernel2 a b Gb (s, θ) (xf θ)) volume a s := by
      have hint_ab : IntervalIntegrable
          (fun θ ↦ (matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
            shiftTMatrix n₁ n₂ (s - a))).comp (boundaryQFn a b Gb θ) (xf θ)) volume a b := by
        simpa only [ContinuousLinearMap.comp_apply] using
          intervalIntegrable_clm_comp
            (matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
              shiftTMatrix n₁ n₂ (s - a)))
            (intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf)
      refine (hint_ab.mono_set (by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
        exact Set.Icc_subset_Icc le_rfl hs.2.le)).congr_ae ?_
      change ∀ᵐ θ ∂volume.restrict (Set.uIoc a s), _
      rw [Set.uIoc_of_le hs.1.le, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hG2s] with θ hθ hmem
      exact congrArg (fun L ↦ L (xf θ)) (hθ ⟨hmem.1, lt_of_le_of_lt hmem.2 hs.2⟩).symm
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hG1s] with θ hθ hmem
    rw [hθ ⟨hmem.1, lt_of_le_of_lt hmem.2 hs.2⟩, add_apply]
  have hG2_sum : (∫ θ in a..s, piTKernel2 a b Gb (s, θ) (xf θ)) +
      (∫ θ in s..b, piTKernel2 a b Gb (s, θ) (xf θ)) =
      matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
        shiftTMatrix n₁ n₂ (s - a)) (boundaryQIntegral a b Gb xf) := by
    have hint_ab : IntervalIntegrable
        (fun θ ↦ matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftTMatrix n₁ n₂ (s - a)) (boundaryQFn a b Gb θ (xf θ))) volume a b :=
      intervalIntegrable_clm_comp
        (matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftTMatrix n₁ n₂ (s - a)))
        (intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf)
    have hcongr_as : ∫ θ in a..s, piTKernel2 a b Gb (s, θ) (xf θ) =
        ∫ θ in a..s, matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftTMatrix n₁ n₂ (s - a)) (boundaryQFn a b Gb θ (xf θ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hs.1.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hG2s] with θ hθ hmem
      rw [hθ ⟨hmem.1, lt_of_le_of_lt hmem.2 hs.2⟩, ContinuousLinearMap.comp_apply]
    have hcongr_sb : ∫ θ in s..b, piTKernel2 a b Gb (s, θ) (xf θ) =
        ∫ θ in s..b, matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
          shiftTMatrix n₁ n₂ (s - a)) (boundaryQFn a b Gb θ (xf θ)) := by
      rw [intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_of_le hs.2.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hG2s] with θ hθ hmem
      rw [hθ ⟨lt_trans hs.1 hmem.1, hmem.2⟩, ContinuousLinearMap.comp_apply]
    rw [hcongr_as, hcongr_sb,
      intervalIntegral.integral_add_adjacent_intervals
        (hint_ab.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
                              exact Set.Icc_subset_Icc le_rfl hs.2.le))
        (hint_ab.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.2.le]
                              exact Set.Icc_subset_Icc hs.1.le le_rfl)),
      boundaryQIntegral_def]
    exact (matrixToEuclideanCLM (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ *
      shiftTMatrix n₁ n₂ (s - a))).intervalIntegral_comp_comm
      (intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf)
  have hQ_s : ∫ θ in a..s, matrixToEuclideanCLM
      (injectStateMatrix n₀ n₁ n₂ * projStateMatrix n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ) =
      euclidIncl31 (∫ θ in a..s, IntervalL2.proj31 xf θ) +
        euclidIncl32 (∫ θ in a..s, (s - θ) • IntervalL2.proj32 xf θ) := by
    have hp1 : IntervalIntegrable (IntervalL2.proj31 xf) volume a s :=
      (IntervalL2.intervalIntegrable hab.le _).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    have hp2 : IntervalIntegrable (IntervalL2.proj32 xf) volume a s :=
      (IntervalL2.intervalIntegrable hab.le _).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    have hp2w : IntervalIntegrable (fun θ ↦ (s - θ) • IntervalL2.proj32 xf θ) volume a s :=
      hp2.continuousOn_smul (by fun_prop : ContinuousOn (fun θ ↦ s - θ) (Set.uIcc a s))
    have hL1 : IntervalIntegrable
        (fun θ ↦ euclidIncl31 (m₀ := n₀) (m₁ := n₁) (m₂ := n₂)
          (IntervalL2.proj31 xf θ)) volume a s :=
      (intervalIntegrable_clm_comp_L2 hab.le
        (euclidIncl31 (m₀ := n₀) (m₁ := n₁) (m₂ := n₂)) (IntervalL2.proj31 xf)).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    have hL2 : IntervalIntegrable
        (fun θ ↦ euclidIncl32 (m₀ := n₀) (m₁ := n₁) (m₂ := n₂)
          ((s - θ) • IntervalL2.proj32 xf θ)) volume a s := by
      simpa only [map_smul] using
        ((intervalIntegrable_clm_comp_L2 hab.le
          (euclidIncl32 (m₀ := n₀) (m₁ := n₁) (m₂ := n₂)) (IntervalL2.proj32 xf)).mono_set
          (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
              exact Set.Icc_subset_Icc le_rfl hs.2.le)).continuousOn_smul
          (by fun_prop : ContinuousOn (fun θ ↦ s - θ) (Set.uIcc a s))
    rw [← euclidIncl31.intervalIntegral_comp_comm hp1,
      ← euclidIncl32.intervalIntegral_comp_comm hp2w,
      ← intervalIntegral.integral_add hL1 hL2]
    rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hsub : Set.Ioo a s ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo le_rfl hs.2.le
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset hsub (IntervalL2.coeFn_proj31 xf)),
      (ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset hsub (IntervalL2.coeFn_proj32 xf))] with θ h1 h2 hθmem
    have hsplit : xf θ = euclidIncl30 (euclidProj30 (xf θ)) +
        euclidIncl31 (euclidProj31 (xf θ)) + euclidIncl32 (euclidProj32 (xf θ)) :=
      (euclidIncl3_proj3_sum (xf θ)).symm
    conv_lhs => rw [hsplit]
    rw [matrixToEuclideanCLM_mul, ContinuousLinearMap.comp_apply, shiftQ_apply_split3,
      injectState_projState_apply_split3, h1 hθmem, h2 hθmem]
  rw [hG0_apply, hG1_split]
  simp only [add_assoc]
  congr 1
  refine Eq.trans ?_ (congrArg₂ (· + ·) hQ_s hG2_sum).symm
  conv_rhs =>
    rw [← euclidIncl3_proj3_sum (boundaryQIntegral a b Gb xf), matrixToEuclideanCLM_mul,
      ContinuousLinearMap.comp_apply, shiftT_apply_split3, injectState_projState_apply_split3]
  simp only [map_add]
  abel

/-- Derivative lifting identity $\mathbf{x}_D = \mathcal{R}_D \hat{\mathbf{x}}$ for
$\mathbf{x} = \mathcal{T}_{\text{state}}\hat{\mathbf{x}}$ (`Appendix`). -/
theorem allDerivs_piState (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    SobolevState.allDerivs (piState a b hab Gb xf) = rdOp a b Gb xf := by
  let x := piState a b hab Gb xf
  apply Lp.ext_iff.mpr
  have hRD := coeFn_threePIOp
    (IntervalLinfty.const a b (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)))
    (rdKernel1 a b Gb) (rdKernel2 a b Gb) xf
  have hU1 := IntervalLinfty.coeFn_const a b (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂))
  filter_upwards [Lp.coeFn_add (IntervalL2.inclLeft (SobolevState.toL2 x))
      (IntervalL2.inclRight (IntervalL2.incl30 (IntervalH1.deriv x.x1) +
        IntervalL2.incl31 (IntervalH2.deriv x.x2) +
        IntervalL2.incl32 (IntervalH2.deriv2 x.x2))),
    IntervalL2.coeFn_inclLeft (m₂ := nsDim n₁ n₂) (SobolevState.toL2 x),
    IntervalL2.coeFn_inclRight (m₁ := nxDim n₀ n₁ n₂)
      (IntervalL2.incl30 (IntervalH1.deriv x.x1) +
        IntervalL2.incl31 (IntervalH2.deriv x.x2) +
        IntervalL2.incl32 (IntervalH2.deriv2 x.x2)),
    Lp.coeFn_add (IntervalL2.incl30 (IntervalH1.deriv x.x1) +
        IntervalL2.incl31 (IntervalH2.deriv x.x2))
      (IntervalL2.incl32 (IntervalH2.deriv2 x.x2)),
    Lp.coeFn_add (IntervalL2.incl30 (IntervalH1.deriv x.x1))
      (IntervalL2.incl31 (IntervalH2.deriv x.x2)),
    IntervalL2.coeFn_incl30 (IntervalH1.deriv x.x1),
    IntervalL2.coeFn_incl31 (IntervalH2.deriv x.x2),
    IntervalL2.coeFn_incl32 (IntervalH2.deriv2 x.x2),
    Lp.coeFn_add (IntervalL2.incl30 x.x0 + IntervalL2.incl31 (IntervalH1.value x.x1))
      (IntervalL2.incl32 (IntervalH2.value x.x2)),
    Lp.coeFn_add (IntervalL2.incl30 x.x0) (IntervalL2.incl31 (IntervalH1.value x.x1)),
    IntervalL2.coeFn_incl30 x.x0, IntervalL2.coeFn_incl31 (IntervalH1.value x.x1),
    IntervalL2.coeFn_incl32 (IntervalH2.value x.x2),
    IntervalH1.value_ae_eq_taylor hab.le x.x1, IntervalH2.value_ae_eq_taylor hab.le x.x2,
    IntervalH2.deriv_ae_eq_taylor hab.le x.x2,
    IntervalL2.coeFn_proj30 xf, IntervalL2.coeFn_proj31 xf, IntervalL2.coeFn_proj32 xf,
    hRD, hU1, coeFn_rdKernel2 a b Gb, coeFn_rdKernel1 a b Gb,
    ae_restrict_mem measurableSet_Ioo] with
    s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ht1 ht2 htd hp0 hp1 hp2 hRDs hU1s hRD2s hRD1s hs
  rw [SobolevState.allDerivs_def, h1, Pi.add_apply, h2, h3]
  rw [SobolevState.toL2_def, h9, Pi.add_apply, h10, Pi.add_apply, h11, h12, h13,
    h4, Pi.add_apply, h5, Pi.add_apply, h6, h7, h8, ht1, ht2, htd]
  simp only [x, piState_def, IntervalH1.evalLeft_ofPrimitive hab, IntervalH1.deriv_ofPrimitive,
    IntervalH2.evalLeft_ofPrimitive hab, IntervalH2.derivEvalLeft_ofPrimitive hab,
    IntervalH2.deriv2_ofPrimitive]
  rw [hp0, hp1, hp2, rdOp_def, hRDs, hU1s]
  have hQ_cont : Continuous (fun θ : ℝ ↦
      matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ))) := by
    have heq : (fun θ : ℝ ↦
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ))) =
        fun θ : ℝ ↦
          (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
            (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (s - θ))) := by
      funext θ; rw [matrixToEuclideanCLM_mul]
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ _ _ _) _).continuous.comp (continuous_shiftQ_sub n₀ n₁ n₂ s)
  have hRD1_split : ∫ θ in a..s, rdKernel1 a b Gb (s, θ) (xf θ) =
      (∫ θ in a..s, rdKernel2 a b Gb (s, θ) (xf θ)) +
      ∫ θ in a..s, matrixToEuclideanCLM
        (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ) := by
    have hint1 : IntervalIntegrable (fun θ ↦ rdKernel2 a b Gb (s, θ) (xf θ)) volume a s := by
      have hint_ab : IntervalIntegrable
          (fun θ ↦ (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ *
            shiftTMatrix n₁ n₂ (s - a))).comp (boundaryQFn a b Gb θ) (xf θ)) volume a b := by
        simpa only [ContinuousLinearMap.comp_apply] using
          intervalIntegrable_clm_comp
            (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ *
              shiftTMatrix n₁ n₂ (s - a)))
            (intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf)
      refine (hint_ab.mono_set (by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
        exact Set.Icc_subset_Icc le_rfl hs.2.le)).congr_ae ?_
      change ∀ᵐ θ ∂volume.restrict (Set.uIoc a s), _
      rw [Set.uIoc_of_le hs.1.le, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hRD2s] with θ hθ hmem
      exact congrArg (fun L ↦ L (xf θ)) (hθ ⟨hmem.1, lt_of_le_of_lt hmem.2 hs.2⟩).symm
    have hint2 : IntervalIntegrable
        (fun θ ↦ matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ *
          shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)) volume a s :=
      (intervalIntegrable_continuous_clm_mulL2 hab.le hQ_cont.continuousOn xf).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hs.1.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hRD1s] with θ hθ hmem
    rw [hθ ⟨hmem.1, lt_of_le_of_lt hmem.2 hs.2⟩, add_apply]
  have hRD2_sum : (∫ θ in a..s, rdKernel2 a b Gb (s, θ) (xf θ)) +
      (∫ θ in s..b, rdKernel2 a b Gb (s, θ) (xf θ)) =
      matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))
        (boundaryQIntegral a b Gb xf) := by
    have hint_ab : IntervalIntegrable
        (fun θ ↦ matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))
          (boundaryQFn a b Gb θ (xf θ))) volume a b :=
      intervalIntegrable_clm_comp
        (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a)))
        (intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf)
    have hcongr_as : ∫ θ in a..s, rdKernel2 a b Gb (s, θ) (xf θ) =
        ∫ θ in a..s, matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))
          (boundaryQFn a b Gb θ (xf θ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hs.1.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hRD2s] with θ hθ hmem
      rw [hθ ⟨hmem.1, lt_of_le_of_lt hmem.2 hs.2⟩, ContinuousLinearMap.comp_apply]
    have hcongr_sb : ∫ θ in s..b, rdKernel2 a b Gb (s, θ) (xf θ) =
        ∫ θ in s..b, matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))
          (boundaryQFn a b Gb θ (xf θ)) := by
      rw [intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_of_le hs.2.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hRD2s] with θ hθ hmem
      rw [hθ ⟨lt_trans hs.1 hmem.1, hmem.2⟩, ContinuousLinearMap.comp_apply]
    rw [hcongr_as, hcongr_sb,
      intervalIntegral.integral_add_adjacent_intervals
        (hint_ab.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
                              exact Set.Icc_subset_Icc le_rfl hs.2.le))
        (hint_ab.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.2.le]
                              exact Set.Icc_subset_Icc hs.1.le le_rfl)),
      boundaryQIntegral_def]
    exact (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ *
      shiftTMatrix n₁ n₂ (s - a))).intervalIntegral_comp_comm
      (intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf)
  have hQ_s : ∫ θ in a..s, matrixToEuclideanCLM
      (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ) =
      euclidInclLeft (euclidIncl31 (∫ θ in a..s, IntervalL2.proj31 xf θ) +
        euclidIncl32 (∫ θ in a..s, (s - θ) • IntervalL2.proj32 xf θ)) +
      euclidInclRight (euclidIncl31 (∫ θ in a..s, IntervalL2.proj32 xf θ)) := by
    have hp1 : IntervalIntegrable (IntervalL2.proj31 xf) volume a s :=
      (IntervalL2.intervalIntegrable hab.le _).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    have hp2 : IntervalIntegrable (IntervalL2.proj32 xf) volume a s :=
      (IntervalL2.intervalIntegrable hab.le _).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    have hp2w : IntervalIntegrable (fun θ ↦ (s - θ) • IntervalL2.proj32 xf θ) volume a s :=
      hp2.continuousOn_smul (by fun_prop : ContinuousOn (fun θ ↦ s - θ) (Set.uIcc a s))
    let L1 : EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin (xdDim n₀ n₁ n₂)) :=
      (euclidInclLeft (m₁ := nxDim n₀ n₁ n₂) (m₂ := nsDim n₁ n₂)).comp
        (euclidIncl31 (m₀ := n₀) (m₁ := n₁) (m₂ := n₂))
    let L2 : EuclideanSpace ℝ (Fin n₂) →L[ℝ] EuclideanSpace ℝ (Fin (xdDim n₀ n₁ n₂)) :=
      (euclidInclLeft (m₁ := nxDim n₀ n₁ n₂) (m₂ := nsDim n₁ n₂)).comp
        (euclidIncl32 (m₀ := n₀) (m₁ := n₁) (m₂ := n₂))
    let L3 : EuclideanSpace ℝ (Fin n₂) →L[ℝ] EuclideanSpace ℝ (Fin (xdDim n₀ n₁ n₂)) :=
      (euclidInclRight (m₁ := nxDim n₀ n₁ n₂) (m₂ := nsDim n₁ n₂)).comp
        (euclidIncl31 (m₀ := n₁) (m₁ := n₂) (m₂ := n₂))
    have hL1 : IntervalIntegrable (fun θ ↦ L1 (IntervalL2.proj31 xf θ)) volume a s :=
      (intervalIntegrable_clm_comp_L2 hab.le L1 (IntervalL2.proj31 xf)).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    have hL2 : IntervalIntegrable
        (fun θ ↦ L2 ((s - θ) • IntervalL2.proj32 xf θ)) volume a s := by
      simpa only [map_smul] using
        ((intervalIntegrable_clm_comp_L2 hab.le L2 (IntervalL2.proj32 xf)).mono_set
          (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
              exact Set.Icc_subset_Icc le_rfl hs.2.le)).continuousOn_smul
          (by fun_prop : ContinuousOn (fun θ ↦ s - θ) (Set.uIcc a s))
    have hL3 : IntervalIntegrable (fun θ ↦ L3 (IntervalL2.proj32 xf θ)) volume a s :=
      (intervalIntegrable_clm_comp_L2 hab.le L3 (IntervalL2.proj32 xf)).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    simp only [map_add]
    change _ = L1 (∫ θ in a..s, IntervalL2.proj31 xf θ) +
      L2 (∫ θ in a..s, (s - θ) • IntervalL2.proj32 xf θ) +
      L3 (∫ θ in a..s, IntervalL2.proj32 xf θ)
    rw [← L1.intervalIntegral_comp_comm hp1, ← L2.intervalIntegral_comp_comm hp2w,
      ← L3.intervalIntegral_comp_comm hp2,
      ← intervalIntegral.integral_add (a := a) (b := s) hL1 hL2,
      ← intervalIntegral.integral_add (a := a) (b := s) (hL1.add hL2) hL3]
    rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hsub : Set.Ioo a s ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo le_rfl hs.2.le
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset hsub (IntervalL2.coeFn_proj31 xf)),
      (ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset hsub (IntervalL2.coeFn_proj32 xf))] with θ h1 h2 hθmem
    have hsplit : xf θ = euclidIncl30 (euclidProj30 (xf θ)) +
        euclidIncl31 (euclidProj31 (xf θ)) + euclidIncl32 (euclidProj32 (xf θ)) :=
      (euclidIncl3_proj3_sum (xf θ)).symm
    conv_lhs => rw [hsplit]
    rw [matrixToEuclideanCLM_mul, ContinuousLinearMap.comp_apply, shiftQ_apply_split3,
      liftU2_apply_split3, h1 hθmem, h2 hθmem]
    simp only [L1, L2, L3, ContinuousLinearMap.comp_apply, map_add]
  have hrhs_rearr : (Function.const ℝ (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) s) (xf s) +
      ((∫ θ in a..s, rdKernel2 a b Gb (s, θ) (xf θ)) +
        ∫ θ in a..s, matrixToEuclideanCLM
          (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)) +
      ∫ θ in s..b, rdKernel2 a b Gb (s, θ) (xf θ) =
      (Function.const ℝ (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) s) (xf s) +
      (((∫ θ in a..s, rdKernel2 a b Gb (s, θ) (xf θ)) +
        ∫ θ in s..b, rdKernel2 a b Gb (s, θ) (xf θ)) +
      ∫ θ in a..s, matrixToEuclideanCLM
        (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)) := by
    abel
  conv_rhs =>
    rw [hRD1_split, hrhs_rearr, hRD2_sum, hQ_s]
  have hU1_eq : (Function.const ℝ (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) s) (xf s) =
      euclidInclLeft (euclidIncl30 (euclidProj30 (xf s))) +
        euclidInclRight (euclidIncl30 (euclidProj31 (xf s)) +
          euclidIncl32 (euclidProj32 (xf s))) := by
    have hsplit : xf s = euclidIncl30 (euclidProj30 (xf s)) +
        euclidIncl31 (euclidProj31 (xf s)) + euclidIncl32 (euclidProj32 (xf s)) :=
      (euclidIncl3_proj3_sum (xf s)).symm
    dsimp only [Function.const_apply]
    conv_lhs => rw [hsplit]
    exact liftU1_apply_split3 _ _ _
  have hU2T_eq : matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))
      (boundaryQIntegral a b Gb xf) =
      euclidInclLeft (euclidIncl31 (euclidProj30 (boundaryQIntegral a b Gb xf)) +
        euclidIncl32 (euclidProj31 (boundaryQIntegral a b Gb xf) +
          (s - a) • euclidProj32 (boundaryQIntegral a b Gb xf))) +
      euclidInclRight (euclidIncl31 (euclidProj32 (boundaryQIntegral a b Gb xf))) := by
    conv_lhs => rw [← euclidIncl3_proj3_sum (boundaryQIntegral a b Gb xf)]
    rw [matrixToEuclideanCLM_mul, ContinuousLinearMap.comp_apply, shiftT_apply_split3,
      liftU2_apply_split3]
  rw [hU1_eq, hU2T_eq]
  simp only [map_add]
  abel


end Papers.arxiv_2212_08119
