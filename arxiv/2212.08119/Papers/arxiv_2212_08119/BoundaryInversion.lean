module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.StateReconstruction
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundary Admissibility and Mutual Invertibility of $\mathcal{T}$ and $\mathcal{D}$

This module proves domain membership of reconstructed states and mutual invertibility of
$\mathcal{T}_{\text{state}}$ and $\mathcal{D}$ on $X$ under boundary admissibility
`IsAdmissibleBC a b Gb`.

## Main declarations

- **Boundary Fubini integrability**: `intervalIntegrable_BI_comp_shiftT`.
- **Domain membership**: `piState_mem_pdeDomain`.
- **Left invertibility on $X$**: `piState_diffOp_of_mem_pdeDomain`, `piTOp_diffOp`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section V (`\label{thm:T_map}`, Theorem 2(b)): for every
    $\hat{\mathbf{x}} \in L_2^{n_{\mathbf{x}}}[a, b]$, $\mathcal{T}_{\text{state}}\hat{\mathbf{x}}
    \in X$.
  - Section V (`\label{thm:T_map}`, Theorem 2(a)): for every $\mathbf{x} \in X$,
    $\mathcal{T}_{\text{state}}(\mathcal{D}\mathbf{x}) = \mathbf{x}$ in $W^n[a, b]$ and
    $\mathcal{T}(\mathcal{D}\mathbf{x}) = \mathbf{x}$ in $L_2^{n_{\mathbf{x}}}[a, b]$.

## Formalization notes

None (inherits the $L_\infty$ boundary-kernel representation and shift-argument corrections from
`PDEParameters.lean` and `PIEKernels.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open scoped ENNReal Matrix
open MeasureTheory

/-! ### Helper integrability and Fubini identities for boundary integrals -/

private def u2ShiftQCLM (n₀ n₁ n₂ : ℕ) (s θ : ℝ) :
    EuclideanSpace ℝ (Fin (nxDim n₀ n₁ n₂)) →L[ℝ] EuclideanSpace ℝ (Fin (xdDim n₀ n₁ n₂)) :=
  (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
    (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (s - θ)))

private lemma u2ShiftQCLM_apply (n₀ n₁ n₂ : ℕ) (s θ : ℝ)
    (v : EuclideanSpace ℝ (Fin (nxDim n₀ n₁ n₂))) :
    u2ShiftQCLM n₀ n₁ n₂ s θ v =
      matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) v := by
  simp [u2ShiftQCLM, matrixToEuclideanCLM_mul]

private lemma ae_norm_BI_le {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b), ‖Gb.BI s‖ ≤ ‖Gb.BI‖ := by
  have hmeas := Lp.aestronglyMeasurable Gb.BI
  filter_upwards [ae_le_eLpNormEssSup (f := (Gb.BI : ℝ → _))
    (μ := volume.restrict (Set.Ioo a b))] with s hs
  rw [Lp.norm_def, eLpNorm_exponent_top hmeas]
  have hne : eLpNormEssSup (Gb.BI : ℝ → _) (volume.restrict (Set.Ioo a b)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hmeas]; exact Lp.eLpNorm_ne_top Gb.BI
  exact ENNReal.toReal_mono hne hs

/-- Interval integrability of $s \mapsto B_I(s)\,U_2\,T_{\mathrm{shift}}(s - a)$ on $[a, b]$. -/
theorem intervalIntegrable_BI_comp_shiftT {a b : ℝ} (hab : a ≤ b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IntervalIntegrable
      (fun s ↦ (Gb.BI s).comp ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
        (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))) volume a b := by
  have hcont_t : Continuous (fun s : ℝ ↦
      (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
        (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a)))) :=
    ((ContinuousLinearMap.compL ℝ _ _ _) _).continuous.comp (continuous_shiftT_sub n₁ n₂ a)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  rcases (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont_t.continuousOn with
    ⟨CT, hCT⟩
  have hmeas_op : AEStronglyMeasurable
      (fun s ↦ (Gb.BI s).comp ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
        (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a)))))
      (volume.restrict (Set.Ioo a b)) :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable Gb.BI).prodMk hcont_t.aestronglyMeasurable)
  have hb_op : IntegrableOn (fun _ : ℝ ↦ ‖Gb.BI‖ * max CT 0) (Set.Ioo a b) volume :=
    integrableOn_const (hs := by simp)
  refine hb_op.mono' hmeas_op ?_
  filter_upwards [ae_norm_BI_le Gb, ae_restrict_mem measurableSet_Ioo] with s hsBI hsmem
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  exact mul_le_mul hsBI
    (le_trans (hCT s (Set.Ioo_subset_Icc_self hsmem)) (le_max_left CT (0 : ℝ)))
    (norm_nonneg _) (norm_nonneg _)

private lemma continuous_u2ShiftQ_prod (n₀ n₁ n₂ : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ u2ShiftQCLM n₀ n₁ n₂ p.1 p.2) := by
  refine ((ContinuousLinearMap.compL ℝ _ _ _) _).continuous.comp ?_
  have h2 : Continuous (fun τ : ℝ ↦ matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ τ)) := by
    have h1 := (continuous_shiftQ_sub n₀ n₁ n₂ 0).comp continuous_neg
    have heq2 : (fun τ : ℝ ↦ matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ τ)) =
        fun τ : ℝ ↦ matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (0 - -τ)) := by
      funext τ; simp
    rw [heq2]; exact h1
  exact h2.comp (continuous_fst.sub continuous_snd)

private lemma integrable_BI_shiftQ_prod {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
    Integrable
      ({z : ℝ × ℝ | z.2 < z.1}.indicator
        (fun z : ℝ × ℝ ↦ (Gb.BI z.1) (u2ShiftQCLM n₀ n₁ n₂ z.1 z.2 (xf z.2))))
      (μ.prod μ) := by
  intro μ
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < z.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hK_cont := continuous_u2ShiftQ_prod n₀ n₁ n₂
  rcases (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := a) (b := b))
    |>.exists_bound_of_continuousOn hK_cont.continuousOn with ⟨CK, hCK⟩
  have hF_meas : AEStronglyMeasurable
      (S.indicator (fun z : ℝ × ℝ ↦ (Gb.BI z.1) (u2ShiftQCLM n₀ n₁ n₂ z.1 z.2 (xf z.2))))
      (μ.prod μ) :=
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable Gb.BI).comp_fst.prodMk
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hK_cont.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable xf).comp_snd)))).indicator
      hS
  have hBI_ae : ∀ᵐ z ∂μ.prod μ, ‖Gb.BI z.1‖ ≤ ‖Gb.BI‖ := by
    rw [ae_iff]
    have h1 := ae_norm_BI_le Gb
    rw [ae_iff] at h1
    have hsub : {z : ℝ × ℝ | ¬‖Gb.BI z.1‖ ≤ ‖Gb.BI‖} =
        {s : ℝ | ¬‖Gb.BI s‖ ≤ ‖Gb.BI‖} ×ˢ Set.univ := by ext z; simp
    rw [hsub, Measure.prod_prod, h1, zero_mul]
  have hmem_sq : ∀ᵐ z ∂μ.prod μ, z ∈ Set.Ioo a b ×ˢ Set.Ioo a b := by
    rw [ae_iff]
    have hprod : μ.prod μ = (volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b) :=
      Measure.prod_restrict _ _
    have hS2 : MeasurableSet (Set.Ioo a b ×ˢ Set.Ioo a b) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have hcompl : {z : ℝ × ℝ | z ∉ Set.Ioo a b ×ˢ Set.Ioo a b} =
        (Set.Ioo a b ×ˢ Set.Ioo a b)ᶜ := rfl
    rw [hcompl, hprod, Measure.restrict_apply hS2.compl, Set.compl_inter_self, measure_empty]
  have hb : Integrable (fun z : ℝ × ℝ ↦ (‖Gb.BI‖ * max CK 0) * ‖xf z.2‖) (μ.prod μ) :=
    ((IntervalL2.integrableOn_Ioo xf).norm.comp_snd μ).const_mul (‖Gb.BI‖ * max CK 0)
  refine hb.mono' hF_meas ?_
  filter_upwards [hBI_ae, hmem_sq] with z hBI hz
  by_cases hmem : z ∈ S
  · rw [Set.indicator_of_mem hmem]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
      (norm_nonneg _)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hBI (le_trans (hCK z ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩)
        (le_max_left CK (0 : ℝ))) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
  · rw [Set.indicator_of_notMem hmem, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)

private lemma intervalIntegrable_BI_shiftQ_lower {a b : ℝ} (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    IntervalIntegrable
      (fun s ↦ (Gb.BI s) (∫ θ in a..s,
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)))
      volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < z.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hK_cont := continuous_u2ShiftQ_prod n₀ n₁ n₂
  rcases (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := a) (b := b))
    |>.exists_bound_of_continuousOn hK_cont.continuousOn with ⟨CK, hCK⟩
  let F_raw : ℝ × ℝ → EuclideanSpace ℝ (Fin (xdDim n₀ n₁ n₂)) :=
    S.indicator (fun z : ℝ × ℝ ↦ u2ShiftQCLM n₀ n₁ n₂ z.1 z.2 (xf z.2))
  have hF_meas : AEStronglyMeasurable F_raw (μ.prod μ) :=
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hK_cont.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable xf).comp_snd)).indicator hS
  have hG_meas : AEStronglyMeasurable (fun s ↦ ∫ θ : ℝ, F_raw (s, θ) ∂μ) μ :=
    hF_meas.integral_prod_right'
  have hG_ae :
      (fun s ↦ ∫ θ in a..s,
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)) =ᵐ[μ]
      (fun s ↦ ∫ θ : ℝ, F_raw (s, θ) ∂μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hK_eq : ∫ θ in a..s,
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ) =
        ∫ θ in a..s, u2ShiftQCLM n₀ n₁ n₂ s θ (xf θ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ _ ↦ ?_)
      exact (u2ShiftQCLM_apply n₀ n₁ n₂ s θ (xf θ)).symm
    rw [hK_eq, intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    have hslice : Set.EqOn (fun θ ↦ F_raw (s, θ))
        ((Set.Ioo a s).indicator (fun θ ↦ u2ShiftQCLM n₀ n₁ n₂ s θ (xf θ))) (Set.Ioo a b) := by
      intro θ hθ
      by_cases h2 : θ < s <;> simp [F_raw, S, hθ.1, h2]
    rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Filter.Eventually.of_forall fun θ hθ ↦ hslice hθ)),
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl hs.2.le)]
  have hmeas_all : AEStronglyMeasurable
      (fun s ↦ (Gb.BI s) (∫ θ in a..s,
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ))) μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable Gb.BI).prodMk (hG_meas.congr hG_ae.symm))
  let Ctot : ℝ := ‖Gb.BI‖ * (max CK 0 * ∫ θ in Set.Ioo a b, ‖xf θ‖)
  have hb : IntegrableOn (fun _ : ℝ ↦ Ctot) (Set.Ioo a b) volume :=
    integrableOn_const (hs := by simp)
  refine hb.mono' hmeas_all ?_
  filter_upwards [ae_norm_BI_le Gb, ae_restrict_mem measurableSet_Ioo] with s hsBI hs
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _) |>.trans
    (mul_le_mul_of_nonneg_right hsBI (mul_nonneg (le_max_right _ _)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)))
  have hK_eq : ∫ θ in a..s,
      matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ) =
      ∫ θ in Set.Ioo a s, u2ShiftQCLM n₀ n₁ n₂ s θ (xf θ) := by
    rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    exact (u2ShiftQCLM_apply n₀ n₁ n₂ s θ (xf θ)).symm
  rw [hK_eq]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have hint_as : IntegrableOn (fun θ ↦ max CK 0 * ‖xf θ‖) (Set.Ioo a s) volume :=
    IntegrableOn.mono_set ((IntervalL2.integrableOn_Ioo xf).norm.const_mul (max CK 0))
      (Set.Ioo_subset_Ioo le_rfl hs.2.le)
  have hint_norm :
      IntegrableOn (fun θ ↦ ‖u2ShiftQCLM n₀ n₁ n₂ s θ (xf θ)‖) (Set.Ioo a s) volume := by
    refine hint_as.mono' ?_ ?_
    · exact ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
          (Lp.aestronglyMeasurable xf))).norm).mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo le_rfl hs.2.le) le_rfl)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      exact mul_le_mul_of_nonneg_right
        (le_trans (hCK (s, θ) ⟨Set.Ioo_subset_Icc_self hs,
          Set.Ioo_subset_Icc_self (Set.Ioo_subset_Ioo le_rfl hs.2.le hθ)⟩)
          (le_max_left CK (0 : ℝ)))
        (norm_nonneg _)
  refine le_trans (setIntegral_mono_on hint_norm hint_as measurableSet_Ioo fun θ hθ ↦ ?_) ?_
  · refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    exact mul_le_mul_of_nonneg_right
      (le_trans (hCK (s, θ) ⟨Set.Ioo_subset_Icc_self hs,
        Set.Ioo_subset_Icc_self (Set.Ioo_subset_Ioo le_rfl hs.2.le hθ)⟩)
        (le_max_left CK (0 : ℝ)))
      (norm_nonneg _)
  · rw [← integral_const_mul]
    exact setIntegral_mono_set
      ((IntervalL2.integrableOn_Ioo xf).norm.const_mul (max CK 0))
      (ae_of_all _ fun _ ↦ mul_nonneg (le_max_right CK (0 : ℝ)) (norm_nonneg _))
      (ae_of_all _ (Set.Ioo_subset_Ioo le_rfl hs.2.le))

private lemma intervalIntegrable_BI_comp_u2ShiftQ {a b : ℝ} (hab : a ≤ b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) {θ : ℝ} (hθ : θ ∈ Set.Ioo a b) :
    IntervalIntegrable (fun β ↦ (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) volume θ b := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hK_cont := continuous_u2ShiftQ_prod n₀ n₁ n₂
  rcases (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := a) (b := b))
    |>.exists_bound_of_continuousOn hK_cont.continuousOn with ⟨CK, hCK⟩
  have hint_ab :
      IntervalIntegrable (fun β ↦ (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have hmeas_b : AEStronglyMeasurable (fun β ↦ (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) μ :=
      isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable Gb.BI).prodMk
          (hK_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    have hb_b : IntegrableOn (fun _ : ℝ ↦ ‖Gb.BI‖ * max CK 0) (Set.Ioo a b) volume :=
      integrableOn_const (hs := by simp)
    refine hb_b.mono' hmeas_b ?_
    filter_upwards [ae_norm_BI_le Gb, ae_restrict_mem measurableSet_Ioo] with β hβBI hβmem
    refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    exact mul_le_mul hβBI
      (le_trans (hCK (β, θ) ⟨Set.Ioo_subset_Icc_self hβmem, Set.Ioo_subset_Icc_self hθ⟩)
        (le_max_left CK (0 : ℝ)))
      (norm_nonneg _) (norm_nonneg _)
  exact hint_ab.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hθ.2.le]
    exact Set.Icc_subset_Icc hθ.1.le le_rfl)

private lemma fubini_rdOp_lower_integral {a b : ℝ} (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    ∫ s in a..b, (Gb.BI s) (∫ θ in a..s,
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)) =
      ∫ θ in a..b, (∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < z.1}
  have hK_cont := continuous_u2ShiftQ_prod n₀ n₁ n₂
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin nBC) :=
    S.indicator (fun z : ℝ × ℝ ↦ (Gb.BI z.1) (u2ShiftQCLM n₀ n₁ n₂ z.1 z.2 (xf z.2)))
  have hF_int : Integrable F (μ.prod μ) := integrable_BI_shiftQ_prod Gb xf
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry F) hF_int
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hLHS : ∫ s in Set.Ioo a b, (Gb.BI s) (∫ θ in a..s,
      matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)) =
      ∫ s in Set.Ioo a b, ∫ θ in Set.Ioo a b, F (s, θ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hint_as : IntervalIntegrable (fun θ ↦ u2ShiftQCLM n₀ n₁ n₂ s θ (xf θ)) volume a s :=
      (intervalIntegrable_continuous_clm_mulL2 hab.le
        (hK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn xf).mono_set
        (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
            exact Set.Icc_subset_Icc le_rfl hs.2.le)
    have hK_eq : ∫ θ in a..s,
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ) =
        ∫ θ in a..s, u2ShiftQCLM n₀ n₁ n₂ s θ (xf θ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ _ ↦ ?_)
      exact (u2ShiftQCLM_apply n₀ n₁ n₂ s θ (xf θ)).symm
    rw [hK_eq, ← (Gb.BI s).intervalIntegral_comp_comm hint_as,
      intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    have hslice : Set.EqOn (fun θ ↦ F (s, θ))
        ((Set.Ioo a s).indicator (fun θ ↦ (Gb.BI s) (u2ShiftQCLM n₀ n₁ n₂ s θ (xf θ))))
        (Set.Ioo a b) := by
      intro θ hθ
      by_cases h2 : θ < s <;> simp [F, S, hθ.1, h2]
    rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Filter.Eventually.of_forall fun θ hθ ↦ hslice hθ)),
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl hs.2.le)]
  have hRHS : ∫ θ in Set.Ioo a b, ∫ s in Set.Ioo a b, F (s, θ) =
      ∫ θ in Set.Ioo a b, (∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hslice : Set.EqOn (fun s ↦ F (s, θ))
        ((Set.Ioo θ b).indicator (fun β ↦ ((Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ)))
        (Set.Ioo a b) := by
      intro β hβ
      by_cases h1 : θ < β <;> simp [F, S, hβ.2, h1]
    rw [integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Filter.Eventually.of_forall fun β hβ ↦ hslice hβ)),
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hθ.1.le le_rfl),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.2.le]
    change (∫ β in θ..b, ContinuousLinearMap.apply ℝ _ (xf θ)
        ((Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ))) = _
    rw [(ContinuousLinearMap.apply ℝ _ (xf θ)).intervalIntegral_comp_comm
      (intervalIntegrable_BI_comp_u2ShiftQ hab.le Gb hθ)]
    rfl
  rw [hLHS]
  change ∫ s, ∫ θ, Function.curry F s θ ∂μ ∂μ =
    ∫ θ in Set.Ioo a b, (∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ)
  rw [hswap]
  exact hRHS

/-! ### Key boundary-operator identity for $\mathcal{T}_{\text{state}}\hat{\mathbf{x}}$ -/

private lemma BI_allDerivs_piState_ae (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      (Gb.BI s) (SobolevState.allDerivs (piState a b hab Gb xf) s) =
        (Gb.BI s).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf s) +
        (Gb.BI s).comp ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))
          (boundaryQIntegral a b Gb xf) +
        (Gb.BI s) (∫ θ in a..s,
          matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ))
            (xf θ)) := by
  have hRD := coeFn_threePIOp
    (IntervalLinfty.const a b (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)))
    (rdKernel1 a b Gb) (rdKernel2 a b Gb) xf
  have hU1 := IntervalLinfty.coeFn_const a b (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂))
  filter_upwards [hRD, hU1, coeFn_rdKernel2 a b Gb, coeFn_rdKernel1 a b Gb,
    ae_restrict_mem measurableSet_Ioo] with s hRDs hU1s hRD2s hRD1s hs
  rw [allDerivs_piState a b hab Gb xf, rdOp_def, hRDs, hU1s]
  have hQ_cont : Continuous (fun θ : ℝ ↦
      matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ))) := by
    have heq : (fun θ : ℝ ↦
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ))) =
        fun θ : ℝ ↦ (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (s - θ))) := by
      funext θ
      exact matrixToEuclideanCLM_mul _ _
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ _ _ _) _).continuous.comp (continuous_shiftQ_sub n₀ n₁ n₂ s)
  have hRD1_split : ∫ θ in a..s, rdKernel1 a b Gb (s, θ) (xf θ) =
      (∫ θ in a..s, rdKernel2 a b Gb (s, θ) (xf θ)) +
      ∫ θ in a..s, matrixToEuclideanCLM
        (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ) := by
    have hint1 : IntervalIntegrable (fun θ ↦ rdKernel2 a b Gb (s, θ) (xf θ)) volume a s := by
      have hint_ab : IntervalIntegrable
          (fun θ ↦ (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ *
            shiftTMatrix n₁ n₂ (s - a))) (boundaryQFn a b Gb θ (xf θ))) volume a b :=
        let hq := intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf
        let L := matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))
        ⟨L.integrable_comp hq.1, L.integrable_comp hq.2⟩
      refine (hint_ab.mono_set (by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
        exact Set.Icc_subset_Icc le_rfl hs.2.le)).congr_ae ?_
      change ∀ᵐ θ ∂volume.restrict (Set.uIoc a s), _
      rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hs.1.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hRD2s] with θ hθ hmem
      rw [hθ ⟨hmem.1, lt_of_le_of_lt hmem.2 hs.2⟩, ContinuousLinearMap.comp_apply]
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
      let hq := intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf
      let L := matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))
      ⟨L.integrable_comp hq.1, L.integrable_comp hq.2⟩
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
      have hb_ae : ∀ᵐ θ ∂volume, θ ≠ b := by rw [ae_iff]; simp
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hs.2.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hRD2s, hb_ae] with θ hθ hne hmem
      rw [hθ ⟨lt_trans hs.1 hmem.1, lt_of_le_of_ne hmem.2 hne⟩, ContinuousLinearMap.comp_apply]
    rw [hcongr_as, hcongr_sb,
      intervalIntegral.integral_add_adjacent_intervals
        (hint_ab.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.1.le]
                              exact Set.Icc_subset_Icc le_rfl hs.2.le))
        (hint_ab.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hs.2.le]
                              exact Set.Icc_subset_Icc hs.1.le le_rfl)),
      ContinuousLinearMap.intervalIntegral_comp_comm
        (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a)))
        (intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf),
      boundaryQIntegral_def]
  have hrhs_eq :
      (Function.const ℝ (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) s) (xf s) +
        (∫ θ in a..s, rdKernel1 a b Gb (s, θ) (xf θ)) +
        (∫ θ in s..b, rdKernel2 a b Gb (s, θ) (xf θ)) =
      matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂) (xf s) +
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftTMatrix n₁ n₂ (s - a))
          (boundaryQIntegral a b Gb xf) +
        ∫ θ in a..s, matrixToEuclideanCLM
          (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ) := by
    rw [hRD1_split, Function.const_apply]
    have hrearr :
        matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂) (xf s) +
          ((∫ θ in a..s, rdKernel2 a b Gb (s, θ) (xf θ)) +
            ∫ θ in a..s, matrixToEuclideanCLM
              (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)) +
          ∫ θ in s..b, rdKernel2 a b Gb (s, θ) (xf θ) =
        matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂) (xf s) +
          ((∫ θ in a..s, rdKernel2 a b Gb (s, θ) (xf θ)) +
            ∫ θ in s..b, rdKernel2 a b Gb (s, θ) (xf θ)) +
          ∫ θ in a..s, matrixToEuclideanCLM
            (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ) := by
      abel
    rw [hrearr, hRD2_sum]
  rw [hrhs_eq, map_add, map_add]
  simp [matrixToEuclideanCLM_mul, ContinuousLinearMap.comp_apply]

private lemma boundaryTCLM_boundaryQIntegral_eq (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    boundaryTCLM Gb (boundaryQIntegral a b Gb xf) =
      (matrixToEuclideanCLM Gb.B (SobolevState.boundaryVec (piState a b hab Gb xf)) -
        ∫ s in a..b, Gb.BI s (SobolevState.allDerivs (piState a b hab Gb xf) s)) +
      ∫ θ in a..b,
        ((Gb.BI θ).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) -
          (matrixToEuclideanCLM Gb.B).comp
            (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) +
          ∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ) := by
  let x := piState a b hab Gb xf
  have hxb : SobolevState.boundaryVec x =
      matrixToEuclideanCLM (block2x1 (shiftTMatrix n₁ n₂ 0) (shiftTMatrix n₁ n₂ (b - a)))
        (boundaryQIntegral a b Gb xf) +
      ∫ θ in a..b, matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ))) (xf θ) := by
    rw [SobolevState.boundaryVec_def, contTraceAt_piState_left, contTraceAt_piState_right,
      matrixToEuclideanCLM_block2x1_apply]
    have hT0 : matrixToEuclideanCLM (shiftTMatrix n₁ n₂ 0) (boundaryQIntegral a b Gb xf) =
        boundaryQIntegral a b Gb xf := by
      conv_lhs => rw [← euclidIncl3_proj3_sum (boundaryQIntegral a b Gb xf), shiftT_apply_split3]
      simp only [zero_smul, add_zero]
      exact euclidIncl3_proj3_sum _
    have hQ_blk : ∫ θ in a..b,
        matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ))) (xf θ) =
        euclidInclRight (m₁ := nsDim n₁ n₂) (m₂ := nsDim n₁ n₂)
          (∫ θ in a..b, matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (b - θ)) (xf θ)) := by
      have hint_q := intervalIntegrable_continuous_clm_mulL2 hab.le
        (continuous_shiftQ_sub n₀ n₁ n₂ b).continuousOn xf
      rw [← (euclidInclRight (m₁ := nsDim n₁ n₂) (m₂ := nsDim n₁ n₂)).intervalIntegral_comp_comm
        hint_q]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ _ ↦ ?_)
      rw [matrixToEuclideanCLM_block2x1_apply, matrixToEuclideanCLM_zero_apply, map_zero, zero_add]
    rw [hT0, hQ_blk, map_add]
    abel
  have hcont_b : Continuous (fun θ : ℝ ↦
      matrixToEuclideanCLM (block2x1 (m₁ := nsDim n₁ n₂) 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) := by
    have heq : (fun θ : ℝ ↦
        matrixToEuclideanCLM (block2x1 (m₁ := nsDim n₁ n₂) 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) =
        fun θ : ℝ ↦ (euclidInclRight (m₁ := nsDim n₁ n₂) (m₂ := nsDim n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftQMatrix n₀ n₁ n₂ (b - θ))) := by
      ext θ v
      simp [matrixToEuclideanCLM_block2x1_apply]
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ _ _ _) _).continuous.comp (continuous_shiftQ_sub n₀ n₁ n₂ b)
  have hB_lhs : matrixToEuclideanCLM Gb.B (SobolevState.boundaryVec x) =
      (matrixToEuclideanCLM Gb.B).comp
        (matrixToEuclideanCLM (block2x1 (shiftTMatrix n₁ n₂ 0) (shiftTMatrix n₁ n₂ (b - a))))
        (boundaryQIntegral a b Gb xf) +
      ∫ θ in a..b, (matrixToEuclideanCLM Gb.B).comp
        (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) (xf θ) := by
    have hint_b := intervalIntegrable_continuous_clm_mulL2 hab.le hcont_b.continuousOn xf
    rw [hxb, map_add, ContinuousLinearMap.comp_apply,
      ← (matrixToEuclideanCLM Gb.B).intervalIntegral_comp_comm hint_b]
    rfl
  have h_ae : ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      (Gb.BI s) (SobolevState.allDerivs x s) =
        (Gb.BI s).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf s) +
        (Gb.BI s).comp ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))
          (boundaryQIntegral a b Gb xf) +
        (Gb.BI s) (∫ θ in a..s,
          matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ))
            (xf θ)) :=
    BI_allDerivs_piState_ae a b hab Gb xf
  have h_int_congr : ∫ s in a..b, (Gb.BI s) (SobolevState.allDerivs x s) =
      ∫ s in a..b,
        ((Gb.BI s).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf s) +
        (Gb.BI s).comp ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))
          (boundaryQIntegral a b Gb xf) +
        (Gb.BI s) (∫ θ in a..s,
          matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ))
            (xf θ))) := by
    have hb_ae : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hab.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h_ae, hb_ae] with s hs1 hne hmem
    exact hs1 ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  have hint_t1 : IntervalIntegrable
      (fun s ↦ (Gb.BI s).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf s))
      volume a b := by
    have hcongr : ∀ᵐ s ∂volume.restrict (Set.uIoc a b),
        (Gb.BI s)
          (((matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)).compLpL 2
            (volume.restrict (Set.Ioo a b)) xf) s) =
        (Gb.BI s).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf s) := by
      rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab.le]
      have hb_ae : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        ((matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)).coeFn_compLpL xf), hb_ae] with
        s hs hne hmem
      rw [hs ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩, ContinuousLinearMap.comp_apply]
    exact (intervalIntegrable_mulLinfty hab.le Gb.BI
      ((matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)).compLpL 2
        (volume.restrict (Set.Ioo a b)) xf)).congr_ae hcongr
  let evQ : (EuclideanSpace ℝ (Fin (nsDim n₁ n₂)) →L[ℝ] EuclideanSpace ℝ (Fin nBC)) →L[ℝ]
      EuclideanSpace ℝ (Fin nBC) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin nBC)) (boundaryQIntegral a b Gb xf)
  have hint_t2 : IntervalIntegrable
      (fun s ↦ (Gb.BI s).comp ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
        (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))
        (boundaryQIntegral a b Gb xf)) volume a b :=
    let hbi := intervalIntegrable_BI_comp_shiftT hab.le Gb
    ⟨evQ.integrable_comp hbi.1, evQ.integrable_comp hbi.2⟩
  have hint_t3 : IntervalIntegrable
      (fun s ↦ (Gb.BI s) (∫ θ in a..s,
        matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂ * shiftQMatrix n₀ n₁ n₂ (s - θ)) (xf θ)))
      volume a b :=
    intervalIntegrable_BI_shiftQ_lower hab Gb xf
  have hBI_rhs : ∫ s in a..b, (Gb.BI s) (SobolevState.allDerivs x s) =
      (∫ θ in a..b, (Gb.BI θ).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf θ)) +
      (∫ s in a..b, (Gb.BI s).comp
        ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a)))))
        (boundaryQIntegral a b Gb xf) +
      ∫ θ in a..b, (∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ) := by
    have hcomm_Q : evQ (∫ s in a..b, (Gb.BI s).comp
        ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))) =
        ∫ s in a..b, (Gb.BI s).comp
          ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
            (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))
          (boundaryQIntegral a b Gb xf) :=
      (ContinuousLinearMap.intervalIntegral_comp_comm evQ
        (intervalIntegrable_BI_comp_shiftT hab.le Gb)).symm
    rw [h_int_congr, intervalIntegral.integral_add (hint_t1.add hint_t2) hint_t3,
      intervalIntegral.integral_add hint_t1 hint_t2, ← hcomm_Q,
      fubini_rdOp_lower_integral hab Gb xf]
    rfl
  have hint_b : IntervalIntegrable
      (fun θ ↦ (matrixToEuclideanCLM Gb.B).comp
        (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) (xf θ))
      volume a b :=
    intervalIntegrable_continuous_clm_mulL2 hab.le
      (((ContinuousLinearMap.compL ℝ _ _ _) (matrixToEuclideanCLM Gb.B)).continuous.comp
        hcont_b).continuousOn xf
  have hint_q3 : IntervalIntegrable
      (fun θ ↦ (∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
    have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < z.1}
    let F : ℝ × ℝ → EuclideanSpace ℝ (Fin nBC) :=
      S.indicator (fun z : ℝ × ℝ ↦ (Gb.BI z.1) (u2ShiftQCLM n₀ n₁ n₂ z.1 z.2 (xf z.2)))
    have hF_int : Integrable F (μ.prod μ) := integrable_BI_shiftQ_prod Gb xf
    have hG_int : Integrable (fun θ ↦ ∫ β : ℝ, F (β, θ) ∂μ) μ :=
      Integrable.integral_prod_right hF_int
    refine hG_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hslice_ae : (fun β ↦ F (β, θ)) =ᵐ[μ]
        (Set.Ioo θ b).indicator (fun β ↦ ((Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
      by_cases h1 : θ < β
      · have hm : β ∈ Set.Ioo θ b := ⟨h1, hβ.2⟩
        simp only [F, S, Set.mem_ofPred_eq, h1, hm, Set.indicator_of_mem,
          ContinuousLinearMap.comp_apply]
      · have hm : β ∉ Set.Ioo θ b := fun h ↦ h1 h.1
        simp only [F, S, Set.mem_ofPred_eq, h1, hm, not_false_eq_true, Set.indicator_of_notMem]
    let ev_xf : (EuclideanSpace ℝ (Fin (nxDim n₀ n₁ n₂)) →L[ℝ] EuclideanSpace ℝ (Fin nBC)) →L[ℝ]
        EuclideanSpace ℝ (Fin nBC) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin nBC)) (xf θ)
    have hcomm_xf : ev_xf (∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) =
        ∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ) (xf θ) :=
      (ContinuousLinearMap.intervalIntegral_comp_comm ev_xf
        (intervalIntegrable_BI_comp_u2ShiftQ hab.le Gb hθ)).symm
    rw [integral_congr_ae hslice_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hθ.1.le le_rfl),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.2.le, ← hcomm_xf]
    rfl
  have h_pt : (fun θ ↦
      ((Gb.BI θ).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) -
        (matrixToEuclideanCLM Gb.B).comp
          (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) +
        ∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ)) =
      fun θ ↦
        (Gb.BI θ).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) (xf θ) -
        (matrixToEuclideanCLM Gb.B).comp
          (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) (xf θ) +
        (∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ) := by
    funext θ
    simp [add_apply, sub_apply]
  rw [h_pt, intervalIntegral.integral_add (hint_t1.sub hint_b) hint_q3,
    intervalIntegral.integral_sub hint_t1 hint_b,
    boundaryTCLM_def, sub_apply, hB_lhs, hBI_rhs]
  abel

/-! ### Range of $\mathcal{T}_{\text{state}}$ lies in $X$ -/

/-- For every $\hat{\mathbf{x}} \in L_2^{n_{\mathbf{x}}}[a, b]$, when $\{n, \mathbf{G}_b\}$ is
admissible, the reconstructed state $\mathcal{T}_{\text{state}}\hat{\mathbf{x}}$ lies in the
PDE domain $X$. -/
theorem piState_mem_pdeDomain (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    inPDEDomain Gb (piState a b hab Gb xf) := by
  have hQ_cancel :
      ∫ θ in a..b,
        ((Gb.BI θ).comp (matrixToEuclideanCLM (liftU1Matrix n₀ n₁ n₂)) -
          (matrixToEuclideanCLM Gb.B).comp
            (matrixToEuclideanCLM (block2x1 0 (shiftQMatrix n₀ n₁ n₂ (b - θ)))) +
          ∫ β in θ..b, (Gb.BI β).comp (u2ShiftQCLM n₀ n₁ n₂ β θ)) (xf θ) =
        boundaryTCLM Gb (boundaryQIntegral a b Gb xf) := by
    dsimp only [u2ShiftQCLM]
    rw [boundaryQIntegral_def,
      ← (boundaryTCLM Gb).intervalIntegral_comp_comm
        (intervalIntegrable_mulLinfty hab.le (boundaryQFn a b Gb) xf)]
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (coeFn_boundaryQFn a b Gb)] with
      θ hθ hmem
    rw [hθ hmem, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_assoc,
      boundaryTCLM_comp_boundaryInvCLM hadm, ContinuousLinearMap.id_comp]
  have hid := boundaryTCLM_boundaryQIntegral_eq a b hab Gb xf
  rw [hQ_cancel] at hid
  rw [inPDEDomain_iff]
  refine sub_eq_zero.mp ?_
  rw [← sub_self (boundaryTCLM Gb (boundaryQIntegral a b Gb xf))]
  nth_rw 1 [hid]
  exact (add_sub_cancel_right _ (boundaryTCLM Gb (boundaryQIntegral a b Gb xf))).symm

/-! ### $\mathcal{T}_{\text{state}}$ is the left inverse of $\mathcal{D}$ on $X$ -/

private lemma allDerivs_piState_diffOp_ae (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) (x : SobolevState a b n₀ n₁ n₂) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      SobolevState.allDerivs (piState a b hab Gb (SobolevState.diffOp x)) s =
        SobolevState.allDerivs x s +
        (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a)))
          (SobolevState.contTraceAt (piState a b hab Gb (SobolevState.diffOp x)) a -
            SobolevState.contTraceAt x a) := by
  let y := piState a b hab Gb (SobolevState.diffOp x)
  let c : EuclideanSpace ℝ (Fin (nsDim n₁ n₂)) :=
    SobolevState.contTraceAt y a - SobolevState.contTraceAt x a
  change ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
    SobolevState.allDerivs y s =
      SobolevState.allDerivs x s +
      (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
        (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))) c
  filter_upwards [Lp.coeFn_add (IntervalL2.inclLeft (SobolevState.toL2 y))
      (IntervalL2.inclRight (IntervalL2.incl30 (IntervalH1.deriv y.x1) +
        IntervalL2.incl31 (IntervalH2.deriv y.x2) +
        IntervalL2.incl32 (IntervalH2.deriv2 y.x2))),
    Lp.coeFn_add (IntervalL2.inclLeft (SobolevState.toL2 x))
      (IntervalL2.inclRight (IntervalL2.incl30 (IntervalH1.deriv x.x1) +
        IntervalL2.incl31 (IntervalH2.deriv x.x2) +
        IntervalL2.incl32 (IntervalH2.deriv2 x.x2))),
    IntervalL2.coeFn_inclLeft (m₂ := nsDim n₁ n₂) (SobolevState.toL2 y),
    IntervalL2.coeFn_inclLeft (m₂ := nsDim n₁ n₂) (SobolevState.toL2 x),
    IntervalL2.coeFn_inclRight (m₁ := nxDim n₀ n₁ n₂)
      (IntervalL2.incl30 (IntervalH1.deriv y.x1) +
        IntervalL2.incl31 (IntervalH2.deriv y.x2) +
        IntervalL2.incl32 (IntervalH2.deriv2 y.x2)),
    IntervalL2.coeFn_inclRight (m₁ := nxDim n₀ n₁ n₂)
      (IntervalL2.incl30 (IntervalH1.deriv x.x1) +
        IntervalL2.incl31 (IntervalH2.deriv x.x2) +
        IntervalL2.incl32 (IntervalH2.deriv2 x.x2)),
    Lp.coeFn_add (IntervalL2.incl30 (IntervalH1.deriv y.x1) +
        IntervalL2.incl31 (IntervalH2.deriv y.x2))
      (IntervalL2.incl32 (IntervalH2.deriv2 y.x2)),
    Lp.coeFn_add (IntervalL2.incl30 (IntervalH1.deriv x.x1) +
        IntervalL2.incl31 (IntervalH2.deriv x.x2))
      (IntervalL2.incl32 (IntervalH2.deriv2 x.x2)),
    Lp.coeFn_add (IntervalL2.incl30 (IntervalH1.deriv y.x1))
      (IntervalL2.incl31 (IntervalH2.deriv y.x2)),
    Lp.coeFn_add (IntervalL2.incl30 (IntervalH1.deriv x.x1))
      (IntervalL2.incl31 (IntervalH2.deriv x.x2)),
    IntervalL2.coeFn_incl30 (IntervalH1.deriv y.x1),
    IntervalL2.coeFn_incl30 (IntervalH1.deriv x.x1),
    IntervalL2.coeFn_incl31 (IntervalH2.deriv y.x2),
    IntervalL2.coeFn_incl31 (IntervalH2.deriv x.x2),
    IntervalL2.coeFn_incl32 (IntervalH2.deriv2 y.x2),
    IntervalL2.coeFn_incl32 (IntervalH2.deriv2 x.x2),
    Lp.coeFn_add (IntervalL2.incl30 y.x0 + IntervalL2.incl31 (IntervalH1.value y.x1))
      (IntervalL2.incl32 (IntervalH2.value y.x2)),
    Lp.coeFn_add (IntervalL2.incl30 x.x0 + IntervalL2.incl31 (IntervalH1.value x.x1))
      (IntervalL2.incl32 (IntervalH2.value x.x2)),
    Lp.coeFn_add (IntervalL2.incl30 y.x0) (IntervalL2.incl31 (IntervalH1.value y.x1)),
    Lp.coeFn_add (IntervalL2.incl30 x.x0) (IntervalL2.incl31 (IntervalH1.value x.x1)),
    IntervalL2.coeFn_incl30 y.x0, IntervalL2.coeFn_incl30 x.x0,
    IntervalL2.coeFn_incl31 (IntervalH1.value y.x1),
    IntervalL2.coeFn_incl31 (IntervalH1.value x.x1),
    IntervalL2.coeFn_incl32 (IntervalH2.value y.x2),
    IntervalL2.coeFn_incl32 (IntervalH2.value x.x2),
    IntervalH1.value_ae_eq_taylor hab.le y.x1,
    IntervalH1.value_ae_eq_taylor hab.le x.x1,
    IntervalH2.value_ae_eq_taylor hab.le y.x2,
    IntervalH2.value_ae_eq_taylor hab.le x.x2,
    IntervalH2.deriv_ae_eq_taylor hab.le y.x2,
    IntervalH2.deriv_ae_eq_taylor hab.le x.x2] with
    s hy1 hx1 hy2 hx2 hy3 hx3 hy4 hx4 hy5 hx5 hy6 hx6 hy7 hx7 hy8 hx8
    hy9 hx9 hy10 hx10 hy11 hx11 hy12 hx12 hy13 hx13 hyt1 hxt1 hyt2 hxt2 hytd hxtd
  have hd0 : y.x0 = x.x0 := by simp [y, piState_def, SobolevState.diffOp_def]
  have hd1 : IntervalH1.deriv y.x1 = IntervalH1.deriv x.x1 := by
    simp [y, piState_def, SobolevState.diffOp_def]
  have hd2 : IntervalH2.deriv2 y.x2 = IntervalH2.deriv2 x.x2 := by
    simp [y, piState_def, SobolevState.diffOp_def]
  have hl1 : IntervalH1.evalLeft y.x1 = IntervalH1.evalLeft x.x1 + euclidProj30 c := by
    rw [IntervalH1.evalLeft_def, IntervalH1.evalLeft_def]
    simp [c, SobolevState.contTraceAt_def]
  have hl2 : IntervalH2.evalLeft y.x2 = IntervalH2.evalLeft x.x2 + euclidProj31 c := by
    rw [IntervalH2.evalLeft_def, IntervalH2.evalLeft_def,
      IntervalH1.evalLeft_def, IntervalH1.evalLeft_def]
    simp [c, SobolevState.contTraceAt_def]
  have hl2d : IntervalH2.derivEvalLeft y.x2 =
      IntervalH2.derivEvalLeft x.x2 + euclidProj32 c := by
    rw [IntervalH2.derivEvalLeft_def, IntervalH2.derivEvalLeft_def,
      IntervalH1.evalLeft_def, IntervalH1.evalLeft_def]
    simp [c, SobolevState.contTraceAt_def]
  rw [SobolevState.allDerivs_def, SobolevState.allDerivs_def,
    hy1, hx1, Pi.add_apply, Pi.add_apply, hy2, hx2, hy3, hx3,
    SobolevState.toL2_def, SobolevState.toL2_def,
    hy9, hx9, Pi.add_apply, Pi.add_apply, hy10, hx10, Pi.add_apply, Pi.add_apply,
    hy11, hx11, hy12, hx12, hy13, hx13,
    hy4, hx4, Pi.add_apply, Pi.add_apply, hy5, hx5, Pi.add_apply, Pi.add_apply,
    hy6, hx6, hy7, hx7, hy8, hx8,
    hyt1, hxt1, hyt2, hxt2, hytd, hxtd,
    hd0, hd1, hd2, hl1, hl2, hl2d]
  conv_rhs =>
    rw [← euclidIncl3_proj3_sum c, ContinuousLinearMap.comp_apply,
      shiftT_apply_split3, liftU2_apply_split3]
  simp only [map_add, smul_add]
  abel

/-- State-space left-inverse identity: for every $\mathbf{x} \in X$, when $\{n, \mathbf{G}_b\}$
is admissible, $\mathcal{T}_{\text{state}}(\mathcal{D}\mathbf{x}) = \mathbf{x}$ in
$W^n[a, b]$. -/
theorem piState_diffOp_of_mem_pdeDomain (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    {x : SobolevState a b n₀ n₁ n₂} (hx : inPDEDomain Gb x) :
    piState a b hab Gb (SobolevState.diffOp x) = x := by
  let y := piState a b hab Gb (SobolevState.diffOp x)
  let c : EuclideanSpace ℝ (Fin (nsDim n₁ n₂)) :=
    SobolevState.contTraceAt y a - SobolevState.contTraceAt x a
  have h_left : SobolevState.contTraceAt y a = SobolevState.contTraceAt x a + c := by
    simp [c]
  have h_right : SobolevState.contTraceAt y b =
      SobolevState.contTraceAt x b + matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (b - a)) c := by
    have h1 : IntervalH1.evalRight y.x1 = IntervalH1.evalRight x.x1 + euclidProj30 c := by
      rw [IntervalH1.evalRight_eq_evalLeft_add_integral hab.le,
        IntervalH1.evalRight_eq_evalLeft_add_integral hab.le]
      have hd1 : IntervalH1.deriv y.x1 = IntervalH1.deriv x.x1 := by
        simp [y, piState_def, SobolevState.diffOp_def]
      have hl1 : IntervalH1.evalLeft y.x1 = IntervalH1.evalLeft x.x1 + euclidProj30 c := by
        rw [IntervalH1.evalLeft_def, IntervalH1.evalLeft_def]
        simp [c, SobolevState.contTraceAt_def]
      rw [hd1, hl1]
      abel
    have h2d : IntervalH2.derivEvalRight y.x2 =
        IntervalH2.derivEvalRight x.x2 + euclidProj32 c := by
      rw [IntervalH2.derivEvalRight_def, IntervalH2.derivEvalRight_def,
        IntervalH1.evalRight_eq_evalLeft_add_integral hab.le,
        IntervalH1.evalRight_eq_evalLeft_add_integral hab.le,
        IntervalH2.deriv_derivH1, IntervalH2.deriv_derivH1]
      have hd2 : IntervalH2.deriv2 y.x2 = IntervalH2.deriv2 x.x2 := by
        simp [y, piState_def, SobolevState.diffOp_def]
      have hl2d : IntervalH2.derivEvalLeft y.x2 =
          IntervalH2.derivEvalLeft x.x2 + euclidProj32 c := by
        rw [IntervalH2.derivEvalLeft_def, IntervalH2.derivEvalLeft_def,
          IntervalH1.evalLeft_def, IntervalH1.evalLeft_def]
        simp [c, SobolevState.contTraceAt_def]
      rw [← IntervalH2.derivEvalLeft_def, ← IntervalH2.derivEvalLeft_def, hd2, hl2d]
      abel
    have h2v : IntervalH2.evalRight y.x2 =
        IntervalH2.evalRight x.x2 + euclidProj31 c + (b - a) • euclidProj32 c := by
      rw [IntervalH2.evalRight_def, IntervalH2.evalRight_def,
        IntervalH1.evalRight_eq_evalLeft_add_integral hab.le,
        IntervalH1.evalRight_eq_evalLeft_add_integral hab.le]
      have hd2 : IntervalH2.deriv2 y.x2 = IntervalH2.deriv2 x.x2 := by
        simp [y, piState_def, SobolevState.diffOp_def]
      have hl2 : IntervalH2.evalLeft y.x2 = IntervalH2.evalLeft x.x2 + euclidProj31 c := by
        rw [IntervalH2.evalLeft_def, IntervalH2.evalLeft_def,
          IntervalH1.evalLeft_def, IntervalH1.evalLeft_def]
        simp [c, SobolevState.contTraceAt_def]
      have hl2d : IntervalH2.derivEvalLeft y.x2 =
          IntervalH2.derivEvalLeft x.x2 + euclidProj32 c := by
        rw [IntervalH2.derivEvalLeft_def, IntervalH2.derivEvalLeft_def,
          IntervalH1.evalLeft_def, IntervalH1.evalLeft_def]
        simp [c, SobolevState.contTraceAt_def]
      have hdiff_int : ∫ τ in a..b, IntervalH2.deriv y.x2 τ =
          (∫ τ in a..b, IntervalH2.deriv x.x2 τ) + (b - a) • euclidProj32 c := by
        have hint_y := IntervalL2.intervalIntegrable hab.le (IntervalH2.deriv y.x2)
        have hint_x := IntervalL2.intervalIntegrable hab.le (IntervalH2.deriv x.x2)
        have h_ae : ∀ᵐ τ ∂volume.restrict (Set.Ioo a b),
            IntervalH2.deriv y.x2 τ = IntervalH2.deriv x.x2 τ + euclidProj32 c := by
          filter_upwards [IntervalH2.deriv_ae_eq_taylor hab.le y.x2,
            IntervalH2.deriv_ae_eq_taylor hab.le x.x2] with τ hy hxτ
          rw [hy, hxτ, hd2, hl2d]
          abel
        have h_eq : ∫ τ in a..b, IntervalH2.deriv y.x2 τ =
            ∫ τ in a..b, (IntervalH2.deriv x.x2 τ + euclidProj32 c) := by
          rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_ae measurableSet_Ioo
            ((ae_restrict_iff' measurableSet_Ioo).mp h_ae)
        rw [h_eq, intervalIntegral.integral_add hint_x intervalIntegrable_const,
          intervalIntegral.integral_const]
      rw [← IntervalH2.evalLeft_def, ← IntervalH2.evalLeft_def,
        ← IntervalH2.deriv_def, ← IntervalH2.deriv_def, hl2, hdiff_int]
      abel
    change euclidIncl30 (IntervalH1.evalRight y.x1) +
      euclidIncl31 (IntervalH2.evalRight y.x2) +
      euclidIncl32 (IntervalH2.derivEvalRight y.x2) =
      euclidIncl30 (IntervalH1.evalRight x.x1) +
        euclidIncl31 (IntervalH2.evalRight x.x2) +
        euclidIncl32 (IntervalH2.derivEvalRight x.x2) +
      matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (b - a)) c
    rw [h1, h2v, h2d]
    conv_rhs =>
      rw [← euclidIncl3_proj3_sum c, shiftT_apply_split3]
    simp only [map_add]
    abel
  have hxb : SobolevState.boundaryVec y =
      SobolevState.boundaryVec x +
      matrixToEuclideanCLM (block2x1 (shiftTMatrix n₁ n₂ 0) (shiftTMatrix n₁ n₂ (b - a))) c := by
    rw [SobolevState.boundaryVec_def, SobolevState.boundaryVec_def, h_left, h_right,
      matrixToEuclideanCLM_block2x1_apply]
    have hT0 : matrixToEuclideanCLM (shiftTMatrix n₁ n₂ 0) c = c := by
      conv_lhs => rw [← euclidIncl3_proj3_sum c, shiftT_apply_split3]
      simp only [zero_smul, add_zero]
      exact euclidIncl3_proj3_sum _
    rw [hT0, map_add]
    simp only [map_add]
    abel
  have hall_ae : ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      SobolevState.allDerivs y s =
        SobolevState.allDerivs x s +
        (matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))) c :=
    allDerivs_piState_diffOp_ae a b hab Gb x
  have hBI_diff : ∫ s in a..b, (Gb.BI s) (SobolevState.allDerivs y s) =
      (∫ s in a..b, (Gb.BI s) (SobolevState.allDerivs x s)) +
      (∫ s in a..b, (Gb.BI s).comp
        ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))) c := by
    have hint_x : IntervalIntegrable
        (fun s ↦ (Gb.BI s) (SobolevState.allDerivs x s)) volume a b :=
      intervalIntegrable_mulLinfty hab.le Gb.BI (SobolevState.allDerivs x)
    have hint_c : IntervalIntegrable
        (fun s ↦ (Gb.BI s).comp ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a)))) c) volume a b :=
      ⟨(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin nBC)) c).integrable_comp
          (intervalIntegrable_BI_comp_shiftT hab.le Gb).1,
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin nBC)) c).integrable_comp
          (intervalIntegrable_BI_comp_shiftT hab.le Gb).2⟩
    have h_eq : ∫ s in a..b, (Gb.BI s) (SobolevState.allDerivs y s) =
        ∫ s in a..b,
          ((Gb.BI s) (SobolevState.allDerivs x s) +
            (Gb.BI s).comp ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
              (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a)))) c) := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hall_ae] with s hs hmem
      rw [hs hmem, map_add]
      rfl
    have hcomm_c :
        (∫ s in a..b, (Gb.BI s).comp
          ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
            (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a)))) c) =
        (∫ s in a..b, (Gb.BI s).comp
          ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
            (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))) c :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin nBC)) c).intervalIntegral_comp_comm
        (intervalIntegrable_BI_comp_shiftT hab.le Gb)
    rw [h_eq, intervalIntegral.integral_add hint_x hint_c, hcomm_c]
  have hy_mem : inPDEDomain Gb y := piState_mem_pdeDomain a b hab hadm (SobolevState.diffOp x)
  have hTc : boundaryTCLM Gb c = 0 := by
    have h1 := (inPDEDomain_iff Gb y).mp hy_mem
    have h2 := (inPDEDomain_iff Gb x).mp hx
    rw [hxb, map_add, hBI_diff, h2] at h1
    rw [boundaryTCLM_def, sub_apply, ContinuousLinearMap.comp_apply]
    exact sub_eq_zero.mpr (add_left_cancel h1)
  have hc0 : c = 0 := by
    have hinv := DFunLike.congr_fun (boundaryInvCLM_comp_boundaryTCLM hadm) c
    rw [ContinuousLinearMap.comp_apply, hTc, map_zero, ContinuousLinearMap.id_apply] at hinv
    exact hinv.symm
  have htr : SobolevState.contTraceAt y a = SobolevState.contTraceAt x a :=
    sub_eq_zero.mp hc0
  have hl1 : IntervalH1.evalLeft y.x1 = IntervalH1.evalLeft x.x1 := by
    have h := congrArg (euclidProj30 (m₀ := n₁) (m₁ := n₂) (m₂ := n₂)) htr
    simp only [SobolevState.contTraceAt_def, map_add,
      euclidProj30_euclidIncl30, euclidProj30_euclidIncl31, euclidProj30_euclidIncl32,
      add_zero, ← IntervalH1.evalLeft_def] at h
    exact h
  have hl2 : IntervalH2.evalLeft y.x2 = IntervalH2.evalLeft x.x2 := by
    have h := congrArg (euclidProj31 (m₀ := n₁) (m₁ := n₂) (m₂ := n₂)) htr
    simp only [SobolevState.contTraceAt_def, map_add,
      euclidProj31_euclidIncl30, euclidProj31_euclidIncl31, euclidProj31_euclidIncl32,
      zero_add, add_zero, ← IntervalH2.evalLeft_def, ← IntervalH1.evalLeft_def] at h
    exact h
  have hl2d : IntervalH2.derivEvalLeft y.x2 = IntervalH2.derivEvalLeft x.x2 := by
    have h := congrArg (euclidProj32 (m₀ := n₁) (m₁ := n₂) (m₂ := n₂)) htr
    simp only [SobolevState.contTraceAt_def, map_add,
      euclidProj32_euclidIncl30, euclidProj32_euclidIncl31, euclidProj32_euclidIncl32,
      zero_add, ← IntervalH2.derivEvalLeft_def, ← IntervalH1.evalLeft_def] at h
    exact h
  have hd0 : y.x0 = x.x0 := by simp [y, piState_def, SobolevState.diffOp_def]
  have hd1 : IntervalH1.deriv y.x1 = IntervalH1.deriv x.x1 := by
    simp [y, piState_def, SobolevState.diffOp_def]
  have hd2 : IntervalH2.deriv2 y.x2 = IntervalH2.deriv2 x.x2 := by
    simp [y, piState_def, SobolevState.diffOp_def]
  have hx1_eq : y.x1 = x.x1 := by
    apply PiLp.ext
    intro i
    apply TauCeti.W1p.ext_value
    apply Lp.ext_iff.mpr
    filter_upwards [IntervalH1.coeFn_value_coord y.x1 i, IntervalH1.coeFn_value_coord x.x1 i,
      IntervalH1.value_ae_eq_taylor hab.le y.x1,
      IntervalH1.value_ae_eq_taylor hab.le x.x1] with s hyi hxi hy hx_s
    rw [← hyi, ← hxi, hy, hx_s, hl1, hd1]
  have hx2_eq : y.x2 = x.x2 := by
    apply PiLp.ext
    intro i
    apply TauCeti.Wkp.ext 2
    apply Lp.ext_iff.mpr
    rw [← TauCeti.Wkp.value_lowerOrder_one (y.x2 i),
      ← TauCeti.Wkp.value_lowerOrder_one (x.x2 i)]
    filter_upwards [IntervalH1.coeFn_value_coord (IntervalH2.lowerOrder y.x2) i,
      IntervalH1.coeFn_value_coord (IntervalH2.lowerOrder x.x2) i,
      IntervalH2.value_ae_eq_taylor hab.le y.x2,
      IntervalH2.value_ae_eq_taylor hab.le x.x2] with s hyi hxi hy hx_s
    have hy' : IntervalH2.value y.x2 s i = IntervalH2.value x.x2 s i := by
      rw [hy, hx_s, hl2, hl2d, hd2]
    exact (hyi.symm.trans hy').trans hxi
  exact SobolevState.ext hd0 hx1_eq hx2_eq

/-- Operator left-inverse identity: for every $\mathbf{x} \in X$, when $\{n, \mathbf{G}_b\}$
is admissible, $\mathcal{T}(\mathcal{D}\mathbf{x}) = \mathbf{x}$ in
$L_2^{n_{\mathbf{x}}}[a, b]$. -/
theorem piTOp_diffOp (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    {x : SobolevState a b n₀ n₁ n₂} (hx : inPDEDomain Gb x) :
    piTOp a b Gb (SobolevState.diffOp x) = SobolevState.toL2 x := by
  rw [← toL2_piState a b hab Gb (SobolevState.diffOp x),
    piState_diffOp_of_mem_pdeDomain a b hab hadm hx]

end Papers.arxiv_2212_08119
