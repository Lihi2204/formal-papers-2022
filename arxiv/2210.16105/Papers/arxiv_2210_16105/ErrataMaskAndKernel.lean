module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.Witness

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Verified Source Discrepancies on Patches, Initialization, Masks, and Gradients (`AsyncDrop`)

This module provides Lean-verified counterexamples on genuine intended-domain objects for the
mathematical discrepancies in Appendices C, D.2, D.3, and D.4 of arXiv:2210.16105 (v1):

* `Papers.arxiv_2210_16105.erratum_patch_distinct_and_infNtk_singular`: Appendix C (line 1049)
  and Appendix D.3 (lines 1169–1173).
* `Papers.arxiv_2210_16105.erratum_lemma_D4_initial_scale`: Lemma D.4 (`\label{initial_scale}`,
  lines 1140–1158).
* `Papers.arxiv_2210_16105.erratum_activeProb_exponent` and
  `Papers.arxiv_2210_16105.erratum_cond_var_mixingCoeff`: Appendix C (line 1040) and
  Appendix D.4 (lines 1289–1292, 1301).
* `Papers.arxiv_2210_16105.erratum_surrogateGrad_norm_bounds`: Appendix D.4 (lines 1315–1330).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-- Exact expectation formula over a single-client single-filter Bernoulli dropout mask
`stepMaskMeasure 1 1 ξ`. -/
lemma integral_stepMaskMeasure_one_one (ξ : I) (f : (Fin 1 → Fin 1 → ℝ) → ℝ) :
    ∫ M, f M ∂(stepMaskMeasure 1 1 ξ) =
      (1 - (ξ : ℝ)) * f (fun _ _ ↦ 0) + (ξ : ℝ) * f (fun _ _ ↦ 1) := by
  let M0 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let M1 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let g : ℝ → ℝ := fun t ↦ if t = 1 then f M1 else f M0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hae : f =ᵐ[stepMaskMeasure 1 1 ξ] fun M ↦ g (M 0 0) := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure 1 1 ξ] with M hM
    rcases hM 0 0 with h0 | h1
    · have hEq : M = M0 := by ext s r; fin_cases s; fin_cases r; exact h0
      rw [hEq]; simp [g, M0]
    · have hEq : M = M1 := by ext s r; fin_cases s; fin_cases r; exact h1
      rw [hEq]; simp [g, M1]
  rw [integral_congr_ae hae,
    show (fun M : Fin 1 → Fin 1 → ℝ ↦ g (M 0 0)) = g ∘ fun M ↦ M 0 0 from rfl,
    (hasLaw_eval_stepMaskMeasure 1 1 ξ 0 0).integral_comp hg_meas.aestronglyMeasurable,
    integral_bernoulliMeasure]
  simp only [g, zero_ne_one, ↓reduceIte, smul_eq_mul]
  ring

/-- Binary two-filter single-client mask `(a, b)` for `S = 1, m = 2`. -/
def mask12 (a b : ℝ) : Fin 1 → Fin 2 → ℝ := fun _ r ↦ if r = 0 then a else b

/-- Coordinate evaluation of `mask12`. -/
lemma mask12_apply (a b : ℝ) (s : Fin 1) (r : Fin 2) :
    mask12 a b s r = if r = 0 then a else b := rfl

/-- Exact expectation formula over a single-client two-filter Bernoulli dropout mask
`stepMaskMeasure 1 2 ξ`. -/
lemma integral_stepMaskMeasure_one_two (ξ : I) (f : (Fin 1 → Fin 2 → ℝ) → ℝ) :
    ∫ M, f M ∂(stepMaskMeasure 1 2 ξ) =
      (1 - (ξ : ℝ)) ^ 2 * f (mask12 0 0) + (1 - (ξ : ℝ)) * (ξ : ℝ) * f (mask12 0 1) +
        (ξ : ℝ) * (1 - (ξ : ℝ)) * f (mask12 1 0) + (ξ : ℝ) ^ 2 * f (mask12 1 1) := by
  set μ := stepMaskMeasure 1 2 ξ
  have hind : (fun M : Fin 1 → Fin 2 → ℝ ↦ M 0 0) ⟂ᵢ[μ] fun M ↦ M 0 1 := by
    have hcol := (iIndepFun_cols_stepMaskMeasure 1 2 ξ).indepFun (by decide : (0 : Fin 2) ≠ 1)
    exact hcol.comp (measurable_pi_apply (0 : Fin 1)) (measurable_pi_apply (0 : Fin 1))
  have hae : f =ᵐ[μ] fun M ↦
      ((1 - M 0 0) * (1 - M 0 1)) * f (mask12 0 0) +
      ((1 - M 0 0) * M 0 1) * f (mask12 0 1) +
      (M 0 0 * (1 - M 0 1)) * f (mask12 1 0) +
      (M 0 0 * M 0 1) * f (mask12 1 1) := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure 1 2 ξ] with M hM
    rcases hM 0 0 with h00 | h00 <;> rcases hM 0 1 with h01 | h01
    · have hEq : M = mask12 0 0 := by
        ext s r; fin_cases s; fin_cases r <;> simp [mask12, h00, h01]
      rw [hEq]; simp [mask12]
    · have hEq : M = mask12 0 1 := by
        ext s r; fin_cases s; fin_cases r <;> simp [mask12, h00, h01]
      rw [hEq]; simp [mask12]
    · have hEq : M = mask12 1 0 := by
        ext s r; fin_cases s; fin_cases r <;> simp [mask12, h00, h01]
      rw [hEq]; simp [mask12]
    · have hEq : M = mask12 1 1 := by
        ext s r; fin_cases s; fin_cases r <;> simp [mask12, h00, h01]
      rw [hEq]; simp [mask12]
  have hm0 : Measurable (fun M : Fin 1 → Fin 2 → ℝ ↦ M 0 0) := measurable_maskEntry 0 0
  have hm1 : Measurable (fun M : Fin 1 → Fin 2 → ℝ ↦ M 0 1) := measurable_maskEntry 0 1
  have hint_prod : ∀ {g h : ℝ → ℝ}, Measurable g → Measurable h →
      Integrable (fun M : Fin 1 → Fin 2 → ℝ ↦ g (M 0 0) * h (M 0 1)) μ := by
    intro g h hg hh
    refine Integrable.of_bound ((hg.comp hm0).mul (hh.comp hm1)).aestronglyMeasurable
      ((|g 0| + |g 1|) * (|h 0| + |h 1|)) ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure 1 2 ξ] with M hM
    have hg_bd : |g (M 0 0)| ≤ |g 0| + |g 1| := by
      rcases hM 0 0 with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
        linarith [abs_nonneg (g 0), abs_nonneg (g 1)]
    have hh_bd : |h (M 0 1)| ≤ |h 0| + |h 1| := by
      rcases hM 0 1 with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
        linarith [abs_nonneg (h 0), abs_nonneg (h 1)]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hg_bd hh_bd (abs_nonneg _) (by positivity)
  have heval_prod : ∀ {g h : ℝ → ℝ}, Measurable g → Measurable h →
      ∫ M, g (M 0 0) * h (M 0 1) ∂μ =
        ((1 - (ξ : ℝ)) * g 0 + (ξ : ℝ) * g 1) * ((1 - (ξ : ℝ)) * h 0 + (ξ : ℝ) * h 1) := by
    intro g h hg hh
    have hind_gh : IndepFun (fun M : Fin 1 → Fin 2 → ℝ ↦ g (M 0 0)) (fun M ↦ h (M 0 1)) μ :=
      hind.comp hg hh
    have hmul := IndepFun.integral_fun_mul_eq_mul_integral hind_gh
      (hg.comp hm0).aestronglyMeasurable (hh.comp hm1).aestronglyMeasurable
    have h0 : ∫ M, g (M 0 0) ∂μ = (1 - (ξ : ℝ)) * g 0 + (ξ : ℝ) * g 1 := by
      rw [show (fun M : Fin 1 → Fin 2 → ℝ ↦ g (M 0 0)) = g ∘ fun M ↦ M 0 0 from rfl,
        (hasLaw_eval_stepMaskMeasure 1 2 ξ 0 0).integral_comp hg.aestronglyMeasurable,
        integral_bernoulliMeasure]
      simp [smul_eq_mul]; ring
    have h1 : ∫ M, h (M 0 1) ∂μ = (1 - (ξ : ℝ)) * h 0 + (ξ : ℝ) * h 1 := by
      rw [show (fun M : Fin 1 → Fin 2 → ℝ ↦ h (M 0 1)) = h ∘ fun M ↦ M 0 1 from rfl,
        (hasLaw_eval_stepMaskMeasure 1 2 ξ 0 1).integral_comp hh.aestronglyMeasurable,
        integral_bernoulliMeasure]
      simp [smul_eq_mul]; ring
    rw [hmul, h0, h1]
  have h1m : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  have hid : Measurable (fun x : ℝ ↦ x) := measurable_id
  have i1 : Integrable (fun M : Fin 1 → Fin 2 → ℝ ↦
      (1 - M 0 0) * (1 - M 0 1) * f (mask12 0 0)) μ :=
    (hint_prod h1m h1m).mul_const (f (mask12 0 0))
  have i2 : Integrable (fun M : Fin 1 → Fin 2 → ℝ ↦
      (1 - M 0 0) * M 0 1 * f (mask12 0 1)) μ :=
    (hint_prod h1m hid).mul_const (f (mask12 0 1))
  have i3 : Integrable (fun M : Fin 1 → Fin 2 → ℝ ↦
      M 0 0 * (1 - M 0 1) * f (mask12 1 0)) μ :=
    (hint_prod hid h1m).mul_const (f (mask12 1 0))
  have i4 : Integrable (fun M : Fin 1 → Fin 2 → ℝ ↦
      M 0 0 * M 0 1 * f (mask12 1 1)) μ :=
    (hint_prod hid hid).mul_const (f (mask12 1 1))
  have i12 : Integrable (fun M : Fin 1 → Fin 2 → ℝ ↦
      (1 - M 0 0) * (1 - M 0 1) * f (mask12 0 0) +
      (1 - M 0 0) * M 0 1 * f (mask12 0 1)) μ := i1.add i2
  have i123 : Integrable (fun M : Fin 1 → Fin 2 → ℝ ↦
      ((1 - M 0 0) * (1 - M 0 1) * f (mask12 0 0) +
        (1 - M 0 0) * M 0 1 * f (mask12 0 1)) +
      M 0 0 * (1 - M 0 1) * f (mask12 1 0)) μ := i12.add i3
  rw [integral_congr_ae hae, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
    heval_prod h1m h1m, heval_prod h1m hid, heval_prod hid h1m, heval_prod hid hid]
  norm_num
  ring

/-- **Erratum 1 (`AsyncDrop.tex` Appendix C line 1049 & Appendix D.3 lines 1169–1173)**:
pairwise distinct and pairwise non-parallel raw inputs satisfying `RawTrainingDataAssump` with
$C = 1 > 0$ need not yield pairwise distinct patches and need not make $\mathbf{H}^\infty$
nonsingular ($\lambda_{\min}(\mathbf{H}^\infty) = 0$). -/
theorem erratum_patch_distinct_and_infNtk_singular :
    (∃ (X_raw : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      RawTrainingDataAssump 1 1 X_raw y ∧
        (∀ (i i' : Fin 2) (c : ℝ), i ≠ i' → X_raw i ≠ c • X_raw i') ∧
        (PatchingOperator.unitFilter 2 2).patch (X_raw 0) 1 =
          (PatchingOperator.unitFilter 2 2).patch (X_raw 1) 1) ∧
    (∃ (X_raw : Fin 3 → Matrix (Fin 1) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      RawTrainingDataAssump 1 1 X_raw y ∧
        (∀ (i i' : Fin 3) (c : ℝ), i ≠ i' → X_raw i ≠ c • X_raw i') ∧
        (infNtkMatrix_isHermitian
            (fun i ↦ (PatchingOperator.unitFilter 1 2).patch (X_raw i))).eigenvalues₀
          ⟨2, by decide⟩ = 0) := by
  refine ⟨⟨witnessXRaw, witnessY, witnessRawAssump, ?_, ?_⟩, ?_⟩
  · intro i i' c hii' h
    have h00 := congr_fun (congr_fun h 0) 0
    have h10 := congr_fun (congr_fun h 1) 0
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hii'
    · change (1 : ℝ) = c * 0 at h00; norm_num at h00
    · change (1 : ℝ) = c * 0 at h10; norm_num at h10
    · exact absurd rfl hii'
  · rw [show (PatchingOperator.unitFilter 2 2).patch (witnessXRaw 0) 1 = witnessX 0 1 from rfl,
      show (PatchingOperator.unitFilter 2 2).patch (witnessXRaw 1) 1 = witnessX 1 1 from rfl,
      witnessX_01, witnessX_11]
  · let X_raw : Fin 3 → Matrix (Fin 1) (Fin 2) ℝ :=
      ![!![1, 0], !![(3 / 5 : ℝ), (4 / 5 : ℝ)], !![(4 / 5 : ℝ), (3 / 5 : ℝ)]]
    let y : EuclideanSpace ℝ (Fin 3) := 0
    have hRaw : RawTrainingDataAssump 1 1 X_raw y := by
      refine ⟨one_pos, zero_le_one, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [sampleFrobNormSq_def, X_raw] <;> norm_num
      · intro i; simp [y]
      · intro i₁ i₂ h
        fin_cases i₁ <;> fin_cases i₂ <;>
          first
          | rfl
          | exact absurd (congr_fun (congr_fun h 0) 0) (by norm_num [X_raw])
    refine ⟨X_raw, y, hRaw, ?_, ?_⟩
    · intro i i' c hii' h
      have h00 := congr_fun (congr_fun h 0) 0
      have h01 := congr_fun (congr_fun h 0) 1
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hii'
      · simp [X_raw] at h00 h01; linarith
      · simp [X_raw] at h00 h01; linarith
      · simp [X_raw] at h01
      · exact absurd rfl hii'
      · simp [X_raw] at h00 h01; linarith
      · simp [X_raw] at h01
      · simp [X_raw] at h00 h01; linarith
      · exact absurd rfl hii'
    · let X := fun i ↦ (PatchingOperator.unitFilter 1 2).patch (X_raw i)
      let hH := infNtkMatrix_isHermitian X
      have hnonneg : 0 ≤ hH.eigenvalues₀ ⟨2, by decide⟩ :=
        (infNtkMatrix_posSemidef X).eigenvalues₀_nonneg _
      let v : EuclideanSpace ℝ (Fin 3) := toLp 2 ![7, 15, -20]
      have hv_sq : ‖v‖ ^ 2 = 674 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, v]; norm_num
      have hact_pos : ∀ {c : ℝ}, 0 < c → ∀ (w : EuclideanSpace ℝ (Fin 1)),
          actInd (toLp 2 (fun _ : Fin 1 ↦ c)) w = if 0 ≤ w 0 then 1 else 0 := by
        intro c hc w
        rw [actInd_def, PiLp.inner_apply, Fin.sum_univ_one]
        simp only [RCLike.inner_apply, conj_trivial]
        change (if 0 ≤ w 0 * c then (1 : ℝ) else 0) = if 0 ≤ w 0 then 1 else 0
        by_cases hw0 : 0 ≤ w 0
        · simp [hw0, mul_nonneg hw0 hc.le]
        · have hneg : ¬ 0 ≤ w 0 * c := fun h ↦ hw0 ((mul_nonneg_iff_of_pos_right hc).mp h)
          simp [hw0, hneg]
      have hX00 : X 0 0 = toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
        ext c; fin_cases c; simp [X, X_raw]
      have hX10 : X 1 0 = toLp 2 (fun _ : Fin 1 ↦ (3 / 5 : ℝ)) := by
        ext c; fin_cases c; simp [X, X_raw]
      have hX20 : X 2 0 = toLp 2 (fun _ : Fin 1 ↦ (4 / 5 : ℝ)) := by
        ext c; fin_cases c; simp [X, X_raw]
      have hX01 : X 0 1 = 0 := by ext c; fin_cases c; simp [X, X_raw]
      have hX11 : X 1 1 = toLp 2 (fun _ : Fin 1 ↦ (4 / 5 : ℝ)) := by
        ext c; fin_cases c; simp [X, X_raw]
      have hX21 : X 2 1 = toLp 2 (fun _ : Fin 1 ↦ (3 / 5 : ℝ)) := by
        ext c; fin_cases c; simp [X, X_raw]
      have hinner0 : ∀ w : EuclideanSpace ℝ (Fin 1),
          ∑ i : Fin 3, (v i * actInd (X i 0) w) • X i 0 = 0 := fun w ↦ by
        rw [Fin.sum_univ_three, hX00, hX10, hX20, hact_pos (by norm_num),
          hact_pos (by norm_num), hact_pos (by norm_num)]
        ext k; fin_cases k
        change (v 0 * (if 0 ≤ w 0 then 1 else 0)) * 1 +
          (v 1 * (if 0 ≤ w 0 then 1 else 0)) * (3 / 5 : ℝ) +
          (v 2 * (if 0 ≤ w 0 then 1 else 0)) * (4 / 5 : ℝ) = 0
        by_cases hw : 0 ≤ w 0
        · simp [hw, v]; norm_num
        · simp [hw]
      have hinner1 : ∀ w : EuclideanSpace ℝ (Fin 1),
          ∑ i : Fin 3, (v i * actInd (X i 1) w) • X i 1 = 0 := fun w ↦ by
        rw [Fin.sum_univ_three, hX01, hX11, hX21, smul_zero, zero_add,
          hact_pos (by norm_num), hact_pos (by norm_num)]
        ext k; fin_cases k
        change (v 1 * (if 0 ≤ w 0 then 1 else 0)) * (4 / 5 : ℝ) +
          (v 2 * (if 0 ≤ w 0 then 1 else 0)) * (3 / 5 : ℝ) = 0
        by_cases hw : 0 ≤ w 0
        · simp [hw, v]; norm_num
        · simp [hw]
      have hquad_j : ∀ j : Fin 2, ⟪v, (infNtkPatchMatrix X j).toEuclideanLin v⟫ = 0 := fun j ↦ by
        rw [inner_toEuclideanLin_infNtkPatchMatrix]
        fin_cases j
        · have hz : ∀ w : EuclideanSpace ℝ (Fin 1),
              ‖∑ i : Fin 3, (v i * actInd (X i 0) w) • X i 0‖ ^ 2 = 0 := fun w ↦ by
            rw [hinner0 w, norm_zero, zero_pow two_ne_zero]
          change ∫ w, ‖∑ i : Fin 3, (v i * actInd (X i 0) w) • X i 0‖ ^ 2 ∂_ = 0
          simp_rw [hz, integral_zero]
        · have hz : ∀ w : EuclideanSpace ℝ (Fin 1),
              ‖∑ i : Fin 3, (v i * actInd (X i 1) w) • X i 1‖ ^ 2 = 0 := fun w ↦ by
            rw [hinner1 w, norm_zero, zero_pow two_ne_zero]
          change ∫ w, ‖∑ i : Fin 3, (v i * actInd (X i 1) w) • X i 1‖ ^ 2 ∂_ = 0
          simp_rw [hz, integral_zero]
      have hquad0 : ⟪v, (infNtkMatrix X).toEuclideanLin v⟫ = 0 := by
        rw [inner_toEuclideanLin_infNtkMatrix]; simp [hquad_j]
      have hray := hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
      simp only [Fintype.card_fin] at hray
      rw [hquad0, hv_sq] at hray
      exact le_antisymm (by nlinarith) hnonneg

/-- **Erratum 2 (Lemma D.4, `AsyncDrop.tex` lines 1140–1158)**:
without $\kappa \le 1$ (and accounting for $\xi$), the bound
$\mathbb{E}_{\mathbf{W}_0, \mathbf{a}}[\|\mathbf{u}_0 - \mathbf{y}\|_2^2] \le (p^{-1} + C^2) n$
fails: at $n = m = p = d = q = 1, \xi = 1, \kappa = 4, C = 1, \mathbf{y} = 0$, the exact
expectation equals $8 > 2 = (1^{-1} + 1^2) \cdot 1$. -/
theorem erratum_lemma_D4_initial_scale :
    let X_raw : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
    let X := fun i ↦ (PatchingOperator.unitFilter 1 1).patch (X_raw i)
    let y : EuclideanSpace ℝ (Fin 1) := 0
    RawTrainingDataAssump 1 1 X_raw y ∧
      ∫ ω : (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → Fin 1 → ℝ),
          mseLoss (1 : ℝ) ω.2 X y ω.1
          ∂((weightInitMeasure 1 1 4).prod (secondLayerInitMeasure 1 1)) = 8 ∧
      ((1 : ℝ)⁻¹ + (1 : ℝ) ^ 2) * (1 : ℝ) <
        ∫ ω : (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → Fin 1 → ℝ),
          mseLoss (1 : ℝ) ω.2 X y ω.1
          ∂((weightInitMeasure 1 1 4).prod (secondLayerInitMeasure 1 1)) := by
  dsimp only
  let X_raw : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
  let X := fun i ↦ (PatchingOperator.unitFilter 1 1).patch (X_raw i)
  let y : EuclideanSpace ℝ (Fin 1) := 0
  have hRaw : RawTrainingDataAssump 1 1 X_raw y := by
    refine ⟨one_pos, zero_le_one, ?_, ?_, ?_⟩
    · intro i; fin_cases i; simp [sampleFrobNormSq_def, X_raw]
    · intro i; simp [y]
    · intro i₁ i₂ _; fin_cases i₁; fin_cases i₂; rfl
  have hX00 : ‖X 0 0‖ = 1 := by
    rw [show X 0 0 = toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) from by
      ext c; fin_cases c; simp [X, X_raw]]
    rw [EuclideanSpace.norm_eq]
    simp
  set μW := weightInitMeasure 1 1 4
  set μa := secondLayerInitMeasure 1 1
  have hae : (fun ω : (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → Fin 1 → ℝ) ↦
        mseLoss (1 : ℝ) ω.2 X y ω.1) =ᵐ[μW.prod μa]
      fun ω ↦ relu ⟪X 0 0, ω.1 0⟫ ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_isSecondLayerWeight_secondLayerInitMeasure 1 1)] with ω hω
    rw [mseLoss_eq_sum_sq, Fin.sum_univ_one]
    simp only [predVec_apply, scaledCnnOutput_def, cnnOutput_def, y, PiLp.zero_apply, sub_zero,
      one_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_pow]
    have ha2 : (ω.2 0 0) ^ 2 = 1 := by simpa using hω.sq_eq 0 0
    rw [ha2, one_mul]
  have hmeas_f : AEStronglyMeasurable
      (fun w₀ : EuclideanSpace ℝ (Fin 1) ↦ relu ⟪X 0 0, w₀⟫ ^ 2)
      (filterInitMeasure 1 4) :=
    (((Continuous.inner continuous_const continuous_id).max
      continuous_const).pow 2).aestronglyMeasurable
  have hint_f : Integrable (fun w₀ : EuclideanSpace ℝ (Fin 1) ↦ relu ⟪X 0 0, w₀⟫ ^ 2)
      (filterInitMeasure 1 4) := by
    have hsq : Integrable (fun w₀ : EuclideanSpace ℝ (Fin 1) ↦ ⟪X 0 0, w₀⟫ ^ 2)
        (filterInitMeasure 1 4) :=
      (hasLaw_inner_filterInitMeasure 4 (X 0 0)).integrable_comp (f := fun t : ℝ ↦ t ^ 2)
        (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
    refine hsq.mono hmeas_f (ae_of_all _ fun w₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact relu_sq_le_sq _
  have hint_W : Integrable (fun W₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
      relu ⟪X 0 0, W₀ 0⟫ ^ 2) μW :=
    integrable_eval_weightInitMeasure 4 0 hint_f
  have hint_prod : Integrable (fun ω : (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → Fin 1 → ℝ) ↦
      relu ⟪X 0 0, ω.1 0⟫ ^ 2) (μW.prod μa) := hint_W.comp_fst μa
  have hval : ∫ ω : (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → Fin 1 → ℝ),
        mseLoss (1 : ℝ) ω.2 X y ω.1 ∂(μW.prod μa) = 8 := by
    rw [integral_congr_ae hae, integral_prod _ hint_prod]
    simp_rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [integral_eval_weightInitMeasure 4 (0 : Fin 1) hmeas_f,
      integral_relu_inner_sq_filterInitMeasure 4 (X 0 0), hX00]
    norm_num
  refine ⟨hRaw, hval, by rw [hval]; norm_num⟩

/-- **Erratum 3a (`AsyncDrop.tex` Appendix C line 1040)**:
$\theta = \mathbb{P}(N_{r,t}^\perp = 1)$ equals $1 - (1 - \xi)^S$ (the number of clients $S$),
not $1 - (1 - \xi)^p$ (the number of pixels $p$). -/
theorem erratum_activeProb_exponent :
    let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    ∫ M, filterActiveInd M (0 : Fin 1) ∂(stepMaskMeasure 2 1 ξ) = activeProb (ξ : ℝ) 2 ∧
      activeProb (ξ : ℝ) 2 = 3 / 4 ∧
      activeProb (ξ : ℝ) 2 ≠ 1 - (1 - (ξ : ℝ)) ^ 1 := by
  dsimp only
  set ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨integral_filterActiveInd 2 1 ξ 0, ?_, ?_⟩
  · rw [activeProb_def]; norm_num
  · rw [activeProb_def]; norm_num

private lemma integral_cond_filterActiveInd {S m : ℕ} (r0 : Fin m)
    (ξ : I) {f : (Fin S → Fin m → ℝ) → ℝ} :
    let A : Set (Fin S → Fin m → ℝ) := {M | filterActiveInd M r0 = 1}
    ∫ M, f M ∂((stepMaskMeasure S m ξ)[| A]) =
      (activeProb (ξ : ℝ) S)⁻¹ *
        ∫ M, filterActiveInd M r0 * f M ∂(stepMaskMeasure S m ξ) := by
  dsimp only
  set μ := stepMaskMeasure S m ξ
  set A : Set (Fin S → Fin m → ℝ) := {M | filterActiveInd M r0 = 1}
  have hmA : MeasurableSet A := (measurableSet_singleton 1).preimage (measurable_filterActiveInd r0)
  have hae_ind : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] fun M ↦ filterActiveInd M r0 := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rcases filterActiveInd_eq_zero_or_one hM r0 with h0 | h1
    · have hnot : M ∉ A := by simp [A, h0]
      rw [Set.indicator_of_notMem hnot, h0]
    · have hmem : M ∈ A := h1
      rw [Set.indicator_of_mem hmem, h1]
  have hae_f : A.indicator f =ᵐ[μ] fun M ↦ filterActiveInd M r0 * f M := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rcases filterActiveInd_eq_zero_or_one hM r0 with h0 | h1
    · have hnot : M ∉ A := by simp [A, h0]
      rw [Set.indicator_of_notMem hnot, h0, zero_mul]
    · have hmem : M ∈ A := h1
      rw [Set.indicator_of_mem hmem, h1, one_mul]
  have hrealA : μ.real A = activeProb (ξ : ℝ) S := by
    have h1 : μ.real A = ∫ M, A.indicator (fun _ ↦ (1 : ℝ)) M ∂μ := by
      simp [integral_indicator hmA, smul_eq_mul]
    rw [h1, integral_congr_ae hae_ind, integral_filterActiveInd]
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  change (μ.real A)⁻¹ * ∫ M in A, f M ∂μ = _
  rw [hrealA, ← integral_indicator hmA, integral_congr_ae hae_f]

/-- **Erratum 3b (`AsyncDrop.tex` Appendix D.4 lines 1289–1292 & 1301)**:
the conditional variance $\mathrm{Var}(\nu_{0,1,t} \mid N_{0,t}^\perp = 1)$ equals neither
$(\theta - \xi^2)/S$ (overestimating at $S = 2, \xi = 1/2$: $5/24 < 1/4$, and underestimating
at $S = 5, \xi = 1/6$: $230387/2009232 > 887/7776$), while on the diagonal $r' = r = 0$
the conditional variance vanishes and line 1301's replacement $\mathbb{E}[(\nu_{0,0,t}-\xi)^2
\mid N_{0,t}^\perp = 1] \le \theta - \xi^2$ fails at $S = 1, \xi = 1/4$ ($9/16 > 3/16$). -/
theorem erratum_cond_var_mixingCoeff :
    (let ξ₂ : I := ⟨1 / 2, by constructor <;> norm_num⟩
     let cond₂ := (stepMaskMeasure 2 2 ξ₂)[| {M | filterActiveInd M (0 : Fin 2) = 1}]
     Var[fun M ↦ mixingCoeff M (0 : Fin 2) 1; cond₂] = 5 / 24 ∧
     Var[fun M ↦ mixingCoeff M (0 : Fin 2) 1; cond₂] <
       (activeProb (ξ₂ : ℝ) 2 - (ξ₂ : ℝ) ^ 2) / 2) ∧
    (let ξ₅ : I := ⟨1 / 6, by constructor <;> norm_num⟩
     let cond₅ := (stepMaskMeasure 5 2 ξ₅)[| {M | filterActiveInd M (0 : Fin 2) = 1}]
     Var[fun M ↦ mixingCoeff M (0 : Fin 2) 1; cond₅] = 230387 / 2009232 ∧
     (activeProb (ξ₅ : ℝ) 5 - (ξ₅ : ℝ) ^ 2) / 5 <
       Var[fun M ↦ mixingCoeff M (0 : Fin 2) 1; cond₅]) ∧
    (let ξ₂ : I := ⟨1 / 2, by constructor <;> norm_num⟩
     let cond₂ := (stepMaskMeasure 2 2 ξ₂)[| {M | filterActiveInd M (0 : Fin 2) = 1}]
     Var[fun M ↦ mixingCoeff M (0 : Fin 2) 0; cond₂] = 0 ∧
     ∫ M, (centeredMix (S := 2) (ξ₂ : ℝ) 0 0 M) ^ 2 ∂(stepMaskMeasure 2 2 ξ₂) = 3 / 16) ∧
    (let ξ₁ : I := ⟨1 / 4, by constructor <;> norm_num⟩
     let cond₁ := (stepMaskMeasure 1 2 ξ₁)[| {M | filterActiveInd M (0 : Fin 2) = 1}]
     ∫ M, (mixingCoeff M (0 : Fin 2) 0 - (ξ₁ : ℝ)) ^ 2 ∂cond₁ = 9 / 16 ∧
     activeProb (ξ₁ : ℝ) 1 - (ξ₁ : ℝ) ^ 2 <
       ∫ M, (mixingCoeff M (0 : Fin 2) 0 - (ξ₁ : ℝ)) ^ 2 ∂cond₁) := by
  have hcond_offdiag : ∀ {S : ℕ} (hS : 0 < S) (ξ : I) (hξ : 0 < (ξ : ℝ)),
      Var[fun M : Fin S → Fin 2 → ℝ ↦ mixingCoeff M 0 1;
          (stepMaskMeasure S 2 ξ)[| {M | filterActiveInd M (0 : Fin 2) = 1}]] =
        (activeProb (ξ : ℝ) S)⁻¹ *
          ((ξ : ℝ) * (1 - (ξ : ℝ)) * ∑ k ∈ Finset.Icc 1 S,
            (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹) := by
    intro S hS ξ hξ
    set μ := stepMaskMeasure S 2 ξ
    set r0 : Fin 2 := 0
    set A : Set (Fin S → Fin 2 → ℝ) := {M | filterActiveInd M r0 = 1}
    have hmean_ae : (fun M : Fin S → Fin 2 → ℝ ↦ filterActiveInd M r0 * mixingCoeff M 0 1) =ᵐ[μ]
        fun M ↦ mixingCoeff M 0 1 := by
      filter_upwards [ae_isBinaryMask_stepMaskMeasure S 2 ξ] with M hM
      rcases filterActiveInd_eq_zero_or_one hM r0 with h0 | h1
      · rw [mixingCoeff_eq_zero_of_filterActiveInd_eq_zero M 1 h0, h0, mul_zero]
      · rw [h1, one_mul]
    have hmean : (μ[| A])[fun M : Fin S → Fin 2 → ℝ ↦ mixingCoeff M 0 1] = (ξ : ℝ) := by
      change ∫ M, mixingCoeff M 0 1 ∂(μ[| A]) = (ξ : ℝ)
      rw [integral_cond_filterActiveInd r0 ξ, integral_congr_ae hmean_ae,
        integral_mixingCoeff_of_ne S 2 ξ (by decide : (0 : Fin 2) ≠ 1)]
      have hθ : activeProb (ξ : ℝ) S ≠ 0 := by
        rw [activeProb_def]
        have hlt : (1 - (ξ : ℝ)) ^ S < 1 :=
          pow_lt_one₀ (sub_nonneg.mpr ξ.2.2) (by linarith [hξ]) hS.ne'
        linarith
      field_simp [hθ]
    have hsq_ae : (fun M : Fin S → Fin 2 → ℝ ↦
          filterActiveInd M r0 * (mixingCoeff M 0 1 - (ξ : ℝ)) ^ 2) =ᵐ[μ]
        fun M ↦ (centeredMix (S := S) (ξ : ℝ) 0 1 M) ^ 2 := by
      filter_upwards [ae_isBinaryMask_stepMaskMeasure S 2 ξ] with M hM
      rw [centeredMix_def, mul_pow]
      rcases filterActiveInd_eq_zero_or_one hM r0 with h0 | h1
      · simp [r0, h0]
      · simp [r0, h1]
    rw [variance_eq_integral (measurable_mixingCoeff 0 1).aemeasurable, hmean,
      integral_cond_filterActiveInd r0 ξ, integral_congr_ae hsq_ae,
      integral_sq_centeredMix_of_ne_eq S 2 ξ (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    set ξ₂ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    have hv := hcond_offdiag (by decide : 0 < 2) ξ₂ (by dsimp only [ξ₂]; norm_num)
    have hval : Var[fun M : Fin 2 → Fin 2 → ℝ ↦ mixingCoeff M 0 1;
        (stepMaskMeasure 2 2 ξ₂)[| {M | filterActiveInd M (0 : Fin 2) = 1}]] = 5 / 24 := by
      rw [hv, activeProb_def]
      norm_num [ξ₂, Finset.sum_Icc_succ_top]
    have hcmp : (5 / 24 : ℝ) < (activeProb (ξ₂ : ℝ) 2 - (ξ₂ : ℝ) ^ 2) / 2 := by
      rw [activeProb_def]; dsimp only [ξ₂]; norm_num
    exact ⟨hval, by linarith [hval, hcmp]⟩
  · dsimp only
    set ξ₅ : I := ⟨1 / 6, by constructor <;> norm_num⟩
    have hv := hcond_offdiag (by decide : 0 < 5) ξ₅ (by dsimp only [ξ₅]; norm_num)
    have hsum5 : ∑ k ∈ Finset.Icc 1 5,
        ((5 : ℕ).choose k : ℝ) * (1 / 6 : ℝ) ^ k * (1 - (1 / 6 : ℝ)) ^ (5 - k) * (k : ℝ)⁻¹ =
        230387 / (60 * 7776) := by
      norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    have hval : Var[fun M : Fin 5 → Fin 2 → ℝ ↦ mixingCoeff M 0 1;
        (stepMaskMeasure 5 2 ξ₅)[| {M | filterActiveInd M (0 : Fin 2) = 1}]] =
        230387 / 2009232 := by
      rw [hv, activeProb_def]
      dsimp only [ξ₅]
      rw [hsum5]
      norm_num
    have hcmp : (activeProb (ξ₅ : ℝ) 5 - (ξ₅ : ℝ) ^ 2) / 5 < 230387 / 2009232 := by
      rw [activeProb_def]; dsimp only [ξ₅]; norm_num
    exact ⟨hval, by linarith [hval, hcmp]⟩
  · dsimp only
    set ξ₂ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    set μ₂ := stepMaskMeasure 2 2 ξ₂
    set A₂ : Set (Fin 2 → Fin 2 → ℝ) := {M | filterActiveInd M (0 : Fin 2) = 1}
    have hmA₂ : MeasurableSet A₂ :=
      (measurableSet_singleton 1).preimage (measurable_filterActiveInd 0)
    have hθ₂ : μ₂ A₂ ≠ 0 := by
      intro h0
      have hreal0 : μ₂.real A₂ = 0 := by simp [Measure.real, h0]
      have hae_ind : A₂.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ₂] fun M ↦ filterActiveInd M 0 := by
        filter_upwards [ae_isBinaryMask_stepMaskMeasure 2 2 ξ₂] with M hM
        rcases filterActiveInd_eq_zero_or_one hM 0 with h0' | h1'
        · rw [Set.indicator_of_notMem (by simp [A₂, h0']), h0']
        · rw [Set.indicator_of_mem h1', h1']
      have h1 : μ₂.real A₂ = activeProb (ξ₂ : ℝ) 2 := by
        rw [show μ₂.real A₂ = ∫ M, A₂.indicator (fun _ ↦ (1 : ℝ)) M ∂μ₂ from by
          simp [integral_indicator hmA₂, smul_eq_mul], integral_congr_ae hae_ind,
          integral_filterActiveInd]
      rw [hreal0, activeProb_def] at h1
      dsimp only [ξ₂] at h1; norm_num at h1
    have : IsProbabilityMeasure (μ₂[| A₂]) := cond_isProbabilityMeasure hθ₂
    have hae_one : (fun M : Fin 2 → Fin 2 → ℝ ↦ mixingCoeff M 0 0) =ᵐ[μ₂[| A₂]] fun _ ↦ 1 := by
      filter_upwards [cond_absolutelyContinuous.ae_le (ae_isBinaryMask_stepMaskMeasure 2 2 ξ₂),
        ae_cond_mem hmA₂] with M hM hMA
      exact mixingCoeff_self_of_filterActiveInd_eq_one hM hMA
    have hvar0 : Var[fun M : Fin 2 → Fin 2 → ℝ ↦ mixingCoeff M 0 0; μ₂[| A₂]] = 0 := by
      rw [variance_congr hae_one, variance_eq_integral aemeasurable_const]
      simp [integral_const]
    have hself := integral_sq_centeredMix_self 2 2 ξ₂ 0
    have hself_val : (1 - (ξ₂ : ℝ)) ^ 2 * activeProb (ξ₂ : ℝ) 2 = 3 / 16 := by
      rw [activeProb_def]; dsimp only [ξ₂]; norm_num
    refine ⟨hvar0, ?_⟩
    change ∫ M, (centeredMix (S := 2) (ξ₂ : ℝ) 0 0 M) ^ 2 ∂(stepMaskMeasure 2 2 ξ₂) = 3 / 16
    exact hself.trans hself_val
  · dsimp only
    set ξ₁ : I := ⟨1 / 4, by constructor <;> norm_num⟩
    set μ₁ := stepMaskMeasure 1 2 ξ₁
    set A₁ : Set (Fin 1 → Fin 2 → ℝ) := {M | filterActiveInd M (0 : Fin 2) = 1}
    have hmA₁ : MeasurableSet A₁ :=
      (measurableSet_singleton 1).preimage (measurable_filterActiveInd 0)
    have hθ_ne : μ₁ A₁ ≠ 0 := by
      intro h0
      have hreal0 : μ₁.real A₁ = 0 := by simp [Measure.real, h0]
      have hae_ind : A₁.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ₁] fun M ↦ filterActiveInd M 0 := by
        filter_upwards [ae_isBinaryMask_stepMaskMeasure 1 2 ξ₁] with M hM
        rcases filterActiveInd_eq_zero_or_one hM 0 with h0' | h1'
        · rw [Set.indicator_of_notMem (by simp [A₁, h0']), h0']
        · rw [Set.indicator_of_mem h1', h1']
      have h1 : μ₁.real A₁ = activeProb (ξ₁ : ℝ) 1 := by
        rw [show μ₁.real A₁ = ∫ M, A₁.indicator (fun _ ↦ (1 : ℝ)) M ∂μ₁ from by
          simp [integral_indicator hmA₁, smul_eq_mul], integral_congr_ae hae_ind,
          integral_filterActiveInd]
      rw [hreal0, activeProb_def] at h1
      dsimp only [ξ₁] at h1; norm_num at h1
    have : IsProbabilityMeasure (μ₁[| A₁]) := cond_isProbabilityMeasure hθ_ne
    have hae_sq : (fun M : Fin 1 → Fin 2 → ℝ ↦ (mixingCoeff M 0 0 - (ξ₁ : ℝ)) ^ 2) =ᵐ[μ₁[| A₁]]
        fun _ ↦ (1 - (ξ₁ : ℝ)) ^ 2 := by
      filter_upwards [cond_absolutelyContinuous.ae_le (ae_isBinaryMask_stepMaskMeasure 1 2 ξ₁),
        ae_cond_mem hmA₁] with M hM hMA
      rw [mixingCoeff_self_of_filterActiveInd_eq_one hM hMA]
    have hval : ∫ M, (mixingCoeff M 0 0 - (ξ₁ : ℝ)) ^ 2 ∂(μ₁[| A₁]) = 9 / 16 := by
      rw [integral_congr_ae hae_sq, integral_const, smul_eq_mul, probReal_univ, one_mul]
      dsimp only [ξ₁]; norm_num
    have hcmp : activeProb (ξ₁ : ℝ) 1 - (ξ₁ : ℝ) ^ 2 < 9 / 16 := by
      rw [activeProb_def]; dsimp only [ξ₁]; norm_num
    exact ⟨hval, by linarith [hval, hcmp]⟩

/-- **Erratum 4 (`AsyncDrop.tex` Appendix D.4 lines 1301–1330)**:
on arbitrarily wide genuine unit-norm CNNs ($n = p = d = q = 1, S = 2, \xi = 1/4,
\theta = 7/16, \kappa = 1, R = 1/4, B_{\mathrm{row}} = 1/16, m = m_0 + 6 \ge 6, C = 16 m,
y_0 = -C, \mathbf{w}_{0,r} = 1/4$) satisfying `RawTrainingDataAssump`, `IsSecondLayerWeight`,
Lemma D.2, Lemma D.3, and line 1307's off-diagonal dominance condition, the exact expectations
$\mathbb{E}[\|\mathbf{g}_{0,0}\|_2]$ and $\mathbb{E}[\|\mathbf{g}_{0,0}\|_2^2]$ strictly exceed
both the paper's bounds in lines 1320 and 1329 and any higher-power bound carrying $\theta^k$
($k \ge 2$ for L1 / $k \ge 3$ for squared L2) on the residual term. -/
theorem erratum_surrogateGrad_norm_bounds :
    ∀ m₀ : ℕ, ∃ (m : ℕ) (hm : 0 < m), m₀ ≤ m ∧
      let ξ : I := ⟨1 / 4, by constructor <;> norm_num⟩
      let S : ℕ := 2
      let C : ℝ := 16 * (m : ℝ)
      let X_raw : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
      let X := fun i ↦ (PatchingOperator.unitFilter 1 1).patch (X_raw i)
      let y : EuclideanSpace ℝ (Fin 1) := toLp 2 ![-C]
      let a := canonicalSecondLayerWeight m 1
      let W₀ : Fin m → EuclideanSpace ℝ (Fin 1) := fun _ ↦ toLp 2 ![1 / 4]
      let θ := activeProb (ξ : ℝ) S
      let r0 : Fin m := ⟨0, hm⟩
      RawTrainingDataAssump 1 C X_raw y ∧ IsSecondLayerWeight a ∧
        (∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ (1 / 16 : ℝ)) ∧
        weightsFrobNorm W₀ ≤ 1 * Real.sqrt (2 * m * 1) - Real.sqrt m * (1 / 4) ∧
        (∑ r : Fin m, ∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r⟫ ^ 2 ≤
          2 * m * 1 * 1 * (1 : ℝ) ^ 2 - m * 1 * 1 * (1 / 4 : ℝ) ^ 2) ∧
        ((1 / (m * 1 : ℝ)) * (θ - (ξ : ℝ) ^ 2) *
            (∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r0⟫ ^ 2) <
          (1 / (m * 1 * S : ℝ)) * (θ - (ξ : ℝ)) *
            ∑ r' ∈ Finset.univ.erase r0,
              ∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r'⟫ ^ 2) ∧
        ((1 / (m * 1 : ℝ)) * (θ - (ξ : ℝ) ^ 2) *
            (∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r0⟫ ^ 2) <
          (1 / (m * 1 * S : ℝ)) * (θ - (ξ : ℝ) ^ 2) *
            ∑ r' ∈ Finset.univ.erase r0,
              ∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r'⟫ ^ 2) ∧
        θ * 1 * 1 * Real.sqrt ((θ - (ξ : ℝ) ^ 2) / (m * S)) +
            θ ^ 2 * Real.sqrt (1 / m) * ‖predVec (ξ : ℝ) a X W₀ - y‖ <
          ∫ M, ‖aggSurrogateGrad M a X y W₀ r0‖ ∂(stepMaskMeasure S m ξ) ∧
        16 * θ * 1 ^ 2 * 1 ^ 2 * (θ - (ξ : ℝ) ^ 2) / (m * S) +
            2 * θ ^ 3 * (1 / m) * ‖predVec (ξ : ℝ) a X W₀ - y‖ ^ 2 <
          ∫ M, ‖aggSurrogateGrad M a X y W₀ r0‖ ^ 2 ∂(stepMaskMeasure S m ξ) ∧
        (∀ k ≥ 2, Real.sqrt (1 / m) *
            (Real.sqrt (θ * (8 * 1 * 1 ^ 2 * (θ - (ξ : ℝ) ^ 2) / S)) +
              θ ^ k * ‖predVec (ξ : ℝ) a X W₀ - y‖) <
          ∫ M, ‖aggSurrogateGrad M a X y W₀ r0‖ ∂(stepMaskMeasure S m ξ)) ∧
        (∀ k ≥ 3, 2 * (1 / m : ℝ) * (8 * 1 * 1 ^ 2 * (θ - (ξ : ℝ) ^ 2) / S +
              θ ^ k * ‖predVec (ξ : ℝ) a X W₀ - y‖ ^ 2) <
          ∫ M, ‖aggSurrogateGrad M a X y W₀ r0‖ ^ 2 ∂(stepMaskMeasure S m ξ)) := by
  intro m₀
  let m : ℕ := m₀ + 6
  have hm_ge6 : 6 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  refine ⟨m, hm_pos, by omega, ?_⟩
  dsimp only
  set ξ : I := ⟨1 / 4, by constructor <;> norm_num⟩
  let S : ℕ := 2
  let C : ℝ := 16 * (m : ℝ)
  let X_raw : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
  let X := fun i ↦ (PatchingOperator.unitFilter 1 1).patch (X_raw i)
  let y : EuclideanSpace ℝ (Fin 1) := toLp 2 ![-C]
  let a := canonicalSecondLayerWeight m 1
  let W₀ : Fin m → EuclideanSpace ℝ (Fin 1) := fun _ ↦ toLp 2 ![1 / 4]
  let r0 : Fin m := ⟨0, hm_pos⟩
  have hm_cast6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge6
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_cast_pos
  have hsm_ge2 : 2 ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) hm_cast_pos.le]; linarith
  have hsm_le_m : Real.sqrt m ≤ (m : ℝ) := by
    rw [Real.sqrt_le_left hm_cast_pos.le]
    nlinarith [hm_cast6]
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hRaw : RawTrainingDataAssump 1 C X_raw y := by
    refine ⟨one_pos, hC0, ?_, ?_, ?_⟩
    · intro i; fin_cases i; simp [sampleFrobNormSq_def, X_raw]
    · intro i; fin_cases i; simp [y, abs_of_nonneg hC0]
    · intro i₁ i₂ _; fin_cases i₁; fin_cases i₂; rfl
  have ha := isSecondLayerWeight_canonicalSecondLayerWeight m 1
  have hX00 : X 0 0 = toLp 2 ![1] := by ext c; fin_cases c; simp [X, X_raw]
  have hX00_norm : ‖X 0 0‖ = 1 := by rw [hX00, EuclideanSpace.norm_eq]; simp
  have hin : ∀ r : Fin m, ⟪X 0 0, W₀ r⟫ = 1 / 4 := fun r ↦ by
    rw [hX00, PiLp.inner_apply, Fin.sum_univ_one]; simp [W₀]
  have ha_val : ∀ r : Fin m, a r 0 = 1 / Real.sqrt m := fun r ↦ by
    simp [a, canonicalSecondLayerWeight_apply]
  have hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ (1 / 16 : ℝ) := fun r ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [W₀]; norm_num
  have hs2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hfrob : weightsFrobNorm W₀ ≤ 1 * Real.sqrt (2 * m * 1) - Real.sqrt m * (1 / 4) := by
    have hw_sq : ∀ r : Fin m, ‖W₀ r‖ ^ 2 = 1 / 16 := fun r ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp [W₀]; norm_num
    rw [weightsFrobNorm_def]
    simp_rw [hw_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_f : Real.sqrt ((m : ℝ) * (1 / 16)) = Real.sqrt m / 4 := by
      rw [Real.sqrt_mul hm_cast_pos.le,
        show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    have h2m : Real.sqrt (2 * (m : ℝ) * 1) = Real.sqrt 2 * Real.sqrt m := by
      rw [show 2 * (m : ℝ) * 1 = 2 * (m : ℝ) by ring, Real.sqrt_mul zero_le_two]
    rw [hsqrt_f, h2m]
    nlinarith [hs2, hsm_pos]
  have hinner : ∑ r : Fin m, ∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * 1 * 1 * (1 : ℝ) ^ 2 - m * 1 * 1 * (1 / 4 : ℝ) ^ 2 := by
    simp only [Fin.sum_univ_one, hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    nlinarith [hm_cast_pos]
  have hθ : activeProb (ξ : ℝ) S = 7 / 16 := by
    rw [activeProb_def]; dsimp only [ξ, S]; norm_num
  have hdom1 : (1 / (m * 1 : ℝ)) * (activeProb (ξ : ℝ) S - (ξ : ℝ) ^ 2) *
        (∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r0⟫ ^ 2) <
      (1 / (m * 1 * S : ℝ)) * (activeProb (ξ : ℝ) S - (ξ : ℝ)) *
        ∑ r' ∈ Finset.univ.erase r0, ∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r'⟫ ^ 2 := by
    have hcard : ((Finset.univ.erase r0 : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hm_pos, Nat.cast_one]
    simp only [Fin.sum_univ_one, hin, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hθ]
    have hξ_val : (ξ : ℝ) = 1 / 4 := rfl
    have hS_val : (S : ℝ) = 2 := rfl
    rw [hξ_val, hS_val]
    have hdiff : ((1 / (m * 1 * 2 : ℝ)) * (7 / 16 - (1 / 4 : ℝ)) * (((m : ℝ) - 1) * (1 / 4) ^ 2)) -
        ((1 / (m * 1 : ℝ)) * (7 / 16 - (1 / 4 : ℝ) ^ 2) * (1 / 4) ^ 2) =
        ((m : ℝ) - 5) * (3 / (512 * (m : ℝ))) := by
      field_simp [hm_cast_pos.ne']; ring
    have hpos : 0 < ((m : ℝ) - 5) * (3 / (512 * (m : ℝ))) :=
      mul_pos (by linarith [hm_cast6]) (by positivity)
    linarith [hdiff, hpos]
  have hdom2 : (1 / (m * 1 : ℝ)) * (activeProb (ξ : ℝ) S - (ξ : ℝ) ^ 2) *
        (∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r0⟫ ^ 2) <
      (1 / (m * 1 * S : ℝ)) * (activeProb (ξ : ℝ) S - (ξ : ℝ) ^ 2) *
        ∑ r' ∈ Finset.univ.erase r0, ∑ i : Fin 1, ∑ j : Fin 1, ⟪X i j, W₀ r'⟫ ^ 2 := by
    have hcard : ((Finset.univ.erase r0 : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hm_pos, Nat.cast_one]
    simp only [Fin.sum_univ_one, hin, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hθ]
    have hξ_val : (ξ : ℝ) = 1 / 4 := rfl
    have hS_val : (S : ℝ) = 2 := rfl
    rw [hξ_val, hS_val]
    have hdiff : ((1 / (m * 1 * 2 : ℝ)) * (7 / 16 - (1 / 4 : ℝ) ^ 2) *
          (((m : ℝ) - 1) * (1 / 4) ^ 2)) -
        ((1 / (m * 1 : ℝ)) * (7 / 16 - (1 / 4 : ℝ) ^ 2) * (1 / 4) ^ 2) =
        ((m : ℝ) - 3) * (3 / (256 * (m : ℝ))) := by
      field_simp [hm_cast_pos.ne']; ring
    have hpos : 0 < ((m : ℝ) - 3) * (3 / (256 * (m : ℝ))) :=
      mul_pos (by linarith [hm_cast6]) (by positivity)
    linarith [hdiff, hpos]
  have hg_bounds : ∀ M : Fin S → Fin m → ℝ, IsBinaryMask M →
      filterActiveInd M r0 * (C / Real.sqrt m) ≤ ‖aggSurrogateGrad M a X y W₀ r0‖ ∧
      ‖aggSurrogateGrad M a X y W₀ r0‖ ≤ (Real.sqrt m / 4 + C) / Real.sqrt m := by
    intro M hM
    have hsub_nn : ∀ s : Fin S, 0 ≤ subnetOutput (M s) a W₀ (X 0) := fun s ↦ by
      rw [subnetOutput_def]
      refine Finset.sum_nonneg fun r _ ↦ ?_
      rw [Fin.sum_univ_one, ha_val r, hin r, relu_of_nonneg (by norm_num)]
      exact mul_nonneg (mul_nonneg (hM.nonneg s r) (by positivity)) (by norm_num)
    have hsub_ub : ∀ s : Fin S, subnetOutput (M s) a W₀ (X 0) ≤ Real.sqrt m / 4 := fun s ↦ by
      rw [subnetOutput_def]
      calc
        ∑ r : Fin m, ∑ j : Fin 1, M s r * a r j * relu ⟪X 0 j, W₀ r⟫
          = ∑ r : Fin m, M s r * ((1 / Real.sqrt m) * (1 / 4)) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Fin.sum_univ_one, ha_val r, hin r, relu_of_nonneg (by norm_num)]; ring
        _ ≤ ∑ _r : Fin m, 1 * ((1 / Real.sqrt m) * (1 / 4)) :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hM.le_one s r) (by positivity)
        _ = (m : ℝ) / Real.sqrt m / 4 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = Real.sqrt m / 4 := by
              congr 1
              rw [div_eq_iff hsm_pos.ne', Real.mul_self_sqrt hm_cast_pos.le]
    have hscal : aggSurrogateGrad M a X y W₀ r0 =
        ((filterActiveInd M r0 / filterNormalizer M r0) *
          ∑ s : Fin S, M s r0 * ((subnetOutput (M s) a W₀ (X 0) + C) / Real.sqrt m)) • X 0 0 := by
      rw [aggSurrogateGrad_def, mul_smul, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [subnetGrad_def, Fin.sum_univ_one, Fin.sum_univ_one, ha_val r0,
        actInd_of_nonneg (by linarith [hin r0]), show y 0 = -C by simp [y], sub_neg_eq_add,
        mul_one, smul_smul]
      congr 1; ring
    have hcoeff_nn : 0 ≤ (filterActiveInd M r0 / filterNormalizer M r0) *
        ∑ s : Fin S, M s r0 * ((subnetOutput (M s) a W₀ (X 0) + C) / Real.sqrt m) :=
      mul_nonneg (div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r0)
        (filterNormalizer_pos M r0).le)
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hM.nonneg s r0) (by
          have := hsub_nn s; positivity))
    have hnorm_eq : ‖aggSurrogateGrad M a X y W₀ r0‖ =
        (filterActiveInd M r0 / filterNormalizer M r0) *
          ∑ s : Fin S, M s r0 * ((subnetOutput (M s) a W₀ (X 0) + C) / Real.sqrt m) := by
      rw [hscal, norm_smul, Real.norm_of_nonneg hcoeff_nn, hX00_norm, mul_one]
    rw [hnorm_eq]
    have hfn_pos : 0 ≤ filterActiveInd M r0 / filterNormalizer M r0 :=
      div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r0) (filterNormalizer_pos M r0).le
    have hlb : filterActiveInd M r0 * (C / Real.sqrt m) ≤
        (filterActiveInd M r0 / filterNormalizer M r0) *
          ∑ s : Fin S, M s r0 * ((subnetOutput (M s) a W₀ (X 0) + C) / Real.sqrt m) := by
      calc
        filterActiveInd M r0 * (C / Real.sqrt m)
          = (filterActiveInd M r0 / filterNormalizer M r0 * filterCount M r0) * (C / Real.sqrt m) :=
              by rw [filterActiveInd_div_filterNormalizer_mul_filterCount hM r0]
        _ = (filterActiveInd M r0 / filterNormalizer M r0) *
              ∑ s : Fin S, M s r0 * (C / Real.sqrt m) := by
              rw [filterCount_def, mul_assoc, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [hsub_nn s])
                hsm_pos.le) (hM.nonneg s r0)) hfn_pos
    have hub : (filterActiveInd M r0 / filterNormalizer M r0) *
          ∑ s : Fin S, M s r0 * ((subnetOutput (M s) a W₀ (X 0) + C) / Real.sqrt m) ≤
        (Real.sqrt m / 4 + C) / Real.sqrt m := by
      calc
        (filterActiveInd M r0 / filterNormalizer M r0) *
            ∑ s : Fin S, M s r0 * ((subnetOutput (M s) a W₀ (X 0) + C) / Real.sqrt m)
          ≤ (filterActiveInd M r0 / filterNormalizer M r0) *
              ∑ s : Fin S, M s r0 * ((Real.sqrt m / 4 + C) / Real.sqrt m) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [hsub_ub s])
                  hsm_pos.le) (hM.nonneg s r0)) hfn_pos
        _ = (filterActiveInd M r0 / filterNormalizer M r0 * filterCount M r0) *
              ((Real.sqrt m / 4 + C) / Real.sqrt m) := by
              rw [filterCount_def, ← Finset.sum_mul, ← mul_assoc]
        _ = filterActiveInd M r0 * ((Real.sqrt m / 4 + C) / Real.sqrt m) := by
              rw [filterActiveInd_div_filterNormalizer_mul_filterCount hM r0]
        _ ≤ 1 * ((Real.sqrt m / 4 + C) / Real.sqrt m) :=
              mul_le_mul_of_nonneg_right (filterActiveInd_le_one M r0) (by positivity)
        _ = (Real.sqrt m / 4 + C) / Real.sqrt m := one_mul _
    exact ⟨hlb, hub⟩
  set μ := stepMaskMeasure S m ξ
  have hm_g : Measurable (fun M : Fin S → Fin m → ℝ ↦ ‖aggSurrogateGrad M a X y W₀ r0‖) := by
    have hm_vec : Measurable (fun M : Fin S → Fin m → ℝ ↦ aggSurrogateGrad M a X y W₀ r0) := by
      simp only [aggSurrogateGrad_def, subnetGrad_def, subnetOutput_def]
      refine ((measurable_filterActiveInd r0).div (measurable_filterNormalizer r0)).smul
        (Finset.measurable_sum Finset.univ fun s _ ↦ ?_)
      refine (measurable_maskEntry s r0).smul
        (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      have hm_sub : Measurable (fun M : Fin S → Fin m → ℝ ↦
          (∑ r' : Fin m, ∑ j' : Fin 1, M s r' * a r' j' * relu ⟪X i j', W₀ r'⟫ - y i) *
            a r0 j * actInd (X i j) (W₀ r0)) :=
        (((Finset.measurable_sum Finset.univ fun r' _ ↦ Finset.measurable_sum Finset.univ fun j' _ ↦
          ((measurable_maskEntry s r').mul_const _).mul_const _).sub_const
            _).mul_const _).mul_const _
      exact hm_sub.smul_const (X i j)
    exact continuous_norm.measurable.comp hm_vec
  have hint_g : Integrable (fun M : Fin S → Fin m → ℝ ↦ ‖aggSurrogateGrad M a X y W₀ r0‖) μ := by
    refine Integrable.of_bound hm_g.aestronglyMeasurable ((Real.sqrt m / 4 + C) / Real.sqrt m) ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hg_bounds M hM).2
  have hint_g2 :
      Integrable (fun M : Fin S → Fin m → ℝ ↦ ‖aggSurrogateGrad M a X y W₀ r0‖ ^ 2) μ := by
    refine Integrable.of_bound (hm_g.pow_const 2).aestronglyMeasurable
      (((Real.sqrt m / 4 + C) / Real.sqrt m) ^ 2) ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg_bounds M hM).2 2
  have hint_ind : Integrable (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r0) μ := by
    refine Integrable.of_bound (measurable_filterActiveInd r0).aestronglyMeasurable 1 ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [Real.norm_of_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r0)]
    exact filterActiveInd_le_one M r0
  have hE1_lb : 7 * Real.sqrt m ≤ ∫ M, ‖aggSurrogateGrad M a X y W₀ r0‖ ∂μ := by
    have hae_lb : (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r0 * (C / Real.sqrt m)) ≤ᵐ[μ]
        fun M ↦ ‖aggSurrogateGrad M a X y W₀ r0‖ := by
      filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
      exact (hg_bounds M hM).1
    have hmono := integral_mono_ae (hint_ind.mul_const _) hint_g hae_lb
    rw [integral_mul_const, integral_filterActiveInd, hθ] at hmono
    have hval : (7 / 16 : ℝ) * (C / Real.sqrt m) = 7 * Real.sqrt m := by
      dsimp only [C]
      rw [show 16 * (m : ℝ) / Real.sqrt m = 16 * Real.sqrt m by
        rw [div_eq_iff hsm_pos.ne', mul_assoc, Real.mul_self_sqrt hm_cast_pos.le]]
      ring
    linarith [hmono, hval]
  have hE2_lb : 112 * (m : ℝ) ≤ ∫ M, ‖aggSurrogateGrad M a X y W₀ r0‖ ^ 2 ∂μ := by
    have hae_lb : (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r0 * (C ^ 2 / m)) ≤ᵐ[μ]
        fun M ↦ ‖aggSurrogateGrad M a X y W₀ r0‖ ^ 2 := by
      filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
      have h1 := pow_le_pow_left₀
        (mul_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r0) (by positivity))
        (hg_bounds M hM).1 2
      have hfi_sq : (filterActiveInd M r0) ^ 2 = filterActiveInd M r0 := by
        rcases filterActiveInd_eq_zero_or_one hM r0 with h | h <;> simp [h]
      calc
        filterActiveInd M r0 * (C ^ 2 / m)
          = (filterActiveInd M r0) ^ 2 * (C / Real.sqrt m) ^ 2 := by
              rw [hfi_sq, div_pow, Real.sq_sqrt hm_cast_pos.le]
        _ = (filterActiveInd M r0 * (C / Real.sqrt m)) ^ 2 := by ring
        _ ≤ ‖aggSurrogateGrad M a X y W₀ r0‖ ^ 2 := h1
    have hmono := integral_mono_ae (hint_ind.mul_const _) hint_g2 hae_lb
    rw [integral_mul_const, integral_filterActiveInd, hθ] at hmono
    have hval : (7 / 16 : ℝ) * (C ^ 2 / m) = 112 * (m : ℝ) := by
      dsimp only [C]; field_simp [hm_cast_pos.ne']; ring
    linarith [hmono, hval]
  have hres : ‖predVec (ξ : ℝ) a X W₀ - y‖ = Real.sqrt m / 16 + 16 * (m : ℝ) := by
    have hp : predVec (ξ : ℝ) a X W₀ 0 = Real.sqrt m / 16 := by
      rw [predVec_apply, scaledCnnOutput_def, cnnOutput_def]
      have hsum : ∑ r : Fin m, ∑ j : Fin 1, a r j * relu ⟪X 0 j, W₀ r⟫ = Real.sqrt m / 4 := by
        have ht : ∀ r : Fin m, ∑ j : Fin 1, a r j * relu ⟪X 0 j, W₀ r⟫ =
            (1 / Real.sqrt m) * (1 / 4) := fun r ↦ by
          rw [Fin.sum_univ_one, ha_val r, hin r, relu_of_nonneg (by norm_num)]
        simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (m : ℝ) * (1 / Real.sqrt m * (1 / 4)) = ((m : ℝ) / Real.sqrt m) / 4 by ring,
          show (m : ℝ) / Real.sqrt m = Real.sqrt m by
            rw [div_eq_iff hsm_pos.ne', Real.mul_self_sqrt hm_cast_pos.le]]
      rw [hsum]; dsimp only [ξ]; ring
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, hp,
      show y 0 = -C by simp [y], Real.norm_eq_abs, sq_abs, sub_neg_eq_add,
      Real.sqrt_sq (by dsimp only [C]; positivity)]
  have hres_le : ‖predVec (ξ : ℝ) a X W₀ - y‖ ≤ 17 * (m : ℝ) := by
    rw [hres]; linarith [hsm_le_m]
  have hres_nn : 0 ≤ ‖predVec (ξ : ℝ) a X W₀ - y‖ := norm_nonneg _
  refine ⟨hRaw, ha, hrow, hfrob, hinner, hdom1, hdom2, ?_, ?_, ?_, ?_⟩
  · rw [hθ, hres, Nat.cast_ofNat]
    have hsq1 : Real.sqrt ((7 / 16 - (1 / 4 : ℝ) ^ 2) / (m * 2)) ≤ 1 := by
      rw [Real.sqrt_le_one]; apply div_le_one_of_le₀ <;> linarith [hm_cast6]
    have hdiv_m : Real.sqrt (1 / (m : ℝ)) = 1 / Real.sqrt m := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hm_div : (m : ℝ) / Real.sqrt m = Real.sqrt m := by
      rw [div_eq_iff hsm_pos.ne', Real.mul_self_sqrt hm_cast_pos.le]
    have hprod1 : (7 / 16 : ℝ) ^ 2 * (1 / Real.sqrt m) * (Real.sqrt m / 16 + 16 * (m : ℝ)) =
        49 / 4096 + (49 / 16) * Real.sqrt m := by
      calc
        (7 / 16 : ℝ) ^ 2 * (1 / Real.sqrt m) * (Real.sqrt m / 16 + 16 * (m : ℝ))
          = (49 / 4096 : ℝ) * (Real.sqrt m / Real.sqrt m) +
              (49 / 16) * ((m : ℝ) / Real.sqrt m) := by ring
        _ = 49 / 4096 + (49 / 16) * Real.sqrt m := by
              rw [div_self hsm_pos.ne', hm_div]; ring
    rw [hdiv_m, hprod1]
    linarith [hE1_lb, hsq1, hsm_ge2]
  · rw [hθ, Nat.cast_ofNat]
    have hterm1 : 16 * (7 / 16 : ℝ) * 1 ^ 2 * 1 ^ 2 * (7 / 16 - (1 / 4) ^ 2) / (m * 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [hm_cast6]
    have hres_sq : ‖predVec (ξ : ℝ) a X W₀ - y‖ ^ 2 ≤ (17 * (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hres_nn hres_le 2
    have hterm2 : 2 * (7 / 16 : ℝ) ^ 3 * (1 / (m : ℝ)) * ‖predVec (ξ : ℝ) a X W₀ - y‖ ^ 2 ≤
        49 * (m : ℝ) := by
      calc
        2 * (7 / 16 : ℝ) ^ 3 * (1 / (m : ℝ)) * ‖predVec (ξ : ℝ) a X W₀ - y‖ ^ 2
          ≤ 2 * (7 / 16 : ℝ) ^ 3 * (1 / (m : ℝ)) * (17 * (m : ℝ)) ^ 2 := by gcongr
        _ = (343 * 289 / 2048 : ℝ) * (m : ℝ) := by field_simp [hm_cast_pos.ne']; ring
        _ ≤ 49 * (m : ℝ) := by nlinarith [hm_cast_pos]
    linarith [hE2_lb, hterm1, hterm2, hm_cast6]
  · intro k hk
    rw [hθ, hres, Nat.cast_ofNat]
    have hpow : (7 / 16 : ℝ) ^ k ≤ 49 / 256 := by
      calc (7 / 16 : ℝ) ^ k ≤ (7 / 16 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 49 / 256 := by norm_num
    have hsq : Real.sqrt (7 / 16 * (8 * 1 * 1 ^ 2 * (7 / 16 - (1 / 4 : ℝ) ^ 2) / 2)) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hdiv_m : Real.sqrt (1 / (m : ℝ)) = 1 / Real.sqrt m := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hm_div : (m : ℝ) / Real.sqrt m = Real.sqrt m := by
      rw [div_eq_iff hsm_pos.ne', Real.mul_self_sqrt hm_cast_pos.le]
    rw [hdiv_m]
    have h1 : (1 / Real.sqrt m) *
        (Real.sqrt (7 / 16 * (8 * 1 * 1 ^ 2 * (7 / 16 - (1 / 4 : ℝ) ^ 2) / 2)) +
          (7 / 16 : ℝ) ^ k * (Real.sqrt m / 16 + 16 * (m : ℝ))) ≤
        1 + (49 / 256) * (1 / 16 + 16 * Real.sqrt m) := by
      have hterm_a : (1 / Real.sqrt m) *
          Real.sqrt (7 / 16 * (8 * 1 * 1 ^ 2 * (7 / 16 - (1 / 4 : ℝ) ^ 2) / 2)) ≤ 1 := by
        calc _ ≤ (1 / 2) * 2 := mul_le_mul (div_le_div_of_nonneg_left zero_le_one
                (by norm_num) hsm_ge2) hsq (Real.sqrt_nonneg _) (by positivity)
          _ = 1 := by norm_num
      have hterm_b : (1 / Real.sqrt m) * ((7 / 16 : ℝ) ^ k * (Real.sqrt m / 16 + 16 * (m : ℝ))) ≤
          (49 / 256) * (1 / 16 + 16 * Real.sqrt m) := by
        have heq : (1 / Real.sqrt m) * ((7 / 16 : ℝ) ^ k * (Real.sqrt m / 16 + 16 * (m : ℝ))) =
            (7 / 16 : ℝ) ^ k * (1 / 16 + 16 * Real.sqrt m) := by
          calc
            (1 / Real.sqrt m) * ((7 / 16 : ℝ) ^ k * (Real.sqrt m / 16 + 16 * (m : ℝ)))
              = (7 / 16 : ℝ) ^ k * ((Real.sqrt m / Real.sqrt m) / 16 +
                  16 * ((m : ℝ) / Real.sqrt m)) := by ring
            _ = (7 / 16 : ℝ) ^ k * (1 / 16 + 16 * Real.sqrt m) := by
                  rw [div_self hsm_pos.ne', hm_div]
        rw [heq]
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
      rw [mul_add]
      exact add_le_add hterm_a hterm_b
    linarith [hE1_lb, h1, hsm_ge2]
  · intro k hk
    rw [hθ, Nat.cast_ofNat]
    have hpow : (7 / 16 : ℝ) ^ k ≤ 343 / 4096 := by
      calc (7 / 16 : ℝ) ^ k ≤ (7 / 16 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 343 / 4096 := by norm_num
    have hres_sq : ‖predVec (ξ : ℝ) a X W₀ - y‖ ^ 2 ≤ (17 * (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hres_nn hres_le 2
    have h1 : 2 * (1 / (m : ℝ)) * (8 * 1 * 1 ^ 2 * (7 / 16 - (1 / 4 : ℝ) ^ 2) / 2 +
          (7 / 16 : ℝ) ^ k * ‖predVec (ξ : ℝ) a X W₀ - y‖ ^ 2) ≤
        1 + 49 * (m : ℝ) := by
      have ha_t : 2 * (1 / (m : ℝ)) * (8 * 1 * 1 ^ 2 * (7 / 16 - (1 / 4 : ℝ) ^ 2) / 2) ≤ 1 := by
        rw [show 2 * (1 / (m : ℝ)) * (8 * 1 * 1 ^ 2 * (7 / 16 - (1 / 4 : ℝ) ^ 2) / 2) =
            3 / (m : ℝ) by ring, div_le_one hm_cast_pos]
        linarith [hm_cast6]
      have hb_t : 2 * (1 / (m : ℝ)) * ((7 / 16 : ℝ) ^ k * ‖predVec (ξ : ℝ) a X W₀ - y‖ ^ 2) ≤
          49 * (m : ℝ) := by
        calc
          2 * (1 / (m : ℝ)) * ((7 / 16 : ℝ) ^ k * ‖predVec (ξ : ℝ) a X W₀ - y‖ ^ 2)
            ≤ 2 * (1 / (m : ℝ)) * ((343 / 4096) * (17 * (m : ℝ)) ^ 2) := by gcongr
          _ = (343 * 289 / 2048 : ℝ) * (m : ℝ) := by field_simp [hm_cast_pos.ne']; ring
          _ ≤ 49 * (m : ℝ) := by nlinarith [hm_cast_pos]
      linarith [ha_t, hb_t]
    linarith [hE2_lb, h1, hm_cast6]

end

end Papers.arxiv_2210_16105
