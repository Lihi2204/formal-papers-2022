module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.LocalOptimization

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint Continuity, Measurability, and Integrability of Gradient-Descent DNN Estimators

Joint parameter/data continuity of gradients and finite-horizon gradient descent trajectories,
joint continuity and Borel measurability of `dnnEstimator` and `interactionEstimator`, and joint
product-space integrability of their squared `L_2` estimation errors under standard Lean axioms
for Kohler and Krzyżak (`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `continuous_gradient_of_contDiff`, `continuous_gdIter_uncurry`
* `contDiff_regEmpRisk_uncurry`, `contDiff_interactionRegEmpRisk_uncurry`
* `continuous_gdIter_regEmpRisk_uncurry`, `continuous_gdIter_interactionRegEmpRisk_uncurry`
* `continuous_dnnEstimator_uncurry`, `measurable_dnnEstimator_uncurry`,
  `integrable_dnnEstimator_l2_error`
* `continuous_interactionEstimator_uncurry`, `measurable_interactionEstimator_uncurry`,
  `integrable_interactionEstimator_l2_error`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{se2eq6}`–`\label{se2eq7}` (lines 544–561), `\label{se3sub3}` (lines 850–866):
    joint continuity, measurability, and Fubini integrability of the random-initialization
    gradient-descent DNN estimators.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

/-! ### 1. Joint Continuity of Gradients and Gradient Descent Trajectories -/

section JointContinuity

/-- Joint continuity of `q ↦ gradient (fun w ↦ F (q.1, w)) q.2` for any jointly `C^1` scalar
function `F : P × E → ℝ`. -/
theorem continuous_gradient_of_contDiff {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : P × E → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun q : P × E ↦ gradient (fun w ↦ F (q.1, w)) q.2) := by
  have hgrad_eq : (fun q : P × E ↦ gradient (fun w ↦ F (q.1, w)) q.2) =
      fun q ↦ (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ F q).comp ((0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E))) := by
    ext1 ⟨p, w⟩
    have h1 : HasFDerivAt F (fderiv ℝ F (p, w)) (p, w) :=
      (hF.differentiable one_ne_zero (p, w)).hasFDerivAt
    have h2 : HasFDerivAt (fun u : E ↦ (p, u))
        ((0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)) w :=
      (hasFDerivAt_const p w).prodMk (hasFDerivAt_id w)
    have hfderiv : fderiv ℝ (fun u ↦ F (p, u)) w =
        (fderiv ℝ F (p, w)).comp ((0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)) :=
      (h1.comp w h2).fderiv
    rw [gradient, hfderiv]
  rw [hgrad_eq]
  have hcont_fderiv : Continuous (fun q : P × E ↦ fderiv ℝ F q) :=
    hF.continuous_fderiv one_ne_zero
  have hcont_comp : Continuous (fun L : (P × E) →L[ℝ] ℝ ↦
      L.comp ((0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E))) :=
    ((ContinuousLinearMap.compL ℝ E (P × E) ℝ).flip
      ((0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E))).continuous
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hcont_comp.comp hcont_fderiv)

/-- Joint continuity of `q ↦ gdIter (F q.1) lam q.2 t` in parameter/initial-weight pairs `(p, w0)`
whenever the gradient map `(p, w) ↦ gradient (F p) w` is jointly continuous. -/
theorem continuous_gdIter_uncurry {P ι : Type*} [TopologicalSpace P] [Fintype ι]
    {F : P → EuclideanSpace ℝ ι → ℝ}
    (hgrad : Continuous (fun q : P × EuclideanSpace ℝ ι ↦ gradient (F q.1) q.2))
    (lam : ℝ) (t : ℕ) :
    Continuous (fun q : P × EuclideanSpace ℝ ι ↦ gdIter (F q.1) lam q.2 t) := by
  induction t with
  | zero => simpa only [gdIter_zero] using continuous_snd
  | succ t ih =>
    simp only [gdIter_succ, gdStep_def]
    exact ih.sub ((continuous_const (y := lam)).smul (hgrad.comp (continuous_fst.prodMk ih)))

private abbrev DataParam (n d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin n)

private def evalDataX {n d : ℕ} (q : DataParam n d) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun j ↦ q.1 (i, j)

private def evalDataY {n d : ℕ} (q : DataParam n d) (i : Fin n) : ℝ :=
  q.2 i

private def packDataParam {n d : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    DataParam n d :=
  (toLp 2 (fun ij : Fin n × Fin d ↦ (z ij.1).1 ij.2), toLp 2 (fun i : Fin n ↦ (z i).2))

private lemma continuous_packDataParam {n d : ℕ} :
    Continuous (packDataParam (n := n) (d := d)) := by
  refine Continuous.prodMk ?_ ?_
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin d ↦ ℝ)).comp (continuous_pi fun ij ↦ ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) ij.2).continuous.comp
      (continuous_fst.comp (continuous_apply ij.1))
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    exact continuous_snd.comp (continuous_apply i)

private lemma evalDataX_packDataParam {n d : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    evalDataX (packDataParam z) = fun i ↦ (z i).1 := by
  ext i j; rfl

private lemma evalDataY_packDataParam {n d : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    evalDataY (packDataParam z) = fun i ↦ (z i).2 := by
  ext i; rfl

end JointContinuity

/-! ### 2. Smoothness and Joint Continuity for `regEmpRisk` and `dnnEstimator` -/

section ParallelEstimator

private lemma contDiff_pi_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ι) : ContDiff ℝ 1 (fun x : ι → E ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i).contDiff

/-- Joint `C^1` smoothness of `((X, Y), w) ↦ regEmpRisk σ c3 X Y w` whenever `ContDiff ℝ 1 σ`. -/
theorem contDiff_regEmpRisk_uncurry {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {K d r L n : ℕ}
    (c3 : ℝ) :
    ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        ParallelDNNWeights K d r L ↦ regEmpRisk σ c3 q.1.1 q.1.2 q.2) := by
  have hemp : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        ParallelDNNWeights K d r L ↦
      if n = 0 then (0 : ℝ)
      else (n : ℝ)⁻¹ * ∑ i : Fin n, (q.1.2 i - parallelDNN σ q.2 (q.1.1 i)) ^ 2) := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact contDiff_const
    · simp only [hn, ↓reduceIte]
      refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
      have hX_i : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
          ParallelDNNWeights K d r L ↦ q.1.1 i) :=
        (contDiff_pi_apply i).comp (contDiff_fst.comp contDiff_fst)
      have hY_i : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
          ParallelDNNWeights K d r L ↦ q.1.2 i) :=
        (contDiff_pi_apply i).comp (contDiff_snd.comp contDiff_fst)
      have hf : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
          ParallelDNNWeights K d r L ↦ parallelDNN σ q.2 (q.1.1 i)) :=
        (contDiff_parallelDNN_uncurry hσ).comp (contDiff_snd.prodMk hX_i)
      exact (hY_i.sub hf).pow 2
  have hpen : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        ParallelDNNWeights K d r L ↦
      c3 * ∑ k : Fin K, (q.2 (.outer k)) ^ 2) := by
    refine contDiff_const.mul (ContDiff.sum fun k _ ↦ ?_)
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := ParallelDNNIdx K d r L)
      (.outer k)).contDiff).comp contDiff_snd).pow 2
  simpa only [← regEmpRisk_def] using hemp.add hpen

/-- Joint continuity of `(z, w0) ↦ gdIter (regEmpRisk σ c3 X_z Y_z) lam w0 t`. -/
theorem continuous_gdIter_regEmpRisk_uncurry {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d r L n : ℕ} (c3 lam : ℝ) (t : ℕ) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × ParallelDNNWeights K d r L ↦
      gdIter (regEmpRisk σ c3 (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)) lam p.2 t) := by
  have hF : ContDiff ℝ 1 (fun q : DataParam n d × ParallelDNNWeights K d r L ↦
      regEmpRisk σ c3 (evalDataX q.1) (evalDataY q.1) q.2) := by
    have hemp : ContDiff ℝ 1 (fun q : DataParam n d × ParallelDNNWeights K d r L ↦
        if n = 0 then (0 : ℝ)
        else (n : ℝ)⁻¹ * ∑ i : Fin n,
          (evalDataY q.1 i - parallelDNN σ q.2 (evalDataX q.1 i)) ^ 2) := by
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; exact contDiff_const
      · simp only [hn, ↓reduceIte]
        refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
        have hX_i : ContDiff ℝ 1 (fun q : DataParam n d × ParallelDNNWeights K d r L ↦
            evalDataX q.1 i) :=
          (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.contDiff.comp
              (contDiff_pi.mpr fun j ↦
                ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin d) (i, j)).contDiff).comp
                  (contDiff_fst.comp contDiff_fst))
        have hY_i : ContDiff ℝ 1 (fun q : DataParam n d × ParallelDNNWeights K d r L ↦
            evalDataY q.1 i) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff).comp
            (contDiff_snd.comp contDiff_fst)
        have hf : ContDiff ℝ 1 (fun q : DataParam n d × ParallelDNNWeights K d r L ↦
            parallelDNN σ q.2 (evalDataX q.1 i)) :=
          (contDiff_parallelDNN_uncurry hσ).comp (contDiff_snd.prodMk hX_i)
        exact (hY_i.sub hf).pow 2
    have hpen : ContDiff ℝ 1 (fun q : DataParam n d × ParallelDNNWeights K d r L ↦
        c3 * ∑ k : Fin K, (q.2 (.outer k)) ^ 2) := by
      refine contDiff_const.mul (ContDiff.sum fun k _ ↦ ?_)
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := ParallelDNNIdx K d r L)
        (.outer k)).contDiff).comp contDiff_snd).pow 2
    simpa only [← regEmpRisk_def] using hemp.add hpen
  have hgrad := continuous_gradient_of_contDiff hF
  have hiter := continuous_gdIter_uncurry
    (F := fun q : DataParam n d ↦ regEmpRisk σ c3 (evalDataX q) (evalDataY q)) hgrad lam t
  have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × ParallelDNNWeights K d r L ↦
        gdIter (regEmpRisk σ c3 (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)) lam p.2 t) =
      (fun q : DataParam n d × ParallelDNNWeights K d r L ↦
        gdIter (regEmpRisk σ c3 (evalDataX q.1) (evalDataY q.1)) lam q.2 t) ∘
        fun p ↦ (packDataParam p.1, p.2) := by
    ext1 p
    simp only [Function.comp_apply, evalDataX_packDataParam, evalDataY_packDataParam]
  rw [heq]
  exact hiter.comp ((continuous_packDataParam.comp continuous_fst).prodMk continuous_snd)

/-- Joint continuity of `(z, w0, x) ↦ dnnEstimator σ c3 c4 t lam (X_z) (Y_z) w0 x`. -/
theorem continuous_dnnEstimator_uncurry {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ) :
    Continuous (fun q : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        ParallelDNNWeights K d r L) × EuclideanSpace ℝ (Fin d) ↦
      dnnEstimator σ c3 c4 t lam (fun i ↦ (q.1.1 i).1) (fun i ↦ (q.1.1 i).2) q.1.2 q.2) := by
  have hiter : Continuous (fun q : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        ParallelDNNWeights K d r L) × EuclideanSpace ℝ (Fin d) ↦
      gdIter (regEmpRisk σ c3 (fun i ↦ (q.1.1 i).1) (fun i ↦ (q.1.1 i).2)) lam q.1.2 t) :=
    (continuous_gdIter_regEmpRisk_uncurry hσ c3 lam t).comp continuous_fst
  exact (continuous_truncBeta _).comp
    ((contDiff_parallelDNN_uncurry hσ).continuous.comp (hiter.prodMk continuous_snd))

/-- Joint Borel measurability of `(w0, z, x) ↦ dnnEstimator σ c3 c4 t lam (X_z) (Y_z) w0 x`. -/
theorem measurable_dnnEstimator_uncurry {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ) :
    Measurable (fun q : (ParallelDNNWeights K d r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) ↦
      dnnEstimator σ c3 c4 t lam (fun i ↦ (q.1.2 i).1) (fun i ↦ (q.1.2 i).2) q.1.1 q.2) := by
  have hcont := (continuous_dnnEstimator_uncurry hσ (K := K) (d := d) (r := r) (L := L)
    (n := n) c3 c4 t lam).comp
    (((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)).prodMk
      continuous_snd)
  exact hcont.measurable

/-- Joint integrability of the `L_2` estimation error of `dnnEstimator` on `(μW.prod μn)` for
any probability measures `μW` on weights, `P` on `ℝ^d × ℝ`, and bounded measurable regression
function `m`. -/
theorem integrable_dnnEstimator_l2_error {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (μW : Measure (ParallelDNNWeights K d r L)) [IsProbabilityMeasure μW]
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∃ M_m : ℝ, ∀ x, |m x| ≤ M_m) :
    let μn := Measure.pi fun _ : Fin n ↦ P
    Integrable (fun p : ParallelDNNWeights K d r L × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        (dnnEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x -
          m x) ^ 2 ∂(P.map Prod.fst)) (μW.prod μn) := by
  intro μn
  obtain ⟨M_m, hM_m⟩ := hm_bdd
  have hm_est : Measurable (fun q : (ParallelDNNWeights K d r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) ↦
      (dnnEstimator σ c3 c4 t lam (fun i ↦ (q.1.2 i).1) (fun i ↦ (q.1.2 i).2) q.1.1 q.2 -
        m q.2) ^ 2) :=
    ((measurable_dnnEstimator_uncurry hσ c3 c4 t lam).sub (hm_meas.comp measurable_snd)).pow_const 2
  have hmeas : Measurable (fun p : ParallelDNNWeights K d r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        (dnnEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x -
          m x) ^ 2 ∂(P.map Prod.fst)) :=
    hm_est.stronglyMeasurable.integral_prod_right'.measurable
  let B : ℝ := |c4 * Real.log n| + max M_m 0
  have hP_x : IsProbabilityMeasure (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  refine Integrable.of_bound hmeas.aestronglyMeasurable (B ^ 2) (ae_of_all _ fun p ↦ ?_)
  have hpt : ∀ x, |(dnnEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x -
      m x) ^ 2| ≤ B ^ 2 := fun x ↦ by
    have h1 : |dnnEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x| ≤
        |c4 * Real.log n| := by
      rcases le_total 0 (c4 * Real.log n) with hc | hc
      · exact (abs_truncBeta_le hc _).trans (le_abs_self _)
      · change |truncBeta (c4 * Real.log n) _| ≤ |c4 * Real.log n|
        rw [truncBeta_of_nonpos hc, abs_neg]
    have hdiff : |dnnEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x -
        m x| ≤ B :=
      (abs_sub _ _).trans (add_le_add h1 ((hM_m x).trans (le_max_left _ _)))
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdiff
  have hint_x : Integrable (fun x ↦
      (dnnEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2)
      (P.map Prod.fst) :=
    Integrable.of_bound (hm_est.comp measurable_prodMk_left).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hpt x))
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hint_x.norm (integrable_const (B ^ 2)) fun x ↦ ?_).trans_eq ?_
  · exact (Real.norm_eq_abs _).trans_le (hpt x)
  · rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

end ParallelEstimator

/-! ### 3. Smoothness and Joint Continuity for `interactionRegEmpRisk` and `interactionEstimator`
-/

section InteractionEstimator

/-- Joint `C^1` smoothness of `((X, Y), w) ↦ interactionRegEmpRisk σ c3 X Y w` whenever
`ContDiff ℝ 1 σ`. -/
theorem contDiff_interactionRegEmpRisk_uncurry {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d dStar r L n : ℕ} (c3 : ℝ) :
    ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        InteractionDNNWeights K d dStar r L ↦
      interactionRegEmpRisk σ c3 q.1.1 q.1.2 q.2) := by
  have hemp : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        InteractionDNNWeights K d dStar r L ↦
      if n = 0 then (0 : ℝ)
      else (n : ℝ)⁻¹ * ∑ i : Fin n, (q.1.2 i - interactionDNN σ q.2 (q.1.1 i)) ^ 2) := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact contDiff_const
    · simp only [hn, ↓reduceIte]
      refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
      have hX_i : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
          InteractionDNNWeights K d dStar r L ↦ q.1.1 i) :=
        (contDiff_pi_apply i).comp (contDiff_fst.comp contDiff_fst)
      have hY_i : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
          InteractionDNNWeights K d dStar r L ↦ q.1.2 i) :=
        (contDiff_pi_apply i).comp (contDiff_snd.comp contDiff_fst)
      have hf : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
          InteractionDNNWeights K d dStar r L ↦ interactionDNN σ q.2 (q.1.1 i)) :=
        (contDiff_interactionDNN_uncurry hσ).comp (contDiff_snd.prodMk hX_i)
      exact (hY_i.sub hf).pow 2
  have hpen : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        InteractionDNNWeights K d dStar r L ↦
      c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ k : Fin K, (interactionSlice I q.2 (.outer k)) ^ 2) := by
    refine contDiff_const.mul (ContDiff.sum fun I _ ↦ ContDiff.sum fun k _ ↦ ?_)
    have hslice : ContDiff ℝ 1 (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ×
        InteractionDNNWeights K d dStar r L ↦ interactionSlice I q.2) :=
      ((interactionSlice (K := K) (d := d) (dStar := dStar) (r := r) (L := L)
        I).contDiff).comp contDiff_snd
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := ParallelDNNIdx K dStar r L)
      (.outer k)).contDiff).comp hslice).pow 2
  simpa only [← interactionRegEmpRisk_def] using hemp.add hpen

/-- Joint continuity of `(z, w0) ↦ gdIter (interactionRegEmpRisk σ c3 X_z Y_z) lam w0 t`. -/
theorem continuous_gdIter_interactionRegEmpRisk_uncurry {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d dStar r L n : ℕ} (c3 lam : ℝ) (t : ℕ) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        InteractionDNNWeights K d dStar r L ↦
      gdIter (interactionRegEmpRisk σ c3 (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)) lam p.2 t) := by
  have hF : ContDiff ℝ 1 (fun q : DataParam n d × InteractionDNNWeights K d dStar r L ↦
      interactionRegEmpRisk σ c3 (evalDataX q.1) (evalDataY q.1) q.2) := by
    have hemp : ContDiff ℝ 1 (fun q : DataParam n d × InteractionDNNWeights K d dStar r L ↦
        if n = 0 then (0 : ℝ)
        else (n : ℝ)⁻¹ * ∑ i : Fin n,
          (evalDataY q.1 i - interactionDNN σ q.2 (evalDataX q.1 i)) ^ 2) := by
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; exact contDiff_const
      · simp only [hn, ↓reduceIte]
        refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
        have hX_i : ContDiff ℝ 1 (fun q : DataParam n d × InteractionDNNWeights K d dStar r L ↦
            evalDataX q.1 i) :=
          (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.contDiff.comp
              (contDiff_pi.mpr fun j ↦
                ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin d) (i, j)).contDiff).comp
                  (contDiff_fst.comp contDiff_fst))
        have hY_i : ContDiff ℝ 1 (fun q : DataParam n d × InteractionDNNWeights K d dStar r L ↦
            evalDataY q.1 i) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff).comp
            (contDiff_snd.comp contDiff_fst)
        have hf : ContDiff ℝ 1 (fun q : DataParam n d × InteractionDNNWeights K d dStar r L ↦
            interactionDNN σ q.2 (evalDataX q.1 i)) :=
          (contDiff_interactionDNN_uncurry hσ).comp (contDiff_snd.prodMk hX_i)
        exact (hY_i.sub hf).pow 2
    have hpen : ContDiff ℝ 1 (fun q : DataParam n d × InteractionDNNWeights K d dStar r L ↦
        c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin K, (interactionSlice I q.2 (.outer k)) ^ 2) := by
      refine contDiff_const.mul (ContDiff.sum fun I _ ↦ ContDiff.sum fun k _ ↦ ?_)
      have hslice : ContDiff ℝ 1 (fun q : DataParam n d × InteractionDNNWeights K d dStar r L ↦
          interactionSlice I q.2) :=
        ((interactionSlice (K := K) (d := d) (dStar := dStar) (r := r) (L := L)
          I).contDiff).comp contDiff_snd
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := ParallelDNNIdx K dStar r L)
        (.outer k)).contDiff).comp hslice).pow 2
    simpa only [← interactionRegEmpRisk_def] using hemp.add hpen
  have hgrad := continuous_gradient_of_contDiff hF
  have hiter := continuous_gdIter_uncurry
    (F := fun q : DataParam n d ↦ interactionRegEmpRisk σ c3 (evalDataX q) (evalDataY q))
    hgrad lam t
  have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
          InteractionDNNWeights K d dStar r L ↦
        gdIter (interactionRegEmpRisk σ c3 (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2))
          lam p.2 t) =
      (fun q : DataParam n d × InteractionDNNWeights K d dStar r L ↦
        gdIter (interactionRegEmpRisk σ c3 (evalDataX q.1) (evalDataY q.1)) lam q.2 t) ∘
        fun p ↦ (packDataParam p.1, p.2) := by
    ext1 p
    simp only [Function.comp_apply, evalDataX_packDataParam, evalDataY_packDataParam]
  rw [heq]
  exact hiter.comp ((continuous_packDataParam.comp continuous_fst).prodMk continuous_snd)

/-- Joint continuity of `(z, w0, x) ↦ interactionEstimator σ c3 c4 t lam (X_z) (Y_z) w0 x`. -/
theorem continuous_interactionEstimator_uncurry {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d dStar r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ) :
    Continuous (fun q : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        InteractionDNNWeights K d dStar r L) × EuclideanSpace ℝ (Fin d) ↦
      interactionEstimator σ c3 c4 t lam (fun i ↦ (q.1.1 i).1) (fun i ↦ (q.1.1 i).2)
        q.1.2 q.2) := by
  have hiter : Continuous (fun q : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        InteractionDNNWeights K d dStar r L) × EuclideanSpace ℝ (Fin d) ↦
      gdIter (interactionRegEmpRisk σ c3 (fun i ↦ (q.1.1 i).1) (fun i ↦ (q.1.1 i).2))
        lam q.1.2 t) :=
    (continuous_gdIter_interactionRegEmpRisk_uncurry hσ c3 lam t).comp continuous_fst
  exact (continuous_truncBeta _).comp
    ((contDiff_interactionDNN_uncurry hσ).continuous.comp (hiter.prodMk continuous_snd))

/-- Joint Borel measurability of
`(w0, z, x) ↦ interactionEstimator σ c3 c4 t lam (X_z) (Y_z) w0 x`. -/
theorem measurable_interactionEstimator_uncurry {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d dStar r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ) :
    Measurable (fun q : (InteractionDNNWeights K d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) ↦
      interactionEstimator σ c3 c4 t lam (fun i ↦ (q.1.2 i).1) (fun i ↦ (q.1.2 i).2)
        q.1.1 q.2) := by
  have hcont := (continuous_interactionEstimator_uncurry hσ (K := K) (d := d) (dStar := dStar)
    (r := r) (L := L) (n := n) c3 c4 t lam).comp
    (((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)).prodMk
      continuous_snd)
  exact hcont.measurable

/-- Joint integrability of the `L_2` estimation error of `interactionEstimator` on `(μW.prod μn)`
for any probability measures `μW` on weights, `P` on `ℝ^d × ℝ`, and bounded measurable
regression function `m`. -/
theorem integrable_interactionEstimator_l2_error {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d dStar r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (μW : Measure (InteractionDNNWeights K d dStar r L)) [IsProbabilityMeasure μW]
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∃ M_m : ℝ, ∀ x, |m x| ≤ M_m) :
    let μn := Measure.pi fun _ : Fin n ↦ P
    Integrable (fun p : InteractionDNNWeights K d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        (interactionEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x -
          m x) ^ 2 ∂(P.map Prod.fst)) (μW.prod μn) := by
  intro μn
  obtain ⟨M_m, hM_m⟩ := hm_bdd
  have hm_est : Measurable (fun q : (InteractionDNNWeights K d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) ↦
      (interactionEstimator σ c3 c4 t lam (fun i ↦ (q.1.2 i).1) (fun i ↦ (q.1.2 i).2) q.1.1 q.2 -
        m q.2) ^ 2) :=
    ((measurable_interactionEstimator_uncurry hσ c3 c4 t lam).sub
      (hm_meas.comp measurable_snd)).pow_const 2
  have hmeas : Measurable (fun p : InteractionDNNWeights K d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        (interactionEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x -
          m x) ^ 2 ∂(P.map Prod.fst)) :=
    hm_est.stronglyMeasurable.integral_prod_right'.measurable
  let B : ℝ := |c4 * Real.log n| + max M_m 0
  have hP_x : IsProbabilityMeasure (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  refine Integrable.of_bound hmeas.aestronglyMeasurable (B ^ 2) (ae_of_all _ fun p ↦ ?_)
  have hpt : ∀ x, |(interactionEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1)
      (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2| ≤ B ^ 2 := fun x ↦ by
    have h1 : |interactionEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1)
        (fun i ↦ (p.2 i).2) p.1 x| ≤ |c4 * Real.log n| := by
      rcases le_total 0 (c4 * Real.log n) with hc | hc
      · exact (abs_truncBeta_le hc _).trans (le_abs_self _)
      · change |truncBeta (c4 * Real.log n) _| ≤ |c4 * Real.log n|
        rw [truncBeta_of_nonpos hc, abs_neg]
    have hdiff : |interactionEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1)
        (fun i ↦ (p.2 i).2) p.1 x - m x| ≤ B :=
      (abs_sub _ _).trans (add_le_add h1 ((hM_m x).trans (le_max_left _ _)))
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdiff
  have hint_x : Integrable (fun x ↦
      (interactionEstimator σ c3 c4 t lam (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x -
        m x) ^ 2) (P.map Prod.fst) :=
    Integrable.of_bound (hm_est.comp measurable_prodMk_left).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hpt x))
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hint_x.norm (integrable_const (B ^ 2)) fun x ↦ ?_).trans_eq ?_
  · exact (Real.norm_eq_abs _).trans_le (hpt x)
  · rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

end InteractionEstimator

end Papers.arxiv_2210_01443

end
