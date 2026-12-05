module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eike Cramer, Leonard Paeleke, Alexander
   Mitsos, and Manuel Dahmen, "Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for
   Profitable and Reliable Delivery Commitments by Wind Farm Operators", arXiv:2204.02242 (v1),
   https://arxiv.org/abs/2204.02242. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02242.ConditionalFlow

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PCA-18 Conditional RealNVP Architecture and Scenario Generation (`arXiv:2204.02242v1`)

Formalization of Supplement Section 2, Section 3, and Section 4 of Eike Cramer, Leonard Paeleke,
Alexander Mitsos, and Manuel Dahmen, *Normalizing Flow-based Day-Ahead Wind Power Scenario
Generation
for Profitable and Reliable Delivery Commitments by Wind Farm Operators* (`arXiv:2204.02242v1`), in
`namespace Papers.arxiv_2204_02242` using only standard Lean axioms:

1. **Feedforward ANN conditioner architecture (`D = 18, m = 24`)**: dimension tuples, hidden layer
   counts/widths, exact parameter counts (`486` per conditioner, `3888` total), prefix-only
   dependence, chain-rule Fréchet differentiability with `Real.tanh` activations, and the 4-layer
   alternating conditional RealNVP homeomorphism on `Fin 18 → ℝ`.
2. **PCA dimensionality reduction and range unboundedness**: linear PCA encoder/decoder between
   $\mathbb{R}^D$ and $\mathbb{R}^k$, left-inverse and affine subspace idempotence, Euclidean
   distance isometry, explained variance ratio bounds and monotonicity, spectral residual trace
   identity $\mathrm{tr}((I - P_k) S) = (1 - \mathrm{EVR}_k(\lambda)) \mathrm{tr}(S)$, and
   unboundedness outside $[0, 1]^D$.
3. **Day-ahead conditional scenario generation**: ensemble map
   $\mathbf{x}_i = T(\mathbf{z}_i, \mathbf{y})$ and marginal and joint product conditional density
   laws under i.i.d. standard Gaussian draws (`generateScenarios`,
   `map_eval_pi_stdGaussianPiMeasure_generateScenarios`,
   `map_pi_stdGaussianPiMeasure_generateScenarios`).
4. **Concrete non-degenerate witness (`D = 96, k = 18, m = 24`)**: nonlinear conditional flow
   witness demonstrating non-additivity in `z`, nontrivial conditioning on `y`, and trajectory
   excursions outside `[0, 1]^96` (`witnessPaperFlowHomeomorph`, `witnessPCAMatrix`,
   `witnessGenerator96`, `witnessPaperFlow_not_additive`,
   `exists_witnessGenerator96_outside_unitCube`).

## Source correspondence

* `supplement.tex` Section 2 (lines 100–106):
  `TwoHiddenLayerCondNet.*`, `PaperConditionerPair.toFlowLayer`, `paperRealNVPLayers`,
  `paperRealNVPHomeomorph`, `paperRealNVP_totalParamCount`, `map_stdGaussianPiMeasure_paperRealNVP`.
* `ms.tex` Sections 3–4 (lines 228–242, 255–260, 306–307):
  `pcaEncode`, `pcaDecode`, `pcaProjMatrix`, `explainedVarianceRatio`, `firstCols`,
  `trace_sub_pcaProjMatrix_mul_eq`, `exists_pcaDecode_gt_and_lt`,
  `exists_pcaDecode_gt_one_and_lt_zero`, `generateScenarios`,
  `map_eval_pi_stdGaussianPiMeasure_generateScenarios`,
  `map_pi_stdGaussianPiMeasure_generateScenarios`.
-/

public section

namespace Papers.arxiv_2204_02242

open PaperLib MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

/-! ### 1. Supplement Section 2 Feedforward ANN Conditioner Architecture (`D = 18, m = 24`) -/

section PaperArchitecture

private lemma hasFDerivAt_concatPrefixCond {h m : ℕ} (z : Fin (2 * h) → ℝ) (y : Fin m → ℝ) :
    HasFDerivAt (fun z' ↦ concatPrefixCond z' y) (concatPrefixCondCLM h m) z := by
  refine hasFDerivAt_pi'' fun k ↦ ?_
  by_cases hk : k.val < h
  · have hfun : (fun z' : Fin (2 * h) → ℝ ↦ concatPrefixCond z' y k) =
        fun z' ↦ z' ⟨k.val, by omega⟩ :=
      funext fun _ ↦ by simp only [concatPrefixCond_apply, hk, ↓reduceDIte]
    have hlin : (ContinuousLinearMap.proj (R := ℝ) k).comp (concatPrefixCondCLM h m) =
        ContinuousLinearMap.proj (R := ℝ) (⟨k.val, by omega⟩ : Fin (2 * h)) := by
      ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        concatPrefixCondCLM_apply, hk, ↓reduceDIte]
    rw [hfun, hlin]
    exact hasFDerivAt_apply (⟨k.val, by omega⟩ : Fin (2 * h)) z
  · have hfun : (fun z' : Fin (2 * h) → ℝ ↦ concatPrefixCond z' y k) =
        fun _ ↦ y ⟨k.val - h, by omega⟩ :=
      funext fun _ ↦ by simp only [concatPrefixCond_apply, hk, ↓reduceDIte]
    have hlin : (ContinuousLinearMap.proj (R := ℝ) k).comp (concatPrefixCondCLM h m) = 0 := by
      ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        concatPrefixCondCLM_apply, hk, ↓reduceDIte, zero_apply]
    rw [hfun, hlin]
    exact hasFDerivAt_const _ z

private lemma hasFDerivAt_affineLayer_eval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x : Fin m → ℝ) :
    HasFDerivAt L.eval (affineLayerCLM L) x := by
  have heq : L.eval = fun y ↦ affineLayerCLM L y + L.bias := rfl
  rw [heq]
  simpa using (affineLayerCLM L).hasFDerivAt.add_const L.bias

private lemma hasDerivAt_real_tanh (r : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh r ^ 2) r := by
  have hch : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  have hdiv := (Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r) hch
  have heq : (Real.cosh r * Real.cosh r - Real.sinh r * Real.sinh r) / Real.cosh r ^ 2 =
      1 - Real.tanh r ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
  rw [← heq, hfun]
  exact hdiv

private lemma hasFDerivAt_multidimAct_tanh {d : ℕ} (x : Fin d → ℝ) :
    HasFDerivAt (NeuralNetwork.multidimAct Real.tanh) (multidimTanhCLM x) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hfun : (fun y : Fin d → ℝ ↦ NeuralNetwork.multidimAct Real.tanh y i) =
      Real.tanh ∘ (fun y : Fin d → ℝ ↦ y i) := rfl
  have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp (multidimTanhCLM x) =
      (1 - Real.tanh (x i) ^ 2) • ContinuousLinearMap.proj (R := ℝ) i := by
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      multidimTanhCLM_apply, smul_apply, smul_eq_mul]
  rw [hfun, hlin]
  exact (hasDerivAt_real_tanh (x i)).comp_hasFDerivAt x (hasFDerivAt_apply i x)

private lemma hasFDerivAt_embedSecondHalf {h : ℕ} (v : Fin h → ℝ) :
    HasFDerivAt embedSecondHalf (embedSecondHalfCLM h) v := by
  have heq : (embedSecondHalf : (Fin h → ℝ) → Fin (2 * h) → ℝ) = embedSecondHalfCLM h := by
    funext w i; simp only [embedSecondHalf_apply, embedSecondHalfCLM_apply]
  rw [heq]
  exact (embedSecondHalfCLM h).hasFDerivAt

namespace TwoHiddenLayerCondNet

/-- Dimension tuple `[h + m, w, w, h]` of `net.toANN`. -/
@[simp]
theorem dims_toANN {h m w : ℕ} (net : TwoHiddenLayerCondNet h m w) :
    net.toANN.dims = [h + m, w, w, h] := rfl

/-- Number of hidden layers (`2`) of `net.toANN` (`supplement.tex` line 105). -/
@[simp]
theorem hiddenLength_toANN {h m w : ℕ} (net : TwoHiddenLayerCondNet h m w) :
    net.toANN.hiddenLength = 2 := rfl

/-- Hidden-layer widths `[w, w]` of `net.toANN` (`supplement.tex` line 105). -/
@[simp]
theorem hiddenDim_toANN {h m w : ℕ} (net : TwoHiddenLayerCondNet h m w) :
    net.toANN.hiddenDim = [w, w] := rfl

/-- Exact scalar parameter count `w * (h + m + 1) + (w * (w + 1) + h * (w + 1))` of `net.toANN`. -/
theorem paramCount_toANN {h m w : ℕ} (net : TwoHiddenLayerCondNet h m w) :
    net.toANN.paramCount = w * (h + m + 1) + (w * (w + 1) + h * (w + 1)) := rfl

/-- For the Supplement Section 2 conditioner dimensions (`h = 9, m = 24, w = 9`), each conditioner
`ANN` has dimension tuple `[33, 9, 9, 9]` and exact parameter count `486`. -/
theorem paramCount_toANN_paper (net : TwoHiddenLayerCondNet 9 24 9) :
    net.toANN.dims = [33, 9, 9, 9] ∧ net.toANN.paramCount = 486 := ⟨rfl, rfl⟩

theorem evalCond_eq {h m w : ℕ} (net : TwoHiddenLayerCondNet h m w)
    (z : Fin (2 * h) → ℝ) (y : Fin m → ℝ) :
    net.evalCond z y =
      embedSecondHalf
        (net.layer3.eval
          (NeuralNetwork.multidimAct Real.tanh
            (net.layer2.eval
              (NeuralNetwork.multidimAct Real.tanh
                (net.layer1.eval (concatPrefixCond z y)))))) := by
  simp only [evalCond_def, toANN_def, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single]

/-- Every `TwoHiddenLayerCondNet` conditioner depends only on the first `h` coordinates of `z`. -/
theorem evalCond_dependsOnlyOnPrefix {h m w : ℕ} (net : TwoHiddenLayerCondNet h m w)
    (y : Fin m → ℝ) :
    Analysis.DependsOnlyOnPrefix h (fun z ↦ net.evalCond z y) := by
  intro z₁ z₂ hz
  have hcat : concatPrefixCond z₁ y = concatPrefixCond z₂ y := by
    funext k
    by_cases hk : k.val < h
    · simp only [concatPrefixCond_apply, hk, ↓reduceDIte]; exact hz ⟨k.val, by omega⟩ hk
    · simp only [concatPrefixCond_apply, hk, ↓reduceDIte]
  simp only [evalCond_def, hcat]; rfl

/-- `z ↦ net.evalCond z y` is everywhere Fréchet differentiable with derivative
`net.evalCondDeriv`. -/
theorem hasFDerivAt_evalCond {h m w : ℕ} (net : TwoHiddenLayerCondNet h m w)
    (z : Fin (2 * h) → ℝ) (y : Fin m → ℝ) :
    HasFDerivAt (fun z' ↦ net.evalCond z' y) (net.evalCondDeriv z y) z := by
  have h0 := hasFDerivAt_concatPrefixCond z y
  have h1 := (hasFDerivAt_affineLayer_eval net.layer1 (concatPrefixCond z y)).comp z h0
  have h2 := (hasFDerivAt_multidimAct_tanh (net.layer1.eval (concatPrefixCond z y))).comp z h1
  have h3 := (hasFDerivAt_affineLayer_eval net.layer2 _).comp z h2
  have h4 := (hasFDerivAt_multidimAct_tanh _).comp z h3
  have h5 := (hasFDerivAt_affineLayer_eval net.layer3 _).comp z h4
  exact (hasFDerivAt_embedSecondHalf _).comp z h5

end TwoHiddenLayerCondNet

/-- Single conditional affine coupling `FlowLayer 18` induced by a `PaperConditionerPair`. -/
noncomputable def PaperConditionerPair.toFlowLayer (pair : PaperConditionerPair)
    (y : Fin 24 → ℝ) : Analysis.FlowLayer 18 :=
  Analysis.FlowLayer.coupling 9
    (fun z ↦ pair.scaleNet.evalCond z y) (fun z ↦ pair.shiftNet.evalCond z y)
    (fun z ↦ pair.scaleNet.evalCondDeriv z y) (fun z ↦ pair.shiftNet.evalCondDeriv z y)
    (pair.scaleNet.evalCond_dependsOnlyOnPrefix y) (pair.shiftNet.evalCond_dependsOnlyOnPrefix y)
    (fun z ↦ pair.scaleNet.hasFDerivAt_evalCond z y)
    (fun z ↦ pair.shiftNet.hasFDerivAt_evalCond z y)

/-- Supplement Section 2 4-coupling-layer alternating conditional RealNVP flow on `Fin 18 → ℝ`
conditioned on `y : Fin 24 → ℝ` (`supplement.tex` line 105). -/
noncomputable def paperRealNVPLayers (c₁ c₂ c₃ c₄ : PaperConditionerPair) (y : Fin 24 → ℝ) :
    List (Analysis.FlowLayer 18) :=
  [c₁.toFlowLayer y, Analysis.FlowLayer.perm (halfSwapPerm 9),
   c₂.toFlowLayer y, Analysis.FlowLayer.perm (halfSwapPerm 9),
   c₃.toFlowLayer y, Analysis.FlowLayer.perm (halfSwapPerm 9),
   c₄.toFlowLayer y, Analysis.FlowLayer.perm (halfSwapPerm 9)]

/-- Self-homeomorphism of `Fin 18 → ℝ` realized by the Supplement Section 2 4-layer conditional
RealNVP model for fixed 24-hour wind-speed forecast `y : Fin 24 → ℝ`. -/
noncomputable def paperRealNVPHomeomorph (c₁ c₂ c₃ c₄ : PaperConditionerPair) (y : Fin 24 → ℝ) :
    (Fin 18 → ℝ) ≃ₜ (Fin 18 → ℝ) :=
  Analysis.FlowLayer.composeHomeomorph (paperRealNVPLayers c₁ c₂ c₃ c₄ y)

/-- Total trainable scalar parameter count across all 4 `(scale, shift)` conditioner pairs in the
Supplement Section 2 RealNVP model (`8 * 486 = 3888`). -/
theorem paperRealNVP_totalParamCount (c₁ c₂ c₃ c₄ : PaperConditionerPair) :
    (c₁.scaleNet.toANN.paramCount + c₁.shiftNet.toANN.paramCount) +
      (c₂.scaleNet.toANN.paramCount + c₂.shiftNet.toANN.paramCount) +
      (c₃.scaleNet.toANN.paramCount + c₃.shiftNet.toANN.paramCount) +
      (c₄.scaleNet.toANN.paramCount + c₄.shiftNet.toANN.paramCount) = 3888 := by
  simp [(TwoHiddenLayerCondNet.paramCount_toANN_paper _).2]

/-- Exact conditional Gaussian pushforward density of the Supplement Section 2 4-layer PCA-18
RealNVP model for any 24-hour wind-speed forecast `y : Fin 24 → ℝ`. -/
theorem map_stdGaussianPiMeasure_paperRealNVP (c₁ c₂ c₃ c₄ : PaperConditionerPair)
    (y : Fin 24 → ℝ) :
    (Analysis.stdGaussianPiMeasure 18).map (paperRealNVPHomeomorph c₁ c₂ c₃ c₄ y) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal
          (Analysis.stdGaussianPiPDFReal 18 ((paperRealNVPHomeomorph c₁ c₂ c₃ c₄ y).symm x) *
            Real.exp (-Analysis.FlowLayer.totalLogDetAlongInv
              (paperRealNVPLayers c₁ c₂ c₃ c₄ y) x))) :=
  Analysis.FlowLayer.map_stdGaussianPiMeasure_composeHomeomorph
    (paperRealNVPLayers c₁ c₂ c₃ c₄ y)

end PaperArchitecture

/-! ### 2. PCA Dimensionality Reduction, Explained Variance, & Range Unboundedness -/

section PCAReduction

/-- Linear PCA encoder `Uᵀ *ᵥ (x - μ)` (`ms.tex` lines 228–231, 255–257). -/
def pcaEncode {D k : ℕ} (μ : Fin D → ℝ) (U : Matrix (Fin D) (Fin k) ℝ) (x : Fin D → ℝ) :
    Fin k → ℝ :=
  Uᵀ.mulVec (x - μ)

theorem pcaEncode_def {D k : ℕ} (μ : Fin D → ℝ) (U : Matrix (Fin D) (Fin k) ℝ) (x : Fin D → ℝ) :
    pcaEncode μ U x = Uᵀ.mulVec (x - μ) := by rfl

/-- Linear PCA decoder `μ + U *ᵥ w` (`ms.tex` lines 228–231, 255–257). -/
def pcaDecode {D k : ℕ} (μ : Fin D → ℝ) (U : Matrix (Fin D) (Fin k) ℝ) (w : Fin k → ℝ) :
    Fin D → ℝ :=
  μ + U.mulVec w

theorem pcaDecode_def {D k : ℕ} (μ : Fin D → ℝ) (U : Matrix (Fin D) (Fin k) ℝ) (w : Fin k → ℝ) :
    pcaDecode μ U w = μ + U.mulVec w := by rfl

/-- Rank-`k` orthogonal projection matrix `U * Uᵀ` onto the column space of `U`. -/
def pcaProjMatrix {D k : ℕ} (U : Matrix (Fin D) (Fin k) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  U * Uᵀ

theorem pcaProjMatrix_def {D k : ℕ} (U : Matrix (Fin D) (Fin k) ℝ) :
    pcaProjMatrix U = U * Uᵀ := by rfl

/-- Exact left-inverse property on the `k`-dimensional PCA latent space when `Uᵀ * U = 1`. -/
@[simp]
theorem pcaEncode_pcaDecode {D k : ℕ} (μ : Fin D → ℝ) {U : Matrix (Fin D) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (w : Fin k → ℝ) :
    pcaEncode μ U (pcaDecode μ U w) = w := by
  simp [pcaEncode_def, pcaDecode_def, add_sub_cancel_left, Matrix.mulVec_mulVec, hU]

/-- Idempotence of PCA reconstruction on the `k`-dimensional affine PCA manifold `μ + range(U)`. -/
theorem pcaDecode_pcaEncode_idempotent {D k : ℕ} (μ : Fin D → ℝ) {U : Matrix (Fin D) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (w : Fin k → ℝ) :
    pcaDecode μ U (pcaEncode μ U (pcaDecode μ U w)) = pcaDecode μ U w := by
  rw [pcaEncode_pcaDecode μ hU]

/-- Idempotence of `pcaDecode μ U ∘ pcaEncode μ U` on all of `Fin D → ℝ` whenever `Uᵀ * U = 1`. -/
theorem pcaDecode_pcaEncode_pcaDecode_pcaEncode {D k : ℕ} (μ : Fin D → ℝ)
    {U : Matrix (Fin D) (Fin k) ℝ} (hU : Uᵀ * U = 1) (x : Fin D → ℝ) :
    pcaDecode μ U (pcaEncode μ U (pcaDecode μ U (pcaEncode μ U x))) =
      pcaDecode μ U (pcaEncode μ U x) :=
  pcaDecode_pcaEncode_idempotent μ hU (pcaEncode μ U x)

/-- Euclidean distance isometry of `pcaDecode μ U` when `Uᵀ * U = 1`. -/
theorem norm_pcaDecode_sub_pcaDecode {D k : ℕ} (μ : Fin D → ℝ) {U : Matrix (Fin D) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (x₁ x₂ : EuclideanSpace ℝ (Fin k)) :
    ‖WithLp.toLp 2 (pcaDecode μ U x₁.ofLp) - WithLp.toLp 2 (pcaDecode μ U x₂.ofLp)‖ =
      ‖x₁ - x₂‖ := by
  have hdiff : WithLp.toLp 2 (pcaDecode μ U x₁.ofLp) - WithLp.toLp 2 (pcaDecode μ U x₂.ofLp) =
      WithLp.toLp 2 (U.mulVec (x₁.ofLp - x₂.ofLp)) := by
    ext i; simp [pcaDecode_def, Matrix.mulVec_sub]
  rw [hdiff]
  let d : Fin k → ℝ := x₁.ofLp - x₂.ofLp
  have hsq1 : ‖WithLp.toLp 2 (U.mulVec d)‖ ^ 2 = ∑ i : Fin D, (U.mulVec d i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq2 : ‖x₁ - x₂‖ ^ 2 = ∑ j : Fin k, (d j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [d, Real.norm_eq_abs, sq_abs]
  have hdot : (∑ i : Fin D, (U.mulVec d i) ^ 2) = ∑ j : Fin k, (d j) ^ 2 := by
    calc
      (∑ i : Fin D, (U.mulVec d i) ^ 2)
        = dotProduct (U.mulVec d) (U.mulVec d) := by simp [dotProduct, sq]
      _ = dotProduct (Matrix.vecMul d Uᵀ) (U.mulVec d) := by
        rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = dotProduct d ((Uᵀ * U).mulVec d) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct d d := by rw [hU, Matrix.one_mulVec]
      _ = ∑ j : Fin k, (d j) ^ 2 := by simp [dotProduct, sq]
  nlinarith [hsq1, hsq2, hdot, norm_nonneg (WithLp.toLp 2 (U.mulVec d)), norm_nonneg (x₁ - x₂)]

/-- Explained variance ratio
$\mathrm{EVR}_k(\lambda) = \frac{\sum_{i < k} \lambda_i}{\sum_i \lambda_i}$
(`ms.tex` line 257: `k = 18` achieves `99.95%` on `D = 96`). -/
noncomputable def explainedVarianceRatio {D : ℕ} (k : ℕ) (lam : Fin D → ℝ) : ℝ :=
  (∑ i : Fin D, if i.val < k then lam i else 0) / (∑ i : Fin D, lam i)

theorem explainedVarianceRatio_def {D : ℕ} (k : ℕ) (lam : Fin D → ℝ) :
    explainedVarianceRatio k lam =
      (∑ i : Fin D, if i.val < k then lam i else 0) / (∑ i : Fin D, lam i) := by rfl

/-- `0 ≤ explainedVarianceRatio k lam` whenever all eigenvalues `lam i` are nonnegative. -/
theorem explainedVarianceRatio_nonneg {D : ℕ} (k : ℕ) {lam : Fin D → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    0 ≤ explainedVarianceRatio k lam := by
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ hlam i)
  split_ifs
  · exact hlam i
  · exact le_rfl

/-- `explainedVarianceRatio k lam ≤ 1` for nonnegative eigenvalues with positive sum. -/
theorem explainedVarianceRatio_le_one {D : ℕ} (k : ℕ) {lam : Fin D → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i : Fin D, lam i) :
    explainedVarianceRatio k lam ≤ 1 := by
  rw [explainedVarianceRatio, div_le_one hpos]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hlam i

/-- `explainedVarianceRatio` is monotone in `k`. -/
theorem explainedVarianceRatio_mono {D : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {lam : Fin D → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    explainedVarianceRatio k₁ lam ≤ explainedVarianceRatio k₂ lam := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ hlam i)
  by_cases h1 : i.val < k₁
  · simp [h1, lt_of_lt_of_le h1 hk]
  · by_cases h2 : i.val < k₂ <;> simp [h1, h2, hlam i]

/-- Retaining all `D` principal components yields `explainedVarianceRatio D lam = 1`. -/
theorem explainedVarianceRatio_full {D : ℕ} {lam : Fin D → ℝ}
    (hpos : 0 < ∑ i : Fin D, lam i) :
    explainedVarianceRatio D lam = 1 := by
  rw [explainedVarianceRatio]
  have hsum : (∑ i : Fin D, if i.val < D then lam i else 0) = ∑ i : Fin D, lam i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hsum, div_self hpos.ne']

/-- First `k` columns of a `D × D` eigenmatrix `Q` (for `k ≤ D`). -/
def firstCols {D k : ℕ} (hk : k ≤ D) (Q : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Q i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

theorem firstCols_def {D k : ℕ} (hk : k ≤ D) (Q : Matrix (Fin D) (Fin D) ℝ) :
    firstCols hk Q = Matrix.of fun i j ↦ Q i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by rfl

/-- If `Q` is orthogonal (`Qᵀ * Q = 1`), then `firstCols hk Q` has orthonormal columns. -/
theorem transpose_firstCols_mul_firstCols {D k : ℕ} (hk : k ≤ D) {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Qᵀ * Q = 1) :
    (firstCols hk Q)ᵀ * firstCols hk Q = 1 := by
  ext i j
  have hij := congrArg (fun M ↦ M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) hQ
  simpa [firstCols_def, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hij

private lemma sum_fin_lt_eq_sum_fin {D k : ℕ} (hk : k ≤ D) (f : Fin D → ℝ) :
    (∑ i : Fin D, if i.val < k then f i else 0) =
      ∑ j : Fin k, f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij
    (fun (i : Fin D) (hi : i ∈ Finset.univ.filter (fun x : Fin D ↦ x.val < k)) ↦
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Exact PCA spectral reconstruction residual trace identity: for `S = Q * diagonal lam * Qᵀ`
with `Qᵀ * Q = 1` and `0 < ∑ i, lam i`, `((1 - P_k) * S).trace = (1 - EVR_k(lam)) * S.trace`. -/
theorem trace_sub_pcaProjMatrix_mul_eq {D k : ℕ} (hk : k ≤ D)
    {S Q : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hQ : Qᵀ * Q = 1) (hS : S = Q * Matrix.diagonal lam * Qᵀ)
    (hpos : 0 < ∑ i : Fin D, lam i) :
    ((1 - pcaProjMatrix (firstCols hk Q)) * S).trace =
      (1 - explainedVarianceRatio k lam) * S.trace := by
  have htrS : S.trace = ∑ i : Fin D, lam i := by
    rw [hS, Matrix.trace_mul_comm (Q * Matrix.diagonal lam) Qᵀ, ← Matrix.mul_assoc, hQ, one_mul]
    simp [Matrix.trace]
  let U := firstCols hk Q
  have hUtQ : Uᵀ * Q = Matrix.of (fun (j : Fin k) (m : Fin D) ↦
      if j.val = m.val then (1 : ℝ) else 0) := by
    ext j m
    have hjm := congrArg (fun M ↦ M ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ m) hQ
    simpa [U, firstCols_def, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hjm
  have htrP : (pcaProjMatrix U * S).trace = ∑ i : Fin D, if i.val < k then lam i else 0 := by
    have hcyc : (pcaProjMatrix U * S).trace =
        ((Uᵀ * Q) * Matrix.diagonal lam * (Uᵀ * Q)ᵀ).trace := by
      rw [pcaProjMatrix, hS, Matrix.mul_assoc U Uᵀ (Q * Matrix.diagonal lam * Qᵀ),
        Matrix.trace_mul_comm U (Uᵀ * (Q * Matrix.diagonal lam * Qᵀ))]
      congr 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]
    rw [hcyc, hUtQ]
    have hdiag : ((Matrix.of fun (j : Fin k) (m : Fin D) ↦ if j.val = m.val then (1 : ℝ) else 0) *
        Matrix.diagonal lam *
        (Matrix.of fun (j : Fin k) (m : Fin D) ↦ if j.val = m.val then (1 : ℝ) else 0)ᵀ).trace =
        ∑ j : Fin k, lam ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : ∀ x : Fin D,
          (∑ m : Fin D, (if j.val = m.val then (1 : ℝ) else 0) * Matrix.diagonal lam m x) =
            if j.val = x.val then lam x else 0 := fun x ↦ by
        rw [Finset.sum_eq_single x]
        · simp [Matrix.diagonal]
        · intro m _ hmx; simp [Matrix.diagonal, hmx]
        · intro hx; exact False.elim (hx (Finset.mem_univ x))
      simp_rw [hj1]
      rw [Finset.sum_eq_single ⟨j.val, lt_of_lt_of_le j.isLt hk⟩]
      · simp
      · intro x _ hx; simp [show j.val ≠ x.val from fun hval ↦ hx (Fin.ext hval.symm)]
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
    rw [hdiag, ← sum_fin_lt_eq_sum_fin hk lam]
  rw [sub_mul, one_mul, Matrix.trace_sub, htrP, htrS, explainedVarianceRatio]
  field_simp [hpos.ne']

/-- Range unboundedness of normalizing-flow + PCA generators (`ms.tex` lines 306–307): for any
homeomorphism `T : (Fin k → ℝ) ≃ₜ (Fin k → ℝ)` and nonzero PCA loading entry `U i₀ j₀ ≠ 0`,
`pcaDecode μ U (T z) i₀` exceeds `M` and falls below `-M`. -/
theorem exists_pcaDecode_gt_and_lt {D k : ℕ} (μ : Fin D → ℝ) {U : Matrix (Fin D) (Fin k) ℝ}
    {i₀ : Fin D} {j₀ : Fin k} (hU : U i₀ j₀ ≠ 0)
    (T : (Fin k → ℝ) ≃ₜ (Fin k → ℝ)) (M : ℝ) :
    (∃ zPos : Fin k → ℝ, M < pcaDecode μ U (T zPos) i₀) ∧
      (∃ zNeg : Fin k → ℝ, pcaDecode μ U (T zNeg) i₀ < -M) := by
  have heval : ∀ r : ℝ, pcaDecode μ U (Pi.single j₀ r) i₀ = μ i₀ + U i₀ j₀ * r := fun r ↦ by
    simp only [pcaDecode_def, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
  refine ⟨⟨T.symm (Pi.single j₀ ((|M - μ i₀| + 1) / U i₀ j₀)), ?_⟩,
    ⟨T.symm (Pi.single j₀ (-(|M + μ i₀| + 1) / U i₀ j₀)), ?_⟩⟩
  · rw [T.apply_symm_apply, heval, mul_div_cancel₀ _ hU]; linarith [le_abs_self (M - μ i₀)]
  · rw [T.apply_symm_apply, heval, mul_div_cancel₀ _ hU]; linarith [le_abs_self (M + μ i₀)]

/-- Capacity-factor range violation (`ms.tex` lines 306–307): `z ↦ pcaDecode μ U (T z)` attains
values strictly above `1` and strictly below `0` at coordinate `i₀` whenever `U i₀ j₀ ≠ 0`. -/
theorem exists_pcaDecode_gt_one_and_lt_zero {D k : ℕ} (μ : Fin D → ℝ)
    {U : Matrix (Fin D) (Fin k) ℝ} {i₀ : Fin D} {j₀ : Fin k} (hU : U i₀ j₀ ≠ 0)
    (T : (Fin k → ℝ) ≃ₜ (Fin k → ℝ)) :
    (∃ zPos : Fin k → ℝ, 1 < pcaDecode μ U (T zPos) i₀) ∧
      (∃ zNeg : Fin k → ℝ, pcaDecode μ U (T zNeg) i₀ < 0) := by
  obtain ⟨⟨zPos, hzPos⟩, ⟨zNeg, hzNeg⟩⟩ := exists_pcaDecode_gt_and_lt μ hU T 1
  exact ⟨⟨zPos, hzPos⟩, ⟨zNeg, by linarith⟩⟩

end PCAReduction

/-! ### 3. Conditional Scenario Generation Map (`ms.tex` Section 3, lines 239–242) -/

section ScenarioGeneration

/-- Ensemble scenario generation map $\mathbf{x}_i = T(\mathbf{z}_i, \mathbf{y})$ (`ms.tex`
lines 239–241). -/
def generateScenarios {k D nS : ℕ} {Y : Type*}
    (T : (Fin k → ℝ) → Y → (Fin D → ℝ)) (y : Y) (z : Fin nS → Fin k → ℝ) :
    Fin nS → Fin D → ℝ :=
  fun i ↦ T (z i) y

@[simp]
theorem generateScenarios_apply {k D nS : ℕ} {Y : Type*}
    (T : (Fin k → ℝ) → Y → (Fin D → ℝ)) (y : Y) (z : Fin nS → Fin k → ℝ) (i : Fin nS) :
    generateScenarios T y z i = T (z i) y := by rfl

/-- Exact marginal conditional density law of the `i`-th generated latent scenario under i.i.d.
standard Gaussian draws `Measure.pi (fun _ : Fin nS ↦ Analysis.stdGaussianPiMeasure k)`. -/
theorem map_eval_pi_stdGaussianPiMeasure_generateScenarios {k nS : ℕ} {Y : Type*}
    (T : Y → ((Fin k → ℝ) ≃ₜ (Fin k → ℝ)))
    (invDeriv : (Fin k → ℝ) → Y → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))
    (y : Y) (hderiv : ∀ w, HasFDerivAt (T y).symm (invDeriv w y) w) (i : Fin nS) :
    (Measure.pi (fun _ : Fin nS ↦ Analysis.stdGaussianPiMeasure k)).map
      (fun z : Fin nS → Fin k → ℝ ↦ generateScenarios (fun w y' ↦ T y' w) y z i) =
      volume.withDensity
        (fun w ↦ ENNReal.ofReal (condFlowDensity (fun w' y' ↦ (T y').symm w') invDeriv w y)) := by
  have heval : MeasurePreserving (Function.eval i)
      (Measure.pi (fun _ : Fin nS ↦ Analysis.stdGaussianPiMeasure k))
      (Analysis.stdGaussianPiMeasure k) :=
    measurePreserving_eval (fun _ : Fin nS ↦ Analysis.stdGaussianPiMeasure k) i
  have hcomp : (fun z : Fin nS → Fin k → ℝ ↦ generateScenarios (fun w y' ↦ T y' w) y z i) =
      (T y) ∘ Function.eval i := rfl
  rw [hcomp, ← Measure.map_map (T y).continuous.measurable (measurable_pi_apply i),
    heval.map_eq, map_stdGaussianPiMeasure_condFlow_eq_withDensity T invDeriv y hderiv]

/-- Exact joint product conditional density law of all `nS` generated latent scenarios under
i.i.d. standard Gaussian draws `Measure.pi (fun _ : Fin nS ↦ Analysis.stdGaussianPiMeasure k)`. -/
theorem map_pi_stdGaussianPiMeasure_generateScenarios {k nS : ℕ} {Y : Type*}
    (T : Y → ((Fin k → ℝ) ≃ₜ (Fin k → ℝ)))
    (invDeriv : (Fin k → ℝ) → Y → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))
    (y : Y) (hderiv : ∀ w, HasFDerivAt (T y).symm (invDeriv w y) w) :
    (Measure.pi (fun _ : Fin nS ↦ Analysis.stdGaussianPiMeasure k)).map
      (generateScenarios (fun w y' ↦ T y' w) y) =
      Measure.pi (fun _ : Fin nS ↦ volume.withDensity
        (fun w ↦ ENNReal.ofReal
          (condFlowDensity (fun w' y' ↦ (T y').symm w') invDeriv w y))) := by
  have hpi :
      (Measure.pi (fun _ : Fin nS ↦ Analysis.stdGaussianPiMeasure k)).map
        (fun z : Fin nS → Fin k → ℝ ↦ fun i ↦ T y (z i)) =
      Measure.pi (fun _ : Fin nS ↦ (Analysis.stdGaussianPiMeasure k).map (T y)) :=
    Measure.pi_map_pi fun _ ↦ (T y).continuous.aemeasurable
  change (Measure.pi (fun _ : Fin nS ↦ Analysis.stdGaussianPiMeasure k)).map
    (fun z : Fin nS → Fin k → ℝ ↦ fun i ↦ T y (z i)) = _
  rw [hpi, map_stdGaussianPiMeasure_condFlow_eq_withDensity T invDeriv y hderiv]

end ScenarioGeneration

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness (`D = 96, k = 18, m = 24`) -/

section ConcreteWitness

/-- Zero `[33, 9, 9, 9]` conditioner network (identity-scale / zero-shift baseline). -/
def zeroPaperCondNet : TwoHiddenLayerCondNet 9 24 9 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Nonlinear `[33, 9, 9, 9]` scale conditioner summing `z 0 + y 0` through two `Real.tanh` hidden
layers onto coordinate `9` of `Fin 18`. -/
def activePaperScaleNet : TwoHiddenLayerCondNet 9 24 9 where
  layer1 := ⟨Matrix.of fun r c ↦ if r.val = 0 ∧ (c.val = 0 ∨ c.val = 9) then 1 else 0, 0⟩
  layer2 := ⟨Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 0 then 1 else 0, 0⟩
  layer3 := ⟨Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 0 then 1 else 0, 0⟩

/-- Active first-layer `PaperConditionerPair` with `activePaperScaleNet` and zero shift. -/
def activePaperPair : PaperConditionerPair := ⟨activePaperScaleNet, zeroPaperCondNet⟩

/-- Zero `PaperConditionerPair` used for layers 2–4 of the concrete witness. -/
def zeroPaperPair : PaperConditionerPair := ⟨zeroPaperCondNet, zeroPaperCondNet⟩

/-- Concrete 4-coupling-layer conditional RealNVP `FlowLayer 18` list (`k = 18, m = 24`). -/
noncomputable def witnessPaperFlowLayers (y : Fin 24 → ℝ) : List (Analysis.FlowLayer 18) :=
  paperRealNVPLayers activePaperPair zeroPaperPair zeroPaperPair zeroPaperPair y

/-- Concrete 4-layer conditional RealNVP self-homeomorphism on `Fin 18 → ℝ` conditioned on
`y : Fin 24 → ℝ`. -/
noncomputable def witnessPaperFlowHomeomorph (y : Fin 24 → ℝ) : (Fin 18 → ℝ) ≃ₜ (Fin 18 → ℝ) :=
  paperRealNVPHomeomorph activePaperPair zeroPaperPair zeroPaperPair zeroPaperPair y

/-- Orthonormal `96 × 18` PCA loading matrix (`D = 96` quarter-hours, `k = 18` PCs). -/
def witnessPCAMatrix : Matrix (Fin 96) (Fin 18) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- `witnessPCAMatrix` has orthonormal columns (`witnessPCAMatrixᵀ * witnessPCAMatrix = 1`). -/
theorem transpose_witnessPCAMatrix_mul_self :
    witnessPCAMatrixᵀ * witnessPCAMatrix = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.val, by omega⟩]
  · simp [witnessPCAMatrix, Matrix.one_apply, Fin.ext_iff]
  · intro m _ hm; simp [witnessPCAMatrix, show m.val ≠ i.val from fun h ↦ hm (Fin.ext h)]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-- Constant midpoint capacity-factor mean vector `μ = 0.5` on `Fin 96 → ℝ`. -/
noncomputable def witnessPCAMean : Fin 96 → ℝ := fun _ ↦ (1 / 2 : ℝ)

/-- Concrete end-to-end 96-dimensional conditional scenario generator (`D = 96, k = 18, m = 24`). -/
noncomputable def witnessGenerator96 (z : Fin 18 → ℝ) (y : Fin 24 → ℝ) : Fin 96 → ℝ :=
  pcaDecode witnessPCAMean witnessPCAMatrix (witnessPaperFlowHomeomorph y z)

/-- Exact conditional Gaussian pushforward density on `Fin 18 → ℝ` for
`witnessPaperFlowHomeomorph`. -/
theorem map_stdGaussianPiMeasure_witnessPaperFlow (y : Fin 24 → ℝ) :
    (Analysis.stdGaussianPiMeasure 18).map (witnessPaperFlowHomeomorph y) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal
          (Analysis.stdGaussianPiPDFReal 18 ((witnessPaperFlowHomeomorph y).symm x) *
            Real.exp (-Analysis.FlowLayer.totalLogDetAlongInv (witnessPaperFlowLayers y) x))) :=
  map_stdGaussianPiMeasure_paperRealNVP activePaperPair zeroPaperPair zeroPaperPair zeroPaperPair y

private lemma zeroPaperCondNet_evalCond_eq_zero (z : Fin 18 → ℝ) (y : Fin 24 → ℝ) :
    zeroPaperCondNet.evalCond z y = 0 := by
  funext i; rw [TwoHiddenLayerCondNet.evalCond_eq, embedSecondHalf_apply]
  by_cases hi : 9 ≤ i.val <;>
    simp [zeroPaperCondNet, hi, NeuralNetwork.AffineLayer.eval_apply]

private lemma zeroPaperPair_toHomeomorph_eq_refl (y : Fin 24 → ℝ) :
    (zeroPaperPair.toFlowLayer y).toHomeomorph = Homeomorph.refl (Fin 18 → ℝ) := by
  ext z i
  change Analysis.affineCouplingForward 9
    (fun z' ↦ zeroPaperCondNet.evalCond z' y) (fun z' ↦ zeroPaperCondNet.evalCond z' y) z i = z i
  simp only [zeroPaperCondNet_evalCond_eq_zero]
  by_cases hi : i.val < 9 <;> simp [hi, Nat.le_of_not_lt]

private lemma witnessPaperFlowHomeomorph_apply_eq (y : Fin 24 → ℝ) (z : Fin 18 → ℝ) :
    witnessPaperFlowHomeomorph y z =
      Analysis.affineCouplingForward 9 (fun z' ↦ activePaperScaleNet.evalCond z' y) 0 z := by
  have hperm2 : ∀ w : Fin 18 → ℝ,
      (Analysis.FlowLayer.perm (halfSwapPerm 9)).toHomeomorph
        ((Analysis.FlowLayer.perm (halfSwapPerm 9)).toHomeomorph w) = w := fun w ↦ by
    change (Analysis.permLayerEquiv (halfSwapPerm 9 * halfSwapPerm 9)) w = w
    rw [halfSwapPerm_sq, Analysis.permLayerEquiv_one]; rfl
  change (Analysis.FlowLayer.composeHomeomorph (witnessPaperFlowLayers y)) z = _
  simp only [witnessPaperFlowLayers, paperRealNVPLayers, Analysis.FlowLayer.composeHomeomorph_cons,
    Analysis.FlowLayer.composeHomeomorph_nil, Homeomorph.trans_apply, Homeomorph.refl_apply,
    zeroPaperPair_toHomeomorph_eq_refl, id_eq, hperm2]
  change Analysis.affineCouplingForward 9
    (fun z' ↦ activePaperScaleNet.evalCond z' y) (fun z' ↦ zeroPaperCondNet.evalCond z' y) z = _
  rw [show (fun z' : Fin 18 → ℝ ↦ zeroPaperCondNet.evalCond z' y) = 0 from
    funext fun z' ↦ zeroPaperCondNet_evalCond_eq_zero z' y]

private lemma activePaperScaleNet_evalCond_at_nine (z : Fin 18 → ℝ) (y : Fin 24 → ℝ) :
    activePaperScaleNet.evalCond z y ⟨9, by omega⟩ =
      Real.tanh (Real.tanh (z ⟨0, by omega⟩ + y ⟨0, by omega⟩)) := by
  rw [TwoHiddenLayerCondNet.evalCond_eq, embedSecondHalf_apply]
  simp only [le_refl, ↓reduceDIte, Nat.sub_self,
    NeuralNetwork.AffineLayer.eval_apply, activePaperScaleNet, Pi.zero_apply, add_zero]
  have hsum9 : ∀ f : Fin 9 → ℝ,
      Matrix.mulVec (Matrix.of fun (r : Fin 9) (c : Fin 9) ↦
        if r.val = 0 ∧ c.val = 0 then (1 : ℝ) else 0) f 0 = f 0 := fun f ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin 9)]
    · simp
    · intro j _ hj; simp [hj]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  change Matrix.mulVec _ _ (0 : Fin 9) = _
  rw [hsum9, NeuralNetwork.multidimAct_apply]; congr 1
  simp only [NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply, add_zero]
  rw [hsum9, NeuralNetwork.multidimAct_apply]; congr 1
  simp only [NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply, add_zero]
  rw [Matrix.mulVec, dotProduct]
  let S : Finset (Fin 33) := {⟨0, by omega⟩, ⟨9, by omega⟩}
  have hfilter : (∑ j : Fin 33,
      (if (0 : ℕ) = 0 ∧ (j.val = 0 ∨ j.val = 9) then (1 : ℝ) else 0) *
        concatPrefixCond (h := 9) z y j) = ∑ j ∈ S, concatPrefixCond (h := 9) z y j := by
    have hsub : ∑ j ∈ S, concatPrefixCond (h := 9) z y j =
        ∑ j ∈ S, (if (0 : ℕ) = 0 ∧ (j.val = 0 ∨ j.val = 9) then (1 : ℝ) else 0) *
          concatPrefixCond (h := 9) z y j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hj9
      · simp
      · rw [Finset.mem_singleton.mp hj9]; simp
    rw [hsub]; symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [show j.val ≠ 0 from fun h ↦ hj.1 (Fin.ext h),
      show j.val ≠ 9 from fun h ↦ hj.2 (Fin.ext h)]
  have hpair : (∑ j : Fin 33,
      (if (0 : ℕ) = 0 ∧ (j.val = 0 ∨ j.val = 9) then (1 : ℝ) else 0) *
        concatPrefixCond (h := 9) z y j) =
      concatPrefixCond (h := 9) z y ⟨0, by omega⟩ +
        concatPrefixCond (h := 9) z y ⟨9, by omega⟩ := by
    rw [hfilter, Finset.sum_pair (by decide)]
  simpa [Matrix.of_apply, concatPrefixCond_apply] using hpair

/-- `witnessPaperFlowHomeomorph` is genuinely nonlinear (non-additive in `z`) and depends
nontrivially on the day-ahead wind-speed forecast `y : Fin 24 → ℝ`. -/
theorem witnessPaperFlow_not_additive :
    (∃ y : Fin 24 → ℝ, ∃ z₁ z₂ : Fin 18 → ℝ,
      witnessPaperFlowHomeomorph y (z₁ + z₂) ≠
        witnessPaperFlowHomeomorph y z₁ + witnessPaperFlowHomeomorph y z₂) ∧
    (∃ z : Fin 18 → ℝ, ∃ y₁ y₂ : Fin 24 → ℝ,
      witnessPaperFlowHomeomorph y₁ z ≠ witnessPaperFlowHomeomorph y₂ z) := by
  let i0 : Fin 18 := ⟨0, by omega⟩
  let i9 : Fin 18 := ⟨9, by omega⟩
  have htanh_pos : 0 < Real.tanh (Real.tanh 1) := by
    have h1 : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr h1) (Real.cosh_pos _)
  have hexp_gt : 1 < Real.exp (Real.tanh (Real.tanh 1)) := Real.one_lt_exp_iff.mpr htanh_pos
  have hp0_9 : (Pi.single i0 (1 : ℝ) : Fin 18 → ℝ) i9 = 0 :=
    Pi.single_eq_of_ne (by decide : i9 ≠ i0) (1 : ℝ)
  have hp9_0 : (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i0 = 0 :=
    Pi.single_eq_of_ne (by decide : i0 ≠ i9) (1 : ℝ)
  have hp0_0 : (Pi.single i0 (1 : ℝ) : Fin 18 → ℝ) i0 = 1 := Pi.single_eq_same i0 1
  have hp9_9 : (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i9 = 1 := Pi.single_eq_same i9 1
  refine ⟨⟨0, Pi.single i0 1, Pi.single i9 1, ?_⟩, ⟨Pi.single i9 1, 0, fun _ ↦ 1, ?_⟩⟩
  · intro hadd
    have h9 := congrFun hadd i9
    rw [witnessPaperFlowHomeomorph_apply_eq, witnessPaperFlowHomeomorph_apply_eq] at h9
    simp only [Pi.add_apply] at h9
    rw [witnessPaperFlowHomeomorph_apply_eq] at h9
    simp only [Analysis.affineCouplingForward_of_le (by decide : 9 ≤ i9.val),
      Pi.add_apply, Pi.zero_apply, add_zero] at h9
    change ((Pi.single i0 (1 : ℝ) : Fin 18 → ℝ) i9 + (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i9) *
        Real.exp (activePaperScaleNet.evalCond (Pi.single i0 1 + Pi.single i9 1) 0 i9) =
      (Pi.single i0 (1 : ℝ) : Fin 18 → ℝ) i9 *
        Real.exp (activePaperScaleNet.evalCond (Pi.single i0 1) 0 i9) +
      (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i9 *
        Real.exp (activePaperScaleNet.evalCond (Pi.single i9 1) 0 i9) at h9
    rw [activePaperScaleNet_evalCond_at_nine, activePaperScaleNet_evalCond_at_nine,
      activePaperScaleNet_evalCond_at_nine] at h9
    change ((Pi.single i0 (1 : ℝ) : Fin 18 → ℝ) i9 + (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i9) *
        Real.exp (Real.tanh (Real.tanh
          (((Pi.single i0 (1 : ℝ) : Fin 18 → ℝ) i0 +
            (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i0) + 0))) =
      (Pi.single i0 (1 : ℝ) : Fin 18 → ℝ) i9 *
        Real.exp (Real.tanh (Real.tanh ((Pi.single i0 (1 : ℝ) : Fin 18 → ℝ) i0 + 0))) +
      (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i9 *
        Real.exp (Real.tanh (Real.tanh ((Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i0 + 0))) at h9
    rw [hp0_9, hp9_9, hp0_0, hp9_0] at h9
    simp only [zero_add, add_zero, zero_mul, one_mul, Real.tanh_zero, Real.exp_zero] at h9
    linarith
  · intro hy
    have h9 := congrFun hy i9
    rw [witnessPaperFlowHomeomorph_apply_eq, witnessPaperFlowHomeomorph_apply_eq] at h9
    simp only [Analysis.affineCouplingForward_of_le (by decide : 9 ≤ i9.val),
      Pi.zero_apply, add_zero] at h9
    change (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i9 *
        Real.exp (activePaperScaleNet.evalCond (Pi.single i9 1) 0 i9) =
      (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i9 *
        Real.exp (activePaperScaleNet.evalCond (Pi.single i9 1) (fun _ ↦ 1) i9) at h9
    rw [activePaperScaleNet_evalCond_at_nine, activePaperScaleNet_evalCond_at_nine] at h9
    change (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i9 *
        Real.exp (Real.tanh (Real.tanh ((Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i0 + 0))) =
      (Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i9 *
        Real.exp (Real.tanh (Real.tanh ((Pi.single i9 (1 : ℝ) : Fin 18 → ℝ) i0 + 1))) at h9
    rw [hp9_9, hp9_0] at h9
    simp only [one_mul, zero_add, add_zero, Real.tanh_zero, Real.exp_zero] at h9
    linarith

/-- Concrete verification on `(D = 96, k = 18, m = 24)` that `witnessGenerator96` produces daily
wind power trajectories exceeding `1` and falling below `0` outside `[0, 1]^96` (`ms.tex`
lines 306–307). -/
theorem exists_witnessGenerator96_outside_unitCube (y : Fin 24 → ℝ) :
    (∃ zPos : Fin 18 → ℝ, 1 < witnessGenerator96 zPos y ⟨0, by omega⟩) ∧
      (∃ zNeg : Fin 18 → ℝ, witnessGenerator96 zNeg y ⟨0, by omega⟩ < 0) := by
  have hU00 : witnessPCAMatrix ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by simp [witnessPCAMatrix]
  exact exists_pcaDecode_gt_one_and_lt_zero witnessPCAMean hU00 (witnessPaperFlowHomeomorph y)

end ConcreteWitness

end Papers.arxiv_2204_02242
