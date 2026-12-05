module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mykhaylo Zayats, Małgorzata J. Zimoń, Kyongmin Yeo, and Sergiy Zhuk, "Super Resolution for
Turbulent Flows in 2D: Stabilized Physics Informed Neural Networks", arXiv:2204.07413 (v1),
https://arxiv.org/abs/2204.07413. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2204_07413.SpinnArchitecture

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Convolutional U-Net Parameterization, Soft-Divergence Loss, and SPINN Training

This module formalizes the multi-channel 2D convolutional layers $C^a_{b \to c}$, skip-connection
encoder–decoder U-Net architecture, continuous and discrete soft-divergence training losses,
candidate observer-gain minimization rule, Adam optimizer hyperparameters, and joint
intended-domain verification on $(0, 2\pi)^2$ from Sections IV.3 and V of Mykhaylo Zayats,
Małgorzata J. Zimoń, Kyongmin Yeo, and Sergiy Zhuk, *Super Resolution for Turbulent Flows in 2D:
Stabilized Physics Informed Neural Networks* (`arXiv:2204.07413v1`).

## Main declarations

* `Papers.arxiv_2204_07413.FeatureMap2D`, `Papers.arxiv_2204_07413.velGridEquivFeatureMap2D`,
  `Papers.arxiv_2204_07413.Conv2DLayer`,
  `Papers.arxiv_2204_07413.Conv2DLayer.eval_one_eq_realize_affineANN`,
  `Papers.arxiv_2204_07413.concatChannels`, `Papers.arxiv_2204_07413.pool2x2`,
  `Papers.arxiv_2204_07413.upsample2x2`, `Papers.arxiv_2204_07413.pool2x2_upsample2x2`,
  `Papers.arxiv_2204_07413.UNet2D`, `Papers.arxiv_2204_07413.UNet2D.contDiff_evalVelGrid_tanh`,
  `Papers.arxiv_2204_07413.UNet2D.evalVelGrid_shiftOutBias`,
  `Papers.arxiv_2204_07413.UNet2D.spinnOperatorStep_shiftOutBias_eq_knownForcing`,
  `Papers.arxiv_2204_07413.unet64Benchmark`, `Papers.arxiv_2204_07413.unet64Benchmark_spec`.
* `Papers.arxiv_2204_07413.spinnStepLoss`, `Papers.arxiv_2204_07413.spinnLoss`,
  `Papers.arxiv_2204_07413.discreteSpinnStepLoss`, `Papers.arxiv_2204_07413.discreteSpinnLoss`,
  `Papers.arxiv_2204_07413.discreteSpinnLoss_eq_zero_iff`,
  `Papers.arxiv_2204_07413.spinnLoss_eq_zero_iff`,
  `Papers.arxiv_2204_07413.isMinOn_spinnLoss_of_exact`,
  `Papers.arxiv_2204_07413.spinnLoss_congr_coarse_obs`.
* `Papers.arxiv_2204_07413.selectBestGain`,
  `Papers.arxiv_2204_07413.selectBestGain_eq_of_strict_min`,
  `Papers.arxiv_2204_07413.spinnCandidateGains`,
  `Papers.arxiv_2204_07413.selectBestGain_spinnCandidateGains_unknownForcing`,
  `Papers.arxiv_2204_07413.spinnAdamParams`,
  `Papers.arxiv_2204_07413.spinnAdamParams_isAdmissible`,
  `Papers.arxiv_2204_07413.spinnAdamParams_step_bounds`,
  `Papers.arxiv_2204_07413.spinnArchitecture_intendedDomain_spec`.

## Source correspondence

* Section IV.3 (`network_design.tex:56–61, 83`, Figure 1): `FeatureMap2D`, `Conv2DLayer`,
  `concatChannels`, `pool2x2`, `upsample2x2`, `UNet2D`, and `unet64Benchmark`.
* Section IV.3 (`network_design.tex:63–73, 86–93`, Eq. (20), Algorithm 1) and Section V
  (`experiments.tex:50, 52, 82–90`, Table I): `spinnStepLoss`, `spinnLoss`,
  `discreteSpinnStepLoss`, `discreteSpinnLoss`, `selectBestGain`, `spinnCandidateGains`,
  `spinnAdamParams`, and `spinnArchitecture_intendedDomain_spec`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2204_07413

open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal Topology

/-! ### 1. 2D Convolutional Layers $C^a_{b \to c}$ and U-Net Architecture -/

section Conv2DAndUNet

/-- 2D multi-channel feature map of spatial height `H_g`, spatial width `W_g`, and channels `c`. -/
abbrev FeatureMap2D (H_g W_g c : ℕ) : Type := Fin H_g → Fin W_g → Fin c → ℝ

/-- Canonical equivalence between planar velocity grids and 2-channel feature maps. -/
def velGridEquivFeatureMap2D {H_g W_g : ℕ} :
    (Fin H_g → Fin W_g → Vec2) ≃ FeatureMap2D H_g W_g 2 where
  toFun v i j k := v i j k
  invFun m i j := WithLp.toLp 2 (m i j)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
@[simp, grind =] theorem velGridEquivFeatureMap2D_apply {H_g W_g : ℕ}
    (v : Fin H_g → Fin W_g → Vec2) (i : Fin H_g) (j : Fin W_g) (k : Fin 2) :
    velGridEquivFeatureMap2D v i j k = v i j k := rfl
@[simp, grind =] theorem velGridEquivFeatureMap2D_symm_apply {H_g W_g : ℕ}
    (m : FeatureMap2D H_g W_g 2) (i : Fin H_g) (j : Fin W_g) (k : Fin 2) :
    (velGridEquivFeatureMap2D.symm m i j) k = m i j k := rfl

/-- Zero preservation of `velGridEquivFeatureMap2D`. -/
@[simp] theorem velGridEquivFeatureMap2D_zero {H_g W_g : ℕ} :
    velGridEquivFeatureMap2D (0 : Fin H_g → Fin W_g → Vec2) = 0 := by ext; rfl

/-- Smoothness (`ContDiff ℝ n`) of `velGridEquivFeatureMap2D`. -/
theorem contDiff_velGridEquivFeatureMap2D {H_g W_g : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (velGridEquivFeatureMap2D (H_g := H_g) (W_g := W_g)) :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
      ((contDiff_apply ℝ _ j).comp (contDiff_apply ℝ (fun _ : Fin H_g ↦ Fin W_g → Vec2) i))

/-- Smoothness (`ContDiff ℝ n`) of `velGridEquivFeatureMap2D.symm`. -/
theorem contDiff_velGridEquivFeatureMap2D_symm {H_g W_g : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (velGridEquivFeatureMap2D (H_g := H_g) (W_g := W_g)).symm :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun k ↦ (contDiff_apply ℝ _ k).comp
        ((contDiff_apply ℝ _ j).comp (contDiff_apply ℝ (fun _ : Fin H_g ↦ Fin W_g → Fin 2 → ℝ) i)))

/-- Zero-padded spatial lookup into `FeatureMap2D H_g W_g b` at integer coordinates `(r, s)`. -/
def zeroPadFetch {H_g W_g b : ℕ} (x : FeatureMap2D H_g W_g b) (r s : ℤ) (ch : Fin b) : ℝ :=
  if hr : 0 ≤ r ∧ r < H_g then
    if hs : 0 ≤ s ∧ s < W_g then x ⟨r.toNat, by omega⟩ ⟨s.toNat, by omega⟩ ch else 0
  else 0
theorem zeroPadFetch_def {H_g W_g b : ℕ} (x : FeatureMap2D H_g W_g b) (r s : ℤ) (ch : Fin b) :
    zeroPadFetch x r s ch = if hr : 0 ≤ r ∧ r < H_g then
      if hs : 0 ≤ s ∧ s < W_g then x ⟨r.toNat, by omega⟩ ⟨s.toNat, by omega⟩ ch else 0 else 0 := rfl

/-- Zero preservation of `zeroPadFetch`. -/
@[simp] theorem zeroPadFetch_zero {H_g W_g b : ℕ} (r s : ℤ) (ch : Fin b) :
    zeroPadFetch (0 : FeatureMap2D H_g W_g b) r s ch = 0 := by
  rw [zeroPadFetch_def]; split_ifs <;> rfl

/-- Additivity of `zeroPadFetch`. -/
theorem zeroPadFetch_add {H_g W_g b : ℕ} (x y : FeatureMap2D H_g W_g b) (r s : ℤ) (ch : Fin b) :
    zeroPadFetch (x + y) r s ch = zeroPadFetch x r s ch + zeroPadFetch y r s ch := by
  simp only [zeroPadFetch_def]; split_ifs <;> simp

/-- Scalar homogeneity of `zeroPadFetch`. -/
theorem zeroPadFetch_smul {H_g W_g b : ℕ} (α : ℝ) (x : FeatureMap2D H_g W_g b) (r s : ℤ)
    (ch : Fin b) : zeroPadFetch (α • x) r s ch = α * zeroPadFetch x r s ch := by
  simp only [zeroPadFetch_def]; split_ifs <;> simp

private lemma contDiff_zeroPadFetch {H_g W_g b : ℕ} {n : WithTop ℕ∞} (r s : ℤ) (ch : Fin b) :
    ContDiff ℝ n (fun x : FeatureMap2D H_g W_g b ↦ zeroPadFetch x r s ch) := by
  simp only [zeroPadFetch_def]; split_ifs with hr hs
  · exact (contDiff_apply ℝ _ ch).comp ((contDiff_apply ℝ _ ⟨s.toNat, by omega⟩).comp
      (contDiff_apply ℝ (fun _ : Fin H_g ↦ Fin W_g → Fin b → ℝ) ⟨r.toNat, by omega⟩))
  · exact contDiff_const
  · exact contDiff_const

/-- 2D convolutional layer $C^a_{b \to c}$ with filter width `a`, input `b`, and output `c`. -/
@[ext]
structure Conv2DLayer (a b c : ℕ) where
  /-- Convolutional kernel weights indexed by `(outChannel, inChannel, rowOffset, colOffset)`. -/
  weight : Fin c → Fin b → Fin a → Fin a → ℝ
  /-- Per-output-channel additive bias vector. -/
  bias : Fin c → ℝ

namespace Conv2DLayer

/-- Total scalar parameter count $c \cdot b \cdot a^2 + c$ of a `Conv2DLayer a b c`. -/
def paramCount {a b c : ℕ} (_L : Conv2DLayer a b c) : ℕ := c * b * a * a + c
theorem paramCount_def {a b c : ℕ} (L : Conv2DLayer a b c) :
    L.paramCount = c * b * a * a + c := rfl
@[simp, grind =] theorem paramCount_eq {a b c : ℕ} (L : Conv2DLayer a b c) :
    L.paramCount = c * b * a * a + c := rfl

/-- Zero-padded 2D spatial convolution evaluation with half-width centering `a / 2`. -/
def eval {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c) (x : FeatureMap2D H_g W_g b) :
    FeatureMap2D H_g W_g c := fun i j k ↦
  (∑ ch : Fin b, ∑ u : Fin a, ∑ v : Fin a, L.weight k ch u v *
    zeroPadFetch x ((i.val : ℤ) + (u.val : ℤ) - (a / 2 : ℕ))
      ((j.val : ℤ) + (v.val : ℤ) - (a / 2 : ℕ)) ch) + L.bias k
theorem eval_def {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c) (x : FeatureMap2D H_g W_g b) :
    L.eval x = fun i j k ↦
      (∑ ch : Fin b, ∑ u : Fin a, ∑ v : Fin a, L.weight k ch u v *
        zeroPadFetch x ((i.val : ℤ) + (u.val : ℤ) - (a / 2 : ℕ))
          ((j.val : ℤ) + (v.val : ℤ) - (a / 2 : ℕ)) ch) + L.bias k := rfl
@[simp, grind =] theorem eval_apply {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c)
    (x : FeatureMap2D H_g W_g b) (i : Fin H_g) (j : Fin W_g) (k : Fin c) :
    L.eval x i j k = (∑ ch : Fin b, ∑ u : Fin a, ∑ v : Fin a, L.weight k ch u v *
      zeroPadFetch x ((i.val : ℤ) + (u.val : ℤ) - (a / 2 : ℕ))
        ((j.val : ℤ) + (v.val : ℤ) - (a / 2 : ℕ)) ch) + L.bias k := rfl

/-- Activated 2D convolutional layer applying scalar activation $\sigma$ pointwise after `eval`. -/
def evalAct {a b c H_g W_g : ℕ} (σ : ℝ → ℝ) (L : Conv2DLayer a b c)
    (x : FeatureMap2D H_g W_g b) : FeatureMap2D H_g W_g c := fun i j k ↦ σ (L.eval x i j k)
theorem evalAct_def {a b c H_g W_g : ℕ} (σ : ℝ → ℝ) (L : Conv2DLayer a b c)
    (x : FeatureMap2D H_g W_g b) : L.evalAct σ x = fun i j k ↦ σ (L.eval x i j k) := rfl
@[simp, grind =] theorem evalAct_apply {a b c H_g W_g : ℕ} (σ : ℝ → ℝ) (L : Conv2DLayer a b c)
    (x : FeatureMap2D H_g W_g b) (i : Fin H_g) (j : Fin W_g) (k : Fin c) :
    L.evalAct σ x i j k = σ (L.eval x i j k) := rfl

/-- Under the identity activation `id`, `Conv2DLayer.evalAct` reduces to `Conv2DLayer.eval`. -/
@[simp] theorem evalAct_id {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c)
    (x : FeatureMap2D H_g W_g b) : L.evalAct id x = L.eval x := rfl

/-- With zero kernel weights, `Conv2DLayer.eval` outputs the channel bias `bias k`. -/
theorem eval_zero_weight (a : ℕ) {b c H_g W_g : ℕ} (bias : Fin c → ℝ)
    (x : FeatureMap2D H_g W_g b) (i : Fin H_g) (j : Fin W_g) (k : Fin c) :
    (Conv2DLayer.mk (a := a) 0 bias).eval x i j k = bias k := by simp [eval_apply]

/-- On the zero input feature map, `Conv2DLayer.eval` outputs `L.bias k`. -/
theorem eval_zero_input {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c)
    (i : Fin H_g) (j : Fin W_g) (k : Fin c) :
    L.eval (0 : FeatureMap2D H_g W_g b) i j k = L.bias k := by simp [eval_apply]

/-- Zero preservation for `Conv2DLayer.evalAct` when $\sigma(0) = 0$ and `L.bias = 0`. -/
theorem evalAct_zero_input_of_bias_zero {a b c H_g W_g : ℕ} {σ : ℝ → ℝ} (hσ : σ 0 = 0)
    {L : Conv2DLayer a b c} (hb : L.bias = 0) : L.evalAct σ (0 : FeatureMap2D H_g W_g b) = 0 := by
  ext i j k; simp [evalAct_apply, hb, hσ]

/-- Additivity of bias-free `Conv2DLayer.eval`. -/
theorem eval_add_of_bias_zero {a b c H_g W_g : ℕ} {L : Conv2DLayer a b c} (hb : L.bias = 0)
    (x y : FeatureMap2D H_g W_g b) : L.eval (x + y) = L.eval x + L.eval y := by
  ext i j k; simp only [eval_apply, hb, Pi.zero_apply, add_zero, zeroPadFetch_add, mul_add,
    Finset.sum_add_distrib, Pi.add_apply]

/-- Scalar homogeneity of bias-free `Conv2DLayer.eval`. -/
theorem eval_smul_of_bias_zero {a b c H_g W_g : ℕ} {L : Conv2DLayer a b c} (hb : L.bias = 0)
    (α : ℝ) (x : FeatureMap2D H_g W_g b) : L.eval (α • x) = α • L.eval x := by
  ext i j k
  simp only [eval_apply, hb, Pi.zero_apply, add_zero, zeroPadFetch_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ch _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Affinity of `Conv2DLayer.eval` on affine combinations $\alpha x + (1 - \alpha) y$. -/
theorem eval_affine_comb {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c)
    (α : ℝ) (x y : FeatureMap2D H_g W_g b) :
    L.eval (α • x + (1 - α) • y) = α • L.eval x + (1 - α) • L.eval y := by
  let L0 : Conv2DLayer a b c := ⟨L.weight, 0⟩
  have hrel : ∀ z : FeatureMap2D H_g W_g b, L.eval z = L0.eval z + fun _ _ k ↦ L.bias k := by
    intro z; ext i j k; simp [eval_apply, L0]
  ext i j k; simp only [hrel, eval_add_of_bias_zero (L := L0) rfl,
    eval_smul_of_bias_zero (L := L0) rfl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Channelwise weight matrix of a $1 \times 1$ convolutional layer `Conv2DLayer 1 b c`. -/
def toMatrix1x1 {b c : ℕ} (L : Conv2DLayer 1 b c) : Matrix (Fin c) (Fin b) ℝ :=
  Matrix.of fun k ch ↦ L.weight k ch 0 0
theorem toMatrix1x1_def {b c : ℕ} (L : Conv2DLayer 1 b c) :
    L.toMatrix1x1 = Matrix.of fun k ch ↦ L.weight k ch 0 0 := rfl
@[simp, grind =] theorem toMatrix1x1_apply {b c : ℕ} (L : Conv2DLayer 1 b c)
    (k : Fin c) (ch : Fin b) : L.toMatrix1x1 k ch = L.weight k ch 0 0 := rfl

/-- Evaluating a $1 \times 1$ convolutional layer at pixel `(i, j)` coincides with realizing the
single-layer affine network `NeuralNetwork.ANN.affineANN L.toMatrix1x1 L.bias` on `x i j`. -/
theorem eval_one_eq_realize_affineANN {b c H_g W_g : ℕ} (L : Conv2DLayer 1 b c)
    (σ : ℝ → ℝ) (x : FeatureMap2D H_g W_g b) (i : Fin H_g) (j : Fin W_g) :
    L.eval x i j = (NeuralNetwork.ANN.affineANN L.toMatrix1x1 L.bias).realize σ (x i j) := by
  ext k; rw [eval_apply, NeuralNetwork.ANN.realize_affineANN, Pi.add_apply, Matrix.mulVec,
    dotProduct]
  congr 1; refine Finset.sum_congr rfl fun ch _ ↦ ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_one, toMatrix1x1_apply, zeroPadFetch_def]
  have hr : 0 ≤ ((i.val : ℤ) + ((0 : Fin 1).val : ℤ) - (1 / 2 : ℕ)) ∧
      ((i.val : ℤ) + ((0 : Fin 1).val : ℤ) - (1 / 2 : ℕ)) < H_g := by simp
  have hs : 0 ≤ ((j.val : ℤ) + ((0 : Fin 1).val : ℤ) - (1 / 2 : ℕ)) ∧
      ((j.val : ℤ) + ((0 : Fin 1).val : ℤ) - (1 / 2 : ℕ)) < W_g := by simp
  rw [dite_eq_left hr, dite_eq_left hs]; congr 2

/-- Smoothness (`ContDiff ℝ n`) of the affine 2D convolution operator `Conv2DLayer.eval`. -/
theorem contDiff_eval {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c) {n : WithTop ℕ∞} :
    ContDiff ℝ n (L.eval (H_g := H_g) (W_g := W_g)) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun k ↦ ?_
  exact (ContDiff.sum fun ch _ ↦ ContDiff.sum fun u _ ↦ ContDiff.sum fun v _ ↦
    contDiff_const.mul (contDiff_zeroPadFetch _ _ ch)).add contDiff_const

/-- Smoothness (`ContDiff ℝ n`) of `Conv2DLayer.evalAct σ` for any $C^n$ activation $\sigma$. -/
theorem contDiff_evalAct {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c)
    {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ) :
    ContDiff ℝ n (L.evalAct σ (H_g := H_g) (W_g := W_g)) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun k ↦ ?_
  exact hσ.comp ((contDiff_apply ℝ _ k).comp
    ((contDiff_apply ℝ _ j).comp ((contDiff_apply ℝ _ i).comp L.contDiff_eval)))

private theorem contDiff_real_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  rw [show Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- $C^\infty$ smoothness of `Conv2DLayer.evalAct Real.tanh`. -/
theorem contDiff_evalAct_tanh {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c) :
    ContDiff ℝ ∞ (L.evalAct Real.tanh (H_g := H_g) (W_g := W_g)) :=
  L.contDiff_evalAct contDiff_real_tanh

/-- $C^\infty$ smoothness of `Conv2DLayer.evalAct id`. -/
theorem contDiff_evalAct_id {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c) :
    ContDiff ℝ ∞ (L.evalAct id (H_g := H_g) (W_g := W_g)) := L.contDiff_evalAct contDiff_id

/-- Continuity of `Conv2DLayer.evalAct NeuralNetwork.relu`. -/
theorem continuous_evalAct_relu {a b c H_g W_g : ℕ} (L : Conv2DLayer a b c) :
    Continuous (L.evalAct NeuralNetwork.relu (H_g := H_g) (W_g := W_g)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  exact NeuralNetwork.continuous_relu.comp ((continuous_apply k).comp
    ((continuous_apply j).comp ((continuous_apply i).comp (L.contDiff_eval (n := 1)).continuous)))

end Conv2DLayer

/-- Skip-connection channel concatenation merging `c₁` and `c₂` channels into `c₁ + c₂`. -/
def concatChannels {H_g W_g c₁ c₂ : ℕ}
    (x : FeatureMap2D H_g W_g c₁) (y : FeatureMap2D H_g W_g c₂) :
    FeatureMap2D H_g W_g (c₁ + c₂) := fun i j ↦ Fin.addCases (x i j) (y i j)
theorem concatChannels_def {H_g W_g c₁ c₂ : ℕ}
    (x : FeatureMap2D H_g W_g c₁) (y : FeatureMap2D H_g W_g c₂) :
    concatChannels x y = fun i j ↦ Fin.addCases (x i j) (y i j) := rfl
@[simp, grind =] theorem concatChannels_castAdd {H_g W_g c₁ c₂ : ℕ}
    (x : FeatureMap2D H_g W_g c₁) (y : FeatureMap2D H_g W_g c₂) (i : Fin H_g) (j : Fin W_g)
    (k : Fin c₁) :
    concatChannels x y i j (Fin.castAdd c₂ k) = x i j k := by simp [concatChannels_def]
@[simp, grind =] theorem concatChannels_natAdd {H_g W_g c₁ c₂ : ℕ}
    (x : FeatureMap2D H_g W_g c₁) (y : FeatureMap2D H_g W_g c₂) (i : Fin H_g) (j : Fin W_g)
    (k : Fin c₂) :
    concatChannels x y i j (Fin.natAdd c₁ k) = y i j k := by simp [concatChannels_def]

/-- Zero preservation of `concatChannels`. -/
@[simp] theorem concatChannels_zero {H_g W_g c₁ c₂ : ℕ} :
    concatChannels (0 : FeatureMap2D H_g W_g c₁) (0 : FeatureMap2D H_g W_g c₂) = 0 := by
  ext i j k; refine k.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma contDiff_concatChannels_comp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {H_g W_g c₁ c₂ : ℕ} {n : WithTop ℕ∞}
    {f : α → FeatureMap2D H_g W_g c₁} {g : α → FeatureMap2D H_g W_g c₂}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun z ↦ concatChannels (f z) (g z)) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun k ↦ ?_
  refine k.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_)
  · simp only [concatChannels_castAdd]
    exact (contDiff_apply ℝ _ k₁).comp
      ((contDiff_apply ℝ _ j).comp ((contDiff_apply ℝ _ i).comp hf))
  · simp only [concatChannels_natAdd]
    exact (contDiff_apply ℝ _ k₂).comp
      ((contDiff_apply ℝ _ j).comp ((contDiff_apply ℝ _ i).comp hg))

/-- $2 \times 2$ non-overlapping spatial average pooling downsampling `(2 * H_g) × (2 * W_g)` to
`H_g × W_g`. -/
def pool2x2 {H_g W_g c : ℕ} (x : FeatureMap2D (2 * H_g) (2 * W_g) c) : FeatureMap2D H_g W_g c :=
  fun i j k ↦ (1 / 4 : ℝ) *
    (x ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ k +
      x ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k +
      x ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ k +
      x ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k)
theorem pool2x2_def {H_g W_g c : ℕ} (x : FeatureMap2D (2 * H_g) (2 * W_g) c) :
    pool2x2 x = fun i j k ↦ (1 / 4 : ℝ) *
      (x ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ k +
        x ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k +
        x ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ k +
        x ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k) := rfl
@[simp, grind =] theorem pool2x2_apply {H_g W_g c : ℕ} (x : FeatureMap2D (2 * H_g) (2 * W_g) c)
    (i : Fin H_g) (j : Fin W_g) (k : Fin c) :
    pool2x2 x i j k = (1 / 4 : ℝ) *
      (x ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ k +
        x ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k +
        x ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ k +
        x ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ k) := rfl

/-- Zero preservation of `pool2x2`. -/
@[simp] theorem pool2x2_zero {H_g W_g c : ℕ} :
    pool2x2 (0 : FeatureMap2D (2 * H_g) (2 * W_g) c) = 0 := by ext; simp [pool2x2_apply]

/-- Smoothness (`ContDiff ℝ n`) of `pool2x2`. -/
theorem contDiff_pool2x2 {H_g W_g c : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (pool2x2 (H_g := H_g) (W_g := W_g) (c := c)) := by
  have proj : ∀ (r : Fin (2 * H_g)) (s : Fin (2 * W_g)) (k : Fin c),
      ContDiff ℝ n (fun x : FeatureMap2D (2 * H_g) (2 * W_g) c ↦ x r s k) := fun r s k ↦
    (contDiff_apply ℝ _ k).comp ((contDiff_apply ℝ _ s).comp
      (contDiff_apply ℝ (fun _ : Fin (2 * H_g) ↦ Fin (2 * W_g) → Fin c → ℝ) r))
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun k ↦ ?_
  exact contDiff_const.mul (((proj _ _ k).add (proj _ _ k)).add (proj _ _ k) |>.add (proj _ _ k))

/-- $2 \times 2$ nearest-neighbor spatial upsampling. -/
def upsample2x2 {H_g W_g c : ℕ} (x : FeatureMap2D H_g W_g c) :
    FeatureMap2D (2 * H_g) (2 * W_g) c :=
  fun i j k ↦ x ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ k
theorem upsample2x2_def {H_g W_g c : ℕ} (x : FeatureMap2D H_g W_g c) :
    upsample2x2 x = fun i j k ↦ x ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ k := rfl
@[simp, grind =] theorem upsample2x2_apply {H_g W_g c : ℕ} (x : FeatureMap2D H_g W_g c)
    (i : Fin (2 * H_g)) (j : Fin (2 * W_g)) (k : Fin c) :
    upsample2x2 x i j k = x ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ k := rfl

/-- Zero preservation of `upsample2x2`. -/
@[simp] theorem upsample2x2_zero {H_g W_g c : ℕ} :
    upsample2x2 (0 : FeatureMap2D H_g W_g c) = 0 := by ext; simp [upsample2x2_apply]

/-- Smoothness (`ContDiff ℝ n`) of `upsample2x2`. -/
theorem contDiff_upsample2x2 {H_g W_g c : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (upsample2x2 (H_g := H_g) (W_g := W_g) (c := c)) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun k ↦ ?_
  exact (contDiff_apply ℝ _ k).comp ((contDiff_apply ℝ _ ⟨j.val / 2, by omega⟩).comp
    (contDiff_apply ℝ (fun _ : Fin H_g ↦ Fin W_g → Fin c → ℝ) ⟨i.val / 2, by omega⟩))

/-- `pool2x2` is a left inverse to `upsample2x2` on any coarse feature map. -/
@[simp] theorem pool2x2_upsample2x2 {H_g W_g c : ℕ} (x : FeatureMap2D H_g W_g c) :
    pool2x2 (upsample2x2 x) = x := by
  ext i j k; rw [pool2x2_apply]
  have hi0 : (⟨(2 * i.val) / 2, by omega⟩ : Fin H_g) = i := by apply Fin.ext; dsimp; omega
  have hi1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin H_g) = i := by apply Fin.ext; dsimp; omega
  have hj0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin W_g) = j := by apply Fin.ext; dsimp; omega
  have hj1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin W_g) = j := by apply Fin.ext; dsimp; omega
  simp only [upsample2x2_apply, hi0, hi1, hj0, hj1]; ring

/-- 2D U-Net architecture mapping `(2 * H_g) × (2 * W_g)` 2-channel velocity grids to 2-channel
correction grids via encoder, pooling, bottleneck, upsampling, skip concatenation, decoder, and
linear readout. -/
@[ext]
structure UNet2D (H_g W_g a_enc a_bot a_dec a_out c_enc c_bot c_dec : ℕ) where
  /-- Encoder block $C^{a_{\mathrm{enc}}}_{2 \to c_{\mathrm{enc}}}$. -/
  encConv : Conv2DLayer a_enc 2 c_enc
  /-- Bottleneck block $C^{a_{\mathrm{bot}}}_{c_{\mathrm{enc}} \to c_{\mathrm{bot}}}$. -/
  botConv : Conv2DLayer a_bot c_enc c_bot
  /-- Decoder block $C^{a_{\mathrm{dec}}}_{(c_{\mathrm{enc}} + c_{\mathrm{bot}}) \to
  c_{\mathrm{dec}}}$. -/
  decConv : Conv2DLayer a_dec (c_enc + c_bot) c_dec
  /-- Linear output readout block $C^{a_{\mathrm{out}}}_{c_{\mathrm{dec}} \to 2}$. -/
  outConv : Conv2DLayer a_out c_dec 2

namespace UNet2D

section UNetOps

variable {H_g W_g a_enc a_bot a_dec a_out c_enc c_bot c_dec : ℕ}
  (unet : UNet2D H_g W_g a_enc a_bot a_dec a_out c_enc c_bot c_dec)

/-- Total trainable scalar parameter count of a `UNet2D`. -/
def paramCount : ℕ :=
  unet.encConv.paramCount + unet.botConv.paramCount +
    unet.decConv.paramCount + unet.outConv.paramCount
theorem paramCount_def :
    unet.paramCount =
      unet.encConv.paramCount + unet.botConv.paramCount +
        unet.decConv.paramCount + unet.outConv.paramCount := rfl
@[simp, grind =] theorem paramCount_eq :
    unet.paramCount =
      (c_enc * 2 * a_enc * a_enc + c_enc) + (c_bot * c_enc * a_bot * a_bot + c_bot) +
        (c_dec * (c_enc + c_bot) * a_dec * a_dec + c_dec) + (2 * c_dec * a_out * a_out + 2) := rfl

/-- Feature-map forward pass of `UNet2D` with hidden-layer activation $\sigma$. -/
def eval (σ : ℝ → ℝ) (x : FeatureMap2D (2 * H_g) (2 * W_g) 2) :
    FeatureMap2D (2 * H_g) (2 * W_g) 2 :=
  let enc := unet.encConv.evalAct σ x
  let bot := unet.botConv.evalAct σ (pool2x2 enc)
  unet.outConv.eval (unet.decConv.evalAct σ (concatChannels enc (upsample2x2 bot)))
theorem eval_def (σ : ℝ → ℝ) (x : FeatureMap2D (2 * H_g) (2 * W_g) 2) :
    unet.eval σ x =
      unet.outConv.eval (unet.decConv.evalAct σ
        (concatChannels (unet.encConv.evalAct σ x)
          (upsample2x2 (unet.botConv.evalAct σ (pool2x2 (unet.encConv.evalAct σ x)))))) := rfl

/-- Velocity-grid forward pass of `UNet2D` on `Fin (2 * H_g) → Fin (2 * W_g) → Vec2`. -/
def evalVelGrid (σ : ℝ → ℝ) (zStar : Fin (2 * H_g) → Fin (2 * W_g) → Vec2) :
    Fin (2 * H_g) → Fin (2 * W_g) → Vec2 :=
  velGridEquivFeatureMap2D.symm (unet.eval σ (velGridEquivFeatureMap2D zStar))
theorem evalVelGrid_def (σ : ℝ → ℝ) (zStar : Fin (2 * H_g) → Fin (2 * W_g) → Vec2) :
    unet.evalVelGrid σ zStar =
      velGridEquivFeatureMap2D.symm (unet.eval σ (velGridEquivFeatureMap2D zStar)) := rfl

/-- Smoothness (`ContDiff ℝ n`) of `UNet2D.eval σ` for any $C^n$ activation $\sigma$. -/
theorem contDiff_eval {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ) :
    ContDiff ℝ n (unet.eval σ) := by
  have henc := unet.encConv.contDiff_evalAct (H_g := 2 * H_g) (W_g := 2 * W_g) hσ
  have hbot := (unet.botConv.contDiff_evalAct (H_g := H_g) (W_g := W_g) hσ).comp
    (contDiff_pool2x2.comp henc)
  exact unet.outConv.contDiff_eval.comp ((unet.decConv.contDiff_evalAct hσ).comp
    (contDiff_concatChannels_comp henc (contDiff_upsample2x2.comp hbot)))

/-- Smoothness (`ContDiff ℝ n`) of `UNet2D.evalVelGrid σ` for any $C^n$ activation $\sigma$. -/
theorem contDiff_evalVelGrid {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ) :
    ContDiff ℝ n (unet.evalVelGrid σ) :=
  contDiff_velGridEquivFeatureMap2D_symm.comp
    ((unet.contDiff_eval hσ).comp contDiff_velGridEquivFeatureMap2D)

/-- $C^\infty$ smoothness of `UNet2D.evalVelGrid Real.tanh`. -/
theorem contDiff_evalVelGrid_tanh : ContDiff ℝ ∞ (unet.evalVelGrid Real.tanh) :=
  unet.contDiff_evalVelGrid Conv2DLayer.contDiff_real_tanh

/-- Shift the output readout bias of a `UNet2D` by a spatially constant vector `f_const : Vec2`. -/
def shiftOutBias (f_const : Vec2) : UNet2D H_g W_g a_enc a_bot a_dec a_out c_enc c_bot c_dec :=
  { unet with outConv := { unet.outConv with bias := fun k ↦ unet.outConv.bias k + f_const k } }
theorem shiftOutBias_def (f_const : Vec2) :
    unet.shiftOutBias f_const =
      { unet with
        outConv := { unet.outConv with bias := fun k ↦ unet.outConv.bias k + f_const k } } := rfl
@[simp, grind =] theorem shiftOutBias_encConv (f_const : Vec2) :
    (unet.shiftOutBias f_const).encConv = unet.encConv := rfl
@[simp, grind =] theorem shiftOutBias_botConv (f_const : Vec2) :
    (unet.shiftOutBias f_const).botConv = unet.botConv := rfl
@[simp, grind =] theorem shiftOutBias_decConv (f_const : Vec2) :
    (unet.shiftOutBias f_const).decConv = unet.decConv := rfl
@[simp, grind =] theorem shiftOutBias_outConv (f_const : Vec2) :
    (unet.shiftOutBias f_const).outConv =
      { unet.outConv with bias := fun k ↦ unet.outConv.bias k + f_const k } := rfl

/-- Shifting the output readout bias of `UNet2D` by `f_const` adds `f_const` at every grid cell of
the evaluated velocity field. -/
@[simp] theorem evalVelGrid_shiftOutBias (f_const : Vec2) (σ : ℝ → ℝ)
    (zStar : Fin (2 * H_g) → Fin (2 * W_g) → Vec2) (i : Fin (2 * H_g)) (j : Fin (2 * W_g)) :
    (unet.shiftOutBias f_const).evalVelGrid σ zStar i j =
      unet.evalVelGrid σ zStar i j + f_const := by
  ext k; simp only [evalVelGrid_def, velGridEquivFeatureMap2D_symm_apply, eval_def,
    shiftOutBias_encConv, shiftOutBias_botConv, shiftOutBias_decConv, shiftOutBias_outConv,
    Conv2DLayer.eval_apply, PiLp.add_apply, add_assoc]

/-- Shifting the output readout bias of `UNet2D` by `f_const` makes `spinnOperatorStep` realize
`spinnKnownForcingOperatorStep` with spatially constant forcing `f_const`. -/
theorem spinnOperatorStep_shiftOutBias_eq_knownForcing (dt : ℝ) (f_const : Vec2) (σ : ℝ → ℝ)
    (zStar : Fin (2 * H_g) → Fin (2 * W_g) → Vec2) :
    spinnOperatorStep dt ((unet.shiftOutBias f_const).evalVelGrid σ) zStar =
      spinnKnownForcingOperatorStep dt (unet.evalVelGrid σ) (fun _ _ ↦ f_const) zStar := by
  ext i j k; simp only [spinnOperatorStep_apply, spinnKnownForcingOperatorStep_apply, Pi.add_apply,
    Pi.smul_apply, evalVelGrid_shiftOutBias, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

end UNetOps
end UNet2D

/-- Concrete nontrivial U-Net instance on $64 \times 64$ (`2 * 32` by `2 * 32`) velocity grids. -/
def unet64Benchmark : UNet2D 32 32 3 3 3 1 16 32 16 where
  encConv := { weight := fun _ _ _ _ ↦ 1, bias := 0 }
  botConv := { weight := fun _ _ _ _ ↦ 1, bias := 0 }
  decConv := { weight := fun _ _ _ _ ↦ 1, bias := 0 }
  outConv := { weight := fun _ _ _ _ ↦ 1, bias := fun k ↦ if k = 0 then 1 else -1 }
theorem unet64Benchmark_def :
    unet64Benchmark =
      { encConv := { weight := fun _ _ _ _ ↦ 1, bias := 0 }
        botConv := { weight := fun _ _ _ _ ↦ 1, bias := 0 }
        decConv := { weight := fun _ _ _ _ ↦ 1, bias := 0 }
        outConv := { weight := fun _ _ _ _ ↦ 1, bias := fun k ↦ if k = 0 then 1 else -1 } } := rfl

/-- Exact parameter count (`11906 > 0`), $C^\infty$ smoothness, and nontriviality of
`unet64Benchmark`. -/
theorem unet64Benchmark_spec : unet64Benchmark.paramCount = 11906 ∧
    0 < unet64Benchmark.paramCount ∧ ContDiff ℝ ∞ (unet64Benchmark.evalVelGrid Real.tanh) ∧
    unet64Benchmark.evalVelGrid Real.tanh 0 0 0 ≠ 0 := by
  have hcnt : unet64Benchmark.paramCount = 11906 := rfl
  refine ⟨hcnt, by omega, unet64Benchmark.contDiff_evalVelGrid_tanh, fun hzero ↦ ?_⟩
  have henc0 := Conv2DLayer.evalAct_zero_input_of_bias_zero (H_g := 64) (W_g := 64)
    Real.tanh_zero (L := unet64Benchmark.encConv) rfl
  have hbot0 := Conv2DLayer.evalAct_zero_input_of_bias_zero (H_g := 32) (W_g := 32)
    Real.tanh_zero (L := unet64Benchmark.botConv) rfl
  have hdec0 := Conv2DLayer.evalAct_zero_input_of_bias_zero (H_g := 64) (W_g := 64)
    Real.tanh_zero (L := unet64Benchmark.decConv) rfl
  have hout : unet64Benchmark.evalVelGrid Real.tanh 0 0 0 0 = 1 := by
    rw [UNet2D.evalVelGrid_def, velGridEquivFeatureMap2D_symm_apply, UNet2D.eval_def,
      velGridEquivFeatureMap2D_zero, henc0, pool2x2_zero, hbot0, upsample2x2_zero,
      concatChannels_zero, hdec0, Conv2DLayer.eval_zero_input]; simp [unet64Benchmark_def]
  have hc0 := congrArg (fun w : Vec2 ↦ w 0) hzero
  rw [hout, PiLp.zero_apply] at hc0; exact one_ne_zero hc0

end Conv2DAndUNet

/-! ### 2. SPINN Training Loss, Optimal Gain Selection, and Adam Hyperparameters -/

section LossAlgorithmAndAdam

/-- Continuous-space single-step SPINN training loss combining coarse cell-average data misfit and
weighted squared $L^2(\Omega)$ divergence penalty. -/
def spinnStepLoss (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2) (lam : ℝ)
    (Y_t : Fin N → Vec2) (z_next : Vec2 → Vec2) : ℝ :=
  (∑ j : Fin N, ‖Y_t j - vecDomainCellAvg Ω cells z_next j‖ ^ 2) +
    lam * ∫ x in Ω, (TauCeti.PDE.pointwiseDiv z_next x) ^ 2
theorem spinnStepLoss_def (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2) (lam : ℝ)
    (Y_t : Fin N → Vec2) (z_next : Vec2 → Vec2) : spinnStepLoss Ω cells lam Y_t z_next =
      (∑ j : Fin N, ‖Y_t j - vecDomainCellAvg Ω cells z_next j‖ ^ 2) +
        lam * ∫ x in Ω, (TauCeti.PDE.pointwiseDiv z_next x) ^ 2 := rfl
@[simp, grind =] theorem spinnStepLoss_apply (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (lam : ℝ) (Y_t : Fin N → Vec2) (z_next : Vec2 → Vec2) : spinnStepLoss Ω cells lam Y_t z_next =
      (∑ j : Fin N, ‖Y_t j - vecDomainCellAvg Ω cells z_next j‖ ^ 2) +
        lam * ∫ x in Ω, (TauCeti.PDE.pointwiseDiv z_next x) ^ 2 := rfl

/-- Multi-step continuous-space SPINN training objective over `t : Fin T` on `z (t.val + 1)`. -/
def spinnLoss (Ω : Set Vec2) {N T : ℕ} (cells : Fin N → Set Vec2) (lam : ℝ)
    (Y : Fin T → Fin N → Vec2) (z : ℕ → Vec2 → Vec2) : ℝ :=
  ∑ t : Fin T, spinnStepLoss Ω cells lam (Y t) (z (t.val + 1))
theorem spinnLoss_def (Ω : Set Vec2) {N T : ℕ} (cells : Fin N → Set Vec2) (lam : ℝ)
    (Y : Fin T → Fin N → Vec2) (z : ℕ → Vec2 → Vec2) :
    spinnLoss Ω cells lam Y z = ∑ t : Fin T, spinnStepLoss Ω cells lam (Y t) (z (t.val + 1)) := rfl
@[simp, grind =] theorem spinnLoss_apply (Ω : Set Vec2) {N T : ℕ} (cells : Fin N → Set Vec2)
    (lam : ℝ) (Y : Fin T → Fin N → Vec2) (z : ℕ → Vec2 → Vec2) :
    spinnLoss Ω cells lam Y z = ∑ t : Fin T, spinnStepLoss Ω cells lam (Y t) (z (t.val + 1)) := rfl

/-- Discrete-grid single-step SPINN training loss using `centralDiv dx` on `Fin K × Fin K`. -/
def discreteSpinnStepLoss (Ω : Set Vec2) {N K : ℕ} (cells : Fin N → Set Vec2)
    (grid : Fin K → Fin K → Vec2) (dx lam : ℝ) (Y_t : Fin N → Vec2) (z_next : Vec2 → Vec2) : ℝ :=
  (∑ j : Fin N, ‖Y_t j - vecDomainCellAvg Ω cells z_next j‖ ^ 2) +
    lam * ∑ r : Fin K, ∑ s : Fin K, (centralDiv dx z_next (grid r s)) ^ 2
theorem discreteSpinnStepLoss_def (Ω : Set Vec2) {N K : ℕ} (cells : Fin N → Set Vec2)
    (grid : Fin K → Fin K → Vec2) (dx lam : ℝ) (Y_t : Fin N → Vec2) (z_next : Vec2 → Vec2) :
    discreteSpinnStepLoss Ω cells grid dx lam Y_t z_next =
      (∑ j : Fin N, ‖Y_t j - vecDomainCellAvg Ω cells z_next j‖ ^ 2) +
        lam * ∑ r : Fin K, ∑ s : Fin K, (centralDiv dx z_next (grid r s)) ^ 2 := rfl
@[simp, grind =] theorem discreteSpinnStepLoss_apply (Ω : Set Vec2) {N K : ℕ}
    (cells : Fin N → Set Vec2) (grid : Fin K → Fin K → Vec2) (dx lam : ℝ)
    (Y_t : Fin N → Vec2) (z_next : Vec2 → Vec2) :
    discreteSpinnStepLoss Ω cells grid dx lam Y_t z_next =
      (∑ j : Fin N, ‖Y_t j - vecDomainCellAvg Ω cells z_next j‖ ^ 2) +
        lam * ∑ r : Fin K, ∑ s : Fin K, (centralDiv dx z_next (grid r s)) ^ 2 := rfl

/-- Multi-step discrete-grid SPINN training objective over `t : Fin T` on `z (t.val + 1)`. -/
def discreteSpinnLoss (Ω : Set Vec2) {N K T : ℕ} (cells : Fin N → Set Vec2)
    (grid : Fin K → Fin K → Vec2) (dx lam : ℝ) (Y : Fin T → Fin N → Vec2) (z : ℕ → Vec2 → Vec2) :
    ℝ := ∑ t : Fin T, discreteSpinnStepLoss Ω cells grid dx lam (Y t) (z (t.val + 1))
theorem discreteSpinnLoss_def (Ω : Set Vec2) {N K T : ℕ} (cells : Fin N → Set Vec2)
    (grid : Fin K → Fin K → Vec2) (dx lam : ℝ) (Y : Fin T → Fin N → Vec2) (z : ℕ → Vec2 → Vec2) :
    discreteSpinnLoss Ω cells grid dx lam Y z =
      ∑ t : Fin T, discreteSpinnStepLoss Ω cells grid dx lam (Y t) (z (t.val + 1)) := rfl
@[simp, grind =] theorem discreteSpinnLoss_apply (Ω : Set Vec2) {N K T : ℕ}
    (cells : Fin N → Set Vec2) (grid : Fin K → Fin K → Vec2) (dx lam : ℝ)
    (Y : Fin T → Fin N → Vec2) (z : ℕ → Vec2 → Vec2) : discreteSpinnLoss Ω cells grid dx lam Y z =
      ∑ t : Fin T, discreteSpinnStepLoss Ω cells grid dx lam (Y t) (z (t.val + 1)) := rfl

/-- Nonnegativity of `spinnStepLoss` for $\lambda \ge 0$. -/
theorem spinnStepLoss_nonneg {Ω : Set Vec2} {N : ℕ} {cells : Fin N → Set Vec2} {lam : ℝ}
    (hlam : 0 ≤ lam) (Y_t : Fin N → Vec2) (z_next : Vec2 → Vec2) :
    0 ≤ spinnStepLoss Ω cells lam Y_t z_next :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Nonnegativity of `spinnLoss` for $\lambda \ge 0$. -/
theorem spinnLoss_nonneg {Ω : Set Vec2} {N T : ℕ} {cells : Fin N → Set Vec2} {lam : ℝ}
    (hlam : 0 ≤ lam) (Y : Fin T → Fin N → Vec2) (z : ℕ → Vec2 → Vec2) :
    0 ≤ spinnLoss Ω cells lam Y z :=
  Finset.sum_nonneg fun t _ ↦ spinnStepLoss_nonneg hlam (Y t) (z (t.val + 1))

/-- Nonnegativity of `discreteSpinnStepLoss` for $\lambda \ge 0$. -/
theorem discreteSpinnStepLoss_nonneg {Ω : Set Vec2} {N K : ℕ} {cells : Fin N → Set Vec2}
    {grid : Fin K → Fin K → Vec2} {dx lam : ℝ} (hlam : 0 ≤ lam) (Y_t : Fin N → Vec2)
    (z_next : Vec2 → Vec2) : 0 ≤ discreteSpinnStepLoss Ω cells grid dx lam Y_t z_next :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Nonnegativity of `discreteSpinnLoss` for $\lambda \ge 0$. -/
theorem discreteSpinnLoss_nonneg {Ω : Set Vec2} {N K T : ℕ} {cells : Fin N → Set Vec2}
    {grid : Fin K → Fin K → Vec2} {dx lam : ℝ} (hlam : 0 ≤ lam) (Y : Fin T → Fin N → Vec2)
    (z : ℕ → Vec2 → Vec2) : 0 ≤ discreteSpinnLoss Ω cells grid dx lam Y z :=
  Finset.sum_nonneg fun t _ ↦ discreteSpinnStepLoss_nonneg hlam (Y t) (z (t.val + 1))

private lemma sum_data_misfit_eq_zero_iff {Ω : Set Vec2} {N : ℕ} {cells : Fin N → Set Vec2}
    {Y_t : Fin N → Vec2} {w : Vec2 → Vec2} :
    (∑ j : Fin N, ‖Y_t j - vecDomainCellAvg Ω cells w j‖ ^ 2) = 0 ↔
      ∀ j : Fin N, vecDomainCellAvg Ω cells w j = Y_t j := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]; refine forall_congr' fun j ↦ ?_
  simp only [Finset.mem_univ, forall_true_left]
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- For $\lambda > 0$, `discreteSpinnLoss` vanishes if and only if at every step $t + 1$ all cell
averages match `Y t` and `centralDiv dx` vanishes at every grid node `(r, s)`. -/
theorem discreteSpinnLoss_eq_zero_iff {Ω : Set Vec2} {N K T : ℕ} {cells : Fin N → Set Vec2}
    {grid : Fin K → Fin K → Vec2} {dx lam : ℝ} (hlam : 0 < lam) {Y : Fin T → Fin N → Vec2}
    {z : ℕ → Vec2 → Vec2} : discreteSpinnLoss Ω cells grid dx lam Y z = 0 ↔
      ∀ t : Fin T, (∀ j : Fin N, vecDomainCellAvg Ω cells (z (t.val + 1)) j = Y t j) ∧
        ∀ r s : Fin K, centralDiv dx (z (t.val + 1)) (grid r s) = 0 := by
  rw [discreteSpinnLoss_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun t _ ↦ discreteSpinnStepLoss_nonneg hlam.le (Y t) (z (t.val + 1)))]
  refine forall_congr' fun t ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, discreteSpinnStepLoss_apply]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    mul_eq_zero, or_iff_right hlam.ne', sum_data_misfit_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine and_congr Iff.rfl (forall_congr' fun _ ↦ ?_)
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall_congr' fun _ ↦ sq_eq_zero_iff

/-- On an open domain $\Omega$ with $\lambda > 0$ and continuous, square-integrable divergences on
$\Omega$, `spinnLoss` vanishes if and only if all cell averages match `Y t` and `pointwiseDiv`
vanishes everywhere on $\Omega$ at every step $t + 1$. -/
theorem spinnLoss_eq_zero_iff {Ω : Set Vec2} {N T : ℕ} {cells : Fin N → Set Vec2} {lam : ℝ}
    (hΩ : IsOpen Ω) (hlam : 0 < lam) {Y : Fin T → Fin N → Vec2} {z : ℕ → Vec2 → Vec2}
    (hint : ∀ t : Fin T, IntegrableOn (fun x ↦ (TauCeti.PDE.pointwiseDiv (z (t.val + 1)) x) ^ 2) Ω)
    (hcont : ∀ t : Fin T, ContinuousOn (TauCeti.PDE.pointwiseDiv (z (t.val + 1))) Ω) :
    spinnLoss Ω cells lam Y z = 0 ↔
      ∀ t : Fin T, (∀ j : Fin N, vecDomainCellAvg Ω cells (z (t.val + 1)) j = Y t j) ∧
        ∀ x ∈ Ω, TauCeti.PDE.pointwiseDiv (z (t.val + 1)) x = 0 := by
  rw [spinnLoss_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun t _ ↦ spinnStepLoss_nonneg hlam.le (Y t) (z (t.val + 1)))]
  refine forall_congr' fun t ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, spinnStepLoss_apply]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _)),
    mul_eq_zero, or_iff_right hlam.ne', sum_data_misfit_eq_zero_iff]
  refine and_congr Iff.rfl ⟨fun hzero x hx ↦ ?_, fun hall ↦ ?_⟩
  · have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (hint t)).mp hzero
    by_contra hne; let U : Set Vec2 := Ω ∩ TauCeti.PDE.pointwiseDiv (z (t.val + 1)) ⁻¹' ({0}ᶜ)
    have hU_open : IsOpen U := (hcont t).isOpen_inter_preimage hΩ isOpen_compl_singleton
    have hsub_meas : U ⊆ {y | (TauCeti.PDE.pointwiseDiv (z (t.val + 1)) y) ^ 2 ≠ 0} ∩ Ω :=
      fun y hy ↦ ⟨pow_ne_zero 2 hy.2, hy.1⟩
    have hres0 : (volume.restrict Ω)
        {y | (TauCeti.PDE.pointwiseDiv (z (t.val + 1)) y) ^ 2 ≠ 0} = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply' hΩ.measurableSet] at hres0
    exact hU_open.measure_ne_zero volume ⟨x, hx, hne⟩ (measure_mono_null hsub_meas hres0)
  · rw [setIntegral_congr_fun hΩ.measurableSet (g := fun _ ↦ 0)
      (fun x hx ↦ by rw [hall x hx, zero_pow two_ne_zero])]; simp

/-- Any divergence-free trajectory matching all coarse cell-average observations achieves zero
`spinnLoss` and globally minimizes `spinnLoss` over any set `S` of trajectories for
$\lambda \ge 0$. -/
theorem isMinOn_spinnLoss_of_exact {Ω : Set Vec2} (hΩ : MeasurableSet Ω)
    {N T : ℕ} {cells : Fin N → Set Vec2} {lam : ℝ} (hlam : 0 ≤ lam) {Y : Fin T → Fin N → Vec2}
    {z : ℕ → Vec2 → Vec2} (S : Set (ℕ → Vec2 → Vec2))
    (hobs : ∀ t : Fin T, ∀ j : Fin N, vecDomainCellAvg Ω cells (z (t.val + 1)) j = Y t j)
    (hdiv : ∀ t : Fin T, ∀ x ∈ Ω, TauCeti.PDE.pointwiseDiv (z (t.val + 1)) x = 0) :
    spinnLoss Ω cells lam Y z = 0 ∧ IsMinOn (spinnLoss Ω cells lam Y) S z := by
  have hz0 : spinnLoss Ω cells lam Y z = 0 := by
    rw [spinnLoss_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_; rw [spinnStepLoss_apply]
    have h1 : (∑ j : Fin N, ‖Y t j - vecDomainCellAvg Ω cells (z (t.val + 1)) j‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hobs t j]
    have h2 : (∫ x in Ω, (TauCeti.PDE.pointwiseDiv (z (t.val + 1)) x) ^ 2) = 0 := by
      rw [setIntegral_congr_fun hΩ (g := fun _ ↦ 0)
        (fun x hx ↦ by rw [hdiv t x hx, zero_pow two_ne_zero])]; simp
    rw [h1, h2, mul_zero, add_zero]
  exact ⟨hz0, fun w _ ↦ hz0.symm ▸ spinnLoss_nonneg hlam Y w⟩

/-- Zero-shot super-resolution invariance: both `spinnLoss` and `discreteSpinnLoss` depend on the
underlying ground-truth velocity field and additive noise solely through the observed coarse cell
averages $Y_t(j)$, with zero access to fine-scale ground-truth fields. -/
theorem spinnLoss_congr_coarse_obs (Ω : Set Vec2) {N K T : ℕ} (cells : Fin N → Set Vec2)
    (grid : Fin K → Fin K → Vec2) (dx lam : ℝ) {u₁ u₂ : ℕ → Vec2 → Vec2}
    {η₁ η₂ : Fin T → Fin N → Vec2}
    (hobs : ∀ t : Fin T, ∀ j : Fin N, vecDomainCellAvg Ω cells (u₁ (t.val + 1)) j + η₁ t j =
      vecDomainCellAvg Ω cells (u₂ (t.val + 1)) j + η₂ t j) (z : ℕ → Vec2 → Vec2) :
    let Y₁ : Fin T → Fin N → Vec2 := fun t j ↦ vecDomainCellAvg Ω cells (u₁ (t.val + 1)) j + η₁ t j
    let Y₂ : Fin T → Fin N → Vec2 := fun t j ↦ vecDomainCellAvg Ω cells (u₂ (t.val + 1)) j + η₂ t j
    spinnLoss Ω cells lam Y₁ z = spinnLoss Ω cells lam Y₂ z ∧
      discreteSpinnLoss Ω cells grid dx lam Y₁ z = discreteSpinnLoss Ω cells grid dx lam Y₂ z := by
  intro Y₁ Y₂; rw [show Y₁ = Y₂ from funext fun t ↦ funext fun j ↦ hobs t j]; exact ⟨rfl, rfl⟩

/-- Optimal observer-gain selection rule over a nonempty finite candidate set $\Gamma$. -/
def selectBestGain (Γ : Finset ℝ) (hΓ : Γ.Nonempty) (score : ℝ → ℝ) : ℝ :=
  (Γ.exists_min_image score hΓ).choose
theorem selectBestGain_def (Γ : Finset ℝ) (hΓ : Γ.Nonempty) (score : ℝ → ℝ) :
    selectBestGain Γ hΓ score = (Γ.exists_min_image score hΓ).choose := rfl

/-- `selectBestGain` belongs to the candidate set $\Gamma$. -/
theorem selectBestGain_mem (Γ : Finset ℝ) (hΓ : Γ.Nonempty) (score : ℝ → ℝ) :
    selectBestGain Γ hΓ score ∈ Γ := (Γ.exists_min_image score hΓ).choose_spec.1

/-- `selectBestGain` achieves a score less than or equal to every candidate $\gamma \in \Gamma$. -/
theorem score_selectBestGain_le (Γ : Finset ℝ) (hΓ : Γ.Nonempty) (score : ℝ → ℝ) {γ : ℝ}
    (hγ : γ ∈ Γ) : score (selectBestGain Γ hΓ score) ≤ score γ :=
  (Γ.exists_min_image score hΓ).choose_spec.2 γ hγ

/-- Deterministic uniqueness: if $\gamma_0 \in \Gamma$ is a strict minimizer of `score` on $\Gamma$,
then `selectBestGain Γ hΓ score = γ₀`. -/
theorem selectBestGain_eq_of_strict_min {Γ : Finset ℝ} (hΓ : Γ.Nonempty) {score : ℝ → ℝ} {γ₀ : ℝ}
    (hγ₀ : γ₀ ∈ Γ) (hstrict : ∀ γ ∈ Γ, γ ≠ γ₀ → score γ₀ < score γ) :
    selectBestGain Γ hΓ score = γ₀ := by
  by_contra hne
  exact (score_selectBestGain_le Γ hΓ score hγ₀).not_gt
    (hstrict _ (selectBestGain_mem Γ hΓ score) hne)

/-- Candidate positive observer gains $\{2, 10, 100\}$ evaluated in the SPINN experiments. -/
def spinnCandidateGains : Finset ℝ := {2, 10, 100}
theorem spinnCandidateGains_def : spinnCandidateGains = {2, 10, 100} := rfl
@[simp, grind =] theorem mem_spinnCandidateGains {γ : ℝ} :
    γ ∈ spinnCandidateGains ↔ γ = 2 ∨ γ = 10 ∨ γ = 100 := by simp [spinnCandidateGains_def]

/-- Nonemptiness of `spinnCandidateGains`. -/
theorem spinnCandidateGains_nonempty : spinnCandidateGains.Nonempty := ⟨2, by simp⟩

/-- Verification of `selectBestGain` on `spinnCandidateGains` $\{2, 10, 100\}$ for the benchmark
relative-error profile $(23.74\%, 13.04\%, 11.90\%)$, selecting $\gamma = 100$. -/
theorem selectBestGain_spinnCandidateGains_unknownForcing :
    let score : ℝ → ℝ :=
      fun γ ↦ if γ = 2 then 2374 / 100 else if γ = 10 then 1304 / 100 else 1190 / 100
    selectBestGain spinnCandidateGains spinnCandidateGains_nonempty score ∈ spinnCandidateGains ∧
      (∀ γ ∈ spinnCandidateGains,
        score (selectBestGain spinnCandidateGains spinnCandidateGains_nonempty score) ≤ score γ) ∧
      selectBestGain spinnCandidateGains spinnCandidateGains_nonempty score = 100 := by
  intro score
  refine ⟨selectBestGain_mem _ _ _, fun γ hγ ↦ score_selectBestGain_le _ _ _ hγ,
    selectBestGain_eq_of_strict_min spinnCandidateGains_nonempty (by simp) fun γ hγ hne ↦ ?_⟩
  rw [mem_spinnCandidateGains] at hγ
  rcases hγ with rfl | rfl | rfl
  · norm_num [score]
  · norm_num [score]
  · exact False.elim (hne rfl)

/-- SPINN Adam optimizer hyperparameters $(10^{-4}, 0.9, 0.999, 10^{-8})$ without weight decay. -/
def spinnAdamParams : Optimization.AdamParams :=
  { lr := 1 / 10000, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 100000000 }
theorem spinnAdamParams_def : spinnAdamParams =
    { lr := 1 / 10000, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 100000000 } := rfl
@[simp, grind =] theorem spinnAdamParams_lr : spinnAdamParams.lr = 1 / 10000 := rfl
@[simp, grind =] theorem spinnAdamParams_beta1 : spinnAdamParams.beta1 = 9 / 10 := rfl
@[simp, grind =] theorem spinnAdamParams_beta2 : spinnAdamParams.beta2 = 999 / 1000 := rfl
@[simp, grind =] theorem spinnAdamParams_eps : spinnAdamParams.eps = 1 / 100000000 := rfl

/-- Admissibility (`0 < lr`, `0 ≤ beta1 < 1`, `0 ≤ beta2 < 1`, `0 < eps`) of `spinnAdamParams`. -/
theorem spinnAdamParams_isAdmissible : spinnAdamParams.IsAdmissible := by
  rw [Optimization.AdamParams.isAdmissible_iff]; norm_num [spinnAdamParams_def]

/-- Coordinatewise first-step (`< 10^{-4}`) and $n$-step rollout increment bounds for
`spinnAdamParams` under bounded gradients $|g_k(i)| \le G$. -/
theorem spinnAdamParams_step_bounds {ι : Type*} (θ₀ g : ι → ℝ) (i : ι)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (G : ℝ)
    (hG : ∀ k ≤ n, |grad k (Optimization.adamRollout spinnAdamParams grad k
      (Optimization.AdamState.init θ₀)).params i| ≤ G) :
    |(Optimization.adamStep spinnAdamParams (Optimization.AdamState.init θ₀) g).params i - θ₀ i| <
        1 / 10000 ∧
      |(Optimization.adamRollout spinnAdamParams grad (n + 1)
          (Optimization.AdamState.init θ₀)).params i -
        (Optimization.adamRollout spinnAdamParams grad n
          (Optimization.AdamState.init θ₀)).params i| ≤
        (1 / 10000) * G / (1 / 100000000) :=
  ⟨by simpa [spinnAdamParams_lr] using
      Optimization.abs_adamStep_init_params_sub_lt spinnAdamParams θ₀ g i
        spinnAdamParams_isAdmissible,
   by simpa [spinnAdamParams_lr, spinnAdamParams_eps] using
      Optimization.abs_adamRollout_init_step_le_of_bounded spinnAdamParams grad n θ₀ i G
        spinnAdamParams_isAdmissible hG⟩

end LossAlgorithmAndAdam

/-! ### 3. Intended-Domain Joint Non-Vacuity on $(0, 2\pi)^2$ -/

/-- Joint intended-domain verification on `squareDomain2Pi` $(0, 2\pi)^2$: the smooth no-slip
Navier–Stokes vortex `noSlipVortexVel` is non-zero, achieves zero `spinnLoss` and global optimality
under $16 \times 16$ `uniformSquareCell` observations, exhibits $\gamma = 0$ rollout blindness and
large-gain Euler instability when $(\gamma / c_{\mathrm{area}})\,\delta t > 2$, and coexists with
the $C^\infty$ $64 \times 64$ `unet64Benchmark` forcing-shift identity and `spinnAdamParams`
admissibility. -/
theorem spinnArchitecture_intendedDomain_spec {ν dx dt lam : ℝ} (hdt : 0 < dt)
    (hlam : 0 ≤ lam) (T : ℕ) :
    let cells16 : Fin (16 * 16) → Set Vec2 := fun j ↦ uniformSquareCell 16 (finProdFinEquiv.symm j)
    let uTrue : ℕ → Vec2 → Vec2 := fun t x ↦ noSlipVortexVel ν ((t : ℝ) * dt, x)
    let YTrue : Fin T → Fin (16 * 16) → Vec2 :=
      fun t ↦ vecDomainCellAvg squareDomain2Pi cells16 (uTrue (t.val + 1))
    (∃ x ∈ squareDomain2Pi, uTrue 0 x ≠ 0) ∧
      spinnLoss squareDomain2Pi cells16 lam YTrue uTrue = 0 ∧
      IsMinOn (spinnLoss squareDomain2Pi cells16 lam YTrue) Set.univ uTrue ∧
      (∀ (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y₁ Y₂ : ℕ → Fin (16 * 16) → Vec2) (t : ℕ),
        discreteSpinnRollout 0 ν dx dt squareDomain2Pi cells16 H Y₁ (uTrue 0) t =
          discreteSpinnRollout 0 ν dx dt squareDomain2Pi cells16 H Y₂ (uTrue 0) t) ∧
      (∃ γ > 0, 2 < (γ / ((2 * Real.pi / 16) ^ 2)) * dt) ∧
      (∀ γ : ℝ, 2 < (γ / ((2 * Real.pi / 16) ^ 2)) * dt →
        ∀ uL2 : Lp ℝ 2 (volume.restrict squareDomain2Pi),
          ∃ z₀ : Lp ℝ 2 (volume.restrict squareDomain2Pi),
            Tendsto (fun t : ℕ ↦
              ‖uL2 - eulerInnovationRollout γ dt (uniformSquareCellFamily 16) uL2 z₀ t‖)
              atTop atTop) ∧
      ContDiff ℝ ∞ (unet64Benchmark.evalVelGrid Real.tanh) ∧
      (∀ (f_const : Vec2) (zStar : Fin 64 → Fin 64 → Vec2),
        spinnOperatorStep dt ((unet64Benchmark.shiftOutBias f_const).evalVelGrid Real.tanh) zStar =
          spinnKnownForcingOperatorStep dt (unet64Benchmark.evalVelGrid Real.tanh)
            (fun _ _ ↦ f_const) zStar) ∧
      spinnAdamParams.IsAdmissible := by
  intro cells16 uTrue YTrue
  have hnontriv : ∃ x ∈ squareDomain2Pi, uTrue 0 x ≠ 0 := by
    simpa [uTrue] using exists_mem_squareDomain2Pi_noSlipVortexVel_ne_zero ν
  have hns := isClassicalNavierStokesOn_noSlipVortexVel ν
  have hdiv : ∀ t : Fin T, ∀ x ∈ squareDomain2Pi,
      TauCeti.PDE.pointwiseDiv (uTrue (t.val + 1)) x = 0 := fun t x hx ↦
    (TauCeti.PDE.isClassicalDivergenceFreeOn_iff.mp
      ((TauCeti.PDE.isClassicalNavierStokesOn_iff.mp hns _
        (mul_nonneg (Nat.cast_nonneg _) hdt.le)).2.1)).2 x hx
  obtain ⟨hloss0, hmin⟩ := isMinOn_spinnLoss_of_exact isOpen_squareDomain2Pi.measurableSet hlam
    Set.univ (Y := YTrue) (z := uTrue) (fun _ _ ↦ rfl) hdiv
  have hc_pos : 0 < (2 * Real.pi / 16) ^ 2 := by positivity
  have hex_gain : ∃ γ > 0, 2 < (γ / ((2 * Real.pi / 16) ^ 2)) * dt := by
    refine ⟨3 * ((2 * Real.pi / 16) ^ 2) / dt, by positivity, ?_⟩
    have hcalc : (3 * (2 * Real.pi / 16) ^ 2 / dt / (2 * Real.pi / 16) ^ 2) * dt = 3 := by
      field_simp [hc_pos.ne', hdt.ne']
    linarith
  exact ⟨hnontriv, hloss0, hmin,
    fun H Y₁ Y₂ t ↦ discreteSpinnRollout_zero_gain_eq ν dx dt squareDomain2Pi cells16 H Y₁ Y₂
      (uTrue 0) t,
    hex_gain,
    fun γ hγ uL2 ↦ exists_init_tendsto_atTop_eulerInnovationRollout (by decide : 0 < 16 * 16)
      hc_pos (inner_uniformSquareCellFamily (by decide : 0 < 16)) hγ uL2,
    unet64Benchmark.contDiff_evalVelGrid_tanh,
    fun f_const zStar ↦ unet64Benchmark.spinnOperatorStep_shiftOutBias_eq_knownForcing dt f_const
      Real.tanh zStar,
    spinnAdamParams_isAdmissible⟩

end Papers.arxiv_2204_07413
