module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v1), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Monoid

/-!
# Shallow ReLU neural networks and neural tangent kernel decomposition

This module formalizes the deterministic architecture and neural tangent kernel (NTK) objects of
Section 2 and Section 3.1 of Favaro, Fortini, and Peluchetti (`arXiv:2206.08065v1`):

* `NNWeights d m`: Euclidean (`ℓ²` / Frobenius) parameter space for a width-`m` shallow neural
  network with `d`-dimensional inputs.
* `relu`, `reluNNOutput`, `rescaledNNOutput`: ReLU activation, its `1`-Lipschitz and derivative
  properties, unrescaled network output, and `((m * log m) ^ (-(1 / α)))`-rescaled output.
* `gradW_w`, `gradW_w0`, `gradW`: weight gradients of the rescaled network output and the chain
  rule along differentiable weight trajectories.
* `ntkMatrix`, `rescaledNTKOne`, `rescaledNTKTwo`, `rescaledNTK`: empirical NTK, rescaling by
  `(log m) ^ (2 / α)`, decomposition $\tilde{H}_m = \tilde{H}_m^{(1)} + \tilde{H}_m^{(2)}$, and
  positive semi-definiteness proofs.

## Main declarations

* `Papers.arxiv_2206_08065.NNWeights`
* `Papers.arxiv_2206_08065.relu`
* `Papers.arxiv_2206_08065.reluNNOutput`
* `Papers.arxiv_2206_08065.rescaledNNOutput`
* `Papers.arxiv_2206_08065.gradW`
* `Papers.arxiv_2206_08065.ntkMatrix`
* `Papers.arxiv_2206_08065.rescaledNTKOne`
* `Papers.arxiv_2206_08065.rescaledNTKTwo`
* `Papers.arxiv_2206_08065.rescaledNTK`

## Source correspondence

* Section 2 (`sec2`): `NNWeights`, `relu`, `reluNNOutput`, `rescaledNNOutput`.
* Section 3.1 (`sec:kernel0`, eqs. `kernel_ntk`, `eq:kernel0`, `kernel`, `kernel_1`, `kernel_2`):
  `gradW_w`, `gradW_w0`, `gradW`, `ntkMatrix`, `rescaledNTKOne`, `rescaledNTKTwo`,
  `rescaledNTK`, `rescaledNTK_eq_rpow_smul_ntkMatrix`, and `posSemidef_*`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix

/-! ### Weight Space -/

/-- Space of shallow ReLU neural network weights of width `m` and input dimension `d`,
equipped with the Euclidean (`ℓ²` / Frobenius) inner product and norm. -/
abbrev NNWeights (d m : ℕ) :=
  WithLp 2 (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m))

namespace NNWeights

/-- Constructs an element of `NNWeights d m` from first-layer weights `w0` and second-layer
weights `w`. -/
def mk {d m : ℕ} (w0 : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    NNWeights d m :=
  WithLp.toLp 2 (WithLp.toLp 2 w0, WithLp.toLp 2 w)

/-- First-layer weight vector `wᵢ⁽⁰⁾` of neuron `i` in `W : NNWeights d m`. -/
def w0 {d m : ℕ} (W : NNWeights d m) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.ofLp W).fst i

/-- Second-layer scalar weight `wᵢ` of neuron `i` in `W : NNWeights d m`. -/
def w {d m : ℕ} (W : NNWeights d m) (i : Fin m) : ℝ :=
  (WithLp.ofLp W).snd i

/-- Unapplied definition of `NNWeights.mk`. -/
theorem mk_def {d m : ℕ} :
    @NNWeights.mk d m = fun w0 w ↦ WithLp.toLp 2 (WithLp.toLp 2 w0, WithLp.toLp 2 w) := by
  rfl

/-- Unapplied definition of `NNWeights.w0`. -/
theorem w0_def {d m : ℕ} :
    @NNWeights.w0 d m = fun W i ↦ (WithLp.ofLp W).fst i := by
  rfl

/-- Unapplied definition of `NNWeights.w`. -/
theorem w_def {d m : ℕ} :
    @NNWeights.w d m = fun W i ↦ (WithLp.ofLp W).snd i := by
  rfl

/-- Extensionality for `NNWeights`: two weight configurations agree iff all first- and
second-layer neuron weights agree. -/
@[scoped ext]
theorem ext {d m : ℕ} {W W' : NNWeights d m}
    (h0 : ∀ i, W.w0 i = W'.w0 i) (h1 : ∀ i, W.w i = W'.w i) : W = W' := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (WithLp.ofLp_injective 2 (funext h0))
    (WithLp.ofLp_injective 2 (funext h1))

@[simp]
theorem w0_mk {d m : ℕ} (w0 : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (i : Fin m) :
    (NNWeights.mk w0 w).w0 i = w0 i := by
  rfl

@[simp]
theorem w_mk {d m : ℕ} (w0 : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) (i : Fin m) :
    (NNWeights.mk w0 w).w i = w i := by
  rfl

@[simp]
theorem mk_w0_w {d m : ℕ} (W : NNWeights d m) : NNWeights.mk W.w0 W.w = W := by
  ext i <;> rfl

@[simp]
theorem zero_w0 {d m : ℕ} (i : Fin m) : (0 : NNWeights d m).w0 i = 0 := by
  rfl

@[simp]
theorem zero_w {d m : ℕ} (i : Fin m) : (0 : NNWeights d m).w i = 0 := by
  rfl

@[simp]
theorem add_w0 {d m : ℕ} (W W' : NNWeights d m) (i : Fin m) :
    (W + W').w0 i = W.w0 i + W'.w0 i := by
  rfl

@[simp]
theorem add_w {d m : ℕ} (W W' : NNWeights d m) (i : Fin m) :
    (W + W').w i = W.w i + W'.w i := by
  rfl

@[simp]
theorem sub_w0 {d m : ℕ} (W W' : NNWeights d m) (i : Fin m) :
    (W - W').w0 i = W.w0 i - W'.w0 i := by
  rfl

@[simp]
theorem sub_w {d m : ℕ} (W W' : NNWeights d m) (i : Fin m) :
    (W - W').w i = W.w i - W'.w i := by
  rfl

@[simp]
theorem neg_w0 {d m : ℕ} (W : NNWeights d m) (i : Fin m) :
    (-W).w0 i = -W.w0 i := by
  rfl

@[simp]
theorem neg_w {d m : ℕ} (W : NNWeights d m) (i : Fin m) :
    (-W).w i = -W.w i := by
  rfl

@[simp]
theorem smul_w0 {d m : ℕ} (c : ℝ) (W : NNWeights d m) (i : Fin m) :
    (c • W).w0 i = c • W.w0 i := by
  rfl

@[simp]
theorem smul_w {d m : ℕ} (c : ℝ) (W : NNWeights d m) (i : Fin m) :
    (c • W).w i = c • W.w i := by
  rfl

/-- Inner product of two neural network weight vectors in `NNWeights d m`. -/
theorem inner_eq {d m : ℕ} (W W' : NNWeights d m) :
    ⟪W, W'⟫_ℝ = (∑ i : Fin m, ⟪W.w0 i, W'.w0 i⟫_ℝ) + ∑ i : Fin m, W.w i * W'.w i := by
  rw [WithLp.prod_inner_apply]
  change ⟪WithLp.fst W, WithLp.fst W'⟫_ℝ + ⟪WithLp.snd W, WithLp.snd W'⟫_ℝ = _
  rw [PiLp.inner_apply, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [w_def, RCLike.inner_apply, conj_trivial]
  change W'.ofLp.2.ofLp i * W.ofLp.2.ofLp i = W.ofLp.2.ofLp i * W'.ofLp.2.ofLp i
  ring

/-- Squared Frobenius norm of `W : NNWeights d m` expressed in terms of its neuron weights. -/
theorem norm_sq_eq {d m : ℕ} (W : NNWeights d m) :
    ‖W‖ ^ 2 = (∑ i : Fin m, ‖W.w0 i‖ ^ 2) + ∑ i : Fin m, (W.w i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (W.w0 i)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- The squared Frobenius norm of the first-layer weights is bounded by `‖W‖ ^ 2`. -/
theorem w0_norm_sq_le {d m : ℕ} (W : NNWeights d m) :
    ∑ i : Fin m, ‖W.w0 i‖ ^ 2 ≤ ‖W‖ ^ 2 := by
  rw [norm_sq_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The squared Frobenius norm of the second-layer weights is bounded by `‖W‖ ^ 2`. -/
theorem w_norm_sq_le {d m : ℕ} (W : NNWeights d m) :
    ∑ i : Fin m, (W.w i) ^ 2 ≤ ‖W‖ ^ 2 := by
  rw [norm_sq_eq]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- A single neuron's first-layer squared norm is bounded by `‖W‖ ^ 2`. -/
theorem w0_apply_norm_sq_le {d m : ℕ} (W : NNWeights d m) (i : Fin m) :
    ‖W.w0 i‖ ^ 2 ≤ ‖W‖ ^ 2 :=
  (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖W.w0 j‖) (Finset.mem_univ i)).trans
    W.w0_norm_sq_le

/-- A single neuron's second-layer squared weight is bounded by `‖W‖ ^ 2`. -/
theorem w_apply_sq_le {d m : ℕ} (W : NNWeights d m) (i : Fin m) :
    (W.w i) ^ 2 ≤ ‖W‖ ^ 2 :=
  (Finset.single_le_sum (fun j _ ↦ sq_nonneg (W.w j)) (Finset.mem_univ i)).trans
    W.w_norm_sq_le

/-- A single neuron's first-layer norm is bounded by `‖W‖`. -/
theorem w0_apply_norm_le {d m : ℕ} (W : NNWeights d m) (i : Fin m) :
    ‖W.w0 i‖ ≤ ‖W‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact W.w0_apply_norm_sq_le i

/-- A single neuron's second-layer absolute weight is bounded by `‖W‖`. -/
theorem abs_w_apply_le {d m : ℕ} (W : NNWeights d m) (i : Fin m) :
    |W.w i| ≤ ‖W‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
  exact W.w_apply_sq_le i

@[fun_prop]
theorem continuous_w0 {d m : ℕ} (i : Fin m) :
    Continuous (fun W : NNWeights d m ↦ W.w0 i) := by
  rw [w0_def]
  exact (PiLp.continuous_apply 2 _ i).comp
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _))

@[fun_prop]
theorem continuous_w {d m : ℕ} (i : Fin m) :
    Continuous (fun W : NNWeights d m ↦ W.w i) := by
  rw [w_def]
  exact (PiLp.continuous_apply 2 _ i).comp
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))

@[fun_prop]
theorem continuous_mk {d m : ℕ} {α : Type*} [TopologicalSpace α]
    {f0 : α → Fin m → EuclideanSpace ℝ (Fin d)} {f1 : α → Fin m → ℝ}
    (hf0 : Continuous f0) (hf1 : Continuous f1) :
    Continuous (fun a ↦ NNWeights.mk (f0 a) (f1 a)) := by
  rw [mk_def]
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk ?_ ?_)
  · exact (PiLp.continuous_toLp 2 _).comp hf0
  · exact (PiLp.continuous_toLp 2 _).comp hf1

@[fun_prop]
theorem measurable_w0 {d m : ℕ} (i : Fin m) :
    Measurable (fun W : NNWeights d m ↦ W.w0 i) :=
  (continuous_w0 i).measurable

@[fun_prop]
theorem measurable_w {d m : ℕ} (i : Fin m) :
    Measurable (fun W : NNWeights d m ↦ W.w i) :=
  (continuous_w i).measurable

@[fun_prop]
theorem measurable_mk {d m : ℕ} {α : Type*} [MeasurableSpace α]
    {f0 : α → Fin m → EuclideanSpace ℝ (Fin d)} {f1 : α → Fin m → ℝ}
    (hf0 : Measurable f0) (hf1 : Measurable f1) :
    Measurable (fun a ↦ NNWeights.mk (f0 a) (f1 a)) := by
  rw [mk_def]
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.prodMk ?_ ?_)
  · exact (WithLp.measurable_toLp 2 _).comp hf0
  · exact (WithLp.measurable_toLp 2 _).comp hf1

/-- Linear map extracting the first-layer weight vector `wᵢ⁽⁰⁾` of neuron `i`. -/
def w0LinearMap (d m : ℕ) (i : Fin m) : NNWeights d m →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun W := W.w0 i
  map_add' W W' := add_w0 W W' i
  map_smul' c W := smul_w0 c W i

/-- Continuous linear map extracting the first-layer weight vector `wᵢ⁽⁰⁾` of neuron `i`. -/
def w0CLM (d m : ℕ) (i : Fin m) : NNWeights d m →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ⟨w0LinearMap d m i, continuous_w0 i⟩

@[simp]
theorem w0CLM_apply {d m : ℕ} (i : Fin m) (W : NNWeights d m) :
    w0CLM d m i W = W.w0 i := by
  rfl

/-- Linear map extracting the second-layer scalar weight `wᵢ` of neuron `i`. -/
def wLinearMap (d m : ℕ) (i : Fin m) : NNWeights d m →ₗ[ℝ] ℝ where
  toFun W := W.w i
  map_add' W W' := add_w W W' i
  map_smul' c W := smul_w c W i

/-- Continuous linear map extracting the second-layer scalar weight `wᵢ` of neuron `i`. -/
def wCLM (d m : ℕ) (i : Fin m) : NNWeights d m →L[ℝ] ℝ :=
  ⟨wLinearMap d m i, continuous_w i⟩

@[simp]
theorem wCLM_apply {d m : ℕ} (i : Fin m) (W : NNWeights d m) :
    wCLM d m i W = W.w i := by
  rfl

end NNWeights

/-! ### ReLU Activation and Neural Network Output -/

/-- The rectified linear unit (ReLU) activation function `x ↦ max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

/-- Unapplied definition of `relu`. -/
theorem relu_def : relu = fun x : ℝ ↦ max x 0 := by
  rfl

/-- Pointwise formula for `relu` as `max x 0`. -/
theorem relu_eq_max (x : ℝ) : relu x = max x 0 := by
  rfl

/-- ReLU is non-negative everywhere. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := by
  rw [relu_eq_max]
  exact le_max_right x 0

@[simp]
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := by
  rw [relu_eq_max]
  exact max_eq_left hx

@[simp]
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := by
  rw [relu_eq_max]
  exact max_eq_right hx

/-- ReLU written as a piecewise conditional `if 0 < x then x else 0`. -/
theorem relu_eq_ite (x : ℝ) : relu x = if 0 < x then x else 0 := by
  by_cases hx : 0 < x
  · simp [hx, hx.le]
  · simp [hx, le_of_not_gt hx]

/-- ReLU written as `x * I(x > 0)`. -/
theorem relu_eq_mul_ite (x : ℝ) : relu x = x * (if 0 < x then 1 else 0) := by
  rw [relu_eq_ite]
  split_ifs <;> simp

/-- Squared ReLU written as `x ^ 2 * I(x > 0)`. -/
theorem relu_sq_eq_mul_ite (x : ℝ) : (relu x) ^ 2 = x ^ 2 * (if 0 < x then 1 else 0) := by
  rw [relu_eq_ite]
  split_ifs <;> simp

/-- Positive homogeneity of ReLU. -/
theorem relu_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  rw [relu_eq_max, relu_eq_max, mul_max_of_nonneg _ _ hc, mul_zero]

/-- ReLU is `1`-Lipschitz on `ℝ`. -/
theorem abs_relu_sub_relu_le (x y : ℝ) : |relu x - relu y| ≤ |x - y| := by
  rw [relu_eq_max, relu_eq_max]
  exact abs_max_sub_max_le_abs x y 0

/-- ReLU is `1`-Lipschitz as a `LipschitzWith 1` map. -/
theorem lipschitzWith_relu : LipschitzWith 1 relu := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [Real.dist_eq] using abs_relu_sub_relu_le x y

@[fun_prop]
theorem continuous_relu : Continuous relu :=
  lipschitzWith_relu.continuous

@[fun_prop]
theorem measurable_relu : Measurable relu :=
  continuous_relu.measurable

/-- Derivative of `relu` at positive inputs is `1`. -/
theorem hasDerivAt_relu_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt relu 1 x :=
  (hasDerivAt_id x).congr_of_eventuallyEq <|
    (eventually_gt_nhds hx).mono fun _ hy ↦ relu_of_nonneg hy.le

/-- Derivative of `relu` at negative inputs is `0`. -/
theorem hasDerivAt_relu_of_neg {x : ℝ} (hx : x < 0) : HasDerivAt relu 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <|
    (eventually_lt_nhds hx).mono fun _ hy ↦ relu_of_nonpos hy.le

/-- Chain rule for `relu ∘ g` assuming `HasDerivAt g g' s` and differentiability of
`t ↦ relu (g t)` at `s`, using `IsLocalMin` at the kink `g s = 0`. -/
theorem hasDerivAt_relu_of_differentiableAt {g : ℝ → ℝ} {g' s : ℝ}
    (hg : HasDerivAt g g' s) (hd : DifferentiableAt ℝ (fun t ↦ relu (g t)) s) :
    HasDerivAt (fun t ↦ relu (g t)) (if 0 < g s then g' else 0) s := by
  rcases lt_trichotomy 0 (g s) with hpos | hzero | hneg
  · simp only [hpos, ↓reduceIte]
    simpa only [one_mul, Function.comp_def] using (hasDerivAt_relu_of_pos hpos).comp s hg
  · have hnot : ¬ (0 < g s) := by linarith
    simp only [hnot, ↓reduceIte]
    have hmin : IsLocalMin (fun t ↦ relu (g t)) s := Filter.Eventually.of_forall fun t ↦ by
      change relu (g s) ≤ relu (g t)
      rw [← hzero, relu_of_nonneg le_rfl]
      exact relu_nonneg (g t)
    have hderiv_zero : deriv (fun t ↦ relu (g t)) s = 0 :=
      hmin.hasDerivAt_eq_zero hd.hasDerivAt
    simpa [hderiv_zero] using hd.hasDerivAt
  · have hnot : ¬ (0 < g s) := not_lt_of_gt hneg
    simp only [hnot, ↓reduceIte]
    simpa only [zero_mul, Function.comp_def] using (hasDerivAt_relu_of_neg hneg).comp s hg

/-- Unrescaled shallow ReLU neural network output vector `f_m(W, X; α)` evaluated on `k`
inputs `X : Fin k → EuclideanSpace ℝ (Fin d)`. -/
def reluNNOutput {d m k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ ∑ i : Fin m, W.w i * relu ⟪W.w0 i, X j⟫_ℝ)

/-- Unapplied definition of `reluNNOutput`. -/
theorem reluNNOutput_def {d m k : ℕ} :
    @reluNNOutput d m k =
      fun X W ↦ WithLp.toLp 2 (fun j ↦ ∑ i : Fin m, W.w i * relu ⟪W.w0 i, X j⟫_ℝ) := by
  rfl

@[simp]
theorem reluNNOutput_apply {d m k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) (j : Fin k) :
    reluNNOutput X W j = ∑ i : Fin m, W.w i * relu ⟪W.w0 i, X j⟫_ℝ := by
  rfl

/-- Rescaled shallow ReLU neural network output `((m * log m) ^ (-(1 / α))) • f_m(W, X; α)`. -/
def rescaledNNOutput {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    EuclideanSpace ℝ (Fin k) :=
  ((m : ℝ) * Real.log m) ^ (-(1 / α)) • reluNNOutput X W

/-- Unapplied definition of `rescaledNNOutput`. -/
theorem rescaledNNOutput_def {d k : ℕ} (α : ℝ) (m : ℕ) :
    @rescaledNNOutput d k α m =
      fun X W ↦ ((m : ℝ) * Real.log m) ^ (-(1 / α)) • reluNNOutput X W := by
  rfl

@[simp]
theorem rescaledNNOutput_apply {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) (j : Fin k) :
    rescaledNNOutput α m X W j =
      ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ∑ i : Fin m, W.w i * relu ⟪W.w0 i, X j⟫_ℝ := by
  rfl

@[fun_prop]
theorem continuous_reluNNOutput {d m k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun W : NNWeights d m ↦ reluNNOutput X W) := by
  rw [reluNNOutput_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (NNWeights.continuous_w i).mul
    (continuous_relu.comp ((NNWeights.continuous_w0 i).inner continuous_const))

@[fun_prop]
theorem measurable_reluNNOutput {d m k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : NNWeights d m ↦ reluNNOutput X W) :=
  (continuous_reluNNOutput X).measurable

@[fun_prop]
theorem continuous_rescaledNNOutput {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun W : NNWeights d m ↦ rescaledNNOutput α m X W) := by
  rw [rescaledNNOutput_def]
  exact (continuous_const (y := (((m : ℝ) * Real.log m) ^ (-(1 / α)) : ℝ))).smul
    (continuous_reluNNOutput X)

@[fun_prop]
theorem measurable_rescaledNNOutput {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : NNWeights d m ↦ rescaledNNOutput α m X W) :=
  (continuous_rescaledNNOutput α m X).measurable

/-! ### Weight Gradients and NTK Decomposition -/

/-- Second-layer weight gradient `∂ f̃_m(W, x; α) / ∂ w` of the rescaled ReLU network. -/
def gradW_w {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ ((m : ℝ) * Real.log m) ^ (-(1 / α)) * relu ⟪W.w0 i, x⟫_ℝ)

/-- Unapplied definition of `gradW_w`. -/
theorem gradW_w_def {d : ℕ} (α : ℝ) (m : ℕ) :
    @gradW_w d α m = fun x W ↦
      WithLp.toLp 2 (fun i ↦ ((m : ℝ) * Real.log m) ^ (-(1 / α)) * relu ⟪W.w0 i, x⟫_ℝ) := by
  rfl

@[simp]
theorem gradW_w_apply {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) (i : Fin m) :
    gradW_w α m x W i = ((m : ℝ) * Real.log m) ^ (-(1 / α)) * relu ⟪W.w0 i, x⟫_ℝ := by
  rfl

/-- First-layer weight gradient `∂ f̃_m(W, x; α) / ∂ w⁽⁰⁾` of the rescaled ReLU network. -/
def gradW_w0 {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (fun i ↦
    (((m : ℝ) * Real.log m) ^ (-(1 / α)) * W.w i *
      (if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0)) • x)

/-- Unapplied definition of `gradW_w0`. -/
theorem gradW_w0_def {d : ℕ} (α : ℝ) (m : ℕ) :
    @gradW_w0 d α m = fun x W ↦
      WithLp.toLp 2 (fun i ↦
        (((m : ℝ) * Real.log m) ^ (-(1 / α)) * W.w i *
          (if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0)) • x) := by
  unfold gradW_w0
  rfl

@[simp]
theorem gradW_w0_apply {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) (i : Fin m) :
    gradW_w0 α m x W i =
      (((m : ℝ) * Real.log m) ^ (-(1 / α)) * W.w i *
        (if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0)) • x := by
  unfold gradW_w0
  rfl

/-- Full parameter gradient `∂ f̃_m(W, x; α) / ∂ W` in `NNWeights d m`. -/
def gradW {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) : NNWeights d m :=
  WithLp.toLp 2 (gradW_w0 α m x W, gradW_w α m x W)

/-- Unapplied definition of `gradW`. -/
theorem gradW_def {d : ℕ} (α : ℝ) (m : ℕ) :
    @gradW d α m = fun x W ↦ WithLp.toLp 2 (gradW_w0 α m x W, gradW_w α m x W) := by
  rfl

@[simp]
theorem gradW_w0_eq {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) (i : Fin m) :
    (gradW α m x W).w0 i = gradW_w0 α m x W i := by
  rfl

@[simp]
theorem gradW_w_eq {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) (i : Fin m) :
    (gradW α m x W).w i = gradW_w α m x W i := by
  rfl

/-- Characterization of `gradW` via `NNWeights.mk`. -/
theorem gradW_eq_mk {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) :
    gradW α m x W = NNWeights.mk (gradW_w0 α m x W) (gradW_w α m x W) := by
  exact NNWeights.ext (fun _ ↦ rfl) (fun _ ↦ rfl)

@[fun_prop]
theorem continuous_gradW_w {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun W : NNWeights d m ↦ gradW_w α m x W) := by
  rw [gradW_w_def]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact continuous_const.mul
    (continuous_relu.comp ((NNWeights.continuous_w0 i).inner continuous_const))

@[fun_prop]
theorem measurable_gradW_w {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : NNWeights d m ↦ gradW_w α m x W) :=
  (continuous_gradW_w α m x).measurable

@[fun_prop]
theorem measurable_gradW_w0 {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : NNWeights d m ↦ gradW_w0 α m x W) := by
  rw [gradW_w0_def]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have h_inner : Measurable (fun W : NNWeights d m ↦ ⟪W.w0 i, x⟫_ℝ) :=
    ((NNWeights.continuous_w0 i).inner continuous_const).measurable
  have h_ind : Measurable (fun W : NNWeights d m ↦
      if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const h_inner)
      measurable_const measurable_const
  exact ((measurable_const.mul (NNWeights.measurable_w i)).mul h_ind).smul measurable_const

@[fun_prop]
theorem measurable_gradW {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : NNWeights d m ↦ gradW α m x W) := by
  rw [gradW_def]
  exact (WithLp.measurable_toLp 2 _).comp
    ((measurable_gradW_w0 α m x).prodMk (measurable_gradW_w α m x))

/-- Chain rule relating the time derivative of `rescaledNNOutput α m X (W t) j` along a
differentiable trajectory `W : ℝ → NNWeights d m` to the inner product with `gradW`. -/
theorem hasDerivAt_rescaledNNOutput_apply {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) {W : ℝ → NNWeights d m} {W' : NNWeights d m}
    {s : ℝ} (hW : HasDerivAt W W' s) (j : Fin k)
    (hd : ∀ i : Fin m, DifferentiableAt ℝ (fun t ↦ relu ⟪(W t).w0 i, X j⟫_ℝ) s) :
    HasDerivAt (fun t ↦ rescaledNNOutput α m X (W t) j)
      ⟪gradW α m (X j) (W s), W'⟫_ℝ s := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun t ↦ (W t).w i * relu ⟪(W t).w0 i, X j⟫_ℝ)
        (W'.w i * relu ⟪(W s).w0 i, X j⟫_ℝ +
          (W s).w i * (if 0 < ⟪(W s).w0 i, X j⟫_ℝ then ⟪W'.w0 i, X j⟫_ℝ else 0)) s := by
    intro i
    have hw_i : HasDerivAt (fun t ↦ (W t).w i) (W'.w i) s := by
      simpa [Function.comp_def] using (NNWeights.wCLM d m i).hasFDerivAt.comp_hasDerivAt s hW
    have hw0_i : HasDerivAt (fun t ↦ (W t).w0 i) (W'.w0 i) s := by
      simpa [Function.comp_def] using (NNWeights.w0CLM d m i).hasFDerivAt.comp_hasDerivAt s hW
    have hinner : HasDerivAt (fun t ↦ ⟪(W t).w0 i, X j⟫_ℝ) ⟪W'.w0 i, X j⟫_ℝ s := by
      simpa using hw0_i.inner ℝ (hasDerivAt_const s (X j))
    have hrelu := hasDerivAt_relu_of_differentiableAt hinner (hd i)
    exact hw_i.mul hrelu
  have hsum : HasDerivAt
      (fun t ↦ ∑ i : Fin m, (W t).w i * relu ⟪(W t).w0 i, X j⟫_ℝ)
      (∑ i : Fin m, (W'.w i * relu ⟪(W s).w0 i, X j⟫_ℝ +
        (W s).w i * (if 0 < ⟪(W s).w0 i, X j⟫_ℝ then ⟪W'.w0 i, X j⟫_ℝ else 0))) s :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hscaled : HasDerivAt
      (fun t ↦ rescaledNNOutput α m X (W t) j)
      (((m : ℝ) * Real.log m) ^ (-(1 / α)) *
        ∑ i : Fin m, (W'.w i * relu ⟪(W s).w0 i, X j⟫_ℝ +
          (W s).w i * (if 0 < ⟪(W s).w0 i, X j⟫_ℝ then ⟪W'.w0 i, X j⟫_ℝ else 0))) s := by
    simpa only [rescaledNNOutput_apply] using hsum.const_mul (((m : ℝ) * Real.log m) ^ (-(1 / α)))
  have hval : ((m : ℝ) * Real.log m) ^ (-(1 / α)) *
      ∑ i : Fin m, (W'.w i * relu ⟪(W s).w0 i, X j⟫_ℝ +
        (W s).w i * (if 0 < ⟪(W s).w0 i, X j⟫_ℝ then ⟪W'.w0 i, X j⟫_ℝ else 0)) =
      ⟪gradW α m (X j) (W s), W'⟫_ℝ := by
    rw [NNWeights.inner_eq, Finset.mul_sum]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [gradW_w0_eq, gradW_w0_apply, real_inner_smul_left]
      rw [real_inner_comm (X j) (W'.w0 i)]
      split_ifs <;> ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [gradW_w_eq, gradW_w_apply]
      ring
  rwa [hval] at hscaled

/-- Empirical neural tangent kernel matrix `H_m(W, X)` with `(j, j')` entry
`⟪gradW α m (X j) W, gradW α m (X j') W⟫_ℝ`. -/
def ntkMatrix {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j j' ↦ ⟪gradW α m (X j) W, gradW α m (X j') W⟫_ℝ

/-- Unapplied definition of `ntkMatrix`. -/
theorem ntkMatrix_def {d k : ℕ} (α : ℝ) (m : ℕ) :
    @ntkMatrix d k α m =
      fun X W ↦ Matrix.of fun j j' ↦ ⟪gradW α m (X j) W, gradW α m (X j') W⟫_ℝ := by
  rfl

@[simp]
theorem ntkMatrix_apply {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) (j j' : Fin k) :
    ntkMatrix α m X W j j' = ⟪gradW α m (X j) W, gradW α m (X j') W⟫_ℝ := by
  rfl

/-- First component `\tilde{H}_m^{(1)}(W, X)` of the rescaled NTK, arising from the
first-layer weights `w⁽⁰⁾`. -/
def rescaledNTKOne {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j j' ↦ (m : ℝ) ^ (-(2 / α)) *
    ∑ i : Fin m, (W.w i) ^ 2 * ⟪X j, X j'⟫_ℝ *
      (if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) *
      (if 0 < ⟪W.w0 i, X j'⟫_ℝ then (1 : ℝ) else 0)

/-- Unapplied definition of `rescaledNTKOne`. -/
theorem rescaledNTKOne_def {d k : ℕ} (α : ℝ) (m : ℕ) :
    @rescaledNTKOne d k α m = fun X W ↦ Matrix.of fun j j' ↦ (m : ℝ) ^ (-(2 / α)) *
      ∑ i : Fin m, (W.w i) ^ 2 * ⟪X j, X j'⟫_ℝ *
        (if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) *
        (if 0 < ⟪W.w0 i, X j'⟫_ℝ then (1 : ℝ) else 0) := by
  unfold rescaledNTKOne
  rfl

@[simp]
theorem rescaledNTKOne_apply {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) (j j' : Fin k) :
    rescaledNTKOne α m X W j j' = (m : ℝ) ^ (-(2 / α)) *
      ∑ i : Fin m, (W.w i) ^ 2 * ⟪X j, X j'⟫_ℝ *
        (if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) *
        (if 0 < ⟪W.w0 i, X j'⟫_ℝ then (1 : ℝ) else 0) := by
  unfold rescaledNTKOne
  rfl

/-- Second component `\tilde{H}_m^{(2)}(W, X)` of the rescaled NTK, arising from the
second-layer weights `w`. -/
def rescaledNTKTwo {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j j' ↦ (m : ℝ) ^ (-(2 / α)) *
    ∑ i : Fin m, relu ⟪W.w0 i, X j⟫_ℝ * relu ⟪W.w0 i, X j'⟫_ℝ

/-- Unapplied definition of `rescaledNTKTwo`. -/
theorem rescaledNTKTwo_def {d k : ℕ} (α : ℝ) (m : ℕ) :
    @rescaledNTKTwo d k α m = fun X W ↦ Matrix.of fun j j' ↦ (m : ℝ) ^ (-(2 / α)) *
      ∑ i : Fin m, relu ⟪W.w0 i, X j⟫_ℝ * relu ⟪W.w0 i, X j'⟫_ℝ := by
  rfl

@[simp]
theorem rescaledNTKTwo_apply {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) (j j' : Fin k) :
    rescaledNTKTwo α m X W j j' = (m : ℝ) ^ (-(2 / α)) *
      ∑ i : Fin m, relu ⟪W.w0 i, X j⟫_ℝ * relu ⟪W.w0 i, X j'⟫_ℝ := by
  rfl

/-- Rescaled NTK matrix `\tilde{H}_m(W, X) = \tilde{H}_m^{(1)}(W, X) + \tilde{H}_m^{(2)}(W, X)`.
-/
def rescaledNTK {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    Matrix (Fin k) (Fin k) ℝ :=
  rescaledNTKOne α m X W + rescaledNTKTwo α m X W

/-- Unapplied definition of `rescaledNTK`. -/
theorem rescaledNTK_def {d k : ℕ} (α : ℝ) (m : ℕ) :
    @rescaledNTK d k α m = fun X W ↦ rescaledNTKOne α m X W + rescaledNTKTwo α m X W := by
  rfl

@[simp]
theorem rescaledNTK_apply {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) (j j' : Fin k) :
    rescaledNTK α m X W j j' =
      rescaledNTKOne α m X W j j' + rescaledNTKTwo α m X W j j' := by
  rfl

private theorem rpow_cancel_log {α : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (Real.log m) ^ (2 / α) *
      (((m : ℝ) * Real.log m) ^ (-(1 / α)) * ((m : ℝ) * Real.log m) ^ (-(1 / α))) =
      (m : ℝ) ^ (-(2 / α)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hmul_pos : 0 < (m : ℝ) * Real.log m := mul_pos hm_pos hlog_pos
  rw [← Real.rpow_add hmul_pos]
  have hpow : -(1 / α) + -(1 / α) = -(2 / α) := by ring
  rw [hpow, Real.mul_rpow hm_pos.le hlog_pos.le]
  calc
    (Real.log m) ^ (2 / α) * ((m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (-(2 / α)))
        = (m : ℝ) ^ (-(2 / α)) *
            ((Real.log m) ^ (2 / α) * (Real.log m) ^ (-(2 / α))) := by ring
    _ = (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (2 / α + -(2 / α)) := by
          rw [Real.rpow_add hlog_pos]
    _ = (m : ℝ) ^ (-(2 / α)) := by simp

/-- Entrywise identity expressing `rescaledNTKOne` as `(log m) ^ (2 / α)` times the inner
product of first-layer weight gradients. -/
theorem rescaledNTKOne_entry_eq_inner_gradW_w0 {d k : ℕ} (α : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) (j j' : Fin k) :
    (Real.log m) ^ (2 / α) * ⟪gradW_w0 α m (X j) W, gradW_w0 α m (X j') W⟫_ℝ =
      rescaledNTKOne α m X W j j' := by
  rw [PiLp.inner_apply, rescaledNTKOne_apply]
  have hinner :
      ∑ i : Fin m, ⟪gradW_w0 α m (X j) W i, gradW_w0 α m (X j') W i⟫_ℝ =
        (((m : ℝ) * Real.log m) ^ (-(1 / α)) * ((m : ℝ) * Real.log m) ^ (-(1 / α))) *
          ∑ i : Fin m, (W.w i) ^ 2 * ⟪X j, X j'⟫_ℝ *
            (if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) *
            (if 0 < ⟪W.w0 i, X j'⟫_ℝ then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [gradW_w0_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hinner, ← mul_assoc, rpow_cancel_log hm]

/-- Entrywise identity expressing `rescaledNTKTwo` as `(log m) ^ (2 / α)` times the inner
product of second-layer weight gradients. -/
theorem rescaledNTKTwo_entry_eq_inner_gradW_w {d k : ℕ} (α : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) (j j' : Fin k) :
    (Real.log m) ^ (2 / α) * ⟪gradW_w α m (X j) W, gradW_w α m (X j') W⟫_ℝ =
      rescaledNTKTwo α m X W j j' := by
  rw [PiLp.inner_apply, rescaledNTKTwo_apply]
  have hinner :
      ∑ i : Fin m, ⟪gradW_w α m (X j) W i, gradW_w α m (X j') W i⟫_ℝ =
        (((m : ℝ) * Real.log m) ^ (-(1 / α)) * ((m : ℝ) * Real.log m) ^ (-(1 / α))) *
          ∑ i : Fin m, relu ⟪W.w0 i, X j⟫_ℝ * relu ⟪W.w0 i, X j'⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [gradW_w_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner, ← mul_assoc, rpow_cancel_log hm]

/-- Scaling the empirical NTK by `(log m) ^ (2 / α)` recovers the decomposed rescaled NTK
for every `m ≥ 2`. -/
theorem rescaledNTK_eq_rpow_smul_ntkMatrix {d k : ℕ} (α : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    (Real.log m) ^ (2 / α) • ntkMatrix α m X W = rescaledNTK α m X W := by
  ext j j'
  simp only [Matrix.smul_apply, smul_eq_mul, ntkMatrix_apply, rescaledNTK_apply]
  rw [WithLp.prod_inner_apply]
  change (Real.log m) ^ (2 / α) *
      (⟪gradW_w0 α m (X j) W, gradW_w0 α m (X j') W⟫_ℝ +
        ⟪gradW_w α m (X j) W, gradW_w α m (X j') W⟫_ℝ) = _
  rw [mul_add, rescaledNTKOne_entry_eq_inner_gradW_w0 α hm X W j j',
    rescaledNTKTwo_entry_eq_inner_gradW_w α hm X W j j']

/-- The empirical NTK `ntkMatrix` is positive semi-definite. -/
theorem posSemidef_ntkMatrix {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    (ntkMatrix α m X W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext j j'
    simp only [Matrix.conjTranspose_apply, star_trivial, ntkMatrix_apply, real_inner_comm]
  · have hquad : star v ⬝ᵥ (ntkMatrix α m X W *ᵥ v) =
        ‖∑ j : Fin k, v j • gradW α m (X j) W‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sum]
      simp only [dotProduct, star_trivial, Matrix.mulVec, ntkMatrix_apply, sum_inner,
        real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [real_inner_comm]
      ring
    rw [hquad]
    exact sq_nonneg _

/-- The first-layer rescaled NTK component `rescaledNTKOne` is positive semi-definite. -/
theorem posSemidef_rescaledNTKOne {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    (rescaledNTKOne α m X W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext j j'
    simp only [Matrix.conjTranspose_apply, star_trivial, rescaledNTKOne_apply]
    congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [real_inner_comm]
    ring
  · have hquad : star v ⬝ᵥ (rescaledNTKOne α m X W *ᵥ v) =
        (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (W.w i) ^ 2 *
          ‖∑ j : Fin k, (v j * if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) • X j‖ ^ 2 := by
      have hlhs : star v ⬝ᵥ (rescaledNTKOne α m X W *ᵥ v) =
          ∑ j : Fin k, ∑ j' : Fin k, ∑ i : Fin m,
            (m : ℝ) ^ (-(2 / α)) * ((W.w i) ^ 2 *
              ((v j * if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) *
                ((v j' * if 0 < ⟪W.w0 i, X j'⟫_ℝ then (1 : ℝ) else 0) * ⟪X j, X j'⟫_ℝ))) := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, rescaledNTKOne_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        ring
      have hrhs : (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (W.w i) ^ 2 *
            ‖∑ j : Fin k, (v j * if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) • X j‖ ^ 2 =
          ∑ i : Fin m, ∑ j : Fin k, ∑ j' : Fin k,
            (m : ℝ) ^ (-(2 / α)) * ((W.w i) ^ 2 *
              ((v j * if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) *
                ((v j' * if 0 < ⟪W.w0 i, X j'⟫_ℝ then (1 : ℝ) else 0) * ⟪X j, X j'⟫_ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← real_inner_self_eq_norm_sq, inner_sum]
        simp_rw [sum_inner, real_inner_smul_left, real_inner_smul_right]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [real_inner_comm (X j') (X j)]
        ring
      rw [hlhs, hrhs]
      trans (∑ j : Fin k, ∑ i : Fin m, ∑ j' : Fin k,
        (m : ℝ) ^ (-(2 / α)) * ((W.w i) ^ 2 *
          ((v j * if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) *
            ((v j' * if 0 < ⟪W.w0 i, X j'⟫_ℝ then (1 : ℝ) else 0) * ⟪X j, X j'⟫_ℝ))))
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    rw [hquad]
    refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) ?_
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The second-layer rescaled NTK component `rescaledNTKTwo` is positive semi-definite. -/
theorem posSemidef_rescaledNTKTwo {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    (rescaledNTKTwo α m X W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext j j'
    simp only [Matrix.conjTranspose_apply, star_trivial, rescaledNTKTwo_apply]
    congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  · have hquad : star v ⬝ᵥ (rescaledNTKTwo α m X W *ᵥ v) =
        (m : ℝ) ^ (-(2 / α)) *
          ∑ i : Fin m, (∑ j : Fin k, v j * relu ⟪W.w0 i, X j⟫_ℝ) ^ 2 := by
      have hlhs : star v ⬝ᵥ (rescaledNTKTwo α m X W *ᵥ v) =
          ∑ j : Fin k, ∑ j' : Fin k, ∑ i : Fin m,
            (m : ℝ) ^ (-(2 / α)) *
              (v j * relu ⟪W.w0 i, X j⟫_ℝ * (v j' * relu ⟪W.w0 i, X j'⟫_ℝ)) := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, rescaledNTKTwo_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        ring
      have hrhs : (m : ℝ) ^ (-(2 / α)) *
            ∑ i : Fin m, (∑ j : Fin k, v j * relu ⟪W.w0 i, X j⟫_ℝ) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin k, ∑ j' : Fin k,
            (m : ℝ) ^ (-(2 / α)) *
              (v j * relu ⟪W.w0 i, X j⟫_ℝ * (v j' * relu ⟪W.w0 i, X j'⟫_ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      rw [hlhs, hrhs]
      trans (∑ j : Fin k, ∑ i : Fin m, ∑ j' : Fin k,
        (m : ℝ) ^ (-(2 / α)) *
          (v j * relu ⟪W.w0 i, X j⟫_ℝ * (v j' * relu ⟪W.w0 i, X j'⟫_ℝ)))
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    rw [hquad]
    refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) ?_
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The full rescaled NTK `rescaledNTK` is positive semi-definite. -/
theorem posSemidef_rescaledNTK {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) :
    (rescaledNTK α m X W).PosSemidef := by
  rw [rescaledNTK_def]
  exact (posSemidef_rescaledNTKOne α m X W).add (posSemidef_rescaledNTKTwo α m X W)

@[fun_prop]
theorem measurable_ntkMatrix {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : NNWeights d m ↦ ntkMatrix α m X W) := by
  rw [ntkMatrix_def]
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun j' ↦ ?_
  change Measurable (fun W : NNWeights d m ↦ ⟪gradW α m (X j) W, gradW α m (X j') W⟫_ℝ)
  exact continuous_inner.measurable.comp
    ((measurable_gradW α m (X j)).prodMk (measurable_gradW α m (X j')))

@[fun_prop]
theorem measurable_rescaledNTKOne {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : NNWeights d m ↦ rescaledNTKOne α m X W) := by
  rw [rescaledNTKOne_def]
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun j' ↦ ?_
  change Measurable (fun W : NNWeights d m ↦ (m : ℝ) ^ (-(2 / α)) *
    ∑ i : Fin m, (W.w i) ^ 2 * ⟪X j, X j'⟫_ℝ *
      (if 0 < ⟪W.w0 i, X j⟫_ℝ then (1 : ℝ) else 0) *
      (if 0 < ⟪W.w0 i, X j'⟫_ℝ then (1 : ℝ) else 0))
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hind (x : EuclideanSpace ℝ (Fin d)) :
      Measurable (fun W : NNWeights d m ↦ if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0) :=
    Measurable.ite
      (measurableSet_lt measurable_const
        (((NNWeights.continuous_w0 i).inner continuous_const).measurable))
      measurable_const measurable_const
  exact ((((NNWeights.measurable_w i).pow_const 2).mul measurable_const).mul (hind (X j))).mul
    (hind (X j'))

@[fun_prop]
theorem continuous_rescaledNTKTwo {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun W : NNWeights d m ↦ rescaledNTKTwo α m X W) := by
  rw [rescaledNTKTwo_def]
  refine continuous_pi fun j ↦ continuous_pi fun j' ↦ ?_
  change Continuous (fun W : NNWeights d m ↦ (m : ℝ) ^ (-(2 / α)) *
    ∑ i : Fin m, relu ⟪W.w0 i, X j⟫_ℝ * relu ⟪W.w0 i, X j'⟫_ℝ)
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (continuous_relu.comp ((NNWeights.continuous_w0 i).inner continuous_const)).mul
    (continuous_relu.comp ((NNWeights.continuous_w0 i).inner continuous_const))

@[fun_prop]
theorem measurable_rescaledNTKTwo {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : NNWeights d m ↦ rescaledNTKTwo α m X W) :=
  (continuous_rescaledNTKTwo α m X).measurable

@[fun_prop]
theorem measurable_rescaledNTK {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : NNWeights d m ↦ rescaledNTK α m X W) := by
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun j' ↦ ?_
  simp only [rescaledNTK_apply]
  exact ((measurable_pi_apply j').comp ((measurable_pi_apply j).comp
    (measurable_rescaledNTKOne α m X))).add
    ((measurable_pi_apply j').comp ((measurable_pi_apply j).comp
    (measurable_rescaledNTKTwo α m X)))

end Papers.arxiv_2206_08065
