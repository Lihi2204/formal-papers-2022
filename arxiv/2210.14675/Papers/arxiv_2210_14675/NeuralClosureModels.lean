module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Melchers, Daan Crommelin, Barry Koren,
   Vlado Menkovski, Benjamin Sanderse, "Comparison of neural closure models for discretised
   PDEs", arXiv:2210.14675 (v2), https://arxiv.org/abs/2210.14675, DOI:
   https://doi.org/10.1016/j.camwa.2023.04.030. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2210_14675.Preliminaries
public import Papers.arxiv_2210_14675.ErrorBounds
public import Papers.arxiv_2210_14675.DiscretisedPDEs

/-!
# Neural Closure Model Convolutional Architectures

This module formalizes the convolutional neural network closure architectures from Section 4 and
Appendix B.1 of Melchers, Crommelin, Koren, Menkovski, and Sanderse, *Comparison of neural closure
models for discretised PDEs* (`arXiv:2210.14675v2`), under standard Lean axioms:

1. **Quadratic feature lift and periodic 1D convolutional evaluation**: the non-trainable first
   layer $\mathbf{u} \mapsto [(\mathbf{u}_i)_i, (\mathbf{u}_i^2)_i]$ lifting a scalar periodic grid
   state to two channels, paired with centered periodic 1D convolutional evaluation built directly
   on the shared `NeuralNetwork.Conv1DLayer` carrier, channelwise periodic translation
   equivariance, and final-layer scalar bias cancellation under $\Delta_{\mathrm{fwd}}$.
2. **Small CNN closure model (57 parameters) for Burgers' equation (`Table 4`)**: the 2-conv-layer
   architecture ($9$-wide $2 \to 2$ with $\tanh$, $9$-wide $2 \to 1$ linear, followed by
   $\Delta_{\mathrm{fwd}}$), exact layer and total parameter counts ($38 + 19 = 57$), discrete
   momentum conservation $\sum_i \mathrm{NN}(\mathbf{u}; \vartheta)_i = 0$, final-layer scalar bias
   invariance, periodic shift equivariance, and coupling with Jameson's Burgers operator.
3. **Large CNN closure model (533 parameters) for the Kuramoto-Sivashinsky equation (`Table 5`)**:
   the 6-conv-layer architecture ($5$-wide convolutions with channel progression
   $2 \to 4 \to 6 \to 6 \to 4 \to 2 \to 1$ and $\tanh$ hidden activations, followed by
   $\Delta_{\mathrm{fwd}}$), exact layer and total parameter counts
   ($44 + 126 + 186 + 124 + 42 + 11 = 533$), discrete momentum conservation, final-layer scalar
   bias invariance, periodic shift equivariance, and coupling with the semi-discrete KS operator.
4. **Periodic-grid to Euclidean coordinate bridges**: exact round-trip maps between periodic grid
   functions $\mathbb{Z}/N_x\mathbb{Z} \to \mathbb{R}$ and `EuclideanSpace ℝ (Fin N_x)` together
   with concrete $N_x = 64$ and $N_x = 128$ Euclidean CNN closure operators.

## Main declarations

* `Papers.arxiv_2210_14675.quadraticFeatureLift`,
  `Papers.arxiv_2210_14675.quadraticFeatureLift_periodicShift`,
  `Papers.arxiv_2210_14675.evalPeriodicConv1DLinear`,
  `Papers.arxiv_2210_14675.evalPeriodicConv1D`.
* `Papers.arxiv_2210_14675.SmallCNN`, `Papers.arxiv_2210_14675.SmallCNN.paramCount_eq`,
  `Papers.arxiv_2210_14675.smallCNNClosure`,
  `Papers.arxiv_2210_14675.sum_smallCNNClosure_eq_zero`,
  `Papers.arxiv_2210_14675.smallCNNClosure_conv3_bias_invariant`,
  `Papers.arxiv_2210_14675.smallCNNClosure_periodicShift`.
* `Papers.arxiv_2210_14675.LargeCNN`, `Papers.arxiv_2210_14675.LargeCNN.paramCount_eq`,
  `Papers.arxiv_2210_14675.largeCNNClosure`,
  `Papers.arxiv_2210_14675.sum_largeCNNClosure_eq_zero`,
  `Papers.arxiv_2210_14675.largeCNNClosure_conv7_bias_invariant`,
  `Papers.arxiv_2210_14675.largeCNNClosure_periodicShift`.
* `Papers.arxiv_2210_14675.zmodToEuclidean`, `Papers.arxiv_2210_14675.euclideanToZMod`,
  `Papers.arxiv_2210_14675.smallCNNEuclideanClosure`,
  `Papers.arxiv_2210_14675.largeCNNEuclideanClosure`.

## Source correspondence

* `6-appendix.tex`, Section B.1, lines 218–288,
  Table 4 and Table 5.
* `4-numerical-experiments.tex`, Section 4.1,
  lines 38–44, and Section 4.2, lines 189–191.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace NeuralNetwork

/-- 1D convolutional layer with `C_in` input channels, `C_out` output channels, and kernel
width `W`. -/
@[ext]
structure Conv1DLayer (C_in C_out W : ℕ) where
  /-- Convolutional kernel weights indexed by `(c_out, w, c_in)`. -/
  kernel : Fin C_out → Fin W → Fin C_in → ℝ
  /-- Output channel bias vector indexed by `c_out`. -/
  bias : Fin C_out → ℝ

/-- Number of trainable parameters in a `Conv1DLayer C_in C_out W`. -/
def Conv1DLayer.paramCount {C_in C_out W : ℕ} (_ : Conv1DLayer C_in C_out W) : ℕ :=
  C_out * C_in * W + C_out

end NeuralNetwork

namespace Papers.arxiv_2210_14675

/-! ### Section 1: Layer 1 — Two-Channel Quadratic Feature Lift -/

/-- The non-trainable initial feature-lift layer
$\mathbf{u} \mapsto \begin{bmatrix} (\mathbf{u}_i)_i & (\mathbf{u}_i^2)_i \end{bmatrix}$ mapping a
1D periodic grid state $\mathbf{u} : \mathbb{Z}/N_x\mathbb{Z} \to \mathbb{R}$ to a two-channel
spatial field $\mathrm{Fin}\,2 \to \mathbb{Z}/N_x\mathbb{Z} \to \mathbb{R}$. -/
def quadraticFeatureLift {N_x : ℕ} (u : ZMod N_x → ℝ) (c : Fin 2) (i : ZMod N_x) : ℝ :=
  if c.val = 0 then u i else (u i) ^ 2

theorem quadraticFeatureLift_def {N_x : ℕ} (u : ZMod N_x → ℝ) (c : Fin 2) (i : ZMod N_x) :
    quadraticFeatureLift u c i = if c.val = 0 then u i else (u i) ^ 2 := by rfl

/-- Channel $0$ of `quadraticFeatureLift` recovers the linear state component $\mathbf{u}_i$. -/
@[simp, grind =] theorem quadraticFeatureLift_zero {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    quadraticFeatureLift u 0 i = u i := by rfl

/-- Channel $1$ of `quadraticFeatureLift` computes the point-wise square $\mathbf{u}_i^2$. -/
@[simp, grind =] theorem quadraticFeatureLift_one {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    quadraticFeatureLift u 1 i = (u i) ^ 2 := by rfl

/-- The quadratic feature lift of the identically zero grid state vanishes in both channels. -/
@[simp] theorem quadraticFeatureLift_zero_state {N_x : ℕ} (c : Fin 2) :
    quadraticFeatureLift (0 : ZMod N_x → ℝ) c = 0 := by
  ext i; unfold quadraticFeatureLift; split_ifs <;> simp

/-- The quadratic feature lift commutes with periodic spatial translations in each channel. -/
theorem quadraticFeatureLift_periodicShift {N_x : ℕ}
    (s : ZMod N_x) (u : ZMod N_x → ℝ) (c : Fin 2) :
    quadraticFeatureLift (periodicShift s u) c = periodicShift s (quadraticFeatureLift u c) := by
  ext i; simp only [quadraticFeatureLift_def, periodicShift_apply]

@[simp] theorem quadraticFeatureLift_periodicShift_apply {N_x : ℕ}
    (s : ZMod N_x) (u : ZMod N_x → ℝ) (c : Fin 2) (i : ZMod N_x) :
    quadraticFeatureLift (periodicShift s u) c i = quadraticFeatureLift u c (i + s) := by
  rw [quadraticFeatureLift_periodicShift, periodicShift_apply]

/-! ### Section 2: Periodic 1D Evaluation on `NeuralNetwork.Conv1DLayer` -/

/-- Zero-initialized 1D convolutional layer with `C_in` input channels, `C_out` output channels,
and kernel width `W`. -/
def zeroConv1DLayer (C_in C_out W : ℕ) : NeuralNetwork.Conv1DLayer C_in C_out W := ⟨0, 0⟩

@[simp] theorem zeroConv1DLayer_kernel (C_in C_out W : ℕ) :
    (zeroConv1DLayer C_in C_out W).kernel = 0 := by rfl

@[simp] theorem zeroConv1DLayer_bias (C_in C_out W : ℕ) :
    (zeroConv1DLayer C_in C_out W).bias = 0 := by rfl

/-- Centered pre-activation (linear) periodic evaluation of a `NeuralNetwork.Conv1DLayer` on a
multi-channel periodic field $x : \mathrm{Fin}\,C_{\mathrm{in}} \to \mathbb{Z}/N_x\mathbb{Z} \to
\mathbb{R}$. For odd stencil width $W = 2r + 1$, the stencil samples symmetric offsets
$-r, \dots, +r$ around each grid cell $i \in \mathbb{Z}/N_x\mathbb{Z}$. -/
def evalPeriodicConv1DLinear {N_x C_in C_out W : ℕ}
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) (i : ZMod N_x) : ℝ :=
  layer.bias c_out +
    ∑ w : Fin W, ∑ c_in : Fin C_in,
      layer.kernel c_out w c_in * x c_in (i + (w.val : ZMod N_x) - ((W / 2 : ℕ) : ZMod N_x))

theorem evalPeriodicConv1DLinear_def {N_x C_in C_out W : ℕ}
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) (i : ZMod N_x) :
    evalPeriodicConv1DLinear layer x c_out i = layer.bias c_out +
      ∑ w : Fin W, ∑ c_in : Fin C_in,
        layer.kernel c_out w c_in *
          x c_in (i + (w.val : ZMod N_x) - ((W / 2 : ℕ) : ZMod N_x)) := by rfl

/-- Evaluating a zero-initialized convolutional layer yields identically zero. -/
@[simp] theorem evalPeriodicConv1DLinear_zero_layer {N_x C_in C_out W : ℕ}
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) :
    evalPeriodicConv1DLinear (zeroConv1DLayer C_in C_out W) x c_out = 0 := by
  ext i; simp [evalPeriodicConv1DLinear, zeroConv1DLayer]

/-- Evaluating a convolutional layer on the zero multi-channel field returns the channel bias. -/
@[simp] theorem evalPeriodicConv1DLinear_zero_input {N_x C_in C_out W : ℕ}
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W) (c_out : Fin C_out) (i : ZMod N_x) :
    evalPeriodicConv1DLinear layer (0 : Fin C_in → ZMod N_x → ℝ) c_out i = layer.bias c_out := by
  simp [evalPeriodicConv1DLinear]

/-- Channelwise periodic translation equivariance of `evalPeriodicConv1DLinear`: shifting every
input channel by $s \in \mathbb{Z}/N_x\mathbb{Z}$ shifts every output channel by $s$. -/
theorem evalPeriodicConv1DLinear_periodicShift {N_x C_in C_out W : ℕ}
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W) (s : ZMod N_x)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) :
    evalPeriodicConv1DLinear layer (fun c ↦ periodicShift s (x c)) c_out =
      periodicShift s (evalPeriodicConv1DLinear layer x c_out) := by
  ext i; simp only [evalPeriodicConv1DLinear_def, periodicShift_apply]; congr 1
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun c_in _ ↦ ?_
  have h_idx : i + (w.val : ZMod N_x) - ((W / 2 : ℕ) : ZMod N_x) + s =
      i + s + (w.val : ZMod N_x) - ((W / 2 : ℕ) : ZMod N_x) := by ring
  rw [h_idx]

/-- Perturbing the bias vector of a 1D convolutional layer by $\delta$ adds the spatially uniform
scalar $\delta_{c_{\mathrm{out}}}$ to output channel $c_{\mathrm{out}}$. -/
theorem evalPeriodicConv1DLinear_bias_add {N_x C_in C_out W : ℕ}
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W) (δ : Fin C_out → ℝ)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) (i : ZMod N_x) :
    evalPeriodicConv1DLinear
        { kernel := layer.kernel, bias := fun c ↦ layer.bias c + δ c } x c_out i =
      evalPeriodicConv1DLinear layer x c_out i + δ c_out := by
  unfold evalPeriodicConv1DLinear; ring

/-- If two periodic convolutional layers share the same kernel weights, their linear outputs differ
only by the spatially constant difference of their bias parameters. -/
theorem evalPeriodicConv1DLinear_eq_add_bias_sub_of_kernel_eq {N_x C_in C_out W : ℕ}
    (layer₁ layer₂ : NeuralNetwork.Conv1DLayer C_in C_out W) (hk : layer₁.kernel = layer₂.kernel)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) (i : ZMod N_x) :
    evalPeriodicConv1DLinear layer₁ x c_out i =
      evalPeriodicConv1DLinear layer₂ x c_out i + (layer₁.bias c_out - layer₂.bias c_out) := by
  unfold evalPeriodicConv1DLinear; rw [hk]; ring

/-- Applying the forward-difference operator $\Delta_{\mathrm{fwd}}$ to the output of a linear
convolutional layer eliminates any dependence on the layer's bias parameters. -/
theorem fwdDiff_evalPeriodicConv1DLinear_eq_of_kernel_eq {N_x C_in C_out W : ℕ}
    (layer₁ layer₂ : NeuralNetwork.Conv1DLayer C_in C_out W) (hk : layer₁.kernel = layer₂.kernel)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) :
    fwdDiff (evalPeriodicConv1DLinear layer₁ x c_out) =
      fwdDiff (evalPeriodicConv1DLinear layer₂ x c_out) := by
  have hfun : evalPeriodicConv1DLinear layer₁ x c_out =
      fun i ↦ evalPeriodicConv1DLinear layer₂ x c_out i +
        (layer₁.bias c_out - layer₂.bias c_out) := by
    ext i; exact evalPeriodicConv1DLinear_eq_add_bias_sub_of_kernel_eq layer₁ layer₂ hk x c_out i
  rw [hfun, fwdDiff_add_const]

/-- Activated periodic evaluation of a `NeuralNetwork.Conv1DLayer` with elementwise activation
function $\sigma : \mathbb{R} \to \mathbb{R}$ (such as $\tanh$). -/
def evalPeriodicConv1D {N_x C_in C_out W : ℕ} (σ : ℝ → ℝ)
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) (i : ZMod N_x) : ℝ :=
  σ (evalPeriodicConv1DLinear layer x c_out i)

theorem evalPeriodicConv1D_def {N_x C_in C_out W : ℕ} (σ : ℝ → ℝ)
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) (i : ZMod N_x) :
    evalPeriodicConv1D σ layer x c_out i = σ (evalPeriodicConv1DLinear layer x c_out i) := by rfl

@[simp, grind =] theorem evalPeriodicConv1D_id {N_x C_in C_out W : ℕ}
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) :
    evalPeriodicConv1D id layer x c_out = evalPeriodicConv1DLinear layer x c_out := by rfl

/-- Evaluating a zero-initialized convolutional layer with $\tanh$ activation produces zero. -/
@[simp] theorem evalPeriodicConv1D_tanh_zero_layer {N_x C_in C_out W : ℕ}
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) :
    evalPeriodicConv1D Real.tanh (zeroConv1DLayer C_in C_out W) x c_out = 0 := by
  ext i; simp [evalPeriodicConv1D]

/-- Channelwise periodic translation equivariance of `evalPeriodicConv1D` for any point-wise
activation function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
theorem evalPeriodicConv1D_periodicShift {N_x C_in C_out W : ℕ} (σ : ℝ → ℝ)
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W) (s : ZMod N_x)
    (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) :
    evalPeriodicConv1D σ layer (fun c ↦ periodicShift s (x c)) c_out =
      periodicShift s (evalPeriodicConv1D σ layer x c_out) := by
  ext i; simp only [evalPeriodicConv1D_def, periodicShift_apply]
  have hlin := congr_fun (evalPeriodicConv1DLinear_periodicShift layer s x c_out) i
  rw [periodicShift_apply] at hlin; rw [hlin]

private theorem evalPeriodicConv1D_periodicShift_fun {N_x C_in C_out W : ℕ} (σ : ℝ → ℝ)
    (layer : NeuralNetwork.Conv1DLayer C_in C_out W) (s : ZMod N_x)
    (x : Fin C_in → ZMod N_x → ℝ) :
    evalPeriodicConv1D σ layer (fun c ↦ periodicShift s (x c)) =
      fun c ↦ periodicShift s (evalPeriodicConv1D σ layer x c) := by
  ext c i; exact congr_fun (evalPeriodicConv1D_periodicShift σ layer s x c) i

/-! ### Section 3: Table 4 — Small CNN Closure Architecture for Burgers' Equation (57 Parameters) -/

/-- The Small CNN closure architecture (`Table 4`) for Burgers' equation: Layer 2 ($9$-wide conv,
$2 \to 2$ channels, $\tanh$, $38$ parameters) and Layer 3 ($9$-wide conv, $2 \to 1$ channels,
linear, $19$ parameters), followed by $\Delta_{\mathrm{fwd}}$. -/
@[ext]
structure SmallCNN where
  /-- Layer 2: $9$-wide convolution from $2$ to $2$ channels (followed by $\tanh$). -/
  conv2 : NeuralNetwork.Conv1DLayer 2 2 9
  /-- Layer 3: $9$-wide convolution from $2$ to $1$ channel (before $\Delta_{\mathrm{fwd}}$). -/
  conv3 : NeuralNetwork.Conv1DLayer 2 1 9

instance : Zero SmallCNN := ⟨⟨zeroConv1DLayer 2 2 9, zeroConv1DLayer 2 1 9⟩⟩
instance : Inhabited SmallCNN := ⟨0⟩
@[simp] theorem SmallCNN.zero_conv2 : (0 : SmallCNN).conv2 = zeroConv1DLayer 2 2 9 := by rfl
@[simp] theorem SmallCNN.zero_conv3 : (0 : SmallCNN).conv3 = zeroConv1DLayer 2 1 9 := by rfl

/-- Total trainable parameter count of the Small CNN architecture (`Table 4`). -/
def SmallCNN.paramCount (ϑ : SmallCNN) : ℕ := ϑ.conv2.paramCount + ϑ.conv3.paramCount

theorem SmallCNN.paramCount_def (ϑ : SmallCNN) :
    ϑ.paramCount = ϑ.conv2.paramCount + ϑ.conv3.paramCount := by rfl

/-- Layer 2 of the Small CNN ($9$-wide conv, $2 \to 2$ channels) has $38$ trainable parameters. -/
theorem SmallCNN.conv2_paramCount (ϑ : SmallCNN) : ϑ.conv2.paramCount = 38 := by rfl

/-- Layer 3 of the Small CNN ($9$-wide conv, $2 \to 1$ channels) has $19$ trainable parameters. -/
theorem SmallCNN.conv3_paramCount (ϑ : SmallCNN) : ϑ.conv3.paramCount = 19 := by rfl

/-- The Small CNN closure model has exactly $38 + 19 = 57$ trainable parameters (`Table 4`). -/
theorem SmallCNN.paramCount_eq (ϑ : SmallCNN) : ϑ.paramCount = 57 := by rfl

/-- Hidden activation field produced by Layer 2 of the Small CNN. -/
noncomputable def smallCNNHidden {N_x : ℕ} (ϑ : SmallCNN) (u : ZMod N_x → ℝ) :
    Fin 2 → ZMod N_x → ℝ := evalPeriodicConv1D Real.tanh ϑ.conv2 (quadraticFeatureLift u)

theorem smallCNNHidden_def {N_x : ℕ} (ϑ : SmallCNN) (u : ZMod N_x → ℝ) :
    smallCNNHidden ϑ u = evalPeriodicConv1D Real.tanh ϑ.conv2 (quadraticFeatureLift u) := by rfl

/-- Periodic translation equivariance of the hidden representation `smallCNNHidden`. -/
theorem smallCNNHidden_periodicShift {N_x : ℕ} (s : ZMod N_x) (ϑ : SmallCNN)
    (u : ZMod N_x → ℝ) (c : Fin 2) :
    smallCNNHidden ϑ (periodicShift s u) c = periodicShift s (smallCNNHidden ϑ u c) := by
  unfold smallCNNHidden
  have h1 : quadraticFeatureLift (periodicShift s u) =
      fun c' ↦ periodicShift s (quadraticFeatureLift u c') := by
    ext c' i; exact congr_fun (quadraticFeatureLift_periodicShift s u c') i
  rw [h1, evalPeriodicConv1D_periodicShift]

/-- Scalar field output of Layer 3 of the Small CNN prior to $\Delta_{\mathrm{fwd}}$. -/
noncomputable def smallCNNPreDiff {N_x : ℕ} (ϑ : SmallCNN) (u : ZMod N_x → ℝ) :
    ZMod N_x → ℝ := evalPeriodicConv1DLinear ϑ.conv3 (smallCNNHidden ϑ u) 0

theorem smallCNNPreDiff_def {N_x : ℕ} (ϑ : SmallCNN) (u : ZMod N_x → ℝ) :
    smallCNNPreDiff ϑ u = evalPeriodicConv1DLinear ϑ.conv3 (smallCNNHidden ϑ u) 0 := by rfl

@[simp] theorem smallCNNPreDiff_zero_params {N_x : ℕ} (u : ZMod N_x → ℝ) :
    smallCNNPreDiff (0 : SmallCNN) u = 0 := by unfold smallCNNPreDiff; simp

/-- Periodic translation equivariance of the pre-difference output `smallCNNPreDiff`. -/
theorem smallCNNPreDiff_periodicShift {N_x : ℕ} (s : ZMod N_x) (ϑ : SmallCNN)
    (u : ZMod N_x → ℝ) :
    smallCNNPreDiff ϑ (periodicShift s u) = periodicShift s (smallCNNPreDiff ϑ u) := by
  unfold smallCNNPreDiff
  have h1 : smallCNNHidden ϑ (periodicShift s u) =
      fun c ↦ periodicShift s (smallCNNHidden ϑ u c) := by
    ext c i; exact congr_fun (smallCNNHidden_periodicShift s ϑ u c) i
  rw [h1, evalPeriodicConv1DLinear_periodicShift]

/-- Complete Small CNN closure operator $\mathrm{NN}_{\mathrm{small}}(\mathbf{u}; \vartheta) =
\Delta_{\mathrm{fwd}}(\mathrm{smallCNNPreDiff}(\vartheta, \mathbf{u}))$ (`Table 4`). -/
noncomputable def smallCNNClosure {N_x : ℕ} (u : ZMod N_x → ℝ) (ϑ : SmallCNN) :
    ZMod N_x → ℝ := fwdDiff (smallCNNPreDiff ϑ u)

theorem smallCNNClosure_def {N_x : ℕ} (u : ZMod N_x → ℝ) (ϑ : SmallCNN) :
    smallCNNClosure u ϑ = fwdDiff (smallCNNPreDiff ϑ u) := by rfl

@[simp, grind =]
theorem smallCNNClosure_apply {N_x : ℕ} (u : ZMod N_x → ℝ) (ϑ : SmallCNN) (i : ZMod N_x) :
    smallCNNClosure u ϑ i = smallCNNPreDiff ϑ u (i + 1) - smallCNNPreDiff ϑ u i := by
  rw [smallCNNClosure_def, fwdDiff_apply]

/-- At zero parameters $\vartheta = 0$, the Small CNN closure output vanishes identically. -/
@[simp] theorem smallCNNClosure_zero_params {N_x : ℕ} (u : ZMod N_x → ℝ) :
    smallCNNClosure u (0 : SmallCNN) = 0 := by simp [smallCNNClosure]

/-- Discrete momentum conservation for the Small CNN closure model: the components of
$\mathrm{NN}_{\mathrm{small}}(\mathbf{u}; \vartheta)$ sum to zero over $\mathbb{Z}/N_x\mathbb{Z}$.
-/
theorem sum_smallCNNClosure_eq_zero {N_x : ℕ} [NeZero N_x]
    (u : ZMod N_x → ℝ) (ϑ : SmallCNN) :
    ∑ i : ZMod N_x, smallCNNClosure u ϑ i = 0 := sum_fwdDiff_eq_zero (smallCNNPreDiff ϑ u)

/-- Exact invariance of the Small CNN closure output under the final convolutional layer's scalar
bias parameter `conv3.bias`. -/
theorem smallCNNClosure_conv3_bias_invariant {N_x : ℕ} (u : ZMod N_x → ℝ)
    (ϑ₁ ϑ₂ : SmallCNN) (h2 : ϑ₁.conv2 = ϑ₂.conv2)
    (hk3 : ϑ₁.conv3.kernel = ϑ₂.conv3.kernel) :
    smallCNNClosure u ϑ₁ = smallCNNClosure u ϑ₂ := by
  unfold smallCNNClosure smallCNNPreDiff smallCNNHidden; rw [h2]
  exact fwdDiff_evalPeriodicConv1DLinear_eq_of_kernel_eq ϑ₁.conv3 ϑ₂.conv3 hk3
    (evalPeriodicConv1D Real.tanh ϑ₂.conv2 (quadraticFeatureLift u)) 0

/-- Periodic translation equivariance of the Small CNN closure model. -/
theorem smallCNNClosure_periodicShift {N_x : ℕ} (s : ZMod N_x) (u : ZMod N_x → ℝ)
    (ϑ : SmallCNN) :
    smallCNNClosure (periodicShift s u) ϑ = periodicShift s (smallCNNClosure u ϑ) := by
  unfold smallCNNClosure; rw [smallCNNPreDiff_periodicShift, fwdDiff_periodicShift]

/-- On any spatially constant periodic state, the Small CNN closure vanishes identically. -/
theorem smallCNNClosure_const {N_x : ℕ} (c : ℝ) (ϑ : SmallCNN) :
    smallCNNClosure (fun (_ : ZMod N_x) ↦ c) ϑ = 0 := by
  have hconst : smallCNNPreDiff ϑ (fun (_ : ZMod N_x) ↦ c) =
      fun (_ : ZMod N_x) ↦ smallCNNPreDiff ϑ (fun (_ : ZMod N_x) ↦ c) 0 := by
    ext i
    have h1 : periodicShift i (fun (_ : ZMod N_x) ↦ c) = fun (_ : ZMod N_x) ↦ c := by
      ext j; rw [periodicShift_apply]
    have hshift := congr_fun (smallCNNPreDiff_periodicShift i ϑ (fun (_ : ZMod N_x) ↦ c)) 0
    rw [h1, periodicShift_apply, zero_add] at hshift
    exact hshift.symm
  rw [smallCNNClosure_def, hconst, fwdDiff_const]

/-- Full semi-discrete Burgers neural closure right-hand side combining a baseline coarse
discretization $f$ with the 57-parameter `smallCNNClosure`. -/
noncomputable def burgersSmallCNNModelRHS {N_x : ℕ}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : SmallCNN) :
    ZMod N_x → ℝ := closureModelRHS f smallCNNClosure u ϑ

theorem burgersSmallCNNModelRHS_eq_conservingClosureRHS {N_x : ℕ}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : SmallCNN) :
    burgersSmallCNNModelRHS f u ϑ =
      conservingClosureRHS f (fun w θ ↦ smallCNNPreDiff θ w) u ϑ := by
  ext i; simp [burgersSmallCNNModelRHS]

/-- Total spatial sum conservation of `burgersSmallCNNModelRHS`. -/
theorem sum_burgersSmallCNNModelRHS_eq_sum_coarse {N_x : ℕ} [NeZero N_x]
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : SmallCNN) :
    ∑ i : ZMod N_x, burgersSmallCNNModelRHS f u ϑ i = ∑ i : ZMod N_x, f u i := by
  rw [burgersSmallCNNModelRHS_eq_conservingClosureRHS]
  exact sum_conservingClosureRHS_eq_sum_coarse f (fun w θ ↦ smallCNNPreDiff θ w) u ϑ

/-- Coupled discrete momentum conservation for Jameson's Burgers discretization combined with the
57-parameter `smallCNNClosure`. -/
theorem sum_burgersSmallCNNModelRHS_burgersRHS_eq_zero {N_x : ℕ} [NeZero N_x]
    (ν dx : ℝ) (u : ZMod N_x → ℝ) (ϑ : SmallCNN) :
    ∑ i : ZMod N_x, burgersSmallCNNModelRHS (burgersRHS ν dx) u ϑ i = 0 := by
  rw [sum_burgersSmallCNNModelRHS_eq_sum_coarse, sum_burgersRHS_eq_zero]

/-- Periodic translation equivariance of the coupled Burgers + Small CNN closure right-hand side. -/
theorem burgersSmallCNNModelRHS_burgersRHS_periodicShift {N_x : ℕ}
    (ν dx : ℝ) (s : ZMod N_x) (u : ZMod N_x → ℝ) (ϑ : SmallCNN) :
    burgersSmallCNNModelRHS (burgersRHS ν dx) (periodicShift s u) ϑ =
      periodicShift s (burgersSmallCNNModelRHS (burgersRHS ν dx) u ϑ) := by
  unfold burgersSmallCNNModelRHS
  ext i
  rw [periodicShift_apply, closureModelRHS_apply, closureModelRHS_apply, Pi.add_apply, Pi.add_apply,
    congr_fun (burgersRHS_periodicShift ν dx s u) i,
    congr_fun (smallCNNClosure_periodicShift s u ϑ) i,
    periodicShift_apply, periodicShift_apply]

/-! ### Section 4: Table 5 — Large CNN Closure Architecture for the KS Equation (533 Parameters) -/

/-- The Large CNN closure architecture (`Table 5`) for the Kuramoto-Sivashinsky equation,
comprising six $5$-wide periodic convolutional layers with channel progression
$2 \to 4 \to 6 \to 6 \to 4 \to 2 \to 1$, followed by $\Delta_{\mathrm{fwd}}$. -/
@[ext]
structure LargeCNN where
  /-- Layer 2: $5$-wide convolution from $2$ to $4$ channels ($\tanh$). -/
  conv2 : NeuralNetwork.Conv1DLayer 2 4 5
  /-- Layer 3: $5$-wide convolution from $4$ to $6$ channels ($\tanh$). -/
  conv3 : NeuralNetwork.Conv1DLayer 4 6 5
  /-- Layer 4: $5$-wide convolution from $6$ to $6$ channels ($\tanh$). -/
  conv4 : NeuralNetwork.Conv1DLayer 6 6 5
  /-- Layer 5: $5$-wide convolution from $6$ to $4$ channels ($\tanh$). -/
  conv5 : NeuralNetwork.Conv1DLayer 6 4 5
  /-- Layer 6: $5$-wide convolution from $4$ to $2$ channels ($\tanh$). -/
  conv6 : NeuralNetwork.Conv1DLayer 4 2 5
  /-- Layer 7: $5$-wide convolution from $2$ to $1$ channel (linear, before
  $\Delta_{\mathrm{fwd}}$). -/
  conv7 : NeuralNetwork.Conv1DLayer 2 1 5

instance : Zero LargeCNN :=
  ⟨⟨zeroConv1DLayer 2 4 5, zeroConv1DLayer 4 6 5, zeroConv1DLayer 6 6 5,
    zeroConv1DLayer 6 4 5, zeroConv1DLayer 4 2 5, zeroConv1DLayer 2 1 5⟩⟩
instance : Inhabited LargeCNN := ⟨0⟩
@[simp] theorem LargeCNN.zero_conv2 : (0 : LargeCNN).conv2 = zeroConv1DLayer 2 4 5 := by rfl
@[simp] theorem LargeCNN.zero_conv3 : (0 : LargeCNN).conv3 = zeroConv1DLayer 4 6 5 := by rfl
@[simp] theorem LargeCNN.zero_conv4 : (0 : LargeCNN).conv4 = zeroConv1DLayer 6 6 5 := by rfl
@[simp] theorem LargeCNN.zero_conv5 : (0 : LargeCNN).conv5 = zeroConv1DLayer 6 4 5 := by rfl
@[simp] theorem LargeCNN.zero_conv6 : (0 : LargeCNN).conv6 = zeroConv1DLayer 4 2 5 := by rfl
@[simp] theorem LargeCNN.zero_conv7 : (0 : LargeCNN).conv7 = zeroConv1DLayer 2 1 5 := by rfl

/-- Total trainable parameter count of the Large CNN architecture (`Table 5`). -/
def LargeCNN.paramCount (ϑ : LargeCNN) : ℕ :=
  ϑ.conv2.paramCount + ϑ.conv3.paramCount + ϑ.conv4.paramCount +
    ϑ.conv5.paramCount + ϑ.conv6.paramCount + ϑ.conv7.paramCount

theorem LargeCNN.paramCount_def (ϑ : LargeCNN) :
    ϑ.paramCount = ϑ.conv2.paramCount + ϑ.conv3.paramCount + ϑ.conv4.paramCount +
      ϑ.conv5.paramCount + ϑ.conv6.paramCount + ϑ.conv7.paramCount := by rfl

/-- Layer 2 of the Large CNN ($5$-wide conv, $2 \to 4$ channels) has $44$ trainable parameters. -/
theorem LargeCNN.conv2_paramCount (ϑ : LargeCNN) : ϑ.conv2.paramCount = 44 := by rfl
/-- Layer 3 of the Large CNN ($5$-wide conv, $4 \to 6$ channels) has $126$ trainable parameters. -/
theorem LargeCNN.conv3_paramCount (ϑ : LargeCNN) : ϑ.conv3.paramCount = 126 := by rfl
/-- Layer 4 of the Large CNN ($5$-wide conv, $6 \to 6$ channels) has $186$ trainable parameters. -/
theorem LargeCNN.conv4_paramCount (ϑ : LargeCNN) : ϑ.conv4.paramCount = 186 := by rfl
/-- Layer 5 of the Large CNN ($5$-wide conv, $6 \to 4$ channels) has $124$ trainable parameters. -/
theorem LargeCNN.conv5_paramCount (ϑ : LargeCNN) : ϑ.conv5.paramCount = 124 := by rfl
/-- Layer 6 of the Large CNN ($5$-wide conv, $4 \to 2$ channels) has $42$ trainable parameters. -/
theorem LargeCNN.conv6_paramCount (ϑ : LargeCNN) : ϑ.conv6.paramCount = 42 := by rfl
/-- Layer 7 of the Large CNN ($5$-wide conv, $2 \to 1$ channels) has $11$ trainable parameters. -/
theorem LargeCNN.conv7_paramCount (ϑ : LargeCNN) : ϑ.conv7.paramCount = 11 := by rfl

/-- The Large CNN closure model has exactly $44 + 126 + 186 + 124 + 42 + 11 = 533$ trainable
parameters (`Table 5`). -/
theorem LargeCNN.paramCount_eq (ϑ : LargeCNN) : ϑ.paramCount = 533 := by rfl

/-- Output of the five $\tanh$-activated hidden convolutional layers (Layers 2–6) of the Large CNN
applied to the quadratic feature lift of $\mathbf{u}$. -/
noncomputable def largeCNNHidden {N_x : ℕ} (ϑ : LargeCNN) (u : ZMod N_x → ℝ) :
    Fin 2 → ZMod N_x → ℝ :=
  let h2 := evalPeriodicConv1D Real.tanh ϑ.conv2 (quadraticFeatureLift u)
  let h3 := evalPeriodicConv1D Real.tanh ϑ.conv3 h2
  let h4 := evalPeriodicConv1D Real.tanh ϑ.conv4 h3
  let h5 := evalPeriodicConv1D Real.tanh ϑ.conv5 h4
  evalPeriodicConv1D Real.tanh ϑ.conv6 h5

theorem largeCNNHidden_def {N_x : ℕ} (ϑ : LargeCNN) (u : ZMod N_x → ℝ) :
    largeCNNHidden ϑ u =
      evalPeriodicConv1D Real.tanh ϑ.conv6 (evalPeriodicConv1D Real.tanh ϑ.conv5
        (evalPeriodicConv1D Real.tanh ϑ.conv4 (evalPeriodicConv1D Real.tanh ϑ.conv3
          (evalPeriodicConv1D Real.tanh ϑ.conv2 (quadraticFeatureLift u))))) := by rfl

/-- Periodic translation equivariance of the five-layer hidden representation `largeCNNHidden`. -/
theorem largeCNNHidden_periodicShift {N_x : ℕ} (s : ZMod N_x) (ϑ : LargeCNN)
    (u : ZMod N_x → ℝ) :
    largeCNNHidden ϑ (periodicShift s u) =
      fun c ↦ periodicShift s (largeCNNHidden ϑ u c) := by
  unfold largeCNNHidden; dsimp only
  have h1 : quadraticFeatureLift (periodicShift s u) =
      fun c ↦ periodicShift s (quadraticFeatureLift u c) := by
    ext c i; exact congr_fun (quadraticFeatureLift_periodicShift s u c) i
  rw [h1, evalPeriodicConv1D_periodicShift_fun, evalPeriodicConv1D_periodicShift_fun,
    evalPeriodicConv1D_periodicShift_fun, evalPeriodicConv1D_periodicShift_fun,
    evalPeriodicConv1D_periodicShift_fun]

/-- Scalar field output of Layer 7 of the Large CNN prior to $\Delta_{\mathrm{fwd}}$. -/
noncomputable def largeCNNPreDiff {N_x : ℕ} (ϑ : LargeCNN) (u : ZMod N_x → ℝ) :
    ZMod N_x → ℝ := evalPeriodicConv1DLinear ϑ.conv7 (largeCNNHidden ϑ u) 0

theorem largeCNNPreDiff_def {N_x : ℕ} (ϑ : LargeCNN) (u : ZMod N_x → ℝ) :
    largeCNNPreDiff ϑ u = evalPeriodicConv1DLinear ϑ.conv7 (largeCNNHidden ϑ u) 0 := by rfl

@[simp] theorem largeCNNPreDiff_zero_params {N_x : ℕ} (u : ZMod N_x → ℝ) :
    largeCNNPreDiff (0 : LargeCNN) u = 0 := by unfold largeCNNPreDiff; simp

/-- Periodic translation equivariance of the pre-difference output `largeCNNPreDiff`. -/
theorem largeCNNPreDiff_periodicShift {N_x : ℕ} (s : ZMod N_x) (ϑ : LargeCNN)
    (u : ZMod N_x → ℝ) :
    largeCNNPreDiff ϑ (periodicShift s u) = periodicShift s (largeCNNPreDiff ϑ u) := by
  unfold largeCNNPreDiff; rw [largeCNNHidden_periodicShift, evalPeriodicConv1DLinear_periodicShift]

/-- Complete Large CNN closure operator $\mathrm{NN}_{\mathrm{large}}(\mathbf{u}; \vartheta) =
\Delta_{\mathrm{fwd}}(\mathrm{largeCNNPreDiff}(\vartheta, \mathbf{u}))$ (`Table 5`). -/
noncomputable def largeCNNClosure {N_x : ℕ} (u : ZMod N_x → ℝ) (ϑ : LargeCNN) :
    ZMod N_x → ℝ := fwdDiff (largeCNNPreDiff ϑ u)

theorem largeCNNClosure_def {N_x : ℕ} (u : ZMod N_x → ℝ) (ϑ : LargeCNN) :
    largeCNNClosure u ϑ = fwdDiff (largeCNNPreDiff ϑ u) := by rfl

@[simp, grind =]
theorem largeCNNClosure_apply {N_x : ℕ} (u : ZMod N_x → ℝ) (ϑ : LargeCNN) (i : ZMod N_x) :
    largeCNNClosure u ϑ i = largeCNNPreDiff ϑ u (i + 1) - largeCNNPreDiff ϑ u i := by
  rw [largeCNNClosure_def, fwdDiff_apply]

/-- At zero parameters $\vartheta = 0$, the Large CNN closure output vanishes identically. -/
@[simp] theorem largeCNNClosure_zero_params {N_x : ℕ} (u : ZMod N_x → ℝ) :
    largeCNNClosure u (0 : LargeCNN) = 0 := by simp [largeCNNClosure]

/-- Discrete momentum conservation for the Large CNN closure model: the components of
$\mathrm{NN}_{\mathrm{large}}(\mathbf{u}; \vartheta)$ sum to zero over $\mathbb{Z}/N_x\mathbb{Z}$.
-/
theorem sum_largeCNNClosure_eq_zero {N_x : ℕ} [NeZero N_x]
    (u : ZMod N_x → ℝ) (ϑ : LargeCNN) :
    ∑ i : ZMod N_x, largeCNNClosure u ϑ i = 0 := sum_fwdDiff_eq_zero (largeCNNPreDiff ϑ u)

/-- Exact invariance of the Large CNN closure output under the final convolutional layer's scalar
bias parameter `conv7.bias`. -/
theorem largeCNNClosure_conv7_bias_invariant {N_x : ℕ} (u : ZMod N_x → ℝ)
    (ϑ₁ ϑ₂ : LargeCNN) (h2 : ϑ₁.conv2 = ϑ₂.conv2) (h3 : ϑ₁.conv3 = ϑ₂.conv3)
    (h4 : ϑ₁.conv4 = ϑ₂.conv4) (h5 : ϑ₁.conv5 = ϑ₂.conv5) (h6 : ϑ₁.conv6 = ϑ₂.conv6)
    (hk7 : ϑ₁.conv7.kernel = ϑ₂.conv7.kernel) :
    largeCNNClosure u ϑ₁ = largeCNNClosure u ϑ₂ := by
  unfold largeCNNClosure largeCNNPreDiff largeCNNHidden; rw [h2, h3, h4, h5, h6]
  exact fwdDiff_evalPeriodicConv1DLinear_eq_of_kernel_eq ϑ₁.conv7 ϑ₂.conv7 hk7 _ 0

/-- Periodic translation equivariance of the Large CNN closure model. -/
theorem largeCNNClosure_periodicShift {N_x : ℕ} (s : ZMod N_x) (u : ZMod N_x → ℝ)
    (ϑ : LargeCNN) :
    largeCNNClosure (periodicShift s u) ϑ = periodicShift s (largeCNNClosure u ϑ) := by
  unfold largeCNNClosure; rw [largeCNNPreDiff_periodicShift, fwdDiff_periodicShift]

/-- On any spatially constant periodic state, the Large CNN closure vanishes identically. -/
theorem largeCNNClosure_const {N_x : ℕ} (c : ℝ) (ϑ : LargeCNN) :
    largeCNNClosure (fun (_ : ZMod N_x) ↦ c) ϑ = 0 := by
  have hconst : largeCNNPreDiff ϑ (fun (_ : ZMod N_x) ↦ c) =
      fun (_ : ZMod N_x) ↦ largeCNNPreDiff ϑ (fun (_ : ZMod N_x) ↦ c) 0 := by
    ext i
    have h1 : periodicShift i (fun (_ : ZMod N_x) ↦ c) = fun (_ : ZMod N_x) ↦ c := by
      ext j; rw [periodicShift_apply]
    have hshift := congr_fun (largeCNNPreDiff_periodicShift i ϑ (fun (_ : ZMod N_x) ↦ c)) 0
    rw [h1, periodicShift_apply, zero_add] at hshift
    exact hshift.symm
  rw [largeCNNClosure_def, hconst, fwdDiff_const]

/-- Full semi-discrete Kuramoto-Sivashinsky neural closure right-hand side combining a baseline
coarse discretization $f$ with the 533-parameter `largeCNNClosure`. -/
noncomputable def ksLargeCNNModelRHS {N_x : ℕ}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : LargeCNN) :
    ZMod N_x → ℝ := closureModelRHS f largeCNNClosure u ϑ

theorem ksLargeCNNModelRHS_eq_conservingClosureRHS {N_x : ℕ}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : LargeCNN) :
    ksLargeCNNModelRHS f u ϑ =
      conservingClosureRHS f (fun w θ ↦ largeCNNPreDiff θ w) u ϑ := by
  ext i; simp [ksLargeCNNModelRHS]

/-- Total spatial sum conservation of `ksLargeCNNModelRHS`. -/
theorem sum_ksLargeCNNModelRHS_eq_sum_coarse {N_x : ℕ} [NeZero N_x]
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : LargeCNN) :
    ∑ i : ZMod N_x, ksLargeCNNModelRHS f u ϑ i = ∑ i : ZMod N_x, f u i := by
  rw [ksLargeCNNModelRHS_eq_conservingClosureRHS]
  exact sum_conservingClosureRHS_eq_sum_coarse f (fun w θ ↦ largeCNNPreDiff θ w) u ϑ

/-- Coupled discrete momentum conservation for the Kuramoto-Sivashinsky discretization combined with
the 533-parameter `largeCNNClosure`. -/
theorem sum_ksLargeCNNModelRHS_ksRHS_eq_zero {N_x : ℕ} [NeZero N_x]
    (dx : ℝ) (u : ZMod N_x → ℝ) (ϑ : LargeCNN) :
    ∑ i : ZMod N_x, ksLargeCNNModelRHS (ksRHS dx) u ϑ i = 0 := by
  rw [sum_ksLargeCNNModelRHS_eq_sum_coarse, sum_ksRHS_eq_zero]

/-- Periodic translation equivariance of the coupled Kuramoto-Sivashinsky + Large CNN closure
right-hand side. -/
theorem ksLargeCNNModelRHS_ksRHS_periodicShift {N_x : ℕ}
    (dx : ℝ) (s : ZMod N_x) (u : ZMod N_x → ℝ) (ϑ : LargeCNN) :
    ksLargeCNNModelRHS (ksRHS dx) (periodicShift s u) ϑ =
      periodicShift s (ksLargeCNNModelRHS (ksRHS dx) u ϑ) := by
  unfold ksLargeCNNModelRHS
  ext i
  rw [periodicShift_apply, closureModelRHS_apply, closureModelRHS_apply, Pi.add_apply, Pi.add_apply,
    congr_fun (ksRHS_periodicShift dx s u) i,
    congr_fun (largeCNNClosure_periodicShift s u ϑ) i,
    periodicShift_apply, periodicShift_apply]

/-! ### Section 5: Periodic-Grid to Euclidean State Bridges -/

/-- Coordinate bridge embedding a 1D periodic grid function $u : \mathbb{Z}/N_x\mathbb{Z} \to
\mathbb{R}$ into the finite-volume Euclidean state space $\mathbb{R}^{N_x}$. -/
def zmodToEuclidean {N_x : ℕ} (u : ZMod N_x → ℝ) : EuclideanSpace ℝ (Fin N_x) :=
  WithLp.toLp 2 (fun i : Fin N_x ↦ u (i.val : ZMod N_x))

theorem zmodToEuclidean_def {N_x : ℕ} (u : ZMod N_x → ℝ) :
    zmodToEuclidean u = WithLp.toLp 2 (fun i : Fin N_x ↦ u (i.val : ZMod N_x)) := by rfl

@[simp, grind =] theorem zmodToEuclidean_apply {N_x : ℕ} (u : ZMod N_x → ℝ) (i : Fin N_x) :
    zmodToEuclidean u i = u (i.val : ZMod N_x) := by rfl

@[simp] theorem zmodToEuclidean_zero {N_x : ℕ} : zmodToEuclidean (0 : ZMod N_x → ℝ) = 0 := by rfl

theorem zmodToEuclidean_add {N_x : ℕ} (u v : ZMod N_x → ℝ) :
    zmodToEuclidean (u + v) = zmodToEuclidean u + zmodToEuclidean v := by
  refine PiLp.ext fun i ↦ ?_; rfl

theorem zmodToEuclidean_sub {N_x : ℕ} (u v : ZMod N_x → ℝ) :
    zmodToEuclidean (u - v) = zmodToEuclidean u - zmodToEuclidean v := by
  refine PiLp.ext fun i ↦ ?_; rfl

theorem zmodToEuclidean_smul {N_x : ℕ} (c : ℝ) (u : ZMod N_x → ℝ) :
    zmodToEuclidean (c • u) = c • zmodToEuclidean u := by
  refine PiLp.ext fun i ↦ ?_; rfl

/-- Coordinate bridge extracting a 1D periodic grid function $\mathbb{Z}/N_x\mathbb{Z} \to
\mathbb{R}$ from a finite-volume Euclidean state vector in $\mathbb{R}^{N_x}$. -/
def euclideanToZMod {N_x : ℕ} [NeZero N_x] (u : EuclideanSpace ℝ (Fin N_x)) : ZMod N_x → ℝ :=
  fun i ↦ u ⟨i.val, ZMod.val_lt i⟩

theorem euclideanToZMod_def {N_x : ℕ} [NeZero N_x] (u : EuclideanSpace ℝ (Fin N_x)) :
    euclideanToZMod u = fun i ↦ u ⟨i.val, ZMod.val_lt i⟩ := by rfl

@[simp, grind =] theorem euclideanToZMod_apply {N_x : ℕ} [NeZero N_x]
    (u : EuclideanSpace ℝ (Fin N_x)) (i : ZMod N_x) :
    euclideanToZMod u i = u ⟨i.val, ZMod.val_lt i⟩ := by rfl

@[simp] theorem euclideanToZMod_zero {N_x : ℕ} [NeZero N_x] :
    euclideanToZMod (0 : EuclideanSpace ℝ (Fin N_x)) = 0 := by rfl

/-- Round-trip identity: embedding $\mathbb{R}^{N_x}$ into $\mathbb{Z}/N_x\mathbb{Z} \to \mathbb{R}$
and back recovers the original Euclidean vector. -/
@[simp] theorem zmodToEuclidean_euclideanToZMod {N_x : ℕ} [NeZero N_x]
    (u : EuclideanSpace ℝ (Fin N_x)) : zmodToEuclidean (euclideanToZMod u) = u := by
  refine PiLp.ext fun i ↦ ?_
  simp only [zmodToEuclidean_apply, euclideanToZMod_apply]
  have hfin : (⟨(i.val : ZMod N_x).val, ZMod.val_lt _⟩ : Fin N_x) = i :=
    Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  rw [hfin]

/-- Round-trip identity: converting $\mathbb{Z}/N_x\mathbb{Z} \to \mathbb{R}$ to $\mathbb{R}^{N_x}$
and back recovers the original periodic grid function. -/
@[simp] theorem euclideanToZMod_zmodToEuclidean {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    euclideanToZMod (zmodToEuclidean u) = u := by
  ext i; simp only [euclideanToZMod_apply, zmodToEuclidean_apply, ZMod.natCast_zmod_val]

/-- Concrete 57-parameter Small CNN closure operator on $\mathbb{R}^{64}$
(`EuclideanSpace ℝ (Fin 64)`). -/
noncomputable def smallCNNEuclideanClosure
    (u : EuclideanSpace ℝ (Fin 64)) (ϑ : SmallCNN) : EuclideanSpace ℝ (Fin 64) :=
  zmodToEuclidean (smallCNNClosure (euclideanToZMod u) ϑ)

theorem smallCNNEuclideanClosure_def (u : EuclideanSpace ℝ (Fin 64)) (ϑ : SmallCNN) :
    smallCNNEuclideanClosure u ϑ = zmodToEuclidean (smallCNNClosure (euclideanToZMod u) ϑ) := by
  rfl

@[simp, grind =]
theorem smallCNNEuclideanClosure_apply (u : EuclideanSpace ℝ (Fin 64)) (ϑ : SmallCNN)
    (i : Fin 64) :
    smallCNNEuclideanClosure u ϑ i = smallCNNClosure (euclideanToZMod u) ϑ (i.val : ZMod 64) := by
  rfl

@[simp] theorem smallCNNEuclideanClosure_zero_params (u : EuclideanSpace ℝ (Fin 64)) :
    smallCNNEuclideanClosure u 0 = 0 := by simp [smallCNNEuclideanClosure]

/-- Concrete 533-parameter Large CNN closure operator on $\mathbb{R}^{128}$
(`EuclideanSpace ℝ (Fin 128)`). -/
noncomputable def largeCNNEuclideanClosure
    (u : EuclideanSpace ℝ (Fin 128)) (ϑ : LargeCNN) : EuclideanSpace ℝ (Fin 128) :=
  zmodToEuclidean (largeCNNClosure (euclideanToZMod u) ϑ)

theorem largeCNNEuclideanClosure_def (u : EuclideanSpace ℝ (Fin 128)) (ϑ : LargeCNN) :
    largeCNNEuclideanClosure u ϑ = zmodToEuclidean (largeCNNClosure (euclideanToZMod u) ϑ) := by
  rfl

@[simp, grind =]
theorem largeCNNEuclideanClosure_apply (u : EuclideanSpace ℝ (Fin 128)) (ϑ : LargeCNN)
    (i : Fin 128) :
    largeCNNEuclideanClosure u ϑ i = largeCNNClosure (euclideanToZMod u) ϑ (i.val : ZMod 128) := by
  rfl

@[simp] theorem largeCNNEuclideanClosure_zero_params (u : EuclideanSpace ℝ (Fin 128)) :
    largeCNNEuclideanClosure u 0 = 0 := by simp [largeCNNEuclideanClosure]

end Papers.arxiv_2210_14675
