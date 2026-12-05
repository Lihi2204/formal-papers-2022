module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Abbasi, Ebrahim Bedeer, "Deep
   Learning-based List Sphere Decoding for Faster-than-Nyquist (FTN) Signaling Detection",
   arXiv:2204.07569 (v1), https://arxiv.org/abs/2204.07569. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2204_07569.ListSphereDecoding

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Deep Learning-based Radius Regression and Testing-Phase DL-LSD Algorithm

This module formalizes Sections III.B and III.C (including Algorithm 1) of Sina Abbasi and
Ebrahim Bedeer, *"Deep Learning-based List Sphere Decoding for Faster-than-Nyquist (FTN) Signaling
Detection"* (`arXiv:2204.07569v1`), under standard Lean axioms.

In the training phase (Section III.B), a ReLU-activated neural network $f(\cdot, \theta)$ (with
two 128-neuron recurrent hidden layers followed by a 64-neuron fully connected hidden layer)
predicts the initial sphere radius $\hat{R}^{(i)} = f(\bm{y}^{(i)}, \theta)$ under the
mean-squared error (MSE) objective $L(\theta)$ and mini-batch MSE $\tilde{L}_t(\theta)$ trained
via Adam. In the testing phase (Section III.C, Algorithm 1), starting from $d = f(\bm{y}, \theta)$,
the radius is incremented by $\delta_d > 0$ until at least $N_{\mathrm{L}}$ lattice points lie
inside the hypersphere, after which the $N_{\mathrm{L}}$ closest points are selected to compute
the approximate LLR $\tilde{L}_D$.

## Main declarations

* `Papers.arxiv_2204_07569.reluPredictedRadius`,
  `Papers.arxiv_2204_07569.reluRnnLayerStep`,
  `Papers.arxiv_2204_07569.reluDenseLayer`,
  `Papers.arxiv_2204_07569.dlLsdFiveLayerPredictor`: ReLU-rectified initial radius prediction,
  ReLU RNN and dense layer transitions, and the Section III.B five-layer `(N, 128, 128, 64, 1)`
  predictor.
* `Papers.arxiv_2204_07569.mseLoss`,
  `Papers.arxiv_2204_07569.miniBatchMseLoss`,
  `Papers.arxiv_2204_07569.mean_miniBatchMseLoss_eq_mseLoss`,
  `Papers.arxiv_2204_07569.dlLsdAdamStep`,
  `Papers.arxiv_2204_07569.dlLsdAdamRollout`,
  `Papers.arxiv_2204_07569.abs_dlLsdAdamRollout_step_le_of_bounded`: full and mini-batch MSE
  losses, epoch mini-batch averaging identity, and Adam optimizer updates and step bounds.
* `Papers.arxiv_2204_07569.dlLsdRadiusAtStep`,
  `Papers.arxiv_2204_07569.exists_step_card_sphereCandidates_ge`,
  `Papers.arxiv_2204_07569.dlLsdStoppingStep`,
  `Papers.arxiv_2204_07569.dlLsdStoppingStep_eq_zero_iff`,
  `Papers.arxiv_2204_07569.dlLsdFinalList`,
  `Papers.arxiv_2204_07569.card_dlLsdFinalList`,
  `Papers.arxiv_2204_07569.dlLsdFinalList_globally_closest`,
  `Papers.arxiv_2204_07569.conditionalLikelihood_le_of_mem_dlLsdFinalList`,
  `Papers.arxiv_2204_07569.dlLsdApproxLLR`: DL-LSD radius-expansion schedule, guaranteed
  finite termination, exact cardinality $N_{\mathrm{L}}$, global $N_{\mathrm{L}}$-closest and
  maximum-likelihood optimality across $\bm{\mathcal{X}}$, and approximate LLR output.
* `Papers.arxiv_2204_07569.not_exists_step_of_gt_two_pow`,
  `Papers.arxiv_2204_07569.not_exists_step_of_delta_nonpos`,
  `Papers.arxiv_2204_07569.exists_closest_list_empty_half_list`,
  `Papers.arxiv_2204_07569.exists_dlLsd_nontrivial_witness`: sharpness counterexamples,
  empty-half-list boundary witness, and joint intended-domain non-vacuity witness.

## Source correspondence

* Section III.B (`main.tex`, lines 222–244, , , ):
  `reluPredictedRadius`, `reluRnnLayerStep`, `reluDenseLayer`, `dlLsdFiveLayerPredictor`,
  `mseLoss`, `miniBatchMseLoss`, `mean_miniBatchMseLoss_eq_mseLoss`, `dlLsdAdamStep`,
  `dlLsdAdamRollout`, `abs_dlLsdAdamRollout_step_le_of_bounded`.
* Section III.C and Algorithm 1 (`main.tex`, lines 247–279, ):
  `dlLsdRadiusAtStep`, `exists_step_card_sphereCandidates_ge`, `dlLsdStoppingStep`,
  `dlLsdStoppingStep_eq_zero_iff`, `dlLsdFinalList`, `card_dlLsdFinalList`,
  `dlLsdFinalList_globally_closest`, `conditionalLikelihood_le_of_mem_dlLsdFinalList`,
  `dlLsdApproxLLR`.

## Formalization Notes

See `README.md#formalization-notes` (Sections 4 and 5) for the empty-half-list boundary
condition in  and the explicit termination hypotheses $0 < \delta_d$ and
$N_{\mathrm{L}} \le 2^N$ for Algorithm 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_07569

open Matrix Real
open scoped BigOperators

/-! ### 1. ReLU Radius Regression, Five-Layer Architecture, MSE Loss, and Adam Updates -/

/-- ReLU-rectified predicted initial radius `NeuralNetwork.relu (rawRadius y θ)` ensuring
nonnegativity via the canonical `NeuralNetwork.relu` activation from
`PaperLib.NumericalAnalysis.NeuralNetwork.Operations` (Section III.B). -/
def reluPredictedRadius {N : ℕ} {Θ : Type*}
    (rawRadius : EuclideanSpace ℝ (Fin N) → Θ → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (θ : Θ) : ℝ :=
  NeuralNetwork.relu (rawRadius y θ)

theorem reluPredictedRadius_def {N : ℕ} {Θ : Type*}
    (rawRadius : EuclideanSpace ℝ (Fin N) → Θ → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (θ : Θ) :
    reluPredictedRadius rawRadius y θ = NeuralNetwork.relu (rawRadius y θ) := by rfl

@[simp, grind =]
theorem reluPredictedRadius_apply {N : ℕ} {Θ : Type*}
    (rawRadius : EuclideanSpace ℝ (Fin N) → Θ → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (θ : Θ) :
    reluPredictedRadius rawRadius y θ = NeuralNetwork.relu (rawRadius y θ) := by rfl

theorem reluPredictedRadius_nonneg {N : ℕ} {Θ : Type*}
    (rawRadius : EuclideanSpace ℝ (Fin N) → Θ → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (θ : Θ) :
    0 ≤ reluPredictedRadius rawRadius y θ :=
  NeuralNetwork.relu_nonneg _

/-- Single time-step update of a ReLU-activated recurrent neural network (RNN) hidden layer of
width `d_hid` receiving input `x : Fin d_in → ℝ` and previous state `h_prev : Fin d_hid → ℝ`
(Section III.B, line 231). -/
def reluRnnLayerStep {d_in d_hid : ℕ}
    (W_ih : Matrix (Fin d_hid) (Fin d_in) ℝ) (W_hh : Matrix (Fin d_hid) (Fin d_hid) ℝ)
    (b : Fin d_hid → ℝ) (x : Fin d_in → ℝ) (h_prev : Fin d_hid → ℝ) : Fin d_hid → ℝ :=
  fun i ↦ NeuralNetwork.relu ((W_ih *ᵥ x) i + (W_hh *ᵥ h_prev) i + b i)

theorem reluRnnLayerStep_nonneg {d_in d_hid : ℕ}
    (W_ih : Matrix (Fin d_hid) (Fin d_in) ℝ) (W_hh : Matrix (Fin d_hid) (Fin d_hid) ℝ)
    (b : Fin d_hid → ℝ) (x : Fin d_in → ℝ) (h_prev : Fin d_hid → ℝ) (i : Fin d_hid) :
    0 ≤ reluRnnLayerStep W_ih W_hh b x h_prev i :=
  NeuralNetwork.relu_nonneg _

/-- Single ReLU-activated fully connected hidden layer mapping `Fin d_in → ℝ` to
`Fin d_out → ℝ` (Section III.B, line 231). -/
def reluDenseLayer {d_in d_out : ℕ}
    (W : Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ) (z : Fin d_in → ℝ) :
    Fin d_out → ℝ :=
  fun i ↦ NeuralNetwork.relu ((W *ᵥ z) i + b i)

theorem reluDenseLayer_nonneg {d_in d_out : ℕ}
    (W : Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ) (z : Fin d_in → ℝ)
    (i : Fin d_out) :
    0 ≤ reluDenseLayer W b z i :=
  NeuralNetwork.relu_nonneg _

/-- Five-layer DL-LSD radius predictor from Section III.B (`main.tex`, line 231):
an $N$-dimensional input sequence $\bm{y}$ passes sequentially through two 128-neuron ReLU RNN
hidden layers, a 64-neuron ReLU fully connected hidden layer, and a ReLU-rectified scalar output
neuron. -/
def dlLsdFiveLayerPredictor {N : ℕ}
    (W_ih₁ : Matrix (Fin 128) (Fin 1) ℝ) (W_hh₁ : Matrix (Fin 128) (Fin 128) ℝ)
    (b₁ : Fin 128 → ℝ)
    (W_ih₂ : Matrix (Fin 128) (Fin 128) ℝ) (W_hh₂ : Matrix (Fin 128) (Fin 128) ℝ)
    (b₂ : Fin 128 → ℝ)
    (W_fc : Matrix (Fin 64) (Fin 128) ℝ) (b_fc : Fin 64 → ℝ)
    (w_out : Fin 64 → ℝ) (b_out : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let stateFin : (Fin 128 → ℝ) × (Fin 128 → ℝ) :=
    (List.ofFn y.ofLp).foldl
      (fun (st : (Fin 128 → ℝ) × (Fin 128 → ℝ)) (yt : ℝ) ↦
        let h₁ := reluRnnLayerStep W_ih₁ W_hh₁ b₁ (fun _ ↦ yt) st.1
        let h₂ := reluRnnLayerStep W_ih₂ W_hh₂ b₂ h₁ st.2
        (h₁, h₂))
      (0, 0)
  let h₃ := reluDenseLayer W_fc b_fc stateFin.2
  NeuralNetwork.relu (dotProduct w_out h₃ + b_out)

theorem dlLsdFiveLayerPredictor_nonneg {N : ℕ}
    (W_ih₁ : Matrix (Fin 128) (Fin 1) ℝ) (W_hh₁ : Matrix (Fin 128) (Fin 128) ℝ)
    (b₁ : Fin 128 → ℝ)
    (W_ih₂ : Matrix (Fin 128) (Fin 128) ℝ) (W_hh₂ : Matrix (Fin 128) (Fin 128) ℝ)
    (b₂ : Fin 128 → ℝ)
    (W_fc : Matrix (Fin 64) (Fin 128) ℝ) (b_fc : Fin 64 → ℝ)
    (w_out : Fin 64 → ℝ) (b_out : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ dlLsdFiveLayerPredictor W_ih₁ W_hh₁ b₁ W_ih₂ W_hh₂ b₂ W_fc b_fc w_out b_out y :=
  NeuralNetwork.relu_nonneg _

/-- **Equation (13)**: full-dataset mean squared error (MSE) loss
$$L(\theta) = \frac{1}{|S|} \sum_{i \in S} \left(R^{(i)} - f(\bm{y}^{(i)}, \theta)\right)^2$$
for training pairs $\{(\bm{y}^{(i)}, R^{(i)})\}_{i \in S}$ and neural-network predictor
$\hat{R}^{(i)} = f(\bm{y}^{(i)}, \theta)$. -/
def mseLoss {N : ℕ} {Θ ι : Type*} (S : Finset ι) (y : ι → EuclideanSpace ℝ (Fin N))
    (R : ι → ℝ) (f : EuclideanSpace ℝ (Fin N) → Θ → ℝ) (θ : Θ) : ℝ :=
  (∑ i ∈ S, (R i - f (y i) θ) ^ 2) / (S.card : ℝ)

theorem mseLoss_def {N : ℕ} {Θ ι : Type*} (S : Finset ι) (y : ι → EuclideanSpace ℝ (Fin N))
    (R : ι → ℝ) (f : EuclideanSpace ℝ (Fin N) → Θ → ℝ) (θ : Θ) :
    mseLoss S y R f θ = (∑ i ∈ S, (R i - f (y i) θ) ^ 2) / (S.card : ℝ) := by rfl

@[simp, grind =]
theorem mseLoss_apply {N : ℕ} {Θ ι : Type*} (S : Finset ι) (y : ι → EuclideanSpace ℝ (Fin N))
    (R : ι → ℝ) (f : EuclideanSpace ℝ (Fin N) → Θ → ℝ) (θ : Θ) :
    mseLoss S y R f θ = (∑ i ∈ S, (R i - f (y i) θ) ^ 2) / (S.card : ℝ) := by rfl

/-- **Equation (14)**: mini-batch mean squared error loss
$$\tilde{L}_t(\theta) = \frac{1}{|S_t|} \sum_{i \in S_t}
  \left(R^{(i)} - f(\bm{y}^{(i)}, \theta)\right)^2$$
over mini-batch $S_t$. -/
def miniBatchMseLoss {N : ℕ} {Θ ι : Type*} (S_t : Finset ι) (y : ι → EuclideanSpace ℝ (Fin N))
    (R : ι → ℝ) (f : EuclideanSpace ℝ (Fin N) → Θ → ℝ) (θ : Θ) : ℝ :=
  (∑ i ∈ S_t, (R i - f (y i) θ) ^ 2) / (S_t.card : ℝ)

theorem miniBatchMseLoss_def {N : ℕ} {Θ ι : Type*} (S_t : Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin N)) (R : ι → ℝ)
    (f : EuclideanSpace ℝ (Fin N) → Θ → ℝ) (θ : Θ) :
    miniBatchMseLoss S_t y R f θ = (∑ i ∈ S_t, (R i - f (y i) θ) ^ 2) / (S_t.card : ℝ) := by rfl

theorem miniBatchMseLoss_eq_mseLoss {N : ℕ} {Θ ι : Type*} (S_t : Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin N)) (R : ι → ℝ)
    (f : EuclideanSpace ℝ (Fin N) → Θ → ℝ) (θ : Θ) :
    miniBatchMseLoss S_t y R f θ = mseLoss S_t y R f θ := by rfl

theorem mseLoss_nonneg {N : ℕ} {Θ ι : Type*} (S : Finset ι) (y : ι → EuclideanSpace ℝ (Fin N))
    (R : ι → ℝ) (f : EuclideanSpace ℝ (Fin N) → Θ → ℝ) (θ : Θ) :
    0 ≤ mseLoss S y R f θ := by
  rw [mseLoss_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem mseLoss_eq_zero_iff {N : ℕ} {Θ ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (y : ι → EuclideanSpace ℝ (Fin N)) (R : ι → ℝ)
    (f : EuclideanSpace ℝ (Fin N) → Θ → ℝ) (θ : Θ) :
    mseLoss S y R f θ = 0 ↔ ∀ i ∈ S, f (y i) θ = R i := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  rw [mseLoss_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h i hi
    have hsq := h i hi
    rw [sq_eq_zero_iff, sub_eq_zero] at hsq
    exact hsq.symm
  · intro h i hi
    rw [h i hi, sub_self, sq, mul_zero]

/-- Exact mini-batch averaging identity for Equations (13) and (14): if $S$ is partitioned into $B$
pairwise-disjoint mini-batches $S_t$ of equal cardinality $|S_t| = m$ ($|S| = B m$), then the mean
of the mini-batch MSE losses $\tilde{L}_t(\theta)$ equals the full MSE loss $L(\theta)$. -/
theorem mean_miniBatchMseLoss_eq_mseLoss {N B m : ℕ} {Θ ι : Type*} [DecidableEq ι]
    (S : Finset ι) (batches : Fin B → Finset ι)
    (hpart : S = Finset.univ.biUnion batches)
    (hdisj : ∀ t₁ t₂ : Fin B, t₁ ≠ t₂ → Disjoint (batches t₁) (batches t₂))
    (hcard : ∀ t : Fin B, (batches t).card = m)
    (y : ι → EuclideanSpace ℝ (Fin N)) (R : ι → ℝ)
    (f : EuclideanSpace ℝ (Fin N) → Θ → ℝ) (θ : Θ) :
    (∑ t : Fin B, miniBatchMseLoss (batches t) y R f θ) / (B : ℝ) = mseLoss S y R f θ := by
  have hS_card : S.card = B * m := by
    rw [hpart, Finset.card_biUnion (fun t _ t' _ htt' ↦ hdisj t t' htt')]
    simp [hcard]
  have hS_sum : (∑ i ∈ S, (R i - f (y i) θ) ^ 2) =
      ∑ t : Fin B, ∑ i ∈ batches t, (R i - f (y i) θ) ^ 2 := by
    rw [hpart, Finset.sum_biUnion (fun t _ t' _ htt' ↦ hdisj t t' htt')]
  simp_rw [miniBatchMseLoss_def, hcard]
  rw [← Finset.sum_div, div_div, mul_comm (m : ℝ) (B : ℝ), ← hS_sum, mseLoss_def, hS_card]
  push_cast
  rfl

/-- Single Adam optimization update of neural-network parameters $\theta : \kappa \to \mathbb{R}$
under a mini-batch MSE gradient `gradθ` using `Optimization.adamStep` from
`PaperLib.Optimization.FirstOrder.Adam` (Section III.B, line 243). -/
def dlLsdAdamStep {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (gradθ : κ → ℝ) : Optimization.AdamState κ :=
  Optimization.adamStep cfg st gradθ

theorem dlLsdAdamStep_def {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (gradθ : κ → ℝ) :
    dlLsdAdamStep cfg st gradθ = Optimization.adamStep cfg st gradθ := by rfl

theorem dlLsdAdamStep_params_eq_hat {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (gradθ : κ → ℝ) (i : κ) :
    (dlLsdAdamStep cfg st gradθ).params i = st.params i - cfg.lr *
      (Optimization.adamFirstMomentHat cfg (dlLsdAdamStep cfg st gradθ) i /
        (Real.sqrt (Optimization.adamSecondMomentHat cfg (dlLsdAdamStep cfg st gradθ) i) +
          cfg.eps)) :=
  Optimization.adamStep_params_eq_hat cfg st gradθ i

/-- Multi-step Adam training rollout over mini-batch gradients `grad : ℕ → (κ → ℝ) → (κ → ℝ)`
starting from `Optimization.AdamState.init θ₀`. -/
def dlLsdAdamRollout {κ : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (κ → ℝ) → (κ → ℝ)) (n : ℕ) (θ₀ : κ → ℝ) : Optimization.AdamState κ :=
  Optimization.adamRollout cfg grad n (Optimization.AdamState.init θ₀)

theorem abs_dlLsdAdamRollout_step_le_of_bounded {κ : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (κ → ℝ) → (κ → ℝ)) (n : ℕ) (θ₀ : κ → ℝ) (i : κ) (G : ℝ)
    (hcfg : cfg.IsAdmissible)
    (hG : ∀ k ≤ n, |grad k (dlLsdAdamRollout cfg grad k θ₀).params i| ≤ G) :
    |(dlLsdAdamRollout cfg grad (n + 1) θ₀).params i -
        (dlLsdAdamRollout cfg grad n θ₀).params i| ≤
      cfg.lr * G / cfg.eps :=
  Optimization.abs_adamRollout_init_step_le_of_bounded cfg grad n θ₀ i G hcfg hG

/-! ### 2. DL-LSD Testing-Phase Algorithm (Algorithm 1, ) -/

/-- Radius $d_m = d_0 + m \delta_d$ at iteration $m$ of the DL-LSD radius-expansion loop in
Algorithm 1. -/
def dlLsdRadiusAtStep (d₀ δ_d : ℝ) (m : ℕ) : ℝ :=
  d₀ + (m : ℝ) * δ_d

theorem dlLsdRadiusAtStep_def (d₀ δ_d : ℝ) (m : ℕ) :
    dlLsdRadiusAtStep d₀ δ_d m = d₀ + (m : ℝ) * δ_d := by rfl

@[simp, grind =]
theorem dlLsdRadiusAtStep_apply (d₀ δ_d : ℝ) (m : ℕ) :
    dlLsdRadiusAtStep d₀ δ_d m = d₀ + (m : ℝ) * δ_d := by rfl

theorem dlLsdRadiusAtStep_zero (d₀ δ_d : ℝ) : dlLsdRadiusAtStep d₀ δ_d 0 = d₀ := by
  simp [dlLsdRadiusAtStep]

theorem dlLsdRadiusAtStep_succ (d₀ δ_d : ℝ) (m : ℕ) :
    dlLsdRadiusAtStep d₀ δ_d (m + 1) = dlLsdRadiusAtStep d₀ δ_d m + δ_d := by
  simp only [dlLsdRadiusAtStep_def, Nat.cast_add, Nat.cast_one]
  ring

theorem dlLsdRadiusAtStep_mono (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 ≤ δ_d) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    dlLsdRadiusAtStep d₀ δ_d m₁ ≤ dlLsdRadiusAtStep d₀ δ_d m₂ := by
  rw [dlLsdRadiusAtStep_def, dlLsdRadiusAtStep_def]
  have hm' : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  nlinarith

theorem sphereCandidates_dlLsdRadiusAtStep_mono {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 ≤ δ_d) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m₁) ⊆
      sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m₂) :=
  sphereCandidates_mono H y (dlLsdRadiusAtStep_mono d₀ hδ hm)

/-- Termination of the DL-LSD `while` loop (Algorithm 1): whenever the radius increment satisfies
$0 < \delta_d$ and the target list size satisfies $N_{\mathrm{L}} \le 2^N$, there exists a finite
step $m \in \mathbb{N}$ at which the hypersphere contains at least $N_{\mathrm{L}}$ lattice points.
-/
theorem exists_step_card_sphereCandidates_ge {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) :
    ∃ m : ℕ, N_L ≤ (sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m)).card := by
  obtain ⟨R, _, hR⟩ := exists_radius_sphereCandidates_eq_univ H y
  obtain ⟨m, hm⟩ := exists_nat_gt ((R - d₀) / δ_d)
  refine ⟨m, ?_⟩
  have hRm : R ≤ dlLsdRadiusAtStep d₀ δ_d m := by
    rw [dlLsdRadiusAtStep_def]
    have hm' : R - d₀ < (m : ℝ) * δ_d := (div_lt_iff₀ hδ).mp hm
    linarith
  have huniv : sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro x
    have hx : x ∈ sphereCandidates H y R := by rw [hR]; exact Finset.mem_univ x
    exact sphereCandidates_mono H y hRm hx
  rw [huniv, Finset.card_univ, card_bpskCandidateSpace]
  exact hNL

/-- Minimal iteration count $m^\star$ at which Algorithm 1 exits the
radius-expansion `while` loop with $|\mathrm{LSD}(\bm{H}, \bm{y}, d_0 + m^\star \delta_d)| \ge
N_{\mathrm{L}}$. -/
def dlLsdStoppingStep {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) : ℕ :=
  Nat.find (exists_step_card_sphereCandidates_ge H y d₀ hδ hNL)

theorem dlLsdStoppingStep_eq_zero_iff {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) :
    dlLsdStoppingStep H y d₀ hδ hNL = 0 ↔ N_L ≤ (sphereCandidates H y d₀).card := by
  rw [dlLsdStoppingStep, Nat.find_eq_zero, dlLsdRadiusAtStep_zero]

theorem le_card_dlLsdFinalSphereCandidates {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) :
    N_L ≤ (sphereCandidates H y
      (dlLsdRadiusAtStep d₀ δ_d (dlLsdStoppingStep H y d₀ hδ hNL))).card :=
  Nat.find_spec (exists_step_card_sphereCandidates_ge H y d₀ hδ hNL)

theorem card_dlLsdRadiusAtStep_lt_of_lt_stoppingStep {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) {m : ℕ} (hm : m < dlLsdStoppingStep H y d₀ hδ hNL) :
    (sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m)).card < N_L :=
  Nat.lt_of_not_ge (Nat.find_min (exists_step_card_sphereCandidates_ge H y d₀ hδ hNL) hm)

/-- Final $N_{\mathrm{L}}$-element candidate list $\bm{\mathcal{L}}$ returned by Algorithm 1,
selecting the $N_{\mathrm{L}}$ closest points to $\bm{y}$ from the terminal
hypersphere. -/
def dlLsdFinalList {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) : Finset (Fin N → Bool) :=
  closestCandidates H y N_L
    (sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d (dlLsdStoppingStep H y d₀ hδ hNL)))

theorem dlLsdFinalList_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) :
    dlLsdFinalList H y d₀ hδ hNL =
      closestCandidates H y N_L
        (sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d (dlLsdStoppingStep H y d₀ hδ hNL))) :=
  by rfl

/-- Exact cardinality guarantee of Algorithm 1: the returned list
$\bm{\mathcal{L}}$ contains exactly $N_{\mathrm{L}}$ lattice points. -/
theorem card_dlLsdFinalList {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) :
    (dlLsdFinalList H y d₀ hδ hNL).card = N_L :=
  card_closestCandidates_of_le H y (le_card_dlLsdFinalSphereCandidates H y d₀ hδ hNL)

/-- Global $N_{\mathrm{L}}$-closest optimality of Algorithm 1: every point $u$ in the returned
list $\bm{\mathcal{L}}$ is at least as close to $\bm{y}$ as every point $v \in \bm{\mathcal{X}}
\setminus \bm{\mathcal{L}}$. -/
theorem dlLsdFinalList_globally_closest {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) {u v : Fin N → Bool}
    (hu : u ∈ dlLsdFinalList H y d₀ hδ hNL) (hv : v ∉ dlLsdFinalList H y d₀ hδ hNL) :
    skewedLatticeDist H y u ≤ skewedLatticeDist H y v := by
  let R := dlLsdRadiusAtStep d₀ δ_d (dlLsdStoppingStep H y d₀ hδ hNL)
  let S := sphereCandidates H y R
  have huS : u ∈ S := closestCandidates_subset H y N_L S hu
  by_cases hvS : v ∈ S
  · exact skewedLatticeDist_le_of_mem_closestCandidates H y N_L S hu hvS hv
  · have huR : skewedLatticeDist H y u ≤ R := mem_sphereCandidates_iff.mp huS
    have hvR : R < skewedLatticeDist H y v := by
      rw [mem_sphereCandidates_iff] at hvS
      exact lt_of_not_ge hvS
    exact huR.trans hvR.le

/-- Likelihood optimality corollary of Algorithm 1: for $\sigma \ne 0$, every candidate $u$ in the
returned list $\bm{\mathcal{L}}$ has conditional Gaussian likelihood at least as large as every
excluded candidate $v \notin \bm{\mathcal{L}}$. -/
theorem conditionalLikelihood_le_of_mem_dlLsdFinalList {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ)
    {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ} (hNL : N_L ≤ 2 ^ N) {u v : Fin N → Bool}
    (hu : u ∈ dlLsdFinalList H y d₀ hδ hNL) (hv : v ∉ dlLsdFinalList H y d₀ hδ hNL) :
    conditionalLikelihood σ H y v ≤ conditionalLikelihood σ H y u :=
  (conditionalLikelihood_le_iff_dist_ge hσ H y v u).mpr
    (dlLsdFinalList_globally_closest H y d₀ hδ hNL hu hv)

/-- Approximate LLR output $\mathrm{LLR}(\bm{\mathcal{L}})$ produced at the end of Algorithm 1
(, line 276) using Equation (12). -/
def dlLsdApproxLLR {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (pL : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) (k : Fin N) : ℝ :=
  approxLLR σ H pL (dlLsdFinalList H y d₀ hδ hNL) y k

theorem dlLsdApproxLLR_def {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (pL : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ : ℝ) {δ_d : ℝ} (hδ : 0 < δ_d) {N_L : ℕ}
    (hNL : N_L ≤ 2 ^ N) (k : Fin N) :
    dlLsdApproxLLR σ H pL y d₀ hδ hNL k =
      approxLLR σ H pL (dlLsdFinalList H y d₀ hδ hNL) y k := by rfl

/-! ### 3. Sharpness Counterexamples and Joint Non-Vacuity Witness -/

/-- Sharpness of $N_{\mathrm{L}} \le 2^N$: if $N_{\mathrm{L}} > 2^N$, the Algorithm 1 `while`
condition never terminates at any step $m \in \mathbb{N}$. -/
theorem not_exists_step_of_gt_two_pow {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d₀ δ_d : ℝ) {N_L : ℕ} (hNL : 2 ^ N < N_L) :
    ¬ ∃ m : ℕ, N_L ≤ (sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m)).card := by
  rintro ⟨m, hm⟩
  have hle : (sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m)).card ≤ 2 ^ N := by
    calc (sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m)).card
        ≤ (Finset.univ : Finset (Fin N → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ N := by rw [Finset.card_univ, card_bpskCandidateSpace]
  omega

/-- Sharpness of $\delta_d > 0$: when $\delta_d \le 0$ and the initial radius $d_0$ is strictly
below the minimum lattice distance, the Algorithm 1 `while` loop never collects even a single
point. -/
theorem not_exists_step_of_delta_nonpos {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {d₀ δ_d : ℝ} (hδ : δ_d ≤ 0)
    (hd₀ : ∀ x : Fin N → Bool, d₀ < skewedLatticeDist H y x) {N_L : ℕ} (hNL : 1 ≤ N_L) :
    ¬ ∃ m : ℕ, N_L ≤ (sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m)).card := by
  rintro ⟨m, hm⟩
  have hm_pos :
      0 < (sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d m)).card :=
    lt_of_lt_of_le hNL hm
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hm_pos
  rw [mem_sphereCandidates_iff, dlLsdRadiusAtStep_def] at hx
  have hm_nonpos : (m : ℝ) * δ_d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hδ
  have hlt := hd₀ x
  linarith

/-- Boundary counterexample for Equation (12) (, `main.tex`, lines
208–212): when $N = 2$, $N_{\mathrm{L}} = 2$, $\bm{H} = I_2$, $\bm{y} = (3, 2)$, $d_0 = 4$, and
$\delta_d = 1$, all two elements of the returned closest list agree on $x_0 = \mathrm{true}$,
leaving $\bm{\mathcal{L}}_{0,-1} = \emptyset$. -/
theorem exists_closest_list_empty_half_list :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2)) (d₀ δ_d : ℝ)
      (hδ : 0 < δ_d) (hNL : 2 ≤ 2 ^ 2),
      (dlLsdFinalList H y d₀ hδ hNL).card = 2 ∧
      listSetNeg (dlLsdFinalList H y d₀ hδ hNL) 0 = ∅ := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
  let d₀ : ℝ := 4
  let δ_d : ℝ := 1
  have hδ : 0 < δ_d := by norm_num [δ_d]
  have hNL : 2 ≤ 2 ^ 2 := by decide
  have hdistSq (x : Fin 2 → Bool) :
      skewedLatticeDistSq H y x = (3 - bpskMap (x 0)) ^ 2 + (2 - bpskMap (x 1)) ^ 2 := by
    rw [skewedLatticeDistSq_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [y, H, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
      skewedLatticePoint_apply, Matrix.one_mulVec]
    norm_num
  let x_tt : Fin 2 → Bool := fun _ ↦ true
  let x_tf : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  have h_tt : x_tt ∈ sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d 0) := by
    rw [mem_sphereCandidates_iff, dlLsdRadiusAtStep_zero, ← skewedLatticeDistSq_le_iff H y x_tt
      (by norm_num [d₀]), hdistSq]
    simp [x_tt]
    norm_num [d₀]
  have h_tf : x_tf ∈ sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d 0) := by
    rw [mem_sphereCandidates_iff, dlLsdRadiusAtStep_zero, ← skewedLatticeDistSq_le_iff H y x_tf
      (by norm_num [d₀]), hdistSq]
    simp [x_tf]
    norm_num [d₀]
  have h_sphere0 : sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d 0) = {x_tt, x_tf} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rw [mem_sphereCandidates_iff, dlLsdRadiusAtStep_zero,
        ← skewedLatticeDistSq_le_iff H y x (by norm_num [d₀]), hdistSq] at hx
      cases hx0 : x 0 <;> cases hx1 : x 1
      · exfalso; simp [hx0, hx1] at hx; norm_num [d₀] at hx
      · exfalso; simp [hx0, hx1] at hx; norm_num [d₀] at hx
      · right; ext i; fin_cases i <;> simp [x_tf, hx0, hx1]
      · left; ext i; fin_cases i <;> simp [x_tt, hx0, hx1]
    · rintro (rfl | rfl) <;> assumption
  have h_ne : x_tt ≠ x_tf := by
    intro h
    have h1 := congrFun h 1
    simp [x_tt, x_tf] at h1
  have h_step0 : dlLsdStoppingStep H y d₀ hδ hNL = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.find_le ?_)
    rw [h_sphere0, Finset.card_pair h_ne]
  have h_final : dlLsdFinalList H y d₀ hδ hNL = {x_tt, x_tf} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rw [dlLsdFinalList_def, h_step0, h_sphere0]
      exact closestCandidates_subset H y 2 {x_tt, x_tf}
    · rw [card_dlLsdFinalList, Finset.card_pair h_ne]
  refine ⟨H, y, d₀, δ_d, hδ, hNL, card_dlLsdFinalList H y d₀ hδ hNL, ?_⟩
  rw [h_final, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_listSetNeg_iff, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ⟨rfl | rfl, h0⟩ <;> simp [x_tt, x_tf] at h0

/-- Joint intended-domain non-vacuity witness for Algorithm 1 and Equation (12): for block length
$N = 2$, target list size $N_{\mathrm{L}} = 2$, a non-diagonal Toeplitz ISI matrix $\bm{H}$,
received vector $\bm{y} \ne 0$, initial NN prediction $d_0 = 0$ requiring expansion with step
$\delta_d = 1$, and noise level $\sigma = 1$:
- the expansion loop performs at least one radius update (`1 ≤ dlLsdStoppingStep`),
- the terminal list has exact cardinality `2`,
- both half-lists $\bm{\mathcal{L}}_{0,+1}$ and $\bm{\mathcal{L}}_{0,-1}$ are nonempty, and
- every point in $\bm{\mathcal{L}}$ has distance $\le$ and likelihood $\ge$ every point outside
  $\bm{\mathcal{L}}$. -/
theorem exists_dlLsd_nontrivial_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2)) (d₀ δ_d : ℝ)
      (hδ : 0 < δ_d) (hNL : 2 ≤ 2 ^ 2),
      y ≠ 0 ∧ H 0 1 ≠ 0 ∧
      1 ≤ dlLsdStoppingStep H y d₀ hδ hNL ∧
      (dlLsdFinalList H y d₀ hδ hNL).card = 2 ∧
      (listSetPos (dlLsdFinalList H y d₀ hδ hNL) 0).Nonempty ∧
      (listSetNeg (dlLsdFinalList H y d₀ hδ hNL) 0).Nonempty ∧
      (∀ u ∈ dlLsdFinalList H y d₀ hδ hNL, ∀ v ∉ dlLsdFinalList H y d₀ hδ hNL,
        skewedLatticeDist H y u ≤ skewedLatticeDist H y v ∧
          conditionalLikelihood 1 H y v ≤ conditionalLikelihood 1 H y u) := by
  let h_coeff : ℤ → ℝ := fun k ↦ if k = 0 then 1 else if |k| = 1 then 1 / 2 else 0
  let H : Matrix (Fin 2) (Fin 2) ℝ := isiMatrix 2 h_coeff
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  let d₀ : ℝ := 0
  let δ_d : ℝ := 1
  have hδ : 0 < δ_d := by norm_num [δ_d]
  have hNL : 2 ≤ 2 ^ 2 := by decide
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hy0
    norm_num [y] at h0
  have hH_nondiag : H 0 1 ≠ 0 := by
    change isiMatrix 2 h_coeff 0 1 ≠ 0
    rw [isiMatrix_apply]
    norm_num [h_coeff]
  have hdistSq_formula (x : Fin 2 → Bool) :
      skewedLatticeDistSq H y x =
        (1 / 4 - (bpskMap (x 0) + (1 / 2 : ℝ) * bpskMap (x 1))) ^ 2 +
          (0 - ((1 / 2 : ℝ) * bpskMap (x 0) + bpskMap (x 1))) ^ 2 := by
    rw [skewedLatticeDistSq_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, skewedLatticePoint_apply,
      H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, isiMatrix_apply, Fin.val_zero, Fin.val_one]
    norm_num [y, h_coeff]
  have h_dist_pos (x : Fin 2 → Bool) : 0 < skewedLatticeDist H y x := by
    rw [skewedLatticeDist_def]
    have hsq : 0 < skewedLatticeDistSq H y x := by
      rw [hdistSq_formula]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp <;> norm_num
    rw [skewedLatticeDistSq_def] at hsq
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hsq))
  have h_step0 : dlLsdStoppingStep H y d₀ hδ hNL ≠ 0 := by
    intro h0
    have hcard := le_card_dlLsdFinalSphereCandidates H y d₀ hδ hNL
    have hemp : sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d 0) = ∅ := by
      rw [dlLsdRadiusAtStep_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_sphereCandidates_iff] at hx
      linarith [h_dist_pos x]
    rw [h0, hemp, Finset.card_empty] at hcard
    omega
  let x_tf : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  let x_ft : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
  have h_mem_tf : x_tf ∈ sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d 1) := by
    rw [mem_sphereCandidates_iff, dlLsdRadiusAtStep_def]
    have hsq : skewedLatticeDistSq H y x_tf ≤ (1 : ℝ) ^ 2 := by
      rw [hdistSq_formula]
      simp [x_tf]
      norm_num
    rw [← skewedLatticeDistSq_le_iff H y x_tf (by norm_num)]
    simpa [d₀, δ_d] using hsq
  have h_mem_ft : x_ft ∈ sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d 1) := by
    rw [mem_sphereCandidates_iff, dlLsdRadiusAtStep_def]
    have hsq : skewedLatticeDistSq H y x_ft ≤ (1 : ℝ) ^ 2 := by
      rw [hdistSq_formula]
      simp [x_ft]
      norm_num
    rw [← skewedLatticeDistSq_le_iff H y x_ft (by norm_num)]
    simpa [d₀, δ_d] using hsq
  have h_not_mem_eq (x : Fin 2 → Bool)
      (hx : x ∈ sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d 1)) :
      x = x_tf ∨ x = x_ft := by
    rw [mem_sphereCandidates_iff, dlLsdRadiusAtStep_def] at hx
    have hsq : skewedLatticeDistSq H y x ≤ (1 : ℝ) ^ 2 := by
      rw [skewedLatticeDistSq_le_iff H y x (by norm_num)]
      simpa [d₀, δ_d] using hx
    rw [hdistSq_formula] at hsq
    cases hx0 : x 0 <;> cases hx1 : x 1
    · exfalso; simp [hx0, hx1] at hsq; norm_num at hsq
    · right; ext i; fin_cases i <;> simp [x_ft, hx0, hx1]
    · left; ext i; fin_cases i <;> simp [x_tf, hx0, hx1]
    · exfalso; simp [hx0, hx1] at hsq; norm_num at hsq
  have h_sphere1_eq :
      sphereCandidates H y (dlLsdRadiusAtStep d₀ δ_d 1) = {x_tf, x_ft} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨h_not_mem_eq x, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
  have h_tf_ne_ft : x_tf ≠ x_ft := by
    intro h
    have h0 := congrFun h 0
    simp [x_tf, x_ft] at h0
  have h_step1 : dlLsdStoppingStep H y d₀ hδ hNL = 1 := by
    have hle1 : dlLsdStoppingStep H y d₀ hδ hNL ≤ 1 := by
      refine Nat.find_le ?_
      rw [h_sphere1_eq, Finset.card_pair h_tf_ne_ft]
    omega
  have h_final_eq : dlLsdFinalList H y d₀ hδ hNL = {x_tf, x_ft} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rw [dlLsdFinalList_def, h_step1, h_sphere1_eq]
      exact closestCandidates_subset H y 2 {x_tf, x_ft}
    · rw [card_dlLsdFinalList, Finset.card_pair h_tf_ne_ft]
  refine ⟨H, y, d₀, δ_d, hδ, hNL, hy_ne, hH_nondiag, by omega,
    card_dlLsdFinalList H y d₀ hδ hNL, ?_, ?_, ?_⟩
  · refine ⟨x_tf, ?_⟩
    rw [h_final_eq, mem_listSetPos_iff]
    simp [x_tf]
  · refine ⟨x_ft, ?_⟩
    rw [h_final_eq, mem_listSetNeg_iff]
    simp [x_ft]
  · intro u hu v hv
    exact ⟨dlLsdFinalList_globally_closest H y d₀ hδ hNL hu hv,
      conditionalLikelihood_le_of_mem_dlLsdFinalList one_ne_zero H y d₀ hδ hNL hu hv⟩

end Papers.arxiv_2204_07569
