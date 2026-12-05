module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chentong Li, Changsheng Zhou, Junmin Liu,
   Yao Rong, "Application of neural-network hybrid models in estimating the infection functions
   of nonlinear epidemic models", arXiv:2203.05018 (v1), https://arxiv.org/abs/2203.05018.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_05018.Model

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Feedforward Neural Network Parameterization, $L^2([0, T])$ Trajectory Norm, and Loss Functionals

This module formalizes the feedforward neural network architecture $f_\theta(x)$ with bounded
weight parameters $\theta = (W, b)$, proves continuity in both inputs and parameters
(Lemma 1 of `arXiv:2203.05018v1`), develops the $L^2([0, T])$ trajectory norm with Minkowski's
triangle inequality, and defines the standard and bifurcation-regularized loss functionals
(Equations `(2)` and `(3)` of `arXiv:2203.05018v1`).

## Main declarations

- `LayerParam`, `NetParam`: finite-dimensional real normed parameter spaces for affine layers and
  multilayer feedforward neural networks, equipped with canonical conversions
  `LayerParam.toAffineLayer`, `NetParam.toANNChain`, and `NetParam.toANN` into
  `NeuralNetwork.ANN`.
- `NetParam.eval`, `NetParam.evalScalar`: vector and scalar neural network realizations $f_\theta$.
- `continuous_eval_input`, `continuous_eval_joint`, `uniformContinuousOn_eval_bounded`,
  `continuous_evalScalar_input`, `continuous_evalScalar_joint`: formalization of Lemma 1
  (`\label{lemma:fc}`) establishing continuity in inputs $x$, joint continuity in $(\theta, x)$,
  and uniform continuity on bounded weight balls.
- `l2SqIntegral`, `l2Norm`, `l2Norm_add_le`, `abs_l2Norm_sub_l2Norm_le`: squared $L^2$ integral
  and $L^2([0, T])$ norm on continuous trajectories with Minkowski's triangle inequality.
- `standardLoss`, `bifurcationPenalty`, `bifurcationLoss`, `targetLoss`: standard infected
  trajectory loss and bifurcation-regularized loss functionals (`\eqref{eq:m}`, `\eqref{eq:min}`).

## Source correspondence

From `main.tex` (`arXiv:2203.05018v1`, Section 3):

- Neural network notation $f_\theta = \phi_n \circ \cdots \circ \phi_1$ (line 107):
  `LayerParam`, `NetParam`, `NetParam.toANN`, `NetParam.eval`, `NetParam.evalScalar`.
- Lemma 1 (`\label{lemma:fc}`, lines 109–113): `continuous_eval_input`, `continuous_eval_joint`,
  `uniformContinuousOn_eval_bounded`, `continuous_evalScalar_input`,
  `continuous_evalScalar_joint`.
- Trajectory norm (line 107): `l2SqIntegral`, `l2Norm`, `l2Norm_add_le`,
  `abs_l2Norm_sub_l2Norm_le`.
- Loss functions (line 115, `\eqref{eq:m}` line 148, `\eqref{eq:min}` line 155):
  `standardLoss`, `bifurcationPenalty`, `bifurcationLoss`, `targetLoss`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2203_05018

/-! ### Parametric Feedforward Neural Networks and Lemma 1 -/

section FeedforwardNet

/-- Weight matrix and bias vector parameters $(W, b)$ in
$\mathbb{R}^{n \times m} \times \mathbb{R}^n$ for a single affine neural network layer, endowed
with the standard product norm. -/
abbrev LayerParam (m n : ℕ) : Type :=
  (Fin n → Fin m → ℝ) × (Fin n → ℝ)

/-- Convert `LayerParam m n` into a canonical `NeuralNetwork.AffineLayer m n`. -/
def LayerParam.toAffineLayer {m n : ℕ} (p : LayerParam m n) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of p.1
  bias := p.2

lemma LayerParam.toAffineLayer_eval_apply {m n : ℕ} (p : LayerParam m n)
    (x : Fin m → ℝ) (i : Fin n) :
    p.toAffineLayer.eval x i = (∑ j : Fin m, p.1 i j * x j) + p.2 i := rfl

/-- Joint continuity of affine layer evaluation `(p, x) ↦ p.toAffineLayer.eval x` in both
parameters `p` and input `x`. -/
theorem LayerParam.continuous_eval_joint (m n : ℕ) :
    Continuous (fun q : LayerParam m n × (Fin m → ℝ) ↦ q.1.toAffineLayer.eval q.2) := by
  rw [continuous_pi_iff]
  intro i
  simp only [LayerParam.toAffineLayer_eval_apply]
  fun_prop

/-- Parameter space for a feedforward neural network with input dimension `m`, first hidden
dimension `k`, and remaining layer dimensions `rest`. -/
def NetParam : ℕ → ℕ → List ℕ → Type
  | m, k, [] => LayerParam m k
  | m, k, r :: rest => LayerParam m k × NetParam k r rest

/-- `NormedAddCommGroup` structure on `NetParam m k rest` inherited from finite-dimensional
coordinate spaces. -/
instance instNormedAddCommGroupNetParam :
    {m k : ℕ} → (rest : List ℕ) → NormedAddCommGroup (NetParam m k rest)
  | m, k, [] => inferInstanceAs (NormedAddCommGroup (LayerParam m k))
  | m, k, r :: rest =>
    let _ := instNormedAddCommGroupNetParam (m := k) (k := r) rest
    inferInstanceAs (NormedAddCommGroup (LayerParam m k × NetParam k r rest))

/-- `NormedSpace ℝ` structure on `NetParam m k rest`. -/
noncomputable instance instNormedSpaceNetParam :
    {m k : ℕ} → (rest : List ℕ) → NormedSpace ℝ (NetParam m k rest)
  | m, k, [] => inferInstanceAs (NormedSpace ℝ (LayerParam m k))
  | m, k, r :: rest =>
    let _ := instNormedSpaceNetParam (m := k) (k := r) rest
    inferInstanceAs (NormedSpace ℝ (LayerParam m k × NetParam k r rest))

/-- `ProperSpace` structure on `NetParam m k rest` ensuring closed weight balls are compact. -/
instance instProperSpaceNetParam :
    {m k : ℕ} → (rest : List ℕ) → ProperSpace (NetParam m k rest)
  | m, k, [] => inferInstanceAs (ProperSpace (LayerParam m k))
  | m, k, r :: rest =>
    let _ := instProperSpaceNetParam (m := k) (k := r) rest
    inferInstanceAs (ProperSpace (LayerParam m k × NetParam k r rest))

/-- Output dimension of a neural network with dimensions `m :: k :: rest`. -/
def netOutDim : ℕ → ℕ → List ℕ → ℕ
  | _, k, [] => k
  | _, k, r :: rest => netOutDim k r rest

/-- Convert `θ : NetParam m k rest` into a canonical `NeuralNetwork.ANNChain`. -/
def NetParam.toANNChain :
    {m k : ℕ} → {rest : List ℕ} → NetParam m k rest →
      NeuralNetwork.ANNChain m (netOutDim m k rest)
  | _, _, [], θ => NeuralNetwork.ANNChain.single θ.toAffineLayer
  | _, _, _ :: _, θ => NeuralNetwork.ANNChain.cons θ.1.toAffineLayer (NetParam.toANNChain θ.2)

/-- Convert `θ : NetParam m k rest` into a bundled `NeuralNetwork.ANN`. -/
def NetParam.toANN {m k : ℕ} {rest : List ℕ} (θ : NetParam m k rest) :
    NeuralNetwork.ANN :=
  ⟨m, netOutDim m k rest, θ.toANNChain⟩

/-- Vector realization $f_\theta : \mathbb{R}^m \to \mathbb{R}^{d_L}$ of a parameterized
feedforward neural network with scalar activation $\sigma : \mathbb{R} \to \mathbb{R}$. -/
def NetParam.eval (σ : ℝ → ℝ) {m k : ℕ} {rest : List ℕ}
    (θ : NetParam m k rest) (x : Fin m → ℝ) : Fin (netOutDim m k rest) → ℝ :=
  θ.toANN.realize σ x

lemma NetParam.eval_nil (σ : ℝ → ℝ) {m k : ℕ} (θ : NetParam m k []) (x : Fin m → ℝ) :
    θ.eval σ x = θ.toAffineLayer.eval x := rfl

lemma NetParam.eval_cons (σ : ℝ → ℝ) {m k r : ℕ} {rest : List ℕ}
    (θ : NetParam m k (r :: rest)) (x : Fin m → ℝ) :
    θ.eval σ x = θ.2.eval σ (NeuralNetwork.multidimAct σ (θ.1.toAffineLayer.eval x)) := rfl

/-- **Lemma 1 (`\label{lemma:fc}`, input continuity)**: for every parameter choice `θ` and
continuous activation `σ`, the neural network map $x \mapsto f_\theta(x)$ is continuous on
$\mathbb{R}^m$ (and hence on $(0, T)^m$). -/
theorem continuous_eval_input {σ : ℝ → ℝ} (hσ : Continuous σ) {m k : ℕ} {rest : List ℕ}
    (θ : NetParam m k rest) :
    Continuous (θ.eval σ) :=
  θ.toANN.continuous_realize hσ

/-- **Lemma 1 (`\label{lemma:fc}`, joint parameter-input continuity)**: for every continuous
activation `σ`, the neural network realization $(\theta, x) \mapsto f_\theta(x)$ is jointly
continuous in the weight parameters $\theta$ and inputs $x$. -/
theorem continuous_eval_joint {σ : ℝ → ℝ} (hσ : Continuous σ) :
    {m k : ℕ} → {rest : List ℕ} →
      Continuous (fun q : NetParam m k rest × (Fin m → ℝ) ↦ q.1.eval σ q.2)
  | m, k, [] => LayerParam.continuous_eval_joint m k
  | m, k, r :: rest => by
    have ih := continuous_eval_joint hσ (m := k) (k := r) (rest := rest)
    have hlayer : Continuous (fun q : NetParam m k (r :: rest) × (Fin m → ℝ) ↦
        NeuralNetwork.multidimAct σ (q.1.1.toAffineLayer.eval q.2)) :=
      (NeuralNetwork.continuous_multidimAct hσ).comp
        ((LayerParam.continuous_eval_joint m k).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    exact ih.comp ((continuous_snd.comp continuous_fst).prodMk hlayer)

/-- **Uniform continuity on bounded weight balls (`\label{lemma:fc}`)**: for any bounded parameter
ball `‖θ‖ ≤ B` and bounded input ball `‖x‖ ≤ R`, $(\theta, x) \mapsto f_\theta(x)$ is uniformly
continuous. -/
theorem uniformContinuousOn_eval_bounded {σ : ℝ → ℝ} (hσ : Continuous σ)
    {m k : ℕ} {rest : List ℕ} (B R : ℝ) :
    UniformContinuousOn
      (fun q : NetParam m k rest × (Fin m → ℝ) ↦ q.1.eval σ q.2)
      (Metric.closedBall 0 B ×ˢ Metric.closedBall 0 R) :=
  ((isCompact_closedBall (0 : NetParam m k rest) B).prod
    (isCompact_closedBall (0 : Fin m → ℝ) R)).uniformContinuousOn_of_continuous
      (continuous_eval_joint hσ).continuousOn

/-- Scalar-input, scalar-output neural network realization $f_\theta : \mathbb{R} \to \mathbb{R}$
obtained from a network with `inDim = 1` and `outDim = 1`. -/
def NetParam.evalScalar (σ : ℝ → ℝ) {k : ℕ} {rest : List ℕ}
    (hout : netOutDim 1 k rest = 1) (θ : NetParam 1 k rest) (t : ℝ) : ℝ :=
  θ.eval σ (fun _ ↦ t) ⟨0, by omega⟩

/-- Continuity of scalar neural network realization $t \mapsto f_\theta(t)$ in
$t \in \mathbb{R}$. -/
theorem continuous_evalScalar_input {σ : ℝ → ℝ} (hσ : Continuous σ) {k : ℕ} {rest : List ℕ}
    (hout : netOutDim 1 k rest = 1) (θ : NetParam 1 k rest) :
    Continuous (θ.evalScalar σ hout) :=
  (continuous_apply (⟨0, by omega⟩ : Fin (netOutDim 1 k rest))).comp
    ((continuous_eval_input hσ θ).comp (continuous_pi fun _ ↦ continuous_id))

/-- Joint continuity of $(\theta, t) \mapsto f_\theta(t)$ for scalar neural networks. -/
theorem continuous_evalScalar_joint {σ : ℝ → ℝ} (hσ : Continuous σ) {k : ℕ} {rest : List ℕ}
    (hout : netOutDim 1 k rest = 1) :
    Continuous (fun q : NetParam 1 k rest × ℝ ↦ q.1.evalScalar σ hout q.2) :=
  (continuous_apply (⟨0, by omega⟩ : Fin (netOutDim 1 k rest))).comp
    ((continuous_eval_joint hσ).comp
      (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd)))

end FeedforwardNet

/-! ### $L^2([0, T])$ Trajectory Norm and Loss Functionals -/

section L2NormAndLoss

variable {E : Type*} [NormedAddCommGroup E]

/-- Un-rooted squared $L^2$ integral $\int_0^T \|u(t)\|^2 \, dt$ (`arXiv:2203.05018v1`, line 107).
-/
noncomputable def l2SqIntegral (T : ℝ) (u : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2

lemma l2SqIntegral_def (T : ℝ) (u : ℝ → E) :
    l2SqIntegral T u = ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := rfl

/-- $L^2([0, T])$ trajectory seminorm $(\int_0^T \|u(t)\|^2 \, dt)^{1/2}$. -/
noncomputable def l2Norm (T : ℝ) (u : ℝ → E) : ℝ :=
  Real.sqrt (l2SqIntegral T u)

lemma l2Norm_def (T : ℝ) (u : ℝ → E) :
    l2Norm T u = Real.sqrt (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) := rfl

lemma l2Norm_eq_sqrt_l2SqIntegral (T : ℝ) (u : ℝ → E) :
    l2Norm T u = Real.sqrt (l2SqIntegral T u) := rfl

lemma l2Norm_nonneg (T : ℝ) (u : ℝ → E) : 0 ≤ l2Norm T u :=
  Real.sqrt_nonneg _

@[simp]
lemma l2Norm_zero (T : ℝ) : l2Norm T (0 : ℝ → E) = 0 := by
  simp [l2Norm, l2SqIntegral]

lemma l2SqIntegral_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ → E) : 0 ≤ l2SqIntegral T u :=
  integral_nonneg hT fun _ _ ↦ sq_nonneg _

lemma sq_l2Norm {T : ℝ} (hT : 0 ≤ T) (u : ℝ → E) : (l2Norm T u) ^ 2 = l2SqIntegral T u :=
  Real.sq_sqrt (l2SqIntegral_nonneg hT u)

/-- Supremum-to-$L^2$ bound: if $0 \le T$, $u$ is continuous on $[0, T]$, and $\|u(t)\| \le C$ on
$[0, T]$ with $0 \le C$, then $\|u\|_{L^2([0, T])} \le \sqrt{T} \cdot C$. -/
theorem l2Norm_le_sqrt_mul_of_norm_le {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {u : ℝ → E} (hu : ContinuousOn u (Icc 0 T)) (hbnd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) :
    l2Norm T u ≤ Real.sqrt T * C := by
  rw [l2Norm, l2SqIntegral, ← Real.sqrt_sq hC, ← Real.sqrt_mul hT]
  refine Real.sqrt_le_sqrt ?_
  have hint_u : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 T :=
    (hu.norm.pow 2).intervalIntegrable_of_Icc hT
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ C ^ 2) volume 0 T :=
    intervalIntegrable_const
  calc
    ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..T, C ^ 2 := by
      refine integral_mono_on hT hint_u hint_c fun t ht ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (hbnd t ht) 2
    _ = T * C ^ 2 := by simp

/-- Scalar Cauchy–Schwarz inequality on $[0, T]$ for continuous real functions $a, b$. -/
theorem integral_mul_le_l2_real {T : ℝ} (hT : 0 ≤ T) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, a t * b t) ≤
      Real.sqrt (∫ t in (0 : ℝ)..T, a t ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..T, b t ^ 2) := by
  set A := ∫ t in (0 : ℝ)..T, a t ^ 2
  set B := ∫ t in (0 : ℝ)..T, b t ^ 2
  set C := ∫ t in (0 : ℝ)..T, a t * b t
  have hA : 0 ≤ A := integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hint_aa : IntervalIntegrable (fun t ↦ a t ^ 2) volume 0 T :=
    (ha.pow 2).intervalIntegrable_of_Icc hT
  have hint_ab : IntervalIntegrable (fun t ↦ a t * b t) volume 0 T :=
    (ha.mul hb).intervalIntegrable_of_Icc hT
  have hint_bb : IntervalIntegrable (fun t ↦ b t ^ 2) volume 0 T :=
    (hb.pow 2).intervalIntegrable_of_Icc hT
  have hquad : ∀ s : ℝ, 0 ≤ A + 2 * s * C + s ^ 2 * B := by
    intro s
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (a t + s * b t) ^ 2 :=
      integral_nonneg hT fun _ _ ↦ sq_nonneg _
    have hexp : (∫ t in (0 : ℝ)..T, (a t + s * b t) ^ 2) = A + 2 * s * C + s ^ 2 * B := by
      have hfn : (fun t ↦ (a t + s * b t) ^ 2) =
          fun t ↦ a t ^ 2 + ((2 * s) * (a t * b t) + s ^ 2 * b t ^ 2) := by
        ext t; ring
      rw [hfn, integral_add hint_aa ((hint_ab.const_mul (2 * s)).add (hint_bb.const_mul (s ^ 2))),
        integral_add (hint_ab.const_mul (2 * s)) (hint_bb.const_mul (s ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    linarith
  by_cases hB0 : B = 0
  · by_cases hC0 : C ≤ 0
    · exact hC0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · push Not at hC0
      have h1 := hquad (-(A + 1) / (2 * C))
      rw [hB0, mul_zero, add_zero] at h1
      have hne : (2 * C) ≠ 0 := by linarith
      have hsimp : A + 2 * (-(A + 1) / (2 * C)) * C = -1 := by
        field_simp [hne]; ring
      linarith
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hdisc := hquad (-C / B)
    have hsimp : A + 2 * (-C / B) * C + (-C / B) ^ 2 * B = A - C ^ 2 / B := by
      field_simp [hBpos.ne']; ring
    rw [hsimp] at hdisc
    have hCsq : C ^ 2 ≤ A * B := by
      rw [sub_nonneg, div_le_iff₀ hBpos] at hdisc
      linarith
    calc
      C ≤ |C| := le_abs_self C
      _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hCsq
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-- **Minkowski / triangle inequality** for `l2Norm` on continuous functions on `[0, T]`. -/
theorem l2Norm_add_le {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → E}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) :
    l2Norm T (u + v) ≤ l2Norm T u + l2Norm T v := by
  have hnonneg : 0 ≤ l2Norm T u + l2Norm T v := add_nonneg (l2Norm_nonneg T u) (l2Norm_nonneg T v)
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  have hint_u : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 T :=
    (hu.norm.pow 2).intervalIntegrable_of_Icc hT
  have hint_v : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T :=
    (hv.norm.pow 2).intervalIntegrable_of_Icc hT
  have hint_uv : IntervalIntegrable (fun t ↦ ‖u t‖ * ‖v t‖) volume 0 T :=
    (hu.norm.mul hv.norm).intervalIntegrable_of_Icc hT
  have hint_sum : IntervalIntegrable (fun t ↦ ‖(u + v) t‖ ^ 2) volume 0 T :=
    ((hu.add hv).norm.pow 2).intervalIntegrable_of_Icc hT
  have hint_rhs : IntervalIntegrable
      (fun t ↦ ‖u t‖ ^ 2 + (2 * (‖u t‖ * ‖v t‖) + ‖v t‖ ^ 2)) volume 0 T :=
    hint_u.add ((hint_uv.const_mul 2).add hint_v)
  have hmono : l2SqIntegral T (u + v) ≤
      ∫ t in (0 : ℝ)..T, (‖u t‖ ^ 2 + (2 * (‖u t‖ * ‖v t‖) + ‖v t‖ ^ 2)) := by
    refine integral_mono_on hT hint_sum hint_rhs fun t _ ↦ ?_
    have htri : ‖u t + v t‖ ≤ ‖u t‖ + ‖v t‖ := norm_add_le (u t) (v t)
    calc
      ‖(u + v) t‖ ^ 2 = ‖u t + v t‖ ^ 2 := rfl
      _ ≤ (‖u t‖ + ‖v t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = ‖u t‖ ^ 2 + (2 * (‖u t‖ * ‖v t‖) + ‖v t‖ ^ 2) := by ring
  have hcs := integral_mul_le_l2_real hT hu.norm hv.norm
  rw [integral_add hint_u ((hint_uv.const_mul 2).add hint_v),
    integral_add (hint_uv.const_mul 2) hint_v, intervalIntegral.integral_const_mul] at hmono
  have hsq : (l2Norm T u + l2Norm T v) ^ 2 =
      l2SqIntegral T u + 2 * (l2Norm T u * l2Norm T v) + l2SqIntegral T v := by
    calc
      (l2Norm T u + l2Norm T v) ^ 2 =
          (l2Norm T u) ^ 2 + 2 * (l2Norm T u * l2Norm T v) + (l2Norm T v) ^ 2 := by ring
      _ = l2SqIntegral T u + 2 * (l2Norm T u * l2Norm T v) + l2SqIntegral T v := by
          rw [sq_l2Norm hT u, sq_l2Norm hT v]
  dsimp only [l2SqIntegral, l2Norm] at hmono hsq ⊢
  linarith

/-- Triangle inequality for differences `l2Norm T (u - w) ≤ l2Norm T (u - v) + l2Norm T (v - w)`.
-/
theorem l2Norm_sub_le {T : ℝ} (hT : 0 ≤ T) {u v w : ℝ → E}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hw : ContinuousOn w (Icc 0 T)) :
    l2Norm T (u - w) ≤ l2Norm T (u - v) + l2Norm T (v - w) := by
  have heq : u - w = (u - v) + (v - w) := by ext t; simp
  rw [heq]
  exact l2Norm_add_le hT (hu.sub hv) (hv.sub hw)

/-- **Reverse triangle inequality** for `l2Norm` (used in Equation `(133)` of `arXiv:2203.05018v1`):
`|l2Norm T (u - D) - l2Norm T (v - D)| ≤ l2Norm T (u - v)`. -/
theorem abs_l2Norm_sub_l2Norm_le {T : ℝ} (hT : 0 ≤ T) {u v D : ℝ → E}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hD : ContinuousOn D (Icc 0 T)) :
    |l2Norm T (u - D) - l2Norm T (v - D)| ≤ l2Norm T (u - v) := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 := l2Norm_sub_le hT hu hv hD
    linarith
  · have h2 := l2Norm_sub_le hT hv hu hD
    have hsymm : l2Norm T (v - u) = l2Norm T (u - v) := by
      simp only [l2Norm, l2SqIntegral, Pi.sub_apply, norm_sub_rev]
    rw [hsymm] at h2
    linarith

/-! ### Standard and Bifurcation-Regularized Loss Functionals -/

variable {m₁ m₂ : ℕ}

/-- Standard trajectory mismatch loss $L(f) = \|x_I(x_0, f, \cdot) - D\|_{L^2([0, T])}$
(`arXiv:2203.05018v1`, line 115). -/
noncomputable def standardLoss {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) (D : ℝ → EuclideanSpace ℝ (Fin m₂)) (f : ℝ → ℝ) : ℝ :=
  l2Norm T (fun t ↦ (hybridSol cond hT x₀ f t).2 - D t)

lemma standardLoss_def {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) (D : ℝ → EuclideanSpace ℝ (Fin m₂)) (f : ℝ → ℝ) :
    standardLoss cond hT x₀ D f = l2Norm T (fun t ↦ (hybridSol cond hT x₀ f t).2 - D t) := rfl

/-- Bifurcation penalty term $\alpha \max(1 - R_0(f), 0)$ (`arXiv:2203.05018v1`, Equation `(2)`).
-/
def bifurcationPenalty (R₀ : (ℝ → ℝ) → ℝ) (α : ℝ) (f : ℝ → ℝ) : ℝ :=
  α * max (1 - R₀ f) 0

lemma bifurcationPenalty_def (R₀ : (ℝ → ℝ) → ℝ) (α : ℝ) (f : ℝ → ℝ) :
    bifurcationPenalty R₀ α f = α * max (1 - R₀ f) 0 := rfl

@[simp]
lemma bifurcationPenalty_eq_zero_of_one_le {R₀ : (ℝ → ℝ) → ℝ} {α : ℝ} {f : ℝ → ℝ}
    (hR : 1 ≤ R₀ f) : bifurcationPenalty R₀ α f = 0 := by
  simp [bifurcationPenalty, sub_nonpos.mpr hR]

lemma bifurcationPenalty_pos_of_lt_one {R₀ : (ℝ → ℝ) → ℝ} {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hR : R₀ f < 1) : 0 < bifurcationPenalty R₀ α f := by
  simp only [bifurcationPenalty, max_eq_left (sub_nonneg.mpr hR.le)]
  exact mul_pos hα (sub_pos.mpr hR)

/-- Bifurcation-regularized data loss
$L_\theta = \|x_I(x_0, f_\theta, \cdot) - D\|_{L^2} + \alpha \max(1 - R_0(f_\theta), 0)$
(`arXiv:2203.05018v1`, Equation `\eqref{eq:m}`, line 148). -/
noncomputable def bifurcationLoss {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) (D : ℝ → EuclideanSpace ℝ (Fin m₂))
    (R₀ : (ℝ → ℝ) → ℝ) (α : ℝ) (f : ℝ → ℝ) : ℝ :=
  standardLoss cond hT x₀ D f + bifurcationPenalty R₀ α f

lemma bifurcationLoss_def {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) (D : ℝ → EuclideanSpace ℝ (Fin m₂))
    (R₀ : (ℝ → ℝ) → ℝ) (α : ℝ) (f : ℝ → ℝ) :
    bifurcationLoss cond hT x₀ D R₀ α f =
      standardLoss cond hT x₀ D f + bifurcationPenalty R₀ α f := rfl

/-- Target infection-function estimation loss
$L_\theta = \|x_I(x_0, f_\theta, \cdot) - x_I(x_0, f^*, \cdot)\|_{L^2} +
\alpha \max(1 - R_0(f_\theta), 0)$ (`arXiv:2203.05018v1`, Equation `\eqref{eq:min}`, line 155). -/
noncomputable def targetLoss {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) (fStar : ℝ → ℝ)
    (R₀ : (ℝ → ℝ) → ℝ) (α : ℝ) (f : ℝ → ℝ) : ℝ :=
  bifurcationLoss cond hT x₀ (fun t ↦ (hybridSol cond hT x₀ fStar t).2) R₀ α f

lemma targetLoss_def {sys : HybridEpidemicSystem m₁ m₂}
    (cond : HybridEpidemicConditions sys) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : HybridState m₁ m₂) (fStar : ℝ → ℝ)
    (R₀ : (ℝ → ℝ) → ℝ) (α : ℝ) (f : ℝ → ℝ) :
    targetLoss cond hT x₀ fStar R₀ α f =
      bifurcationLoss cond hT x₀ (fun t ↦ (hybridSol cond hT x₀ fStar t).2) R₀ α f := rfl

end L2NormAndLoss

end Papers.arxiv_2203_05018
