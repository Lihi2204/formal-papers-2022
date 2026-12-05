module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Varre, Nicolas Flammarion,
   "Accelerated SGD for Non-Strongly-Convex Least Squares", arXiv:2203.01744 (v1),
   https://arxiv.org/abs/2203.01744. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01744.Setup
public import Papers.arxiv_2203_01744.Operators
public import Papers.arxiv_2203_01744.ProcessEngine
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Mini-Batch AcSGD Recursions and Stochastic Covariance Dynamics

This module formalizes mini-batch Nesterov accelerated stochastic gradient descent
(`acsgdMinibatchState`, `acsgdMinibatchX`, `acsgdMinibatchAvg`), its time-rescaled linear
random-matrix recursion, bias and variance decompositions, covariance operator recursions,
Duhamel expansions, cumulative variance covariance identities, finite-sum variance bounds, and
expected excess-risk bridges under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.01744».acsgdMinibatchState`, `Papers.«arxiv-2203.01744».acsgdMinibatchX`,
  `Papers.«arxiv-2203.01744».acsgdMinibatchAvg`, `Papers.«arxiv-2203.01744».randEpsMinibatch`,
  `Papers.«arxiv-2203.01744».rescaledThetaMinibatch`,
  `Papers.«arxiv-2203.01744».rescaledSumThetaMinibatch`: mini-batch AcSGD iterates and rescaled
  states.
- `Papers.«arxiv-2203.01744».biasThetaMinibatch`, `Papers.«arxiv-2203.01744».varThetaMinibatch`,
  `Papers.«arxiv-2203.01744».biasSumThetaMinibatch`,
  `Papers.«arxiv-2203.01744».varSumThetaMinibatch`: pointwise mini-batch bias and variance
  processes.
- `Papers.«arxiv-2203.01744».minibatch_bias_cov_recursion`,
  `Papers.«arxiv-2203.01744».minibatch_bias_cov_duhamel_eq`,
  `Papers.«arxiv-2203.01744».minibatch_bias_cov_duhamel`,
  `Papers.«arxiv-2203.01744».minibatch_var_sum_cov_eq`,
  `Papers.«arxiv-2203.01744».minibatch_bias_variance_decomposition_avg`,
  `Papers.«arxiv-2203.01744».minibatch_var_cov_le_sum_opTMinibatch_iterate_xiMat`,
  `Papers.«arxiv-2203.01744».integral_popRisk_sub_acsgdMinibatchAvg_eq`: mini-batch covariance
  dynamics and excess-risk bridge.

## Source correspondence

- Section 3 (`\label{eq:minibatch}`, Eq. (7)) and Appendix A.4 (`asgd.tex:305-348`): mini-batch
  AcSGD recursion, bias Duhamel identity, cumulative variance identity, and excess-risk bridge.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_01744

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Mini-Batch AcSGD Recursions and Time Rescaling -/

/-- Coupled three-sequence state $(x_t, y_t, z_t)$ of mini-batch AcSGD started at
$(x_0, x_0, x_0)$. -/
@[expose] def acsgdMinibatchState {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (b : ℕ → Fin m → ℝ) (x₀ : Vec d) : ℕ → Vec d × Vec d × Vec d
  | 0 => (x₀, x₀, x₀)
  | t + 1 =>
    let s := acsgdMinibatchState α β a b x₀ t
    let g := minibatchGrad m (a t) (b t) s.1
    let yNext := s.1 - β • g
    let zNext := s.2.2 - (α * (t + 1 : ℝ)) • g
    ((1 / (t + 2 : ℝ)) • ((t + 1 : ℝ) • yNext + zNext), yNext, zNext)

/-- Primary iterate sequence $x_t$ of mini-batch AcSGD. -/
@[expose] def acsgdMinibatchX {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (b : ℕ → Fin m → ℝ) (x₀ : Vec d) (t : ℕ) : Vec d := (acsgdMinibatchState α β a b x₀ t).1

@[simp] theorem acsgdMinibatchX_zero {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (b : ℕ → Fin m → ℝ) (x₀ : Vec d) : acsgdMinibatchX α β a b x₀ 0 = x₀ := rfl

theorem acsgdMinibatchX_def {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ)
    (x₀ : Vec d) (t : ℕ) :
    acsgdMinibatchX α β a b x₀ t = (acsgdMinibatchState α β a b x₀ t).1 := rfl

/-- Tail-weighted average estimator $\bar{x}_T^{mb}$ after $T$ iterations of mini-batch AcSGD. -/
@[expose] def acsgdMinibatchAvg {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (b : ℕ → Fin m → ℝ) (x₀ : Vec d) (T : ℕ) : Vec d :=
  (1 / (∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ))) •
    ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) • acsgdMinibatchX α β a b x₀ t

theorem acsgdMinibatchAvg_def {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ)
    (x₀ : Vec d) (T : ℕ) : acsgdMinibatchAvg α β a b x₀ T =
      (1 / (∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ))) •
        ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) • acsgdMinibatchX α β a b x₀ t := rfl

/-- Mini-batch additive noise vector $\varepsilon_{t+1}^{mb} =
\frac{1}{m} \sum_{k=1}^m \varepsilon_{t+1, k}$. -/
@[expose] def randEpsMinibatch {d m : ℕ} (α β : ℝ) (xStar : Vec d) (a : Fin m → Vec d)
    (b : Fin m → ℝ) (t : ℕ) : BlockVec d :=
  (1 / (m : ℝ)) • ∑ k : Fin m, randEps α β xStar (a k) (b k) t

theorem randEpsMinibatch_def {d m : ℕ} (α β : ℝ) (xStar : Vec d) (a : Fin m → Vec d)
    (b : Fin m → ℝ) (t : ℕ) : randEpsMinibatch α β xStar a b t =
      (1 / (m : ℝ)) • ∑ k : Fin m, randEps α β xStar (a k) (b k) t := rfl

/-- Stacked $2d$-dimensional rescaled state $\theta_t^{mb} = \begin{bmatrix} t(y_t^{mb} - x_*) \\
z_t^{mb} - x_* \end{bmatrix}$ of mini-batch AcSGD. -/
@[expose] def rescaledThetaMinibatch {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (b : ℕ → Fin m → ℝ) (x₀ xStar : Vec d) (t : ℕ) : BlockVec d :=
  toBlockVec ((t : ℝ) • ((acsgdMinibatchState α β a b x₀ t).2.1 - xStar))
    ((acsgdMinibatchState α β a b x₀ t).2.2 - xStar)

theorem rescaledThetaMinibatch_def {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) : rescaledThetaMinibatch α β a b x₀ xStar t =
      toBlockVec ((t : ℝ) • ((acsgdMinibatchState α β a b x₀ t).2.1 - xStar))
        ((acsgdMinibatchState α β a b x₀ t).2.2 - xStar) := rfl

/-- Cumulative rescaled state sum $\bar{\theta}_T^{mb} = \sum_{t=0}^T \theta_t^{mb}$. -/
@[expose] def rescaledSumThetaMinibatch {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (b : ℕ → Fin m → ℝ) (x₀ xStar : Vec d) (T : ℕ) : BlockVec d :=
  ∑ t ∈ Finset.range (T + 1), rescaledThetaMinibatch α β a b x₀ xStar t

theorem rescaledSumThetaMinibatch_def {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (b : ℕ → Fin m → ℝ) (x₀ xStar : Vec d) (T : ℕ) : rescaledSumThetaMinibatch α β a b x₀ xStar T =
      ∑ t ∈ Finset.range (T + 1), rescaledThetaMinibatch α β a b x₀ xStar t := rfl

/-- Mini-batch bias iterate process $\theta_{b,t}^{mb}$. -/
@[expose] def biasThetaMinibatch {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d) (x₀ xStar : Vec d) :
    ℕ → BlockVec d
  | 0 => toBlockVec 0 (x₀ - xStar)
  | t + 1 => randJMinibatch α β (a t) *ᵥ biasThetaMinibatch α β a x₀ xStar t

@[simp] theorem biasThetaMinibatch_zero {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (x₀ xStar : Vec d) : biasThetaMinibatch α β a x₀ xStar 0 = toBlockVec 0 (x₀ - xStar) := rfl

theorem biasThetaMinibatch_succ {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d) (x₀ xStar : Vec d)
    (t : ℕ) : biasThetaMinibatch α β a x₀ xStar (t + 1) =
      randJMinibatch α β (a t) *ᵥ biasThetaMinibatch α β a x₀ xStar t := rfl

/-- Mini-batch variance iterate process $\theta_{v,t}^{mb}$. -/
@[expose] def varThetaMinibatch {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ)
    (xStar : Vec d) : ℕ → BlockVec d
  | 0 => 0
  | t + 1 => randJMinibatch α β (a t) *ᵥ varThetaMinibatch α β a b xStar t +
      randEpsMinibatch α β xStar (a t) (b t) t

@[simp] theorem varThetaMinibatch_zero {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (b : ℕ → Fin m → ℝ) (xStar : Vec d) : varThetaMinibatch α β a b xStar 0 = 0 := rfl

theorem varThetaMinibatch_succ {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ)
    (xStar : Vec d) (t : ℕ) : varThetaMinibatch α β a b xStar (t + 1) =
      randJMinibatch α β (a t) *ᵥ varThetaMinibatch α β a b xStar t +
        randEpsMinibatch α β xStar (a t) (b t) t := rfl

/-- Cumulative mini-batch bias sum $\bar{\theta}_{b,T}^{mb}$. -/
@[expose] def biasSumThetaMinibatch {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (x₀ xStar : Vec d) (T : ℕ) : BlockVec d :=
  ∑ t ∈ Finset.range (T + 1), biasThetaMinibatch α β a x₀ xStar t

theorem biasSumThetaMinibatch_def {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d) (x₀ xStar : Vec d)
    (T : ℕ) : biasSumThetaMinibatch α β a x₀ xStar T =
      ∑ t ∈ Finset.range (T + 1), biasThetaMinibatch α β a x₀ xStar t := rfl

/-- Cumulative mini-batch variance sum $\bar{\theta}_{v,T}^{mb}$. -/
@[expose] def varSumThetaMinibatch {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d)
    (b : ℕ → Fin m → ℝ) (xStar : Vec d) (T : ℕ) : BlockVec d :=
  ∑ t ∈ Finset.range (T + 1), varThetaMinibatch α β a b xStar t

theorem varSumThetaMinibatch_def {d m : ℕ} (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ)
    (xStar : Vec d) (T : ℕ) : varSumThetaMinibatch α β a b xStar T =
      ∑ t ∈ Finset.range (T + 1), varThetaMinibatch α β a b xStar t := rfl

section
variable {m : ℕ}

private lemma mbU_eq_v_add_w (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    (t + 1 : ℝ) • (acsgdMinibatchX α β a b x₀ t - xStar) =
      (t : ℝ) • ((acsgdMinibatchState α β a b x₀ t).2.1 - xStar) +
        ((acsgdMinibatchState α β a b x₀ t).2.2 - xStar) := by
  cases t with
  | zero => simp [acsgdMinibatchX, acsgdMinibatchState]
  | succ t =>
    simp only [acsgdMinibatchX, acsgdMinibatchState, Nat.cast_add, Nat.cast_one, smul_sub,
      smul_smul]
    rw [show ((t : ℝ) + 1 + 1) = (t + 2 : ℝ) by ring,
      mul_one_div_cancel (by positivity : (t + 2 : ℝ) ≠ 0), one_smul]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Linear random-matrix recursion $\theta_{t+1}^{mb} = \mathbf{J}_t^{mb} \theta_t^{mb} +
\varepsilon_{t+1}^{mb}$ for mini-batch AcSGD. -/
theorem rescaledThetaMinibatch_succ (hm : 0 < m) (α β : ℝ)
    (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ) (x₀ xStar : Vec d) (t : ℕ) :
    rescaledThetaMinibatch α β a b x₀ xStar (t + 1) =
      randJMinibatch α β (a t) *ᵥ rescaledThetaMinibatch α β a b x₀ xStar t +
        randEpsMinibatch α β xStar (a t) (b t) t := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set s := acsgdMinibatchState α β a b x₀ t
  set v := (t : ℝ) • (s.2.1 - xStar); set w := s.2.2 - xStar
  have hU : (t + 1 : ℝ) • (s.1 - xStar) = v + w := mbU_eq_v_add_w α β a b x₀ xStar t
  have hG : ∀ c : ℝ, ((t + 1 : ℝ) * c) • minibatchGrad m (a t) (b t) s.1 =
      (1 / (m : ℝ)) • ∑ k : Fin m,
        (matVec (c • outer (a t k) (a t k)) (v + w) -
          ((t + 1 : ℝ) * noiseEta xStar (a t k) (b t k) * c) • a t k) := fun c ↦ by
    rw [minibatchGrad_def, smul_comm, Finset.smul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [sgdGrad_eq_matVec_outer_sub_noiseEta xStar, smul_sub, ← hU, matVec_smul_left,
        matVec_smul]
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hAvg : ∀ z : Vec d, z = (1 / (m : ℝ)) • ∑ _k : Fin m, z := fun z ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, one_div_mul_cancel hm0, one_smul]
  have hStep : ∀ k : Fin m, toBlockVec (v + w - (matVec (β • outer (a t k) (a t k)) (v + w) -
          ((t + 1 : ℝ) * noiseEta xStar (a t k) (b t k) * β) • a t k))
        (w - (matVec (α • outer (a t k) (a t k)) (v + w) -
          ((t + 1 : ℝ) * noiseEta xStar (a t k) (b t k) * α) • a t k)) =
      randJ α β (a t k) *ᵥ toBlockVec v w + randEps α β xStar (a t k) (b t k) t := fun k ↦ by
    ext (i | i) <;> simp [randJ_def, randEps_def, toBlockVec_inl, toBlockVec_inr, matVec_apply,
      outer_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_mul,
      Finset.sum_sub_distrib, Matrix.one_apply] <;> ring
  have hSum : (1 / (m : ℝ)) • ∑ k : Fin m, toBlockVec
        (v + w - (matVec (β • outer (a t k) (a t k)) (v + w) -
          ((t + 1 : ℝ) * noiseEta xStar (a t k) (b t k) * β) • a t k))
        (w - (matVec (α • outer (a t k) (a t k)) (v + w) -
          ((t + 1 : ℝ) * noiseEta xStar (a t k) (b t k) * α) • a t k)) =
      randJMinibatch α β (a t) *ᵥ toBlockVec v w + randEpsMinibatch α β xStar (a t) (b t) t := by
    simp_rw [hStep, Finset.sum_add_distrib, smul_add, ← Matrix.sum_mulVec, ← Matrix.smul_mulVec,
      ← randJMinibatch_def, ← randEpsMinibatch_def]
  have hV : ((t + 1 : ℕ) : ℝ) • ((acsgdMinibatchState α β a b x₀ (t + 1)).2.1 - xStar) =
      (1 / (m : ℝ)) • ∑ k : Fin m, (v + w - (matVec (β • outer (a t k) (a t k)) (v + w) -
        ((t + 1 : ℝ) * noiseEta xStar (a t k) (b t k) * β) • a t k)) := by
    change ((t + 1 : ℕ) : ℝ) • (s.1 - β • minibatchGrad m (a t) (b t) s.1 - xStar) = _
    rw [Nat.cast_add, Nat.cast_one, sub_right_comm, smul_sub, hU, smul_smul, hG β]
    nth_rw 1 [hAvg (v + w)]; rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hW : (acsgdMinibatchState α β a b x₀ (t + 1)).2.2 - xStar =
      (1 / (m : ℝ)) • ∑ k : Fin m, (w - (matVec (α • outer (a t k) (a t k)) (v + w) -
        ((t + 1 : ℝ) * noiseEta xStar (a t k) (b t k) * α) • a t k)) := by
    change s.2.2 - (α * (t + 1 : ℝ)) • minibatchGrad m (a t) (b t) s.1 - xStar = _
    rw [sub_right_comm, show α * (t + 1 : ℝ) = (t + 1 : ℝ) * α by ring, hG α]
    calc w - (1 / (m : ℝ)) • ∑ k : Fin m, (matVec (α • outer (a t k) (a t k)) (v + w) -
            ((t + 1 : ℝ) * noiseEta xStar (a t k) (b t k) * α) • a t k)
        = (1 / (m : ℝ)) • ∑ _k : Fin m, w - (1 / (m : ℝ)) • ∑ k : Fin m,
            (matVec (α • outer (a t k) (a t k)) (v + w) -
              ((t + 1 : ℝ) * noiseEta xStar (a t k) (b t k) * α) • a t k) := by rw [← hAvg w]
      _ = _ := by rw [← smul_sub, ← Finset.sum_sub_distrib]
  ext (i | i)
  · rw [rescaledThetaMinibatch_def, toBlockVec_inl, hV, rescaledThetaMinibatch_def,
      ← congr_fun hSum (Sum.inl i)]; simp [PiLp.smul_apply, toBlockVec_inl]
  · rw [rescaledThetaMinibatch_def, toBlockVec_inr, hW, rescaledThetaMinibatch_def,
      ← congr_fun hSum (Sum.inr i)]; simp [PiLp.smul_apply, toBlockVec_inr]

/-- Pointwise bias-variance decomposition $\theta_t^{mb} = \theta_{b,t}^{mb} + \theta_{v,t}^{mb}$
for mini-batch AcSGD. -/
theorem rescaledThetaMinibatch_eq_biasThetaMinibatch_add_varThetaMinibatch
    (hm : 0 < m) (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ) (x₀ xStar : Vec d) (t : ℕ) :
    rescaledThetaMinibatch α β a b x₀ xStar t =
      biasThetaMinibatch α β a x₀ xStar t + varThetaMinibatch α β a b xStar t := by
  induction t with
  | zero =>
    rw [rescaledThetaMinibatch_def, Nat.cast_zero, zero_smul, acsgdMinibatchState,
      biasThetaMinibatch_zero, varThetaMinibatch_zero, add_zero]
  | succ t ih =>
    rw [rescaledThetaMinibatch_succ hm, ih, Matrix.mulVec_add, biasThetaMinibatch_succ,
      varThetaMinibatch_succ]; abel

/-- Pointwise cumulative decomposition
$\bar{\theta}_T^{mb} = \bar{\theta}_{b,T}^{mb} + \bar{\theta}_{v,T}^{mb}$. -/
theorem rescaledSumThetaMinibatch_eq_biasSumThetaMinibatch_add_varSumThetaMinibatch
    (hm : 0 < m) (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ) (x₀ xStar : Vec d) (T : ℕ) :
    rescaledSumThetaMinibatch α β a b x₀ xStar T =
      biasSumThetaMinibatch α β a x₀ xStar T + varSumThetaMinibatch α β a b xStar T := by
  rw [rescaledSumThetaMinibatch_def, biasSumThetaMinibatch_def, varSumThetaMinibatch_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦
    rescaledThetaMinibatch_eq_biasThetaMinibatch_add_varThetaMinibatch hm α β a b x₀ xStar t

/-! ### Mini-Batch Stochastic Process Moment and Covariance Dynamics -/

private def mbS (m t : ℕ) : Finset (ℕ × Fin m) := Finset.univ.image (fun k : Fin m ↦ (t, k))
private lemma mem_mbS (m t : ℕ) (k : Fin m) : (t, k) ∈ mbS m t :=
  Finset.mem_image_of_mem _ (Finset.mem_univ k)
private def mbXiVec (α β : ℝ) (xStar : Vec d) (w : Fin m → Vec d × ℝ) : BlockVec d :=
  (1 / (m : ℝ)) • ∑ k : Fin m, singleXiVec α β xStar (w k)
private lemma continuous_randJMinibatch_entry (α β : ℝ) (p q : BlockIdx d) :
    Continuous (fun f : Fin m → Vec d ↦ randJMinibatch α β f p q) := by
  simp only [randJMinibatch_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    (continuous_randJ_entry α β p q).comp (continuous_apply k))
private lemma continuous_mbXiVec_entry (α β : ℝ) (xStar : Vec d) (p : BlockIdx d) :
    Continuous (fun w : Fin m → Vec d × ℝ ↦ mbXiVec α β xStar w p) := by
  simp only [mbXiVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    (continuous_singleXiVec_entry α β xStar p).comp (continuous_apply k))
private lemma biasThetaMinibatch_eq_genBias (α β : ℝ) (a : ℕ → Fin m → Vec d) (x₀ xStar : Vec d)
    (t : ℕ) : biasThetaMinibatch α β a x₀ xStar t =
      genBias (fun k ↦ randJMinibatch α β (a k)) (toBlockVec 0 (x₀ - xStar)) t := by
  induction t with | zero => rfl | succ t ih => simp [biasThetaMinibatch_succ, genBias_succ, ih]
private lemma varThetaMinibatch_eq_genVar (α β : ℝ) (a : ℕ → Fin m → Vec d) (b : ℕ → Fin m → ℝ)
    (xStar : Vec d) (t : ℕ) : varThetaMinibatch α β a b xStar t =
      genVar (fun k ↦ randJMinibatch α β (a k))
        (fun k ↦ randEpsMinibatch α β xStar (a k) (b k) k) t := by
  induction t with | zero => rfl | succ t ih => simp [varThetaMinibatch_succ, genVar_succ, ih]
private lemma mb_eps_eq {Ω' : Type*} {a : ℕ → Fin m → Ω' → Vec d} {b : ℕ → Fin m → Ω' → ℝ}
    {xStar : Vec d} (α β : ℝ) (s : ℕ) (ω : Ω') :
    (s + 1 : ℝ) • mbXiVec α β xStar (fun k ↦ (a s k ω, b s k ω)) =
      randEpsMinibatch α β xStar (fun k ↦ a s k ω) (fun k ↦ b s k ω) s := by
  ext (i | i) <;>
    simp only [mbXiVec, singleXiVec_def, randEpsMinibatch_def, randEps_def, toBlockVec_inl,
      toBlockVec_inr, Pi.smul_apply, PiLp.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun k _ ↦ by ring
private lemma mb_disj {s t : ℕ} (hst : s ≠ t) : Disjoint (mbS m s) (mbS m t) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, hE⟩ := Finset.mem_image.mp h2
    exact hst (congr_arg Prod.fst hE).symm

private lemma indep_fin_zero_mean_mul {E Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω']
    {P : Measure Ω'} {Y : Fin m → Ω' → E} (hInd : iIndepFun Y P) {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) {k l : Fin m} (hkl : k ≠ l)
    (hIf : Integrable (fun ω ↦ f (Y k ω)) P) (hIg : Integrable (fun ω ↦ g (Y l ω)) P)
    (hZf : ∫ ω, f (Y k ω) ∂P = 0) :
    Integrable (fun ω ↦ f (Y k ω) * g (Y l ω)) P ∧ ∫ ω, f (Y k ω) * g (Y l ω) ∂P = 0 := by
  have hI : IndepFun (f ∘ Y k) (g ∘ Y l) P := (hInd.indepFun hkl).comp hf hg
  have hInt : Integrable (fun ω ↦ f (Y k ω) * g (Y l ω)) P := by
    simpa only [Function.comp_def, smul_eq_mul] using hI.integrable_smul hIf hIg
  exact ⟨hInt, (hI.integral_fun_mul_eq_mul_integral hIf.aestronglyMeasurable
    hIg.aestronglyMeasurable).trans (by rw [show ∫ x, (f ∘ Y k) x ∂P = 0 from hZf, zero_mul])⟩

private lemma mb_step_moments {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : 0 < m)
    {a : ℕ → Fin m → Ω' → Vec d} {b : ℕ → Fin m → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ}
    {xStar : Vec d}
    (hIndep : iIndepFun (fun (idx : ℕ × Fin m) ω ↦ (a idx.1 idx.2 ω, b idx.1 idx.2 ω)) P)
    (hIdent : ∀ t k, IdentDistrib (fun ω ↦ (a t k ω, b t k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (t : ℕ) :
    MatIntegrable P (fun ω ↦ randJMinibatch α β (fun k ↦ a t k ω)) ∧
      expectMat P (fun ω ↦ randJMinibatch α β (fun k ↦ a t k ω)) = meanA α β (covMatrix μ a₀) ∧
      (∀ Θ : BlockMat d,
        MatIntegrable P (fun ω ↦ randJMinibatch α β (fun k ↦ a t k ω) * Θ *
          (randJMinibatch α β (fun k ↦ a t k ω))ᵀ) ∧
        expectMat P (fun ω ↦ randJMinibatch α β (fun k ↦ a t k ω) * Θ *
          (randJMinibatch α β (fun k ↦ a t k ω))ᵀ) = opTMinibatch P (a 0) α β Θ) ∧
      (∀ p, Integrable (fun ω ↦ mbXiVec α β xStar (fun k ↦ (a t k ω, b t k ω)) p) P) ∧
      (∀ p, ∫ ω, mbXiVec α β xStar (fun k ↦ (a t k ω, b t k ω)) p ∂P = 0) ∧
      MatIntegrable P (fun ω ↦ outerBlock (mbXiVec α β xStar (fun k ↦ (a t k ω, b t k ω)))
        (mbXiVec α β xStar (fun k ↦ (a t k ω, b t k ω)))) ∧
      expectMat P (fun ω ↦ outerBlock (mbXiVec α β xStar (fun k ↦ (a t k ω, b t k ω)))
        (mbXiVec α β xStar (fun k ↦ (a t k ω, b t k ω)))) =
        (1 / (m : ℝ)) • expectMat μ (fun ω ↦
          kron2 (alephMat α β) ((noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hIdA : ∀ s k, IdentDistrib (a s k) a₀ P μ := fun s k ↦ (hIdent s k).comp measurable_fst
  have hMK := fun k ↦ single_randJ_moments (hIdA t k) hCov hFourth α β
  have hXK := fun k ↦ singleXiVec_mem_integrable_and_mean_zero (hIdent t k) hNoiseInt hOpt α β
  have hXOK := fun k ↦ single_xi_outer_integrable_and_expect (hIdent t k) hNoiseInt α β
  have hIndT : iIndepFun (fun k : Fin m ↦ fun ω ↦ (a t k ω, b t k ω)) P :=
    hIndep.precomp (g := fun k : Fin m ↦ (t, k)) fun _ _ h ↦ Prod.mk.inj h |>.2
  have hJI : MatIntegrable P (fun ω ↦ randJMinibatch α β (fun k ↦ a t k ω)) := fun p q ↦ by
    simp only [randJMinibatch_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact (integrable_finsetSum _ fun k _ ↦ (hMK k).1 p q).const_mul _
  have hJM : expectMat P (fun ω ↦ randJMinibatch α β (fun k ↦ a t k ω)) =
      meanA α β (covMatrix μ a₀) := Matrix.ext fun p q ↦ by
    simp only [expectMat_apply, randJMinibatch_def, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hMK k).1 p q]
    simp_rw [fun k ↦ show ∫ ω, randJ α β (a t k ω) p q ∂P = meanA α β (covMatrix μ a₀) p q from
      congr_fun (congr_fun (hMK k).2.1 p) q]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hm0, one_mul]
  have hQT : ∀ (s : ℕ) (Θ : BlockMat d),
      MatIntegrable P (fun ω ↦ randJMinibatch α β (fun k ↦ a s k ω) * Θ *
        (randJMinibatch α β (fun k ↦ a s k ω))ᵀ) ∧
      expectMat P (fun ω ↦ randJMinibatch α β (fun k ↦ a s k ω) * Θ *
        (randJMinibatch α β (fun k ↦ a s k ω))ᵀ) =
        opTil (covMatrix μ a₀) α β Θ + (1 / (m : ℝ)) • opM μ a₀ α β Θ := fun s Θ ↦ by
    let A := meanA α β (covMatrix μ a₀)
    have hIndS : iIndepFun (fun k : Fin m ↦ a s k) P :=
      (hIndep.precomp (g := fun k : Fin m ↦ (s, k)) fun _ _ h ↦ Prod.mk.inj h |>.2).comp
        (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
    have hMS := fun k ↦ single_randJ_moments (hIdA s k) hCov hFourth α β
    have hCQ : ∀ p q, Continuous (fun x : Vec d ↦
        ((randJ α β x - A) * Θ * (randJ α β x - A)ᵀ) p q) := fun p q ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
      exact continuous_finsetSum _ fun r _ ↦ (continuous_finsetSum _ fun u _ ↦
        ((continuous_randJ_entry α β p u).sub continuous_const).mul continuous_const).mul
        ((continuous_randJ_entry α β q r).sub continuous_const)
    have hOD : ∀ {k l : Fin m} (_ : k ≠ l) (r u p q : BlockIdx d),
        Integrable (fun ω ↦ (randJ α β (a s k ω) - A) p u * Θ u r *
          (randJ α β (a s l ω) - A) q r) P ∧
        ∫ ω, (randJ α β (a s k ω) - A) p u * Θ u r * (randJ α β (a s l ω) - A) q r ∂P = 0 := by
      intro k l hkl r u p q
      have hP := indep_fin_zero_mean_mul hIndS
        (f := fun x ↦ randJ α β x p u - A p u) (g := fun x ↦ randJ α β x q r - A q r)
        ((continuous_randJ_entry α β p u).sub continuous_const).measurable
        ((continuous_randJ_entry α β q r).sub continuous_const).measurable hkl
        (((hMS k).1 p u).sub (integrable_const _)) (((hMS l).1 q r).sub (integrable_const _))
        (by rw [integral_sub ((hMS k).1 p u) (integrable_const _), integral_const]
            simp [show ∫ ω, randJ α β (a s k ω) p u ∂P = A p u from
              congr_fun (congr_fun (hMS k).2.1 p) u])
      have hEq : (fun ω ↦ (randJ α β (a s k ω) - A) p u * Θ u r * (randJ α β (a s l ω) - A) q r) =
          fun ω ↦ Θ u r * ((randJ α β (a s k ω) p u - A p u) *
            (randJ α β (a s l ω) q r - A q r)) := funext fun _ ↦ by
        simp only [Matrix.sub_apply]; ring
      rw [hEq]; exact ⟨hP.1.const_mul _, by rw [integral_const_mul, hP.2, mul_zero]⟩
    have hDI : ∀ k l : Fin m, MatIntegrable P (fun ω ↦
        (randJ α β (a s k ω) - A) * Θ * (randJ α β (a s l ω) - A)ᵀ) := fun k l p q ↦ by
      by_cases hkl : k = l
      · subst hkl; exact ((hIdA s k).comp (hCQ p q).measurable).symm.integrable_snd
          (matIntegrable_randJ_sub_meanA_mul_transpose α β hCov hFourth Θ p q)
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun u _ ↦ (hOD hkl r u p q).1
    have hCEq : (fun ω ↦ (randJMinibatch α β (fun k ↦ a s k ω) - A) * Θ *
        (randJMinibatch α β (fun k ↦ a s k ω) - A)ᵀ) = fun ω ↦ ((1 / (m : ℝ)) ^ 2) •
        ∑ k : Fin m, ∑ l : Fin m, (randJ α β (a s k ω) - A) * Θ * (randJ α β (a s l ω) - A)ᵀ := by
      funext ω
      rw [show randJMinibatch α β (fun k ↦ a s k ω) - A =
          (1 / (m : ℝ)) • ∑ k : Fin m, (randJ α β (a s k ω) - A) by
        rw [randJMinibatch_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, one_div_mul_cancel hm0,
          one_smul]]
      simp only [Matrix.transpose_smul, Matrix.transpose_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]; simp [sq]
    have hMbI : MatIntegrable P (fun ω ↦ randJMinibatch α β (fun k ↦ a s k ω)) := fun p q ↦ by
      simp only [randJMinibatch_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact (integrable_finsetSum _ fun k _ ↦ (hMS k).1 p q).const_mul _
    have hSDI : MatIntegrable P (fun ω ↦ (randJMinibatch α β (fun k ↦ a s k ω) - A) * Θ *
        (randJMinibatch α β (fun k ↦ a s k ω) - A)ᵀ) := by
      rw [hCEq]; intro p q; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact (integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ hDI k l p q).const_mul _
    refine ⟨?_, ?_⟩
    · rw [show (fun ω ↦ randJMinibatch α β (fun k ↦ a s k ω) * Θ *
          (randJMinibatch α β (fun k ↦ a s k ω))ᵀ) = fun ω ↦
          ((randJMinibatch α β (fun k ↦ a s k ω) - A) * Θ *
            (randJMinibatch α β (fun k ↦ a s k ω) - A)ᵀ +
          randJMinibatch α β (fun k ↦ a s k ω) * Θ * Aᵀ) +
          (A * Θ * (randJMinibatch α β (fun k ↦ a s k ω))ᵀ - A * Θ * Aᵀ) from funext fun ω ↦ by
        simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel]
      exact (hSDI.add ((hMbI.mul_right Θ).mul_right Aᵀ)).add
        ((hMbI.transpose.mul_left (A * Θ)).sub fun _ _ ↦ integrable_const _)
    · rw [← opTMinibatch_def, opTMinibatch_eq_opTil_add_opMMinibatch P μ hm (fun k ↦ a s k) a₀ α β
        (hIdA s) hCov hFourth Θ, opMMinibatch_def, opM_def, hCEq, expectMat_smul]
      congr 1; rw [show expectMat P (fun ω ↦ ∑ k : Fin m, ∑ l : Fin m,
          (randJ α β (a s k ω) - A) * Θ * (randJ α β (a s l ω) - A)ᵀ) =
          (m : ℝ) • expectMat μ (fun ω ↦ (randJ α β (a₀ ω) - A) * Θ * (randJ α β (a₀ ω) - A)ᵀ) from
        Matrix.ext fun p q ↦ by
          simp only [expectMat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hDI k l p q]
          have hIn : ∀ k : Fin m, ∑ l : Fin m,
              ∫ ω, ((randJ α β (a s k ω) - A) * Θ * (randJ α β (a s l ω) - A)ᵀ) p q ∂P =
              ∫ ω, ((randJ α β (a₀ ω) - A) * Θ * (randJ α β (a₀ ω) - A)ᵀ) p q ∂μ := fun k ↦ by
            rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
              rw [integral_finsetSum _ fun r _ ↦
                integrable_finsetSum _ fun u _ ↦ (hOD hlk.symm r u p q).1]
              simp_rw [integral_finsetSum _ fun u _ ↦ (hOD hlk.symm _ u p q).1]
              exact Finset.sum_eq_zero fun r _ ↦
                Finset.sum_eq_zero fun u _ ↦ (hOD hlk.symm r u p q).2) (by simp)]
            exact ((hIdA s k).comp (hCQ p q).measurable).integral_eq
          simp_rw [integral_finsetSum _ fun l _ ↦ hDI _ l p q, hIn, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul], smul_smul]
      congr 1; field_simp [hm0]
  have hXO : ∀ k l : Fin m, k ≠ l → ∀ p q,
      Integrable (fun ω ↦ outerBlock (singleXiVec α β xStar (a t k ω, b t k ω))
        (singleXiVec α β xStar (a t l ω, b t l ω)) p q) P ∧
      ∫ ω, outerBlock (singleXiVec α β xStar (a t k ω, b t k ω))
        (singleXiVec α β xStar (a t l ω, b t l ω)) p q ∂P = 0 := fun k l hkl p q ↦
    indep_fin_zero_mean_mul hIndT (continuous_singleXiVec_entry α β xStar p).measurable
      (continuous_singleXiVec_entry α β xStar q).measurable hkl (hXK k p).1 (hXK l q).1 (hXK k p).2
  have hXPI : ∀ k l : Fin m, MatIntegrable P (fun ω ↦
      outerBlock (singleXiVec α β xStar (a t k ω, b t k ω))
        (singleXiVec α β xStar (a t l ω, b t l ω))) := fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl; exact (hXOK k).1
    · exact fun p q ↦ (hXO k l hkl p q).1
  refine ⟨hJI, hJM, fun Θ ↦ ⟨(hQT t Θ).1, by rw [(hQT t Θ).2, opTMinibatch_def, (hQT 0 Θ).2]⟩,
    fun p ↦ by
      simp only [mbXiVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact (integrable_finsetSum _ fun k _ ↦ (hXK k p).1).const_mul _,
    fun p ↦ by
      simp only [mbXiVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hXK k p).1]
      simp [fun k ↦ (hXK k p).2],
    fun p q ↦ by
      simp only [mbXiVec, outerBlock_smul_left, outerBlock_smul_right, outerBlock_sum_left,
        outerBlock_sum_right, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      exact ((integrable_finsetSum _ fun l _ ↦
        integrable_finsetSum _ fun k _ ↦ hXPI k l p q).const_mul _).const_mul _,
    Matrix.ext fun p q ↦ by
      simp only [expectMat_apply, mbXiVec, outerBlock_smul_left, outerBlock_smul_right,
        outerBlock_sum_left, outerBlock_sum_right, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        ← Finset.mul_sum]
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ hXPI k l p q]
      have hIn : ∀ l : Fin m, ∑ k : Fin m,
          ∫ ω, outerBlock (singleXiVec α β xStar (a t k ω, b t k ω))
            (singleXiVec α β xStar (a t l ω, b t l ω)) p q ∂P =
          ∫ ω, kron2 (alephMat α β)
            ((noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) p q ∂μ := fun l ↦ by
        rw [Finset.sum_eq_single l (fun k _ hkl ↦ (hXO k l hkl p q).2) (by simp)]
        exact congr_fun (congr_fun (hXOK l).2 p) q
      simp_rw [integral_finsetSum _ fun k _ ↦ hXPI k _ p q, hIn, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm0]⟩
end

section MinibatchProb
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} (hm : 0 < m)
  {a : ℕ → Fin m → Ω' → Vec d} {b : ℕ → Fin m → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ}
  {xStar : Vec d}
  (hIndep : iIndepFun (fun (idx : ℕ × Fin m) ω ↦ (a idx.1 idx.2 ω, b idx.1 idx.2 ω)) P)
  (hIdent : ∀ t k, IdentDistrib (fun ω ↦ (a t k ω, b t k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
include hm hIndep hIdent hCov hFourth hNoiseInt

private lemma mb_bundles (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) :
    (∀ t, MatIntegrable P (fun ω ↦ outerBlock
        (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
        (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t))) ∧
      (∀ T, MatIntegrable P (fun ω ↦ outerBlock
        (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T)
        (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T))) ∧
      (∀ t, expectMat P (fun ω ↦ outerBlock
          (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar (t + 1))
          (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar (t + 1))) =
        opTMinibatch P (a 0) α β (expectMat P (fun ω ↦ outerBlock
          (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
          (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)))) ∧
      (∀ t, MatIntegrable P (fun ω ↦ outerBlock
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t))) ∧
      (∀ T, MatIntegrable P (fun ω ↦ outerBlock
        (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T)
        (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T))) ∧
      (∀ s, expectMat P (fun ω ↦ outerBlock
          (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar (s + 1))
          (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar (s + 1))) =
        opTMinibatch P (a 0) α β (expectMat P (fun ω ↦ outerBlock
          (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar s)
          (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar s))) +
        expectMat P (fun ω ↦ outerBlock
          (randEpsMinibatch α β xStar (fun k ↦ a s k ω) (fun k ↦ b s k ω) s)
          (randEpsMinibatch α β xStar (fun k ↦ a s k ω) (fun k ↦ b s k ω) s))) ∧
      (∀ T, expectMat P (fun ω ↦ outerBlock
          (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T)
          (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T)) =
        ∑ r ∈ Finset.range T, (∑ j ∈ Finset.range (T - r), meanA α β (covMatrix μ a₀) ^ j) *
          (opMMinibatch P (a 0) (covMatrix μ a₀) α β (expectMat P (fun ω ↦ outerBlock
            (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar r)
            (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar r))) +
          expectMat P (fun ω ↦ outerBlock
            (randEpsMinibatch α β xStar (fun k ↦ a r k ω) (fun k ↦ b r k ω) r)
            (randEpsMinibatch α β xStar (fun k ↦ a r k ω) (fun k ↦ b r k ω) r))) *
          (∑ j ∈ Finset.range (T - r), meanA α β (covMatrix μ a₀) ^ j)ᵀ) ∧
      (∀ T, MatIntegrable P (fun ω ↦ outerBlock
        (rescaledSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ xStar T)
        (rescaledSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ xStar T))) := by
  have hMom := fun r ↦ mb_step_moments hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β r
  have hE := mb_eps_eq (a := a) (b := b) (xStar := xStar) α β
  have hJM : ∀ r p q, Measurable (fun u : mbS m r → Vec d × ℝ ↦
      randJMinibatch α β (fun k : Fin m ↦ (u ⟨(r, k), mem_mbS m r k⟩).1) p q) := fun r p q ↦
    (continuous_randJMinibatch_entry α β p q).measurable.comp (Measurable.of_eval fun k ↦
      measurable_fst.comp (measurable_pi_apply (⟨(r, k), mem_mbS m r k⟩ : mbS m r)))
  have hξM : ∀ r p, Measurable (fun u : mbS m r → Vec d × ℝ ↦
      mbXiVec α β xStar (fun k : Fin m ↦ u ⟨(r, k), mem_mbS m r k⟩) p) := fun r p ↦
    (continuous_mbXiVec_entry α β xStar p).measurable.comp
      (Measurable.of_eval fun k ↦ measurable_pi_apply (⟨(r, k), mem_mbS m r k⟩ : mbS m r))
  have hB := bias_engine (S := mbS m)
    (X := fun (idx : ℕ × Fin m) ω ↦ (a idx.1 idx.2 ω, b idx.1 idx.2 ω))
    (JStep := fun r u ↦ randJMinibatch α β (fun k : Fin m ↦ (u ⟨(r, k), mem_mbS m r k⟩).1))
    (T_op := opTMinibatch P (a 0) α β) hIndep (fun idx ↦ (hIdent idx.1 idx.2).aemeasurable_fst)
    (fun _ _ ↦ mb_disj) hJM (fun r Θ ↦ ((hMom r).2.2.1 Θ).1) (fun r Θ ↦ ((hMom r).2.2.1 Θ).2)
    (toBlockVec 0 (x₀ - xStar))
  have hV := var_engine (S := mbS m)
    (X := fun (idx : ℕ × Fin m) ω ↦ (a idx.1 idx.2 ω, b idx.1 idx.2 ω))
    (JStep := fun r u ↦ randJMinibatch α β (fun k : Fin m ↦ (u ⟨(r, k), mem_mbS m r k⟩).1))
    (ξStep := fun r u ↦ mbXiVec α β xStar (fun k : Fin m ↦ u ⟨(r, k), mem_mbS m r k⟩))
    (T_op := opTMinibatch P (a 0) α β) (A := meanA α β (covMatrix μ a₀))
    (M_op := opMMinibatch P (a 0) (covMatrix μ a₀) α β) hIndep
    (fun idx ↦ (hIdent idx.1 idx.2).aemeasurable_fst) (fun _ _ ↦ mb_disj) hJM
    (fun r Θ ↦ ((hMom r).2.2.1 Θ).1) (fun r Θ ↦ ((hMom r).2.2.1 Θ).2) hξM (fun r ↦ (hMom r).1)
    (fun r p ↦ (hMom r).2.2.2.1 p) (fun r p ↦ (hMom r).2.2.2.2.1 p)
    (fun r ↦ (hMom r).2.2.2.2.2.1) (fun r ↦ (hMom r).2.1) (fun Θ ↦ by
      rw [opTMinibatch_eq_opTil_add_opMMinibatch P μ hm (a 0) a₀ α β
        (fun k ↦ (hIdent 0 k).comp measurable_fst) hCov hFourth, opTil_def])
  have hM := (matIntegrable_genBias_add_genVar (S := mbS m)
    (X := fun (idx : ℕ × Fin m) ω ↦ (a idx.1 idx.2 ω, b idx.1 idx.2 ω))
    (JStep := fun r u ↦ randJMinibatch α β (fun k : Fin m ↦ (u ⟨(r, k), mem_mbS m r k⟩).1))
    (ξStep := fun r u ↦ mbXiVec α β xStar (fun k : Fin m ↦ u ⟨(r, k), mem_mbS m r k⟩))
    (fun idx ↦ (hIdent idx.1 idx.2).aemeasurable_fst) hJM hξM (toBlockVec 0 (x₀ - xStar))).2
  simp only [stepJ_def] at hB hV hM
  simp_rw [hE, ← biasThetaMinibatch_eq_genBias, ← varThetaMinibatch_eq_genVar,
    ← biasSumThetaMinibatch_def, ← varSumThetaMinibatch_def] at hB hV hM
  exact ⟨hB.1, hB.2.1, hB.2.2, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2, fun T ↦ by
    simp_rw [rescaledSumThetaMinibatch_eq_biasSumThetaMinibatch_add_varSumThetaMinibatch hm]
    exact hM T (hB.2.1 T) (hV.2.1 T)⟩

/-- Entrywise integrability of the mini-batch bias outer product
$\theta_{b,t}^{mb} \otimes \theta_{b,t}^{mb}$. -/
theorem matIntegrable_outerBlock_biasThetaMinibatch
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (t : ℕ) :
    MatIntegrable P (fun ω ↦ outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
      (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)) :=
  (mb_bundles hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀).1 t

/-- Entrywise integrability of the cumulative mini-batch bias outer product
$\bar{\theta}_{b,T}^{mb} \otimes \bar{\theta}_{b,T}^{mb}$. -/
theorem matIntegrable_outerBlock_biasSumThetaMinibatch
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (T : ℕ) :
    MatIntegrable P (fun ω ↦ outerBlock
      (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T)
      (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T)) :=
  (mb_bundles hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀).2.1 T

/-- Positive semidefiniteness of $\mathbb{E}[\theta_{b,t}^{mb} \otimes \theta_{b,t}^{mb}]$. -/
theorem posSemidef_expectMat_outerBlock_biasThetaMinibatch
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (t : ℕ) :
    (expectMat P (fun ω ↦ outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
      (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t))).PosSemidef :=
  expectMat_posSemidef P (fun _ ↦ outerBlock_self_posSemidef _)
    (matIntegrable_outerBlock_biasThetaMinibatch hm hIndep hIdent hCov hFourth hNoiseInt
      hOpt α β x₀ t)

/-- Entrywise integrability of the mini-batch variance outer product
$\theta_{v,t}^{mb} \otimes \theta_{v,t}^{mb}$. -/
theorem matIntegrable_outerBlock_varThetaMinibatch
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (t : ℕ) :
    MatIntegrable P (fun ω ↦ outerBlock
      (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)
      (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)) :=
  (mb_bundles hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β 0).2.2.2.1 t

/-- Positive semidefiniteness of $\mathbb{E}[\theta_{v,t}^{mb} \otimes \theta_{v,t}^{mb}]$. -/
theorem posSemidef_expectMat_outerBlock_varThetaMinibatch
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (t : ℕ) :
    (expectMat P (fun ω ↦ outerBlock
      (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)
      (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t))).PosSemidef :=
  expectMat_posSemidef P (fun _ ↦ outerBlock_self_posSemidef _)
    (matIntegrable_outerBlock_varThetaMinibatch hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β t)

/-- Mini-batch bias covariance operator recursion. -/
theorem minibatch_bias_cov_recursion
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (t : ℕ) :
    expectMat P (fun ω ↦ outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar (t + 1))
      (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar (t + 1))) =
      opTMinibatch P (a 0) α β (expectMat P (fun ω ↦
        outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
          (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t))) :=
  (mb_bundles hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀).2.2.1 t

/-- Mini-batch additive noise covariance bound
$\mathbb{E}[\varepsilon_{t+1}^{mb} \otimes \varepsilon_{t+1}^{mb}] \preccurlyeq
\frac{(t+1)^2 \sigma^2}{m} \Xi$. -/
theorem expectMat_randEpsMinibatch_outerBlock_le {σ : ℝ}
    (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (t : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦
        outerBlock (randEpsMinibatch α β xStar (fun k ↦ a t k ω) (fun k ↦ b t k ω) t)
          (randEpsMinibatch α β xStar (fun k ↦ a t k ω) (fun k ↦ b t k ω) t)))
      (((t + 1 : ℝ) ^ 2 * σ ^ 2 / (m : ℝ)) • xiMat α β (covMatrix μ a₀)) := by
  have hM := mb_step_moments hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β t
  rw [show (fun ω ↦ outerBlock (randEpsMinibatch α β xStar (fun k ↦ a t k ω) (fun k ↦ b t k ω) t)
        (randEpsMinibatch α β xStar (fun k ↦ a t k ω) (fun k ↦ b t k ω) t)) =
      fun ω ↦ ((t + 1 : ℝ) ^ 2) • outerBlock (mbXiVec α β xStar (fun k ↦ (a t k ω, b t k ω)))
        (mbXiVec α β xStar (fun k ↦ (a t k ω, b t k ω))) from funext fun ω ↦ by
      rw [← mb_eps_eq (a := a) (b := b) (xStar := xStar) α β t ω, outerBlock_smul_left,
        outerBlock_smul_right, smul_smul, sq],
    expectMat_smul, hM.2.2.2.2.2.2, smul_smul,
    show ((t + 1 : ℝ) ^ 2) * (1 / (m : ℝ)) = ((t + 1 : ℝ) ^ 2 / (m : ℝ)) by ring,
    show ((t + 1 : ℝ) ^ 2 * σ ^ 2 / (m : ℝ)) = ((t + 1 : ℝ) ^ 2 / (m : ℝ)) * σ ^ 2 by ring,
    mul_smul]
  exact LoewnerLE.smul_of_nonneg (expectMat_kron2_alephMat_noise_le hNoise α β)
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg m))

/-- Unshifted mini-batch bias Duhamel expansion for arbitrary $t \ge 0$. -/
theorem minibatch_bias_cov_duhamel_eq
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (t : ℕ) :
    expectMat P (fun ω ↦ outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)
      (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar t)) =
      (opTil (covMatrix μ a₀) α β)^[t]
        (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar))) +
      ∑ k ∈ Finset.range t, (opTil (covMatrix μ a₀) α β)^[t - 1 - k]
        (opMMinibatch P (a 0) (covMatrix μ a₀) α β (expectMat P (fun ω ↦
          outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar k)
            (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar k)))) := by
  let C : ℕ → BlockMat d := fun s ↦ expectMat P (fun ω ↦
    outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar s)
      (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar s))
  rw [← show C 0 = outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)) by
    simp [C, expectMat_const]]
  exact duhamel_iterate_eq (opTil (covMatrix μ a₀) α β)
    (opMMinibatch P (a 0) (covMatrix μ a₀) α β) (opTil_add (covMatrix μ a₀) α β) C (fun s ↦ by
      dsimp only [C]
      rw [minibatch_bias_cov_recursion hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀ s,
        opTMinibatch_eq_opTil_add_opMMinibatch P μ hm (a 0) a₀ α β
          (fun k ↦ (hIdent 0 k).comp measurable_fst) hCov hFourth]) t

/-- Mini-batch bias Duhamel expansion. -/
theorem minibatch_bias_cov_duhamel
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (t : ℕ) :
    expectMat P (fun ω ↦ outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar (t + 1))
      (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar (t + 1))) =
      (opTil (covMatrix μ a₀) α β)^[t + 1]
        (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar))) +
      ∑ k ∈ Finset.range (t + 1), (opTil (covMatrix μ a₀) α β)^[k]
        (opMMinibatch P (a 0) (covMatrix μ a₀) α β (expectMat P (fun ω ↦
          outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar (t - k))
            (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar (t - k))))) :=
  duhamel_shift_of_opT (opTMinibatch P (a 0) α β) (opTil (covMatrix μ a₀) α β)
    (opMMinibatch P (a 0) (covMatrix μ a₀) α β) (opTil_add (covMatrix μ a₀) α β)
    (opTMinibatch_eq_opTil_add_opMMinibatch P μ hm (a 0) a₀ α β
      (fun k ↦ (hIdent 0 k).comp measurable_fst) hCov hFourth)
    (fun s ↦ expectMat P (fun ω ↦ outerBlock (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar s)
      (biasThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar s)))
    _ (by simp [expectMat_const])
    (minibatch_bias_cov_recursion hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀) t

/-- Mini-batch cumulative variance covariance identity. -/
theorem minibatch_var_sum_cov_eq
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (T : ℕ) :
    expectMat P (fun ω ↦ outerBlock
      (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T)
      (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T)) =
      ∑ r ∈ Finset.range T, (∑ j ∈ Finset.range (T - r), meanA α β (covMatrix μ a₀) ^ j) *
        (opMMinibatch P (a 0) (covMatrix μ a₀) α β (expectMat P (fun ω ↦
          outerBlock (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar r)
            (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar r))) +
        expectMat P (fun ω ↦
          outerBlock (randEpsMinibatch α β xStar (fun k ↦ a r k ω) (fun k ↦ b r k ω) r)
            (randEpsMinibatch α β xStar (fun k ↦ a r k ω) (fun k ↦ b r k ω) r))) *
        (∑ j ∈ Finset.range (T - r), meanA α β (covMatrix μ a₀) ^ j)ᵀ :=
  (mb_bundles hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β 0).2.2.2.2.2.2.1 T

/-- Expected bias-variance covariance inequality for mini-batch cumulative state sum. -/
theorem minibatch_bias_variance_decomposition_avg
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (T : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦ outerBlock
        (rescaledSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ xStar T)
        (rescaledSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ xStar T)))
      ((2 : ℝ) • (expectMat P (fun ω ↦
          outerBlock (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T)
            (biasSumThetaMinibatch α β (fun t k ↦ a t k ω) x₀ xStar T)) +
        expectMat P (fun ω ↦ outerBlock
          (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T)
          (varSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar T)))) := by
  have hB := mb_bundles hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀
  have hR := hB.2.2.2.2.2.2.2 T
  simp_rw [rescaledSumThetaMinibatch_eq_biasSumThetaMinibatch_add_varSumThetaMinibatch hm] at hR ⊢
  exact expectMat_outerBlock_add_le_two_mul (hB.2.1 T) (hB.2.2.2.2.1 T) hR

/-- Expected excess-risk quadratic bridge for the mini-batch averaged estimator. -/
theorem integral_popRisk_sub_acsgdMinibatchAvg_eq
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ) (α β : ℝ) (x₀ : Vec d) (T : ℕ) :
    ∫ ω, (popRisk μ a₀ b₀ (acsgdMinibatchAvg α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ T) -
        popRisk μ a₀ b₀ xStar) ∂P =
      (1 / 2 : ℝ) * ((∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)) ^ 2)⁻¹ *
        frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦ outerBlock
          (rescaledSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ xStar T)
          (rescaledSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ xStar T))) :=
  integral_popRisk_sub_eq_of_upsilon hOpt hCov
    (vecIntegrable_b_smul_a (hIdent 0 ⟨0, hm⟩) hCov hNoiseInt) hBSq
    (pow_ne_zero 2 (sum_range_add_one_pos T).ne')
    ((mb_bundles hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀).2.2.2.2.2.2.2 T) fun ω ↦ by
      let W : ℝ := ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)
      have hSumEq : ∑ t ∈ Finset.range (T + 1),
          (t + 1 : ℝ) • (acsgdMinibatchX α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ t - xStar)
          = W • (acsgdMinibatchAvg α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ T - xStar) := by
        simp only [acsgdMinibatchAvg, W, smul_sub, smul_smul,
          mul_one_div_cancel (sum_range_add_one_pos T).ne', one_smul, Finset.sum_sub_distrib,
          ← Finset.sum_smul]
      rw [show rescaledSumThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) x₀ xStar T =
          toBlockVec (∑ t ∈ Finset.range (T + 1),
            (t : ℝ) • ((acsgdMinibatchState α β (fun t k ↦ a t k ω)
              (fun t k ↦ b t k ω) x₀ t).2.1 - xStar))
            (∑ t ∈ Finset.range (T + 1),
              ((acsgdMinibatchState α β (fun t k ↦ a t k ω)
                (fun t k ↦ b t k ω) x₀ t).2.2 - xStar)) from by
          ext (i | i) <;> simp [rescaledSumThetaMinibatch_def, rescaledThetaMinibatch_def,
            toBlockVec_inl, toBlockVec_inr],
        frobInner_upsilonMat_outerBlock, ← Finset.sum_add_distrib]
      simp_rw [← mbU_eq_v_add_w]; rw [hSumEq, quadForm_smul_right]; ring

/-- Mini-batch finite-sum variance covariance bound
$\mathbb{E}[\theta_{v,t}^{mb} \otimes \theta_{v,t}^{mb}] \preccurlyeq
\frac{t^2 \sigma^2}{m} \sum_{k=0}^{t-1} \mathcal{T}_{mb}^k \circ \Xi$. -/
theorem minibatch_var_cov_le_sum_opTMinibatch_iterate_xiMat {σ : ℝ}
    (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (t : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦ outerBlock
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar t)))
      (((t : ℝ) ^ 2 * σ ^ 2 / (m : ℝ)) •
        ∑ k ∈ Finset.range t, (opTMinibatch P (a 0) α β)^[k] (xiMat α β (covMatrix μ a₀))) := by
  have hMom := fun s ↦ mb_step_moments hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β s
  have hOpAdd : ∀ A B, opTMinibatch P (a 0) α β (A + B) =
      opTMinibatch P (a 0) α β A + opTMinibatch P (a 0) α β B := fun A B ↦ by
    simp only [opTMinibatch_def, Matrix.mul_add, Matrix.add_mul]
    exact expectMat_add P ((hMom 0).2.2.1 A).1 ((hMom 0).2.2.1 B).1
  have hOpPsd : ∀ {A : BlockMat d}, A.PosSemidef →
      (opTMinibatch P (a 0) α β A).PosSemidef := fun hA ↦ by
    rw [opTMinibatch_def]; refine expectMat_posSemidef P (fun ω ↦ ?_) ((hMom 0).2.2.1 _).1
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same (randJMinibatch α β (fun k ↦ a 0 k ω))
  rw [affine_zero_iterate_eq (opTMinibatch P (a 0) α β) hOpAdd
      (fun s ↦ expectMat P (fun ω ↦ outerBlock
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar s)
        (varThetaMinibatch α β (fun t k ↦ a t k ω) (fun t k ↦ b t k ω) xStar s)))
      (fun s ↦ expectMat P (fun ω ↦ outerBlock
        (randEpsMinibatch α β xStar (fun k ↦ a s k ω) (fun k ↦ b s k ω) s)
        (randEpsMinibatch α β xStar (fun k ↦ a s k ω) (fun k ↦ b s k ω) s)))
      (by simp) (mb_bundles hm hIndep hIdent hCov hFourth hNoiseInt hOpt α β 0).2.2.2.2.2.1 t,
    show (t : ℝ) ^ 2 * σ ^ 2 / (m : ℝ) = (t : ℝ) ^ 2 * (σ ^ 2 / (m : ℝ)) by ring]
  exact loewnerLE_sum_iterate_of_bound (opTMinibatch P (a 0) α β)
    (fun c A ↦ by
      simp only [opTMinibatch_def, Matrix.mul_smul, Matrix.smul_mul]; exact expectMat_smul P c _)
    hOpPsd (fun {A B} hAB ↦ by
      rw [loewnerLE_iff, sub_eq_of_eq_add (by rw [← hOpAdd (B - A) A, sub_add_cancel])]
      exact hOpPsd ((loewnerLE_iff _ _).mp hAB))
    (fun s ↦ expectMat P (fun ω ↦ outerBlock
      (randEpsMinibatch α β xStar (fun k ↦ a s k ω) (fun k ↦ b s k ω) s)
      (randEpsMinibatch α β xStar (fun k ↦ a s k ω) (fun k ↦ b s k ω) s)))
    (xiMat α β (covMatrix μ a₀)) (posSemidef_xiMat α β (posSemidef_covMatrix μ a₀ hCov))
    (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg m)) (fun s ↦ by
      rw [show (s + 1 : ℝ) ^ 2 * (σ ^ 2 / (m : ℝ)) = (s + 1 : ℝ) ^ 2 * σ ^ 2 / (m : ℝ) by ring]
      exact expectMat_randEpsMinibatch_outerBlock_le hm hIndep hIdent hCov hFourth hNoiseInt
        hNoise hOpt α β s) t
end MinibatchProb

end Papers.arxiv_2203_01744

end
