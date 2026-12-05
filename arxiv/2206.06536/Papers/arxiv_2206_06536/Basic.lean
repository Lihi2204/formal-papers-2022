module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guang Lin, Christian Moya, and Zecheng Zhang, "Learning the Dynamical Response of Nonlinear
Non-Autonomous Dynamical Systems with Deep Operator Learning Neural Networks" (arXiv title:
"On Learning the Dynamical Response of Nonlinear Control Systems with Deep Operator Networks"),
arXiv:2206.06536, https://arxiv.org/abs/2206.06536. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Foundations for DeepONet Learning of Non-Autonomous Dynamical Systems

This module establishes core definitions and structural theorems for learning the solution
operator of a continuous-time non-autonomous control system `x'(t) = f (x t) (u t)`, `x a = x₀`,
via local Deep Operator Networks (DeepONets) and recursive or data-driven Runge–Kutta (RK-2)
prediction schemes on possibly irregular time partitions.

## Main declarations

- **Irregular time partitions**: `Papers.arxiv_2206_06536.TimePartition`,
  `TimePartition.leftEnd`, `TimePartition.rightEnd`, `TimePartition.stepSize`,
  `TimePartition.maxStep`, `TimePartition.uniformPartition`, `TimePartition.sum_stepSize`, and
  monotonicity/bounds API.
- **Lipschitz non-autonomous control systems & ODE solution operators**:
  `Papers.arxiv_2206_06536.IsLipschitzControlField`,
  `Papers.arxiv_2206_06536.exactSolutionOp`, `Papers.arxiv_2206_06536.localFlow`,
  `Papers.arxiv_2206_06536.localSolutionOp`, `Papers.arxiv_2206_06536.lemma_functional_form`,
  `Papers.arxiv_2206_06536.exists_functional_form_of_integral`,
  `Papers.arxiv_2206_06536.norm_localSolutionOp_sub_le`,
  `Papers.arxiv_2206_06536.continuous_localSolutionOp_state_input`, and endpoint derivative
  identities `Papers.arxiv_2206_06536.hasDerivWithinAt_localFlow`,
  `Papers.arxiv_2206_06536.hasDerivWithinAt_localFlow_zero`,
  `Papers.arxiv_2206_06536.hasDerivWithinAt_localFlow_step`.
- **DeepONet architecture, two-layer networks, training loss, and prediction algorithms**:
  `Papers.arxiv_2206_06536.DeepONet`, `Papers.arxiv_2206_06536.FeedforwardDeepONet`,
  `Papers.arxiv_2206_06536.FeedforwardDeepONet.contDiff_eval_stepSize`,
  `Papers.arxiv_2206_06536.TwoLayerNet`, `Papers.arxiv_2206_06536.TwoLayerNet.toANN`,
  `Papers.arxiv_2206_06536.deeponetTrainingLoss`, `Papers.arxiv_2206_06536.deeponetRollout`,
  `Papers.arxiv_2206_06536.rk2DeepONetRollout`,
  `Papers.arxiv_2206_06536.rk2AutoDiffRollout`,
  `Papers.arxiv_2206_06536.rk2DeepONetRolloutFromField`.
- **Discrete linear recurrences & geometric series**:
  `Papers.arxiv_2206_06536.geomCoeff`, `Papers.arxiv_2206_06536.linear_recurrence_le`,
  `Papers.arxiv_2206_06536.linear_recurrence_le_div`.
- **Non-vacuity witnesses**:  `Papers.arxiv_2206_06536.dampedControlField`,
  `Papers.arxiv_2206_06536.dampedControlField_def`,
  `Papers.arxiv_2206_06536.isLipschitzControlField_dampedControlField`,
  `Papers.arxiv_2206_06536.sampleFeedforwardDeepONet`,
  `Papers.arxiv_2206_06536.sampleTwoLayerNet`.

## Source correspondence

From `main.tex` (`arXiv:2206.06536`):

- , :
  `IsLipschitzControlField`, `exactSolutionOp`, `exactSolutionOp_eq_integral`,
  `hasDerivAt_exactSolutionOp`.
- , ,
  :
  `TimePartition`, `localFlow`, `localSolutionOp`, `localSolutionOp_eq_integral`.
- : `DeepONet`, `FeedforwardDeepONet`, `deeponetTrainingLoss`.
- : `deeponetRollout`.
- : `lemma_functional_form`,
  `exists_functional_form_of_integral`.
- , : `TwoLayerNet`,
  `TwoLayerNet.eval`, `TwoLayerNet.continuous_eval`, `TwoLayerNet.toANN`.
- , , :
  `rk2DeepONetRollout`, `rk2AutoDiffRollout`, `rk2DeepONetRolloutFromField`.

## Implementation notes

- Local sensor inputs across the `M` subintervals of `TimePartition M` are indexed by `Fin M`, and
  the local solution operator `localSolutionOp` and field-slope RK-2 rollout
  `rk2DeepONetRolloutFromField` are parameterized by an explicit local sensor reconstruction map
  `recon : (Fin n_s → ℝ) → ℝ → U`.
- Recursive DeepONet prediction (`deeponetRollout`), automatic-differentiation RK-2
  (`rk2AutoDiffRollout`), and field-evaluated RK-2 (`rk2DeepONetRolloutFromField`) are kept as
  distinct definitions connected by derivative-matching theorems.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff NNReal

namespace Papers.arxiv_2206_06536

open ODE NeuralNetwork

/-! ### 1. Irregular Time Partitions -/

section TimePartition
/-- A strictly increasing finite time partition `a = t₀ < t₁ < ... < t_M = b` of `M` subintervals
(with `M + 1` grid nodes indexed by `Fin (M + 1)`). -/
@[ext] structure TimePartition (M : ℕ) where
  /-- Ordered time nodes `t₀ < t₁ < ... < t_M`. -/
  nodes : Fin (M + 1) → ℝ
  /-- Strict monotonicity of the partition nodes. -/
  strictMono : StrictMono nodes
namespace TimePartition
variable {M : ℕ}
/-- Left endpoint `t₀ = a` of the time partition. -/
@[expose] def leftEnd (P : TimePartition M) : ℝ := P.nodes 0
/-- Right endpoint `t_M = b` of the time partition. -/
@[expose] def rightEnd (P : TimePartition M) : ℝ := P.nodes (Fin.last M)
/-- Local step size `h_k = t_{k+1} - t_k` on the `k`-th subinterval `[t_k, t_{k+1}]`. -/
@[expose] def stepSize (P : TimePartition M) (k : Fin M) : ℝ := P.nodes k.succ - P.nodes k.castSucc
lemma leftEnd_def (P : TimePartition M) : P.leftEnd = P.nodes 0 := rfl
lemma rightEnd_def (P : TimePartition M) : P.rightEnd = P.nodes (Fin.last M) := rfl
lemma stepSize_def (P : TimePartition M) (k : Fin M) :
    P.stepSize k = P.nodes k.succ - P.nodes k.castSucc := rfl
@[grind =] lemma leftEnd_eq (P : TimePartition M) : P.leftEnd = P.nodes 0 := rfl
@[grind =] lemma rightEnd_eq (P : TimePartition M) :
    P.rightEnd = P.nodes (Fin.last M) := rfl
@[grind =] lemma stepSize_eq (P : TimePartition M) (k : Fin M) :
    P.stepSize k = P.nodes k.succ - P.nodes k.castSucc := rfl
/-- Every local step size `h_k` of a time partition is strictly positive. -/
theorem stepSize_pos (P : TimePartition M) (k : Fin M) : 0 < P.stepSize k := by
  rw [stepSize_def, sub_pos]; exact P.strictMono k.castSucc_lt_succ
/-- Every local step size `h_k` is nonnegative. -/
theorem stepSize_nonneg (P : TimePartition M) (k : Fin M) : 0 ≤ P.stepSize k :=
  (P.stepSize_pos k).le
/-- Node recurrence `t_{k+1} = t_k + h_k`. -/
theorem node_succ_eq_add_stepSize (P : TimePartition M) (k : Fin M) :
    P.nodes k.succ = P.nodes k.castSucc + P.stepSize k := by rw [stepSize_def, add_sub_cancel]
/-- The left endpoint does not exceed the right endpoint (`a ≤ b`). -/
theorem leftEnd_le_rightEnd (P : TimePartition M) : P.leftEnd ≤ P.rightEnd :=
  P.strictMono.monotone (Fin.zero_le (Fin.last M))
/-- Every partition node lies in `[leftEnd, rightEnd]`. -/
theorem node_mem_Icc (P : TimePartition M) (i : Fin (M + 1)) :
    P.nodes i ∈ Icc P.leftEnd P.rightEnd :=
  ⟨P.strictMono.monotone (Fin.zero_le i), P.strictMono.monotone (Fin.le_last i)⟩
/-- Every subinterval `[t_k, t_{k+1}]` is contained in `[leftEnd, rightEnd]`. -/
theorem subinterval_subset (P : TimePartition M) (k : Fin M) :
    Icc (P.nodes k.castSucc) (P.nodes k.succ) ⊆ Icc P.leftEnd P.rightEnd :=
  Icc_subset_Icc (P.node_mem_Icc k.castSucc).1 (P.node_mem_Icc k.succ).2
/-- Maximum step size `h = max_{k : Fin M} h_k` of a partition (totalized to `0` when `M = 0`). -/
@[expose] def maxStep (P : TimePartition M) : ℝ :=
  if hM : 0 < M then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) P.stepSize else 0
lemma maxStep_def (P : TimePartition M) :
    P.maxStep = if hM : 0 < M then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) P.stepSize else 0 := rfl
/-- Every local step size is bounded above by `P.maxStep`. -/
theorem stepSize_le_maxStep (P : TimePartition M) (k : Fin M) : P.stepSize k ≤ P.maxStep := by
  have hM : 0 < M := Fin.pos k
  rw [maxStep_def, dite_eq_left hM]; exact Finset.le_sup' P.stepSize (Finset.mem_univ k)
/-- For a nonempty partition (`0 < M`), the maximum step size is strictly positive. -/
theorem maxStep_pos (P : TimePartition M) (hM : 0 < M) : 0 < P.maxStep :=
  (P.stepSize_pos ⟨0, hM⟩).trans_le (P.stepSize_le_maxStep ⟨0, hM⟩)
/-- The maximum step size is always nonnegative. -/
theorem maxStep_nonneg (P : TimePartition M) : 0 ≤ P.maxStep := by
  by_cases hM : 0 < M
  · exact (P.maxStep_pos hM).le
  · rw [maxStep_def, dite_eq_right hM]
/-- For a nonempty partition (`0 < M`), some subinterval attains `P.maxStep`. -/
theorem exists_stepSize_eq_maxStep (P : TimePartition M) (hM : 0 < M) :
    ∃ k : Fin M, P.stepSize k = P.maxStep := by
  rw [maxStep_def, dite_eq_left hM]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) P.stepSize
  exact ⟨k, hk.symm⟩
/-- Upper-bound characterization of `P.maxStep` when `0 < M`. -/
theorem maxStep_le_iff (P : TimePartition M) (hM : 0 < M) {c : ℝ} :
    P.maxStep ≤ c ↔ ∀ k : Fin M, P.stepSize k ≤ c := by
  rw [maxStep_def, dite_eq_left hM, Finset.sup'_le_iff]; simp only [Finset.mem_univ, forall_const]
/-- Telescoping sum of all step sizes equals `rightEnd - leftEnd`. -/
theorem sum_stepSize (P : TimePartition M) :
    ∑ k : Fin M, P.stepSize k = P.rightEnd - P.leftEnd := by
  simp only [stepSize_def, rightEnd_def, leftEnd_def]
  induction M with
  | zero => simp
  | succ m ih =>
    let P' : TimePartition m := ⟨fun i ↦ P.nodes i.castSucc,
      fun i j hij ↦ P.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin m, (P.nodes i.castSucc.succ - P.nodes i.castSucc.castSucc) =
        ∑ i : Fin m, (P'.nodes i.succ - P'.nodes i.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hcs : i.castSucc.succ = i.succ.castSucc := rfl
        rw [hcs]
    rw [hcongr, ih P']
    have h0 : P'.nodes 0 = P.nodes 0 := rfl
    have hlast : P'.nodes (Fin.last m) = P.nodes (Fin.last m).castSucc := rfl
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [h0, hlast, hsucc]; ring
/-- Uniform time partition on `[a, a + M * h]` with constant step size `h > 0`. -/
@[expose] def uniformPartition {M : ℕ} (a h : ℝ) (hh : 0 < h) : TimePartition M where
  nodes i := a + (i : ℝ) * h
  strictMono i j hij := by dsimp only; gcongr; exact Nat.cast_lt.mpr hij
@[simp, grind =] lemma uniformPartition_nodes {M : ℕ} (a h : ℝ) (hh : 0 < h)
    (i : Fin (M + 1)) : (uniformPartition (M := M) a h hh).nodes i = a + (i : ℝ) * h := rfl
@[simp, grind =] lemma uniformPartition_leftEnd {M : ℕ} (a h : ℝ) (hh : 0 < h) :
    (uniformPartition (M := M) a h hh).leftEnd = a := by simp [leftEnd_def]
@[simp, grind =] lemma uniformPartition_rightEnd {M : ℕ} (a h : ℝ) (hh : 0 < h) :
    (uniformPartition (M := M) a h hh).rightEnd = a + (M : ℝ) * h := by simp [rightEnd_def]
@[simp, grind =] lemma uniformPartition_stepSize {M : ℕ} (a h : ℝ) (hh : 0 < h) (k : Fin M) :
    (uniformPartition (M := M) a h hh).stepSize k = h := by
  simp [stepSize_def, Nat.cast_add, Nat.cast_one]; ring
@[simp, grind =] lemma uniformPartition_maxStep {M : ℕ} (hM : 0 < M) (a h : ℝ) (hh : 0 < h) :
    (uniformPartition (M := M) a h hh).maxStep = h := by
  apply le_antisymm
  · exact ((uniformPartition (M := M) a h hh).maxStep_le_iff hM).mpr fun k ↦ by
      rw [uniformPartition_stepSize]
  · simpa [uniformPartition_stepSize] using
      (uniformPartition (M := M) a h hh).stepSize_le_maxStep ⟨0, hM⟩
end TimePartition
end TimePartition

/-! ### 2. Lipschitz Non-Autonomous Control Systems and ODE Solution Operators -/
section ControlField
variable {E : Type*} [NormedAddCommGroup E] {U : Type*} [NormedAddCommGroup U]
/-- Global Lipschitz regularity hypothesis for a non-autonomous control vector field
`f : E → U → E` with positive constant `C₁ > 0`. -/
structure IsLipschitzControlField (f : E → U → E) (C₁ : ℝ) : Prop where
  /-- Positivity of the Lipschitz constant `C₁`. -/
  pos : 0 < C₁
  /-- Global Lipschitz bound in the state variable. -/
  lip_state : ∀ x₁ x₂ u, ‖f x₁ u - f x₂ u‖ ≤ C₁ * ‖x₁ - x₂‖
  /-- Global Lipschitz bound in the input variable. -/
  lip_input : ∀ x u₁ u₂, ‖f x u₁ - f x u₂‖ ≤ C₁ * ‖u₁ - u₂‖
namespace IsLipschitzControlField
/-- Joint Lipschitz bound `‖f x₁ u₁ - f x₂ u₂‖ ≤ C₁ * (‖x₁ - x₂‖ + ‖u₁ - u₂‖)`. -/
theorem norm_sub_le {f : E → U → E} {C₁ : ℝ} (hf : IsLipschitzControlField f C₁)
    (x₁ x₂ : E) (u₁ u₂ : U) : ‖f x₁ u₁ - f x₂ u₂‖ ≤ C₁ * (‖x₁ - x₂‖ + ‖u₁ - u₂‖) := by
  have htri : ‖f x₁ u₁ - f x₂ u₂‖ ≤ ‖f x₁ u₁ - f x₂ u₁‖ + ‖f x₂ u₁ - f x₂ u₂‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (f x₁ u₁ - f x₂ u₁) (f x₂ u₁ - f x₂ u₂)
  calc ‖f x₁ u₁ - f x₂ u₂‖ ≤ ‖f x₁ u₁ - f x₂ u₁‖ + ‖f x₂ u₁ - f x₂ u₂‖ := htri
    _ ≤ C₁ * ‖x₁ - x₂‖ + C₁ * ‖u₁ - u₂‖ :=
      add_le_add (hf.lip_state x₁ x₂ u₁) (hf.lip_input x₂ u₁ u₂)
    _ = C₁ * (‖x₁ - x₂‖ + ‖u₁ - u₂‖) := by ring
/-- A globally Lipschitz control vector field is jointly continuous on `E × U`. -/
theorem continuous {f : E → U → E} {C₁ : ℝ} (hf : IsLipschitzControlField f C₁) :
    Continuous (uncurry f) := by
  have hlip : LipschitzWith ⟨2 * C₁, by linarith [hf.pos]⟩ (uncurry f) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [dist_eq_norm]
    have hx : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have hu : ‖p.2 - q.2‖ ≤ dist p q := by
      rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
    calc ‖f p.1 p.2 - f q.1 q.2‖
        ≤ C₁ * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := hf.norm_sub_le p.1 q.1 p.2 q.2
      _ ≤ C₁ * (dist p q + dist p q) := mul_le_mul_of_nonneg_left (add_le_add hx hu) hf.pos.le
      _ = (2 * C₁) * dist p q := by ring
  exact hlip.continuous
/-- For an input path `u` continuous on `[a, b]`, `(t, x) ↦ f x (u t)` is jointly continuous
on `[a, b] × E`. -/
theorem continuousOn_comp {f : E → U → E} {C₁ a b : ℝ} (hf : IsLipschitzControlField f C₁)
    {u : ℝ → U} (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (uncurry fun t x ↦ f x (u t)) (Icc a b ×ˢ univ) := by
  have hpair : ContinuousOn (fun p : ℝ × E ↦ (p.2, u p.1)) (Icc a b ×ˢ univ) :=
    continuousOn_snd.prodMk (hu.comp continuousOn_fst fun p hp ↦ hp.1)
  exact hf.continuous.comp_continuousOn hpair
end IsLipschitzControlField
end ControlField

section ExactSolutionOpDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Type*}
/-- Exact solution operator `x(t) = ℱ(x₀, u)(t)` of `x'(t) = f (x t) (u t)` on `[a, b]` with
initial condition `x(a) = x₀`. -/
@[expose] noncomputable def exactSolutionOp (f : E → U → E) (a b : ℝ) (x₀ : E) (u : ℝ → U) :
    ℝ → E :=
  ODE.nonautFlow (fun t x ↦ f x (u t)) a b a x₀
lemma exactSolutionOp_def (f : E → U → E) (a b : ℝ) (x₀ : E) (u : ℝ → U) :
    exactSolutionOp f a b x₀ u = ODE.nonautFlow (fun t x ↦ f x (u t)) a b a x₀ := rfl
/-- Initial condition `exactSolutionOp f a b x₀ u a = x₀` whenever `a ≤ b`. -/
@[simp, grind =] theorem exactSolutionOp_init (f : E → U → E) {a b : ℝ} (hab : a ≤ b) (x₀ : E)
    (u : ℝ → U) : exactSolutionOp f a b x₀ u a = x₀ :=
  ODE.nonautFlow_init (fun t x ↦ f x (u t)) ⟨le_rfl, hab⟩ x₀
end ExactSolutionOpDefs

section ExactSolutionOpProps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [NormedAddCommGroup U]
/-- Continuity of `exactSolutionOp f a b x₀ u` on `[a, b]`. -/
theorem continuousOn_exactSolutionOp {f : E → U → E} {C₁ a b : ℝ} (hab : a ≤ b)
    (hf : IsLipschitzControlField f C₁) {u : ℝ → U} (hu : ContinuousOn u (Icc a b)) (x₀ : E) :
    ContinuousOn (exactSolutionOp f a b x₀ u) (Icc a b) :=
  ODE.continuousOn_nonautFlow ⟨le_rfl, hab⟩ (hf.continuousOn_comp hu)
    (fun t _ x y ↦ hf.lip_state x y (u t)) x₀
/-- Integral equation characterization `x(t) = x₀ + ∫ s in a..t, f (x s) (u s)` on `[a, b]`. -/
theorem exactSolutionOp_eq_integral {f : E → U → E} {C₁ a b : ℝ} (hab : a ≤ b)
    (hf : IsLipschitzControlField f C₁) {u : ℝ → U} (hu : ContinuousOn u (Icc a b)) (x₀ : E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    exactSolutionOp f a b x₀ u t = x₀ + ∫ s in a..t, f (exactSolutionOp f a b x₀ u s) (u s) :=
  ODE.nonautFlow_eq_integral ⟨le_rfl, hab⟩ (hf.continuousOn_comp hu)
    (fun τ _ x y ↦ hf.lip_state x y (u τ)) x₀ ht
/-- Within-interval derivative of `exactSolutionOp` at every `t ∈ [a, b]`. -/
theorem hasDerivWithinAt_exactSolutionOp {f : E → U → E} {C₁ a b : ℝ} (hab : a ≤ b)
    (hf : IsLipschitzControlField f C₁) {u : ℝ → U} (hu : ContinuousOn u (Icc a b)) (x₀ : E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (exactSolutionOp f a b x₀ u)
      (f (exactSolutionOp f a b x₀ u t) (u t)) (Icc a b) t :=
  ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hab⟩ (hf.continuousOn_comp hu)
    (fun τ _ x y ↦ hf.lip_state x y (u τ)) x₀ ht
/-- Interior ODE identity `d/dt x(t) = f (x t) (u t)` at every `t ∈ (a, b)`. -/
theorem hasDerivAt_exactSolutionOp {f : E → U → E} {C₁ a b : ℝ} (hab : a ≤ b)
    (hf : IsLipschitzControlField f C₁) {u : ℝ → U} (hu : ContinuousOn u (Icc a b)) (x₀ : E)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (exactSolutionOp f a b x₀ u) (f (exactSolutionOp f a b x₀ u t) (u t)) t :=
  ODE.hasDerivAt_nonautFlow ⟨le_rfl, hab⟩ (hf.continuousOn_comp hu)
    (fun τ _ x y ↦ hf.lip_state x y (u τ)) x₀ ht
/-- Uniqueness of solutions to `x'(t) = f (x t) (u t)`, `x(a) = x₀`, on `[a, b]`. -/
theorem eq_exactSolutionOp_of_hasDerivAt {f : E → U → E} {C₁ a b : ℝ} (hab : a ≤ b)
    (hf : IsLipschitzControlField f C₁) {u : ℝ → U} (hu : ContinuousOn u (Icc a b)) {x₀ : E}
    {γ : ℝ → E} (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_init : γ a = x₀)
    (hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (f (γ t) (u t)) t) :
    EqOn γ (exactSolutionOp f a b x₀ u) (Icc a b) :=
  ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hab⟩ (hf.continuousOn_comp hu)
    (fun τ _ x y ↦ hf.lip_state x y (u τ)) hγ_cont hγ_init hγ_deriv
/-- Subinterval integral step identity `x(t) = x(s) + ∫ τ in s..t, f (x τ) (u τ)` for
`s, t ∈ [a, b]`. -/
theorem exactSolutionOp_step_integral {f : E → U → E} {C₁ a b : ℝ} (hab : a ≤ b)
    (hf : IsLipschitzControlField f C₁) {u : ℝ → U} (hu : ContinuousOn u (Icc a b)) (x₀ : E)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    exactSolutionOp f a b x₀ u t =
      exactSolutionOp f a b x₀ u s + ∫ τ in s..t, f (exactSolutionOp f a b x₀ u τ) (u τ) := by
  have hcomp : ContinuousOn (fun τ ↦ f (exactSolutionOp f a b x₀ u τ) (u τ)) (Icc a b) :=
    (hf.continuousOn_comp hu).comp
      (continuousOn_id.prodMk (continuousOn_exactSolutionOp hab hf hu x₀))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hint_as : IntervalIntegrable (fun τ ↦ f (exactSolutionOp f a b x₀ u τ) (u τ)) volume a s :=
    (hcomp.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ hs)).intervalIntegrable
  have hint_st : IntervalIntegrable (fun τ ↦ f (exactSolutionOp f a b x₀ u τ) (u τ)) volume s t :=
    (hcomp.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  rw [exactSolutionOp_eq_integral hab hf hu x₀ ht, exactSolutionOp_eq_integral hab hf hu x₀ hs,
    add_assoc, intervalIntegral.integral_add_adjacent_intervals hint_as hint_st]
end ExactSolutionOpProps

/-! ### 3. Local Approximate Solution Operator and Functional-Form Lemma -/
section LocalSolutionOpDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Type*}
/-- Local approximate flow trajectory on `[min 0 h_step, max 0 h_step]` starting from `y₀` at
`τ = 0` under a locally reconstructed input `τ ↦ recon u_vec τ`. -/
@[expose] noncomputable def localFlow {n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (y₀ : E) (u_vec : Fin n_s → ℝ) (h_step : ℝ) : ℝ → E :=
  ODE.nonautFlow (fun τ x ↦ f x (recon u_vec τ)) (min 0 h_step) (max 0 h_step) 0 y₀
/-- Local approximate solution operator `Φ(y₀, u_vec, h_step)` evaluating `localFlow` at
`τ = h_step`. -/
@[expose] noncomputable def localSolutionOp {n_s : ℕ} (f : E → U → E)
    (recon : (Fin n_s → ℝ) → ℝ → U) (y₀ : E) (u_vec : Fin n_s → ℝ) (h_step : ℝ) : E :=
  localFlow f recon y₀ u_vec h_step h_step
lemma localFlow_def {n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (y₀ : E) (u_vec : Fin n_s → ℝ) (h_step : ℝ) :
    localFlow f recon y₀ u_vec h_step =
      ODE.nonautFlow (fun τ x ↦ f x (recon u_vec τ)) (min 0 h_step) (max 0 h_step) 0 y₀ := rfl
lemma localSolutionOp_def {n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (y₀ : E) (u_vec : Fin n_s → ℝ) (h_step : ℝ) :
    localSolutionOp f recon y₀ u_vec h_step = localFlow f recon y₀ u_vec h_step h_step := rfl
/-- Initial value of `localFlow` at `τ = 0`. -/
@[simp, grind =] theorem localFlow_zero {n_s : ℕ} (f : E → U → E)
    (recon : (Fin n_s → ℝ) → ℝ → U) (y₀ : E) (u_vec : Fin n_s → ℝ) (h_step : ℝ) :
    localFlow f recon y₀ u_vec h_step 0 = y₀ :=
  ODE.nonautFlow_init (fun τ x ↦ f x (recon u_vec τ)) ⟨min_le_left _ _, le_max_left _ _⟩ y₀
/-- Evaluating `localSolutionOp` at step size `0` returns the initial state `y₀`. -/
@[simp, grind =] theorem localSolutionOp_zero_step {n_s : ℕ} (f : E → U → E)
    (recon : (Fin n_s → ℝ) → ℝ → U) (y₀ : E) (u_vec : Fin n_s → ℝ) :
    localSolutionOp f recon y₀ u_vec 0 = y₀ := localFlow_zero f recon y₀ u_vec 0
end LocalSolutionOpDefs

section LocalSolutionOpProps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [NormedAddCommGroup U]
/-- Continuity of `localFlow` on `[min 0 h_step, max 0 h_step]`. -/
theorem continuousOn_localFlow {n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    {u_vec : Fin n_s → ℝ} {h_step : ℝ}
    (hrecon : ContinuousOn (recon u_vec) (Icc (min 0 h_step) (max 0 h_step))) (y₀ : E) :
    ContinuousOn (localFlow f recon y₀ u_vec h_step) (Icc (min 0 h_step) (max 0 h_step)) :=
  ODE.continuousOn_nonautFlow ⟨min_le_left _ _, le_max_left _ _⟩
    (hf.continuousOn_comp hrecon) (fun τ _ x y ↦ hf.lip_state x y (recon u_vec τ)) y₀
/-- Integral equation for `localFlow` on `[min 0 h_step, max 0 h_step]`. -/
theorem localFlow_eq_integral {n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    {u_vec : Fin n_s → ℝ} {h_step : ℝ}
    (hrecon : ContinuousOn (recon u_vec) (Icc (min 0 h_step) (max 0 h_step)))
    (y₀ : E) {τ : ℝ} (hτ : τ ∈ Icc (min 0 h_step) (max 0 h_step)) :
    localFlow f recon y₀ u_vec h_step τ =
      y₀ + ∫ s in (0 : ℝ)..τ, f (localFlow f recon y₀ u_vec h_step s) (recon u_vec s) :=
  ODE.nonautFlow_eq_integral ⟨min_le_left _ _, le_max_left _ _⟩
    (hf.continuousOn_comp hrecon) (fun s _ x y ↦ hf.lip_state x y (recon u_vec s)) y₀ hτ
/-- Integral equation for `localSolutionOp` shifted to `[0, h_step]`. -/
theorem localSolutionOp_eq_integral {n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    {u_vec : Fin n_s → ℝ} {h_step : ℝ}
    (hrecon : ContinuousOn (recon u_vec) (Icc (min 0 h_step) (max 0 h_step))) (y₀ : E) :
    localSolutionOp f recon y₀ u_vec h_step =
      y₀ + ∫ s in (0 : ℝ)..h_step, f (localFlow f recon y₀ u_vec h_step s) (recon u_vec s) :=
  localFlow_eq_integral hf hrecon y₀ ⟨min_le_right _ _, le_max_right _ _⟩
/-- **Functional-form lemma**: if a trajectory `x_tilde` is continuous on every subinterval
`[t_k, t_{k+1}]` of a time partition `P` and satisfies the local approximate integral equation
with shifted local input `recon (u_vec k) (s - t_k)`, then for every `k : Fin M`,
`x_tilde (t_{k+1}) = localSolutionOp f recon (x_tilde t_k) (u_vec k) h_k`. -/
theorem lemma_functional_form {M n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    (hrecon : ∀ v, Continuous (recon v))
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x_tilde : ℝ → E)
    (hx_cont : ∀ k : Fin M, ContinuousOn x_tilde (Icc (P.nodes k.castSucc) (P.nodes k.succ)))
    (hx_int : ∀ k : Fin M, ∀ t ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      x_tilde t = x_tilde (P.nodes k.castSucc) +
        ∫ s in P.nodes k.castSucc..t, f (x_tilde s) (recon (u_vec k) (s - P.nodes k.castSucc)))
    (k : Fin M) :
    x_tilde (P.nodes k.succ) =
      localSolutionOp f recon (x_tilde (P.nodes k.castSucc)) (u_vec k) (P.stepSize k) := by
  set t₀ := P.nodes k.castSucc
  set h_k := P.stepSize k
  have hh_nonneg : 0 ≤ h_k := P.stepSize_nonneg k
  have hmin : min 0 h_k = 0 := min_eq_left hh_nonneg
  have hmax : max 0 h_k = h_k := max_eq_right hh_nonneg
  have ht_succ : t₀ + h_k = P.nodes k.succ := (P.node_succ_eq_add_stepSize k).symm
  have hshift_maps : MapsTo (fun τ ↦ t₀ + τ) (Icc 0 h_k) (Icc t₀ (P.nodes k.succ)) := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2, ht_succ]⟩
  let γ : ℝ → E := fun τ ↦ x_tilde (t₀ + τ)
  have hγ_cont : ContinuousOn γ (Icc 0 h_k) :=
    (hx_cont k).comp (continuous_const.add continuous_id).continuousOn hshift_maps
  have hγ_init : γ 0 = x_tilde t₀ := by simp [γ]
  have hγ_int : ∀ τ ∈ Icc 0 h_k,
      γ τ = x_tilde t₀ + ∫ r in (0 : ℝ)..τ, f (γ r) (recon (u_vec k) r) := by
    intro τ hτ
    have h1 := hx_int k (t₀ + τ) (hshift_maps hτ)
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun s ↦ f (x_tilde s) (recon (u_vec k) (s - t₀))) t₀ (a := 0) (b := τ)
    simp only [add_zero, add_sub_cancel_left] at hcomp
    exact h1.trans (congrArg (x_tilde t₀ + ·) hcomp.symm)
  have hγ_deriv : ∀ τ ∈ Ioo 0 h_k, HasDerivAt γ (f (γ τ) (recon (u_vec k) τ)) τ := by
    intro τ hτ
    have hfg_cont : ContinuousOn (fun r ↦ f (γ r) (recon (u_vec k) r)) (Icc 0 h_k) :=
      (hf.continuousOn_comp (hrecon (u_vec k)).continuousOn).comp
        (continuousOn_id.prodMk hγ_cont) fun r hr ↦ ⟨hr, mem_univ _⟩
    let g : ℝ → E := fun r ↦ f (γ (projIcc 0 h_k hh_nonneg r))
      (recon (u_vec k) (projIcc 0 h_k hh_nonneg r))
    have hg_cont : Continuous g := hfg_cont.comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hh_nonneg)))
      fun r ↦ (projIcc 0 h_k hh_nonneg r).2
    have hprim : HasDerivAt (fun r ↦ x_tilde t₀ + ∫ s in (0 : ℝ)..r, g s)
        (f (γ τ) (recon (u_vec k) τ)) τ := by
      simpa only [g, projIcc_of_mem hh_nonneg (Ioo_subset_Icc_self hτ)] using
        (hg_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_add (x_tilde t₀)
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with r hr
    rw [hγ_int r hr]
    refine congrArg (x_tilde t₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    have hs_mem : s ∈ Icc 0 h_k := uIcc_subset_Icc ⟨le_rfl, hh_nonneg⟩ hr hs
    simp only [g, projIcc_of_mem hh_nonneg hs_mem]
  have heq := ODE.eq_nonautFlow_of_hasDerivAt (F := fun τ x ↦ f x (recon (u_vec k) τ))
    (a := min 0 h_k) (b := max 0 h_k) (K := C₁) (t₀ := 0) ⟨min_le_left _ _, le_max_left _ _⟩
    (hf.continuousOn_comp (hrecon (u_vec k)).continuousOn)
    (fun τ _ x y ↦ hf.lip_state x y (recon (u_vec k) τ)) (by rwa [hmin, hmax]) hγ_init
    (by simpa [hmin, hmax] using hγ_deriv) ⟨min_le_right _ _, le_max_right _ _⟩
  rw [localSolutionOp_def, localFlow_def]; change x_tilde (P.nodes k.succ) = _
  rw [← ht_succ]; exact heq
/-- Existential phrasing of the functional-form lemma: there exists a map
`Φ : E → (Fin n_s → ℝ) → ℝ → E` depending only on `f` and `recon` such that
`x_tilde (t_{k+1}) = Φ (x_tilde t_k) (u_vec k) h_k` for all `k : Fin M`. -/
theorem exists_functional_form_of_integral {M n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    (hrecon : ∀ v, Continuous (recon v))
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x_tilde : ℝ → E)
    (hx_cont : ∀ k : Fin M, ContinuousOn x_tilde (Icc (P.nodes k.castSucc) (P.nodes k.succ)))
    (hx_int : ∀ k : Fin M, ∀ t ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      x_tilde t = x_tilde (P.nodes k.castSucc) +
        ∫ s in P.nodes k.castSucc..t, f (x_tilde s) (recon (u_vec k) (s - P.nodes k.castSucc))) :
    ∃ Φ : E → (Fin n_s → ℝ) → ℝ → E,
      ∀ k : Fin M, x_tilde (P.nodes k.succ) =
        Φ (x_tilde (P.nodes k.castSucc)) (u_vec k) (P.stepSize k) :=
  ⟨localSolutionOp f recon, fun k ↦
    lemma_functional_form hf hrecon P u_vec x_tilde hx_cont hx_int k⟩
/-- Exponential Lipschitz bound for `localSolutionOp` in the initial state:
`‖Φ(y₁, u_vec, h_step) - Φ(y₂, u_vec, h_step)‖ ≤ exp (C₁ * |h_step|) * ‖y₁ - y₂‖`. -/
theorem norm_localSolutionOp_sub_le {n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    {u_vec : Fin n_s → ℝ} {h_step : ℝ}
    (hrecon : ContinuousOn (recon u_vec) (Icc (min 0 h_step) (max 0 h_step))) (y₁ y₂ : E) :
    ‖localSolutionOp f recon y₁ u_vec h_step - localSolutionOp f recon y₂ u_vec h_step‖ ≤
      Real.exp (C₁ * |h_step|) * ‖y₁ - y₂‖ := by
  have hdist := ODE.dist_nonautFlow_self_le (F := fun τ x ↦ f x (recon u_vec τ))
    (a := min 0 h_step) (b := max 0 h_step) (K := C₁) (t₀ := 0) (t := h_step)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (hf.continuousOn_comp hrecon) (fun τ _ x y ↦ hf.lip_state x y (recon u_vec τ)) y₁ y₂
  rw [dist_eq_norm, dist_eq_norm, sub_zero, mul_comm] at hdist; exact hdist
/-- Exponential Lipschitz bound for `localSolutionOp` when `0 ≤ h_step`. -/
theorem norm_localSolutionOp_sub_le_of_nonneg {n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    {u_vec : Fin n_s → ℝ} {h_step : ℝ} (hh : 0 ≤ h_step)
    (hrecon : ContinuousOn (recon u_vec) (Icc 0 h_step)) (y₁ y₂ : E) :
    ‖localSolutionOp f recon y₁ u_vec h_step - localSolutionOp f recon y₂ u_vec h_step‖ ≤
      Real.exp (C₁ * h_step) * ‖y₁ - y₂‖ := by
  have h := norm_localSolutionOp_sub_le hf (h_step := h_step)
    (by simpa [min_eq_left hh, max_eq_right hh] using hrecon) y₁ y₂
  rwa [abs_of_nonneg hh] at h
/-- Joint continuity of `(y, u_vec) ↦ localSolutionOp f recon y u_vec h_step` on
`E × (Fin n_s → ℝ)` for fixed `h_step ≥ 0` when `recon` is jointly continuous. -/
theorem continuous_localSolutionOp_state_input {n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    (hrecon : Continuous (uncurry recon)) {h_step : ℝ} (hh : 0 ≤ h_step) :
    Continuous (fun p : E × (Fin n_s → ℝ) ↦ localSolutionOp f recon p.1 p.2 h_step) := by
  rw [continuous_iff_continuousAt]; intro ⟨y₀, u₀⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  have hmin : min 0 h_step = 0 := min_eq_left hh
  have hmax : max 0 h_step = h_step := max_eq_right hh
  have hexp_pos : 0 < Real.exp (C₁ * h_step) := Real.exp_pos _
  have hC1_pos : 0 < C₁ := hf.pos
  set η : ℝ := ε / (2 * Real.exp (C₁ * h_step))
  have hη : 0 < η := div_pos hε (by positivity)
  have hcomp : IsCompact ({u₀} ×ˢ Icc (0 : ℝ) h_step) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt (uncurry recon)
      (fun _ _ ↦ hrecon.continuousAt) (Metric.dist_mem_uniformity hη)
  set δ : ℝ := min δ₁ η
  refine ⟨δ, lt_min hδ₁_pos hη, fun ⟨y, u⟩ hdist ↦ ?_⟩
  have hy_lt : dist y y₀ < δ := by
    rw [Prod.dist_eq] at hdist; exact (le_max_left _ _).trans_lt hdist
  have hu_lt : dist u u₀ < δ := by
    rw [Prod.dist_eq] at hdist; exact (le_max_right _ _).trans_lt hdist
  have hrecon_cont (v : Fin n_s → ℝ) :
      ContinuousOn (recon v) (Icc (min 0 h_step) (max 0 h_step)) :=
    (hrecon.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hpert : ∀ τ ∈ Icc (min 0 h_step) (max 0 h_step), ∀ x,
      ‖f x (recon u τ) - f x (recon u₀ τ)‖ ≤ C₁ * η := by
    intro τ hτ x; rw [hmin, hmax] at hτ
    have hpair_lt : dist (u₀, τ) (u, τ) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
      exact hu_lt.trans_le (min_le_left _ _)
    have hlt : dist (recon u₀ τ) (recon u τ) < η := hδ₁ hpair_lt ⟨mem_singleton u₀, hτ⟩
    rw [dist_comm, dist_eq_norm] at hlt
    exact (hf.lip_input x (recon u τ) (recon u₀ τ)).trans
      (mul_le_mul_of_nonneg_left hlt.le hC1_pos.le)
  have hgr := ODE.dist_nonautFlow_le
    (F₁ := fun τ x ↦ f x (recon u τ)) (F₂ := fun τ x ↦ f x (recon u₀ τ))
    (a := min 0 h_step) (b := max 0 h_step) (K₁ := C₁) (K₂ := C₁) (ε := C₁ * η)
    (t₀ := 0) (t := h_step) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (hf.continuousOn_comp (hrecon_cont u)) (fun τ _ x z ↦ hf.lip_state x z (recon u τ))
    (hf.continuousOn_comp (hrecon_cont u₀)) (fun τ _ x z ↦ hf.lip_state x z (recon u₀ τ))
    hpert y y₀
  change dist (localSolutionOp f recon y u h_step) (localSolutionOp f recon y₀ u₀ h_step) < ε
  rw [localSolutionOp_def, localSolutionOp_def, localFlow_def, localFlow_def]
  rw [sub_zero, abs_of_nonneg hh, gronwallBound_of_K_ne_0 hC1_pos.ne'] at hgr
  have hgr_simp : dist y y₀ * Real.exp (C₁ * h_step) +
      C₁ * η / C₁ * (Real.exp (C₁ * h_step) - 1) < ε := by
    rw [mul_div_cancel_left₀ η hC1_pos.ne']
    have h1 : dist y y₀ * Real.exp (C₁ * h_step) < ε / 2 := by
      calc dist y y₀ * Real.exp (C₁ * h_step)
          < η * Real.exp (C₁ * h_step) :=
            mul_lt_mul_of_pos_right (hy_lt.trans_le (min_le_right _ _)) hexp_pos
        _ = ε / 2 := by simp only [η]; field_simp
    have h2 : η * (Real.exp (C₁ * h_step) - 1) ≤ ε / 2 := by
      calc η * (Real.exp (C₁ * h_step) - 1)
          ≤ η * Real.exp (C₁ * h_step) := mul_le_mul_of_nonneg_left (by linarith) hη.le
        _ = ε / 2 := by simp only [η]; field_simp
    linarith
  exact hgr.trans_lt hgr_simp
/-- Within-interval time derivative of `localFlow` on `[0, h_step]` for `0 ≤ h_step`. -/
theorem hasDerivWithinAt_localFlow {n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    {u_vec : Fin n_s → ℝ} {h_step : ℝ} (hh : 0 ≤ h_step)
    (hrecon : ContinuousOn (recon u_vec) (Icc 0 h_step)) (y₀ : E)
    {τ : ℝ} (hτ : τ ∈ Icc 0 h_step) :
    HasDerivWithinAt (localFlow f recon y₀ u_vec h_step)
      (f (localFlow f recon y₀ u_vec h_step τ) (recon u_vec τ)) (Icc 0 h_step) τ := by
  have hIcc : Icc (min 0 h_step) (max 0 h_step) = Icc 0 h_step := by
    rw [min_eq_left hh, max_eq_right hh]
  have hd := ODE.hasDerivWithinAt_nonautFlow (F := fun s x ↦ f x (recon u_vec s))
    (a := min 0 h_step) (b := max 0 h_step) (K := C₁) (t₀ := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩ (hf.continuousOn_comp (hIcc.symm ▸ hrecon))
    (fun s _ x y ↦ hf.lip_state x y (recon u_vec s)) y₀ (hIcc.symm ▸ hτ)
  rwa [hIcc] at hd
/-- Right time derivative of `localFlow` at `τ = 0` equals `f y₀ (recon u_vec 0)`. -/
theorem hasDerivWithinAt_localFlow_zero {n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    {u_vec : Fin n_s → ℝ} {h_step : ℝ} (hh : 0 ≤ h_step)
    (hrecon : ContinuousOn (recon u_vec) (Icc 0 h_step)) (y₀ : E) :
    HasDerivWithinAt (localFlow f recon y₀ u_vec h_step)
      (f y₀ (recon u_vec 0)) (Icc 0 h_step) 0 := by
  simpa [localFlow_zero] using hasDerivWithinAt_localFlow hf hh hrecon y₀ ⟨le_rfl, hh⟩
/-- Left time derivative of `localFlow` at `τ = h_step` equals
`f (localSolutionOp f recon y₀ u_vec h_step) (recon u_vec h_step)`. -/
theorem hasDerivWithinAt_localFlow_step {n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    {u_vec : Fin n_s → ℝ} {h_step : ℝ} (hh : 0 ≤ h_step)
    (hrecon : ContinuousOn (recon u_vec) (Icc 0 h_step)) (y₀ : E) :
    HasDerivWithinAt (localFlow f recon y₀ u_vec h_step)
      (f (localSolutionOp f recon y₀ u_vec h_step) (recon u_vec h_step))
      (Icc 0 h_step) h_step :=
  hasDerivWithinAt_localFlow hf hh hrecon y₀ ⟨hh, le_rfl⟩
end LocalSolutionOpProps

/-! ### 4. DeepONet Architecture, Two-Layer Network, Training Loss, and Prediction Schemes -/
section DeepONetArchitecture
/-- Abstract Deep Operator Network (DeepONet) with state dimension `d`, `n_s` local input sensors,
and latent feature width `q` per output coordinate. -/
@[ext] structure DeepONet (d n_s q : ℕ) where
  /-- Branch feature map `(x, u_vec, rel_sensors) ↦ β ∈ ℝ^{d × q}`. -/
  branch : EuclideanSpace ℝ (Fin d) → (Fin n_s → ℝ) → (Fin n_s → ℝ) → (Fin d → Fin q → ℝ)
  /-- Trunk feature map `h ↦ τ ∈ ℝ^{d × q}`. -/
  trunk : ℝ → (Fin d → Fin q → ℝ)
namespace DeepONet
/-- DeepONet forward pass computing each coordinate `i` via the inner product
`ℱ_θ^{(i)}(x, u_vec, rel_sensors)(h) = ∑ k : Fin q, β i k * τ i k`. -/
@[expose] def eval {d n_s q : ℕ} (net : DeepONet d n_s q)
    (x : EuclideanSpace ℝ (Fin d)) (u_vec relSensors : Fin n_s → ℝ) (h : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ ∑ k : Fin q, net.branch x u_vec relSensors i k * net.trunk h i k
lemma eval_def {d n_s q : ℕ} (net : DeepONet d n_s q)
    (x : EuclideanSpace ℝ (Fin d)) (u_vec relSensors : Fin n_s → ℝ) (h : ℝ) :
    net.eval x u_vec relSensors h = WithLp.toLp 2 fun i : Fin d ↦
      ∑ k : Fin q, net.branch x u_vec relSensors i k * net.trunk h i k := rfl
@[simp, grind =] lemma eval_apply {d n_s q : ℕ} (net : DeepONet d n_s q)
    (x : EuclideanSpace ℝ (Fin d)) (u_vec relSensors : Fin n_s → ℝ) (h : ℝ) (i : Fin d) :
    net.eval x u_vec relSensors h i =
      ∑ k : Fin q, net.branch x u_vec relSensors i k * net.trunk h i k := rfl
end DeepONet
/-- Concatenate state `x ∈ ℝ^d` and input vector `u ∈ ℝ^{n_s}` into `Fin (d + n_s) → ℝ`. -/
@[expose] def concatStateInput {d n_s : ℕ} (x : EuclideanSpace ℝ (Fin d)) (u : Fin n_s → ℝ) :
    Fin (d + n_s) → ℝ := Fin.append x.ofLp u
lemma concatStateInput_def {d n_s : ℕ} (x : EuclideanSpace ℝ (Fin d)) (u : Fin n_s → ℝ) :
    concatStateInput x u = Fin.append x.ofLp u := rfl
/-- Continuity of `concatStateInput` in `(x, u)`. -/
theorem continuous_concatStateInput {d n_s : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ) ↦ concatStateInput p.1 p.2) := by
  refine continuous_pi fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [concatStateInput, Fin.append_left]
    exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  · simp only [concatStateInput, Fin.append_right]
    exact (continuous_apply j).comp continuous_snd
/-- Concatenate state `x ∈ ℝ^d`, local sensor values `u_vec ∈ ℝ^{n_s}`, and relative sensor
locations `relSensors ∈ ℝ^{n_s}` into a branch input vector in `Fin (d + 2 * n_s) → ℝ`. -/
@[expose] def concatBranchInput {d n_s : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (u_vec relSensors : Fin n_s → ℝ) : Fin (d + 2 * n_s) → ℝ :=
  NeuralNetwork.castVec (by omega : d + 2 * n_s = (d + n_s) + n_s)
    (Fin.append (concatStateInput x u_vec) relSensors)
/-- Concrete feedforward DeepONet built from two `NeuralNetwork.ANN` networks: a branch network
mapping `ℝ^{d + 2 n_s} → ℝ^{d q}` and a trunk network mapping `ℝ^1 → ℝ^{d q}`, with scalar
activation `act : ℝ → ℝ`. -/
structure FeedforwardDeepONet (d n_s q : ℕ) where
  /-- Branch feedforward neural network. -/
  branchNet : NeuralNetwork.ANN
  /-- Trunk feedforward neural network. -/
  trunkNet : NeuralNetwork.ANN
  /-- Branch input dimension equals `d + 2 * n_s`. -/
  branch_in : branchNet.inDim = d + 2 * n_s
  /-- Branch output dimension equals `d * q`. -/
  branch_out : branchNet.outDim = d * q
  /-- Trunk input dimension equals `1`. -/
  trunk_in : trunkNet.inDim = 1
  /-- Trunk output dimension equals `d * q`. -/
  trunk_out : trunkNet.outDim = d * q
  /-- Shared scalar activation function. -/
  act : ℝ → ℝ
namespace FeedforwardDeepONet
/-- Convert a `FeedforwardDeepONet` into its abstract `DeepONet` representation by reshaping
the `d * q` branch and trunk outputs via `finProdFinEquiv`. -/
@[expose] def toDeepONet {d n_s q : ℕ} (net : FeedforwardDeepONet d n_s q) : DeepONet d n_s q where
  branch x u_vec relSensors i k :=
    net.branchNet.realizeAt net.act net.branch_in net.branch_out
      (concatBranchInput x u_vec relSensors) (finProdFinEquiv (i, k))
  trunk h i k :=
    net.trunkNet.realizeAt net.act net.trunk_in net.trunk_out
      (fun _ : Fin 1 ↦ h) (finProdFinEquiv (i, k))
/-- Forward pass of a `FeedforwardDeepONet`. -/
@[expose] def eval {d n_s q : ℕ} (net : FeedforwardDeepONet d n_s q)
    (x : EuclideanSpace ℝ (Fin d)) (u_vec relSensors : Fin n_s → ℝ) (h : ℝ) :
    EuclideanSpace ℝ (Fin d) := net.toDeepONet.eval x u_vec relSensors h
lemma eval_def {d n_s q : ℕ} (net : FeedforwardDeepONet d n_s q)
    (x : EuclideanSpace ℝ (Fin d)) (u_vec relSensors : Fin n_s → ℝ) (h : ℝ) :
    net.eval x u_vec relSensors h = net.toDeepONet.eval x u_vec relSensors h := rfl
/-- Smoothness of `h ↦ net.eval x u_vec relSensors h` of regularity order `m` whenever the
activation `net.act` is `ContDiff ℝ m`. -/
theorem contDiff_eval_stepSize {d n_s q : ℕ} (net : FeedforwardDeepONet d n_s q)
    {m : WithTop ℕ∞} (hact : ContDiff ℝ m net.act)
    (x : EuclideanSpace ℝ (Fin d)) (u_vec relSensors : Fin n_s → ℝ) :
    ContDiff ℝ m (fun h : ℝ ↦ net.eval x u_vec relSensors h) := by
  have htrunk : ContDiff ℝ m
      (fun h : ℝ ↦ net.trunkNet.realizeAt net.act net.trunk_in net.trunk_out
        (fun _ : Fin 1 ↦ h)) :=
    (net.trunkNet.contDiff_realizeAt hact net.trunk_in net.trunk_out).comp
      (contDiff_pi.mpr fun _ ↦ contDiff_id)
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_)
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin (d * q) ↦ ℝ) (finProdFinEquiv (i, k))).comp htrunk)
end FeedforwardDeepONet
/-- Two-layer neural network `y, u ↦ W₂ *ᵥ σ(W₁ *ᵥ [y, u] + b₁) + b₂` with state dimension `d`,
input dimension `n_s`, and hidden width `K`. -/
@[ext] structure TwoLayerNet (d n_s K : ℕ) where
  /-- First-layer weight matrix `W₁ ∈ ℝ^{K × (d + n_s)}`. -/
  W₁ : Matrix (Fin K) (Fin (d + n_s)) ℝ
  /-- First-layer bias vector `b₁ ∈ ℝ^K`. -/
  b₁ : Fin K → ℝ
  /-- Second-layer weight matrix `W₂ ∈ ℝ^{d × K}`. -/
  W₂ : Matrix (Fin d) (Fin K) ℝ
  /-- Second-layer bias vector `b₂ ∈ ℝ^d`. -/
  b₂ : Fin d → ℝ
namespace TwoLayerNet
/-- Evaluation of a two-layer network with scalar activation `σ`:
`W₂ *ᵥ (multidimAct σ (W₁ *ᵥ [y, u] + b₁)) + b₂`. -/
@[expose] def eval {d n_s K : ℕ} (σ : ℝ → ℝ) (net : TwoLayerNet d n_s K)
    (y : EuclideanSpace ℝ (Fin d)) (u : Fin n_s → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (net.W₂.mulVec
    (NeuralNetwork.multidimAct σ (net.W₁.mulVec (concatStateInput y u) + net.b₁)) + net.b₂)
lemma eval_def {d n_s K : ℕ} (σ : ℝ → ℝ) (net : TwoLayerNet d n_s K)
    (y : EuclideanSpace ℝ (Fin d)) (u : Fin n_s → ℝ) :
    net.eval σ y u = WithLp.toLp 2 (net.W₂.mulVec
      (NeuralNetwork.multidimAct σ (net.W₁.mulVec (concatStateInput y u) + net.b₁)) +
      net.b₂) := rfl
/-- Embed a `TwoLayerNet d n_s K` as a canonical depth-2 `NeuralNetwork.ANN`. -/
@[expose] def toANN {d n_s K : ℕ} (net : TwoLayerNet d n_s K) : NeuralNetwork.ANN :=
  ⟨d + n_s, d,
    NeuralNetwork.ANNChain.cons ⟨net.W₁, net.b₁⟩ (NeuralNetwork.ANNChain.single ⟨net.W₂, net.b₂⟩)⟩
@[simp, grind =] lemma toANN_inDim {d n_s K : ℕ} (net : TwoLayerNet d n_s K) :
    net.toANN.inDim = d + n_s := rfl
@[simp, grind =] lemma toANN_outDim {d n_s K : ℕ} (net : TwoLayerNet d n_s K) :
    net.toANN.outDim = d := rfl
@[simp, grind =] lemma toANN_length {d n_s K : ℕ} (net : TwoLayerNet d n_s K) :
    net.toANN.length = 2 := rfl
/-- Evaluation of `TwoLayerNet` agrees identically with the realization of `net.toANN`. -/
theorem eval_eq_toANN_realize {d n_s K : ℕ} (σ : ℝ → ℝ) (net : TwoLayerNet d n_s K)
    (y : EuclideanSpace ℝ (Fin d)) (u : Fin n_s → ℝ) :
    net.eval σ y u = WithLp.toLp 2 (net.toANN.realize σ (concatStateInput y u)) := rfl
/-- Joint continuity of `(y, u) ↦ net.eval σ y u` whenever `σ` is continuous. -/
theorem continuous_eval {d n_s K : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (net : TwoLayerNet d n_s K) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ) ↦ net.eval σ p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ) ↦ net.eval σ p.1 p.2) =
      (fun v ↦ WithLp.toLp 2 (net.toANN.realize σ v)) ∘
        (fun p ↦ concatStateInput p.1 p.2) := rfl
  rw [heq]
  exact ((PiLp.continuous_toLp 2 _).comp (net.toANN.continuous_realize hσ)).comp
    continuous_concatStateInput
end TwoLayerNet
/-- Empirical mean-squared training loss
`ℒ(θ; 𝒟) = (1 / N) * ∑ i : Fin N, ‖x_next i - F_net (x_curr i) (u_curr i) (h_curr i)‖ ^ 2`.
When `N = 0`, real division totalizes this loss to `0`. -/
@[expose] noncomputable def deeponetTrainingLoss {E : Type*} [SeminormedAddCommGroup E] {n_s N : ℕ}
    (F_net : E → (Fin n_s → ℝ) → ℝ → E)
    (x_curr x_next : Fin N → E) (u_curr : Fin N → Fin n_s → ℝ) (h_curr : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ‖x_next i - F_net (x_curr i) (u_curr i) (h_curr i)‖ ^ 2) / (N : ℝ)
lemma deeponetTrainingLoss_def {E : Type*} [SeminormedAddCommGroup E] {n_s N : ℕ}
    (F_net : E → (Fin n_s → ℝ) → ℝ → E)
    (x_curr x_next : Fin N → E) (u_curr : Fin N → Fin n_s → ℝ) (h_curr : Fin N → ℝ) :
    deeponetTrainingLoss F_net x_curr x_next u_curr h_curr =
      (∑ i : Fin N, ‖x_next i - F_net (x_curr i) (u_curr i) (h_curr i)‖ ^ 2) / (N : ℝ) := rfl
/-- The empirical DeepONet training loss is always nonnegative. -/
theorem deeponetTrainingLoss_nonneg {E : Type*} [SeminormedAddCommGroup E] {n_s N : ℕ}
    (F_net : E → (Fin n_s → ℝ) → ℝ → E)
    (x_curr x_next : Fin N → E) (u_curr : Fin N → Fin n_s → ℝ) (h_curr : Fin N → ℝ) :
    0 ≤ deeponetTrainingLoss F_net x_curr x_next u_curr h_curr :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
/-- On a nonempty dataset (`0 < N`) in a normed space `E`, the empirical DeepONet training loss
vanishes if and only if `F_net` interpolates every training sample exactly. -/
theorem deeponetTrainingLoss_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {n_s N : ℕ}
    (hN : 0 < N) (F_net : E → (Fin n_s → ℝ) → ℝ → E)
    (x_curr x_next : Fin N → E) (u_curr : Fin N → Fin n_s → ℝ) (h_curr : Fin N → ℝ) :
    deeponetTrainingLoss F_net x_curr x_next u_curr h_curr = 0 ↔
      ∀ i : Fin N, F_net (x_curr i) (u_curr i) (h_curr i) = x_next i := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [deeponetTrainingLoss_def, div_eq_zero_iff, or_iff_left hN',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-! ### 5. Recursive DeepONet and Data-Driven RK-2 Rollouts -/
section Algorithms
/-- Recursive DeepONet prediction scheme: starting from `x_check 0 = x₀`, updates
`x_check (k + 1) = F_net (x_check k) (u_vec k) (P.stepSize k)`. -/
@[expose] def deeponetRollout {E : Type*} {M n_s : ℕ} (F_net : E → (Fin n_s → ℝ) → ℝ → E)
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) : Fin (M + 1) → E :=
  Fin.induction x₀ (fun k x_k ↦ F_net x_k (u_vec k) (P.stepSize k))
@[simp, grind =] lemma deeponetRollout_zero {E : Type*} {M n_s : ℕ}
    (F_net : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M)
    (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) : deeponetRollout F_net P u_vec x₀ 0 = x₀ := rfl
@[simp, grind =] lemma deeponetRollout_succ {E : Type*} {M n_s : ℕ}
    (F_net : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M)
    (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) (k : Fin M) :
    deeponetRollout F_net P u_vec x₀ k.succ =
      F_net (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k) (P.stepSize k) := by
  simp [deeponetRollout]
/-- General slope-based RK-2 (improved Euler) DeepONet rollout: given stage-1 and stage-2 slope
estimators `k₁` and `k₂`, starting from `x_hat 0 = x₀`, updates
`x_hat (k + 1) = x_hat k + (h_k / 2) • (k₁ (x_hat k) (u_vec k) h_k + k₂ (x_hat k) (u_vec k) h_k)`.
-/
@[expose] noncomputable def rk2DeepONetRollout {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M n_s : ℕ} (k₁ k₂ : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M)
    (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) : Fin (M + 1) → E :=
  Fin.induction x₀ fun k x_k ↦
    x_k + (P.stepSize k / 2) • (k₁ x_k (u_vec k) (P.stepSize k) + k₂ x_k (u_vec k) (P.stepSize k))
@[simp, grind =] lemma rk2DeepONetRollout_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M n_s : ℕ} (k₁ k₂ : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M)
    (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) : rk2DeepONetRollout k₁ k₂ P u_vec x₀ 0 = x₀ := rfl
@[simp, grind =] lemma rk2DeepONetRollout_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M n_s : ℕ} (k₁ k₂ : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M)
    (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) (k : Fin M) :
    rk2DeepONetRollout k₁ k₂ P u_vec x₀ k.succ =
      rk2DeepONetRollout k₁ k₂ P u_vec x₀ k.castSucc + (P.stepSize k / 2) •
        (k₁ (rk2DeepONetRollout k₁ k₂ P u_vec x₀ k.castSucc) (u_vec k) (P.stepSize k) +
          k₂ (rk2DeepONetRollout k₁ k₂ P u_vec x₀ k.castSucc) (u_vec k) (P.stepSize k)) := by
  simp [rk2DeepONetRollout]
/-- Automatic-differentiation RK-2 rollout with
`k₁(x, u, h) = deriv (F_net x u) 0` and `k₂(x, u, h) = deriv (F_net x u) h`. -/
@[expose] noncomputable def rk2AutoDiffRollout {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M n_s : ℕ} (F_net : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M)
    (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) : Fin (M + 1) → E :=
  rk2DeepONetRollout (fun x u _ ↦ deriv (F_net x u) 0) (fun x u h ↦ deriv (F_net x u) h) P u_vec x₀
@[simp, grind =] lemma rk2AutoDiffRollout_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M n_s : ℕ} (F_net : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M)
    (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) : rk2AutoDiffRollout F_net P u_vec x₀ 0 = x₀ := rfl
@[simp, grind =] lemma rk2AutoDiffRollout_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M n_s : ℕ} (F_net : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M)
    (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) (k : Fin M) :
    rk2AutoDiffRollout F_net P u_vec x₀ k.succ =
      rk2AutoDiffRollout F_net P u_vec x₀ k.castSucc + (P.stepSize k / 2) •
        (deriv (F_net (rk2AutoDiffRollout F_net P u_vec x₀ k.castSucc) (u_vec k)) 0 +
          deriv (F_net (rk2AutoDiffRollout F_net P u_vec x₀ k.castSucc) (u_vec k))
            (P.stepSize k)) := by
  simp [rk2AutoDiffRollout]
/-- Field-slope RK-2 DeepONet rollout over a local input reconstruction `recon`: at step `k`,
`k₁ = f (x_hat k) (recon (u_vec k) 0)`, `x_bar = F_net (x_hat k) (u_vec k) h_k`,
`k₂ = f x_bar (recon (u_vec k) h_k)`, and `x_hat (k + 1) = x_hat k + (h_k / 2) • (k₁ + k₂)`. -/
@[expose] noncomputable def rk2DeepONetRolloutFromField {E U : Type*} [AddCommGroup E]
    [Module ℝ E] {M n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (F_net : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M)
    (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) : Fin (M + 1) → E :=
  Fin.induction x₀ fun k x_k ↦
    x_k + (P.stepSize k / 2) •
      (f x_k (recon (u_vec k) 0) +
        f (F_net x_k (u_vec k) (P.stepSize k)) (recon (u_vec k) (P.stepSize k)))
@[simp, grind =] lemma rk2DeepONetRolloutFromField_zero {E U : Type*} [AddCommGroup E]
    [Module ℝ E] {M n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (F_net : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ)
    (x₀ : E) : rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ 0 = x₀ := rfl
@[simp, grind =] lemma rk2DeepONetRolloutFromField_succ {E U : Type*} [AddCommGroup E]
    [Module ℝ E] {M n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (F_net : E → (Fin n_s → ℝ) → ℝ → E) (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ)
    (x₀ : E) (k : Fin M) :
    rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.succ =
      rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc +
        (P.stepSize k / 2) •
          (f (rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc)
              (recon (u_vec k) 0) +
            f (F_net (rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc)
              (u_vec k) (P.stepSize k)) (recon (u_vec k) (P.stepSize k))) := by
  simp [rk2DeepONetRolloutFromField]
end Algorithms
end DeepONetArchitecture

/-! ### 6. Discrete Linear Recurrences and Geometric Series Bounds -/
section DiscreteRecurrence
/-- Finite geometric sum `geomCoeff r n = ∑ j ∈ Finset.range n, r ^ j`. -/
@[expose] def geomCoeff (r : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, r ^ j
lemma geomCoeff_def (r : ℝ) (n : ℕ) : geomCoeff r n = ∑ j ∈ Finset.range n, r ^ j := rfl
@[simp, grind =] lemma geomCoeff_zero (r : ℝ) : geomCoeff r 0 = 0 := by simp [geomCoeff_def]
@[simp, grind =] lemma geomCoeff_succ (r : ℝ) (n : ℕ) :
    geomCoeff r (n + 1) = geomCoeff r n + r ^ n := by simp [geomCoeff_def, Finset.sum_range_succ]
lemma geomCoeff_succ_eq_mul_add_one (r : ℝ) (n : ℕ) :
    geomCoeff r (n + 1) = r * geomCoeff r n + 1 := by
  rw [geomCoeff_def, geomCoeff_def, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' r j
/-- `geomCoeff r n` is nonnegative whenever `0 ≤ r`. -/
theorem geomCoeff_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ geomCoeff r n :=
  Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr _
/-- Closed form `geomCoeff r n = (1 - r ^ n) / (1 - r)` whenever `r ≠ 1`. -/
theorem geomCoeff_eq_one_sub_div {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    geomCoeff r n = (1 - r ^ n) / (1 - r) := by
  rw [geomCoeff_def, eq_div_iff (sub_ne_zero.mpr hr.symm)]
  simpa [mul_comm] using geom_sum_mul_neg r n
/-- At `r = 1`, `geomCoeff 1 n = n`. -/
@[simp, grind =] theorem geomCoeff_one (n : ℕ) : geomCoeff 1 n = (n : ℝ) := by simp [geomCoeff_def]
/-- Monotonicity of `geomCoeff` in `r ≥ 0`. -/
theorem geomCoeff_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) (n : ℕ) :
    geomCoeff r₁ n ≤ geomCoeff r₂ n := Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ hr₁ h _
/-- Discrete linear Grönwall recurrence bound: if `e 0 = 0`, `0 ≤ a`, and
`e k.succ ≤ a * e k.castSucc + b` for all `k : Fin M`, then `e i ≤ geomCoeff a i.val * b`
for all `i : Fin (M + 1)`. -/
theorem linear_recurrence_le {M : ℕ} {e : Fin (M + 1) → ℝ} {a b : ℝ}
    (he0 : e 0 = 0) (ha : 0 ≤ a)
    (hstep : ∀ k : Fin M, e k.succ ≤ a * e k.castSucc + b) (i : Fin (M + 1)) :
    e i ≤ geomCoeff a i.val * b := by
  refine Fin.induction ?_ ?_ i
  · simp [he0]
  · intro k ih
    calc e k.succ ≤ a * e k.castSucc + b := hstep k
      _ ≤ a * (geomCoeff a k.castSucc.val * b) + b :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih ha) b
      _ = (a * geomCoeff a k.val + 1) * b := by rw [Fin.val_castSucc]; ring
      _ = geomCoeff a k.succ.val * b := by rw [Fin.val_succ, geomCoeff_succ_eq_mul_add_one]
/-- Closed-form discrete linear recurrence bound when `a ≠ 1`:
`e i ≤ (1 - a ^ i.val) / (1 - a) * b`. -/
theorem linear_recurrence_le_div {M : ℕ} {e : Fin (M + 1) → ℝ} {a b : ℝ}
    (he0 : e 0 = 0) (ha : 0 ≤ a) (ha1 : a ≠ 1)
    (hstep : ∀ k : Fin M, e k.succ ≤ a * e k.castSucc + b) (i : Fin (M + 1)) :
    e i ≤ (1 - a ^ i.val) / (1 - a) * b := by
  simpa only [geomCoeff_eq_one_sub_div ha1] using linear_recurrence_le he0 ha hstep i
end DiscreteRecurrence

/-! ### 7. Non-Vacuity Witnesses -/
section Witnesses
/-- Concrete damped linear control field on `ℝ²` with scalar control `u ∈ ℝ`:
`f(x, u) = -x + (u, 0)`. -/
@[expose] def dampedControlField (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  -x + WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then u else 0)
lemma dampedControlField_def (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    dampedControlField x u = -x + WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then u else 0) := rfl
/-- Zero-input simplification `dampedControlField x 0 = -x`. -/
@[simp, grind =] theorem dampedControlField_zero_input (x : EuclideanSpace ℝ (Fin 2)) :
    dampedControlField x 0 = -x := by
  rw [dampedControlField_def]
  have hz : (WithLp.toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ)) : EuclideanSpace ℝ (Fin 2)) = 0 := rfl
  convert add_zero (-x) using 2
  ext i
  fin_cases i <;> simp
/-- The concrete damped linear control field on `ℝ²` satisfies `IsLipschitzControlField` with
Lipschitz constant `C₁ = 1`. -/
theorem isLipschitzControlField_dampedControlField :
    IsLipschitzControlField dampedControlField 1 where
  pos := zero_lt_one
  lip_state x₁ x₂ u := by
    have hsub : dampedControlField x₁ u - dampedControlField x₂ u = -(x₁ - x₂) := by
      simp only [dampedControlField]; abel
    rw [hsub, norm_neg, one_mul]
  lip_input x u₁ u₂ := by
    have hsub : dampedControlField x u₁ - dampedControlField x u₂ =
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then u₁ - u₂ else 0) := by
      ext i; fin_cases i <;> simp [dampedControlField]
    rw [hsub, one_mul, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
/-- Concrete `Real.tanh`-activated `FeedforwardDeepONet` for `d = 2`, `n_s = 1`, `q = 2`. -/
noncomputable def sampleFeedforwardDeepONet : FeedforwardDeepONet 2 1 2 where
  branchNet := NeuralNetwork.ANN.single ⟨0, 0⟩
  trunkNet := NeuralNetwork.ANN.single ⟨0, 0⟩
  branch_in := rfl; branch_out := rfl; trunk_in := rfl; trunk_out := rfl; act := Real.tanh
/-- Non-vacuity smoothness witness: `sampleFeedforwardDeepONet` is `C^∞`-smooth in the step size. -/
theorem contDiff_sampleFeedforwardDeepONet
    (x : EuclideanSpace ℝ (Fin 2)) (u_vec relSensors : Fin 1 → ℝ) :
    ContDiff ℝ ⊤ (fun h : ℝ ↦ sampleFeedforwardDeepONet.eval x u_vec relSensors h) :=
  sampleFeedforwardDeepONet.contDiff_eval_stepSize NeuralNetwork.contDiff_tanh x u_vec relSensors
/-- Concrete two-layer neural network witness for `d = 2`, `n_s = 1`, `K = 3`. -/
def sampleTwoLayerNet : TwoLayerNet 2 1 3 where W₁ := 0; b₁ := 0; W₂ := 0; b₂ := 0
/-- Non-vacuity continuity witness for `sampleTwoLayerNet` with `Real.tanh` activation. -/
theorem continuous_sampleTwoLayerNet :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) ↦
      sampleTwoLayerNet.eval Real.tanh p.1 p.2) :=
  sampleTwoLayerNet.continuous_eval (NeuralNetwork.contDiff_tanh (k := ⊤)).continuous
end Witnesses

end Papers.arxiv_2206_06536
