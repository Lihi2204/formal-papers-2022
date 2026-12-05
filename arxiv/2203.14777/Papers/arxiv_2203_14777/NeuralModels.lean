module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Amato, Giosue' Lo Bosco, Raffaele
   Giancarlo, "On the Suitability of Neural Networks as Building Blocks for The Design of
   Efficient Learned Indexes", arXiv:2203.14777, https://arxiv.org/abs/2203.14777. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Basic

/-!
# Feed-Forward ReLU Neural Network Atomic Models (Sections 3.2 and 4.2)

This module formalizes the Feed-Forward Neural Network (**NN**) architectures, ReLU perceptrons,
64-bit binary key representation, and monotone descent stopping criterion from Sections 3.2
(`sec:FNN`) and 4.2 (`sec:methods`) of Amato, Lo Bosco, and Giancarlo (`arXiv:2203.14777`),
reusing `TauCeti.Geometry.Neuromanifold.MLP.Basic` and `TauCeti.Geometry.Neuromanifold.Activation`,
proved unconditionally under standard Lean axioms.

## Main definitions

* `relu` and `reluPerceptron`: scalar ReLU activation `max 0 t` and ReLU perceptron
  (`main.tex:247`).
* `reluMLPSpec`: fully connected feed-forward ReLU neural network built on
  `TauCeti.Neuromanifold.MLPSpec` (`main.tex:245-251`).
* `nn0Spec`, `nn1Spec`, `nn2Spec`: the three 64-bit-input architectures **NN0** (0 hidden layers),
  **NN1** (1 hidden layer of 256 ReLU units), and **NN2** (2 hidden layers of 256 ReLU units each)
  (`main.tex:345`).
* `parameterCount`: total weight and bias parameter count of an `MLPSpec`.
* `bitRepr64`: 64-bit binary vector encoding `x⃗ ∈ {0, 1}^{64}` of a 64-bit integer key
  (`main.tex:268`).

## Main results

* `relu_lipschitz` and `continuous_realize_of_continuous_activation`: 1-Lipschitz regularity of
  ReLU and continuity of every feed-forward ReLU neural network.
* `parameterCount_nn0`, `parameterCount_nn1`, `parameterCount_nn2`: exact parameter counts
  (`65`, `16897`, `82689`) for **NN0**, **NN1**, and **NN2**.
* `bitRepr64_reconstruct` and `bitRepr64_injective`: exact binary reconstruction and injectivity
  of the 64-bit key representation.
* `nn0_represents_linearModel` and `nn1_represents_linearModel`: every scalar linear CDF model
  `a x + b` on 64-bit keys is exactly realizable by **NN0** and by **NN1**.
* `exists_stop_of_antitone_nonneg`: finite-step termination bound `k ≤ ⌊E(0) / δ⌋` for the
  paper's monotone error-descent stopping criterion `|E(k) - E(k + 1)| ≤ δ` (`main.tex:240-241`).
-/

public section

namespace Papers.arxiv_2203_14777

open Matrix TauCeti.Neuromanifold
open scoped BigOperators

/-- Rectified linear unit (`relu`) activation `t ↦ max 0 t` (`main.tex:247`). -/
def relu (t : ℝ) : ℝ :=
  max 0 t

/-- Coordinatewise agreement between `relu` and `TauCeti.Neuromanifold.reluActivation`. -/
theorem relu_eq_reluActivation {ι : Type*} (x : ι → ℝ) (i : ι) :
    relu (x i) = reluActivation () x i := by
  rw [relu, reluActivation_apply]

/-- Standard ReLU perceptron `x ↦ relu (w ⬝ᵥ x + b)` (`main.tex:247`). -/
def reluPerceptron {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (x : Fin d → ℝ) : ℝ :=
  relu (w ⬝ᵥ x + b)

/-- `relu` is 1-Lipschitz. -/
theorem relu_lipschitz : LipschitzWith 1 relu := by
  intro x y
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, relu]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_le]
  have h1 : x - y ≤ |x - y| := le_abs_self (x - y)
  have h2 : -(x - y) ≤ |x - y| := neg_le_abs (x - y)
  cases le_total 0 x with
  | inl hx =>
    cases le_total 0 y with
    | inl hy => rw [max_eq_right hx, max_eq_right hy]; exact ⟨by linarith, by linarith⟩
    | inr hy => rw [max_eq_right hx, max_eq_left hy]; exact ⟨by linarith, by linarith⟩
  | inr hx =>
    cases le_total 0 y with
    | inl hy => rw [max_eq_left hx, max_eq_right hy]; exact ⟨by linarith, by linarith⟩
    | inr hy => rw [max_eq_left hx, max_eq_left hy]; exact ⟨by linarith, by linarith⟩

/-- `relu` is continuous. -/
@[fun_prop]
theorem continuous_relu : Continuous relu :=
  relu_lipschitz.continuous

/-- Layer width schedule `[dIn, n_{h₁}, ..., n_{h_H}, dOut]` for a feed-forward network with
input width `dIn`, hidden layer widths `hidden`, and output width `dOut` (`main.tex:248-250`). -/
@[expose] def layerWidths (dIn : ℕ) (hidden : List ℕ) (dOut : ℕ) : Fin (hidden.length + 2) → ℕ :=
  fun i ↦
    if i.1 = 0 then dIn
    else if h : i.1 - 1 < hidden.length then hidden[i.1 - 1]
    else dOut

/-- Fully connected feed-forward ReLU neural network architecture built on
`TauCeti.Neuromanifold.MLPSpec` (`main.tex:245-251`). -/
@[expose] def reluMLPSpec (dIn : ℕ) (hidden : List ℕ) (dOut : ℕ) :
    MLPSpec ℝ (hidden.length + 1) where
  width := layerWidths dIn hidden dOut
  activation := fun _ ↦ relu

/-- Architecture **NN0**: 64-bit input, 0 hidden layers, scalar output (`main.tex:268, 345`). -/
@[expose] def nn0Spec : MLPSpec ℝ 1 :=
  reluMLPSpec 64 [] 1

/-- Architecture **NN1**: 64-bit input, 1 hidden layer of 256 ReLU units, scalar output
(`main.tex:268, 345`). -/
@[expose] def nn1Spec : MLPSpec ℝ 2 :=
  reluMLPSpec 64 [256] 1

/-- Architecture **NN2**: 64-bit input, 2 hidden layers of 256 ReLU units each, scalar output
(`main.tex:268, 345`). -/
@[expose] def nn2Spec : MLPSpec ℝ 3 :=
  reluMLPSpec 64 [256, 256] 1

/-- Total number of scalar weight and bias parameters in a fully connected `MLPSpec`. -/
def parameterCount {L : ℕ} (A : MLPSpec ℝ L) : ℕ :=
  ∑ i : Fin L, (A.width i.succ * A.width i.castSucc + A.width i.succ)

/-- Exact parameter count of **NN0**: `1 × 64 + 1 = 65`. -/
theorem parameterCount_nn0 : parameterCount nn0Spec = 65 := by
  decide

/-- Exact parameter count of **NN1**: `(256 × 64 + 256) + (1 × 256 + 1) = 16897`. -/
theorem parameterCount_nn1 : parameterCount nn1Spec = 16897 := by
  decide

/-- Exact parameter count of **NN2**: `(256 × 64 + 256) + (256 × 256 + 256) + (1 × 256 + 1) =
82689`. -/
theorem parameterCount_nn2 : parameterCount nn2Spec = 82689 := by
  decide

/-- Strict parameter-count hierarchy across the paper's three neural architectures
(`NN0 < NN1 < NN2`). -/
theorem parameterCount_nn_hierarchy :
    parameterCount nn0Spec < parameterCount nn1Spec ∧
      parameterCount nn1Spec < parameterCount nn2Spec := by
  rw [parameterCount_nn0, parameterCount_nn1, parameterCount_nn2]
  omega

/-- Every prefix evaluation of an `MLPSpec ℝ L` with continuous activations is continuous. -/
theorem continuous_evalPrefix_of_continuous_activation {L : ℕ} (A : MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j)) (θ : A.Parameters) :
    ∀ i : Fin (L + 1), Continuous (fun x ↦ A.evalPrefix θ x i) := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (L + 1)) = 0 := rfl
    rw [h0]
    have hid : (fun x ↦ A.evalPrefix θ x 0) = id := funext (MLPSpec.evalPrefix_zero A θ)
    rw [hid]
    exact continuous_id
  | succ k ih =>
    have hkL : k < L := Nat.lt_of_succ_lt_succ hk
    have hsucc : (⟨k + 1, hk⟩ : Fin (L + 1)) = (⟨k, hkL⟩ : Fin L).succ := rfl
    rw [hsucc]
    have hprev : Continuous (fun x ↦ A.evalPrefix θ x (⟨k, hkL⟩ : Fin L).castSucc) :=
      ih (Nat.lt_trans hkL (Nat.lt_succ_self L))
    have hlayer : Continuous (A.layerActivation ⟨k, hkL⟩) := by
      by_cases hlt : k + 1 < L
      · rw [MLPSpec.layerActivation_of_lt A ⟨k, hkL⟩ hlt]
        exact hact ⟨k, by omega⟩
      · have heq : k + 1 = L := by omega
        rw [MLPSpec.layerActivation_of_val_add_one_eq A ⟨k, hkL⟩ heq]
        exact continuous_id
    refine continuous_pi fun j ↦ ?_
    have heq : (fun x ↦ A.evalPrefix θ x (⟨k, hkL⟩ : Fin L).succ j) =
        fun x ↦ A.layerActivation ⟨k, hkL⟩
          (((θ ⟨k, hkL⟩).1 *ᵥ A.evalPrefix θ x (⟨k, hkL⟩ : Fin L).castSucc) j +
            (θ ⟨k, hkL⟩).2 j) := by
      funext x
      rw [MLPSpec.evalPrefix_succ]
    rw [heq]
    refine hlayer.comp (Continuous.add ?_ continuous_const)
    have hsum : (fun x ↦ ((θ ⟨k, hkL⟩).1 *ᵥ A.evalPrefix θ x (⟨k, hkL⟩ : Fin L).castSucc) j) =
        fun x ↦ ∑ r : Fin (A.width (⟨k, hkL⟩ : Fin L).castSucc),
          (θ ⟨k, hkL⟩).1 j r * A.evalPrefix θ x (⟨k, hkL⟩ : Fin L).castSucc r := by
      funext x
      rfl
    rw [hsum]
    have hcont_sum : ∀ s : Finset (Fin (A.width (⟨k, hkL⟩ : Fin L).castSucc)),
        Continuous fun x ↦ ∑ r ∈ s,
          (θ ⟨k, hkL⟩).1 j r * A.evalPrefix θ x (⟨k, hkL⟩ : Fin L).castSucc r := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using (continuous_const : Continuous fun _ : Fin (A.width 0) → ℝ ↦ (0 : ℝ))
      | @insert a s ha ih =>
        have hstep : (fun x ↦ ∑ r ∈ insert a s,
            (θ ⟨k, hkL⟩).1 j r * A.evalPrefix θ x (⟨k, hkL⟩ : Fin L).castSucc r) =
            fun x ↦ (θ ⟨k, hkL⟩).1 j a * A.evalPrefix θ x (⟨k, hkL⟩ : Fin L).castSucc a +
              ∑ r ∈ s, (θ ⟨k, hkL⟩).1 j r * A.evalPrefix θ x (⟨k, hkL⟩ : Fin L).castSucc r := by
          funext x
          exact Finset.sum_insert ha
        rw [hstep]
        exact (continuous_const.mul ((continuous_apply a).comp hprev)).add ih
    exact hcont_sum Finset.univ

/-- Every realization of `reluMLPSpec` (including **NN0**, **NN1**, and **NN2**) is continuous. -/
@[fun_prop]
theorem continuous_realize_reluMLPSpec (dIn : ℕ) (hidden : List ℕ) (dOut : ℕ)
    (θ : (reluMLPSpec dIn hidden dOut).Parameters) :
    Continuous ((reluMLPSpec dIn hidden dOut).realize θ) := by
  have hdef : (reluMLPSpec dIn hidden dOut).realize θ =
      fun x ↦ (reluMLPSpec dIn hidden dOut).evalPrefix θ x (Fin.last _) := by
    funext x
    exact MLPSpec.realize_def _ θ x
  rw [hdef]
  exact continuous_evalPrefix_of_continuous_activation _ (fun _ ↦ continuous_relu) θ (Fin.last _)

/-- 64-bit binary vector representation `x⃗ ∈ {0, 1}^{64}` of a 64-bit integer key
(`main.tex:268`). -/
def bitRepr64 (x : BitVec 64) : Fin 64 → ℝ :=
  fun k ↦ if x.getLsbD k.1 then 1 else 0

private theorem sum_testBit_pow_two (n m : ℕ) :
    ∑ k : Fin n, (if m.testBit k.1 then (1 : ℝ) else 0) * (2 : ℝ) ^ k.1 =
      ((m % 2 ^ n : ℕ) : ℝ) := by
  induction n generalizing m with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hbit0 : (if m.testBit (0 : Fin (n + 1)).1 then (1 : ℝ) else 0) *
        (2 : ℝ) ^ (0 : Fin (n + 1)).1 = ((m % 2 : ℕ) : ℝ) := by
      change (if m.testBit 0 then (1 : ℝ) else 0) * (2 : ℝ) ^ 0 = ((m % 2 : ℕ) : ℝ)
      simp only [Nat.testBit_zero, pow_zero, mul_one]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    have htail :
        ∑ k : Fin n, (if m.testBit k.succ.1 then (1 : ℝ) else 0) * (2 : ℝ) ^ k.succ.1 =
          2 * ∑ k : Fin n, (if (m / 2).testBit k.1 then (1 : ℝ) else 0) * (2 : ℝ) ^ k.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (if m.testBit (k.1 + 1) then (1 : ℝ) else 0) * (2 : ℝ) ^ (k.1 + 1) = _
      rw [Nat.testBit_succ, pow_succ]
      ring
    rw [hbit0, htail, ih (m / 2)]
    have hmod : m % 2 ^ (n + 1) = m % 2 + 2 * ((m / 2) % 2 ^ n) := by
      have hdiv : m = (m % 2 + 2 * ((m / 2) % 2 ^ n)) + 2 ^ (n + 1) * ((m / 2) / 2 ^ n) := by
        have h1 : m % 2 + 2 * (m / 2) = m := Nat.mod_add_div m 2
        have h2 : (m / 2) % 2 ^ n + 2 ^ n * ((m / 2) / 2 ^ n) = m / 2 :=
          Nat.mod_add_div (m / 2) (2 ^ n)
        rw [pow_succ']
        linarith
      have hlt : m % 2 + 2 * ((m / 2) % 2 ^ n) < 2 ^ (n + 1) := by
        have h1 : m % 2 < 2 := Nat.mod_lt m (by decide)
        have h2 : (m / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt (m / 2) (Nat.two_pow_pos n)
        rw [pow_succ']
        omega
      conv_lhs => rw [hdiv]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    push_cast
    ring

/-- Exact binary reconstruction of a 64-bit integer key from its binary vector representation
`bitRepr64 x` (`main.tex:268`). -/
theorem bitRepr64_reconstruct (x : BitVec 64) :
    ∑ k : Fin 64, bitRepr64 x k * (2 : ℝ) ^ k.1 = (x.toNat : ℝ) := by
  have hsum : ∑ k : Fin 64, bitRepr64 x k * (2 : ℝ) ^ k.1 =
      ∑ k : Fin 64, (if x.toNat.testBit k.1 then (1 : ℝ) else 0) * (2 : ℝ) ^ k.1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [bitRepr64, BitVec.getElem_eq_testBit_toNat]
  rw [hsum, sum_testBit_pow_two 64 x.toNat, Nat.mod_eq_of_lt x.isLt]

/-- The 64-bit binary key representation `bitRepr64` is injective (`main.tex:268`). -/
theorem bitRepr64_injective : Function.Injective bitRepr64 := by
  intro x y hxy
  have hnat : (x.toNat : ℝ) = (y.toNat : ℝ) := by
    rw [← bitRepr64_reconstruct x, ← bitRepr64_reconstruct y, hxy]
  exact BitVec.eq_of_toNat_eq (Nat.cast_injective hnat)

/-- Representational completeness of **NN0** over scalar linear models (`main.tex:268, 345`):
every linear CDF model `a * x + b` on 64-bit keys is realized identically by `nn0Spec`. -/
theorem nn0_represents_linearModel (a b : ℝ) :
    ∃ θ : nn0Spec.Parameters,
      ∀ x : BitVec 64,
        nn0Spec.realize θ (bitRepr64 x) ⟨0, by decide⟩ = a * (x.toNat : ℝ) + b := by
  let W : Matrix (Fin 1) (Fin 64) ℝ := Matrix.of fun _ k ↦ a * (2 : ℝ) ^ k.1
  let β : Fin 1 → ℝ := fun _ ↦ b
  let θ : nn0Spec.Parameters := fun i ↦
    match i with
    | ⟨0, _⟩ => (W, β)
  refine ⟨θ, fun x ↦ ?_⟩
  have hreal : nn0Spec.realize θ (bitRepr64 x) = (θ 0).1 *ᵥ bitRepr64 x + (θ 0).2 :=
    MLPSpec.realize_depth_one nn0Spec θ (bitRepr64 x)
  rw [hreal]
  change (W *ᵥ bitRepr64 x) ⟨0, by decide⟩ + β ⟨0, by decide⟩ = a * (x.toNat : ℝ) + b
  simp only [W, β, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← bitRepr64_reconstruct x, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Representational completeness of **NN1** over scalar linear models (`main.tex:268, 345`):
every linear CDF model `a * x + b` on 64-bit keys is realized identically by `nn1Spec`
using two hidden ReLU neurons (`relu(t) - relu(-t) = t`). -/
theorem nn1_represents_linearModel (a b : ℝ) :
    ∃ θ : nn1Spec.Parameters,
      ∀ x : BitVec 64,
        nn1Spec.realize θ (bitRepr64 x) ⟨0, by decide⟩ = a * (x.toNat : ℝ) + b := by
  let W₀ : Matrix (Fin 256) (Fin 64) ℝ :=
    Matrix.of fun r k ↦
      if r.1 = 0 then a * (2 : ℝ) ^ k.1
      else if r.1 = 1 then -(a * (2 : ℝ) ^ k.1)
      else 0
  let β₀ : Fin 256 → ℝ :=
    fun r ↦ if r.1 = 0 then b else if r.1 = 1 then -b else 0
  let W₁ : Matrix (Fin 1) (Fin 256) ℝ :=
    Matrix.of fun _ r ↦ if r.1 = 0 then 1 else if r.1 = 1 then -1 else 0
  let β₁ : Fin 1 → ℝ := fun _ ↦ 0
  let θ : nn1Spec.Parameters := fun i ↦
    match i with
    | ⟨0, _⟩ => (W₀, β₀)
    | ⟨1, _⟩ => (W₁, β₁)
  refine ⟨θ, fun x ↦ ?_⟩
  have hreal : nn1Spec.realize θ (bitRepr64 x) =
      (θ (Fin.last 1)).1 *ᵥ nn1Spec.evalPrefix θ (bitRepr64 x) (Fin.last 1).castSucc +
        (θ (Fin.last 1)).2 :=
    MLPSpec.realize_succ nn1Spec θ (bitRepr64 x)
  have hhid : nn1Spec.evalPrefix θ (bitRepr64 x) (0 : Fin 2).succ =
      fun j : Fin 256 ↦ relu ((W₀ *ᵥ bitRepr64 x) j + β₀ j) := by
    have hs := MLPSpec.evalPrefix_succ nn1Spec θ (bitRepr64 x) (0 : Fin 2)
    have hz : nn1Spec.evalPrefix θ (bitRepr64 x) (0 : Fin 2).castSucc = bitRepr64 x :=
      MLPSpec.evalPrefix_zero nn1Spec θ (bitRepr64 x)
    have hact : nn1Spec.layerActivation (0 : Fin 2) = relu := by
      rw [MLPSpec.layerActivation_of_lt nn1Spec (0 : Fin 2) (by decide)]
      rfl
    rw [hs]
    funext j
    rw [hz, hact]
    rfl
  have hhid' : nn1Spec.evalPrefix θ (bitRepr64 x) (Fin.last 1).castSucc =
      fun j : Fin 256 ↦ relu ((W₀ *ᵥ bitRepr64 x) j + β₀ j) := hhid
  rw [hreal, hhid']
  change (W₁ *ᵥ fun j : Fin 256 ↦ relu ((W₀ *ᵥ bitRepr64 x) j + β₀ j)) ⟨0, by decide⟩ +
      β₁ ⟨0, by decide⟩ = a * (x.toNat : ℝ) + b
  have hlin0 : (W₀ *ᵥ bitRepr64 x) ⟨0, by decide⟩ + β₀ ⟨0, by decide⟩ =
      a * (x.toNat : ℝ) + b := by
    simp only [W₀, β₀, Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte]
    rw [← bitRepr64_reconstruct x, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hlin1 : (W₀ *ᵥ bitRepr64 x) ⟨1, by decide⟩ + β₀ ⟨1, by decide⟩ =
      -(a * (x.toNat : ℝ) + b) := by
    simp only [W₀, β₀, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hne : (1 : ℕ) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    rw [← bitRepr64_reconstruct x, Finset.mul_sum]
    have hneg : ∑ k : Fin 64, -(a * (2 : ℝ) ^ k.1) * bitRepr64 x k =
        -(∑ k : Fin 64, a * (bitRepr64 x k * (2 : ℝ) ^ k.1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hneg]
    ring
  have hsum : (W₁ *ᵥ fun j : Fin 256 ↦ relu ((W₀ *ᵥ bitRepr64 x) j + β₀ j)) ⟨0, by decide⟩ =
      relu ((W₀ *ᵥ bitRepr64 x) ⟨0, by decide⟩ + β₀ ⟨0, by decide⟩) -
        relu ((W₀ *ᵥ bitRepr64 x) ⟨1, by decide⟩ + β₀ ⟨1, by decide⟩) := by
    let f : Fin 256 → ℝ := fun r ↦ relu ((W₀ *ᵥ bitRepr64 x) r + β₀ r)
    change ∑ r : Fin 256,
      (if r.1 = 0 then (1 : ℝ) else if r.1 = 1 then -1 else 0) * f r =
        f ⟨0, by decide⟩ - f ⟨1, by decide⟩
    have hsplit : ∑ r : Fin 256,
        (if r.1 = 0 then (1 : ℝ) else if r.1 = 1 then -1 else 0) * f r =
        ∑ r ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 256)),
          (if r.1 = 0 then (1 : ℝ) else if r.1 = 1 then -1 else 0) * f r := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hr0 : r.1 ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
      have hr1 : r.1 ≠ 1 := fun h ↦ hr.2 (Fin.ext h)
      simp [hr0, hr1]
    rw [hsplit, Finset.sum_pair (by decide)]
    simp [sub_eq_add_neg]
  rw [hsum, hlin0, hlin1]
  simp only [β₁, add_zero, relu]
  cases le_total 0 (a * (x.toNat : ℝ) + b) with
  | inl h =>
    rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  | inr h =>
    rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-- Finite-step termination of the Section 3.2 iterative training stopping criterion
(`main.tex:240-241`): any nonnegative nonincreasing error sequence `E(0) ≥ E(1) ≥ ... ≥ 0`
satisfies `|E(k) - E(k + 1)| ≤ δ` for some step `k ≤ ⌊E(0) / δ⌋` whenever `δ > 0`. -/
theorem exists_stop_of_antitone_nonneg {E : ℕ → ℝ} (hnonneg : ∀ i, 0 ≤ E i)
    (hanti : ∀ i, E (i + 1) ≤ E i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k ≤ Nat.floor (E 0 / δ), |E k - E (k + 1)| ≤ δ := by
  by_contra hnone
  push Not at hnone
  set N := Nat.floor (E 0 / δ)
  have hstep : ∀ k ∈ Finset.range (N + 1), δ < E k - E (k + 1) := by
    intro k hk
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have habs : δ < |E k - E (k + 1)| := hnone k hk'
    rwa [abs_of_nonneg (sub_nonneg.mpr (hanti k))] at habs
  have hsum_lt : (N + 1 : ℝ) * δ < ∑ k ∈ Finset.range (N + 1), (E k - E (k + 1)) := by
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne hstep
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have htele : ∑ k ∈ Finset.range (N + 1), (E k - E (k + 1)) = E 0 - E (N + 1) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hfloor : E 0 / δ < (N + 1 : ℝ) := Nat.lt_floor_add_one (E 0 / δ)
  have hmul : E 0 < (N + 1 : ℝ) * δ := (div_lt_iff₀ hδ).mp hfloor
  have hneg : E (N + 1) < 0 := by linarith
  exact not_lt_of_ge (hnonneg (N + 1)) hneg

end Papers.arxiv_2203_14777
