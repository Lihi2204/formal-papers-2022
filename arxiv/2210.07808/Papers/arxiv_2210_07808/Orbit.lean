module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Optimal AdaBoost
   Converges", arXiv:2210.07808 (v1), https://arxiv.org/abs/2210.07808. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal AdaBoost Dynamical System and Information-Content Identity

Core definitions, single-step partition function reduction $Z_t = \sqrt{1 - r_t^2}$, rational
weight update $w_{t+1,i} = w_{t,i} / (1 + \eta_{t,i} r_t)$, and the information-content identity
for Optimal AdaBoost on a finite labeled training set.

## Main declarations

- `Papers.«arxiv-2210.07808».signVal`, `Papers.«arxiv-2210.07808».mistakeSign`: binary $\pm 1$ label
  encoding and signed agreement $\eta_{t,i} = y_i h_t(x_i)$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit`: canonical structure modeling a deterministic
  Optimal AdaBoost trajectory over a feature space $X$, finite labeled sample $S$, and binary
  hypothesis class $\mathcal{H}$ under the weak-learning condition $0 < r_t < 1$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.weight`, `edge`, `learningCoeff`, `partitionFn`,
  `combinedClassifier`, `margin`, `normConst`, `normMargin`, `normClassifier`, `expectedMargin`,
  `expectedNormMargin`: iterative Optimal AdaBoost parameters and normalized margins/classifiers.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.partitionFn_eq_sqrt_one_sub_sq`:
  exact evaluation $Z_t = \sqrt{1 - r_t^2}$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.weight_succ_eq_div`:
  rational weight update $w_{t+1,i} = w_{t,i} / (1 + \eta_{t,i} r_t)$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.neg_log_weight_succ`:
  Equation (1) (`eqn:info_content`),
  $-\log w_{t+1,i} = \log n + \mathrm{mar}_{t,i} + \sum_{k=0}^t \log Z_k$.
- `Papers.«arxiv-2210.07808».OptimalAdaBoostOrbit.ofRationalUpdate`: constructor building an
  `OptimalAdaBoostOrbit` directly from a sequence satisfying the rational weight update.

## Source correspondence

In `main.tex` (`arXiv:2210.07808v1`):
- Section 2 (`main.tex:70–154`) and Algorithm 1 (`main.tex:117–147`):
  `OptimalAdaBoostOrbit` and its iterative quantities `weight`, `edge`, `learningCoeff`,
  `partitionFn`, `combinedClassifier`, `margin`, `expectedMargin`.
- Section 2 (`main.tex:109–110`): `partitionFn_eq_sqrt_one_sub_sq`, `weight_succ_eq_div`.
- Section 3, Equation (1) (`main.tex:161–165`): `neg_log_weight_succ`.
- Section 3, Definitions 3–4 (`main.tex:228–239`): `normConst`, `normMargin`, `normClassifier`,
  `expectedNormMargin`.
-/

@[expose] public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2210_07808

/-- Real sign value $\pm 1$ associated with a Boolean label or binary hypothesis output. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- Unfolding lemma for `signVal`. -/
lemma signVal_def (b : Bool) : signVal b = if b then 1 else -1 := rfl

@[simp, grind =] lemma signVal_true : signVal true = 1 := rfl

@[simp, grind =] lemma signVal_false : signVal false = -1 := rfl

lemma signVal_mem (b : Bool) : signVal b = 1 ∨ signVal b = -1 := by
  cases b <;> simp [signVal_def]

@[simp, grind =] lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by
  cases b <;> norm_num [signVal_def]

@[simp, grind =] lemma abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num [signVal_def]

lemma neg_one_le_signVal (b : Bool) : -1 ≤ signVal b := by
  cases b <;> norm_num [signVal_def]

lemma signVal_le_one (b : Bool) : signVal b ≤ 1 := by
  cases b <;> norm_num [signVal_def]

/-- Signed agreement $\eta_i = y_i h(x_i) \in \{1, -1\}$ on training example $i$. -/
def mistakeSign {X : Type*} {n : ℕ} (y : Fin n → Bool) (h : X → Bool) (x : Fin n → X)
    (i : Fin n) : ℝ :=
  signVal (y i) * signVal (h (x i))

/-- Unfolding lemma for `mistakeSign`. -/
lemma mistakeSign_def {X : Type*} {n : ℕ} (y : Fin n → Bool) (h : X → Bool) (x : Fin n → X)
    (i : Fin n) : mistakeSign y h x i = signVal (y i) * signVal (h (x i)) := rfl

lemma mistakeSign_mem {X : Type*} {n : ℕ} (y : Fin n → Bool) (h : X → Bool) (x : Fin n → X)
    (i : Fin n) : mistakeSign y h x i = 1 ∨ mistakeSign y h x i = -1 := by
  rw [mistakeSign_def]
  cases y i <;> cases h (x i) <;> norm_num

@[simp, grind =] lemma mistakeSign_sq {X : Type*} {n : ℕ} (y : Fin n → Bool) (h : X → Bool)
    (x : Fin n → X) (i : Fin n) : mistakeSign y h x i ^ 2 = 1 := by
  rw [mistakeSign_def, mul_pow, signVal_sq, signVal_sq, mul_one]

@[simp, grind =] lemma abs_mistakeSign {X : Type*} {n : ℕ} (y : Fin n → Bool) (h : X → Bool)
    (x : Fin n → X) (i : Fin n) : |mistakeSign y h x i| = 1 := by
  rw [mistakeSign_def, abs_mul, abs_signVal, abs_signVal, mul_one]

lemma neg_one_le_mistakeSign {X : Type*} {n : ℕ} (y : Fin n → Bool) (h : X → Bool)
    (x : Fin n → X) (i : Fin n) : -1 ≤ mistakeSign y h x i := by
  rcases mistakeSign_mem y h x i with h1 | h1 <;> linarith

lemma mistakeSign_le_one {X : Type*} {n : ℕ} (y : Fin n → Bool) (h : X → Bool)
    (x : Fin n → X) (i : Fin n) : mistakeSign y h x i ≤ 1 := by
  rcases mistakeSign_mem y h x i with h1 | h1 <;> linarith

/-- Single-step edge $\vec{w} \cdot \eta = \sum_{i=0}^{n-1} w_i \eta_i$. -/
def rawEdge {n : ℕ} (w η : Fin n → ℝ) : ℝ := ∑ i, w i * η i

/-- Unfolding lemma for `rawEdge`. -/
lemma rawEdge_def {n : ℕ} (w η : Fin n → ℝ) : rawEdge w η = ∑ i, w i * η i := rfl

/-- AdaBoost learning coefficient $\alpha(r) = \frac{1}{2} \log\bigl(\frac{1 + r}{1 - r}\bigr)$. -/
noncomputable def rawCoeff (r : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))

/-- Unfolding lemma for `rawCoeff`. -/
lemma rawCoeff_def (r : ℝ) : rawCoeff r = (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := rfl

/-- Single-step AdaBoost partition function
$Z(\vec{w}, \eta) = \sum_{i=0}^{n-1} w_i \exp(-\eta_i \alpha(\vec{w} \cdot \eta))$. -/
noncomputable def rawPartition {n : ℕ} (w η : Fin n → ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-η i * rawCoeff (rawEdge w η))

/-- Unfolding lemma for `rawPartition`. -/
lemma rawPartition_def {n : ℕ} (w η : Fin n → ℝ) :
    rawPartition w η = ∑ i, w i * Real.exp (-η i * rawCoeff (rawEdge w η)) := rfl

/-- Single-step AdaBoost normalized weight update
$w'_i = \frac{w_i \exp(-\eta_i \alpha(\vec{w} \cdot \eta))}{Z(\vec{w}, \eta)}$. -/
noncomputable def rawNextWeight {n : ℕ} (w η : Fin n → ℝ) (i : Fin n) : ℝ :=
  w i * Real.exp (-η i * rawCoeff (rawEdge w η)) / rawPartition w η

/-- Unfolding lemma for `rawNextWeight`. -/
lemma rawNextWeight_def {n : ℕ} (w η : Fin n → ℝ) (i : Fin n) :
    rawNextWeight w η i =
      w i * Real.exp (-η i * rawCoeff (rawEdge w η)) / rawPartition w η := rfl

/-- Recursive weight sequence $\vec{w}_t$ initialized at $w_{0,i} = 1 / n$. -/
noncomputable def rawWeightSeq (n : ℕ) (η : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0, _ => (n : ℝ)⁻¹
  | t + 1, i => rawNextWeight (rawWeightSeq n η t) (η t) i

@[simp] lemma rawWeightSeq_zero (n : ℕ) (η : ℕ → Fin n → ℝ) (i : Fin n) :
    rawWeightSeq n η 0 i = (n : ℝ)⁻¹ := rfl

@[simp] lemma rawWeightSeq_succ (n : ℕ) (η : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    rawWeightSeq n η (t + 1) i = rawNextWeight (rawWeightSeq n η t) (η t) i := rfl

private lemma exp_neg_mul_rawCoeff {η r : ℝ} (hη : η = 1 ∨ η = -1) (hr0 : -1 < r)
    (hr1 : r < 1) :
    Real.exp (-η * rawCoeff r) = (1 - η * r) / Real.sqrt (1 - r ^ 2) := by
  have h1p : 0 < 1 + r := by linarith
  have h1m : 0 < 1 - r := by linarith
  have hsq : 0 < 1 - r ^ 2 := by nlinarith
  have hprod : Real.sqrt (1 + r) * Real.sqrt (1 - r) = Real.sqrt (1 - r ^ 2) := by
    rw [← Real.sqrt_mul h1p.le]
    congr 1
    ring
  rw [rawCoeff_def]
  rcases hη with rfl | rfl
  · have harg : -1 * ((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) =
        Real.log (Real.sqrt ((1 - r) / (1 + r))) := by
      rw [Real.log_sqrt (div_pos h1m h1p).le, ← inv_div (1 + r) (1 - r), Real.log_inv]
      ring
    rw [harg, Real.exp_log (Real.sqrt_pos.mpr (div_pos h1m h1p)),
      Real.sqrt_div h1m.le, one_mul, ← hprod]
    have hs1 : Real.sqrt (1 - r) * Real.sqrt (1 - r) = 1 - r :=
      Real.mul_self_sqrt h1m.le
    have hp_ne : Real.sqrt (1 + r) ≠ 0 := Real.sqrt_ne_zero'.mpr h1p
    field_simp
    nlinarith [hs1]
  · have harg : -(-1 : ℝ) * ((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) =
        Real.log (Real.sqrt ((1 + r) / (1 - r))) := by
      rw [Real.log_sqrt (div_pos h1p h1m).le]
      ring
    rw [harg, Real.exp_log (Real.sqrt_pos.mpr (div_pos h1p h1m)),
      Real.sqrt_div h1p.le, neg_one_mul, sub_neg_eq_add, ← hprod]
    have hs1 : Real.sqrt (1 + r) * Real.sqrt (1 + r) = 1 + r :=
      Real.mul_self_sqrt h1p.le
    have hm_ne : Real.sqrt (1 - r) ≠ 0 := Real.sqrt_ne_zero'.mpr h1m
    field_simp
    nlinarith [hs1]

private lemma rawPartition_eq_sqrt {n : ℕ} {w η : Fin n → ℝ} (hsum : ∑ i, w i = 1)
    (hη : ∀ i, η i = 1 ∨ η i = -1) (hr0 : -1 < rawEdge w η) (hr1 : rawEdge w η < 1) :
    rawPartition w η = Real.sqrt (1 - rawEdge w η ^ 2) := by
  set r := rawEdge w η
  have hsq : 0 < 1 - r ^ 2 := by nlinarith
  rw [rawPartition_def]
  have hterm : ∑ i, w i * Real.exp (-η i * rawCoeff r) =
      ∑ i, (w i - r * (w i * η i)) / Real.sqrt (1 - r ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [exp_neg_mul_rawCoeff (hη i) hr0 hr1]
    ring
  rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, ← rawEdge_def]
  change (1 - r * r) / Real.sqrt (1 - r ^ 2) = Real.sqrt (1 - r ^ 2)
  have hsqrt_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hsq
  rw [div_eq_iff hsqrt_ne, Real.mul_self_sqrt hsq.le]
  ring

private lemma rawNextWeight_eq_div {n : ℕ} {w η : Fin n → ℝ} (hsum : ∑ i, w i = 1)
    (hη : ∀ i, η i = 1 ∨ η i = -1) (hr0 : -1 < rawEdge w η) (hr1 : rawEdge w η < 1)
    (i : Fin n) :
    rawNextWeight w η i = w i / (1 + η i * rawEdge w η) := by
  set r := rawEdge w η
  have hsq : 0 < 1 - r ^ 2 := by nlinarith
  have hηsq : η i ^ 2 = 1 := by
    rcases hη i with h | h <;> simp [h]
  have hden_ne : 1 + η i * r ≠ 0 := by
    rcases hη i with h | h <;> simp [h] <;> linarith
  have hpart := rawPartition_eq_sqrt hsum hη hr0 hr1
  rw [rawNextWeight_def, exp_neg_mul_rawCoeff (hη i) hr0 hr1, hpart]
  change w i * ((1 - η i * r) / Real.sqrt (1 - r ^ 2)) / Real.sqrt (1 - r ^ 2) =
    w i / (1 + η i * r)
  rw [← mul_div_assoc, div_div, Real.mul_self_sqrt hsq.le]
  have hmul : (1 - η i * r) * (1 + η i * r) = 1 - r ^ 2 := by
    calc
      (1 - η i * r) * (1 + η i * r) = 1 - η i ^ 2 * r ^ 2 := by ring
      _ = 1 - r ^ 2 := by rw [hηsq, one_mul]
  rw [div_eq_div_iff hsq.ne' hden_ne]
  calc
    w i * (1 - η i * r) * (1 + η i * r) = w i * ((1 - η i * r) * (1 + η i * r)) := by ring
    _ = w i * (1 - r ^ 2) := by rw [hmul]

private lemma rawNextWeight_step_props {n : ℕ} {w η : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (hη : ∀ i, η i = 1 ∨ η i = -1)
    (hr0 : -1 < rawEdge w η) (hr1 : rawEdge w η < 1) :
    (∀ i, 0 < rawNextWeight w η i) ∧ ∑ i, rawNextWeight w η i = 1 := by
  have hsq : 0 < 1 - rawEdge w η ^ 2 := by nlinarith
  have hpart : rawPartition w η = Real.sqrt (1 - rawEdge w η ^ 2) :=
    rawPartition_eq_sqrt hsum hη hr0 hr1
  have hpart_pos : 0 < rawPartition w η := by
    rw [hpart]
    exact Real.sqrt_pos.mpr hsq
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [rawNextWeight_def]
    exact div_pos (mul_pos (hw i) (Real.exp_pos _)) hpart_pos
  · simp_rw [rawNextWeight_def]
    rw [← Finset.sum_div, ← rawPartition_def, div_self hpart_pos.ne']

/-- A deterministic Optimal AdaBoost orbit over a feature space $X$:
- `numExamples`: number $n > 0$ of training examples $S = ((x_i, y_i))_{i=0}^{n-1}$,
- `features`, `labels`: training inputs $x_i \in X$ and binary labels $y_i \in \{\pm 1\}$,
- `hypotheses`: binary hypothesis class $\mathcal{H} \subseteq \{\pm 1\}^X$,
- `selectedHyp`: selected hypothesis $h_t \in \mathcal{H}$ maximizing $\vec{w}_t \cdot \eta^{(h)}$
  at each iteration $t \in \mathbb{N}$,
- `edge_pos`, `edge_lt_one`: weak-learning and non-triviality assumptions $0 < r_t < 1$. -/
@[ext]
structure OptimalAdaBoostOrbit (X : Type*) where
  /-- Number $n$ of training examples in $S$. -/
  numExamples : ℕ
  /-- Positivity of the training-set size $n > 0$. -/
  numExamples_pos : 0 < numExamples
  /-- Feature points $x_0, \dots, x_{n-1} \in X$. -/
  features : Fin numExamples → X
  /-- Binary training labels $y_0, \dots, y_{n-1} \in \{\pm 1\}$. -/
  labels : Fin numExamples → Bool
  /-- Binary hypothesis class $\mathcal{H} \subseteq \{\pm 1\}^X$. -/
  hypotheses : Set (X → Bool)
  /-- Hypothesis $h_t$ chosen by Optimal AdaBoost at iteration $t \in \mathbb{N}$. -/
  selectedHyp : ℕ → X → Bool
  /-- Feasibility: $h_t \in \mathcal{H}$ at every iteration $t$. -/
  selectedHyp_mem : ∀ t, selectedHyp t ∈ hypotheses
  /-- Greedy optimality: $h_t$ maximizes the weighted edge over $h \in \mathcal{H}$. -/
  selectedHyp_optimal : ∀ t, ∀ h ∈ hypotheses,
    rawEdge
      (rawWeightSeq numExamples (fun k ↦ mistakeSign labels (selectedHyp k) features) t)
      (mistakeSign labels h features) ≤
    rawEdge
      (rawWeightSeq numExamples (fun k ↦ mistakeSign labels (selectedHyp k) features) t)
      (mistakeSign labels (selectedHyp t) features)
  /-- Weak learning condition: $r_t > 0$ at every iteration $t$. -/
  edge_pos : ∀ t, 0 <
    rawEdge
      (rawWeightSeq numExamples (fun k ↦ mistakeSign labels (selectedHyp k) features) t)
      (mistakeSign labels (selectedHyp t) features)
  /-- Non-triviality condition: $r_t < 1$ at every iteration $t$. -/
  edge_lt_one : ∀ t,
    rawEdge
      (rawWeightSeq numExamples (fun k ↦ mistakeSign labels (selectedHyp k) features) t)
      (mistakeSign labels (selectedHyp t) features) < 1

namespace OptimalAdaBoostOrbit

variable {X : Type*}

/-- Every `OptimalAdaBoostOrbit` has a nonzero number of training examples. -/
instance instNeZeroNumExamples (O : OptimalAdaBoostOrbit X) : NeZero O.numExamples :=
  ⟨O.numExamples_pos.ne'⟩

/-- Every `OptimalAdaBoostOrbit` has a nonempty finite index type of training examples. -/
instance instNonemptyFinNumExamples (O : OptimalAdaBoostOrbit X) : Nonempty (Fin O.numExamples) :=
  ⟨⟨0, O.numExamples_pos⟩⟩

/-- Mistake dichotomy coordinate $\eta_{t,i} = y_i h_t(x_i) \in \{1, -1\}$ at iteration $t$. -/
def mistakeSign (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) : ℝ :=
  Papers.arxiv_2210_07808.mistakeSign O.labels (O.selectedHyp t) O.features i

/-- Unfolding lemma for `OptimalAdaBoostOrbit.mistakeSign`. -/
lemma mistakeSign_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.mistakeSign t i =
      signVal (O.labels i) * signVal (O.selectedHyp t (O.features i)) := rfl

lemma mistakeSign_mem (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.mistakeSign t i = 1 ∨ O.mistakeSign t i = -1 :=
  Papers.arxiv_2210_07808.mistakeSign_mem O.labels (O.selectedHyp t) O.features i

@[simp, grind =] lemma mistakeSign_sq (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : O.mistakeSign t i ^ 2 = 1 :=
  Papers.arxiv_2210_07808.mistakeSign_sq O.labels (O.selectedHyp t) O.features i

@[simp, grind =] lemma abs_mistakeSign (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : |O.mistakeSign t i| = 1 :=
  Papers.arxiv_2210_07808.abs_mistakeSign O.labels (O.selectedHyp t) O.features i

lemma neg_one_le_mistakeSign (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : -1 ≤ O.mistakeSign t i :=
  Papers.arxiv_2210_07808.neg_one_le_mistakeSign O.labels (O.selectedHyp t) O.features i

lemma mistakeSign_le_one (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : O.mistakeSign t i ≤ 1 :=
  Papers.arxiv_2210_07808.mistakeSign_le_one O.labels (O.selectedHyp t) O.features i

/-- AdaBoost sample weight $w_{t,i}$ on training example $i$ at iteration $t$. -/
noncomputable def weight (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) : ℝ :=
  rawWeightSeq O.numExamples O.mistakeSign t i

/-- Unfolding lemma for `OptimalAdaBoostOrbit.weight`. -/
lemma weight_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.weight t i = rawWeightSeq O.numExamples O.mistakeSign t i := rfl

@[simp, grind =] lemma weight_zero (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples) :
    O.weight 0 i = (O.numExamples : ℝ)⁻¹ := rfl

/-- Optimal AdaBoost edge $r_t = \vec{w}_t \cdot \eta_t$ at iteration $t$. -/
noncomputable def edge (O : OptimalAdaBoostOrbit X) (t : ℕ) : ℝ :=
  ∑ i, O.weight t i * O.mistakeSign t i

/-- Unfolding lemma for `OptimalAdaBoostOrbit.edge`. -/
lemma edge_def (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.edge t = ∑ i, O.weight t i * O.mistakeSign t i := rfl

/-- AdaBoost learning coefficient
$\alpha_t = \frac{1}{2} \log\bigl(\frac{1 + r_t}{1 - r_t}\bigr)$. -/
noncomputable def learningCoeff (O : OptimalAdaBoostOrbit X) (t : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + O.edge t) / (1 - O.edge t))

/-- Unfolding lemma for `OptimalAdaBoostOrbit.learningCoeff`. -/
lemma learningCoeff_def (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.learningCoeff t = (1 / 2 : ℝ) * Real.log ((1 + O.edge t) / (1 - O.edge t)) := rfl

/-- AdaBoost partition function $Z_t = \sum_{i=0}^{n-1} w_{t,i} e^{-\eta_{t,i} \alpha_t}$. -/
noncomputable def partitionFn (O : OptimalAdaBoostOrbit X) (t : ℕ) : ℝ :=
  ∑ i, O.weight t i * Real.exp (-O.mistakeSign t i * O.learningCoeff t)

/-- Unfolding lemma for `OptimalAdaBoostOrbit.partitionFn`. -/
lemma partitionFn_def (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.partitionFn t = ∑ i, O.weight t i * Real.exp (-O.mistakeSign t i * O.learningCoeff t) :=
  rfl

lemma weight_succ_eq_exp_div (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.weight (t + 1) i =
      O.weight t i * Real.exp (-O.mistakeSign t i * O.learningCoeff t) / O.partitionFn t := rfl

lemma edge_pos' (O : OptimalAdaBoostOrbit X) (t : ℕ) : 0 < O.edge t :=
  O.edge_pos t

lemma edge_lt_one' (O : OptimalAdaBoostOrbit X) (t : ℕ) : O.edge t < 1 :=
  O.edge_lt_one t

lemma edge_optimal (O : OptimalAdaBoostOrbit X) (t : ℕ) {h : X → Bool}
    (hh : h ∈ O.hypotheses) :
    (∑ i, O.weight t i * Papers.arxiv_2210_07808.mistakeSign O.labels h O.features i) ≤
      O.edge t :=
  O.selectedHyp_optimal t h hh

private lemma neg_one_lt_rawEdge_weight (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    -1 < rawEdge (O.weight t) (O.mistakeSign t) := by
  rw [rawEdge_def, ← edge_def]
  linarith [O.edge_pos' t]

private lemma rawEdge_weight_lt_one (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    rawEdge (O.weight t) (O.mistakeSign t) < 1 := by
  rw [rawEdge_def, ← edge_def]
  exact O.edge_lt_one' t

private lemma weight_pos_and_sum (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    (∀ i, 0 < O.weight t i) ∧ ∑ i, O.weight t i = 1 := by
  induction t with
  | zero =>
    have hn : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
    refine ⟨fun _ ↦ inv_pos.mpr hn, ?_⟩
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  | succ t ih =>
    exact rawNextWeight_step_props ih.1 ih.2 (O.mistakeSign_mem t)
      (O.neg_one_lt_rawEdge_weight t) (O.rawEdge_weight_lt_one t)

/-- Every sample weight $w_{t,i}$ is strictly positive. -/
lemma weight_pos (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    0 < O.weight t i :=
  (weight_pos_and_sum O t).1 i

/-- Every sample weight $w_{t,i}$ is nonnegative. -/
lemma weight_nonneg (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    0 ≤ O.weight t i :=
  (O.weight_pos t i).le

/-- The sample weights $\vec{w}_t$ sum to $1$ at every iteration $t$. -/
@[simp, grind =] lemma sum_weight_eq_one (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    ∑ i, O.weight t i = 1 :=
  (weight_pos_and_sum O t).2

/-- Every sample weight $w_{t,i}$ is at most $1$. -/
lemma weight_le_one (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.weight t i ≤ 1 := by
  rw [← O.sum_weight_eq_one t]
  exact Finset.single_le_sum (fun j _ ↦ O.weight_nonneg t j) (Finset.mem_univ i)

/-- At every iteration $t \in \mathbb{N}$, the weight vector $\vec{w}_t$ is a discrete
probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_weight (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    IsProbDist (O.weight t) :=
  isProbDist_iff.mpr ⟨O.weight_nonneg t, O.sum_weight_eq_one t⟩

/-- Classic partition-function identity $Z_t = \sqrt{1 - r_t^2}$ (`main.tex:110`). -/
theorem partitionFn_eq_sqrt_one_sub_sq (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.partitionFn t = Real.sqrt (1 - O.edge t ^ 2) := by
  simpa [partitionFn_def, rawPartition_def, learningCoeff_def, rawCoeff_def, edge_def, rawEdge_def]
    using rawPartition_eq_sqrt (O.sum_weight_eq_one t) (O.mistakeSign_mem t)
      (O.neg_one_lt_rawEdge_weight t) (O.rawEdge_weight_lt_one t)

/-- Positivity of $1 - r_t^2$ at every iteration $t$. -/
lemma one_sub_edge_sq_pos (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    0 < 1 - O.edge t ^ 2 := by
  have hr0 : 0 < O.edge t := O.edge_pos' t
  have hr1 : O.edge t < 1 := O.edge_lt_one' t
  nlinarith

/-- Positivity of the partition function $Z_t > 0$ at every iteration $t$. -/
lemma partitionFn_pos (O : OptimalAdaBoostOrbit X) (t : ℕ) : 0 < O.partitionFn t := by
  rw [O.partitionFn_eq_sqrt_one_sub_sq t]
  exact Real.sqrt_pos.mpr (O.one_sub_edge_sq_pos t)

/-- Partition function $Z_t < 1$ at every iteration $t$. -/
lemma partitionFn_lt_one (O : OptimalAdaBoostOrbit X) (t : ℕ) : O.partitionFn t < 1 := by
  calc
    O.partitionFn t = Real.sqrt (1 - O.edge t ^ 2) := O.partitionFn_eq_sqrt_one_sub_sq t
    _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (O.one_sub_edge_sq_pos t).le
        (sub_lt_self 1 (sq_pos_of_pos (O.edge_pos' t)))
    _ = 1 := Real.sqrt_one

/-- Rational form of the AdaBoost weight update $w_{t+1,i} = \frac{w_{t,i}}{1 + \eta_{t,i} r_t}$
(`main.tex:109`). -/
theorem weight_succ_eq_div (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.weight (t + 1) i = O.weight t i / (1 + O.mistakeSign t i * O.edge t) := by
  simpa [weight_def, rawWeightSeq_succ, rawNextWeight_def, rawPartition_def, learningCoeff_def,
    rawCoeff_def, edge_def, rawEdge_def] using
    rawNextWeight_eq_div (O.sum_weight_eq_one t) (O.mistakeSign_mem t)
      (O.neg_one_lt_rawEdge_weight t) (O.rawEdge_weight_lt_one t) i

/-- Positivity of the denominator $1 + \eta_{t,i} r_t > 0$ at every iteration $t$. -/
lemma one_add_mistakeSign_mul_edge_pos (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : 0 < 1 + O.mistakeSign t i * O.edge t := by
  have hr0 : 0 < O.edge t := O.edge_pos' t
  have hr1 : O.edge t < 1 := O.edge_lt_one' t
  rcases O.mistakeSign_mem t i with h | h <;> rw [h] <;> linarith

/-- Every AdaBoost orbit has at least two training examples ($2 \le n$), because $n = 1$ forces
$r_0 = \eta_{0,0} \in \{1, -1\}$, contradicting $0 < r_0 < 1$. -/
lemma two_le_numExamples (O : OptimalAdaBoostOrbit X) : 2 ≤ O.numExamples := by
  by_contra! hlt
  have hn1 : O.numExamples = 1 := by
    have hpos := O.numExamples_pos
    omega
  have hsum1 : ∑ j : Fin O.numExamples, O.weight 0 j * O.mistakeSign 0 j =
      O.weight 0 ⟨0, O.numExamples_pos⟩ * O.mistakeSign 0 ⟨0, O.numExamples_pos⟩ := by
    refine Fintype.sum_eq_single (⟨0, O.numExamples_pos⟩ : Fin O.numExamples) fun j hj ↦ ?_
    exfalso
    apply hj
    ext
    have hjlt := j.isLt
    omega
  have hedge : O.edge 0 = O.mistakeSign 0 ⟨0, O.numExamples_pos⟩ := by
    rw [edge_def, hsum1, weight_zero]
    have hinv : (O.numExamples : ℝ)⁻¹ = 1 := by simp [hn1]
    rw [hinv, one_mul]
  rcases O.mistakeSign_mem 0 ⟨0, O.numExamples_pos⟩ with h | h
  · linarith [O.edge_lt_one' 0]
  · linarith [O.edge_pos' 0]

/-- Every sample weight $w_{t,i}$ is strictly less than $1$. -/
lemma weight_lt_one (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.weight t i < 1 := by
  have hn2 := O.two_le_numExamples
  have hex : ∃ j : Fin O.numExamples, j ≠ i := by
    by_cases h0 : i.1 = 0
    · refine ⟨⟨1, hn2⟩, fun h ↦ ?_⟩
      have hv := Fin.ext_iff.mp h
      simp [h0] at hv
    · refine ⟨⟨0, O.numExamples_pos⟩, fun h ↦ ?_⟩
      have hv := Fin.ext_iff.mp h
      exact h0 hv.symm
  rcases hex with ⟨j, hji⟩
  have hle : O.weight t i + O.weight t j ≤ 1 := by
    have hsub : ({i, j} : Finset (Fin O.numExamples)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ ↦ O.weight_nonneg t k)
    rw [Finset.sum_pair hji.symm, O.sum_weight_eq_one t] at hsum
    exact hsum
  linarith [O.weight_pos t j]

/-- Positivity of the learning coefficient $\alpha_t > 0$ at every iteration $t$. -/
lemma learningCoeff_pos (O : OptimalAdaBoostOrbit X) (t : ℕ) : 0 < O.learningCoeff t := by
  have hr0 : 0 < O.edge t := O.edge_pos' t
  have hr1 : O.edge t < 1 := O.edge_lt_one' t
  have hgt1 : 1 < (1 + O.edge t) / (1 - O.edge t) := by
    rw [one_lt_div (by linarith)]
    linarith
  rw [learningCoeff_def]
  exact mul_pos (by norm_num) (Real.log_pos hgt1)

/-- Nonnegativity of the learning coefficient $\alpha_t \ge 0$ at every iteration $t$. -/
lemma learningCoeff_nonneg (O : OptimalAdaBoostOrbit X) (t : ℕ) : 0 ≤ O.learningCoeff t :=
  (O.learningCoeff_pos t).le

/-- Elementary lower bound $r_t \le \alpha_t$ from $\log\frac{1+r}{1-r} \ge 2 r$
for $r \in (0, 1)$. -/
lemma edge_le_learningCoeff (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.edge t ≤ O.learningCoeff t := by
  set r := O.edge t
  have hr0 : 0 < r := O.edge_pos' t
  have hr1 : r < 1 := O.edge_lt_one' t
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hcont : ContinuousOn g (Set.Ico 0 1) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_)
      (continuous_const.mul continuous_id).continuousOn
    · refine Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn ?_
      rintro x ⟨hx0, _⟩
      exact ne_of_gt (by linarith)
    · refine Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn ?_
      rintro x ⟨_, hx1⟩
      exact ne_of_gt (by linarith)
  have hg_deriv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivAt g ((1 + x)⁻¹ * 1 - (1 - x)⁻¹ * -1 - 2) x := by
    rw [interior_Ico]
    rintro x ⟨hx0, hx1⟩
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
      · ext u
        simp
      · ring
    have h3 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 x := by
      convert (hasDerivAt_id x).const_mul (2 : ℝ) using 1 <;> norm_num
    have hlog1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + x)⁻¹ * 1) x :=
      (Real.hasDerivAt_log (by linarith : (1 + x) ≠ 0)).comp x h1
    have hlog2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((1 - x)⁻¹ * -1) x :=
      (Real.hasDerivAt_log (by linarith : (1 - x) ≠ 0)).comp x h2
    exact (hlog1.sub hlog2).sub h3
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ico (0 : ℝ) 1)) :=
    fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ deriv g x := by
    intro x hx
    rw [(hg_deriv x hx).deriv]
    rw [interior_Ico] at hx
    rcases hx with ⟨hx0, hx1⟩
    have hnum : (1 + x)⁻¹ * 1 - (1 - x)⁻¹ * -1 - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
      field_simp
      ring
    rw [hnum]
    positivity
  have hmono : MonotoneOn g (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont hdiff hderiv
  have hgr : g 0 ≤ g r := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨hr0.le, hr1⟩ hr0.le
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hgr
  dsimp [g] at hgr
  have hlog_div : Real.log ((1 + r) / (1 - r)) = Real.log (1 + r) - Real.log (1 - r) :=
    Real.log_div (by linarith) (by linarith)
  rw [learningCoeff_def, hlog_div]
  linarith

/-- Combined classifier $F_t(x) = \sum_{k=0}^t \alpha_k h_k(x)$ (`main.tex:105`). -/
noncomputable def combinedClassifier (O : OptimalAdaBoostOrbit X) (t : ℕ) (x : X) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), O.learningCoeff k * signVal (O.selectedHyp k x)

/-- Unfolding lemma for `OptimalAdaBoostOrbit.combinedClassifier`. -/
lemma combinedClassifier_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (x : X) :
    O.combinedClassifier t x =
      ∑ k ∈ Finset.range (t + 1), O.learningCoeff k * signVal (O.selectedHyp k x) := rfl

@[simp, grind =] lemma combinedClassifier_zero (O : OptimalAdaBoostOrbit X) (x : X) :
    O.combinedClassifier 0 x = O.learningCoeff 0 * signVal (O.selectedHyp 0 x) := by
  simp [combinedClassifier_def]

@[simp, grind =] lemma combinedClassifier_succ (O : OptimalAdaBoostOrbit X) (t : ℕ) (x : X) :
    O.combinedClassifier (t + 1) x =
      O.combinedClassifier t x + O.learningCoeff (t + 1) * signVal (O.selectedHyp (t + 1) x) := by
  simp [combinedClassifier_def, Finset.sum_range_succ]

/-- Margin $\mathrm{mar}_{t,i} = y_i F_t(x_i)$ of training example $i$ at iteration $t$
(`main.tex:113–115`). -/
noncomputable def margin (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) : ℝ :=
  signVal (O.labels i) * O.combinedClassifier t (O.features i)

/-- Unfolding lemma for `OptimalAdaBoostOrbit.margin`. -/
lemma margin_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.margin t i = signVal (O.labels i) * O.combinedClassifier t (O.features i) := rfl

/-- Margin expansion $\mathrm{mar}_{t,i} = \sum_{k=0}^t \eta_{k,i} \alpha_k$ (`main.tex:113`). -/
lemma margin_eq_sum_mistakeSign_mul_learningCoeff (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.margin t i =
      ∑ k ∈ Finset.range (t + 1), O.mistakeSign k i * O.learningCoeff k := by
  rw [margin_def, combinedClassifier_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mistakeSign_def]
  ring

@[simp, grind =] lemma margin_zero (O : OptimalAdaBoostOrbit X) (i : Fin O.numExamples) :
    O.margin 0 i = O.mistakeSign 0 i * O.learningCoeff 0 := by
  simp [margin_eq_sum_mistakeSign_mul_learningCoeff]

@[simp, grind =] lemma margin_succ (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.margin (t + 1) i =
      O.margin t i + O.mistakeSign (t + 1) i * O.learningCoeff (t + 1) := by
  simp [margin_eq_sum_mistakeSign_mul_learningCoeff, Finset.sum_range_succ]

/-- Normalization constant $A_t = \sum_{k=0}^t \alpha_k$ (`main.tex:232`). -/
noncomputable def normConst (O : OptimalAdaBoostOrbit X) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), O.learningCoeff k

/-- Unfolding lemma for `OptimalAdaBoostOrbit.normConst`. -/
lemma normConst_def (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.normConst t = ∑ k ∈ Finset.range (t + 1), O.learningCoeff k := rfl

@[simp, grind =] lemma normConst_zero (O : OptimalAdaBoostOrbit X) :
    O.normConst 0 = O.learningCoeff 0 := by
  simp [normConst_def]

@[simp, grind =] lemma normConst_succ (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.normConst (t + 1) = O.normConst t + O.learningCoeff (t + 1) := by
  simp [normConst_def, Finset.sum_range_succ]

/-- Strict positivity $A_t > 0$ at every iteration $t$. -/
lemma normConst_pos (O : OptimalAdaBoostOrbit X) (t : ℕ) : 0 < O.normConst t := by
  rw [normConst_def]
  exact Finset.sum_pos (fun k _ ↦ O.learningCoeff_pos k)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩

/-- Strict monotonicity of $t \mapsto A_t$. -/
lemma normConst_strictMono (O : OptimalAdaBoostOrbit X) : StrictMono O.normConst :=
  strictMono_nat_of_lt_succ fun t ↦ by
    rw [O.normConst_succ t]
    linarith [O.learningCoeff_pos (t + 1)]

/-- Normalized margin $\overline{\mathrm{mar}}_{t,i} = \mathrm{mar}_{t,i} / A_t$
(`main.tex:230`). -/
noncomputable def normMargin (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : ℝ :=
  O.margin t i / O.normConst t

/-- Unfolding lemma for `OptimalAdaBoostOrbit.normMargin`. -/
lemma normMargin_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.normMargin t i = O.margin t i / O.normConst t := rfl

/-- Boundedness $|\overline{\mathrm{mar}}_{t,i}| \le 1$ (`main.tex:274`). -/
lemma abs_normMargin_le_one (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) : |O.normMargin t i| ≤ 1 := by
  rw [normMargin_def, abs_div, abs_of_pos (O.normConst_pos t),
    div_le_one (O.normConst_pos t), O.margin_eq_sum_mistakeSign_mul_learningCoeff t i,
    O.normConst_def t]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [abs_mul, O.abs_mistakeSign k i, one_mul, abs_of_pos (O.learningCoeff_pos k)]

/-- Range bound $-1 \le \overline{\mathrm{mar}}_{t,i} \le 1$. -/
lemma normMargin_mem_Icc (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    O.normMargin t i ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (O.abs_normMargin_le_one t i)

/-- Normalized classifier $f_t(x) = F_t(x) / A_t$ (`main.tex:237`). -/
noncomputable def normClassifier (O : OptimalAdaBoostOrbit X) (t : ℕ) (x : X) : ℝ :=
  O.combinedClassifier t x / O.normConst t

/-- Unfolding lemma for `OptimalAdaBoostOrbit.normClassifier`. -/
lemma normClassifier_def (O : OptimalAdaBoostOrbit X) (t : ℕ) (x : X) :
    O.normClassifier t x = O.combinedClassifier t x / O.normConst t := rfl

/-- Relation $\overline{\mathrm{mar}}_{t,i} = y_i f_t(x_i)$ (`main.tex:415`). -/
lemma normMargin_eq_signVal_mul_normClassifier (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.normMargin t i = signVal (O.labels i) * O.normClassifier t (O.features i) := by
  rw [normMargin_def, margin_def, normClassifier_def, mul_div_assoc]

/-- Relation $f_t(x_i) = y_i \overline{\mathrm{mar}}_{t,i}$ on training features. -/
lemma normClassifier_features_eq (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.normClassifier t (O.features i) = signVal (O.labels i) * O.normMargin t i := by
  rw [O.normMargin_eq_signVal_mul_normClassifier t i, ← mul_assoc, ← sq, signVal_sq, one_mul]

/-- Boundedness $|f_t(x)| \le 1$ at every feature point $x \in X$. -/
lemma abs_normClassifier_le_one (O : OptimalAdaBoostOrbit X) (t : ℕ) (x : X) :
    |O.normClassifier t x| ≤ 1 := by
  rw [normClassifier_def, abs_div, abs_of_pos (O.normConst_pos t),
    div_le_one (O.normConst_pos t), combinedClassifier_def, O.normConst_def t]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [abs_mul, abs_of_pos (O.learningCoeff_pos k), abs_signVal, mul_one]

/-- Expected unnormalized margin $\mathbb{E}_{\vec{w}_{t+1}}[\mathrm{mar}_t]$
(`main.tex:152`). -/
noncomputable def expectedMargin (O : OptimalAdaBoostOrbit X) (t : ℕ) : ℝ :=
  ∑ i, O.weight (t + 1) i * O.margin t i

/-- Unfolding lemma for `OptimalAdaBoostOrbit.expectedMargin`. -/
lemma expectedMargin_def (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.expectedMargin t = ∑ i, O.weight (t + 1) i * O.margin t i := rfl

/-- Expected normalized margin $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t] =
A_t^{-1} \mathbb{E}_{\vec{w}_{t+1}}[\mathrm{mar}_t]$ (`main.tex:277, 286`). -/
noncomputable def expectedNormMargin (O : OptimalAdaBoostOrbit X) (t : ℕ) : ℝ :=
  ∑ i, O.weight (t + 1) i * O.normMargin t i

/-- Unfolding lemma for `OptimalAdaBoostOrbit.expectedNormMargin`. -/
lemma expectedNormMargin_def (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.expectedNormMargin t = ∑ i, O.weight (t + 1) i * O.normMargin t i := rfl

lemma expectedNormMargin_eq_expectedMargin_div (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    O.expectedNormMargin t = O.expectedMargin t / O.normConst t := by
  rw [expectedNormMargin_def, expectedMargin_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normMargin_def, mul_div_assoc]

/-- Boundedness $|\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t]| \le 1$. -/
lemma abs_expectedNormMargin_le_one (O : OptimalAdaBoostOrbit X) (t : ℕ) :
    |O.expectedNormMargin t| ≤ 1 := by
  rw [expectedNormMargin_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i, |O.weight (t + 1) i * O.normMargin t i|
        = ∑ i, O.weight (t + 1) i * |O.normMargin t i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_pos (O.weight_pos (t + 1) i)]
    _ ≤ ∑ i, O.weight (t + 1) i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (O.abs_normMargin_le_one t i)
            (O.weight_nonneg (t + 1) i)
    _ = 1 := by simp [O.sum_weight_eq_one (t + 1)]

/-- Closed-form unnormalized weight formula
$w_{t+1,i} = \frac{1}{n} \prod_{k=0}^t \frac{e^{-\eta_{k,i} \alpha_k}}{Z_k}$. -/
lemma weight_succ_eq_inv_card_mul_prod (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    O.weight (t + 1) i = (O.numExamples : ℝ)⁻¹ *
      ∏ k ∈ Finset.range (t + 1),
        (Real.exp (-O.mistakeSign k i * O.learningCoeff k) / O.partitionFn k) := by
  induction t with
  | zero =>
    rw [O.weight_succ_eq_exp_div 0 i, O.weight_zero i, Finset.prod_range_one]
    ring
  | succ t ih =>
    rw [O.weight_succ_eq_exp_div (t + 1) i, ih,
      Finset.prod_range_succ
        (fun k ↦ Real.exp (-O.mistakeSign k i * O.learningCoeff k) / O.partitionFn k) (t + 1)]
    ring

/-- Equation (1) (`\label{eqn:info_content}`, `main.tex:162–164`):
$$-\log w_{t+1,i} = \log n + \mathrm{mar}_{t,i} + \sum_{k=0}^t \log Z_k.$$ -/
theorem neg_log_weight_succ (O : OptimalAdaBoostOrbit X) (t : ℕ) (i : Fin O.numExamples) :
    -Real.log (O.weight (t + 1) i) =
      Real.log O.numExamples + O.margin t i +
        ∑ k ∈ Finset.range (t + 1), Real.log (O.partitionFn k) := by
  have hn_pos : (0 : ℝ) < O.numExamples := Nat.cast_pos.mpr O.numExamples_pos
  have hterm_pos : ∀ k ∈ Finset.range (t + 1),
      Real.exp (-O.mistakeSign k i * O.learningCoeff k) / O.partitionFn k ≠ 0 :=
    fun k _ ↦ div_ne_zero (Real.exp_pos _).ne' (O.partitionFn_pos k).ne'
  rw [O.weight_succ_eq_inv_card_mul_prod t i,
    Real.log_mul (inv_pos.mpr hn_pos).ne' (Finset.prod_ne_zero_iff.mpr hterm_pos),
    Real.log_inv, Real.log_prod hterm_pos]
  have hlog_sum : ∑ k ∈ Finset.range (t + 1),
      Real.log (Real.exp (-O.mistakeSign k i * O.learningCoeff k) / O.partitionFn k) =
      -O.margin t i - ∑ k ∈ Finset.range (t + 1), Real.log (O.partitionFn k) := by
    have hsplit : ∑ k ∈ Finset.range (t + 1),
        Real.log (Real.exp (-O.mistakeSign k i * O.learningCoeff k) / O.partitionFn k) =
        ∑ k ∈ Finset.range (t + 1),
          (-O.mistakeSign k i * O.learningCoeff k - Real.log (O.partitionFn k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.log_div (Real.exp_pos _).ne' (O.partitionFn_pos k).ne', Real.log_exp]
    rw [hsplit, Finset.sum_sub_distrib, O.margin_eq_sum_mistakeSign_mul_learningCoeff t i,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlog_sum]
  ring

/-- Equation (1) written directly with $\frac{1}{2} \log(1 - r_k^2)$ in place of $\log Z_k$. -/
theorem neg_log_weight_succ_eq_half_log (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i : Fin O.numExamples) :
    -Real.log (O.weight (t + 1) i) =
      Real.log O.numExamples + O.margin t i +
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * Real.log (1 - O.edge k ^ 2) := by
  rw [O.neg_log_weight_succ t i]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [O.partitionFn_eq_sqrt_one_sub_sq k, Real.log_sqrt (O.one_sub_edge_sq_pos k).le]
  ring

/-- Margin comparison between two training examples in terms of sample weights:
$\mathrm{mar}_{t,i} \le \mathrm{mar}_{t,j} \iff w_{t+1,j} \le w_{t+1,i}$. -/
lemma margin_le_margin_iff_weight_le (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i j : Fin O.numExamples) :
    O.margin t i ≤ O.margin t j ↔ O.weight (t + 1) j ≤ O.weight (t + 1) i := by
  have hi := O.neg_log_weight_succ t i
  have hj := O.neg_log_weight_succ t j
  have hlog : O.margin t i ≤ O.margin t j ↔
      Real.log (O.weight (t + 1) j) ≤ Real.log (O.weight (t + 1) i) := by
    constructor <;> intro h <;> linarith
  exact hlog.trans (Real.log_le_log_iff (O.weight_pos (t + 1) j) (O.weight_pos (t + 1) i))

/-- Strict margin comparison in terms of sample weights:
$\mathrm{mar}_{t,i} < \mathrm{mar}_{t,j} \iff w_{t+1,j} < w_{t+1,i}$. -/
lemma margin_lt_margin_iff_weight_lt (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i j : Fin O.numExamples) :
    O.margin t i < O.margin t j ↔ O.weight (t + 1) j < O.weight (t + 1) i := by
  have hi := O.neg_log_weight_succ t i
  have hj := O.neg_log_weight_succ t j
  have hlog : O.margin t i < O.margin t j ↔
      Real.log (O.weight (t + 1) j) < Real.log (O.weight (t + 1) i) := by
    constructor <;> intro h <;> linarith
  exact hlog.trans (Real.log_lt_log_iff (O.weight_pos (t + 1) j) (O.weight_pos (t + 1) i))

/-- Normalized margin comparison in terms of sample weights:
$\overline{\mathrm{mar}}_{t,i} \le \overline{\mathrm{mar}}_{t,j} \iff w_{t+1,j} \le w_{t+1,i}$. -/
lemma normMargin_le_normMargin_iff_weight_le (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i j : Fin O.numExamples) :
    O.normMargin t i ≤ O.normMargin t j ↔ O.weight (t + 1) j ≤ O.weight (t + 1) i := by
  rw [normMargin_def, normMargin_def, div_le_div_iff_of_pos_right (O.normConst_pos t)]
  exact O.margin_le_margin_iff_weight_le t i j

/-- Strict normalized margin comparison in terms of sample weights:
$\overline{\mathrm{mar}}_{t,i} < \overline{\mathrm{mar}}_{t,j} \iff w_{t+1,j} < w_{t+1,i}$. -/
lemma normMargin_lt_normMargin_iff_weight_lt (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i j : Fin O.numExamples) :
    O.normMargin t i < O.normMargin t j ↔ O.weight (t + 1) j < O.weight (t + 1) i := by
  rw [normMargin_def, normMargin_def, div_lt_div_iff_of_pos_right (O.normConst_pos t)]
  exact O.margin_lt_margin_iff_weight_lt t i j

/-- Exact weight ratio identity $\frac{w_{t+1,j}}{w_{t+1,i}} =
\exp(\mathrm{mar}_{t,i} - \mathrm{mar}_{t,j})$. -/
lemma weight_succ_div_weight_succ (O : OptimalAdaBoostOrbit X) (t : ℕ)
    (i j : Fin O.numExamples) :
    O.weight (t + 1) j / O.weight (t + 1) i = Real.exp (O.margin t i - O.margin t j) := by
  have hi := O.neg_log_weight_succ t i
  have hj := O.neg_log_weight_succ t j
  have hdiff : O.margin t i - O.margin t j =
      Real.log (O.weight (t + 1) j / O.weight (t + 1) i) := by
    rw [Real.log_div (O.weight_pos (t + 1) j).ne' (O.weight_pos (t + 1) i).ne']
    linarith
  rw [hdiff, Real.exp_log (div_pos (O.weight_pos (t + 1) j) (O.weight_pos (t + 1) i))]

/-- Constructs an `OptimalAdaBoostOrbit` from an explicit weight sequence `w` satisfying the
rational update $w_{t+1,i} = w_{t,i} / (1 + \eta_{t,i} r_t)$, proving inductively that `w`
coincides with `OptimalAdaBoostOrbit.weight`. -/
noncomputable def ofRationalUpdate (n : ℕ) (hn : 0 < n) (x : Fin n → X) (y : Fin n → Bool)
    (H : Set (X → Bool)) (sel : ℕ → X → Bool) (w : ℕ → Fin n → ℝ)
    (hw0 : ∀ i, w 0 i = (n : ℝ)⁻¹)
    (hsum : ∀ t, ∑ i, w t i = 1)
    (hsel : ∀ t, sel t ∈ H)
    (hopt : ∀ t, ∀ h ∈ H,
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y h x i) ≤
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i))
    (hr0 : ∀ t, 0 < ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i)
    (hr1 : ∀ t, ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i < 1)
    (hwstep : ∀ t i, w (t + 1) i = w t i / (1 +
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i *
        (∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j))) :
    OptimalAdaBoostOrbit X :=
  have hw_eq : ∀ t i,
      rawWeightSeq n (fun k ↦ Papers.arxiv_2210_07808.mistakeSign y (sel k) x) t i = w t i := by
    intro t
    induction t with
    | zero =>
      intro i
      rw [rawWeightSeq_zero, hw0 i]
    | succ t ih =>
      intro i
      have hwt : rawWeightSeq n (fun k ↦ Papers.arxiv_2210_07808.mistakeSign y (sel k) x) t =
          w t := funext ih
      rw [rawWeightSeq_succ, hwt]
      have hedge0 : -1 < rawEdge (w t) (Papers.arxiv_2210_07808.mistakeSign y (sel t) x) := by
        rw [rawEdge_def]
        linarith [hr0 t]
      have hedge1 : rawEdge (w t) (Papers.arxiv_2210_07808.mistakeSign y (sel t) x) < 1 := by
        rw [rawEdge_def]
        exact hr1 t
      rw [rawNextWeight_eq_div (hsum t)
        (Papers.arxiv_2210_07808.mistakeSign_mem y (sel t) x) hedge0 hedge1 i,
        rawEdge_def, hwstep t i]
  { numExamples := n
    numExamples_pos := hn
    features := x
    labels := y
    hypotheses := H
    selectedHyp := sel
    selectedHyp_mem := hsel
    selectedHyp_optimal := fun t h hh ↦ by
      have hwt : rawWeightSeq n (fun k ↦ Papers.arxiv_2210_07808.mistakeSign y (sel k) x) t =
          w t := funext (hw_eq t)
      rw [hwt, rawEdge_def, rawEdge_def]
      exact hopt t h hh
    edge_pos := fun t ↦ by
      have hwt : rawWeightSeq n (fun k ↦ Papers.arxiv_2210_07808.mistakeSign y (sel k) x) t =
          w t := funext (hw_eq t)
      rw [hwt, rawEdge_def]
      exact hr0 t
    edge_lt_one := fun t ↦ by
      have hwt : rawWeightSeq n (fun k ↦ Papers.arxiv_2210_07808.mistakeSign y (sel k) x) t =
          w t := funext (hw_eq t)
      rw [hwt, rawEdge_def]
      exact hr1 t }

/-- Weight recovery lemma for an orbit constructed via `ofRationalUpdate`. -/
lemma weight_ofRationalUpdate {n : ℕ} {hn : 0 < n} {x : Fin n → X} {y : Fin n → Bool}
    {H : Set (X → Bool)} {sel : ℕ → X → Bool} {w : ℕ → Fin n → ℝ}
    {hw0 : ∀ i, w 0 i = (n : ℝ)⁻¹}
    {hsum : ∀ t, ∑ i, w t i = 1}
    {hsel : ∀ t, sel t ∈ H}
    {hopt : ∀ t, ∀ h ∈ H,
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y h x i) ≤
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i)}
    {hr0 : ∀ t, 0 < ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i}
    {hr1 : ∀ t, ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i < 1}
    {hwstep : ∀ t i, w (t + 1) i = w t i / (1 +
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i *
        (∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j))}
    (t : ℕ) (i : Fin n) :
    (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).weight t i = w t i := by
  induction t generalizing i with
  | zero =>
    change (n : ℝ)⁻¹ = w 0 i
    exact (hw0 i).symm
  | succ t ih =>
    have hsucc :=
      (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).weight_succ_eq_div t i
    have hedge : (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).edge t =
        ∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j := by
      rw [edge_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih j]
      rfl
    rw [hsucc, ih i, hedge, hwstep t i]
    rfl

/-- Sample-size projection lemma for an orbit constructed via `ofRationalUpdate`. -/
lemma numExamples_ofRationalUpdate {n : ℕ} {hn : 0 < n} {x : Fin n → X} {y : Fin n → Bool}
    {H : Set (X → Bool)} {sel : ℕ → X → Bool} {w : ℕ → Fin n → ℝ}
    {hw0 : ∀ i, w 0 i = (n : ℝ)⁻¹}
    {hsum : ∀ t, ∑ i, w t i = 1}
    {hsel : ∀ t, sel t ∈ H}
    {hopt : ∀ t, ∀ h ∈ H,
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y h x i) ≤
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i)}
    {hr0 : ∀ t, 0 < ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i}
    {hr1 : ∀ t, ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i < 1}
    {hwstep : ∀ t i, w (t + 1) i = w t i / (1 +
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i *
        (∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j))} :
    (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).numExamples = n := rfl

/-- Feature-map projection lemma for an orbit constructed via `ofRationalUpdate`. -/
lemma features_ofRationalUpdate {n : ℕ} {hn : 0 < n} {x : Fin n → X} {y : Fin n → Bool}
    {H : Set (X → Bool)} {sel : ℕ → X → Bool} {w : ℕ → Fin n → ℝ}
    {hw0 : ∀ i, w 0 i = (n : ℝ)⁻¹}
    {hsum : ∀ t, ∑ i, w t i = 1}
    {hsel : ∀ t, sel t ∈ H}
    {hopt : ∀ t, ∀ h ∈ H,
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y h x i) ≤
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i)}
    {hr0 : ∀ t, 0 < ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i}
    {hr1 : ∀ t, ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i < 1}
    {hwstep : ∀ t i, w (t + 1) i = w t i / (1 +
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i *
        (∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j))} :
    (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).features = x := rfl

/-- Label-map projection lemma for an orbit constructed via `ofRationalUpdate`. -/
lemma labels_ofRationalUpdate {n : ℕ} {hn : 0 < n} {x : Fin n → X} {y : Fin n → Bool}
    {H : Set (X → Bool)} {sel : ℕ → X → Bool} {w : ℕ → Fin n → ℝ}
    {hw0 : ∀ i, w 0 i = (n : ℝ)⁻¹}
    {hsum : ∀ t, ∑ i, w t i = 1}
    {hsel : ∀ t, sel t ∈ H}
    {hopt : ∀ t, ∀ h ∈ H,
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y h x i) ≤
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i)}
    {hr0 : ∀ t, 0 < ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i}
    {hr1 : ∀ t, ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i < 1}
    {hwstep : ∀ t i, w (t + 1) i = w t i / (1 +
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i *
        (∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j))} :
    (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).labels = y := rfl

/-- Hypothesis-class projection lemma for an orbit constructed via `ofRationalUpdate`. -/
lemma hypotheses_ofRationalUpdate {n : ℕ} {hn : 0 < n} {x : Fin n → X} {y : Fin n → Bool}
    {H : Set (X → Bool)} {sel : ℕ → X → Bool} {w : ℕ → Fin n → ℝ}
    {hw0 : ∀ i, w 0 i = (n : ℝ)⁻¹}
    {hsum : ∀ t, ∑ i, w t i = 1}
    {hsel : ∀ t, sel t ∈ H}
    {hopt : ∀ t, ∀ h ∈ H,
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y h x i) ≤
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i)}
    {hr0 : ∀ t, 0 < ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i}
    {hr1 : ∀ t, ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i < 1}
    {hwstep : ∀ t i, w (t + 1) i = w t i / (1 +
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i *
        (∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j))} :
    (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).hypotheses = H := rfl

/-- Selected-hypothesis projection lemma for an orbit constructed via `ofRationalUpdate`. -/
lemma selectedHyp_ofRationalUpdate {n : ℕ} {hn : 0 < n} {x : Fin n → X} {y : Fin n → Bool}
    {H : Set (X → Bool)} {sel : ℕ → X → Bool} {w : ℕ → Fin n → ℝ}
    {hw0 : ∀ i, w 0 i = (n : ℝ)⁻¹}
    {hsum : ∀ t, ∑ i, w t i = 1}
    {hsel : ∀ t, sel t ∈ H}
    {hopt : ∀ t, ∀ h ∈ H,
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y h x i) ≤
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i)}
    {hr0 : ∀ t, 0 < ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i}
    {hr1 : ∀ t, ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i < 1}
    {hwstep : ∀ t i, w (t + 1) i = w t i / (1 +
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i *
        (∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j))} :
    (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).selectedHyp = sel := rfl

/-- Mistake-sign recovery lemma for an orbit constructed via `ofRationalUpdate`. -/
lemma mistakeSign_ofRationalUpdate {n : ℕ} {hn : 0 < n} {x : Fin n → X} {y : Fin n → Bool}
    {H : Set (X → Bool)} {sel : ℕ → X → Bool} {w : ℕ → Fin n → ℝ}
    {hw0 : ∀ i, w 0 i = (n : ℝ)⁻¹}
    {hsum : ∀ t, ∑ i, w t i = 1}
    {hsel : ∀ t, sel t ∈ H}
    {hopt : ∀ t, ∀ h ∈ H,
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y h x i) ≤
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i)}
    {hr0 : ∀ t, 0 < ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i}
    {hr1 : ∀ t, ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i < 1}
    {hwstep : ∀ t i, w (t + 1) i = w t i / (1 +
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i *
        (∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j))}
    (t : ℕ) (i : Fin n) :
    (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).mistakeSign t i =
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i := rfl

/-- Edge recovery lemma for an orbit constructed via `ofRationalUpdate`. -/
lemma edge_ofRationalUpdate {n : ℕ} {hn : 0 < n} {x : Fin n → X} {y : Fin n → Bool}
    {H : Set (X → Bool)} {sel : ℕ → X → Bool} {w : ℕ → Fin n → ℝ}
    {hw0 : ∀ i, w 0 i = (n : ℝ)⁻¹}
    {hsum : ∀ t, ∑ i, w t i = 1}
    {hsel : ∀ t, sel t ∈ H}
    {hopt : ∀ t, ∀ h ∈ H,
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y h x i) ≤
      (∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i)}
    {hr0 : ∀ t, 0 < ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i}
    {hr1 : ∀ t, ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i < 1}
    {hwstep : ∀ t i, w (t + 1) i = w t i / (1 +
      Papers.arxiv_2210_07808.mistakeSign y (sel t) x i *
        (∑ j, w t j * Papers.arxiv_2210_07808.mistakeSign y (sel t) x j))}
    (t : ℕ) :
    (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).edge t =
      ∑ i, w t i * Papers.arxiv_2210_07808.mistakeSign y (sel t) x i := by
  rw [edge_def]
  change (∑ i : Fin n,
    (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).weight t i *
      (ofRationalUpdate n hn x y H sel w hw0 hsum hsel hopt hr0 hr1 hwstep).mistakeSign t i) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weight_ofRationalUpdate t i, mistakeSign_ofRationalUpdate t i]

end OptimalAdaBoostOrbit

end Papers.arxiv_2210_07808
