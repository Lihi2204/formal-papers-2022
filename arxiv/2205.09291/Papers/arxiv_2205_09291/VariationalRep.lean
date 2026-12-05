module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2205_09291.ReinforcedModel

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Controlled Stochastic Systems and Variational Representation

This module formalizes the discrete-time controlled reinforced stochastic systems and the
finite-time variational representation from Section 2 of Budhiraja and
Waterbury (`arXiv:2205.09291v1`):

1. **Discrete empirical trajectories (`eq:barlnk`)**: `pathPrefix`, `discreteEmp`, and the recursive
   update law `discreteEmp_succ` along with `l1Dist_discreteEmp_succ_le` and regularity lemmas.
2. **Controlled chains (`Θ^n`) and feedback policies**: `IsControlledChain` characterizing an
   adapted `Fin d`-valued trajectory `Y : Fin (n + 1) → Ω → Fin d` driven by control measures
   `μ : Fin n → Ω → ProbabilityMeasure (Fin d)` on an arbitrary probability space `(Ω, P)`,
   together with `FeedbackPolicy`, the canonical finite-horizon path law `controlledPathLaw`, the
   reinforced policy `reinforcedPolicy`, and `IsReinforcedChain.isControlledChain`.
3. **Chain rule and variational representation (`eq:varrep`)**: `controlledCost`, the finite-horizon
   relative-entropy chain rule `klDiv_controlledPathLaw`, the lower bound
   `le_controlledCost_of_isControlledChain` via Donsker–Varadhan duality and conditional Jensen's
   inequality, exact attainment `exists_isControlledChain_eq_neg_inv_log` via the Gibbs tilted law,
   and the combined representations `variational_rep` and `variational_rep_feedback`.

## Main declarations

- `Papers.arxiv_2205_09291.pathPrefix`, `discreteEmp`, `discreteEmp_succ`,
  `l1Dist_discreteEmp_succ_le`
- `Papers.arxiv_2205_09291.IsControlledChain`, `FeedbackPolicy`, `controlledWeight`,
  `controlledPathLaw`, `isControlledChain_controlledPathLaw`, `reinforcedPolicy`
- `Papers.arxiv_2205_09291.controlledCost`, `klDiv_controlledPathLaw`,
  `toReal_klDiv_controlledPathLaw_reinforced`, `le_controlledCost_of_isControlledChain`,
  `exists_isControlledChain_eq_neg_inv_log`, `variational_rep`, `variational_rep_feedback`

## Source correspondence

- Section 2:
  - Controlled empirical system: `discreteEmp`, `discreteEmp_succ`,
    `IsControlledChain`, `FeedbackPolicy`, `controlledPathLaw`.
  - Variational representation: `controlledCost`,
    `le_controlledCost_of_isControlledChain`, `exists_isControlledChain_eq_neg_inv_log`,
    `variational_rep`, `variational_rep_feedback`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_09291

/-! ### 1. Path Prefixes and Discrete-Time Empirical Sequence (`eq:barlnk`) -/

section DiscreteEmpirical

variable {d : ℕ}

/-- Prefix restriction of `w : Fin (n + 1) → Fin d` to indices `0, ..., m` (`m ≤ n`). -/
def pathPrefix {n : ℕ} (w : Fin (n + 1) → Fin d) (m : ℕ) (hm : m ≤ n) : Fin (m + 1) → Fin d :=
  fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩

/-- Unfolding formula for `pathPrefix`. -/
lemma pathPrefix_def {n : ℕ} (w : Fin (n + 1) → Fin d) (m : ℕ) (hm : m ≤ n) :
    pathPrefix w m hm = fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩ := rfl

/-- Pointwise evaluation of `pathPrefix`. -/
@[simp]
lemma pathPrefix_apply {n : ℕ} (w : Fin (n + 1) → Fin d) (m : ℕ) (hm : m ≤ n) (i : Fin (m + 1)) :
    pathPrefix w m hm i = w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩ := rfl

/-- Restricting a path `w : Fin (n + 1) → Fin d` to length `n` recovers `w`. -/
@[simp]
lemma pathPrefix_self {n : ℕ} (w : Fin (n + 1) → Fin d) : pathPrefix w n le_rfl = w := by
  ext i; rfl

/-- Restricting a prefix twice agrees with restricting directly to the shorter horizon. -/
lemma pathPrefix_pathPrefix {n : ℕ} (w : Fin (n + 1) → Fin d) {l m : ℕ} (hl : l ≤ m) (hm : m ≤ n) :
    pathPrefix (pathPrefix w m hm) l hl = pathPrefix w l (hl.trans hm) := by ext i; rfl

/-- Restricting a one-step extension `Fin (n + 2) → Fin d` to length `n` keeps `castSucc`. -/
lemma pathPrefix_succ_self {n : ℕ} (w : Fin (n + 2) → Fin d) :
    pathPrefix w n (Nat.le_succ n) = fun i : Fin (n + 1) ↦ w i.castSucc := by ext i; rfl

/-- Discrete-time empirical measure `L̄^{n, k+1}` along `y : Fin (n + 1) → Fin d`, clamped at `n`
for `k ≥ n`. -/
noncomputable def discreteEmp {n : ℕ} (y : Fin (n + 1) → Fin d) (k : ℕ) :
    ProbabilityMeasure (Fin d) :=
  TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (min k n + 1) ↦
    y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ (min_le_right k n))⟩)

/-- Unfolding formula for `discreteEmp`. -/
lemma discreteEmp_def {n : ℕ} (y : Fin (n + 1) → Fin d) (k : ℕ) :
    discreteEmp y k = TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (min k n + 1) ↦
      y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ (min_le_right k n))⟩) := rfl

/-- For `k ≤ n`, `discreteEmp y k` equals the empirical measure of `pathPrefix y k hk`. -/
lemma discreteEmp_of_le {n : ℕ} (y : Fin (n + 1) → Fin d) {k : ℕ} (hk : k ≤ n) :
    discreteEmp y k = TauCeti.Probability.empiricalMeasureOfFintype (pathPrefix y k hk) := by
  refine ext_probVec fun x ↦ ?_
  rw [discreteEmp_def, probVec_empiricalMeasureOfFintype, probVec_empiricalMeasureOfFintype,
    Fintype.card_fin, Fintype.card_fin,
    show ((min k n + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) by congr 1; omega]
  congr 1; exact Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv _ _ fun _ ↦ rfl

/-- For `k ≥ n`, `discreteEmp y k` stabilizes at `empiricalMeasureOfFintype y`. -/
lemma discreteEmp_of_ge {n : ℕ} (y : Fin (n + 1) → Fin d) {k : ℕ} (hk : n ≤ k) :
    discreteEmp y k = TauCeti.Probability.empiricalMeasureOfFintype y := by
  refine ext_probVec fun x ↦ ?_
  rw [discreteEmp_def, probVec_empiricalMeasureOfFintype, probVec_empiricalMeasureOfFintype,
    Fintype.card_fin, Fintype.card_fin,
    show ((min k n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) by congr 1; omega]
  congr 1; exact Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv _ _ fun _ ↦ rfl

/-- At `k = n`, `discreteEmp y n` equals `empiricalMeasureOfFintype y`. -/
@[simp]
lemma discreteEmp_self {n : ℕ} (y : Fin (n + 1) → Fin d) :
    discreteEmp y n = TauCeti.Probability.empiricalMeasureOfFintype y := discreteEmp_of_ge y le_rfl

/-- Point-mass vector formula for `discreteEmp y k` when `k ≤ n`. -/
lemma probVec_discreteEmp_of_le {n : ℕ} (y : Fin (n + 1) → Fin d) {k : ℕ} (hk : k ≤ n) (x : Fin d) :
    probVec (discreteEmp y k) x = ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k + 1),
      if y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hk)⟩ = x then 1 else 0 := by
  rw [discreteEmp_of_le y hk, probVec_empiricalMeasureOfFintype, Fintype.card_fin]; rfl

/-- At `k = 0`, `probVec (discreteEmp y 0) x` is the Kronecker delta at `y 0`. -/
lemma probVec_discreteEmp_zero {n : ℕ} (y : Fin (n + 1) → Fin d) (x : Fin d) :
    probVec (discreteEmp y 0) x = if y 0 = x then 1 else 0 := by
  rw [probVec_discreteEmp_of_le y (Nat.zero_le n) x]; simp

/-- At `k = 0`, `discreteEmp y 0` is the Dirac measure at `y 0`. -/
@[simp]
lemma discreteEmp_zero {n : ℕ} (y : Fin (n + 1) → Fin d) :
    discreteEmp y 0 = ⟨Measure.dirac (y 0), inferInstance⟩ := by
  refine ext_probVec fun x ↦ ?_
  rw [probVec_discreteEmp_zero, probVec_dirac]; simp only [eq_comm]

/-- Recursive update law for `discreteEmp` (`eq:barlnk`): for `k < n`,
`L̄^{n, k+2} = L̄^{n, k+1} + (k + 2)⁻¹ (δ_{y_{k+1}} - L̄^{n, k+1})`. -/
theorem discreteEmp_succ {n : ℕ} (y : Fin (n + 1) → Fin d) {k : ℕ} (hk : k < n) (x : Fin d) :
    probVec (discreteEmp y (k + 1)) x = probVec (discreteEmp y k) x + ((k + 2 : ℕ) : ℝ)⁻¹ *
      ((if y ⟨k + 1, Nat.succ_lt_succ hk⟩ = x then (1 : ℝ) else 0) -
        probVec (discreteEmp y k) x) := by
  rw [probVec_discreteEmp_of_le y (Nat.succ_le_of_lt hk) x,
    probVec_discreteEmp_of_le y hk.le x, Fin.sum_univ_castSucc]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  change ((k + 2 : ℕ) : ℝ)⁻¹ * ((∑ i : Fin (k + 1),
      if y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hk.le)⟩ = x then (1 : ℝ) else 0) +
      if y ⟨k + 1, Nat.succ_lt_succ hk⟩ = x then (1 : ℝ) else 0) = _
  field_simp [hk1, hk2]; rw [show ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  ring

/-- Consecutive discrete empirical measures satisfy
`l1Dist (discreteEmp y (k + 1)) (discreteEmp y k) ≤ 2 * (k + 2)⁻¹`. -/
theorem l1Dist_discreteEmp_succ_le {n : ℕ} (y : Fin (n + 1) → Fin d) {k : ℕ} (hk : k < n) :
    l1Dist (discreteEmp y (k + 1)) (discreteEmp y k) ≤ 2 * ((k + 2 : ℕ) : ℝ)⁻¹ := by
  rw [l1Dist_def]
  have hterm (x : Fin d) : |probVec (discreteEmp y (k + 1)) x - probVec (discreteEmp y k) x| =
      ((k + 2 : ℕ) : ℝ)⁻¹ * |(if y ⟨k + 1, Nat.succ_lt_succ hk⟩ = x then (1 : ℝ) else 0) -
        probVec (discreteEmp y k) x| := by
    rw [discreteEmp_succ y hk x, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)⁻¹)]
  simp_rw [hterm, ← Finset.mul_sum]
  let δy : ProbabilityMeasure (Fin d) :=
    ⟨Measure.dirac (y ⟨k + 1, Nat.succ_lt_succ hk⟩), inferInstance⟩
  have hdir := l1Dist_le_two δy (discreteEmp y k); rw [l1Dist_def] at hdir
  have hle : (∑ x : Fin d, |(if y ⟨k + 1, Nat.succ_lt_succ hk⟩ = x then (1 : ℝ) else 0) -
      probVec (discreteEmp y k) x|) ≤ 2 :=
    hdir.trans_eq' (Finset.sum_congr rfl fun x _ ↦ by simp only [δy, probVec_dirac, eq_comm])
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (mul_comm _ _)

/-- `y ↦ discreteEmp y k` is continuous for the discrete topology on paths. -/
@[fun_prop]
lemma continuous_discreteEmp (n k : ℕ) :
    Continuous (fun y : Fin (n + 1) → Fin d ↦ discreteEmp y k) := continuous_of_discreteTopology

/-- `y ↦ discreteEmp y k` is measurable. -/
@[fun_prop]
lemma measurable_discreteEmp (n k : ℕ) :
    Measurable (fun y : Fin (n + 1) → Fin d ↦ discreteEmp y k) := measurable_of_countable _

/-- For measurable `Y : Fin (n + 1) → Ω → Fin d`, `ω ↦ discreteEmp (fun i ↦ Y i ω) k` is
measurable. -/
@[fun_prop]
lemma measurable_discreteEmp_process {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Y : Fin (n + 1) → Ω → Fin d} (hY : ∀ i : Fin (n + 1), Measurable (Y i)) (k : ℕ) :
    Measurable (fun ω ↦ discreteEmp (fun i ↦ Y i ω) k) :=
  (measurable_discreteEmp n k).comp (Measurable.of_eval hY)

end DiscreteEmpirical

/-! ### 2. Controlled Stochastic Systems (`Θ^n`) and Feedback Policies -/

section ControlledChains

variable {d : ℕ}

/-- A controlled reinforced system `(P, Y, μ)` of horizon `n` starting at `x₀` (`Θ^n`, Section 2):
`P` is a probability measure, each state `Y i` and control `μ k` is measurable, `Y 0 = x₀`
`P`-a.s., and on every history cylinder `{∀ i ≤ k, Y_i = w_i}`, the conditional probability that
`Y_{k+1} = y` equals the `P`-integral of `probVec (μ k) y`. -/
def IsControlledChain (x₀ : Fin d) (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin (n + 1) → Ω → Fin d)
    (μ : Fin n → Ω → ProbabilityMeasure (Fin d)) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i : Fin (n + 1), Measurable (Y i)) ∧
    (∀ k : Fin n, Measurable (μ k)) ∧ (∀ᵐ ω ∂P, Y 0 ω = x₀) ∧
    ∀ (k : Fin n) (w : Fin (k.1 + 1) → Fin d) (y : Fin d),
      P ({ω | (∀ i : Fin (k.1 + 1),
          Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω = w i) ∧ Y k.succ ω = y}) =
        ∫⁻ ω in {ω | ∀ i : Fin (k.1 + 1),
          Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω = w i},
          ENNReal.ofReal (probVec (μ k ω) y) ∂P

/-- Unfolding formula for `IsControlledChain`. -/
lemma isControlledChain_def (x₀ : Fin d) (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin (n + 1) → Ω → Fin d) (μ : Fin n → Ω → ProbabilityMeasure (Fin d)) :
    IsControlledChain x₀ n P Y μ = (IsProbabilityMeasure P ∧ (∀ i : Fin (n + 1), Measurable (Y i)) ∧
      (∀ k : Fin n, Measurable (μ k)) ∧ (∀ᵐ ω ∂P, Y 0 ω = x₀) ∧
      ∀ (k : Fin n) (w : Fin (k.1 + 1) → Fin d) (y : Fin d),
        P ({ω | (∀ i : Fin (k.1 + 1),
            Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω = w i) ∧ Y k.succ ω = y}) =
          ∫⁻ ω in {ω | ∀ i : Fin (k.1 + 1),
            Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω = w i},
            ENNReal.ofReal (probVec (μ k ω) y) ∂P) := rfl

/-- The underlying measure of a controlled chain is a probability measure. -/
lemma IsControlledChain.isProbabilityMeasure {x₀ : Fin d} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin (n + 1) → Ω → Fin d} {μ : Fin n → Ω → ProbabilityMeasure (Fin d)}
    (h : IsControlledChain x₀ n P Y μ) : IsProbabilityMeasure P := h.1

/-- Every coordinate `Y i` of a controlled chain is measurable. -/
lemma IsControlledChain.measurable_Y {x₀ : Fin d} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin (n + 1) → Ω → Fin d} {μ : Fin n → Ω → ProbabilityMeasure (Fin d)}
    (h : IsControlledChain x₀ n P Y μ) (i : Fin (n + 1)) : Measurable (Y i) := h.2.1 i

/-- Every control `μ k` of a controlled chain is measurable. -/
lemma IsControlledChain.measurable_mu {x₀ : Fin d} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin (n + 1) → Ω → Fin d} {μ : Fin n → Ω → ProbabilityMeasure (Fin d)}
    (h : IsControlledChain x₀ n P Y μ) (k : Fin n) : Measurable (μ k) := h.2.2.1 k

/-- The initial state of a controlled chain equals `x₀` almost surely. -/
lemma IsControlledChain.ae_eval_zero {x₀ : Fin d} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin (n + 1) → Ω → Fin d} {μ : Fin n → Ω → ProbabilityMeasure (Fin d)}
    (h : IsControlledChain x₀ n P Y μ) : ∀ᵐ ω ∂P, Y 0 ω = x₀ := h.2.2.2.1

/-- Conditional transition cylinder identity of a controlled chain written via `pathPrefix`. -/
lemma IsControlledChain.measure_prefix_succ {x₀ : Fin d} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin (n + 1) → Ω → Fin d} {μ : Fin n → Ω → ProbabilityMeasure (Fin d)}
    (h : IsControlledChain x₀ n P Y μ) (k : Fin n) (w : Fin (k.1 + 1) → Fin d) (y : Fin d) :
    P ({ω | pathPrefix (fun i ↦ Y i ω) k.1 k.2.le = w ∧ Y k.succ ω = y}) =
      ∫⁻ ω in {ω | pathPrefix (fun i ↦ Y i ω) k.1 k.2.le = w},
        ENNReal.ofReal (probVec (μ k ω) y) ∂P := by
  rw [show {ω | pathPrefix (fun i ↦ Y i ω) k.1 k.2.le = w ∧ Y k.succ ω = y} =
      {ω | (∀ i : Fin (k.1 + 1),
        Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω = w i) ∧ Y k.succ ω = y}
      by ext ω; simp [funext_iff, pathPrefix_apply],
    show {ω | pathPrefix (fun i ↦ Y i ω) k.1 k.2.le = w} = {ω | ∀ i : Fin (k.1 + 1),
      Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω = w i}
      by ext ω; simp [funext_iff, pathPrefix_apply]]
  exact h.2.2.2.2 k w y

private lemma empiricalSeq_eq_empiricalMeasureOfFintype {Ω : Type*} (X : ℕ → Ω → Fin d)
    (m : ℕ) (ω : Ω) :
    empiricalSeq X m ω =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (m + 1) ↦ X i.1 ω) := by
  refine ext_probVec fun y ↦ ?_
  rw [empiricalSeq_def, probVec_empiricalMeasure, probVec_empiricalMeasureOfFintype,
    Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]

/-- Every reinforced chain `(P₀, X)` restricts on horizon `n` to a controlled chain with control
`μ k ω = kernelMap A hA (empiricalSeq X k.1 ω)`. -/
theorem IsReinforcedChain.isControlledChain {A : Matrix (Fin d) (Fin d) ℝ}
    {hA : IsPosStochasticMatrix A} {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P₀ X) (n : ℕ) :
    IsControlledChain x₀ n P₀ (fun i ω ↦ X i.1 ω)
      (fun k ω ↦ kernelMap A hA (empiricalSeq X k.1 ω)) := by
  have hProb : IsProbabilityMeasure P₀ := hX.1
  refine ⟨hProb, fun i ↦ hX.2.1 i.1, fun k ↦
      (measurable_kernelMap A hA).comp (measurable_empiricalSeq hX.2.1 k.1),
    hX.2.2.1, fun k w y ↦ ?_⟩
  let S : Set Ω := {ω | ∀ i : Fin (k.1 + 1), X i.1 ω = w i}
  have hSm : MeasurableSet S := by
    rw [show S = ⋂ i : Fin (k.1 + 1), X i.1 ⁻¹' {w i} by ext ω; simp [S]]
    exact MeasurableSet.iInter fun i ↦ (hX.2.1 i.1) (measurableSet_singleton (w i))
  have hcongr : Set.EqOn
      (fun ω ↦ ENNReal.ofReal (probVec (kernelMap A hA (empiricalSeq X k.1 ω)) y))
      (fun _ ↦ ENNReal.ofReal
        (probVec (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype w)) y)) S :=
    fun ω hω ↦ by
      dsimp only
      rw [empiricalSeq_eq_empiricalMeasureOfFintype, show (fun i : Fin (k.1 + 1) ↦ X i.1 ω) = w
        from funext fun i ↦ hω i]
  change P₀ {ω | (∀ i : Fin (k.1 + 1), X i.1 ω = w i) ∧ X (k.1 + 1) ω = y} =
    ∫⁻ ω in S, ENNReal.ofReal (probVec (kernelMap A hA (empiricalSeq X k.1 ω)) y) ∂P₀
  rw [setLIntegral_congr_fun hSm hcongr, setLIntegral_const]; exact hX.2.2.2 k.1 w y

/-- History-dependent Markov feedback policy of horizon `n`, mapping each prefix of length `k + 1`
to a next-step probability distribution on `Fin d`. -/
abbrev FeedbackPolicy (d n : ℕ) : Type :=
  ∀ k : Fin n, (Fin (k.1 + 1) → Fin d) → ProbabilityMeasure (Fin d)

/-- Truncating a horizon-`(n + 1)` feedback policy to the first `n` steps. -/
def truncPolicy {n : ℕ} (π : FeedbackPolicy d (n + 1)) : FeedbackPolicy d n :=
  fun k u ↦ π k.castSucc u

/-- Restricting a horizon-`n` feedback policy to horizon `m ≤ n`. -/
def restrictPolicy {n : ℕ} (π : FeedbackPolicy d n) (m : ℕ) (hm : m ≤ n) : FeedbackPolicy d m :=
  fun k u ↦ π ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩ u

/-- Restricting a horizon-`(n + 1)` feedback policy to `n` equals `truncPolicy`. -/
lemma restrictPolicy_succ_self {n : ℕ} (π : FeedbackPolicy d (n + 1)) :
    restrictPolicy π n (Nat.le_succ n) = truncPolicy π := rfl

/-- Restricting a feedback policy to the full horizon `n` is the identity. -/
@[simp]
lemma restrictPolicy_self {n : ℕ} (π : FeedbackPolicy d n) : restrictPolicy π n le_rfl = π := rfl

private lemma snoc_castSucc_fun {n : ℕ} (u : Fin (n + 1) → Fin d) (y : Fin d) :
    (fun i : Fin (n + 1) ↦ Fin.snoc (α := fun _ ↦ Fin d) u y i.castSucc) = u := by
  ext i; simp [Fin.snoc_castSucc]

private def snocPathEquiv (d n : ℕ) :
    (Fin (n + 1) → Fin d) × Fin d ≃ (Fin (n + 2) → Fin d) where
  toFun p := Fin.snoc (α := fun _ ↦ Fin d) p.1 p.2
  invFun w := (fun i ↦ w i.castSucc, w (Fin.last (n + 1)))
  left_inv p := by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv w := by
    ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ by simp [Fin.snoc_castSucc]) i

/-- Recursive path probability weight on `Fin (n + 1) → Fin d` induced by a feedback policy
`π : FeedbackPolicy d n` starting at `x₀`. -/
noncomputable def controlledWeight (x₀ : Fin d) :
    {n : ℕ} → FeedbackPolicy d n → (Fin (n + 1) → Fin d) → ℝ≥0∞
  | 0, _, w => if w 0 = x₀ then 1 else 0
  | n + 1, π, w =>
    let w' : Fin (n + 1) → Fin d := fun i ↦ w i.castSucc
    ENNReal.ofReal (probVec (π (Fin.last n) w') (w (Fin.last (n + 1)))) *
      controlledWeight x₀ (truncPolicy π) w'

/-- Base case of `controlledWeight` at horizon `0`. -/
@[simp]
lemma controlledWeight_zero (x₀ : Fin d) (π : FeedbackPolicy d 0) (w : Fin 1 → Fin d) :
    controlledWeight x₀ π w = if w 0 = x₀ then 1 else 0 := rfl

/-- Recursive step of `controlledWeight` at horizon `n + 1`. -/
lemma controlledWeight_succ (x₀ : Fin d) {n : ℕ} (π : FeedbackPolicy d (n + 1))
    (w : Fin (n + 2) → Fin d) :
    controlledWeight x₀ π w = ENNReal.ofReal
        (probVec (π (Fin.last n) (fun i ↦ w i.castSucc)) (w (Fin.last (n + 1)))) *
      controlledWeight x₀ (truncPolicy π) (fun i ↦ w i.castSucc) := rfl

/-- `controlledWeight` vanishes on any path not starting at `x₀`. -/
lemma controlledWeight_eq_zero_of_ne (x₀ : Fin d) {n : ℕ} (π : FeedbackPolicy d n)
    {w : Fin (n + 1) → Fin d} (hw : w 0 ≠ x₀) : controlledWeight x₀ π w = 0 := by
  induction n with
  | zero => simp [controlledWeight_zero, hw]
  | succ n ih => rw [controlledWeight_succ, ih (truncPolicy π) hw, mul_zero]

/-- Product representation of `controlledWeight` over steps `k : Fin n`. -/
lemma controlledWeight_eq_prod (x₀ : Fin d) {n : ℕ} (π : FeedbackPolicy d n)
    (w : Fin (n + 1) → Fin d) :
    controlledWeight x₀ π w = (if w 0 = x₀ then 1 else 0) *
      ∏ k : Fin n, ENNReal.ofReal (probVec (π k (pathPrefix w k.1 k.2.le)) (w k.succ)) := by
  induction n with
  | zero => simp [controlledWeight_zero]
  | succ n ih =>
    let w' : Fin (n + 1) → Fin d := fun i ↦ w i.castSucc
    rw [controlledWeight_succ, ih (truncPolicy π) w', Fin.prod_univ_castSucc]
    change ENNReal.ofReal (probVec (π (Fin.last n) w') (w (Fin.last (n + 1)))) *
        ((if w 0 = x₀ then 1 else 0) * ∏ k : Fin n,
          ENNReal.ofReal (probVec (π k.castSucc (pathPrefix w k.castSucc.1 k.castSucc.2.le))
            (w k.castSucc.succ))) =
      (if w 0 = x₀ then 1 else 0) * ((∏ k : Fin n,
          ENNReal.ofReal (probVec (π k.castSucc (pathPrefix w k.castSucc.1 k.castSucc.2.le))
            (w k.castSucc.succ))) *
        ENNReal.ofReal (probVec (π (Fin.last n) w') (w (Fin.last (n + 1)))))
    ac_rfl

/-- The sum of `controlledWeight x₀ π w` over all paths `w : Fin (n + 1) → Fin d` equals `1`. -/
lemma sum_controlledWeight_eq_one (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d n) :
    ∑ w : Fin (n + 1) → Fin d, controlledWeight x₀ π w = 1 := by
  induction n with
  | zero =>
    let e : (Fin 1 → Fin d) ≃ Fin d := Equiv.funUnique (Fin 1) (Fin d)
    rw [← Equiv.sum_comp e.symm]
    have hsum : (∑ i : Fin d, controlledWeight x₀ π (e.symm i)) =
        ∑ i : Fin d, if i = x₀ then (1 : ℝ≥0∞) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i = x₀ <;> simp [controlledWeight_zero, e, hi]
    rw [hsum, Finset.sum_ite_eq' Finset.univ x₀ (fun _ ↦ (1 : ℝ≥0∞))]; simp
  | succ n ih =>
    rw [← Equiv.sum_comp (snocPathEquiv d n), Fintype.sum_prod_type]
    have hterm (u : Fin (n + 1) → Fin d) (y : Fin d) :
        controlledWeight x₀ π (snocPathEquiv d n (u, y)) =
          ENNReal.ofReal (probVec (π (Fin.last n) u) y) *
            controlledWeight x₀ (truncPolicy π) u := by
      change controlledWeight x₀ π (Fin.snoc (α := fun _ ↦ Fin d) u y) = _
      rw [controlledWeight_succ]; simp only [snoc_castSucc_fun, Fin.snoc_last]
    simp_rw [hterm, ← Finset.sum_mul, (isProbDist_probVec _).sum_ofReal, one_mul]
    exact ih (truncPolicy π)

/-- Canonical finite-horizon path law on `Fin (n + 1) → Fin d` induced by a feedback policy
`π : FeedbackPolicy d n` started at `x₀`. -/
noncomputable def controlledPathLaw (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d n) :
    Measure (Fin (n + 1) → Fin d) :=
  ∑ w : Fin (n + 1) → Fin d, controlledWeight x₀ π w • Measure.dirac w

/-- Unfolding formula for `controlledPathLaw`. -/
lemma controlledPathLaw_def (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d n) :
    controlledPathLaw x₀ n π =
      ∑ w : Fin (n + 1) → Fin d, controlledWeight x₀ π w • Measure.dirac w := rfl

/-- Singleton measure under `controlledPathLaw` equals `controlledWeight`. -/
@[simp]
lemma controlledPathLaw_singleton (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d n)
    (w : Fin (n + 1) → Fin d) : controlledPathLaw x₀ n π {w} = controlledWeight x₀ π w := by
  rw [controlledPathLaw_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton w), Pi.single_apply]

/-- `controlledPathLaw x₀ n π` is a probability measure. -/
instance isProbabilityMeasure_controlledPathLaw (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d n) :
    IsProbabilityMeasure (controlledPathLaw x₀ n π) := by
  refine ⟨?_⟩; rw [controlledPathLaw_def]
  simp [Measure.dirac_apply' _ MeasurableSet.univ, sum_controlledWeight_eq_one]

/-- Every singleton weight of `controlledPathLaw` is finite. -/
lemma controlledWeight_ne_top (x₀ : Fin d) {n : ℕ} (π : FeedbackPolicy d n)
    (w : Fin (n + 1) → Fin d) : controlledWeight x₀ π w ≠ ⊤ := by
  rw [← controlledPathLaw_singleton]; exact measure_ne_top _ _

/-- One-step prefix pushforward of `controlledPathLaw x₀ (n + 1) π` equals
`controlledPathLaw x₀ n (truncPolicy π)`. -/
lemma map_castSucc_controlledPathLaw (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d (n + 1)) :
    (controlledPathLaw x₀ (n + 1) π).map (fun w i ↦ w i.castSucc) =
      controlledPathLaw x₀ n (truncPolicy π) := by
  refine Measure.ext_of_singleton fun u ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton u),
    controlledPathLaw_singleton]
  have hpre :
      (fun w : Fin (n + 2) → Fin d ↦ fun i : Fin (n + 1) ↦ w i.castSucc) ⁻¹' {u} =
        ⋃ y ∈ (Finset.univ : Finset (Fin d)), {Fin.snoc (α := fun _ ↦ Fin d) u y} := by
    ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ]
    constructor
    · intro hw; refine ⟨w (Fin.last (n + 1)), trivial, ?_⟩
      ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) i
      simp [Fin.snoc_castSucc, ← hw]
    · rintro ⟨y, -, rfl⟩; exact snoc_castSucc_fun u y
  have hinj : Function.Injective (fun y : Fin d ↦ Fin.snoc (α := fun _ ↦ Fin d) u y) := by
    intro y₁ y₂ hy; simpa [Fin.snoc_last] using congrFun hy (Fin.last (n + 1))
  rw [hpre, measure_biUnion_finset
    (fun y₁ _ y₂ _ hne ↦ Set.disjoint_singleton.mpr (hinj.ne hne))
    (fun _ _ ↦ measurableSet_singleton _)]
  have hterm (y : Fin d) : controlledPathLaw x₀ (n + 1) π {Fin.snoc (α := fun _ ↦ Fin d) u y} =
      ENNReal.ofReal (probVec (π (Fin.last n) u) y) * controlledWeight x₀ (truncPolicy π) u := by
    rw [controlledPathLaw_singleton, controlledWeight_succ]
    simp only [snoc_castSucc_fun, Fin.snoc_last]
  simp_rw [hterm, ← Finset.sum_mul, (isProbDist_probVec _).sum_ofReal, one_mul]

/-- Arbitrary prefix pushforward of `controlledPathLaw x₀ n π` onto `Fin (m + 1) → Fin d`
equals `controlledPathLaw x₀ m (restrictPolicy π m hm)`. -/
lemma map_pathPrefix_controlledPathLaw (x₀ : Fin d) {n m : ℕ} (hm : m ≤ n)
    (π : FeedbackPolicy d n) :
    (controlledPathLaw x₀ n π).map (fun w ↦ pathPrefix w m hm) =
      controlledPathLaw x₀ m (restrictPolicy π m hm) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    rw [show (fun w : Fin 1 → Fin d ↦ pathPrefix w 0 le_rfl) = id by ext w i; rfl,
      Measure.map_id, restrictPolicy_self]
  | succ n ih =>
    rcases hm.eq_or_lt with rfl | hlt
    · rw [show (fun w : Fin (n + 2) → Fin d ↦ pathPrefix w (n + 1) le_rfl) = id by ext w i; rfl,
        Measure.map_id, restrictPolicy_self]
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [show (fun w : Fin (n + 2) → Fin d ↦ pathPrefix w m hm) =
          (fun u : Fin (n + 1) → Fin d ↦ pathPrefix u m hmn) ∘ (fun w i ↦ w i.castSucc) by
            ext w i; rfl,
        ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        map_castSucc_controlledPathLaw]
      exact ih hmn (truncPolicy π)

private lemma ae_zero_eq_of_singleton_null {x₀ : Fin d} {n : ℕ}
    {M : Measure (Fin (n + 1) → Fin d)} (hM : ∀ w, w 0 ≠ x₀ → M {w} = 0) :
    ∀ᵐ w ∂M, w 0 = x₀ := by
  rw [ae_iff, show {w : Fin (n + 1) → Fin d | ¬w 0 = x₀} =
    (Finset.univ.filter fun w : Fin (n + 1) → Fin d ↦ w 0 ≠ x₀ : Finset _) by ext w; simp,
    ← sum_measure_singleton]
  exact Finset.sum_eq_zero fun w hw ↦ hM w (Finset.mem_filter.mp hw).2

private lemma pathPrefix_succ_preimage {n m : ℕ} (hm : m + 1 ≤ n) (v : Fin (m + 2) → Fin d) :
    (fun w : Fin (n + 1) → Fin d ↦ pathPrefix w (m + 1) hm) ⁻¹' {v} =
      {w | pathPrefix w m (Nat.le_of_succ_le hm) = (fun i ↦ v i.castSucc) ∧
        w ⟨m + 1, Nat.lt_succ_of_le hm⟩ = v (Fin.last (m + 1))} := by
  ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
    pathPrefix_apply]
  constructor
  · intro h; refine ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last (m + 1))⟩
  · rintro ⟨hu, hy⟩ i
    refine Fin.lastCases (by simpa using hy) (fun j ↦ by simpa using hu j) i

/-- Every feedback policy `π : FeedbackPolicy d n` defines an `IsControlledChain` on
`Fin (n + 1) → Fin d` under `controlledPathLaw x₀ n π`. -/
theorem isControlledChain_controlledPathLaw (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d n) :
    IsControlledChain x₀ n (controlledPathLaw x₀ n π) (fun i w ↦ w i)
      (fun k w ↦ π k (pathPrefix w k.1 k.2.le)) := by
  refine ⟨inferInstance, fun i ↦ measurable_pi_apply i, fun k ↦ measurable_of_countable _,
    ae_zero_eq_of_singleton_null (fun w hw ↦ by
      rw [controlledPathLaw_singleton]; exact controlledWeight_eq_zero_of_ne x₀ π hw),
    fun k u y ↦ ?_⟩
  let S : Set (Fin (n + 1) → Fin d) :=
    {w | ∀ i : Fin (k.1 + 1), w ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ = u i}
  have hcongr : Set.EqOn (fun w ↦ ENNReal.ofReal (probVec (π k (pathPrefix w k.1 k.2.le)) y))
      (fun _ ↦ ENNReal.ofReal (probVec (π k u) y)) S :=
    fun w hw ↦ by dsimp only; rw [show pathPrefix w k.1 k.2.le = u from funext fun i ↦ hw i]
  have hlint : ∫⁻ w in S, ENNReal.ofReal (probVec (π k (pathPrefix w k.1 k.2.le)) y)
      ∂(controlledPathLaw x₀ n π) =
      ENNReal.ofReal (probVec (π k u) y) * controlledPathLaw x₀ n π S := by
    rw [setLIntegral_congr_fun MeasurableSet.of_discrete hcongr, setLIntegral_const]
  have hS_eq : S = (fun w ↦ pathPrefix w k.1 k.2.le) ⁻¹' {u} := by
    ext w; simp [S, funext_iff, pathPrefix_apply]
  have hk1 : k.1 + 1 ≤ n := k.2
  have hSy_eq : {w : Fin (n + 1) → Fin d | (∀ i : Fin (k.1 + 1),
        w ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ = u i) ∧ w k.succ = y} =
      (fun w ↦ pathPrefix w (k.1 + 1) hk1) ⁻¹' {Fin.snoc (α := fun _ ↦ Fin d) u y} := by
    rw [pathPrefix_succ_preimage hk1]; ext w
    simp only [Set.mem_ofPred_eq, funext_iff, pathPrefix_apply, snoc_castSucc_fun, Fin.snoc_last]
    exact ⟨fun ⟨hw, hy⟩ ↦ ⟨hw, hy⟩, fun ⟨hw, hy⟩ ↦ ⟨hw, hy⟩⟩
  change controlledPathLaw x₀ n π {w | (∀ i : Fin (k.1 + 1),
      w ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ = u i) ∧ w k.succ = y} =
    ∫⁻ w in S, ENNReal.ofReal (probVec (π k (pathPrefix w k.1 k.2.le)) y)
      ∂(controlledPathLaw x₀ n π)
  rw [hlint, hSy_eq, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    map_pathPrefix_controlledPathLaw x₀ hk1 π, controlledPathLaw_singleton, controlledWeight_succ,
    hS_eq, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton u),
    map_pathPrefix_controlledPathLaw x₀ k.2.le π, controlledPathLaw_singleton]
  have h1 : restrictPolicy π (k.1 + 1) hk1 (Fin.last k.1)
      (fun i ↦ Fin.snoc (α := fun _ ↦ Fin d) u y i.castSucc) = π k u := by
    rw [snoc_castSucc_fun]; rfl
  have h2 : controlledWeight x₀ (truncPolicy (restrictPolicy π (k.1 + 1) hk1))
      (fun i ↦ Fin.snoc (α := fun _ ↦ Fin d) u y i.castSucc) =
      controlledWeight x₀ (restrictPolicy π k.1 k.2.le) u := by
    rw [snoc_castSucc_fun]; rfl
  rw [h1, h2, Fin.snoc_last]

/-- The unperturbed reinforced-chain feedback policy `u ↦ K(empiricalMeasureOfFintype u)`. -/
noncomputable def reinforcedPolicy (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) : FeedbackPolicy d n :=
  fun _ u ↦ kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u)

/-- Evaluation of `reinforcedPolicy`. -/
@[simp]
lemma reinforcedPolicy_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) (k : Fin n) (u : Fin (k.1 + 1) → Fin d) :
    reinforcedPolicy A hA n k u =
      kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u) := rfl

/-- `controlledWeight` under `reinforcedPolicy` coincides with `prefixWeight`. -/
lemma controlledWeight_reinforcedPolicy (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) (n : ℕ) (w : Fin (n + 1) → Fin d) :
    controlledWeight x₀ (reinforcedPolicy A hA n) w = prefixWeight A hA x₀ w := by
  induction n with
  | zero => rw [controlledWeight_zero, prefixWeight_zero]
  | succ n ih =>
    rw [controlledWeight_succ, prefixWeight_succ]
    have htrunc : truncPolicy (reinforcedPolicy A hA (n + 1)) = reinforcedPolicy A hA n := rfl
    rw [htrunc, ih (fun i ↦ w i.castSucc), reinforcedPolicy_apply]; rfl

/-- For every reinforced chain `(P₀, X)`, the pushforward law of `(X 0, ..., X n)` equals
`controlledPathLaw x₀ n (reinforcedPolicy A hA n)`. -/
theorem IsReinforcedChain.map_prefix_eq_controlledPathLaw {A : Matrix (Fin d) (Fin d) ℝ}
    {hA : IsPosStochasticMatrix A} {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P₀ X) (n : ℕ) :
    P₀.map (fun ω (i : Fin (n + 1)) ↦ X i.1 ω) =
      controlledPathLaw x₀ n (reinforcedPolicy A hA n) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [Measure.map_apply (Measurable.of_eval fun i ↦ hX.2.1 i.1) (measurableSet_singleton w),
    controlledPathLaw_singleton, controlledWeight_reinforcedPolicy,
    show (fun ω (i : Fin (n + 1)) ↦ X i.1 ω) ⁻¹' {w} = {ω | ∀ i : Fin (n + 1), X i ω = w i}
      by ext ω; simp [funext_iff]]
  exact hX.measure_prefix_eq w

end ControlledChains

/-! ### 3. Controlled Cost, Chain Rule, and Variational Representation (`eq:varrep`) -/

section VariationalRep

variable {d : ℕ}

/-- Total controlled objective
`E[ F(L̄^n(t_n)) + n⁻¹ ∑_{k=0}^{n-1} R(μ̄^{n, k+1} ‖ K(L̄^{n, k+1})) ]` (`eq:varrep`). -/
noncomputable def controlledCost (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin (n + 1) → Ω → Fin d)
    (μ : Fin n → Ω → ProbabilityMeasure (Fin d)) (F : ProbabilityMeasure (Fin d) → ℝ) : ℝ :=
  ∫ ω, (F (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ Y i ω)) +
    (n : ℝ)⁻¹ * ∑ k : Fin n, relEnt (μ k ω)
      (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin (k.1 + 1) ↦ Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω)))) ∂P

/-- Unfolding formula for `controlledCost`. -/
lemma controlledCost_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Fin (n + 1) → Ω → Fin d)
    (μ : Fin n → Ω → ProbabilityMeasure (Fin d)) (F : ProbabilityMeasure (Fin d) → ℝ) :
    controlledCost A hA n P Y μ F =
      ∫ ω, (F (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ Y i ω)) +
        (n : ℝ)⁻¹ * ∑ k : Fin n, relEnt (μ k ω)
          (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype
            (fun i : Fin (k.1 + 1) ↦
              Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω)))) ∂P := rfl

private lemma nonempty_fin_of_isProbabilityMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (_hP : IsProbabilityMeasure P) (Y : Fin (n + 1) → Ω → Fin d) : NeZero d := by
  have hneΩ : Nonempty Ω := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hu : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ hemp.false ω
    have h1 : P Set.univ = 1 := measure_univ
    rw [hu, measure_empty] at h1; exact zero_ne_one h1
  exact ⟨by rintro rfl; exact Fin.elim0 (Y 0 (Classical.arbitrary Ω))⟩

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} [IsFiniteMeasure P]
    (g : α → ℝ) {ψ : Ω → α} (hψ : Measurable ψ) : Integrable (fun ω ↦ g (ψ ω)) P := by
  have : Fintype α := Fintype.ofFinite α
  refine Integrable.of_bound ((measurable_of_countable g).comp hψ).aestronglyMeasurable
    (∑ a : α, |g a|) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun a ↦ |g a|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (ψ ω))

private lemma measurable_relEnt_kernelMap_process (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin (n + 1) → Ω → Fin d} (hY : ∀ i : Fin (n + 1), Measurable (Y i))
    {μ : Fin n → Ω → ProbabilityMeasure (Fin d)} (hμ : ∀ k : Fin n, Measurable (μ k)) (k : Fin n) :
    Measurable (fun ω ↦ relEnt (μ k ω) (kernelMap A hA
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (k.1 + 1) ↦
        Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω)))) := by
  have heq : (fun ω ↦ relEnt (μ k ω) (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype
      (fun i : Fin (k.1 + 1) ↦ Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω)))) =
      fun ω ↦ ∑ x : Fin d, probVec (μ k ω) x * Real.log (probVec (μ k ω) x /
        probVec (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype
          (fun i : Fin (k.1 + 1) ↦ Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω))) x) := by
    ext ω; exact relEnt_eq_sum (probVec_kernelMap_pos A hA _)
  rw [heq]; refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  have h1 : Measurable (fun ω ↦ probVec (μ k ω) x) := (measurable_probVec x).comp (hμ k)
  have h2 : Measurable (fun ω ↦ probVec (kernelMap A hA
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (k.1 + 1) ↦
        Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω))) x) :=
    (measurable_of_countable (fun w : Fin (k.1 + 1) → Fin d ↦
      probVec (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype w)) x)).comp
      (Measurable.of_eval fun i ↦ hY ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩)
  exact h1.mul (Real.measurable_log.comp (h1.div h2))

private lemma integrable_relEnt_kernelMap_process (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hP : IsProbabilityMeasure P) {Y : Fin (n + 1) → Ω → Fin d}
    (hY : ∀ i : Fin (n + 1), Measurable (Y i))
    {μ : Fin n → Ω → ProbabilityMeasure (Fin d)} (hμ : ∀ k : Fin n, Measurable (μ k)) (k : Fin n) :
    Integrable (fun ω ↦ relEnt (μ k ω) (kernelMap A hA
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (k.1 + 1) ↦
        Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω)))) P := by
  have hne : NeZero d := nonempty_fin_of_isProbabilityMeasure hP Y
  refine Integrable.of_bound (measurable_relEnt_kernelMap_process A hA hY hμ k).aestronglyMeasurable
    (-Real.log (posLowerBound A)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (relEnt_nonneg _ _)]; exact relEnt_le_neg_log_of_pos A hA _ _

/-- Linearity decomposition of `controlledCost` into expected terminal functional plus scaled sum of
step relative entropies. -/
theorem controlledCost_eq_add_sum (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hP : IsProbabilityMeasure P) {Y : Fin (n + 1) → Ω → Fin d}
    (hY : ∀ i : Fin (n + 1), Measurable (Y i))
    {μ : Fin n → Ω → ProbabilityMeasure (Fin d)} (hμ : ∀ k : Fin n, Measurable (μ k))
    (F : ProbabilityMeasure (Fin d) → ℝ) :
    controlledCost A hA n P Y μ F =
      (∫ ω, F (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ Y i ω)) ∂P) +
        (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, relEnt (μ k ω)
          (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype
            (fun i : Fin (k.1 + 1) ↦
              Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω))) ∂P := by
  have hF := integrable_comp_finite (P := P)
    (fun w : Fin (n + 1) → Fin d ↦ F (TauCeti.Probability.empiricalMeasureOfFintype w))
    (Measurable.of_eval hY)
  have hR (k : Fin n) := integrable_relEnt_kernelMap_process A hA hP hY hμ k
  rw [controlledCost_def, integral_add hF ((integrable_finsetSum Finset.univ fun k _ ↦
    hR k).const_mul _), integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hR k]

/-- Expressing `controlledCost` in terms of `discreteEmp`. -/
lemma controlledCost_eq_discreteEmp (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Fin (n + 1) → Ω → Fin d)
    (μ : Fin n → Ω → ProbabilityMeasure (Fin d)) (F : ProbabilityMeasure (Fin d) → ℝ) :
    controlledCost A hA n P Y μ F =
      ∫ ω, (F (discreteEmp (fun i ↦ Y i ω) n) + (n : ℝ)⁻¹ * ∑ k : Fin n,
        relEnt (μ k ω) (kernelMap A hA (discreteEmp (fun i ↦ Y i ω) k.1))) ∂P := by
  rw [controlledCost_def]; congr 1; ext ω; rw [discreteEmp_self]; congr 2
  exact Finset.sum_congr rfl fun k _ ↦ by rw [discreteEmp_of_le (fun i ↦ Y i ω) k.2.le]; rfl

/-- For the unperturbed reinforced chain, `controlledCost` reduces to
`∫ ω, F (empiricalSeq X n ω) ∂P₀`. -/
lemma controlledCost_reinforced (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (X : ℕ → Ω₀ → Fin d) (n : ℕ) (F : ProbabilityMeasure (Fin d) → ℝ) :
    controlledCost A hA n P₀ (fun i ω ↦ X i.1 ω)
      (fun k ω ↦ kernelMap A hA (empiricalSeq X k.1 ω)) F =
      ∫ ω, F (empiricalSeq X n ω) ∂P₀ := by
  rw [controlledCost_def]; congr 1; ext ω
  have hterm (k : Fin n) := empiricalSeq_eq_empiricalMeasureOfFintype X k.1 ω
  have hlast := empiricalSeq_eq_empiricalMeasureOfFintype X n ω
  simp_rw [← hterm, relEnt_self, Finset.sum_const_zero, mul_zero, add_zero, ← hlast]

private lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at h

private noncomputable def lastStepKernel {n : ℕ} (π : FeedbackPolicy d (n + 1)) :
    Kernel (Fin (n + 1) → Fin d) (Fin d) where
  toFun u := (π (Fin.last n) u : Measure (Fin d))
  measurable' := measurable_of_countable _

private instance isMarkovKernel_lastStepKernel {n : ℕ} (π : FeedbackPolicy d (n + 1)) :
    IsMarkovKernel (lastStepKernel π) :=
  ⟨fun u ↦ by change IsProbabilityMeasure (π (Fin.last n) u : Measure (Fin d)); infer_instance⟩

private def snocMeasEquiv (d n : ℕ) :
    (Fin (n + 2) → Fin d) ≃ᵐ (Fin (n + 1) → Fin d) × Fin d where
  toFun w := (fun i ↦ w i.castSucc, w (Fin.last (n + 1)))
  invFun p := Fin.snoc (α := fun _ ↦ Fin d) p.1 p.2
  left_inv w := by
    ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ by simp [Fin.snoc_castSucc]) i
  right_inv p := by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private lemma map_snocMeasEquiv_controlledPathLaw (x₀ : Fin d) (n : ℕ)
    (π : FeedbackPolicy d (n + 1)) :
    (controlledPathLaw x₀ (n + 1) π).map (snocMeasEquiv d n) =
      (controlledPathLaw x₀ n (truncPolicy π)) ⊗ₘ (lastStepKernel π) := by
  refine Measure.ext_of_singleton fun ⟨u, y⟩ ↦ ?_
  rw [Measure.map_apply (snocMeasEquiv d n).measurable (measurableSet_singleton (u, y))]
  have hpre : (snocMeasEquiv d n) ⁻¹' {(u, y)} = {Fin.snoc (α := fun _ ↦ Fin d) u y} := by
    ext w; rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ((snocMeasEquiv d n).toEquiv.eq_symm_apply).symm
  rw [hpre, controlledPathLaw_singleton, controlledWeight_succ]
  have hprod : ({(u, y)} : Set ((Fin (n + 1) → Fin d) × Fin d)) = {u} ×ˢ {y} := by
    ext ⟨a, b⟩; simp
  rw [hprod, Measure.compProd_apply_prod (measurableSet_singleton u) (measurableSet_singleton y),
    lintegral_singleton, controlledPathLaw_singleton]
  have hkern : lastStepKernel π u {y} = ENNReal.ofReal (probVec (π (Fin.last n) u) y) := by
    change (π (Fin.last n) u : Measure (Fin d)) {y} = _
    rw [probVec_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hkern]; simp only [snoc_castSucc_fun, Fin.snoc_last]

/-- Chain rule for the relative entropy between two canonical feedback path laws. -/
theorem klDiv_controlledPathLaw (x₀ : Fin d) (n : ℕ) (π π₀ : FeedbackPolicy d n) :
    InformationTheory.klDiv (controlledPathLaw x₀ n π) (controlledPathLaw x₀ n π₀) =
      ∑ k : Fin n, ∫⁻ w, InformationTheory.klDiv
        ((π k (pathPrefix w k.1 k.2.le) : ProbabilityMeasure (Fin d)) : Measure (Fin d))
        ((π₀ k (pathPrefix w k.1 k.2.le) : ProbabilityMeasure (Fin d)) : Measure (Fin d))
        ∂(controlledPathLaw x₀ n π) := by
  induction n with
  | zero =>
    have hdir (p : FeedbackPolicy d 0) :
        controlledPathLaw x₀ 0 p = Measure.dirac (fun _ : Fin 1 ↦ x₀) := by
      refine Measure.ext_of_singleton fun w ↦ ?_
      rw [controlledPathLaw_singleton, controlledWeight_zero]
      by_cases hw : w 0 = x₀
      · have hw_eq : w = fun _ : Fin 1 ↦ x₀ := by ext i; rw [Fin.eq_zero i, hw]
        subst hw_eq; simp
      · have hw_ne : w ≠ fun _ : Fin 1 ↦ x₀ := fun h ↦ hw (congrFun h 0)
        rw [Measure.dirac_apply' _ (measurableSet_singleton w)]; simp [hw, hw_ne]
    rw [hdir π, hdir π₀, InformationTheory.klDiv_self]; simp
  | succ n ih =>
    rw [← klDiv_map_equiv _ _ (snocMeasEquiv d n),
      map_snocMeasEquiv_controlledPathLaw x₀ n π, map_snocMeasEquiv_controlledPathLaw x₀ n π₀,
      TauCeti.klDiv_compProd_eq_add_lintegral, ih (truncPolicy π) (truncPolicy π₀),
      ← map_castSucc_controlledPathLaw x₀ n π]
    simp_rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _),
      Fin.sum_univ_castSucc]
    rfl

/-- Real-valued relative-entropy chain rule against the reinforced path law. -/
theorem toReal_klDiv_controlledPathLaw_reinforced (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d n) :
    (InformationTheory.klDiv (controlledPathLaw x₀ n π)
      (controlledPathLaw x₀ n (reinforcedPolicy A hA n))).toReal =
      ∑ k : Fin n, ∫ w, relEnt (π k (pathPrefix w k.1 k.2.le))
        (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype (pathPrefix w k.1 k.2.le)))
        ∂(controlledPathLaw x₀ n π) := by
  rw [klDiv_controlledPathLaw x₀ n π (reinforcedPolicy A hA n)]
  have hterm (k : Fin n) :
      ∫⁻ w, InformationTheory.klDiv
        ((π k (pathPrefix w k.1 k.2.le) : ProbabilityMeasure (Fin d)) : Measure (Fin d))
        ((reinforcedPolicy A hA n k (pathPrefix w k.1 k.2.le) : ProbabilityMeasure (Fin d)) :
          Measure (Fin d)) ∂(controlledPathLaw x₀ n π) =
      ENNReal.ofReal (∫ w, relEnt (π k (pathPrefix w k.1 k.2.le))
        (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype (pathPrefix w k.1 k.2.le)))
        ∂(controlledPathLaw x₀ n π)) := by
    have hfun : (fun w ↦ InformationTheory.klDiv
          ((π k (pathPrefix w k.1 k.2.le) : ProbabilityMeasure (Fin d)) : Measure (Fin d))
          ((reinforcedPolicy A hA n k (pathPrefix w k.1 k.2.le) : ProbabilityMeasure (Fin d)) :
            Measure (Fin d))) = fun w ↦ ENNReal.ofReal (relEnt (π k (pathPrefix w k.1 k.2.le))
          (kernelMap A hA
            (TauCeti.Probability.empiricalMeasureOfFintype (pathPrefix w k.1 k.2.le)))) := by
      ext w; rw [reinforcedPolicy_apply, relEnt_def,
        ENNReal.ofReal_toReal (klDiv_ne_top_of_pos (probVec_kernelMap_pos A hA _))]
    rw [hfun]
    exact (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Eventually.of_forall fun _ ↦ relEnt_nonneg _ _)).symm
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun _ ↦ relEnt_nonneg _ _]
  exact ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ relEnt_nonneg _ _)

/-- Canonical feedback cost equals expected terminal functional plus `n⁻¹` times the path-space
KL divergence against the reinforced chain. -/
theorem controlledCost_canonical_feedback (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d n)
    (F : ProbabilityMeasure (Fin d) → ℝ) :
    controlledCost A hA n (controlledPathLaw x₀ n π) (fun i w ↦ w i)
      (fun k w ↦ π k (pathPrefix w k.1 k.2.le)) F =
      (∫ w, F (TauCeti.Probability.empiricalMeasureOfFintype w) ∂(controlledPathLaw x₀ n π)) +
        (n : ℝ)⁻¹ * (InformationTheory.klDiv (controlledPathLaw x₀ n π)
          (controlledPathLaw x₀ n (reinforcedPolicy A hA n))).toReal := by
  rw [controlledCost_eq_add_sum A hA inferInstance (fun i ↦ measurable_pi_apply i)
    (fun k ↦ measurable_of_countable _), toReal_klDiv_controlledPathLaw_reinforced]; rfl

private lemma klDiv_controlledPathLaw_reinforced_ne_top (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) (n : ℕ) (π : FeedbackPolicy d n) :
    InformationTheory.klDiv (controlledPathLaw x₀ n π)
      (controlledPathLaw x₀ n (reinforcedPolicy A hA n)) ≠ ⊤ := by
  have : NeZero d := ⟨by rintro rfl; exact Fin.elim0 x₀⟩
  rw [klDiv_controlledPathLaw]
  refine ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_)
  have hle : ∀ w : Fin (n + 1) → Fin d, InformationTheory.klDiv
        ((π k (pathPrefix w k.1 k.2.le) : ProbabilityMeasure (Fin d)) : Measure (Fin d))
        ((reinforcedPolicy A hA n k (pathPrefix w k.1 k.2.le) : ProbabilityMeasure (Fin d)) :
          Measure (Fin d)) ≤ ENNReal.ofReal (-Real.log (posLowerBound A)) := fun w ↦ by
    rw [reinforcedPolicy_apply,
      ← ENNReal.ofReal_toReal (klDiv_ne_top_of_pos (probVec_kernelMap_pos A hA _)), ← relEnt_def]
    exact ENNReal.ofReal_le_ofReal (relEnt_le_neg_log_of_pos A hA _ _)
  exact lt_of_le_of_lt (lintegral_mono hle) (by simp)

private lemma IsReinforcedChain.integral_exp_eq_controlledPathLaw {A : Matrix (Fin d) (Fin d) ℝ}
    {hA : IsPosStochasticMatrix A} {x₀ : Fin d} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {X : ℕ → Ω₀ → Fin d} (hX : IsReinforcedChain A hA x₀ P₀ X) (n : ℕ)
    (F : ProbabilityMeasure (Fin d) → ℝ) :
    ∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P₀ =
      ∫ w, Real.exp (-(n : ℝ) * F (TauCeti.Probability.empiricalMeasureOfFintype w))
        ∂(controlledPathLaw x₀ n (reinforcedPolicy A hA n)) := by
  let φ₀ : Ω₀ → (Fin (n + 1) → Fin d) := fun ω i ↦ X i.1 ω
  have hmφ₀ : Measurable φ₀ := Measurable.of_eval fun i ↦ hX.2.1 i.1
  simp_rw [empiricalSeq_eq_empiricalMeasureOfFintype X n]
  rw [← hX.map_prefix_eq_controlledPathLaw n,
    integral_map hmφ₀.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

private lemma neg_inv_log_le_controlledCost_feedback (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) {n : ℕ} (hn : 1 ≤ n)
    (π : FeedbackPolicy d n) (F : ProbabilityMeasure (Fin d) → ℝ) :
    -(n : ℝ)⁻¹ * Real.log (∫ w,
        Real.exp (-(n : ℝ) * F (TauCeti.Probability.empiricalMeasureOfFintype w))
          ∂(controlledPathLaw x₀ n (reinforcedPolicy A hA n))) ≤
      controlledCost A hA n (controlledPathLaw x₀ n π) (fun i w ↦ w i)
        (fun k w ↦ π k (pathPrefix w k.1 k.2.le)) F := by
  let μ := controlledPathLaw x₀ n π
  let ν := controlledPathLaw x₀ n (reinforcedPolicy A hA n)
  let Φ : (Fin (n + 1) → Fin d) → ℝ :=
    fun w ↦ -(n : ℝ) * F (TauCeti.Probability.empiricalMeasureOfFintype w)
  have hreal := (ENNReal.ofReal_le_iff_le_toReal
    (klDiv_controlledPathLaw_reinforced_ne_top A hA x₀ n π)).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := ν) (f := Φ)
      Integrable.of_finite Integrable.of_finite)
  rw [show ∫ w, Φ w ∂μ = -(n : ℝ) *
      ∫ w, F (TauCeti.Probability.empiricalMeasureOfFintype w) ∂μ by
    simp only [Φ, integral_const_mul]] at hreal
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [controlledCost_canonical_feedback]
  have hmul := mul_le_mul_of_nonneg_left (show -Real.log (∫ w, Real.exp (Φ w) ∂ν) ≤
      (n : ℝ) * ∫ w, F (TauCeti.Probability.empiricalMeasureOfFintype w) ∂μ +
        (InformationTheory.klDiv μ ν).toReal by linarith) (inv_nonneg.mpr hn_pos.le)
  calc -(n : ℝ)⁻¹ * Real.log (∫ w, Real.exp (Φ w) ∂ν)
      = (n : ℝ)⁻¹ * (-Real.log (∫ w, Real.exp (Φ w) ∂ν)) := by ring
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ∫ w, F (TauCeti.Probability.empiricalMeasureOfFintype w) ∂μ +
          (InformationTheory.klDiv μ ν).toReal) := hmul
    _ = ∫ w, F (TauCeti.Probability.empiricalMeasureOfFintype w) ∂μ +
          (n : ℝ)⁻¹ * (InformationTheory.klDiv μ ν).toReal := by field_simp [hn_ne]

private lemma mul_log_div_ge_tangent_var {u m p : ℝ} (hu : 0 ≤ u) (hm : 0 < m) (hp : 0 < p) :
    m * Real.log (m / p) + (Real.log (m / p) + 1) * (u - m) ≤ u * Real.log (u / p) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [zero_div, Real.log_zero, mul_zero, zero_sub]; linarith
  · have hmul : 0 ≤ u * (m / u - 1 - Real.log (m / u)) :=
      mul_nonneg hu_pos.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hm hu_pos)))
    rw [Real.log_div hm.ne' hp.ne', Real.log_div hu_pos.ne' hp.ne',
      Real.log_div hm.ne' hu_pos.ne'] at *
    have hid : u * (m / u - 1 - (Real.log m - Real.log u)) = u * (Real.log u - Real.log p) -
        (m * (Real.log m - Real.log p) + (Real.log m - Real.log p + 1) * (u - m)) := by
      field_simp [hu_pos.ne']; ring
    linarith

private lemma setIntegral_relEnt_ge_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (_hP : IsProbabilityMeasure P) {S : Set Ω} (hSm : MeasurableSet S)
    (hS : 0 < P.real S) {μ_loc : Ω → ProbabilityMeasure (Fin d)} (hμ : Measurable μ_loc)
    (q : ProbabilityMeasure (Fin d)) (hq : ∀ y : Fin d, 0 < probVec q y) {pbar : Fin d → ℝ}
    (hpbar : ∀ y : Fin d, pbar y = (P.real S)⁻¹ * ∫ ω in S, probVec (μ_loc ω) y ∂P)
    (hpbar_dist : IsProbDist pbar) :
    P.real S * relEnt (ofProbDist hpbar_dist) q ≤ ∫ ω in S, relEnt (μ_loc ω) q ∂P := by
  have hint_u (y : Fin d) : IntegrableOn (fun ω ↦ probVec (μ_loc ω) y) S P :=
    Integrable.integrableOn (Integrable.of_bound
      ((measurable_probVec y).comp hμ).aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _))
  have hint_term (y : Fin d) : IntegrableOn
      (fun ω ↦ probVec (μ_loc ω) y * Real.log (probVec (μ_loc ω) y / probVec q y)) S P := by
    refine Integrable.integrableOn (Integrable.of_bound
      (((measurable_probVec y).comp hμ).mul (Real.measurable_log.comp
        (((measurable_probVec y).comp hμ).div_const _))).aestronglyMeasurable
      (1 + |Real.log (probVec q y)|) (Eventually.of_forall fun ω ↦ ?_))
    rw [Real.norm_eq_abs]
    rcases (probVec_nonneg (μ_loc ω) y).eq_or_lt with hzero | hpos
    · rw [← hzero]; simpa using add_nonneg zero_le_one (abs_nonneg _)
    · have h1 := probVec_le_one (μ_loc ω) y; rw [Real.log_div hpos.ne' (hq y).ne', mul_sub]
      have hml : |probVec (μ_loc ω) y * Real.log (probVec (μ_loc ω) y)| ≤ 1 := by
        rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le h1))]
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul; linarith
      exact (abs_sub _ _).trans (add_le_add hml (by
        rw [abs_mul, abs_of_nonneg hpos.le]
        simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg _)))
  have hterm_le (y : Fin d) : P.real S * (pbar y * Real.log (pbar y / probVec q y)) ≤
      ∫ ω in S, probVec (μ_loc ω) y * Real.log (probVec (μ_loc ω) y / probVec q y) ∂P := by
    rcases (hpbar_dist.nonneg y).eq_or_lt with hy0 | hy_pos
    · have hint0 : ∫ ω in S, probVec (μ_loc ω) y ∂P = 0 := by
        have h := hpbar y; rw [← hy0] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hS.ne')
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ probVec_nonneg _ _) (hint_u y)).mp hint0
      rw [← hy0, zero_mul, mul_zero,
        integral_eq_zero_of_ae (by filter_upwards [hae0] with ω hω; simp [hω])]
    · let a0 := pbar y * Real.log (pbar y / probVec q y)
      let b0 := Real.log (pbar y / probVec q y) + 1
      let lhsFn : Ω → ℝ := fun ω ↦ (a0 - b0 * pbar y) + b0 * probVec (μ_loc ω) y
      have hcalc : ∫ ω in S, lhsFn ω ∂P = P.real S * a0 := by
        rw [integral_add (integrableOn_const (hs := measure_ne_top P S)) ((hint_u y).const_mul _),
          setIntegral_const, smul_eq_mul, integral_const_mul,
          show ∫ ω in S, probVec (μ_loc ω) y ∂P = P.real S * pbar y from by
            rw [hpbar y, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]]; ring
      change P.real S * a0 ≤ _; rw [← hcalc]
      refine setIntegral_mono_on
        ((integrableOn_const (hs := measure_ne_top P S)).add ((hint_u y).const_mul _))
        (hint_term y) hSm fun ω _ ↦ ?_
      have := mul_log_div_ge_tangent_var (probVec_nonneg (μ_loc ω) y) hy_pos (hq y)
      dsimp only [lhsFn]; linarith
  calc P.real S * relEnt (ofProbDist hpbar_dist) q
      = ∑ y : Fin d, P.real S * (pbar y * Real.log (pbar y / probVec q y)) := by
        rw [relEnt_eq_sum hq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [probVec_ofProbDist]
    _ ≤ ∑ y : Fin d, ∫ ω in S, probVec (μ_loc ω) y *
          Real.log (probVec (μ_loc ω) y / probVec q y) ∂P := Finset.sum_le_sum fun y _ ↦ hterm_le y
    _ = ∫ ω in S, relEnt (μ_loc ω) q ∂P := by
        rw [← integral_finsetSum Finset.univ fun y _ ↦ hint_term y]
        exact setIntegral_congr_fun hSm fun ω _ ↦ (relEnt_eq_sum hq).symm

private lemma integral_eq_sum_fiber {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} (ψ : Ω → α)
    (hψ : Measurable ψ) {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, f ω ∂P = ∑ u : α, ∫ ω in {ω | ψ ω = u}, f ω ∂P := by
  have huniv : (⋃ u ∈ (Finset.univ : Finset α), ψ ⁻¹' {u}) = Set.univ := by ext ω; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α) : Set α) (fun u ↦ ψ ⁻¹' {u}) := by
    intro u₁ _ u₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    exact hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
  have hsum := MeasureTheory.integral_biUnion_finset Finset.univ
    (fun u _ ↦ hψ (measurableSet_singleton u)) hdisj (fun _ _ ↦ hf.integrableOn)
  rw [huniv, setIntegral_univ] at hsum; exact hsum

private lemma eq_controlledPathLaw_of_condProb (x₀ : Fin d) {n : ℕ}
    {Q : Measure (Fin (n + 1) → Fin d)} (_hProbQ : IsProbabilityMeasure Q)
    (hQ0 : ∀ᵐ w ∂Q, w 0 = x₀) {π : FeedbackPolicy d n}
    (hstep : ∀ (k : Fin n) (u : Fin (k.1 + 1) → Fin d) (y : Fin d),
      Q {w | pathPrefix w k.1 k.2.le = u ∧ w k.succ = y} =
        ENNReal.ofReal (probVec (π k u) y) * Q {w | pathPrefix w k.1 k.2.le = u}) :
    Q = controlledPathLaw x₀ n π := by
  have hpref_eq (m : ℕ) (hm : m ≤ n) :
      Q.map (fun w ↦ pathPrefix w m hm) = controlledPathLaw x₀ m (restrictPolicy π m hm) := by
    induction m with
    | zero =>
      refine Measure.ext_of_singleton fun u ↦ ?_
      have hpre : (fun w : Fin (n + 1) → Fin d ↦ pathPrefix w 0 hm) ⁻¹' {u} = {w | w 0 = u 0} := by
        ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
          pathPrefix_apply]
        exact ⟨fun h ↦ h 0, fun h i ↦ by rw [Fin.eq_zero i]; exact h⟩
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton u), hpre,
        controlledPathLaw_singleton, controlledWeight_zero]
      by_cases hu : u 0 = x₀
      · simp only [hu, ↓reduceIte]
        have hcompl : Q {w : Fin (n + 1) → Fin d | w 0 = x₀}ᶜ = 0 := by
          rw [Set.compl_ofPred]; exact ae_iff.mp hQ0
        have hsum := measure_add_measure_compl
          (MeasurableSet.of_discrete (s := {w : Fin (n + 1) → Fin d | w 0 = x₀})) (μ := Q)
        rwa [hcompl, add_zero, measure_univ] at hsum
      · simp only [hu, ↓reduceIte]
        refine measure_mono_null (t := {w : Fin (n + 1) → Fin d | ¬w 0 = x₀}) ?_ (ae_iff.mp hQ0)
        intro w hw h0; exact hu ((Set.mem_ofPred_eq.mp hw).symm.trans h0)
    | succ m ih =>
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      let k : Fin n := ⟨m, hm⟩
      refine Measure.ext_of_singleton fun v ↦ ?_
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton v),
        pathPrefix_succ_preimage hm v, controlledPathLaw_singleton, controlledWeight_succ]
      change Q {w | pathPrefix w k.1 k.2.le = (fun i ↦ v i.castSucc) ∧
          w k.succ = v (Fin.last (m + 1))} = _
      rw [hstep k (fun i ↦ v i.castSucc) (v (Fin.last (m + 1)))]
      have hSu_eq : Q {w | pathPrefix w k.1 k.2.le = (fun i ↦ v i.castSucc)} =
          controlledWeight x₀ (restrictPolicy π m hm_le) (fun i ↦ v i.castSucc) := by
        have := congrArg (fun m0 : Measure (Fin (m + 1) → Fin d) ↦ m0 {fun i ↦ v i.castSucc})
          (ih hm_le)
        rwa [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
          controlledPathLaw_singleton] at this
      rw [hSu_eq]; rfl
  simpa [pathPrefix_self, restrictPolicy_self] using hpref_eq n le_rfl

/-- Lower bound of the variational representation (`eq:varrep`): for every `n ≥ 1`, every
reinforced chain `(P₀, X)`, every functional `F`, and every controlled chain `(P, Y, μ)`,
`-n⁻¹ log E[exp(-n F(L^{n+1}))] ≤ controlledCost A hA n P Y μ F`. -/
theorem le_controlledCost_of_isControlledChain (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {X : ℕ → Ω₀ → Fin d}
    (hX : IsReinforcedChain A hA x₀ P₀ X) (F : ProbabilityMeasure (Fin d) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin (n + 1) → Ω → Fin d}
    {μ : Fin n → Ω → ProbabilityMeasure (Fin d)} (hY : IsControlledChain x₀ n P Y μ) :
    -(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P₀) ≤
      controlledCost A hA n P Y μ F := by
  have hProbP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  rw [hX.integral_exp_eq_controlledPathLaw n F]
  let φ : Ω → (Fin (n + 1) → Fin d) := fun ω i ↦ Y i ω
  have hmφ : Measurable φ := Measurable.of_eval hY.measurable_Y
  let S (k : Fin n) (u : Fin (k.1 + 1) → Fin d) : Set Ω := {ω | pathPrefix (φ ω) k.1 k.2.le = u}
  have hm_pref (k : Fin n) : Measurable (fun ω ↦ pathPrefix (φ ω) k.1 k.2.le) :=
    (measurable_of_countable (fun w : Fin (n + 1) → Fin d ↦ pathPrefix w k.1 k.2.le)).comp hmφ
  have hSm (k : Fin n) (u : Fin (k.1 + 1) → Fin d) : MeasurableSet (S k u) :=
    (hm_pref k) (measurableSet_singleton u)
  have hpbar_dist (k : Fin n) (u : Fin (k.1 + 1) → Fin d) (hSu : 0 < P.real (S k u)) :
      IsProbDist (fun y : Fin d ↦ (P.real (S k u))⁻¹ * ∫ ω in S k u, probVec (μ k ω) y ∂P) := by
    refine isProbDist_iff.mpr ⟨fun y ↦ mul_nonneg (inv_nonneg.mpr hSu.le)
        (setIntegral_nonneg (hSm k u) fun _ _ ↦ probVec_nonneg _ _), ?_⟩
    have hint_y (y : Fin d) : IntegrableOn (fun ω ↦ probVec (μ k ω) y) (S k u) P :=
      Integrable.integrableOn (Integrable.of_bound
        ((measurable_probVec y).comp (hY.measurable_mu k)).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _))
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun y _ ↦ hint_y y]
    simp_rw [sum_probVec_eq_one, setIntegral_const, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hSu.ne'
  classical
  let π : FeedbackPolicy d n := fun k u ↦
    if hSu : 0 < P.real (S k u) then ofProbDist (hpbar_dist k u hSu)
    else kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u)
  have hQ_eq : P.map φ = controlledPathLaw x₀ n π := by
    refine eq_controlledPathLaw_of_condProb x₀ inferInstance ?_ fun k u y ↦ ?_
    · rw [ae_map_iff hmφ.aemeasurable MeasurableSet.of_discrete]; exact hY.ae_eval_zero
    · rw [Measure.map_apply hmφ MeasurableSet.of_discrete,
        Measure.map_apply hmφ MeasurableSet.of_discrete]
      change P {ω | pathPrefix (φ ω) k.1 k.2.le = u ∧ Y k.succ ω = y} =
        ENNReal.ofReal (probVec (π k u) y) * P (S k u)
      have hint_y : Integrable (fun ω ↦ probVec (μ k ω) y) (P.restrict (S k u)) :=
        Integrable.of_bound ((measurable_probVec y).comp (hY.measurable_mu k)).aestronglyMeasurable
          1 (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (probVec_nonneg (μ k ω) y)]
            exact probVec_le_one (μ k ω) y)
      rw [hY.measure_prefix_succ k u y, show {ω | pathPrefix (φ ω) k.1 k.2.le = u} = S k u from rfl,
        ← ofReal_integral_eq_lintegral_ofReal hint_y
          (Eventually.of_forall fun _ ↦ probVec_nonneg _ _)]
      by_cases hSu : 0 < P.real (S k u)
      · have hπku :
            probVec (π k u) y = (P.real (S k u))⁻¹ * ∫ ω in S k u, probVec (μ k ω) y ∂P := by
          simp only [π, hSu, ↓reduceDIte, probVec_ofProbDist]
        have hint_mul :
            ∫ ω in S k u, probVec (μ k ω) y ∂P = probVec (π k u) y * P.real (S k u) := by
          rw [hπku]; field_simp [hSu.ne']
        rw [hint_mul, ENNReal.ofReal_mul (probVec_nonneg _ _), Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top P (S k u))]
      · have hP0 : P.real (S k u) = 0 := le_antisymm (not_lt.mp hSu) ENNReal.toReal_nonneg
        have hP_null : P (S k u) = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hP0 |>.resolve_right (measure_ne_top P _)
        rw [hP_null, mul_zero, Measure.restrict_eq_zero.mpr hP_null, integral_zero_measure,
          ENNReal.ofReal_zero]
  have hF_eq :
      ∫ w, F (TauCeti.Probability.empiricalMeasureOfFintype w) ∂(controlledPathLaw x₀ n π) =
        ∫ ω, F (TauCeti.Probability.empiricalMeasureOfFintype
          (fun i : Fin (n + 1) ↦ Y i ω)) ∂P := by
    rw [← hQ_eq]
    exact integral_map hmφ.aemeasurable (measurable_of_countable _).aestronglyMeasurable
  have hrel_le (k : Fin n) :
      ∫ w, relEnt (π k (pathPrefix w k.1 k.2.le))
          (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype (pathPrefix w k.1 k.2.le)))
          ∂(controlledPathLaw x₀ n π) ≤
        ∫ ω, relEnt (μ k ω) (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype
          (fun i : Fin (k.1 + 1) ↦ Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω))) ∂P := by
    let gk : (Fin (k.1 + 1) → Fin d) → ℝ := fun u ↦
      relEnt (π k u) (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u))
    have hL : ∫ w, gk (pathPrefix w k.1 k.2.le) ∂(controlledPathLaw x₀ n π) =
        ∑ u : Fin (k.1 + 1) → Fin d, P.real (S k u) * gk u := by
      rw [← hQ_eq, integral_map hmφ.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
        integral_eq_sum_fiber (fun ω ↦ pathPrefix (φ ω) k.1 k.2.le) (hm_pref k)
          (integrable_comp_finite gk (hm_pref k))]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [setIntegral_congr_fun (hSm k u) (fun ω hω ↦ by
          have : pathPrefix (φ ω) k.1 k.2.le = u := hω; rw [this]), setIntegral_const, smul_eq_mul]
    have hR : ∫ ω, relEnt (μ k ω) (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin (k.1 + 1) ↦ Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω))) ∂P =
        ∑ u : Fin (k.1 + 1) → Fin d, ∫ ω in S k u, relEnt (μ k ω)
          (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u)) ∂P := by
      rw [integral_eq_sum_fiber (fun ω ↦ pathPrefix (φ ω) k.1 k.2.le) (hm_pref k)
        (integrable_relEnt_kernelMap_process A hA hProbP hY.measurable_Y hY.measurable_mu k)]
      refine Finset.sum_congr rfl fun u _ ↦ setIntegral_congr_fun (hSm k u) fun ω hω ↦ ?_
      rw [show (fun i : Fin (k.1 + 1) ↦ Y ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ k.2)⟩ ω) = u from
        funext fun i ↦ congrFun hω i]
    rw [show (∫ w, relEnt (π k (pathPrefix w k.1 k.2.le)) (kernelMap A hA
        (TauCeti.Probability.empiricalMeasureOfFintype (pathPrefix w k.1 k.2.le)))
        ∂(controlledPathLaw x₀ n π)) =
      ∫ w, gk (pathPrefix w k.1 k.2.le) ∂(controlledPathLaw x₀ n π) from rfl, hL, hR]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    by_cases hSu : 0 < P.real (S k u)
    · have hπku : π k u = ofProbDist (hpbar_dist k u hSu) := by simp only [π, hSu, ↓reduceDIte]
      dsimp only [gk]; rw [hπku]
      exact setIntegral_relEnt_ge_of_pos hProbP (hSm k u) hSu (hY.measurable_mu k)
        (kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u))
        (probVec_kernelMap_pos A hA _) (fun _ ↦ rfl) (hpbar_dist k u hSu)
    · have hP0 : P.real (S k u) = 0 := le_antisymm (not_lt.mp hSu) ENNReal.toReal_nonneg
      have hP_null : P (S k u) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hP0 |>.resolve_right (measure_ne_top P _)
      rw [hP0, zero_mul, Measure.restrict_eq_zero.mpr hP_null, integral_zero_measure]
  have hcost_le :
      controlledCost A hA n (controlledPathLaw x₀ n π) (fun i w ↦ w i)
          (fun k w ↦ π k (pathPrefix w k.1 k.2.le)) F ≤ controlledCost A hA n P Y μ F := by
    rw [controlledCost_eq_add_sum A hA inferInstance (fun i ↦ measurable_pi_apply i)
        (fun k ↦ measurable_of_countable _),
      controlledCost_eq_add_sum A hA hProbP hY.measurable_Y hY.measurable_mu, hF_eq]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hrel_le k) (by positivity)) _
  exact (neg_inv_log_le_controlledCost_feedback A hA x₀ hn π F).trans hcost_le

private noncomputable def gibbsPathMeasure (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) (n : ℕ) (F : ProbabilityMeasure (Fin d) → ℝ) :
    Measure (Fin (n + 1) → Fin d) :=
  let ν := controlledPathLaw x₀ n (reinforcedPolicy A hA n)
  let Φ : (Fin (n + 1) → Fin d) → ℝ :=
    fun w ↦ -(n : ℝ) * F (TauCeti.Probability.empiricalMeasureOfFintype w)
  let Z : ℝ := ∫ w, Real.exp (Φ w) ∂ν
  ν.withDensity (fun w ↦ ENNReal.ofReal (Real.exp (Φ w - Real.log Z)))

private lemma isProbabilityMeasure_gibbsPathMeasure (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) (n : ℕ) (F : ProbabilityMeasure (Fin d) → ℝ) :
    IsProbabilityMeasure (gibbsPathMeasure A hA x₀ n F) := by
  let ν := controlledPathLaw x₀ n (reinforcedPolicy A hA n)
  let Φ : (Fin (n + 1) → Fin d) → ℝ :=
    fun w ↦ -(n : ℝ) * F (TauCeti.Probability.empiricalMeasureOfFintype w)
  set Z : ℝ := ∫ w, Real.exp (Φ w) ∂ν
  have hZ : 0 < Z := integral_exp_pos Integrable.of_finite
  have hint : ∫ w, Real.exp (Φ w - Real.log Z) ∂ν = 1 := by
    have heq : (fun w ↦ Real.exp (Φ w - Real.log Z)) = fun w ↦ Real.exp (Φ w) / Z := by
      ext w; rw [Real.exp_sub, Real.exp_log hZ]
    rw [heq, integral_div, div_self hZ.ne']
  refine ⟨?_⟩
  rw [gibbsPathMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hint, ENNReal.ofReal_one]

/-- Attainment of the variational representation (`eq:varrep`): for every `n ≥ 1`, every reinforced
chain `(P₀, X)`, and every functional `F`, there exists a feedback policy `π` whose canonical
controlled chain achieves equality
`controlledCost ... = -n⁻¹ log E[exp(-n F(L^{n+1}))]`. -/
theorem exists_isControlledChain_eq_neg_inv_log (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {X : ℕ → Ω₀ → Fin d}
    (hX : IsReinforcedChain A hA x₀ P₀ X) (F : ProbabilityMeasure (Fin d) → ℝ) :
    ∃ π : FeedbackPolicy d n,
      IsControlledChain x₀ n (controlledPathLaw x₀ n π) (fun i w ↦ w i)
        (fun k w ↦ π k (pathPrefix w k.1 k.2.le)) ∧
      controlledCost A hA n (controlledPathLaw x₀ n π) (fun i w ↦ w i)
        (fun k w ↦ π k (pathPrefix w k.1 k.2.le)) F =
        -(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P₀) := by
  rw [hX.integral_exp_eq_controlledPathLaw n F]
  let ν := controlledPathLaw x₀ n (reinforcedPolicy A hA n)
  let Φ : (Fin (n + 1) → Fin d) → ℝ :=
    fun w ↦ -(n : ℝ) * F (TauCeti.Probability.empiricalMeasureOfFintype w)
  set Z : ℝ := ∫ w, Real.exp (Φ w) ∂ν
  have hZ : 0 < Z := integral_exp_pos Integrable.of_finite
  let Q := gibbsPathMeasure A hA x₀ n F
  have hProbQ : IsProbabilityMeasure Q := isProbabilityMeasure_gibbsPathMeasure A hA x₀ n F
  have hQ_ae_zero : ∀ᵐ w ∂Q, w 0 = x₀ := ae_zero_eq_of_singleton_null fun w hw ↦ by
    change gibbsPathMeasure A hA x₀ n F {w} = 0
    dsimp only [gibbsPathMeasure]
    rw [withDensity_apply _ (measurableSet_singleton w), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, controlledPathLaw_singleton,
      controlledWeight_eq_zero_of_ne x₀ (reinforcedPolicy A hA n) hw, zero_smul]
  let S (k : Fin n) (u : Fin (k.1 + 1) → Fin d) : Set (Fin (n + 1) → Fin d) :=
    {w | pathPrefix w k.1 k.2.le = u}
  have hp_dist (k : Fin n) (u : Fin (k.1 + 1) → Fin d) (hSu : 0 < Q.real (S k u)) :
      IsProbDist (fun y : Fin d ↦ Q.real (S k u ∩ {w | w k.succ = y}) / Q.real (S k u)) := by
    refine isProbDist_iff.mpr ⟨fun y ↦ div_nonneg ENNReal.toReal_nonneg hSu.le, ?_⟩
    rw [← Finset.sum_div]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)) : Set (Fin d))
        (fun y ↦ S k u ∩ {w | w k.succ = y}) := by
      intro y₁ _ y₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro w h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hunion : (⋃ y ∈ (Finset.univ : Finset (Fin d)), S k u ∩ {w | w k.succ = y}) = S k u := by
      ext w; simp
    have hmeas : Q (S k u) = ∑ y : Fin d, Q (S k u ∩ {w | w k.succ = y}) := by
      conv_lhs => rw [← hunion]
      exact measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)
    have hreal_sum : ∑ y : Fin d, Q.real (S k u ∩ {w | w k.succ = y}) = Q.real (S k u) := by
      simp only [Measure.real]; rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top Q _, ← hmeas]
    rw [hreal_sum, div_self hSu.ne']
  classical
  let π : FeedbackPolicy d n := fun k u ↦
    if hSu : 0 < Q.real (S k u) then ofProbDist (hp_dist k u hSu)
    else kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u)
  have hQ_eq : Q = controlledPathLaw x₀ n π := by
    refine eq_controlledPathLaw_of_condProb x₀ hProbQ hQ_ae_zero fun k u y ↦ ?_
    rw [show {w : Fin (n + 1) → Fin d | pathPrefix w k.1 k.2.le = u ∧ w k.succ = y} =
        S k u ∩ {w | w k.succ = y} from rfl,
      show {w : Fin (n + 1) → Fin d | pathPrefix w k.1 k.2.le = u} = S k u from rfl]
    by_cases hSu : 0 < Q.real (S k u)
    · have hπku : probVec (π k u) y = Q.real (S k u ∩ {w | w k.succ = y}) / Q.real (S k u) := by
        simp only [π, hSu, ↓reduceDIte, probVec_ofProbDist]
      have hnn : 0 ≤ Q.real (S k u ∩ {w | w k.succ = y}) / Q.real (S k u) :=
        div_nonneg measureReal_nonneg hSu.le
      rw [hπku]; conv_rhs =>
        rw [← ENNReal.ofReal_toReal (measure_ne_top Q (S k u)), ← Measure.real,
          ← ENNReal.ofReal_mul hnn, div_mul_cancel₀ _ hSu.ne', Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top Q _)]
    · have hQ0 : Q.real (S k u) = 0 := le_antisymm (not_lt.mp hSu) ENNReal.toReal_nonneg
      have hQ_null : Q (S k u) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hQ0 |>.resolve_right (measure_ne_top Q _)
      rw [hQ_null, mul_zero, measure_mono_null Set.inter_subset_left hQ_null]
  have hkl_ne : InformationTheory.klDiv Q ν ≠ ⊤ := by
    rw [hQ_eq]; exact klDiv_controlledPathLaw_reinforced_ne_top A hA x₀ n π
  have heq_kl : ∫ w, (Φ w - Real.log Z) ∂Q -
        ∫ w, (Set.univ.indicator (fun w ↦ Real.exp (Φ w - Real.log Z)) w - 1) ∂ν =
      (InformationTheory.klDiv Q ν).toReal :=
    (TauCeti.integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff
      (ae_of_all _ Set.mem_univ) Integrable.of_finite Integrable.of_finite hkl_ne).mpr
      (by simp only [Set.indicator_univ]; rfl)
  have hν_term : ∫ w, (Set.univ.indicator (fun w ↦ Real.exp (Φ w - Real.log Z)) w - 1) ∂ν = 0 := by
    simp only [Set.indicator_univ]
    rw [integral_sub Integrable.of_finite (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, one_mul, show ∫ w, Real.exp (Φ w - Real.log Z) ∂ν = 1 from by
        have heq : (fun w ↦ Real.exp (Φ w - Real.log Z)) = fun w ↦ Real.exp (Φ w) / Z := by
          ext w; rw [Real.exp_sub, Real.exp_log hZ]
        rw [heq, integral_div, div_self hZ.ne'], sub_self]
  rw [hν_term, sub_zero, integral_sub Integrable.of_finite (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul] at heq_kl
  have hcost : controlledCost A hA n (controlledPathLaw x₀ n π) (fun i w ↦ w i)
      (fun k w ↦ π k (pathPrefix w k.1 k.2.le)) F = -(n : ℝ)⁻¹ * Real.log Z := by
    rw [controlledCost_canonical_feedback, ← hQ_eq, ← heq_kl, show ∫ w, Φ w ∂Q =
        -(n : ℝ) * ∫ w, F (TauCeti.Probability.empiricalMeasureOfFintype w) ∂Q by
      simp only [Φ, integral_const_mul]]
    field_simp [(Nat.cast_pos.mpr hn).ne']; ring
  exact ⟨π, isControlledChain_controlledPathLaw x₀ n π, hcost⟩

/-- Variational representation (`eq:varrep`): for every `n ≥ 1`, every reinforced chain `(P₀, X)`,
and every functional `F : ProbabilityMeasure (Fin d) → ℝ`,
`-n⁻¹ log E[exp(-n F(L^{n+1}))] = inf { controlledCost A hA n P Y μ F }` over all controlled
systems `(Ω, P, Y, μ)` satisfying `IsControlledChain x₀ n P Y μ`. -/
theorem variational_rep (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {X : ℕ → Ω₀ → Fin d}
    (hX : IsReinforcedChain A hA x₀ P₀ X) (F : ProbabilityMeasure (Fin d) → ℝ) :
    -(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P₀) =
      sInf {c : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (Y : Fin (n + 1) → Ω → Fin d) (μ : Fin n → Ω → ProbabilityMeasure (Fin d)),
        IsControlledChain x₀ n P Y μ ∧ c = controlledCost A hA n P Y μ F} := by
  obtain ⟨π, hπ_ctrl, hπ_eq⟩ := exists_isControlledChain_eq_neg_inv_log A hA x₀ hn hX F
  refine le_antisymm
    (le_csInf ⟨_, Fin (n + 1) → Fin d, inferInstance, controlledPathLaw x₀ n π,
      fun i w ↦ w i, fun k w ↦ π k (pathPrefix w k.1 k.2.le), hπ_ctrl, rfl⟩
      fun _ ⟨_, _, _, _, _, hctrl, hc⟩ ↦
        hc ▸ le_controlledCost_of_isControlledChain A hA x₀ hn hX F hctrl)
    (csInf_le ⟨_, fun _ ⟨_, _, _, _, _, hctrl, hc⟩ ↦
      hc ▸ le_controlledCost_of_isControlledChain A hA x₀ hn hX F hctrl⟩
      ⟨Fin (n + 1) → Fin d, inferInstance, controlledPathLaw x₀ n π,
        fun i w ↦ w i, fun k w ↦ π k (pathPrefix w k.1 k.2.le), hπ_ctrl, hπ_eq.symm⟩)

/-- Feedback-policy form of the variational representation (`eq:varrep`): the infimum over all
`IsControlledChain` systems coincides with the infimum over deterministic history-dependent
`FeedbackPolicy d n`. -/
theorem variational_rep_feedback (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {X : ℕ → Ω₀ → Fin d}
    (hX : IsReinforcedChain A hA x₀ P₀ X) (F : ProbabilityMeasure (Fin d) → ℝ) :
    -(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P₀) =
      sInf {c : ℝ | ∃ π : FeedbackPolicy d n,
        c = controlledCost A hA n (controlledPathLaw x₀ n π) (fun i w ↦ w i)
          (fun k w ↦ π k (pathPrefix w k.1 k.2.le)) F} := by
  obtain ⟨π, _, hπ_eq⟩ := exists_isControlledChain_eq_neg_inv_log A hA x₀ hn hX F
  refine le_antisymm
    (le_csInf ⟨_, π, rfl⟩ fun _ ⟨π', hc⟩ ↦ hc ▸
      le_controlledCost_of_isControlledChain A hA x₀ hn hX F
        (isControlledChain_controlledPathLaw x₀ n π'))
    (csInf_le ⟨_, fun _ ⟨π', hc⟩ ↦ hc ▸
      le_controlledCost_of_isControlledChain A hA x₀ hn hX F
        (isControlledChain_controlledPathLaw x₀ n π')⟩
      ⟨π, hπ_eq.symm⟩)

end VariationalRep

end Papers.arxiv_2205_09291
