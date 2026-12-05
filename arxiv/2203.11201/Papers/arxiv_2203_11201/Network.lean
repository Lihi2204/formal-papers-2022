module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoze Wu, Aleksandar Zeljić, Guy Katz,
   Clark Barrett, "Efficient Neural Network Analysis with Sum-of-Infeasibilities",
   arXiv:2203.11201 (v1), https://arxiv.org/abs/2203.11201. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Layered ReLU Neural Networks, Verification Queries, and Activation Patterns

Formalizes layered feed-forward, convolutional, and residual ReLU neural networks, their pre- and
post-activation variables, verification properties and satisfiability queries, and activation
patterns.

## Main declarations

- `ReluNetwork`: finite layered neural network on neuron type `N` with `depth + 1` layers
  (`depth > 0`), layer assignment, weights, and biases.
- `ReluNetwork.IsInputNeuron`, `ReluNetwork.IsOutputNeuron`, `ReluNetwork.IsReluNeuron`,
  `ReluNetwork.Precedes`: neuron role predicates and layer-precedence relation.
- `ReluNetwork.evalPost`, `ReluNetwork.evalPre`, `ReluNetwork.evalOutput`: exact topological
  forward evaluation using `Real.relu` (`PaperLib.Analysis.Approximation.BarronRidge`).
- `NetVar`, `Assignment`, `VerificationProperty`, `VerificationQuery`: verification variables,
  real-valued variable assignments, input-output specifications, and exact satisfiability queries.
- `VerificationQuery.isSat_iff_not_holds`, `VerificationQuery.isUnsat_iff_holds`: exact
  equisatisfiability between a verification query and negation of the input-output specification.
- `ReluPhase`, `ActivationPattern`, `activationPatternOf`, `MatchesPattern`: phase assignments on
  ReLU neurons.

## Source correspondence

From `arXiv:2203.11201v1`, Section 3 (`30background.tex`):
- `30background.tex:4-18`: `ReluNetwork`, `IsInputNeuron`, `IsOutputNeuron`, `IsReluNeuron`,
  `Precedes`, `evalPost`, `evalPre`, `ReluPhase`, `ActivationPattern`, `MatchesPattern`.
- `30background.tex:20-56`: `NetVar`, `Assignment`, `VerificationProperty`, `VerificationQuery`,
  `VerificationQuery.Models`, `VerificationQuery.isSat_iff_not_holds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_11201

open scoped BigOperators

/-! ### 1. Layered ReLU Neural Networks -/

/-- A layered ReLU neural network with `depth + 1` topologically ordered layers
`L_0, ..., L_{depth}` (`0 < depth`) on a finite neuron type `N`. Layer `0` is the input layer,
layer `Fin.last depth` is the output layer (identity activation), and all intermediate layers
apply `Real.relu`. Connections are permitted from any neuron in a strictly earlier layer,
covering feed-forward, convolutional, and residual architectures. -/
@[ext]
structure ReluNetwork (N : Type*) where
  /-- Number of layer transitions `k` (`0 < k`), giving `k + 1` layers `0, ..., k`. -/
  depth : ℕ
  /-- Positivity of `depth` so the input layer `0` and output layer `Fin.last depth` are
  distinct. -/
  depthPos : 0 < depth
  /-- Topological layer index `0 ≤ layer n ≤ depth` of each neuron `n : N`. -/
  layer : N → Fin (depth + 1)
  /-- Connection weight `w_{ij}` from preceding neuron `j` to neuron `i`. -/
  weight : N → N → ℝ
  /-- Bias term `b_i` of neuron `i`. -/
  bias : N → ℝ

namespace ReluNetwork

section Roles

variable {N : Type*} (net : ReluNetwork N)

/-- A neuron belongs to the input layer `L_0`. -/
def IsInputNeuron (n : N) : Prop := net.layer n = 0

lemma isInputNeuron_def (n : N) : net.IsInputNeuron n = (net.layer n = 0) := rfl

lemma isInputNeuron_iff (n : N) : net.IsInputNeuron n ↔ net.layer n = 0 := Iff.rfl

/-- A neuron belongs to the output layer `L_{depth}`. -/
def IsOutputNeuron (n : N) : Prop := net.layer n = Fin.last net.depth

lemma isOutputNeuron_def (n : N) :
    net.IsOutputNeuron n = (net.layer n = Fin.last net.depth) := rfl

lemma isOutputNeuron_iff (n : N) :
    net.IsOutputNeuron n ↔ net.layer n = Fin.last net.depth := Iff.rfl

/-- A neuron belongs to an intermediate hidden layer and carries a ReLU activation. -/
def IsReluNeuron (n : N) : Prop := ¬ net.IsInputNeuron n ∧ ¬ net.IsOutputNeuron n

lemma isReluNeuron_def (n : N) :
    net.IsReluNeuron n = (¬ net.IsInputNeuron n ∧ ¬ net.IsOutputNeuron n) := rfl

lemma isReluNeuron_iff (n : N) :
    net.IsReluNeuron n ↔ ¬ net.IsInputNeuron n ∧ ¬ net.IsOutputNeuron n := Iff.rfl

/-- Topological precedence `n_j ≺ n_i`: the layer of `j` strictly precedes the layer of `i`. -/
def Precedes (j i : N) : Prop := net.layer j < net.layer i

lemma precedes_def (j i : N) : net.Precedes j i = (net.layer j < net.layer i) := rfl

lemma precedes_iff (j i : N) : net.Precedes j i ↔ net.layer j < net.layer i := Iff.rfl

/-- Subtype of input-layer neurons. -/
abbrev InputNeuron : Type _ := { n : N // net.IsInputNeuron n }

/-- Subtype of output-layer neurons. -/
abbrev OutputNeuron : Type _ := { n : N // net.IsOutputNeuron n }

/-- Subtype of intermediate ReLU neurons. -/
abbrev ReluNeuron : Type _ := { n : N // net.IsReluNeuron n }

/-- Subtype of non-input neurons (intermediate ReLU and output neurons). -/
abbrev NonInputNeuron : Type _ := { n : N // ¬ net.IsInputNeuron n }

/-- Subtype of non-output neurons (input and intermediate ReLU neurons). -/
abbrev NonOutputNeuron : Type _ := { n : N // ¬ net.IsOutputNeuron n }

/-- Input layer `0` is strictly before output layer `Fin.last depth`. -/
theorem zero_lt_last : (0 : Fin (net.depth + 1)) < Fin.last net.depth := by
  change (0 : ℕ) < net.depth
  exact net.depthPos

/-- An input neuron is never an output neuron. -/
theorem not_isOutputNeuron_of_isInput {n : N} (hn : net.IsInputNeuron n) :
    ¬ net.IsOutputNeuron n := by
  intro ho
  rw [isInputNeuron_iff] at hn
  rw [isOutputNeuron_iff] at ho
  have hlt := net.zero_lt_last
  rw [← hn, ← ho] at hlt
  exact lt_irrefl _ hlt

/-- An output neuron is never an input neuron. -/
theorem not_isInputNeuron_of_isOutput {n : N} (hn : net.IsOutputNeuron n) :
    ¬ net.IsInputNeuron n :=
  fun hi ↦ net.not_isOutputNeuron_of_isInput hi hn

/-- Every ReLU neuron is a non-input neuron. -/
theorem IsReluNeuron.not_isInput {n : N} (hn : net.IsReluNeuron n) : ¬ net.IsInputNeuron n := hn.1

/-- Every ReLU neuron is a non-output neuron. -/
theorem IsReluNeuron.not_isOutput {n : N} (hn : net.IsReluNeuron n) : ¬ net.IsOutputNeuron n :=
  hn.2

/-- A neuron preceding another neuron cannot belong to the output layer. -/
theorem Precedes.not_isOutput {j i : N} (h : net.Precedes j i) : ¬ net.IsOutputNeuron j := by
  intro hj
  rw [precedes_iff] at h
  rw [isOutputNeuron_iff] at hj
  rw [hj] at h
  exact not_lt_of_ge (Fin.le_last (net.layer i)) h

/-- A neuron preceded by another neuron cannot belong to the input layer. -/
theorem Precedes.not_isInput {j i : N} (h : net.Precedes j i) : ¬ net.IsInputNeuron i := by
  intro hi
  rw [precedes_iff] at h
  rw [isInputNeuron_iff] at hi
  rw [hi] at h
  exact not_lt_of_ge (Fin.zero_le (net.layer j)) h

instance instDecidablePredIsInputNeuron : DecidablePred net.IsInputNeuron := fun n ↦
  inferInstanceAs (Decidable (net.layer n = 0))

instance instDecidablePredIsOutputNeuron : DecidablePred net.IsOutputNeuron := fun n ↦
  inferInstanceAs (Decidable (net.layer n = Fin.last net.depth))

instance instDecidablePredIsReluNeuron : DecidablePred net.IsReluNeuron := fun n ↦
  inferInstanceAs (Decidable (¬ net.IsInputNeuron n ∧ ¬ net.IsOutputNeuron n))

instance instDecidableRelPrecedes : DecidableRel net.Precedes := fun j i ↦
  inferInstanceAs (Decidable (net.layer j < net.layer i))

end Roles

/-! ### 2. Forward Evaluation -/

section Evaluation

variable {N : Type*} [Fintype N] (net : ReluNetwork N)

/-- Post-activation value of every neuron `n : N` given input-layer values `x`, computed by
well-founded recursion on layer index `(net.layer n).val`. Input neurons return `x`,
intermediate neurons apply `Real.relu` to their affine pre-activation, and output neurons
apply the identity. -/
noncomputable def evalPost (x : net.InputNeuron → ℝ) (n : N) : ℝ :=
  if h0 : net.IsInputNeuron n then x ⟨n, h0⟩
  else
    let pre : ℝ :=
      net.bias n + ∑ j : N, if net.layer j < net.layer n then
        net.weight n j * evalPost x j else 0
    if net.IsOutputNeuron n then pre else Real.relu pre
termination_by (net.layer n).val
decreasing_by
  exact Fin.lt_def.mp ‹_›

/-- Pre-activation affine value `b_i + ∑_{n_j ≺ n_i} w_{ij} n_j^a` of a non-input neuron
`n : N` under input values `x`. -/
noncomputable def evalPre (x : net.InputNeuron → ℝ) (n : N) : ℝ :=
  net.bias n + ∑ j : N, if net.layer j < net.layer n then
    net.weight n j * net.evalPost x j else 0

lemma evalPre_def (x : net.InputNeuron → ℝ) (n : N) :
    net.evalPre x n =
      net.bias n + ∑ j : N, if net.layer j < net.layer n then
        net.weight n j * net.evalPost x j else 0 :=
  rfl

/-- At an input neuron, `evalPost` equals the input coordinate `x`. -/
@[simp, grind =]
theorem evalPost_of_isInput (x : net.InputNeuron → ℝ) {n : N} (hn : net.IsInputNeuron n) :
    net.evalPost x n = x ⟨n, hn⟩ := by
  rw [evalPost.eq_1]
  simp [hn]

/-- At a ReLU neuron, `evalPost` applies `Real.relu` to `evalPre`. -/
theorem evalPost_of_isRelu (x : net.InputNeuron → ℝ) {n : N} (hn : net.IsReluNeuron n) :
    net.evalPost x n = Real.relu (net.evalPre x n) := by
  rw [evalPost.eq_1]
  simp [hn.1, hn.2, evalPre]

/-- At an output neuron, `evalPost` applies the identity to `evalPre`. -/
theorem evalPost_of_isOutput (x : net.InputNeuron → ℝ) {n : N} (hn : net.IsOutputNeuron n) :
    net.evalPost x n = net.evalPre x n := by
  rw [evalPost.eq_1]
  simp [net.not_isInputNeuron_of_isOutput hn, hn, evalPre]

/-- Output-layer values computed by forward evaluation on input `x`. -/
noncomputable def evalOutput (x : net.InputNeuron → ℝ) : net.OutputNeuron → ℝ :=
  fun o ↦ net.evalPost x o.1

lemma evalOutput_def (x : net.InputNeuron → ℝ) :
    net.evalOutput x = fun o ↦ net.evalPost x o.1 :=
  rfl

@[simp, grind =]
theorem evalOutput_apply (x : net.InputNeuron → ℝ) (o : net.OutputNeuron) :
    net.evalOutput x o = net.evalPost x o.1 :=
  rfl

end Evaluation

end ReluNetwork

/-! ### 3. Network Variables and Variable Assignments -/

/-- The variable set `Var(N) = ⋃_{n ∉ L_k} {n^a} ∪ ⋃_{n ∉ L_0} {n^b}` of a layered ReLU
network. Post-activation variables `post n` exist for all non-output neurons, and
pre-activation variables `pre n` exist for all non-input neurons. -/
inductive NetVar {N : Type*} (net : ReluNetwork N) : Type _
  | post (n : N) (hn : ¬ net.IsOutputNeuron n) : NetVar net
  | pre (n : N) (hn : ¬ net.IsInputNeuron n) : NetVar net
  deriving DecidableEq

namespace NetVar

variable {N : Type*} (net : ReluNetwork N)

/-- Equivalence between `NetVar net` and the disjoint union of non-output and non-input
neurons. -/
def sumEquiv : NetVar net ≃ net.NonOutputNeuron ⊕ net.NonInputNeuron where
  toFun
    | .post n hn => Sum.inl ⟨n, hn⟩
    | .pre n hn => Sum.inr ⟨n, hn⟩
  invFun
    | Sum.inl ⟨n, hn⟩ => .post n hn
    | Sum.inr ⟨n, hn⟩ => .pre n hn
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rfl

instance instFintype [Fintype N] : Fintype (NetVar net) :=
  Fintype.ofEquiv _ (sumEquiv net).symm

end NetVar

/-- A real-valued assignment `α : Var(N) → ℝ` mapping network variables to real values. -/
abbrev Assignment {N : Type*} (net : ReluNetwork N) : Type _ := NetVar net → ℝ

section AssignmentAccessors

variable {N : Type*} (net : ReluNetwork N)

/-- Post-activation value `n^a` read from an assignment `α`: for non-output neurons this reads
`α (.post n _)`, and for output neurons `act_i = id` identifies `n^a` with `n^b = α (.pre n _)`. -/
def postVal (α : Assignment net) (n : N) : ℝ :=
  if h : net.IsOutputNeuron n then α (.pre n (net.not_isInputNeuron_of_isOutput h))
  else α (.post n h)

lemma postVal_def (α : Assignment net) (n : N) :
    postVal net α n =
      if h : net.IsOutputNeuron n then α (.pre n (net.not_isInputNeuron_of_isOutput h))
      else α (.post n h) :=
  rfl

@[simp, grind =]
lemma postVal_of_not_isOutput (α : Assignment net) {n : N} (hn : ¬ net.IsOutputNeuron n) :
    postVal net α n = α (.post n hn) := by
  simp [postVal_def, hn]

@[simp, grind =]
lemma postVal_of_isOutput (α : Assignment net) {n : N} (hn : net.IsOutputNeuron n) :
    postVal net α n = α (.pre n (net.not_isInputNeuron_of_isOutput hn)) := by
  simp [postVal_def, hn]

/-- Linearity of `α ↦ postVal net α n`. -/
theorem postVal_add (α₁ α₂ : Assignment net) (n : N) :
    postVal net (α₁ + α₂) n = postVal net α₁ n + postVal net α₂ n := by
  by_cases hn : net.IsOutputNeuron n <;> simp [hn]

/-- Scaling of `α ↦ postVal net α n`. -/
theorem postVal_smul (c : ℝ) (α : Assignment net) (n : N) :
    postVal net (c • α) n = c * postVal net α n := by
  by_cases hn : net.IsOutputNeuron n <;> simp [hn]

/-- Pre-activation value `n^b` read from an assignment `α` at a non-input neuron. -/
def preVal (α : Assignment net) (n : N) (hn : ¬ net.IsInputNeuron n) : ℝ :=
  α (.pre n hn)

lemma preVal_apply (α : Assignment net) (n : N) (hn : ¬ net.IsInputNeuron n) :
    preVal net α n hn = α (.pre n hn) :=
  rfl

/-- Linearity of `α ↦ preVal net α n hn`. -/
theorem preVal_add (α₁ α₂ : Assignment net) (n : N) (hn : ¬ net.IsInputNeuron n) :
    preVal net (α₁ + α₂) n hn = preVal net α₁ n hn + preVal net α₂ n hn :=
  rfl

/-- Scaling of `α ↦ preVal net α n hn`. -/
theorem preVal_smul (c : ℝ) (α : Assignment net) (n : N) (hn : ¬ net.IsInputNeuron n) :
    preVal net (c • α) n hn = c * preVal net α n hn :=
  rfl

/-- Input-layer restriction `x_in` extracted from a variable assignment `α`. -/
def inputOf (α : Assignment net) : net.InputNeuron → ℝ :=
  fun i ↦ α (.post i.1 (net.not_isOutputNeuron_of_isInput i.2))

lemma inputOf_apply (α : Assignment net) (i : net.InputNeuron) :
    inputOf net α i = α (.post i.1 (net.not_isOutputNeuron_of_isInput i.2)) :=
  rfl

/-- Output-layer restriction `y_out` extracted from a variable assignment `α`. -/
def outputOf (α : Assignment net) : net.OutputNeuron → ℝ :=
  fun o ↦ α (.pre o.1 (net.not_isInputNeuron_of_isOutput o.2))

lemma outputOf_apply (α : Assignment net) (o : net.OutputNeuron) :
    outputOf net α o = α (.pre o.1 (net.not_isInputNeuron_of_isOutput o.2)) :=
  rfl

end AssignmentAccessors

/-! ### 4. Verification Properties and Exact Verification Queries -/

/-- An input-output specification `P_in ⇒ P_out` on a layered ReLU network `net`. -/
@[ext]
structure VerificationProperty {N : Type*} (net : ReluNetwork N) where
  /-- Input precondition `P_in` constraining the input-layer values. -/
  pin : (net.InputNeuron → ℝ) → Prop
  /-- Output postcondition `P_out` constraining the output-layer values. -/
  pout : (net.OutputNeuron → ℝ) → Prop

namespace VerificationProperty

variable {N : Type*} {net : ReluNetwork N}

/-- A property `P = (P_in ⇒ P_out)` holds on `net` if every input satisfying `P_in` produces
an output satisfying `P_out`. -/
def Holds [Fintype N] (P : VerificationProperty net) : Prop :=
  ∀ x : net.InputNeuron → ℝ, P.pin x → P.pout (net.evalOutput x)

lemma holds_def [Fintype N] (P : VerificationProperty net) :
    P.Holds = (∀ x : net.InputNeuron → ℝ, P.pin x → P.pout (net.evalOutput x)) :=
  rfl

@[simp, grind =]
lemma holds_iff [Fintype N] (P : VerificationProperty net) :
    P.Holds ↔ ∀ x : net.InputNeuron → ℝ, P.pin x → P.pout (net.evalOutput x) :=
  Iff.rfl

end VerificationProperty

/-- A verification query `φ` pairs a layered ReLU network `net` with a verification property
`prop` whose negation `P_in ∧ ¬ P_out` is checked for satisfiability. -/
@[ext]
structure VerificationQuery {N : Type*} (net : ReluNetwork N) where
  /-- Specification `P = (P_in ⇒ P_out)` to verify on `net`. -/
  prop : VerificationProperty net

namespace VerificationQuery

section Constraints

variable {N : Type*} {net : ReluNetwork N}

/-- Linear equality constraints for all non-input neurons:
`n_i^b = b_i + ∑_{n_j ≺ n_i} w_{ij} n_j^a`. -/
def AffineHolds [Fintype N] (net : ReluNetwork N) (α : Assignment net) : Prop :=
  ∀ (n : N) (hn : ¬ net.IsInputNeuron n),
    preVal net α n hn =
      net.bias n + ∑ j : N, if net.layer j < net.layer n then
        net.weight n j * postVal net α j else 0

lemma affineHolds_def [Fintype N] (net : ReluNetwork N) (α : Assignment net) :
    AffineHolds net α =
      (∀ (n : N) (hn : ¬ net.IsInputNeuron n),
        preVal net α n hn =
          net.bias n + ∑ j : N, if net.layer j < net.layer n then
            net.weight n j * postVal net α j else 0) :=
  rfl

/-- Exact ReLU activation constraints for all hidden ReLU neurons:
`n_i^a = ReLU(n_i^b)`. -/
def ReluHolds (net : ReluNetwork N) (α : Assignment net) : Prop :=
  ∀ r : net.ReluNeuron,
    postVal net α r.1 = Real.relu (preVal net α r.1 r.2.not_isInput)

lemma reluHolds_def (net : ReluNetwork N) (α : Assignment net) :
    ReluHolds net α =
      (∀ r : net.ReluNeuron,
        postVal net α r.1 = Real.relu (preVal net α r.1 r.2.not_isInput)) :=
  rfl

/-- Negated specification constraint `P_in ∧ ¬ P_out` on input and output variables of `α`. -/
def NegPropHolds (q : VerificationQuery net) (α : Assignment net) : Prop :=
  q.prop.pin (inputOf net α) ∧ ¬ q.prop.pout (outputOf net α)

lemma negPropHolds_def (q : VerificationQuery net) (α : Assignment net) :
    NegPropHolds q α = (q.prop.pin (inputOf net α) ∧ ¬ q.prop.pout (outputOf net α)) :=
  rfl

/-- Exact query satisfaction `α ⊨ φ`: `α` satisfies the affine neuron equations, the exact
ReLU activation constraints, and `P_in ∧ ¬ P_out`. -/
def Models [Fintype N] (q : VerificationQuery net) (α : Assignment net) : Prop :=
  AffineHolds net α ∧ ReluHolds net α ∧ NegPropHolds q α

lemma models_def [Fintype N] (q : VerificationQuery net) (α : Assignment net) :
    q.Models α = (AffineHolds net α ∧ ReluHolds net α ∧ NegPropHolds q α) :=
  rfl

@[simp, grind =]
lemma models_iff [Fintype N] (q : VerificationQuery net) (α : Assignment net) :
    q.Models α ↔ AffineHolds net α ∧ ReluHolds net α ∧ NegPropHolds q α :=
  Iff.rfl

/-- A verification query `q` is satisfiable (`SAT`) if some variable assignment satisfies it. -/
def IsSat [Fintype N] (q : VerificationQuery net) : Prop := ∃ α : Assignment net, q.Models α

/-- A verification query `q` is unsatisfiable (`UNSAT`) if no variable assignment satisfies it. -/
def IsUnsat [Fintype N] (q : VerificationQuery net) : Prop := ¬ q.IsSat

variable [Fintype N]

/-- Canonical network assignment induced by input values `x`. -/
noncomputable def canonicalAssignment (net : ReluNetwork N) (x : net.InputNeuron → ℝ) :
    Assignment net
  | .post n _ => net.evalPost x n
  | .pre n _ => net.evalPre x n

@[simp, grind =]
lemma canonicalAssignment_post (net : ReluNetwork N) (x : net.InputNeuron → ℝ)
    (n : N) (hn : ¬ net.IsOutputNeuron n) :
    canonicalAssignment net x (.post n hn) = net.evalPost x n := rfl

@[simp, grind =]
lemma canonicalAssignment_pre (net : ReluNetwork N) (x : net.InputNeuron → ℝ)
    (n : N) (hn : ¬ net.IsInputNeuron n) :
    canonicalAssignment net x (.pre n hn) = net.evalPre x n := rfl

@[simp, grind =]
lemma inputOf_canonicalAssignment (net : ReluNetwork N) (x : net.InputNeuron → ℝ) :
    inputOf net (canonicalAssignment net x) = x := by
  ext ⟨n, hn⟩
  simp [inputOf, net.evalPost_of_isInput x hn]

@[simp, grind =]
lemma postVal_canonicalAssignment (net : ReluNetwork N) (x : net.InputNeuron → ℝ) (n : N) :
    postVal net (canonicalAssignment net x) n = net.evalPost x n := by
  by_cases hn : net.IsOutputNeuron n
  · rw [postVal_of_isOutput net _ hn, canonicalAssignment_pre, net.evalPost_of_isOutput x hn]
  · rw [postVal_of_not_isOutput net _ hn, canonicalAssignment_post]

@[simp, grind =]
lemma outputOf_canonicalAssignment (net : ReluNetwork N) (x : net.InputNeuron → ℝ) :
    outputOf net (canonicalAssignment net x) = net.evalOutput x := by
  ext ⟨o, ho⟩
  simp [outputOf, net.evalPost_of_isOutput x ho]

/-- Every input `x` induces an assignment satisfying all affine and ReLU constraints. -/
theorem affineHolds_and_reluHolds_canonicalAssignment
    (net : ReluNetwork N) (x : net.InputNeuron → ℝ) :
    AffineHolds net (canonicalAssignment net x) ∧
      ReluHolds net (canonicalAssignment net x) := by
  refine ⟨fun n hn ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · simp only [preVal_apply, canonicalAssignment_pre, net.evalPre_def,
      postVal_canonicalAssignment]
  · simp [preVal_apply, net.evalPost_of_isRelu x hr]

/-- An assignment satisfies all affine and ReLU constraints if and only if it equals the
canonical forward evaluation assignment of its input restriction `inputOf net α`. -/
theorem affineHolds_and_reluHolds_iff_eq_canonical
    (net : ReluNetwork N) (α : Assignment net) :
    AffineHolds net α ∧ ReluHolds net α ↔
      α = canonicalAssignment net (inputOf net α) := by
  constructor
  · rintro ⟨haff, hrelu⟩
    have hpost : ∀ (k : ℕ) (n : N), (net.layer n).val = k →
        postVal net α n = net.evalPost (inputOf net α) n := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro n hn
        by_cases h0 : net.IsInputNeuron n
        · rw [net.evalPost_of_isInput _ h0,
            postVal_of_not_isOutput net α (net.not_isOutputNeuron_of_isInput h0)]
          rfl
        · have hpre_eq : preVal net α n h0 = net.evalPre (inputOf net α) n := by
            rw [haff n h0, net.evalPre_def]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj
            · have hlt : (net.layer j).val < k := hn ▸ (Fin.lt_def.mp hj)
              rw [ih _ hlt j rfl]
            · rfl
          by_cases ho : net.IsOutputNeuron n
          · rw [net.evalPost_of_isOutput _ ho, postVal_of_isOutput net α ho]
            exact hpre_eq
          · have hr : net.IsReluNeuron n := ⟨h0, ho⟩
            rw [net.evalPost_of_isRelu _ hr, hrelu ⟨n, hr⟩, hpre_eq]
    funext v
    cases v with
    | post n hn =>
      simpa [postVal_of_not_isOutput net α hn] using hpost (net.layer n).val n rfl
    | pre n hn =>
      rw [canonicalAssignment_pre, net.evalPre_def, ← preVal_apply net α n hn, haff n hn]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [hpost (net.layer j).val j rfl]
      · rfl
  · intro hα
    rw [hα]
    exact affineHolds_and_reluHolds_canonicalAssignment net (inputOf net α)

/-- Equisatisfiability: a verification query `q` is satisfiable if and only if the specification
`q.prop` fails to hold on `net`. -/
theorem isSat_iff_not_holds (q : VerificationQuery net) :
    q.IsSat ↔ ¬ q.prop.Holds := by
  constructor
  · rintro ⟨α, haff, hrelu, hpin, hpout⟩ hholds
    have heq := (affineHolds_and_reluHolds_iff_eq_canonical net α).mp ⟨haff, hrelu⟩
    have hout : outputOf net α = net.evalOutput (inputOf net α) := by
      calc outputOf net α
          = outputOf net (canonicalAssignment net (inputOf net α)) := by rw [← heq]
        _ = net.evalOutput (inputOf net α) := outputOf_canonicalAssignment net _
    rw [hout] at hpout
    exact hpout (hholds (inputOf net α) hpin)
  · intro hnot
    rw [VerificationProperty.holds_iff] at hnot
    push Not at hnot
    obtain ⟨x, hx, hnx⟩ := hnot
    refine ⟨canonicalAssignment net x, ?_⟩
    have hcr := affineHolds_and_reluHolds_canonicalAssignment net x
    refine ⟨hcr.1, hcr.2, ?_⟩
    simp [NegPropHolds, hx, hnx]

/-- A verification query `q` is unsatisfiable if and only if the specification `q.prop` holds
on `net`. -/
theorem isUnsat_iff_holds (q : VerificationQuery net) :
    q.IsUnsat ↔ q.prop.Holds := by
  rw [IsUnsat, isSat_iff_not_holds, not_not]

end Constraints

end VerificationQuery

/-! ### 5. Activation Phases and Activation Patterns -/

/-- Phase choice for a single ReLU neuron: either `active` (`n^b ≥ 0`) or `inactive` (`n^b < 0`).
-/
inductive ReluPhase : Type
  | active
  | inactive
  deriving DecidableEq

namespace ReluPhase

/-- Invert a ReLU phase between `active` and `inactive`. -/
def flip : ReluPhase → ReluPhase
  | active => inactive
  | inactive => active

@[simp, grind =]
lemma flip_active : flip active = inactive := rfl

@[simp, grind =]
lemma flip_inactive : flip inactive = active := rfl

@[simp, grind =]
lemma flip_flip (p : ReluPhase) : flip (flip p) = p := by cases p <;> rfl

lemma flip_ne_self (p : ReluPhase) : flip p ≠ p := by cases p <;> decide

/-- Canonical equivalence between `ReluPhase` and `Bool`. -/
def toBoolEquiv : ReluPhase ≃ Bool where
  toFun
    | active => true
    | inactive => false
  invFun
    | true => active
    | false => inactive
  left_inv p := by cases p <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintype : Fintype ReluPhase :=
  Fintype.ofEquiv Bool toBoolEquiv.symm

lemma card_eq_two : Fintype.card ReluPhase = 2 := by
  rw [Fintype.card_congr toBoolEquiv, Fintype.card_bool]

instance instMeasurableSpace : MeasurableSpace ReluPhase := ⊤

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace ReluPhase :=
  ⟨fun _ ↦ trivial⟩

/-- Sign predicate prescribed by a ReLU phase `p` on pre-activation `x`. -/
def Matches (p : ReluPhase) (x : ℝ) : Prop :=
  match p with
  | active => 0 ≤ x
  | inactive => x < 0

@[simp, grind =]
lemma matches_active (x : ℝ) : Matches .active x ↔ 0 ≤ x := Iff.rfl

@[simp, grind =]
lemma matches_inactive (x : ℝ) : Matches .inactive x ↔ x < 0 := Iff.rfl

end ReluPhase

/-- An activation pattern assigns a phase (`active` or `inactive`) to every intermediate ReLU
neuron of `net`. -/
abbrev ActivationPattern {N : Type*} (net : ReluNetwork N) : Type _ :=
  net.ReluNeuron → ReluPhase

section ActivationPatterns

variable {N : Type*} (net : ReluNetwork N)

/-- Activation pattern induced by a variable assignment `α`: `active` when `0 ≤ n^b` and
`inactive` when `n^b < 0`. -/
noncomputable def activationPatternOf (α : Assignment net) : ActivationPattern net :=
  fun r ↦ if 0 ≤ preVal net α r.1 r.2.not_isInput then .active else .inactive

@[simp, grind =]
lemma activationPatternOf_apply (α : Assignment net) (r : net.ReluNeuron) :
    activationPatternOf net α r =
      if 0 ≤ preVal net α r.1 r.2.not_isInput then .active else .inactive :=
  rfl

/-- An assignment `α` matches an activation pattern `π` if every ReLU pre-activation value lies
in the sign region prescribed by `π`. -/
def MatchesPattern (α : Assignment net) (π : ActivationPattern net) : Prop :=
  ∀ r : net.ReluNeuron, (π r).Matches (preVal net α r.1 r.2.not_isInput)

lemma matchesPattern_def (α : Assignment net) (π : ActivationPattern net) :
    MatchesPattern net α π =
      (∀ r : net.ReluNeuron, (π r).Matches (preVal net α r.1 r.2.not_isInput)) :=
  rfl

@[simp, grind =]
lemma matchesPattern_iff (α : Assignment net) (π : ActivationPattern net) :
    MatchesPattern net α π ↔
      ∀ r : net.ReluNeuron, (π r).Matches (preVal net α r.1 r.2.not_isInput) :=
  Iff.rfl

/-- Every assignment matches its induced activation pattern `activationPatternOf net α`. -/
theorem matchesPattern_activationPatternOf (α : Assignment net) :
    MatchesPattern net α (activationPatternOf net α) := by
  intro r
  classical
  rw [activationPatternOf_apply]
  split_ifs with h
  · exact h
  · exact lt_of_not_ge h

/-- If `α` matches `π`, then `π` equals `activationPatternOf net α`. -/
theorem eq_activationPatternOf_of_matchesPattern {α : Assignment net} {π : ActivationPattern net}
    (h : MatchesPattern net α π) : π = activationPatternOf net α := by
  funext r
  classical
  have hr := h r
  rw [activationPatternOf_apply]
  cases hp : π r with
  | active =>
    rw [hp, ReluPhase.matches_active] at hr
    split_ifs with hle
    · rfl
    · exact absurd hr hle
  | inactive =>
    rw [hp, ReluPhase.matches_inactive] at hr
    split_ifs with hle
    · exact absurd hr (not_lt_of_ge hle)
    · rfl

/-- Cardinality of the space of activation patterns equals `2 ^ |R(N)|`. -/
theorem card_activationPattern [Fintype N] [DecidableEq N] :
    Fintype.card (ActivationPattern net) = 2 ^ Fintype.card net.ReluNeuron := by
  rw [Fintype.card_fun, ReluPhase.card_eq_two]

end ActivationPatterns

end Papers.arxiv_2203_11201
