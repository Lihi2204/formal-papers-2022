module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, "Determinants from
   homomorphisms", arXiv:2204.10718 (v1), https://arxiv.org/abs/2204.10718. Original paper
   copyright (c) 2022 Radu Curticapean, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log

/-!
# Bounded Fan-In Straight-Line Arithmetic Circuits and Combinators

This module defines division-free bounded fan-in ($\le 2$) straight-line arithmetic circuits over
arbitrary commutative rings together with recursive evaluation, naturality along ring homomorphisms,
combinational depth, circuit combinators (`ofWires`, `mapInput`, `mapOutput`, `comp`, `prod`,
`pi`), scalar operation combinators, and $O(\log m)$-depth balanced binary summation trees,
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_10718.ArithWire`, `Papers.arxiv_2204_10718.ArithGate`,
  `Papers.arxiv_2204_10718.ArithGate.fanIn`, `Papers.arxiv_2204_10718.ArithGate.fanIn_le_two`,
  `Papers.arxiv_2204_10718.ArithCircuit`: stage wires, bounded fan-in ($\le 2$) ring gates
  (`neg`, `add`, `sub`, `mul`), and acyclic multi-output straight-line arithmetic circuits.
- `Papers.arxiv_2204_10718.ArithCircuit.gateVal`,
  `Papers.arxiv_2204_10718.ArithCircuit.wireVal`,
  `Papers.arxiv_2204_10718.ArithCircuit.eval`,
  `Papers.arxiv_2204_10718.ArithCircuit.map`,
  `Papers.arxiv_2204_10718.ArithCircuit.map_eval`,
  `Papers.arxiv_2204_10718.ArithCircuit.gateDepth`,
  `Papers.arxiv_2204_10718.ArithCircuit.wireDepth`,
  `Papers.arxiv_2204_10718.ArithCircuit.depth`,
  `Papers.arxiv_2204_10718.ArithCircuit.depth_le_size`: recursive evaluation over commutative
  rings, naturality along ring homomorphisms, and combinational depth bounded by gate size.
- `Papers.arxiv_2204_10718.ArithCircuit.ofWires`,
  `Papers.arxiv_2204_10718.ArithCircuit.mapInput`,
  `Papers.arxiv_2204_10718.ArithCircuit.mapOutput`,
  `Papers.arxiv_2204_10718.ArithCircuit.comp`,
  `Papers.arxiv_2204_10718.ArithCircuit.prod`,
  `Papers.arxiv_2204_10718.ArithCircuit.pi`,
  `Papers.arxiv_2204_10718.ArithCircuit.constScalar`,
  `Papers.arxiv_2204_10718.ArithCircuit.inputScalar`,
  `Papers.arxiv_2204_10718.ArithCircuit.negScalar`,
  `Papers.arxiv_2204_10718.ArithCircuit.add2`,
  `Papers.arxiv_2204_10718.ArithCircuit.sub2`,
  `Papers.arxiv_2204_10718.ArithCircuit.mul2`: circuit composition and scalar operation
  combinators.
- `Papers.arxiv_2204_10718.balancedSumCircuit`,
  `Papers.arxiv_2204_10718.eval_balancedSumCircuit`,
  `Papers.arxiv_2204_10718.size_balancedSumCircuit_le`,
  `Papers.arxiv_2204_10718.depth_balancedSumCircuit_le`: balanced binary summation trees of gate
  size at most $m$ and combinational depth at most $\lceil \log_2 m \rceil$.

## Source correspondence

Corresponds to `simple-det.tex` (`arXiv:2204.10718v1`):

- Section 1 (Introduction, lines 79–85): division-free ring operations and bounded fan-in
  arithmetic circuits of poly-logarithmic depth and polynomial size.
- Section 3 (`\label{sec:Algorithmic-applications}`, lines 386–446): parallel balanced binary
  tree reductions and arithmetic circuit combinators.
-/

@[expose] public section

namespace Papers.arxiv_2204_10718

/-! ### Stage Wires and Bounded Fan-In Arithmetic Gates -/

/-- A wire available at stage $s \in \mathbb{N}$ of a straight-line arithmetic circuit over scalar
type $R$ and input index type $\alpha$: a ring constant $c \in R$, a primary input variable
$x \in \alpha$, or the output of an earlier gate $j \in \mathrm{Fin}\, s$. -/
inductive ArithWire (R α : Type*) (s : ℕ) : Type _ where
  /-- Constant wire carrying scalar $c \in R$. -/
  | const (c : R) : ArithWire R α s
  /-- Primary input wire labeled by $x \in \alpha$. -/
  | input (x : α) : ArithWire R α s
  /-- Internal wire referencing an earlier gate $j \in \mathrm{Fin}\, s$. -/
  | gate (j : Fin s) : ArithWire R α s
  deriving DecidableEq

namespace ArithWire

section Ops

variable {R S α β : Type*} {s m : ℕ}

/-- Embeds a stage-$s$ wire as a stage-$m$ wire when $s \le m$. -/
def castLE (h : s ≤ m) : ArithWire R α s → ArithWire R α m
  | .const c => .const c | .input x => .input x | .gate j => .gate (j.castLE h)

@[simp, grind =] lemma castLE_const (h : s ≤ m) (c : R) :
    (const c : ArithWire R α s).castLE h = .const c := rfl
@[simp, grind =] lemma castLE_input (h : s ≤ m) (x : α) :
    (input x : ArithWire R α s).castLE h = .input x := rfl
@[simp, grind =] lemma castLE_gate (h : s ≤ m) (j : Fin s) :
    (gate j : ArithWire R α s).castLE h = .gate (j.castLE h) := rfl
@[simp, grind =] lemma castLE_rfl (w : ArithWire R α s) : w.castLE le_rfl = w := by cases w <;> rfl

/-- Shifts all internal gate indices of a stage-$s$ wire upward by $d \in \mathbb{N}$. -/
def shiftGates (d : ℕ) : ArithWire R α s → ArithWire R α (d + s)
  | .const c => .const c | .input x => .input x | .gate j => .gate ⟨d + j.val, by omega⟩

@[simp, grind =] lemma shiftGates_const (d : ℕ) (c : R) :
    (const c : ArithWire R α s).shiftGates d = .const c := rfl
@[simp, grind =] lemma shiftGates_input (d : ℕ) (x : α) :
    (input x : ArithWire R α s).shiftGates d = .input x := rfl
@[simp, grind =] lemma shiftGates_gate (d : ℕ) (j : Fin s) :
    (gate j : ArithWire R α s).shiftGates d = .gate ⟨d + j.val, by omega⟩ := rfl

/-- Relabels primary input variables along $f : \alpha \to \beta$ on a stage-$s$ wire. -/
def mapInput (f : α → β) : ArithWire R α s → ArithWire R β s
  | .const c => .const c | .input x => .input (f x) | .gate j => .gate j

@[simp, grind =] lemma mapInput_const (f : α → β) (c : R) :
    (const c : ArithWire R α s).mapInput f = .const c := rfl
@[simp, grind =] lemma mapInput_input (f : α → β) (x : α) :
    (input x : ArithWire R α s).mapInput f = .input (f x) := rfl
@[simp, grind =] lemma mapInput_gate (f : α → β) (j : Fin s) :
    (gate j : ArithWire R α s).mapInput f = .gate j := rfl

/-- Maps constant scalars along $f : R \to S$ on a stage-$s$ wire. -/
def map (f : R → S) : ArithWire R α s → ArithWire S α s
  | .const c => .const (f c) | .input x => .input x | .gate j => .gate j

@[simp, grind =] lemma map_const (f : R → S) (c : R) :
    (const c : ArithWire R α s).map f = .const (f c) := rfl
@[simp, grind =] lemma map_input (f : R → S) (x : α) :
    (input x : ArithWire R α s).map f = .input x := rfl
@[simp, grind =] lemma map_gate (f : R → S) (j : Fin s) :
    (gate j : ArithWire R α s).map f = .gate j := rfl

/-- Substitutes stage-$m$ wires `σ b` for input wires and shifts gate indices by $m$. -/
def substInput (σ : β → ArithWire R α m) : ArithWire R β s → ArithWire R α (m + s)
  | .const c => .const c
  | .input b => (σ b).castLE (Nat.le_add_right m s)
  | .gate j => .gate ⟨m + j.val, by omega⟩

@[simp, grind =] lemma substInput_const (σ : β → ArithWire R α m) (c : R) :
    (const c : ArithWire R β s).substInput σ = .const c := rfl
@[simp, grind =] lemma substInput_input (σ : β → ArithWire R α m) (b : β) :
    (input b : ArithWire R β s).substInput σ = (σ b).castLE (Nat.le_add_right m s) := rfl
@[simp, grind =] lemma substInput_gate (σ : β → ArithWire R α m) (j : Fin s) :
    (gate j : ArithWire R β s).substInput σ = .gate ⟨m + j.val, by omega⟩ := rfl

/-- Evaluates a stage-$s$ wire given input valuation $x : \alpha \to R$ and prior gate values
$\mathrm{prev} : \mathrm{Fin}\, s \to R$. -/
def evalVal (x : α → R) (prev : Fin s → R) : ArithWire R α s → R
  | .const c => c | .input a => x a | .gate j => prev j

@[simp, grind =] lemma evalVal_const (x : α → R) (prev : Fin s → R) (c : R) :
    (const c : ArithWire R α s).evalVal x prev = c := rfl
@[simp, grind =] lemma evalVal_input (x : α → R) (prev : Fin s → R) (a : α) :
    (input a : ArithWire R α s).evalVal x prev = x a := rfl
@[simp, grind =] lemma evalVal_gate (x : α → R) (prev : Fin s → R) (j : Fin s) :
    (gate j : ArithWire R α s).evalVal x prev = prev j := rfl

@[simp, grind =] lemma evalVal_castLE (h : s ≤ m) (x : α → R) (prev : Fin m → R)
    (w : ArithWire R α s) :
    (w.castLE h).evalVal x prev = w.evalVal x (fun j ↦ prev (j.castLE h)) := by cases w <;> rfl

@[simp, grind =] lemma evalVal_shiftGates (d : ℕ) (x : α → R) (prev : Fin (d + s) → R)
    (w : ArithWire R α s) :
    (w.shiftGates d).evalVal x prev = w.evalVal x (fun j ↦ prev ⟨d + j.val, by omega⟩) := by
  cases w <;> rfl

@[simp, grind =] lemma evalVal_mapInput (f : α → β) (x : β → R) (prev : Fin s → R)
    (w : ArithWire R α s) :
    (w.mapInput f).evalVal x prev = w.evalVal (x ∘ f) prev := by cases w <;> rfl

@[simp, grind =] lemma evalVal_map (f : R → S) (x : α → R) (prev : Fin s → R)
    (w : ArithWire R α s) :
    (w.map f).evalVal (f ∘ x) (f ∘ prev) = f (w.evalVal x prev) := by cases w <;> rfl

@[simp, grind =] lemma evalVal_substInput (σ : β → ArithWire R α m) (x : α → R)
    (prev : Fin (m + s) → R) (w : ArithWire R β s) :
    (w.substInput σ).evalVal x prev =
      w.evalVal
        (fun b ↦ (σ b).evalVal x (fun i ↦ prev (i.castLE (Nat.le_add_right m s))))
        (fun j ↦ prev ⟨m + j.val, by omega⟩) := by cases w <;> simp

/-- Combinational depth of a stage-$s$ wire given prior gate depths
$\mathrm{prev} : \mathrm{Fin}\, s \to \mathbb{N}$. -/
def depthVal (prev : Fin s → ℕ) : ArithWire R α s → ℕ
  | .const _ => 0 | .input _ => 0 | .gate j => prev j

@[simp, grind =] lemma depthVal_const (prev : Fin s → ℕ) (c : R) :
    (const c : ArithWire R α s).depthVal prev = 0 := rfl
@[simp, grind =] lemma depthVal_input (prev : Fin s → ℕ) (a : α) :
    (input a : ArithWire R α s).depthVal prev = 0 := rfl
@[simp, grind =] lemma depthVal_gate (prev : Fin s → ℕ) (j : Fin s) :
    (gate j : ArithWire R α s).depthVal prev = prev j := rfl

@[simp, grind =] lemma depthVal_castLE (h : s ≤ m) (prev : Fin m → ℕ) (w : ArithWire R α s) :
    (w.castLE h).depthVal prev = w.depthVal (fun j ↦ prev (j.castLE h)) := by cases w <;> rfl

@[simp, grind =] lemma depthVal_shiftGates (d : ℕ) (prev : Fin (d + s) → ℕ)
    (w : ArithWire R α s) :
    (w.shiftGates d).depthVal prev = w.depthVal (fun j ↦ prev ⟨d + j.val, by omega⟩) := by
  cases w <;> rfl

@[simp, grind =] lemma depthVal_mapInput (f : α → β) (prev : Fin s → ℕ) (w : ArithWire R α s) :
    (w.mapInput f).depthVal prev = w.depthVal prev := by cases w <;> rfl

@[simp, grind =] lemma depthVal_map (f : R → S) (prev : Fin s → ℕ) (w : ArithWire R α s) :
    (w.map f).depthVal prev = w.depthVal prev := by cases w <;> rfl

lemma depthVal_substInput_le (σ : β → ArithWire R α m) (prev : Fin (m + s) → ℕ)
    (prev₂ : Fin s → ℕ) {d : ℕ}
    (hσ : ∀ b, (σ b).depthVal (fun i ↦ prev (i.castLE (Nat.le_add_right m s))) ≤ d)
    (hprev : ∀ j : Fin s, prev ⟨m + j.val, by omega⟩ ≤ d + prev₂ j)
    (w : ArithWire R β s) :
    (w.substInput σ).depthVal prev ≤ d + w.depthVal prev₂ := by
  cases w with
  | const _ => simp
  | input b => simpa using hσ b
  | gate j => simpa using hprev j

end Ops

end ArithWire

/-- A bounded fan-in ($\le 2$) ring gate at stage $s \in \mathbb{N}$ over scalar type $R$ and
input variables $\alpha$: unary negation (`neg`), binary addition (`add`), binary subtraction
(`sub`), or binary multiplication (`mul`) of stage-$s$ wires. -/
inductive ArithGate (R α : Type*) (s : ℕ) : Type _ where
  /-- Unary negation gate $-w$. -/
  | neg (w : ArithWire R α s) : ArithGate R α s
  /-- Binary addition gate $w_1 + w_2$. -/
  | add (w₁ w₂ : ArithWire R α s) : ArithGate R α s
  /-- Binary subtraction gate $w_1 - w_2$. -/
  | sub (w₁ w₂ : ArithWire R α s) : ArithGate R α s
  /-- Binary multiplication gate $w_1 \cdot w_2$. -/
  | mul (w₁ w₂ : ArithWire R α s) : ArithGate R α s
  deriving DecidableEq

namespace ArithGate

section Ops

variable {R S α β : Type*} {s m : ℕ}

/-- Fan-in (number of input wires) of an arithmetic gate: $1$ for `neg` and $2$ for `add`, `sub`,
and `mul`. -/
def fanIn : ArithGate R α s → ℕ
  | .neg _ => 1 | .add _ _ => 2 | .sub _ _ => 2 | .mul _ _ => 2

/-- Definitional unfolding of `ArithGate.fanIn`. -/
lemma fanIn_def (g : ArithGate R α s) :
    g.fanIn = match g with | .neg _ => 1 | .add _ _ => 2 | .sub _ _ => 2 | .mul _ _ => 2 := rfl

@[simp, grind =] lemma fanIn_neg (w : ArithWire R α s) : (neg w).fanIn = 1 := rfl
@[simp, grind =] lemma fanIn_add (w₁ w₂ : ArithWire R α s) : (add w₁ w₂).fanIn = 2 := rfl
@[simp, grind =] lemma fanIn_sub (w₁ w₂ : ArithWire R α s) : (sub w₁ w₂).fanIn = 2 := rfl
@[simp, grind =] lemma fanIn_mul (w₁ w₂ : ArithWire R α s) : (mul w₁ w₂).fanIn = 2 := rfl

/-- Every `ArithGate` has fan-in at most $2$. -/
@[simp] lemma fanIn_le_two (g : ArithGate R α s) : g.fanIn ≤ 2 := by cases g <;> simp

/-- Embeds a stage-$s$ gate as a stage-$m$ gate when $s \le m$. -/
def castLE (h : s ≤ m) : ArithGate R α s → ArithGate R α m
  | .neg w => .neg (w.castLE h)
  | .add w₁ w₂ => .add (w₁.castLE h) (w₂.castLE h)
  | .sub w₁ w₂ => .sub (w₁.castLE h) (w₂.castLE h)
  | .mul w₁ w₂ => .mul (w₁.castLE h) (w₂.castLE h)

@[simp, grind =] lemma castLE_neg (h : s ≤ m) (w : ArithWire R α s) :
    (neg w).castLE h = .neg (w.castLE h) := rfl
@[simp, grind =] lemma castLE_add (h : s ≤ m) (w₁ w₂ : ArithWire R α s) :
    (add w₁ w₂).castLE h = .add (w₁.castLE h) (w₂.castLE h) := rfl
@[simp, grind =] lemma castLE_sub (h : s ≤ m) (w₁ w₂ : ArithWire R α s) :
    (sub w₁ w₂).castLE h = .sub (w₁.castLE h) (w₂.castLE h) := rfl
@[simp, grind =] lemma castLE_mul (h : s ≤ m) (w₁ w₂ : ArithWire R α s) :
    (mul w₁ w₂).castLE h = .mul (w₁.castLE h) (w₂.castLE h) := rfl
@[simp, grind =] lemma castLE_rfl (g : ArithGate R α s) : g.castLE le_rfl = g := by
  cases g <;> simp

/-- Shifts all internal gate indices referenced by a stage-$s$ gate upward by $d \in \mathbb{N}$. -/
def shiftGates (d : ℕ) : ArithGate R α s → ArithGate R α (d + s)
  | .neg w => .neg (w.shiftGates d)
  | .add w₁ w₂ => .add (w₁.shiftGates d) (w₂.shiftGates d)
  | .sub w₁ w₂ => .sub (w₁.shiftGates d) (w₂.shiftGates d)
  | .mul w₁ w₂ => .mul (w₁.shiftGates d) (w₂.shiftGates d)

@[simp, grind =] lemma shiftGates_neg (d : ℕ) (w : ArithWire R α s) :
    (neg w).shiftGates d = .neg (w.shiftGates d) := rfl
@[simp, grind =] lemma shiftGates_add (d : ℕ) (w₁ w₂ : ArithWire R α s) :
    (add w₁ w₂).shiftGates d = .add (w₁.shiftGates d) (w₂.shiftGates d) := rfl
@[simp, grind =] lemma shiftGates_sub (d : ℕ) (w₁ w₂ : ArithWire R α s) :
    (sub w₁ w₂).shiftGates d = .sub (w₁.shiftGates d) (w₂.shiftGates d) := rfl
@[simp, grind =] lemma shiftGates_mul (d : ℕ) (w₁ w₂ : ArithWire R α s) :
    (mul w₁ w₂).shiftGates d = .mul (w₁.shiftGates d) (w₂.shiftGates d) := rfl

/-- Relabels primary input variables along $f : \alpha \to \beta$ on a stage-$s$ gate. -/
def mapInput (f : α → β) : ArithGate R α s → ArithGate R β s
  | .neg w => .neg (w.mapInput f)
  | .add w₁ w₂ => .add (w₁.mapInput f) (w₂.mapInput f)
  | .sub w₁ w₂ => .sub (w₁.mapInput f) (w₂.mapInput f)
  | .mul w₁ w₂ => .mul (w₁.mapInput f) (w₂.mapInput f)

@[simp, grind =] lemma mapInput_neg (f : α → β) (w : ArithWire R α s) :
    (neg w).mapInput f = .neg (w.mapInput f) := rfl
@[simp, grind =] lemma mapInput_add (f : α → β) (w₁ w₂ : ArithWire R α s) :
    (add w₁ w₂).mapInput f = .add (w₁.mapInput f) (w₂.mapInput f) := rfl
@[simp, grind =] lemma mapInput_sub (f : α → β) (w₁ w₂ : ArithWire R α s) :
    (sub w₁ w₂).mapInput f = .sub (w₁.mapInput f) (w₂.mapInput f) := rfl
@[simp, grind =] lemma mapInput_mul (f : α → β) (w₁ w₂ : ArithWire R α s) :
    (mul w₁ w₂).mapInput f = .mul (w₁.mapInput f) (w₂.mapInput f) := rfl

/-- Maps constant scalars along $f : R \to S$ on a stage-$s$ gate. -/
def map (f : R → S) : ArithGate R α s → ArithGate S α s
  | .neg w => .neg (w.map f)
  | .add w₁ w₂ => .add (w₁.map f) (w₂.map f)
  | .sub w₁ w₂ => .sub (w₁.map f) (w₂.map f)
  | .mul w₁ w₂ => .mul (w₁.map f) (w₂.map f)

@[simp, grind =] lemma map_neg (f : R → S) (w : ArithWire R α s) :
    (neg w).map f = .neg (w.map f) := rfl
@[simp, grind =] lemma map_add (f : R → S) (w₁ w₂ : ArithWire R α s) :
    (add w₁ w₂).map f = .add (w₁.map f) (w₂.map f) := rfl
@[simp, grind =] lemma map_sub (f : R → S) (w₁ w₂ : ArithWire R α s) :
    (sub w₁ w₂).map f = .sub (w₁.map f) (w₂.map f) := rfl
@[simp, grind =] lemma map_mul (f : R → S) (w₁ w₂ : ArithWire R α s) :
    (mul w₁ w₂).map f = .mul (w₁.map f) (w₂.map f) := rfl

/-- Substitutes stage-$m$ wires `σ b` for input wires and shifts gate indices by $m$ on a
stage-$s$ gate. -/
def substInput (σ : β → ArithWire R α m) : ArithGate R β s → ArithGate R α (m + s)
  | .neg w => .neg (w.substInput σ)
  | .add w₁ w₂ => .add (w₁.substInput σ) (w₂.substInput σ)
  | .sub w₁ w₂ => .sub (w₁.substInput σ) (w₂.substInput σ)
  | .mul w₁ w₂ => .mul (w₁.substInput σ) (w₂.substInput σ)

@[simp, grind =] lemma substInput_neg (σ : β → ArithWire R α m) (w : ArithWire R β s) :
    (neg w).substInput σ = .neg (w.substInput σ) := rfl
@[simp, grind =] lemma substInput_add (σ : β → ArithWire R α m) (w₁ w₂ : ArithWire R β s) :
    (add w₁ w₂).substInput σ = .add (w₁.substInput σ) (w₂.substInput σ) := rfl
@[simp, grind =] lemma substInput_sub (σ : β → ArithWire R α m) (w₁ w₂ : ArithWire R β s) :
    (ArithGate.sub w₁ w₂).substInput σ = .sub (w₁.substInput σ) (w₂.substInput σ) := rfl
@[simp, grind =] lemma substInput_mul (σ : β → ArithWire R α m) (w₁ w₂ : ArithWire R β s) :
    (mul w₁ w₂).substInput σ = .mul (w₁.substInput σ) (w₂.substInput σ) := rfl

/-- Evaluates a stage-$s$ arithmetic gate in a commutative ring $R$ given input valuation
$x : \alpha \to R$ and prior gate values $\mathrm{prev} : \mathrm{Fin}\, s \to R$. -/
def evalVal [CommRing R] (x : α → R) (prev : Fin s → R) : ArithGate R α s → R
  | .neg w => -w.evalVal x prev
  | .add w₁ w₂ => w₁.evalVal x prev + w₂.evalVal x prev
  | .sub w₁ w₂ => w₁.evalVal x prev - w₂.evalVal x prev
  | .mul w₁ w₂ => w₁.evalVal x prev * w₂.evalVal x prev

@[simp, grind =] lemma evalVal_neg [CommRing R] (x : α → R) (prev : Fin s → R)
    (w : ArithWire R α s) : (neg w).evalVal x prev = -w.evalVal x prev := rfl
@[simp, grind =] lemma evalVal_add [CommRing R] (x : α → R) (prev : Fin s → R)
    (w₁ w₂ : ArithWire R α s) :
    (add w₁ w₂).evalVal x prev = w₁.evalVal x prev + w₂.evalVal x prev := rfl
@[simp, grind =] lemma evalVal_sub [CommRing R] (x : α → R) (prev : Fin s → R)
    (w₁ w₂ : ArithWire R α s) :
    (sub w₁ w₂).evalVal x prev = w₁.evalVal x prev - w₂.evalVal x prev := rfl
@[simp, grind =] lemma evalVal_mul [CommRing R] (x : α → R) (prev : Fin s → R)
    (w₁ w₂ : ArithWire R α s) :
    (mul w₁ w₂).evalVal x prev = w₁.evalVal x prev * w₂.evalVal x prev := rfl

@[simp, grind =] lemma evalVal_castLE [CommRing R] (h : s ≤ m) (x : α → R) (prev : Fin m → R)
    (g : ArithGate R α s) :
    (g.castLE h).evalVal x prev = g.evalVal x (fun j ↦ prev (j.castLE h)) := by cases g <;> simp

@[simp, grind =] lemma evalVal_shiftGates [CommRing R] (d : ℕ) (x : α → R)
    (prev : Fin (d + s) → R) (g : ArithGate R α s) :
    (g.shiftGates d).evalVal x prev = g.evalVal x (fun j ↦ prev ⟨d + j.val, by omega⟩) := by
  cases g <;> simp

@[simp, grind =] lemma evalVal_mapInput [CommRing R] (f : α → β) (x : β → R) (prev : Fin s → R)
    (g : ArithGate R α s) :
    (g.mapInput f).evalVal x prev = g.evalVal (x ∘ f) prev := by cases g <;> simp

lemma map_evalVal [CommRing R] [CommRing S] (φ : R →+* S) (x : α → R) (prev : Fin s → R)
    (g : ArithGate R α s) :
    φ (g.evalVal x prev) = (g.map φ).evalVal (φ ∘ x) (φ ∘ prev) := by cases g <;> simp

@[simp, grind =] lemma evalVal_substInput [CommRing R] (σ : β → ArithWire R α m) (x : α → R)
    (prev : Fin (m + s) → R) (g : ArithGate R β s) :
    (g.substInput σ).evalVal x prev =
      g.evalVal
        (fun b ↦ (σ b).evalVal x (fun i ↦ prev (i.castLE (Nat.le_add_right m s))))
        (fun j ↦ prev ⟨m + j.val, by omega⟩) := by cases g <;> simp

/-- Combinational depth of a stage-$s$ gate given prior gate depths
$\mathrm{prev} : \mathrm{Fin}\, s \to \mathbb{N}$: one plus the maximum depth of its input wires. -/
def depthVal (prev : Fin s → ℕ) : ArithGate R α s → ℕ
  | .neg w => w.depthVal prev + 1
  | .add w₁ w₂ => max (w₁.depthVal prev) (w₂.depthVal prev) + 1
  | .sub w₁ w₂ => max (w₁.depthVal prev) (w₂.depthVal prev) + 1
  | .mul w₁ w₂ => max (w₁.depthVal prev) (w₂.depthVal prev) + 1

@[simp, grind =] lemma depthVal_neg (prev : Fin s → ℕ) (w : ArithWire R α s) :
    (neg w).depthVal prev = w.depthVal prev + 1 := rfl
@[simp, grind =] lemma depthVal_add (prev : Fin s → ℕ) (w₁ w₂ : ArithWire R α s) :
    (add w₁ w₂).depthVal prev = max (w₁.depthVal prev) (w₂.depthVal prev) + 1 := rfl
@[simp, grind =] lemma depthVal_sub (prev : Fin s → ℕ) (w₁ w₂ : ArithWire R α s) :
    (sub w₁ w₂).depthVal prev = max (w₁.depthVal prev) (w₂.depthVal prev) + 1 := rfl
@[simp, grind =] lemma depthVal_mul (prev : Fin s → ℕ) (w₁ w₂ : ArithWire R α s) :
    (mul w₁ w₂).depthVal prev = max (w₁.depthVal prev) (w₂.depthVal prev) + 1 := rfl

@[simp, grind =] lemma depthVal_castLE (h : s ≤ m) (prev : Fin m → ℕ) (g : ArithGate R α s) :
    (g.castLE h).depthVal prev = g.depthVal (fun j ↦ prev (j.castLE h)) := by cases g <;> simp

@[simp, grind =] lemma depthVal_shiftGates (d : ℕ) (prev : Fin (d + s) → ℕ)
    (g : ArithGate R α s) :
    (g.shiftGates d).depthVal prev = g.depthVal (fun j ↦ prev ⟨d + j.val, by omega⟩) := by
  cases g <;> simp

@[simp, grind =] lemma depthVal_mapInput (f : α → β) (prev : Fin s → ℕ) (g : ArithGate R α s) :
    (g.mapInput f).depthVal prev = g.depthVal prev := by cases g <;> simp

@[simp, grind =] lemma depthVal_map (f : R → S) (prev : Fin s → ℕ) (g : ArithGate R α s) :
    (g.map f).depthVal prev = g.depthVal prev := by cases g <;> simp

lemma depthVal_substInput_le (σ : β → ArithWire R α m) (prev : Fin (m + s) → ℕ)
    (prev₂ : Fin s → ℕ) {d : ℕ}
    (hσ : ∀ b, (σ b).depthVal (fun i ↦ prev (i.castLE (Nat.le_add_right m s))) ≤ d)
    (hprev : ∀ j : Fin s, prev ⟨m + j.val, by omega⟩ ≤ d + prev₂ j)
    (g : ArithGate R β s) :
    (g.substInput σ).depthVal prev ≤ d + g.depthVal prev₂ := by
  cases g with
  | neg w =>
    have hw := w.depthVal_substInput_le σ prev prev₂ hσ hprev
    simp only [substInput_neg, depthVal_neg]; omega
  | add w₁ w₂ =>
    have hw₁ := w₁.depthVal_substInput_le σ prev prev₂ hσ hprev
    have hw₂ := w₂.depthVal_substInput_le σ prev prev₂ hσ hprev
    simp only [substInput_add, depthVal_add]; omega
  | sub w₁ w₂ =>
    have hw₁ := w₁.depthVal_substInput_le σ prev prev₂ hσ hprev
    have hw₂ := w₂.depthVal_substInput_le σ prev prev₂ hσ hprev
    simp only [substInput_sub, depthVal_sub]; omega
  | mul w₁ w₂ =>
    have hw₁ := w₁.depthVal_substInput_le σ prev prev₂ hσ hprev
    have hw₂ := w₂.depthVal_substInput_le σ prev prev₂ hσ hprev
    simp only [substInput_mul, depthVal_mul]; omega

end Ops

end ArithGate

/-! ### Acyclic Multi-Output Straight-Line Arithmetic Circuits -/

/-- A bounded fan-in ($\le 2$) straight-line arithmetic circuit over scalar type $R$, primary input
index type $\alpha$, and output index type $\beta$: a gate count `size`, a topologically ordered
sequence of gates where gate $k$ draws inputs strictly from stage-$k$ wires
`ArithGate R α k.val`, and an indexed family of terminal `outputs` wires at stage `size`. -/
@[ext]
structure ArithCircuit (R α β : Type*) where
  /-- Total number of internal ring gates in the circuit. -/
  size : ℕ
  /-- Topologically ordered internal gates, where gate $k$ takes stage-$k$ wires. -/
  gates : ∀ k : Fin size, ArithGate R α k.val
  /-- Terminal output wires indexed by $\beta$ at stage `size`. -/
  outputs : β → ArithWire R α size

namespace ArithCircuit

section EvalAndDepth

variable {R S α β γ : Type*}

@[simp] lemma mk_size (s : ℕ) (g : ∀ k : Fin s, ArithGate R α k.val)
    (o : β → ArithWire R α s) : (ArithCircuit.mk s g o).size = s := rfl
@[simp] lemma mk_gates (s : ℕ) (g : ∀ k : Fin s, ArithGate R α k.val)
    (o : β → ArithWire R α s) : (ArithCircuit.mk s g o).gates = g := rfl
@[simp] lemma mk_outputs (s : ℕ) (g : ∀ k : Fin s, ArithGate R α k.val)
    (o : β → ArithWire R α s) : (ArithCircuit.mk s g o).outputs = o := rfl

/-- Value computed at internal gate $k \in \mathrm{Fin}\, C.\mathrm{size}$ of circuit $C$ over a
commutative ring $R$ under input valuation $x : \alpha \to R$. -/
def gateVal [CommRing R] (C : ArithCircuit R α β) (x : α → R) (k : Fin C.size) : R :=
  (C.gates k).evalVal x (fun j : Fin k.val ↦ C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Explicit unfolding equation for `ArithCircuit.gateVal` in terms of `ArithGate.evalVal`. -/
lemma gateVal_eq [CommRing R] (C : ArithCircuit R α β) (x : α → R) (k : Fin C.size) :
    C.gateVal x k =
      (C.gates k).evalVal x
        (fun j : Fin k.val ↦ C.gateVal x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateVal]

/-- Prefix-agreement invariance of `ArithCircuit.gateVal`: if two circuits share their first $m$
gates, their gate values agree at every index $k < m$. -/
lemma gateVal_congr_prefix [CommRing R] {C₁ : ArithCircuit R α β} {C₂ : ArithCircuit R α γ}
    {m : ℕ} (hm₁ : m ≤ C₁.size) (hm₂ : m ≤ C₂.size)
    (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (x : α → R) (k : ℕ) (hk : k < m) :
    C₁.gateVal x ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ =
      C₂.gateVal x ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rw [gateVal_eq, gateVal_eq, hg n hk]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

/-- Value carried by a terminal stage-`C.size` wire $w$ in circuit $C$ under input valuation
$x : \alpha \to R$. -/
def wireVal [CommRing R] (C : ArithCircuit R α β) (x : α → R) (w : ArithWire R α C.size) : R :=
  w.evalVal x (C.gateVal x)

/-- Definitional unfolding of `ArithCircuit.wireVal`. -/
lemma wireVal_def [CommRing R] (C : ArithCircuit R α β) (x : α → R)
    (w : ArithWire R α C.size) : C.wireVal x w = w.evalVal x (C.gateVal x) := rfl

@[simp, grind =] lemma wireVal_const [CommRing R] (C : ArithCircuit R α β) (x : α → R) (c : R) :
    C.wireVal x (.const c) = c := rfl
@[simp, grind =] lemma wireVal_input [CommRing R] (C : ArithCircuit R α β) (x : α → R) (a : α) :
    C.wireVal x (.input a) = x a := rfl
@[simp, grind =] lemma wireVal_gate [CommRing R] (C : ArithCircuit R α β) (x : α → R)
    (j : Fin C.size) : C.wireVal x (.gate j) = C.gateVal x j := rfl

/-- Evaluates all output wires of circuit $C$ over commutative ring $R$ at input valuation
$x : \alpha \to R$. -/
def eval [CommRing R] (C : ArithCircuit R α β) (x : α → R) : β → R :=
  fun b ↦ C.wireVal x (C.outputs b)

/-- Definitional unfolding of `ArithCircuit.eval`. -/
lemma eval_def [CommRing R] (C : ArithCircuit R α β) (x : α → R) :
    C.eval x = fun b ↦ C.wireVal x (C.outputs b) := rfl

lemma eval_apply [CommRing R] (C : ArithCircuit R α β) (x : α → R) (b : β) :
    C.eval x b = C.wireVal x (C.outputs b) := rfl

/-- Maps scalar constants throughout circuit $C$ along $f : R \to S$. -/
def map (f : R → S) (C : ArithCircuit R α β) : ArithCircuit S α β where
  size := C.size
  gates k := (C.gates k).map f
  outputs b := (C.outputs b).map f

@[simp, grind =] lemma size_map (f : R → S) (C : ArithCircuit R α β) :
    (C.map f).size = C.size := rfl
@[simp, grind =] lemma gates_map (f : R → S) (C : ArithCircuit R α β) (k : Fin (C.map f).size) :
    (C.map f).gates k = (C.gates (k.cast (size_map f C))).map f := rfl

/-- Naturality of internal gate evaluation along a ring homomorphism $\varphi : R \to+* S$. -/
lemma map_gateVal [CommRing R] [CommRing S] (C : ArithCircuit R α β) (φ : R →+* S)
    (x : α → R) (k : Fin (C.map φ).size) :
    (C.map φ).gateVal (φ ∘ x) k = φ (C.gateVal x (k.cast (size_map φ C))) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    rw [gateVal_eq, gateVal_eq, gates_map]
    dsimp only [Fin.val_cast]
    rw [ArithGate.map_evalVal]
    congr 1; ext j
    exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- Naturality of circuit evaluation along a ring homomorphism $\varphi : R \to+* S$. -/
@[simp] lemma map_eval [CommRing R] [CommRing S] (C : ArithCircuit R α β) (φ : R →+* S)
    (x : α → R) (b : β) :
    φ (C.eval x b) = (C.map φ).eval (φ ∘ x) b := by
  rw [eval_apply, eval_apply, wireVal_def, wireVal_def]
  dsimp only [map]
  symm
  calc
    ((C.outputs b).map φ).evalVal (φ ∘ x) ((C.map φ).gateVal (φ ∘ x))
      = ((C.outputs b).map φ).evalVal (φ ∘ x)
          (φ ∘ fun j : Fin C.size ↦ C.gateVal x j) := by
          congr 1; ext j
          exact C.map_gateVal φ x ⟨j.val, by simp only [size_map]; exact j.isLt⟩
    _ = φ ((C.outputs b).evalVal x (C.gateVal x)) := ArithWire.evalVal_map φ x _ _

/-- Function-level naturality of circuit evaluation along a ring homomorphism
$\varphi : R \to+* S$. -/
lemma eval_map [CommRing R] [CommRing S] (C : ArithCircuit R α β) (φ : R →+* S) (x : α → R) :
    (C.map φ).eval (φ ∘ x) = φ ∘ C.eval x := by
  ext b; exact (C.map_eval φ x b).symm

/-- Combinational depth of internal gate $k \in \mathrm{Fin}\, C.\mathrm{size}$ in circuit $C$. -/
def gateDepth (C : ArithCircuit R α β) (k : Fin C.size) : ℕ :=
  (C.gates k).depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Explicit unfolding equation for `ArithCircuit.gateDepth` in terms of `ArithGate.depthVal`. -/
lemma gateDepth_eq (C : ArithCircuit R α β) (k : Fin C.size) :
    C.gateDepth k =
      (C.gates k).depthVal
        (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [gateDepth]

/-- Prefix-agreement invariance of `ArithCircuit.gateDepth`: if two circuits share their first $m$
gates, their gate depths agree at every index $k < m$. -/
lemma gateDepth_congr_prefix {C₁ : ArithCircuit R α β} {C₂ : ArithCircuit R α γ} {m : ℕ}
    (hm₁ : m ≤ C₁.size) (hm₂ : m ≤ C₂.size)
    (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (k : ℕ) (hk : k < m) :
    C₁.gateDepth ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ =
      C₂.gateDepth ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rw [gateDepth_eq, gateDepth_eq, hg n hk]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

/-- Combinational depth of a stage-`C.size` wire $w$ in circuit $C$. -/
def wireDepth (C : ArithCircuit R α β) (w : ArithWire R α C.size) : ℕ :=
  w.depthVal C.gateDepth

/-- Definitional unfolding of `ArithCircuit.wireDepth`. -/
lemma wireDepth_def (C : ArithCircuit R α β) (w : ArithWire R α C.size) :
    C.wireDepth w = w.depthVal C.gateDepth := rfl

@[simp, grind =] lemma wireDepth_const (C : ArithCircuit R α β) (c : R) :
    C.wireDepth (.const c) = 0 := rfl
@[simp, grind =] lemma wireDepth_input (C : ArithCircuit R α β) (a : α) :
    C.wireDepth (.input a) = 0 := rfl
@[simp, grind =] lemma wireDepth_gate (C : ArithCircuit R α β) (j : Fin C.size) :
    C.wireDepth (.gate j) = C.gateDepth j := rfl

/-- Combinational depth of circuit $C$ over a finite output index type $\beta$, defined as the
supremum of wire depths across all output wires. -/
def depth [Fintype β] (C : ArithCircuit R α β) : ℕ :=
  Finset.univ.sup fun b ↦ C.wireDepth (C.outputs b)

/-- Definitional unfolding of `ArithCircuit.depth`. -/
lemma depth_def [Fintype β] (C : ArithCircuit R α β) :
    C.depth = Finset.univ.sup fun b ↦ C.wireDepth (C.outputs b) := rfl

/-- Every output wire of $C$ has combinational depth bounded by `C.depth`. -/
lemma wireDepth_outputs_le_depth [Fintype β] (C : ArithCircuit R α β) (b : β) :
    C.wireDepth (C.outputs b) ≤ C.depth := by
  rw [depth_def]
  exact Finset.le_sup (f := fun b ↦ C.wireDepth (C.outputs b)) (Finset.mem_univ b)

/-- Gate $k$ in a topologically ordered arithmetic circuit has depth at most $k + 1$. -/
lemma gateDepth_le_val_add_one (C : ArithCircuit R α β) (k : Fin C.size) :
    C.gateDepth k ≤ k.val + 1 := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    have hwire : ∀ w : ArithWire R α k.val,
        w.depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) ≤
          k.val := by
      intro w; cases w with
      | const _ => exact Nat.zero_le _
      | input _ => exact Nat.zero_le _
      | gate j =>
        simp only [ArithWire.depthVal_gate]
        have hj := ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl
        omega
    rw [gateDepth_eq]
    cases C.gates k with
    | neg w => exact Nat.add_le_add_right (hwire w) 1
    | add w₁ w₂ => exact Nat.add_le_add_right (max_le (hwire w₁) (hwire w₂)) 1
    | sub w₁ w₂ => exact Nat.add_le_add_right (max_le (hwire w₁) (hwire w₂)) 1
    | mul w₁ w₂ => exact Nat.add_le_add_right (max_le (hwire w₁) (hwire w₂)) 1

/-- Every stage-`C.size` wire in $C$ has combinational depth bounded by `C.size`. -/
lemma wireDepth_le_size (C : ArithCircuit R α β) (w : ArithWire R α C.size) :
    C.wireDepth w ≤ C.size := by
  cases w with
  | const _ => rw [wireDepth_const]; exact Nat.zero_le _
  | input _ => rw [wireDepth_input]; exact Nat.zero_le _
  | gate j => rw [wireDepth_gate]; exact le_trans (C.gateDepth_le_val_add_one j) j.isLt

/-- The combinational depth of any straight-line arithmetic circuit never exceeds its gate size. -/
lemma depth_le_size [Fintype β] (C : ArithCircuit R α β) : C.depth ≤ C.size := by
  rw [depth_def]
  exact Finset.sup_le fun b _ ↦ C.wireDepth_le_size (C.outputs b)

end EvalAndDepth

/-! ### Circuit Combinators -/

section Combinators

variable {R α α' β β' γ : Type*}

/-- Gate-free circuit of size $0$ and depth $0$ directly exposing stage-$0$ wires
$w : \beta \to \mathrm{ArithWire}\, R\, \alpha\, 0$. -/
def ofWires (w : β → ArithWire R α 0) : ArithCircuit R α β where
  size := 0
  gates k := Fin.elim0 k
  outputs := w

@[simp, grind =] lemma size_ofWires (w : β → ArithWire R α 0) : (ofWires w).size = 0 := rfl

@[simp, grind =] lemma depth_ofWires [Fintype β] (w : β → ArithWire R α 0) :
    (ofWires w).depth = 0 :=
  Nat.eq_zero_of_le_zero ((ofWires w).depth_le_size.trans (size_ofWires w).le)

@[simp, grind =] lemma eval_ofWires [CommRing R] (w : β → ArithWire R α 0) (x : α → R) :
    (ofWires w).eval x = fun b ↦ (w b).evalVal x Fin.elim0 := by
  ext b
  rw [eval_apply, wireVal_def]
  dsimp only [ofWires]
  congr 1; ext k; exact Fin.elim0 k

/-- Relabels primary input variables along $f : \alpha \to \alpha'$ throughout circuit $C$. -/
def mapInput (f : α → α') (C : ArithCircuit R α β) : ArithCircuit R α' β where
  size := C.size
  gates k := (C.gates k).mapInput f
  outputs b := (C.outputs b).mapInput f

@[simp, grind =] lemma size_mapInput (f : α → α') (C : ArithCircuit R α β) :
    (C.mapInput f).size = C.size := rfl
@[simp, grind =] lemma gates_mapInput (f : α → α') (C : ArithCircuit R α β)
    (k : Fin (C.mapInput f).size) :
    (C.mapInput f).gates k = (C.gates (k.cast (size_mapInput f C))).mapInput f := rfl

@[simp, grind =] lemma gateVal_mapInput [CommRing R] (f : α → α') (C : ArithCircuit R α β)
    (x : α' → R) (k : Fin (C.mapInput f).size) :
    (C.mapInput f).gateVal x k = C.gateVal (x ∘ f) (k.cast (size_mapInput f C)) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    rw [gateVal_eq, gateVal_eq, gates_mapInput]
    dsimp only [Fin.val_cast]
    rw [ArithGate.evalVal_mapInput]
    congr 1; ext j
    exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

@[simp, grind =] lemma eval_mapInput [CommRing R] (f : α → α') (C : ArithCircuit R α β)
    (x : α' → R) : (C.mapInput f).eval x = C.eval (x ∘ f) := by
  ext b
  rw [eval_apply, eval_apply, wireVal_def, wireVal_def]
  dsimp only [mapInput]
  rw [ArithWire.evalVal_mapInput]
  congr 1; ext j
  exact C.gateVal_mapInput f x ⟨j.val, by simp only [size_mapInput]; exact j.isLt⟩

@[simp, grind =] lemma gateDepth_mapInput (f : α → α') (C : ArithCircuit R α β)
    (k : Fin (C.mapInput f).size) :
    (C.mapInput f).gateDepth k = C.gateDepth (k.cast (size_mapInput f C)) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    rw [gateDepth_eq, gateDepth_eq, gates_mapInput]
    dsimp only [Fin.val_cast]
    rw [ArithGate.depthVal_mapInput]
    congr 1; ext j
    exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- Relabeling primary input variables preserves combinational depth. -/
@[simp, grind =] lemma depth_mapInput [Fintype β] (f : α → α') (C : ArithCircuit R α β) :
    (C.mapInput f).depth = C.depth := by
  rw [depth_def, depth_def]
  congr 1; ext b
  rw [wireDepth_def, wireDepth_def]
  dsimp only [mapInput]
  rw [ArithWire.depthVal_mapInput]
  congr 1; ext j
  exact C.gateDepth_mapInput f ⟨j.val, by simp only [size_mapInput]; exact j.isLt⟩

/-- Reindexes output wires of circuit $C$ along $g : \beta' \to \beta$ without changing internal
gates. -/
def mapOutput (g : β' → β) (C : ArithCircuit R α β) : ArithCircuit R α β' where
  size := C.size
  gates := C.gates
  outputs b' := C.outputs (g b')

@[simp, grind =] lemma size_mapOutput (g : β' → β) (C : ArithCircuit R α β) :
    (C.mapOutput g).size = C.size := rfl

@[simp, grind =] lemma gateVal_mapOutput [CommRing R] (g : β' → β) (C : ArithCircuit R α β)
    (x : α → R) (k : Fin (C.mapOutput g).size) :
    (C.mapOutput g).gateVal x k = C.gateVal x (k.cast (size_mapOutput g C)) :=
  gateVal_congr_prefix (size_mapOutput g C).symm.le le_rfl (fun _ _ ↦ rfl) x k.val
    (k.cast (size_mapOutput g C)).isLt

@[simp, grind =] lemma eval_mapOutput [CommRing R] (g : β' → β) (C : ArithCircuit R α β)
    (x : α → R) : (C.mapOutput g).eval x = C.eval x ∘ g := by
  ext b'
  rw [Function.comp_apply, eval_apply, eval_apply, wireVal_def, wireVal_def]
  dsimp only [mapOutput]
  congr 1; ext j
  exact C.gateVal_mapOutput g x ⟨j.val, by simp only [size_mapOutput]; exact j.isLt⟩

@[simp, grind =] lemma gateDepth_mapOutput (g : β' → β) (C : ArithCircuit R α β)
    (k : Fin (C.mapOutput g).size) :
    (C.mapOutput g).gateDepth k = C.gateDepth (k.cast (size_mapOutput g C)) :=
  gateDepth_congr_prefix (size_mapOutput g C).symm.le le_rfl (fun _ _ ↦ rfl) k.val
    (k.cast (size_mapOutput g C)).isLt

/-- Reindexing output wires never increases combinational depth. -/
lemma depth_mapOutput_le [Fintype β] [Fintype β'] (g : β' → β) (C : ArithCircuit R α β) :
    (C.mapOutput g).depth ≤ C.depth := by
  rw [depth_def]
  refine Finset.sup_le fun b' _ ↦ ?_
  have heq : (C.mapOutput g).wireDepth ((C.mapOutput g).outputs b') =
      C.wireDepth (C.outputs (g b')) := by
    rw [wireDepth_def, wireDepth_def]
    dsimp only [mapOutput]
    congr 1; ext j
    exact C.gateDepth_mapOutput g ⟨j.val, by simp only [size_mapOutput]; exact j.isLt⟩
  rw [heq]
  exact C.wireDepth_outputs_le_depth (g b')

/-- Sequential composition of $C_2 : \mathrm{ArithCircuit}\, R\, \beta\, \gamma$ after
$C_1 : \mathrm{ArithCircuit}\, R\, \alpha\, \beta$, substituting `C₁.outputs b` for `.input b` in
$C_2$ and shifting $C_2$'s gate indices upward by `C₁.size`. -/
def comp (C₂ : ArithCircuit R β γ) (C₁ : ArithCircuit R α β) : ArithCircuit R α γ where
  size := C₁.size + C₂.size
  gates k :=
    if hk : k.val < C₁.size then
      C₁.gates ⟨k.val, hk⟩
    else
      ((C₂.gates ⟨k.val - C₁.size, by omega⟩).substInput C₁.outputs).castLE
        (Nat.add_sub_of_le (Nat.not_lt.mp hk)).le
  outputs c := (C₂.outputs c).substInput C₁.outputs

@[simp, grind =] lemma size_comp (C₂ : ArithCircuit R β γ) (C₁ : ArithCircuit R α β) :
    (C₂.comp C₁).size = C₁.size + C₂.size := rfl

private lemma gates_comp_lt (C₂ : ArithCircuit R β γ) (C₁ : ArithCircuit R α β)
    (k : Fin (C₂.comp C₁).size) (hk : k.val < C₁.size) :
    (C₂.comp C₁).gates k = C₁.gates ⟨k.val, hk⟩ := by
  simp only [comp, hk, ↓reduceDIte]

private lemma gates_comp_add (C₂ : ArithCircuit R β γ) (C₁ : ArithCircuit R α β)
    (m : ℕ) (hm : m < C₂.size) :
    (C₂.comp C₁).gates ⟨C₁.size + m, by simp only [size_comp]; omega⟩ =
      (C₂.gates ⟨m, hm⟩).substInput C₁.outputs := by
  have hnot : ¬ C₁.size + m < C₁.size := by omega
  simp only [comp, hnot, ↓reduceDIte]
  generalize_proofs hp₁ hp₂
  revert hp₁ hp₂
  rw [Nat.add_sub_cancel_left]
  intro _ _
  exact ArithGate.castLE_rfl _

private lemma gateVal_comp_left [CommRing R] (C₂ : ArithCircuit R β γ) (C₁ : ArithCircuit R α β)
    (x : α → R) (i : Fin C₁.size) :
    (C₂.comp C₁).gateVal x ⟨i.val, by simp only [size_comp]; omega⟩ = C₁.gateVal x i :=
  gateVal_congr_prefix (by simp only [size_comp]; omega : C₁.size ≤ (C₂.comp C₁).size) le_rfl
    (fun m hm ↦ gates_comp_lt C₂ C₁ ⟨m, by simp only [size_comp]; omega⟩ hm) x i.val i.isLt

private lemma gateVal_comp_right [CommRing R] (C₂ : ArithCircuit R β γ) (C₁ : ArithCircuit R α β)
    (x : α → R) (j : Fin C₂.size) :
    (C₂.comp C₁).gateVal x ⟨C₁.size + j.val, by simp only [size_comp]; omega⟩ =
      C₂.gateVal (C₁.eval x) j := by
  obtain ⟨n, hn⟩ := j
  dsimp only
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [gateVal_eq, gateVal_eq, gates_comp_add C₂ C₁ m hn, ArithGate.evalVal_substInput]
    congr 1
    · ext b
      rw [eval_apply, wireVal_def]
      congr 1; ext i; exact gateVal_comp_left C₂ C₁ x i
    · ext j'
      exact ih j'.val j'.isLt (Nat.lt_trans j'.isLt hn)

/-- Sequential composition evaluates to functional composition of circuit evaluations. -/
@[simp, grind =] lemma eval_comp [CommRing R] (C₂ : ArithCircuit R β γ) (C₁ : ArithCircuit R α β)
    (x : α → R) : (C₂.comp C₁).eval x = C₂.eval (C₁.eval x) := by
  ext c
  rw [eval_apply, eval_apply, wireVal_def, wireVal_def]
  dsimp only [comp]
  rw [ArithWire.evalVal_substInput]
  congr 1
  · ext b
    rw [eval_apply, wireVal_def]
    congr 1; ext i; exact gateVal_comp_left C₂ C₁ x i
  · ext j
    exact gateVal_comp_right C₂ C₁ x j

private lemma gateDepth_comp_left (C₂ : ArithCircuit R β γ) (C₁ : ArithCircuit R α β)
    (i : Fin C₁.size) :
    (C₂.comp C₁).gateDepth ⟨i.val, by simp only [size_comp]; omega⟩ = C₁.gateDepth i :=
  gateDepth_congr_prefix (by simp only [size_comp]; omega : C₁.size ≤ (C₂.comp C₁).size) le_rfl
    (fun m hm ↦ gates_comp_lt C₂ C₁ ⟨m, by simp only [size_comp]; omega⟩ hm) i.val i.isLt

private lemma gateDepth_comp_right_le [Fintype β] (C₂ : ArithCircuit R β γ)
    (C₁ : ArithCircuit R α β) (j : Fin C₂.size) :
    (C₂.comp C₁).gateDepth ⟨C₁.size + j.val, by simp only [size_comp]; omega⟩ ≤
      C₁.depth + C₂.gateDepth j := by
  obtain ⟨n, hn⟩ := j
  dsimp only
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [gateDepth_eq, gateDepth_eq, gates_comp_add C₂ C₁ m hn]
    let prev1 : Fin (C₁.size + m) → ℕ :=
      fun k ↦ (C₂.comp C₁).gateDepth ⟨k.val, by simp only [size_comp]; omega⟩
    have hsub : ∀ b, (C₁.outputs b).depthVal
        (fun i ↦ prev1 (i.castLE (Nat.le_add_right C₁.size m))) ≤ C₁.depth := by
      intro b
      have heq : (C₁.outputs b).depthVal
          (fun i ↦ prev1 (i.castLE (Nat.le_add_right C₁.size m))) =
          C₁.wireDepth (C₁.outputs b) := by
        rw [wireDepth_def]
        congr 1; ext i; exact gateDepth_comp_left C₂ C₁ i
      rw [heq]; exact C₁.wireDepth_outputs_le_depth b
    have hprev : ∀ j' : Fin m, prev1 ⟨C₁.size + j'.val, by omega⟩ ≤
        C₁.depth + C₂.gateDepth ⟨j'.val, Nat.lt_trans j'.isLt hn⟩ :=
      fun j' ↦ ih j'.val j'.isLt (Nat.lt_trans j'.isLt hn)
    have hle := ArithGate.depthVal_substInput_le C₁.outputs prev1
      (fun j' : Fin m ↦ C₂.gateDepth ⟨j'.val, Nat.lt_trans j'.isLt hn⟩) hsub hprev
      (C₂.gates ⟨m, hn⟩)
    exact hle

/-- Combinational depth of sequential composition is at most the sum of the component depths. -/
lemma depth_comp_le [Fintype β] [Fintype γ] (C₂ : ArithCircuit R β γ) (C₁ : ArithCircuit R α β) :
    (C₂.comp C₁).depth ≤ C₁.depth + C₂.depth := by
  rw [depth_def]
  refine Finset.sup_le fun c _ ↦ ?_
  have hw : (C₂.comp C₁).wireDepth ((C₂.comp C₁).outputs c) ≤
      C₁.depth + C₂.wireDepth (C₂.outputs c) := by
    rw [wireDepth_def, wireDepth_def]
    dsimp only [comp]
    let prev1 : Fin (C₁.size + C₂.size) → ℕ :=
      fun k ↦ (C₂.comp C₁).gateDepth ⟨k.val, by simp only [size_comp]; exact k.isLt⟩
    have hsub : ∀ b, (C₁.outputs b).depthVal
        (fun i ↦ prev1 (i.castLE (Nat.le_add_right C₁.size C₂.size))) ≤ C₁.depth := by
      intro b
      have heq : (C₁.outputs b).depthVal
          (fun i ↦ prev1 (i.castLE (Nat.le_add_right C₁.size C₂.size))) =
          C₁.wireDepth (C₁.outputs b) := by
        rw [wireDepth_def]
        congr 1; ext i; exact gateDepth_comp_left C₂ C₁ i
      rw [heq]; exact C₁.wireDepth_outputs_le_depth b
    have hprev : ∀ j : Fin C₂.size, prev1 ⟨C₁.size + j.val, by omega⟩ ≤
        C₁.depth + C₂.gateDepth j :=
      fun j ↦ gateDepth_comp_right_le C₂ C₁ j
    exact ArithWire.depthVal_substInput_le C₁.outputs prev1 C₂.gateDepth hsub hprev
      (C₂.outputs c)
  exact le_trans hw (Nat.add_le_add_left (C₂.wireDepth_outputs_le_depth c) C₁.depth)

/-- Binary parallel product running $C_1 : \mathrm{ArithCircuit}\, R\, \alpha\, \beta_1$ and
$C_2 : \mathrm{ArithCircuit}\, R\, \alpha\, \beta_2$ side by side on shared input $\alpha$. -/
def prod {β₁ β₂ : Type*} (C₁ : ArithCircuit R α β₁) (C₂ : ArithCircuit R α β₂) :
    ArithCircuit R α (β₁ ⊕ β₂) where
  size := C₁.size + C₂.size
  gates k :=
    if hk : k.val < C₁.size then
      C₁.gates ⟨k.val, hk⟩
    else
      ((C₂.gates ⟨k.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE
        (Nat.add_sub_of_le (Nat.not_lt.mp hk)).le
  outputs
    | Sum.inl b₁ => (C₁.outputs b₁).castLE (Nat.le_add_right C₁.size C₂.size)
    | Sum.inr b₂ => (C₂.outputs b₂).shiftGates C₁.size

@[simp, grind =] lemma size_prod {β₁ β₂ : Type*} (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) : (C₁.prod C₂).size = C₁.size + C₂.size := rfl

private lemma gates_prod_lt {β₁ β₂ : Type*} (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) (k : Fin (C₁.prod C₂).size) (hk : k.val < C₁.size) :
    (C₁.prod C₂).gates k = C₁.gates ⟨k.val, hk⟩ := by
  simp only [prod, hk, ↓reduceDIte]

private lemma gates_prod_add {β₁ β₂ : Type*} (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) (m : ℕ) (hm : m < C₂.size) :
    (C₁.prod C₂).gates ⟨C₁.size + m, by simp only [size_prod]; omega⟩ =
      (C₂.gates ⟨m, hm⟩).shiftGates C₁.size := by
  have hnot : ¬ C₁.size + m < C₁.size := by omega
  simp only [prod, hnot, ↓reduceDIte]
  generalize_proofs hp₁ hp₂
  revert hp₁ hp₂
  rw [Nat.add_sub_cancel_left]
  intro _ _
  exact ArithGate.castLE_rfl _

private lemma gateVal_prod_left [CommRing R] {β₁ β₂ : Type*} (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) (x : α → R) (i : Fin C₁.size) :
    (C₁.prod C₂).gateVal x ⟨i.val, by simp only [size_prod]; omega⟩ = C₁.gateVal x i :=
  gateVal_congr_prefix (by simp only [size_prod]; omega : C₁.size ≤ (C₁.prod C₂).size) le_rfl
    (fun m hm ↦ gates_prod_lt C₁ C₂ ⟨m, by simp only [size_prod]; omega⟩ hm) x i.val i.isLt

private lemma gateVal_prod_right [CommRing R] {β₁ β₂ : Type*} (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) (x : α → R) (j : Fin C₂.size) :
    (C₁.prod C₂).gateVal x ⟨C₁.size + j.val, by simp only [size_prod]; omega⟩ =
      C₂.gateVal x j := by
  obtain ⟨n, hn⟩ := j
  dsimp only
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [gateVal_eq, gateVal_eq, gates_prod_add C₁ C₂ m hn, ArithGate.evalVal_shiftGates]
    congr 1; ext j'
    exact ih j'.val j'.isLt (Nat.lt_trans j'.isLt hn)

@[simp, grind =] lemma eval_prod [CommRing R] {β₁ β₂ : Type*} (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) (x : α → R) :
    (C₁.prod C₂).eval x = Sum.elim (C₁.eval x) (C₂.eval x) := by
  ext s; cases s with
  | inl b₁ =>
    rw [Sum.elim_inl, eval_apply, eval_apply, wireVal_def, wireVal_def]
    dsimp only [prod]
    rw [ArithWire.evalVal_castLE]
    congr 1; ext i; exact gateVal_prod_left C₁ C₂ x i
  | inr b₂ =>
    rw [Sum.elim_inr, eval_apply, eval_apply, wireVal_def, wireVal_def]
    dsimp only [prod]
    rw [ArithWire.evalVal_shiftGates]
    congr 1; ext j; exact gateVal_prod_right C₁ C₂ x j

private lemma gateDepth_prod_left {β₁ β₂ : Type*} (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) (i : Fin C₁.size) :
    (C₁.prod C₂).gateDepth ⟨i.val, by simp only [size_prod]; omega⟩ = C₁.gateDepth i :=
  gateDepth_congr_prefix (by simp only [size_prod]; omega : C₁.size ≤ (C₁.prod C₂).size) le_rfl
    (fun m hm ↦ gates_prod_lt C₁ C₂ ⟨m, by simp only [size_prod]; omega⟩ hm) i.val i.isLt

private lemma gateDepth_prod_right {β₁ β₂ : Type*} (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) (j : Fin C₂.size) :
    (C₁.prod C₂).gateDepth ⟨C₁.size + j.val, by simp only [size_prod]; omega⟩ =
      C₂.gateDepth j := by
  obtain ⟨n, hn⟩ := j
  dsimp only
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [gateDepth_eq, gateDepth_eq, gates_prod_add C₁ C₂ m hn, ArithGate.depthVal_shiftGates]
    congr 1; ext j'
    exact ih j'.val j'.isLt (Nat.lt_trans j'.isLt hn)

/-- Combinational depth of a binary parallel product is at most the maximum of the two depths. -/
lemma depth_prod_le {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂] (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) : (C₁.prod C₂).depth ≤ max C₁.depth C₂.depth := by
  rw [depth_def]
  refine Finset.sup_le fun s _ ↦ ?_
  cases s with
  | inl b₁ =>
    have heq : (C₁.prod C₂).wireDepth ((C₁.prod C₂).outputs (Sum.inl b₁)) =
        C₁.wireDepth (C₁.outputs b₁) := by
      rw [wireDepth_def, wireDepth_def]
      dsimp only [prod]
      rw [ArithWire.depthVal_castLE]
      congr 1; ext i; exact gateDepth_prod_left C₁ C₂ i
    rw [heq]; exact le_trans (C₁.wireDepth_outputs_le_depth b₁) (le_max_left _ _)
  | inr b₂ =>
    have heq : (C₁.prod C₂).wireDepth ((C₁.prod C₂).outputs (Sum.inr b₂)) =
        C₂.wireDepth (C₂.outputs b₂) := by
      rw [wireDepth_def, wireDepth_def]
      dsimp only [prod]
      rw [ArithWire.depthVal_shiftGates]
      congr 1; ext j; exact gateDepth_prod_right C₁ C₂ j
    rw [heq]; exact le_trans (C₂.wireDepth_outputs_le_depth b₂) (le_max_right _ _)

/-- Parallel indexed product concatenating the gate arrays of $m$ circuits
$C_i : \mathrm{ArithCircuit}\, R\, \alpha\, (\beta\, i)$ on shared primary input $\alpha$. -/
def pi : {m : ℕ} → {β : Fin m → Type*} → (∀ i : Fin m, ArithCircuit R α (β i)) →
    ArithCircuit R α (Σ i : Fin m, β i)
  | 0, _, _ => ofWires (fun p ↦ Fin.elim0 p.1)
  | m + 1, β, C =>
    ((pi (fun j : Fin m ↦ C j.castSucc)).prod (C (Fin.last m))).mapOutput
      (fun p ↦ Fin.lastCases (motive := fun i ↦ β i →
        (Σ j : Fin m, β j.castSucc) ⊕ β (Fin.last m))
        (fun b ↦ Sum.inr b) (fun j b ↦ Sum.inl ⟨j, b⟩) p.1 p.2)

@[simp, grind =] lemma size_pi {m : ℕ} {β : Fin m → Type*}
    (C : ∀ i : Fin m, ArithCircuit R α (β i)) :
    (ArithCircuit.pi C).size = ∑ i : Fin m, (C i).size := by
  induction m with
  | zero => simp [pi]
  | succ m ih => simp only [pi, size_mapOutput, size_prod, ih, Fin.sum_univ_castSucc]

@[simp, grind =] lemma eval_pi [CommRing R] {m : ℕ} {β : Fin m → Type*}
    (C : ∀ i : Fin m, ArithCircuit R α (β i)) (x : α → R) (i : Fin m) (b : β i) :
    (ArithCircuit.pi C).eval x ⟨i, b⟩ = (C i).eval x b := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [pi, eval_mapOutput, Function.comp_apply, eval_prod]
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simpa using ih (fun k ↦ C k.castSucc) j b

/-- Combinational depth of a parallel indexed product is bounded by the supremum of component
depths. -/
lemma depth_pi_le {m : ℕ} {β : Fin m → Type*} [∀ i, Fintype (β i)]
    (C : ∀ i : Fin m, ArithCircuit R α (β i)) :
    (ArithCircuit.pi C).depth ≤ Finset.univ.sup fun i : Fin m ↦ (C i).depth := by
  induction m with
  | zero => simp [pi]
  | succ m ih =>
    refine le_trans (depth_mapOutput_le _ _) (le_trans (depth_prod_le _ _) (max_le ?_ ?_))
    · refine le_trans (ih (fun j ↦ C j.castSucc)) (Finset.sup_le fun j _ ↦ ?_)
      exact Finset.le_sup (f := fun i : Fin (m + 1) ↦ (C i).depth) (Finset.mem_univ j.castSucc)
    · exact Finset.le_sup (f := fun i : Fin (m + 1) ↦ (C i).depth) (Finset.mem_univ (Fin.last m))

/-! ### Scalar Operation Combinators -/

/-- Scalar circuit of size $0$ and depth $0$ outputting constant $c \in R$. -/
def constScalar (c : R) : ArithCircuit R α Unit := ofWires (fun _ ↦ .const c)

@[simp, grind =] lemma size_constScalar (c : R) :
    (constScalar c : ArithCircuit R α Unit).size = 0 := by simp [constScalar]
@[simp, grind =] lemma depth_constScalar (c : R) :
    (constScalar c : ArithCircuit R α Unit).depth = 0 := by simp [constScalar]
@[simp, grind =] lemma eval_constScalar [CommRing R] (c : R) (x : α → R) :
    (constScalar c : ArithCircuit R α Unit).eval x () = c := by simp [constScalar]

/-- Scalar circuit of size $0$ and depth $0$ outputting primary input $a \in \alpha$. -/
def inputScalar (a : α) : ArithCircuit R α Unit := ofWires (fun _ ↦ .input a)

@[simp, grind =] lemma size_inputScalar (a : α) :
    (inputScalar a : ArithCircuit R α Unit).size = 0 := by simp [inputScalar]
@[simp, grind =] lemma depth_inputScalar (a : α) :
    (inputScalar a : ArithCircuit R α Unit).depth = 0 := by simp [inputScalar]
@[simp, grind =] lemma eval_inputScalar [CommRing R] (a : α) (x : α → R) :
    (inputScalar a : ArithCircuit R α Unit).eval x () = x a := by simp [inputScalar]

/-- Unary negation combinator negating the output of a scalar circuit $C$. -/
def negScalar (C : ArithCircuit R α Unit) : ArithCircuit R α Unit :=
  ArithCircuit.comp
    { size := 1
      gates := fun _ ↦ .neg (.input ())
      outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩ } C

@[simp, grind =] lemma size_negScalar (C : ArithCircuit R α Unit) :
    C.negScalar.size = C.size + 1 := by simp [negScalar]

@[simp, grind =] lemma eval_negScalar [CommRing R] (C : ArithCircuit R α Unit) (x : α → R) :
    C.negScalar.eval x () = -C.eval x () := by
  rw [negScalar, eval_comp, eval_apply, wireVal_def]
  dsimp only [ArithWire.evalVal]
  rw [gateVal_eq]
  rfl

lemma depth_negScalar_le (C : ArithCircuit R α Unit) : C.negScalar.depth ≤ C.depth + 1 := by
  rw [negScalar]
  refine le_trans (depth_comp_le _ _) ?_
  exact Nat.add_le_add_left (depth_le_size _) C.depth

/-- Binary addition combinator summing two scalar circuits $C_1, C_2$. -/
def add2 (C₁ C₂ : ArithCircuit R α Unit) : ArithCircuit R α Unit :=
  ArithCircuit.comp
    { size := 1
      gates := fun _ ↦ .add (.input (Sum.inl ())) (.input (Sum.inr ()))
      outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩ }
    (C₁.prod C₂)

@[simp, grind =] lemma size_add2 (C₁ C₂ : ArithCircuit R α Unit) :
    (add2 C₁ C₂).size = C₁.size + C₂.size + 1 := by simp [add2]

@[simp, grind =] lemma eval_add2 [CommRing R] (C₁ C₂ : ArithCircuit R α Unit) (x : α → R) :
    (add2 C₁ C₂).eval x () = C₁.eval x () + C₂.eval x () := by
  rw [add2, eval_comp, eval_prod, eval_apply, wireVal_def]
  dsimp only [ArithWire.evalVal]
  rw [gateVal_eq]
  rfl

lemma depth_add2_le (C₁ C₂ : ArithCircuit R α Unit) :
    (add2 C₁ C₂).depth ≤ max C₁.depth C₂.depth + 1 := by
  rw [add2]
  exact le_trans (depth_comp_le _ _) (Nat.add_le_add (depth_prod_le C₁ C₂) (depth_le_size _))

/-- Binary subtraction combinator subtracting two scalar circuits $C_1, C_2$. -/
def sub2 (C₁ C₂ : ArithCircuit R α Unit) : ArithCircuit R α Unit :=
  ArithCircuit.comp
    { size := 1
      gates := fun _ ↦ .sub (.input (Sum.inl ())) (.input (Sum.inr ()))
      outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩ }
    (C₁.prod C₂)

@[simp, grind =] lemma size_sub2 (C₁ C₂ : ArithCircuit R α Unit) :
    (sub2 C₁ C₂).size = C₁.size + C₂.size + 1 := by simp [sub2]

@[simp, grind =] lemma eval_sub2 [CommRing R] (C₁ C₂ : ArithCircuit R α Unit) (x : α → R) :
    (sub2 C₁ C₂).eval x () = C₁.eval x () - C₂.eval x () := by
  rw [sub2, eval_comp, eval_prod, eval_apply, wireVal_def]
  dsimp only [ArithWire.evalVal]
  rw [gateVal_eq]
  rfl

lemma depth_sub2_le (C₁ C₂ : ArithCircuit R α Unit) :
    (sub2 C₁ C₂).depth ≤ max C₁.depth C₂.depth + 1 := by
  rw [sub2]
  exact le_trans (depth_comp_le _ _) (Nat.add_le_add (depth_prod_le C₁ C₂) (depth_le_size _))

/-- Binary multiplication combinator multiplying two scalar circuits $C_1, C_2$. -/
def mul2 (C₁ C₂ : ArithCircuit R α Unit) : ArithCircuit R α Unit :=
  ArithCircuit.comp
    { size := 1
      gates := fun _ ↦ .mul (.input (Sum.inl ())) (.input (Sum.inr ()))
      outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩ }
    (C₁.prod C₂)

@[simp, grind =] lemma size_mul2 (C₁ C₂ : ArithCircuit R α Unit) :
    (mul2 C₁ C₂).size = C₁.size + C₂.size + 1 := by simp [mul2]

@[simp, grind =] lemma eval_mul2 [CommRing R] (C₁ C₂ : ArithCircuit R α Unit) (x : α → R) :
    (mul2 C₁ C₂).eval x () = C₁.eval x () * C₂.eval x () := by
  rw [mul2, eval_comp, eval_prod, eval_apply, wireVal_def]
  dsimp only [ArithWire.evalVal]
  rw [gateVal_eq]
  rfl

lemma depth_mul2_le (C₁ C₂ : ArithCircuit R α Unit) :
    (mul2 C₁ C₂).depth ≤ max C₁.depth C₂.depth + 1 := by
  rw [mul2]
  exact le_trans (depth_comp_le _ _) (Nat.add_le_add (depth_prod_le C₁ C₂) (depth_le_size _))

end Combinators

end ArithCircuit

/-! ### Balanced Binary Summation Trees -/

/-- Splits a finite sum over `Fin m` at `a + b = m`. -/
lemma sum_fin_split {M : Type*} [AddCommMonoid M] {m a b : ℕ} (hab : a + b = m)
    (x : Fin m → M) :
    ∑ i : Fin m, x i =
      (∑ i : Fin a, x ⟨i.val, by omega⟩) + (∑ j : Fin b, x ⟨a + j.val, by omega⟩) := by
  subst hab; rw [Fin.sum_univ_add]; rfl

/-- Balanced binary summation tree circuit computing $\sum_{i : \mathrm{Fin}\, m} x_i$ in gate size
at most $m$ and combinational depth at most $\lceil \log_2 m \rceil$. -/
def balancedSumCircuit (R : Type*) [CommRing R] (m : ℕ) : ArithCircuit R (Fin m) Unit :=
  if h0 : m = 0 then
    ArithCircuit.constScalar 0
  else if h1 : m = 1 then
    ArithCircuit.inputScalar ⟨0, by omega⟩
  else
    have hlt1 : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
    have hlt2 : m - m / 2 < m := by omega
    ArithCircuit.add2
      ((balancedSumCircuit R (m / 2)).mapInput (fun i ↦ ⟨i.val, by omega⟩))
      ((balancedSumCircuit R (m - m / 2)).mapInput (fun i ↦ ⟨m / 2 + i.val, by omega⟩))
termination_by m

/-- Explicit unfolding equation for `balancedSumCircuit`. -/
lemma balancedSumCircuit_def (R : Type*) [CommRing R] (m : ℕ) :
    balancedSumCircuit R m =
      if h0 : m = 0 then
        ArithCircuit.constScalar 0
      else if h1 : m = 1 then
        ArithCircuit.inputScalar ⟨0, by omega⟩
      else
        ArithCircuit.add2
          ((balancedSumCircuit R (m / 2)).mapInput (fun i ↦ ⟨i.val, by omega⟩))
          ((balancedSumCircuit R (m - m / 2)).mapInput (fun i ↦ ⟨m / 2 + i.val, by omega⟩)) := by
  rw [balancedSumCircuit]

/-- `balancedSumCircuit R m` evaluates to $\sum_{i : \mathrm{Fin}\, m} x_i$. -/
@[simp, grind =] lemma eval_balancedSumCircuit {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) : (balancedSumCircuit R m).eval x () = ∑ i : Fin m, x i := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    rw [balancedSumCircuit_def]
    split_ifs with h0 h1
    · subst h0; simp
    · subst h1; simp
    · simp only [ArithCircuit.eval_add2, ArithCircuit.eval_mapInput]
      rw [ih (n / 2) (by omega), ih (n - n / 2) (by omega)]
      exact (sum_fin_split (by omega : n / 2 + (n - n / 2) = n) x).symm

private lemma size_balancedSumCircuit_eq_pred (R : Type*) [CommRing R] (m : ℕ) :
    (balancedSumCircuit R m).size = m - 1 := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    rw [balancedSumCircuit_def]
    split_ifs with h0 h1
    · subst h0; simp
    · subst h1; simp
    · simp only [ArithCircuit.size_add2, ArithCircuit.size_mapInput]
      rw [ih (n / 2) (by omega), ih (n - n / 2) (by omega)]
      omega

/-- `balancedSumCircuit R m` uses at most $m$ addition gates. -/
lemma size_balancedSumCircuit_le (R : Type*) [CommRing R] (m : ℕ) :
    (balancedSumCircuit R m).size ≤ m := by
  rw [size_balancedSumCircuit_eq_pred]; omega

/-- `balancedSumCircuit R m` has combinational depth at most $\mathrm{Nat.clog}\, 2\, m$. -/
lemma depth_balancedSumCircuit_le (R : Type*) [CommRing R] (m : ℕ) :
    (balancedSumCircuit R m).depth ≤ Nat.clog 2 m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    rw [balancedSumCircuit_def]
    split_ifs with h0 h1
    · subst h0; simp
    · subst h1; simp
    · have hn1 : 1 < n := by omega
      have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn1
      set c := Nat.clog 2 n - 1
      have hc : Nat.clog 2 n = c + 1 := by omega
      have hpow : n ≤ 2 * 2 ^ c := by
        have hle : n ≤ 2 ^ (c + 1) := hc ▸ Nat.le_pow_clog (by decide) n
        simpa [Nat.pow_succ'] using hle
      have hleft_clog : Nat.clog 2 (n / 2) ≤ c :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
      have hright_clog : Nat.clog 2 (n - n / 2) ≤ c :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
      refine le_trans (ArithCircuit.depth_add2_le _ _) ?_
      simp only [ArithCircuit.depth_mapInput]
      have hl := le_trans (ih (n / 2) (by omega)) hleft_clog
      have hr := le_trans (ih (n - n / 2) (by omega)) hright_clog
      omega

end Papers.arxiv_2204_10718
