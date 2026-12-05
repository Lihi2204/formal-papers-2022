module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brynmor Chapman and R. Ryan Williams,
   "Smaller ACC0 Circuits for Symmetric Functions", lipics-itcs-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_38.ModCircuits
public import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Compositional Program Builders on `Unbounded.extSignature`

This module provides compositional builders for `Program Unbounded.extSignature n g` tracking both
`Program.trace` under `Unbounded.extInterpretation` and `Program.wireDepthsWith extGateCost`
(free negations):

* `extConstNot`: 1-gate depth-`0` negation of input wire `0` (depth-`0` complementary pair).
* `addExtLayer`: appending a parallel layer of lines onto a base program.
* `weightedExtModLine`: a `MOD_{q * mult}` gate line computing a weighted linear combination with
  constant shift at depth `+1`.
* `shiftExtWire`, `appendExtProgram`, `exists_concatExtPrograms`: concatenating programs sharing
  the same `n` inputs.
* `rewireExtWire`, `rewireExtProgram`: substituting wires of a base program into the inputs of
  another program.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Shift gate indices of a wire by `g₁` (leaving input wires unchanged). -/
@[expose] def shiftExtWire {n g₂ : ℕ} (g₁ : ℕ) : Wire n g₂ → Wire n (g₁ + g₂)
  | .input i => .input i
  | .gate j => .gate (Fin.natAdd g₁ j)

theorem shiftExtWire_castSucc {n g₁ g₂ : ℕ} (w : Wire n g₂) :
    shiftExtWire g₁ w.castSucc = (shiftExtWire g₁ w).castSucc := by
  cases w with
  | input _ => rfl
  | gate j =>
    simp only [shiftExtWire, Wire.castSucc]
    congr 1

/-- A 1-gate `Unbounded.extSignature` program computing `!(x ⟨0, hn⟩)` at `extGateCost`-depth `0`.
Together with `Wire.input ⟨0, hn⟩`, this gives a depth-`0` complementary wire pair whose sum is
identically `1`, conjunction is `false`, and disjunction is `true`. -/
@[expose] def extConstNot (n : ℕ) (hn : 1 ≤ n) : Program Unbounded.extSignature n 1 :=
  Program.gate Program.empty ⟨.ac .not, fun _ => Wire.input ⟨0, hn⟩⟩

/-- The single gate of `extConstNot` evaluates to `!(x ⟨0, hn⟩)`. -/
theorem extConstNot_trace (g : ∀ m, BooleanFunction m) (n : ℕ) (hn : 1 ≤ n) (x : BitString n) :
    (extConstNot n hn).trace (Unbounded.extInterpretation g) x (.gate ⟨0, by omega⟩) =
      !(x ⟨0, hn⟩) := by
  have hlast : (⟨0, by omega⟩ : Fin 1) = Fin.last 0 := rfl
  rw [hlast, Program.trace_gateWire, Program.gateFunction]
  change (Program.gate (σ := Unbounded.extSignature) Program.empty
    ⟨.ac .not, fun _ => Wire.input ⟨0, hn⟩⟩).eval
    (Unbounded.extInterpretation g) x (Fin.last 0) = !(x ⟨0, hn⟩)
  rw [Program.eval_gate_last]
  rfl

/-- The single gate of `extConstNot` has `extGateCost`-depth `0`. -/
theorem extConstNot_wireDepth (n : ℕ) (hn : 1 ≤ n) :
    (extConstNot n hn).wireDepthsWith extGateCost (.gate ⟨0, by omega⟩) = 0 := by
  have hlast : (⟨0, by omega⟩ : Fin 1) = Fin.last 0 := rfl
  rw [hlast, Program.wireDepthsWith_gateWire, extConstNot, Program.depthsWith_gate_last,
    Line.depthWith_eq_sup]
  simp

/-- Append the first `k ≤ m` lines of a parallel layer `ls` onto `base`, where every line reads
only wires of `base`. -/
@[expose] def addExtLayer {n g m : ℕ} (base : Program Unbounded.extSignature n g)
    (ls : Fin m → Line Unbounded.extSignature n g) :
    (k : ℕ) → k ≤ m → Program Unbounded.extSignature n (g + k)
  | 0, _ => base
  | k + 1, hk =>
    Program.gate (addExtLayer base ls k (Nat.le_of_succ_le hk))
      ((ls ⟨k, hk⟩).mapWires (Wire.castAdd k))

/-- Existing wires retain their trace after `addExtLayer`. -/
theorem addExtLayer_trace_base {n g m : ℕ} (interp : ∀ ar, BooleanFunction ar)
    (base : Program Unbounded.extSignature n g)
    (ls : Fin m → Line Unbounded.extSignature n g) (k : ℕ) (hk : k ≤ m)
    (x : BitString n) (w : Wire n g) :
    (addExtLayer base ls k hk).trace (Unbounded.extInterpretation interp) x (w.castAdd k) =
      base.trace (Unbounded.extInterpretation interp) x w := by
  induction k with
  | zero => cases w <;> rfl
  | succ k ih =>
    have hcast : w.castAdd (k + 1) = (w.castAdd k).castSucc := by cases w <;> rfl
    rw [hcast, addExtLayer, Program.trace_gate_castSucc, ih (Nat.le_of_succ_le hk)]

/-- New gates appended by `addExtLayer` evaluate `ls j` on `base`'s wires. -/
theorem addExtLayer_trace_new {n g m : ℕ} (interp : ∀ ar, BooleanFunction ar)
    (base : Program Unbounded.extSignature n g)
    (ls : Fin m → Line Unbounded.extSignature n g) (k : ℕ) (hk : k ≤ m)
    (x : BitString n) (j : Fin k) :
    (addExtLayer base ls k hk).trace (Unbounded.extInterpretation interp) x
        (.gate (Fin.natAdd g j)) =
      (ls ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).eval (Unbounded.extInterpretation interp) x
        (base.eval (Unbounded.extInterpretation interp) x) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Program.trace_gateWire, Program.gateFunction]
      have hlast : Fin.natAdd g (Fin.last k) = Fin.last (g + k) :=
        Fin.ext (by simp [Fin.natAdd, Fin.last])
      rw [hlast]
      dsimp only [addExtLayer]
      refine (Program.eval_gate_last _ _ _ _).trans ?_
      simp only [Line.eval, Line.mapWires, Function.comp_def]
      congr 1; funext a
      exact addExtLayer_trace_base interp base ls k (Nat.le_of_succ_le hk) x _
    · have hcs : (Wire.gate (Fin.natAdd g j'.castSucc) : Wire n (g + (k + 1))) =
          (Wire.gate (Fin.natAdd g j') : Wire n (g + k)).castSucc :=
        congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
      rw [hcs, addExtLayer, Program.trace_gate_castSucc]
      exact ih (Nat.le_of_succ_le hk) j'

/-- Existing wires retain their `extGateCost`-depth after `addExtLayer`. -/
theorem addExtLayer_wireDepthsWith_base {n g m : ℕ}
    (base : Program Unbounded.extSignature n g)
    (ls : Fin m → Line Unbounded.extSignature n g) (k : ℕ) (hk : k ≤ m)
    (w : Wire n g) :
    (addExtLayer base ls k hk).wireDepthsWith extGateCost (w.castAdd k) =
      base.wireDepthsWith extGateCost w := by
  induction k with
  | zero => cases w <;> rfl
  | succ k ih =>
    have hcast : w.castAdd (k + 1) = (w.castAdd k).castSucc := by cases w <;> rfl
    rw [hcast, addExtLayer, Program.wireDepthsWith_gate_castSucc, ih (Nat.le_of_succ_le hk)]

/-- Each new gate appended by `addExtLayer` has `extGateCost`-depth equal to
`(ls j).depthWith extGateCost (base.wireDepthsWith extGateCost)`. -/
theorem addExtLayer_wireDepthsWith_new {n g m : ℕ}
    (base : Program Unbounded.extSignature n g)
    (ls : Fin m → Line Unbounded.extSignature n g) (k : ℕ) (hk : k ≤ m) (j : Fin k) :
    (addExtLayer base ls k hk).wireDepthsWith extGateCost (.gate (Fin.natAdd g j)) =
      (ls ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).depthWith extGateCost
        (base.wireDepthsWith extGateCost) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Program.wireDepthsWith_gateWire]
      have hlast : Fin.natAdd g (Fin.last k) = Fin.last (g + k) :=
        Fin.ext (by simp [Fin.natAdd, Fin.last])
      rw [hlast]
      dsimp only [addExtLayer]
      refine (Program.depthsWith_gate_last _ _ _).trans ?_
      rw [Line.depthWith_eq_sup, Line.depthWith_eq_sup]
      congr 1
      refine Finset.sup_congr rfl fun a _ => ?_
      exact addExtLayer_wireDepthsWith_base base ls k (Nat.le_of_succ_le hk) _
    · have hcs : (Wire.gate (Fin.natAdd g j'.castSucc) : Wire n (g + (k + 1))) =
          (Wire.gate (Fin.natAdd g j') : Wire n (g + k)).castSucc :=
        congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
      rw [hcs, addExtLayer, Program.wireDepthsWith_gate_castSucc]
      exact ih (Nat.le_of_succ_le hk) j'

/-- Helper: if every input wire of a line has `extGateCost`-depth `≤ D`, then the line has
`extGateCost`-depth `≤ D + extGateCost l.op`. -/
theorem line_depthWith_le {n g : ℕ} (l : Line Unbounded.extSignature n g)
    (depths : Wire n g → ℕ) (D : ℕ) (h : ∀ a, depths (l.wires a) ≤ D) :
    l.depthWith extGateCost depths ≤ D + extGateCost l.op := by
  rw [Line.depthWith_eq_sup]
  exact Nat.add_le_add_right (Finset.sup_le fun a _ => h a) _

/-- Build a `MOD_{m}` gate line in `Unbounded.extSignature` computing a weighted sum
`mult * (c + ∑ a, w a * wires a)` using `mult * c` complementary pairs `(x_0, ¬ x_0)` at depth `0`
for the constant shift `c`. -/
@[expose] noncomputable def weightedExtModLine {n g : ℕ} (hn : 1 ≤ n) (notGate : Fin g)
    (mult c : ℕ) {α : Type} [Fintype α] (w : α → ℕ) (wires : α → Wire n g) :
    Line Unbounded.extSignature n g :=
  let idxType := (Σ a : α, Fin (mult * w a)) ⊕ (Fin (mult * c) × Bool)
  let total := Fintype.card idxType
  let e : Fin total ≃ idxType := (Fintype.equivFinOfCardEq rfl).symm
  { op := .gate total
    wires := fun k =>
      match e k with
      | Sum.inl ⟨a, _⟩ => wires a
      | Sum.inr ⟨_, false⟩ => Wire.input ⟨0, hn⟩
      | Sum.inr ⟨_, true⟩ => Wire.gate notGate }

/-- Evaluation of `weightedExtModLine` under `Unbounded.extInterpretation (modGate (q * mult))`
when `notGate` computes `!(x ⟨0, hn⟩)` and `0 < mult`. -/
theorem weightedExtModLine_eval {n g q mult c : ℕ} (hmult : 0 < mult) (hn : 1 ≤ n)
    (notGate : Fin g) {α : Type} [Fintype α] (w : α → ℕ) (wires : α → Wire n g)
    (base : Program Unbounded.extSignature n g) (x : BitString n)
    (hnot : base.trace (Unbounded.extInterpretation (modGate (q * mult))) x (.gate notGate) =
      !(x ⟨0, hn⟩)) :
    (weightedExtModLine hn notGate mult c w wires).eval
        (Unbounded.extInterpretation (modGate (q * mult))) x
        (base.eval (Unbounded.extInterpretation (modGate (q * mult))) x) =
      decide ((c + ∑ a : α, w a *
        (base.trace (Unbounded.extInterpretation (modGate (q * mult))) x (wires a)).toNat) %
        q ≠ 0) := by
  let interp := Unbounded.extInterpretation (modGate (q * mult))
  let tr := base.trace interp x
  let idxType := (Σ a : α, Fin (mult * w a)) ⊕ (Fin (mult * c) × Bool)
  let total := Fintype.card idxType
  let e : Fin total ≃ idxType := (Fintype.equivFinOfCardEq rfl).symm
  change modGate (q * mult) total
    (fun k => tr ((weightedExtModLine hn notGate mult c w wires).wires k)) = _
  simp only [modGate]
  have hcard :
      #(Finset.univ.filter fun k : Fin total =>
        tr ((weightedExtModLine hn notGate mult c w wires).wires k) = true) =
      mult * (c + ∑ a : α, w a * (tr (wires a)).toNat) := by
    rw [Finset.card_filter]
    have hsum_eq :
        (∑ k : Fin total,
          if tr ((weightedExtModLine hn notGate mult c w wires).wires k) = true then 1 else 0) =
        ∑ u : idxType,
          match u with
          | Sum.inl ⟨a, _⟩ => if tr (wires a) = true then 1 else 0
          | Sum.inr ⟨_, false⟩ => if tr (Wire.input ⟨0, hn⟩) = true then 1 else 0
          | Sum.inr ⟨_, true⟩ => if tr (Wire.gate notGate) = true then 1 else 0 := by
      refine Fintype.sum_equiv e _ _ fun k => ?_
      dsimp only [weightedExtModLine]
      change (if tr (match e k with
        | Sum.inl ⟨a, _⟩ => wires a
        | Sum.inr ⟨_, false⟩ => Wire.input ⟨0, hn⟩
        | Sum.inr ⟨_, true⟩ => Wire.gate notGate) = true then 1 else 0) = _
      rcases e k with ⟨a, _⟩ | ⟨_, false | true⟩ <;> rfl
    rw [hsum_eq, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
    have hleft :
        (∑ a : α, ∑ _ : Fin (mult * w a), if tr (wires a) = true then 1 else 0) =
        mult * ∑ a : α, w a * (tr (wires a)).toNat := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
      cases tr (wires a) <;> simp
    have hright :
        (∑ x0 : Fin (mult * c), ∑ b : Bool,
          match (Sum.inr (x0, b) : idxType) with
          | Sum.inl ⟨a, _⟩ => if tr (wires a) = true then 1 else 0
          | Sum.inr ⟨_, false⟩ => if tr (Wire.input ⟨0, hn⟩) = true then 1 else 0
          | Sum.inr ⟨_, true⟩ => if tr (Wire.gate notGate) = true then 1 else 0) = mult * c := by
      have hpair : ∀ x0 : Fin (mult * c),
          (∑ b : Bool,
            match (Sum.inr (x0, b) : idxType) with
            | Sum.inl ⟨a, _⟩ => if tr (wires a) = true then 1 else 0
            | Sum.inr ⟨_, false⟩ =>
                if tr (Wire.input ⟨0, hn⟩) = true then 1 else 0
            | Sum.inr ⟨_, true⟩ =>
                if tr (Wire.gate notGate) = true then 1 else 0) = 1 := fun _ => by
        rw [Fintype.sum_bool]
        have htr0 : tr (Wire.input ⟨0, hn⟩) = x ⟨0, hn⟩ := rfl
        have hnot' : tr (Wire.gate notGate) = !x ⟨0, hn⟩ := hnot
        dsimp only
        rw [htr0, hnot']
        cases x ⟨0, hn⟩ <;> rfl
      calc (∑ x0 : Fin (mult * c), ∑ b : Bool, _)
          = ∑ _ : Fin (mult * c), (1 : ℕ) := Finset.sum_congr rfl fun x0 _ => hpair x0
        _ = mult * c := by simp
    rw [hleft]
    exact (congrArg (mult * ∑ a : α, w a * (tr (wires a)).toNat + ·) hright).trans
      (by rw [← Nat.mul_add, add_comm])
  have hmod :
      (mult * (c + ∑ a : α, w a * (tr (wires a)).toNat)) % (q * mult) =
      mult * ((c + ∑ a : α, w a * (tr (wires a)).toNat) % q) := by
    rw [mul_comm q mult, Nat.mul_mod_mul_left]
  rw [hcard, hmod]
  simp only [ne_eq, mul_eq_zero, hmult.ne', false_or]
  rfl

/-- `extGateCost`-depth bound for `weightedExtModLine` when `notGate` has depth `0`. -/
theorem weightedExtModLine_depthWith_le {n g : ℕ} (hn : 1 ≤ n) (notGate : Fin g)
    (mult c : ℕ) {α : Type} [Fintype α] (w : α → ℕ) (wires : α → Wire n g)
    (depths : Wire n g → ℕ) (D : ℕ)
    (hin : depths (Wire.input ⟨0, hn⟩) = 0) (hnot : depths (.gate notGate) = 0)
    (hw : ∀ a, depths (wires a) ≤ D) :
    (weightedExtModLine hn notGate mult c w wires).depthWith extGateCost depths ≤ D + 1 := by
  refine (line_depthWith_le _ depths D fun k => ?_).trans
    (by simp [weightedExtModLine])
  dsimp only [weightedExtModLine]
  split
  · exact hw _
  · simp [hin]
  · simp [hnot]

/-- Append program `p₂` after `p₁` on the same `n` input wires (shifting `p₂`'s gate indices by
`g₁`). -/
@[expose] def appendExtProgram {n g₁ : ℕ} (p₁ : Program Unbounded.extSignature n g₁) :
    {g₂ : ℕ} → Program Unbounded.extSignature n g₂ → Program Unbounded.extSignature n (g₁ + g₂)
  | 0, .empty => p₁
  | _ + 1, .gate q line =>
    Program.gate (appendExtProgram p₁ q) (line.mapWires (shiftExtWire g₁))

/-- Left-hand wires retain their trace after `appendExtProgram`. -/
theorem appendExtProgram_trace_left {n g₁ g₂ : ℕ} (interp : ∀ ar, BooleanFunction ar)
    (p₁ : Program Unbounded.extSignature n g₁) (p₂ : Program Unbounded.extSignature n g₂)
    (x : BitString n) (w : Wire n g₁) :
    (appendExtProgram p₁ p₂).trace (Unbounded.extInterpretation interp) x (w.castAdd g₂) =
      p₁.trace (Unbounded.extInterpretation interp) x w := by
  induction p₂ with
  | empty => cases w <;> rfl
  | @gate g₂ q line ih =>
    have hcast : w.castAdd (g₂ + 1) = (w.castAdd g₂).castSucc := by cases w <;> rfl
    rw [hcast, appendExtProgram, Program.trace_gate_castSucc, ih]

/-- Right-hand wires retain their trace after `appendExtProgram`. -/
theorem appendExtProgram_trace_right {n g₁ g₂ : ℕ} (interp : ∀ ar, BooleanFunction ar)
    (p₁ : Program Unbounded.extSignature n g₁) (p₂ : Program Unbounded.extSignature n g₂)
    (x : BitString n) (w : Wire n g₂) :
    (appendExtProgram p₁ p₂).trace (Unbounded.extInterpretation interp) x (shiftExtWire g₁ w) =
      p₂.trace (Unbounded.extInterpretation interp) x w := by
  induction p₂ with
  | empty => cases w with
    | input v => rfl
    | gate j => exact j.elim0
  | @gate g₂ q line ih =>
    cases w with
    | input v => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : shiftExtWire (n := n) g₁ (Wire.gate (Fin.last g₂)) =
            Wire.gate (Fin.last (g₁ + g₂)) :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hlast, Program.trace_gateWire, Program.trace_gateWire,
          Program.gateFunction, Program.gateFunction]
        refine (Program.eval_gate_last _ _ _ _).trans ?_
        rw [Program.eval_gate_last]
        simp only [Line.eval, Line.mapWires, Function.comp_def]
        congr 1; funext a
        exact ih (line.wires a)
      · have hcs : shiftExtWire (n := n) g₁ (Wire.gate j'.castSucc) =
            (shiftExtWire g₁ (Wire.gate j')).castSucc := shiftExtWire_castSucc (Wire.gate j')
        rw [hcs, appendExtProgram, Program.trace_gate_castSucc]
        have hcs2 : (Wire.gate j'.castSucc : Wire n (g₂ + 1)) =
            (Wire.gate j' : Wire n g₂).castSucc := rfl
        rw [hcs2, Program.trace_gate_castSucc, ih]

/-- Left-hand wires retain their `extGateCost`-depth after `appendExtProgram`. -/
theorem appendExtProgram_wireDepthsWith_left {n g₁ g₂ : ℕ}
    (p₁ : Program Unbounded.extSignature n g₁) (p₂ : Program Unbounded.extSignature n g₂)
    (w : Wire n g₁) :
    (appendExtProgram p₁ p₂).wireDepthsWith extGateCost (w.castAdd g₂) =
      p₁.wireDepthsWith extGateCost w := by
  induction p₂ with
  | empty => cases w <;> rfl
  | @gate g₂ q line ih =>
    have hcast : w.castAdd (g₂ + 1) = (w.castAdd g₂).castSucc := by cases w <;> rfl
    rw [hcast, appendExtProgram, Program.wireDepthsWith_gate_castSucc, ih]

/-- Right-hand wires retain their `extGateCost`-depth after `appendExtProgram`. -/
theorem appendExtProgram_wireDepthsWith_right {n g₁ g₂ : ℕ}
    (p₁ : Program Unbounded.extSignature n g₁) (p₂ : Program Unbounded.extSignature n g₂)
    (w : Wire n g₂) :
    (appendExtProgram p₁ p₂).wireDepthsWith extGateCost (shiftExtWire g₁ w) =
      p₂.wireDepthsWith extGateCost w := by
  induction p₂ with
  | empty => cases w with
    | input v => rfl
    | gate j => exact j.elim0
  | @gate g₂ q line ih =>
    cases w with
    | input v => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : shiftExtWire (n := n) g₁ (Wire.gate (Fin.last g₂)) =
            Wire.gate (Fin.last (g₁ + g₂)) :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hlast, Program.wireDepthsWith_gateWire, Program.wireDepthsWith_gateWire]
        refine (Program.depthsWith_gate_last _ _ _).trans ?_
        rw [Program.depthsWith_gate_last, Line.depthWith_eq_sup, Line.depthWith_eq_sup]
        congr 1
        refine Finset.sup_congr rfl fun a _ => ?_
        exact ih (line.wires a)
      · have hcs : shiftExtWire (n := n) g₁ (Wire.gate j'.castSucc) =
            (shiftExtWire g₁ (Wire.gate j')).castSucc := shiftExtWire_castSucc (Wire.gate j')
        rw [hcs, appendExtProgram, Program.wireDepthsWith_gate_castSucc]
        have hcs2 : (Wire.gate j'.castSucc : Wire n (g₂ + 1)) =
            (Wire.gate j' : Wire n g₂).castSucc := rfl
        rw [hcs2, Program.wireDepthsWith_gate_castSucc, ih]

/-- Concatenate a family of `k` `Unbounded.extSignature` programs on the same `n` inputs,
returning a combined program of size `∑ j, sz j` and wire-embedding maps preserving trace and
`extGateCost`-depth. -/
theorem exists_concatExtPrograms {n k : ℕ} (sz : Fin k → ℕ)
    (ps : ∀ j : Fin k, Program Unbounded.extSignature n (sz j)) :
    ∃ (P : Program Unbounded.extSignature n (∑ j : Fin k, sz j))
      (emb : ∀ j : Fin k, Wire n (sz j) → Wire n (∑ j : Fin k, sz j)),
      (∀ (interp : ∀ ar, BooleanFunction ar) (x : BitString n) (j : Fin k) (w : Wire n (sz j)),
        P.trace (Unbounded.extInterpretation interp) x (emb j w) =
          (ps j).trace (Unbounded.extInterpretation interp) x w) ∧
      (∀ (j : Fin k) (w : Wire n (sz j)),
        P.wireDepthsWith extGateCost (emb j w) =
          (ps j).wireDepthsWith extGateCost w) := by
  induction k with
  | zero =>
    exact ⟨Program.empty, fun j => j.elim0, fun _ _ j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨P0, emb0, htr0, hdep0⟩ :=
      ih (fun j => sz j.castSucc) (fun j => ps j.castSucc)
    let S0 := ∑ j : Fin k, sz j.castSucc
    let S1 := sz (Fin.last k)
    have hsum : (∑ j : Fin (k + 1), sz j) = S0 + S1 := Fin.sum_univ_castSucc sz
    let P_app : Program Unbounded.extSignature n (S0 + S1) :=
      appendExtProgram P0 (ps (Fin.last k))
    let emb_app : ∀ j : Fin (k + 1), Wire n (sz j) → Wire n (S0 + S1) :=
      Fin.lastCases (motive := fun j => Wire n (sz j) → Wire n (S0 + S1))
        (fun w => shiftExtWire S0 w) (fun j' w => (emb0 j' w).castAdd S1)
    have htr_app : ∀ (interp : ∀ ar, BooleanFunction ar) (x : BitString n) (j : Fin (k + 1))
        (w : Wire n (sz j)),
        P_app.trace (Unbounded.extInterpretation interp) x (emb_app j w) =
          (ps j).trace (Unbounded.extInterpretation interp) x w := by
      intro interp x j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro w; simp only [emb_app, Fin.lastCases_last]
        exact appendExtProgram_trace_right interp P0 (ps (Fin.last k)) x w
      · intro w; simp only [emb_app, Fin.lastCases_castSucc]
        exact (appendExtProgram_trace_left interp P0 (ps (Fin.last k)) x (emb0 j' w)).trans
          (htr0 interp x j' w)
    have hdep_app : ∀ (j : Fin (k + 1)) (w : Wire n (sz j)),
        P_app.wireDepthsWith extGateCost (emb_app j w) =
          (ps j).wireDepthsWith extGateCost w := by
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro w; simp only [emb_app, Fin.lastCases_last]
        exact appendExtProgram_wireDepthsWith_right P0 (ps (Fin.last k)) w
      · intro w; simp only [emb_app, Fin.lastCases_castSucc]
        exact (appendExtProgram_wireDepthsWith_left P0 (ps (Fin.last k)) (emb0 j' w)).trans
          (hdep0 j' w)
    exact hsum.symm ▸ ⟨P_app, emb_app, htr_app, hdep_app⟩

/-- Rewire the inputs of an `Unbounded.extSignature` program along `σ : Fin m → Wire n g0`,
appending the rewired gates onto `base : Program Unbounded.extSignature n g0`. -/
@[expose] def rewireExtProgram {n g0 m : ℕ}
    (base : Program Unbounded.extSignature n g0) (σ : Fin m → Wire n g0) :
    {g : ℕ} → Program Unbounded.extSignature m g → Program Unbounded.extSignature n (g0 + g)
  | 0, .empty => base
  | g + 1, .gate q line =>
    Program.gate (rewireExtProgram base σ q)
      { op := line.op
        wires := fun a =>
          match line.wires a with
          | .input v => (σ v).castAdd g
          | .gate j => Wire.gate (Fin.natAdd g0 j) }

/-- Map a wire of `p : Program Unbounded.extSignature m g` through `rewireExtProgram base σ p`. -/
@[expose] def rewireExtWire {n g0 m g : ℕ} (σ : Fin m → Wire n g0) :
    Wire m g → Wire n (g0 + g)
  | .input v => (σ v).castAdd g
  | .gate j => Wire.gate (Fin.natAdd g0 j)

/-- Base wires keep their trace under `rewireExtProgram`. -/
theorem rewireExtProgram_trace_base {n g0 m g : ℕ} (interp : ∀ ar, BooleanFunction ar)
    (base : Program Unbounded.extSignature n g0) (σ : Fin m → Wire n g0)
    (p : Program Unbounded.extSignature m g) (x : BitString n) (w : Wire n g0) :
    (rewireExtProgram base σ p).trace (Unbounded.extInterpretation interp) x (w.castAdd g) =
      base.trace (Unbounded.extInterpretation interp) x w := by
  induction p with
  | empty => cases w <;> rfl
  | @gate g q line ih =>
    have hcast : w.castAdd (g + 1) = (w.castAdd g).castSucc := by cases w <;> rfl
    rw [hcast, rewireExtProgram, Program.trace_gate_castSucc, ih]

/-- Rewired wires evaluate `p` on the input bitstring `fun v => base.trace x (σ v)`. -/
theorem rewireExtProgram_trace {n g0 m g : ℕ} (interp : ∀ ar, BooleanFunction ar)
    (base : Program Unbounded.extSignature n g0) (σ : Fin m → Wire n g0)
    (p : Program Unbounded.extSignature m g) (x : BitString n) (w : Wire m g) :
    (rewireExtProgram base σ p).trace (Unbounded.extInterpretation interp) x (rewireExtWire σ w) =
      p.trace (Unbounded.extInterpretation interp)
        (fun v => base.trace (Unbounded.extInterpretation interp) x (σ v)) w := by
  induction p with
  | empty =>
    cases w with
    | input v => exact rewireExtProgram_trace_base interp base σ .empty x (σ v)
    | gate j => exact j.elim0
  | @gate g q line ih =>
    cases w with
    | input v => exact rewireExtProgram_trace_base interp base σ (.gate q line) x (σ v)
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [rewireExtWire, Program.trace_gateWire, Program.trace_gateWire,
          Program.gateFunction, Program.gateFunction]
        have hlast : Fin.natAdd g0 (Fin.last g) = Fin.last (g0 + g) :=
          Fin.ext (by simp [Fin.natAdd, Fin.last])
        rw [hlast]
        refine (Program.eval_gate_last (rewireExtProgram base σ q) _ _ _).trans ?_
        rw [Program.eval_gate_last]
        simp only [Line.eval, Function.comp_def]
        congr 1; funext a
        cases hw : line.wires a with
        | input v =>
          exact rewireExtProgram_trace_base interp base σ q x (σ v)
        | gate j' =>
          have h1 := ih (.gate j')
          simpa [rewireExtWire, Program.trace_gateWire, Program.gateFunction] using h1
      · have hcs : (rewireExtWire σ (.gate j'.castSucc) : Wire n (g0 + (g + 1))) =
            (rewireExtWire σ (.gate j') : Wire n (g0 + g)).castSucc :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hcs, rewireExtProgram, Program.trace_gate_castSucc]
        have hcs2 : (Wire.gate j'.castSucc : Wire m (g + 1)) =
            (Wire.gate j' : Wire m g).castSucc := rfl
        rw [hcs2, Program.trace_gate_castSucc, ih]

/-- Base wires keep their `extGateCost`-depth under `rewireExtProgram`. -/
theorem rewireExtProgram_wireDepthsWith_base {n g0 m g : ℕ}
    (base : Program Unbounded.extSignature n g0) (σ : Fin m → Wire n g0)
    (p : Program Unbounded.extSignature m g) (w : Wire n g0) :
    (rewireExtProgram base σ p).wireDepthsWith extGateCost (w.castAdd g) =
      base.wireDepthsWith extGateCost w := by
  induction p with
  | empty => cases w <;> rfl
  | @gate g q line ih =>
    have hcast : w.castAdd (g + 1) = (w.castAdd g).castSucc := by cases w <;> rfl
    rw [hcast, rewireExtProgram, Program.wireDepthsWith_gate_castSucc, ih]

/-- `extGateCost`-depth bound for `rewireExtProgram`: if every substituted input wire `σ v` has
depth `≤ D0`, then every wire `w` of `p` has rewired depth `≤ D0 + p.wireDepthsWith extGateCost w`.
-/
theorem rewireExtProgram_wireDepthsWith_le {n g0 m g : ℕ}
    (base : Program Unbounded.extSignature n g0) (σ : Fin m → Wire n g0)
    (p : Program Unbounded.extSignature m g) (D0 : ℕ)
    (hσ : ∀ v, base.wireDepthsWith extGateCost (σ v) ≤ D0) (w : Wire m g) :
    (rewireExtProgram base σ p).wireDepthsWith extGateCost (rewireExtWire σ w) ≤
      D0 + p.wireDepthsWith extGateCost w := by
  induction p with
  | empty =>
    cases w with
    | input v =>
      rw [rewireExtWire, rewireExtProgram_wireDepthsWith_base, Program.wireDepthsWith_input,
        Nat.add_zero]
      exact hσ v
    | gate j => exact j.elim0
  | @gate g q line ih =>
    cases w with
    | input v =>
      rw [rewireExtWire, rewireExtProgram_wireDepthsWith_base, Program.wireDepthsWith_input,
        Nat.add_zero]
      exact hσ v
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [rewireExtWire, Program.wireDepthsWith_gateWire, Program.wireDepthsWith_gateWire]
        have hlast : Fin.natAdd g0 (Fin.last g) = Fin.last (g0 + g) :=
          Fin.ext (by simp [Fin.natAdd, Fin.last])
        rw [hlast]
        refine (Program.depthsWith_gate_last extGateCost (rewireExtProgram base σ q) _).trans_le ?_
        rw [Program.depthsWith_gate_last, Line.depthWith_eq_sup, Line.depthWith_eq_sup,
          ← Nat.add_assoc]
        refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) _
        have ha := ih (line.wires a)
        have hle_sup : q.wireDepthsWith extGateCost (line.wires a) ≤
            Finset.univ.sup fun a' => q.wireDepthsWith extGateCost (line.wires a') :=
          Finset.le_sup (f := fun a' => q.wireDepthsWith extGateCost (line.wires a')) (mem_univ a)
        exact ha.trans (Nat.add_le_add_left hle_sup D0)
      · have hcs : (rewireExtWire σ (.gate j'.castSucc) : Wire n (g0 + (g + 1))) =
            (rewireExtWire σ (.gate j') : Wire n (g0 + g)).castSucc :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hcs, rewireExtProgram, Program.wireDepthsWith_gate_castSucc]
        have hcs2 : (Wire.gate j'.castSucc : Wire m (g + 1)) =
            (Wire.gate j' : Wire m g).castSucc := rfl
        rw [hcs2, Program.wireDepthsWith_gate_castSucc]
        exact ih (.gate j')

end Papers.lipics_itcs_2022_38
