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

public import Papers.lipics_itcs_2022_38.CC0Symmetric
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Allender–Koucký Downward Self-Reduction and Multiplicative `CC⁰` Tradeoff (Theorem 3)

This module proves **Theorem 3** of *Smaller ACC0 Circuits for Symmetric Functions* via a fully
self-contained base-`B` unary tree-adder downward self-reduction for threshold and symmetric
functions (Allender–Koucký [2010]):

* `SymGateOp`, `symSignature`, `symInterpretation`: symmetric-gate circuits.
* `exists_threshold_decomp_of_isSymmetric`: every symmetric Boolean function on `n` bits is a
  threshold function of at most `n` threshold/negated-threshold functions of the `n` inputs
  (yielding depth-2 `TC⁰` circuits for arbitrary symmetric functions).
* `exists_sym_baseB_adder`: self-contained recursive base-`B` carry-lookahead tree adder of
  depth `≤ 5 * k + 1`, fan-in `≤ max (B ^ 2) (k + 2)`, computing the unary base-`B` digits of
  `weight x` for all `n ≤ B ^ k`.
* `allender_koucky_threshold_reduction`: downward self-reduction computing any threshold function
  (including `MAJORITY`) in depth `≤ 5 * k + 4` and fan-in `≤ max (B ^ 2) (k + 3)`.
* `substitute_symProgram_mod`: generic substitution of every symmetric gate of fan-in `≤ S` by a
  depth-3 `MOD_m` circuit, tripling depth and multiplying size by the gadget size bound.
* **Theorem 3** (`theorem3_cc0_multiplicative_tradeoff`): universal constant `c = 120` such that
  for all `d ≥ 121` and all composite `m` which are products of `r ≥ 2` distinct primes, every
  symmetric function on `n ≥ 1` bits is computed by a depth-`≤ d` `MOD_m` circuit of size
  `exp(O(n ^ (c / ((d - c) * (r - 1)))))`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Symmetric-Gate Signature and Program Combinators -/

/-- A symmetric Boolean gate of arity `arity` determined by its truth table on weights `0..arity`.
-/
structure SymGateOp where
  /-- Number of input wires to the gate. -/
  arity : ℕ
  /-- Output value as a function of Hamming weight `0, ..., arity`. -/
  table : Fin (arity + 1) → Bool

/-- Signature of unbounded fan-in symmetric Boolean gates. -/
abbrev symSignature : Signature :=
  ⟨SymGateOp, SymGateOp.arity⟩

/-- Standard evaluation of symmetric Boolean gates. -/
@[expose] def symInterpretation : Interpretation symSignature Bool :=
  fun op x => op.table ⟨BitString.weight x,
    Nat.lt_succ_of_le (by simpa using BitString.weight_le x)⟩

theorem symInterpretation_apply (op : SymGateOp) (x : Fin op.arity → Bool) :
    symInterpretation op x =
      op.table ⟨BitString.weight x, Nat.lt_succ_of_le (by simpa using BitString.weight_le x)⟩ :=
  rfl

theorem isSymmetric_symInterpretation (op : SymGateOp) :
    BooleanFunction.IsSymmetric (symInterpretation op) := by
  intro x y hxy
  simp only [symInterpretation_apply op, hxy]

/-- Every gate in a `Program symSignature` has arity at most `S`. -/
@[expose] def SymFanInLe {n g : ℕ} (p : Program symSignature n g) (S : ℕ) : Prop :=
  ∀ j : Fin g, (p.lines j).op.arity ≤ S

/-- Append two symmetric-gate programs sharing the same `n` input wires. -/
@[expose] def appendSymProgram {n g₁ : ℕ} (p₁ : Program symSignature n g₁) :
    {g₂ : ℕ} → Program symSignature n g₂ → Program symSignature n (g₁ + g₂)
  | _, .empty => p₁
  | _, .gate p₂ l => .gate (appendSymProgram p₁ p₂) (l.mapWires (shiftWire g₁))

private lemma appendSymProgram_trace_left {n g₁ g₂ : ℕ}
    (p₁ : Program symSignature n g₁) (p₂ : Program symSignature n g₂) (x : BitString n) :
    ∀ w : Wire n g₁,
      (appendSymProgram p₁ p₂).trace symInterpretation x (w.castAdd g₂) =
        p₁.trace symInterpretation x w := by
  induction p₂ with
  | empty => intro w; cases w with | input _ => rfl | gate j => simp [appendSymProgram,
    Wire.castAdd]
  | @gate g₂' p₂ l ih =>
    intro w
    have hcast : w.castAdd (g₂' + 1) = (w.castAdd g₂').castSucc := by cases w <;> rfl
    rw [hcast, appendSymProgram, Program.trace_gate_castSucc, ih w]

private lemma appendSymProgram_trace_right {n g₁ g₂ : ℕ}
    (p₁ : Program symSignature n g₁) (p₂ : Program symSignature n g₂) (x : BitString n) :
    ∀ w : Wire n g₂,
      (appendSymProgram p₁ p₂).trace symInterpretation x (shiftWire g₁ w) =
        p₂.trace symInterpretation x w := by
  induction p₂ with
  | empty => intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | @gate g₂' p₂ l ih =>
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : shiftWire (n := n) g₁ (Wire.gate (Fin.last g₂')) =
            Wire.gate (Fin.last (g₁ + g₂')) :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hlast]
        refine (Program.eval_gate_last (appendSymProgram p₁ p₂)
          (l.mapWires (shiftWire g₁)) symInterpretation x).trans ?_
        refine Eq.trans ?_ (Program.eval_gate_last p₂ l symInterpretation x).symm
        simp only [Line.eval, Line.mapWires, Function.comp_def]
        congr 1; funext a; exact ih (l.wires a)
      · have hcs : shiftWire (n := n) g₁ (Wire.gate j'.castSucc) =
            (shiftWire g₁ (Wire.gate j')).castSucc := shiftWire_castSucc (Wire.gate j')
        rw [hcs, appendSymProgram, Program.trace_gate_castSucc, ih (Wire.gate j')]
        exact (Program.trace_gate_castSucc p₂ l symInterpretation x (.gate j')).symm

private lemma appendSymProgram_wireDepths_right {n g₁ g₂ : ℕ}
    (p₁ : Program symSignature n g₁) (p₂ : Program symSignature n g₂) :
    ∀ w : Wire n g₂,
      (appendSymProgram p₁ p₂).wireDepths (shiftWire g₁ w) = p₂.wireDepths w := by
  induction p₂ with
  | empty => intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | @gate g₂' p₂ l ih =>
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : shiftWire (n := n) g₁ (Wire.gate (Fin.last g₂')) =
            Wire.gate (Fin.last (g₁ + g₂')) :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hlast]
        refine (Program.depths_gate_last (appendSymProgram p₁ p₂)
          (l.mapWires (shiftWire g₁))).trans ?_
        refine Eq.trans ?_ (Program.depths_gate_last p₂ l).symm
        simp only [Line.depth, Line.mapWires, Function.comp_def]
        congr 1; congr 1; funext depth k; congr 1
        exact ih (l.wires k)
      · have hcs : shiftWire (n := n) g₁ (Wire.gate j'.castSucc) =
            (shiftWire g₁ (Wire.gate j')).castSucc := shiftWire_castSucc (Wire.gate j')
        rw [hcs, appendSymProgram, Program.wireDepths_gate_castSucc, ih (Wire.gate j')]
        exact (Program.wireDepths_gate_castSucc p₂ l (.gate j')).symm

private lemma appendSymProgram_depth_le {n g₁ g₂ d : ℕ}
    (p₁ : Program symSignature n g₁) (p₂ : Program symSignature n g₂)
    (h1 : p₁.depth ≤ d) (h2 : p₂.depth ≤ d) :
    (appendSymProgram p₁ p₂).depth ≤ d := by
  induction p₂ with
  | empty => exact h1
  | gate p₂ l ih =>
    rw [Program.depth_gate, max_le_iff] at h2
    rw [appendSymProgram, Program.depth_gate, max_le_iff]
    refine ⟨ih h2.1, ?_⟩
    have hld : (l.mapWires (shiftWire g₁)).depth (appendSymProgram p₁ p₂).wireDepths =
        l.depth p₂.wireDepths := by
      simp only [Line.depth, Line.mapWires, Function.comp_def]
      congr 1; congr 1; funext depth k; congr 1
      exact appendSymProgram_wireDepths_right p₁ p₂ (l.wires k)
    rw [hld]
    exact h2.2

private lemma appendSymProgram_fanIn {n g₁ g₂ S : ℕ}
    (p₁ : Program symSignature n g₁) (p₂ : Program symSignature n g₂)
    (h1 : SymFanInLe p₁ S) (h2 : SymFanInLe p₂ S) :
    SymFanInLe (appendSymProgram p₁ p₂) S := by
  induction p₂ with
  | empty => exact h1
  | gate p₂ l ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [appendSymProgram, Line.mapWires] using h2 (Fin.last _)
    · simpa [appendSymProgram] using ih (fun k => by simpa using h2 k.castSucc) j'

/-- Add `N` parallel symmetric-gate lines on top of `p₀`. -/
@[expose] def addSymLayer {n g₀ N : ℕ} (p₀ : Program symSignature n g₀)
    (ls : Fin N → Line symSignature n g₀) : (k : ℕ) → k ≤ N → Program symSignature n (g₀ + k)
  | 0, _ => p₀
  | k + 1, hk =>
    .gate (addSymLayer p₀ ls k (Nat.le_of_succ_le hk))
      ((ls ⟨k, hk⟩).mapWires (Wire.castAdd k))

theorem addSymLayer_trace_base {n g₀ N : ℕ} (p₀ : Program symSignature n g₀)
    (ls : Fin N → Line symSignature n g₀) (k : ℕ) (hk : k ≤ N) (x : BitString n) (w : Wire n g₀) :
    (addSymLayer p₀ ls k hk).trace symInterpretation x (w.castAdd k) =
      p₀.trace symInterpretation x w := by
  induction k with
  | zero => cases w <;> simp [addSymLayer, Wire.castAdd]
  | succ k ih =>
    have hcast : w.castAdd (k + 1) = (w.castAdd k).castSucc := by cases w <;> rfl
    rw [hcast, addSymLayer, Program.trace_gate_castSucc, ih (Nat.le_of_succ_le hk)]

theorem addSymLayer_trace_new {n g₀ N : ℕ} (p₀ : Program symSignature n g₀)
    (ls : Fin N → Line symSignature n g₀) (k : ℕ) (hk : k ≤ N) (x : BitString n) (j : Fin k) :
    (addSymLayer p₀ ls k hk).trace symInterpretation x (.gate (Fin.natAdd g₀ j)) =
      (ls ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).eval symInterpretation x
        (p₀.eval symInterpretation x) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · have hlast : Fin.natAdd g₀ (Fin.last k) = Fin.last (g₀ + k) := by ext; simp [Fin.natAdd]
      rw [hlast]
      refine (Program.eval_gate_last (addSymLayer p₀ ls k (Nat.le_of_succ_le hk))
        ((ls ⟨k, hk⟩).mapWires (Wire.castAdd k)) symInterpretation x).trans ?_
      simp only [Line.eval, Line.mapWires, Function.comp_def, Fin.val_last]
      congr 1; funext a
      exact addSymLayer_trace_base p₀ ls k (Nat.le_of_succ_le hk) x ((ls ⟨k, hk⟩).wires a)
    · have hcs : (Wire.gate (Fin.natAdd g₀ j'.castSucc) : Wire n (g₀ + (k + 1))) =
          (Wire.gate (Fin.natAdd g₀ j')).castSucc :=
        congrArg Wire.gate (by ext; simp [Fin.natAdd])
      rw [hcs]
      refine (Program.trace_gate_castSucc (addSymLayer p₀ ls k (Nat.le_of_succ_le hk))
        ((ls ⟨k, hk⟩).mapWires (Wire.castAdd k)) symInterpretation x
        (.gate (Fin.natAdd g₀ j'))).trans ?_
      exact ih (Nat.le_of_succ_le hk) j'

theorem addSymLayer_depth_le {n g₀ N : ℕ} (p₀ : Program symSignature n g₀)
    (ls : Fin N → Line symSignature n g₀) (k : ℕ) (hk : k ≤ N) :
    (addSymLayer p₀ ls k hk).depth ≤ p₀.depth + 1 := by
  induction k with
  | zero => exact Nat.le_succ _
  | succ k ih =>
    rw [addSymLayer, Program.depth_gate, max_le_iff]
    refine ⟨ih (Nat.le_of_succ_le hk), (Line.depth_le_add_one_iff _ _).2 fun a => ?_⟩
    simp only [Line.mapWires, Function.comp_def]
    have hwd : ∀ (m : ℕ) (hm : m ≤ N) (w : Wire n g₀),
        (addSymLayer p₀ ls m hm).wireDepths (w.castAdd m) = p₀.wireDepths w := by
      intro m hm w
      induction m with
      | zero => cases w <;> simp [addSymLayer, Wire.castAdd]
      | succ m ihm =>
        have hcast : w.castAdd (m + 1) = (w.castAdd m).castSucc := by cases w <;> rfl
        rw [hcast, addSymLayer, Program.wireDepths_gate_castSucc, ihm (Nat.le_of_succ_le hm)]
    rw [hwd k (Nat.le_of_succ_le hk)]
    exact Program.wireDepths_le_depth p₀ _

theorem addSymLayer_fanIn {n g₀ N S : ℕ} (p₀ : Program symSignature n g₀)
    (ls : Fin N → Line symSignature n g₀) (k : ℕ) (hk : k ≤ N)
    (hp₀ : SymFanInLe p₀ S) (hls : ∀ i : Fin N, (ls i).op.arity ≤ S) :
    SymFanInLe (addSymLayer p₀ ls k hk) S := by
  induction k with
  | zero => exact hp₀
  | succ k ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [addSymLayer, Line.mapWires] using hls ⟨k, hk⟩
    · simpa [addSymLayer] using ih (Nat.le_of_succ_le hk) j'

/-- Rewire a symmetric-gate program along `emb : Fin v → Fin n`. -/
@[expose] def rewireSymProgram {v n : ℕ} (emb : Fin v → Fin n) :
    {g : ℕ} → Program symSignature v g → Program symSignature n g
  | _, .empty => .empty
  | _, .gate p l => .gate (rewireSymProgram emb p) (l.mapWires (mapInputWire emb))

private lemma rewireSymProgram_trace {v n g : ℕ} (emb : Fin v → Fin n)
    (p : Program symSignature v g) (x : BitString n) :
    ∀ w : Wire v g,
      (rewireSymProgram emb p).trace symInterpretation x (mapInputWire emb w) =
        p.trace symInterpretation (x ∘ emb) w := by
  induction p with
  | empty => intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | gate p l ih =>
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [mapInputWire_gate, rewireSymProgram, Program.trace_gateWire,
          Program.gateFunction, Program.eval_gate_last, Line.eval, Line.mapWires,
          Function.comp_def]
        congr 1; funext a; exact ih (l.wires a)
      · simp only [mapInputWire_gate, rewireSymProgram]
        exact (Program.trace_gate_castSucc _ _ _ _ (.gate j')).trans
          ((ih (.gate j')).trans (Program.trace_gate_castSucc _ _ _ _ (.gate j')).symm)

private lemma rewireSymProgram_wireDepths {v n g : ℕ} (emb : Fin v → Fin n)
    (p : Program symSignature v g) :
    ∀ w : Wire v g, (rewireSymProgram emb p).wireDepths (mapInputWire emb w) = p.wireDepths w := by
  induction p with
  | empty => intro w; cases w with | input _ => rfl | gate j => exact j.elim0
  | gate p l ih =>
    intro w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [mapInputWire_gate, rewireSymProgram, Program.wireDepths_gateWire,
          Program.depths_gate_last, Line.depth, Line.mapWires, Function.comp_def]
        congr 1; congr 1; funext depth k; congr 1; exact ih (l.wires k)
      · simp only [mapInputWire_gate, rewireSymProgram]
        exact (Program.wireDepths_gate_castSucc _ _ (.gate j')).trans
          ((ih (.gate j')).trans (Program.wireDepths_gate_castSucc _ _ (.gate j')).symm)

private lemma rewireSymProgram_depth {v n g : ℕ} (emb : Fin v → Fin n)
    (p : Program symSignature v g) :
    (rewireSymProgram emb p).depth = p.depth := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    simp only [rewireSymProgram, Program.depth_gate, ih]
    congr 1
    simp only [Line.depth, Line.mapWires, Function.comp_def]
    congr 1; congr 1; funext depth k; congr 1
    exact rewireSymProgram_wireDepths emb p (l.wires k)

private lemma rewireSymProgram_fanIn {v n g S : ℕ} (emb : Fin v → Fin n)
    (p : Program symSignature v g) (hp : SymFanInLe p S) :
    SymFanInLe (rewireSymProgram emb p) S := by
  induction p with
  | empty => intro j; exact j.elim0
  | gate p l ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [rewireSymProgram, Line.mapWires] using hp (Fin.last _)
    · simpa [rewireSymProgram] using ih (fun k => by simpa using hp k.castSucc) j'

theorem exists_concatSymPrograms {n k : ℕ} (sz : Fin k → ℕ)
    (progs : (j : Fin k) → Program symSignature n (sz j)) :
    ∃ (P : Program symSignature n (∑ j : Fin k, sz j))
      (emb : (j : Fin k) → Wire n (sz j) → Wire n (∑ j : Fin k, sz j)),
      (∀ x j w, P.trace symInterpretation x (emb j w) = (progs j).trace symInterpretation x w) ∧
      (∀ d, (∀ j, (progs j).depth ≤ d) → P.depth ≤ d) ∧
      (∀ S, (∀ j, SymFanInLe (progs j) S) → SymFanInLe P S) := by
  induction k with
  | zero =>
    refine ⟨Program.empty, fun j => j.elim0, fun _ j => j.elim0, fun _ _ => Nat.zero_le _,
      fun _ _ g => g.elim0⟩
  | succ k ih =>
    obtain ⟨P0, emb0, htr0, hdep0, hfan0⟩ :=
      ih (fun j => sz j.castSucc) (fun j => progs j.castSucc)
    let S0 := ∑ j : Fin k, sz j.castSucc
    let S1 := sz (Fin.last k)
    have hsum : (∑ j : Fin (k + 1), sz j) = S0 + S1 := Fin.sum_univ_castSucc sz
    let P_app : Program symSignature n (S0 + S1) := appendSymProgram P0 (progs (Fin.last k))
    have htr_app : ∀ x (j : Fin (k + 1)) (w : Wire n (sz j)),
        P_app.trace symInterpretation x
          (Fin.lastCases (motive := fun j => Wire n (sz j) → Wire n (S0 + S1))
            (fun w => shiftWire S0 w)
            (fun j' w => (emb0 j' w).castAdd S1) j w) =
          (progs j).trace symInterpretation x w := by
      intro x j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro w; simp only [Fin.lastCases_last]; exact appendSymProgram_trace_right _ _ _ _
      · intro w; simp only [Fin.lastCases_castSucc]
        rw [appendSymProgram_trace_left, htr0]
    have hdep_app : ∀ d, (∀ j, (progs j).depth ≤ d) → P_app.depth ≤ d := fun d hd =>
      appendSymProgram_depth_le P0 (progs (Fin.last k))
        (hdep0 d fun j => hd j.castSucc) (hd (Fin.last k))
    have hfan_app : ∀ S, (∀ j, SymFanInLe (progs j) S) → SymFanInLe P_app S := fun S hf =>
      appendSymProgram_fanIn P0 (progs (Fin.last k))
        (hfan0 S fun j => hf j.castSucc) (hf (Fin.last k))
    refine hsum.symm ▸ ⟨P_app,
      Fin.lastCases (motive := fun j => Wire n (sz j) → Wire n (S0 + S1))
        (fun w => shiftWire S0 w) (fun j' w => (emb0 j' w).castAdd S1),
      htr_app, hdep_app, hfan_app⟩

/-- Compose `outer : Program symSignature m g₂` on top of `inner : Program symSignature n g₁`
using wire map `args : Fin m → Wire n g₁`. -/
@[expose] def embedSymWire {n g₁ m g₂ : ℕ} (args : Fin m → Wire n g₁) :
    Wire m g₂ → Wire n (g₁ + g₂)
  | .input i => (args i).castAdd g₂
  | .gate j => .gate (Fin.natAdd g₁ j)

/-- Embed a `symSignature` subprogram `p₂` after `p₁` by substituting its inputs along `args`. -/
@[expose] def embedSymProgram {n g₁ m : ℕ} (p₁ : Program symSignature n g₁)
    (args : Fin m → Wire n g₁) :
    {g₂ : ℕ} → Program symSignature m g₂ → Program symSignature n (g₁ + g₂)
  | _, .empty => p₁
  | _, .gate p₂ l => .gate (embedSymProgram p₁ args p₂) (l.mapWires (embedSymWire args))

private lemma embedSymWire_castSucc {n g₁ m g₂ : ℕ} (args : Fin m → Wire n g₁)
    (w : Wire m g₂) : embedSymWire args w.castSucc = (embedSymWire args w).castSucc := by
  cases w with
  | input i => simp only [Wire.castSucc, embedSymWire]; cases args i <;> rfl
  | gate j => simp only [embedSymWire, Wire.castSucc]; congr 1

theorem embedSymProgram_trace_new {n g₁ m g₂ : ℕ}
    (p₁ : Program symSignature n g₁) (args : Fin m → Wire n g₁)
    (p₂ : Program symSignature m g₂) (x : BitString n) :
    ∀ w : Wire m g₂,
      (embedSymProgram p₁ args p₂).trace symInterpretation x (embedSymWire args w) =
        p₂.trace symInterpretation (fun i => p₁.trace symInterpretation x (args i)) w := by
  induction p₂ with
  | empty =>
    intro w
    cases w with
    | input i =>
      simp only [embedSymProgram, embedSymWire, Program.trace_input]
      have h0 : (args i).castAdd 0 = args i := by cases args i <;> simp [Wire.castAdd]
      rw [h0]
    | gate j => exact j.elim0
  | @gate g₂' p₂ l ih =>
    intro w
    cases w with
    | input i =>
      have hcs : embedSymWire (g₂ := g₂' + 1) args (.input i) =
          (embedSymWire (g₂ := g₂') args (.input i)).castSucc :=
        embedSymWire_castSucc args (.input i)
      rw [hcs, embedSymProgram, Program.trace_gate_castSucc, ih (.input i)]
      rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : embedSymWire (g₂ := g₂' + 1) args (.gate (Fin.last g₂')) =
            .gate (Fin.last (g₁ + g₂')) :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hlast]
        refine (Program.eval_gate_last (embedSymProgram p₁ args p₂)
          (l.mapWires (embedSymWire args)) symInterpretation x).trans ?_
        refine Eq.trans ?_ (Program.eval_gate_last p₂ l symInterpretation
          (fun i => p₁.trace symInterpretation x (args i))).symm
        simp only [Line.eval, Line.mapWires, Function.comp_def]
        congr 1; funext a; exact ih (l.wires a)
      · have hcs : embedSymWire (g₂ := g₂' + 1) args (.gate j'.castSucc) =
            (embedSymWire (g₂ := g₂') args (.gate j')).castSucc :=
          embedSymWire_castSucc args (.gate j')
        rw [hcs, embedSymProgram, Program.trace_gate_castSucc, ih (.gate j')]
        exact (Program.trace_gate_castSucc p₂ l symInterpretation _ (.gate j')).symm

private lemma embedSymProgram_wireDepths_new {n g₁ m g₂ : ℕ}
    (p₁ : Program symSignature n g₁) (args : Fin m → Wire n g₁)
    (p₂ : Program symSignature m g₂) :
    ∀ w : Wire m g₂,
      (embedSymProgram p₁ args p₂).wireDepths (embedSymWire args w) ≤
        p₁.depth + p₂.wireDepths w := by
  induction p₂ with
  | empty =>
    intro w
    cases w with
    | input i =>
      simp only [embedSymProgram, embedSymWire, Program.wireDepths_input, add_zero]
      have : (args i).castAdd 0 = args i := by cases args i <;> simp [Wire.castAdd]
      rw [this]; exact Program.wireDepths_le_depth p₁ (args i)
    | gate j => exact j.elim0
  | @gate g₂' p₂ l ih =>
    intro w
    cases w with
    | input i =>
      have hcs : embedSymWire (g₂ := g₂' + 1) args (.input i) =
          (embedSymWire (g₂ := g₂') args (.input i)).castSucc :=
        embedSymWire_castSucc args (.input i)
      rw [hcs, embedSymProgram, Program.wireDepths_gate_castSucc]
      simpa [Program.wireDepths_input] using ih (.input i)
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : embedSymWire (g₂ := g₂' + 1) args (.gate (Fin.last g₂')) =
            .gate (Fin.last (g₁ + g₂')) :=
          congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
        rw [hlast]
        have hlhs : (embedSymProgram p₁ args (p₂.gate l)).wireDepths
            (.gate (Fin.last (g₁ + g₂'))) =
            (l.mapWires (embedSymWire args)).depth (embedSymProgram p₁ args p₂).wireDepths :=
          Program.depths_gate_last (embedSymProgram p₁ args p₂) (l.mapWires (embedSymWire args))
        have hrhs : (p₂.gate l).wireDepths (.gate (Fin.last g₂')) = l.depth p₂.wireDepths :=
          Program.depths_gate_last p₂ l
        rw [hlhs, hrhs]
        set d := l.depth p₂.wireDepths - 1
        have hd : l.depth p₂.wireDepths = d + 1 :=
          (Nat.sub_add_cancel (Line.depth_pos l p₂.wireDepths)).symm
        rw [hd, ← Nat.add_assoc, Line.depth_le_add_one_iff]
        intro a
        simp only [Line.mapWires, Function.comp_def]
        exact (ih (l.wires a)).trans
          (Nat.add_le_add_left ((Line.depth_le_add_one_iff l p₂.wireDepths).1 (le_of_eq hd) a) _)
      · have hcs : embedSymWire (g₂ := g₂' + 1) args (.gate j'.castSucc) =
            (embedSymWire (g₂ := g₂') args (.gate j')).castSucc :=
          embedSymWire_castSucc args (.gate j')
        rw [hcs, embedSymProgram, Program.wireDepths_gate_castSucc]
        have hrhs : (p₂.gate l).wireDepths (.gate j'.castSucc) = p₂.wireDepths (.gate j') :=
          Program.wireDepths_gate_castSucc p₂ l (.gate j')
        rw [hrhs]
        exact ih (.gate j')

theorem embedSymProgram_depth_le {n g₁ m g₂ : ℕ}
    (p₁ : Program symSignature n g₁) (args : Fin m → Wire n g₁)
    (p₂ : Program symSignature m g₂) :
    (embedSymProgram p₁ args p₂).depth ≤ p₁.depth + p₂.depth := by
  induction p₂ with
  | empty => simp [embedSymProgram, Program.depth_empty]
  | @gate g₂' p₂ l ih =>
    rw [embedSymProgram, Program.depth_gate, max_le_iff]
    refine ⟨ih.trans (Nat.add_le_add_left (by rw [Program.depth_gate]; exact le_max_left _ _) _),
      ?_⟩
    have hlast := embedSymProgram_wireDepths_new p₁ args (Program.gate p₂ l)
      (.gate (Fin.last g₂'))
    have hlast_eq : embedSymWire (g₂ := g₂' + 1) args (Wire.gate (Fin.last g₂')) =
        Wire.gate (Fin.last (g₁ + g₂')) :=
      congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
    rw [hlast_eq] at hlast
    have hlhs : (embedSymProgram p₁ args (p₂.gate l)).wireDepths
        (.gate (Fin.last (g₁ + g₂'))) =
        (l.mapWires (embedSymWire args)).depth (embedSymProgram p₁ args p₂).wireDepths :=
      Program.depths_gate_last (embedSymProgram p₁ args p₂) (l.mapWires (embedSymWire args))
    have hrhs : (p₂.gate l).wireDepths (.gate (Fin.last g₂')) = l.depth p₂.wireDepths :=
      Program.depths_gate_last p₂ l
    rw [hlhs, hrhs] at hlast
    exact hlast.trans (Nat.add_le_add_left (by rw [Program.depth_gate]; exact le_max_right _ _) _)

theorem embedSymProgram_fanIn {n g₁ m g₂ S : ℕ}
    (p₁ : Program symSignature n g₁) (args : Fin m → Wire n g₁)
    (p₂ : Program symSignature m g₂) (h1 : SymFanInLe p₁ S) (h2 : SymFanInLe p₂ S) :
    SymFanInLe (embedSymProgram p₁ args p₂) S := by
  induction p₂ with
  | empty => exact h1
  | gate p₂ l ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [embedSymProgram, Line.mapWires] using h2 (Fin.last _)
    · simpa [embedSymProgram] using ih (fun k => by simpa using h2 k.castSucc) j'

/-! ### Threshold Decomposition of Arbitrary Symmetric Functions (Depth-2 `TC⁰`) -/

/-- Every symmetric Boolean function `f : BitString n → Bool` is a single threshold function of
at most `n + 1` threshold/negated-threshold tests on `weight x`. -/
theorem exists_threshold_decomp_of_isSymmetric {n : ℕ} (f : BitString n → Bool)
    (hf : BooleanFunction.IsSymmetric f) :
    ∃ (m : ℕ) (_hm : m ≤ n + 1) (T_top : ℕ) (thresh : Fin m → ℕ) (pol : Fin m → Bool),
      ∀ x : BitString n,
        f x = decide (T_top ≤ BitString.weight (fun j : Fin m =>
          if pol j then decide (thresh j ≤ BitString.weight x)
          else decide (BitString.weight x < thresh j))) := by
  classical
  let g : ℕ → Bool := fun w =>
    if hw : w ≤ n then f (fun i => decide (i.val < w)) else false
  have hfg : ∀ x : BitString n, f x = g (BitString.weight x) := by
    intro x
    have hle : BitString.weight x ≤ n := by simpa using BitString.weight_le x
    simp only [g, hle, ↓reduceDIte]
    apply hf
    have hwt : BitString.weight (fun i : Fin n => decide (i.val < BitString.weight x)) =
        BitString.weight x := by
      rw [BitString.weight_eq_sum_toNat]
      have hcard : #(univ.filter (fun i : Fin n => i.val < BitString.weight x)) =
          #(Finset.range (BitString.weight x)) := by
        refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_)
          (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
        · exact Finset.mem_range.2 (mem_filter.1 hi).2
        · have hm' : m < BitString.weight x := Finset.mem_range.1 hm
          exact ⟨⟨m, lt_of_lt_of_le hm' hle⟩, mem_filter.2 ⟨mem_univ _, hm'⟩, rfl⟩
      rw [Finset.card_range] at hcard
      conv_rhs => rw [← hcard]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val < BitString.weight x <;> simp [h]
    exact hwt.symm
  -- Transitions `k ∈ {1, ..., n}` where `g (k - 1) ≠ g k`.
  let U : Finset (Fin n) := univ.filter fun k => g k.val = false ∧ g (k.val + 1) = true
  let D : Finset (Fin n) := univ.filter fun k => g k.val = true ∧ g (k.val + 1) = false
  have hdisj : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro k hkU hkD
    have h1 := (mem_filter.1 hkU).2.1
    have h2 := (mem_filter.1 hkD).2.1
    rw [h1] at h2; cases h2
  -- Telescoping identity: for every `w ≤ n`,
  -- `(g 0).toNat + #{k ∈ U | k + 1 ≤ w} + #{k ∈ D | w < k + 1} = #D + (g w).toNat`.
  have htele : ∀ w : ℕ, w ≤ n →
      (g 0).toNat +
        (∑ k ∈ U, if k.val + 1 ≤ w then 1 else 0) +
        (∑ k ∈ D, if w < k.val + 1 then 1 else 0) =
      #D + (g w).toNat := by
    intro w hw
    induction w with
    | zero =>
      have hU0 : ∑ k ∈ U, (if k.val + 1 ≤ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      have hD0 : ∑ k ∈ D, (if 0 < k.val + 1 then 1 else 0) = #D := by
        simp [Finset.sum_const]
      rw [hU0, hD0]; omega
    | succ w ih =>
      have ih' := ih (by omega)
      let kw : Fin n := ⟨w, by omega⟩
      have hUstep : (∑ k ∈ U, if k.val + 1 ≤ w + 1 then 1 else 0) =
          (∑ k ∈ U, if k.val + 1 ≤ w then 1 else 0) + (if kw ∈ U then 1 else 0) := by
        by_cases hkw : kw ∈ U
        · simp only [hkw, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ hkw, ← Finset.add_sum_erase _ _ hkw]
          have hrest : ∑ k ∈ U.erase kw, (if k.val + 1 ≤ w + 1 then 1 else 0) =
              ∑ k ∈ U.erase kw, (if k.val + 1 ≤ w then 1 else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k.val ≠ w := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
            have hiff : (k.val + 1 ≤ w + 1) ↔ (k.val + 1 ≤ w) := by omega
            simp [hiff]
          rw [hrest]; simp [kw]; omega
        · simp only [hkw, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k.val ≠ w := fun h => hkw ((show k = kw from Fin.ext h) ▸ hk)
          have hiff : (k.val + 1 ≤ w + 1) ↔ (k.val + 1 ≤ w) := by omega
          simp [hiff]
      have hDstep : (∑ k ∈ D, if w + 1 < k.val + 1 then 1 else 0) + (if kw ∈ D then 1 else 0) =
          ∑ k ∈ D, if w < k.val + 1 then 1 else 0 := by
        by_cases hkw : kw ∈ D
        · simp only [hkw, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ hkw, ← Finset.add_sum_erase _ _ hkw]
          have hrest : ∑ k ∈ D.erase kw, (if w + 1 < k.val + 1 then 1 else 0) =
              ∑ k ∈ D.erase kw, (if w < k.val + 1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k.val ≠ w := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
            have hiff : (w + 1 < k.val + 1) ↔ (w < k.val + 1) := by omega
            simp [hiff]
          rw [hrest]; simp [kw]; omega
        · simp only [hkw, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k.val ≠ w := fun h => hkw ((show k = kw from Fin.ext h) ▸ hk)
          have hiff : (w + 1 < k.val + 1) ↔ (w < k.val + 1) := by omega
          simp [hiff]
      have hkwU : kw ∈ U ↔ (g w = false ∧ g (w + 1) = true) := by simp [U, kw]
      have hkwD : kw ∈ D ↔ (g w = true ∧ g (w + 1) = false) := by simp [D, kw]
      cases hg1 : g w <;> cases hg2 : g (w + 1) <;>
        simp only [hg1, hg2, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
          false_and, iff_true, iff_false] at hkwU hkwD ih' ⊢ <;>
        simp only [hkwU, hkwD, ↓reduceIte, Bool.toNat_false,
          Bool.toNat_true] at hUstep hDstep ih' ⊢ <;>
        omega
  -- Package the `(g 0).toNat` constant (as threshold `0` with polarity `true` when `g 0 = true`)
  -- together with `U ∪ D` into `m ≤ n + 1` threshold/negated-threshold tests.
  let Sset := U ∪ D
  let hasZero : ℕ := (g 0).toNat
  let m := hasZero + #Sset
  have hm : m ≤ n + 1 := by
    have h1 : hasZero ≤ 1 := by dsimp only [hasZero]; cases g 0 <;> decide
    have h2 : #Sset ≤ n := by
      calc #Sset ≤ #(univ : Finset (Fin n)) := Finset.card_le_univ _
        _ = n := by simp
    omega
  let eS : Fin #Sset ≃ {k : Fin n // k ∈ Sset} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sset)).symm
  let thresh : Fin m → ℕ := fun j =>
    if h : j.val < hasZero then 0
    else (eS ⟨j.val - hasZero, by omega⟩).1.val + 1
  let pol : Fin m → Bool := fun j =>
    if h : j.val < hasZero then true
    else decide ((eS ⟨j.val - hasZero, by omega⟩).1 ∈ U)
  refine ⟨m, hm, #D + 1, thresh, pol, fun x => ?_⟩
  have hwt_le : BitString.weight x ≤ n := by simpa using BitString.weight_le x
  have hsum : BitString.weight (fun j : Fin m =>
        if pol j then decide (thresh j ≤ BitString.weight x)
        else decide (BitString.weight x < thresh j)) =
      (g 0).toNat +
        (∑ k ∈ U, if k.val + 1 ≤ BitString.weight x then 1 else 0) +
        (∑ k ∈ D, if BitString.weight x < k.val + 1 then 1 else 0) := by
    rw [BitString.weight_eq_sum_toNat]
    have hsplit : (∑ j : Fin m, (if pol j then decide (thresh j ≤ BitString.weight x)
          else decide (BitString.weight x < thresh j)).toNat) =
        (∑ j : Fin hasZero, 1) +
        ∑ j : Fin #Sset, (if decide ((eS j).1 ∈ U) then decide ((eS j).1.val + 1 ≤
          BitString.weight x)
          else decide (BitString.weight x < (eS j).1.val + 1)).toNat := by
      have hm_eq : m = hasZero + #Sset := rfl
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [pol, thresh, j.isLt]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ hasZero + j.val < hasZero := by omega
        simp [pol, thresh, hnot]
    rw [hsplit]
    have h0 : ∑ _j : Fin hasZero, 1 = (g 0).toNat := by simp [hasZero]
    have hS : (∑ j : Fin #Sset,
          (if decide ((eS j).1 ∈ U) then decide ((eS j).1.val + 1 ≤ BitString.weight x)
            else decide (BitString.weight x < (eS j).1.val + 1)).toNat) =
        (∑ k ∈ U, if k.val + 1 ≤ BitString.weight x then 1 else 0) +
        (∑ k ∈ D, if BitString.weight x < k.val + 1 then 1 else 0) := by
      rw [Equiv.sum_comp eS (fun k : {k : Fin n // k ∈ Sset} =>
        (if decide (k.1 ∈ U) then decide (k.1.val + 1 ≤ BitString.weight x)
          else decide (BitString.weight x < k.1.val + 1)).toNat)]
      rw [Finset.sum_coe_sort Sset (fun k =>
        (if decide (k ∈ U) then decide (k.val + 1 ≤ BitString.weight x)
          else decide (BitString.weight x < k.val + 1)).toNat)]
      rw [Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp only [hk, decide_true, ↓reduceIte]
        by_cases h : k.val + 1 ≤ BitString.weight x <;> simp [h]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hnU : k ∉ U := Finset.disjoint_right.1 hdisj hk
        simp only [hnU, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h : BitString.weight x < k.val + 1 <;> simp [h]
    rw [h0, hS, add_assoc]
  rw [hsum, htele (BitString.weight x) hwt_le, hfg x]
  cases g (BitString.weight x) <;> simp

/-! ### Self-Contained Base-`B` Carry-Lookahead Tree Adder (Allender–Koucký Reduction) -/

/-- Unary base-`B` representation of `weight x` using `(h + 1) * (B - 1)` wires, computed by a
symmetric-gate circuit of depth `≤ 5 * h + 1`, fan-in `≤ max (B ^ 2) (h + 2)`, and size
`≤ 12 * (h + 1) ^ 2 * B ^ (h + 2)` whenever `B ≥ 2` and `n ≤ B ^ h`. -/
theorem exists_sym_baseB_adder {B : ℕ} (hB : 2 ≤ B) :
    ∀ (h n : ℕ), n ≤ B ^ h →
      ∃ (g : ℕ) (P : Program symSignature n g)
        (out : Fin (h + 1) → Fin (B - 1) → Wire n g),
        g ≤ 12 * (h + 1) ^ 2 * B ^ (h + 2) ∧
        P.depth ≤ 5 * h + 1 ∧
        SymFanInLe P (max (B ^ 2) (h + 2)) ∧
        ∀ x : BitString n,
          ∑ r : Fin (h + 1),
            BitString.weight (fun u : Fin (B - 1) => P.trace symInterpretation x (out r u)) *
              B ^ r.val = BitString.weight x := by
  classical
  intro h
  induction h with
  | zero =>
    intro n hn
    have hn1 : n ≤ 1 := by simpa using hn
    -- One 0-arity constant-`false` gate suffices.
    let constFalseLine : Line symSignature n 0 :=
      ⟨⟨0, fun _ => false⟩, fun i => i.elim0⟩
    let P0 : Program symSignature n 1 := Program.gate Program.empty constFalseLine
    let out0 : Fin 1 → Fin (B - 1) → Wire n 1 := fun _ u =>
      if h : u.val = 0 ∧ 0 < n then Wire.input ⟨0, h.2⟩
      else Wire.gate ⟨0, by omega⟩
    refine ⟨1, P0, out0, ?_, ?_, ?_, fun x => ?_⟩
    · have hB2 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
      calc 1 ≤ 12 * (0 + 1) ^ 2 * 1 := by norm_num
        _ ≤ 12 * (0 + 1) ^ 2 * B ^ (0 + 2) := Nat.mul_le_mul_left _ hB2
    · rw [Program.depth_gate, Program.depth_empty]
      exact max_le (Nat.zero_le _) ((Line.depth_le_add_one_iff _ _).2 fun i => i.elim0)
    · intro j
      have hj : j = Fin.last 0 := Fin.eq_zero j
      rw [hj, Program.lines_gate_last]
      dsimp only [constFalseLine, Line.mapWires]
      omega
    · rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, mul_one]
      have hfalse_ev : P0.eval symInterpretation x 0 = false :=
        Program.eval_gate_last Program.empty constFalseLine symInterpretation x
      rw [BitString.weight_eq_sum_toNat, BitString.weight_eq_sum_toNat]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        refine Finset.sum_eq_zero fun u _ => ?_
        simp [out0, hfalse_ev]
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        simp only [Fin.sum_univ_one]
        let u0 : Fin (B - 1) := ⟨0, by omega⟩
        rw [Finset.sum_eq_single u0]
        · simp [out0, u0]
        · intro u _ hu
          have hne : u.val ≠ 0 := fun h0 => hu (Fin.ext h0)
          simp [out0, hne, hfalse_ev]
        · intro h; exact absurd (mem_univ u0) h
  | succ h ih =>
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0
      let constFalseLine : Line symSignature 0 0 :=
        ⟨⟨0, fun _ => false⟩, fun i => i.elim0⟩
      let P0 : Program symSignature 0 1 := Program.gate Program.empty constFalseLine
      refine ⟨1, P0, fun _ _ => .gate ⟨0, by omega⟩, ?_, ?_, ?_, fun x => ?_⟩
      · have hB3 : 1 ≤ B ^ (h + 1 + 2) := Nat.one_le_pow _ B (by omega)
        have hsq : 1 ≤ 12 * (h + 1 + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
        calc 1 = 1 * 1 := rfl
          _ ≤ (12 * (h + 1 + 1) ^ 2) * B ^ (h + 1 + 2) := Nat.mul_le_mul hsq hB3
      · rw [Program.depth_gate, Program.depth_empty]
        have hle : constFalseLine.depth (Program.empty (σ := symSignature)).wireDepths ≤ 0 + 1 :=
          (Line.depth_le_add_one_iff _ _).2 fun i => i.elim0
        exact max_le (Nat.zero_le _) (hle.trans (by omega))
      · intro j
        have hj : j = Fin.last 0 := Fin.eq_zero j
        rw [hj, Program.lines_gate_last]
        dsimp only [constFalseLine, Line.mapWires]
        omega
      · have htr : P0.eval symInterpretation x 0 = false :=
          Program.eval_gate_last Program.empty constFalseLine symInterpretation x
        simp [BitString.weight_eq_sum_toNat, htr]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    -- Partition `Fin n` into `B` blocks of size `blockSize n B j ≤ B ^ h`.
    have hv_le : (n + B - 1) / B ≤ B ^ h := by
      have hlt : n + B - 1 ≤ B ^ h * B + (B - 1) := by
        rw [← pow_succ]; omega
      have hdiv := Nat.div_le_div_right (c := B) hlt
      have hcalc : (B ^ h * B + (B - 1)) / B = B ^ h := by
        rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < B),
          Nat.div_eq_of_lt (by omega : B - 1 < B), zero_add]
      omega
    have hblk_le : ∀ j : Fin B, blockSize n B j ≤ B ^ h := fun j =>
      (blockSize_le j).trans hv_le
    -- Apply IH to each block `j : Fin B` and rewire into `Fin n`.
    choose gj Pj outj hgj_le hPj_dep hPj_fan hPj_sum using fun j : Fin B =>
      ih (blockSize n B j) (hblk_le j)
    let embIn (j : Fin B) : Fin (blockSize n B j) → Fin n :=
      fun i => ⟨j.val * ((n + B - 1) / B) + i.val, blockIdx_lt j i⟩
    let rewPj (j : Fin B) : Program symSignature n (gj j) := rewireSymProgram (embIn j) (Pj j)
    obtain ⟨baseP, embP, htrP, hdepP, hfanP⟩ := exists_concatSymPrograms gj rewPj
    let gBase := ∑ j : Fin B, gj j
    have hbase_dep : baseP.depth ≤ 5 * h + 1 :=
      hdepP (5 * h + 1) fun j => by rw [rewireSymProgram_depth]; exact hPj_dep j
    have hbase_fan : SymFanInLe baseP (max (B ^ 2) (h + 3)) :=
      hfanP (max (B ^ 2) (h + 3)) fun j => fun k =>
        (rewireSymProgram_fanIn (embIn j) (Pj j) (hPj_fan j) k).trans (by omega)
    let childWire (j : Fin B) (r : Fin (h + 1)) (u : Fin (B - 1)) : Wire n gBase :=
      embP j (mapInputWire (embIn j) (outj j r u))
    let childDigit (x : BitString n) (j : Fin B) (r : Fin (h + 1)) : ℕ :=
      BitString.weight (fun u : Fin (B - 1) => baseP.trace symInterpretation x (childWire j r u))
    have hchild_sum : ∀ x : BitString n,
        ∑ r : Fin (h + 1), (∑ j : Fin B, childDigit x j r) * B ^ r.val = BitString.weight x := by
      intro x
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin B,
          ∑ r : Fin (h + 1), childDigit x j r * B ^ r.val =
            BitString.weight (fun i : Fin (blockSize n B j) => x (embIn j i)) := by
        intro j
        have heq : ∀ r : Fin (h + 1), childDigit x j r =
            BitString.weight (fun u : Fin (B - 1) =>
              (Pj j).trace symInterpretation (x ∘ embIn j) (outj j r u)) := by
          intro r; dsimp only [childDigit]; congr 1; funext u
          dsimp only [childWire]
          rw [htrP, rewireSymProgram_trace]
        simp_rw [heq]
        exact hPj_sum j (x ∘ embIn j)
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      exact sum_blockWeight hn1 (by omega) x
    -- Layer 1: Column sums `C_r = ∑_j childDigit x j r = low_r + B * high_r`.
    -- Index `2 * (h + 1) * (B - 1)` gates via `Bool × Fin (h + 1) × Fin (B - 1)`
    -- (`false` = `low`, `true` = `high`).
    let L1Key := Bool × Fin (h + 1) × Fin (B - 1)
    let N1 := Fintype.card L1Key
    let e1 : Fin N1 ≃ L1Key := (Fintype.equivFinOfCardEq rfl).symm
    let colArity := B * (B - 1)
    let eCol : Fin colArity ≃ Fin B × Fin (B - 1) := finProdFinEquiv.symm
    let line1 (idx : Fin N1) : Line symSignature n gBase :=
      let ⟨isHigh, r, u⟩ := e1 idx
      ⟨⟨colArity, fun w =>
          if isHigh then decide (u.val < w.val / B) else decide (u.val < w.val % B)⟩,
        fun pos => childWire (eCol pos).1 r (eCol pos).2⟩
    let P1 : Program symSignature n (gBase + N1) := addSymLayer baseP line1 N1 le_rfl
    have hP1_dep : P1.depth ≤ 5 * h + 2 :=
      (addSymLayer_depth_le baseP line1 N1 le_rfl).trans (by omega)
    have hcol_arity_le : colArity ≤ max (B ^ 2) (h + 3) := by
      have : B * (B - 1) ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left B (Nat.sub_le B 1)
      omega
    have hP1_fan : SymFanInLe P1 (max (B ^ 2) (h + 3)) :=
      addSymLayer_fanIn baseP line1 N1 le_rfl hbase_fan (fun _ => hcol_arity_le)
    -- Define the two `(h + 2)`-digit base-`B` numbers `U` and `V` on top of `P1`.
    -- `U_r` has `B - 1` wires if `r < h + 1` (and `0` wires if `r = h + 1`).
    -- `V_r` has `B - 1` wires if `0 < r` (and `0` wires if `r = 0`).
    let uCount (r : Fin (h + 2)) : ℕ := if r.val < h + 1 then B - 1 else 0
    let vCount (r : Fin (h + 2)) : ℕ := if 0 < r.val then B - 1 else 0
    let uWire (r : Fin (h + 2)) (i : Fin (uCount r)) : Wire n (gBase + N1) :=
      if hr : r.val < h + 1 then
        .gate (Fin.natAdd gBase (e1.symm (false, ⟨r.val, hr⟩,
          ⟨i.val, by have hi := i.isLt; simp only [uCount, hr, ↓reduceIte] at hi; exact hi⟩)))
      else
        False.elim (by have hi := i.isLt; simp only [uCount, hr, ↓reduceIte] at hi; omega)
    let vWire (r : Fin (h + 2)) (i : Fin (vCount r)) : Wire n (gBase + N1) :=
      if hr : 0 < r.val then
        .gate (Fin.natAdd gBase (e1.symm (true, ⟨r.val - 1, by omega⟩,
          ⟨i.val, by have hi := i.isLt; simp only [vCount, hr, ↓reduceIte] at hi; exact hi⟩)))
      else
        False.elim (by have hi := i.isLt; simp only [vCount, hr, ↓reduceIte] at hi; omega)
    -- Helper: unary weight of `decide (u < m)` for `m ≤ B - 1` equals `m`.
    have hunary_wt : ∀ m : ℕ, m ≤ B - 1 →
        BitString.weight (fun u : Fin (B - 1) => decide (u.val < m)) = m := by
      intro m hm
      rw [BitString.weight_eq_sum_toNat]
      have hcard : #(univ.filter (fun u : Fin (B - 1) => u.val < m)) = #(Finset.range m) := by
        refine Finset.card_bij (fun u _ => u.val)
          (fun u hu => Finset.mem_range.2 (mem_filter.1 hu).2)
          (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
        have hkm : k < m := Finset.mem_range.1 hk
        exact ⟨⟨k, lt_of_lt_of_le hkm hm⟩, mem_filter.2 ⟨mem_univ _, hkm⟩, rfl⟩
      rw [Finset.card_range] at hcard
      conv_rhs => rw [← hcard]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : u.val < m <;> simp [h]
    -- Evaluate `uDigit x r` and `vDigit x r`.
    let uDigit (x : BitString n) (r : Fin (h + 2)) : ℕ :=
      BitString.weight (fun i : Fin (uCount r) => P1.trace symInterpretation x (uWire r i))
    let vDigit (x : BitString n) (r : Fin (h + 2)) : ℕ :=
      BitString.weight (fun i : Fin (vCount r) => P1.trace symInterpretation x (vWire r i))
    have hP1_eval_low : ∀ (x : BitString n) (r : Fin (h + 1)) (u : Fin (B - 1)),
        P1.trace symInterpretation x (.gate (Fin.natAdd gBase (e1.symm (false, r, u)))) =
          decide (u.val < (∑ j : Fin B, childDigit x j r) % B) := by
      intro x r u
      rw [addSymLayer_trace_new]
      simp only [Fin.eta, line1, Equiv.apply_symm_apply]
      simp only [Line.eval, symInterpretation, Bool.false_eq_true, ↓reduceIte]
      have hwt : BitString.weight (fun pos : Fin colArity =>
            baseP.trace symInterpretation x (childWire (eCol pos).1 r (eCol pos).2)) =
          ∑ j : Fin B, childDigit x j r := by
        rw [BitString.weight_eq_sum_toNat, Equiv.sum_comp eCol (fun p : Fin B × Fin (B - 1) =>
          (baseP.trace symInterpretation x (childWire p.1 r p.2)).toNat), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [childDigit]
        rw [BitString.weight_eq_sum_toNat]
      change decide (u.val < BitString.weight (fun pos : Fin colArity =>
          baseP.trace symInterpretation x (childWire (eCol pos).1 r (eCol pos).2)) % B) = _
      rw [hwt]
    have hP1_eval_high : ∀ (x : BitString n) (r : Fin (h + 1)) (u : Fin (B - 1)),
        P1.trace symInterpretation x (.gate (Fin.natAdd gBase (e1.symm (true, r, u)))) =
          decide (u.val < (∑ j : Fin B, childDigit x j r) / B) := by
      intro x r u
      rw [addSymLayer_trace_new]
      simp only [Fin.eta, line1, Equiv.apply_symm_apply]
      simp only [Line.eval, symInterpretation, ↓reduceIte]
      have hwt : BitString.weight (fun pos : Fin colArity =>
            baseP.trace symInterpretation x (childWire (eCol pos).1 r (eCol pos).2)) =
          ∑ j : Fin B, childDigit x j r := by
        rw [BitString.weight_eq_sum_toNat, Equiv.sum_comp eCol (fun p : Fin B × Fin (B - 1) =>
          (baseP.trace symInterpretation x (childWire p.1 r p.2)).toNat), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [childDigit]
        rw [BitString.weight_eq_sum_toNat]
      change decide (u.val < BitString.weight (fun pos : Fin colArity =>
          baseP.trace symInterpretation x (childWire (eCol pos).1 r (eCol pos).2)) / B) = _
      rw [hwt]
    have huDigit_eq : ∀ (x : BitString n) (r : Fin (h + 2)),
        uDigit x r = if hr : r.val < h +
          1 then (∑ j : Fin B, childDigit x j ⟨r.val, hr⟩) % B else 0 := by
      intro x r
      by_cases hr : r.val < h + 1
      · simp only [hr, ↓reduceDIte, uDigit]
        have huc : uCount r = B - 1 := by simp only [uCount, hr, ↓reduceIte]
        rw [BitString.weight_eq_sum_toNat]
        have hsum : ∑ i : Fin (uCount r), (P1.trace symInterpretation x (uWire r i)).toNat =
            ∑ u : Fin (B -
              1), (decide (u.val < (∑ j : Fin B, childDigit x j ⟨r.val, hr⟩) % B)).toNat := by
          refine Finset.sum_bij (fun i _ => ⟨i.val, huc ▸ i.isLt⟩) (fun _ _ => mem_univ _)
            (fun _ _ _ _ h' => Fin.ext (Fin.mk.inj h'))
            (fun u _ => ⟨⟨u.val, huc.symm ▸ u.isLt⟩, mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
          simp only [uWire, hr, ↓reduceDIte, hP1_eval_low]
        rw [hsum, ← BitString.weight_eq_sum_toNat]
        exact hunary_wt _ (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega)))
      · simp only [hr, ↓reduceDIte, uDigit]
        have huc : uCount r = 0 := by simp only [uCount, hr, ↓reduceIte]
        have hle : BitString.weight
            (fun i : Fin (uCount r) => P1.trace symInterpretation x (uWire r i)) ≤ 0 := by
          simpa [huc] using BitString.weight_le
            (fun i : Fin (uCount r) => P1.trace symInterpretation x (uWire r i))
        omega
    have hvDigit_eq : ∀ (x : BitString n) (r : Fin (h + 2)),
        vDigit x r = if hr : 0 < r.val then (∑ j : Fin B, childDigit x j ⟨r.val -
          1, by omega⟩) / B else 0 := by
      intro x r
      by_cases hr : 0 < r.val
      · simp only [hr, ↓reduceDIte, vDigit]
        have hvc : vCount r = B - 1 := by simp only [vCount, hr, ↓reduceIte]
        rw [BitString.weight_eq_sum_toNat]
        have hsum : ∑ i : Fin (vCount r), (P1.trace symInterpretation x (vWire r i)).toNat =
            ∑ u : Fin (B - 1), (decide (u.val < (∑ j : Fin B, childDigit x j ⟨r.val -
              1, by omega⟩) / B)).toNat := by
          refine Finset.sum_bij (fun i _ => ⟨i.val, hvc ▸ i.isLt⟩) (fun _ _ => mem_univ _)
            (fun _ _ _ _ h' => Fin.ext (Fin.mk.inj h'))
            (fun u _ => ⟨⟨u.val, hvc.symm ▸ u.isLt⟩, mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
          simp only [vWire, hr, ↓reduceDIte, hP1_eval_high]
        rw [hsum, ← BitString.weight_eq_sum_toNat]
        have hdiv_le : (∑ j : Fin B, childDigit x j ⟨r.val - 1, by omega⟩) / B ≤ B - 1 := by
          have hsum_le : ∑ j : Fin B, childDigit x j ⟨r.val - 1, by omega⟩ ≤ B * (B - 1) := by
            calc ∑ j : Fin B, childDigit x j ⟨r.val - 1, by omega⟩
                ≤ ∑ _j : Fin B, (B - 1) := Finset.sum_le_sum fun j _ => by
                  simpa using BitString.weight_le (fun u : Fin (B - 1) =>
                    baseP.trace symInterpretation x (childWire j ⟨r.val - 1, by omega⟩ u))
              _ = B * (B - 1) := by simp
          exact Nat.div_le_of_le_mul hsum_le
        exact hunary_wt _ hdiv_le
      · simp only [hr, ↓reduceDIte, vDigit]
        have hvc : vCount r = 0 := by simp only [vCount, hr, ↓reduceIte]
        have hle : BitString.weight
            (fun i : Fin (vCount r) => P1.trace symInterpretation x (vWire r i)) ≤ 0 := by
          simpa [hvc] using BitString.weight_le
            (fun i : Fin (vCount r) => P1.trace symInterpretation x (vWire r i))
        omega
    have huv_sum : ∀ x : BitString n,
        ∑ r : Fin (h + 2), (uDigit x r + vDigit x r) * B ^ r.val = BitString.weight x := by
      intro x
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hU : ∑ r : Fin (h + 2), uDigit x r * B ^ r.val =
          ∑ r : Fin (h + 1), ((∑ j : Fin B, childDigit x j r) % B) * B ^ r.val := by
        rw [Fin.sum_univ_castSucc]
        have hlast : uDigit x (Fin.last (h + 1)) = 0 := by rw [huDigit_eq]; simp
        rw [hlast, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [huDigit_eq]; simp [r.isLt]
      have hV : ∑ r : Fin (h + 2), vDigit x r * B ^ r.val =
          ∑ r : Fin (h + 1), ((∑ j : Fin B, childDigit x j r) / B) * B ^ (r.val + 1) := by
        rw [Fin.sum_univ_succ]
        have hzero : vDigit x 0 = 0 := by rw [hvDigit_eq]; simp
        rw [hzero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hvDigit_eq]; simp
      rw [hU, hV, ← Finset.sum_add_distrib, ← hchild_sum x]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ', ← mul_assoc, mul_comm ((∑ j : Fin B, childDigit x j r) / B) B, ← add_mul,
        add_comm, Nat.div_add_mod]
    -- Layer 2: Generate `G_r := [U_r + V_r ≥ B]` and Propagate `P_r := [U_r + V_r = B - 1]`.
    let L2Key := Bool × Fin (h + 2) -- `false` = G, `true` = P
    let N2 := Fintype.card L2Key
    let e2 : Fin N2 ≃ L2Key := (Fintype.equivFinOfCardEq rfl).symm
    let uvWires (r : Fin (h + 2)) : Fin (uCount r + vCount r) → Wire n (gBase + N1) :=
      fun pos =>
        if hpos : pos.val < uCount r then uWire r ⟨pos.val, hpos⟩
        else vWire r ⟨pos.val - uCount r, by omega⟩
    let line2 (idx : Fin N2) : Line symSignature n (gBase + N1) :=
      let ⟨isProp, r⟩ := e2 idx
      ⟨⟨uCount r + vCount r, fun w =>
          if isProp then decide (w.val = B - 1) else decide (B ≤ w.val)⟩,
        uvWires r⟩
    let P2 : Program symSignature n (gBase + N1 + N2) := addSymLayer P1 line2 N2 le_rfl
    have hP2_dep : P2.depth ≤ 5 * h + 3 :=
      (addSymLayer_depth_le P1 line2 N2 le_rfl).trans (by omega)
    have huv_arity_le : ∀ r : Fin (h + 2), uCount r + vCount r ≤ max (B ^ 2) (h + 3) := by
      intro r
      have h1 : uCount r ≤ B - 1 := by dsimp only [uCount]; split_ifs <;> omega
      have h2 : vCount r ≤ B - 1 := by dsimp only [vCount]; split_ifs <;> omega
      have h3 : 2 * (B - 1) ≤ B ^ 2 := by
        have h2B : 2 * B ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right B hB
        omega
      omega
    have hP2_fan : SymFanInLe P2 (max (B ^ 2) (h + 3)) :=
      addSymLayer_fanIn P1 line2 N2 le_rfl hP1_fan fun idx => by
        rcases he : e2 idx with ⟨isProp, r⟩
        simp only [line2, he]
        exact huv_arity_le r
    have huv_wt : ∀ (x : BitString n) (r : Fin (h + 2)),
        BitString.weight (fun pos => P1.trace symInterpretation x (uvWires r pos)) =
          uDigit x r + vDigit x r := by
      intro x r
      rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_add]
      congr 1
      · dsimp only [uDigit]; rw [BitString.weight_eq_sum_toNat]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [uvWires, i.isLt]
      · dsimp only [vDigit]; rw [BitString.weight_eq_sum_toNat]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ uCount r + i.val < uCount r := by omega
        simp [uvWires, hnot]
    have hG_eval : ∀ (x : BitString n) (r : Fin (h + 2)),
        P2.trace symInterpretation x (.gate (Fin.natAdd (gBase + N1) (e2.symm (false, r)))) =
          decide (B ≤ uDigit x r + vDigit x r) := by
      intro x r
      rw [addSymLayer_trace_new]
      simp only [Fin.eta, line2, Equiv.apply_symm_apply]
      simp only [Line.eval, symInterpretation, Bool.false_eq_true, ↓reduceIte]
      change decide (B ≤ BitString.weight (fun pos => P1.trace symInterpretation x
        (uvWires r pos))) = _
      rw [huv_wt x r]
    have hP_eval : ∀ (x : BitString n) (r : Fin (h + 2)),
        P2.trace symInterpretation x (.gate (Fin.natAdd (gBase + N1) (e2.symm (true, r)))) =
          decide (uDigit x r + vDigit x r = B - 1) := by
      intro x r
      rw [addSymLayer_trace_new]
      simp only [Fin.eta, line2, Equiv.apply_symm_apply]
      simp only [Line.eval, symInterpretation, ↓reduceIte]
      change decide (BitString.weight (fun pos => P1.trace symInterpretation x
        (uvWires r pos)) = B - 1) = _
      rw [huv_wt x r]
    -- Layer 3: Carry-lookahead AND gates `A_{r, j} = G_j ∧ ⋀_{j < i < r} P_i` (`j < r < h + 2`).
    let L3Key := Σ r : Fin (h + 2), Fin r.val
    let N3 := Fintype.card L3Key
    let e3 : Fin N3 ≃ L3Key := (Fintype.equivFinOfCardEq rfl).symm
    let line3 (idx : Fin N3) : Line symSignature n (gBase + N1 + N2) :=
      let ⟨r, j⟩ := e3 idx
      let arity := r.val - j.val
      ⟨⟨arity, fun w => decide (w.val = arity)⟩,
        fun pos =>
          if h0 : pos.val = 0 then
            .gate (Fin.natAdd (gBase + N1) (e2.symm (false, ⟨j.val, by omega⟩)))
          else
            .gate (Fin.natAdd (gBase + N1) (e2.symm (true, ⟨j.val + pos.val, by
              have hpos : pos.val < r.val - j.val := pos.isLt
              omega⟩)))⟩
    let P3 : Program symSignature n (gBase + N1 + N2 + N3) := addSymLayer P2 line3 N3 le_rfl
    have hP3_dep : P3.depth ≤ 5 * h + 4 :=
      (addSymLayer_depth_le P2 line3 N3 le_rfl).trans (by omega)
    have hP3_fan : SymFanInLe P3 (max (B ^ 2) (h + 3)) :=
      addSymLayer_fanIn P2 line3 N3 le_rfl hP2_fan fun idx => by
        rcases he : e3 idx with ⟨r, j⟩
        simp only [line3, he]
        omega
    have hA_eval : ∀ (x : BitString n) (r : Fin (h + 2)) (j : Fin r.val),
        P3.trace symInterpretation x
            (.gate (Fin.natAdd (gBase + N1 + N2) (e3.symm ⟨r, j⟩))) = true ↔
          (B ≤ uDigit x ⟨j.val, by omega⟩ + vDigit x ⟨j.val, by omega⟩ ∧
            ∀ (i : Fin (h + 2)), j.val < i.val → i.val < r.val →
              uDigit x i + vDigit x i = B - 1) := by
      intro x r j
      rw [addSymLayer_trace_new]
      simp only [Fin.eta, line3, Equiv.apply_symm_apply]
      simp only [Line.eval, symInterpretation, decide_eq_true_eq]
      have hfull : ∀ (m : ℕ) (v : BitString m), BitString.weight v = m ↔
        ∀ a : Fin m, v a = true := by
        intro m v
        rw [BitString.weight_eq_sum_toNat]
        constructor
        · intro h a
          by_contra ha
          have haf : v a = false := Bool.eq_false_iff.2 ha
          have hlt : ∑ b : Fin m, (v b).toNat < m := by
            rw [← Finset.add_sum_erase _ _ (mem_univ a), haf, Bool.toNat_false, zero_add]
            calc ∑ b ∈ univ.erase a, (v b).toNat
                ≤ ∑ _b ∈ univ.erase a, 1 := Finset.sum_le_sum fun b _ => by cases v b <;> decide
              _ = #(univ.erase a) := by simp
              _ = m - 1 := by simp [Finset.card_erase_of_mem]
              _ < m := Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos a).ne') one_pos
          omega
        · intro hall
          simp [hall]
      rw [hfull]
      simp only [Function.comp_apply]
      constructor
      · intro hall
        refine ⟨?_, fun i hji hir => ?_⟩
        · have h0 := hall ⟨0, by omega⟩
          simp only [↓reduceDIte] at h0
          change P2.trace symInterpretation x
            (.gate (Fin.natAdd (gBase + N1) (e2.symm (false, ⟨j.val, by omega⟩)))) = true at h0
          rw [hG_eval, decide_eq_true_iff] at h0
          exact h0
        · have hp := hall ⟨i.val - j.val, by omega⟩
          have hne : ¬ i.val - j.val = 0 := by omega
          simp only [hne, ↓reduceDIte] at hp
          have hidx : (⟨j.val + (i.val - j.val), by omega⟩ : Fin (h + 2)) = i := by
            ext; dsimp; omega
          rw [hidx] at hp
          change P2.trace symInterpretation x
            (.gate (Fin.natAdd (gBase + N1) (e2.symm (true, i)))) = true at hp
          rw [hP_eval, decide_eq_true_iff] at hp
          exact hp
      · rintro ⟨hG, hP⟩ pos
        by_cases h0 : pos.val = 0
        · simp only [h0, ↓reduceDIte]
          change P2.trace symInterpretation x
            (.gate (Fin.natAdd (gBase + N1) (e2.symm (false, ⟨j.val, by omega⟩)))) = true
          rw [hG_eval, decide_eq_true_iff]
          exact hG
        · simp only [h0, ↓reduceDIte]
          have hpos : pos.val < r.val - j.val := pos.isLt
          have hp := hP ⟨j.val + pos.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          change P2.trace symInterpretation x
            (.gate (Fin.natAdd (gBase + N1) (e2.symm (true, ⟨j.val + pos.val, by omega⟩)))) = true
          rw [hP_eval, decide_eq_true_iff]
          exact hp
    -- Layer 4: Carry-lookahead OR gates `c_r = ⋁_{j < r} A_{r, j}` for `r : Fin (h + 2)`.
    let N4 := h + 2
    let line4 (r : Fin N4) : Line symSignature n (gBase + N1 + N2 + N3) :=
      ⟨⟨r.val, fun w => decide (1 ≤ w.val)⟩,
        fun j => .gate (Fin.natAdd (gBase + N1 + N2) (e3.symm ⟨r, j⟩))⟩
    let P4 : Program symSignature n (gBase + N1 + N2 + N3 + N4) := addSymLayer P3 line4 N4 le_rfl
    have hP4_dep : P4.depth ≤ 5 * h + 5 :=
      (addSymLayer_depth_le P3 line4 N4 le_rfl).trans (by omega)
    have hP4_fan : SymFanInLe P4 (max (B ^ 2) (h + 3)) :=
      addSymLayer_fanIn P3 line4 N4 le_rfl hP3_fan fun r => by dsimp only [line4]; omega
    have hC_eval : ∀ (x : BitString n) (r : Fin (h + 2)),
        P4.trace symInterpretation x (.gate (Fin.natAdd (gBase + N1 + N2 + N3) r)) = true ↔
          ∃ j : Fin r.val,
            B ≤ uDigit x ⟨j.val, by omega⟩ + vDigit x ⟨j.val, by omega⟩ ∧
            ∀ (i : Fin (h + 2)), j.val < i.val → i.val < r.val →
              uDigit x i + vDigit x i = B - 1 := by
      intro x r
      rw [addSymLayer_trace_new]
      simp only [Fin.eta, line4, Line.eval, symInterpretation, decide_eq_true_eq]
      have hor : ∀ (m : ℕ) (v : BitString m), 1 ≤ BitString.weight v ↔ ∃ a : Fin m, v a = true := by
        intro m v
        rw [BitString.weight_eq_sum_toNat]
        constructor
        · intro h1
          by_contra hall
          push Not at hall
          have h0 : ∑ a : Fin m, (v a).toNat = 0 := Finset.sum_eq_zero fun a _ => by
            have : v a = false := Bool.eq_false_iff.2 (hall a)
            simp [this]
          omega
        · rintro ⟨a, ha⟩
          have := Finset.single_le_sum (f := fun b : Fin m => (v b).toNat)
            (fun _ _ => Nat.zero_le _) (mem_univ a)
          simpa [ha] using this
      rw [hor]
      exact exists_congr fun j => hA_eval x r j
    -- Layer 5: Final unary digits `out r u = decide (u < (U_r + V_r + c_r) % B)`.
    let L5Key := Fin (h + 2) × Fin (B - 1)
    let N5 := Fintype.card L5Key
    let e5 : Fin N5 ≃ L5Key := (Fintype.equivFinOfCardEq rfl).symm
    let liftToP4 (w : Wire n (gBase + N1)) : Wire n (gBase + N1 + N2 + N3 + N4) :=
      ((w.castAdd N2).castAdd N3).castAdd N4
    let line5 (idx : Fin N5) : Line symSignature n (gBase + N1 + N2 + N3 + N4) :=
      let ⟨r, u⟩ := e5 idx
      ⟨⟨uCount r + vCount r + 1, fun w => decide (u.val < w.val % B)⟩,
        fun pos =>
          if hpos : pos.val < uCount r + vCount r then
            liftToP4 (uvWires r ⟨pos.val, hpos⟩)
          else
            .gate (Fin.natAdd (gBase + N1 + N2 + N3) r)⟩
    let P5 : Program symSignature n (gBase + N1 + N2 + N3 + N4 + N5) :=
      addSymLayer P4 line5 N5 le_rfl
    have hP5_dep : P5.depth ≤ 5 * (h + 1) + 1 :=
      (addSymLayer_depth_le P4 line5 N5 le_rfl).trans (by omega)
    have hP5_fan : SymFanInLe P5 (max (B ^ 2) (h + 3)) :=
      addSymLayer_fanIn P4 line5 N5 le_rfl hP4_fan fun idx => by
        rcases he : e5 idx with ⟨r, u⟩
        simp only [line5, he]
        have h1 : uCount r ≤ B - 1 := by dsimp only [uCount]; split_ifs <;> omega
        have h2 : vCount r ≤ B - 1 := by dsimp only [vCount]; split_ifs <;> omega
        have h3 : 2 * (B - 1) + 1 ≤ B ^ 2 := by
          have h2B : 2 * B ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right B hB
          omega
        omega
    let out5 : Fin (h + 2) → Fin (B - 1) → Wire n (gBase + N1 + N2 + N3 + N4 + N5) :=
      fun r u => .gate (Fin.natAdd (gBase + N1 + N2 + N3 + N4) (e5.symm (r, u)))
    -- Size bound: `gBase + N1 + N2 + N3 + N4 + N5 ≤ 12 * (h + 2) ^ 2 * B ^ (h + 3)`.
    have hsz_le : gBase + N1 + N2 + N3 + N4 + N5 ≤ 12 * (h + 2) ^ 2 * B ^ (h + 3) := by
      have hgBase : gBase ≤ 12 * (h + 1) ^ 2 * B ^ (h + 3) := by
        calc gBase = ∑ j : Fin B, gj j := rfl
          _ ≤ ∑ _j : Fin B, 12 * (h + 1) ^ 2 * B ^ (h + 2) := Finset.sum_le_sum fun j _ => hgj_le j
          _ = B * (12 * (h + 1) ^ 2 * B ^ (h + 2)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ = 12 * (h + 1) ^ 2 * B ^ (h + 3) := by rw [pow_succ']; ring
      have hN1 : N1 = 2 * (h + 1) * (B - 1) := by
        simp only [N1, L1Key, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
      have hN2 : N2 = 2 * (h + 2) := by
        simp only [N2, L2Key, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      have hN3 : N3 ≤ (h + 2) ^ 2 := by
        simp only [N3, L3Key, Fintype.card_sigma, Fintype.card_fin]
        calc ∑ r : Fin (h + 2), r.val ≤ ∑ _r : Fin (h + 2), (h + 2) :=
              Finset.sum_le_sum fun r _ => r.isLt.le
          _ = (h + 2) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
      have hN5 : N5 = (h + 2) * (B - 1) := by
        simp only [N5, L5Key, Fintype.card_prod, Fintype.card_fin]
      have hB3_ge_B : B ≤ B ^ (h + 3) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ (h + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have hB3_ge1 : 1 ≤ B ^ (h + 3) := Nat.one_le_pow _ B (by omega)
      have hextra : N1 + N2 + N3 + N4 + N5 ≤ 12 * (2 * h + 3) * B ^ (h + 3) := by
        have hN1_le : N1 ≤ 2 * (h + 2) * B ^ (h + 3) := by
          rw [hN1]
          calc 2 * (h + 1) * (B - 1) ≤ 2 * (h + 2) * B := Nat.mul_le_mul (by omega) (by omega)
            _ ≤ 2 * (h + 2) * B ^ (h + 3) := Nat.mul_le_mul_left _ hB3_ge_B
        have hN2_le : N2 ≤ 2 * (h + 2) * B ^ (h + 3) := by
          rw [hN2]; exact Nat.le_mul_of_pos_right _ hB3_ge1
        have hN4_le : N4 ≤ (h + 2) * B ^ (h + 3) := Nat.le_mul_of_pos_right _ hB3_ge1
        have hN5_le : N5 ≤ (h + 2) * B ^ (h + 3) := by
          rw [hN5]
          calc (h + 2) * (B - 1) ≤ (h + 2) * B := Nat.mul_le_mul_left _ (by omega)
            _ ≤ (h + 2) * B ^ (h + 3) := Nat.mul_le_mul_left _ hB3_ge_B
        have hpow_ge : h + 2 ≤ B ^ (h + 3) := by
          have h2pow : ∀ k : ℕ, k ≤ 2 ^ k := by
            intro k; induction k with
            | zero => omega
            | succ k ihk =>
              have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              rw [pow_succ']; omega
          exact (h2pow (h + 2)).trans ((Nat.pow_le_pow_left hB _).trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have hN3_lin : N3 ≤ (h + 2) * B ^ (h + 3) :=
          hN3.trans (by rw [sq]; exact Nat.mul_le_mul_left (h + 2) hpow_ge)
        have hsum_coef : 2 * (h + 2) + 2 * (h + 2) + (h + 2) + (h + 2) + (h + 2) ≤
          12 * (2 * h + 3) := by
          omega
        calc N1 + N2 + N3 + N4 + N5
            ≤ 2 * (h + 2) * B ^ (h + 3) + 2 * (h + 2) * B ^ (h + 3) +
              (h + 2) * B ^ (h + 3) + (h + 2) * B ^ (h + 3) + (h + 2) * B ^ (h + 3) := by omega
          _ = (2 * (h + 2) + 2 * (h + 2) + (h + 2) + (h + 2) + (h + 2)) * B ^ (h + 3) := by ring
          _ ≤ 12 * (2 * h + 3) * B ^ (h + 3) := Nat.mul_le_mul_right _ hsum_coef
      have hsq_id : 12 * (h + 1) ^ 2 * B ^ (h + 3) + 12 * (2 * h + 3) * B ^ (h + 3) =
          12 * (h + 2) ^ 2 * B ^ (h + 3) := by ring
      omega
    refine ⟨gBase + N1 + N2 + N3 + N4 + N5, P5, out5, hsz_le, hP5_dep, hP5_fan, fun x => ?_⟩
    -- Prove carry-lookahead addition identity!
    let cBit (r : Fin (h + 2)) : Bool :=
      P4.trace symInterpretation x (.gate (Fin.natAdd (gBase + N1 + N2 + N3) r))
    have hout_wt : ∀ r : Fin (h + 2),
        BitString.weight (fun u : Fin (B - 1) => P5.trace symInterpretation x (out5 r u)) =
          (uDigit x r + vDigit x r + (cBit r).toNat) % B := by
      intro r
      have hbit : ∀ u : Fin (B - 1),
          P5.trace symInterpretation x (out5 r u) =
            decide (u.val < (uDigit x r + vDigit x r + (cBit r).toNat) % B) := by
        intro u
        dsimp only [out5]
        rw [addSymLayer_trace_new]
        simp only [Fin.eta, line5, Equiv.apply_symm_apply]
        simp only [Line.eval, symInterpretation]
        have hwt_in : BitString.weight (fun pos : Fin (uCount r + vCount r + 1) =>
              P4.trace symInterpretation x (if hpos : pos.val < uCount r + vCount r then
                liftToP4 (uvWires r ⟨pos.val, hpos⟩)
              else .gate (Fin.natAdd (gBase + N1 + N2 + N3) r))) =
            uDigit x r + vDigit x r + (cBit r).toNat := by
          rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_castSucc]
          congr 1
          · rw [← huv_wt x r, BitString.weight_eq_sum_toNat]
            refine Finset.sum_congr rfl fun pos _ => ?_
            simp only [Fin.val_castSucc, pos.isLt, ↓reduceDIte, liftToP4, Fin.eta, P4, P3, P2,
              addSymLayer_trace_base]
          · have hnot : ¬ (Fin.last (uCount r + vCount r)).val < uCount r + vCount r := by simp
            simp only [hnot, ↓reduceDIte, cBit]
        change decide (u.val < BitString.weight (fun pos : Fin (uCount r + vCount r + 1) =>
            P4.trace symInterpretation x (if hpos : pos.val < uCount r + vCount r then
              liftToP4 (uvWires r ⟨pos.val, hpos⟩)
            else .gate (Fin.natAdd (gBase + N1 + N2 + N3) r))) % B) = _
        rw [hwt_in]
      simp_rw [hbit]
      exact hunary_wt _ (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega)))
    simp_rw [hout_wt]
    -- Carry recurrence: `cBit 0 = false`, and for `r < h + 1`,
    -- `(uDigit x r + vDigit x r + (cBit r).toNat) / B = (cBit (r + 1)).toNat`.
    have hc0 : cBit 0 = false := by
      cases hval : cBit 0
      · rfl
      · obtain ⟨j, _⟩ := (hC_eval x 0).1 hval
        exact j.elim0
    have hrec : ∀ r : Fin (h + 1),
        (uDigit x r.castSucc + vDigit x r.castSucc + (cBit r.castSucc).toNat) / B =
          (cBit r.succ).toNat := by
      intro r
      have hu_lt : uDigit x r.castSucc ≤ B - 1 := by
        rw [huDigit_eq]; simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte]
        exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
      have hv_lt : vDigit x r.castSucc ≤ B - 1 := by
        rw [hvDigit_eq]
        split_ifs with h0
        · have hsum_le : ∑ j : Fin B, childDigit x j ⟨r.castSucc.val - 1, by omega⟩ ≤
          B * (B - 1) := by
            calc ∑ j : Fin B, childDigit x j ⟨r.castSucc.val - 1, by omega⟩
                ≤ ∑ _j : Fin B, (B - 1) := Finset.sum_le_sum fun j _ => by
                  simpa using BitString.weight_le (fun u : Fin (B - 1) =>
                    baseP.trace symInterpretation x (childWire j _ u))
              _ = B * (B - 1) := by simp
          exact Nat.div_le_of_le_mul hsum_le
        · omega
      have hcb_le : (cBit r.castSucc).toNat ≤ 1 := by cases cBit r.castSucc <;> decide
      have hsum_lt : uDigit x r.castSucc + vDigit x r.castSucc +
        (cBit r.castSucc).toNat < 2 * B := by
        omega
      have hiff : B ≤ uDigit x r.castSucc + vDigit x r.castSucc + (cBit r.castSucc).toNat ↔
          cBit r.succ = true := by
        rw [hC_eval x r.succ]
        constructor
        · intro hge
          by_cases hG : B ≤ uDigit x r.castSucc + vDigit x r.castSucc
          · refine ⟨⟨r.val, by simp⟩, hG, fun i h1 h2 => by simp at h1 h2; omega⟩
          · have hP : uDigit x r.castSucc + vDigit x r.castSucc = B - 1 := by omega
            have hct : cBit r.castSucc = true := by
              cases hc : cBit r.castSucc
              · rw [hc, Bool.toNat_false, add_zero] at hge; exact absurd hge hG
              · rfl
            obtain ⟨j, hGj, hPj⟩ := (hC_eval x r.castSucc).1 hct
            refine ⟨⟨j.val, by
              have := j.isLt; simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega⟩,
              hGj, fun i h1 h2 => ?_⟩
            by_cases hir : i.val = r.val
            · have : i = r.castSucc := Fin.ext hir
              rwa [this]
            · exact hPj i h1 (by simp at h2 ⊢; omega)
        · rintro ⟨j, hGj, hPj⟩
          by_cases hjr : j.val = r.val
          · have : (⟨j.val, by omega⟩ : Fin (h + 2)) = r.castSucc := Fin.ext hjr
            rw [this] at hGj; omega
          · have hPr : uDigit x r.castSucc + vDigit x r.castSucc = B - 1 :=
              hPj r.castSucc (by simp; omega) (by simp)
            have hct : cBit r.castSucc = true :=
              (hC_eval x r.castSucc).2 ⟨⟨j.val, by simp; omega⟩, hGj,
                fun i h1 h2 => hPj i h1 (by simp at h2 ⊢; omega)⟩
            rw [hct, Bool.toNat_true, hPr]; omega
      by_cases hge : B ≤ uDigit x r.castSucc + vDigit x r.castSucc + (cBit r.castSucc).toNat
      · have hct := hiff.1 hge
        rw [hct, Bool.toNat_true]
        have h1 : 1 ≤ (uDigit x r.castSucc + vDigit x r.castSucc + (cBit r.castSucc).toNat) / B :=
          Nat.div_pos hge (by omega)
        have h2 : (uDigit x r.castSucc + vDigit x r.castSucc + (cBit r.castSucc).toNat) / B < 2 :=
          Nat.div_lt_of_lt_mul (by omega)
        omega
      · have hcf : cBit r.succ = false := by
          cases hc : cBit r.succ
          · rfl
          · exact absurd (hiff.2 hc) hge
        rw [hcf, Bool.toNat_false]
        exact Nat.div_eq_of_lt (by omega)
    -- Telescoping sum of `(U_r + V_r + c_r) % B * B^r` plus top carry `carry_top * B^(h+2)`
    -- equals `∑ (U_r + V_r) * B^r = weight x`.
    set topCarry := (uDigit x (Fin.last (h + 1)) + vDigit x (Fin.last (h + 1)) +
      (cBit (Fin.last (h + 1))).toNat) / B
    have htele_add :
        (∑ r : Fin (h + 2), ((uDigit x r + vDigit x r + (cBit r).toNat) % B) * B ^ r.val) +
          topCarry * B ^ (h + 2) =
        ∑ r : Fin (h + 2), (uDigit x r + vDigit x r) * B ^ r.val := by
      have hstep : ∀ k : ℕ, (hk : k ≤ h + 2) →
          (∑ r : Fin k, ((uDigit x ⟨r.val, by omega⟩ + vDigit x ⟨r.val, by omega⟩ +
              (cBit ⟨r.val, by omega⟩).toNat) % B) * B ^ r.val) +
            (if hk' : k < h + 2 then (cBit ⟨k, hk'⟩).toNat else topCarry) * B ^ k =
          ∑ r : Fin k, (uDigit x ⟨r.val, by omega⟩ + vDigit x ⟨r.val, by omega⟩) * B ^ r.val := by
        intro k hk
        induction k with
        | zero => simp [hc0]
        | succ k ihk =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ih0 := ihk (by omega)
          have hk_lt : k < h + 2 := by omega
          simp only [hk_lt, ↓reduceDIte] at ih0
          have hcarry_eq : (uDigit x ⟨k, hk_lt⟩ + vDigit x ⟨k, hk_lt⟩ +
              (cBit ⟨k, hk_lt⟩).toNat) / B =
              if hk' : k + 1 < h + 2 then (cBit ⟨k + 1, hk'⟩).toNat else topCarry := by
            by_cases hk1 : k + 1 < h + 2
            · simp only [hk1, ↓reduceDIte]
              exact hrec ⟨k, by omega⟩
            · simp only [hk1, ↓reduceDIte]
              have hk_eq : k = h + 1 := by omega
              subst hk_eq; rfl
          have hdm := Nat.div_add_mod (uDigit x ⟨k, hk_lt⟩ + vDigit x ⟨k, hk_lt⟩ +
            (cBit ⟨k, hk_lt⟩).toNat) B
          have hpow : B ^ (k + 1) = B * B ^ k := pow_succ' B k
          rw [← hcarry_eq, hpow]
          have hmul_dm : ((uDigit x ⟨k, hk_lt⟩ + vDigit x ⟨k, hk_lt⟩ +
            (cBit ⟨k, hk_lt⟩).toNat) % B) *
                B ^ k +
              ((uDigit x ⟨k, hk_lt⟩ + vDigit x ⟨k, hk_lt⟩ + (cBit ⟨k, hk_lt⟩).toNat) / B) *
                (B * B ^ k) =
              (uDigit x ⟨k, hk_lt⟩ + vDigit x ⟨k, hk_lt⟩) * B ^ k +
                (cBit ⟨k, hk_lt⟩).toNat * B ^ k := by
            rw [← mul_assoc, mul_comm (_ / B) B, ← add_mul, add_comm, hdm, add_mul]
          simp only [Fin.val_castSucc, Fin.val_last] at ih0 ⊢
          linarith
      simpa using hstep (h + 2) le_rfl
    rw [huv_sum x] at htele_add
    have hwt_lt : BitString.weight x < B ^ (h + 2) := by
      have h1 : BitString.weight x ≤ n := by simpa using BitString.weight_le x
      have h2 : B ^ (h + 1) < B ^ (h + 2) := by
        conv_rhs => rw [pow_succ']
        have : 0 < B ^ (h + 1) := pow_pos (by omega) _
        nlinarith
      omega
    have htop0 : topCarry = 0 := by
      by_contra hne
      have hge : B ^ (h + 2) ≤ topCarry * B ^ (h + 2) :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      omega
    rw [htop0, zero_mul, add_zero] at htele_add
    exact htele_add


end Papers.lipics_itcs_2022_38
