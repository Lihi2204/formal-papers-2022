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

public import Papers.lipics_itcs_2022_38.ExtProgramOps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Depth-Preserving Constant-Input Restriction for `AC⁰[m]` Circuits

Given any `AC⁰[m]` circuit in `Unbounded.extSignature` on `n + k` inputs (`n ≥ 1`) and a vector of
constants `c : Fin k → Bool` for the last `k` inputs, this module constructs an equivalent circuit
on `n` inputs of **the same `extGateCost`-depth** (and at most `g + 2` gates):
* constant inputs to `NOT`, `AND`, and `OR` gates are simplified away without increasing depth;
* constant `true` inputs to `MOD_m` gates are replaced by depth-0 complementary pairs
  `(x_0, ¬x_0)` whose sum is identically `1`.

This supplies the exact depth-preserving input padding used in Theorems 19 and 4 and Corollary 5.
-/

open scoped BigOperators
open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace Papers.lipics_itcs_2022_38

/-- Pad an `n`-bit string `x` with `k` constant bits `c : Fin k → Bool`. -/
public def padBitString {n k : ℕ} (x : BitString n) (c : Fin k → Bool) : BitString (n + k) :=
  fun t => if h : t.val < n then x ⟨t.val, h⟩ else c ⟨t.val - n, by omega⟩

public theorem weight_padBitString {n k : ℕ} (x : BitString n) (c : Fin k → Bool) :
    BitString.weight (padBitString x c) = BitString.weight x + BitString.weight c := by
  simp only [BitString.weight_eq_sum_toNat]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [padBitString, i.isLt]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hge : ¬ (n + j.val < n) := by omega
    simp [padBitString, hge]

/-- Core depth-preserving constant-input restriction on a `Program Unbounded.extSignature (n + k) g`
under `Unbounded.extInterpretation (modGate m)`. Every wire of `P` evaluates either to a constant
`Bool` (`Sum.inl b`) or to a wire of the restricted program `P'` (`Sum.inr w'`) with
`extGateCost`-depth at most that of the original wire. -/
public theorem exists_restrictExtProgram {n k m : ℕ} (hn : 1 ≤ n) (c : Fin k → Bool) :
    ∀ {g : ℕ} (P : Program Unbounded.extSignature (n + k) g),
      ∃ (g' : ℕ) (P' : Program Unbounded.extSignature n g') (not0 : Fin g')
        (val : Wire (n + k) g → Bool ⊕ Wire n g'),
        g' ≤ g + 1 ∧
        (∀ x : BitString n,
          P'.trace (Unbounded.extInterpretation (modGate m)) x (.gate not0) = !x ⟨0, hn⟩) ∧
        P'.wireDepthsWith extGateCost (.gate not0) = 0 ∧
        ∀ (w : Wire (n + k) g),
          match val w with
          | .inl b => ∀ x : BitString n,
              P.trace (Unbounded.extInterpretation (modGate m)) (padBitString x c) w = b
          | .inr w' =>
              P'.wireDepthsWith extGateCost w' ≤ P.wireDepthsWith extGateCost w ∧
              ∀ x : BitString n,
                P'.trace (Unbounded.extInterpretation (modGate m)) x w' =
                  P.trace (Unbounded.extInterpretation (modGate m)) (padBitString x c) w := by
  let interp := Unbounded.extInterpretation (modGate m)
  intro g P
  induction P with
  | empty =>
    refine ⟨1, extConstNot n hn, ⟨0, by omega⟩, fun w =>
      match w with
      | .input t => if h : t.val < n then .inr (.input ⟨t.val, h⟩)
                    else .inl (c ⟨t.val - n, by omega⟩)
      | .gate j => j.elim0,
      le_rfl, fun x => extConstNot_trace (modGate m) n hn x, extConstNot_wireDepth n hn,
      fun w => ?_⟩
    cases w with
    | input t =>
      dsimp only
      split_ifs with h
      · exact ⟨le_rfl, fun x => by simp [padBitString, h]⟩
      · intro x; simp [padBitString, h]
    | gate j => exact j.elim0
  | @gate g q line ih =>
    obtain ⟨g', P', not0, val, hg', hnot_tr, hnot_dep, hval⟩ := ih
    -- Helper to lift `val` when no new gate is appended to `P'`.
    let liftNoGate (res : Bool ⊕ Wire n g') : Wire (n + k) (g + 1) → Bool ⊕ Wire n g'
      | .input t => val (.input t)
      | .gate j => Fin.lastCases res (fun j' => val (.gate j')) j
    -- Helper to lift `val` when one new gate `newLine` is appended to `P'`.
    let liftOneGate (newLine : Line Unbounded.extSignature n g') :
        Wire (n + k) (g + 1) → Bool ⊕ Wire n (g' + 1)
      | .input t => (val (.input t)).map id Wire.castSucc
      | .gate j => Fin.lastCases (.inr (.gate (Fin.last g')))
          (fun j' => (val (.gate j')).map id Wire.castSucc) j
    have hnoGate_ok : ∀ (res : Bool ⊕ Wire n g'),
        (match res with
          | .inl b => ∀ x : BitString n,
              (Program.gate q line).trace interp (padBitString x c) (.gate (Fin.last g)) = b
          | .inr w' =>
              P'.wireDepthsWith extGateCost w' ≤
                (Program.gate q line).wireDepthsWith extGateCost (.gate (Fin.last g)) ∧
              ∀ x : BitString n,
                P'.trace interp x w' =
                  (Program.gate q line).trace interp (padBitString x c) (.gate (Fin.last g))) →
        ∃ (g'' : ℕ) (P'' : Program Unbounded.extSignature n g'') (not0'' : Fin g'')
          (val'' : Wire (n + k) (g + 1) → Bool ⊕ Wire n g''),
          g'' ≤ g + 1 + 1 ∧
          (∀ x : BitString n, P''.trace interp x (.gate not0'') = !x ⟨0, hn⟩) ∧
          P''.wireDepthsWith extGateCost (.gate not0'') = 0 ∧
          ∀ w, match val'' w with
            | .inl b => ∀ x, (Program.gate q line).trace interp (padBitString x c) w = b
            | .inr w' =>
                P''.wireDepthsWith extGateCost w' ≤
                  (Program.gate q line).wireDepthsWith extGateCost w ∧
                ∀ x, P''.trace interp x w' =
                  (Program.gate q line).trace interp (padBitString x c) w := by
      intro res hres
      refine ⟨g', P', not0, liftNoGate res, by omega, hnot_tr, hnot_dep, fun w => ?_⟩
      cases w with
      | input t =>
        have hv := hval (.input t)
        dsimp only [liftNoGate]
        cases h : val (.input t) with
        | inl b => rw [h] at hv; exact fun x => hv x
        | inr w' => rw [h] at hv; exact hv
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa [liftNoGate] using hres
        · have hv := hval (.gate j')
          have hcs : (Wire.gate j'.castSucc : Wire (n + k) (g + 1)) =
              (Wire.gate j' : Wire (n + k) g).castSucc := rfl
          simp only [liftNoGate, Fin.lastCases_castSucc]
          cases h : val (.gate j') with
          | inl b =>
            rw [h] at hv
            intro x
            rw [hcs, Program.trace_gate_castSucc]
            exact hv x
          | inr w' =>
            rw [h] at hv
            refine ⟨?_, fun x => ?_⟩
            · rw [hcs, Program.wireDepthsWith_gate_castSucc]; exact hv.1
            · rw [hcs, Program.trace_gate_castSucc]; exact hv.2 x
    have honeGate_ok : ∀ (newLine : Line Unbounded.extSignature n g'),
        (Program.gate P' newLine).wireDepthsWith extGateCost (.gate (Fin.last g')) ≤
          (Program.gate q line).wireDepthsWith extGateCost (.gate (Fin.last g)) →
        (∀ x : BitString n,
          (Program.gate P' newLine).trace interp x (.gate (Fin.last g')) =
            (Program.gate q line).trace interp (padBitString x c) (.gate (Fin.last g))) →
        ∃ (g'' : ℕ) (P'' : Program Unbounded.extSignature n g'') (not0'' : Fin g'')
          (val'' : Wire (n + k) (g + 1) → Bool ⊕ Wire n g''),
          g'' ≤ g + 1 + 1 ∧
          (∀ x : BitString n, P''.trace interp x (.gate not0'') = !x ⟨0, hn⟩) ∧
          P''.wireDepthsWith extGateCost (.gate not0'') = 0 ∧
          ∀ w, match val'' w with
            | .inl b => ∀ x, (Program.gate q line).trace interp (padBitString x c) w = b
            | .inr w' =>
                P''.wireDepthsWith extGateCost w' ≤
                  (Program.gate q line).wireDepthsWith extGateCost w ∧
                ∀ x, P''.trace interp x w' =
                  (Program.gate q line).trace interp (padBitString x c) w := by
      intro newLine hdep_new htr_new
      refine ⟨g' + 1, Program.gate P' newLine, not0.castSucc, liftOneGate newLine, by omega,
        fun x => by
          have hcs : (Wire.gate not0.castSucc : Wire n (g' + 1)) = (Wire.gate not0).castSucc := rfl
          rw [hcs, Program.trace_gate_castSucc]; exact hnot_tr x,
        by
          have hcs : (Wire.gate not0.castSucc : Wire n (g' + 1)) = (Wire.gate not0).castSucc := rfl
          rw [hcs, Program.wireDepthsWith_gate_castSucc]; exact hnot_dep,
        fun w => ?_⟩
      cases w with
      | input t =>
        have hv := hval (.input t)
        simp only [liftOneGate]
        cases h : val (.input t) with
        | inl b => rw [h] at hv; exact fun x => hv x
        | inr w' =>
          rw [h] at hv
          simp only [Sum.map_inr]
          refine ⟨?_, fun x => ?_⟩
          · rw [Program.wireDepthsWith_gate_castSucc]; exact hv.1
          · rw [Program.trace_gate_castSucc]; exact hv.2 x
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [liftOneGate, Fin.lastCases_last]
          exact ⟨hdep_new, htr_new⟩
        · have hv := hval (.gate j')
          have hcs : (Wire.gate j'.castSucc : Wire (n + k) (g + 1)) =
              (Wire.gate j' : Wire (n + k) g).castSucc := rfl
          simp only [liftOneGate, Fin.lastCases_castSucc]
          cases h : val (.gate j') with
          | inl b =>
            rw [h] at hv
            intro x
            rw [hcs, Program.trace_gate_castSucc]; exact hv x
          | inr w' =>
            rw [h] at hv
            simp only [Sum.map_inr]
            refine ⟨?_, fun x => ?_⟩
            · rw [hcs, Program.wireDepthsWith_gate_castSucc, Program.wireDepthsWith_gate_castSucc]
              exact hv.1
            · rw [hcs, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
              exact hv.2 x
    -- Helper: upper bound on wire depths of `line` inputs.
    have hline_dep_ge : ∀ a, q.wireDepthsWith extGateCost (line.wires a) + extGateCost line.op ≤
        (Program.gate q line).wireDepthsWith extGateCost (.gate (Fin.last g)) := by
      intro a
      rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
      exact Nat.add_le_add_right
        (Finset.le_sup (f := fun a' => q.wireDepthsWith extGateCost (line.wires a')) (mem_univ a)) _
    -- Dispatch on `line.op`.
    cases hop : line.op with
    | ac acOp =>
      cases acOp with
      | not =>
        have h0 := hval (line.wires ⟨0, by simp [hop]⟩)
        cases hv0 : val (line.wires ⟨0, by simp [hop]⟩) with
        | inl b =>
          rw [hv0] at h0
          refine hnoGate_ok (.inl (!b)) fun x => ?_
          rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
          cases line with
          | mk op wires =>
            simp only at hop h0 ⊢; subst hop
            simp only [interp, Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
            exact congrArg Bool.not (h0 x)
        | inr w' =>
          rw [hv0] at h0
          let nl : Line Unbounded.extSignature n g' := ⟨.ac .not, fun _ => w'⟩
          refine honeGate_ok nl ?_ fun x => ?_
          · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
            refine (line_depthWith_le _ _
              (q.wireDepthsWith extGateCost (line.wires ⟨0, by simp [hop]⟩))
              fun _ => h0.1).trans ?_
            have := hline_dep_ge ⟨0, by simp [hop]⟩
            simp only [nl, hop, extGateCost_not] at this ⊢
            omega
          · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
              Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
            cases line with
            | mk op wires =>
              simp only at hop h0 ⊢; subst hop
              simp only [nl, interp, Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
              exact congrArg Bool.not (h0.2 x)
      | and ar =>
        cases line with
        | mk op wires =>
          simp only at hop hline_dep_ge ⊢; subst hop
          by_cases hfalse : ∃ a : Fin ar, val (wires a) = .inl false
          · obtain ⟨a0, ha0⟩ := hfalse
            have hv0 := hval (wires a0); rw [ha0] at hv0
            refine hnoGate_ok (.inl false) fun x => ?_
            rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
            simp only [interp, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
              decide_eq_false_iff_not, not_forall]
            refine ⟨a0, ?_⟩
            change q.trace interp (padBitString x c) (wires a0) ≠ true
            rw [hv0 x]; decide
          · let S : Finset (Fin ar) := Finset.univ.filter fun a => (val (wires a)).isRight
            by_cases hS : #S = 0
            · refine hnoGate_ok (.inl true) fun x => ?_
              rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
              simp only [interp, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
                decide_eq_true_eq]
              intro a
              have hv := hval (wires a)
              cases h : val (wires a) with
              | inl b =>
                rw [h] at hv
                cases b
                · exact absurd ⟨a, h⟩ hfalse
                · exact hv x
              | inr w' =>
                have haS : a ∈ S := mem_filter.2 ⟨mem_univ a, by simp [h]⟩
                have : 0 < #S := Finset.card_pos.2 ⟨a, haS⟩
                omega
            · let eS : Fin #S ≃ {a : Fin ar // a ∈ S} :=
                (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
              let getW (idx : Fin #S) : Wire n g' :=
                match h : val (wires (eS idx).1) with
                | .inr w' => w'
                | .inl _ => Wire.input ⟨0, hn⟩
              have hgetW : ∀ idx : Fin #S, val (wires (eS idx).1) = .inr (getW idx) := by
                intro idx
                have hmem : (val (wires (eS idx).1)).isRight = true := (mem_filter.1 (eS idx).2).2
                dsimp only [getW]
                cases h : val (wires (eS idx).1) <;> simp_all
              let nl : Line Unbounded.extSignature n g' := ⟨.ac (.and #S), getW⟩
              refine honeGate_ok nl ?_ fun x => ?_
              · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
                  Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
                  Line.depthWith_eq_sup, Line.depthWith_eq_sup]
                refine Nat.add_le_add_right (Finset.sup_le fun idx _ => ?_) 1
                have hv := hval (wires (eS idx).1)
                rw [hgetW idx] at hv
                exact hv.1.trans (Finset.le_sup
                  (f := fun a' => q.wireDepthsWith extGateCost (wires a')) (mem_univ (eS idx).1))
              · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
                  Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
                simp only [nl, interp, Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
                rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
                constructor
                · intro hall a
                  have hv := hval (wires a)
                  cases h : val (wires a) with
                  | inl b =>
                    rw [h] at hv
                    cases b
                    · exact absurd ⟨a, h⟩ hfalse
                    · exact hv x
                  | inr w' =>
                    have haS : a ∈ S := mem_filter.2 ⟨mem_univ a, by simp [h]⟩
                    have h1 := hall (eS.symm ⟨a, haS⟩)
                    have hg := hgetW (eS.symm ⟨a, haS⟩)
                    simp only [Equiv.apply_symm_apply] at hg
                    rw [h] at hg; cases hg
                    rw [h] at hv
                    exact (hv.2 x).symm.trans h1
                · intro hall idx
                  have hv := hval (wires (eS idx).1)
                  rw [hgetW idx] at hv
                  exact (hv.2 x).trans (hall (eS idx).1)
      | or ar =>
        cases line with
        | mk op wires =>
          simp only at hop hline_dep_ge ⊢; subst hop
          by_cases htrue : ∃ a : Fin ar, val (wires a) = .inl true
          · obtain ⟨a0, ha0⟩ := htrue
            have hv0 := hval (wires a0); rw [ha0] at hv0
            refine hnoGate_ok (.inl true) fun x => ?_
            rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
            simp only [interp, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
              decide_eq_true_eq]
            exact ⟨a0, hv0 x⟩
          · let S : Finset (Fin ar) := Finset.univ.filter fun a => (val (wires a)).isRight
            by_cases hS : #S = 0
            · refine hnoGate_ok (.inl false) fun x => ?_
              rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
              simp only [interp, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
                decide_eq_false_iff_not, not_exists]
              intro a
              have hv := hval (wires a)
              cases h : val (wires a) with
              | inl b =>
                rw [h] at hv
                cases b
                · change q.trace interp (padBitString x c) (wires a) ≠ true
                  rw [hv x]; decide
                · exact absurd ⟨a, h⟩ htrue
              | inr w' =>
                have haS : a ∈ S := mem_filter.2 ⟨mem_univ a, by simp [h]⟩
                have : 0 < #S := Finset.card_pos.2 ⟨a, haS⟩
                omega
            · let eS : Fin #S ≃ {a : Fin ar // a ∈ S} :=
                (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
              let getW (idx : Fin #S) : Wire n g' :=
                match h : val (wires (eS idx).1) with
                | .inr w' => w'
                | .inl _ => Wire.input ⟨0, hn⟩
              have hgetW : ∀ idx : Fin #S, val (wires (eS idx).1) = .inr (getW idx) := by
                intro idx
                have hmem : (val (wires (eS idx).1)).isRight = true := (mem_filter.1 (eS idx).2).2
                dsimp only [getW]
                cases h : val (wires (eS idx).1) <;> simp_all
              let nl : Line Unbounded.extSignature n g' := ⟨.ac (.or #S), getW⟩
              refine honeGate_ok nl ?_ fun x => ?_
              · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
                  Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
                  Line.depthWith_eq_sup, Line.depthWith_eq_sup]
                refine Nat.add_le_add_right (Finset.sup_le fun idx _ => ?_) 1
                have hv := hval (wires (eS idx).1)
                rw [hgetW idx] at hv
                exact hv.1.trans (Finset.le_sup
                  (f := fun a' => q.wireDepthsWith extGateCost (wires a')) (mem_univ (eS idx).1))
              · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
                  Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
                simp only [nl, interp, Unbounded.extInterpretation_ac, Unbounded.interpretation_or]
                rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
                constructor
                · rintro ⟨idx, hidx⟩
                  have hv := hval (wires (eS idx).1)
                  rw [hgetW idx] at hv
                  exact ⟨(eS idx).1, (hv.2 x).symm.trans hidx⟩
                · rintro ⟨a, ha⟩
                  have hv := hval (wires a)
                  cases h : val (wires a) with
                  | inl b =>
                    rw [h] at hv
                    cases b
                    · have ha' : q.trace interp (padBitString x c) (wires a) = true := ha
                      rw [hv x] at ha'; cases ha'
                    · exact absurd ⟨a, h⟩ htrue
                  | inr w' =>
                    have haS : a ∈ S := mem_filter.2 ⟨mem_univ a, by simp [h]⟩
                    refine ⟨eS.symm ⟨a, haS⟩, ?_⟩
                    have hg := hgetW (eS.symm ⟨a, haS⟩)
                    simp only [Equiv.apply_symm_apply] at hg
                    rw [h] at hg; cases hg
                    rw [h] at hv
                    exact (hv.2 x).trans ha
    | gate ar =>
      cases line with
      | mk op wires =>
        simp only at hop hline_dep_ge ⊢; subst hop
        let S : Finset (Fin ar) := Finset.univ.filter fun a => (val (wires a)).isRight
        let T : Finset (Fin ar) := Finset.univ.filter fun a => val (wires a) = .inl true
        let eS : Fin #S ≃ {a : Fin ar // a ∈ S} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        let getW (idx : Fin #S) : Wire n g' :=
          match h : val (wires (eS idx).1) with
          | .inr w' => w'
          | .inl _ => Wire.input ⟨0, hn⟩
        have hgetW : ∀ idx : Fin #S, val (wires (eS idx).1) = .inr (getW idx) := by
          intro idx
          have hmem : (val (wires (eS idx).1)).isRight = true := (mem_filter.1 (eS idx).2).2
          dsimp only [getW]
          cases h : val (wires (eS idx).1) <;> simp_all
        let idxType := Fin #S ⊕ (Fin #T × Bool)
        let ar' := Fintype.card idxType
        let eAll : Fin ar' ≃ idxType := (Fintype.equivFinOfCardEq rfl).symm
        let newWires : Fin ar' → Wire n g' := fun k =>
          match eAll k with
          | .inl idx => getW idx
          | .inr (_, false) => Wire.input ⟨0, hn⟩
          | .inr (_, true) => Wire.gate not0
        let nl : Line Unbounded.extSignature n g' := ⟨.gate ar', newWires⟩
        refine honeGate_ok nl ?_ fun x => ?_
        · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
            Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
            Line.depthWith_eq_sup, Line.depthWith_eq_sup]
          refine Nat.add_le_add_right (Finset.sup_le fun k _ => ?_) 1
          dsimp only [nl, newWires]
          rcases eAll k with idx | ⟨_, false | true⟩
          · have hv := hval (wires (eS idx).1)
            rw [hgetW idx] at hv
            exact hv.1.trans (Finset.le_sup
              (f := fun a' => q.wireDepthsWith extGateCost (wires a')) (mem_univ (eS idx).1))
          · simp [Program.wireDepthsWith_input]
          · rw [hnot_dep]; exact Nat.zero_le _
        · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
            Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
          change modGate m ar' (fun k => P'.trace interp x (newWires k)) =
            modGate m ar (fun a => q.trace interp (padBitString x c) (wires a))
          simp only [modGate]
          congr 2
          -- Compare the cardinalities of `true` inputs!
          rw [Finset.card_filter, Finset.card_filter]
          have hsum_new : (∑ k : Fin ar', if P'.trace interp x (newWires k) = true then 1 else 0) =
              (∑ idx : Fin #S, if P'.trace interp x (getW idx) = true then 1 else 0) + #T := by
            have h1 : (∑ k : Fin ar', if P'.trace interp x (newWires k) = true then 1 else 0) =
                ∑ u : idxType, match u with
                  | .inl idx => if P'.trace interp x (getW idx) = true then 1 else 0
                  | .inr (_, false) => if P'.trace interp x (.input ⟨0, hn⟩) = true then 1 else 0
                  | .inr (_, true) => if P'.trace interp x (.gate not0) = true then 1 else 0 := by
              refine Fintype.sum_equiv eAll _ _ fun k => ?_
              dsimp only [newWires]
              have hmatch : ∀ u : idxType,
                  (if P'.trace interp x (match u with
                      | .inl idx => getW idx
                      | .inr (_, false) => Wire.input ⟨0, hn⟩
                      | .inr (_, true) => Wire.gate not0) = true then 1 else 0) =
                    match u with
                    | .inl idx => if P'.trace interp x (getW idx) = true then 1 else 0
                    | .inr (_, false) => if P'.trace interp x (.input ⟨0, hn⟩) = true then 1 else 0
                    | .inr (_, true) => if P'.trace interp x (.gate not0) = true then 1 else 0 := by
                rintro (idx | ⟨_, false | true⟩) <;> rfl
              exact hmatch (eAll k)
            rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type]
            congr 1
            have hpair : ∀ t0 : Fin #T,
                (∑ b : Bool, match (Sum.inr (t0, b) : idxType) with
                  | .inl idx => if P'.trace interp x (getW idx) = true then 1 else 0
                  | .inr (_, false) => if P'.trace interp x (.input ⟨0, hn⟩) = true then 1 else 0
                  | .inr (_, true) => if P'.trace interp x (.gate not0) = true then 1 else 0) = 1 :=
              fun _ => by
                rw [Fintype.sum_bool]
                dsimp only
                rw [Program.trace_input, hnot_tr x]
                cases x ⟨0, hn⟩ <;> rfl
            calc (∑ t0 : Fin #T, ∑ b : Bool, _)
                = ∑ _t0 : Fin #T, (1 : ℕ) := Finset.sum_congr rfl fun t0 _ => hpair t0
              _ = #T := by simp
          rw [hsum_new]
          -- Rewrite the RHS sum by splitting `Fin ar` into `S`, `T`, and `val = .inl false`.
          have hS_sum : (∑ idx : Fin #S, if P'.trace interp x (getW idx) = true then 1 else 0) =
              ∑ a ∈ S, if q.trace interp (padBitString x c) (wires a) = true then 1 else 0 := by
            rw [← Finset.sum_attach S]
            refine Fintype.sum_equiv eS _ _ fun idx => ?_
            have hv := hval (wires (eS idx).1)
            rw [hgetW idx] at hv
            rw [hv.2 x]
          have hT_sum : #T = ∑ a ∈ T,
              if q.trace interp (padBitString x c) (wires a) = true then 1 else 0 := by
            symm
            calc ∑ a ∈ T, (if q.trace interp (padBitString x c) (wires a) = true then 1 else 0)
                = ∑ _a ∈ T, (1 : ℕ) := Finset.sum_congr rfl fun a ha => by
                    have hv := hval (wires a)
                    rw [(mem_filter.1 ha).2] at hv
                    dsimp only at hv
                    rw [hv x]; rfl
              _ = #T := by simp
          rw [hS_sum, hT_sum]
          have hdisj : Disjoint S T := by
            rw [Finset.disjoint_filter]
            intro a _ h1 h2; rw [h2] at h1; simp at h1
          rw [← Finset.sum_union hdisj]
          congr 1
          refine Finset.sum_subset (subset_univ _) fun a _ ha => ?_
          have hv := hval (wires a)
          cases h : val (wires a) with
          | inl b =>
            cases b
            · rw [h] at hv; dsimp only at hv; rw [hv x]; rfl
            · exact absurd (mem_union_right S (mem_filter.2 ⟨mem_univ a, h⟩)) ha
          | inr w' =>
            exact absurd (mem_union_left T (mem_filter.2 ⟨mem_univ a, by simp [h]⟩)) ha

/-- Restrict an `AND`-rooted `AC⁰[m]` circuit on `n + k` inputs (`n ≥ 1`, depth `≤ D` with `1 ≤ D`)
by fixing its last `k` inputs to `c : Fin k → Bool`, preserving the `AND` root and exact depth
`≤ D` with size at most `gBase + 2`. -/
public theorem restrictExtCircuit_andRoot {n k m gBase D : ℕ} (hn : 1 ≤ n) (hD1 : 1 ≤ D)
    (c : Fin k → Bool)
    (base : Program Unbounded.extSignature (n + k) gBase)
    (andLine : Line Unbounded.extSignature (n + k) gBase)
    (hand : ∃ ar, andLine.op = .ac (.and ar))
    (hdep : (Program.gate base andLine).wireDepthsWith extGateCost (.gate (Fin.last gBase)) ≤ D) :
    ∃ (gBase' : ℕ) (base' : Program Unbounded.extSignature n gBase')
      (andLine' : Line Unbounded.extSignature n gBase'),
      (∃ ar', andLine'.op = .ac (.and ar')) ∧
      gBase' + 1 ≤ gBase + 2 ∧
      (Program.gate base' andLine').wireDepthsWith extGateCost (.gate (Fin.last gBase')) ≤ D ∧
      ∀ x : BitString n,
        (Program.gate base' andLine').trace (Unbounded.extInterpretation (modGate m)) x
          (.gate (Fin.last gBase')) =
        (Program.gate base andLine).trace (Unbounded.extInterpretation (modGate m))
          (padBitString x c) (.gate (Fin.last gBase)) := by
  let interp := Unbounded.extInterpretation (modGate m)
  obtain ⟨g', P', not0, val, hg', hnot_tr, hnot_dep, hval⟩ :=
    exists_restrictExtProgram (m := m) hn c base
  obtain ⟨ar, har⟩ := hand
  cases andLine with
  | mk op wires =>
    simp only at har hdep ⊢; subst har
    by_cases hfalse : ∃ a : Fin ar, val (wires a) = .inl false
    · obtain ⟨a0, ha0⟩ := hfalse
      have hv0 := hval (wires a0); rw [ha0] at hv0
      let nl : Line Unbounded.extSignature n g' :=
        ⟨.ac (.and 2), fun b => if b.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate not0⟩
      refine ⟨g', P', nl, ⟨2, rfl⟩, by omega, ?_, fun x => ?_⟩
      · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        refine (line_depthWith_le _ _ 0 fun b => ?_).trans (by simp [nl]; omega)
        dsimp only [nl]
        split_ifs
        · simp [Program.wireDepthsWith_input]
        · exact hnot_dep.le
      · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
          Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
        simp only [nl, Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
        change decide (∀ b : Fin 2, P'.trace interp x
            (if b.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate not0) = true) =
          decide (∀ a : Fin ar, base.trace interp (padBitString x c) (wires a) = true)
        have hrhs : decide (∀ a : Fin ar, base.trace interp (padBitString x c) (wires a) = true) =
            false := by
          simp only [decide_eq_false_iff_not, not_forall]
          exact ⟨a0, by rw [hv0 x]; decide⟩
        have hlhs : decide (∀ b : Fin 2, P'.trace interp x
            (if b.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate not0) = true) = false := by
          simp only [decide_eq_false_iff_not, not_forall]
          by_cases hx0 : x ⟨0, hn⟩ = true
          · refine ⟨⟨1, by decide⟩, ?_⟩
            have h1 : (⟨1, by decide⟩ : Fin 2).val ≠ 0 := by decide
            simp only [h1, ↓reduceIte]
            rw [hnot_tr x, hx0]; decide
          · refine ⟨⟨0, by decide⟩, ?_⟩
            simp [hx0]
        rw [hlhs, hrhs]
    · let S : Finset (Fin ar) := Finset.univ.filter fun a => (val (wires a)).isRight
      let eS : Fin #S ≃ {a : Fin ar // a ∈ S} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let getW (idx : Fin #S) : Wire n g' :=
        match h : val (wires (eS idx).1) with
        | .inr w' => w'
        | .inl _ => Wire.input ⟨0, hn⟩
      have hgetW : ∀ idx : Fin #S, val (wires (eS idx).1) = .inr (getW idx) := by
        intro idx
        have hmem : (val (wires (eS idx).1)).isRight = true := (mem_filter.1 (eS idx).2).2
        dsimp only [getW]
        cases h : val (wires (eS idx).1) <;> simp_all
      let nl : Line Unbounded.extSignature n g' := ⟨.ac (.and #S), getW⟩
      refine ⟨g', P', nl, ⟨#S, rfl⟩, by omega, ?_, fun x => ?_⟩
      · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
          Line.depthWith_eq_sup] at hdep
        have hcost : extGateCost (.ac (.and ar)) = 1 := rfl
        rw [hcost] at hdep
        dsimp only at hdep
        refine (line_depthWith_le _ _ (D - 1) fun idx => ?_).trans
          (by simp [nl]; omega)
        dsimp only [nl]
        have hv := hval (wires (eS idx).1)
        rw [hgetW idx] at hv
        have hle := Finset.le_sup
          (f := fun a => base.wireDepthsWith extGateCost (wires a)) (mem_univ (eS idx).1)
        exact (hv.1.trans hle).trans (Nat.le_sub_of_add_le hdep)
      · rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
          Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
        simp only [nl, Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        constructor
        · intro hall a
          have hv := hval (wires a)
          cases h : val (wires a) with
          | inl b =>
            rw [h] at hv
            cases b
            · exact absurd ⟨a, h⟩ hfalse
            · exact hv x
          | inr w' =>
            have haS : a ∈ S := mem_filter.2 ⟨mem_univ a, by simp [h]⟩
            have h1 := hall (eS.symm ⟨a, haS⟩)
            have hg := hgetW (eS.symm ⟨a, haS⟩)
            simp only [Equiv.apply_symm_apply] at hg
            rw [h] at hg; cases hg
            rw [h] at hv
            exact (hv.2 x).symm.trans h1
        · intro hall idx
          have hv := hval (wires (eS idx).1)
          rw [hgetW idx] at hv
          exact (hv.2 x).trans (hall (eS idx).1)

/-- Restrict any `AC⁰[m]` circuit `C` on `n + k` inputs (`n ≥ 1`, depth `≤ D`) by fixing its last
`k` inputs to `c : Fin k → Bool` and wrapping the output in an `AND` gate (depth `≤ D + 1`, size
`≤ C.size + 2`). -/
public theorem restrictExtCircuit_wrapAnd {n k m D : ℕ} (hn : 1 ≤ n) (c : Fin k → Bool)
    (C : Circuit Unbounded.extSignature (n + k) 1) (hdep : C.depthWith extGateCost ≤ D) :
    ∃ (gBase' : ℕ) (base' : Program Unbounded.extSignature n gBase')
      (andLine' : Line Unbounded.extSignature n gBase'),
      (∃ ar', andLine'.op = .ac (.and ar')) ∧
      gBase' + 1 ≤ C.size + 2 ∧
      (Program.gate base' andLine').wireDepthsWith extGateCost (.gate (Fin.last gBase')) ≤ D + 1 ∧
      ∀ x : BitString n,
        (Program.gate base' andLine').trace (Unbounded.extInterpretation (modGate m)) x
          (.gate (Fin.last gBase')) =
        C.eval (Unbounded.extInterpretation (modGate m)) (padBitString x c) 0 := by
  let andLine : Line Unbounded.extSignature (n + k) C.size := ⟨.ac (.and 1), fun _ => C.outputs 0⟩
  have hdep1 : (Program.gate C.program andLine).wireDepthsWith extGateCost
      (.gate (Fin.last C.size)) ≤ D + 1 := by
    rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
    refine (line_depthWith_le _ _ D fun _ => ?_).trans (by simp [andLine])
    exact (C.wireDepthsWith_outputs_le_depthWith extGateCost 0).trans hdep
  obtain ⟨gB', b', rl', hand', hsz', hdep', hev'⟩ :=
    restrictExtCircuit_andRoot (m := m) hn (by omega : 1 ≤ D + 1) c C.program andLine ⟨1, rfl⟩ hdep1
  refine ⟨gB', b', rl', hand', hsz', hdep', fun x => ?_⟩
  rw [hev' x, Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval]
  simp only [andLine, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
    circuit_eval_apply]
  change decide (∀ _ : Fin 1, C.program.trace (Unbounded.extInterpretation (modGate m))
      (padBitString x c) (C.outputs 0) = true) = _
  simp

end Papers.lipics_itcs_2022_38
