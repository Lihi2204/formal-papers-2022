/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Doyen, Marie van den Bogaard,
   "Bounds for Synchronizing Markov Decision Processes", arXiv:2204.12814,
   https://arxiv.org/abs/2204.12814. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12814.ComplexityMEC
public import CslibFrontier.Computability.Complexity.Classes.LogSpace

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen

/-!
# P-Completeness of Boundedly Weakly Synchronizing on General MDPs

This module proves that on general Markov decision processes (`encMDP`), the boundedly weakly
synchronizing problem `BoundWeaklySync` is **`P`-complete** under logarithmic-space many-one
reductions, and therefore lies in `NL` if and only if `P = NL` (refining the `NL`-completeness
entry for general MDPs in Table 2 / Theorem 4 of Doyen and van den Bogaard, `arXiv:2204.12814`;
the Markov-chain restriction `BoundWeaklySyncMC` is `NL`-complete, proved in `ComplexityNL.lean`).

## Main results

* `boundWeaklySync_logSpaceHard_P`: `BoundWeaklySync` is `P`-hard under logarithmic-space
  reductions, via a direct 5-phase `QueryMachine` reduction from the dual-rail tableau circuit
  of any polynomial-time decider to a 2-action MDP gadget.
* `boundWeaklySync_logSpaceComplete_P`: `LogSpaceComplete @P encMDP BoundWeaklySync`.
* `boundWeaklySync_mem_NL_iff_P_eq_NL`: `BoundWeaklySync ∈ NL encMDP ↔ ∀ enc, P enc = NL enc`.
-/

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Monotone
open Cslib.Complexity.CircuitValue Cslib.Complexity.MonotoneCircuitValue
open Turing Turing.MultiTapeTM

public section

namespace Papers.arxiv_2204_12814

section LogSpacePHardness

section TableauDims

/-- Number of states of the dual-rail tableau MDP for inputs of length `n`:
`2 * n + 1` input wires, `2 * G` gate wires, and `1` absorbing sink. -/
private def tabNumStates (k : ℕ) (State : Type) [Fintype State] (C d n : ℕ) : ℕ :=
  2 * n + 2 * Tableau.numGates k State (timeBound C d n) + 2

/-- Index of the absorbing sink state (`= tabNumStates - 1`). -/
private def tabSink (k : ℕ) (State : Type) [Fintype State] (C d n : ℕ) : ℕ :=
  2 * n + 2 * Tableau.numGates k State (timeBound C d n) + 1

/-- Positive output rail wire index of the dual-rail tableau circuit. -/
private noncomputable def tabOutWire (k : ℕ) (State : Type) [Fintype State] (C d n : ℕ) : ℕ :=
  Monotone.railWire true (Tableau.outWire k State n (timeBound C d n))

private theorem tabOutWire_lt_sink (k : ℕ) (State : Type) [Fintype State] (C d n : ℕ) :
    tabOutWire k State C d n < tabSink k State C d n := by
  have h := Tableau.outWire_lt (k := k) (State := State) n (timeBound C d n)
  simp only [tabOutWire, tabSink, Monotone.railWire, ↓reduceIte]
  omega

/-- Total clock steps of `tabQueryMachine tm C d` on an input `w`. -/
private def tabQueryTime (k : ℕ) (State : Type) [Fintype State] (C d : ℕ) (w : List Bool) : ℕ :=
  let N := tabNumStates k State C d w.length
  (w.length + 1) + (N + 1) + (N + 1) + (N + 1) + (2 * N * N + 1)

end TableauDims

section TableauGadget

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  (tm : MultiTapeTM k Bool State) (C d : ℕ)

/-- Single transition bit `transBits u a v 0` of the dual-rail tableau MDP given only
`(n, u, a, v)` and the single input bit `inBit = w[(u - 1) / 2]?`. -/
private noncomputable def tabTransBit (n u a v : ℕ) (inBit : Bool) : Bool :=
  let sink := tabSink k State C d n
  let outW := tabOutWire k State C d n
  if u = sink then decide (v = sink)
  else if u = 0 then decide (v = outW)
  else if u < 2 * n + 1 then
    let val := if u % 2 = 1 then inBit else !inBit
    decide (v = if val then outW else sink)
  else
    let idx := u - (2 * n + 1)
    let j := idx / 2
    let b := decide (idx % 2 = 0)
    let g := Tableau.gateCode tm n (timeBound C d n) j
    let x := g.2.getD 0 0
    let y := g.2.getD 1 0
    match g.1 with
    | .const c => decide (v = if (if b then c else !c) then outW else sink)
    | .not => decide (v = Monotone.railWire (!b) x)
    | .and =>
      if b then decide (v = Monotone.railWire true x ∨ v = Monotone.railWire true y)
      else decide (v = if a = 0 then Monotone.railWire false x else Monotone.railWire false y)
    | .or =>
      if b then decide (v = if a = 0 then Monotone.railWire true x else Monotone.railWire true y)
      else decide (v = Monotone.railWire false x ∨ v = Monotone.railWire false y)

private theorem tabTransBit_has_succ (n u a : ℕ) (hu : u < tabNumStates k State C d n)
    (inBit : Bool) :
    ∃ v : Fin (tabNumStates k State C d n), tabTransBit tm C d n u a v.1 inBit = true := by
  have hsink_lt : tabSink k State C d n < tabNumStates k State C d n := by
    simp only [tabSink, tabNumStates]; omega
  have hout_lt : tabOutWire k State C d n < tabNumStates k State C d n :=
    (tabOutWire_lt_sink k State C d n).trans hsink_lt
  by_cases h1 : u = tabSink k State C d n
  · exact ⟨⟨tabSink k State C d n, hsink_lt⟩, by simp [tabTransBit, h1]⟩
  · by_cases h2 : u = 0
    · have h0 : (0 : ℕ) ≠ tabSink k State C d n := by simp [tabSink]
      exact ⟨⟨tabOutWire k State C d n, hout_lt⟩, by simp [tabTransBit, h2, h0]⟩
    · by_cases h3 : u < 2 * n + 1
      · let val := if u % 2 = 1 then inBit else !inBit
        refine ⟨⟨if val then tabOutWire k State C d n else tabSink k State C d n, ?_⟩, ?_⟩
        · split_ifs <;> assumption
        · simp [tabTransBit, h1, h2, h3, val]
      · let idx := u - (2 * n + 1)
        let j := idx / 2
        have hj : j < Tableau.numGates k State (timeBound C d n) := by
          simp only [tabNumStates, tabSink] at hu h1; dsimp [j, idx]; omega
        have hwf := Tableau.gateCode_wf tm (n := n) hj
        let g := Tableau.gateCode tm n (timeBound C d n) j
        have hrail_lt : ∀ (c : Bool) (z : ℕ), z < n + j →
            Monotone.railWire c z < tabNumStates k State C d n := by
          intro c z hz
          simp only [Monotone.railWire, tabNumStates]
          cases c <;> simp <;> omega
        rcases hg : g.1 with c | _ | _ | _
        · refine ⟨⟨if (if decide (idx % 2 = 0) then c else !c) then tabOutWire k State C d n
            else tabSink k State C d n, ?_⟩, ?_⟩
          · split_ifs <;> assumption
          · simp [tabTransBit, h1, h2, h3, idx, j, g, hg]
        · have hlen : g.2.length = 1 := by rw [hwf.1, hg]
          have hx : g.2.getD 0 0 < n + j := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact hwf.2 _ (List.getElem_mem _)
          exact ⟨⟨Monotone.railWire (!decide (idx % 2 = 0)) (g.2.getD 0 0),
            hrail_lt _ _ hx⟩, by simp [tabTransBit, h1, h2, h3, idx, j, g, hg]⟩
        · have hlen : g.2.length = 2 := by rw [hwf.1, hg]
          have hx : g.2.getD 0 0 < n + j := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact hwf.2 _ (List.getElem_mem _)
          have hy : g.2.getD 1 0 < n + j := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact hwf.2 _ (List.getElem_mem _)
          by_cases hb : decide (idx % 2 = 0) = true
          · exact ⟨⟨Monotone.railWire true (g.2.getD 0 0), hrail_lt _ _ hx⟩,
              by simp [tabTransBit, h1, h2, h3, idx, j, g, hg, hb]⟩
          · refine ⟨⟨if a = 0 then Monotone.railWire false (g.2.getD 0 0)
              else Monotone.railWire false (g.2.getD 1 0), ?_⟩, ?_⟩
            · split_ifs
              · exact hrail_lt _ _ hx
              · exact hrail_lt _ _ hy
            · simp [tabTransBit, h1, h2, h3, idx, j, g, hg, hb]
        · have hlen : g.2.length = 2 := by rw [hwf.1, hg]
          have hx : g.2.getD 0 0 < n + j := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact hwf.2 _ (List.getElem_mem _)
          have hy : g.2.getD 1 0 < n + j := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact hwf.2 _ (List.getElem_mem _)
          by_cases hb : decide (idx % 2 = 0) = true
          · refine ⟨⟨if a = 0 then Monotone.railWire true (g.2.getD 0 0)
              else Monotone.railWire true (g.2.getD 1 0), ?_⟩, ?_⟩
            · split_ifs
              · exact hrail_lt _ _ hx
              · exact hrail_lt _ _ hy
            · simp [tabTransBit, h1, h2, h3, idx, j, g, hg, hb]
          · exact ⟨⟨Monotone.railWire false (g.2.getD 0 0), hrail_lt _ _ hx⟩,
              by simp [tabTransBit, h1, h2, h3, idx, j, g, hg, hb]⟩

/-- The 2-action MDP gadget for the dual-rail tableau circuit of `tm` on input `w`. -/
private noncomputable def dualTableauMDP (w : List Bool) : MDPInstance where
  n := tabNumStates k State C d w.length
  m := 2
  bitWidth := 1
  hn := by simp [tabNumStates]
  hm := Nat.two_pos
  hb := Nat.one_pos
  target q := decide (q.1 = tabOutWire k State C d w.length)
  initBits q _ := decide (q.1 = tabOutWire k State C d w.length)
  transBits u a v _ := tabTransBit tm C d w.length u.1 a.1 v.1 (w.getD ((u.1 - 1) / 2) false)
  hinit := ⟨⟨tabOutWire k State C d w.length,
    (tabOutWire_lt_sink k State C d w.length).trans (by simp [tabSink, tabNumStates])⟩, 0, by simp⟩
  htrans u a :=
    let ⟨v, hv⟩ := tabTransBit_has_succ tm C d w.length u.1 a.1 u.isLt
      (w.getD ((u.1 - 1) / 2) false)
    ⟨v, 0, hv⟩

private theorem getD_append_left_lt {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d₀ : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d₀ = l₁.getD i d₀ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_evalCode_of_lt {σ : Signature} {U : Type*} (I : Interpretation σ U)
    (d₀ : U) (xs : List U) (gs : List (σ.Op × List ℕ)) {u : ℕ} (hu : u < xs.length) :
    (evalCode I d₀ xs gs).getD u d₀ = xs.getD u d₀ := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [evalCode_append_singleton, getD_append_left_lt _ _ _ _
      (by rw [length_evalCode]; omega), ih]

private theorem getD_evalCode_gate {σ : Signature} {U : Type*} (I : Interpretation σ U)
    (d₀ : U) (xs : List U) (gs : List (σ.Op × List ℕ))
    (hwf : Program.IsCodeFrom σ xs.length 0 gs) {idx : ℕ} (hidx : idx < gs.length) :
    let vals := evalCode I d₀ xs gs
    vals.getD (xs.length + idx) d₀ =
      I gs[idx].1 fun a => gs[idx].2[a.1]?.elim d₀ (vals.getD · d₀) := by
  induction gs using List.reverseRecOn generalizing idx with
  | nil => simp at hidx
  | append_singleton gs g ih =>
    rw [Program.isCodeFrom_append] at hwf
    obtain ⟨hgs, ⟨_, hlt⟩, -⟩ := hwf
    dsimp only
    rw [evalCode_append_singleton]
    have hlen_eval : (evalCode I d₀ xs gs).length = xs.length + gs.length :=
      length_evalCode _ _ _ _
    by_cases hlast : idx = gs.length
    · subst hlast
      have hge : (gs ++ [g])[gs.length]'(by simp) = g := by simp
      rw [hge, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_eval,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      congr 1; funext a
      rcases ha : g.2[a.1]? with _ | w
      · rfl
      · simp only [Option.elim]
        have hw : w < xs.length + gs.length := by
          have := hlt w (List.mem_of_getElem? ha); omega
        rw [getD_append_left_lt _ _ _ _ (by omega)]
    · have hidx' : idx < gs.length := by simp at hidx; omega
      have hge : (gs ++ [g])[idx]'hidx = gs[idx]'hidx' := List.getElem_append_left hidx'
      rw [hge, getD_append_left_lt _ _ _ _ (by omega), ih hgs hidx']
      congr 1; funext a
      rcases ha : gs[idx].2[a.1]? with _ | w
      · rfl
      · simp only [Option.elim]
        have hw : w < xs.length + gs.length := by
          have hw' := (hgs.getElem idx hidx').2 w (List.mem_of_getElem? ha); omega
        rw [getD_append_left_lt _ _ _ _ (by omega)]

/-- Gate `2 * j + r` (`r < 2`) of `Monotone.dualCode gs` equals `(Monotone.dualGates gs[j])[r]`. -/
private theorem getElem_dualCode (gs : List (Boolean.Op × List ℕ)) {idx : ℕ}
    (hidx : idx < (Monotone.dualCode gs).length) :
    have hj : idx / 2 < gs.length := by rw [Monotone.length_dualCode] at hidx; omega
    (Monotone.dualCode gs)[idx] =
      (Monotone.dualGates gs[idx / 2])[idx % 2]'(by rw [Monotone.length_dualGates]; omega) := by
  induction gs generalizing idx with
  | nil => simp at hidx
  | cons g gs ih =>
    intro hj
    have h2 : (Monotone.dualGates g).length = 2 := Monotone.length_dualGates g
    rcases idx with _ | _ | idx'
    · simp [Monotone.dualCode, List.getElem_append_left, h2]
    · simp [Monotone.dualCode, List.getElem_append_left, h2]
    · have hsub : idx' + 1 + 1 - 2 = idx' := by omega
      have hdiv : (idx' + 1 + 1) / 2 = idx' / 2 + 1 := by omega
      have hmod : (idx' + 1 + 1) % 2 = idx' % 2 := by omega
      have hlt' : idx' < (Monotone.dualCode gs).length := by
        simp [Monotone.length_dualCode] at hidx ⊢; omega
      have h1 : (Monotone.dualCode (g :: gs))[idx' + 1 + 1]'hidx =
          (Monotone.dualCode gs)[idx']'hlt' := by
        simp only [Monotone.dualCode, List.flatMap_cons]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [h1, ih hlt']
      simp only [hdiv, hmod, List.getElem_cons_succ]

private theorem eval_dualGates_cases (V : List Bool) (args : List ℕ) :
    let eval (g : Boolean.Op × List ℕ) (r : ℕ) (hr : r < 2) : Bool :=
      let d := (Monotone.dualGates g)[r]'(by rcases g with ⟨op, _⟩; cases op <;> exact hr)
      Monotone.interpretation d.1 fun a => d.2[a.1]?.elim false fun x => V.getD x false
    (∀ c, eval (.const c, args) 0 (by omega) = c ∧ eval (.const c, args) 1 (by omega) = !c) ∧
    (eval (.not, args) 0 (by omega) = V.getD (Monotone.railWire false (args.getD 0 0)) false ∧
      eval (.not, args) 1 (by omega) = V.getD (Monotone.railWire true (args.getD 0 0)) false) ∧
    (eval (.and, args) 0 (by omega) = (V.getD (Monotone.railWire true (args.getD 0 0)) false &&
        V.getD (Monotone.railWire true (args.getD 1 0)) false) ∧
      eval (.and, args) 1 (by omega) = (V.getD (Monotone.railWire false (args.getD 0 0)) false ||
        V.getD (Monotone.railWire false (args.getD 1 0)) false)) ∧
    (eval (.or, args) 0 (by omega) = (V.getD (Monotone.railWire true (args.getD 0 0)) false ||
        V.getD (Monotone.railWire true (args.getD 1 0)) false) ∧
      eval (.or, args) 1 (by omega) = (V.getD (Monotone.railWire false (args.getD 0 0)) false &&
        V.getD (Monotone.railWire false (args.getD 1 0)) false)) :=
  ⟨fun _ => ⟨rfl, rfl⟩, ⟨Bool.or_self _, Bool.or_self _⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Evaluation law for every dual-rail gate wire `u ∈ [2 * w.length + 1, sink)`. -/
private theorem dualTableau_eval_gate (w : List Bool) {u : ℕ}
    (hge : 2 * w.length + 1 ≤ u) (hlt : u < tabSink k State C d w.length) :
    let n := w.length
    let T := timeBound C d n
    let dgs := Monotone.dualCode (Tableau.gates tm n T)
    let vals := evalCode Monotone.interpretation false (Monotone.railBits w) dgs
    let idx := u - (2 * n + 1)
    let j := idx / 2
    let b := decide (idx % 2 = 0)
    let g := Tableau.gateCode tm n T j
    let x := g.2.getD 0 0
    let y := g.2.getD 1 0
    match g.1 with
    | .const c => vals.getD u false = (if b then c else !c)
    | .not =>
      Monotone.railWire (!b) x < u ∧
      vals.getD u false = vals.getD (Monotone.railWire (!b) x) false
    | .and =>
      Monotone.railWire b x < u ∧ Monotone.railWire b y < u ∧
      vals.getD u false =
        if b then vals.getD (Monotone.railWire true x) false &&
            vals.getD (Monotone.railWire true y) false
        else vals.getD (Monotone.railWire false x) false ||
            vals.getD (Monotone.railWire false y) false
    | .or =>
      Monotone.railWire b x < u ∧ Monotone.railWire b y < u ∧
      vals.getD u false =
        if b then vals.getD (Monotone.railWire true x) false ||
            vals.getD (Monotone.railWire true y) false
        else vals.getD (Monotone.railWire false x) false &&
            vals.getD (Monotone.railWire false y) false := by
  let n := w.length
  let T := timeBound C d n
  let gs := Tableau.gates tm n T
  let dgs := Monotone.dualCode gs
  let vals := evalCode Monotone.interpretation false (Monotone.railBits w) dgs
  let idx := u - (2 * n + 1)
  have hwf_dgs : Program.IsCodeFrom Monotone.signature (2 * n + 1) 0 dgs := by
    simpa [dgs] using Monotone.isCodeFrom_dualCode (Tableau.isCodeFrom_gates tm n T)
  have hidx : idx < dgs.length := by
    simp only [dgs, gs, Monotone.length_dualCode, Tableau.gates, List.length_map,
      List.length_range, tabSink, T, n] at hlt ⊢
    dsimp [idx, n]; omega
  have hj : idx / 2 < Tableau.numGates k State T := by
    simp only [dgs, gs, Monotone.length_dualCode, Tableau.gates, List.length_map,
      List.length_range] at hidx; omega
  have hwf_j := Tableau.gateCode_wf tm (n := n) hj
  have hev := getD_evalCode_gate Monotone.interpretation false (Monotone.railBits w) dgs
    (by simpa [n] using hwf_dgs) hidx
  rw [show (Monotone.railBits w).length + idx = u by simp [n, idx]; omega] at hev
  have hdgs_idx := getElem_dualCode gs hidx
  have hgs_j : gs[idx / 2]'(by simp [gs, Tableau.gates, hj]) = Tableau.gateCode tm n T (idx / 2) :=
    by simp [gs, Tableau.gates]
  have hrail_lt : ∀ (c : Bool) (z : ℕ), z < n + idx / 2 → Monotone.railWire c z < u := by
    intro c z hz; simp only [Monotone.railWire]; dsimp [idx] at hz ⊢; cases c <;> simp <;> omega
  have harg_lt : ∀ i < (Tableau.gateCode tm n T (idx / 2)).2.length,
      (Tableau.gateCode tm n T (idx / 2)).2.getD i 0 < n + idx / 2 := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hwf_j.2 _ (List.getElem_mem hi)
  dsimp only
  have heval_gate : ∀ (op : Boolean.Op) (args : List ℕ) (r : ℕ) (hr : r < 2),
      Tableau.gateCode tm n T (idx / 2) = (op, args) → idx % 2 = r →
      let dg := (Monotone.dualGates (op, args))[r]'(by cases op <;> exact hr)
      vals.getD u false =
        Monotone.interpretation dg.1 fun a =>
          (dg.2[a.1]?.elim false fun x => vals.getD x false) := by
    intro op args r hr hge_eq hrmod
    dsimp only
    have hget : dgs[idx] = (Monotone.dualGates (op, args))[r]'(by cases op <;> exact hr) := by
      rw [hdgs_idx, hgs_j]; simp [hge_eq, hrmod]
    rw [hev]; dsimp only [vals]; rw [hget]
  have hcases := eval_dualGates_cases vals (Tableau.gateCode tm n T (idx / 2)).2
  rcases hg : (Tableau.gateCode tm n T (idx / 2)).1 with c | _ | _ | _
  · have hpair : Tableau.gateCode tm n T (idx / 2) =
        (.const c, (Tableau.gateCode tm n T (idx / 2)).2) := Prod.ext hg rfl
    rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod
    · rw [heval_gate _ _ 0 (by omega) hpair hmod]
      simp only [show (u - (2 * w.length + 1)) % 2 = 0 from hmod, decide_true, ↓reduceIte]
      exact (hcases.1 c).1
    · rw [heval_gate _ _ 1 (by omega) hpair hmod]
      simp only [show (u - (2 * w.length + 1)) % 2 = 1 from hmod, Nat.one_ne_zero, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact (hcases.1 c).2
  · have hlen : (Tableau.gateCode tm n T (idx / 2)).2.length = 1 := by rw [hwf_j.1, hg]
    refine ⟨hrail_lt _ _ (harg_lt 0 (by omega)), ?_⟩
    have hpair : Tableau.gateCode tm n T (idx / 2) =
        (.not, (Tableau.gateCode tm n T (idx / 2)).2) := Prod.ext hg rfl
    rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod
    · rw [heval_gate _ _ 0 (by omega) hpair hmod]
      simp only [show (u - (2 * w.length + 1)) % 2 = 0 from hmod, decide_true, Bool.not_true]
      exact hcases.2.1.1
    · rw [heval_gate _ _ 1 (by omega) hpair hmod]
      simp only [show (u - (2 * w.length + 1)) % 2 = 1 from hmod, Nat.one_ne_zero, decide_false,
        Bool.not_false]
      exact hcases.2.1.2
  · have hlen : (Tableau.gateCode tm n T (idx / 2)).2.length = 2 := by rw [hwf_j.1, hg]
    refine ⟨hrail_lt _ _ (harg_lt 0 (by omega)), hrail_lt _ _ (harg_lt 1 (by omega)), ?_⟩
    have hpair : Tableau.gateCode tm n T (idx / 2) =
        (.and, (Tableau.gateCode tm n T (idx / 2)).2) := Prod.ext hg rfl
    rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod
    · rw [heval_gate _ _ 0 (by omega) hpair hmod]
      simp only [show (u - (2 * w.length + 1)) % 2 = 0 from hmod, decide_true, ↓reduceIte]
      exact hcases.2.2.1.1
    · rw [heval_gate _ _ 1 (by omega) hpair hmod]
      simp only [show (u - (2 * w.length + 1)) % 2 = 1 from hmod, Nat.one_ne_zero, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact hcases.2.2.1.2
  · have hlen : (Tableau.gateCode tm n T (idx / 2)).2.length = 2 := by rw [hwf_j.1, hg]
    refine ⟨hrail_lt _ _ (harg_lt 0 (by omega)), hrail_lt _ _ (harg_lt 1 (by omega)), ?_⟩
    have hpair : Tableau.gateCode tm n T (idx / 2) =
        (.or, (Tableau.gateCode tm n T (idx / 2)).2) := Prod.ext hg rfl
    rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod
    · rw [heval_gate _ _ 0 (by omega) hpair hmod]
      simp only [show (u - (2 * w.length + 1)) % 2 = 0 from hmod, decide_true, ↓reduceIte]
      exact hcases.2.2.2.1
    · rw [heval_gate _ _ 1 (by omega) hpair hmod]
      simp only [show (u - (2 * w.length + 1)) % 2 = 1 from hmod, Nat.one_ne_zero, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact hcases.2.2.2.2

/-- Correctness of the dual-rail tableau MDP gadget: `dualTableauMDP tm C d w ∈ BoundWeaklySync`
iff `dualTableauInstance tm C d w ∈ MonotoneCircuitValue`. -/
private theorem mem_boundWeaklySync_dualTableauMDP_iff (w : List Bool) :
    dualTableauMDP tm C d w ∈ BoundWeaklySync ↔
      dualTableauInstance tm C d w ∈ MonotoneCircuitValue := by
  let n := w.length
  let T := timeBound C d n
  let gs := Tableau.gates tm n T
  let dgs := Monotone.dualCode gs
  let vals := evalCode Monotone.interpretation false (Monotone.railBits w) dgs
  let sink := tabSink k State C d n
  let outW := tabOutWire k State C d n
  let M := dualTableauMDP tm C d w
  have hsink_lt : sink < M.n := by simp [M, dualTableauMDP, sink, n, tabSink, tabNumStates]
  have hout_lt : outW < sink := tabOutWire_lt_sink k State C d n
  have hout_N : outW < M.n := hout_lt.trans hsink_lt
  have hmcv : vals.getD outW false = true ↔
      dualTableauInstance tm C d w ∈ MonotoneCircuitValue := by
    rw [mem_MonotoneCircuitValue, Circuit.eval_eq_getD _ _ false]
    simp only [dualTableauInstance, Monotone.code_dualRail, Tableau.code_circuit,
      Monotone.ofFn_railBitString]
    have hw : List.ofFn (fun i : Fin w.length => w[i]) = w := List.ofFn_getElem
    rw [hw]
    have hout_eq : ((Monotone.dualRail (Tableau.circuit tm n T)).outputs 0).toNat = outW := by
      have hc := congrArg (fun code => code.2.headD 0)
        (Monotone.code_dualRail (Tableau.circuit tm n T))
      have hc2 := congrArg (fun code => code.2.headD 0) (Tableau.code_circuit tm n T)
      simp only [Circuit.code, List.headD_cons, List.ofFn_succ, List.ofFn_zero,
        List.map_cons] at hc hc2
      rw [hc, hc2]; rfl
    rw [hout_eq]
  rw [← hmcv, mem_boundWeaklySync_iff]
  have hinit_iff : ∀ q : Fin M.n, q ∈ M.initDist.support ↔ q.1 = outW := fun q => by
    rw [M.mem_initDist_support_iff]; simp [M, dualTableauMDP, outW, n]
  have htgt_iff : ∀ q : Fin M.n, q ∈ M.targetSet ↔ q.1 = outW := fun q => by
    rw [M.mem_targetSet_iff]; simp [M, dualTableauMDP, outW, n]
  have hdelta_iff : ∀ (u : Fin M.n) (a : Fin M.m) (v : Fin M.n),
      v ∈ (M.toMDP.delta u a).support ↔
        tabTransBit tm C d n u.1 a.1 v.1 (w.getD ((u.1 - 1) / 2) false) = true := fun u a v => by
    rw [M.mem_delta_support_iff]; simp [M, dualTableauMDP, n]
  have hwire_in0 : vals.getD 0 false = true := by
    rw [getD_evalCode_of_lt _ _ _ _ (by simp)]; exact Monotone.getD_railBits_zero w
  have hwire_in : ∀ {u : ℕ}, 0 < u → u < 2 * n + 1 →
      vals.getD u false =
        if u % 2 = 1 then w.getD ((u - 1) / 2) false else !w.getD ((u - 1) / 2) false := by
    intro u hu0 hun
    rw [getD_evalCode_of_lt _ _ _ _ (by simp; omega)]
    have hi : (u - 1) / 2 < w.length := by dsimp [n] at hun; omega
    by_cases hodd : u % 2 = 1
    · have hu_eq : u = Monotone.railWire true ((u - 1) / 2) := by
        simp only [Monotone.railWire, ↓reduceIte]; omega
      simp only [hodd, ↓reduceIte]
      conv_lhs => rw [hu_eq]
      exact Monotone.getD_railBits_true w hi
    · have hu_eq : u = Monotone.railWire false ((u - 1) / 2) := by
        simp only [Monotone.railWire, Bool.false_eq_true, ↓reduceIte]; omega
      simp only [hodd, ↓reduceIte]
      conv_lhs => rw [hu_eq]
      exact Monotone.getD_railBits_false w hi
  have hwire_gate : ∀ {u : ℕ}, 2 * n + 1 ≤ u → u < sink →
      let idx := u - (2 * n + 1)
      let j := idx / 2
      let b := decide (idx % 2 = 0)
      let g := Tableau.gateCode tm n T j
      let x := g.2.getD 0 0
      let y := g.2.getD 1 0
      match g.1 with
      | .const c => vals.getD u false = (if b then c else !c)
      | .not =>
        Monotone.railWire (!b) x < u ∧
        vals.getD u false = vals.getD (Monotone.railWire (!b) x) false
      | .and =>
        Monotone.railWire b x < u ∧ Monotone.railWire b y < u ∧
        vals.getD u false =
          if b then vals.getD (Monotone.railWire true x) false &&
              vals.getD (Monotone.railWire true y) false
          else vals.getD (Monotone.railWire false x) false ||
              vals.getD (Monotone.railWire false y) false
      | .or =>
        Monotone.railWire b x < u ∧ Monotone.railWire b y < u ∧
        vals.getD u false =
          if b then vals.getD (Monotone.railWire true x) false ||
              vals.getD (Monotone.railWire true y) false
          else vals.getD (Monotone.railWire false x) false &&
              vals.getD (Monotone.railWire false y) false :=
    @dualTableau_eval_gate k State _ _ tm C d w
  let qOut : Fin M.n := ⟨outW, hout_N⟩
  let qSink : Fin M.n := ⟨sink, hsink_lt⟩
  constructor
  · rintro ⟨q₀, _, q, ⟨hqE, hqT⟩, _⟩
    have hqq : q = qOut := Fin.ext ((htgt_iff q).mp hqT)
    subst hqq
    obtain ⟨E, hEC, houtE⟩ := (M.toMDP.mem_endComponentUnion_iff).mp hqE
    obtain ⟨_, hclosed, hconn⟩ := (M.toMDP.isEndComponent_iff).mp hEC
    have hsink_not_E : qSink ∉ E := by
      intro hsE
      have hpath := hconn qSink hsE qOut houtE
      have hstay : ∀ z : Fin M.n, Relation.ReflTransGen (M.toMDP.ecEdge E) qSink z →
          z = qSink := by
        intro z hz
        induction hz with
        | refl => rfl
        | @tail _ z' _ hstep ih =>
          subst ih
          obtain ⟨_, _, a, _, hmem⟩ := (M.toMDP.ecEdge_iff).mp hstep
          rw [hdelta_iff] at hmem
          exact Fin.ext (by simpa [tabTransBit, qSink, sink] using hmem)
      have := congrArg Fin.val (hstay qOut hpath)
      dsimp [qOut, qSink] at this; omega
    have hind : ∀ u : ℕ, ∀ hu : u < sink, (⟨u, hu.trans hsink_lt⟩ : Fin M.n) ∈ E →
        vals.getD u false = true := by
      intro u
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        intro hu huE
        obtain ⟨a, hst⟩ := (M.toMDP.isClosed_iff.mp hclosed) ⟨u, hu.trans hsink_lt⟩ huE
        have hsucc : ∀ v : Fin M.n,
            tabTransBit tm C d n u a.1 v.1 (w.getD ((u - 1) / 2) false) = true → v ∈ E :=
          fun v hv => (M.toMDP.mem_stayActions_iff.mp hst) ((hdelta_iff _ a v).mpr hv)
        have hne_sink : u ≠ tabSink k State C d n := Nat.ne_of_lt hu
        by_cases hu0 : u = 0
        · subst hu0; exact hwire_in0
        · by_cases hun : u < 2 * n + 1
          · rw [hwire_in (Nat.pos_of_ne_zero hu0) hun]
            by_contra hfalse
            have hval : (if u % 2 = 1 then w.getD ((u - 1) / 2) false
                else !w.getD ((u - 1) / 2) false) = false := Bool.eq_false_iff.mpr hfalse
            exact hsink_not_E (hsucc qSink (by
              simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte, hval, Bool.false_eq_true,
                qSink, sink, decide_true]))
          · have hge : 2 * n + 1 ≤ u := Nat.le_of_not_lt hun
            have hwg := hwire_gate hge hu
            let idx := u - (2 * n + 1)
            let j := idx / 2
            let b := decide (idx % 2 = 0)
            let g := Tableau.gateCode tm n T j
            dsimp only at hwg
            rcases hg : g.1 with c | _ | _ | _
            · rw [hg] at hwg
              rw [hwg]
              by_contra hfalse
              have hval : (if decide (idx % 2 = 0) then c else !c) = false :=
                Bool.eq_false_iff.mpr hfalse
              exact hsink_not_E (hsucc qSink (by
                simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                  show _ = Boolean.Op.const c from hg, hval, Bool.false_eq_true, qSink, sink,
                  idx, g, j, T, decide_true]))
            · rw [hg] at hwg
              obtain ⟨hxlt, hval⟩ := hwg
              rw [hval]
              let vx : Fin M.n := ⟨Monotone.railWire (!decide (idx % 2 = 0)) (g.2.getD 0 0),
                (hxlt.trans hu).trans hsink_lt⟩
              exact ih vx.1 hxlt (hxlt.trans hu) (hsucc vx (by
                simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte, show _ = Op.not from hg,
                  vx, g, j, idx, T, decide_true]))
            · rw [hg] at hwg
              obtain ⟨hxlt, hylt, hval⟩ := hwg
              rw [hval]
              cases hb : decide ((u - (2 * n + 1)) % 2 = 0) with
              | true =>
                simp only [hb, ↓reduceIte, Bool.and_eq_true] at hxlt hylt ⊢
                let vx : Fin M.n := ⟨Monotone.railWire true (g.2.getD 0 0),
                  (hxlt.trans hu).trans hsink_lt⟩
                let vy : Fin M.n := ⟨Monotone.railWire true (g.2.getD 1 0),
                  (hylt.trans hu).trans hsink_lt⟩
                exact ⟨ih vx.1 hxlt (hxlt.trans hu) (hsucc vx (by
                    simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.and from hg, hb, vx, g, j, idx, T, true_or,
                      decide_true])),
                  ih vy.1 hylt (hylt.trans hu) (hsucc vy (by
                    simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.and from hg, hb, vy, g, j, idx, T, or_true,
                      decide_true]))⟩
              | false =>
                simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hxlt hylt ⊢
                by_cases ha0 : a.1 = 0
                · let vx : Fin M.n := ⟨Monotone.railWire false (g.2.getD 0 0),
                    (hxlt.trans hu).trans hsink_lt⟩
                  exact Or.inl (ih vx.1 hxlt (hxlt.trans hu) (hsucc vx (by
                    simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.and from hg, hb, Bool.false_eq_true, ha0, vx, g, j,
                      idx, T, decide_true])))
                · let vy : Fin M.n := ⟨Monotone.railWire false (g.2.getD 1 0),
                    (hylt.trans hu).trans hsink_lt⟩
                  exact Or.inr (ih vy.1 hylt (hylt.trans hu) (hsucc vy (by
                    simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.and from hg, hb, Bool.false_eq_true, ha0, vy, g, j,
                      idx, T, decide_true])))
            · rw [hg] at hwg
              obtain ⟨hxlt, hylt, hval⟩ := hwg
              rw [hval]
              cases hb : decide ((u - (2 * n + 1)) % 2 = 0) with
              | true =>
                simp only [hb, ↓reduceIte, Bool.or_eq_true] at hxlt hylt ⊢
                by_cases ha0 : a.1 = 0
                · let vx : Fin M.n := ⟨Monotone.railWire true (g.2.getD 0 0),
                    (hxlt.trans hu).trans hsink_lt⟩
                  exact Or.inl (ih vx.1 hxlt (hxlt.trans hu) (hsucc vx (by
                    simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.or from hg, hb, ha0, vx, g, j, idx, T, decide_true])))
                · let vy : Fin M.n := ⟨Monotone.railWire true (g.2.getD 1 0),
                    (hylt.trans hu).trans hsink_lt⟩
                  exact Or.inr (ih vy.1 hylt (hylt.trans hu) (hsucc vy (by
                    simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.or from hg, hb, ha0, vy, g, j, idx, T, decide_true])))
              | false =>
                simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hxlt hylt ⊢
                let vx : Fin M.n := ⟨Monotone.railWire false (g.2.getD 0 0),
                  (hxlt.trans hu).trans hsink_lt⟩
                let vy : Fin M.n := ⟨Monotone.railWire false (g.2.getD 1 0),
                  (hylt.trans hu).trans hsink_lt⟩
                exact ⟨ih vx.1 hxlt (hxlt.trans hu) (hsucc vx (by
                    simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.or from hg, hb, Bool.false_eq_true, vx, g, j, idx, T,
                      true_or, decide_true])),
                  ih vy.1 hylt (hylt.trans hu) (hsucc vy (by
                    simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.or from hg, hb, Bool.false_eq_true, vy, g, j, idx, T,
                      or_true, decide_true]))⟩
    exact hind outW hout_lt houtE
  · intro hout_true
    let S : Set (Fin M.n) := {u | u.1 < sink ∧ vals.getD u.1 false = true}
    let act0 : Fin M.m := ⟨0, by simp [M, dualTableauMDP]⟩
    let act1 : Fin M.m := ⟨1, by simp [M, dualTableauMDP]⟩
    have hqOutS : qOut ∈ S := ⟨hout_lt, hout_true⟩
    have hstep_S : ∀ u : ℕ, ∀ hu : u < sink, vals.getD u false = true →
        let qu : Fin M.n := ⟨u, hu.trans hsink_lt⟩
        (∃ a : Fin M.m, a ∈ M.toMDP.stayActions S qu) ∧
        Relation.ReflTransGen (M.toMDP.ecEdge S) qu qOut := by
      intro u
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        intro hu hval
        let qu : Fin M.n := ⟨u, hu.trans hsink_lt⟩
        have hquS : qu ∈ S := ⟨hu, hval⟩
        have hne_sink : u ≠ tabSink k State C d n := Nat.ne_of_lt hu
        have hmk : ∀ (a : Fin M.m) (v : Fin M.n),
            (∀ z : Fin M.n, tabTransBit tm C d n u a.1 z.1 (w.getD ((u - 1) / 2) false) = true →
              z ∈ S) →
            tabTransBit tm C d n u a.1 v.1 (w.getD ((u - 1) / 2) false) = true →
            Relation.ReflTransGen (M.toMDP.ecEdge S) v qOut →
            (∃ act : Fin M.m, act ∈ M.toMDP.stayActions S qu) ∧
              Relation.ReflTransGen (M.toMDP.ecEdge S) qu qOut := by
          intro a v hall hv hpath
          have hst : a ∈ M.toMDP.stayActions S qu :=
            (M.toMDP.mem_stayActions_iff).mpr fun z hz => hall z ((hdelta_iff qu a z).mp hz)
          have hedge : M.toMDP.ecEdge S qu v :=
            (M.toMDP.ecEdge_iff).mpr ⟨hquS, hall v hv, a, hst, (hdelta_iff qu a v).mpr hv⟩
          exact ⟨⟨a, hst⟩, Relation.ReflTransGen.head hedge hpath⟩
        by_cases hu0 : u = 0
        · have h0sink : (0 : ℕ) ≠ tabSink k State C d n := by simp [tabSink]
          refine hmk act0 qOut (fun z hz => ?_)
            (by simp only [tabTransBit, hu0, h0sink, ↓reduceIte, qOut, outW, decide_true]) .refl
          have hzeq : z = qOut := Fin.ext (by
            simpa only [tabTransBit, hu0, h0sink, ↓reduceIte, decide_eq_true_eq] using hz)
          exact hzeq ▸ hqOutS
        · by_cases hun : u < 2 * n + 1
          · rw [hwire_in (Nat.pos_of_ne_zero hu0) hun] at hval
            refine hmk act0 qOut (fun z hz => ?_)
              (by simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte, hval, qOut, outW,
                decide_true]) .refl
            have hzeq : z = qOut := Fin.ext (by
              simpa only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte, hval,
                decide_eq_true_eq] using hz)
            exact hzeq ▸ hqOutS
          · have hge : 2 * n + 1 ≤ u := Nat.le_of_not_lt hun
            have hwg := hwire_gate hge hu
            let idx := u - (2 * n + 1)
            let j := idx / 2
            let g := Tableau.gateCode tm n T j
            dsimp only at hwg
            rcases hg : g.1 with c | _ | _ | _
            · rw [hg] at hwg; rw [hwg] at hval
              refine hmk act0 qOut (fun z hz => ?_)
                (by simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                  show _ = Boolean.Op.const c from hg, hval, qOut, outW, g, j, idx, T,
                  decide_true]) .refl
              have hzeq : z = qOut := Fin.ext (by
                simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                  show _ = Boolean.Op.const c from hg, g, j, idx, T] at hz
                rw [hval] at hz
                simpa only [↓reduceIte, decide_eq_true_eq] using hz)
              exact hzeq ▸ hqOutS
            · rw [hg] at hwg; obtain ⟨hxlt, hvx⟩ := hwg; rw [hvx] at hval
              let vx : Fin M.n := ⟨Monotone.railWire (!decide (idx % 2 = 0)) (g.2.getD 0 0),
                (hxlt.trans hu).trans hsink_lt⟩
              refine hmk act0 vx (fun z hz => ?_)
                (by simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                  show _ = Op.not from hg, vx, g, j, idx, T, decide_true])
                (ih vx.1 hxlt (hxlt.trans hu) hval).2
              have hzeq : z = vx := Fin.ext (by
                simpa only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                  show _ = Op.not from hg, g, j, idx, T, decide_eq_true_eq] using hz)
              exact hzeq ▸ ⟨hxlt.trans hu, hval⟩
            · rw [hg] at hwg; obtain ⟨hxlt, hylt, hvxy⟩ := hwg; rw [hvxy] at hval
              cases hb : decide ((u - (2 * n + 1)) % 2 = 0) with
              | true =>
                simp only [hb, ↓reduceIte, Bool.and_eq_true] at hxlt hylt hval
                let vx : Fin M.n := ⟨Monotone.railWire true (g.2.getD 0 0),
                  (hxlt.trans hu).trans hsink_lt⟩
                let vy : Fin M.n := ⟨Monotone.railWire true (g.2.getD 1 0),
                  (hylt.trans hu).trans hsink_lt⟩
                refine hmk act0 vx (fun z hz => ?_)
                  (by simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                    show _ = Boolean.Op.and from hg, hb, vx, g, j, idx, T, true_or, decide_true])
                  (ih vx.1 hxlt (hxlt.trans hu) hval.1).2
                simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                  show _ = Boolean.Op.and from hg, hb, g, j, idx, T, decide_eq_true_eq] at hz
                rcases hz with hzx | hzy
                · exact (show z = vx from Fin.ext hzx) ▸ ⟨hxlt.trans hu, hval.1⟩
                · exact (show z = vy from Fin.ext hzy) ▸ ⟨hylt.trans hu, hval.2⟩
              | false =>
                simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hxlt hylt hval
                rcases hval with hxv | hyv
                · let vx : Fin M.n := ⟨Monotone.railWire false (g.2.getD 0 0),
                    (hxlt.trans hu).trans hsink_lt⟩
                  refine hmk act0 vx (fun z hz => ?_)
                    (by simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.and from hg, hb, Bool.false_eq_true, act0,
                      vx, g, j, idx, T, decide_true])
                    (ih vx.1 hxlt (hxlt.trans hu) hxv).2
                  have hzeq : z = vx := Fin.ext (by
                    simpa only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.and from hg, hb, Bool.false_eq_true, act0, g, j, idx, T,
                      decide_eq_true_eq] using hz)
                  exact hzeq ▸ ⟨hxlt.trans hu, hxv⟩
                · let vy : Fin M.n := ⟨Monotone.railWire false (g.2.getD 1 0),
                    (hylt.trans hu).trans hsink_lt⟩
                  refine hmk act1 vy (fun z hz => ?_)
                    (by simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.and from hg, hb, Bool.false_eq_true, act1,
                      Nat.one_ne_zero, vy, g, j, idx, T, decide_true])
                    (ih vy.1 hylt (hylt.trans hu) hyv).2
                  have hzeq : z = vy := Fin.ext (by
                    simpa only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.and from hg, hb, Bool.false_eq_true, act1,
                      Nat.one_ne_zero, g, j, idx, T, decide_eq_true_eq] using hz)
                  exact hzeq ▸ ⟨hylt.trans hu, hyv⟩
            · rw [hg] at hwg; obtain ⟨hxlt, hylt, hvxy⟩ := hwg; rw [hvxy] at hval
              cases hb : decide ((u - (2 * n + 1)) % 2 = 0) with
              | true =>
                simp only [hb, ↓reduceIte, Bool.or_eq_true] at hxlt hylt hval
                rcases hval with hxv | hyv
                · let vx : Fin M.n := ⟨Monotone.railWire true (g.2.getD 0 0),
                    (hxlt.trans hu).trans hsink_lt⟩
                  refine hmk act0 vx (fun z hz => ?_)
                    (by simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.or from hg, hb, act0, vx, g, j, idx, T,
                      decide_true])
                    (ih vx.1 hxlt (hxlt.trans hu) hxv).2
                  have hzeq : z = vx := Fin.ext (by
                    simpa only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.or from hg, hb, act0, g, j, idx, T,
                      decide_eq_true_eq] using hz)
                  exact hzeq ▸ ⟨hxlt.trans hu, hxv⟩
                · let vy : Fin M.n := ⟨Monotone.railWire true (g.2.getD 1 0),
                    (hylt.trans hu).trans hsink_lt⟩
                  refine hmk act1 vy (fun z hz => ?_)
                    (by simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.or from hg, hb, act1, Nat.one_ne_zero, vy, g, j,
                      idx, T, decide_true])
                    (ih vy.1 hylt (hylt.trans hu) hyv).2
                  have hzeq : z = vy := Fin.ext (by
                    simpa only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                      show _ = Boolean.Op.or from hg, hb, act1, Nat.one_ne_zero, g, j, idx, T,
                      decide_eq_true_eq] using hz)
                  exact hzeq ▸ ⟨hylt.trans hu, hyv⟩
              | false =>
                simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hxlt hylt hval
                let vx : Fin M.n := ⟨Monotone.railWire false (g.2.getD 0 0),
                  (hxlt.trans hu).trans hsink_lt⟩
                let vy : Fin M.n := ⟨Monotone.railWire false (g.2.getD 1 0),
                  (hylt.trans hu).trans hsink_lt⟩
                refine hmk act0 vx (fun z hz => ?_)
                  (by simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                    show _ = Boolean.Op.or from hg, hb, Bool.false_eq_true, vx, g, j, idx, T,
                    true_or, decide_true])
                  (ih vx.1 hxlt (hxlt.trans hu) hval.1).2
                simp only [tabTransBit, hne_sink, hu0, hun, ↓reduceIte,
                  show _ = Boolean.Op.or from hg, hb, Bool.false_eq_true, g, j, idx, T,
                  decide_eq_true_eq] at hz
                rcases hz with hzx | hzy
                · exact (show z = vx from Fin.ext hzx) ▸ ⟨hxlt.trans hu, hval.1⟩
                · exact (show z = vy from Fin.ext hzy) ▸ ⟨hylt.trans hu, hval.2⟩
    let E : Set (Fin M.n) := {u | u ∈ S ∧ Relation.ReflTransGen (M.toMDP.ecEdge S) qOut u}
    have hqOutE : qOut ∈ E := ⟨hqOutS, .refl⟩
    have hEclosed : M.toMDP.IsClosed E := by
      rw [M.toMDP.isClosed_iff]
      intro u ⟨⟨hu, hval⟩, hreach⟩
      obtain ⟨a, hst⟩ := (hstep_S u.1 hu hval).1
      refine ⟨a, (M.toMDP.mem_stayActions_iff).mpr fun v hv => ?_⟩
      have hvS : v ∈ S := (M.toMDP.mem_stayActions_iff.mp hst) hv
      exact ⟨hvS, .tail hreach ((M.toMDP.ecEdge_iff).mpr ⟨⟨hu, hval⟩, hvS, a, hst, hv⟩)⟩
    have hlift_E : ∀ x y : Fin M.n, x ∈ E → Relation.ReflTransGen (M.toMDP.ecEdge S) x y →
        Relation.ReflTransGen (M.toMDP.ecEdge E) x y := by
      intro x y hxE hxy
      induction hxy with
      | refl => exact .refl
      | @tail p r hxp hpr ih =>
        have hpE : p ∈ E := ⟨((M.toMDP.ecEdge_iff).mp hpr).1, hxE.2.trans hxp⟩
        obtain ⟨hpS, hrS, a, hstS, hr⟩ := (M.toMDP.ecEdge_iff).mp hpr
        have hstE : a ∈ M.toMDP.stayActions E p :=
          (M.toMDP.mem_stayActions_iff).mpr fun z hz =>
            let hzS := (M.toMDP.mem_stayActions_iff.mp hstS) hz
            ⟨hzS, .tail hpE.2 ((M.toMDP.ecEdge_iff).mpr ⟨hpS, hzS, a, hstS, hz⟩)⟩
        have hrE : r ∈ E := ⟨hrS, .tail hpE.2 hpr⟩
        exact .tail ih ((M.toMDP.ecEdge_iff).mpr ⟨hpE, hrE, a, hstE, hr⟩)
    have hEconn : ∀ u ∈ E, ∀ v ∈ E, Relation.ReflTransGen (M.toMDP.ecEdge E) u v := by
      intro u huE v hvE
      exact (hlift_E u qOut huE (hstep_S u.1 huE.1.1 huE.1.2).2).trans
        (hlift_E qOut v hqOutE hvE.2)
    refine ⟨qOut, (hinit_iff qOut).mpr rfl, qOut,
      ⟨(M.toMDP.mem_endComponentUnion_iff).mpr
        ⟨E, (M.toMDP.isEndComponent_iff).mpr ⟨⟨qOut, hqOutE⟩, hEclosed, hEconn⟩, hqOutE⟩,
       (htgt_iff qOut).mpr rfl⟩, .refl⟩

/-! ### Logarithmic-space `QueryMachine` emitting `encMDP (dualTableauMDP tm C d w)` -/

/-- Five-phase query machine with state `(phase, n, idx) : ℕ × ℕ × ℕ` emitting
`encMDP (dualTableauMDP tm C d w)` from raw input `w : List Bool`. -/
private noncomputable def tabQueryMachine : QueryMachine (ℕ × ℕ × ℕ) where
  init := (0, 0, 0)
  query s :=
    let phase := s.1; let n := s.2.1; let idx := s.2.2
    if phase = 0 then n
    else if phase = 4 then
      let N := tabNumStates k State C d n
      let u := idx / (2 * N)
      if 0 < u ∧ u < 2 * n + 1 then (u - 1) / 2 else 0
    else 0
  next p :=
    let phase := p.1.1; let n := p.1.2.1; let idx := p.1.2.2
    let N := tabNumStates k State C d n
    if phase = 0 then
      if p.2.isSome then (0, n + 1, 0) else (1, n, 0)
    else if phase = 1 then
      if idx < N then (1, n, idx + 1) else (2, n, 0)
    else if phase = 2 then
      if idx < N then (2, n, idx + 1) else (3, n, 0)
    else if phase = 3 then
      if idx < N then (3, n, idx + 1) else (4, n, 0)
    else if phase = 4 then
      if idx < 2 * N * N then (4, n, idx + 1) else (5, n, 0)
    else (5, n, 0)
  emit p :=
    let phase := p.1.1; let n := p.1.2.1; let idx := p.1.2.2
    let N := tabNumStates k State C d n
    let outW := tabOutWire k State C d n
    if phase = 0 then []
    else if phase = 1 then
      if idx < N then [true] else [false, true, true, false, true, false]
    else if phase = 2 then
      if idx < N then [decide (idx = outW)] else []
    else if phase = 3 then
      if idx < N then [decide (idx = outW)] else []
    else if phase = 4 then
      if idx < 2 * N * N then
        let u := idx / (2 * N)
        let rem := idx % (2 * N)
        let a := rem / N
        let v := rem % N
        [tabTransBit tm C d n u a v (p.2.getD false)]
      else []
    else []
  halted s := decide (s.1 = 5)
  finish _ := []

private theorem run_tabQueryMachine_spec (w : List Bool) :
    let M := tabQueryMachine tm C d
    let n := w.length
    let N := tabNumStates k State C d n
    let T := tabQueryTime k State C d w
    M.halted (M.run w T) = true ∧
    (∀ t < T, M.halted (M.run w t) = false) ∧
    (∀ t ≤ T, (M.run w t).1 ≤ 5 ∧ (M.run w t).2.1 ≤ n ∧ (M.run w t).2.2 ≤ 2 * N * N) ∧
    encMDP (dualTableauMDP tm C d w) = M.output w T := by
  let M := tabQueryMachine tm C d
  let n := w.length
  let N := tabNumStates k State C d n
  let outW := tabOutWire k State C d n
  let t1 := n + 1
  let t2 := t1 + (N + 1)
  let t3 := t2 + (N + 1)
  let t4 := t3 + (N + 1)
  let t5 := t4 + (2 * N * N + 1)
  have hNpos : 0 < N := by simp [N, tabNumStates]
  have hNle : N ≤ 2 * N * N := by nlinarith
  have hp0 : ∀ i ≤ n, M.run w i = (0, i, 0) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [M.run_succ, ih (by omega), QueryMachine.step, QueryMachine.read]
      simp [M, tabQueryMachine, show i < w.length by dsimp [n] at hi; omega]
  have ht1 : M.run w t1 = (1, n, 0) := by
    rw [show t1 = n + 1 from rfl, M.run_succ, hp0 n le_rfl, QueryMachine.step, QueryMachine.read]
    simp [M, tabQueryMachine, n]
  have hloop : ∀ (ph t₀ lim : ℕ), ph ≠ 5 → M.run w t₀ = (ph, n, 0) →
      (∀ i < lim, ∀ o, M.next ((ph, n, i), o) = (ph, n, i + 1)) →
      (∀ o, M.next ((ph, n, lim), o) = (ph + 1, n, 0)) →
      (∀ i ≤ lim, M.run w (t₀ + i) = (ph, n, i)) ∧ M.run w (t₀ + (lim + 1)) = (ph + 1, n, 0) := by
    intro ph t₀ lim hnh hstart hstep hdone
    have hrun : ∀ i ≤ lim, M.run w (t₀ + i) = (ph, n, i) := by
      intro i hi; induction i with
      | zero => simpa using hstart
      | succ i ih =>
        rw [← Nat.add_assoc, M.run_succ, ih (by omega), QueryMachine.step, hstep i (by omega)]
        simp [M, tabQueryMachine, hnh]
    refine ⟨hrun, ?_⟩
    rw [← Nat.add_assoc, M.run_succ, hrun lim le_rfl, QueryMachine.step, hdone]
    simp [M, tabQueryMachine, hnh]
  obtain ⟨hp1, ht2⟩ := hloop 1 t1 N (by omega) ht1
    (fun i hi _ => by simp [M, tabQueryMachine, N, hi]) (fun _ => by simp [M, tabQueryMachine, N])
  obtain ⟨hp2, ht3⟩ := hloop 2 t2 N (by omega) ht2
    (fun i hi _ => by simp [M, tabQueryMachine, N, hi]) (fun _ => by simp [M, tabQueryMachine, N])
  obtain ⟨hp3, ht4⟩ := hloop 3 t3 N (by omega) ht3
    (fun i hi _ => by simp [M, tabQueryMachine, N, hi]) (fun _ => by simp [M, tabQueryMachine, N])
  obtain ⟨hp4, ht5⟩ := hloop 4 t4 (2 * N * N) (by omega) ht4
    (fun i hi _ => by simp [M, tabQueryMachine, N, hi]) (fun _ => by simp [M, tabQueryMachine, N])
  have hpre : ∀ t < t5, M.halted (M.run w t) = false := by
    intro t ht
    by_cases h0 : t ≤ n
    · rw [hp0 t h0]; rfl
    · by_cases h1 : t ≤ t1 + N
      · rw [show t = t1 + (t - t1) by dsimp [t1]; omega, hp1 (t - t1) (by dsimp [t1]; omega)]; rfl
      · by_cases h2 : t ≤ t2 + N
        · rw [show t = t2 + (t - t2) by dsimp [t2]; omega, hp2 (t - t2) (by dsimp [t2]; omega)]; rfl
        · by_cases h3 : t ≤ t3 + N
          · rw [show t = t3 + (t - t3) by dsimp [t3]; omega,
              hp3 (t - t3) (by dsimp [t3]; omega)]; rfl
          · rw [show t = t4 + (t - t4) by dsimp [t4]; omega,
              hp4 (t - t4) (by dsimp [t5, t4] at ht ⊢; omega)]; rfl
  have hbd : ∀ t ≤ t5, (M.run w t).1 ≤ 5 ∧ (M.run w t).2.1 ≤ n ∧ (M.run w t).2.2 ≤ 2 * N * N := by
    intro t ht
    by_cases h0 : t ≤ n
    · rw [hp0 t h0]; exact ⟨by omega, h0, Nat.zero_le _⟩
    · by_cases h1 : t ≤ t1 + N
      · rw [show t = t1 + (t - t1) by dsimp [t1]; omega, hp1 (t - t1) (by dsimp [t1]; omega)]
        exact ⟨by omega, le_rfl, by dsimp only; omega⟩
      · by_cases h2 : t ≤ t2 + N
        · rw [show t = t2 + (t - t2) by dsimp [t2]; omega, hp2 (t - t2) (by dsimp [t2]; omega)]
          exact ⟨by omega, le_rfl, by dsimp only; omega⟩
        · by_cases h3 : t ≤ t3 + N
          · rw [show t = t3 + (t - t3) by dsimp [t3]; omega, hp3 (t - t3) (by dsimp [t3]; omega)]
            exact ⟨by omega, le_rfl, by dsimp only; omega⟩
          · by_cases h4 : t ≤ t4 + 2 * N * N
            · rw [show t = t4 + (t - t4) by dsimp [t4]; omega, hp4 (t - t4) (by omega)]
              exact ⟨by omega, le_rfl, by dsimp only; omega⟩
            · rw [show t = t5 by dsimp [t5] at ht ⊢; omega, ht5]
              exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩
  change M.halted (M.run w t5) = true ∧ (∀ t < t5, M.halted (M.run w t) = false) ∧
    (∀ t ≤ t5, (M.run w t).1 ≤ 5 ∧ (M.run w t).2.1 ≤ n ∧ (M.run w t).2.2 ≤ 2 * N * N) ∧
    encMDP (dualTableauMDP tm C d w) = M.output w t5
  refine ⟨by rw [ht5]; rfl, hpre, hbd, ?_⟩
  rw [M.output_eq_of_not_halted w hpre]
  simp only [show M.finish (M.run w t5) = [] from rfl, List.append_nil]
  have hsplit : ∀ (a b : ℕ) (f : ℕ → List Bool),
      ((List.range (a + b)).map f).flatten =
        ((List.range a).map f).flatten ++ ((List.range b).map fun i => f (a + i)).flatten := by
    intro a b f
    rw [List.range_add, List.map_append, List.flatten_append, List.map_map]; rfl
  let em (t : ℕ) : List Bool := M.emit (M.run w t, M.read w (M.run w t))
  change encMDP (dualTableauMDP tm C d w) = ((List.range t5).map em).flatten
  rw [show t5 = t4 + (2 * N * N + 1) from rfl, hsplit,
    show t4 = t3 + (N + 1) from rfl, hsplit,
    show t3 = t2 + (N + 1) from rfl, hsplit,
    show t2 = t1 + (N + 1) from rfl, hsplit]
  have he0 : ((List.range t1).map em).flatten = [] := by
    have h0 : ∀ i ∈ List.range t1, em i = [] := fun i hi => by
      have hilt : i ≤ n := by rw [List.mem_range] at hi; dsimp [t1] at hi; omega
      dsimp only [em]; rw [hp0 i hilt]; rfl
    rw [List.map_congr_left h0, List.map_const', List.flatten_replicate_nil]
  have he1 : ((List.range (N + 1)).map fun i => em (t1 + i)).flatten =
      List.replicate N true ++ [false, true, true, false, true, false] := by
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    have hpre1 : ∀ i ∈ List.range N, em (t1 + i) = [true] := fun i hi => by
      have hilt : i < N := List.mem_range.mp hi
      dsimp only [em]; rw [hp1 i hilt.le]; simp [M, tabQueryMachine, N, hilt]
    have hlast1 : em (t1 + N) = [false, true, true, false, true, false] := by
      dsimp only [em]; rw [hp1 N le_rfl]; simp [M, tabQueryMachine, N]
    rw [List.map_congr_left hpre1, List.map_const', List.length_range,
      List.flatten_replicate_singleton, hlast1]
  have he2 : ((List.range (N + 1)).map fun i => em (t2 + i)).flatten =
      (List.range N).map fun i => decide (i = outW) := by
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    have hpre2 : ∀ i ∈ List.range N, em (t2 + i) = [decide (i = outW)] := fun i hi => by
      have hilt : i < N := List.mem_range.mp hi
      dsimp only [em]; rw [hp2 i hilt.le]; simp [M, tabQueryMachine, N, outW, hilt]
    have hlast2 : em (t2 + N) = [] := by
      dsimp only [em]; rw [hp2 N le_rfl]; simp [M, tabQueryMachine, N]
    rw [List.map_congr_left hpre2, hlast2, List.append_nil, ← List.flatMap_def,
      ← List.map_eq_flatMap]
  have he3 : ((List.range (N + 1)).map fun i => em (t3 + i)).flatten =
      (List.range N).map fun i => decide (i = outW) := by
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    have hpre3 : ∀ i ∈ List.range N, em (t3 + i) = [decide (i = outW)] := fun i hi => by
      have hilt : i < N := List.mem_range.mp hi
      dsimp only [em]; rw [hp3 i hilt.le]; simp [M, tabQueryMachine, N, outW, hilt]
    have hlast3 : em (t3 + N) = [] := by
      dsimp only [em]; rw [hp3 N le_rfl]; simp [M, tabQueryMachine, N]
    rw [List.map_congr_left hpre3, hlast3, List.append_nil, ← List.flatMap_def,
      ← List.map_eq_flatMap]
  have he4 : ((List.range (2 * N * N + 1)).map fun i => em (t4 + i)).flatten =
      (List.range (2 * N * N)).map fun idx =>
        let u := idx / (2 * N)
        let rem := idx % (2 * N)
        tabTransBit tm C d n u (rem / N) (rem % N) (w.getD ((u - 1) / 2) false) := by
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    have hlast4 : em (t4 + 2 * N * N) = [] := by
      dsimp only [em]; rw [hp4 (2 * N * N) le_rfl]; simp [M, tabQueryMachine, N]
    have hpre4 : ∀ idx ∈ List.range (2 * N * N),
        em (t4 + idx) =
          [let u := idx / (2 * N); let rem := idx % (2 * N)
           tabTransBit tm C d n u (rem / N) (rem % N) (w.getD ((u - 1) / 2) false)] := by
      intro idx hi
      have hidx : idx < 2 * N * N := List.mem_range.mp hi
      dsimp only [em]; rw [hp4 idx hidx.le]
      simp only [QueryMachine.read, M, tabQueryMachine, N, hidx, Nat.reduceEqDiff, ↓reduceIte]
      let u := idx / (2 * N)
      change [tabTransBit tm C d n u (idx % (2 * N) / N) (idx % (2 * N) % N)
          ((w[(if 0 < u ∧ u < 2 * n + 1 then (u - 1) / 2 else 0)]?).getD false)] =
        [tabTransBit tm C d n u (idx % (2 * N) / N) (idx % (2 * N) % N)
          (w.getD ((u - 1) / 2) false)]
      by_cases hu : 0 < u ∧ u < 2 * n + 1
      · simp only [hu, and_self, ↓reduceIte, List.getD_eq_getElem?_getD]
      · simp only [hu, ↓reduceIte]
        have hnot_in : u = 0 ∨ ¬ u < 2 * n + 1 := by
          by_cases h0 : u = 0
          · exact Or.inl h0
          · exact Or.inr fun hlt => hu ⟨Nat.pos_of_ne_zero h0, hlt⟩
        congr 1
        unfold tabTransBit
        split_ifs <;> first | rfl | omega
    rw [List.map_congr_left hpre4, hlast4, List.append_nil, ← List.flatMap_def,
      ← List.map_eq_flatMap]
  rw [he0, he1, he2, he3, he4, encMDP_apply, MDPInstance.encode_eq]
  simp only [dualTableauMDP, N, n, outW, List.nil_append, List.append_assoc, List.cons_append,
    List.replicate_succ, List.replicate_zero]
  have hofFn1 : ∀ {α : Type} (f : Fin 1 → α), List.ofFn f = [f 0] := fun f => by
    simp [List.ofFn_succ]
  have hflat1 : ∀ {α β : Type} (l : List α) (g : α → β),
      (l.flatMap fun x => [g x]) = l.map g := by
    intro α β l g
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have htgt : List.ofFn (fun q : Fin N => decide (q.1 = outW)) =
      (List.range N).map fun i => decide (i = outW) :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  have hini : ((List.finRange N).flatMap fun q =>
      List.ofFn (fun _ : Fin 1 => decide (q.1 = outW))) =
      (List.range N).map fun i => decide (i = outW) := by
    simp_rw [hofFn1, hflat1]
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  have htr : ((List.finRange N).flatMap fun u =>
      (List.finRange 2).flatMap fun a =>
        (List.finRange N).flatMap fun v =>
          List.ofFn (fun _ : Fin 1 =>
            tabTransBit tm C d n u.1 a.1 v.1 (w.getD ((u.1 - 1) / 2) false))) =
      (List.range (2 * N * N)).map fun idx =>
        let u := idx / (2 * N)
        let rem := idx % (2 * N)
        tabTransBit tm C d n u (rem / N) (rem % N) (w.getD ((u - 1) / 2) false) := by
    let F (u a v : ℕ) : Bool := tabTransBit tm C d n u a v (w.getD ((u - 1) / 2) false)
    let row (u : ℕ) : List Bool := (List.range N).map (F u 0) ++ (List.range N).map (F u 1)
    have hrow_len : ∀ u, (row u).length = 2 * N := fun u => by simp [row]; omega
    have hlhs : ((List.finRange N).flatMap fun u =>
        (List.finRange 2).flatMap fun a =>
          (List.finRange N).flatMap fun v =>
            List.ofFn (fun _ : Fin 1 => F u.1 a.1 v.1)) =
        (List.range N).flatMap row := by
      have hfin2 : List.finRange 2 = [0, 1] := by decide
      have hinner : ∀ u : Fin N,
          ((List.finRange 2).flatMap fun a =>
            (List.finRange N).flatMap fun v => List.ofFn (fun _ : Fin 1 => F u.1 a.1 v.1)) =
          row u.1 := fun u => by
        simp_rw [hofFn1, hflat1, hfin2, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hmapN (a : ℕ) : ((List.finRange N).map fun v => F u.1 a v.1) =
            (List.range N).map (F u.1 a) :=
          List.ext_getElem (by simp) fun i _ _ => by simp
        simp [row, hmapN]
      simp_rw [hinner]
      have hfinR : List.finRange N = (List.range N).attach.map
          fun x => ⟨x.1, List.mem_range.mp x.2⟩ :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      rw [hfinR, List.flatMap_map]
      have hatt : ∀ l : List ℕ, (l.attach.flatMap fun x => row x.1) = l.flatMap row := by
        intro l; rw [← List.flatMap_map]; simp
      exact hatt (List.range N)
    rw [hlhs]
    have hlen_l : ((List.range N).flatMap row).length = 2 * N * N := by
      rw [List.length_flatMap]
      have hm : ((List.range N).map fun x => (row x).length) = List.replicate N (2 * N) :=
        List.ext_getElem (by simp) fun i _ _ => by simp [hrow_len]
      rw [hm, List.sum_replicate, smul_eq_mul]; ring
    refine List.ext_getElem (by rw [hlen_l, List.length_map, List.length_range]) fun idx h1 h2 => ?_
    have hidx : idx < 2 * N * N := by simpa using h2
    have h2N : 0 < 2 * N := by omega
    let u := idx / (2 * N)
    let rem := idx % (2 * N)
    have hu : u < N := Nat.div_lt_of_lt_mul hidx
    have hrem : rem < 2 * N := Nat.mod_lt idx h2N
    have hidx_eq : u * (2 * N) + rem = idx := by
      have := Nat.div_add_mod idx (2 * N); dsimp only [u, rem] at this ⊢; linarith
    have hsp : List.range N = (List.range N).take u ++ u :: (List.range N).drop (u + 1) := by
      conv_lhs => rw [← List.take_append_drop u (List.range N)]
      rw [List.drop_eq_getElem_cons (by simp [hu])]; simp
    have htl : (((List.range N).take u).flatMap row).length = u * (2 * N) := by
      rw [List.length_flatMap]
      have hm : (((List.range N).take u).map fun x => (row x).length) =
          List.replicate u (2 * N) :=
        List.ext_getElem (by simp [hu.le]) fun i _ _ => by simp [hrow_len]
      rw [hm, List.sum_replicate, smul_eq_mul]
    have hget : ((List.range N).flatMap row)[idx]? = some (F u (rem / N) (rem % N)) := by
      rw [hsp, List.flatMap_append, List.flatMap_cons,
        List.getElem?_append_right (by omega), htl,
        show idx - u * (2 * N) = rem by omega,
        List.getElem?_append_left (by rw [hrow_len]; exact hrem)]
      by_cases hrN : rem < N
      · have hdiv0 : rem / N = 0 := Nat.div_eq_of_lt hrN
        have hmod : rem % N = rem := Nat.mod_eq_of_lt hrN
        simp [row, List.getElem?_append_left, hrN, hdiv0, hmod]
      · have hdiv1 : rem / N = 1 := by
          have : 1 ≤ rem / N := (Nat.le_div_iff_mul_le hNpos).mpr (by omega)
          have : rem / N < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have hmod : rem % N = rem - N := by
          have := Nat.div_add_mod rem N; rw [hdiv1] at this; omega
        rw [show row u = (List.range N).map (F u 0) ++ (List.range N).map (F u 1) from rfl,
          List.getElem?_append_right (by simp; omega)]
        simp [hdiv1, hmod, show rem - N < N by omega]
    have hget' : ((List.range N).flatMap row)[idx] = F u (rem / N) (rem % N) := by
      have := hget; rw [List.getElem?_eq_getElem h1] at this; exact Option.some.inj this
    simpa [F, u, rem] using hget'
  rw [htgt, hini, htr]

/-- Linear-space helper: computing `tabTransBit` within any budget `Bs` covering its inputs. -/
private theorem tabTransBit_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n u a v : α → ℕ} {inBit : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs)
    (ha : ComputableInSpace a encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs)
    (hbit : ComputableInSpace inBit encIn encBool Bs) :
    ComputableInSpace (fun x => tabTransBit tm C d (n x) (u x) (a x) (v x) (inBit x))
      encIn encBool Bs := by
  open ComputableInSpace in
  have hT := timeBound_inSpace C d hn
  have hG := numGates_inSpace (k := k) (State := State) hT
  have h2n := budget_natMul (budget_const (encB := encNat) 2) hn
  have h2n1 := budget_natAdd h2n (budget_const (encB := encNat) 1)
  have hsink := budget_natAdd (budget_natAdd h2n
    (budget_natMul (budget_const (encB := encNat) 2) hG)) (budget_const (encB := encNat) 1)
  have houtRaw := Tableau.outWire_inSpace (k := k) (State := State) hT hn
  have hout := budget_natAdd (budget_natMul (budget_const (encB := encNat) 2) houtRaw)
    (budget_const (encB := encNat) 1)
  have hidx := budget_natSub hu h2n1
  have hj := budget_natDiv hidx (budget_const (encB := encNat) 2)
  have hb := budget_natEq (budget_natMod hidx (budget_const (encB := encNat) 2))
    (budget_const (encB := encNat) 0)
  have hnotb := budget_finite (encC := encBool) (!·) hb
  have hg := Tableau.gateCode_inSpace tm hn hT hj
  have hop := fst' hg
  have hargs := snd' hg
  have hx := budget_headD 0 hargs
  have hy := budget_headD 0 (budget_tail hargs)
  have hrail {c : α → Bool} (hc : ComputableInSpace c encIn encBool Bs) {z : α → ℕ}
      (hz : ComputableInSpace z encIn encNat Bs) :=
    budget_natAdd (budget_natMul (budget_const (encB := encNat) 2) hz)
      (budget_ite hc (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 2))
  have hrxT := hrail (budget_const true) hx
  have hryT := hrail (budget_const true) hy
  have hrxF := hrail (budget_const false) hx
  have hryF := hrail (budget_const false) hy
  have hrxNB := hrail hnotb hx
  have ha0 := budget_natEq ha (budget_const (encB := encNat) 0)
  have hbor {p q : α → Bool} (hp : ComputableInSpace p encIn encBool Bs)
      (hq : ComputableInSpace q encIn encBool Bs) :=
    budget_finite (encC := encBool) (fun r : Bool × Bool => r.1 || r.2) (budget_prod hp hq)
  have hconstVal := budget_finite (encC := encBool)
    (fun p : Boolean.Op × Bool => match p.1 with
      | .const c => if p.2 then c else !c
      | _ => false) (budget_prod hop hb)
  have hbrConst : ComputableInSpace (fun x =>
      let idx := u x - (2 * n x + 1)
      let g := Tableau.gateCode tm (n x) (timeBound C d (n x)) (idx / 2)
      let b := decide (idx % 2 = 0)
      let cv := match g.1 with | .const c => if b then c else !c | _ => false
      decide (v x = if cv then tabOutWire k State C d (n x) else tabSink k State C d (n x)))
      encIn encBool Bs :=
    (budget_natEq hv (budget_ite hconstVal hout hsink)).of_enc_eq fun x => by
      simp [tabOutWire, tabSink, Monotone.railWire]
  have hbrNot : ComputableInSpace (fun x =>
      let idx := u x - (2 * n x + 1)
      let g := Tableau.gateCode tm (n x) (timeBound C d (n x)) (idx / 2)
      decide (v x = Monotone.railWire (!decide (idx % 2 = 0)) (g.2.getD 0 0)))
      encIn encBool Bs :=
    (budget_natEq hv hrxNB).of_enc_eq fun x => by
      have h0 (l : List ℕ) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl
      dsimp only; rw [h0]; simp [Monotone.railWire]
  have hbrAnd : ComputableInSpace (fun x =>
      let idx := u x - (2 * n x + 1)
      let g := Tableau.gateCode tm (n x) (timeBound C d (n x)) (idx / 2)
      let x0 := g.2.getD 0 0; let y0 := g.2.getD 1 0
      if decide (idx % 2 = 0) then
        decide (v x = Monotone.railWire true x0 ∨ v x = Monotone.railWire true y0)
      else decide (v x = if a x = 0 then Monotone.railWire false x0
        else Monotone.railWire false y0)) encIn encBool Bs :=
    (budget_ite hb (hbor (budget_natEq hv hrxT) (budget_natEq hv hryT))
      (budget_natEq hv (budget_ite ha0 hrxF hryF))).of_enc_eq fun x => by
      have h0 (l : List ℕ) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl
      have h1 (l : List ℕ) : l.getD 1 0 = l.tail.headD 0 := by rcases l with _ | ⟨_, _ | _⟩ <;> rfl
      dsimp only; rw [h0, h1]
      by_cases hb' : (u x - (2 * n x + 1)) % 2 = 0 <;>
        by_cases ha' : a x = 0 <;>
        simp [hb', ha', Monotone.railWire]
  have hbrOr : ComputableInSpace (fun x =>
      let idx := u x - (2 * n x + 1)
      let g := Tableau.gateCode tm (n x) (timeBound C d (n x)) (idx / 2)
      let x0 := g.2.getD 0 0; let y0 := g.2.getD 1 0
      if decide (idx % 2 = 0) then
        decide (v x = if a x = 0 then Monotone.railWire true x0 else Monotone.railWire true y0)
      else decide (v x = Monotone.railWire false x0 ∨ v x = Monotone.railWire false y0))
      encIn encBool Bs :=
    (budget_ite hb (budget_natEq hv (budget_ite ha0 hrxT hryT))
      (hbor (budget_natEq hv hrxF) (budget_natEq hv hryF))).of_enc_eq fun x => by
      have h0 (l : List ℕ) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl
      have h1 (l : List ℕ) : l.getD 1 0 = l.tail.headD 0 := by rcases l with _ | ⟨_, _ | _⟩ <;> rfl
      dsimp only; rw [h0, h1]
      by_cases hb' : (u x - (2 * n x + 1)) % 2 = 0 <;>
        by_cases ha' : a x = 0 <;>
        simp [hb', ha', Monotone.railWire]
  have hisConst := budget_finite (encC := encBool)
    (fun op : Boolean.Op => match op with | .const _ => true | _ => false) hop
  have hisNot := budget_finite (encC := encBool) (fun op : Boolean.Op => decide (op = .not)) hop
  have hisAnd := budget_finite (encC := encBool) (fun op : Boolean.Op => decide (op = .and)) hop
  have hgateBr : ComputableInSpace (fun x =>
      let idx := u x - (2 * n x + 1)
      let b := decide (idx % 2 = 0)
      let g := Tableau.gateCode tm (n x) (timeBound C d (n x)) (idx / 2)
      let x0 := g.2.getD 0 0; let y0 := g.2.getD 1 0
      match g.1 with
      | .const c => decide (v x = if (if b then c else !c) then tabOutWire k State C d (n x)
          else tabSink k State C d (n x))
      | .not => decide (v x = Monotone.railWire (!b) x0)
      | .and => if b then decide (v x = Monotone.railWire true x0 ∨ v x = Monotone.railWire true y0)
          else decide (v x = if a x = 0 then Monotone.railWire false x0
            else Monotone.railWire false y0)
      | .or => if b then decide (v x = if a x = 0 then Monotone.railWire true x0
            else Monotone.railWire true y0)
          else decide (v x = Monotone.railWire false x0 ∨ v x = Monotone.railWire false y0))
      encIn encBool Bs :=
    (budget_ite hisConst hbrConst
      (budget_ite hisNot hbrNot (budget_ite hisAnd hbrAnd hbrOr))).of_enc_eq fun x => by
        dsimp only
        rcases hgx : (Tableau.gateCode tm (n x) (timeBound C d (n x))
          ((u x - (2 * n x + 1)) / 2)).1 with c | _ | _ | _ <;> simp
  have hodd := budget_natEq (budget_natMod hu (budget_const (encB := encNat) 2))
    (budget_const (encB := encNat) 1)
  have hinVal := budget_ite hodd hbit (budget_finite (encC := encBool) (!·) hbit)
  have hinBr : ComputableInSpace (fun x =>
      let val := if u x % 2 = 1 then inBit x else !inBit x
      decide (v x = if val then tabOutWire k State C d (n x) else tabSink k State C d (n x)))
      encIn encBool Bs :=
    (budget_natEq hv (budget_ite hinVal hout hsink)).of_enc_eq fun x => by
      simp [tabOutWire, tabSink, Monotone.railWire]
  have hall := budget_ite (budget_natEq hu hsink) (budget_natEq hv hsink)
    (budget_ite (budget_natEq hu (budget_const 0)) (budget_natEq hv hout)
      (budget_ite (budget_natLt hu h2n1) hinBr hgateBr))
  refine hall.of_enc_eq fun x => ?_
  simp only [tabTransBit, tabSink, tabOutWire, Monotone.railWire, decide_eq_true_eq]
  rfl

/-- `dualTableauMDP tm C d` is computable in logarithmic space from raw inputs `w : List Bool`. -/
private theorem computableInLogSpace_dualTableauMDP :
    ComputableInLogSpace (dualTableauMDP tm C d) encBits encMDP := by
  open ComputableInSpace in
  let M := tabQueryMachine tm C d
  have hN_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
      (hn : ComputableInSpace n encIn encNat Bs) :
      ComputableInSpace (fun x => tabNumStates k State C d (n x)) encIn encNat Bs :=
    budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hn)
      (budget_natMul (budget_const 2)
        (numGates_inSpace (k := k) (State := State) (timeBound_inSpace C d hn))))
      (budget_const 2)
  have hout_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
      (hn : ComputableInSpace n encIn encNat Bs) :
      ComputableInSpace (fun x => tabOutWire k State C d (n x)) encIn encNat Bs :=
    budget_natAdd (budget_natMul (budget_const 2)
      (Tableau.outWire_inSpace (k := k) (State := State) (timeBound_inSpace C d hn) hn))
      (budget_const 1)
  have hquery : ComputableInSpace M.query encNat3 encNat fun s => (encNat3 s).length := by
    have hs : ComputableInSpace (fun s : ℕ × ℕ × ℕ => s) encNat3 encNat3
        fun s => (encNat3 s).length := of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
    have hp := fst' hs
    have hn := fst' (snd' hs)
    have hi := snd' (snd' hs)
    have hN := hN_inSpace hn
    have hu := budget_natDiv hi (budget_natMul (budget_const 2) hN)
    have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2)
      (budget_prod (budget_natLt (budget_const 0) hu)
        (budget_natLt hu (budget_natAdd (budget_natMul (budget_const 2) hn) (budget_const 1))))
    have hall := budget_ite (budget_natEq hp (budget_const 0)) hn
      (budget_ite (budget_natEq hp (budget_const 4))
        (budget_ite hcond (budget_natDiv (budget_natSub hu (budget_const 1)) (budget_const 2))
          (budget_const 0))
        (budget_const 0))
    refine hall.of_enc_eq fun s => ?_
    simp only [M, tabQueryMachine, decide_eq_true_eq, Bool.and_eq_true]
  have hnext : ComputableInSpace M.next (QueryMachine.encStateRead encNat3) encNat3
      fun p => (QueryMachine.encStateRead encNat3 p).length := by
    have hs : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Option Bool => p.1)
        (QueryMachine.encStateRead encNat3) encNat3
        fun p => (QueryMachine.encStateRead encNat3 p).length := fst _ _
    have ho : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Option Bool => p.2)
        (QueryMachine.encStateRead encNat3) (encOption encBool)
        fun p => (QueryMachine.encStateRead encNat3 p).length := snd _ _
    have hp := fst' hs
    have hn := fst' (snd' hs)
    have hi := snd' (snd' hs)
    have hN := hN_inSpace hn
    have h2NN := budget_natMul (budget_natMul (budget_const 2) hN) hN
    let Bs := fun p : (ℕ × ℕ × ℕ) × Option Bool => (QueryMachine.encStateRead encNat3 p).length
    have mk3 (a b c : (ℕ × ℕ × ℕ) × Option Bool → ℕ)
        (ha : ComputableInSpace a (QueryMachine.encStateRead encNat3) encNat Bs)
        (hb : ComputableInSpace b (QueryMachine.encStateRead encNat3) encNat Bs)
        (hc : ComputableInSpace c (QueryMachine.encStateRead encNat3) encNat Bs) :=
      budget_prod ha (budget_prod hb hc)
    have hall :=
      budget_ite (budget_natEq hp (budget_const 0))
        (budget_ite (budget_optionIsSome ho)
          (mk3 _ _ _ (budget_const 0) (budget_natSucc hn) (budget_const 0))
          (mk3 _ _ _ (budget_const 1) hn (budget_const 0)))
      (budget_ite (budget_natEq hp (budget_const 1))
        (budget_ite (budget_natLt hi hN)
          (mk3 _ _ _ (budget_const 1) hn (budget_natSucc hi))
          (mk3 _ _ _ (budget_const 2) hn (budget_const 0)))
      (budget_ite (budget_natEq hp (budget_const 2))
        (budget_ite (budget_natLt hi hN)
          (mk3 _ _ _ (budget_const 2) hn (budget_natSucc hi))
          (mk3 _ _ _ (budget_const 3) hn (budget_const 0)))
      (budget_ite (budget_natEq hp (budget_const 3))
        (budget_ite (budget_natLt hi hN)
          (mk3 _ _ _ (budget_const 3) hn (budget_natSucc hi))
          (mk3 _ _ _ (budget_const 4) hn (budget_const 0)))
      (budget_ite (budget_natEq hp (budget_const 4))
        (budget_ite (budget_natLt hi h2NN)
          (mk3 _ _ _ (budget_const 4) hn (budget_natSucc hi))
          (mk3 _ _ _ (budget_const 5) hn (budget_const 0)))
        (mk3 _ _ _ (budget_const 5) hn (budget_const 0))))))
    refine hall.of_enc_eq fun p => ?_
    simp only [M, tabQueryMachine, decide_eq_true_eq]
  have hemit : ComputableInSpace M.emit (QueryMachine.encStateRead encNat3) encBits
      fun p => (QueryMachine.encStateRead encNat3 p).length := by
    have hs : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Option Bool => p.1)
        (QueryMachine.encStateRead encNat3) encNat3
        fun p => (QueryMachine.encStateRead encNat3 p).length := fst _ _
    have ho : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Option Bool => p.2)
        (QueryMachine.encStateRead encNat3) (encOption encBool)
        fun p => (QueryMachine.encStateRead encNat3 p).length := snd _ _
    have hp := fst' hs
    have hn := fst' (snd' hs)
    have hi := snd' (snd' hs)
    have hN := hN_inSpace hn
    have hout := hout_inSpace hn
    have h2N := budget_natMul (budget_const 2) hN
    have h2NN := budget_natMul h2N hN
    have hu := budget_natDiv hi h2N
    have hrem := budget_natMod hi h2N
    have ha := budget_natDiv hrem hN
    have hv := budget_natMod hrem hN
    have hbit := budget_optionGetD false ho
    have hsingle {b : (ℕ × ℕ × ℕ) × Option Bool → Bool}
        (hb : ComputableInSpace b (QueryMachine.encStateRead encNat3) encBool
          fun p => (QueryMachine.encStateRead encNat3 p).length) :=
      budget_finite (encC := encBits) (fun x : Bool => [x]) hb
    have htb := tabTransBit_inSpace tm C d hn hu ha hv hbit
    have hall :=
      budget_ite (budget_natEq hp (budget_const 0)) (budget_const (encB := encBits) [])
      (budget_ite (budget_natEq hp (budget_const 1))
        (budget_ite (budget_natLt hi hN) (budget_const (encB := encBits) [true])
          (budget_const (encB := encBits) [false, true, true, false, true, false]))
      (budget_ite (budget_natEq hp (budget_const 2))
        (budget_ite (budget_natLt hi hN) (hsingle (budget_natEq hi hout))
          (budget_const (encB := encBits) []))
      (budget_ite (budget_natEq hp (budget_const 3))
        (budget_ite (budget_natLt hi hN) (hsingle (budget_natEq hi hout))
          (budget_const (encB := encBits) []))
      (budget_ite (budget_natEq hp (budget_const 4))
        (budget_ite (budget_natLt hi h2NN) (hsingle htb)
          (budget_const (encB := encBits) []))
        (budget_const (encB := encBits) [])))))
    refine hall.of_enc_eq fun p => ?_
    simp only [M, tabQueryMachine, decide_eq_true_eq]
  have hhalted : ComputableInSpace M.halted encNat3 encBool fun s => (encNat3 s).length :=
    budget_natEq (fst _ _) (budget_const 5)
  have hfinish : ComputableInSpace M.finish encNat3 encBits fun s => (encNat3 s).length :=
    budget_const (encB := encBits) []
  have hpoly : PolynomiallyBounded fun n => 2 * tabNumStates k State C d n *
      tabNumStates k State C d n := by
    have hg := polynomiallyBounded_numGates_timeBound (k := k) (State := State) C d
    simp only [tabNumStates]
    fun_prop
  obtain ⟨A, D, hAD⟩ := polynomiallyBounded_iff_le.mp hpoly
  have hsize : ∃ c, ∀ w : List Bool, ∀ t ≤ tabQueryTime k State C d w,
      (encNat3 (M.run w t)).length ≤ c * (Nat.log2 (encBits w).length + 1) := by
    let K := Nat.size (A + 6) + 2 * D + 1
    refine ⟨12 * K + 12, fun w t ht => ?_⟩
    have hrun := (run_tabQueryMachine_spec tm C d w).2.2.1 t ht
    have h1 : 1 ≤ (w.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle5 : (M.run w t).1 ≤ (A + 6) * (w.length + 1) ^ D := by nlinarith [hrun.1]
    have hlen : (M.run w t).2.1 ≤ (A + 6) * (w.length + 1) ^ D := by
      have h2 : w.length ≤ 2 * tabNumStates k State C d w.length *
          tabNumStates k State C d w.length := by
        have : w.length ≤ tabNumStates k State C d w.length := by simp [tabNumStates]; omega
        have : 1 ≤ tabNumStates k State C d w.length := by simp [tabNumStates]
        nlinarith
      have := hAD w.length; nlinarith [hrun.2.1]
    have hli : (M.run w t).2.2 ≤ (A + 6) * (w.length + 1) ^ D := by
      have := hAD w.length; nlinarith [hrun.2.2]
    have hb1 := length_encNat_le_of_le_mul_pow hle5
    have hb2 := length_encNat_le_of_le_mul_pow hlen
    have hb3 := length_encNat_le_of_le_mul_pow hli
    have hlog1 : 1 ≤ Nat.log2 w.length + 1 := Nat.le_add_left _ _
    have hlen3 : (encNat3 (M.run w t)).length =
        2 * (encNat (M.run w t).1).length + 1 +
          (2 * (encNat (M.run w t).2.1).length + 1 + (encNat (M.run w t).2.2).length) := by
      enc_len
    simp only [encBits_apply]
    rw [hlen3]
    dsimp only [K]
    nlinarith
  exact M.computableInLogSpace (encS := encNat3) hquery hnext hemit hhalted hfinish
    (tabQueryTime k State C d) (fun w => (run_tabQueryMachine_spec tm C d w).1)
    (fun w => (run_tabQueryMachine_spec tm C d w).2.1)
    (fun w => (run_tabQueryMachine_spec tm C d w).2.2.2) hsize

end TableauGadget

/-- Every problem in `P` reduces in logarithmic space to `BoundWeaklySync`. -/
theorem boundWeaklySync_logSpaceHard_P : LogSpaceHard @P encMDP BoundWeaklySync := by
  rintro α enc A ⟨f, ⟨t, _, ht, -, k, State, _, tm, htm⟩, hAf⟩
  have := Fintype.ofFinite State; classical
  obtain ⟨C, d, htle⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨fun a => dualTableauMDP tm C d (enc a),
    (computableInLogSpace_dualTableauMDP tm C d).comp
      (ComputableInLogSpace.of_eq (f := enc) (encMid := encBits) fun _ => rfl), fun a => ?_⟩
  rw [mem_boundWeaklySync_dualTableauMDP_iff, mem_dualTableauInstance_iff, hAf a, mem_CircuitValue]
  simp only [tableauInstance]; rw [CircuitValue.eval_tableau_of_computesFun tm C d htm htle]

/-- **P-Completeness of Boundedly Weakly Synchronizing on general MDPs**:
`BoundWeaklySync` is `P`-complete under logarithmic-space many-one reductions. -/
theorem boundWeaklySync_logSpaceComplete_P : LogSpaceComplete @P encMDP BoundWeaklySync :=
  ⟨boundWeaklySync_mem_P, boundWeaklySync_logSpaceHard_P⟩

/-- `BoundWeaklySync` lies in `NL` on general MDPs if and only if `P = NL` for every encoding. -/
theorem boundWeaklySync_mem_NL_iff_P_eq_NL :
    BoundWeaklySync ∈ NL encMDP ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NL enc :=
  ⟨fun hNL _ enc => Set.Subset.antisymm (boundWeaklySync_logSpaceHard_P.subset_NL hNL enc)
      NL_subset_P,
   fun hEq => hEq encMDP ▸ boundWeaklySync_mem_P⟩

end LogSpacePHardness

end Papers.arxiv_2204_12814
