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

public import Papers.arxiv_2204_12814.ComplexityDefs
public import CslibFrontier.Computability.Complexity.Classes.LogSpace

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reachability
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure
import CslibFrontier.Computability.Complexity.Problems.STCON
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.Header
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output
import CslibFrontier.Logics.FirstOrder.Encoding.Layout
import CslibFrontier.Logics.FirstOrder.Ordered.Problems.Reachability

/-!
# NL-Completeness of Eventually, Positive Weakly, and Markov-Chain Bounded Weakly Synchronizing

This module establishes the four `NL`-completeness results of Section 6.2 (Theorem 4 and Table 2)
of Doyen and van den Bogaard (`arXiv:2204.12814`):

* `PosEventSync` and `BoundEventSync` are `NL`-complete under logarithmic-space reductions on
  general MDPs (`encMDP`).
* `PosWeaklySync` is `NL`-complete under logarithmic-space reductions on general MDPs (`encMDP`)
  (under the exact reachable-cycle characterization of `AdversarialSync.lean`).
* `BoundWeaklySyncMC` (boundedly weakly synchronizing restricted to Markov chains, `encMC`) is
  `NL`-complete under logarithmic-space reductions. (On general MDPs, `BoundWeaklySync` is
  `P`-complete, established in `ComplexityP.lean`.)

## Main results

* `posEventSync_mem_NL`, `boundEventSync_mem_NL`, `posWeaklySync_mem_NL`,
  `boundWeaklySyncMC_mem_NL`: `NL` membership via `FO(TC)` queries over the marked transition graph.
* `posEventSync_logSpaceHard_NL`, `boundEventSync_logSpaceHard_NL`,
  `posWeaklySync_logSpaceHard_NL`, `boundWeaklySyncMC_logSpaceHard_NL`: `NL`-hardness via a
  unified logarithmic-space reduction from `STCON`.
* `posEventSync_logSpaceComplete_NL`, `boundEventSync_logSpaceComplete_NL`,
  `posWeaklySync_logSpaceComplete_NL`, `boundWeaklySyncMC_logSpaceComplete_NL`: `NL`-completeness
  of all four problems under logarithmic-space many-one reductions.
-/

open Cslib.Complexity Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered
open FirstOrder Language
open Turing Turing.MultiTapeTM Turing.CounterProgram Turing.CounterProgram.Instr
  Turing.CounterProgram.Expr

public section

namespace Papers.arxiv_2204_12814

section HardnessFromSTCON

/-- Transition entry of `ofSTCON_mc I`: `I.t` and sink `I.n` self-loop, and every other vertex
`q < I.n` transitions to its `I.adj`-neighbors plus sink `I.n`. -/
private def stconMCEntry (I : STCONInstance) (q q' : ℕ) : Bool :=
  if q = I.t.1 then decide (q' = I.t.1)
  else if q = I.n then decide (q' = I.n)
  else if q' = I.n then true
  else if h : q < I.n ∧ q' < I.n then I.adj ⟨q, h.1⟩ ⟨q', h.2⟩ else false

/-- Unified reduction from `STCONInstance` to `MCInstance`: `I.n + 1` states with sink `I.n`,
unique initial state `I.s`, unique target state `I.t` with sole self-loop `I.t → I.t`. -/
private def ofSTCON_mc (I : STCONInstance) : MCInstance where
  n := I.n + 1
  bitWidth := 1
  hn := Nat.succ_pos I.n
  hb := Nat.one_pos
  target q := decide (q.1 = I.t.1)
  initBits q _ := decide (q.1 = I.s.1)
  transBits q q' _ := stconMCEntry I q.1 q'.1
  hinit := ⟨⟨I.s.1, Nat.lt_succ_of_lt I.s.isLt⟩, 0, by simp⟩
  htrans q := by
    by_cases hqt : q.1 = I.t.1
    · exact ⟨⟨I.t.1, Nat.lt_succ_of_lt I.t.isLt⟩, 0, by simp [stconMCEntry, hqt]⟩
    · exact ⟨⟨I.n, Nat.lt_succ_self I.n⟩, 0, by simp [stconMCEntry, hqt]⟩

/-- Unified reduction from `STCONInstance` to `MDPInstance` (1-action embedding of `ofSTCON_mc`). -/
private def ofSTCON_mdp (I : STCONInstance) : MDPInstance := (ofSTCON_mc I).toMDPInstance

/-- Correctness of `ofSTCON_mc` for `BoundWeaklySyncMC`. -/
private theorem ofSTCON_mc_mem_boundWeaklySyncMC_iff (I : STCONInstance) :
    ofSTCON_mc I ∈ BoundWeaklySyncMC ↔ I ∈ STCON := by
  rw [mem_boundWeaklySyncMC_iff, mem_STCON]
  let s' : Fin (ofSTCON_mc I).n := ⟨I.s.1, Nat.lt_succ_of_lt I.s.isLt⟩
  let t' : Fin (ofSTCON_mc I).n := ⟨I.t.1, Nat.lt_succ_of_lt I.t.isLt⟩
  have hinit_iff : ∀ q : Fin (ofSTCON_mc I).n, q ∈ (ofSTCON_mc I).initDist.support ↔ q = s' := by
    intro q
    rw [(ofSTCON_mc I).mem_initDist_support_iff]
    simp only [ofSTCON_mc, decide_eq_true_eq, exists_const, s']
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have htgt_iff : ∀ q : Fin (ofSTCON_mc I).n, q ∈ (ofSTCON_mc I).targetSet ↔ q = t' := by
    intro q
    rw [(ofSTCON_mc I).mem_targetSet_iff]
    simp only [ofSTCON_mc, decide_eq_true_eq, t']
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hedge_iff : ∀ u v : Fin (ofSTCON_mc I).n,
      (ofSTCON_mc I).toMDP.uniformEdge u v ↔ stconMCEntry I u.1 v.1 = true := by
    intro u v; rw [MCInstance.uniformEdge_iff]; simp [ofSTCON_mc]
  have ht_only : ∀ v : Fin (ofSTCON_mc I).n, (ofSTCON_mc I).toMDP.uniformEdge t' v → v = t' := by
    intro v hv
    rw [hedge_iff] at hv
    exact Fin.ext (by simpa [stconMCEntry, t'] using hv)
  have hsink_only : ∀ u v : Fin (ofSTCON_mc I).n,
      u.1 = I.n → (ofSTCON_mc I).toMDP.uniformEdge u v → v.1 = I.n := by
    intro u v hu hv
    rw [hedge_iff] at hv
    simpa [stconMCEntry, hu, Nat.ne_of_gt I.t.isLt] using hv
  constructor
  · rintro ⟨q₀, hq₀, q, hqT, hpath, _⟩
    rw [hinit_iff] at hq₀; subst hq₀
    rw [htgt_iff] at hqT; subst hqT
    have hback : ∀ u : Fin (ofSTCON_mc I).n,
        Relation.ReflTransGen (ofSTCON_mc I).toMDP.uniformEdge u t' →
        ∀ hu : u.1 < I.n, Relation.ReflTransGen I.Adj ⟨u.1, hu⟩ I.t := by
      intro u hut hu
      induction hut using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head x y hxy hyt ih =>
        by_cases hxt : x.1 = I.t.1
        · rw [show (⟨x.1, hu⟩ : Fin I.n) = I.t from Fin.ext hxt]
        · have hyn : y.1 < I.n := by
            by_contra hyge
            have hyeq : y.1 = I.n := by have := y.isLt; change y.1 < I.n + 1 at this; omega
            have hstay : ∀ z, Relation.ReflTransGen (ofSTCON_mc I).toMDP.uniformEdge y z →
                z.1 = I.n := by
              intro z hyz
              induction hyz with
              | refl => exact hyeq
              | tail _ hstep ih' => exact hsink_only _ _ ih' hstep
            exact Nat.ne_of_lt I.t.isLt (hstay t' hyt)
          rw [hedge_iff] at hxy
          have hadj : I.Adj ⟨x.1, hu⟩ ⟨y.1, hyn⟩ := by
            simpa [stconMCEntry, hxt, Nat.ne_of_lt hu, Nat.ne_of_lt hyn, hu, hyn,
              STCONInstance.Adj] using hxy
          exact Relation.ReflTransGen.head hadj (ih hyn)
    exact hback s' hpath I.s.isLt
  · intro hst
    refine ⟨s', (hinit_iff s').mpr rfl, t', (htgt_iff t').mpr rfl, ?_, ?_⟩
    · have hlift : ∀ x : Fin I.n, Relation.ReflTransGen I.Adj x I.t →
          Relation.ReflTransGen (ofSTCON_mc I).toMDP.uniformEdge
            ⟨x.1, Nat.lt_succ_of_lt x.isLt⟩ t' := by
        intro x hxt
        induction hxt using Relation.ReflTransGen.head_induction_on with
        | refl => exact .refl
        | @head u v huv hvt ih =>
          by_cases hut : u.1 = I.t.1
          · rw [show (⟨u.1, Nat.lt_succ_of_lt u.isLt⟩ : Fin (ofSTCON_mc I).n) = t' from
              Fin.ext hut]
          · have hstep : (ofSTCON_mc I).toMDP.uniformEdge ⟨u.1, Nat.lt_succ_of_lt u.isLt⟩
                ⟨v.1, Nat.lt_succ_of_lt v.isLt⟩ := by
              rw [hedge_iff]
              simpa [stconMCEntry, hut, Nat.ne_of_lt u.isLt, Nat.ne_of_lt v.isLt, u.isLt,
                v.isLt, STCONInstance.Adj] using huv
            exact Relation.ReflTransGen.head hstep ih
      exact hlift I.s hst
    · intro u htu
      have hut : u = t' := by
        induction htu with
        | refl => rfl
        | tail _ hstep ih => subst ih; exact ht_only _ hstep
      rw [hut]

/-- On `ofSTCON_mdp I`, `PosEventSync`, `BoundEventSync`, and `PosWeaklySync` all coincide with
`I ∈ STCON`. -/
private theorem ofSTCON_mdp_mem_iff (I : STCONInstance) :
    (ofSTCON_mdp I ∈ PosEventSync ↔ I ∈ STCON) ∧
    (ofSTCON_mdp I ∈ BoundEventSync ↔ I ∈ STCON) ∧
    (ofSTCON_mdp I ∈ PosWeaklySync ↔ I ∈ STCON) := by
  have hmc := ofSTCON_mc_mem_boundWeaklySyncMC_iff I
  have hpe_imp : ofSTCON_mdp I ∈ PosEventSync → I ∈ STCON := by
    intro hpe
    rw [mem_posEventSync_iff] at hpe
    obtain ⟨q₀, hq₀, q, hqT, hpath⟩ := hpe
    rw [← hmc, mem_boundWeaklySyncMC_iff]
    have hq₀' : q₀ ∈ (ofSTCON_mc I).initDist.support :=
      ((ofSTCON_mc I).mem_initDist_support_iff_toMDPInstance q₀).mpr hq₀
    have hqT' : q ∈ (ofSTCON_mc I).targetSet :=
      ((ofSTCON_mc I).mem_targetSet_iff_toMDPInstance q).mpr hqT
    have hpath' : Relation.ReflTransGen (ofSTCON_mc I).toMDP.uniformEdge q₀ q :=
      Relation.ReflTransGen.mono
        (fun u v huv => ((ofSTCON_mc I).uniformEdge_iff_toMDPInstance u v).mpr huv) _ _ hpath
    refine ⟨q₀, hq₀', q, hqT', hpath', fun u hqu => ?_⟩
    have hqt : q.1 = I.t.1 := by
      have h' := ((ofSTCON_mc I).mem_targetSet_iff q).mp hqT'
      simpa [ofSTCON_mc] using h'
    have hstay : ∀ z, Relation.ReflTransGen (ofSTCON_mc I).toMDP.uniformEdge q z → z = q := by
      intro z hqz
      induction hqz with
      | refl => rfl
      | @tail y z _ hstep ih =>
        subst ih
        rw [MCInstance.uniformEdge_iff] at hstep
        have : z.1 = I.t.1 := by simpa [ofSTCON_mc, stconMCEntry, hqt] using hstep
        exact Fin.ext (this.trans hqt.symm)
    rw [hstay u hqu]
    exact .refl
  have hst_pw : I ∈ STCON → ofSTCON_mdp I ∈ PosWeaklySync := by
    intro hst
    obtain ⟨q₀, hq₀, q, hqT, hpath, _⟩ := (mem_boundWeaklySyncMC_iff _).mp (hmc.mpr hst)
    rw [mem_posWeaklySync_iff]
    have hpath' : Relation.ReflTransGen (ofSTCON_mdp I).toMDP.uniformEdge q₀ q :=
      Relation.ReflTransGen.mono
        (fun u v huv => ((ofSTCON_mc I).uniformEdge_iff_toMDPInstance u v).mp huv) _ _ hpath
    have hqt : q.1 = I.t.1 := by
      rw [(ofSTCON_mc I).mem_targetSet_iff] at hqT
      simpa [ofSTCON_mc] using hqT
    have hloop : (ofSTCON_mdp I).toMDP.uniformEdge q q := by
      change (ofSTCON_mc I).toMDPInstance.toMDP.uniformEdge q q
      rw [← (ofSTCON_mc I).uniformEdge_iff_toMDPInstance, MCInstance.uniformEdge_iff]
      simp [ofSTCON_mc, stconMCEntry, hqt]
    exact ⟨q₀, ((ofSTCON_mc I).mem_initDist_support_iff_toMDPInstance q₀).mp hq₀, q, q,
      ((ofSTCON_mc I).mem_targetSet_iff_toMDPInstance q).mp hqT, hpath', .single hloop, .refl⟩
  have hpw_pe : ofSTCON_mdp I ∈ PosWeaklySync → ofSTCON_mdp I ∈ PosEventSync := by
    intro hpw
    rw [mem_posWeaklySync_iff] at hpw
    rw [mem_posEventSync_iff]
    obtain ⟨q₀, hq₀, v, q, hqT, hxv, _, hvq⟩ := hpw
    exact ⟨q₀, hq₀, q, hqT, hxv.trans hvq⟩
  refine ⟨⟨hpe_imp, fun h => hpw_pe (hst_pw h)⟩, ?_, ⟨fun h => hpe_imp (hpw_pe h), hst_pw⟩⟩
  rw [← posEventSync_eq_boundEventSync]
  exact ⟨hpe_imp, fun h => hpw_pe (hst_pw h)⟩

section STCONWriter

/-- Counter program computing `ofSTCON_mc : STCONInstance → MCInstance` in logarithmic space.
Registers: `0 = n`, `1 = s`, `2 = t`, `3 = q`, `4 = q'`, `5 = n + 1`. -/
private def stconToMCWriter : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    [assign 5 (add (reg 0) (const 1)) 7],
    forCode 7 3 (reg 5) 10 11,
    [emit true 9, emit false 12, emit true 13, emit false 14],
    forCode 14 3 (reg 5) 17 21,
    [lt (reg 3) (reg 2) 19 18,
     lt (reg 2) (reg 3) 19 20,
     emit false 16,
     emit true 16],
    forCode 21 3 (reg 5) 24 28,
    [lt (reg 3) (reg 1) 26 25,
     lt (reg 1) (reg 3) 26 27,
     emit false 23,
     emit true 23],
    forCode 28 3 (reg 5) 31 44,
    forCode 31 4 (reg 5) 34 30,
    [lt (reg 3) (reg 2) 38 35,
     lt (reg 2) (reg 3) 38 36,
     lt (reg 4) (reg 2) 42 37,
     lt (reg 2) (reg 4) 42 43,
     lt (reg 3) (reg 0) 40 39,
     lt (reg 4) (reg 0) 42 43,
     lt (reg 4) (reg 0) 41 43,
     read (add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3))
       (add (mul (reg 3) (reg 0)) (reg 4))) 43 42 42,
     emit false 33,
     emit true 33,
     halt List.nil]
  ]
  registers := 6

private theorem bounded6 {B a₀ a₁ a₂ a₃ a₄ a₅ : ℕ}
    (h₀ : a₀ ≤ B) (h₁ : a₁ ≤ B) (h₂ : a₂ ≤ B) (h₃ : a₃ ≤ B) (h₄ : a₄ ≤ B) (h₅ : a₅ ≤ B) :
    ∀ x ∈ [a₀, a₁, a₂, a₃, a₄, a₅], x ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem reachesOut_eq_branch_mc {P : CounterProgram} {w : List Bool} {B l r₁ r₂ neq eq : ℕ}
    (h₁ : P.instr l = lt (reg r₁) (reg r₂) neq (l + 1))
    (h₂ : P.instr (l + 1) = lt (reg r₂) (reg r₁) neq eq)
    {regs : List ℕ} (hb : ∀ z ∈ regs, z ≤ B) :
    P.ReachesOut w (P.Active B) (l, regs)
      (if regs.getD r₁ 0 = regs.getD r₂ 0 then eq else neq, regs) [] := by
  refine ReachesOut.lt h₁ hb ?_
  by_cases hlt : regs.getD r₁ 0 < regs.getD r₂ 0
  · simp only [eval_reg, hlt, ↓reduceIte, show regs.getD r₁ 0 ≠ regs.getD r₂ 0 by omega]
    exact ReachesOut.refl _
  · simp only [eval_reg, hlt, ↓reduceIte]
    refine ReachesOut.lt h₂ hb ?_
    by_cases hgt : regs.getD r₂ 0 < regs.getD r₁ 0
    · simp only [eval_reg, hgt, ↓reduceIte, show regs.getD r₁ 0 ≠ regs.getD r₂ 0 by omega]
      exact ReachesOut.refl _
    · simp only [eval_reg, show regs.getD r₁ 0 = regs.getD r₂ 0 by omega, lt_irrefl, ↓reduceIte]
      exact ReachesOut.refl _

private theorem ofFn_fin_eq_map_range {n : ℕ} (f : Fin n → Bool) (g : ℕ → Bool)
    (hg : ∀ i : Fin n, f i = g i.1) : List.ofFn f = (List.range n).map g := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact hg ⟨i, by simpa using hi⟩

private theorem flatMap_finRange_ofFn_one {n : ℕ} (f : Fin n → Fin 1 → Bool) (g : ℕ → Bool)
    (hg : ∀ i : Fin n, f i 0 = g i.1) :
    ((List.finRange n).flatMap fun i => List.ofFn (f i)) = (List.range n).map g := by
  have h1 : ∀ l : List (Fin n),
      (l.flatMap fun i => List.ofFn (f i)) = l.map fun i => f i 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, List.map_cons, ih]; simp [List.ofFn_succ]
  rw [h1]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
  exact hg ⟨i, by simpa using hi⟩

private theorem flatMap_finRange2_ofFn_one {n : ℕ} (f : Fin n → Fin n → Fin 1 → Bool)
    (g : ℕ → ℕ → Bool) (hg : ∀ i j : Fin n, f i j 0 = g i.1 j.1) :
    ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => List.ofFn (f i j)) =
      (List.range n).flatMap fun u => (List.range n).map (g u) := by
  have hr : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← hr, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [hr]
  exact flatMap_finRange_ofFn_one (f i) (g i.1) fun j => hg i j

/-- `ofSTCON_mc` is computable in logarithmic space. -/
private theorem computableInLogSpace_ofSTCON_mc :
    ComputableInLogSpace ofSTCON_mc encSTCON encMC := by
  refine stconToMCWriter.computableInLogSpace_of_reachesOut 1 fun I => ?_
  simp only [encSTCON_apply, pow_one]
  set B := I.encode.length + 1
  let R := stconToMCWriter.ReachesOut I.encode (stconToMCWriter.Active B)
  let st (q q' : ℕ) : List ℕ := [I.n, (I.s : ℕ), (I.t : ℕ), q, q', I.n + 1]
  have hlen := I.length_encode
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hB : I.n + 1 ≤ B := by dsimp [B]; omega
  have hreg : ∀ {q q' : ℕ}, q ≤ I.n + 1 → q' ≤ I.n + 1 → ∀ z ∈ st q q', z ≤ B := fun hq hq' =>
    bounded6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhead : R (0, [0, 0, 0, 0, 0, 0]) (6, [I.n, I.s, I.t, 0, 0, 0]) [] :=
    I.reachesOut_headerCode (P := stconToMCWriter) (B := B)
      (codeAt_of_prefix ⟨_, rfl⟩) (by omega) (rest := [0, 0, 0]) (by simp)
  have hset5 : R (6, [I.n, I.s, I.t, 0, 0, 0]) (7, st 0 0) [] :=
    ReachesOut.assign (show stconToMCWriter.instr 6 = _ from rfl)
      (bounded6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (ReachesOut.refl _)
  have hcode7 : stconToMCWriter.CodeAt 7 (forCode 7 3 (reg 5) 10 11) := codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨_, hones, rfl, -⟩ := reachesOut_forCode (w := I.encode) (N := I.n + 1)
    (o := fun _ => [true]) hcode7 (fun q regs => regs = st q 0 ∧ q ≤ I.n + 1) hB
    (by rintro q regs ⟨rfl, hq⟩; exact ⟨rfl, rfl, by simp [st], hreg hq (Nat.zero_le _)⟩)
    (by
      rintro q hq regs ⟨rfl, -⟩
      exact ⟨_, ReachesOut.emit (show stconToMCWriter.instr 10 = _ from rfl)
        (hreg hq.le (Nat.zero_le _)) (ReachesOut.refl _), rfl, hreg hq.le (Nat.zero_le _),
        by simp [st], by omega⟩)
    (st 0 0) (hreg (Nat.zero_le _) (Nat.zero_le _)) ⟨by simp [st], by omega⟩
  rw [List.flatMap_def, List.map_const', List.length_range,
    List.flatten_replicate_singleton] at hones
  have hhdr_end : R (11, st (I.n + 1) 0) (14, st (I.n + 1) 0) [false, true, false] :=
    ReachesOut.emit (show stconToMCWriter.instr 11 = _ from rfl) (hreg le_rfl (Nat.zero_le _)) <|
    ReachesOut.emit (show stconToMCWriter.instr 12 = _ from rfl) (hreg le_rfl (Nat.zero_le _)) <|
    ReachesOut.emit (show stconToMCWriter.instr 13 = _ from rfl) (hreg le_rfl (Nat.zero_le _))
      (ReachesOut.refl _)
  have hcode14 : stconToMCWriter.CodeAt 14 (forCode 14 3 (reg 5) 17 21) := codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨_, htgt, rfl, -⟩ := reachesOut_forCode (w := I.encode) (N := I.n + 1)
    (o := fun q => [decide (q = I.t.1)]) hcode14 (fun q regs => regs = st q 0 ∧ q ≤ I.n + 1) hB
    (by rintro q regs ⟨rfl, hq⟩; exact ⟨rfl, rfl, by simp [st], hreg hq (Nat.zero_le _)⟩)
    (by
      rintro q hq regs ⟨rfl, -⟩
      have hb := hreg hq.le (Nat.zero_le _)
      have hbr := reachesOut_eq_branch_mc (P := stconToMCWriter) (w := I.encode) (l := 17)
        (r₁ := 3) (r₂ := 2) (neq := 19) (eq := 20) rfl rfl hb
      simp only [st, List.getD_cons_zero, List.getD_cons_succ] at hbr
      refine ⟨_, ?_, rfl, hb, by simp [st], by omega⟩
      by_cases hqt : q = I.t.1
      · have hcond : (if q = I.t.1 then 20 else 19) = 20 := by simp [hqt]
        rw [hcond] at hbr
        simpa [hqt] using hbr.trans
          (ReachesOut.emit (show stconToMCWriter.instr 20 = _ from rfl) hb (ReachesOut.refl _))
      · have hcond : (if q = I.t.1 then 20 else 19) = 19 := by simp [hqt]
        rw [hcond] at hbr
        simpa [hqt] using hbr.trans
          (ReachesOut.emit (show stconToMCWriter.instr 19 = _ from rfl) hb (ReachesOut.refl _)))
    (st (I.n + 1) 0) (hreg le_rfl (Nat.zero_le _)) ⟨by simp [st], by omega⟩
  rw [← List.map_eq_flatMap] at htgt
  have hcode21 : stconToMCWriter.CodeAt 21 (forCode 21 3 (reg 5) 24 28) := codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨_, hini, rfl, -⟩ := reachesOut_forCode (w := I.encode) (N := I.n + 1)
    (o := fun q => [decide (q = I.s.1)]) hcode21 (fun q regs => regs = st q 0 ∧ q ≤ I.n + 1) hB
    (by rintro q regs ⟨rfl, hq⟩; exact ⟨rfl, rfl, by simp [st], hreg hq (Nat.zero_le _)⟩)
    (by
      rintro q hq regs ⟨rfl, -⟩
      have hb := hreg hq.le (Nat.zero_le _)
      have hbr := reachesOut_eq_branch_mc (P := stconToMCWriter) (w := I.encode) (l := 24)
        (r₁ := 3) (r₂ := 1) (neq := 26) (eq := 27) rfl rfl hb
      simp only [st, List.getD_cons_zero, List.getD_cons_succ] at hbr
      refine ⟨_, ?_, rfl, hb, by simp [st], by omega⟩
      by_cases hqs : q = I.s.1
      · have hcond : (if q = I.s.1 then 27 else 26) = 27 := by simp [hqs]
        rw [hcond] at hbr
        simpa [hqs] using hbr.trans
          (ReachesOut.emit (show stconToMCWriter.instr 27 = _ from rfl) hb (ReachesOut.refl _))
      · have hcond : (if q = I.s.1 then 27 else 26) = 26 := by simp [hqs]
        rw [hcond] at hbr
        simpa [hqs] using hbr.trans
          (ReachesOut.emit (show stconToMCWriter.instr 26 = _ from rfl) hb (ReachesOut.refl _)))
    (st (I.n + 1) 0) (hreg le_rfl (Nat.zero_le _)) ⟨by simp [st], by omega⟩
  rw [← List.map_eq_flatMap] at hini
  have hentry : ∀ {q q' : ℕ}, q < I.n + 1 → q' < I.n + 1 →
      R (34, st q q') (33, st q q') [stconMCEntry I q q'] := by
    intro q q' hq hq'
    have hb := hreg hq.le hq'.le
    have hzero : R (42, st q q') (33, st q q') [false] :=
      ReachesOut.emit (show stconToMCWriter.instr 42 = _ from rfl) hb (ReachesOut.refl _)
    have hone : R (43, st q q') (33, st q q') [true] :=
      ReachesOut.emit (show stconToMCWriter.instr 43 = _ from rfl) hb (ReachesOut.refl _)
    have h34 := reachesOut_eq_branch_mc (P := stconToMCWriter) (w := I.encode) (l := 34)
      (r₁ := 3) (r₂ := 2) (neq := 38) (eq := 36) rfl rfl hb
    have h36 := reachesOut_eq_branch_mc (P := stconToMCWriter) (w := I.encode) (l := 36)
      (r₁ := 4) (r₂ := 2) (neq := 42) (eq := 43) rfl rfl hb
    simp only [st, List.getD_cons_zero, List.getD_cons_succ] at h34 h36
    by_cases hqt : q = I.t.1
    · have hcond : (if q = I.t.1 then 36 else 38) = 36 := by simp [hqt]
      rw [hcond] at h34
      refine h34.trans ?_
      by_cases hq't : q' = I.t.1
      · have hc2 : (if q' = I.t.1 then 43 else 42) = 43 := by simp [hq't]
        rw [hc2] at h36; simpa [stconMCEntry, hqt, hq't] using h36.trans hone
      · have hc2 : (if q' = I.t.1 then 43 else 42) = 42 := by simp [hq't]
        rw [hc2] at h36; simpa [stconMCEntry, hqt, hq't] using h36.trans hzero
    · have hcond : (if q = I.t.1 then 36 else 38) = 38 := by simp [hqt]
      rw [hcond] at h34
      refine h34.trans (ReachesOut.lt (show stconToMCWriter.instr 38 = _ from rfl) hb ?_)
      simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ]
      by_cases hqlt : q < I.n
      · simp only [hqlt, ↓reduceIte]
        refine ReachesOut.lt (show stconToMCWriter.instr 40 = _ from rfl) hb ?_
        simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ]
        by_cases hq'lt : q' < I.n
        · simp only [hq'lt, ↓reduceIte]
          refine ReachesOut.read (show stconToMCWriter.instr 41 = _ from rfl) hb ?_
          simp only [eval_add, eval_mul, eval_reg, eval_const, List.getD_cons_zero,
            List.getD_cons_succ, I.getElem?_encode_matrix hqlt hq'lt]
          have he : stconMCEntry I q q' = I.adj ⟨q, hqlt⟩ ⟨q', hq'lt⟩ := by
            simp [stconMCEntry, hqt, Nat.ne_of_lt hqlt, Nat.ne_of_lt hq'lt, hqlt, hq'lt]
          rw [he]
          cases I.adj ⟨q, hqlt⟩ ⟨q', hq'lt⟩ <;> simp only [readLabel]
          · exact hzero
          · exact hone
        · simp only [hq'lt, ↓reduceIte]
          have hq'n : q' = I.n := by omega
          simpa [stconMCEntry, hqt, Nat.ne_of_lt hqlt, hq'n] using hone
      · simp only [hqlt, ↓reduceIte]
        have hqn : q = I.n := by omega
        refine ReachesOut.lt (show stconToMCWriter.instr 39 = _ from rfl) hb ?_
        simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ]
        by_cases hq'lt : q' < I.n
        · simp only [hq'lt, ↓reduceIte]
          have hne : stconMCEntry I q q' = false := by
            simp [stconMCEntry, hqn, Nat.ne_of_gt I.t.isLt, Nat.ne_of_lt hq'lt]
          simpa [hne] using hzero
        · simp only [hq'lt, ↓reduceIte]
          have hq'n : q' = I.n := by omega
          have htr : stconMCEntry I q q' = true := by
            simp [stconMCEntry, hqn, Nat.ne_of_gt I.t.isLt, hq'n]
          simpa [htr] using hone
  have hcode28 : stconToMCWriter.CodeAt 28 (forCode 28 3 (reg 5) 31 44) := codeAt_of_prefix ⟨_, rfl⟩
  have hcode31 : stconToMCWriter.CodeAt 31 (forCode 31 4 (reg 5) 34 30) := codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨_, htrans, x, rfl, -, hx⟩ := reachesOut_forCode (w := I.encode) (N := I.n + 1)
    (o := fun q => (List.range (I.n + 1)).map (stconMCEntry I q)) hcode28
    (fun q regs => ∃ x, regs = st q x ∧ q ≤ I.n + 1 ∧ x ≤ I.n + 1) hB
    (by rintro q regs ⟨x, rfl, hq, hx⟩; exact ⟨rfl, rfl, by simp [st], hreg hq hx⟩)
    (by
      rintro q hq regs ⟨x, rfl, -, hx⟩
      obtain ⟨_, hrow, rfl, -⟩ := reachesOut_forCode (w := I.encode) (N := I.n + 1)
        (o := fun q' => [stconMCEntry I q q']) hcode31
        (fun q' regs => regs = st q q' ∧ q' ≤ I.n + 1) hB
        (by rintro q' regs ⟨rfl, hq'⟩; exact ⟨rfl, rfl, by simp [st], hreg hq.le hq'⟩)
        (by
          rintro q' hq' regs ⟨rfl, -⟩
          exact ⟨_, hentry hq hq', rfl, hreg hq.le hq'.le, by simp [st], by omega⟩)
        (st q x) (hreg hq.le hx) ⟨by simp [st], by omega⟩
      refine ⟨_, ?_, rfl, hreg hq.le le_rfl, I.n + 1, by simp [st], by omega, le_rfl⟩
      rwa [← List.map_eq_flatMap] at hrow)
    (st (I.n + 1) 0) (hreg le_rfl (Nat.zero_le _)) ⟨0, by simp [st], by omega, by omega⟩
  have hchain := hhead.trans <| hset5.trans <| hones.trans <| hhdr_end.trans <|
    htgt.trans <| hini.trans htrans
  refine ⟨(44, st (I.n + 1) x), _, [], hchain, rfl, ?_, hreg le_rfl hx⟩
  rw [encMC_apply, MCInstance.encode_eq]
  have ht_eq : List.ofFn (ofSTCON_mc I).target =
      (List.range (I.n + 1)).map (fun q => decide (q = I.t.1)) :=
    ofFn_fin_eq_map_range (ofSTCON_mc I).target _ fun _ => rfl
  have hi_eq : ((List.finRange (ofSTCON_mc I).n).flatMap fun q =>
      List.ofFn ((ofSTCON_mc I).initBits q)) =
      (List.range (I.n + 1)).map (fun q => decide (q = I.s.1)) :=
    flatMap_finRange_ofFn_one (ofSTCON_mc I).initBits _ fun _ => rfl
  have htr_eq : ((List.finRange (ofSTCON_mc I).n).flatMap fun q =>
      (List.finRange (ofSTCON_mc I).n).flatMap fun q' =>
        List.ofFn ((ofSTCON_mc I).transBits q q')) =
      (List.range (I.n + 1)).flatMap fun q => (List.range (I.n + 1)).map (stconMCEntry I q) :=
    flatMap_finRange2_ofFn_one (ofSTCON_mc I).transBits (stconMCEntry I) fun _ _ => rfl
  rw [ht_eq, hi_eq, htr_eq]
  simp only [ofSTCON_mc, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    List.replicate_one]

/-- `ofSTCON_mdp` is computable in logarithmic space. -/
private theorem computableInLogSpace_ofSTCON_mdp :
    ComputableInLogSpace ofSTCON_mdp encSTCON encMDP :=
  MCInstance.computableInLogSpace_toMDPInstance.comp computableInLogSpace_ofSTCON_mc

/-- `BoundWeaklySyncMC` is `NL`-hard under logarithmic-space reductions. -/
theorem boundWeaklySyncMC_logSpaceHard_NL : LogSpaceHard NL encMC BoundWeaklySyncMC :=
  STCON.logSpaceHard.trans
    ⟨ofSTCON_mc, computableInLogSpace_ofSTCON_mc,
      fun I => (ofSTCON_mc_mem_boundWeaklySyncMC_iff I).symm⟩

/-- `PosEventSync` is `NL`-hard under logarithmic-space reductions. -/
theorem posEventSync_logSpaceHard_NL : LogSpaceHard NL encMDP PosEventSync :=
  STCON.logSpaceHard.trans
    ⟨ofSTCON_mdp, computableInLogSpace_ofSTCON_mdp, fun I => (ofSTCON_mdp_mem_iff I).1.symm⟩

/-- `BoundEventSync` is `NL`-hard under logarithmic-space reductions. -/
theorem boundEventSync_logSpaceHard_NL : LogSpaceHard NL encMDP BoundEventSync :=
  STCON.logSpaceHard.trans
    ⟨ofSTCON_mdp, computableInLogSpace_ofSTCON_mdp, fun I => (ofSTCON_mdp_mem_iff I).2.1.symm⟩

/-- `PosWeaklySync` is `NL`-hard under logarithmic-space reductions. -/
theorem posWeaklySync_logSpaceHard_NL : LogSpaceHard NL encMDP PosWeaklySync :=
  STCON.logSpaceHard.trans
    ⟨ofSTCON_mdp, computableInLogSpace_ofSTCON_mdp, fun I => (ofSTCON_mdp_mem_iff I).2.2.symm⟩

end STCONWriter

end HardnessFromSTCON

section MembershipViaFOTC

private theorem transGen_iff_exists_step_reflTrans {α : Type*} {r : α → α → Prop} {a b : α} :
    Relation.TransGen r a b ↔ ∃ c, r a c ∧ Relation.ReflTransGen r c b := by
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single hab => exact ⟨b, hab, .refl⟩
    | @head x y hxy _ ih =>
      obtain ⟨c, hyc, hcb⟩ := ih
      exact ⟨y, hxy, Relation.ReflTransGen.head hyc hcb⟩
  · rintro ⟨c, hac, hcb⟩
    induction hcb with
    | refl => exact .single hac
    | tail _ hstep ih => exact .tail ih hstep

/-- Underlying marked uniform-transition graph of an MDP instance, padded to size `N = max I.n 2`
for `Cslib.Logic.FO.Ordered.stGraphVocabulary`. -/
private def toGraphStruct (I : MDPInstance) : EncodedStructure :=
  let N := max I.n 2
  let adj : List Bool := (List.range N).flatMap fun v => (List.range N).map fun u =>
    if h : u < I.n ∧ v < I.n then
      (List.finRange I.m).any fun a => (List.finRange I.bitWidth).any fun k =>
        I.transBits ⟨u, h.1⟩ a ⟨v, h.2⟩ k
    else false
  let src : List Bool := (List.range N).map fun u =>
    if h : u < I.n then (List.finRange I.bitWidth).any fun k => I.initBits ⟨u, h⟩ k else false
  let tgt : List Bool := (List.range N).map fun u =>
    if h : u < I.n then I.target ⟨u, h⟩ else false
  (N, [adj, src, tgt])

/-- Helper: `toGraphStruct I` is well-formed for `stGraphVocabulary` and has size `≥ 2`. -/
private theorem toGraphStruct_wellFormed (I : MDPInstance) :
    stGraphVocabulary.WellFormed (toGraphStruct I) ∧ 2 ≤ (toGraphStruct I).1 := by
  refine ⟨⟨rfl, fun ⟨idx, hidx⟩ => ?_⟩, le_max_right I.n 2⟩
  match idx, hidx with
  | 0, h0 =>
    rw [show stGraphVocabulary.arity ⟨0, h0⟩ = 2 from rfl]
    simp [toGraphStruct, List.length_flatMap, List.map_const', sq]
  | 1, h1 =>
    rw [show stGraphVocabulary.arity ⟨1, h1⟩ = 1 from rfl]; simp [toGraphStruct]
  | 2, h2 =>
    rw [show stGraphVocabulary.arity ⟨2, h2⟩ = 1 from rfl]; simp [toGraphStruct]

private theorem toGraphStruct_decoded_rels (I : MDPInstance) :
    let a := toGraphStruct I
    let M := decoded stGraphVocabulary a (toGraphStruct_wellFormed I).2
    (∀ u v : M, Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![u, v] ↔
      ∃ (hu : u.1 < I.n) (hv : v.1 < I.n), I.toMDP.uniformEdge ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∧
    (∀ u : M, Language.Structure.RelMap (L := stGraphLanguage) (.inr .source) ![u] ↔
      ∃ hu : u.1 < I.n, (⟨u.1, hu⟩ : Fin I.n) ∈ I.initDist.support) ∧
    (∀ u : M, Language.Structure.RelMap (L := stGraphLanguage) (.inr .target) ![u] ↔
      ∃ hu : u.1 < I.n, (⟨u.1, hu⟩ : Fin I.n) ∈ I.targetSet) := by
  intro a M
  set N := max I.n 2
  have hMsize : M.size = N := rfl
  have htuple1 (x : M) : tupleIndex ![x] = x.1 := by simp [tupleIndex_apply]
  have htuple2 (x y : M) : tupleIndex ![x, y] = y.1 * N + x.1 := by
    simp [tupleIndex_apply, Fin.sum_univ_two, Nat.add_comm, hMsize]
  refine ⟨fun u v => ?_, fun u => ?_, fun u => ?_⟩
  · change (a.2.getD 0 []).getD (tupleIndex ![u, v]) false = true ↔ _
    rw [htuple2]
    let rowFn (x : ℕ) : List Bool := (List.range N).map fun y =>
      if h : y < I.n ∧ x < I.n then
        (List.finRange I.m).any fun act => (List.finRange I.bitWidth).any fun k =>
          I.transBits ⟨y, h.1⟩ act ⟨x, h.2⟩ k
      else false
    have hget : (a.2.getD 0 []).getD (v.1 * N + u.1) false =
        (if h : u.1 < I.n ∧ v.1 < I.n then
          (List.finRange I.m).any fun act => (List.finRange I.bitWidth).any fun k =>
            I.transBits ⟨u.1, h.1⟩ act ⟨v.1, h.2⟩ k
        else false) := by
      have hvN : v.1 < N := hMsize ▸ v.isLt
      have huN : u.1 < N := hMsize ▸ u.isLt
      have hvlt : v.1 < (List.range N).length := by simp [hvN]
      have hsp : List.range N =
          (List.range N).take v.1 ++ v.1 :: (List.range N).drop (v.1 + 1) := by
        conv_lhs => rw [← List.take_append_drop v.1 (List.range N)]
        rw [List.drop_eq_getElem_cons hvlt]; simp
      have htl : (((List.range N).take v.1).flatMap rowFn).length = v.1 * N := by
        rw [List.length_flatMap]
        have hm : (((List.range N).take v.1).map fun x => (rowFn x).length) =
            List.replicate v.1 N :=
          List.ext_getElem (by simp [Nat.le_of_lt hvN]) fun _ _ _ => by simp [rowFn]
        rw [hm, List.sum_replicate, smul_eq_mul]
      change ((List.range N).flatMap rowFn).getD (v.1 * N + u.1) false = _
      rw [hsp, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), htl, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [rowFn, huN])]
      simp [rowFn, huN]
    rw [hget]
    split_ifs with h
    · simp only [List.any_eq_true, List.mem_finRange, true_and]
      exact ⟨fun he => ⟨h.1, h.2, (I.uniformEdge_iff _ _).mpr he⟩,
        fun ⟨_, _, he⟩ => (I.uniformEdge_iff _ _).mp he⟩
    · simp only [false_iff]
      rintro ⟨hu, hv, _⟩; exact h ⟨hu, hv⟩
  · change (a.2.getD 1 []).getD (tupleIndex ![u]) false = true ↔ _
    rw [htuple1]
    have hget : (a.2.getD 1 []).getD u.1 false =
        if h : u.1 < I.n then (List.finRange I.bitWidth).any fun k => I.initBits ⟨u.1, h⟩ k
        else false := by
      have huN : u.1 < max I.n 2 := u.isLt
      simp [a, toGraphStruct, List.getD_eq_getElem?_getD, huN]
    rw [hget]
    split_ifs with hu
    · simp only [List.any_eq_true, List.mem_finRange, true_and]
      exact ⟨fun hk => ⟨hu, (I.mem_initDist_support_iff _).mpr hk⟩,
        fun ⟨_, hk⟩ => (I.mem_initDist_support_iff _).mp hk⟩
    · simp only [false_iff]
      rintro ⟨h, _⟩; exact hu h
  · change (a.2.getD 2 []).getD (tupleIndex ![u]) false = true ↔ _
    rw [htuple1]
    have hget : (a.2.getD 2 []).getD u.1 false =
        if h : u.1 < I.n then I.target ⟨u.1, h⟩ else false := by
      have huN : u.1 < max I.n 2 := u.isLt
      simp [a, toGraphStruct, List.getD_eq_getElem?_getD, huN]
    rw [hget]
    split_ifs with hu
    · exact ⟨fun ht => ⟨hu, (I.mem_targetSet_iff _).mpr ht⟩,
        fun ⟨_, ht⟩ => (I.mem_targetSet_iff _).mp ht⟩
    · simp only [false_iff]
      rintro ⟨h, _⟩; exact hu h

/-- Reachability inside `decoded stGraphVocabulary (toGraphStruct I)` agrees with reachability
in `I.toMDP.uniformEdge` on vertices `< I.n`, and never leaves `{u | u.1 < I.n}`. -/
private theorem toGraphStruct_reach_iff (I : MDPInstance) :
    let M := decoded stGraphVocabulary (toGraphStruct I) (toGraphStruct_wellFormed I).2
    let E : M → M → Prop :=
      fun x y => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![x, y]
    (∀ u v : M, u.1 < I.n → Relation.ReflTransGen E u v → v.1 < I.n) ∧
    (∀ (u v : Fin I.n),
      Relation.ReflTransGen E
        ⟨u.1, lt_of_lt_of_le u.isLt (show I.n ≤ M.size from le_max_left I.n 2)⟩
        ⟨v.1, lt_of_lt_of_le v.isLt (show I.n ≤ M.size from le_max_left I.n 2)⟩ ↔
      Relation.ReflTransGen I.toMDP.uniformEdge u v) := by
  intro M E
  have hrel := (toGraphStruct_decoded_rels I).1
  refine ⟨fun u v hu huv => ?_, fun u v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · induction huv with
    | refl => exact hu
    | tail _ hstep _ => exact ((hrel _ _).mp hstep).2.1
  · have hgen : ∀ x y : M, Relation.ReflTransGen E x y →
        ∀ (hx : x.1 < I.n) (hy : y.1 < I.n),
          Relation.ReflTransGen I.toMDP.uniformEdge ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
      intro x y hxy hx hy
      induction hxy with
      | refl => exact .refl
      | tail _ hwy ih =>
        obtain ⟨hw, _, hedge⟩ := (hrel _ _).mp hwy
        exact Relation.ReflTransGen.tail (ih hw) hedge
    exact hgen _ _ h u.isLt v.isLt
  · induction h with
    | refl => exact .refl
    | @tail w z _ hwz ih =>
      exact Relation.ReflTransGen.tail ih ((hrel _ _).mpr ⟨w.isLt, z.isLt, hwz⟩)

/-- `toGraphStruct I` satisfies `STReach` iff `I ∈ PosEventSync`. -/
private theorem toGraphStruct_mem_STReach_iff (I : MDPInstance) :
    toGraphStruct I ∈ STReach.encodedLanguage stGraphVocabulary ↔ I ∈ PosEventSync := by
  have ⟨hwf, hge2⟩ := toGraphStruct_wellFormed I
  change (stGraphVocabulary.WellFormed (toGraphStruct I) ∧
    ∃ h : 2 ≤ (toGraphStruct I).1, decoded stGraphVocabulary (toGraphStruct I) h ∈ STReach) ↔
      I ∈ PosEventSync
  simp only [hwf, true_and]
  have hex : (∃ h : 2 ≤ (toGraphStruct I).1,
      decoded stGraphVocabulary (toGraphStruct I) h ∈ STReach) ↔
      decoded stGraphVocabulary (toGraphStruct I) hge2 ∈ STReach :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hge2, h⟩⟩
  rw [hex, mem_STReach, mem_posEventSync_iff]
  have ⟨_, hsrc, htgt⟩ := toGraphStruct_decoded_rels I
  have ⟨_, hrt⟩ := toGraphStruct_reach_iff I
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    obtain ⟨hs', hsi⟩ := (hsrc s).mp hs
    obtain ⟨ht', htt⟩ := (htgt t).mp ht
    exact ⟨⟨s.1, hs'⟩, hsi, ⟨t.1, ht'⟩, htt, (hrt ⟨s.1, hs'⟩ ⟨t.1, ht'⟩).mp hst⟩
  · rintro ⟨q₀, hq₀, q, hqT, hpath⟩
    exact ⟨⟨q₀.1, lt_of_lt_of_le q₀.isLt (le_max_left I.n 2)⟩,
      ⟨q.1, lt_of_lt_of_le q.isLt (le_max_left I.n 2)⟩,
      (hsrc _).mpr ⟨q₀.isLt, hq₀⟩, (htgt _).mpr ⟨q.isLt, hqT⟩, (hrt q₀ q).mpr hpath⟩

/-! ### FO(TC) queries for `PosWeaklySync` and `BoundWeaklySyncMC` -/

private def adjAtom {α : Type} (t₁ t₂ : (language stGraphLanguage).Term α) :
    Operator.Formula (language stGraphLanguage) TC.shape [] α :=
  .ofFO (Relations.formula₂
    ((LHom.sumInl : stGraphLanguage →ᴸ language stGraphLanguage).onRelation (.inl .adj)) t₁ t₂)

private def srcAtom {α : Type} (t : (language stGraphLanguage).Term α) :
    Operator.Formula (language stGraphLanguage) TC.shape [] α :=
  .ofFO (Relations.formula₁
    ((LHom.sumInl : stGraphLanguage →ᴸ language stGraphLanguage).onRelation (.inr .source)) t)

private def tgtAtom {α : Type} (t : (language stGraphLanguage).Term α) :
    Operator.Formula (language stGraphLanguage) TC.shape [] α :=
  .ofFO (Relations.formula₁
    ((LHom.sumInl : stGraphLanguage →ᴸ language stGraphLanguage).onRelation (.inr .target)) t)

private def tcAdj {α : Type} (t₁ t₂ : (language stGraphLanguage).Term α) :
    Operator.Formula (language stGraphLanguage) TC.shape [] α :=
  TC.tc (adjAtom (.var (.inr 0)) (.var (.inr 1))) (TC.pair ![t₁] ![t₂])

private theorem realize_tcAdj {α : Type} (M : Ordered.Structure stGraphLanguage)
    (v : α → Fin M.size) (t₁ t₂ : (language stGraphLanguage).Term α) :
    (tcAdj t₁ t₂).Realize (M := M) TC.interpretation Operator.RelEnv.empty v ↔
      Relation.ReflTransGen
        (fun x y : M => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![x, y])
        (t₁.realize v) (t₂.realize v) := by
  have hedge (us ws : Fin 1 → Fin M.size) :
      (adjAtom (.var (.inr (0 : Fin (2 * 1)))) (.var (.inr (1 : Fin (2 * 1))))).Realize (M := M)
        TC.interpretation Operator.RelEnv.empty (Sum.elim v (TC.pair us ws)) ↔
      Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![us 0, ws 0] := by
    simp only [adjAtom, Operator.Formula.realize_ofFO, Formula.realize_rel₂]; rfl
  rw [tcAdj, TC.realize_tc_pair]
  constructor
  · intro h
    have hgen : ∀ a b : Fin 1 → Fin M.size,
        Relation.ReflTransGen
          (fun us ws => (adjAtom (.var (.inr (0 : Fin (2 * 1))))
            (.var (.inr (1 : Fin (2 * 1))))).Realize (M := M) TC.interpretation
            Operator.RelEnv.empty (Sum.elim v (TC.pair us ws))) a b →
        Relation.ReflTransGen
          (fun x y : M => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![x, y])
          (a 0) (b 0) := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hstep ih => exact .tail ih ((hedge _ _).mp hstep)
    simpa using hgen _ _ h
  · intro h
    have hlift : ∀ x y : Fin M.size,
        Relation.ReflTransGen
          (fun a b : M => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![a, b])
          x y →
        Relation.ReflTransGen
          (fun us ws => (adjAtom (.var (.inr (0 : Fin (2 * 1))))
            (.var (.inr (1 : Fin (2 * 1))))).Realize (M := M) TC.interpretation
            Operator.RelEnv.empty (Sum.elim v (TC.pair us ws)))
          (fun _ => x) (fun _ => y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hstep ih => exact .tail ih ((hedge _ _).mpr hstep)
    have h1 : (fun i : Fin 1 => (![t₁] i).realize v) = fun _ => t₁.realize v := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    have h2 : (fun i : Fin 1 => (![t₂] i).realize v) = fun _ => t₂.realize v := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    rw [h1, h2]
    exact hlift _ _ h

/-- Ordered query for positive weakly synchronizing: `∃ x v w y, src x ∧ tgt y ∧ x →* v ∧
E v w ∧ w →* v ∧ v →* y`. -/
private def PosWeaklyQuery : Query stGraphLanguage :=
  {M | ∃ x v w y : M,
    Language.Structure.RelMap (L := stGraphLanguage) (.inr .source) ![x] ∧
    Language.Structure.RelMap (L := stGraphLanguage) (.inr .target) ![y] ∧
    Relation.ReflTransGen
      (fun a b : M => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![a, b]) x v ∧
    Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![v, w] ∧
    Relation.ReflTransGen
      (fun a b : M => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![a, b]) w v ∧
    Relation.ReflTransGen
      (fun a b : M => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![a, b]) v y}

private def posWeaklySentence :
    Operator.Formula (language stGraphLanguage) TC.shape [] Empty :=
  .ex (.ex (.ex (.ex
    (.conj (srcAtom (.var (some (some (some none)))))
      (.conj (tgtAtom (.var none))
        (.conj (tcAdj (.var (some (some (some none)))) (.var (some (some none))))
          (.conj (adjAtom (.var (some (some none))) (.var (some none)))
            (.conj (tcAdj (.var (some none)) (.var (some (some none))))
              (tcAdj (.var (some (some none))) (.var none))))))))))

private theorem posWeaklyQuery_mem_NL :
    PosWeaklyQuery.encodedLanguage stGraphVocabulary ∈ NL encStructure := by
  refine TCModelChecker.encodedLanguage_mem_NL stGraphVocabulary
    (φ := posWeaklySentence) fun M => ?_
  simp only [PosWeaklyQuery, Set.mem_ofPred_eq, posWeaklySentence, Operator.Formula.Realize,
    realize_tcAdj, srcAtom, tgtAtom, adjAtom, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var]
  rfl

private theorem toGraphStruct_mem_posWeaklyQuery_iff (I : MDPInstance) :
    toGraphStruct I ∈ PosWeaklyQuery.encodedLanguage stGraphVocabulary ↔ I ∈ PosWeaklySync := by
  have ⟨hwf, hge2⟩ := toGraphStruct_wellFormed I
  change (stGraphVocabulary.WellFormed (toGraphStruct I) ∧
    ∃ h : 2 ≤ (toGraphStruct I).1,
      decoded stGraphVocabulary (toGraphStruct I) h ∈ PosWeaklyQuery) ↔ I ∈ PosWeaklySync
  simp only [hwf, true_and]
  have hex : (∃ h : 2 ≤ (toGraphStruct I).1,
      decoded stGraphVocabulary (toGraphStruct I) h ∈ PosWeaklyQuery) ↔
      decoded stGraphVocabulary (toGraphStruct I) hge2 ∈ PosWeaklyQuery :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hge2, h⟩⟩
  rw [hex, mem_posWeaklySync_iff]
  have ⟨hadj, hsrc, htgt⟩ := toGraphStruct_decoded_rels I
  have ⟨_, hrt⟩ := toGraphStruct_reach_iff I
  constructor
  · rintro ⟨x, v, w, y, hx, hy, hxv, hvw, hwv, hvy⟩
    obtain ⟨hx', hxi⟩ := (hsrc x).mp hx
    obtain ⟨hy', hyt⟩ := (htgt y).mp hy
    obtain ⟨hv', hw', hvw'⟩ := (hadj v w).mp hvw
    refine ⟨⟨x.1, hx'⟩, hxi, ⟨v.1, hv'⟩, ⟨y.1, hy'⟩, hyt,
      (hrt ⟨x.1, hx'⟩ ⟨v.1, hv'⟩).mp hxv, ?_, (hrt ⟨v.1, hv'⟩ ⟨y.1, hy'⟩).mp hvy⟩
    exact transGen_iff_exists_step_reflTrans.mpr
      ⟨⟨w.1, hw'⟩, hvw', (hrt ⟨w.1, hw'⟩ ⟨v.1, hv'⟩).mp hwv⟩
  · rintro ⟨q₀, hq₀, v, q, hqT, hxv, hvv, hvq⟩
    obtain ⟨w, hvw, hwv⟩ := transGen_iff_exists_step_reflTrans.mp hvv
    refine ⟨⟨q₀.1, lt_of_lt_of_le q₀.isLt (le_max_left I.n 2)⟩,
      ⟨v.1, lt_of_lt_of_le v.isLt (le_max_left I.n 2)⟩,
      ⟨w.1, lt_of_lt_of_le w.isLt (le_max_left I.n 2)⟩,
      ⟨q.1, lt_of_lt_of_le q.isLt (le_max_left I.n 2)⟩,
      (hsrc _).mpr ⟨q₀.isLt, hq₀⟩, (htgt _).mpr ⟨q.isLt, hqT⟩,
      (hrt q₀ v).mpr hxv, (hadj _ _).mpr ⟨v.isLt, w.isLt, hvw⟩,
      (hrt w v).mpr hwv, (hrt v q).mpr hvq⟩

/-- Ordered query for Markov-chain boundedly weakly synchronizing: `∃ x q, src x ∧ tgt q ∧
x →* q ∧ ∀ u, q →* u → u →* q`. -/
private def BoundWeaklyMCQuery : Query stGraphLanguage :=
  {M | ∃ x q : M,
    Language.Structure.RelMap (L := stGraphLanguage) (.inr .source) ![x] ∧
    Language.Structure.RelMap (L := stGraphLanguage) (.inr .target) ![q] ∧
    Relation.ReflTransGen
      (fun a b : M => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![a, b]) x q ∧
    ¬ ∃ u : M,
      Relation.ReflTransGen
        (fun a b : M => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![a, b]) q u ∧
      ¬ Relation.ReflTransGen
        (fun a b : M => Language.Structure.RelMap (L := stGraphLanguage) (.inl .adj) ![a, b]) u q}

private def boundWeaklyMCSentence :
    Operator.Formula (language stGraphLanguage) TC.shape [] Empty :=
  .ex (.ex
    (.conj (srcAtom (.var (some none)))
      (.conj (tgtAtom (.var none))
        (.conj (tcAdj (.var (some none)) (.var none))
          (.neg (.ex (.conj (tcAdj (.var (some none)) (.var none))
            (.neg (tcAdj (.var none) (.var (some none)))))))))))

private theorem boundWeaklyMCQuery_mem_NL :
    BoundWeaklyMCQuery.encodedLanguage stGraphVocabulary ∈ NL encStructure := by
  refine TCModelChecker.encodedLanguage_mem_NL stGraphVocabulary
    (φ := boundWeaklyMCSentence) fun M => ?_
  simp only [BoundWeaklyMCQuery, Set.mem_ofPred_eq, boundWeaklyMCSentence,
    Operator.Formula.Realize, realize_tcAdj, srcAtom, tgtAtom, Formula.realize_rel₁,
    Term.realize_var]
  rfl

private theorem toGraphStruct_mem_boundWeaklyMCQuery_iff (I : MCInstance) :
    toGraphStruct I.toMDPInstance ∈ BoundWeaklyMCQuery.encodedLanguage stGraphVocabulary ↔
      I ∈ BoundWeaklySyncMC := by
  have ⟨hwf, hge2⟩ := toGraphStruct_wellFormed I.toMDPInstance
  change (stGraphVocabulary.WellFormed (toGraphStruct I.toMDPInstance) ∧
    ∃ h : 2 ≤ (toGraphStruct I.toMDPInstance).1,
      decoded stGraphVocabulary (toGraphStruct I.toMDPInstance) h ∈ BoundWeaklyMCQuery) ↔
      I ∈ BoundWeaklySyncMC
  simp only [hwf, true_and]
  have hex : (∃ h : 2 ≤ (toGraphStruct I.toMDPInstance).1,
      decoded stGraphVocabulary (toGraphStruct I.toMDPInstance) h ∈ BoundWeaklyMCQuery) ↔
      decoded stGraphVocabulary (toGraphStruct I.toMDPInstance) hge2 ∈ BoundWeaklyMCQuery :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hge2, h⟩⟩
  rw [hex, mem_boundWeaklySyncMC_iff]
  have ⟨_, hsrc, htgt⟩ := toGraphStruct_decoded_rels I.toMDPInstance
  have ⟨hstay, hrt⟩ := toGraphStruct_reach_iff I.toMDPInstance
  have hmc_rt : ∀ u v : Fin I.n,
      Relation.ReflTransGen I.toMDPInstance.toMDP.uniformEdge u v ↔
        Relation.ReflTransGen I.toMDP.uniformEdge u v := fun u v =>
    ⟨Relation.ReflTransGen.mono (fun x y h => (I.uniformEdge_iff_toMDPInstance x y).mpr h) u v,
     Relation.ReflTransGen.mono (fun x y h => (I.uniformEdge_iff_toMDPInstance x y).mp h) u v⟩
  constructor
  · rintro ⟨x, q, hx, hq, hxq, hnobad⟩
    obtain ⟨hx', hxi⟩ := (hsrc x).mp hx
    obtain ⟨hq', hqt⟩ := (htgt q).mp hq
    refine ⟨⟨x.1, hx'⟩, (I.mem_initDist_support_iff_toMDPInstance _).mpr hxi,
      ⟨q.1, hq'⟩, (I.mem_targetSet_iff_toMDPInstance _).mpr hqt,
      (hmc_rt _ _).mp ((hrt ⟨x.1, hx'⟩ ⟨q.1, hq'⟩).mp hxq), fun u hqu => ?_⟩
    by_contra hnot
    apply hnobad
    refine ⟨⟨u.1, lt_of_lt_of_le u.isLt (le_max_left I.n 2)⟩,
      (hrt ⟨q.1, hq'⟩ u).mpr ((hmc_rt _ _).mpr hqu), fun huq =>
        hnot ((hmc_rt _ _).mp ((hrt u ⟨q.1, hq'⟩).mp huq))⟩
  · rintro ⟨q₀, hq₀, q, hqT, hpath, hbot⟩
    refine ⟨⟨q₀.1, lt_of_lt_of_le q₀.isLt (le_max_left I.n 2)⟩,
      ⟨q.1, lt_of_lt_of_le q.isLt (le_max_left I.n 2)⟩,
      (hsrc _).mpr ⟨q₀.isLt, (I.mem_initDist_support_iff_toMDPInstance q₀).mp hq₀⟩,
      (htgt _).mpr ⟨q.isLt, (I.mem_targetSet_iff_toMDPInstance q).mp hqT⟩,
      (hrt q₀ q).mpr ((hmc_rt q₀ q).mpr hpath), ?_⟩
    rintro ⟨u, hqu, hnot⟩
    have hu' : u.1 < I.n := hstay _ u q.isLt hqu
    have hqu_mc := (hmc_rt q ⟨u.1, hu'⟩).mp ((hrt q ⟨u.1, hu'⟩).mp hqu)
    exact hnot ((hrt ⟨u.1, hu'⟩ q).mpr ((hmc_rt ⟨u.1, hu'⟩ q).mpr (hbot ⟨u.1, hu'⟩ hqu_mc)))

/-! ### Counter program computing `toGraphStruct : MDPInstance → EncodedStructure` -/

section StructWriter

/-- Counter program computing `toGraphStruct : MDPInstance → EncodedStructure` in logarithmic
space. Registers: `0 = n`, `1 = m`, `2 = b`, `3 = N`, `4 = v/u`, `5 = u`, `6 = a`, `7 = k`,
`8 = hdr`. -/
private def mdpToStructWriter : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    [assign 8 (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) 7,
     lt (reg 0) (const 2) 8 9,
     assign 3 (const 2) 10,
     assign 3 (reg 0) 10],
    forCode 10 4 (reg 3) 13 15,
    [emit true 14, emit true 12, emit false 16],
    forCode 16 4 (reg 3) 19 34,
    forCode 19 5 (reg 3) 22 18,
    [emit true 23,
     lt (reg 4) (reg 0) 24 32,
     lt (reg 5) (reg 0) 25 32],
    forCode 25 6 (reg 1) 28 32,
    forCode 28 7 (reg 2) 31 27,
    [read (add (add (add (reg 8) (reg 0)) (mul (reg 0) (reg 2)))
       (add (mul (add (mul (add (mul (reg 5) (reg 1)) (reg 6)) (reg 0)) (reg 4)) (reg 2))
         (reg 7))) 33 30 30,
     emit false 21,
     emit true 21,
     emit false 35],
    forCode 35 4 (reg 3) 38 46,
    [emit true 39,
     lt (reg 4) (reg 0) 40 44],
    forCode 40 7 (reg 2) 43 44,
    [read (add (add (reg 8) (reg 0)) (add (mul (reg 4) (reg 2)) (reg 7))) 45 42 42,
     emit false 37,
     emit true 37,
     emit false 47],
    forCode 47 4 (reg 3) 50 55,
    [emit true 51,
     lt (reg 4) (reg 0) 52 53,
     read (add (reg 8) (reg 4)) 54 53 53,
     emit false 49,
     emit true 49,
     emit false 56,
     halt List.nil]
  ]
  registers := 9

private theorem bounded9 {B a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℕ}
    (h₀ : a₀ ≤ B) (h₁ : a₁ ≤ B) (h₂ : a₂ ≤ B) (h₃ : a₃ ≤ B) (h₄ : a₄ ≤ B)
    (h₅ : a₅ ≤ B) (h₆ : a₆ ≤ B) (h₇ : a₇ ≤ B) (h₈ : a₈ ≤ B) :
    ∀ x ∈ [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈], x ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem frame_eq_flatMap_append (w : List Bool) :
    frame w = w.flatMap (fun b => [true, b]) ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [frame]

private theorem reachesOut_mdpHeader (I : MDPInstance) {P : CounterProgram} {B : ℕ}
    (hP : P.CodeAt 0 (STCONInstance.headerCode 0)) {rest : List ℕ}
    (hB : I.n + I.m + I.bitWidth + 3 ≤ B) (hrest : ∀ r ∈ rest, r ≤ B) :
    P.ReachesOut I.encode (P.Active B) (0, 0 :: 0 :: 0 :: rest)
      (6, I.n :: I.m :: I.bitWidth :: rest) [] := by
  have hi (i : ℕ) (h : i < 6) := hP i (by simpa [STCONInstance.headerCode] using h)
  have hbd {x y z : ℕ} (hx : x ≤ I.n) (hy : y ≤ I.m) (hz : z ≤ I.bitWidth) :
      ∀ r ∈ x :: y :: z :: rest, r ≤ B := by
    simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, hrest⟩ <;> omega
  have hn := reachesOut_count (w := I.encode) (B := B) (n := I.n) (u := 0) (c := 0)
    (fun j => j :: 0 :: 0 :: rest) (hi 0 (by omega)) (hi 1 (by omega)) (fun _ _ => by simp)
    (fun j hj => hbd hj (by omega) (by omega))
    (fun j hj => by simp [I.getElem?_encode_n hj.le, hj])
    (by simp [I.getElem?_encode_n le_rfl]) 0 (Nat.zero_le _)
  have hm := reachesOut_count (w := I.encode) (B := B) (n := I.m) (u := 1) (c := 2)
    (fun j => I.n :: j :: 0 :: rest) (hi 2 (by omega)) (hi 3 (by omega)) (fun _ _ => by simp)
    (fun j hj => hbd le_rfl hj (by omega))
    (fun j hj => by simp [I.getElem?_encode_m hj.le, hj])
    (by simp [I.getElem?_encode_m le_rfl]) 0 (Nat.zero_le _)
  have hb := reachesOut_count (w := I.encode) (B := B) (n := I.bitWidth) (u := 2) (c := 4)
    (fun j => I.n :: I.m :: j :: rest) (hi 4 (by omega)) (hi 5 (by omega)) (fun _ _ => by simp)
    (fun j hj => hbd le_rfl le_rfl hj)
    (fun j hj => by
      have hidx : I.n + 1 + I.m + 1 + j = I.n + I.m + 2 + j := by omega
      simp [hidx, I.getElem?_encode_bitWidth hj.le, hj])
    (by
      have hidx : I.n + 1 + I.m + 1 + I.bitWidth = I.n + I.m + 2 + I.bitWidth := by omega
      simp [hidx, I.getElem?_encode_bitWidth le_rfl]) 0 (Nat.zero_le _)
  exact (hn.trans (hm.trans hb)).of_eq rfl

/-- `toGraphStruct` is computable in logarithmic space. -/
private theorem computableInLogSpace_toGraphStruct :
    ComputableInLogSpace toGraphStruct encMDP encStructure := by
  refine mdpToStructWriter.computableInLogSpace_of_reachesOut 1 fun I => ?_
  simp only [encMDP_apply, pow_one]
  set N := max I.n 2
  set hdr := I.n + I.m + I.bitWidth + 3
  set B := I.encode.length + 1
  let R := mdpToStructWriter.ReachesOut I.encode (mdpToStructWriter.Active B)
  let st (r3 r4 r5 r6 r7 : ℕ) : List ℕ := [I.n, I.m, I.bitWidth, r3, r4, r5, r6, r7, hdr]
  have em : ∀ {l l' : ℕ} {b : Bool} {rs : List ℕ},
      mdpToStructWriter.instr l = emit b l' → (∀ z ∈ rs, z ≤ B) → R (l, rs) (l', rs) [b] :=
    fun hi hb => ReachesOut.emit hi hb (ReachesOut.refl _)
  have asgn : ∀ {l r l' : ℕ} {e : Expr} {rs : List ℕ},
      mdpToStructWriter.instr l = assign r e l' → (∀ z ∈ rs, z ≤ B) →
      R (l, rs) (l', rs.set r (e.eval rs)) [] :=
    fun hi hb => ReachesOut.assign hi hb (ReachesOut.refl _)
  have hlen := I.length_encode
  have hNle : N ≤ B := by dsimp [N, B]; omega
  have hhdrle : hdr ≤ B := by dsimp [hdr, B]; omega
  have hreg : ∀ {r3 r4 r5 r6 r7 : ℕ}, r3 ≤ N → r4 ≤ N → r5 ≤ N → r6 ≤ I.m → r7 ≤ I.bitWidth →
      ∀ z ∈ st r3 r4 r5 r6 r7, z ≤ B := fun h3 h4 h5 h6 h7 =>
    bounded9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hhdrle
  -- 0..9: header, hdr, N
  have hhead : R (0, [0, 0, 0, 0, 0, 0, 0, 0, 0]) (6, [I.n, I.m, I.bitWidth, 0, 0, 0, 0, 0,
    0]) [] :=
    reachesOut_mdpHeader I (P := mdpToStructWriter) (B := B)
      (codeAt_of_prefix ⟨_, rfl⟩) hhdrle (rest := [0, 0, 0, 0, 0, 0]) (by simp)
  have h6 : R (6, [I.n, I.m, I.bitWidth, 0, 0, 0, 0, 0, 0]) (7, st 0 0 0 0 0) [] :=
    ReachesOut.assign (show mdpToStructWriter.instr 6 = _ from rfl)
      (bounded9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (ReachesOut.refl _)
  have h7 : R (7, st 0 0 0 0 0) (10, st N 0 0 0 0) [] := by
    have hb0 := hreg (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    refine ReachesOut.lt (show mdpToStructWriter.instr 7 = _ from rfl) hb0 ?_
    simp only [st, eval_reg, eval_const, List.getD_cons_zero]
    by_cases hlt : I.n < 2
    · have hN2 : N = 2 := max_eq_right (by omega)
      simp only [hlt, ↓reduceIte]
      refine ReachesOut.assign (show mdpToStructWriter.instr 8 = _ from rfl) hb0 ?_
      simpa [st, hN2] using ReachesOut.refl _
    · have hNn : N = I.n := max_eq_left (by omega)
      simp only [hlt, ↓reduceIte]
      refine ReachesOut.assign (show mdpToStructWriter.instr 9 = _ from rfl) hb0 ?_
      simpa [st, hNn] using ReachesOut.refl _
  -- 10..15: frame (1^N)
  have hcode10 : mdpToStructWriter.CodeAt 10 (forCode 10 4 (reg 3) 13 15) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨_, hframeN, rfl, -⟩ := reachesOut_forCode (w := I.encode) (N := N)
    (o := fun _ => [true, true]) hcode10
    (fun r4 regs => regs = st N r4 0 0 0 ∧ r4 ≤ N) hNle
    (by
      rintro r4 regs ⟨rfl, hr4⟩
      exact ⟨rfl, rfl, by simp [st],
        hreg le_rfl hr4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩)
    (by
      rintro r4 hr4 regs ⟨rfl, -⟩
      have hb := hreg le_rfl hr4.le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      exact ⟨_, ReachesOut.emit (show mdpToStructWriter.instr 13 = _ from rfl) hb <|
        ReachesOut.emit (show mdpToStructWriter.instr 14 = _ from rfl) hb (ReachesOut.refl _),
        rfl, hb, by simp [st], by omega⟩)
    (st N 0 0 0 0) (hreg le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ⟨by simp [st], by omega⟩
  have h15 : R (15, st N N 0 0 0) (16, st N N 0 0 0) [false] :=
    ReachesOut.emit (show mdpToStructWriter.instr 15 = _ from rfl)
      (hreg le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) (ReachesOut.refl _)
  -- 16..34: frame adjTable
  let adjEntry (v u : ℕ) : Bool :=
    if h : u < I.n ∧ v < I.n then
      (List.finRange I.m).any fun a => (List.finRange I.bitWidth).any fun k =>
        I.transBits ⟨u, h.1⟩ a ⟨v, h.2⟩ k
    else false
  have hadj_scan_k : ∀ {v u a : ℕ} (hv : v < I.n) (hu : u < I.n) (ha : a < I.m) (k₀ : ℕ)
      (hk₀ : k₀ ≤ I.bitWidth),
      ∃ k' ≤ I.bitWidth,
        R (29, st N v u a k₀)
          (if ∃ k : Fin I.bitWidth, k₀ ≤ k.1 ∧ I.transBits ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ k = true
            then 33 else 27, st N v u a k') [] := by
    intro v u a hv hu ha k₀ hk₀
    have hvN : v ≤ N := le_trans hv.le (le_max_left I.n 2)
    have huN : u ≤ N := le_trans hu.le (le_max_left I.n 2)
    induction hdiff : I.bitWidth - k₀ generalizing k₀ with
    | zero =>
      have hkeq : k₀ = I.bitWidth := by omega
      subst hkeq
      refine ⟨I.bitWidth, le_rfl, ?_⟩
      have hno : ¬ ∃ k : Fin I.bitWidth, I.bitWidth ≤ k.1 ∧
          I.transBits ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ k = true := fun ⟨k, hk, _⟩ => absurd hk (by omega)
      simp only [hno, ↓reduceIte]
      refine ReachesOut.lt (show mdpToStructWriter.instr 29 = _ from rfl)
        (hreg le_rfl hvN huN ha.le le_rfl) ?_
      simp [st, ReachesOut.refl]
    | succ d ih =>
      have hklt : k₀ < I.bitWidth := by omega
      have hb := hreg le_rfl hvN huN ha.le hklt.le
      have h29 : R (29, st N v u a k₀) (31, st N v u a k₀) [] := by
        refine ReachesOut.lt (show mdpToStructWriter.instr 29 = _ from rfl) hb ?_
        simp [st, hklt, ReachesOut.refl]
      have h31 : R (31, st N v u a k₀)
          (if I.transBits ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ ⟨k₀, hklt⟩ = true then 33 else 30,
            st N v u a k₀) [] := by
        refine ReachesOut.read (show mdpToStructWriter.instr 31 = _ from rfl) hb ?_
        simp only [st, eval_add, eval_mul, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
          show hdr + I.n + I.n * I.bitWidth + (((u * I.m + a) * I.n + v) * I.bitWidth + k₀) =
            I.n + I.m + I.bitWidth + 3 + I.n + I.n * I.bitWidth +
              (((u * I.m + a) * I.n + v) * I.bitWidth + k₀) from rfl,
          I.getElem?_encode_trans ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ ⟨k₀, hklt⟩]
        cases I.transBits ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ ⟨k₀, hklt⟩ <;>
          (simp only [readLabel, Bool.false_eq_true, ↓reduceIte]; exact ReachesOut.refl _)
      by_cases hbit : I.transBits ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ ⟨k₀, hklt⟩ = true
      · have hex : ∃ k : Fin I.bitWidth, k₀ ≤ k.1 ∧
            I.transBits ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ k = true := ⟨⟨k₀, hklt⟩, le_rfl, hbit⟩
        refine ⟨k₀, hklt.le, ?_⟩
        simp only [hex, ↓reduceIte]
        simp only [hbit] at h31
        exact (h29.trans h31).of_eq rfl
      · simp only [hbit] at h31
        have h30 : R (30, st N v u a k₀) (29, st N v u a (k₀ + 1)) [] :=
          ReachesOut.assign (show mdpToStructWriter.instr 30 = _ from rfl) hb (ReachesOut.refl _)
        obtain ⟨k', hk'le, hrest⟩ := ih (k₀ + 1) (by omega) (by omega)
        refine ⟨k', hk'le, ?_⟩
        have hequiv : (∃ k : Fin I.bitWidth, k₀ ≤ k.1 ∧
            I.transBits ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ k = true) ↔
            (∃ k : Fin I.bitWidth, k₀ + 1 ≤ k.1 ∧
              I.transBits ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩ k = true) := by
          constructor
          · rintro ⟨k, hkle, hk⟩
            rcases eq_or_lt_of_le hkle with rfl | hlt
            · exact absurd hk hbit
            · exact ⟨k, hlt, hk⟩
          · rintro ⟨k, hkle, hk⟩; exact ⟨k, by omega, hk⟩
        simp only [hequiv]
        exact ((h29.trans h31).trans (h30.trans hrest)).of_eq rfl
  have hadj_scan_a : ∀ {v u : ℕ} (hv : v < I.n) (hu : u < I.n) (a₀ : ℕ) (ha₀ : a₀ ≤ I.m)
      (k₀ : ℕ) (hk₀ : k₀ ≤ I.bitWidth),
      ∃ a' ≤ I.m, ∃ k' ≤ I.bitWidth,
        R (26, st N v u a₀ k₀)
          (if ∃ (a : Fin I.m) (k : Fin I.bitWidth),
              a₀ ≤ a.1 ∧ I.transBits ⟨u, hu⟩ a ⟨v, hv⟩ k = true
            then 33 else 32, st N v u a' k') [] := by
    intro v u hv hu a₀ ha₀ k₀ hk₀
    have hvN : v ≤ N := le_trans hv.le (le_max_left I.n 2)
    have huN : u ≤ N := le_trans hu.le (le_max_left I.n 2)
    induction hdiff : I.m - a₀ generalizing a₀ k₀ with
    | zero =>
      have haeq : a₀ = I.m := by omega
      subst haeq
      refine ⟨I.m, le_rfl, k₀, hk₀, ?_⟩
      have hno : ¬ ∃ (a : Fin I.m) (k : Fin I.bitWidth),
          I.m ≤ a.1 ∧ I.transBits ⟨u, hu⟩ a ⟨v, hv⟩ k = true :=
        fun ⟨a, _, ha, _⟩ => absurd ha (by omega)
      simp only [hno, ↓reduceIte]
      refine ReachesOut.lt (show mdpToStructWriter.instr 26 = _ from rfl)
        (hreg le_rfl hvN huN le_rfl hk₀) ?_
      simp [st, ReachesOut.refl]
    | succ d ih =>
      have halt : a₀ < I.m := by omega
      have hb := hreg le_rfl hvN huN halt.le hk₀
      have h26 : R (26, st N v u a₀ k₀) (28, st N v u a₀ k₀) [] := by
        refine ReachesOut.lt (show mdpToStructWriter.instr 26 = _ from rfl) hb ?_
        simp [st, halt, ReachesOut.refl]
      have h28 : R (28, st N v u a₀ k₀) (29, st N v u a₀ 0) [] :=
        ReachesOut.assign (show mdpToStructWriter.instr 28 = _ from rfl) hb (ReachesOut.refl _)
      obtain ⟨k₁, hk₁le, hkrun⟩ := hadj_scan_k hv hu halt 0 (Nat.zero_le _)
      by_cases hhit : ∃ k : Fin I.bitWidth, 0 ≤ k.1 ∧
          I.transBits ⟨u, hu⟩ ⟨a₀, halt⟩ ⟨v, hv⟩ k = true
      · simp only [hhit, ↓reduceIte] at hkrun
        obtain ⟨k, _, hk⟩ := hhit
        have hex : ∃ (a : Fin I.m) (k : Fin I.bitWidth),
            a₀ ≤ a.1 ∧ I.transBits ⟨u, hu⟩ a ⟨v, hv⟩ k = true := ⟨⟨a₀, halt⟩, k, le_rfl, hk⟩
        refine ⟨a₀, halt.le, k₁, hk₁le, ?_⟩
        simp only [hex, ↓reduceIte]
        exact ((h26.trans h28).trans hkrun).of_eq rfl
      · simp only [hhit, ↓reduceIte] at hkrun
        have h27 : R (27, st N v u a₀ k₁) (26, st N v u (a₀ + 1) k₁) [] :=
          ReachesOut.assign (show mdpToStructWriter.instr 27 = _ from rfl)
            (hreg le_rfl hvN huN halt.le hk₁le) (ReachesOut.refl _)
        obtain ⟨a', ha'le, k', hk'le, hrest⟩ := ih (a₀ + 1) (by omega) k₁ hk₁le (by omega)
        refine ⟨a', ha'le, k', hk'le, ?_⟩
        have hequiv : (∃ (a : Fin I.m) (k : Fin I.bitWidth),
            a₀ ≤ a.1 ∧ I.transBits ⟨u, hu⟩ a ⟨v, hv⟩ k = true) ↔
            (∃ (a : Fin I.m) (k : Fin I.bitWidth),
              a₀ + 1 ≤ a.1 ∧ I.transBits ⟨u, hu⟩ a ⟨v, hv⟩ k = true) := by
          constructor
          · rintro ⟨a, k, hale, hak⟩
            rcases eq_or_lt_of_le hale with rfl | hlt
            · exact absurd ⟨k, Nat.zero_le _, hak⟩ hhit
            · exact ⟨a, k, hlt, hak⟩
          · rintro ⟨a, k, hale, hak⟩; exact ⟨a, k, by omega, hak⟩
        simp only [hequiv]
        exact (((h26.trans h28).trans hkrun).trans (h27.trans hrest)).of_eq rfl
  have hadj_cell : ∀ {v u : ℕ} (hv : v < N) (hu : u < N) {a₀ k₀ : ℕ}
      (ha₀ : a₀ ≤ I.m) (hk₀ : k₀ ≤ I.bitWidth),
      ∃ a' ≤ I.m, ∃ k' ≤ I.bitWidth,
        R (22, st N v u a₀ k₀) (21, st N v u a' k') [true, adjEntry v u] := by
    intro v u hv hu a₀ k₀ ha₀ hk₀
    have hb := hreg le_rfl hv.le hu.le ha₀ hk₀
    have h22 := em (l := 22) rfl hb
    by_cases hvn : v < I.n
    · have h23 : R (23, st N v u a₀ k₀) (24, st N v u a₀ k₀) [] :=
        ReachesOut.lt (show mdpToStructWriter.instr 23 = _ from rfl) hb
          (by simp [st, hvn, ReachesOut.refl])
      by_cases hun : u < I.n
      · have h24 : R (24, st N v u a₀ k₀) (25, st N v u a₀ k₀) [] :=
          ReachesOut.lt (show mdpToStructWriter.instr 24 = _ from rfl) hb
            (by simp [st, hun, ReachesOut.refl])
        have h25 := asgn (l := 25) rfl hb
        obtain ⟨a', ha'le, k', hk'le, hscan⟩ := hadj_scan_a hvn hun 0 (Nat.zero_le _) k₀ hk₀
        have hb' := hreg le_rfl hv.le hu.le ha'le hk'le
        refine ⟨a', ha'le, k', hk'le, ?_⟩
        by_cases hhit : ∃ (a : Fin I.m) (k : Fin I.bitWidth),
            0 ≤ a.1 ∧ I.transBits ⟨u, hun⟩ a ⟨v, hvn⟩ k = true
        · simp only [hhit, ↓reduceIte] at hscan
          have he : adjEntry v u = true := by
            obtain ⟨a, k, _, hak⟩ := hhit
            simpa [adjEntry, hun, hvn] using ⟨a, k, hak⟩
          exact ((((h22.trans h23).trans h24).trans h25).trans
            (hscan.trans (em (l := 33) rfl hb'))).of_eq (by simp [he])
        · simp only [hhit, ↓reduceIte] at hscan
          have he : adjEntry v u = false := by
            rw [Bool.eq_false_iff]; intro h
            obtain ⟨a, k, hak⟩ : ∃ (a : Fin I.m) (k : Fin I.bitWidth),
                I.transBits ⟨u, hun⟩ a ⟨v, hvn⟩ k = true := by simpa [adjEntry, hun, hvn] using h
            exact hhit ⟨a, k, Nat.zero_le _, hak⟩
          exact ((((h22.trans h23).trans h24).trans h25).trans
            (hscan.trans (em (l := 32) rfl hb'))).of_eq (by simp [he])
      · have h24 : R (24, st N v u a₀ k₀) (32, st N v u a₀ k₀) [] :=
          ReachesOut.lt (show mdpToStructWriter.instr 24 = _ from rfl) hb
            (by simp [st, hun, ReachesOut.refl])
        exact ⟨a₀, ha₀, k₀, hk₀, ((h22.trans h23).trans (h24.trans (em (l := 32) rfl hb))).of_eq
          (by simp [adjEntry, hun])⟩
    · have h23 : R (23, st N v u a₀ k₀) (32, st N v u a₀ k₀) [] :=
        ReachesOut.lt (show mdpToStructWriter.instr 23 = _ from rfl) hb
          (by simp [st, hvn, ReachesOut.refl])
      exact ⟨a₀, ha₀, k₀, hk₀, (h22.trans (h23.trans (em (l := 32) rfl hb))).of_eq
        (by simp [adjEntry, hvn])⟩
  have hcode16 : mdpToStructWriter.CodeAt 16 (forCode 16 4 (reg 3) 19 34) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hcode19 : mdpToStructWriter.CodeAt 19 (forCode 19 5 (reg 3) 22 18) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨_, hadj_out, u₁, a₁, k₁, rfl, -, hu₁, ha₁, hk₁⟩ :=
    reachesOut_forCode (w := I.encode) (N := N)
      (o := fun v => (List.range N).flatMap fun u => [true, adjEntry v u]) hcode16
      (fun v regs => ∃ u a k, regs = st N v u a k ∧ v ≤ N ∧ u ≤ N ∧ a ≤ I.m ∧ k ≤ I.bitWidth) hNle
      (by rintro v regs ⟨u, a, k, rfl, hv, hu, ha, hk⟩
          exact ⟨rfl, rfl, by simp [st], hreg le_rfl hv hu ha hk⟩)
      (by
        rintro v hv regs ⟨u, a, k, rfl, -, hu, ha, hk⟩
        obtain ⟨_, hrow, a', k', rfl, -, ha', hk'⟩ :=
          reachesOut_forCode (w := I.encode) (N := N) (o := fun u => [true, adjEntry v u]) hcode19
            (fun u regs => ∃ a k, regs = st N v u a k ∧ u ≤ N ∧ a ≤ I.m ∧ k ≤ I.bitWidth) hNle
            (by rintro u regs ⟨a, k, rfl, hu, ha, hk⟩
                exact ⟨rfl, rfl, by simp [st], hreg le_rfl hv.le hu ha hk⟩)
            (by
              rintro u hu regs ⟨a, k, rfl, -, ha, hk⟩
              obtain ⟨a', ha', k', hk', hcell⟩ := hadj_cell hv hu ha hk
              exact ⟨_, hcell, rfl, hreg le_rfl hv.le hu.le ha' hk', a', k', by simp [st],
                by omega, ha', hk'⟩)
            (st N v u a k) (hreg le_rfl hv.le hu ha hk) ⟨a, k, by simp [st], by omega, ha, hk⟩
        exact ⟨_, hrow, rfl, hreg le_rfl hv.le le_rfl ha' hk', N, a', k', by simp [st],
          by omega, le_rfl, ha', hk'⟩)
      (st N N 0 0 0) (hreg le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      ⟨0, 0, 0, by simp [st], by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have h34 : R (34, st N N u₁ a₁ k₁) (35, st N N u₁ a₁ k₁) [false] :=
    ReachesOut.emit (show mdpToStructWriter.instr 34 = _ from rfl)
      (hreg le_rfl le_rfl hu₁ ha₁ hk₁) (ReachesOut.refl _)
  -- 35..46: frame srcTable
  let srcEntry (u : ℕ) : Bool :=
    if h : u < I.n then (List.finRange I.bitWidth).any fun k => I.initBits ⟨u, h⟩ k else false
  have hsrc_scan_k : ∀ {u : ℕ} (hu : u < I.n) (k₀ : ℕ) (hk₀ : k₀ ≤ I.bitWidth),
      ∃ k' ≤ I.bitWidth,
        R (41, st N u u₁ a₁ k₀)
          (if ∃ k : Fin I.bitWidth, k₀ ≤ k.1 ∧ I.initBits ⟨u, hu⟩ k = true
            then 45 else 44, st N u u₁ a₁ k') [] := by
    intro u hu k₀ hk₀
    have huN : u ≤ N := le_trans hu.le (le_max_left I.n 2)
    induction hdiff : I.bitWidth - k₀ generalizing k₀ with
    | zero =>
      have hkeq : k₀ = I.bitWidth := by omega
      subst hkeq
      refine ⟨I.bitWidth, le_rfl, ?_⟩
      have hno : ¬ ∃ k : Fin I.bitWidth, I.bitWidth ≤ k.1 ∧ I.initBits ⟨u, hu⟩ k = true :=
        fun ⟨k, hk, _⟩ => absurd hk (by omega)
      simp only [hno, ↓reduceIte]
      refine ReachesOut.lt (show mdpToStructWriter.instr 41 = _ from rfl)
        (hreg le_rfl huN hu₁ ha₁ le_rfl) ?_
      simp [st, ReachesOut.refl]
    | succ d ih =>
      have hklt : k₀ < I.bitWidth := by omega
      have hb := hreg le_rfl huN hu₁ ha₁ hklt.le
      have h41 : R (41, st N u u₁ a₁ k₀) (43, st N u u₁ a₁ k₀) [] := by
        refine ReachesOut.lt (show mdpToStructWriter.instr 41 = _ from rfl) hb ?_
        simp [st, hklt, ReachesOut.refl]
      have h43 : R (43, st N u u₁ a₁ k₀)
          (if I.initBits ⟨u, hu⟩ ⟨k₀, hklt⟩ = true then 45 else 42, st N u u₁ a₁ k₀) [] := by
        refine ReachesOut.read (show mdpToStructWriter.instr 43 = _ from rfl) hb ?_
        simp only [st, eval_add, eval_mul, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
          show hdr + I.n + (u * I.bitWidth + k₀) =
            I.n + I.m + I.bitWidth + 3 + I.n + (u * I.bitWidth + k₀) from rfl,
          I.getElem?_encode_init ⟨u, hu⟩ ⟨k₀, hklt⟩]
        cases I.initBits ⟨u, hu⟩ ⟨k₀, hklt⟩ <;>
          (simp only [readLabel, Bool.false_eq_true, ↓reduceIte]; exact ReachesOut.refl _)
      by_cases hbit : I.initBits ⟨u, hu⟩ ⟨k₀, hklt⟩ = true
      · have hex : ∃ k : Fin I.bitWidth, k₀ ≤ k.1 ∧ I.initBits ⟨u, hu⟩ k = true :=
          ⟨⟨k₀, hklt⟩, le_rfl, hbit⟩
        refine ⟨k₀, hklt.le, ?_⟩
        simp only [hex, ↓reduceIte]
        simp only [hbit] at h43
        exact (h41.trans h43).of_eq rfl
      · simp only [hbit] at h43
        have h42 : R (42, st N u u₁ a₁ k₀) (41, st N u u₁ a₁ (k₀ + 1)) [] :=
          ReachesOut.assign (show mdpToStructWriter.instr 42 = _ from rfl) hb (ReachesOut.refl _)
        obtain ⟨k', hk'le, hrest⟩ := ih (k₀ + 1) (by omega) (by omega)
        refine ⟨k', hk'le, ?_⟩
        have hequiv : (∃ k : Fin I.bitWidth, k₀ ≤ k.1 ∧ I.initBits ⟨u, hu⟩ k = true) ↔
            (∃ k : Fin I.bitWidth, k₀ + 1 ≤ k.1 ∧ I.initBits ⟨u, hu⟩ k = true) := by
          constructor
          · rintro ⟨k, hkle, hk⟩
            rcases eq_or_lt_of_le hkle with rfl | hlt
            · exact absurd hk hbit
            · exact ⟨k, hlt, hk⟩
          · rintro ⟨k, hkle, hk⟩; exact ⟨k, by omega, hk⟩
        simp only [hequiv]
        exact ((h41.trans h43).trans (h42.trans hrest)).of_eq rfl
  have hcode35 : mdpToStructWriter.CodeAt 35 (forCode 35 4 (reg 3) 38 46) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨_, hsrc_out, k₂, rfl, -, hk₂⟩ := reachesOut_forCode (w := I.encode) (N := N)
    (o := fun u => [true, srcEntry u]) hcode35
    (fun u regs => ∃ k, regs = st N u u₁ a₁ k ∧ u ≤ N ∧ k ≤ I.bitWidth) hNle
    (by rintro u regs ⟨k, rfl, hu, hk⟩
        exact ⟨rfl, rfl, by simp [st], hreg le_rfl hu hu₁ ha₁ hk⟩)
    (by
      rintro u hu regs ⟨k, rfl, -, hk⟩
      have hb := hreg le_rfl hu.le hu₁ ha₁ hk
      have h38 := em (l := 38) rfl hb
      by_cases hun : u < I.n
      · have h39 : R (39, st N u u₁ a₁ k) (40, st N u u₁ a₁ k) [] :=
          ReachesOut.lt (show mdpToStructWriter.instr 39 = _ from rfl) hb
            (by simp [st, hun, ReachesOut.refl])
        have h40 := asgn (l := 40) rfl hb
        obtain ⟨k', hk'le, hscan⟩ := hsrc_scan_k hun 0 (Nat.zero_le _)
        have hb' := hreg le_rfl hu.le hu₁ ha₁ hk'le
        refine ⟨_, ?_, rfl, hb', k', by simp [st], by omega, hk'le⟩
        by_cases hhit : ∃ k : Fin I.bitWidth, 0 ≤ k.1 ∧ I.initBits ⟨u, hun⟩ k = true
        · simp only [hhit, ↓reduceIte] at hscan
          have he : srcEntry u = true := by
            obtain ⟨k, _, hk⟩ := hhit
            simpa [srcEntry, hun] using ⟨k, hk⟩
          exact (((h38.trans h39).trans h40).trans (hscan.trans (em (l := 45) rfl hb'))).of_eq
            (by simp [he])
        · simp only [hhit, ↓reduceIte] at hscan
          have he : srcEntry u = false := by
            rw [Bool.eq_false_iff]; intro h
            obtain ⟨k, hk⟩ : ∃ k : Fin I.bitWidth, I.initBits ⟨u, hun⟩ k = true := by
              simpa [srcEntry, hun] using h
            exact hhit ⟨k, Nat.zero_le _, hk⟩
          exact (((h38.trans h39).trans h40).trans (hscan.trans (em (l := 44) rfl hb'))).of_eq
            (by simp [he])
      · have h39 : R (39, st N u u₁ a₁ k) (44, st N u u₁ a₁ k) [] :=
          ReachesOut.lt (show mdpToStructWriter.instr 39 = _ from rfl) hb
            (by simp [st, hun, ReachesOut.refl])
        exact ⟨_, (h38.trans (h39.trans (em (l := 44) rfl hb))).of_eq (by simp [srcEntry, hun]),
          rfl, hb, k, by simp [st], by omega, hk⟩)
    (st N N u₁ a₁ k₁) (hreg le_rfl le_rfl hu₁ ha₁ hk₁) ⟨k₁, by simp [st], by omega, hk₁⟩
  have h46 := em (l := 46) rfl (hreg le_rfl le_rfl hu₁ ha₁ hk₂)
  let tgtEntry (u : ℕ) : Bool := if h : u < I.n then I.target ⟨u, h⟩ else false
  have hcode47 : mdpToStructWriter.CodeAt 47 (forCode 47 4 (reg 3) 50 55) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨_, htgt_out, rfl, -⟩ := reachesOut_forCode (w := I.encode) (N := N)
    (o := fun u => [true, tgtEntry u]) hcode47
    (fun u regs => regs = st N u u₁ a₁ k₂ ∧ u ≤ N) hNle
    (by rintro u regs ⟨rfl, hu⟩; exact ⟨rfl, rfl, by simp [st], hreg le_rfl hu hu₁ ha₁ hk₂⟩)
    (by
      rintro u hu regs ⟨rfl, -⟩
      have hb := hreg le_rfl hu.le hu₁ ha₁ hk₂
      have h50 := em (l := 50) rfl hb
      have h53 := em (l := 53) rfl hb
      have h54 := em (l := 54) rfl hb
      refine ⟨_, ?_, rfl, hb, by simp [st], by omega⟩
      by_cases hun : u < I.n
      · have h51 : R (51, st N u u₁ a₁ k₂) (52, st N u u₁ a₁ k₂) [] :=
          ReachesOut.lt (show mdpToStructWriter.instr 51 = _ from rfl) hb
            (by simp [st, hun, ReachesOut.refl])
        have h52 : R (52, st N u u₁ a₁ k₂) (49, st N u u₁ a₁ k₂) [tgtEntry u] := by
          refine ReachesOut.read (show mdpToStructWriter.instr 52 = _ from rfl) hb ?_
          simp only [st, eval_add, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
            show hdr + u = I.n + I.m + I.bitWidth + 3 + u from rfl,
            I.getElem?_encode_target ⟨u, hun⟩, tgtEntry, hun, ↓reduceDIte]
          cases I.target ⟨u, hun⟩ <;> simp only [readLabel]
          · exact h53
          · exact h54
        exact ((h50.trans h51).trans h52).of_eq (by simp)
      · have h51 : R (51, st N u u₁ a₁ k₂) (53, st N u u₁ a₁ k₂) [] :=
          ReachesOut.lt (show mdpToStructWriter.instr 51 = _ from rfl) hb
            (by simp [st, hun, ReachesOut.refl])
        exact (h50.trans (h51.trans h53)).of_eq (by simp [tgtEntry, hun]))
    (st N N u₁ a₁ k₂) (hreg le_rfl le_rfl hu₁ ha₁ hk₂) ⟨by simp [st], by omega⟩
  have h55 := em (l := 55) rfl (hreg le_rfl le_rfl hu₁ ha₁ hk₂)
  have hchain := hhead.trans <| h6.trans <| h7.trans <| hframeN.trans <| h15.trans <|
    hadj_out.trans <| h34.trans <| hsrc_out.trans <| h46.trans <| htgt_out.trans h55
  refine ⟨(56, st N N u₁ a₁ k₂), _, [], hchain, rfl, ?_, hreg le_rfl le_rfl hu₁ ha₁ hk₂⟩
  rw [encStructure_eq]
  simp only [toGraphStruct, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    frame_eq_flatMap_append, List.flatMap_map, List.append_assoc, List.nil_append]
  have hrepN : (List.replicate N true).flatMap (fun b => [true, b]) =
      (List.range N).flatMap fun _ => [true, true] := by simp [List.flatMap_def, List.map_const']
  have hadjF : (((List.range N).flatMap fun v => (List.range N).map (adjEntry v)).flatMap
      fun b => [true, b]) =
      (List.range N).flatMap fun v => (List.range N).flatMap fun u => [true, adjEntry v u] := by
    rw [List.flatMap_assoc]
    exact List.flatMap_congr fun v _ => by rw [List.flatMap_map]
  rw [hrepN]; change _ = _; exact congrArg (fun x => _ ++ false :: (x ++ _)) hadjF

end StructWriter

/-- `PosEventSync ∈ NL encMDP`. -/
theorem posEventSync_mem_NL : PosEventSync ∈ NL encMDP :=
  LogSpaceReducible.mem_NL
    ⟨toGraphStruct, computableInLogSpace_toGraphStruct,
      fun I => (toGraphStruct_mem_STReach_iff I).symm⟩
    stReach_encodedLanguage_mem_NL

/-- `BoundEventSync ∈ NL encMDP`. -/
theorem boundEventSync_mem_NL : BoundEventSync ∈ NL encMDP := by
  rw [← posEventSync_eq_boundEventSync]
  exact posEventSync_mem_NL

/-- `PosWeaklySync ∈ NL encMDP`. -/
theorem posWeaklySync_mem_NL : PosWeaklySync ∈ NL encMDP :=
  LogSpaceReducible.mem_NL
    ⟨toGraphStruct, computableInLogSpace_toGraphStruct,
      fun I => (toGraphStruct_mem_posWeaklyQuery_iff I).symm⟩
    posWeaklyQuery_mem_NL

/-- `BoundWeaklySyncMC ∈ NL encMC`. -/
theorem boundWeaklySyncMC_mem_NL : BoundWeaklySyncMC ∈ NL encMC :=
  LogSpaceReducible.mem_NL
    ⟨fun I => toGraphStruct I.toMDPInstance,
      computableInLogSpace_toGraphStruct.comp MCInstance.computableInLogSpace_toMDPInstance,
      fun I => (toGraphStruct_mem_boundWeaklyMCQuery_iff I).symm⟩
    boundWeaklyMCQuery_mem_NL

end MembershipViaFOTC

section CompletenessResults

/-- **Theorem 4 / Table 2 (Positively Eventually Synchronizing)**: `PosEventSync` is `NL`-complete
under logarithmic-space reductions. -/
theorem posEventSync_logSpaceComplete_NL : LogSpaceComplete NL encMDP PosEventSync :=
  ⟨posEventSync_mem_NL, posEventSync_logSpaceHard_NL⟩

/-- **Theorem 4 / Table 2 (Boundedly Eventually Synchronizing)**: `BoundEventSync` is `NL`-complete
under logarithmic-space reductions. -/
theorem boundEventSync_logSpaceComplete_NL : LogSpaceComplete NL encMDP BoundEventSync :=
  ⟨boundEventSync_mem_NL, boundEventSync_logSpaceHard_NL⟩

/-- **Theorem 4 / Table 2 (Positively Weakly Synchronizing)**: `PosWeaklySync` is `NL`-complete
under logarithmic-space reductions. -/
theorem posWeaklySync_logSpaceComplete_NL : LogSpaceComplete NL encMDP PosWeaklySync :=
  ⟨posWeaklySync_mem_NL, posWeaklySync_logSpaceHard_NL⟩

/-- **Markov-chain restriction of Boundedly Weakly Synchronizing**: on Markov chains (`|A| = 1`),
`BoundWeaklySyncMC` is `NL`-complete under logarithmic-space reductions. -/
theorem boundWeaklySyncMC_logSpaceComplete_NL : LogSpaceComplete NL encMC BoundWeaklySyncMC :=
  ⟨boundWeaklySyncMC_mem_NL, boundWeaklySyncMC_logSpaceHard_NL⟩

end CompletenessResults

end Papers.arxiv_2204_12814
