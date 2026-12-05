module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2207_04321.WordRAMUndirCSR

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Iterative Tarjan DFS Core on the Word-RAM

This module implements the `O(n + evCount)` iterative DFS phase of Tarjan's articulation-point
algorithm on the undirected CSR `(uOff, uAdj)` produced by `buildUndirCSRProg`, writing the
discovery times `disc`, low-link values `low`, parent pointers `par`, and returning the number of
root children `rootChildren`, together with a `TarjanTree U` certificate.

## Main definitions

- `TarjanDFSResultSpec`: specification pairing the final memory arrays `(disc, low, par)` and
  returned root child count with a `TarjanTree U`.
- `tarjanDFSProg`: `O(n + evCount)` iterative Tarjan DFS core.

## Main results

- `tarjanDFSProg_realizes`, `memoryCost_tarjanDFSProg_le`, `validHistory_tarjanDFSProg`,
  `preservesAt_tarjanDFSProg`, `tarjanDFSProg_spec`.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.EdmondsKarp
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

section TarjanDFSCore

/-- Specification of the post-DFS memory state of `tarjanDFSProg`: there exists a `TarjanTree U`
whose `disc`, `low`, `par`, and `rootChildren` fields coincide with the memory arrays and return
value. -/
@[expose] def TarjanDFSResultSpec (c : Algo1Ctx) (evCount : ℕ)
    (s sf : Memory.State) (rch : ℕ) : Prop :=
  ∃ T : TarjanTree (underlyingGraph (arcListDigraph c.n
      (fun i => s.mem (evSrcAddr c i)) (fun i => s.mem (evDstAddr c i)) evCount)),
    (∀ v : Fin c.n, T.disc v = sf.mem (discAddr c v.val)) ∧
    (∀ v : Fin c.n, T.low v = sf.mem (lowAddr c v.val)) ∧
    (∀ v : Fin c.n, T.par v = sf.mem (parAddr c v.val)) ∧
    T.rootChildren = rch

/-- Helper: replace `low[v]` with `min (low[v]) cand` when `v < c.n`. -/
private def minLowWrite (d : (Algo1Ctx × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((c, v), cand) := d
  if v < c.n then
    let lv ← Memory.read (lowAddr c v)
    if cand < lv then Memory.write (lowAddr c v) cand else pure ()
  else pure ()

/-- Helper: push vertex `w` onto `stk[top]` when `top < c.n`, returning `top + 1`. -/
private def pushTarjanStk (d : (Algo1Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, top), w) := d
  if top < c.n then
    Memory.write (stkAddr c top) w
    pure (top + 1)
  else pure top

/-- One step of iterative Tarjan DFS. State tuple is `(top, (timer, rootChild))`. -/
private def tarjanStep
    (d : Algo1Ctx × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let (c, (top, (timer, rch))) := d
  let _ ← Memory.read 0
  if 0 < top ∧ top ≤ c.n then
    let u ← Memory.read (stkAddr c (top - 1))
    if u < c.n then
      let ptr ← Memory.read (ptrAddr c u)
      let hi ← Memory.read (uOffAddr c (u + 1))
      if ptr < hi ∧ ptr < 2 * c.evCap then
        Memory.write (ptrAddr c u) (ptr + 1)
        let w ← Memory.read (uAdjAddr c ptr)
        if w < c.n then
          let dw ← Memory.read (discAddr c w)
          if dw = 0 then
            if timer < c.n then
              let nt := timer + 1
              Memory.write (discAddr c w) nt
              Memory.write (lowAddr c w) nt
              Memory.write (parAddr c w) u
              let top' ← pushTarjanStk ((c, top), w)
              if u = 0 then pure (top', (nt, rch + 1))
              else pure (top', (nt, rch))
            else pure (top, (timer, rch))
          else
            let pu ← Memory.read (parAddr c u)
            if w ≠ pu then
              minLowWrite ((c, u), dw)
              pure (top, (timer, rch))
            else pure (top, (timer, rch))
        else pure (top, (timer, rch))
      else
        let pu ← Memory.read (parAddr c u)
        if pu < c.n then
          let lu ← Memory.read (lowAddr c u)
          minLowWrite ((c, pu), lu)
          pure (top - 1, (timer, rch))
        else pure (top - 1, (timer, rch))
    else pure (top, (timer, rch))
  else pure (top, (timer, rch))

/-- `O(n + evCount)` iterative Tarjan DFS phase (`d = (c, evCount)`), computing `(disc, low, par)`
and returning the DFS-tree root child count. -/
def tarjanDFSProg (d : Algo1Ctx × ℕ) : Memory.Prog ℕ := do
  let (c, evCount) := d
  fillRange ((discAddr c 0, 0), c.n)
  copyRange ((uOffAddr c 0, ptrAddr c 0), c.n)
  if 2 ≤ c.n then
    Memory.write (discAddr c 0) 1
    Memory.write (lowAddr c 0) 1
    Memory.write (parAddr c 0) c.n
    Memory.write (stkAddr c 0) 0
    let res ← iterate tarjanStep c (c.n + 2 * evCount) (1, (1, 0))
    pure res.2.2
  else pure 0

private theorem minLowWrite_realizes :
    Realizes .exact minLowWrite (WordEncoding.encode (α := (Algo1Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit)) (fun w d _ => Algo1Fits w d.1.1) (fun _ _ => 0) := by
  unfold minLowWrite; realize
  all_goals
    rcases d with ⟨⟨c, v⟩, cand⟩
    apply h.2.2.of_le; dsimp only at *; rw [algo1Scratch_eq] at *; omega

private theorem pushTarjanStk_realizes :
    Realizes .exact pushTarjanStk (WordEncoding.encode (α := (Algo1Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1.1 ∧ d.1.2 ≤ d.1.1.n) (fun _ _ => 0) := by
  unfold pushTarjanStk; realize
  all_goals
    rcases d with ⟨⟨c, top⟩, v⟩; obtain ⟨⟨_, _, hw⟩, htop⟩ := h
    apply hw.of_le; dsimp only at *; rw [algo1Scratch_eq] at *; omega

private theorem tarjanStep_realizes :
    Realizes .exact tarjanStep (WordEncoding.encode (α := Algo1Ctx × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2.1 ≤ d.1.n ∧ d.2.2.1 ≤ d.1.n ∧ d.2.2.2 ≤ d.1.n)
      (fun _ _ => 0) := by
  unfold tarjanStep
  realize [pushTarjanStk_realizes, minLowWrite_realizes]
  all_goals
    rcases d with ⟨c, top, timer, rch⟩
    dsimp only at *
    obtain ⟨hfit, htop, htim, hrch⟩ := h
    try exact hfit
    try exact htop
    try omega
  all_goals
    apply hfit.2.2.of_le
    rw [algo1Scratch_eq] at *
    omega

/-- Compilation of `tarjanDFSProg` to `Basis.exact`. -/
theorem tarjanDFSProg_realizes :
    Realizes .exact tarjanDFSProg (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2 ≤ d.1.evCap) (fun _ _ => 0) := by
  unfold tarjanDFSProg
  realize [fillRange_realizes, copyRange_realizes, tarjanStep_realizes]
  all_goals
    rcases d with ⟨c, evCount⟩
    dsimp only at *
    try exact h.1.2.2.of_le (by
      have := h.2
      rw [algo1Scratch_eq] at *
      omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun _ (st : ℕ × (ℕ × ℕ)) _ => st.1 ≤ c.n ∧ st.2.1 ≤ c.n ∧ st.2.2 ≤ st.2.1) ?_
      ⟨by dsimp only; omega, by dsimp only; omega, Nat.zero_le _⟩
    intro _ st s0 ⟨htop, htim, hrch⟩
    rcases st with ⟨top, timer, rch⟩
    dsimp only at htop htim hrch ⊢
    refine ⟨⟨h.1, htop, htim, le_trans hrch htim⟩, ?_⟩
    unfold tarjanStep
    rw [clientResult_bind_read]
    by_cases h1 : 0 < top ∧ top ≤ c.n
    · rw [ite_eq_left h1, clientResult_bind_read]
      set u := s0.mem (stkAddr c (top - 1))
      by_cases h2 : u < c.n
      · rw [ite_eq_left h2, clientResult_bind_read, clientResult_bind_read]
        set ptr := s0.mem (ptrAddr c u)
        set hi := s0.mem (uOffAddr c (u + 1))
        by_cases h3 : ptr < hi ∧ ptr < 2 * c.evCap
        · rw [ite_eq_left h3, clientResult_bind_write, clientResult_bind_read]
          set m1 := Function.update s0.mem (ptrAddr c u) (ptr + 1)
          set w := m1 (uAdjAddr c ptr)
          by_cases h4 : w < c.n
          · rw [ite_eq_left h4, clientResult_bind_read]
            set dw := m1 (discAddr c w)
            by_cases h5 : dw = 0
            · rw [ite_eq_left h5]
              by_cases h6 : timer < c.n
              · rw [ite_eq_left h6, clientResult_bind_write, clientResult_bind_write,
                  clientResult_bind_write, clientResult_bind]
                dsimp only
                split_ifs <;> rw [clientResult_pure] <;> dsimp only <;>
                  refine ⟨?_, by omega, by omega⟩ <;>
                  (unfold pushTarjanStk; dsimp only; split_ifs <;>
                    simp only [clientResult_bind_write, clientResult_pure] <;> omega)
              · rw [ite_eq_right h6, clientResult_pure]; exact ⟨by omega, by omega, by omega⟩
            · rw [ite_eq_right h5, clientResult_bind_read]
              split_ifs
              · rw [clientResult_bind, clientResult_pure]; exact ⟨by omega, by omega, by omega⟩
              · rw [clientResult_pure]; exact ⟨by omega, by omega, by omega⟩
          · rw [ite_eq_right h4, clientResult_pure]; exact ⟨by omega, by omega, by omega⟩
        · rw [ite_eq_right h3, clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_read, clientResult_bind, clientResult_pure]
            exact ⟨by omega, by omega, by omega⟩
          · rw [clientResult_pure]; exact ⟨by omega, by omega, by omega⟩
      · rw [ite_eq_right h2, clientResult_pure]; exact ⟨by omega, by omega, by omega⟩
    · rw [ite_eq_right h1, clientResult_pure]; exact ⟨by omega, by omega, by omega⟩

/-- Memory-cost bound for `tarjanDFSProg`: `O(n + evCount)`. -/
theorem memoryCost_tarjanDFSProg_le (c : Algo1Ctx) (evCount : ℕ) (s : Memory.State) :
    memoryCost (tarjanDFSProg (c, evCount)) s ≤ 14 * c.n + 22 * evCount + 4 := by
  have hmin : ∀ (v cand : ℕ) t,
      memoryCost (minLowWrite ((c, v), cand)) t ≤ 2 := fun v cand t => by
    unfold minLowWrite
    exact memoryCost_ite_le
      (memoryCost_read_bind_le fun _ _ => memoryCost_ite_le (by simp) (by simp))
      (by simp)
  have hpsh : ∀ (top v : ℕ) t,
      memoryCost (pushTarjanStk ((c, top), v)) t ≤ 1 := fun top v t => by
    unfold pushTarjanStk
    exact memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => by simp) (by simp)
  have hstep : ∀ st t, memoryCost (tarjanStep (c, st)) t ≤ 11 := fun st t => by
    unfold tarjanStep
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun u _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le ?_ ?_
    · refine memoryCost_write_bind_le fun _ _ => memoryCost_read_bind_le fun w _ =>
        memoryCost_ite_le ?_ (by simp)
      refine memoryCost_read_bind_le fun dw _ => memoryCost_ite_le ?_ ?_
      · refine memoryCost_ite_le ?_ (by simp)
        refine memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ t' => ?_
        exact (memoryCost_bind_le (k₂ := 0) (hpsh st.1 w t') fun _ _ =>
          memoryCost_ite_le (by simp) (by simp)).trans (by omega)
      · refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
        exact (memoryCost_bind_le (k₂ := 0) (hmin u dw _) fun _ _ => by simp).trans (by omega)
    · refine memoryCost_read_bind_le fun pu _ => memoryCost_ite_le ?_ (by simp)
      refine memoryCost_read_bind_le fun lu _ => ?_
      exact (memoryCost_bind_le (k₂ := 0) (hmin pu lu _) fun _ _ => by simp).trans (by omega)
  unfold tarjanDFSProg
  refine (memoryCost_bind_le (k₂ := 13 * c.n + 22 * evCount + 4)
    (memoryCost_fillRange_le _ _ _ _) fun _ _ => (memoryCost_bind_le
      (k₂ := 11 * c.n + 22 * evCount + 4) (memoryCost_copyRange_le _ _ _ _) fun _ _ =>
      memoryCost_ite_le ((memoryCost_write_bind_le (k := 11 * c.n + 22 * evCount + 3) fun _ _ =>
        (memoryCost_write_bind_le (k := 11 * c.n + 22 * evCount + 2) fun _ _ =>
          (memoryCost_write_bind_le (k := 11 * c.n + 22 * evCount + 1) fun _ _ =>
            (memoryCost_write_bind_le (k := 11 * c.n + 22 * evCount) fun _ t3 =>
              (memoryCost_bind_le (k₂ := 0) (memoryCost_iterate_le_of tarjanStep 11 c hstep
                (c.n + 2 * evCount) (1, (1, 0)) t3)
                fun _ t4 => (memoryCost_pure _ t4).le).trans (by omega)).trans (by omega)).trans
            (by omega)).trans (by omega)).trans (by omega)) (by simp)).trans (by omega)).trans
    (by omega)

private theorem validHistory_tarjanStep {w : ℕ} {c : Algo1Ctx} {st : ℕ × (ℕ × ℕ)}
    {t : Memory.State} (hfit : Algo1Fits w c)
    (hwf : Memory.WellFormed w t) (hfr : algo1End c ≤ t.frontier) :
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (tarjanStep (c, st))) := by
  let Inv : Memory.State → Prop := fun t0 => Memory.WellFormed w t0 ∧ algo1End c ≤ t0.frontier
  have hvh_min : ∀ (v cand : ℕ) {t0 : Memory.State}, Fits w cand → algo1End c ≤ t0.frontier →
      (Memory.spec w).ValidHistory t0
        ((Memory.spec w).clientHistory t0 (minLowWrite ((c, v), cand))) := by
    intro v cand t0 hcand hfr0; unfold minLowWrite
    refine validHistory_ite (fun _ => validHistory_read_bind
      (by simp only [lowAddr_eq, algo1End_eq] at hfr0 ⊢; omega)
      (validHistory_ite (fun _ => validHistory_write
        (by simp only [lowAddr_eq, algo1End_eq] at hfr0 ⊢; omega) hcand)
        (fun _ => validHistory_pure _ _ _))) (fun _ => validHistory_pure _ _ _)
  rcases st with ⟨top, timer, rch⟩
  unfold tarjanStep
  refine validHistory_read_bind (by simp only [algo1End_eq] at hfr ⊢; omega) ?_
  refine validHistory_ite (fun htop => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by simp only [stkAddr_eq, algo1End_eq] at hfr ⊢; omega) ?_
  refine validHistory_ite (fun hu => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by simp only [ptrAddr_eq, algo1End_eq] at hfr ⊢; omega) ?_
  refine validHistory_read_bind (by simp only [uOffAddr_eq, algo1End_eq] at hfr ⊢; omega)
    (validHistory_ite (fun hptr => ?_) (fun _ => ?_))
  · have hp1_fit : Fits w (t.mem (ptrAddr c (t.mem (stkAddr c (top - 1)))) + 1) :=
      hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)
    refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩
      (validHistory_write (by simp only [ptrAddr_eq, algo1End_eq] at hfr ⊢; omega) hp1_fit)
      fun ht1 => ?_
    refine validHistory_read_bind
      (by have := ht1.2; simp only [uAdjAddr_eq, algo1End_eq] at this ⊢; omega) ?_
    refine validHistory_ite (fun hw => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by have := ht1.2; simp only [discAddr_eq, algo1End_eq] at this ⊢; omega) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => ?_)
    · refine validHistory_ite (fun htim => ?_) (fun _ => validHistory_pure _ _ _)
      have hnt_fit : Fits w (timer + 1) := hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)
      have hu_fit : Fits w (t.mem (stkAddr c (top - 1))) :=
        hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)
      refine validHistory_bind_inv_step (Inv := Inv) ht1 (validHistory_write
        (by have := ht1.2; simp only [discAddr_eq, algo1End_eq] at this ⊢; omega) hnt_fit)
        fun ht2 => validHistory_bind_inv_step (Inv := Inv) ht2 (validHistory_write
          (by have := ht2.2; simp only [lowAddr_eq, algo1End_eq] at this ⊢; omega) hnt_fit)
          fun ht3 => validHistory_bind_inv_step (Inv := Inv) ht3 (validHistory_write
            (by have := ht3.2; simp only [parAddr_eq, algo1End_eq] at this ⊢; omega)
            hu_fit) fun ht4 => validHistory_bind_inv_step (Inv := Inv) ht4 ?_ fun _ =>
              validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
      unfold pushTarjanStk
      exact validHistory_ite (fun _ => validHistory_write_bind
        (by have := ht4.2; simp only [stkAddr_eq, algo1End_eq] at this ⊢; omega)
        (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) (validHistory_pure _ _ _))
        (fun _ => validHistory_pure _ _ _)
    · refine validHistory_read_bind
        (by have := ht1.2; simp only [parAddr_eq, algo1End_eq] at this ⊢; omega) ?_
      exact validHistory_ite (fun _ => validHistory_bind_inv_step (Inv := Inv) ht1
        (hvh_min _ _ (ht1.1.mem_fits _) ht1.2) fun _ => validHistory_pure _ _ _)
        (fun _ => validHistory_pure _ _ _)
  · refine validHistory_read_bind
      (by simp only [parAddr_eq, algo1End_eq] at hfr ⊢; omega) ?_
    refine validHistory_ite (fun _ => validHistory_read_bind
      (by simp only [lowAddr_eq, algo1End_eq] at hfr ⊢; omega)
      (validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩ (hvh_min _ _ (hwf.mem_fits _) hfr)
        fun _ => validHistory_pure _ _ _)) (fun _ => validHistory_pure _ _ _)

/-- Admissibility of `tarjanDFSProg`. -/
theorem validHistory_tarjanDFSProg {w : ℕ} {c : Algo1Ctx} {evCount : ℕ} {s : Memory.State}
    (hfit : Algo1Fits w c) (hwf : Memory.WellFormed w s) (hfr : algo1End c ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (tarjanDFSProg (c, evCount))) := by
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  unfold tarjanDFSProg
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩ (validHistory_fillRange hwf
    (by simp only [discAddr_eq, algo1End_eq] at hfr ⊢; omega)
    (hfit.2.2.of_le (Nat.zero_le _))) fun hinv1 =>
    validHistory_bind_inv_step (Inv := Inv) hinv1 (validHistory_copyRange hinv1.1
      (by have := hinv1.2; simp only [uOffAddr_eq, algo1End_eq] at this ⊢; omega)
      (by have := hinv1.2; simp only [ptrAddr_eq, algo1End_eq] at this ⊢; omega))
      fun hinv2 => validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  have h1f : Fits w 1 := hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)
  refine validHistory_bind_inv_step (Inv := Inv) hinv2 (validHistory_write
    (by have := hinv2.2; simp only [discAddr_eq, algo1End_eq] at this ⊢; omega) h1f)
    fun hinv3 => validHistory_bind_inv_step (Inv := Inv) hinv3 (validHistory_write
      (by have := hinv3.2; simp only [lowAddr_eq, algo1End_eq] at this ⊢; omega) h1f)
      fun hinv4 => validHistory_bind_inv_step (Inv := Inv) hinv4 (validHistory_write
        (by have := hinv4.2; simp only [parAddr_eq, algo1End_eq] at this ⊢; omega)
        (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)))
        fun hinv5 => validHistory_bind_inv_step (Inv := Inv) hinv5 (validHistory_write
          (by have := hinv5.2; simp only [stkAddr_eq, algo1End_eq] at this ⊢; omega)
          (hfit.2.2.of_le (Nat.zero_le _))) fun hinv6 =>
          validHistory_bind_inv_step (Inv := Inv) hinv6
            (validHistory_iterate_inv Inv tarjanStep c
              (fun _ _ ht => validHistory_tarjanStep hfit ht.1 ht.2)
              (c.n + 2 * evCount) (1, (1, 0)) hinv6)
            fun _ => validHistory_pure _ _ _

/-- `tarjanDFSProg` preserves every address below `discAddr c 0`. -/
theorem preservesAt_tarjanDFSProg {a : ℕ} {c : Algo1Ctx} {evCount : ℕ}
    (ha : a < discAddr c 0) : PreservesAt a (tarjanDFSProg (c, evCount)) := fun s => by
  have hp_min : ∀ v cand, PreservesAt a (minLowWrite ((c, v), cand)) := fun v cand t => by
    unfold minLowWrite; dsimp only; split_ifs
    · rw [clientState_bind_read]; split_ifs
      · exact preservesAt_write _ (by simp only [discAddr_eq, lowAddr_eq] at ha ⊢; omega) t
      · rfl
    · rfl
  have hp_psh : ∀ top v, PreservesAt a (pushTarjanStk ((c, top), v)) := fun top v t => by
    unfold pushTarjanStk; dsimp only; split_ifs
    · rw [clientState_bind_write, clientState_pure]
      exact Function.update_of_ne (by simp only [discAddr_eq, stkAddr_eq] at ha ⊢; omega) _ _
    · rfl
  unfold tarjanDFSProg
  refine preservesAt_bind
    (fun t => (fillRange_spec (discAddr c 0) 0 c.n t).2 a (Or.inl ha))
    (fun _ => preservesAt_bind
      (preservesAt_copyRange (Or.inl (by simp only [discAddr_eq, ptrAddr_eq] at ha ⊢; omega)))
      (fun _ => ?_)) s
  by_cases hn2 : 2 ≤ c.n
  · rw [ite_eq_left hn2]
    refine preservesAt_bind
      (preservesAt_write 1 (by simp only [discAddr_eq] at ha ⊢; omega))
      (fun _ => preservesAt_bind
        (preservesAt_write 1 (by simp only [discAddr_eq, lowAddr_eq] at ha ⊢; omega))
        (fun _ => preservesAt_bind
          (preservesAt_write c.n (by simp only [discAddr_eq, parAddr_eq] at ha ⊢; omega))
          (fun _ => preservesAt_bind
            (preservesAt_write 0 (by simp only [discAddr_eq, stkAddr_eq] at ha ⊢; omega))
            (fun _ => preservesAt_bind ?_ (fun _ => preservesAt_pure a _)))))
    exact preservesAt_iterate (body := tarjanStep) (d := c) (m := c.n + 2 * evCount)
      (st₀ := (1, (1, 0))) fun st => by
        rcases st with ⟨top, timer, rch⟩
        unfold tarjanStep
        refine preservesAt_bind (preservesAt_read a _) (fun _ => ?_)
        by_cases h1 : 0 < top ∧ top ≤ c.n
        · rw [ite_eq_left h1]
          refine preservesAt_bind (preservesAt_read a _) (fun u => ?_)
          by_cases h2 : u < c.n
          · rw [ite_eq_left h2]
            refine preservesAt_bind (preservesAt_read a _) (fun ptr =>
              preservesAt_bind (preservesAt_read a _) (fun hi => ?_))
            by_cases h3 : ptr < hi ∧ ptr < 2 * c.evCap
            · rw [ite_eq_left h3]
              refine preservesAt_bind
                (preservesAt_write _ (by simp only [discAddr_eq, ptrAddr_eq] at ha ⊢; omega))
                (fun _ => preservesAt_bind (preservesAt_read a _) (fun w => ?_))
              by_cases h4 : w < c.n
              · rw [ite_eq_left h4]
                refine preservesAt_bind (preservesAt_read a _) (fun dw => ?_)
                by_cases hdw0 : dw = 0
                · rw [ite_eq_left hdw0]
                  by_cases htim : timer < c.n
                  · rw [ite_eq_left htim]
                    refine preservesAt_bind
                      (preservesAt_write _ (by simp only [discAddr_eq] at ha ⊢; omega))
                      (fun _ => preservesAt_bind
                        (preservesAt_write _ (by rw [discAddr_eq] at ha; rw [lowAddr_eq]; omega))
                        (fun _ => preservesAt_bind
                          (preservesAt_write _ (by rw [discAddr_eq] at ha; rw [parAddr_eq]; omega))
                          (fun _ => preservesAt_bind (hp_psh top w) (fun _ => by
                            split_ifs <;> exact preservesAt_pure a _))))
                  · rw [ite_eq_right htim]; exact preservesAt_pure a _
                · rw [ite_eq_right hdw0]
                  refine preservesAt_bind (preservesAt_read a _) (fun pu => ?_)
                  split_ifs
                  · exact preservesAt_bind (hp_min u dw) (fun _ => preservesAt_pure a _)
                  · exact preservesAt_pure a _
              · rw [ite_eq_right h4]; exact preservesAt_pure a _
            · rw [ite_eq_right h3]
              refine preservesAt_bind (preservesAt_read a _) (fun pu => ?_)
              split_ifs
              · exact preservesAt_bind (preservesAt_read a _) (fun lu =>
                  preservesAt_bind (hp_min pu lu) (fun _ => preservesAt_pure a _))
              · exact preservesAt_pure a _
          · rw [ite_eq_right h2]; exact preservesAt_pure a _
        · rw [ite_eq_right h1]; exact preservesAt_pure a _
  · rw [ite_eq_right hn2]
    exact preservesAt_pure a 0

/-- Correctness of `tarjanDFSProg`: given `UndirCSRSpec c evCount s.mem` for a connected graph
`U` on `Fin c.n` (`2 ≤ c.n`, `evCount ≤ c.evCap`), produces arrays `(disc, low, par)` and a root
child count witnessing `TarjanDFSResultSpec`. -/
theorem tarjanDFSProg_spec {c : Algo1Ctx} {evCount : ℕ} {s : Memory.State}
    (hn : 2 ≤ c.n) (hev : evCount ≤ c.evCap)
    (hucsr : UndirCSRSpec c evCount s.mem)
    (hconn : (underlyingGraph (arcListDigraph c.n
      (fun i => s.mem (evSrcAddr c i)) (fun i => s.mem (evDstAddr c i)) evCount)).Connected) :
    TarjanDFSResultSpec c evCount s
      ((Memory.spec 0).clientState s (tarjanDFSProg (c, evCount)))
      ((Memory.spec 0).clientResult s (tarjanDFSProg (c, evCount))) := by
  obtain ⟨hu0, humono, hun, hult, huadj⟩ := hucsr
  let U := underlyingGraph (arcListDigraph c.n
    (fun i => s.mem (evSrcAddr c i)) (fun i => s.mem (evDstAddr c i)) evCount)
  have hu_le : ∀ u ≤ c.n, s.mem (uOffAddr c u) ≤ 2 * evCount := fun u hu => by
    suffices ∀ a b, a ≤ b → b ≤ c.n → s.mem (uOffAddr c a) ≤ s.mem (uOffAddr c b) from
      (this u c.n hu le_rfl).trans (le_of_eq hun)
    intro a b hab hb; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact Nat.le_trans (ih (by omega))
        (by simpa only [Nat.add_assoc] using humono (a + d) (by omega))
  have hsum_deg : ∑ u : Fin c.n, (s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val)) =
      2 * evCount := by
    suffices ∀ k ≤ c.n, (∑ u : Fin c.n, if u.val < k then
        s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val) else 0) = s.mem (uOffAddr c k) by
      have h := this c.n le_rfl
      simp only [show ∀ u : Fin c.n, (if u.val < c.n then s.mem (uOffAddr c (u.val + 1)) -
        s.mem (uOffAddr c u.val) else 0) = s.mem (uOffAddr c (u.val + 1)) -
        s.mem (uOffAddr c u.val) from fun u => ite_eq_left u.isLt] at h
      exact h.trans hun
    intro k hk; induction k with
    | zero => simpa using hu0.symm
    | succ k ih =>
      rw [sum_fin_lt_succ (fun u => s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val))
        (by omega), ih (by omega)]; dsimp only; have := humono k (by omega); omega
  let visCount : Memory.State → ℕ := fun t =>
    (Finset.univ.filter fun v : Fin c.n => t.mem (discAddr c v.val) ≠ 0).card
  let scanned : Memory.State → ℕ := fun t =>
    ∑ u : Fin c.n, (t.mem (ptrAddr c u.val) - s.mem (uOffAddr c u.val))
  have hvis_le : ∀ t, visCount t ≤ c.n := fun t =>
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  let parOf : Memory.State → Fin c.n → ℕ := fun t v => t.mem (parAddr c v.val)
  let discOf : Memory.State → Fin c.n → ℕ := fun t v => t.mem (discAddr c v.val)
  let lowOf : Memory.State → Fin c.n → ℕ := fun t v => t.mem (lowAddr c v.val)
  have hstk_anc : ∀ (t : Memory.State) (top : ℕ) (hlt : ∀ i < top, t.mem (stkAddr c i) < c.n),
      (∀ i, i + 1 < top → t.mem (stkAddr c (i + 1)) ≠ 0 ∧
        t.mem (parAddr c (t.mem (stkAddr c (i + 1)))) = t.mem (stkAddr c i)) →
      ∀ i j (hi : i < top) (hj : j < top), i ≤ j →
        IsAnc (parOf t) ⟨t.mem (stkAddr c i), hlt i hi⟩ ⟨t.mem (stkAddr c j), hlt j hj⟩ := by
    intro t top hlt hchain i j hi hj hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij
    induction d with
    | zero => exact .refl _
    | succ d ih =>
      have hch := hchain (i + d) (by omega)
      exact (ih (by omega)).trans (.single hch.1 hch.2)
  unfold tarjanDFSProg
  rw [clientResult_bind, clientState_bind]
  set s1 := (Memory.spec 0).clientState s (fillRange ((discAddr c 0, 0), c.n))
  have hs1 := fillRange_spec (discAddr c 0) 0 c.n s
  rw [clientResult_bind, clientState_bind]
  set s2 := (Memory.spec 0).clientState s1 (copyRange ((uOffAddr c 0, ptrAddr c 0), c.n))
  have hs2 := copyRange_spec (src := uOffAddr c 0) (dst := ptrAddr c 0) (len := c.n)
    (Or.inl (by simp only [uOffAddr_eq, ptrAddr_eq]; omega)) s1
  rw [ite_eq_left hn, clientResult_bind_write, clientState_bind_write,
    clientResult_bind_write, clientState_bind_write,
    clientResult_bind_write, clientState_bind_write,
    clientResult_bind_write, clientState_bind_write,
    clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
  set s3 : Memory.State :=
    { mem := Function.update (Function.update (Function.update (Function.update s2.mem
        (discAddr c 0) 1) (lowAddr c 0) 1) (parAddr c 0) c.n) (stkAddr c 0) 0,
      frontier := s2.frontier }
  have huoff_s2 : ∀ u ≤ c.n, s2.mem (uOffAddr c u) = s.mem (uOffAddr c u) := fun u _ => by
    rw [hs2.2 _ (Or.inl (by simp only [uOffAddr_eq, ptrAddr_eq]; omega)),
      hs1.2 _ (Or.inl (by simp only [uOffAddr_eq, discAddr_eq]; omega))]
  have huadj_s2 : ∀ p < 2 * evCount, s2.mem (uAdjAddr c p) = s.mem (uAdjAddr c p) := fun p _ => by
    rw [hs2.2 _ (Or.inl (by simp only [uAdjAddr_eq, ptrAddr_eq]; omega)),
      hs1.2 _ (Or.inl (by simp only [uAdjAddr_eq, discAddr_eq]; omega))]
  have hs3_disc : ∀ v : Fin c.n, s3.mem (discAddr c v.val) = if v.val = 0 then 1 else 0 := by
    intro v; dsimp only [s3]
    rw [Function.update_of_ne (by simp only [stkAddr_eq, discAddr_eq]; omega),
      Function.update_of_ne (by simp only [parAddr_eq, discAddr_eq]; omega),
      Function.update_of_ne (by simp only [lowAddr_eq, discAddr_eq]; omega)]
    by_cases hv : v.val = 0
    · rw [hv, Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne (by simp only [discAddr_eq]; omega), ite_eq_right hv,
        hs2.2 _ (Or.inl (by simp only [discAddr_eq, ptrAddr_eq]; omega))]
      exact hs1.1 v.val v.isLt
  have hs3_ptr : ∀ u : Fin c.n, s3.mem (ptrAddr c u.val) = s.mem (uOffAddr c u.val) := by
    intro u; dsimp only [s3]
    repeat rw [Function.update_of_ne (by
      simp only [stkAddr_eq, parAddr_eq, lowAddr_eq, discAddr_eq, ptrAddr_eq]; omega)]
    have h1 := hs2.1 u.val u.isLt
    rw [show ptrAddr c 0 + u.val = ptrAddr c u.val from by simp only [ptrAddr_eq]; omega,
      show uOffAddr c 0 + u.val = uOffAddr c u.val from by simp only [uOffAddr_eq]; omega] at h1
    exact h1.trans (hs1.2 (uOffAddr c u.val) (Or.inl (by rw [uOffAddr_eq, discAddr_eq]; omega)))
  have hs3_vis : visCount s3 = 1 := by
    have hfilt : (Finset.univ.filter fun v : Fin c.n => s3.mem (discAddr c v.val) ≠ 0) =
        {⟨0, by omega⟩} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hs3_disc v]
      exact ⟨fun h => by_contra fun hne => by
          have : v.val ≠ 0 := fun heq => hne (Fin.ext heq); simp [this] at h,
        by rintro rfl; simp⟩
    exact (congrArg Finset.card hfilt).trans (Finset.card_singleton _)
  have hs3_scan : scanned s3 = 0 :=
    Finset.sum_eq_zero fun u _ => by rw [hs3_ptr u]; omega
  let I : ℕ → (ℕ × (ℕ × ℕ)) → Memory.State → Prop := fun rem st t =>
    st.2.1 = visCount t ∧
    st.1 ≤ st.2.1 ∧
    st.2.2 = (Finset.univ.filter fun w : Fin c.n =>
      discOf t w ≠ 0 ∧ w.val ≠ 0 ∧ parOf t w = 0).card ∧
    (∀ u ≤ c.n, t.mem (uOffAddr c u) = s.mem (uOffAddr c u)) ∧
    (∀ p < 2 * evCount, t.mem (uAdjAddr c p) = s.mem (uAdjAddr c p)) ∧
    (∀ u : Fin c.n, s.mem (uOffAddr c u.val) ≤ t.mem (ptrAddr c u.val) ∧
      t.mem (ptrAddr c u.val) ≤ s.mem (uOffAddr c (u.val + 1))) ∧
    (∀ u : Fin c.n, discOf t u = 0 → t.mem (ptrAddr c u.val) = s.mem (uOffAddr c u.val)) ∧
    discOf t ⟨0, by omega⟩ = 1 ∧
    (∀ v : Fin c.n, discOf t v ≤ st.2.1) ∧
    (∀ u v : Fin c.n, discOf t u ≠ 0 → discOf t u = discOf t v → u = v) ∧
    parOf t ⟨0, by omega⟩ = c.n ∧
    (∀ v : Fin c.n, discOf t v ≠ 0 → v.val ≠ 0 →
      ∃ hp : parOf t v < c.n, U.Adj ⟨parOf t v, hp⟩ v ∧
        discOf t ⟨parOf t v, hp⟩ ≠ 0 ∧ discOf t ⟨parOf t v, hp⟩ < discOf t v) ∧
    (∀ i < st.1, t.mem (stkAddr c i) < c.n ∧
      t.mem (discAddr c (t.mem (stkAddr c i))) ≠ 0) ∧
    (0 < st.1 → t.mem (stkAddr c 0) = 0) ∧
    (∀ i, i + 1 < st.1 → t.mem (stkAddr c (i + 1)) ≠ 0 ∧
      t.mem (parAddr c (t.mem (stkAddr c (i + 1)))) = t.mem (stkAddr c i)) ∧
    (∀ u : Fin c.n, ∀ q, s.mem (uOffAddr c u.val) ≤ q → q < t.mem (ptrAddr c u.val) →
      t.mem (discAddr c (s.mem (uAdjAddr c q))) ≠ 0) ∧
    (∀ u : Fin c.n, discOf t u ≠ 0 → (∀ i < st.1, t.mem (stkAddr c i) ≠ u.val) →
      t.mem (ptrAddr c u.val) = s.mem (uOffAddr c (u.val + 1))) ∧
    (∀ x y : Fin c.n, discOf t x ≠ 0 → (∀ i < st.1, t.mem (stkAddr c i) ≠ x.val) →
      U.Adj x y → IsAnc (parOf t) x y ∨ IsAnc (parOf t) y x) ∧
    (∀ u : Fin c.n, discOf t u ≠ 0 → lowOf t u ≤ discOf t u) ∧
    (∀ u : Fin c.n, discOf t u ≠ 0 → ∀ q, s.mem (uOffAddr c u.val) ≤ q →
      q < t.mem (ptrAddr c u.val) →
      s.mem (uAdjAddr c q) ≠ parOf t u →
      lowOf t u ≤ t.mem (discAddr c (s.mem (uAdjAddr c q)))) ∧
    (∀ u w : Fin c.n, discOf t w ≠ 0 → (∀ i < st.1, t.mem (stkAddr c i) ≠ w.val) →
      w.val ≠ 0 → parOf t w = u.val → lowOf t u ≤ lowOf t w) ∧
    (∀ u : Fin c.n, discOf t u ≠ 0 → lowOf t u = discOf t u ∨
      ∃ x y : Fin c.n, IsAnc (parOf t) u x ∧ discOf t x ≠ 0 ∧ discOf t y ≠ 0 ∧
        U.Adj x y ∧ y.val ≠ parOf t x ∧ discOf t y = lowOf t u) ∧
    (st.1 = 0 ∨ st.1 + (c.n - st.2.1) + (2 * evCount - scanned t) ≤ rem)
  have hinv := iterate_invariant_of tarjanStep c I
    (fun rem st t hI => by
      rcases st with ⟨top, timer, rch⟩
      obtain ⟨htim_eq, htop_le_tim, hrch_eq, huoff_eq, huadj_eq, hptr, hwhite_ptr, hd0, hd_le,
        hd_inj, hp0, hpar_ok, hstk, hstk0, hchain, hscan, hblk, hnocross, hlow_le, hlow_back,
        hlow_child, hlow_wit, hpot⟩ := hI
      dsimp only at htim_eq htop_le_tim hrch_eq hd_le hstk hstk0 hchain hblk hnocross
      dsimp only at hlow_child hpot
      have hkeep_wit : ∀ (m' : ℕ → ℕ),
          (∀ v : Fin c.n, m' (discAddr c v.val) = t.mem (discAddr c v.val)) →
          (∀ v : Fin c.n, m' (parAddr c v.val) = t.mem (parAddr c v.val)) →
          ∀ v : Fin c.n, discOf t v ≠ 0 → m' (lowAddr c v.val) = t.mem (lowAddr c v.val) →
          m' (lowAddr c v.val) = m' (discAddr c v.val) ∨
          ∃ x y : Fin c.n, IsAnc (fun z => m' (parAddr c z.val)) v x ∧
            m' (discAddr c x.val) ≠ 0 ∧ m' (discAddr c y.val) ≠ 0 ∧ U.Adj x y ∧
            y.val ≠ m' (parAddr c x.val) ∧ m' (discAddr c y.val) = m' (lowAddr c v.val) := by
        intro m' hmd hmp v hv hlv
        rw [hlv, hmd v, show (fun z : Fin c.n => m' (parAddr c z.val)) = parOf t from funext hmp]
        rcases hlow_wit v hv with heq | ⟨x, y, hvx, hx, hy, hxy, hypar, hdy⟩
        · exact Or.inl heq
        · exact Or.inr ⟨x, y, hvx, by rwa [hmd x], by rwa [hmd y], hxy,
            by rwa [hmp x], by rwa [hmd y]⟩
      have hsame_disc_par : ∀ (m' : ℕ → ℕ) (top' : ℕ), top' ≤ top →
          (∀ v : Fin c.n, m' (discAddr c v.val) = t.mem (discAddr c v.val)) →
          (∀ v : Fin c.n, m' (parAddr c v.val) = t.mem (parAddr c v.val)) →
          (∀ i < top, m' (stkAddr c i) = t.mem (stkAddr c i)) →
          (m' (discAddr c 0) = 1) ∧
          (∀ v : Fin c.n, m' (discAddr c v.val) ≤ timer) ∧
          (∀ x y : Fin c.n, m' (discAddr c x.val) ≠ 0 →
            m' (discAddr c x.val) = m' (discAddr c y.val) → x = y) ∧
          (m' (parAddr c 0) = c.n) ∧
          (∀ v : Fin c.n, m' (discAddr c v.val) ≠ 0 → v.val ≠ 0 →
            ∃ hp : m' (parAddr c v.val) < c.n, U.Adj ⟨m' (parAddr c v.val), hp⟩ v ∧
              m' (discAddr c (m' (parAddr c v.val))) ≠ 0 ∧
              m' (discAddr c (m' (parAddr c v.val))) < m' (discAddr c v.val)) ∧
          (∀ i < top', m' (stkAddr c i) < c.n ∧ m' (discAddr c (m' (stkAddr c i))) ≠ 0) ∧
          (0 < top' → m' (stkAddr c 0) = 0) ∧
          (∀ i, i + 1 < top' → m' (stkAddr c (i + 1)) ≠ 0 ∧
            m' (parAddr c (m' (stkAddr c (i + 1)))) = m' (stkAddr c i)) :=
        fun m' top' htle hmd hmp hms =>
          ⟨(hmd ⟨0, by omega⟩).trans hd0, fun v => (hmd v).symm ▸ hd_le v,
           fun x y hx hxy => hd_inj x y (by rwa [hmd x] at hx)
             ((hmd x).symm.trans (hxy.trans (hmd y))),
           (hmp ⟨0, by omega⟩).trans hp0,
           fun v hv hv0 => by
             rw [hmd v] at hv; rw [hmp v]; obtain ⟨hp, ha, h1, h2⟩ := hpar_ok v hv hv0
             exact ⟨hp, ha, by rwa [hmd ⟨parOf t v, hp⟩],
               by rw [hmd ⟨parOf t v, hp⟩, hmd v]; exact h2⟩,
           fun i hi => by
             rw [hms i (by omega)]; obtain ⟨h1, h2⟩ := hstk i (by omega)
             exact ⟨h1, by rwa [hmd ⟨t.mem (stkAddr c i), h1⟩]⟩,
           fun h0 => (hms 0 (by omega)).trans (hstk0 (by omega)),
           fun i hi => by
             rw [hms (i + 1) (by omega), hms i (by omega)]
             obtain ⟨h1, _⟩ := hstk (i + 1) (by omega)
             rw [hmp ⟨t.mem (stkAddr c (i + 1)), h1⟩]; exact hchain i (by omega)⟩
      have hvc_le := hvis_le t
      have htop_le : top ≤ c.n := le_trans htop_le_tim (by omega)
      unfold tarjanStep
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases htop0 : 0 < top
      · rw [ite_eq_left ⟨htop0, htop_le⟩, clientResult_bind_read, clientState_bind_read]
        obtain ⟨hu_lt, hu_vis⟩ := hstk (top - 1) (by omega)
        let u : Fin c.n := ⟨t.mem (stkAddr c (top - 1)), hu_lt⟩
        rw [ite_eq_left hu_lt, clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read]
        have hhi_eq : t.mem (uOffAddr c (u.val + 1)) = s.mem (uOffAddr c (u.val + 1)) :=
          huoff_eq (u.val + 1) (by omega)
        by_cases hpu : t.mem (ptrAddr c u.val) < s.mem (uOffAddr c (u.val + 1))
        · have hpu_2ev : t.mem (ptrAddr c u.val) < 2 * evCount :=
            lt_of_lt_of_le hpu (hu_le (u.val + 1) (by omega))
          have hcond : t.mem (ptrAddr c u.val) < t.mem (uOffAddr c (u.val + 1)) ∧
              t.mem (ptrAddr c u.val) < 2 * c.evCap := ⟨by rwa [hhi_eq], by omega⟩
          rw [ite_eq_left hcond, clientResult_bind_write, clientState_bind_write,
            clientResult_bind_read, clientState_bind_read]
          set ptr_u := t.mem (ptrAddr c u.val)
          have huadj_upd : Function.update t.mem (ptrAddr c (t.mem (stkAddr c (top - 1))))
              (ptr_u + 1) (uAdjAddr c ptr_u) = s.mem (uAdjAddr c ptr_u) := by
            rw [Function.update_of_ne (by simp only [uAdjAddr_eq, ptrAddr_eq]; omega),
              huadj_eq ptr_u hpu_2ev]
          have hw_lt : s.mem (uAdjAddr c ptr_u) < c.n := hult ptr_u hpu_2ev
          let w : Fin c.n := ⟨s.mem (uAdjAddr c ptr_u), hw_lt⟩
          have hU_uw : U.Adj u w := (huadj u w).mp ⟨ptr_u, (hptr u).1, hpu, rfl⟩
          have hscanned_inc : ∀ m' : ℕ → ℕ,
              (∀ x : Fin c.n, m' (ptrAddr c x.val) =
                if x = u then ptr_u + 1 else t.mem (ptrAddr c x.val)) →
              scanned ⟨m', t.frontier⟩ = scanned t + 1 := fun m' hm' => by
            dsimp only [scanned]
            have h1 : ∀ x : Fin c.n, m' (ptrAddr c x.val) - s.mem (uOffAddr c x.val) =
                Function.update (fun y : Fin c.n => t.mem (ptrAddr c y.val) -
                  s.mem (uOffAddr c y.val)) u
                  ((t.mem (ptrAddr c u.val) - s.mem (uOffAddr c u.val)) + 1) x := by
              intro x; rw [hm' x]
              by_cases hxu : x = u
              · subst hxu; have := (hptr u).1
                simp only [ite_true, Function.update_self, ptr_u]; omega
              · simp [hxu]
            simp_rw [h1]
            exact sum_fin_update_succ _ u
          have hsc_lt : scanned t < 2 * evCount := by
            have hlt_u : t.mem (ptrAddr c u.val) - s.mem (uOffAddr c u.val) <
                s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val) := by
              have := (hptr u).1; omega
            have hsum_lt : ∑ x : Fin c.n, (t.mem (ptrAddr c x.val) - s.mem (uOffAddr c x.val)) <
                ∑ x : Fin c.n, (s.mem (uOffAddr c (x.val + 1)) - s.mem (uOffAddr c x.val)) :=
              Finset.sum_lt_sum (fun x _ => Nat.sub_le_sub_right (hptr x).2 _)
                ⟨u, Finset.mem_univ u, hlt_u⟩
            exact hsum_lt.trans_eq hsum_deg
          dsimp only
          simp only [huadj_upd]
          rw [ite_eq_left hw_lt, clientResult_bind_read, clientState_bind_read]
          have hdisc_upd : Function.update t.mem (ptrAddr c (t.mem (stkAddr c (top - 1))))
              (ptr_u + 1) (discAddr c (s.mem (uAdjAddr c ptr_u))) =
              t.mem (discAddr c (s.mem (uAdjAddr c ptr_u))) :=
            Function.update_of_ne (by simp only [discAddr_eq, ptrAddr_eq]; omega) _ _
          dsimp only
          simp only [hdisc_upd]
          by_cases hdw0 : t.mem (discAddr c w.val) = 0
          · -- Branch 1: tree edge `u → w`, discover `w`
            have hw_ne0 : w.val ≠ 0 := fun h0 => by
              have : w = ⟨0, by omega⟩ := Fin.ext h0
              rw [this] at hdw0; dsimp only [discOf] at hd0 hdw0; omega
            have htim_lt : timer < c.n := by
              rw [htim_eq]
              have hnot : w ∉ Finset.univ.filter fun v : Fin c.n =>
                  t.mem (discAddr c v.val) ≠ 0 := by simp [hdw0]
              have hlt : (Finset.univ.filter fun v : Fin c.n =>
                  t.mem (discAddr c v.val) ≠ 0).card < (Finset.univ : Finset (Fin c.n)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.filter_subset _ _, fun heq => hnot (heq.symm ▸ Finset.mem_univ w)⟩)
              simpa [visCount, Fintype.card_fin] using hlt
            have htop_lt_n : top < c.n := lt_of_le_of_lt htop_le_tim htim_lt
            rw [ite_eq_left hdw0, ite_eq_left htim_lt,
              clientResult_bind_write, clientState_bind_write,
              clientResult_bind_write, clientState_bind_write,
              clientResult_bind_write, clientState_bind_write,
              clientResult_bind, clientState_bind]
            unfold pushTarjanStk
            dsimp only
            rw [ite_eq_left htop_lt_n, clientResult_bind_write, clientState_bind_write,
              clientResult_pure, clientState_pure]
            set m' := Function.update (Function.update (Function.update (Function.update
              (Function.update t.mem (ptrAddr c u.val) (ptr_u + 1))
              (discAddr c w.val) (timer + 1)) (lowAddr c w.val) (timer + 1))
              (parAddr c w.val) u.val) (stkAddr c top) w.val
            have hres_rch : (Memory.spec 0).clientResult ⟨m', t.frontier⟩
                (if u.val = 0 then pure (top + 1, (timer + 1, rch + 1))
                 else pure (top + 1, (timer + 1, rch))) =
                (top + 1, (timer + 1, if u.val = 0 then rch + 1 else rch)) := by
              split_ifs <;> rw [clientResult_pure]
            have hst_rch : (Memory.spec 0).clientState ⟨m', t.frontier⟩
                (if u.val = 0 then pure (top + 1, (timer + 1, rch + 1))
                 else pure (top + 1, (timer + 1, rch))) = ⟨m', t.frontier⟩ := by
              split_ifs <;> rw [clientState_pure]
            change I rem ((Memory.spec 0).clientResult ⟨m', t.frontier⟩ _)
              ((Memory.spec 0).clientState ⟨m', t.frontier⟩ _)
            rw [hres_rch, hst_rch]
            have hm'_uoff : ∀ x ≤ c.n, m' (uOffAddr c x) = s.mem (uOffAddr c x) := fun x hx => by
              dsimp only [m']
              repeat rw [Function.update_of_ne (by
                simp only [stkAddr_eq, parAddr_eq, lowAddr_eq, discAddr_eq, ptrAddr_eq,
                  uOffAddr_eq]; omega)]
              exact huoff_eq x hx
            have hm'_uadj : ∀ q < 2 * evCount, m' (uAdjAddr c q) = s.mem (uAdjAddr c q) :=
              fun q hq => by
                dsimp only [m']
                repeat rw [Function.update_of_ne (by
                  simp only [stkAddr_eq, parAddr_eq, lowAddr_eq, discAddr_eq, ptrAddr_eq,
                    uAdjAddr_eq]; omega)]
                exact huadj_eq q hq
            have hm'_ptr : ∀ x : Fin c.n, m' (ptrAddr c x.val) =
                if x = u then ptr_u + 1 else t.mem (ptrAddr c x.val) := fun x => by
              dsimp only [m']
              repeat rw [Function.update_of_ne (by
                simp only [stkAddr_eq, parAddr_eq, lowAddr_eq, discAddr_eq, ptrAddr_eq]; omega)]
              by_cases hxu : x = u
              · subst hxu; simp only [Function.update_self, ite_true]
              · have hne : x.val ≠ u.val := fun h => hxu (Fin.ext h)
                rw [Function.update_of_ne (by simp only [ptrAddr_eq]; omega), ite_eq_right hxu]
            have hm'_disc : ∀ v : Fin c.n, m' (discAddr c v.val) =
                if v = w then timer + 1 else t.mem (discAddr c v.val) := fun v => by
              dsimp only [m']
              repeat rw [Function.update_of_ne (by
                simp only [stkAddr_eq, parAddr_eq, lowAddr_eq, discAddr_eq]; omega)]
              by_cases hvw : v = w
              · subst hvw; simp only [Function.update_self, ite_true]
              · have hne : v.val ≠ w.val := fun h => hvw (Fin.ext h)
                rw [Function.update_of_ne (by simp only [discAddr_eq]; omega),
                  Function.update_of_ne (by simp only [ptrAddr_eq, discAddr_eq]; omega),
                  ite_eq_right hvw]
            have hm'_low : ∀ v : Fin c.n, m' (lowAddr c v.val) =
                if v = w then timer + 1 else t.mem (lowAddr c v.val) := fun v => by
              dsimp only [m']
              repeat rw [Function.update_of_ne (by
                simp only [stkAddr_eq, parAddr_eq, lowAddr_eq]; omega)]
              by_cases hvw : v = w
              · subst hvw; simp only [Function.update_self, ite_true]
              · have hne : v.val ≠ w.val := fun h => hvw (Fin.ext h)
                rw [Function.update_of_ne (by simp only [lowAddr_eq]; omega),
                  Function.update_of_ne (by simp only [discAddr_eq, lowAddr_eq]; omega),
                  Function.update_of_ne (by rw [ptrAddr_eq, lowAddr_eq]; omega), ite_eq_right hvw]
            have hm'_par : ∀ v : Fin c.n, m' (parAddr c v.val) =
                if v = w then u.val else t.mem (parAddr c v.val) := fun v => by
              dsimp only [m']
              rw [Function.update_of_ne (by simp only [stkAddr_eq, parAddr_eq]; omega)]
              by_cases hvw : v = w
              · subst hvw; simp only [Function.update_self, ite_true]
              · have hne : v.val ≠ w.val := fun h => hvw (Fin.ext h)
                rw [Function.update_of_ne (by simp only [parAddr_eq]; omega)]
                repeat rw [Function.update_of_ne (by
                  simp only [lowAddr_eq, discAddr_eq, ptrAddr_eq, parAddr_eq]; omega)]
                rw [ite_eq_right hvw]
            have hm'_stk : ∀ i < top + 1, m' (stkAddr c i) =
                if i = top then w.val else t.mem (stkAddr c i) := fun i _ => by
              dsimp only [m']
              by_cases hit : i = top
              · subst hit; simp only [Function.update_self, ite_true]
              · rw [Function.update_of_ne (by simp only [stkAddr_eq]; omega)]
                repeat rw [Function.update_of_ne (by
                  simp only [parAddr_eq, lowAddr_eq, discAddr_eq, ptrAddr_eq, stkAddr_eq]; omega)]
                rw [ite_eq_right hit]
            have hvis_inc : visCount ⟨m', t.frontier⟩ = visCount t + 1 := by
              dsimp only [visCount]
              have h1 : ∀ v : Fin c.n, m' (discAddr c v.val) =
                  Function.update (fun y : Fin c.n => t.mem (discAddr c y.val))
                    w (timer + 1) v := fun v => by
                rw [hm'_disc v]; split_ifs with hvw
                · subst hvw; simp
                · simp [hvw]
              simp_rw [h1]; exact card_filter_ne_zero_update _ w hdw0 (by omega)
            have hsc_inc : scanned ⟨m', t.frontier⟩ = scanned t + 1 := hscanned_inc m' hm'_ptr
            have hrch_upd : (if u.val = 0 then rch + 1 else rch) =
                (Finset.univ.filter fun x : Fin c.n =>
                  m' (discAddr c x.val) ≠ 0 ∧ x.val ≠ 0 ∧
                    m' (parAddr c x.val) = 0).card := by
              rw [hrch_eq]
              by_cases hu0 : u.val = 0
              · rw [ite_eq_left hu0]
                have hnot : w ∉ Finset.univ.filter (fun x : Fin c.n =>
                    discOf t x ≠ 0 ∧ x.val ≠ 0 ∧ parOf t x = 0) := by simp [discOf, hdw0]
                have hfilt : (Finset.univ.filter fun x : Fin c.n =>
                    m' (discAddr c x.val) ≠ 0 ∧ x.val ≠ 0 ∧ m' (parAddr c x.val) = 0) =
                    insert w (Finset.univ.filter fun x : Fin c.n =>
                      discOf t x ≠ 0 ∧ x.val ≠ 0 ∧ parOf t x = 0) := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    hm'_disc x, hm'_par x, discOf, parOf]
                  by_cases hxw : x = w
                  · subst hxw; simp [hw_ne0, hu0]
                  · simp [hxw]
                rw [hfilt, Finset.card_insert_of_notMem hnot]
              · rw [ite_eq_right hu0]; congr 1; ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm'_disc x, hm'_par x,
                  discOf, parOf]
                by_cases hxw : x = w
                · subst hxw; simp [hu0, hdw0]
                · simp [hxw]
            have hanc_pres : ∀ a b : Fin c.n, discOf t b ≠ 0 →
                IsAnc (parOf t) a b →
                IsAnc (parOf ⟨m', t.frontier⟩) a b := fun a b hb hab => by
              refine IsAnc.mono_of_eq (P := fun z => discOf t z ≠ 0) ?_ ?_ hab hb
              · intro x y hy0 hpy hy
                obtain ⟨hp, _, hdp_ne, _⟩ := hpar_ok y hy hy0
                rwa [show (⟨parOf t y, hp⟩ : Fin c.n) = x from Fin.ext hpy] at hdp_ne
              · intro z hz
                have hzw : z ≠ w := fun h => by subst h; exact hz hdw0
                dsimp only [parOf]; rw [hm'_par z, ite_eq_right hzw]
            have hu_ne_w : u ≠ w := fun h => hu_vis (by
              have hv := congrArg Fin.val h; dsimp only [u] at hv; rw [hv]; exact hdw0)
            have hnot_push : ∀ x : Fin c.n, (∀ i < top + 1, m' (stkAddr c i) ≠ x.val) →
                x ≠ w ∧ ∀ i < top, t.mem (stkAddr c i) ≠ x.val := fun x hnot =>
              ⟨fun h => absurd (by rw [hm'_stk top (by omega), ite_eq_left rfl, ← h])
                (hnot top (by omega)),
               fun i hi => by
                 have := hnot i (by omega)
                 rwa [hm'_stk i (by omega), ite_eq_right (by omega)] at this⟩
            have hqw_inc : ∀ x : Fin c.n, ∀ q < m' (ptrAddr c x.val),
                s.mem (uAdjAddr c q) < c.n := fun x q hq2 => by
              rw [hm'_ptr x] at hq2
              exact hult q (lt_of_lt_of_le hq2 (by
                split_ifs with hxu
                · subst hxu
                  exact Nat.le_trans (Nat.succ_le_of_lt hpu) (hu_le (u.val + 1) (by omega))
                · exact Nat.le_trans (hptr x).2 (hu_le (x.val + 1) (by omega))))
            dsimp only [discOf, lowOf] at hd_le hlow_le
            dsimp only [I, discOf, parOf, lowOf]
            refine ⟨by omega, by omega, hrch_upd, hm'_uoff, hm'_uadj,
              fun x => by
                rw [hm'_ptr x]; split_ifs with hxu
                · subst hxu; have := (hptr u).1; omega
                · exact hptr x,
              fun x hx0 => by
                by_cases hxw : x = w
                · rw [hm'_disc x, ite_eq_left hxw] at hx0; omega
                · rw [hm'_disc x, ite_eq_right hxw] at hx0
                  have hxu : x ≠ u := fun h => hu_vis (by
                    have hv := congrArg Fin.val h; dsimp only [u] at hv; rw [← hv]; exact hx0)
                  rw [hm'_ptr x, ite_eq_right hxu]
                  exact hwhite_ptr x hx0,
              by
                have h0w : (⟨0, by omega⟩ : Fin c.n) ≠ w :=
                  fun h => hw_ne0 (congrArg Fin.val h).symm
                rw [hm'_disc ⟨0, by omega⟩, ite_eq_right h0w]; exact hd0,
              fun v => by
                rw [hm'_disc v]; split_ifs
                · exact le_rfl
                · exact le_trans (hd_le v) (Nat.le_succ _),
              fun x y hx hxy => by
                rw [hm'_disc x] at hx hxy
                rw [hm'_disc y] at hxy
                split_ifs at hx hxy with hxw hyw hyw
                · exact hxw.trans hyw.symm
                · have := hd_le y; omega
                · have := hd_le x; omega
                · exact hd_inj x y hx hxy,
              by
                have h0w : (⟨0, by omega⟩ : Fin c.n) ≠ w :=
                  fun h => hw_ne0 (congrArg Fin.val h).symm
                rw [hm'_par ⟨0, by omega⟩, ite_eq_right h0w]; exact hp0,
              fun v hv hv0 => by
                rw [hm'_disc v] at hv
                by_cases hvw : v = w
                · subst hvw
                  rw [hm'_par w, ite_eq_left rfl]
                  refine ⟨u.isLt, hU_uw, ?_, ?_⟩
                  · rw [hm'_disc u, ite_eq_right hu_ne_w]; exact hu_vis
                  · rw [hm'_disc u, ite_eq_right hu_ne_w, hm'_disc w, ite_eq_left rfl]
                    have := hd_le u; omega
                · rw [ite_eq_right hvw] at hv
                  rw [hm'_par v, ite_eq_right hvw]
                  obtain ⟨hp, hadj, hdp_ne, hdp_lt⟩ := hpar_ok v hv hv0
                  have hpw : (⟨parOf t v, hp⟩ : Fin c.n) ≠ w := fun h => by
                    rw [h] at hdp_ne; exact hdp_ne hdw0
                  refine ⟨hp, hadj, ?_, ?_⟩
                  · rw [hm'_disc ⟨parOf t v, hp⟩, ite_eq_right hpw]; exact hdp_ne
                  · rw [hm'_disc ⟨parOf t v, hp⟩, ite_eq_right hpw, hm'_disc v,
                      ite_eq_right hvw]
                    exact hdp_lt,
              fun i hi => by
                rw [hm'_stk i hi]
                by_cases hit : i = top
                · subst hit; rw [ite_eq_left rfl]
                  exact ⟨w.isLt, by rw [hm'_disc w, ite_eq_left rfl]; omega⟩
                · rw [ite_eq_right hit]
                  obtain ⟨h1, h2⟩ := hstk i (by omega)
                  refine ⟨h1, ?_⟩
                  have hne_w : (⟨t.mem (stkAddr c i), h1⟩ : Fin c.n) ≠ w := fun h => by
                    have := congrArg Fin.val h; dsimp only at this; rw [this] at h2; exact h2 hdw0
                  rw [hm'_disc ⟨t.mem (stkAddr c i), h1⟩, ite_eq_right hne_w]; exact h2,
              fun _ => by rw [hm'_stk 0 (by omega), ite_eq_right (by omega)]; exact hstk0 htop0,
              fun i hi => by
                rw [hm'_stk (i + 1) hi, hm'_stk i (by omega)]
                by_cases hit : i + 1 = top
                · rw [ite_eq_left hit, ite_eq_right (by omega)]
                  have hi_eq : i = top - 1 := by omega
                  rw [hi_eq, hm'_par w, ite_eq_left rfl]
                  exact ⟨hw_ne0, rfl⟩
                · rw [ite_eq_right hit, ite_eq_right (by omega)]
                  obtain ⟨h1, h2⟩ := hstk (i + 1) (by omega)
                  have hne_w : (⟨t.mem (stkAddr c (i + 1)), h1⟩ : Fin c.n) ≠ w := fun h => by
                    have := congrArg Fin.val h; dsimp only at this; rw [this] at h2; exact h2 hdw0
                  rw [hm'_par ⟨t.mem (stkAddr c (i + 1)), h1⟩, ite_eq_right hne_w]
                  exact hchain i (by omega),
              fun x q hq1 hq2 => by
                have hqw_lt := hqw_inc x q hq2; rw [hm'_ptr x] at hq2
                rw [hm'_disc ⟨s.mem (uAdjAddr c q), hqw_lt⟩]; split_ifs with hqw
                · omega
                · split_ifs at hq2 with hxu
                  · subst hxu
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | rfl
                    · exact hscan u q hq1 hlt
                    · exact absurd (Fin.ext rfl) hqw
                  · exact hscan x q hq1 hq2,
              fun x hx hnot => by
                obtain ⟨hxw, hnot_old⟩ := hnot_push x hnot
                rw [hm'_disc x, ite_eq_right hxw] at hx
                have hxu : x ≠ u := fun h => by subst h; exact hnot_old (top - 1) (by omega) rfl
                rw [hm'_ptr x, ite_eq_right hxu]; exact hblk x hx hnot_old,
              fun x y hx hnot hxy => by
                obtain ⟨hxw, hnot_old⟩ := hnot_push x hnot
                rw [hm'_disc x, ite_eq_right hxw] at hx
                have hy_vis : discOf t y ≠ 0 := by
                  obtain ⟨q, hq1, hq2, hqval⟩ := (huadj x y).mpr hxy
                  have := hscan x q hq1 (by rwa [hblk x hx hnot_old]); rwa [hqval] at this
                rcases hnocross x y hx hnot_old hxy with h1 | h2
                · exact Or.inl (hanc_pres x y hy_vis h1)
                · exact Or.inr (hanc_pres y x hx h2),
              fun x hx => by
                rw [hm'_low x, hm'_disc x]; split_ifs with hxw
                · exact le_rfl
                · rw [hm'_disc x, ite_eq_right hxw] at hx; exact hlow_le x hx,
              fun x hx q hq1 hq2 hqpar => by
                have hqw_lt := hqw_inc x q hq2; rw [hm'_ptr x] at hq2
                by_cases hxw : x = w
                · subst hxw; rw [ite_eq_right hu_ne_w.symm] at hq2
                  have := hwhite_ptr w hdw0; omega
                · rw [hm'_low x, ite_eq_right hxw]
                  rw [hm'_disc x, ite_eq_right hxw] at hx; rw [hm'_par x, ite_eq_right hxw] at hqpar
                  rw [hm'_disc ⟨s.mem (uAdjAddr c q), hqw_lt⟩]; split_ifs with hqw
                  · have := hlow_le x hx; have := hd_le x; omega
                  · split_ifs at hq2 with hxu
                    · subst hxu
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | rfl
                      · exact hlow_back u hx q hq1 hlt hqpar
                      · exact absurd (Fin.ext rfl) hqw
                    · exact hlow_back x hx q hq1 hq2 hqpar,
              fun x y hy hnot hy0 hpar_yx => by
                obtain ⟨hyw, hnot_old⟩ := hnot_push y hnot
                rw [hm'_disc y, ite_eq_right hyw] at hy; rw [hm'_par y, ite_eq_right hyw] at hpar_yx
                have hx_vis : discOf t x ≠ 0 := by
                  obtain ⟨hp, _, hdp_ne, _⟩ := hpar_ok y hy hy0
                  rwa [show (⟨parOf t y, hp⟩ : Fin c.n) = x from Fin.ext hpar_yx] at hdp_ne
                have hxw : x ≠ w := fun h => by subst h; exact hx_vis hdw0
                rw [hm'_low x, ite_eq_right hxw, hm'_low y, ite_eq_right hyw]
                exact hlow_child x y hy hnot_old hy0 hpar_yx,
              fun v hv => by
                rw [hm'_disc v] at hv; by_cases hvw : v = w
                · subst hvw; simp only [hm'_low w, hm'_disc w, ite_true]; exact Or.inl trivial
                · rw [ite_eq_right hvw] at hv; simp only [hm'_low v, hm'_disc v, ite_eq_right hvw]
                  rcases hlow_wit v hv with heq | ⟨x, y, hvx, hx, hy, hxy, hypar, hdy⟩
                  · exact Or.inl heq
                  · have hxw : x ≠ w := fun h => by subst h; exact hx hdw0
                    have hyw : y ≠ w := fun h => by subst h; exact hy hdw0
                    exact Or.inr ⟨x, y, hanc_pres v x hx hvx,
                      by rw [hm'_disc x, ite_eq_right hxw]; exact hx,
                      by rw [hm'_disc y, ite_eq_right hyw]; exact hy, hxy,
                      by rw [hm'_par x, ite_eq_right hxw]; exact hypar,
                      by rw [hm'_disc y, ite_eq_right hyw]; exact hdy⟩,
              Or.inr (by rcases hpot with h0 | hle <;> omega)⟩
          · -- Branch 2 (unified): already discovered neighbor `w` (`disc[w] ≠ 0`)
            rw [ite_eq_right hdw0, clientResult_bind_read, clientState_bind_read]
            have hpar_upd : Function.update t.mem (ptrAddr c (t.mem (stkAddr c (top - 1))))
                (ptr_u + 1) (parAddr c (t.mem (stkAddr c (top - 1)))) =
                t.mem (parAddr c (t.mem (stkAddr c (top - 1)))) :=
              Function.update_of_ne (by simp only [parAddr_eq, ptrAddr_eq]; omega) _ _
            dsimp only
            simp only [hpar_upd]
            set m1 := Function.update t.mem (ptrAddr c u.val) (ptr_u + 1)
            let newLow : ℕ :=
              if s.mem (uAdjAddr c ptr_u) ≠ t.mem (parAddr c u.val) then
                min (t.mem (lowAddr c u.val)) (t.mem (discAddr c w.val))
              else t.mem (lowAddr c u.val)
            have hlow_upd : m1 (lowAddr c u.val) = t.mem (lowAddr c u.val) :=
              Function.update_of_ne (by simp only [lowAddr_eq, ptrAddr_eq]; omega) _ _
            have hbranch2_res : (Memory.spec 0).clientResult ⟨m1, t.frontier⟩
                (if s.mem (uAdjAddr c ptr_u) ≠ t.mem (parAddr c u.val) then do
                    minLowWrite ((c, u.val), t.mem (discAddr c w.val))
                    pure (top, (timer, rch))
                  else pure (top, (timer, rch))) = (top, (timer, rch)) := by
              by_cases hne : s.mem (uAdjAddr c ptr_u) ≠ t.mem (parAddr c u.val)
              · rw [ite_eq_left hne, clientResult_bind, clientResult_pure]
              · rw [ite_eq_right hne, clientResult_pure]
            have hbranch2_st : (Memory.spec 0).clientState ⟨m1, t.frontier⟩
                (if s.mem (uAdjAddr c ptr_u) ≠ t.mem (parAddr c u.val) then do
                    minLowWrite ((c, u.val), t.mem (discAddr c w.val))
                    pure (top, (timer, rch))
                  else pure (top, (timer, rch))) =
                ⟨Function.update m1 (lowAddr c u.val) newLow, t.frontier⟩ := by
              by_cases hne : s.mem (uAdjAddr c ptr_u) ≠ t.mem (parAddr c u.val)
              · rw [ite_eq_left hne, clientState_bind, clientState_pure]
                unfold minLowWrite; dsimp only
                rw [ite_eq_left hu_lt, clientState_bind_read]
                dsimp only; simp only [hlow_upd]
                by_cases hlt : t.mem (discAddr c w.val) < t.mem (lowAddr c u.val)
                · rw [ite_eq_left hlt, clientState_write]
                  congr 1; simp [newLow, hne, Nat.min_eq_right (le_of_lt hlt)]
                · rw [ite_eq_right hlt, clientState_pure]
                  have heq : newLow = m1 (lowAddr c u.val) := by
                    rw [hlow_upd]; simp [newLow, hne, Nat.min_eq_left (Nat.le_of_not_lt hlt)]
                  rw [heq, Function.update_eq_self]
              · rw [ite_eq_right hne, clientState_pure]
                have heq : newLow = m1 (lowAddr c u.val) := by
                  rw [hlow_upd]; simp [newLow, hne]
                rw [heq, Function.update_eq_self]
            change I rem ((Memory.spec 0).clientResult ⟨m1, t.frontier⟩ _)
              ((Memory.spec 0).clientState ⟨m1, t.frontier⟩ _)
            rw [hbranch2_res, hbranch2_st]
            set m' := Function.update m1 (lowAddr c u.val) newLow
            have hm'_uoff : ∀ x ≤ c.n, m' (uOffAddr c x) = s.mem (uOffAddr c x) := fun x hx =>
              ((Function.update_of_ne (by simp only [lowAddr_eq, uOffAddr_eq]; omega) _ _).trans
                (Function.update_of_ne (by simp only [ptrAddr_eq, uOffAddr_eq]; omega) _ _)).trans
                (huoff_eq x hx)
            have hm'_uadj : ∀ q < 2 * evCount, m' (uAdjAddr c q) = s.mem (uAdjAddr c q) :=
              fun q hq =>
                ((Function.update_of_ne (by simp only [lowAddr_eq, uAdjAddr_eq]; omega) _ _).trans
                  (Function.update_of_ne (by simp only [ptrAddr_eq, uAdjAddr_eq]; omega) _ _)).trans
                  (huadj_eq q hq)
            have hm'_disc : ∀ v : Fin c.n, m' (discAddr c v.val) = t.mem (discAddr c v.val) :=
              fun v => (Function.update_of_ne (by rw [lowAddr_eq, discAddr_eq]; omega) _ _).trans
                (Function.update_of_ne (by simp only [ptrAddr_eq, discAddr_eq]; omega) _ _)
            have hm'_par : ∀ v : Fin c.n, m' (parAddr c v.val) = t.mem (parAddr c v.val) :=
              fun v => (Function.update_of_ne (by rw [lowAddr_eq, parAddr_eq]; omega) _ _).trans
                (Function.update_of_ne (by simp only [ptrAddr_eq, parAddr_eq]; omega) _ _)
            have hm'_stk : ∀ i < top, m' (stkAddr c i) = t.mem (stkAddr c i) := fun i _ =>
              (Function.update_of_ne (by simp only [lowAddr_eq, stkAddr_eq]; omega) _ _).trans
                (Function.update_of_ne (by simp only [ptrAddr_eq, stkAddr_eq]; omega) _ _)
            have hm'_ptr : ∀ x : Fin c.n, m' (ptrAddr c x.val) =
                if x = u then ptr_u + 1 else t.mem (ptrAddr c x.val) := fun x => by
              dsimp only [m', m1]
              rw [Function.update_of_ne (by simp only [lowAddr_eq, ptrAddr_eq]; omega)]
              by_cases hxu : x = u
              · subst hxu; simp only [Function.update_self, ite_true]
              · have hne : x.val ≠ u.val := fun h => hxu (Fin.ext h)
                rw [Function.update_of_ne (by simp only [ptrAddr_eq]; omega), ite_eq_right hxu]
            have hm'_low : ∀ v : Fin c.n, m' (lowAddr c v.val) =
                if v = u then newLow else t.mem (lowAddr c v.val) := fun v => by
              dsimp only [m', m1]; by_cases hvu : v = u
              · subst hvu; simp only [Function.update_self, ite_true]
              · have hne : v.val ≠ u.val := fun h => hvu (Fin.ext h)
                rw [Function.update_of_ne (by simp only [lowAddr_eq]; omega),
                  Function.update_of_ne (by rw [ptrAddr_eq, lowAddr_eq]; omega), ite_eq_right hvu]
            have hm'_low_le : ∀ v : Fin c.n, m' (lowAddr c v.val) ≤ t.mem (lowAddr c v.val) :=
              fun v => by
                rw [hm'_low v]; split_ifs with hvu
                · subst hvu; dsimp only [newLow]; split_ifs
                  · exact Nat.min_le_left _ _
                  · exact le_rfl
                · exact le_rfl
            have hpar_eq_fun : parOf ⟨m', t.frontier⟩ = parOf t := funext hm'_par
            have hvis_eq : visCount ⟨m', t.frontier⟩ = visCount t := by
              dsimp only [visCount]; congr 1; ext v; simp [hm'_disc v]
            have hsc_inc : scanned ⟨m', t.frontier⟩ = scanned t + 1 := hscanned_inc m' hm'_ptr
            have hcore := hsame_disc_par m' top le_rfl hm'_disc hm'_par hm'_stk
            have hqw_inc : ∀ x : Fin c.n, ∀ q < m' (ptrAddr c x.val),
                s.mem (uAdjAddr c q) < c.n := fun x q hq2 => by
              rw [hm'_ptr x] at hq2
              exact hult q (lt_of_lt_of_le hq2 (by
                split_ifs with hxu
                · subst hxu
                  exact Nat.le_trans (Nat.succ_le_of_lt hpu) (hu_le (u.val + 1) (by omega))
                · exact Nat.le_trans (hptr x).2 (hu_le (x.val + 1) (by omega))))
            dsimp only [I, discOf, parOf, lowOf]
            refine ⟨by omega, htop_le_tim,
              by rw [hrch_eq]; congr 1; ext x; simp [discOf, parOf, hm'_disc x, hm'_par x],
              hm'_uoff, hm'_uadj,
              fun x => by
                rw [hm'_ptr x]; split_ifs with hxu
                · subst hxu; have := (hptr u).1; omega
                · exact hptr x,
              fun x hx0 => by
                rw [hm'_disc x] at hx0
                have hxu : x ≠ u := fun h => by subst h; exact hu_vis hx0
                rw [hm'_ptr x, ite_eq_right hxu]; exact hwhite_ptr x hx0,
              hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
              hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2,
              fun x q hq1 hq2 => by
                have hqw_lt := hqw_inc x q hq2; rw [hm'_ptr x] at hq2
                rw [hm'_disc ⟨s.mem (uAdjAddr c q), hqw_lt⟩]; split_ifs at hq2 with hxu
                · subst hxu
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | rfl
                  · exact hscan u q hq1 hlt
                  · exact hdw0
                · exact hscan x q hq1 hq2,
              fun x hx hnot => by
                rw [hm'_disc x] at hx
                have hnot_old : ∀ i < top, t.mem (stkAddr c i) ≠ x.val :=
                  fun i hi => by have := hnot i hi; rwa [hm'_stk i hi] at this
                have hxu : x ≠ u := fun h => by subst h; exact hnot_old (top - 1) (by omega) rfl
                rw [hm'_ptr x, ite_eq_right hxu]; exact hblk x hx hnot_old,
              fun x y hx hnot hxy => by
                rw [hm'_disc x] at hx
                have hnot_old : ∀ i < top, t.mem (stkAddr c i) ≠ x.val :=
                  fun i hi => by have := hnot i hi; rwa [hm'_stk i hi] at this
                change IsAnc (parOf ⟨m', t.frontier⟩) x y ∨ IsAnc (parOf ⟨m', t.frontier⟩) y x
                rw [hpar_eq_fun]; exact hnocross x y hx hnot_old hxy,
              fun x hx => by
                rw [hm'_disc x] at hx ⊢; exact le_trans (hm'_low_le x) (hlow_le x hx),
              fun x hx q hq1 hq2 hqpar => by
                have hqw_lt := hqw_inc x q hq2
                rw [hm'_disc x] at hx; rw [hm'_par x] at hqpar; rw [hm'_ptr x] at hq2
                rw [hm'_disc ⟨s.mem (uAdjAddr c q), hqw_lt⟩]; split_ifs at hq2 with hxu
                · subst hxu
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | rfl
                  · exact le_trans (hm'_low_le u) (hlow_back u hx q hq1 hlt hqpar)
                  · rw [hm'_low u, ite_eq_left rfl]
                    dsimp only [newLow]; rw [ite_eq_left hqpar]; exact Nat.min_le_right _ _
                · exact le_trans (hm'_low_le x) (hlow_back x hx q hq1 hq2 hqpar),
              fun x y hy hnot hy0 hpar_yx => by
                rw [hm'_disc y] at hy; rw [hm'_par y] at hpar_yx
                have hnot_old : ∀ i < top, t.mem (stkAddr c i) ≠ y.val := fun i hi => by
                  have := hnot i hi; rwa [hm'_stk i hi] at this
                have hyu : y ≠ u := fun h => by
                  subst h; exact hnot_old (top - 1) (by omega) rfl
                rw [hm'_low y, ite_eq_right hyu]
                exact le_trans (hm'_low_le x) (hlow_child x y hy hnot_old hy0 hpar_yx),
              fun v hv => by
                rw [hm'_disc v] at hv
                by_cases hvu : v = u
                · subst hvu
                  by_cases hupd : s.mem (uAdjAddr c ptr_u) ≠ t.mem (parAddr c u.val) ∧
                      t.mem (discAddr c w.val) < t.mem (lowAddr c u.val)
                  · have hnl : m' (lowAddr c u.val) = t.mem (discAddr c w.val) := by
                      rw [hm'_low u, ite_eq_left rfl]; dsimp only [newLow]
                      rw [ite_eq_left hupd.1, Nat.min_eq_right (le_of_lt hupd.2)]
                    rw [hnl]
                    exact Or.inr ⟨u, w, .refl _, by rwa [hm'_disc u], by rwa [hm'_disc w], hU_uw,
                      by rw [hm'_par u]; exact hupd.1, hm'_disc w⟩
                  · refine hkeep_wit m' hm'_disc hm'_par u hv ?_
                    rw [hm'_low u, ite_eq_left rfl]; dsimp only [newLow]
                    split_ifs with hne
                    · exact Nat.min_eq_left (Nat.le_of_not_lt fun hlt => hupd ⟨hne, hlt⟩)
                    · rfl
                · exact hkeep_wit m' hm'_disc hm'_par v hv (by rw [hm'_low v, ite_eq_right hvu]),
              Or.inr (by rcases hpot with h0 | hle <;> omega)⟩
        · -- Branch 3: pop `u` (`ptr[u] = uOff[u + 1]`)
          have hnot_cond : ¬(t.mem (ptrAddr c u.val) < t.mem (uOffAddr c (u.val + 1)) ∧
              t.mem (ptrAddr c u.val) < 2 * c.evCap) := fun h => hpu (hhi_eq ▸ h.1)
          have hptr_done : t.mem (ptrAddr c u.val) = s.mem (uOffAddr c (u.val + 1)) :=
            le_antisymm (hptr u).2 (Nat.le_of_not_lt hpu)
          have hu_nocross : ∀ y : Fin c.n, U.Adj u y →
              IsAnc (parOf t) u y ∨ IsAnc (parOf t) y u := fun y huy => by
            obtain ⟨q, hq1, hq2, hqval⟩ := (huadj u y).mpr huy
            have hy_vis : discOf t y ≠ 0 := by
              have := hscan u q hq1 (by rwa [hptr_done]); rwa [hqval] at this
            by_cases hy_gray : ∃ i < top, t.mem (stkAddr c i) = y.val
            · obtain ⟨i, hi, hiy⟩ := hy_gray
              have hanc := hstk_anc t top (fun j hj => (hstk j hj).1) hchain
                i (top - 1) hi (by omega) (by omega)
              have heq1 : (⟨t.mem (stkAddr c i), (hstk i hi).1⟩ : Fin c.n) = y := Fin.ext hiy
              rw [heq1] at hanc
              exact Or.inr hanc
            · push Not at hy_gray
              rcases hnocross y u hy_vis hy_gray huy.symm with h1 | h2
              · exact Or.inr h1
              · exact Or.inl h2
          rw [ite_eq_right hnot_cond, clientResult_bind_read, clientState_bind_read]
          by_cases htop1 : top = 1
          · -- Popping root `0` (`par[0] = c.n`)
            have hu0 : u.val = 0 := by
              dsimp only [u]; rw [htop1]; exact hstk0 htop0
            have hpu_n : t.mem (parAddr c u.val) = c.n := by
              have : u = ⟨0, by omega⟩ := Fin.ext hu0
              rw [this]; exact hp0
            have hpu_not_lt : ¬t.mem (parAddr c u.val) < c.n := by omega
            rw [ite_eq_right hpu_not_lt, clientResult_pure, clientState_pure]
            have htop_z : top - 1 = 0 := by omega
            have hnot1 : ∀ x : Fin c.n, x ≠ u → ∀ i < top, t.mem (stkAddr c i) ≠ x.val :=
              fun x hxu i hi => by
                have hi0 : i = 0 := by omega
                subst hi0
                have : t.mem (stkAddr c 0) = u.val := by dsimp only [u]; rw [htop1]
                exact fun h => hxu (Fin.ext (h.symm.trans this))
            dsimp only [I]
            refine ⟨htim_eq, by omega, hrch_eq, huoff_eq, huadj_eq, hptr, hwhite_ptr, hd0, hd_le,
              hd_inj, hp0, hpar_ok, fun i hi => by omega, fun h => by omega, fun i hi => by omega,
              hscan,
              fun x hx _ => by
                by_cases hxu : x = u
                · subst hxu; exact hptr_done
                · exact hblk x hx (hnot1 x hxu),
              fun x y hx _ hxy => by
                by_cases hxu : x = u
                · subst hxu; exact hu_nocross y hxy
                · exact hnocross x y hx (hnot1 x hxu) hxy,
              hlow_le, hlow_back,
              fun x y hy _ hy0 hpar_yx =>
                hlow_child x y hy (hnot1 y fun h => by subst h; exact hy0 hu0) hy0 hpar_yx,
              hlow_wit, Or.inl htop_z⟩
          · -- Popping non-root `u` (`top ≥ 2`, `pu = par[u] = stk[top - 2] < c.n`)
            have hch_top := hchain (top - 2) (by omega)
            have htop_idx : top - 2 + 1 = top - 1 := by omega
            rw [htop_idx] at hch_top
            obtain ⟨hu_ne0, hpar_u_eq⟩ := hch_top
            obtain ⟨hpu_lt, hpu_vis⟩ := hstk (top - 2) (by omega)
            let pu : Fin c.n := ⟨t.mem (stkAddr c (top - 2)), hpu_lt⟩
            have hpar_u_lt : t.mem (parAddr c u.val) < c.n := by
              change t.mem (parAddr c (t.mem (stkAddr c (top - 1)))) < c.n
              rw [hpar_u_eq]; exact hpu_lt
            rw [ite_eq_left hpar_u_lt, clientResult_bind_read, clientState_bind_read,
              clientResult_bind, clientState_bind]
            unfold minLowWrite; dsimp only
            rw [ite_eq_left hpar_u_lt, clientState_bind_read]
            let newLow : ℕ := min (t.mem (lowAddr c pu.val)) (t.mem (lowAddr c u.val))
            have hm'_eq : (Memory.spec 0).clientState t
                (if t.mem (lowAddr c u.val) < t.mem (lowAddr c (t.mem (parAddr c u.val))) then
                  Memory.write (lowAddr c (t.mem (parAddr c u.val))) (t.mem (lowAddr c u.val))
                else pure ()) =
                ⟨Function.update t.mem (lowAddr c pu.val) newLow, t.frontier⟩ := by
              have hpu_val : t.mem (parAddr c u.val) = pu.val := hpar_u_eq
              simp only [hpu_val]
              by_cases hlt : t.mem (lowAddr c u.val) < t.mem (lowAddr c pu.val)
              · rw [ite_eq_left hlt, clientState_write]
                congr 1; simp [newLow, Nat.min_eq_right (le_of_lt hlt)]
              · rw [ite_eq_right hlt, clientState_pure]
                have heq : newLow = t.mem (lowAddr c pu.val) :=
                  Nat.min_eq_left (Nat.le_of_not_lt hlt)
                rw [heq, Function.update_eq_self]
            rw [hm'_eq, clientResult_pure, clientState_pure]
            set m' := Function.update t.mem (lowAddr c pu.val) newLow
            have hm'_uoff : ∀ x ≤ c.n, m' (uOffAddr c x) = s.mem (uOffAddr c x) := fun x hx =>
              (Function.update_of_ne (by simp only [lowAddr_eq, uOffAddr_eq]; omega) _ _).trans
                (huoff_eq x hx)
            have hm'_uadj : ∀ q < 2 * evCount, m' (uAdjAddr c q) = s.mem (uAdjAddr c q) :=
              fun q hq =>
                (Function.update_of_ne (by simp only [lowAddr_eq, uAdjAddr_eq]; omega) _ _).trans
                  (huadj_eq q hq)
            have hm'_ptr : ∀ x : Fin c.n, m' (ptrAddr c x.val) = t.mem (ptrAddr c x.val) :=
              fun x => Function.update_of_ne (by simp only [lowAddr_eq, ptrAddr_eq]; omega) _ _
            have hm'_disc : ∀ v : Fin c.n, m' (discAddr c v.val) = t.mem (discAddr c v.val) :=
              fun v => Function.update_of_ne (by simp only [lowAddr_eq, discAddr_eq]; omega) _ _
            have hm'_par : ∀ v : Fin c.n, m' (parAddr c v.val) = t.mem (parAddr c v.val) :=
              fun v => Function.update_of_ne (by simp only [lowAddr_eq, parAddr_eq]; omega) _ _
            have hm'_stk : ∀ i < top, m' (stkAddr c i) = t.mem (stkAddr c i) := fun i _ =>
              Function.update_of_ne (by simp only [lowAddr_eq, stkAddr_eq]; omega) _ _
            have hm'_low : ∀ v : Fin c.n, m' (lowAddr c v.val) =
                if v = pu then newLow else t.mem (lowAddr c v.val) := fun v => by
              dsimp only [m']
              by_cases hvp : v = pu
              · subst hvp; simp only [Function.update_self, ite_true]
              · have hne : v.val ≠ pu.val := fun h => hvp (Fin.ext h)
                rw [Function.update_of_ne (by simp only [lowAddr_eq]; omega), ite_eq_right hvp]
            have hm'_low_le : ∀ v : Fin c.n, m' (lowAddr c v.val) ≤ t.mem (lowAddr c v.val) :=
              fun v => by
                rw [hm'_low v]; split_ifs with hvp
                · subst hvp; exact Nat.min_le_left _ _
                · exact le_rfl
            have hpar_eq_fun : parOf ⟨m', t.frontier⟩ = parOf t := funext hm'_par
            have hvis_eq : visCount ⟨m', t.frontier⟩ = visCount t := by
              dsimp only [visCount]; congr 1; ext v; simp [hm'_disc v]
            have hsc_eq : scanned ⟨m', t.frontier⟩ = scanned t := by
              dsimp only [scanned]; congr 1; ext x; rw [hm'_ptr x]
            have hnot_pop : ∀ x : Fin c.n, x ≠ u → (∀ i < top - 1, m' (stkAddr c i) ≠ x.val) →
                ∀ i < top, t.mem (stkAddr c i) ≠ x.val := fun x hxu hnot i hi => by
              by_cases hit : i = top - 1
              · subst hit; exact fun h => hxu (Fin.ext h.symm)
              · have := hnot i (by omega); rwa [hm'_stk i (by omega)] at this
            have hcore := hsame_disc_par m' (top - 1) (by omega) hm'_disc hm'_par hm'_stk
            dsimp only [I, discOf, parOf, lowOf]
            refine ⟨by omega, by omega,
              by rw [hrch_eq]; congr 1; ext x; simp [discOf, parOf, hm'_disc x, hm'_par x],
              hm'_uoff, hm'_uadj,
              fun x => by rw [hm'_ptr x]; exact hptr x,
              fun x hx0 => by rw [hm'_disc x] at hx0; rw [hm'_ptr x]; exact hwhite_ptr x hx0,
              hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
              hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2,
              fun x q hq1 hq2 => by
                rw [hm'_ptr x] at hq2
                have hqw_lt : s.mem (uAdjAddr c q) < c.n :=
                  hult q (lt_of_lt_of_le hq2 (Nat.le_trans (hptr x).2
                    (hu_le (x.val + 1) (by omega))))
                rw [hm'_disc ⟨s.mem (uAdjAddr c q), hqw_lt⟩]; exact hscan x q hq1 hq2,
              fun x hx hnot => by
                rw [hm'_disc x] at hx; rw [hm'_ptr x]
                by_cases hxu : x = u
                · subst hxu; exact hptr_done
                · exact hblk x hx (hnot_pop x hxu hnot),
              fun x y hx hnot hxy => by
                rw [hm'_disc x] at hx
                change IsAnc (parOf ⟨m', t.frontier⟩) x y ∨
                  IsAnc (parOf ⟨m', t.frontier⟩) y x
                rw [hpar_eq_fun]
                by_cases hxu : x = u
                · subst hxu; exact hu_nocross y hxy
                · exact hnocross x y hx (hnot_pop x hxu hnot) hxy,
              fun x hx => by
                rw [hm'_disc x] at hx ⊢; exact le_trans (hm'_low_le x) (hlow_le x hx),
              fun x hx q hq1 hq2 hqpar => by
                rw [hm'_disc x] at hx; rw [hm'_par x] at hqpar; rw [hm'_ptr x] at hq2
                have hqw_lt : s.mem (uAdjAddr c q) < c.n :=
                  hult q (lt_of_lt_of_le hq2 (Nat.le_trans (hptr x).2
                    (hu_le (x.val + 1) (by omega))))
                rw [hm'_disc ⟨s.mem (uAdjAddr c q), hqw_lt⟩]
                exact le_trans (hm'_low_le x) (hlow_back x hx q hq1 hq2 hqpar),
              fun x y hy hnot hy0 hpar_yx => by
                rw [hm'_disc y] at hy; rw [hm'_par y] at hpar_yx
                have hypu : y ≠ pu := fun h => by
                  subst h; exact (hnot (top - 2) (by omega)) (hm'_stk (top - 2) (by omega))
                rw [hm'_low y, ite_eq_right hypu]
                by_cases hyu : y = u
                · subst hyu
                  have hxpu : x = pu := Fin.ext (hpar_yx.symm.trans hpar_u_eq)
                  subst hxpu; rw [hm'_low pu, ite_eq_left rfl]; exact Nat.min_le_right _ _
                · exact le_trans (hm'_low_le x)
                    (hlow_child x y hy (hnot_pop y hyu hnot) hy0 hpar_yx),
              fun v hv => by
                rw [hm'_disc v] at hv
                by_cases hvp : v = pu
                · subst hvp
                  by_cases hlt : t.mem (lowAddr c u.val) < t.mem (lowAddr c pu.val)
                  · have hnl : m' (lowAddr c pu.val) = t.mem (lowAddr c u.val) := by
                      rw [hm'_low pu, ite_eq_left rfl]; exact Nat.min_eq_right (le_of_lt hlt)
                    rw [hnl]
                    have hdu_gt : t.mem (discAddr c pu.val) < t.mem (discAddr c u.val) := by
                      obtain ⟨hp, _, _, hdl⟩ := hpar_ok u hu_vis hu_ne0
                      rwa [show (⟨parOf t u, hp⟩ : Fin c.n) = pu from Fin.ext hpar_u_eq] at hdl
                    have hlp_le := hlow_le pu hpu_vis
                    rcases hlow_wit u hu_vis with heq | ⟨x, y, hux, hx, hy, hxy, hypar, hdy⟩
                    · exfalso; dsimp only [lowOf, discOf] at heq hlp_le; omega
                    · refine Or.inr ⟨x, y, ?_, by rwa [hm'_disc x], by rwa [hm'_disc y], hxy,
                        by rwa [hm'_par x], by rw [hm'_disc y]; exact hdy⟩
                      change IsAnc (parOf ⟨m', t.frontier⟩) pu x
                      rw [hpar_eq_fun]; exact (IsAnc.single hu_ne0 hpar_u_eq).trans hux
                  · exact hkeep_wit m' hm'_disc hm'_par pu hv (by
                      rw [hm'_low pu, ite_eq_left rfl]
                      exact Nat.min_eq_left (Nat.le_of_not_lt hlt))
                · exact hkeep_wit m' hm'_disc hm'_par v hv (by rw [hm'_low v, ite_eq_right hvp]),
              Or.inr (by rcases hpot with h0 | hle <;> omega)⟩
      · rw [ite_eq_right (fun h : 0 < top ∧ top ≤ c.n => htop0 h.1),
          clientResult_pure, clientState_pure]
        exact ⟨htim_eq, htop_le_tim, hrch_eq, huoff_eq, huadj_eq, hptr, hwhite_ptr, hd0, hd_le,
          hd_inj, hp0, hpar_ok, hstk, hstk0, hchain, hscan, hblk, hnocross, hlow_le, hlow_back,
          hlow_child, hlow_wit, Or.inl (by omega)⟩)
    (n := c.n + 2 * evCount) (a := (1, (1, 0))) (s := s3)
    (by
      have hs3_low0 : s3.mem (lowAddr c 0) = 1 := by
        dsimp only [s3]
        rw [Function.update_of_ne (by simp only [stkAddr_eq, lowAddr_eq]; omega),
          Function.update_of_ne (by rw [parAddr_eq, lowAddr_eq]; omega), Function.update_self]
      have hs3_zero : ∀ u : Fin c.n, s3.mem (discAddr c u.val) ≠ 0 → u.val = 0 := fun u hu => by
        by_contra h0; rw [hs3_disc u, ite_eq_right h0] at hu; exact hu rfl
      dsimp only [I, discOf, parOf, lowOf]
      refine ⟨by omega, le_rfl,
        by symm; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]
           intro x _ ⟨hx, hx0, _⟩; exact hx0 (hs3_zero x hx),
        fun u hu => by
          dsimp only [s3]; repeat rw [Function.update_of_ne (by
            simp only [stkAddr_eq, parAddr_eq, lowAddr_eq, discAddr_eq, uOffAddr_eq]; omega)]
          exact huoff_s2 u hu,
        fun p hp => by
          dsimp only [s3]; repeat rw [Function.update_of_ne (by
            simp only [stkAddr_eq, parAddr_eq, lowAddr_eq, discAddr_eq, uAdjAddr_eq]; omega)]
          exact huadj_s2 p hp,
        fun u => by rw [hs3_ptr u]; exact ⟨le_rfl, humono u.val u.isLt⟩,
        fun u _ => hs3_ptr u,
        by rw [hs3_disc ⟨0, by omega⟩, ite_eq_left rfl],
        fun v => by rw [hs3_disc v]; split_ifs <;> omega,
        fun x y hx hxy => by
          have hx0 := hs3_zero x hx
          have hy0 := hs3_zero y (hxy ▸ hx)
          exact Fin.ext (hx0.trans hy0.symm),
        by dsimp only [s3]
           rw [Function.update_of_ne (by simp only [stkAddr_eq, parAddr_eq]; omega),
             Function.update_self],
        fun v hv hv0 => absurd (hs3_zero v hv) hv0,
        fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; rw [show s3.mem (stkAddr c 0) = 0 by simp [s3]]
          exact ⟨by omega, by rw [hs3_disc ⟨0, by omega⟩, ite_eq_left rfl]; omega⟩,
        fun _ => by simp [s3], fun i hi => by omega,
        fun u q _ hq2 => by rw [hs3_ptr u] at hq2; omega,
        fun u hu hnot => absurd (by simp [s3, hs3_zero u hu]) (hnot 0 (by omega)),
        fun x _ hx hnot => absurd (by simp [s3, hs3_zero x hx]) (hnot 0 (by omega)),
        fun u hu => by have h0 := hs3_zero u hu; rw [hs3_disc u, ite_eq_left h0, h0, hs3_low0],
        fun u _ q _ hq2 => by rw [hs3_ptr u] at hq2; omega,
        fun _ w hw _ hw0 => absurd (hs3_zero w hw) hw0,
        fun u hu => Or.inl (by
          have h0 := hs3_zero u hu; rw [hs3_disc u, ite_eq_left h0, h0, hs3_low0]),
        Or.inr (by omega)⟩)
  generalize (Memory.spec 0).clientResult s3
      (iterate tarjanStep c (c.n + 2 * evCount) (1, (1, 0))) = res at hinv ⊢
  generalize (Memory.spec 0).clientState s3
      (iterate tarjanStep c (c.n + 2 * evCount) (1, (1, 0))) = sf at hinv ⊢
  obtain ⟨htim_eq, _, hrch_eq, _, _, _, _, hd0, _, hd_inj, hp0, hpar_ok, _, _, _, hscan, hblk,
    hnocross, hlow_le, hlow_back, hlow_child, hlow_wit, hpot⟩ := hinv
  have htop0 : res.1 = 0 := hpot.elim id (fun hle => by omega)
  have hall_vis : ∀ v : Fin c.n, discOf sf v ≠ 0 := fun v => by
    obtain ⟨p⟩ := hconn ⟨0, by omega⟩ v
    suffices ∀ {a b : Fin c.n}, U.Walk a b → discOf sf a ≠ 0 → discOf sf b ≠ 0 from
      this p (by dsimp only [discOf] at hd0 ⊢; omega)
    intro a b q; induction q with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro ha; apply ih
      obtain ⟨idx, hq1, hq2, hqval⟩ := (huadj a b).mpr hab
      have := hscan a idx hq1 (by rwa [hblk a ha (fun i hi => by omega)]); rwa [hqval] at this
  refine ⟨{
      two_le := hn, disc := discOf sf, low := lowOf sf, par := parOf sf, rootChildren := res.2.2
      disc_pos := fun v => Nat.pos_of_ne_zero (hall_vis v), disc_zero := hd0
      disc_inj := fun x y hxy => hd_inj x y (hall_vis x) hxy, par_zero := hp0
      par_lt := fun v hv0 => (hpar_ok v (hall_vis v) hv0).1
      par_adj := fun v hv0 => (hpar_ok v (hall_vis v) hv0).2.1
      disc_par_lt := fun v hv0 => (hpar_ok v (hall_vis v) hv0).2.2.2
      rootChildren_eq := by rw [hrch_eq]; congr 1; ext w; simp [hall_vis w]
      no_cross := fun x y hxy => hnocross x y (hall_vis x) (fun i hi => by omega) hxy
      low_le_disc := fun u => hlow_le u (hall_vis u)
      low_le_back := fun u w huw hne => by
        obtain ⟨idx, hq1, hq2, hqval⟩ := (huadj u w).mpr huw
        have := hlow_back u (hall_vis u) idx hq1
          (by rwa [hblk u (hall_vis u) (fun i hi => by omega)]) (by rwa [hqval])
        rwa [hqval] at this
      low_le_child := fun u w hw0 hpw =>
        hlow_child u w (hall_vis w) (fun i hi => by omega) hw0 hpw
      low_witness := fun u =>
        (hlow_wit u (hall_vis u)).elim Or.inl fun ⟨x, y, hux, _, _, hxy, hypar, hdy⟩ =>
          Or.inr ⟨x, y, hux, hxy, hypar, hdy⟩ },
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

end TarjanDFSCore

end Papers.arxiv_2207_04321
