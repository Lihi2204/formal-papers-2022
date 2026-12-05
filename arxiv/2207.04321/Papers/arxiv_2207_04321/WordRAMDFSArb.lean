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


public import Papers.arxiv_2207_04321.WordRAMSubroutines

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Iterative Arborescence DFS on the Word-RAM

This module implements Phase 1 of Algorithm 1 (`arXiv:2207.04321`, Section 2): constructing an
out-arborescence on `G` and an in-arborescence on `G` (via its reverse CSR) in `O(n + m)` time.

## Main definitions

- `dfsArbProg`: iterative `O(n + m)` DFS appending tree arcs to `(evSrc, evDst)`.

## Main results

- `dfsArbProg_realizes`, `memoryCost_dfsArbProg_le`, `validHistory_dfsArbProg`,
  `preservesAt_dfsArbProg`.
- `dfsArbProg_out_spec`, `dfsArbProg_in_spec`.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.EdmondsKarp
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### 4. Iterative Arborescence DFS (`dfsArbProg`) -/

section DFSArb

/-- Helper: append `(u, w)` (if `useRev = 0`) or `(w, u)` (if `useRev ≠ 0`) to `(evSrc, evDst)`
at index `ev` when `ev < c.evCap`, returning the updated count. -/
private def appendEvArc (d : (Algo1Ctx × ℕ) × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ := do
  let ((c, useRev), ((u, w), ev)) := d
  if ev < c.evCap then
    if useRev = 0 then
      Memory.write (evSrcAddr c ev) u
      Memory.write (evDstAddr c ev) w
      pure (ev + 1)
    else
      Memory.write (evSrcAddr c ev) w
      Memory.write (evDstAddr c ev) u
      pure (ev + 1)
  else pure ev

/-- Helper: push `w` onto `stk[top]` when `top < c.n`, returning `top + 1`. -/
private def pushStk (d : (Algo1Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, top), w) := d
  if top < c.n then
    Memory.write (stkAddr c top) w
    pure (top + 1)
  else pure top

/-- One step of iterative DFS building an out-arborescence (`useRev = 0`) or in-arborescence
(`useRev ≠ 0`) on the CSR `(offBase, arcBase)` of size `(c.n, c.m)`. -/
private def dfsArbStep
    (d : ((Algo1Ctx × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (((c, (offBase, arcBase)), useRev), (top, ev)) := d
  let _ ← Memory.read 0
  if 0 < top ∧ top ≤ c.n then
    let u ← Memory.read (stkAddr c (top - 1))
    if u < c.n then
      let p ← Memory.read (ptrAddr c u)
      let hi ← Memory.read (offBase + u + 1)
      if p < hi ∧ p < c.m then
        Memory.write (ptrAddr c u) (p + 1)
        let w ← Memory.read (arcBase + p)
        if w < c.n then
          let vw ← Memory.read (discAddr c w)
          if vw = 0 then
            Memory.write (discAddr c w) 1
            let ev' ← appendEvArc ((c, useRev), ((u, w), ev))
            let top' ← pushStk ((c, top), w)
            pure (top', ev')
          else pure (top, ev)
        else pure (top, ev)
      else pure (top - 1, ev)
    else pure (top - 1, ev)
  else pure (top, ev)

/-- Iterative `O(n + m)` DFS from vertex `0` appending tree arcs to `(evSrc, evDst)` starting
at `ev0`, returning the updated arc count (`d = ((c, (offBase, arcBase)), (useRev, ev0))`). -/
def dfsArbProg (d : (Algo1Ctx × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let ((c, (offBase, arcBase)), (useRev, ev0)) := d
  fillRange ((discAddr c 0, 0), c.n)
  copyRange ((offBase, ptrAddr c 0), c.n)
  if 0 < c.n then
    Memory.write (discAddr c 0) 1
    Memory.write (stkAddr c 0) 0
    let res ← iterate dfsArbStep ((c, (offBase, arcBase)), useRev) (c.n + c.m) (1, ev0)
    pure res.2
  else pure ev0

private theorem appendEvArc_realizes :
    Realizes .exact appendEvArc
      (WordEncoding.encode (α := (Algo1Ctx × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1.1 ∧ d.2.2 ≤ d.1.1.evCap) (fun _ _ => 0) := by
  unfold appendEvArc
  realize
  all_goals
    rcases d with ⟨⟨c, useRev⟩, ⟨u, w'⟩, ev⟩
    obtain ⟨⟨_, _, hw⟩, hev⟩ := h
    dsimp only at *
    rw [algo1Scratch_eq] at *
    apply hw.of_le; omega

private theorem pushStk_realizes :
    Realizes .exact pushStk (WordEncoding.encode (α := (Algo1Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1.1 ∧ d.1.2 ≤ d.1.1.n) (fun _ _ => 0) := by
  unfold pushStk
  realize
  all_goals
    rcases d with ⟨⟨c, top⟩, w'⟩
    obtain ⟨⟨_, _, hw⟩, htop⟩ := h
    dsimp only at *
    rw [algo1Scratch_eq] at *
    apply hw.of_le; omega

private theorem dfsArbStep_realizes :
    Realizes .exact dfsArbStep
      (WordEncoding.encode (α := ((Algo1Ctx × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Algo1Fits w d.1.1.1 ∧
        d.1.1.2.1 + d.1.1.1.n + 1 ≤ algo1End d.1.1.1 ∧
        d.1.1.2.2 + d.1.1.1.m ≤ algo1End d.1.1.1 ∧
        d.2.1 ≤ d.1.1.1.n ∧ d.2.2 ≤ d.1.1.1.evCap)
      (fun _ _ => 0) := by
  unfold dfsArbStep
  realize [appendEvArc_realizes, pushStk_realizes]
  all_goals
    rcases d with ⟨⟨⟨c, offBase, arcBase⟩, useRev⟩, top, ev⟩
    obtain ⟨hfit, hoff, harc, htop, hev⟩ := h
    first
    | omega
    | exact hfit.2.2.of_le (by
        dsimp only at *
        rw [algo1End_eq, algo1Scratch_eq] at *
        omega)

/-- Compilation of `dfsArbProg` to `Basis.exact`. -/
theorem dfsArbProg_realizes :
    Realizes .exact dfsArbProg
      (WordEncoding.encode (α := (Algo1Ctx × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1.1 ∧
        d.1.2.1 + d.1.1.n + 1 ≤ algo1End d.1.1 ∧
        d.1.2.2 + d.1.1.m ≤ algo1End d.1.1 ∧
        d.2.2 ≤ d.1.1.evCap)
      (fun _ _ => 0) := by
  unfold dfsArbProg
  realize [fillRange_realizes, copyRange_realizes, dfsArbStep_realizes]
  all_goals
    rcases d with ⟨⟨c, offBase, arcBase⟩, useRev, ev0⟩
    dsimp only at *
    try exact h.1.2.2.of_le (by
      have := h.2.1; have := h.2.2.1
      rw [algo1End_eq, algo1Scratch_eq] at *
      omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun _ (p : ℕ × ℕ) _ => p.1 ≤ c.n ∧ p.2 ≤ c.evCap) ?_ ⟨by omega, h.2.2.2⟩
    intro _ p _ ⟨htop, hev⟩
    dsimp only
    refine ⟨⟨h.1, h.2.1, h.2.2.1, htop, hev⟩, ?_⟩
    unfold dfsArbStep
    rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read, clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_read]
            split_ifs
            · rw [clientResult_bind_write, clientResult_bind, clientResult_bind, clientResult_pure]
              refine ⟨?_, ?_⟩
              · unfold pushStk
                dsimp only
                split_ifs
                · rw [clientResult_bind_write, clientResult_pure]; omega
                · rw [clientResult_pure]; omega
              · unfold appendEvArc
                dsimp only
                split_ifs
                · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]; omega
                · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]; omega
                · rw [clientResult_pure]; exact hev
            · rw [clientResult_pure]; exact ⟨htop, hev⟩
          · rw [clientResult_pure]; exact ⟨htop, hev⟩
        · rw [clientResult_pure]; exact ⟨by omega, hev⟩
      · rw [clientResult_pure]; exact ⟨by omega, hev⟩
    · rw [clientResult_pure]; exact ⟨htop, hev⟩

/-- Memory-cost bound for `dfsArbProg`: `O(n + m)`. -/
theorem memoryCost_dfsArbProg_le (c : Algo1Ctx) (offBase arcBase useRev ev0 : ℕ)
    (s : Memory.State) :
    memoryCost (dfsArbProg ((c, (offBase, arcBase)), (useRev, ev0))) s ≤
      14 * c.n + 11 * c.m + 2 := by
  unfold dfsArbProg
  have happ : ∀ u w' ev t, memoryCost (appendEvArc ((c, useRev), ((u, w'), ev))) t ≤ 2 := by
    intro u w' ev t
    unfold appendEvArc
    exact memoryCost_ite_le (k := 2)
      (memoryCost_ite_le (k := 2)
        (memoryCost_write_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => by simp)
        (memoryCost_write_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => by simp))
      (by simp only [memoryCost_pure]; omega)
  have hpsh : ∀ top w' t, memoryCost (pushStk ((c, top), w')) t ≤ 1 := by
    intro top w' t
    unfold pushStk
    exact memoryCost_ite_le (k := 1)
      (memoryCost_write_bind_le fun _ _ => by simp)
      (by simp only [memoryCost_pure]; omega)
  have hstep : ∀ (p : ℕ × ℕ) t,
      memoryCost (dfsArbStep (((c, (offBase, arcBase)), useRev), p)) t ≤ 11 := fun p t => by
    unfold dfsArbStep
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le ?_ (by simp)
    refine memoryCost_write_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_write_bind_le fun _ _ => ?_
    exact memoryCost_bind_le (k₂ := 1) (happ _ _ _ _) fun _ _ =>
      memoryCost_bind_le (k₂ := 0) (hpsh _ _ _) fun _ _ => by simp
  refine (memoryCost_bind_le (k₂ := 13 * c.n + 11 * c.m + 2)
    (memoryCost_fillRange_le _ _ _ _) fun _ t1 => ?_).trans (by omega)
  refine (memoryCost_bind_le (k₂ := 11 * c.n + 11 * c.m + 2)
    (memoryCost_copyRange_le _ _ _ _) fun _ t2 => ?_).trans (by omega)
  refine memoryCost_ite_le ?_ (by simp)
  refine (memoryCost_write_bind_le (k := 11 * c.n + 11 * c.m + 1) fun _ _ =>
    memoryCost_write_bind_le (k := 11 * c.n + 11 * c.m) fun _ t3 => ?_).trans (by omega)
  exact (memoryCost_bind_le (k₂ := 0)
    (memoryCost_iterate_le_of dfsArbStep 11 ((c, (offBase, arcBase)), useRev) hstep (c.n + c.m)
      (1, ev0) t3) fun _ _ => by simp).trans (by omega)

/-- Admissibility of `dfsArbProg`. -/
theorem validHistory_dfsArbProg {w : ℕ} {c : Algo1Ctx} {offBase arcBase useRev ev0 : ℕ}
    {s : Memory.State} (hfit : Algo1Fits w c)
    (hoff : offBase + c.n + 1 ≤ algo1End c) (harc : arcBase + c.m ≤ algo1End c)
    (hwf : Memory.WellFormed w s) (hfr : algo1End c ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dfsArbProg ((c, (offBase, arcBase)), (useRev, ev0)))) := by
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  have hvh_app : ∀ u w' ev {t : Memory.State}, u < c.n → w' < c.n → Inv t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (appendEvArc ((c, useRev), ((u, w'), ev)))) := by
    intro u w' ev t hu hw' ht
    unfold appendEvArc
    refine validHistory_ite (fun hev => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun _ => ?_) (fun _ => ?_)
    · refine validHistory_write_bind
        (by have h1 := ht.2; simp only [evSrcAddr_eq, algo1End_eq] at h1 ⊢; omega)
        (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) ?_
      exact validHistory_write_bind
        (by have h1 := ht.2; simp only [evDstAddr_eq, algo1End_eq] at h1 ⊢; omega)
        (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) (validHistory_pure _ _ _)
    · refine validHistory_write_bind
        (by have h1 := ht.2; simp only [evSrcAddr_eq, algo1End_eq] at h1 ⊢; omega)
        (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) ?_
      exact validHistory_write_bind
        (by have h1 := ht.2; simp only [evDstAddr_eq, algo1End_eq] at h1 ⊢; omega)
        (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) (validHistory_pure _ _ _)
  have hvh_psh : ∀ top w' {t : Memory.State}, w' < c.n → Inv t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (pushStk ((c, top), w'))) := by
    intro top w' t hw' ht
    unfold pushStk
    refine validHistory_ite (fun htop => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_write_bind
      (by have h1 := ht.2; simp only [stkAddr_eq, algo1End_eq] at h1 ⊢; omega)
      (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) (validHistory_pure _ _ _)
  unfold dfsArbProg
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩
    (validHistory_fillRange hwf
      (by simp only [discAddr_eq, algo1End_eq] at hfr ⊢; omega)
      (hfit.2.2.of_le (Nat.zero_le _))) fun hinv1 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv1
    (validHistory_copyRange hinv1.1 (by have := hinv1.2; omega)
      (by have h1 := hinv1.2; simp only [ptrAddr_eq, algo1End_eq] at h1 ⊢; omega))
    fun hinv2 => ?_
  refine validHistory_ite (fun hn => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv_step (Inv := Inv) hinv2
    (validHistory_write
      (by have h1 := hinv2.2; simp only [discAddr_eq, algo1End_eq] at h1 ⊢; omega)
      (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega))) fun hinv3 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv3
    (validHistory_write
      (by have h1 := hinv3.2; simp only [stkAddr_eq, algo1End_eq] at h1 ⊢; omega)
      (hfit.2.2.of_le (Nat.zero_le _))) fun hinv4 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv4
    (validHistory_iterate_inv Inv dfsArbStep ((c, (offBase, arcBase)), useRev)
      (fun p t ht => ?_) (c.n + c.m) (1, ev0) hinv4) fun _ => validHistory_pure _ _ _
  unfold dfsArbStep
  refine validHistory_read_bind
    (by have h1 := ht.2; simp only [algo1End_eq] at h1; omega) ?_
  refine validHistory_ite (fun htop => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht.2; simp only [stkAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
  refine validHistory_ite (fun hu => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht.2; simp only [ptrAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
  refine validHistory_read_bind (by have := ht.2; omega) ?_
  refine validHistory_ite (fun hp => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv_step (Inv := Inv) ht
    (validHistory_write
      (by have h1 := ht.2; simp only [ptrAddr_eq, algo1End_eq] at h1 ⊢; omega)
      (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega))) fun ht0 => ?_
  refine validHistory_read_bind (by have := ht0.2; omega) ?_
  refine validHistory_ite (fun hw_lt => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht0.2; simp only [discAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
  refine validHistory_ite (fun hvw => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv_step (Inv := Inv) ht0
    (validHistory_write
      (by have h1 := ht0.2; simp only [discAddr_eq, algo1End_eq] at h1 ⊢; omega)
      (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega))) fun ht1 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) ht1 (hvh_app _ _ _ hu hw_lt ht1) fun ht2 => ?_
  exact validHistory_bind_inv_step (Inv := Inv) ht2 (hvh_psh _ _ hw_lt ht2) fun _ =>
    validHistory_pure _ _ _

/-- `dfsArbProg` preserves every address outside `evSrc[0..evCap)`, `evDst[0..evCap)`,
`disc`, `ptr`, and `stk`. -/
theorem preservesAt_dfsArbProg {a : ℕ} {c : Algo1Ctx} {offBase arcBase useRev ev0 : ℕ}
    (ha_ev : a < c.base ∨ c.base + 2 * c.evCap ≤ a)
    (ha_disc : a < discAddr c 0 ∨ discAddr c 0 + c.n ≤ a)
    (ha_ptr : a < ptrAddr c 0 ∨ ptrAddr c 0 + c.n ≤ a)
    (ha_stk : a < stkAddr c 0 ∨ stkAddr c 0 + c.n ≤ a) :
    PreservesAt a (dfsArbProg ((c, (offBase, arcBase)), (useRev, ev0))) := fun s => by
  have hp_app : ∀ u w' ev, PreservesAt a (appendEvArc ((c, useRev), ((u, w'), ev))) := by
    intro u w' ev t
    unfold appendEvArc
    dsimp only
    split_ifs
    · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
      exact (Function.update_of_ne (by simp only [evDstAddr_eq] at ha_ev ⊢; omega) _ _).trans
        (Function.update_of_ne (by simp only [evSrcAddr_eq] at ha_ev ⊢; omega) _ _)
    · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
      exact (Function.update_of_ne (by simp only [evDstAddr_eq] at ha_ev ⊢; omega) _ _).trans
        (Function.update_of_ne (by simp only [evSrcAddr_eq] at ha_ev ⊢; omega) _ _)
    · rfl
  have hp_psh : ∀ top w', PreservesAt a (pushStk ((c, top), w')) := by
    intro top w' t
    unfold pushStk
    dsimp only
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
      exact Function.update_of_ne (by simp only [stkAddr_eq] at ha_stk ⊢; omega) _ _
    · rfl
  unfold dfsArbProg
  refine preservesAt_bind (fun t => (fillRange_spec (discAddr c 0) 0 c.n t).2 a ha_disc) (fun _ =>
    preservesAt_bind (preservesAt_copyRange ha_ptr) (fun _ => ?_)) s
  split_ifs with hn
  · refine preservesAt_bind (preservesAt_write 1 (by simp only [discAddr_eq] at ha_disc ⊢; omega))
      (fun _ => preservesAt_bind
        (preservesAt_write 0 (by simp only [stkAddr_eq] at ha_stk ⊢; omega))
        (fun _ => preservesAt_bind ?_ (fun _ => preservesAt_pure a _)))
    exact preservesAt_iterate (body := dfsArbStep) (d := ((c, (offBase, arcBase)), useRev))
      (m := c.n + c.m) (st₀ := (1, ev0)) fun p t => by
        unfold dfsArbStep
        refine preservesAt_bind (preservesAt_read a _) (fun _ => ?_) t
        split_ifs
        · refine preservesAt_bind (preservesAt_read a _) (fun u => ?_)
          split_ifs
          · refine preservesAt_bind (preservesAt_read a _) (fun _ =>
              preservesAt_bind (preservesAt_read a _) (fun _ => ?_))
            split_ifs
            · refine preservesAt_bind
                (preservesAt_write _ (by simp only [ptrAddr_eq] at ha_ptr ⊢; omega))
                (fun _ => preservesAt_bind (preservesAt_read a _) (fun w' => ?_))
              split_ifs
              · refine preservesAt_bind (preservesAt_read a _) (fun _ => ?_)
                split_ifs
                · exact preservesAt_bind
                    (preservesAt_write _ (by simp only [discAddr_eq] at ha_disc ⊢; omega))
                    (fun _ => preservesAt_bind (hp_app u w' p.2) (fun _ =>
                      preservesAt_bind (hp_psh p.1 w') (fun _ => preservesAt_pure a _)))
                · exact preservesAt_pure a _
              · exact preservesAt_pure a _
            · exact preservesAt_pure a _
          · exact preservesAt_pure a _
        · exact preservesAt_pure a _
  · exact preservesAt_pure a _

/-- Unified correctness theorem for `dfsArbProg` on any abstract adjacency relation `R` stored in
CSR form at `(offBase, arcBase)` disjoint from the working arrays. -/
private theorem dfsArbProg_generic_spec {c : Algo1Ctx} {offBase arcBase useRev ev0 : ℕ}
    {s : Memory.State} (hn : 1 ≤ c.n) (hevCap : ev0 + (c.n - 1) ≤ c.evCap)
    (hoff_disj : offBase + c.n + 1 ≤ c.base ∨
      (c.base + 2 * c.evCap ≤ offBase ∧ offBase + c.n + 1 ≤ discAddr c 0))
    (harc_disj : arcBase + c.m ≤ c.base ∨
      (c.base + 2 * c.evCap ≤ arcBase ∧ arcBase + c.m ≤ discAddr c 0))
    (hoff0 : s.mem (offBase + 0) = 0)
    (hoff_mono : ∀ u < c.n, s.mem (offBase + u) ≤ s.mem (offBase + (u + 1)))
    (hoff_n : s.mem (offBase + c.n) = c.m)
    (harc_lt : ∀ p < c.m, s.mem (arcBase + p) < c.n)
    (R : Fin c.n → Fin c.n → Prop)
    (hR : ∀ u w : Fin c.n,
      (∃ p, s.mem (offBase + u.val) ≤ p ∧ p < s.mem (offBase + (u.val + 1)) ∧
        s.mem (arcBase + p) = w.val) ↔ R u w) :
    let ev1 := (Memory.spec 0).clientResult s (dfsArbProg ((c, (offBase, arcBase)), (useRev, ev0)))
    let s' := (Memory.spec 0).clientState s (dfsArbProg ((c, (offBase, arcBase)), (useRev, ev0)))
    ev0 ≤ ev1 ∧ ev1 ≤ ev0 + (c.n - 1) ∧
    (∀ i < ev0, s'.mem (evSrcAddr c i) = s.mem (evSrcAddr c i) ∧
      s'.mem (evDstAddr c i) = s.mem (evDstAddr c i)) ∧
    (∀ i, ev0 ≤ i → i < ev1 →
      ∃ u w : Fin c.n, u ≠ w ∧ R u w ∧
        s'.mem (evSrcAddr c i) = (if useRev = 0 then u.val else w.val) ∧
        s'.mem (evDstAddr c i) = (if useRev = 0 then w.val else u.val)) ∧
    (∀ v : Fin c.n, Relation.ReflTransGen R ⟨0, by omega⟩ v →
      Relation.ReflTransGen
        (fun a b : Fin c.n => ∃ i, ev0 ≤ i ∧ i < ev1 ∧
          s'.mem (evSrcAddr c i) = (if useRev = 0 then a.val else b.val) ∧
          s'.mem (evDstAddr c i) = (if useRev = 0 then b.val else a.val))
        ⟨0, by omega⟩ v) := by
  have hoff_le : ∀ u ≤ c.n, s.mem (offBase + u) ≤ c.m := fun u hu => by
    suffices ∀ a b, a ≤ b → b ≤ c.n → s.mem (offBase + a) ≤ s.mem (offBase + b) by
      exact Nat.le_trans (this u c.n hu le_rfl) (Nat.le_of_eq hoff_n)
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact Nat.le_trans (ih (by omega))
        (by simpa only [Nat.add_assoc] using hoff_mono (a + d) (by omega))
  have hsum_deg : ∑ u : Fin c.n, (s.mem (offBase + (u.val + 1)) - s.mem (offBase + u.val)) =
      c.m := by
    suffices ∀ k ≤ c.n,
        (∑ u : Fin c.n, if u.val < k then s.mem (offBase + (u.val + 1)) - s.mem (offBase + u.val)
          else 0) = s.mem (offBase + k) by
      have h := this c.n le_rfl
      have h' : ∀ u : Fin c.n,
          (if u.val < c.n then s.mem (offBase + (u.val + 1)) - s.mem (offBase + u.val) else 0) =
          s.mem (offBase + (u.val + 1)) - s.mem (offBase + u.val) := fun u => ite_eq_left u.isLt
      simp only [h'] at h
      exact h.trans hoff_n
    intro k hk
    induction k with
    | zero => simpa using hoff0.symm
    | succ k ih =>
      rw [sum_fin_lt_succ (fun u => s.mem (offBase + (u.val + 1)) - s.mem (offBase + u.val))
        (by omega), ih (by omega)]
      dsimp only
      have := hoff_mono k (by omega)
      omega
  have hoff_ne_ev : ∀ u ≤ c.n, ∀ i < c.evCap,
      offBase + u ≠ evSrcAddr c i ∧ offBase + u ≠ evDstAddr c i := fun u hu i hi => by
    rcases hoff_disj with h1 | ⟨h1, _⟩ <;>
      simp only [evSrcAddr_eq, evDstAddr_eq] <;> exact ⟨by omega, by omega⟩
  have harc_ne_ev : ∀ q < c.m, ∀ i < c.evCap,
      arcBase + q ≠ evSrcAddr c i ∧ arcBase + q ≠ evDstAddr c i := fun q hq i hi => by
    rcases harc_disj with h1 | ⟨h1, _⟩ <;>
      simp only [evSrcAddr_eq, evDstAddr_eq] <;> exact ⟨by omega, by omega⟩
  have hoff_ne_work : ∀ u ≤ c.n, ∀ v < c.n,
      offBase + u ≠ discAddr c v ∧ offBase + u ≠ ptrAddr c v ∧
        offBase + u ≠ stkAddr c v :=
    fun u hu v hv => by
      rcases hoff_disj with h1 | ⟨_, h2⟩ <;>
        (simp only [discAddr_eq, ptrAddr_eq, stkAddr_eq] at *; exact ⟨by omega, by omega, by omega⟩)
  have harc_ne_work : ∀ q < c.m, ∀ v < c.n,
      arcBase + q ≠ discAddr c v ∧ arcBase + q ≠ ptrAddr c v ∧
        arcBase + q ≠ stkAddr c v :=
    fun q hq v hv => by
      rcases harc_disj with h1 | ⟨_, h2⟩ <;>
        (simp only [discAddr_eq, ptrAddr_eq, stkAddr_eq] at *; exact ⟨by omega, by omega, by omega⟩)
  unfold dfsArbProg
  rw [clientResult_bind, clientState_bind]
  set s1 := (Memory.spec 0).clientState s (fillRange ((discAddr c 0, 0), c.n))
  have hs1 : (∀ i < c.n, s1.mem (discAddr c 0 + i) = 0) ∧
      (∀ a, (a < discAddr c 0 ∨ discAddr c 0 + c.n ≤ a) → s1.mem a = s.mem a) :=
    fillRange_spec (discAddr c 0) 0 c.n s
  rw [clientResult_bind, clientState_bind]
  set s2 := (Memory.spec 0).clientState s1 (copyRange ((offBase, ptrAddr c 0), c.n))
  have hs2 : (∀ i < c.n, s2.mem (ptrAddr c 0 + i) = s1.mem (offBase + i)) ∧
      (∀ a, (a < ptrAddr c 0 ∨ ptrAddr c 0 + c.n ≤ a) → s2.mem a = s1.mem a) :=
    copyRange_spec (by
      rcases hoff_disj with h1 | ⟨_, h2⟩
      · exact Or.inl (by simp only [ptrAddr_eq]; omega)
      · exact Or.inl (by simp only [discAddr_eq, ptrAddr_eq] at h2 ⊢; omega)) s1
  have hpos : 0 < c.n := by omega
  rw [ite_eq_left hpos, clientResult_bind_write, clientState_bind_write,
    clientResult_bind_write, clientState_bind_write]
  set s3 : Memory.State :=
    ⟨Function.update (Function.update s2.mem (discAddr c 0) 1) (stkAddr c 0) 0, s2.frontier⟩
  rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
  let visCount : Memory.State → ℕ :=
    fun t => (Finset.univ.filter fun v : Fin c.n => t.mem (discAddr c v.val) ≠ 0).card
  let scanned : Memory.State → ℕ :=
    fun t => ∑ u : Fin c.n, (t.mem (ptrAddr c u.val) - s.mem (offBase + u.val))
  let stepRel : Memory.State → ℕ → Fin c.n → Fin c.n → Prop := fun t ev a b =>
    ∃ i, ev0 ≤ i ∧ i < ev ∧
      t.mem (evSrcAddr c i) = (if useRev = 0 then a.val else b.val) ∧
      t.mem (evDstAddr c i) = (if useRev = 0 then b.val else a.val)
  let I : ℕ → ℕ × ℕ → Memory.State → Prop := fun rem p t =>
    let (top, ev) := p
    top ≤ visCount t ∧
    ev0 ≤ ev ∧ ev = ev0 + (visCount t - 1) ∧
    (∀ u ≤ c.n, t.mem (offBase + u) = s.mem (offBase + u)) ∧
    (∀ q < c.m, t.mem (arcBase + q) = s.mem (arcBase + q)) ∧
    (∀ u : Fin c.n, s.mem (offBase + u.val) ≤ t.mem (ptrAddr c u.val) ∧
      t.mem (ptrAddr c u.val) ≤ s.mem (offBase + (u.val + 1))) ∧
    (∀ i < ev0, t.mem (evSrcAddr c i) = s.mem (evSrcAddr c i) ∧
      t.mem (evDstAddr c i) = s.mem (evDstAddr c i)) ∧
    (∀ i, ev0 ≤ i → i < ev →
      ∃ u w : Fin c.n, u ≠ w ∧ R u w ∧
        t.mem (evSrcAddr c i) = (if useRev = 0 then u.val else w.val) ∧
        t.mem (evDstAddr c i) = (if useRev = 0 then w.val else u.val)) ∧
    t.mem (discAddr c 0) ≠ 0 ∧
    (∀ i < top, t.mem (stkAddr c i) < c.n ∧ t.mem (discAddr c (t.mem (stkAddr c i))) ≠ 0) ∧
    (∀ i < top, ∀ j < top, i ≠ j → t.mem (stkAddr c i) ≠ t.mem (stkAddr c j)) ∧
    (∀ v : Fin c.n, t.mem (discAddr c v.val) ≠ 0 →
      Relation.ReflTransGen (stepRel t ev) ⟨0, hpos⟩ v) ∧
    (∀ u : Fin c.n, ∀ q, s.mem (offBase + u.val) ≤ q → q < t.mem (ptrAddr c u.val) →
      t.mem (discAddr c (s.mem (arcBase + q))) ≠ 0) ∧
    (∀ u : Fin c.n, t.mem (discAddr c u.val) ≠ 0 →
      (∀ i < top, t.mem (stkAddr c i) ≠ u.val) →
        t.mem (ptrAddr c u.val) = s.mem (offBase + (u.val + 1))) ∧
    (top = 0 ∨ (c.m - scanned t) + (c.n - visCount t) + top ≤ rem)
  have hvis_le : ∀ t, visCount t ≤ c.n := fun t =>
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hscanned_le : ∀ t,
      (∀ u : Fin c.n, s.mem (offBase + u.val) ≤ t.mem (ptrAddr c u.val) ∧
        t.mem (ptrAddr c u.val) ≤ s.mem (offBase + (u.val + 1))) →
      scanned t ≤ c.m := fun t hptr => by
    rw [← hsum_deg]
    exact Finset.sum_le_sum fun u _ => by have := hptr u; omega
  have hinv := iterate_invariant_of dfsArbStep ((c, (offBase, arcBase)), useRev) I
    (fun rem p t hI => by
      obtain ⟨htop_le, hev0, hev_eq, hoff_eq, harc_eq, hptr, hev_old, hev_new, hdisc0, hstk,
        hstk_inj, hreach, hscan, hblk, hpot⟩ := hI
      have hvis_pos : 1 ≤ visCount t := Finset.card_pos.mpr
        ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisc0⟩⟩
      have hvc_le : visCount t ≤ c.n := hvis_le t
      have hsc_le : scanned t ≤ c.m := hscanned_le t hptr
      unfold dfsArbStep
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases htop0 : p.1 = 0
      · have hnot : ¬(0 < p.1 ∧ p.1 ≤ c.n) := by omega
        rw [ite_eq_right hnot, clientResult_pure, clientState_pure]
        exact ⟨htop_le, hev0, hev_eq, hoff_eq, harc_eq, hptr, hev_old, hev_new, hdisc0, hstk,
          hstk_inj, hreach, hscan, hblk, Or.inl htop0⟩
      · have htop_ok : 0 < p.1 ∧ p.1 ≤ c.n := ⟨by omega, htop_le.trans hvc_le⟩
        have hpot_le : (c.m - scanned t) + (c.n - visCount t) + p.1 ≤ rem + 1 :=
          hpot.resolve_left htop0
        rw [ite_eq_left htop_ok, clientResult_bind_read, clientState_bind_read]
        obtain ⟨hu_lt, hu_vis⟩ := hstk (p.1 - 1) (by omega)
        let u : Fin c.n := ⟨t.mem (stkAddr c (p.1 - 1)), hu_lt⟩
        rw [ite_eq_left hu_lt, clientResult_bind_read, clientState_bind_read,
          clientResult_bind_read, clientState_bind_read]
        have hhi_eq : t.mem (offBase + u.val + 1) = s.mem (offBase + (u.val + 1)) := by
          rw [Nat.add_assoc, hoff_eq (u.val + 1) (by omega)]
        by_cases hpu : t.mem (ptrAddr c u.val) < s.mem (offBase + (u.val + 1))
        · have hpu_m : t.mem (ptrAddr c u.val) < c.m :=
            lt_of_lt_of_le hpu (hoff_le (u.val + 1) (by omega))
          have hcond : t.mem (ptrAddr c u.val) < t.mem (offBase + u.val + 1) ∧
              t.mem (ptrAddr c u.val) < c.m := ⟨by rwa [hhi_eq], hpu_m⟩
          rw [ite_eq_left hcond, clientResult_bind_write, clientState_bind_write,
            clientResult_bind_read, clientState_bind_read]
          set ptr_u := t.mem (ptrAddr c u.val)
          have harc_upd : Function.update t.mem (ptrAddr c (t.mem (stkAddr c (p.1 - 1))))
              (ptr_u + 1) (arcBase + ptr_u) = s.mem (arcBase + ptr_u) := by
            rw [Function.update_of_ne (harc_ne_work ptr_u hpu_m u.val u.isLt).2.1,
              harc_eq ptr_u hpu_m]
          have hw_lt : s.mem (arcBase + ptr_u) < c.n := harc_lt ptr_u hpu_m
          let w : Fin c.n := ⟨s.mem (arcBase + ptr_u), hw_lt⟩
          have hR_uw : R u w := (hR u w).mp ⟨ptr_u, (hptr u).1, hpu, rfl⟩
          dsimp only
          simp only [harc_upd]
          rw [ite_eq_left hw_lt, clientResult_bind_read, clientState_bind_read]
          have hdisc_upd : Function.update t.mem (ptrAddr c (t.mem (stkAddr c (p.1 - 1))))
              (ptr_u + 1) (discAddr c (s.mem (arcBase + ptr_u))) =
              t.mem (discAddr c (s.mem (arcBase + ptr_u))) :=
            Function.update_of_ne (by simp only [discAddr_eq, ptrAddr_eq]; omega) _ _
          dsimp only
          simp only [hdisc_upd]
          have hscanned_inc : ∀ m' : ℕ → ℕ,
              (∀ x : Fin c.n, m' (ptrAddr c x.val) =
                if x = u then ptr_u + 1 else t.mem (ptrAddr c x.val)) →
              scanned ⟨m', t.frontier⟩ = scanned t + 1 := fun m' hm' => by
            dsimp only [scanned]
            have h1 : ∀ x : Fin c.n, m' (ptrAddr c x.val) - s.mem (offBase + x.val) =
                Function.update (fun y : Fin c.n => t.mem (ptrAddr c y.val) -
                  s.mem (offBase + y.val)) u
                  ((t.mem (ptrAddr c u.val) - s.mem (offBase + u.val)) + 1) x := by
              intro x
              rw [hm' x]
              by_cases hxu : x = u
              · subst hxu
                have := (hptr u).1
                simp only [ite_true, Function.update_self, ptr_u]; omega
              · simp [hxu]
            simp_rw [h1]
            exact sum_fin_update_succ _ u
          have hsc_lt : scanned t < c.m := by
            have hlt_u : t.mem (ptrAddr c u.val) - s.mem (offBase + u.val) <
                s.mem (offBase + (u.val + 1)) - s.mem (offBase + u.val) := by
              have := (hptr u).1; omega
            have hsum_lt : ∑ x : Fin c.n, (t.mem (ptrAddr c x.val) - s.mem (offBase + x.val)) <
                ∑ x : Fin c.n, (s.mem (offBase + (x.val + 1)) - s.mem (offBase + x.val)) :=
              Finset.sum_lt_sum (fun x _ => Nat.sub_le_sub_right (hptr x).2 _)
                ⟨u, Finset.mem_univ u, hlt_u⟩
            exact hsum_lt.trans_eq hsum_deg
          by_cases hvw : t.mem (discAddr c w.val) = 0
          · -- Branch: discover new vertex `w`
            have huw_ne : u ≠ w := fun heq => hu_vis (by
              change t.mem (discAddr c u.val) = 0
              rw [congrArg Fin.val heq]; exact hvw)
            have hvc_lt : visCount t < c.n := by
              have hnot : w ∉ Finset.univ.filter
                  (fun v : Fin c.n => t.mem (discAddr c v.val) ≠ 0) := by
                simp [hvw]
              have hsub : Finset.univ.filter (fun v : Fin c.n => t.mem (discAddr c v.val) ≠ 0) ⊂
                  Finset.univ := Finset.ssubset_univ_iff.mpr fun h => by
                have := Finset.mem_univ w; rw [← h] at this; exact hnot this
              exact (Finset.card_lt_card hsub).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
            have hev_lt : p.2 < c.evCap := by omega
            have htop_lt : p.1 < c.n := by omega
            rw [ite_eq_left hvw, clientResult_bind_write, clientState_bind_write,
              clientResult_bind, clientState_bind]
            let evS := if useRev = 0 then u.val else w.val
            let evD := if useRev = 0 then w.val else u.val
            have happ_res : ∀ t0,
                (Memory.spec 0).clientResult t0 (appendEvArc ((c, useRev), ((u.val, w.val), p.2))) =
                  p.2 + 1 := fun t0 => by
              unfold appendEvArc
              dsimp only
              rw [ite_eq_left hev_lt]
              split_ifs <;> rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
            have happ_st : ∀ t0,
                (Memory.spec 0).clientState t0 (appendEvArc ((c, useRev), ((u.val, w.val), p.2))) =
                  ⟨Function.update (Function.update t0.mem (evSrcAddr c p.2) evS)
                    (evDstAddr c p.2) evD, t0.frontier⟩ := fun t0 => by
              unfold appendEvArc
              dsimp only
              rw [ite_eq_left hev_lt]
              split_ifs with hr
              · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
                simp only [evS, evD, hr, ite_true]
              · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
                simp only [evS, evD, hr, ite_false]
            rw [happ_res, happ_st, clientResult_bind, clientState_bind]
            unfold pushStk
            dsimp only
            rw [ite_eq_left htop_lt, clientResult_bind_write, clientState_bind_write,
              clientResult_pure, clientState_pure, clientResult_pure, clientState_pure]
            dsimp only
            set m' := Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update t.mem (ptrAddr c u.val) (ptr_u + 1))
                    (discAddr c w.val) 1)
                  (evSrcAddr c p.2) evS)
                (evDstAddr c p.2) evD)
              (stkAddr c p.1) w.val
            have hm'_ptr : ∀ x : Fin c.n, m' (ptrAddr c x.val) =
                if x = u then ptr_u + 1 else t.mem (ptrAddr c x.val) := fun x => by
              dsimp only [m']
              rw [Function.update_of_ne (by simp only [ptrAddr_eq, stkAddr_eq]; omega),
                Function.update_of_ne (by simp only [ptrAddr_eq, evDstAddr_eq]; omega),
                Function.update_of_ne (by simp only [ptrAddr_eq, evSrcAddr_eq]; omega),
                Function.update_of_ne (by simp only [ptrAddr_eq, discAddr_eq]; omega)]
              by_cases hxu : x = u
              · subst hxu; simp
              · have hne : x.val ≠ u.val := fun h => hxu (Fin.ext h)
                rw [ite_eq_right hxu, Function.update_of_ne (by simp only [ptrAddr_eq]; omega)]
            have hm'_disc : ∀ v : Fin c.n, m' (discAddr c v.val) =
                Function.update (fun x : Fin c.n => t.mem (discAddr c x.val)) w 1 v := fun v => by
              dsimp only [m']
              rw [Function.update_of_ne (by simp only [discAddr_eq, stkAddr_eq]; omega),
                Function.update_of_ne (by simp only [discAddr_eq, evDstAddr_eq]; omega),
                Function.update_of_ne (by simp only [discAddr_eq, evSrcAddr_eq]; omega)]
              by_cases hvw' : v = w
              · subst hvw'; simp
              · have hne : v.val ≠ w.val := fun h => hvw' (Fin.ext h)
                rw [Function.update_of_ne hvw',
                  Function.update_of_ne (by simp only [discAddr_eq]; omega),
                  Function.update_of_ne (by simp only [discAddr_eq, ptrAddr_eq]; omega)]
            have hvc_inc : visCount ⟨m', t.frontier⟩ = visCount t + 1 := by
              dsimp only [visCount]
              simp_rw [hm'_disc]
              exact card_filter_ne_zero_update _ w hvw (by omega)
            have hsc_inc : scanned ⟨m', t.frontier⟩ = scanned t + 1 := hscanned_inc m' hm'_ptr
            have hm'_evS : ∀ i < c.evCap, m' (evSrcAddr c i) =
                if i = p.2 then evS else t.mem (evSrcAddr c i) := fun i hi => by
              dsimp only [m']
              rw [Function.update_of_ne (by simp only [evSrcAddr_eq, stkAddr_eq]; omega),
                Function.update_of_ne (by simp only [evSrcAddr_eq, evDstAddr_eq]; omega)]
              by_cases hip : i = p.2
              · subst hip; simp
              · rw [ite_eq_right hip, Function.update_of_ne (by simp only [evSrcAddr_eq]; omega),
                  Function.update_of_ne (by simp only [evSrcAddr_eq, discAddr_eq]; omega),
                  Function.update_of_ne (by simp only [evSrcAddr_eq, ptrAddr_eq]; omega)]
            have hm'_evD : ∀ i < c.evCap, m' (evDstAddr c i) =
                if i = p.2 then evD else t.mem (evDstAddr c i) := fun i hi => by
              dsimp only [m']
              rw [Function.update_of_ne (by simp only [evDstAddr_eq, stkAddr_eq]; omega)]
              by_cases hip : i = p.2
              · subst hip; simp
              · rw [ite_eq_right hip, Function.update_of_ne (by simp only [evDstAddr_eq]; omega),
                  Function.update_of_ne (by simp only [evDstAddr_eq, evSrcAddr_eq]; omega),
                  Function.update_of_ne (by simp only [evDstAddr_eq, discAddr_eq]; omega),
                  Function.update_of_ne (by simp only [evDstAddr_eq, ptrAddr_eq]; omega)]
            have hrel_mono : ∀ a b : Fin c.n, stepRel t p.2 a b →
                stepRel ⟨m', t.frontier⟩ (p.2 + 1) a b := by
              rintro a b ⟨i, hi1, hi2, hs, hd⟩
              refine ⟨i, hi1, Nat.lt_succ_of_lt hi2, ?_, ?_⟩
              · dsimp only; rw [hm'_evS i (by omega), ite_eq_right (by omega)]; exact hs
              · dsimp only; rw [hm'_evD i (by omega), ite_eq_right (by omega)]; exact hd
            have hstep_uw : stepRel ⟨m', t.frontier⟩ (p.2 + 1) u w :=
              ⟨p.2, hev0, Nat.lt_succ_self p.2,
                by dsimp only; rw [hm'_evS p.2 hev_lt, ite_eq_left rfl],
                by dsimp only; rw [hm'_evD p.2 hev_lt, ite_eq_left rfl]⟩
            have hm'_stk : ∀ i < p.1 + 1, m' (stkAddr c i) =
                if i = p.1 then w.val else t.mem (stkAddr c i) := fun i hi => by
              dsimp only [m']
              by_cases hip : i = p.1
              · subst hip; simp
              · rw [ite_eq_right hip, Function.update_of_ne (by simp only [stkAddr_eq]; omega),
                  Function.update_of_ne (by simp only [stkAddr_eq, evDstAddr_eq]; omega),
                  Function.update_of_ne (by simp only [stkAddr_eq, evSrcAddr_eq]; omega),
                  Function.update_of_ne (by simp only [stkAddr_eq, discAddr_eq]; omega),
                  Function.update_of_ne (by simp only [stkAddr_eq, ptrAddr_eq]; omega)]
            dsimp only [I]
            refine ⟨by omega, by omega, by omega,
              fun x hx => ?_, fun q hq => ?_, fun x => ?_, fun i hi => ?_, fun i hi1 hi2 => ?_,
              ?_, fun i hi => ?_, fun i hi j hj hij => ?_, fun v hv => ?_,
              fun x q hq1 hq2 => ?_, fun x hx hnot => ?_, Or.inr (by omega)⟩
            · dsimp only [m']
              rw [Function.update_of_ne (hoff_ne_work x hx p.1 htop_lt).2.2,
                Function.update_of_ne (hoff_ne_ev x hx p.2 hev_lt).2,
                Function.update_of_ne (hoff_ne_ev x hx p.2 hev_lt).1,
                Function.update_of_ne (hoff_ne_work x hx w.val w.isLt).1,
                Function.update_of_ne (hoff_ne_work x hx u.val u.isLt).2.1]
              exact hoff_eq x hx
            · dsimp only [m']
              rw [Function.update_of_ne (harc_ne_work q hq p.1 htop_lt).2.2,
                Function.update_of_ne (harc_ne_ev q hq p.2 hev_lt).2,
                Function.update_of_ne (harc_ne_ev q hq p.2 hev_lt).1,
                Function.update_of_ne (harc_ne_work q hq w.val w.isLt).1,
                Function.update_of_ne (harc_ne_work q hq u.val u.isLt).2.1]
              exact harc_eq q hq
            · rw [hm'_ptr x]
              split_ifs with hxu
              · subst hxu; have := (hptr u).1; omega
              · exact hptr x
            · rw [hm'_evS i (by omega), ite_eq_right (by omega),
                hm'_evD i (by omega), ite_eq_right (by omega)]
              exact hev_old i hi
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi2) with hlt | rfl
              · obtain ⟨a, b, hab, hRab, hsa, hda⟩ := hev_new i hi1 hlt
                refine ⟨a, b, hab, hRab, ?_, ?_⟩
                · rw [hm'_evS i (by omega), ite_eq_right (by omega)]; exact hsa
                · rw [hm'_evD i (by omega), ite_eq_right (by omega)]; exact hda
              · refine ⟨u, w, huw_ne, hR_uw, ?_, ?_⟩
                · rw [hm'_evS p.2 hev_lt, ite_eq_left rfl]
                · rw [hm'_evD p.2 hev_lt, ite_eq_left rfl]
            · have h0 := hm'_disc ⟨0, hpos⟩
              by_cases hw0 : (⟨0, hpos⟩ : Fin c.n) = w
              · rw [h0, hw0, Function.update_self]; omega
              · rw [h0, Function.update_of_ne hw0]; exact hdisc0
            · rw [hm'_stk i hi]
              split_ifs with hip
              · refine ⟨w.isLt, ?_⟩
                have := hm'_disc w; rw [Function.update_self] at this; omega
              · obtain ⟨hlt_i, hvis_i⟩ := hstk i (by omega)
                refine ⟨hlt_i, ?_⟩
                let vi : Fin c.n := ⟨t.mem (stkAddr c i), hlt_i⟩
                have := hm'_disc vi
                by_cases hviw : vi = w
                · rw [hviw, Function.update_self] at this
                  change m' (discAddr c vi.val) ≠ 0; rw [hviw, this]; omega
                · rw [Function.update_of_ne hviw] at this; rw [this]; exact hvis_i
            · rw [hm'_stk i hi, hm'_stk j hj]
              split_ifs with hi' hj'
              · exact absurd (hi'.trans hj'.symm) hij
              · intro heq
                have hvis_j := (hstk j (by omega)).2
                rw [← heq] at hvis_j
                exact hvis_j hvw
              · intro heq
                have hvis_i := (hstk i (by omega)).2
                rw [heq] at hvis_i
                exact hvis_i hvw
              · exact hstk_inj i (by omega) j (by omega) hij
            · rw [hm'_disc v] at hv
              by_cases hvw' : v = w
              · subst hvw'
                exact (Relation.ReflTransGen.mono hrel_mono _ _ (hreach u hu_vis)).tail hstep_uw
              · rw [Function.update_of_ne hvw'] at hv
                exact Relation.ReflTransGen.mono hrel_mono _ _ (hreach v hv)
            · have hqm : q < c.m := lt_of_lt_of_le (by
                rw [hm'_ptr x] at hq2
                split_ifs at hq2 with hxu
                · subst hxu; omega
                · exact lt_of_lt_of_le hq2 (hptr x).2) (hoff_le (x.val + 1) (by omega))
              let y : Fin c.n := ⟨s.mem (arcBase + q), harc_lt q hqm⟩
              change m' (discAddr c y.val) ≠ 0
              rw [hm'_disc y]
              by_cases hyw : y = w
              · rw [hyw, Function.update_self]; omega
              · rw [Function.update_of_ne hyw]
                rw [hm'_ptr x] at hq2
                split_ifs at hq2 with hxu
                · subst hxu
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq2) with hqlt | rfl
                  · exact hscan u q hq1 hqlt
                  · exact absurd (Fin.ext rfl : y = w) hyw
                · exact hscan x q hq1 hq2
            · rw [hm'_disc x] at hx
              by_cases hxw : x = w
              · subst hxw
                exact absurd (hm'_stk p.1 (Nat.lt_succ_self _) ▸ ite_eq_left rfl)
                  (hnot p.1 (Nat.lt_succ_self _))
              · rw [Function.update_of_ne hxw] at hx
                have hx_not_old : ∀ i < p.1, t.mem (stkAddr c i) ≠ x.val := fun i hi => by
                  have := hnot i (Nat.lt_succ_of_lt hi)
                  rwa [hm'_stk i (Nat.lt_succ_of_lt hi), ite_eq_right (by omega)] at this
                have hx_ne_u : x ≠ u := fun hxu => by
                  subst hxu; exact hx_not_old (p.1 - 1) (by omega) rfl
                rw [hm'_ptr x, ite_eq_right hx_ne_u]
                exact hblk x hx hx_not_old
          · -- Branch: `w` already visited (`disc[w] ≠ 0`)
            rw [ite_eq_right hvw, clientResult_pure, clientState_pure]
            set m' := Function.update t.mem (ptrAddr c u.val) (ptr_u + 1)
            have hm'_ptr : ∀ x : Fin c.n, m' (ptrAddr c x.val) =
                if x = u then ptr_u + 1 else t.mem (ptrAddr c x.val) := fun x => by
              dsimp only [m']
              by_cases hxu : x = u
              · subst hxu; simp
              · have hne : x.val ≠ u.val := fun h => hxu (Fin.ext h)
                rw [ite_eq_right hxu, Function.update_of_ne (by simp only [ptrAddr_eq]; omega)]
            have hm'_disc : ∀ v : Fin c.n, m' (discAddr c v.val) = t.mem (discAddr c v.val) :=
              fun v => Function.update_of_ne (by simp only [discAddr_eq, ptrAddr_eq]; omega) _ _
            have hvc_eq : visCount ⟨m', t.frontier⟩ = visCount t := by
              dsimp only [visCount]; simp_rw [hm'_disc]
            have hsc_inc : scanned ⟨m', t.frontier⟩ = scanned t + 1 := hscanned_inc m' hm'_ptr
            have hm'_stk : ∀ i < p.1, m' (stkAddr c i) = t.mem (stkAddr c i) := fun i _ =>
              Function.update_of_ne (by simp only [stkAddr_eq, ptrAddr_eq]; omega) _ _
            have hm'_evS : ∀ i < c.evCap, m' (evSrcAddr c i) = t.mem (evSrcAddr c i) := fun i _ =>
              Function.update_of_ne (by simp only [evSrcAddr_eq, ptrAddr_eq]; omega) _ _
            have hm'_evD : ∀ i < c.evCap, m' (evDstAddr c i) = t.mem (evDstAddr c i) := fun i _ =>
              Function.update_of_ne (by simp only [evDstAddr_eq, ptrAddr_eq]; omega) _ _
            dsimp only [I]
            refine ⟨by omega, hev0, by omega,
              fun x hx => (Function.update_of_ne (hoff_ne_work x hx u.val u.isLt).2.1 _ _).trans
                (hoff_eq x hx),
              fun q hq => (Function.update_of_ne (harc_ne_work q hq u.val u.isLt).2.1 _ _).trans
                (harc_eq q hq),
              fun x => by
                rw [hm'_ptr x]
                split_ifs with hxu
                · subst hxu; have := (hptr u).1; omega
                · exact hptr x,
              fun i hi => ⟨(hm'_evS i (by omega)).trans (hev_old i hi).1,
                (hm'_evD i (by omega)).trans (hev_old i hi).2⟩,
              fun i hi1 hi2 => by
                obtain ⟨a, b, hab, hRab, hsa, hda⟩ := hev_new i hi1 hi2
                exact ⟨a, b, hab, hRab, (hm'_evS i (by omega)).trans hsa,
                  (hm'_evD i (by omega)).trans hda⟩,
              (hm'_disc ⟨0, hpos⟩).symm ▸ hdisc0,
              fun i hi => by
                rw [hm'_stk i hi]
                obtain ⟨hlt, hvis⟩ := hstk i hi
                exact ⟨hlt, (hm'_disc ⟨t.mem (stkAddr c i), hlt⟩).symm ▸ hvis⟩,
              fun i hi j hj hij => by rw [hm'_stk i hi, hm'_stk j hj]; exact hstk_inj i hi j hj hij,
              fun v hv => by
                rw [hm'_disc v] at hv
                refine Relation.ReflTransGen.mono (fun a b ⟨i, hi1, hi2, hs, hd⟩ =>
                  ⟨i, hi1, hi2, (hm'_evS i (by omega)).trans hs,
                    (hm'_evD i (by omega)).trans hd⟩)
                  _ _ (hreach v hv),
              fun x q hq1 hq2 => by
                rw [hm'_ptr x] at hq2
                have hqm : q < c.m := lt_of_lt_of_le (by
                  split_ifs at hq2 with hxu
                  · subst hxu; omega
                  · exact lt_of_lt_of_le hq2 (hptr x).2) (hoff_le (x.val + 1) (by omega))
                change m' (discAddr c (⟨s.mem (arcBase + q), harc_lt q hqm⟩ : Fin c.n).val) ≠
                  0
                rw [hm'_disc]
                split_ifs at hq2 with hxu
                · subst hxu
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq2) with hqlt | rfl
                  · exact hscan u q hq1 hqlt
                  · exact hvw
                · exact hscan x q hq1 hq2,
              fun x hx hnot => by
                rw [hm'_disc x] at hx
                have hnot' : ∀ i < p.1, t.mem (stkAddr c i) ≠ x.val := fun i hi => by
                  have := hnot i hi; rwa [hm'_stk i hi] at this
                have hx_ne_u : x ≠ u := fun hxu => by
                  subst hxu; exact hnot' (p.1 - 1) (by omega) rfl
                rw [hm'_ptr x, ite_eq_right hx_ne_u]
                exact hblk x hx hnot',
              Or.inr (by omega)⟩
        · -- Branch: pop `u` (`ptr[u] = off[u + 1]`)
          have hnot : ¬(t.mem (ptrAddr c u.val) < t.mem (offBase + u.val + 1) ∧
              t.mem (ptrAddr c u.val) < c.m) := fun h => by
            have h1 := h.1; rw [hhi_eq] at h1; exact hpu h1
          rw [ite_eq_right hnot, clientResult_pure, clientState_pure]
          have hpu_eq : t.mem (ptrAddr c u.val) = s.mem (offBase + (u.val + 1)) := by
            have := (hptr u).2; omega
          refine ⟨by omega, hev0, hev_eq, hoff_eq, harc_eq, hptr, hev_old, hev_new, hdisc0,
            fun i hi => hstk i (by omega),
            fun i hi j hj hij => hstk_inj i (by omega) j (by omega) hij,
            hreach, hscan, fun x hx hnot_new => ?_, Or.inr (by omega)⟩
          by_cases hxu : x = u
          · subst hxu; exact hpu_eq
          · refine hblk x hx fun i hi => ?_
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i < (p.1 - 1) + 1)) with
              hlt | rfl
            · exact hnot_new i hlt
            · exact fun heq => hxu (Fin.ext heq.symm))
    (n := c.n + c.m) (a := (1, ev0)) (s := s3) (by
      have hs3_disc : ∀ v : Fin c.n, s3.mem (discAddr c v.val) = if v.val = 0 then 1 else 0 := by
        intro v
        dsimp only [s3]
        rw [Function.update_of_ne (by simp only [discAddr_eq, stkAddr_eq]; omega)]
        by_cases hv0 : v.val = 0
        · rw [hv0, ite_eq_left rfl, Function.update_self]
        · rw [ite_eq_right hv0, Function.update_of_ne (by simp only [discAddr_eq]; omega),
            hs2.2 _ (Or.inl (by simp only [discAddr_eq, ptrAddr_eq]; omega))]
          have := hs1.1 v.val v.isLt
          simpa [discAddr_eq, Nat.add_zero] using this
      have hs3_vc : visCount s3 = 1 := by
        dsimp only [visCount]
        have hfilt : (Finset.univ.filter fun v : Fin c.n => s3.mem (discAddr c v.val) ≠ 0) =
            {⟨0, hpos⟩} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            hs3_disc v]
          constructor
          · intro h
            by_cases hv0 : v.val = 0
            · exact Fin.ext hv0
            · simp [hv0] at h
          · intro hv; subst hv; simp
        rw [hfilt, Finset.card_singleton]
      have hs3_ptr : ∀ u : Fin c.n, s3.mem (ptrAddr c u.val) = s.mem (offBase + u.val) := by
        intro u
        dsimp only [s3]
        rw [Function.update_of_ne (by simp only [ptrAddr_eq, stkAddr_eq]; omega),
          Function.update_of_ne (by simp only [ptrAddr_eq, discAddr_eq]; omega)]
        have hcp := hs2.1 u.val u.isLt
        have h1 : s1.mem (offBase + u.val) = s.mem (offBase + u.val) :=
          hs1.2 _ (by
            rcases hoff_disj with h1 | ⟨_, h2⟩
            · exact Or.inl (by simp only [discAddr_eq]; omega)
            · exact Or.inl (by simp only [discAddr_eq] at h2 ⊢; omega))
        simpa [ptrAddr_eq, Nat.add_zero, h1] using hcp
      have hs3_sc : scanned s3 = 0 := by
        dsimp only [scanned]
        simp [hs3_ptr]
      refine ⟨by omega, le_rfl, by omega, fun u hu => ?_, fun q hq => ?_, fun u => ?_,
        fun i hi => ⟨?_, ?_⟩, fun _ h1 h2 => by omega, ?_, fun i hi => ?_,
        fun i hi j hj hij => by omega, fun v hv => ?_, fun u q hq1 hq2 => ?_,
        fun u hu hnot => ?_, Or.inr (by omega)⟩
      · dsimp only [s3]
        rw [Function.update_of_ne (hoff_ne_work u hu 0 hpos).2.2,
          Function.update_of_ne (hoff_ne_work u hu 0 hpos).1,
          hs2.2 _ (by
            rcases hoff_disj with h1 | ⟨_, h2⟩
            · exact Or.inl (by simp only [ptrAddr_eq]; omega)
            · exact Or.inl (by simp only [discAddr_eq, ptrAddr_eq] at h2 ⊢; omega)),
          hs1.2 _ (by
            rcases hoff_disj with h1 | ⟨_, h2⟩
            · exact Or.inl (by simp only [discAddr_eq]; omega)
            · exact Or.inl (by simp only [discAddr_eq] at h2 ⊢; omega))]
      · dsimp only [s3]
        rw [Function.update_of_ne (harc_ne_work q hq 0 hpos).2.2,
          Function.update_of_ne (harc_ne_work q hq 0 hpos).1,
          hs2.2 _ (by
            rcases harc_disj with h1 | ⟨_, h2⟩
            · exact Or.inl (by simp only [ptrAddr_eq]; omega)
            · exact Or.inl (by simp only [discAddr_eq, ptrAddr_eq] at h2 ⊢; omega)),
          hs1.2 _ (by
            rcases harc_disj with h1 | ⟨_, h2⟩
            · exact Or.inl (by simp only [discAddr_eq]; omega)
            · exact Or.inl (by simp only [discAddr_eq] at h2 ⊢; omega))]
      · rw [hs3_ptr u]; exact ⟨le_rfl, hoff_mono u.val u.isLt⟩
      · dsimp only [s3]
        rw [Function.update_of_ne (by simp only [evSrcAddr_eq, stkAddr_eq]; omega),
          Function.update_of_ne (by simp only [evSrcAddr_eq, discAddr_eq]; omega),
          hs2.2 _ (Or.inl (by simp only [evSrcAddr_eq, ptrAddr_eq]; omega)),
          hs1.2 _ (Or.inl (by simp only [evSrcAddr_eq, discAddr_eq]; omega))]
      · dsimp only [s3]
        rw [Function.update_of_ne (by simp only [evDstAddr_eq, stkAddr_eq]; omega),
          Function.update_of_ne (by simp only [evDstAddr_eq, discAddr_eq]; omega),
          hs2.2 _ (Or.inl (by simp only [evDstAddr_eq, ptrAddr_eq]; omega)),
          hs1.2 _ (Or.inl (by simp only [evDstAddr_eq, discAddr_eq]; omega))]
      · have := hs3_disc ⟨0, hpos⟩; simp only [ite_true] at this; omega
      · have hi0 : i = 0 := by omega
        subst hi0
        have hst : s3.mem (stkAddr c 0) = 0 := by simp [s3]
        rw [hst]
        refine ⟨hpos, ?_⟩
        have := hs3_disc ⟨0, hpos⟩; simp only [ite_true] at this; omega
      · rw [hs3_disc v] at hv
        by_cases hv0 : v.val = 0
        · have : v = ⟨0, hpos⟩ := Fin.ext hv0
          subst this; exact .refl
        · simp [hv0] at hv
      · rw [hs3_ptr u] at hq2; omega
      · rw [hs3_disc u] at hu
        by_cases hu0 : u.val = 0
        · exact absurd (by simp [s3, hu0]) (hnot 0 (by omega))
        · simp [hu0] at hu)
  generalize (Memory.spec 0).clientResult s3
      (iterate dfsArbStep ((c, (offBase, arcBase)), useRev) (c.n + c.m) (1, ev0)) = res at hinv ⊢
  generalize (Memory.spec 0).clientState s3
      (iterate dfsArbStep ((c, (offBase, arcBase)), useRev) (c.n + c.m) (1, ev0)) = sf at hinv ⊢
  obtain ⟨_, hev0, hev_eq, _, _, _, hev_old, hev_new, hdisc0, _, _,
    hreach, hscan, hblk, hpot⟩ := hinv
  have htop0 : res.1 = 0 := by
    rcases hpot with h0 | hle
    · exact h0
    · omega
  have hvis_closed : ∀ v : Fin c.n, Relation.ReflTransGen R ⟨0, hpos⟩ v →
      sf.mem (discAddr c v.val) ≠ 0 := by
    intro v hv
    induction hv with
    | refl => exact hdisc0
    | @tail a b _ hab ih =>
      obtain ⟨q, hq1, hq2, hqval⟩ := (hR a b).mpr hab
      have hptr_eq := hblk a ih (fun i hi => by omega)
      have := hscan a q hq1 (by rwa [hptr_eq])
      rwa [hqval] at this
  have hvc_le := hvis_le sf
  refine ⟨hev0, by omega, hev_old, hev_new, fun v hv => hreach v (hvis_closed v hv)⟩

/-- Correctness of Phase 1 out-arborescence DFS (`useRev = 0`, forward CSR `(c.inOff, c.inArc)`). -/
theorem dfsArbProg_out_spec {c : Algo1Ctx} {G : Cslib.Algorithms.WordRAM.DFS.Graph}
    {s : Memory.State} (hn : 1 ≤ G.n) (hcn : c.n = G.n) (hcm : c.m = G.m)
    (hevCap : G.n - 1 ≤ c.evCap)
    (hsep1 : c.inOff + c.n + 1 ≤ c.inArc) (hsep2 : c.inArc + c.m ≤ c.base)
    (hcsr : CSRAt G.adj c.inOff c.inArc s.mem) :
    let ev1 := (Memory.spec 0).clientResult s (dfsArbProg ((c, (c.inOff, c.inArc)), (0, 0)))
    let s' := (Memory.spec 0).clientState s (dfsArbProg ((c, (c.inOff, c.inArc)), (0, 0)))
    ev1 ≤ G.n - 1 ∧
    (∀ i < ev1, s'.mem (evSrcAddr c i) < G.n ∧ s'.mem (evDstAddr c i) < G.n ∧
      s'.mem (evSrcAddr c i) ≠ s'.mem (evDstAddr c i)) ∧
    arcListDigraph G.n (fun i => s'.mem (evSrcAddr c i)) (fun i => s'.mem (evDstAddr c i)) ev1 ≤
      csrDigraph G ∧
    (IsStronglyConnected (csrDigraph G) → ∀ v : Fin G.n,
      Relation.ReflTransGen
        (arcListDigraph G.n (fun i => s'.mem (evSrcAddr c i))
          (fun i => s'.mem (evDstAddr c i)) ev1).Adj
        ⟨0, by omega⟩ v) := by
  rcases c with ⟨cn, cm, evCap, inOff, inArc, base⟩
  dsimp only at hcn hcm hsep1 hsep2 hevCap hcsr ⊢
  subst hcn hcm
  have harc_lt : ∀ p < G.m, s.mem (inArc + p) < G.n := fun p hp => by
    obtain ⟨u, _, _, hp', hval⟩ := csrAt_split_arc hcsr hp
    rw [hval]
    exact ((G.adj u)[p - csrOffset G.adj u.val]'hp').isLt
  let c0 : Algo1Ctx := ⟨G.n, G.m, evCap, inOff, inArc, base⟩
  have hgen := dfsArbProg_generic_spec (c := c0)
    (offBase := inOff) (arcBase := inArc) (useRev := 0) (ev0 := 0) (s := s) hn
    (by dsimp only [c0]; omega)
    (Or.inl (by dsimp only [c0]; omega)) (Or.inl (by dsimp only [c0]; exact hsep2))
    (by simpa [csrOffset] using hcsr.1 0 (Nat.zero_le _))
    (fun u hu => by
      dsimp only [c0] at hu
      rw [hcsr.1 u (by omega), hcsr.1 (u + 1) (by omega)]
      exact csrOffset_mono G.adj (Nat.le_succ u))
    (by simpa [c0, Cslib.Algorithms.WordRAM.DFS.Graph.m] using hcsr.1 G.n le_rfl)
    harc_lt (fun u w => w ∈ G.adj u)
    (fun u w => by
      have := csrAt_mem_adj_iff hcsr u w
      simpa only [Nat.add_assoc] using this)
  obtain ⟨_, hev1, _, hnew, hreach⟩ := hgen
  refine ⟨by dsimp only [c0] at hev1; omega, fun i hi => ?_, fun u v huv => ?_, fun hsc v => ?_⟩
  · obtain ⟨u, w, huw, _, hs, hd⟩ := hnew i (Nat.zero_le _) hi
    simp only [ite_true] at hs hd
    exact ⟨hs ▸ u.isLt, hd ▸ w.isLt, fun h => huw (Fin.ext (hs.symm.trans (h.trans hd)))⟩
  · rw [arcListDigraph_adj] at huv
    obtain ⟨hne, i, hi, hs, hd⟩ := huv
    obtain ⟨a, b, _, hRab, hsa, hda⟩ := hnew i (Nat.zero_le _) hi
    simp only [ite_true] at hsa hda
    have hau : a = u := Fin.ext (hsa.symm.trans hs)
    have hbv : b = v := Fin.ext (hda.symm.trans hd)
    subst hau hbv
    exact (csrDigraph_adj G).mpr ⟨hne, hRab⟩
  · have hR : Relation.ReflTransGen (fun u w : Fin G.n => w ∈ G.adj u) ⟨0, by omega⟩ v :=
      Relation.ReflTransGen.mono (fun _ _ h => ((csrDigraph_adj G).mp h).2) _ _
        (hsc.reachable ⟨0, by omega⟩ v)
    refine Relation.ReflTransGen.mono (fun a b ⟨i, _, hi, hs, hd⟩ => ?_) _ _ (hreach v hR)
    simp only [ite_true] at hs hd
    obtain ⟨u, w, huw, _, hsu, hdw⟩ := hnew i (Nat.zero_le _) hi
    simp only [ite_true] at hsu hdw
    have hne : a ≠ b := fun h => huw (Fin.ext (hsu.symm.trans (hs.trans
      ((congrArg Fin.val h).trans (hd.symm.trans hdw)))))
    exact arcListDigraph_adj.mpr ⟨hne, i, hi, hs, hd⟩

/-- Correctness of Phase 1 in-arborescence DFS (`useRev = 1`, reverse CSR `(revOff, revArc)`). -/
theorem dfsArbProg_in_spec {c : Algo1Ctx} {G : Cslib.Algorithms.WordRAM.DFS.Graph} {ev0 : ℕ}
    {s : Memory.State} (hn : 1 ≤ G.n) (hevCap : ev0 + (G.n - 1) ≤ c.evCap)
    (hrev : RevCSRSpec c G s.mem)
    (hold_valid : ∀ i < ev0, s.mem (evSrcAddr c i) < G.n ∧ s.mem (evDstAddr c i) < G.n ∧
      s.mem (evSrcAddr c i) ≠ s.mem (evDstAddr c i))
    (hold_sub : arcListDigraph G.n (fun i => s.mem (evSrcAddr c i))
      (fun i => s.mem (evDstAddr c i)) ev0 ≤ csrDigraph G) :
    let ev1 := (Memory.spec 0).clientResult s
      (dfsArbProg ((c, (revOffAddr c 0, revArcAddr c 0)), (1, ev0)))
    let s' := (Memory.spec 0).clientState s
      (dfsArbProg ((c, (revOffAddr c 0, revArcAddr c 0)), (1, ev0)))
    ev0 ≤ ev1 ∧ ev1 ≤ ev0 + (G.n - 1) ∧
    (∀ i < ev0, s'.mem (evSrcAddr c i) = s.mem (evSrcAddr c i) ∧
      s'.mem (evDstAddr c i) = s.mem (evDstAddr c i)) ∧
    (∀ i < ev1, s'.mem (evSrcAddr c i) < G.n ∧ s'.mem (evDstAddr c i) < G.n ∧
      s'.mem (evSrcAddr c i) ≠ s'.mem (evDstAddr c i)) ∧
    arcListDigraph G.n (fun i => s'.mem (evSrcAddr c i)) (fun i => s'.mem (evDstAddr c i)) ev1 ≤
      csrDigraph G ∧
    (IsStronglyConnected (csrDigraph G) → ∀ v : Fin G.n,
      Relation.ReflTransGen
        (arcListDigraph G.n (fun i => s'.mem (evSrcAddr c i))
          (fun i => s'.mem (evDstAddr c i)) ev1).Adj
        v ⟨0, by omega⟩) := by
  obtain ⟨hcn, hcm, hr0, hrmono, hrn, hrlt, hradj⟩ := hrev
  rcases c with ⟨cn, cm, evCap, inOff, inArc, base⟩
  dsimp only at hcn hcm hr0 hrmono hrn hrlt hradj hevCap hold_valid hold_sub ⊢
  subst hcn hcm
  have hgen := dfsArbProg_generic_spec (c := ⟨G.n, G.m, evCap, inOff, inArc, base⟩)
    (offBase := revOffAddr ⟨G.n, G.m, evCap, inOff, inArc, base⟩ 0)
    (arcBase := revArcAddr ⟨G.n, G.m, evCap, inOff, inArc, base⟩ 0)
    (useRev := 1) (ev0 := ev0) (s := s) hn hevCap
    (Or.inr ⟨by simp only [revOffAddr_eq]; omega, by simp only [revOffAddr_eq, discAddr_eq]; omega⟩)
    (Or.inr ⟨by simp only [revArcAddr_eq]; omega, by simp only [revArcAddr_eq, discAddr_eq]; omega⟩)
    (by simpa [revOffAddr_eq] using hr0)
    (fun u hu => by simpa [revOffAddr_eq, Nat.add_assoc] using hrmono u hu)
    (by simpa [revOffAddr_eq] using hrn)
    (fun p hp => by simpa [revArcAddr_eq, Nat.add_assoc] using hrlt p hp)
    (fun u w => u ∈ G.adj w)
    (fun u w => by
      have := hradj w u
      simpa [revOffAddr_eq, revArcAddr_eq, Nat.add_assoc] using this)
  obtain ⟨hev0_le, hev1_le, hold_eq, hnew, hreach⟩ := hgen
  refine ⟨hev0_le, hev1_le, hold_eq, fun i hi => ?_, fun u v huv => ?_, fun hsc v => ?_⟩
  · by_cases hi0 : i < ev0
    · rw [(hold_eq i hi0).1, (hold_eq i hi0).2]
      exact hold_valid i hi0
    · obtain ⟨u, w, huw, _, hs, hd⟩ := hnew i (by omega) hi
      simp only [one_ne_zero, ite_false] at hs hd
      exact ⟨hs ▸ w.isLt, hd ▸ u.isLt,
        fun h => huw.symm (Fin.ext (hs.symm.trans (h.trans hd)))⟩
  · rw [arcListDigraph_adj] at huv
    obtain ⟨hne, i, hi, hs, hd⟩ := huv
    by_cases hi0 : i < ev0
    · exact hold_sub (arcListDigraph_adj.mpr ⟨hne, i, hi0,
        (hold_eq i hi0).1.symm.trans hs, (hold_eq i hi0).2.symm.trans hd⟩)
    · obtain ⟨a, b, _, hRab, hsa, hda⟩ := hnew i (by omega) hi
      simp only [one_ne_zero, ite_false] at hsa hda
      have hbu : b = u := Fin.ext (hsa.symm.trans hs)
      have hav : a = v := Fin.ext (hda.symm.trans hd)
      subst hbu hav
      exact (csrDigraph_adj G).mpr ⟨hne, hRab⟩
  · have hR : Relation.ReflTransGen (fun u w : Fin G.n => u ∈ G.adj w) ⟨0, by omega⟩ v := by
      suffices ∀ x y : Fin G.n, Relation.ReflTransGen (csrDigraph G).Adj x y →
          Relation.ReflTransGen (fun u w : Fin G.n => u ∈ G.adj w) y x from
        this v ⟨0, by omega⟩ (hsc.reachable v ⟨0, by omega⟩)
      intro x y hdir
      induction hdir with
      | refl => exact .refl
      | @tail a b _ hab ih => exact Relation.ReflTransGen.head ((csrDigraph_adj G).mp hab).2 ih
    have hstep := hreach v hR
    clear hR
    induction hstep with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      obtain ⟨i, hi1, hi2, hs, hd⟩ := hab
      simp only [one_ne_zero, ite_false] at hs hd
      obtain ⟨u, w, huw, _, hsu, hdw⟩ := hnew i hi1 hi2
      simp only [one_ne_zero, ite_false] at hsu hdw
      have hne : b ≠ a := fun h => huw.symm (Fin.ext (hsu.symm.trans (hs.trans
        ((congrArg Fin.val h).trans (hd.symm.trans hdw)))))
      exact Relation.ReflTransGen.head (arcListDigraph_adj.mpr ⟨hne, i, hi2, hs, hd⟩) ih

end DFSArb

end Papers.arxiv_2207_04321
