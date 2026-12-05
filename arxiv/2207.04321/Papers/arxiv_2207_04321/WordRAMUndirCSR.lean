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
# Linear-Time Undirected CSR Builder on the Word-RAM

This module constructs the undirected compressed sparse row representation `(uOff, uAdj)` of the
underlying simple graph of an in-memory arc list `(evSrc, evDst)` in `O(n + evCount)` time.

## Main definitions

- `UndirCSRSpec`: specification of the undirected CSR `(uOff, uAdj)`.
- `buildUndirCSRProg`: 3-pass `O(n + evCount)` undirected CSR builder.

## Main results

- `buildUndirCSRProg_realizes`, `buildUndirCSRProg_spec`, `memoryCost_buildUndirCSRProg_le`,
  `validHistory_buildUndirCSRProg`, `preservesAt_buildUndirCSRProg`.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.EdmondsKarp
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### 3. Linear-Time Undirected CSR Builder (`buildUndirCSRProg`) -/

section BuildUndirCSR

/-- Specification of the undirected CSR `(uOff, uAdj)` for `underlyingGraph (arcListDigraph ...)`
stored in `mem`. -/
@[expose] def UndirCSRSpec (c : Algo1Ctx) (evCount : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem (uOffAddr c 0) = 0 ∧
  (∀ u < c.n, mem (uOffAddr c u) ≤ mem (uOffAddr c (u + 1))) ∧
  mem (uOffAddr c c.n) = 2 * evCount ∧
  (∀ p < 2 * evCount, mem (uAdjAddr c p) < c.n) ∧
  ∀ u w : Fin c.n,
    (∃ p, mem (uOffAddr c u.val) ≤ p ∧ p < mem (uOffAddr c (u.val + 1)) ∧
      mem (uAdjAddr c p) = w.val) ↔
      (underlyingGraph (arcListDigraph c.n
        (fun i => mem (evSrcAddr c i)) (fun i => mem (evDstAddr c i)) evCount)).Adj u w

/-- Helper: increment `cur[v]` up to `2 * c.evCap` when `v < c.n`. -/
private def incCur (d : Algo1Ctx × ℕ) : Memory.Prog Unit := do
  let (c, v) := d
  if v < c.n then
    let cv ← Memory.read (curAddr c v)
    if cv < 2 * c.evCap then Memory.write (curAddr c v) (cv + 1) else pure ()
  else pure ()

/-- Pass 1 step of `buildUndirCSRProg`: increment degrees of both endpoints of arc `i`. -/
private def undirCountStep (d : Algo1Ctx × ℕ) : Memory.Prog ℕ := do
  let (c, i) := d
  let a ← Memory.read (evSrcAddr c i)
  let b ← Memory.read (evDstAddr c i)
  incCur (c, a)
  incCur (c, b)
  pure (i + 1)

/-- Pass 2 step of `buildUndirCSRProg`: prefix-sum degrees into `uOff` and reset `cur`. -/
private def undirPrefStep (d : Algo1Ctx × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (c, (u, acc)) := d
  let deg ← Memory.read (curAddr c u)
  if acc ≤ 2 * c.evCap then
    Memory.write (curAddr c u) acc
    if deg ≤ 2 * c.evCap - acc then
      Memory.write (uOffAddr c (u + 1)) (acc + deg)
      pure (u + 1, acc + deg)
    else
      Memory.write (uOffAddr c (u + 1)) (2 * c.evCap)
      pure (u + 1, 2 * c.evCap)
  else pure (u + 1, 2 * c.evCap)

/-- Helper: append half-edge `v → nb` to `uAdj[cur[v]]` and advance `cur[v]`. -/
private def pushUndir (d : (Algo1Ctx × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((c, v), nb) := d
  if v < c.n then
    let pv ← Memory.read (curAddr c v)
    if pv < 2 * c.evCap then
      Memory.write (uAdjAddr c pv) nb
      Memory.write (curAddr c v) (pv + 1)
    else pure ()
  else pure ()

/-- Pass 3 step of `buildUndirCSRProg`: scatter both half-edges of arc `i` into `uAdj`. -/
private def undirScatterStep (d : Algo1Ctx × ℕ) : Memory.Prog ℕ := do
  let (c, i) := d
  let a ← Memory.read (evSrcAddr c i)
  let b ← Memory.read (evDstAddr c i)
  if a < c.n ∧ b < c.n then
    pushUndir ((c, a), b)
    pushUndir ((c, b), a)
    pure (i + 1)
  else pure (i + 1)

/-- 3-pass `O(n + evCount)` undirected CSR builder from `(evSrc, evDst)` (`d = (c, evCount)`). -/
def buildUndirCSRProg (d : Algo1Ctx × ℕ) : Memory.Prog Unit := do
  let (c, evCount) := d
  fillRange ((curAddr c 0, 0), c.n)
  let _ ← iterate undirCountStep c evCount 0
  Memory.write (uOffAddr c 0) 0
  let _ ← iterate undirPrefStep c c.n (0, 0)
  let _ ← iterate undirScatterStep c evCount 0
  pure ()

private theorem incCur_realizes :
    Realizes .exact incCur (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Algo1Fits w d.1) (fun _ _ => 0) := by
  unfold incCur
  realize
  all_goals
    rcases d with ⟨c, v⟩
    obtain ⟨_, _, hw⟩ := h
    dsimp only at *
    rw [algo1Scratch_eq] at *
    apply hw.of_le; omega

private theorem pushUndir_realizes :
    Realizes .exact pushUndir (WordEncoding.encode (α := (Algo1Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Algo1Fits w d.1.1) (fun _ _ => 0) := by
  unfold pushUndir
  realize
  all_goals
    rcases d with ⟨⟨c, v⟩, nb⟩
    obtain ⟨_, _, hw⟩ := h
    dsimp only at *
    rw [algo1Scratch_eq] at *
    apply hw.of_le; omega

private theorem undirCountStep_realizes :
    Realizes .exact undirCountStep (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2 < d.1.evCap) (fun _ _ => 0) := by
  unfold undirCountStep
  realize [incCur_realizes]
  all_goals
    rcases d with ⟨c, i⟩
    obtain ⟨hfit, hi⟩ := h
    first
    | exact hfit
    | exact hfit.2.2.of_le (by
        dsimp only at *
        rw [algo1Scratch_eq] at *; omega)

private theorem undirPrefStep_realizes :
    Realizes .exact undirPrefStep (WordEncoding.encode (α := Algo1Ctx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ 2 * d.1.evCap)
      (fun _ _ => 0) := by
  unfold undirPrefStep
  realize
  all_goals
    rcases d with ⟨c, u, acc⟩
    obtain ⟨⟨_, _, hw⟩, hu, hacc⟩ := h
    first
    | exact hacc
    | exact hw.of_le (by
        dsimp only at *
        rw [algo1Scratch_eq] at *
        omega)

private theorem undirScatterStep_realizes :
    Realizes .exact undirScatterStep (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2 < d.1.evCap) (fun _ _ => 0) := by
  unfold undirScatterStep
  realize [pushUndir_realizes]
  all_goals
    rcases d with ⟨c, i⟩
    obtain ⟨hfit, hi⟩ := h
    first
    | exact hfit
    | exact hfit.2.2.of_le (by
        dsimp only at *
        rw [algo1Scratch_eq] at *; omega)

/-- Compilation of `buildUndirCSRProg` to `Basis.exact`. -/
theorem buildUndirCSRProg_realizes :
    Realizes .exact buildUndirCSRProg (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Algo1Fits w d.1 ∧ d.2 ≤ d.1.evCap) (fun _ _ => 0) := by
  unfold buildUndirCSRProg
  realize [fillRange_realizes, undirCountStep_realizes, undirPrefStep_realizes,
    undirScatterStep_realizes]
  all_goals
    rcases d with ⟨c, evCount⟩
    dsimp only at *
    try exact h.1.2.2.of_le (by
      rw [algo1Scratch_eq]
      omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) _ => i + rem = evCount) ?_ (Nat.zero_add _)
    intro rem i _ hsum
    dsimp only
    refine ⟨⟨h.1, by have := h.2; omega⟩, ?_⟩
    unfold undirCountStep
    rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_bind,
      clientResult_pure]
    omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (p : ℕ × ℕ) _ => p.1 + rem = c.n ∧ p.2 ≤ 2 * c.evCap) ?_
      ⟨Nat.zero_add _, Nat.zero_le _⟩
    intro rem p _ ⟨hsum, hacc⟩
    dsimp only
    refine ⟨⟨h.1, by omega, hacc⟩, ?_⟩
    unfold undirPrefStep
    rw [clientResult_bind_read]
    split_ifs <;> simp only [client_simps, clientResult_bind_write] <;> omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) _ => i + rem = evCount) ?_ (Nat.zero_add _)
    intro rem i _ hsum
    dsimp only
    refine ⟨⟨h.1, by have := h.2; omega⟩, ?_⟩
    unfold undirScatterStep
    rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind, clientResult_bind, clientResult_pure]; omega
    · rw [clientResult_pure]; omega

/-- Memory-cost bound for `buildUndirCSRProg`: `O(n + evCount)`. -/
theorem memoryCost_buildUndirCSRProg_le (c : Algo1Ctx) (evCount : ℕ) (s : Memory.State) :
    memoryCost (buildUndirCSRProg (c, evCount)) s ≤ 4 * c.n + 14 * evCount + 1 := by
  unfold buildUndirCSRProg
  have hinc : ∀ (v : ℕ) t, memoryCost (incCur (c, v)) t ≤ 2 := fun v t => by
    unfold incCur
    exact memoryCost_ite_le
      (memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le (by simp only [memoryCost_write]; omega)
          (by simp only [memoryCost_pure]; omega))
      (by simp only [memoryCost_pure]; omega)
  have hpush : ∀ (v nb : ℕ) t, memoryCost (pushUndir ((c, v), nb)) t ≤ 3 := fun v nb t => by
    unfold pushUndir
    exact memoryCost_ite_le
      (memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le
          (memoryCost_write_bind_le fun _ _ => by simp only [memoryCost_write]; omega)
          (by simp only [memoryCost_pure]; omega))
      (by simp only [memoryCost_pure]; omega)
  have h1 : ∀ (i : ℕ) t, memoryCost (undirCountStep (c, i)) t ≤ 6 := fun i t => by
    unfold undirCountStep
    refine memoryCost_read_bind_le fun a _ => memoryCost_read_bind_le fun b _ => ?_
    exact memoryCost_bind_le (k₂ := 2) (hinc a _) fun _ _ =>
      memoryCost_bind_le (k₂ := 0) (hinc b _) fun _ _ => by simp
  have h2 : ∀ (p : ℕ × ℕ) t, memoryCost (undirPrefStep (c, p)) t ≤ 3 := fun p t => by
    unfold undirPrefStep
    exact memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le
        (memoryCost_write_bind_le fun _ _ =>
          memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => by simp)
            (memoryCost_write_bind_le fun _ _ => by simp))
        (by simp)
  have h3 : ∀ (i : ℕ) t, memoryCost (undirScatterStep (c, i)) t ≤ 8 := fun i t => by
    unfold undirScatterStep
    refine memoryCost_read_bind_le fun a _ => memoryCost_read_bind_le fun b _ => ?_
    refine memoryCost_ite_le ?_ (by simp)
    exact memoryCost_bind_le (k₂ := 3) (hpush a b _) fun _ _ =>
      memoryCost_bind_le (k₂ := 0) (hpush b a _) fun _ _ => by simp
  refine (memoryCost_bind_le (k₂ := 3 * c.n + 14 * evCount + 1)
    (memoryCost_fillRange_le _ _ _ _) fun _ t1 => ?_).trans (by omega)
  refine (memoryCost_bind_le (k₂ := 3 * c.n + 8 * evCount + 1)
    (memoryCost_iterate_le_of undirCountStep 6 c h1 evCount 0 t1) fun _ t2 => ?_).trans (by omega)
  refine (memoryCost_write_bind_le (k := 3 * c.n + 8 * evCount) fun _ t2' => ?_).trans (by omega)
  refine (memoryCost_bind_le (k₂ := 8 * evCount)
    (memoryCost_iterate_le_of undirPrefStep 3 c h2 c.n (0, 0) t2') fun _ t3 => ?_).trans (by omega)
  exact (memoryCost_bind_le (k₂ := 0)
    (memoryCost_iterate_le_of undirScatterStep 8 c h3 evCount 0 t3)
    fun _ t4 => (memoryCost_pure () t4).le).trans (by omega)

/-- Admissibility of `buildUndirCSRProg`. -/
theorem validHistory_buildUndirCSRProg {w : ℕ} {c : Algo1Ctx} {evCount : ℕ} {s : Memory.State}
    (hfit : Algo1Fits w c) (hev : evCount ≤ c.evCap)
    (hwf : Memory.WellFormed w s) (hfr : algo1End c ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildUndirCSRProg (c, evCount))) := by
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  have hvh_inc : ∀ (v : ℕ) {t : Memory.State}, Inv t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (incCur (c, v))) := by
    intro v t ht
    unfold incCur
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by have h1 := ht.2; simp only [curAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
    exact validHistory_ite
      (fun _ => validHistory_write
        (by have h1 := ht.2; simp only [curAddr_eq, algo1End_eq] at h1 ⊢; omega)
        (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)))
      (fun _ => validHistory_pure _ _ _)
  have hvh_push : ∀ (v nb : ℕ) {t : Memory.State}, Fits w nb → Inv t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (pushUndir ((c, v), nb))) := by
    intro v nb t hnb ht
    unfold pushUndir
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by have h1 := ht.2; simp only [curAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_write_bind
      (by have h1 := ht.2; simp only [uAdjAddr_eq, algo1End_eq] at h1 ⊢; omega) hnb ?_
    exact validHistory_write
      (by have h1 := ht.2; simp only [curAddr_eq, algo1End_eq] at h1 ⊢; omega)
      (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega))
  unfold buildUndirCSRProg
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩
    (validHistory_fillRange hwf
      (by simp only [curAddr_eq, algo1End_eq] at hfr ⊢; omega)
      (hfit.2.2.of_le (Nat.zero_le _))) fun hinv1 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv1
    (validHistory_iterate_nat (Inv := Inv) evCount 0 (fun i hi t ht => ⟨?_, ?_⟩) hinv1)
    fun hinv2 => ?_
  · unfold undirCountStep
    refine validHistory_read_bind
      (by have h1 := ht.2; simp only [evSrcAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
    refine validHistory_read_bind
      (by have h1 := ht.2; simp only [evDstAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
    refine validHistory_bind_inv_step (Inv := Inv) ht (hvh_inc _ ht) fun ht1 => ?_
    exact validHistory_bind_inv_step (Inv := Inv) ht1 (hvh_inc _ ht1) fun _ =>
      validHistory_pure _ _ _
  · unfold undirCountStep
    rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_bind,
      clientResult_pure]
  refine validHistory_bind_inv_step (Inv := Inv) hinv2
    (validHistory_write
      (by have h1 := hinv2.2; simp only [uOffAddr_eq, algo1End_eq] at h1 ⊢; omega)
      (hfit.2.2.of_le (Nat.zero_le _))) fun hinv3 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv3
    (validHistory_iterate_fst (Inv := Inv) c.n 0 0 (fun u hu acc t ht => ⟨?_, ?_⟩) hinv3)
    fun hinv4 => ?_
  · unfold undirPrefStep
    refine validHistory_read_bind
      (by have h1 := ht.2; simp only [curAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_write_bind
      (by have h1 := ht.2; simp only [curAddr_eq, algo1End_eq] at h1 ⊢; omega)
      (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => ?_)
    · exact validHistory_write_bind
        (by have h1 := ht.2; simp only [uOffAddr_eq, algo1End_eq] at h1 ⊢; omega)
        (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) (validHistory_pure _ _ _)
    · exact validHistory_write_bind
        (by have h1 := ht.2; simp only [uOffAddr_eq, algo1End_eq] at h1 ⊢; omega)
        (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) (validHistory_pure _ _ _)
  · unfold undirPrefStep
    rw [clientResult_bind_read]
    split_ifs <;> simp only [client_simps, clientResult_bind_write]
  refine validHistory_bind_inv_step (Inv := Inv) hinv4
    (validHistory_iterate_nat (Inv := Inv) evCount 0 (fun i hi t ht => ⟨?_, ?_⟩) hinv4)
    fun _ => validHistory_pure _ _ _
  · unfold undirScatterStep
    refine validHistory_read_bind
      (by have h1 := ht.2; simp only [evSrcAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
    refine validHistory_read_bind
      (by have h1 := ht.2; simp only [evDstAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
    refine validHistory_ite (fun hab => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_bind_inv_step (Inv := Inv) ht
      (hvh_push _ _ (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) ht) fun ht1 => ?_
    exact validHistory_bind_inv_step (Inv := Inv) ht1
      (hvh_push _ _ (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) ht1) fun _ =>
      validHistory_pure _ _ _
  · unfold undirScatterStep
    rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind, clientResult_bind, clientResult_pure]
    · rw [clientResult_pure]

/-- `buildUndirCSRProg (c, evCount)` preserves every address below `uOffAddr c 0` (including the
input CSR, `evSrc`, `evDst`, `revOff`, and `revArc`). -/
theorem preservesAt_buildUndirCSRProg {a : ℕ} {c : Algo1Ctx} {evCount : ℕ}
    (ha : a < uOffAddr c 0) : PreservesAt a (buildUndirCSRProg (c, evCount)) := fun s => by
  have hp_inc : ∀ v, PreservesAt a (incCur (c, v)) := fun v t => by
    unfold incCur
    dsimp only
    split_ifs
    · rw [clientState_bind_read]
      split_ifs
      · exact preservesAt_write _ (by simp only [uOffAddr_eq, curAddr_eq] at ha ⊢; omega) t
      · rfl
    · rfl
  have hp_push : ∀ v nb, PreservesAt a (pushUndir ((c, v), nb)) := fun v nb t => by
    unfold pushUndir
    dsimp only
    split_ifs
    · rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_write, clientState_write]
        exact (Function.update_of_ne (by rw [uOffAddr_eq] at ha; rw [curAddr_eq]; omega) _ _).trans
          (Function.update_of_ne (by simp only [uOffAddr_eq, uAdjAddr_eq] at ha ⊢; omega) _ _)
      · rfl
    · rfl
  unfold buildUndirCSRProg
  refine preservesAt_bind ?_ (fun _ => preservesAt_bind ?_ (fun _ =>
    preservesAt_bind ?_ (fun _ => preservesAt_bind ?_ (fun _ =>
      preservesAt_bind ?_ (fun _ => preservesAt_pure a ()))))) s
  · exact fun t => (fillRange_spec (curAddr c 0) 0 c.n t).2 a
      (Or.inl (by simp only [uOffAddr_eq, curAddr_eq] at ha ⊢; omega))
  · exact preservesAt_iterate (body := undirCountStep) (d := c) (m := evCount) (st₀ := 0)
      fun i t => by
        unfold undirCountStep
        exact preservesAt_bind (preservesAt_read a _) (fun x =>
          preservesAt_bind (preservesAt_read a _) (fun y =>
            preservesAt_bind (hp_inc x) (fun _ =>
              preservesAt_bind (hp_inc y) (fun _ => preservesAt_pure a _)))) t
  · exact preservesAt_write 0 (by simp only [uOffAddr_eq] at ha ⊢; omega)
  · exact preservesAt_iterate (body := undirPrefStep) (d := c) (m := c.n) (st₀ := (0, 0))
      fun p t => by
        unfold undirPrefStep
        rw [clientState_bind_read]
        split_ifs <;> try rfl
        · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
          exact (Function.update_of_ne (by simp only [uOffAddr_eq] at ha ⊢; omega) _ _).trans
            (Function.update_of_ne (by simp only [uOffAddr_eq, curAddr_eq] at ha ⊢; omega) _ _)
        · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
          exact (Function.update_of_ne (by simp only [uOffAddr_eq] at ha ⊢; omega) _ _).trans
            (Function.update_of_ne (by simp only [uOffAddr_eq, curAddr_eq] at ha ⊢; omega) _ _)
  · exact preservesAt_iterate (body := undirScatterStep) (d := c) (m := evCount) (st₀ := 0)
      fun i t => by
        unfold undirScatterStep
        refine preservesAt_bind (preservesAt_read a _) (fun x =>
          preservesAt_bind (preservesAt_read a _) (fun y => ?_)) t
        split_ifs
        · exact preservesAt_bind (hp_push x y) (fun _ =>
            preservesAt_bind (hp_push y x) (fun _ => preservesAt_pure a _))
        · exact preservesAt_pure a _

/-- Correctness of `buildUndirCSRProg`: given `evCount ≤ c.evCap` valid loopless arcs in
`(evSrc, evDst)`, builds an undirected CSR satisfying `UndirCSRSpec c evCount`. -/
theorem buildUndirCSRProg_spec {c : Algo1Ctx} {evCount : ℕ} {s : Memory.State}
    (hev : evCount ≤ c.evCap)
    (hvalid : ∀ i < evCount, s.mem (evSrcAddr c i) < c.n ∧ s.mem (evDstAddr c i) < c.n ∧
      s.mem (evSrcAddr c i) ≠ s.mem (evDstAddr c i)) :
    UndirCSRSpec c evCount
      ((Memory.spec 0).clientState s (buildUndirCSRProg (c, evCount))).mem := by
  let src : ℕ → ℕ := fun i => s.mem (evSrcAddr c i)
  let dst : ℕ → ℕ := fun i => s.mem (evDstAddr c i)
  let uDeg : Fin c.n → ℕ → ℕ := fun v k =>
    ((Finset.range k).filter fun i => src i = v.val).card +
      ((Finset.range k).filter fun i => dst i = v.val).card
  have huDeg_le : ∀ v k, k ≤ evCount → uDeg v k ≤ 2 * evCount := fun v k hk => by
    dsimp only [uDeg]
    have h1 : ((Finset.range k).filter fun i => src i = v.val).card ≤ k :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have h2 : ((Finset.range k).filter fun i => dst i = v.val).card ≤ k :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    omega
  have huDeg_sum : ∑ v : Fin c.n, uDeg v evCount = 2 * evCount := by
    simp only [uDeg, Finset.sum_add_distrib]
    rw [sum_card_filter_range src (fun i hi => (hvalid i hi).1),
      sum_card_filter_range dst (fun i hi => (hvalid i hi).2.1)]
    omega
  have huDeg_succ : ∀ (v : Fin c.n) (i : ℕ),
      uDeg v (i + 1) = uDeg v i + (if src i = v.val then 1 else 0) +
        (if dst i = v.val then 1 else 0) := fun v i => by
    simp only [uDeg, Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem] <;> omega
  have hpres_ev : ∀ i < evCount,
      ((Memory.spec 0).clientState s (buildUndirCSRProg (c, evCount))).mem (evSrcAddr c i) =
        src i ∧
      ((Memory.spec 0).clientState s (buildUndirCSRProg (c, evCount))).mem (evDstAddr c i) =
        dst i := fun i hi =>
    ⟨preservesAt_buildUndirCSRProg (by simp only [evSrcAddr_eq, uOffAddr_eq]; omega) s,
      preservesAt_buildUndirCSRProg (by simp only [evDstAddr_eq, uOffAddr_eq]; omega) s⟩
  unfold buildUndirCSRProg
  rw [clientState_bind]
  set s1 := (Memory.spec 0).clientState s (fillRange ((curAddr c 0, 0), c.n))
  have hs1 := fillRange_spec (curAddr c 0) 0 c.n s
  rw [clientState_bind]
  set s2 := (Memory.spec 0).clientState s1 (iterate undirCountStep c evCount 0)
  have hs2_inv := iterate_invariant_of undirCountStep c
    (fun rem (i : ℕ) t => i + rem = evCount ∧
      (∀ k < evCount, t.mem (evSrcAddr c k) = src k ∧ t.mem (evDstAddr c k) = dst k) ∧
      ∀ v : Fin c.n, t.mem (curAddr c v.val) = uDeg v i)
    (fun rem i t ⟨hsum, hev_eq, hcur⟩ => by
      have hi : i < evCount := by omega
      obtain ⟨ha_lt, hb_lt, hab_ne⟩ := hvalid i hi
      change src i < c.n at ha_lt
      change dst i < c.n at hb_lt
      change src i ≠ dst i at hab_ne
      obtain ⟨hsa, hsb⟩ := hev_eq i hi
      let va : Fin c.n := ⟨src i, ha_lt⟩
      let vb : Fin c.n := ⟨dst i, hb_lt⟩
      have hca : t.mem (curAddr c (src i)) = uDeg va i := hcur va
      have hcb : t.mem (curAddr c (dst i)) = uDeg vb i := hcur vb
      have hca_lt : t.mem (curAddr c (src i)) < 2 * c.evCap := by
        rw [hca]
        have h1 := huDeg_succ va i
        have h2 := huDeg_le va (i + 1) (by omega)
        have h1' : uDeg va (i + 1) = uDeg va i + 1 + if dst i = src i then 1 else 0 := by
          simpa only [va, ite_true] using h1
        omega
      have hcb_lt : t.mem (curAddr c (dst i)) < 2 * c.evCap := by
        rw [hcb]
        have h1 := huDeg_succ vb i
        have h2 := huDeg_le vb (i + 1) (by omega)
        have h1' : uDeg vb (i + 1) = uDeg vb i + (if src i = dst i then 1 else 0) + 1 := by
          simpa only [vb, ite_true] using h1
        omega
      unfold undirCountStep
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, hsa, hsb, clientResult_bind, clientState_bind]
      unfold incCur
      dsimp only
      rw [ite_eq_left ha_lt, clientState_bind_read, ite_eq_left hca_lt, clientState_write,
        clientResult_bind, clientState_bind, ite_eq_left hb_lt, clientState_bind_read]
      have hcb_upd : Function.update t.mem (curAddr c (src i))
          (t.mem (curAddr c (src i)) + 1) (curAddr c (dst i)) = t.mem (curAddr c (dst i)) :=
        Function.update_of_ne (by simp only [curAddr_eq]; omega) _ _
      dsimp only
      simp only [hcb_upd]
      rw [ite_eq_left hcb_lt, clientState_write, clientResult_pure, clientState_pure]
      dsimp only
      refine ⟨by omega, fun k hk => ⟨?_, ?_⟩, fun v => ?_⟩
      · rw [Function.update_of_ne (by simp only [evSrcAddr_eq, curAddr_eq]; omega),
          Function.update_of_ne (by simp only [evSrcAddr_eq, curAddr_eq]; omega)]
        exact (hev_eq k hk).1
      · rw [Function.update_of_ne (by simp only [evDstAddr_eq, curAddr_eq]; omega),
          Function.update_of_ne (by simp only [evDstAddr_eq, curAddr_eq]; omega)]
        exact (hev_eq k hk).2
      · rw [huDeg_succ v i]
        by_cases hvb : v.val = dst i
        · have hvne : v.val ≠ src i := by omega
          have hvbeq : v = vb := Fin.ext hvb
          subst hvbeq
          rw [Function.update_self, hcb]
          simp only [vb, hvne.symm, ite_false, ite_true]
        · rw [Function.update_of_ne (by simp only [curAddr_eq]; omega)]
          by_cases hva : v.val = src i
          · have hvaeq : v = va := Fin.ext hva
            subst hvaeq
            rw [Function.update_self, hca]
            simp only [va, Ne.symm hvb, ite_true, ite_false]
          · rw [Function.update_of_ne (by simp only [curAddr_eq]; omega)]
            simp [Ne.symm hva, Ne.symm hvb, hcur v])
    (n := evCount) (a := 0) (s := s1)
    ⟨Nat.zero_add _,
      fun k hk => ⟨hs1.2 _ (Or.inl (by simp only [evSrcAddr_eq, curAddr_eq]; omega)),
        hs1.2 _ (Or.inl (by simp only [evDstAddr_eq, curAddr_eq]; omega))⟩,
      fun v => by
        have := hs1.1 v.val v.isLt
        simpa [s1, curAddr_eq, Nat.add_zero, uDeg] using this⟩
  have hres2 : (Memory.spec 0).clientResult s1 (iterate undirCountStep c evCount 0) = evCount := by
    have := hs2_inv.1; omega
  rw [clientState_bind_write]
  set s3 : Memory.State := ⟨Function.update s2.mem (uOffAddr c 0) 0, s2.frontier⟩
  rw [clientState_bind]
  let pref : ℕ → ℕ := fun u => ∑ v : Fin c.n, if v.val < u then uDeg v evCount else 0
  have hpref0 : pref 0 = 0 := by simp [pref]
  have hpref_succ_fin : ∀ v : Fin c.n, pref (v.val + 1) = pref v.val + uDeg v evCount :=
    fun v => by simpa only [Fin.eta] using sum_fin_lt_succ (fun x => uDeg x evCount) v.isLt
  have hpref_succ : ∀ (u : ℕ) (hu : u < c.n),
      pref (u + 1) = pref u + uDeg ⟨u, hu⟩ evCount :=
    fun u hu => sum_fin_lt_succ (fun v => uDeg v evCount) hu
  have hpref_n : pref c.n = 2 * evCount := by
    have : ∀ v : Fin c.n, (if v.val < c.n then uDeg v evCount else 0) = uDeg v evCount :=
      fun v => ite_eq_left v.isLt
    simp only [pref, this]
    exact huDeg_sum
  have hpref_mono : ∀ u v, u ≤ v → pref u ≤ pref v := fun u v huv =>
    Finset.sum_le_sum fun w _ => by split_ifs <;> omega
  have hpref_le : ∀ u ≤ c.n, pref u ≤ 2 * evCount :=
    fun u hu => (hpref_mono u c.n hu).trans hpref_n.le
  set s4 := (Memory.spec 0).clientState s3 (iterate undirPrefStep c c.n (0, 0))
  have hs4_inv := iterate_invariant_of undirPrefStep c
    (fun rem (p : ℕ × ℕ) t => p.1 + rem = c.n ∧ p.2 = pref p.1 ∧
      (∀ k < evCount, t.mem (evSrcAddr c k) = src k ∧ t.mem (evDstAddr c k) = dst k) ∧
      (∀ u ≤ p.1, t.mem (uOffAddr c u) = pref u) ∧
      (∀ v : Fin c.n, v.val < p.1 → t.mem (curAddr c v.val) = pref v.val) ∧
      (∀ v : Fin c.n, p.1 ≤ v.val → t.mem (curAddr c v.val) = uDeg v evCount))
    (fun rem p t ⟨hsum, hacc, hev_eq, huoff, hcur_lt, hcur_ge⟩ => by
      have hu : p.1 < c.n := by omega
      let fu : Fin c.n := ⟨p.1, hu⟩
      have hdeg : t.mem (curAddr c p.1) = uDeg fu evCount := hcur_ge fu le_rfl
      have hacc_le : p.2 ≤ 2 * c.evCap := by
        rw [hacc]; exact (hpref_le p.1 (by omega)).trans (by omega)
      have hdeg_le : t.mem (curAddr c p.1) ≤ 2 * c.evCap - p.2 := by
        have h1 := hpref_succ p.1 hu
        have h2 := hpref_le (p.1 + 1) (by omega)
        dsimp only [fu] at hdeg
        rw [hdeg, hacc]; omega
      unfold undirPrefStep
      rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hacc_le,
        clientResult_bind_write, clientState_bind_write, ite_eq_left hdeg_le,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      dsimp only
      refine ⟨by omega, ?_, fun k hk => ⟨?_, ?_⟩, fun u hu' => ?_,
        fun v hv => ?_, fun v hv => ?_⟩
      · rw [hacc, hdeg, hpref_succ p.1 hu]
      · rw [Function.update_of_ne (by simp only [evSrcAddr_eq, uOffAddr_eq]; omega),
          Function.update_of_ne (by simp only [evSrcAddr_eq, curAddr_eq]; omega)]
        exact (hev_eq k hk).1
      · rw [Function.update_of_ne (by simp only [evDstAddr_eq, uOffAddr_eq]; omega),
          Function.update_of_ne (by simp only [evDstAddr_eq, curAddr_eq]; omega)]
        exact (hev_eq k hk).2
      · rcases Nat.lt_or_eq_of_le hu' with hlt | rfl
        · rw [Function.update_of_ne (by simp only [uOffAddr_eq]; omega),
            Function.update_of_ne (by simp only [uOffAddr_eq, curAddr_eq]; omega)]
          exact huoff u (by omega)
        · rw [Function.update_self, hacc, hdeg, hpref_succ p.1 hu]
      · rw [Function.update_of_ne (by simp only [uOffAddr_eq, curAddr_eq]; omega)]
        by_cases hvu : v.val = p.1
        · rw [hvu, Function.update_self, hacc]
        · rw [Function.update_of_ne (by simp only [curAddr_eq]; omega)]
          exact hcur_lt v (by omega)
      · rw [Function.update_of_ne (by simp only [uOffAddr_eq, curAddr_eq]; omega),
          Function.update_of_ne (by simp only [curAddr_eq]; omega)]
        exact hcur_ge v (by omega))
    (n := c.n) (a := (0, 0)) (s := s3)
    ⟨Nat.zero_add _, hpref0.symm,
      fun k hk =>
        ⟨(Function.update_of_ne (by simp only [evSrcAddr_eq, uOffAddr_eq]; omega) _ _).trans
            (hs2_inv.2.1 k hk).1,
          (Function.update_of_ne (by simp only [evDstAddr_eq, uOffAddr_eq]; omega) _ _).trans
            (hs2_inv.2.1 k hk).2⟩,
      fun u hu => by
        have hu0 : u = 0 := by omega
        subst hu0; simp [s3, hpref0],
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun v _ => (Function.update_of_ne (by simp only [uOffAddr_eq, curAddr_eq]; omega) _ _).trans
        (by rw [← hres2]; exact hs2_inv.2.2 v)⟩
  have hres4 : ((Memory.spec 0).clientResult s3 (iterate undirPrefStep c c.n (0, 0))).1 = c.n := by
    have := hs4_inv.1; omega
  rw [clientState_bind, clientState_pure]
  have hs5_inv := iterate_invariant_of undirScatterStep c
    (fun rem (i : ℕ) t => i + rem = evCount ∧
      (∀ k < evCount, t.mem (evSrcAddr c k) = src k ∧ t.mem (evDstAddr c k) = dst k) ∧
      (∀ u ≤ c.n, t.mem (uOffAddr c u) = pref u) ∧
      (∀ v : Fin c.n, t.mem (curAddr c v.val) = pref v.val + uDeg v i) ∧
      (∀ v : Fin c.n, ∀ q, pref v.val ≤ q → q < pref v.val + uDeg v i →
        ∃ k < i, (src k = v.val ∧ t.mem (uAdjAddr c q) = dst k) ∨
          (dst k = v.val ∧ t.mem (uAdjAddr c q) = src k)) ∧
      (∀ k < i, ∀ va vb : Fin c.n, src k = va.val → dst k = vb.val →
        (∃ q, pref va.val ≤ q ∧ q < pref va.val + uDeg va i ∧
          t.mem (uAdjAddr c q) = vb.val) ∧
        (∃ q, pref vb.val ≤ q ∧ q < pref vb.val + uDeg vb i ∧
          t.mem (uAdjAddr c q) = va.val)))
    (fun rem i t ⟨hsum, hev_eq, huoff, hcur, hfwd, hbwd⟩ => by
      have hi : i < evCount := by omega
      obtain ⟨ha_lt, hb_lt, hab_ne⟩ := hvalid i hi
      change src i < c.n at ha_lt
      change dst i < c.n at hb_lt
      change src i ≠ dst i at hab_ne
      obtain ⟨hsa, hsb⟩ := hev_eq i hi
      let va : Fin c.n := ⟨src i, ha_lt⟩
      let vb : Fin c.n := ⟨dst i, hb_lt⟩
      have hpa : t.mem (curAddr c (src i)) = pref (src i) + uDeg va i := hcur va
      have hpb : t.mem (curAddr c (dst i)) = pref (dst i) + uDeg vb i := hcur vb
      have hpa_lt : t.mem (curAddr c (src i)) < 2 * c.evCap := by
        rw [hpa]
        have h1 : uDeg va (i + 1) = uDeg va i + 1 + if dst i = src i then 1 else 0 := by
          simpa only [va, ite_true] using huDeg_succ va i
        have h2 : uDeg va (i + 1) ≤ uDeg va evCount := by
          simp only [uDeg]
          exact Nat.add_le_add
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
        have h3 : pref (src i + 1) = pref (src i) + uDeg va evCount := hpref_succ_fin va
        have h4 : pref (src i + 1) ≤ 2 * evCount := hpref_le (src i + 1) (by omega)
        omega
      have hpb_lt : t.mem (curAddr c (dst i)) < 2 * c.evCap := by
        rw [hpb]
        have h1 : uDeg vb (i + 1) = uDeg vb i + (if src i = dst i then 1 else 0) + 1 := by
          simpa only [vb, ite_true] using huDeg_succ vb i
        have h2 : uDeg vb (i + 1) ≤ uDeg vb evCount := by
          simp only [uDeg]
          exact Nat.add_le_add
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
        have h3 : pref (dst i + 1) = pref (dst i) + uDeg vb evCount := hpref_succ_fin vb
        have h4 : pref (dst i + 1) ≤ 2 * evCount := hpref_le (dst i + 1) (by omega)
        omega
      have hpa_ne_pb : pref (src i) + uDeg va i ≠ pref (dst i) + uDeg vb i := by
        intro heq
        rcases Nat.lt_or_gt_of_ne hab_ne with hlt | hlt
        · have h1 := hpref_mono (src i + 1) (dst i) (by omega)
          have h2 : pref (src i + 1) = pref (src i) + uDeg va evCount := hpref_succ_fin va
          have h3 : uDeg va (i + 1) = uDeg va i + 1 + if dst i = src i then 1 else 0 := by
            simpa only [va, ite_true] using huDeg_succ va i
          have h4 : uDeg va (i + 1) ≤ uDeg va evCount := by
            simp only [uDeg]
            exact Nat.add_le_add
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
          omega
        · have h1 := hpref_mono (dst i + 1) (src i) (by omega)
          have h2 : pref (dst i + 1) = pref (dst i) + uDeg vb evCount := hpref_succ_fin vb
          have h3 : uDeg vb (i + 1) = uDeg vb i + (if src i = dst i then 1 else 0) + 1 := by
            simpa only [vb, ite_true] using huDeg_succ vb i
          have h4 : uDeg vb (i + 1) ≤ uDeg vb evCount := by
            simp only [uDeg]
            exact Nat.add_le_add
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
          omega
      have hpb_after :
          Function.update (Function.update t.mem (uAdjAddr c (t.mem (curAddr c (src i)))) (dst i))
            (curAddr c (src i)) (t.mem (curAddr c (src i)) + 1) (curAddr c (dst i)) =
          t.mem (curAddr c (dst i)) := by
        rw [Function.update_of_ne (by simp only [curAddr_eq]; omega),
          Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq] at hpa_lt ⊢; omega)]
      unfold undirScatterStep pushUndir
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, hsa, hsb, ite_eq_left ⟨ha_lt, hb_lt⟩,
        clientResult_bind, clientState_bind]
      dsimp only
      rw [ite_eq_left ha_lt, clientState_bind_read, ite_eq_left hpa_lt,
        clientState_bind_write, clientState_write,
        clientResult_bind, clientState_bind]
      dsimp only
      rw [ite_eq_left hb_lt, clientState_bind_read]
      dsimp only
      simp only [hpb_after]
      rw [ite_eq_left hpb_lt, clientState_bind_write, clientState_write,
        clientResult_pure, clientState_pure]
      dsimp only
      have hbucket_ne : ∀ (v w : Fin c.n) (q : ℕ), v ≠ w →
          pref v.val ≤ q → q < pref v.val + uDeg v (i + 1) →
          uDeg w i < uDeg w evCount → q ≠ pref w.val + uDeg w i := by
        intro v w q hvw hq1 hq2 hwi heq
        rcases Nat.lt_or_gt_of_ne (fun h => hvw (Fin.ext h)) with hlt | hlt
        · have h1 := hpref_mono (v.val + 1) w.val (by omega)
          have h2 := hpref_succ_fin v
          have h3 : uDeg v (i + 1) ≤ uDeg v evCount := by
            simp only [uDeg]
            exact Nat.add_le_add
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
          omega
        · have h1 := hpref_mono (w.val + 1) v.val (by omega)
          have h2 := hpref_succ_fin w
          omega
      have hva_lt_ev : uDeg va i < uDeg va evCount := by
        have h1 : uDeg va (i + 1) = uDeg va i + 1 + if dst i = src i then 1 else 0 := by
          simpa only [va, ite_true] using huDeg_succ va i
        have h2 : uDeg va (i + 1) ≤ uDeg va evCount := by
          simp only [uDeg]
          exact Nat.add_le_add
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
        omega
      have hvb_lt_ev : uDeg vb i < uDeg vb evCount := by
        have h1 : uDeg vb (i + 1) = uDeg vb i + (if src i = dst i then 1 else 0) + 1 := by
          simpa only [vb, ite_true] using huDeg_succ vb i
        have h2 : uDeg vb (i + 1) ≤ uDeg vb evCount := by
          simp only [uDeg]
          exact Nat.add_le_add
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
        omega
      refine ⟨by omega, fun k hk => ⟨?_, ?_⟩, fun u hu => ?_, fun v => ?_,
        fun v q hq1 hq2 => ?_, fun k hk vk1 vk2 hsk hdk => ?_⟩
      · rw [Function.update_of_ne (by simp only [evSrcAddr_eq, curAddr_eq]; omega),
          Function.update_of_ne (by simp only [evSrcAddr_eq, uAdjAddr_eq]; omega),
          Function.update_of_ne (by simp only [evSrcAddr_eq, curAddr_eq]; omega),
          Function.update_of_ne (by simp only [evSrcAddr_eq, uAdjAddr_eq]; omega)]
        exact (hev_eq k hk).1
      · rw [Function.update_of_ne (by simp only [evDstAddr_eq, curAddr_eq]; omega),
          Function.update_of_ne (by simp only [evDstAddr_eq, uAdjAddr_eq]; omega),
          Function.update_of_ne (by simp only [evDstAddr_eq, curAddr_eq]; omega),
          Function.update_of_ne (by simp only [evDstAddr_eq, uAdjAddr_eq]; omega)]
        exact (hev_eq k hk).2
      · rw [Function.update_of_ne (by simp only [uOffAddr_eq, curAddr_eq]; omega),
          Function.update_of_ne (by simp only [uOffAddr_eq, uAdjAddr_eq]; omega),
          Function.update_of_ne (by simp only [uOffAddr_eq, curAddr_eq]; omega),
          Function.update_of_ne (by simp only [uOffAddr_eq, uAdjAddr_eq]; omega)]
        exact huoff u hu
      · rw [huDeg_succ v i]
        by_cases hvb : v.val = dst i
        · have hva_ne : v.val ≠ src i := by omega
          have hvbeq : v = vb := Fin.ext hvb
          subst hvbeq
          rw [Function.update_self, hpb]
          simp only [vb, hva_ne.symm, ite_false, ite_true]; omega
        · rw [Function.update_of_ne (by simp only [curAddr_eq]; omega),
            Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq] at hpb_lt ⊢; omega)]
          by_cases hva : v.val = src i
          · have hvaeq : v = va := Fin.ext hva
            subst hvaeq
            rw [Function.update_self, hpa]
            simp only [va, Ne.symm hvb, ite_true, ite_false]; omega
          · rw [Function.update_of_ne (by simp only [curAddr_eq]; omega),
              Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq] at hpa_lt ⊢; omega)]
            simp [Ne.symm hva, Ne.symm hvb, hcur v]
      · have hq_lt : q < 2 * c.evCap := by
          have h1 : uDeg v (i + 1) ≤ uDeg v evCount := by
            simp only [uDeg]
            exact Nat.add_le_add
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega))))
          have h2 := hpref_succ_fin v
          have h3 := hpref_le (v.val + 1) (by omega)
          omega
        rw [Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq]; omega)]
        by_cases hq_pb : q = t.mem (curAddr c (dst i))
        · rw [hq_pb, Function.update_self]
          have hveq : v = vb := by
            by_contra hne
            exact hbucket_ne v vb q hne hq1 hq2 hvb_lt_ev (hq_pb.trans hpb)
          subst hveq
          exact ⟨i, Nat.lt_succ_self i, Or.inr ⟨rfl, rfl⟩⟩
        · rw [Function.update_of_ne (by simp only [uAdjAddr_eq]; omega),
            Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq]; omega)]
          by_cases hq_pa : q = t.mem (curAddr c (src i))
          · rw [hq_pa, Function.update_self]
            have hveq : v = va := by
              by_contra hne
              exact hbucket_ne v va q hne hq1 hq2 hva_lt_ev (hq_pa.trans hpa)
            subst hveq
            exact ⟨i, Nat.lt_succ_self i, Or.inl ⟨rfl, rfl⟩⟩
          · rw [Function.update_of_ne (by simp only [uAdjAddr_eq]; omega)]
            have hq2' : q < pref v.val + uDeg v i := by
              rw [huDeg_succ v i] at hq2
              by_cases hva : src i = v.val
              · have : v = va := Fin.ext hva.symm
                subst this
                have hne_b : dst i ≠ va.val := hab_ne.symm
                rw [ite_eq_left hva, ite_eq_right hne_b] at hq2
                rw [hpa] at hq_pa
                change q ≠ pref va.val + uDeg va i at hq_pa; omega
              · by_cases hvb : dst i = v.val
                · have : v = vb := Fin.ext hvb.symm
                  subst this
                  rw [ite_eq_right hva, ite_eq_left hvb] at hq2
                  rw [hpb] at hq_pb
                  change q ≠ pref vb.val + uDeg vb i at hq_pb; omega
                · rw [ite_eq_right hva, ite_eq_right hvb] at hq2; omega
            obtain ⟨k, hk, hmem⟩ := hfwd v q hq1 hq2'
            exact ⟨k, Nat.lt_succ_of_lt hk, hmem⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | hkeq
        · obtain ⟨⟨qa, hqa1, hqa2, hqav⟩, ⟨qb, hqb1, hqb2, hqbv⟩⟩ :=
            hbwd k hk_lt vk1 vk2 hsk hdk
          have hupd_old : ∀ (v : Fin c.n) (q : ℕ),
              pref v.val ≤ q → q < pref v.val + uDeg v i →
              Function.update (Function.update (Function.update
                (Function.update t.mem (uAdjAddr c (t.mem (curAddr c (src i)))) (dst i))
                (curAddr c (src i)) (t.mem (curAddr c (src i)) + 1))
                (uAdjAddr c (t.mem (curAddr c (dst i)))) (src i))
                (curAddr c (dst i)) (t.mem (curAddr c (dst i)) + 1) (uAdjAddr c q) =
              t.mem (uAdjAddr c q) := fun v q hq1 hq2 => by
            have hq_lt : q < 2 * c.evCap := by
              have h1 : uDeg v i ≤ uDeg v evCount := by
                simp only [uDeg]
                exact Nat.add_le_add
                  (Finset.card_le_card (Finset.filter_subset_filter _
                    (Finset.range_mono (by omega))))
                  (Finset.card_le_card (Finset.filter_subset_filter _
                    (Finset.range_mono (by omega))))
              have h2 := hpref_succ_fin v
              have h3 := hpref_le (v.val + 1) (by omega)
              omega
            have hne_pa : q ≠ t.mem (curAddr c (src i)) := by
              rw [hpa]
              by_cases hveq : v = va
              · subst hveq; change q < pref (src i) + uDeg va i at hq2; omega
              · exact hbucket_ne v va q hveq hq1 (by rw [huDeg_succ]; omega) hva_lt_ev
            have hne_pb : q ≠ t.mem (curAddr c (dst i)) := by
              rw [hpb]
              by_cases hveq : v = vb
              · subst hveq; change q < pref (dst i) + uDeg vb i at hq2; omega
              · exact hbucket_ne v vb q hveq hq1 (by rw [huDeg_succ]; omega) hvb_lt_ev
            rw [Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq]; omega),
              Function.update_of_ne (by simp only [uAdjAddr_eq]; omega),
              Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq]; omega),
              Function.update_of_ne (by simp only [uAdjAddr_eq]; omega)]
          exact ⟨⟨qa, hqa1, by rw [huDeg_succ]; omega,
              (hupd_old vk1 qa hqa1 hqa2).trans hqav⟩,
            ⟨qb, hqb1, by rw [huDeg_succ]; omega, (hupd_old vk2 qb hqb1 hqb2).trans hqbv⟩⟩
        · rw [hkeq] at hsk hdk
          have h1 : vk1 = va := Fin.ext hsk.symm
          have h2 : vk2 = vb := Fin.ext hdk.symm
          subst h1 h2
          have hpa' : pref va.val + uDeg va i < 2 * c.evCap := hpa ▸ hpa_lt
          have hpb' : pref vb.val + uDeg vb i < 2 * c.evCap := hpb ▸ hpb_lt
          refine ⟨⟨pref va.val + uDeg va i, Nat.le_add_right _ _, ?_, ?_⟩,
            ⟨pref vb.val + uDeg vb i, Nat.le_add_right _ _, ?_, ?_⟩⟩
          · rw [huDeg_succ]; simp only [va, ite_true]; omega
          · rw [Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq]; omega),
              Function.update_of_ne (by
                simp only [uAdjAddr_eq]; rw [hpb]
                intro h; exact hpa_ne_pb (Nat.add_left_cancel h)),
              Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq]; omega),
              ← hpa, Function.update_self]
          · rw [huDeg_succ]; simp only [vb, ite_true]; omega
          · rw [Function.update_of_ne (by simp only [uAdjAddr_eq, curAddr_eq]; omega),
              ← hpb, Function.update_self])
    (n := evCount) (a := 0) (s := s4)
    ⟨Nat.zero_add _, hs4_inv.2.2.1,
      fun u hu => hs4_inv.2.2.2.1 u (by rw [hres4]; exact hu),
      fun v => by simpa [uDeg] using hs4_inv.2.2.2.2.1 v (by rw [hres4]; exact v.isLt),
      fun v q hq1 hq2 => by simp [uDeg] at hq2; omega,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  obtain ⟨hsum, hev_eq, huoff, _, hfwd, hbwd⟩ := hs5_inv
  have hi_eq : (Memory.spec 0).clientResult s4
      (iterate undirScatterStep c evCount 0) = evCount := by
    omega
  refine ⟨?_, ?_, ?_, ?_, fun u w => ?_⟩
  · rw [huoff 0 (Nat.zero_le _), hpref0]
  · intro u hu
    rw [huoff u (by omega), huoff (u + 1) (by omega)]
    exact hpref_mono u (u + 1) (Nat.le_succ u)
  · rw [huoff c.n le_rfl, hpref_n]
  · intro q hq
    have hex_v : ∃ v : Fin c.n, pref v.val ≤ q ∧ q < pref (v.val + 1) := by
      suffices ∀ m ≤ c.n, q < pref m → ∃ v : Fin c.n, v.val < m ∧ pref v.val ≤ q ∧
          q < pref (v.val + 1) by
        obtain ⟨v, _, h1, h2⟩ := this c.n le_rfl (by rwa [hpref_n])
        exact ⟨v, h1, h2⟩
      intro m hm' hqm
      induction m with
      | zero => rw [hpref0] at hqm; omega
      | succ m ih =>
        by_cases hqm' : q < pref m
        · obtain ⟨v, hvm, h1, h2⟩ := ih (by omega) hqm'
          exact ⟨v, by omega, h1, h2⟩
        · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, by dsimp only; omega,
            by dsimp only; exact hqm⟩
    obtain ⟨v, hq1, hq2⟩ := hex_v
    rw [hpref_succ_fin v] at hq2
    obtain ⟨k, hk, hmem⟩ := hfwd v q hq1 (by rwa [hi_eq])
    rw [hi_eq] at hk
    rcases hmem with ⟨_, hval⟩ | ⟨_, hval⟩
    · rw [hval]; exact (hvalid k hk).2.1
    · rw [hval]; exact (hvalid k hk).1
  · rw [huoff u.val (by omega), huoff (u.val + 1) (by omega), hpref_succ_fin u,
      underlyingGraph_adj]
    have hcongr : arcListDigraph c.n
        (fun i => ((Memory.spec 0).clientState s4 (iterate undirScatterStep c evCount 0)).mem
          (evSrcAddr c i))
        (fun i => ((Memory.spec 0).clientState s4 (iterate undirScatterStep c evCount 0)).mem
          (evDstAddr c i)) evCount = arcListDigraph c.n src dst evCount :=
      arcListDigraph_congr (fun i hi => (hev_eq i hi).1) (fun i hi => (hev_eq i hi).2)
    rw [hcongr]
    simp only [arcListDigraph_adj]
    constructor
    · rintro ⟨q, hq1, hq2, hqval⟩
      obtain ⟨k, hk, hmem⟩ := hfwd u q hq1 (by rwa [hi_eq])
      rw [hi_eq] at hk
      rcases hmem with ⟨hsk, hdk⟩ | ⟨hdk, hsk⟩
      · have hne : u ≠ w := fun heq => (hvalid k hk).2.2 (by
          change src k = dst k; rw [hsk, ← hdk, hqval, heq])
        exact ⟨hne, Or.inl ⟨hne, k, hk, hsk, hdk.symm.trans hqval⟩⟩
      · have hne : u ≠ w := fun heq => (hvalid k hk).2.2 (by
          change src k = dst k; rw [← hsk, hdk, hqval, heq])
        exact ⟨hne, Or.inr ⟨hne.symm, k, hk, hsk.symm.trans hqval, hdk⟩⟩
    · rintro ⟨hne, ⟨_, k, hk, hsk, hdk⟩ | ⟨_, k, hk, hsk, hdk⟩⟩
      · obtain ⟨⟨q, hq1, hq2, hqval⟩, _⟩ := hbwd k (by rwa [hi_eq]) u w hsk hdk
        exact ⟨q, hq1, by rwa [← hi_eq], hqval⟩
      · obtain ⟨_, ⟨q, hq1, hq2, hqval⟩⟩ := hbwd k (by rwa [hi_eq]) w u hsk hdk
        exact ⟨q, hq1, by rwa [← hi_eq], hqval⟩

end BuildUndirCSR


end Papers.arxiv_2207_04321
