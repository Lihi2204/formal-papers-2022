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
# Cut-Avoiding Reachability DFS and Crossing-Arc Scanner on the Word-RAM

This module provides two linear-time subroutines used inside each augmentation round of
Algorithm 1 (Theorem 2.4 / Lemma 2.5):

1. `compAvoidProg`: given an undirected CSR `(uOff, uAdj)` of `U` and a cut vertex `cut`, runs an
   explicit-stack DFS in `U \ {cut}` from anchor `r = if cut = 0 then 1 else 0` in
   `O(n + evCount)` time and writes `comp[v] ∈ {0, 1}` characterizing reachability from `r` in
   `U.induce ({cut}ᶜ)`.
2. `scanCrossArcProg`: read-only `O(n + m)` scan over the input CSR `(inOff, inArc)` locating an
   arc `(u, w)` with `u ≠ w`, `u ≠ cut`, `w ≠ cut`, and `comp[u] ≠ comp[w]`.

## Main definitions

- `compAvoidProg`: `O(n + evCount)` cut-avoiding reachability DFS.
- `scanCrossArcProg`: `O(n + m)` read-only crossing-arc scanner.

## Main results

- `compAvoidProg_realizes`, `memoryCost_compAvoidProg_le`, `validHistory_compAvoidProg`,
  `preservesAt_compAvoidProg`, `compAvoidProg_spec`.
- `scanCrossArcProg_realizes`, `memoryCost_scanCrossArcProg_le`, `validHistory_scanCrossArcProg`,
  `clientState_scanCrossArcProg`, `scanCrossArcProg_spec`.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.EdmondsKarp
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### 1. Cut-Avoiding Reachability DFS (`compAvoidProg`) -/

section CompAvoid

/-- Helper: push vertex `w` onto `stk` at index `top` when `top < c.n`. -/
private def pushCompStk (d : (Algo1Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, top), w) := d
  if top < c.n then
    Memory.write (stkAddr c top) w
    pure (top + 1)
  else pure top

/-- One step of the iterative cut-avoiding DFS in `U \ {cut}`. -/
private def compAvoidStep (d : (Algo1Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, cut), top) := d
  let _ ← Memory.read 0
  if 0 < top ∧ top ≤ c.n then
    let u ← Memory.read (stkAddr c (top - 1))
    if u < c.n then
      let ptr ← Memory.read (ptrAddr c u)
      let hi ← Memory.read (uOffAddr c (u + 1))
      if ptr < hi ∧ ptr < 2 * c.evCap then
        Memory.write (ptrAddr c u) (ptr + 1)
        let w ← Memory.read (uAdjAddr c ptr)
        if w < c.n ∧ w ≠ cut then
          let cw ← Memory.read (compAddr c w)
          if cw = 0 then
            Memory.write (compAddr c w) 1
            pushCompStk ((c, top), w)
          else pure top
        else pure top
      else pure (top - 1)
    else pure top
  else pure top

/-- `O(n + evCount)` cut-avoiding DFS on `(uOff, uAdj)` (`d = ((c, evCount), cut)`). -/
def compAvoidProg (d : (Algo1Ctx × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((c, evCount), cut) := d
  fillRange ((compAddr c 0, 0), c.n)
  copyRange ((uOffAddr c 0, ptrAddr c 0), c.n)
  if 2 ≤ c.n then
    let r := if cut = 0 then 1 else 0
    Memory.write (compAddr c r) 1
    Memory.write (stkAddr c 0) r
    let _ ← iterate compAvoidStep (c, cut) (c.n + 2 * evCount) 1
    pure ()
  else pure ()

private theorem pushCompStk_realizes :
    Realizes .exact pushCompStk (WordEncoding.encode (α := (Algo1Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1.1 ∧ d.1.2 ≤ d.1.1.n) (fun _ _ => 0) := by
  unfold pushCompStk
  realize
  all_goals
    rcases d with ⟨⟨c, top⟩, v⟩
    obtain ⟨⟨_, _, hw⟩, htop⟩ := h
    apply hw.of_le
    dsimp only at *
    rw [algo1Scratch_eq] at *
    omega

private theorem compAvoidStep_realizes :
    Realizes .exact compAvoidStep (WordEncoding.encode (α := (Algo1Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Algo1Fits w d.1.1 ∧ d.2 ≤ d.1.1.n) (fun _ _ => 0) := by
  unfold compAvoidStep
  realize [pushCompStk_realizes]
  all_goals
    rcases d with ⟨⟨c, cut⟩, top⟩
    dsimp only at *
    obtain ⟨hfit, htop⟩ := h
    try exact hfit
    try exact htop
    try omega
  all_goals
    apply hfit.2.2.of_le
    rw [algo1Scratch_eq] at *
    omega

/-- Compilation of `compAvoidProg` to `Basis.exact`. -/
theorem compAvoidProg_realizes :
    Realizes .exact compAvoidProg (WordEncoding.encode (α := (Algo1Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Algo1Fits w d.1.1 ∧ d.1.2 ≤ d.1.1.evCap) (fun _ _ => 0) := by
  unfold compAvoidProg
  realize [fillRange_realizes, copyRange_realizes, compAvoidStep_realizes]
  all_goals
    rcases d with ⟨⟨c, evCount⟩, cut⟩
    dsimp only at *
    try exact h.1.2.2.of_le (by
      have := h.2
      rw [algo1Scratch_eq] at *
      omega)
  · refine iterationSafe_of_stepInv _ _ w _ (fun _ (top : ℕ) _ => top ≤ c.n) ?_ (by omega)
    intro _ top _ htop
    dsimp only
    refine ⟨⟨h.1, htop⟩, ?_⟩
    unfold compAvoidStep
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
            · rw [clientResult_bind_write]
              unfold pushCompStk
              dsimp only
              split_ifs <;> simp only [client_simps, clientResult_bind_write] <;> omega
            · rw [clientResult_pure]; omega
          · rw [clientResult_pure]; omega
        · rw [clientResult_pure]; omega
      · rw [clientResult_pure]; omega
    · rw [clientResult_pure]; omega

/-- Memory-cost bound for `compAvoidProg`: `O(n + evCount)`. -/
theorem memoryCost_compAvoidProg_le (c : Algo1Ctx) (evCount cut : ℕ) (s : Memory.State) :
    memoryCost (compAvoidProg ((c, evCount), cut)) s ≤ 12 * c.n + 18 * evCount + 2 := by
  have hpsh : ∀ (top v : ℕ) t,
      memoryCost (pushCompStk ((c, top), v)) t ≤ 1 := fun top v t => by
    unfold pushCompStk
    exact memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => by simp) (by simp)
  have hstep : ∀ (top : ℕ) t,
      memoryCost (compAvoidStep ((c, cut), top)) t ≤ 9 := fun top t => by
    unfold compAvoidStep
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le ?_ (by simp)
    refine memoryCost_write_bind_le fun _ _ => memoryCost_read_bind_le fun v _ =>
      memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    exact (memoryCost_write_bind_le (k := 1) fun _ t' => hpsh top v t').trans (by omega)
  unfold compAvoidProg
  refine (memoryCost_bind_le (k₂ := 11 * c.n + 18 * evCount + 2)
    (memoryCost_fillRange_le _ _ _ _) fun _ t1 => ?_).trans (by omega)
  refine (memoryCost_bind_le (k₂ := 9 * c.n + 18 * evCount + 2)
    (memoryCost_copyRange_le _ _ _ _) fun _ t2 => ?_).trans (by omega)
  refine memoryCost_ite_le ?_ (by simp)
  refine (memoryCost_write_bind_le (k := 9 * c.n + 18 * evCount + 1) fun _ t3 => ?_).trans
    (by omega)
  refine (memoryCost_write_bind_le (k := 9 * c.n + 18 * evCount) fun _ t4 => ?_).trans (by omega)
  exact (memoryCost_bind_le (k₂ := 0)
    (memoryCost_iterate_le_of compAvoidStep 9 (c, cut) hstep (c.n + 2 * evCount) 1 t4)
    fun _ t5 => (memoryCost_pure () t5).le).trans (by omega)

/-- Admissibility of `compAvoidProg`. -/
theorem validHistory_compAvoidProg {w : ℕ} {c : Algo1Ctx} {evCount cut : ℕ} {s : Memory.State}
    (hfit : Algo1Fits w c)
    (hwf : Memory.WellFormed w s) (hfr : algo1End c ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (compAvoidProg ((c, evCount), cut))) := by
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  have hvh_psh : ∀ (top v : ℕ) {t : Memory.State}, Fits w v → Inv t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (pushCompStk ((c, top), v))) := by
    intro top v t hv ht
    unfold pushCompStk
    refine validHistory_ite (fun htop => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_write_bind
      (by have := ht.2; simp only [stkAddr_eq, algo1End_eq] at this ⊢; omega)
      hv (validHistory_pure _ _ _)
  unfold compAvoidProg
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩
    (validHistory_fillRange hwf
      (by simp only [compAddr_eq, algo1End_eq] at hfr ⊢; omega)
      (hfit.2.2.of_le (Nat.zero_le _))) fun hinv1 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv1
    (validHistory_copyRange hinv1.1
      (by have h1 := hinv1.2; simp only [uOffAddr_eq, algo1End_eq] at h1 ⊢; omega)
      (by have h1 := hinv1.2; simp only [ptrAddr_eq, algo1End_eq] at h1 ⊢; omega))
    fun hinv2 => ?_
  refine validHistory_ite (fun hn2 => ?_) (fun _ => validHistory_pure _ _ _)
  have hr_lt : (if cut = 0 then 1 else 0) < c.n := by split_ifs <;> omega
  have hr_fit : Fits w (if cut = 0 then 1 else 0) :=
    hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)
  have h1_fit : Fits w 1 := hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)
  refine validHistory_bind_inv_step (Inv := Inv) hinv2
    (validHistory_write
      (by have h1 := hinv2.2; simp only [compAddr_eq, algo1End_eq] at h1 ⊢; omega)
      h1_fit) fun hinv3 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv3
    (validHistory_write
      (by have h1 := hinv3.2; simp only [stkAddr_eq, algo1End_eq] at h1 ⊢; omega)
      hr_fit) fun hinv4 => ?_
  refine validHistory_bind_inv_step (Inv := Inv) hinv4
    (validHistory_iterate_inv Inv compAvoidStep (c, cut)
      (fun top t ht => ?_) (c.n + 2 * evCount) 1 hinv4) fun _ => validHistory_pure _ _ _
  unfold compAvoidStep
  refine validHistory_read_bind
    (by have h1 := ht.2; simp only [algo1End_eq] at h1 ⊢; omega) ?_
  refine validHistory_ite (fun htop => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht.2; simp only [stkAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
  refine validHistory_ite (fun hu => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht.2; simp only [ptrAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
  refine validHistory_read_bind
    (by have h1 := ht.2; simp only [uOffAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
  refine validHistory_ite (fun hptr => ?_) (fun _ => validHistory_pure _ _ _)
  have hp1_fit : Fits w (t.mem (ptrAddr c (t.mem (stkAddr c (top - 1)))) + 1) :=
    hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)
  refine validHistory_bind_inv_step (Inv := Inv) ht
    (validHistory_write
      (by have h1 := ht.2; simp only [ptrAddr_eq, algo1End_eq] at h1 ⊢; omega)
      hp1_fit) fun ht1 => ?_
  refine validHistory_read_bind
    (by have h1 := ht1.2; simp only [uAdjAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
  refine validHistory_ite (fun hw => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht1.2; simp only [compAddr_eq, algo1End_eq] at h1 ⊢; omega) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv_step (Inv := Inv) ht1
    (validHistory_write
      (by have h1 := ht1.2; simp only [compAddr_eq, algo1End_eq] at h1 ⊢; omega)
      h1_fit) fun ht2 => ?_
  exact hvh_psh top _ (hfit.2.2.of_le (by simp only [algo1Scratch_eq]; omega)) ht2

/-- `compAvoidProg` preserves every address below `discAddr c 0` (including input CSR, `evSrc`,
`evDst`, `revOff`, `revArc`, `uOff`, `uAdj`). -/
theorem preservesAt_compAvoidProg {a : ℕ} {c : Algo1Ctx} {evCount cut : ℕ}
    (ha : a < discAddr c 0) : PreservesAt a (compAvoidProg ((c, evCount), cut)) := fun s => by
  have hp_psh : ∀ top v, PreservesAt a (pushCompStk ((c, top), v)) := fun top v t => by
    unfold pushCompStk
    dsimp only
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
      exact Function.update_of_ne (by simp only [discAddr_eq, stkAddr_eq] at ha ⊢; omega) _ _
    · rfl
  unfold compAvoidProg
  refine preservesAt_bind
    (fun t => (fillRange_spec (compAddr c 0) 0 c.n t).2 a
      (Or.inl (by simp only [discAddr_eq, compAddr_eq] at ha ⊢; omega)))
    (fun _ => preservesAt_bind
      (preservesAt_copyRange (Or.inl (by simp only [discAddr_eq, ptrAddr_eq] at ha ⊢; omega)))
      (fun _ => ?_)) s
  by_cases hn : 2 ≤ c.n
  · rw [ite_eq_left hn]
    refine preservesAt_bind
      (preservesAt_write 1 (by simp only [discAddr_eq, compAddr_eq] at ha ⊢; omega))
      (fun _ => preservesAt_bind
        (preservesAt_write _ (by simp only [discAddr_eq, stkAddr_eq] at ha ⊢; omega))
        (fun _ => preservesAt_bind ?_ (fun _ => preservesAt_pure a ())))
    exact preservesAt_iterate (body := compAvoidStep) (d := (c, cut))
      (m := c.n + 2 * evCount) (st₀ := 1) fun top t => by
        unfold compAvoidStep
        refine preservesAt_bind (preservesAt_read a _) (fun _ => ?_) t
        split_ifs
        · refine preservesAt_bind (preservesAt_read a _) (fun _ => ?_)
          split_ifs
          · refine preservesAt_bind (preservesAt_read a _) (fun _ =>
              preservesAt_bind (preservesAt_read a _) (fun _ => ?_))
            split_ifs
            · refine preservesAt_bind
                (preservesAt_write _ (by simp only [discAddr_eq, ptrAddr_eq] at ha ⊢; omega))
                (fun _ => preservesAt_bind (preservesAt_read a _) (fun v => ?_))
              split_ifs
              · refine preservesAt_bind (preservesAt_read a _) (fun _ => ?_)
                split_ifs
                · exact preservesAt_bind
                    (preservesAt_write 1 (by simp only [discAddr_eq, compAddr_eq] at ha ⊢; omega))
                    (fun _ => hp_psh top v)
                · exact preservesAt_pure a _
              · exact preservesAt_pure a _
            · exact preservesAt_pure a _
          · exact preservesAt_pure a _
        · exact preservesAt_pure a _
  · rw [ite_eq_right hn]
    exact preservesAt_pure a _

/-- Correctness of `compAvoidProg`: given `UndirCSRSpec c evCount s.mem`, `2 ≤ c.n`, `cut < c.n`,
and `evCount ≤ c.evCap`, computes `comp[v] ∈ {0, 1}` characterizing reachability from anchor
`r = if cut = 0 then 1 else 0` in `U.induce ({cut}ᶜ)`. -/
theorem compAvoidProg_spec {c : Algo1Ctx} {evCount cut : ℕ} {s : Memory.State}
    (hn : 2 ≤ c.n) (hev : evCount ≤ c.evCap) (hcut : cut < c.n)
    (hucsr : UndirCSRSpec c evCount s.mem) :
    let sf := (Memory.spec 0).clientState s (compAvoidProg ((c, evCount), cut))
    let U := underlyingGraph (arcListDigraph c.n
      (fun i => s.mem (evSrcAddr c i)) (fun i => s.mem (evDstAddr c i)) evCount)
    let r : Fin c.n := ⟨if cut = 0 then 1 else 0, by split_ifs <;> omega⟩
    let hr : r ≠ ⟨cut, hcut⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only [r] at hv; split_ifs at hv <;> omega
    (∀ v : Fin c.n, sf.mem (compAddr c v.val) = 0 ∨ sf.mem (compAddr c v.val) = 1) ∧
    (∀ v : Fin c.n, (hv : v ≠ ⟨cut, hcut⟩) →
      (sf.mem (compAddr c v.val) = 1 ↔
        (U.induce ({⟨cut, hcut⟩}ᶜ : Set (Fin c.n))).Reachable ⟨r, hr⟩ ⟨v, hv⟩)) := by
  obtain ⟨hu0, humono, hun, hult, huadj⟩ := hucsr
  let U := underlyingGraph (arcListDigraph c.n
    (fun i => s.mem (evSrcAddr c i)) (fun i => s.mem (evDstAddr c i)) evCount)
  let r : Fin c.n := ⟨if cut = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hr : r ≠ ⟨cut, hcut⟩ := fun h => by
    have hv := congrArg Fin.val h; dsimp only [r] at hv; split_ifs at hv <;> omega
  have hr_ne_cut : r.val ≠ cut := fun h => hr (Fin.ext h)
  have hu_le : ∀ u ≤ c.n, s.mem (uOffAddr c u) ≤ 2 * evCount := fun u hu => by
    suffices ∀ a b, a ≤ b → b ≤ c.n → s.mem (uOffAddr c a) ≤ s.mem (uOffAddr c b) by
      exact Nat.le_trans (this u c.n hu le_rfl) (Nat.le_of_eq hun)
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact Nat.le_trans (ih (by omega))
        (by simpa only [Nat.add_assoc] using humono (a + d) (by omega))
  have hsum_deg : ∑ u : Fin c.n, (s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val)) =
      2 * evCount := by
    suffices ∀ k ≤ c.n,
        (∑ u : Fin c.n, if u.val < k then
            s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val)
          else 0) = s.mem (uOffAddr c k) by
      have h := this c.n le_rfl
      have h' : ∀ u : Fin c.n,
          (if u.val < c.n then s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val) else 0) =
          s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val) := fun u => ite_eq_left u.isLt
      simp only [h'] at h
      exact h.trans hun
    intro k hk
    induction k with
    | zero => simpa using hu0.symm
    | succ k ih =>
      rw [sum_fin_lt_succ (fun u => s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val))
        (by omega), ih (by omega)]
      dsimp only
      have := humono k (by omega)
      omega
  let visCount : Memory.State → ℕ := fun t =>
    (Finset.univ.filter fun v : Fin c.n => t.mem (compAddr c v.val) ≠ 0).card
  let scanned : Memory.State → ℕ := fun t =>
    ∑ u : Fin c.n, (t.mem (ptrAddr c u.val) - s.mem (uOffAddr c u.val))
  have hvis_le : ∀ t, visCount t ≤ c.n := fun t =>
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  let R_av : Fin c.n → Fin c.n → Prop := fun u w =>
    u.val ≠ cut ∧ w.val ≠ cut ∧ U.Adj u w
  have hR_reach_iff : ∀ v : Fin c.n, (hv : v ≠ ⟨cut, hcut⟩) →
      (Relation.ReflTransGen R_av r v ↔
        (U.induce ({⟨cut, hcut⟩}ᶜ : Set (Fin c.n))).Reachable ⟨r, hr⟩ ⟨v, hv⟩) := fun v _ => by
    constructor
    · intro h
      induction h with
      | refl => exact .refl _
      | @tail a b _ hbc ih =>
        dsimp only [R_av] at hbc
        have ha : a ≠ ⟨cut, hcut⟩ := fun h => hbc.1 (congrArg Fin.val h)
        exact (ih ha).trans (SimpleGraph.Adj.reachable hbc.2.2)
    · rintro ⟨p⟩
      suffices ∀ {x y : ({⟨cut, hcut⟩}ᶜ : Set (Fin c.n))},
          (U.induce ({⟨cut, hcut⟩}ᶜ : Set (Fin c.n))).Walk x y →
          Relation.ReflTransGen R_av x.1 y.1 from this p
      intro x y q
      induction q with
      | nil => exact .refl
      | @cons x y z hxy _ ih =>
        have hx : x.1.val ≠ cut := fun h => x.2 (Fin.ext h)
        have hy : y.1.val ≠ cut := fun h => y.2 (Fin.ext h)
        exact Relation.ReflTransGen.head (show R_av x.1 y.1 from ⟨hx, hy, hxy⟩) ih
  unfold compAvoidProg
  rw [clientState_bind]
  set s1 := (Memory.spec 0).clientState s (fillRange ((compAddr c 0, 0), c.n))
  have hs1 := fillRange_spec (compAddr c 0) 0 c.n s
  rw [clientState_bind]
  set s2 := (Memory.spec 0).clientState s1 (copyRange ((uOffAddr c 0, ptrAddr c 0), c.n))
  have hs2 := copyRange_spec (src := uOffAddr c 0) (dst := ptrAddr c 0) (len := c.n)
    (Or.inl (by simp only [uOffAddr_eq, ptrAddr_eq]; omega)) s1
  rw [ite_eq_left hn, clientState_bind_write, clientState_bind_write, clientState_bind,
    clientState_pure]
  set s3 : Memory.State :=
    { mem := Function.update (Function.update s2.mem (compAddr c r.val) 1) (stkAddr c 0) r.val,
      frontier := s2.frontier }
  have huoff_s2 : ∀ u ≤ c.n, s2.mem (uOffAddr c u) = s.mem (uOffAddr c u) := fun u hu => by
    rw [hs2.2 _ (Or.inl (by simp only [uOffAddr_eq, ptrAddr_eq]; omega)),
      hs1.2 _ (Or.inl (by simp only [uOffAddr_eq, compAddr_eq]; omega))]
  have huadj_s2 : ∀ p < 2 * evCount,
      s2.mem (uAdjAddr c p) = s.mem (uAdjAddr c p) := fun p _ => by
    rw [hs2.2 _ (Or.inl (by simp only [uAdjAddr_eq, ptrAddr_eq]; omega)),
      hs1.2 _ (Or.inl (by simp only [uAdjAddr_eq, compAddr_eq]; omega))]
  have hs3_comp : ∀ v : Fin c.n, s3.mem (compAddr c v.val) = if v.val = r.val then 1 else 0 := by
    intro v
    dsimp only [s3]
    rw [Function.update_of_ne (by simp only [stkAddr_eq, compAddr_eq]; omega)]
    by_cases hv : v.val = r.val
    · rw [hv, Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne (by simp only [compAddr_eq]; omega), ite_eq_right hv]
      rw [hs2.2 _ (Or.inr (by simp only [ptrAddr_eq, compAddr_eq]; omega))]
      exact hs1.1 v.val v.isLt
  have hs3_ptr : ∀ u : Fin c.n, s3.mem (ptrAddr c u.val) = s.mem (uOffAddr c u.val) := by
    intro u
    dsimp only [s3]
    rw [Function.update_of_ne (by simp only [stkAddr_eq, ptrAddr_eq]; omega),
      Function.update_of_ne (by simp only [compAddr_eq, ptrAddr_eq]; omega)]
    have h1 := hs2.1 u.val u.isLt
    rw [show ptrAddr c 0 + u.val = ptrAddr c u.val from by simp only [ptrAddr_eq]; omega,
      show uOffAddr c 0 + u.val = uOffAddr c u.val from by simp only [uOffAddr_eq]; omega] at h1
    exact h1.trans (hs1.2 (uOffAddr c u.val) (Or.inl (by rw [uOffAddr_eq, compAddr_eq]; omega)))
  have hs3_vis : visCount s3 = 1 := by
    dsimp only [visCount]
    have hfilt : (Finset.univ.filter fun v : Fin c.n => s3.mem (compAddr c v.val) ≠ 0) = {r} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hs3_comp v]
      constructor
      · intro h; by_contra hne
        have : v.val ≠ r.val := fun heq => hne (Fin.ext heq)
        simp [this] at h
      · rintro rfl; simp
    rw [hfilt, Finset.card_singleton]
  have hs3_scan : scanned s3 = 0 := by
    dsimp only [scanned]
    apply Finset.sum_eq_zero
    intro u _; rw [hs3_ptr u]; omega
  let I : ℕ → ℕ → Memory.State → Prop := fun rem top t =>
    top ≤ visCount t ∧
    (∀ u ≤ c.n, t.mem (uOffAddr c u) = s.mem (uOffAddr c u)) ∧
    (∀ p < 2 * evCount, t.mem (uAdjAddr c p) = s.mem (uAdjAddr c p)) ∧
    (∀ u : Fin c.n, s.mem (uOffAddr c u.val) ≤ t.mem (ptrAddr c u.val) ∧
      t.mem (ptrAddr c u.val) ≤ s.mem (uOffAddr c (u.val + 1))) ∧
    (∀ v : Fin c.n, t.mem (compAddr c v.val) = 0 ∨ t.mem (compAddr c v.val) = 1) ∧
    t.mem (compAddr c r.val) = 1 ∧
    t.mem (compAddr c cut) = 0 ∧
    (∀ i < top, t.mem (stkAddr c i) < c.n ∧ t.mem (stkAddr c i) ≠ cut ∧
      t.mem (compAddr c (t.mem (stkAddr c i))) = 1) ∧
    (∀ v : Fin c.n, t.mem (compAddr c v.val) = 1 → Relation.ReflTransGen R_av r v) ∧
    (∀ u : Fin c.n, ∀ q, s.mem (uOffAddr c u.val) ≤ q → q < t.mem (ptrAddr c u.val) →
      s.mem (uAdjAddr c q) ≠ cut → t.mem (compAddr c (s.mem (uAdjAddr c q))) = 1) ∧
    (∀ u : Fin c.n, t.mem (compAddr c u.val) = 1 →
      (∀ i < top, t.mem (stkAddr c i) ≠ u.val) →
      t.mem (ptrAddr c u.val) = s.mem (uOffAddr c (u.val + 1))) ∧
    (top = 0 ∨ top + (c.n - visCount t) + (2 * evCount - scanned t) ≤ rem)
  have hscan_le : ∀ t,
      (∀ u : Fin c.n, s.mem (uOffAddr c u.val) ≤ t.mem (ptrAddr c u.val) ∧
        t.mem (ptrAddr c u.val) ≤ s.mem (uOffAddr c (u.val + 1))) →
      scanned t ≤ 2 * evCount := fun t hptr => by
    dsimp only [scanned]
    calc
      ∑ u : Fin c.n, (t.mem (ptrAddr c u.val) - s.mem (uOffAddr c u.val)) ≤
          ∑ u : Fin c.n, (s.mem (uOffAddr c (u.val + 1)) - s.mem (uOffAddr c u.val)) :=
        Finset.sum_le_sum fun u _ => Nat.sub_le_sub_right (hptr u).2 _
      _ = 2 * evCount := hsum_deg
  have hinv := iterate_invariant_of compAvoidStep (c, cut) I
    (fun rem top t ⟨htop_vis, huoff_eq, huadj_eq, hptr, hcomp01, hcompr, hcompcut, hstk,
        hreach, hscan, hblk, hpot⟩ => by
      have hvc_le := hvis_le t
      have htop_le : top ≤ c.n := le_trans htop_vis hvc_le
      unfold compAvoidStep
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases htop0 : 0 < top
      · rw [ite_eq_left ⟨htop0, htop_le⟩, clientResult_bind_read, clientState_bind_read]
        obtain ⟨hu_lt, hu_ncut, hu_comp⟩ := hstk (top - 1) (by omega)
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
              intro x
              rw [hm' x]
              by_cases hxu : x = u
              · subst hxu; have := (hptr u).1
                simp only [ite_true, Function.update_self, ptr_u]; omega
              · simp [hxu]
            simp_rw [h1]
            exact sum_fin_update_succ _ u
          have hsc_lt : scanned t < 2 * evCount := by
            have h1 := hscan_le t hptr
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
          by_cases hw_ncut : s.mem (uAdjAddr c ptr_u) ≠ cut
          · rw [ite_eq_left ⟨hw_lt, hw_ncut⟩, clientResult_bind_read, clientState_bind_read]
            have hcomp_upd : Function.update t.mem (ptrAddr c (t.mem (stkAddr c (top - 1))))
                (ptr_u + 1) (compAddr c (s.mem (uAdjAddr c ptr_u))) =
                t.mem (compAddr c (s.mem (uAdjAddr c ptr_u))) :=
              Function.update_of_ne (by simp only [compAddr_eq, ptrAddr_eq]; omega) _ _
            dsimp only
            simp only [hcomp_upd]
            by_cases hcw0 : t.mem (compAddr c w.val) = 0
            · rw [ite_eq_left hcw0, clientResult_bind_write, clientState_bind_write]
              have hvis_lt : visCount t < c.n := by
                have hnot : w ∉ Finset.univ.filter fun v : Fin c.n =>
                    t.mem (compAddr c v.val) ≠ 0 := by simp [hcw0]
                have hlt : (Finset.univ.filter fun v : Fin c.n =>
                    t.mem (compAddr c v.val) ≠ 0).card < (Finset.univ : Finset (Fin c.n)).card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.filter_subset _ _, fun heq => hnot (heq.symm ▸ Finset.mem_univ w)⟩)
                simpa [visCount, Fintype.card_fin] using hlt
              have htop_lt_n : top < c.n := lt_of_le_of_lt htop_vis hvis_lt
              unfold pushCompStk
              dsimp only
              rw [ite_eq_left htop_lt_n, clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              set m' := Function.update
                (Function.update
                  (Function.update t.mem (ptrAddr c u.val) (ptr_u + 1))
                  (compAddr c w.val) 1)
                (stkAddr c top) w.val
              have hm'_comp : ∀ v : Fin c.n, m' (compAddr c v.val) =
                  if v = w then 1 else t.mem (compAddr c v.val) := fun v => by
                dsimp only [m']
                rw [Function.update_of_ne (by simp only [stkAddr_eq, compAddr_eq]; omega)]
                by_cases hvw : v = w
                · subst hvw; simp only [Function.update_self, ite_true]
                · have hne : v.val ≠ w.val := fun h => hvw (Fin.ext h)
                  rw [Function.update_of_ne (by simp only [compAddr_eq]; omega),
                    Function.update_of_ne (by simp only [ptrAddr_eq, compAddr_eq]; omega),
                    ite_eq_right hvw]
              have hm'_ptr : ∀ x : Fin c.n, m' (ptrAddr c x.val) =
                  if x = u then ptr_u + 1 else t.mem (ptrAddr c x.val) := fun x => by
                dsimp only [m']
                rw [Function.update_of_ne (by simp only [stkAddr_eq, ptrAddr_eq]; omega),
                  Function.update_of_ne (by simp only [compAddr_eq, ptrAddr_eq]; omega)]
                by_cases hxu : x = u
                · subst hxu; simp only [Function.update_self, ite_true]
                · have hne : x.val ≠ u.val := fun h => hxu (Fin.ext h)
                  rw [Function.update_of_ne (by simp only [ptrAddr_eq]; omega), ite_eq_right hxu]
              have hvis_inc : visCount ⟨m', t.frontier⟩ = visCount t + 1 := by
                dsimp only [visCount]
                have h1 : ∀ v : Fin c.n, m' (compAddr c v.val) =
                    Function.update (fun y : Fin c.n => t.mem (compAddr c y.val)) w 1 v := by
                  intro v; rw [hm'_comp v]
                  by_cases hvw : v = w
                  · subst hvw; simp
                  · simp [hvw]
                simp_rw [h1]
                exact card_filter_ne_zero_update _ w hcw0 (by omega)
              have hsc_inc : scanned ⟨m', t.frontier⟩ = scanned t + 1 := hscanned_inc m' hm'_ptr
              dsimp only [I]
              refine ⟨by omega,
                fun x hx => by
                  dsimp only [m']
                  rw [Function.update_of_ne (by simp only [stkAddr_eq, uOffAddr_eq]; omega),
                    Function.update_of_ne (by simp only [compAddr_eq, uOffAddr_eq]; omega),
                    Function.update_of_ne (by simp only [ptrAddr_eq, uOffAddr_eq]; omega)]
                  exact huoff_eq x hx,
                fun q hq => by
                  dsimp only [m']
                  rw [Function.update_of_ne (by simp only [stkAddr_eq, uAdjAddr_eq]; omega),
                    Function.update_of_ne (by simp only [compAddr_eq, uAdjAddr_eq]; omega),
                    Function.update_of_ne (by simp only [ptrAddr_eq, uAdjAddr_eq]; omega)]
                  exact huadj_eq q hq,
                fun x => by
                  rw [hm'_ptr x]
                  split_ifs with hxu
                  · subst hxu; have := (hptr u).1; omega
                  · exact hptr x,
                fun v => by
                  rw [hm'_comp v]
                  split_ifs
                  · exact Or.inr rfl
                  · exact hcomp01 v,
                by
                  rw [hm'_comp r]
                  split_ifs
                  · rfl
                  · exact hcompr,
                by
                  have hcut_ne : (⟨cut, hcut⟩ : Fin c.n) ≠ w :=
                    fun h => hw_ncut (congrArg Fin.val h).symm
                  have := hm'_comp ⟨cut, hcut⟩
                  rw [ite_eq_right hcut_ne] at this
                  exact this.trans hcompcut,
                fun i hi => by
                  by_cases hit : i = top
                  · rw [hit]
                    have hst : m' (stkAddr c top) = w.val := Function.update_self _ _ _
                    rw [hst]
                    exact ⟨hw_lt, hw_ncut, (hm'_comp w).trans (ite_eq_left rfl)⟩
                  · have hst : m' (stkAddr c i) = t.mem (stkAddr c i) := by
                      dsimp only [m']
                      rw [Function.update_of_ne (by simp only [stkAddr_eq]; omega),
                        Function.update_of_ne (by simp only [compAddr_eq, stkAddr_eq]; omega),
                        Function.update_of_ne (by simp only [ptrAddr_eq, stkAddr_eq]; omega)]
                    rw [hst]
                    obtain ⟨h1, h2, h3⟩ := hstk i (by omega)
                    refine ⟨h1, h2, ?_⟩
                    have := hm'_comp ⟨t.mem (stkAddr c i), h1⟩
                    rw [this]; split_ifs
                    · rfl
                    · exact h3,
                fun v hv => by
                  rw [hm'_comp v] at hv
                  split_ifs at hv with hvw
                  · subst hvw
                    exact (hreach u hu_comp).tail ⟨hu_ncut, hw_ncut, hU_uw⟩
                  · exact hreach v hv,
                fun x q hq1 hq2 hqnc => by
                  rw [hm'_ptr x] at hq2
                  have hqw_lt : s.mem (uAdjAddr c q) < c.n :=
                    hult q (lt_of_lt_of_le hq2 (by
                      split_ifs with hxu
                      · subst hxu; exact Nat.le_trans (Nat.succ_le_of_lt hpu)
                          (hu_le (u.val + 1) (by omega))
                      · exact Nat.le_trans (hptr x).2 (hu_le (x.val + 1) (by omega))))
                  rw [hm'_comp ⟨s.mem (uAdjAddr c q), hqw_lt⟩]
                  split_ifs with hqw
                  · rfl
                  · split_ifs at hq2 with hxu
                    · subst hxu
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | rfl
                      · exact hscan u q hq1 hlt hqnc
                      · exact absurd (Fin.ext rfl) hqw
                    · exact hscan x q hq1 hq2 hqnc,
                fun x hx hnot => by
                  rw [hm'_comp x] at hx
                  split_ifs at hx with hxw
                  · subst hxw
                    exact absurd (show m' (stkAddr c top) = w.val from Function.update_self _ _ _)
                      (hnot top (by omega))
                  · have hnot_old : ∀ i < top, t.mem (stkAddr c i) ≠ x.val := fun i hi => by
                      have hne := hnot i (by omega)
                      dsimp only [m'] at hne
                      rw [Function.update_of_ne (by simp only [stkAddr_eq]; omega),
                        Function.update_of_ne (by simp only [compAddr_eq, stkAddr_eq]; omega),
                        Function.update_of_ne (by simp only [ptrAddr_eq, stkAddr_eq]; omega)] at hne
                      exact hne
                    have hxu : x ≠ u := fun h => by
                      subst h; exact hnot_old (top - 1) (by omega) rfl
                    rw [hm'_ptr x, ite_eq_right hxu]
                    exact hblk x hx hnot_old,
                Or.inr (by
                  rcases hpot with h0 | hle
                  · omega
                  · omega)⟩
            · have hcw1 : t.mem (compAddr c w.val) = 1 := by
                rcases hcomp01 w with h0 | h1
                · exact absurd h0 hcw0
                · exact h1
              rw [ite_eq_right hcw0, clientResult_pure, clientState_pure]
              set m' := Function.update t.mem (ptrAddr c u.val) (ptr_u + 1)
              have hm'_comp : ∀ v : Fin c.n, m' (compAddr c v.val) = t.mem (compAddr c v.val) :=
                fun v => Function.update_of_ne (by simp only [ptrAddr_eq, compAddr_eq]; omega) _ _
              have hm'_ptr : ∀ x : Fin c.n, m' (ptrAddr c x.val) =
                  if x = u then ptr_u + 1 else t.mem (ptrAddr c x.val) := fun x => by
                dsimp only [m']
                by_cases hxu : x = u
                · subst hxu; simp only [Function.update_self, ite_true]
                · have hne : x.val ≠ u.val := fun h => hxu (Fin.ext h)
                  rw [Function.update_of_ne (by simp only [ptrAddr_eq]; omega), ite_eq_right hxu]
              have hvis_eq : visCount ⟨m', t.frontier⟩ = visCount t := by
                dsimp only [visCount]; congr 1; ext v; simp [hm'_comp v]
              have hsc_inc : scanned ⟨m', t.frontier⟩ = scanned t + 1 := hscanned_inc m' hm'_ptr
              dsimp only [I]
              refine ⟨by omega,
                fun x hx => (Function.update_of_ne
                  (by simp only [ptrAddr_eq, uOffAddr_eq]; omega) _ _).trans (huoff_eq x hx),
                fun q hq => (Function.update_of_ne
                  (by simp only [ptrAddr_eq, uAdjAddr_eq]; omega) _ _).trans (huadj_eq q hq),
                fun x => by
                  rw [hm'_ptr x]
                  split_ifs with hxu
                  · subst hxu; have := (hptr u).1; omega
                  · exact hptr x,
                fun v => by rw [hm'_comp v]; exact hcomp01 v,
                by rw [hm'_comp r]; exact hcompr,
                by
                  have := hm'_comp ⟨cut, hcut⟩
                  exact this.trans hcompcut,
                fun i hi => by
                  have hst : m' (stkAddr c i) = t.mem (stkAddr c i) :=
                    Function.update_of_ne (by simp only [ptrAddr_eq, stkAddr_eq]; omega) _ _
                  rw [hst]
                  obtain ⟨h1, h2, h3⟩ := hstk i hi
                  exact ⟨h1, h2, (hm'_comp ⟨t.mem (stkAddr c i), h1⟩).trans h3⟩,
                fun v hv => by rw [hm'_comp v] at hv; exact hreach v hv,
                fun x q hq1 hq2 hqnc => by
                  rw [hm'_ptr x] at hq2
                  have hqw_lt : s.mem (uAdjAddr c q) < c.n :=
                    hult q (lt_of_lt_of_le hq2 (by
                      split_ifs with hxu
                      · subst hxu; exact Nat.le_trans (Nat.succ_le_of_lt hpu)
                          (hu_le (u.val + 1) (by omega))
                      · exact Nat.le_trans (hptr x).2 (hu_le (x.val + 1) (by omega))))
                  rw [hm'_comp ⟨s.mem (uAdjAddr c q), hqw_lt⟩]
                  split_ifs at hq2 with hxu
                  · subst hxu
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | rfl
                    · exact hscan u q hq1 hlt hqnc
                    · exact hcw1
                  · exact hscan x q hq1 hq2 hqnc,
                fun x hx hnot => by
                  rw [hm'_comp x] at hx
                  have hnot_old : ∀ i < top, t.mem (stkAddr c i) ≠ x.val := fun i hi => by
                    have hne := hnot i hi
                    dsimp only [m'] at hne
                    rwa [Function.update_of_ne (by rw [ptrAddr_eq, stkAddr_eq]; omega)] at hne
                  have hxu : x ≠ u := fun h => by
                    subst h; exact hnot_old (top - 1) (by omega) rfl
                  rw [hm'_ptr x, ite_eq_right hxu]
                  exact hblk x hx hnot_old,
                Or.inr (by
                  rcases hpot with h0 | hle
                  · omega
                  · omega)⟩
          · have hnot_cond : ¬(s.mem (uAdjAddr c ptr_u) < c.n ∧
                s.mem (uAdjAddr c ptr_u) ≠ cut) := fun h => hw_ncut h.2
            rw [ite_eq_right hnot_cond, clientResult_pure, clientState_pure]
            set m' := Function.update t.mem (ptrAddr c u.val) (ptr_u + 1)
            have hm'_comp : ∀ v : Fin c.n, m' (compAddr c v.val) = t.mem (compAddr c v.val) :=
              fun v => Function.update_of_ne (by simp only [ptrAddr_eq, compAddr_eq]; omega) _ _
            have hm'_ptr : ∀ x : Fin c.n, m' (ptrAddr c x.val) =
                if x = u then ptr_u + 1 else t.mem (ptrAddr c x.val) := fun x => by
              dsimp only [m']
              by_cases hxu : x = u
              · subst hxu; simp only [Function.update_self, ite_true]
              · have hne : x.val ≠ u.val := fun h => hxu (Fin.ext h)
                rw [Function.update_of_ne (by simp only [ptrAddr_eq]; omega), ite_eq_right hxu]
            have hvis_eq : visCount ⟨m', t.frontier⟩ = visCount t := by
              dsimp only [visCount]; congr 1; ext v; simp [hm'_comp v]
            have hsc_inc : scanned ⟨m', t.frontier⟩ = scanned t + 1 := hscanned_inc m' hm'_ptr
            dsimp only [I]
            refine ⟨by omega,
              fun x hx => (Function.update_of_ne
                (by simp only [ptrAddr_eq, uOffAddr_eq]; omega) _ _).trans (huoff_eq x hx),
              fun q hq => (Function.update_of_ne
                (by simp only [ptrAddr_eq, uAdjAddr_eq]; omega) _ _).trans (huadj_eq q hq),
              fun x => by
                rw [hm'_ptr x]
                split_ifs with hxu
                · subst hxu; have := (hptr u).1; omega
                · exact hptr x,
              fun v => by rw [hm'_comp v]; exact hcomp01 v,
              by rw [hm'_comp r]; exact hcompr,
              by
                have := hm'_comp ⟨cut, hcut⟩
                exact this.trans hcompcut,
              fun i hi => by
                have hst : m' (stkAddr c i) = t.mem (stkAddr c i) :=
                  Function.update_of_ne (by simp only [ptrAddr_eq, stkAddr_eq]; omega) _ _
                rw [hst]
                obtain ⟨h1, h2, h3⟩ := hstk i hi
                exact ⟨h1, h2, (hm'_comp ⟨t.mem (stkAddr c i), h1⟩).trans h3⟩,
              fun v hv => by rw [hm'_comp v] at hv; exact hreach v hv,
              fun x q hq1 hq2 hqnc => by
                rw [hm'_ptr x] at hq2
                have hqw_lt : s.mem (uAdjAddr c q) < c.n :=
                  hult q (lt_of_lt_of_le hq2 (by
                    split_ifs with hxu
                    · subst hxu; exact Nat.le_trans (Nat.succ_le_of_lt hpu)
                        (hu_le (u.val + 1) (by omega))
                    · exact Nat.le_trans (hptr x).2 (hu_le (x.val + 1) (by omega))))
                rw [hm'_comp ⟨s.mem (uAdjAddr c q), hqw_lt⟩]
                split_ifs at hq2 with hxu
                · subst hxu
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hlt | rfl
                  · exact hscan u q hq1 hlt hqnc
                  · exact absurd hqnc hw_ncut
                · exact hscan x q hq1 hq2 hqnc,
              fun x hx hnot => by
                rw [hm'_comp x] at hx
                have hnot_old : ∀ i < top, t.mem (stkAddr c i) ≠ x.val := fun i hi => by
                  have hne := hnot i hi
                  dsimp only [m'] at hne
                  rwa [Function.update_of_ne (by simp only [ptrAddr_eq, stkAddr_eq]; omega)] at hne
                have hxu : x ≠ u := fun h => by
                  subst h; exact hnot_old (top - 1) (by omega) rfl
                rw [hm'_ptr x, ite_eq_right hxu]
                exact hblk x hx hnot_old,
              Or.inr (by
                rcases hpot with h0 | hle
                · omega
                · omega)⟩
        · have hnot_cond : ¬(t.mem (ptrAddr c u.val) < t.mem (uOffAddr c (u.val + 1)) ∧
              t.mem (ptrAddr c u.val) < 2 * c.evCap) := fun h => hpu (hhi_eq ▸ h.1)
          have hptr_done : t.mem (ptrAddr c u.val) = s.mem (uOffAddr c (u.val + 1)) :=
            le_antisymm (hptr u).2 (Nat.le_of_not_lt hpu)
          rw [ite_eq_right hnot_cond, clientResult_pure, clientState_pure]
          refine ⟨by omega, huoff_eq, huadj_eq, hptr, hcomp01, hcompr, hcompcut,
            fun i hi => hstk i (by omega), hreach, hscan, fun x hx hnot => ?_, ?_⟩
          · by_cases hxu : x = u
            · subst hxu; exact hptr_done
            · exact hblk x hx fun i hi => by
                by_cases hit : i = top - 1
                · subst hit; exact fun heq => hxu (Fin.ext heq.symm)
                · exact hnot i (by omega)
          · by_cases ht1 : top - 1 = 0
            · exact Or.inl ht1
            · exact Or.inr (by rcases hpot with h0 | hle <;> omega)
      · rw [ite_eq_right (fun h : 0 < top ∧ top ≤ c.n => htop0 h.1),
          clientResult_pure, clientState_pure]
        refine ⟨htop_vis, huoff_eq, huadj_eq, hptr, hcomp01, hcompr, hcompcut, hstk, hreach,
          hscan, hblk, Or.inl (by omega)⟩)
    (n := c.n + 2 * evCount) (a := 1) (s := s3)
    (by
      refine ⟨by omega,
        fun u hu => by
          dsimp only [s3]
          rw [Function.update_of_ne (by simp only [stkAddr_eq, uOffAddr_eq]; omega),
            Function.update_of_ne (by simp only [compAddr_eq, uOffAddr_eq]; omega)]
          exact huoff_s2 u hu,
        fun p hp => by
          dsimp only [s3]
          rw [Function.update_of_ne (by simp only [stkAddr_eq, uAdjAddr_eq]; omega),
            Function.update_of_ne (by simp only [compAddr_eq, uAdjAddr_eq]; omega)]
          exact huadj_s2 p hp,
        fun u => by rw [hs3_ptr u]; exact ⟨le_rfl, humono u.val u.isLt⟩,
        fun v => by rw [hs3_comp v]; split_ifs <;> simp,
        by rw [hs3_comp r, ite_eq_left rfl],
        by rw [hs3_comp ⟨cut, hcut⟩, ite_eq_right hr_ne_cut.symm],
        fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0
          have hst : s3.mem (stkAddr c 0) = r.val := by simp [s3]
          rw [hst]
          exact ⟨r.isLt, hr_ne_cut, by rw [hs3_comp r, ite_eq_left rfl]⟩,
        fun v hv => by
          rw [hs3_comp v] at hv
          split_ifs at hv with hvr
          have : v = r := Fin.ext hvr; subst this; exact .refl,
        fun u q hq1 hq2 => by rw [hs3_ptr u] at hq2; omega,
        fun u hu hnot => by
          rw [hs3_comp u] at hu
          split_ifs at hu with hur
          exact absurd (by simp [s3, hur]) (hnot 0 (by omega)),
        Or.inr (by omega)⟩)
  generalize (Memory.spec 0).clientResult s3
      (iterate compAvoidStep (c, cut) (c.n + 2 * evCount) 1) = topf at hinv ⊢
  generalize (Memory.spec 0).clientState s3
      (iterate compAvoidStep (c, cut) (c.n + 2 * evCount) 1) = sf at hinv ⊢
  obtain ⟨_, _, _, _, hcomp01, hcompr, _, _, hreach, hscan, hblk, hpot⟩ := hinv
  have htop0 : topf = 0 := by
    rcases hpot with h0 | hle
    · exact h0
    · omega
  refine ⟨hcomp01, fun v hv => ?_⟩
  rw [← hR_reach_iff v hv]
  constructor
  · exact hreach v
  · intro hR
    clear hv
    induction hR with
    | refl => exact hcompr
    | @tail a b _ hab ih =>
      dsimp only [R_av] at hab
      obtain ⟨q, hq1, hq2, hqval⟩ := (huadj a b).mpr hab.2.2
      have hptr_eq := hblk a ih (fun i hi => by omega)
      have := hscan a q hq1 (by rwa [hptr_eq]) (by rw [hqval]; exact hab.2.1)
      rwa [hqval] at this

end CompAvoid

/-! ### 2. Read-Only Linear-Time Crossing-Arc Scanner (`scanCrossArcProg`) -/

section ScanCrossArc

/-- One step of the flat `O(n + m)` crossing-arc scan over the input CSR `(c.inOff, c.inArc)`.
State tuple is `(u, (p, (found, (bu, bw))))`. -/
private def scanCrossStep
    (d : (Algo1Ctx × ℕ) × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) :
    Memory.Prog (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) := do
  let ((c, cut), (u, (p, (found, (bu, bw))))) := d
  let _ ← Memory.read 0
  if u < c.n then
    let hi ← Memory.read (c.inOff + u + 1)
    if p < hi ∧ p < c.m then
      let w ← Memory.read (c.inArc + p)
      if found = 0 ∧ u ≠ cut ∧ w < c.n ∧ w ≠ cut ∧ u ≠ w then
        let cu ← Memory.read (compAddr c u)
        let cw ← Memory.read (compAddr c w)
        if cu ≠ cw then
          pure (u, (p + 1, (1, (u, w))))
        else pure (u, (p + 1, (found, (bu, bw))))
      else pure (u, (p + 1, (found, (bu, bw))))
    else pure (u + 1, (p, (found, (bu, bw))))
  else pure (u, (p, (found, (bu, bw))))

/-- Read-only `O(n + m)` scan over `(c.inOff, c.inArc)` returning `(found, (u, w))` where
`found = 1` indicates a loopless arc `(u, w)` with `u ≠ cut`, `w ≠ cut`, and
`comp[u] ≠ comp[w]`. -/
def scanCrossArcProg (d : Algo1Ctx × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let (c, cut) := d
  let st ← iterate scanCrossStep (c, cut) (c.n + c.m) (0, (0, (0, (0, 0))))
  pure (st.2.2.1, (st.2.2.2.1, st.2.2.2.2))

private theorem scanCrossStep_realizes :
    Realizes .exact scanCrossStep
      (WordEncoding.encode (α := (Algo1Ctx × ℕ) × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
      (fun w d _ => Algo1Fits w d.1.1 ∧ d.2.1 ≤ d.1.1.n ∧ d.2.2.1 ≤ d.1.1.m)
      (fun _ _ => 0) := by
  unfold scanCrossStep
  realize
  all_goals
    rcases d with ⟨⟨c, cut⟩, u, p, found, bu, bw⟩
    obtain ⟨⟨h1, h2, hw⟩, hu, hp⟩ := h
    apply hw.of_le
    dsimp only at *
    rw [algo1Scratch_eq] at *
    omega

/-- Compilation of `scanCrossArcProg` to `Basis.exact`. -/
theorem scanCrossArcProg_realizes :
    Realizes .exact scanCrossArcProg (WordEncoding.encode (α := Algo1Ctx × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => Algo1Fits w d.1) (fun _ _ => 0) := by
  unfold scanCrossArcProg
  realize [scanCrossStep_realizes]
  all_goals
    rcases d with ⟨c, cut⟩
    dsimp only at *
  · exact h.2.2.of_le (by simp only [algo1Scratch_eq]; omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun _ (st : ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) _ => st.1 ≤ c.n ∧ st.2.1 ≤ c.m) ?_
      ⟨Nat.zero_le _, Nat.zero_le _⟩
    intro _ st _ ⟨hu, hp⟩
    rcases st with ⟨u, p, found, bu, bw⟩
    dsimp only at hu hp ⊢
    refine ⟨⟨h, hu, hp⟩, ?_⟩
    unfold scanCrossStep
    rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_read, clientResult_bind_read]
          split_ifs <;> simp only [clientResult_pure] <;> omega
        · simp only [clientResult_pure]; omega
      · simp only [clientResult_pure]; omega
    · simp only [clientResult_pure]; omega

/-- Memory-cost bound for `scanCrossArcProg`: `O(n + m)`. -/
theorem memoryCost_scanCrossArcProg_le (c : Algo1Ctx) (cut : ℕ) (s : Memory.State) :
    memoryCost (scanCrossArcProg (c, cut)) s ≤ 5 * (c.n + c.m) := by
  have hstep : ∀ st t, memoryCost (scanCrossStep ((c, cut), st)) t ≤ 5 := fun st t => by
    unfold scanCrossStep
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (by simp)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (by simp) (by simp)
  unfold scanCrossArcProg
  exact (memoryCost_bind_le (k₂ := 0)
    (memoryCost_iterate_le_of scanCrossStep 5 (c, cut) hstep (c.n + c.m)
      (0, (0, (0, (0, 0)))) s)
    fun _ t' => (memoryCost_pure _ t').le).trans (by omega)

/-- `scanCrossArcProg` is completely read-only. -/
theorem clientState_scanCrossArcProg (c : Algo1Ctx) (cut : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (scanCrossArcProg (c, cut)) = s := by
  have hstep : ∀ st t, (Memory.spec 0).clientState t (scanCrossStep ((c, cut), st)) = t := by
    intro st t
    unfold scanCrossStep
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_read]
        split_ifs
        · rw [clientState_bind_read, clientState_bind_read]
          split_ifs <;> exact clientState_pure _ _
        · exact clientState_pure _ _
      · exact clientState_pure _ _
    · exact clientState_pure _ _
  have hiter : ∀ k st t,
      (Memory.spec 0).clientState t (iterate scanCrossStep (c, cut) k st) = t := by
    intro k
    induction k with
    | zero => intro st t; simp only [iterate]; exact clientState_pure _ _
    | succ k ih =>
      intro st t
      simp only [iterate]
      rw [clientState_bind, hstep, ih]
  unfold scanCrossArcProg
  rw [clientState_bind, hiter, clientState_pure]

/-- Admissibility of `scanCrossArcProg`. -/
theorem validHistory_scanCrossArcProg {w : ℕ} {c : Algo1Ctx} {cut : ℕ} {s : Memory.State}
    (hfit : Algo1Fits w c) (hwf : Memory.WellFormed w s) (hfr : algo1End c ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (scanCrossArcProg (c, cut))) := by
  let Inv : Memory.State → Prop := fun t => Memory.WellFormed w t ∧ algo1End c ≤ t.frontier
  unfold scanCrossArcProg
  refine validHistory_bind_inv_step (Inv := Inv) ⟨hwf, hfr⟩
    (validHistory_iterate_inv Inv scanCrossStep (c, cut)
      (fun st t ht => ?_) (c.n + c.m) (0, (0, (0, (0, 0)))) ⟨hwf, hfr⟩)
    fun _ => validHistory_pure _ _ _
  unfold scanCrossStep
  refine validHistory_read_bind
    (by have := ht.2; simp only [algo1End_eq] at this ⊢; omega) ?_
  refine validHistory_ite (fun hu' => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht.2; have := hfit.1; have := hfit.2.1; rw [algo1End_eq] at h1; omega) ?_
  refine validHistory_ite (fun hp' => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have h1 := ht.2; have := hfit.2.1; rw [algo1End_eq] at h1; omega) ?_
  refine validHistory_ite (fun hcond => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind
    (by have := ht.2; simp only [compAddr_eq, algo1End_eq] at this ⊢; omega) ?_
  refine validHistory_read_bind
    (by have := ht.2; simp only [compAddr_eq, algo1End_eq] at this ⊢; omega) ?_
  exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)

/-- Correctness of `scanCrossArcProg`: if `found = 1`, then `(bu, bw)` is a valid loopless arc of
`csrDigraph G` avoiding `cut` with `comp[bu] ≠ comp[bw]`; conversely, if any such arc exists in
`csrDigraph G`, then `found = 1`. -/
theorem scanCrossArcProg_spec {c : Algo1Ctx} {G : Cslib.Algorithms.WordRAM.DFS.Graph} {cut : ℕ}
    {s : Memory.State} (hcn : c.n = G.n) (hcm : c.m = G.m)
    (hcsr : CSRAt G.adj c.inOff c.inArc s.mem) :
    let res := (Memory.spec 0).clientResult s (scanCrossArcProg (c, cut))
    (res.1 = 1 →
      ∃ (hu : res.2.1 < G.n) (hw : res.2.2 < G.n),
        (csrDigraph G).Adj ⟨res.2.1, hu⟩ ⟨res.2.2, hw⟩ ∧
        res.2.1 ≠ res.2.2 ∧ res.2.1 ≠ cut ∧ res.2.2 ≠ cut ∧
        s.mem (compAddr c res.2.1) ≠ s.mem (compAddr c res.2.2)) ∧
    ((∃ u w : Fin G.n, (csrDigraph G).Adj u w ∧ u ≠ w ∧ u.val ≠ cut ∧ w.val ≠ cut ∧
        s.mem (compAddr c u.val) ≠ s.mem (compAddr c w.val)) →
      res.1 = 1) := by
  have harc_lt : ∀ p < G.m, s.mem (c.inArc + p) < G.n := fun p hp => by
    obtain ⟨u, _, _, hp', hval⟩ := csrAt_split_arc hcsr hp
    rw [hval]
    exact ((G.adj u)[p - csrOffset G.adj u.val]'hp').isLt
  have hoff_n : csrOffset G.adj G.n = G.m := rfl
  let I : ℕ → (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.State → Prop :=
    fun rem st t =>
    t = s ∧
    st.1 ≤ G.n ∧
    st.2.1 ≤ G.m ∧
    (st.1 < G.n → csrOffset G.adj st.1 ≤ st.2.1 ∧ st.2.1 ≤ csrOffset G.adj (st.1 + 1)) ∧
    (st.1 = G.n → st.2.1 = G.m) ∧
    (st.1 = G.n ∨ st.1 + st.2.1 + rem = G.n + G.m) ∧
    (st.2.2.1 = 0 ∨ st.2.2.1 = 1) ∧
    (st.2.2.1 = 1 →
      ∃ (hu : st.2.2.2.1 < G.n) (hw : st.2.2.2.2 < G.n),
        (csrDigraph G).Adj ⟨st.2.2.2.1, hu⟩ ⟨st.2.2.2.2, hw⟩ ∧
        st.2.2.2.1 ≠ st.2.2.2.2 ∧ st.2.2.2.1 ≠ cut ∧ st.2.2.2.2 ≠ cut ∧
        s.mem (compAddr c st.2.2.2.1) ≠ s.mem (compAddr c st.2.2.2.2)) ∧
    (st.2.2.1 = 0 → ∀ (x : Fin G.n) (q : ℕ),
      csrOffset G.adj x.val ≤ q → q < csrOffset G.adj (x.val + 1) → q < st.2.1 →
      ∀ (y : Fin G.n), s.mem (c.inArc + q) = y.val →
        x ≠ y → x.val ≠ cut → y.val ≠ cut →
        s.mem (compAddr c x.val) = s.mem (compAddr c y.val))
  have hinv := iterate_invariant_of scanCrossStep (c, cut) I
    (fun rem st t ⟨hteq, hu_le, hp_le, hrange, hdone, hrem, hf01, hf1, hf0⟩ => by
      rcases hteq.symm with rfl
      rcases st with ⟨u, p, found, bu, bw⟩
      dsimp only at hu_le hp_le hrange hdone hrem hf01 hf1 hf0
      unfold scanCrossStep
      rw [clientResult_bind_read, clientState_bind_read]
      by_cases hu_lt : u < c.n
      · have hu_lt' : u < G.n := by omega
        obtain ⟨hp_lo, hp_hi⟩ := hrange hu_lt'
        rw [ite_eq_left hu_lt, clientResult_bind_read, clientState_bind_read]
        have hhi_eq : s.mem (c.inOff + u + 1) = csrOffset G.adj (u + 1) := by
          simpa [Nat.add_assoc] using hcsr.1 (u + 1) (by omega)
        have hhi_le_m : csrOffset G.adj (u + 1) ≤ G.m :=
          (csrOffset_mono G.adj (by omega)).trans (Nat.le_of_eq hoff_n)
        by_cases hp_lt : p < csrOffset G.adj (u + 1)
        · have hp_m : p < G.m := lt_of_lt_of_le hp_lt hhi_le_m
          have hcond : p < s.mem (c.inOff + u + 1) ∧ p < c.m := ⟨by rwa [hhi_eq], by omega⟩
          rw [ite_eq_left hcond, clientResult_bind_read, clientState_bind_read]
          have hw_lt : s.mem (c.inArc + p) < G.n := harc_lt p hp_m
          let uFin : Fin G.n := ⟨u, hu_lt'⟩
          let wFin : Fin G.n := ⟨s.mem (c.inArc + p), hw_lt⟩
          have hmem_adj : wFin ∈ G.adj uFin := by
            refine (csrAt_mem_adj_iff hcsr uFin wFin).mp ⟨p, ?_⟩
            dsimp only [uFin, wFin]
            rw [hcsr.1 u (by omega), Nat.add_assoc, hcsr.1 (u + 1) (by omega)]
            exact ⟨hp_lo, hp_lt, rfl⟩
          have hrange' : u < G.n →
              csrOffset G.adj u ≤ p + 1 ∧ p + 1 ≤ csrOffset G.adj (u + 1) :=
            fun _ => ⟨by omega, by omega⟩
          have hrem' : u = G.n ∨ u + (p + 1) + rem = G.n + G.m := by
            rcases hrem with h0 | h1
            · exact absurd h0 (by omega)
            · exact Or.inr (by omega)
          by_cases hchk : found = 0 ∧ u ≠ cut ∧ s.mem (c.inArc + p) < c.n ∧
              s.mem (c.inArc + p) ≠ cut ∧ u ≠ s.mem (c.inArc + p)
          · rw [ite_eq_left hchk, clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read]
            by_cases hcomp_ne : s.mem (compAddr c u) ≠ s.mem (compAddr c (s.mem (c.inArc + p)))
            · rw [ite_eq_left hcomp_ne, clientResult_pure, clientState_pure]
              have huw_ne : uFin ≠ wFin := fun h => hchk.2.2.2.2 (congrArg Fin.val h)
              dsimp only [I]
              refine ⟨rfl, hu_le, by omega, hrange', fun h => absurd h (by omega), hrem',
                Or.inr rfl,
                fun _ => ⟨hu_lt', hw_lt, (csrDigraph_adj G).mpr ⟨huw_ne, hmem_adj⟩,
                  hchk.2.2.2.2, hchk.2.1, hchk.2.2.2.1, hcomp_ne⟩,
                fun h0 => absurd h0 (by omega)⟩
            · rw [ite_eq_right hcomp_ne, clientResult_pure, clientState_pure]
              have hcomp_eq : s.mem (compAddr c u) = s.mem (compAddr c (s.mem (c.inArc + p))) :=
                not_ne_iff.mp hcomp_ne
              dsimp only [I]
              refine ⟨rfl, hu_le, by omega, hrange', fun h => absurd h (by omega), hrem',
                hf01, hf1, fun hf0' x q hq1 hq2 hqp y hy hxy hxc hyc => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hqp with hlt | rfl
              · exact hf0 hf0' x q hq1 hq2 hlt y hy hxy hxc hyc
              · have hxu : x.val = u := by
                  by_contra hne
                  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
                  · have := csrOffset_mono G.adj (show x.val + 1 ≤ u by omega); omega
                  · have := csrOffset_mono G.adj (show u + 1 ≤ x.val by omega); omega
                rw [hxu, ← hy]; exact hcomp_eq
          · rw [ite_eq_right hchk, clientResult_pure, clientState_pure]
            dsimp only [I]
            refine ⟨rfl, hu_le, by omega, hrange', fun h => absurd h (by omega), hrem',
              hf01, hf1, fun hf0' x q hq1 hq2 hqp y hy hxy hxc hyc => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hqp with hlt | rfl
            · exact hf0 hf0' x q hq1 hq2 hlt y hy hxy hxc hyc
            · have hxu : x.val = u := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
                · have := csrOffset_mono G.adj (show x.val + 1 ≤ u by omega); omega
                · have := csrOffset_mono G.adj (show u + 1 ≤ x.val by omega); omega
              have hxy_val : u ≠ s.mem (c.inArc + q) := fun h => hxy (Fin.ext (by omega))
              exact absurd ⟨hf0', hxu ▸ hxc, by omega, hy ▸ hyc, hxy_val⟩ hchk
        · have hnot_cond : ¬(p < s.mem (c.inOff + u + 1) ∧ p < c.m) :=
            fun h => hp_lt (hhi_eq ▸ h.1)
          have hp_eq : p = csrOffset G.adj (u + 1) := le_antisymm hp_hi (Nat.le_of_not_lt hp_lt)
          rw [ite_eq_right hnot_cond, clientResult_pure, clientState_pure]
          dsimp only [I]
          refine ⟨rfl, by omega, hp_le,
            fun hu1 => ⟨le_of_eq hp_eq.symm,
              hp_eq ▸ csrOffset_mono G.adj (Nat.le_succ (u + 1))⟩,
            fun hu1 => by rw [hp_eq, hu1, hoff_n],
            by
              rcases hrem with h0 | h1
              · exact absurd h0 (by omega)
              · exact Or.inr (by omega),
            hf01, hf1, hf0⟩
      · have hu_eq : u = G.n := by omega
        rw [ite_eq_right hu_lt, clientResult_pure, clientState_pure]
        exact ⟨rfl, hu_le, hp_le, hrange, hdone, Or.inl hu_eq, hf01, hf1, hf0⟩)
    (n := c.n + c.m) (a := (0, (0, (0, (0, 0))))) (s := s)
    (by
      dsimp only [I]
      have hzero : ∀ (n : ℕ) (adj : Fin n → List (Fin n)), n = 0 → csrOffset adj n = 0 := by
        rintro _ adj rfl; rfl
      exact ⟨rfl, Nat.zero_le _, Nat.zero_le _,
        fun _ => ⟨by simp [csrOffset], csrOffset_mono G.adj (Nat.zero_le _)⟩,
        fun h0 => (hzero G.n G.adj h0.symm).symm.trans hoff_n,
        Or.inr (by omega), Or.inl rfl, fun h => by omega, fun _ _ _ _ _ hq => by omega⟩)
  unfold scanCrossArcProg
  rw [clientResult_bind, clientResult_pure]
  generalize (Memory.spec 0).clientResult s
      (iterate scanCrossStep (c, cut) (c.n + c.m) (0, (0, (0, (0, 0))))) = st at hinv ⊢
  obtain ⟨_, hu_le, hp_le, _, hdone, hrem, hf01, hf1, hf0⟩ := hinv
  have hu_eq : st.1 = G.n := by
    rcases hrem with h0 | h1
    · exact h0
    · omega
  have hp_eq : st.2.1 = G.m := hdone hu_eq
  refine ⟨hf1, fun ⟨u, w, hadj, hne, huc, hwc, hcomp_ne⟩ => ?_⟩
  rcases hf01 with h0 | h1
  · exfalso
    have hmem := ((csrDigraph_adj G).mp hadj).2
    obtain ⟨q, hq1, hq2, hqval⟩ := (csrAt_mem_adj_iff hcsr u w).mpr hmem
    rw [hcsr.1 u.val (by omega)] at hq1
    rw [Nat.add_assoc, hcsr.1 (u.val + 1) (by omega)] at hq2
    have hq_m : q < G.m := lt_of_lt_of_le hq2
      ((csrOffset_mono G.adj (by omega)).trans (Nat.le_of_eq hoff_n))
    exact hcomp_ne (hf0 h0 u q hq1 hq2 (by omega) w hqval hne huc hwc)
  · exact h1

end ScanCrossArc

end Papers.arxiv_2207_04321
