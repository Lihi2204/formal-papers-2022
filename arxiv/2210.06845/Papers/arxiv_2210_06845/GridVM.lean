/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.GridOps

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import Mathlib.Tactic.Linarith

/-!
# GridVM Space-Bounding Calculus and Linear-Time Step Certificate (`arXiv:2210.06845`, Section 3)

Proves the `SafeMacro` stack-space invariant and constructs the uniform linear-time
(`ComputableInO`) multi-tape Turing machine certificate `computableInO_gridMachineStep`.
-/

public section

open Cslib.Complexity Function PaperLib PaperLib.Computability PaperLib.SimpleGraph Set
open Turing.MultiTapeTM

namespace Papers.arxiv_2210_06845

section GridVM

/-! ### 4. Stack-Space Bounding Calculus (`SafeMacro`) and Linear-Time `gridMachineStep` -/

/-- Every bitstring on `stk` has length at most `L`. -/
@[expose]
def StackBounded (L : ℕ) (stk : List (List Bool)) : Prop :=
  ∀ w ∈ stk, w.length ≤ L

theorem StackBounded.mono {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂) {stk : List (List Bool)}
    (h : StackBounded L₁ stk) : StackBounded L₂ stk :=
  fun w hw ↦ (h w hw).trans hle

/-- A GridVM macro `cmds` is `SafeMacro` at dimension `m` if from any `B ^ m`-bounded stack it
produces a `B ^ m`-bounded stack while every prefix `cmds.take t` stays `B ^ (m + 1)`-bounded. -/
@[expose]
def SafeMacro {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (m : ℕ) (cmds : List ℕ) : Prop :=
  ∀ stk : List (List Bool), StackBounded (B ^ m) stk →
    StackBounded (B ^ m) (execGridOps hB sigEquiv cmds stk) ∧
    ∀ t ≤ cmds.length,
      StackBounded (B ^ (m + 1)) (execGridOps hB sigEquiv (cmds.take t) stk)

theorem SafeMacro.nil {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ) :
    SafeMacro hB sigEquiv m [] := by
  intro stk hstk
  have hle : B ^ m ≤ B ^ (m + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨hstk, fun _ _ ↦ by simpa using hstk.mono hle⟩

theorem SafeMacro.append {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} {hB : 2 ≤ B} {sigEquiv : Fin B ≃ SignatureSets H} {m : ℕ}
    {c₁ c₂ : List ℕ} (h₁ : SafeMacro hB sigEquiv m c₁) (h₂ : SafeMacro hB sigEquiv m c₂) :
    SafeMacro hB sigEquiv m (c₁ ++ c₂) := by
  intro stk hstk
  obtain ⟨hb₁, hp₁⟩ := h₁ stk hstk
  obtain ⟨hb₂, hp₂⟩ := h₂ (execGridOps hB sigEquiv c₁ stk) hb₁
  refine ⟨by simpa using hb₂, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ c₁.length
  · rw [List.take_append_of_le_length hle]
    exact hp₁ t hle
  · have hsub : t - c₁.length ≤ c₂.length := by simp at ht; omega
    have htake : (c₁ ++ c₂).take t = c₁ ++ c₂.take (t - c₁.length) := by
      conv_lhs => rw [show t = c₁.length + (t - c₁.length) by omega]
      rw [List.take_append,
        List.take_of_length_le (by omega : c₁.length ≤ c₁.length + (t - c₁.length)),
        Nat.add_sub_cancel_left]
    rw [htake, execGridOps_append]
    exact hp₂ (t - c₁.length) hsub

private theorem stackBounded_execOne_nonExpanding {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) {op : ℕ} (hop : op ≠ 0 ∧ op ≠ 1 ∧ op ≠ 5)
    {L : ℕ} {stk : List (List Bool)} (hstk : StackBounded L stk) :
    StackBounded L (execOneGridOp hB sigEquiv op stk) :=
  elem_length_le_execOneGridOp_nonExpanding hB sigEquiv hop hstk

theorem SafeMacro.single_nonExpanding {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ) {op : ℕ} (hop : op ≠ 0 ∧ op ≠ 1 ∧ op ≠ 5) :
    SafeMacro hB sigEquiv m [op] := by
  intro stk hstk
  have hb := stackBounded_execOne_nonExpanding hB sigEquiv hop hstk
  have hle : B ^ m ≤ B ^ (m + 1) := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨hb, fun t ht ↦ ?_⟩
  rcases (by simp at ht; omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact hstk.mono hle
  · simpa using hb.mono hle

private theorem safeMacro_replicate_rot {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ) :
    ∀ k : ℕ, SafeMacro hB sigEquiv m (List.replicate k 2)
  | 0 => SafeMacro.nil hB sigEquiv m
  | k + 1 => by
      rw [List.replicate_succ]
      exact (SafeMacro.single_nonExpanding hB sigEquiv m (by decide)).append
        (safeMacro_replicate_rot hB sigEquiv m k)

theorem safeMacro_pushScalarTrueCmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ) :
    SafeMacro hB sigEquiv m (pushScalarTrueCmds m) := by
  have hBpos : 0 < B := by omega
  have hle_m1 : B ^ m ≤ B ^ (m + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hBpos
  have hrep : ∀ (j : ℕ) (stk : List (List Bool)),
      execGridOps hB sigEquiv (List.replicate j 1) ([true] :: stk) =
        ((padZeroMSBBits B)^[j] [true]) :: stk ∧
      ((padZeroMSBBits B)^[j] [true]).length = B ^ j := by
    intro j stk
    induction j with
    | zero => simp
    | succ j ih =>
        rw [List.replicate_succ', execGridOps_append, ih.1]
        simp only [execGridOps_cons, execGridOps_nil, execOneGridOp_one_cons,
          Function.iterate_succ_apply', true_and, length_padZeroMSBBits hBpos, ih.2, pow_succ']
  intro stk hstk
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [pushScalarTrueCmds_eq_append, execGridOps_append]
    have h0 : execGridOps hB sigEquiv [0] stk = [true] :: stk := by simp
    rw [h0, (hrep m stk).1]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · rw [(hrep m stk).2]
    · exact hstk x hxr
  · rcases t with _ | j
    · exact hstk.mono hle_m1
    · have hj : j ≤ m := by rw [length_pushScalarTrueCmds] at ht; omega
      have htake : (pushScalarTrueCmds m).take (j + 1) = [0] ++ List.replicate j 1 := by
        simp [pushScalarTrueCmds_eq_append, List.take_replicate, Nat.min_eq_left hj]
      rw [htake, execGridOps_append]
      have h0 : execGridOps hB sigEquiv [0] stk = [true] :: stk := by simp
      rw [h0, (hrep j stk).1]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · rw [(hrep j stk).2]
        exact (Nat.pow_le_pow_right hBpos hj).trans hle_m1
      · exact (hstk x hxr).trans hle_m1

theorem safeMacro_onCoordCmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m p fnId : ℕ) :
    SafeMacro hB sigEquiv m (onCoordCmds m p fnId) :=
  ((safeMacro_replicate_rot hB sigEquiv m _).append
    (SafeMacro.single_nonExpanding hB sigEquiv m ⟨by omega, by omega, by omega⟩)).append
    (safeMacro_replicate_rot hB sigEquiv m _)

theorem safeMacro_onSecondCoordCmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m p fnId : ℕ) :
    SafeMacro hB sigEquiv m (onSecondCoordCmds m p fnId) :=
  ((SafeMacro.single_nonExpanding hB sigEquiv m (by decide)).append
    (safeMacro_onCoordCmds hB sigEquiv m p fnId)).append
    (SafeMacro.single_nonExpanding hB sigEquiv m (by decide))

private theorem safeMacro_binCombine {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ) {endOp : ℕ} (hend : endOp = 6 ∨ endOp = 7) :
    SafeMacro hB sigEquiv m ([5] ++ List.replicate m 2 ++ [endOp]) := by
  have hBpos : 0 < B := by omega
  have hle_m1 : B ^ m ≤ B ^ (m + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hBpos
  have hrot_pres : ∀ (j : ℕ) (s : List (List Bool)), StackBounded (B ^ (m + 1)) s →
      StackBounded (B ^ (m + 1)) (execGridOps hB sigEquiv (List.replicate j 2) s) := by
    intro j s hs
    induction j generalizing s with
    | zero => exact hs
    | succ j ih =>
        rw [List.replicate_succ, execGridOps_cons]
        exact ih _ (stackBounded_execOne_nonExpanding hB sigEquiv (by decide) hs)
  intro stk hstk
  have h5_m1 : StackBounded (B ^ (m + 1)) (execOneGridOp hB sigEquiv 5 stk) := by
    rcases stk with _ | ⟨w₂, _ | ⟨w₁, rest⟩⟩
    · exact hstk.mono hle_m1
    · exact hstk.mono hle_m1
    · simp only [execOneGridOp_five_cons_cons]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · rw [List.length_append, length_repBits]
        have hw1 := hstk w₁ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hw2 := hstk w₂ List.mem_cons_self
        have hmul : (B - 1) * w₂.length ≤ (B - 1) * B ^ m := Nat.mul_le_mul_left _ hw2
        have htot : B ^ m + (B - 1) * B ^ m = B ^ (m + 1) := by
          rw [pow_succ', show B ^ m + (B - 1) * B ^ m = (1 + (B - 1)) * B ^ m by ring,
            show 1 + (B - 1) = B by omega]
        omega
      · exact (hstk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxr))).trans hle_m1
  have hmid : StackBounded (B ^ (m + 1))
      (execGridOps hB sigEquiv ([5] ++ List.replicate m 2) stk) := by
    rw [execGridOps_append]
    exact hrot_pres m _ h5_m1
  have hfull : StackBounded (B ^ m)
      (execGridOps hB sigEquiv ([5] ++ List.replicate m 2 ++ [endOp]) stk) := by
    rw [execGridOps_append]
    rcases stk with _ | ⟨w₂, _ | ⟨w₁, rest⟩⟩
    · have hnoop : execGridOps hB sigEquiv ([5] ++ List.replicate m 2 ++ [endOp]) [] = [] := by
        rw [execGridOps_append, execGridOps_append]
        have h5 : execGridOps hB sigEquiv [5] [] = [] := by simp
        have hr : ∀ j, execGridOps hB sigEquiv (List.replicate j 2) [] = [] := by
          intro j; induction j with
          | zero => rfl
          | succ j ih => rw [List.replicate_succ, execGridOps_cons]; simpa using ih
        rw [h5, hr m]
        rcases hend with rfl | rfl <;> simp
      rw [← execGridOps_append, hnoop]; exact hstk
    · have h1 : StackBounded (B ^ m)
          (execGridOps hB sigEquiv ([5] ++ List.replicate m 2) [w₂]) := by
        rw [execGridOps_append]
        have h5 : execGridOps hB sigEquiv [5] [w₂] = [w₂] := by simp
        rw [h5]
        exact (safeMacro_replicate_rot hB sigEquiv m m [w₂] hstk).1
      have hend_ne : endOp ≠ 0 ∧ endOp ≠ 1 ∧ endOp ≠ 5 := by rcases hend with rfl | rfl <;> decide
      simpa using stackBounded_execOne_nonExpanding hB sigEquiv hend_ne h1
    · have htop_rest : ∃ wTop,
          execGridOps hB sigEquiv ([5] ++ List.replicate m 2) (w₂ :: w₁ :: rest) =
            wTop :: rest ∧ wTop.length ≤ B ^ (m + 1) := by
        rw [execGridOps_append]
        have h5 : execGridOps hB sigEquiv [5] (w₂ :: w₁ :: rest) =
            (w₁ ++ repBits (B - 1) w₂) :: rest := by simp
        have hrot_cons : ∀ (j : ℕ) (u : List Bool),
            ∃ u', execGridOps hB sigEquiv (List.replicate j 2) (u :: rest) = u' :: rest ∧
              u'.length = u.length := by
          intro j
          induction j with
          | zero => intro u; exact ⟨u, rfl, rfl⟩
          | succ j ih =>
              intro u
              rw [List.replicate_succ, execGridOps_cons, execOneGridOp_two_cons]
              obtain ⟨u', hu', hlen'⟩ := ih (rotLeftBits hBpos u)
              exact ⟨u', hu', hlen'.trans (length_rotLeftBits hBpos u)⟩
        rw [h5]
        obtain ⟨u', hu', hlen'⟩ := hrot_cons m (w₁ ++ repBits (B - 1) w₂)
        refine ⟨u', hu', ?_⟩
        rw [execGridOps_append, h5, hu'] at hmid
        exact hmid u' List.mem_cons_self
      obtain ⟨wTop, hwTop, hlenTop⟩ := htop_rest
      rw [hwTop]
      rcases hend with rfl | rfl
      · rw [execGridOps_cons, execGridOps_nil, execOneGridOp_six_cons]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · have hm := mul_length_blockPredT_le hBpos (fun blk ↦ blk ⟨0, hBpos⟩ && blk ⟨1, hB⟩) wTop
          exact Nat.le_of_mul_le_mul_left (hm.trans (by rw [pow_succ'] at hlenTop; exact hlenTop))
            hBpos
        · exact hstk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxr))
      · rw [execGridOps_cons, execGridOps_nil, execOneGridOp_seven_cons]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · have hm := mul_length_blockPredT_le hBpos (fun blk ↦ blk ⟨0, hBpos⟩ || blk ⟨1, hB⟩) wTop
          exact Nat.le_of_mul_le_mul_left (hm.trans (by rw [pow_succ'] at hlenTop; exact hlenTop))
            hBpos
        · exact hstk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxr))
  refine ⟨hfull, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0; simpa using hstk.mono hle_m1
  · by_cases htm : t ≤ m + 1
    · have htake : ([5] ++ List.replicate m 2 ++ [endOp]).take t =
          [5] ++ List.replicate (t - 1) 2 := by
        rcases t with _ | k
        · omega
        · have hkm : k ≤ m := by omega
          have hsub0 : k - m = 0 := Nat.sub_eq_zero_of_le hkm
          simp [List.take_append, List.take_replicate, Nat.min_eq_left hkm, hsub0]
      rw [htake, execGridOps_append]
      exact hrot_pres (t - 1) _ h5_m1
    · have hteq : t = m + 2 := by simp at ht; omega
      subst hteq
      have htake : ([5] ++ List.replicate m 2 ++ [endOp]).take (m + 2) =
          [5] ++ List.replicate m 2 ++ [endOp] := by simp
      rw [htake]
      exact hfull.mono hle_m1

theorem safeMacro_andTop2Cmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ) :
    SafeMacro hB sigEquiv m (andTop2Cmds m) :=
  safeMacro_binCombine hB sigEquiv m (Or.inl rfl)

theorem safeMacro_orTop2Cmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ) :
    SafeMacro hB sigEquiv m (orTop2Cmds m) :=
  safeMacro_binCombine hB sigEquiv m (Or.inr rfl)

theorem safeMacro_sumOverFinBCmds {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (m : ℕ) (branch : Fin B → List ℕ)
    (hbranch : ∀ c : Fin B, SafeMacro hB sigEquiv m (branch c)) :
    SafeMacro hB sigEquiv m (sumOverFinBCmds B m branch) := by
  have hlist : ∀ cs : List (List ℕ), (∀ c ∈ cs, SafeMacro hB sigEquiv m c) →
      SafeMacro hB sigEquiv m (sumBranchesCmds m cs) := by
    intro cs
    induction cs with
    | nil => intro _; exact SafeMacro.nil hB sigEquiv m
    | cons c tl ih =>
        intro hall
        cases tl with
        | nil => exact hall c List.mem_cons_self
        | cons c' tl' =>
            rw [sumBranchesCmds_cons_cons]
            exact ((((SafeMacro.single_nonExpanding hB sigEquiv m (by decide)).append
              (hall c List.mem_cons_self)).append
              (SafeMacro.single_nonExpanding hB sigEquiv m (by decide))).append
              (ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))).append
              (safeMacro_orTop2Cmds hB sigEquiv m)
  refine hlist _ fun cmd hcmd ↦ ?_
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hcmd
  exact hbranch c

/-- Encoded state `(cmds, stk)` of the GridVM for `ComputableInO.iterate`. -/
abbrev encGridState : (List ℕ × List (List Bool)) ↪ List Bool :=
  encPair (encList encNat) (encList encBits)

theorem length_encGridState (st : List ℕ × List (List Bool)) :
    (encGridState st).length =
      2 * (encList encNat st.1).length + 1 + (encList encBits st.2).length :=
  length_encPair st

/-- Single step `(cmds, stk) ↦ (cmds.tail, execOneGridOp ... (cmds.headD noop) stk)`. -/
@[expose]
noncomputable def gridMachineStep {W : Type} [Fintype W] {H : _root_.SimpleGraph W}
    {B : ℕ} (hB : 2 ≤ B) (sigEquiv : Fin B ≃ SignatureSets H)
    (st : List ℕ × List (List Bool)) : List ℕ × List (List Bool) :=
  (st.1.tail, execOneGridOp hB sigEquiv (st.1.headD (10 + (4 + 4 * B))) st.2)

theorem gridMachineStep_iterate {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (cmds : List ℕ) (stk : List (List Bool)) :
    ∀ t ≤ cmds.length,
      (gridMachineStep hB sigEquiv)^[t] (cmds, stk) =
        (cmds.drop t, execGridOps hB sigEquiv (cmds.take t) stk)
  | 0, _ => rfl
  | t + 1, ht => by
      rw [Function.iterate_succ_apply', gridMachineStep_iterate hB sigEquiv cmds stk t (by omega)]
      rcases hdrop : cmds.drop t with _ | ⟨op, rest⟩
      · have := congrArg List.length hdrop; simp at this; omega
      · have htake : cmds.take (t + 1) = cmds.take t ++ [op] := by
          have hget : cmds[t]? = some op := by
            have := congrArg List.head? hdrop; simpa [List.head?_drop] using this
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          exact List.take_succ_eq_append_getElem hlt
        have hdrop' : cmds.drop (t + 1) = rest := by
          rw [← List.drop_drop, hdrop]; rfl
        rw [htake, hdrop', execGridOps_append]
        rfl

theorem length_execGridOps_le {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) :
    ∀ (cmds : List ℕ) (stk : List (List Bool)),
      (execGridOps hB sigEquiv cmds stk).length ≤ stk.length + cmds.length
  | [], stk => by simp
  | op :: cmds, stk => by
      rw [execGridOps_cons]
      refine (length_execGridOps_le hB sigEquiv cmds _).trans ?_
      have hone := length_execOneGridOp_le hB sigEquiv op stk
      simp; omega

theorem encGridState_iterate_le {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) {m : ℕ} {cmds : List ℕ}
    (hsafe : SafeMacro hB sigEquiv m cmds) {t : ℕ} (ht : t ≤ cmds.length) :
    (encGridState ((gridMachineStep hB sigEquiv)^[t] (cmds, []))).length ≤
      2 * (encList encNat cmds).length + cmds.length * (2 * B ^ (m + 1) + 4) + 8 := by
  rw [gridMachineStep_iterate hB sigEquiv cmds [] t ht]
  have hcmd_len : (encList encNat (cmds.drop t)).length ≤ (encList encNat cmds).length :=
    encList_length_le_of_sublist encNat (List.drop_sublist t cmds)
  let s_t := execGridOps hB sigEquiv (cmds.take t) []
  have hstk_bnd : StackBounded (B ^ (m + 1)) s_t :=
    (hsafe [] (fun _ h ↦ (List.not_mem_nil h).elim)).2 t ht
  have hstk_cnt : s_t.length ≤ cmds.length := by
    have := length_execGridOps_le hB sigEquiv (cmds.take t) []
    simpa [s_t] using this.trans (by simp)
  have henc_stk : ∀ s : List (List Bool), StackBounded (B ^ (m + 1)) s →
      (encList encBits s).length ≤ s.length * (2 * B ^ (m + 1) + 4) := by
    intro s hs
    induction s with
    | nil => simp
    | cons w tl ih =>
        have hw := hs w List.mem_cons_self
        have htl := ih fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
        simp only [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons]
        nlinarith
  have hs_len : (encList encBits s_t).length ≤ cmds.length * (2 * B ^ (m + 1) + 4) :=
    (henc_stk s_t hstk_bnd).trans (Nat.mul_le_mul_right _ hstk_cnt)
  dsimp only [s_t] at hs_len
  simp only [encGridState, length_encPair]
  omega

/-! ### 5. Degree-(1,1) / Linear-Time Multi-Tape Transducer Proof for `gridMachineStep` -/

private def falseMapT : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem falseMapT_run : ∀ w : List Bool, falseMapT.run () w = w.map (fun _ ↦ false)
  | [] => rfl
  | _ :: tl => congrArg (false :: ·) (falseMapT_run tl)

private def matchWordT (target : List Bool) :
    Transducer Bool (Option (Fin (target.length + 1))) where
  q₀ := some ⟨0, Nat.succ_pos _⟩
  step q b :=
    match q with
    | none => (none, [])
    | some i =>
        if h : i.1 < target.length then
          (if target[i.1]'h == b then some ⟨i.1 + 1, Nat.succ_lt_succ h⟩ else none, [])
        else (none, [])
  final q := encBool (decide (q = some (Fin.last target.length)))
  length_step_le q _ := by
    cases q with
    | none => simp
    | some i => dsimp only; split_ifs <;> simp
  length_final_le _ := Nat.le_succ 1

@[simp]
private theorem matchWordT_q0 (target : List Bool) :
    (matchWordT target).q₀ = some ⟨0, Nat.succ_pos _⟩ := rfl

@[simp]
private theorem matchWordT_step_none (target : List Bool) (b : Bool) :
    (matchWordT target).step none b = (none, []) := rfl

@[simp]
private theorem matchWordT_step_some (target : List Bool) (i : Fin (target.length + 1))
    (b : Bool) :
    (matchWordT target).step (some i) b =
      if h : i.1 < target.length then
        (if target[i.1]'h == b then some ⟨i.1 + 1, Nat.succ_lt_succ h⟩ else none, [])
      else (none, []) := rfl

@[simp]
private theorem matchWordT_final (target : List Bool) (q : Option (Fin (target.length + 1))) :
    (matchWordT target).final q = encBool (decide (q = some (Fin.last target.length))) := rfl

private theorem matchWordT_run (target w : List Bool) :
    (matchWordT target).run (matchWordT target).q₀ w = encBool (decide (w = target)) := by
  have hnone : ∀ u : List Bool, (matchWordT target).run none u = encBool false := by
    intro u
    induction u with
    | nil => simp [Fin.last]
    | cons _ tl ih => simpa using ih
  have hsome : ∀ (u : List Bool) (i : Fin (target.length + 1)),
      (matchWordT target).run (some i) u = encBool (decide (u = target.drop i.1)) := by
    intro u
    induction u with
    | nil =>
        intro i
        rw [Transducer.run_nil, matchWordT_final]
        congr 1; apply decide_eq_decide.mpr
        constructor
        · intro hi
          have heq : i.1 = target.length := congrArg Fin.val (Option.some.inj hi)
          simp [heq]
        · intro hdrop
          have hlen : target.length - i.1 = 0 := by
            have := congrArg List.length hdrop.symm; simpa using this
          exact congrArg some (Fin.ext (by have := i.isLt; simp [Fin.last]; omega))
    | cons b tl ih =>
        intro i
        rw [Transducer.run_cons, matchWordT_step_some]
        by_cases hlt : i.1 < target.length
        · simp only [hlt, ↓reduceDIte, List.nil_append]
          have hdrop : target.drop i.1 = (target[i.1]'hlt) :: target.drop (i.1 + 1) :=
            List.drop_eq_getElem_cons hlt
          rw [hdrop]
          by_cases hbeq : (target[i.1]'hlt == b) = true
          · have hb : target[i.1]'hlt = b := beq_iff_eq.mp hbeq
            simp only [hbeq, ↓reduceIte]
            rw [ih ⟨i.1 + 1, Nat.succ_lt_succ hlt⟩]
            congr 1; apply decide_eq_decide.mpr
            simp [hb]
          · have hne : b ≠ target[i.1]'hlt := fun h ↦ hbeq (beq_iff_eq.mpr h.symm)
            have hbeqf : (target[i.1]'hlt == b) = false := Bool.eq_false_iff.mpr hbeq
            simp only [hbeqf, Bool.false_eq_true, ↓reduceIte]
            rw [hnone]
            congr 1
            exact (decide_eq_false (fun hc ↦ hne (List.cons.inj hc).1)).symm
        · have heq : i.1 = target.length := by have := i.isLt; omega
          simp only [hlt, ↓reduceDIte, List.nil_append]
          rw [heq, List.drop_length, hnone]
          rfl
  simpa using hsome w ⟨0, Nat.succ_pos _⟩

private theorem linDeg_natEqConst (c : ℕ) :
    ComputableInDegree (fun op : ℕ ↦ decide (op = c)) encNat encBool 1 1 :=
  ComputableInDegree.of_transducer (matchWordT (encNat c)) fun op ↦ by
    rw [matchWordT_run]
    congr 1
    exact decide_eq_decide.mpr encNat.injective.eq_iff.symm

private theorem linDeg_repBits :
    ∀ r : ℕ, ComputableInDegree (repBits r) encBits encBits 1 1
  | 0 => (ComputableInDegree.const ([] : List Bool)).mono
  | r + 1 => ComputableInDegree.id'.append (linDeg_repBits r) fun _ ↦ rfl

private theorem linDeg_repFalseBits :
    ∀ r : ℕ, ComputableInDegree (repFalseBits r) encBits encBits 1 1
  | 0 => (ComputableInDegree.const ([] : List Bool)).mono
  | r + 1 =>
      (ComputableInDegree.of_transducer (encIn := encBits) (encMid := encBits) falseMapT
        fun w ↦ (falseMapT_run w).symm).append (linDeg_repFalseBits r) fun _ ↦ rfl

private theorem linDeg_padZeroMSBBits (B : ℕ) :
    ComputableInDegree (padZeroMSBBits B) encBits encBits 1 1 :=
  ComputableInDegree.id'.append (linDeg_repFalseBits (B - 1)) fun _ ↦ rfl

private theorem linDeg_flatMapConst {ι : Type} (l : List ι) (F : ι → List Bool → List Bool)
    (hF : ∀ i ∈ l, ComputableInDegree (F i) encBits encBits 1 1) :
    ComputableInDegree (fun w ↦ l.flatMap (fun i ↦ F i w)) encBits encBits 1 1 := by
  induction l with
  | nil => exact (ComputableInDegree.const ([] : List Bool)).mono
  | cons i tl ih =>
      exact (hF i List.mem_cons_self).append
        (ih fun j hj ↦ hF j (List.mem_cons_of_mem _ hj)) fun _ ↦ rfl

private theorem linDeg_rotLeftBits {B : ℕ} (hB : 0 < B) :
    ComputableInDegree (rotLeftBits hB) encBits encBits 1 1 :=
  linDeg_flatMapConst (List.finRange B) _ fun c _ ↦
    ComputableInDegree.of_transducer (pickModT hB c) fun w ↦ by rw [pickModT_q0]; rfl

private theorem linDeg_blockPredT {B : ℕ} (hB : 0 < B) (pred : (Fin B → Bool) → Bool) :
    ComputableInDegree (fun w ↦ (blockPredT hB pred).run (blockPredT hB pred).q₀ w)
      encBits encBits 1 1 :=
  ComputableInDegree.of_transducer (blockPredT hB pred) fun _ ↦ rfl

private theorem linDeg_applyLSBToMSB {B : ℕ} (hB : 0 < B)
    (M : (Fin B → Bool) → (Fin B → Bool)) :
    ComputableInDegree (applyLSBToMSB hB M) encBits encBits 1 1 :=
  linDeg_flatMapConst (List.finRange B) _ fun cOut _ ↦
    linDeg_blockPredT hB (fun blk ↦ M blk cOut)

private theorem linDeg_mapTopStack {g : List Bool → List Bool}
    (hg : ComputableInDegree g encBits encBits 1 1) :
    ComputableInDegree
      (fun stk : List (List Bool) ↦ match stk with | w :: rest => g w :: rest | [] => [])
      (encList encBits) (encList encBits) 1 1 := by
  have hEmpty := ComputableInDegree.isEmpty (enc₁ := encBits) (enc := encList encBits)
  have hHead := ComputableInDegree.listHeadD encBits []
  have hTail := ComputableInDegree.listTail encBits
  have hCons := ComputableInDegree.cons encBits
  have hBranch : ComputableInDegree (fun x ↦ g (x.headD []) :: x.tail)
      (encList encBits) (encList encBits) 1 1 :=
    (hCons.comp ((hg.comp hHead).prod hTail)).mono
  have hNil : ComputableInDegree (fun _ : List (List Bool) ↦ ([] : List (List Bool)))
      (encList encBits) (encList encBits) 1 1 :=
    (ComputableInDegree.const ([] : List (List Bool))).mono
  exact (hEmpty.ite (hNil.restrict _) (hBranch.restrict _)).of_enc_eq fun stk ↦ by
    cases stk <;> rfl

/-- One step of `gridMachineStep` runs in linear time `O(|st|)` and linear charged workspace
`O(|st|)` on a deterministic multi-tape Turing machine. -/
theorem computableInO_gridMachineStep {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) :
    ComputableInO (gridMachineStep hB sigEquiv) encGridState encGridState
      (fun st ↦ (encGridState st).length) (fun st ↦ (encGridState st).length) := by
  have hBpos : 0 < B := by omega
  let noop := 10 + (4 + 4 * B)
  let encStk := encList encBits
  have hCmds := ComputableInDegree.fst (encList encNat) encStk
  have hStk := ComputableInDegree.snd (encList encNat) encStk
  have hOp : ComputableInDegree (fun st : List ℕ × List (List Bool) ↦ st.1.headD noop)
      encGridState encNat 1 1 :=
    ((ComputableInDegree.listHeadD encNat noop).comp hCmds).mono
  have hEmpty := ComputableInDegree.isEmpty (enc₁ := encBits) (enc := encStk)
  have hHead := ComputableInDegree.listHeadD encBits []
  have hTail := ComputableInDegree.listTail encBits
  have hCons := ComputableInDegree.cons encBits
  have hAct0 : ComputableInDegree (fun st : List ℕ × List (List Bool) ↦ [true] :: st.2)
      encGridState encStk 1 1 :=
    (hCons.comp (((ComputableInDegree.const [true]).mono (d' := 1) (e' := 1)).prod hStk)).mono
  have hAct1 : ComputableInDegree
      (fun st : List ℕ × List (List Bool) ↦
        match st.2 with | w :: rest => padZeroMSBBits B w :: rest | [] => [])
      encGridState encStk 1 1 :=
    ((linDeg_mapTopStack (linDeg_padZeroMSBBits B)).comp hStk).mono
  have hAct2 : ComputableInDegree
      (fun st : List ℕ × List (List Bool) ↦
        match st.2 with | w :: rest => rotLeftBits hBpos w :: rest | [] => [])
      encGridState encStk 1 1 :=
    ((linDeg_mapTopStack (linDeg_rotLeftBits hBpos)).comp hStk).mono
  have hAct3 : ComputableInDegree
      (fun st : List ℕ × List (List Bool) ↦
        match st.2 with | w :: rest => w :: w :: rest | [] => [])
      encGridState encStk 1 1 := by
    have hNil : ComputableInDegree (fun _ : List (List Bool) ↦ ([] : List (List Bool)))
        encStk encStk 1 1 :=
      (ComputableInDegree.const ([] : List (List Bool))).mono
    have hBr : ComputableInDegree (fun stk : List (List Bool) ↦ stk.headD [] :: stk)
        encStk encStk 1 1 :=
      (hCons.comp (hHead.prod .id')).mono
    have hDup : ComputableInDegree
        (fun stk : List (List Bool) ↦
          if stk.isEmpty then ([] : List (List Bool)) else stk.headD [] :: stk)
        encStk encStk 1 1 :=
      (hEmpty.ite (hNil.restrict _) (hBr.restrict _)).mono
    exact ((hDup.comp hStk).mono).of_enc_eq fun ⟨_, stk⟩ ↦ by cases stk <;> rfl
  have hAct4 : ComputableInDegree
      (fun st : List ℕ × List (List Bool) ↦
        match st.2 with | w₁ :: w₂ :: rest => w₂ :: w₁ :: rest | _ => st.2)
      encGridState encStk 1 1 := by
    have hHead2 : ComputableInDegree (fun stk : List (List Bool) ↦ stk.tail.headD [])
        encStk encBits 1 1 := (hHead.comp hTail).mono
    have hTail2 : ComputableInDegree (fun stk : List (List Bool) ↦ stk.tail.tail)
        encStk encStk 1 1 := (hTail.comp hTail).mono
    have hEmpty2 : ComputableInDegree (fun stk : List (List Bool) ↦ stk.tail.isEmpty)
        encStk encBool 1 1 := (hEmpty.comp hTail).mono
    have hSwp : ComputableInDegree
        (fun stk : List (List Bool) ↦ stk.tail.headD [] :: stk.headD [] :: stk.tail.tail)
        encStk encStk 1 1 :=
      (hCons.comp (hHead2.prod ((hCons.comp (hHead.prod hTail2)).mono (d' := 1) (e' := 1)))).mono
    have hInner : ComputableInDegree _ encStk encStk 1 1 :=
      (hEmpty2.ite (ComputableInDegree.id'.restrict _) (hSwp.restrict _)).mono
    have hOuter : ComputableInDegree _ encStk encStk 1 1 :=
      (hEmpty.ite (ComputableInDegree.id'.restrict _) (hInner.restrict _)).mono
    exact ((hOuter.comp hStk).mono).of_enc_eq fun ⟨_, stk⟩ ↦ by
      rcases stk with _ | ⟨_, _ | _⟩ <;> rfl
  have hAct5 : ComputableInDegree
      (fun st : List ℕ × List (List Bool) ↦
        match st.2 with | w₂ :: w₁ :: rest => (w₁ ++ repBits (B - 1) w₂) :: rest | _ => st.2)
      encGridState encStk 1 1 := by
    have hHead2 : ComputableInDegree (fun stk : List (List Bool) ↦ stk.tail.headD [])
        encStk encBits 1 1 := (hHead.comp hTail).mono
    have hTail2 : ComputableInDegree (fun stk : List (List Bool) ↦ stk.tail.tail)
        encStk encStk 1 1 := (hTail.comp hTail).mono
    have hEmpty2 : ComputableInDegree (fun stk : List (List Bool) ↦ stk.tail.isEmpty)
        encStk encBool 1 1 := (hEmpty.comp hTail).mono
    have hCatWord : ComputableInDegree
        (fun stk : List (List Bool) ↦ (stk.tail.headD []) ++ repBits (B - 1) (stk.headD []))
        encStk encBits 1 1 :=
      (hHead2.append
        (((linDeg_repBits (B - 1)).comp hHead).mono (d' := 1) (e' := 1)) fun _ ↦ rfl).mono
    have hCat : ComputableInDegree _ encStk encStk 1 1 :=
      (hCons.comp (hCatWord.prod hTail2)).mono
    have hInner : ComputableInDegree _ encStk encStk 1 1 :=
      (hEmpty2.ite (ComputableInDegree.id'.restrict _) (hCat.restrict _)).mono
    have hOuter : ComputableInDegree _ encStk encStk 1 1 :=
      (hEmpty.ite (ComputableInDegree.id'.restrict _) (hInner.restrict _)).mono
    exact ((hOuter.comp hStk).mono).of_enc_eq fun ⟨_, stk⟩ ↦ by
      rcases stk with _ | ⟨_, _ | _⟩ <;> rfl
  have hAct6 : ComputableInDegree
      (fun st : List ℕ × List (List Bool) ↦
        match st.2 with
        | w :: rest =>
            let pAnd : (Fin B → Bool) → Bool := fun blk ↦ blk ⟨0, hBpos⟩ && blk ⟨1, hB⟩
            (blockPredT hBpos pAnd).run (blockPredT hBpos pAnd).q₀ w :: rest
        | [] => [])
      encGridState encStk 1 1 :=
    ((linDeg_mapTopStack
      (linDeg_blockPredT hBpos fun blk ↦ blk ⟨0, hBpos⟩ && blk ⟨1, hB⟩)).comp hStk).mono
  have hAct7 : ComputableInDegree
      (fun st : List ℕ × List (List Bool) ↦
        match st.2 with
        | w :: rest =>
            let pOr : (Fin B → Bool) → Bool := fun blk ↦ blk ⟨0, hBpos⟩ || blk ⟨1, hB⟩
            (blockPredT hBpos pOr).run (blockPredT hBpos pOr).q₀ w :: rest
        | [] => [])
      encGridState encStk 1 1 :=
    ((linDeg_mapTopStack
      (linDeg_blockPredT hBpos fun blk ↦ blk ⟨0, hBpos⟩ || blk ⟨1, hB⟩)).comp hStk).mono
  -- Fold finite opcode dispatch over `10 .. 10 + (4 + 4*B) - 1`, then `0..7`
  have hFnTable : ∀ k ≤ 4 + 4 * B,
      ComputableInDegree
        (fun st : List ℕ × List (List Bool) ↦
          let op := st.1.headD noop
          if 10 + (4 + 4 * B - k) ≤ op ∧ op < 10 + (4 + 4 * B) then
            match st.2 with
            | w :: rest => applyLSBToMSB hBpos (coordFn hB sigEquiv (op - 10)) w :: rest
            | [] => []
          else st.2)
        encGridState encStk 1 1 := by
    intro k
    induction k with
    | zero =>
        intro _
        exact hStk.of_enc_eq fun st ↦ by
          dsimp only
          split_ifs with hbad
          · omega
          · rfl
    | succ k ih =>
        intro hk
        let code := 10 + (4 + 4 * B - (k + 1))
        have hTest : ComputableInDegree
            (fun st : List ℕ × List (List Bool) ↦ decide (st.1.headD noop = code))
            encGridState encBool 1 1 :=
          ((linDeg_natEqConst code).comp hOp).mono
        have hHere : ComputableInDegree
            (fun st : List ℕ × List (List Bool) ↦
              match st.2 with
              | w :: rest => applyLSBToMSB hBpos (coordFn hB sigEquiv (code - 10)) w :: rest
              | [] => [])
            encGridState encStk 1 1 :=
          ((linDeg_mapTopStack
            (linDeg_applyLSBToMSB hBpos (coordFn hB sigEquiv (code - 10)))).comp hStk).mono
        have hStep : ComputableInDegree _ encGridState encStk 1 1 :=
          (hTest.ite (hHere.restrict _) ((ih (by omega)).restrict _)).mono
        refine hStep.of_enc_eq fun st ↦ ?_
        by_cases heq : st.1.headD noop = code
        · have hd : decide (st.1.headD noop = code) = true := decide_eq_true heq
          have hlt : 10 + (4 + 4 * B - (k + 1)) ≤ st.1.headD noop ∧
              st.1.headD noop < 10 + (4 + 4 * B) := by
            dsimp [code] at heq; omega
          dsimp only
          rw [hd]
          simp only [↓reduceIte]
          split_ifs
          rw [heq]
        · have hd : decide (st.1.headD noop = code) = false := decide_eq_false heq
          have hiff : (10 + (4 + 4 * B - (k + 1)) ≤ st.1.headD noop ∧
                st.1.headD noop < 10 + (4 + 4 * B)) =
              (10 + (4 + 4 * B - k) ≤ st.1.headD noop ∧
                st.1.headD noop < 10 + (4 + 4 * B)) :=
            propext (by dsimp [code] at heq; omega)
          dsimp only
          rw [hd]
          simp only [Bool.false_eq_true, ↓reduceIte, hiff]
  have hBase : ComputableInDegree
      (fun st : List ℕ × List (List Bool) ↦
        let op := st.1.headD noop
        if 10 ≤ op ∧ op < 10 + (4 + 4 * B) then
          match st.2 with
          | w :: rest => applyLSBToMSB hBpos (coordFn hB sigEquiv (op - 10)) w :: rest
          | [] => []
        else st.2)
      encGridState encStk 1 1 :=
    (hFnTable (4 + 4 * B) le_rfl).of_enc_eq fun st ↦ by
      dsimp only
      rw [Nat.sub_self, Nat.add_zero]
  let branchIf (c : ℕ) {f g : List ℕ × List (List Bool) → List (List Bool)}
      (hf : ComputableInDegree f encGridState encStk 1 1)
      (hg : ComputableInDegree g encGridState encStk 1 1) :
      ComputableInDegree
        (fun st ↦ if st.1.headD noop = c then f st else g st) encGridState encStk 1 1 := by
    have hCond : ComputableInDegree
        (fun st : List ℕ × List (List Bool) ↦ decide (st.1.headD noop = c))
        encGridState encBool 1 1 := ((linDeg_natEqConst c).comp hOp).mono
    have hComb : ComputableInDegree _ encGridState encStk 1 1 :=
      (hCond.ite (hf.restrict _) (hg.restrict _)).mono
    refine hComb.of_enc_eq fun st ↦ ?_
    by_cases h : st.1.headD noop = c
    · have hd : decide (st.1.headD noop = c) = true := decide_eq_true h
      rw [hd]
      simp only [↓reduceIte]
      split_ifs
      rfl
    · have hd : decide (st.1.headD noop = c) = false := decide_eq_false h
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      rfl
  have hExec :=
    branchIf 0 hAct0
      (branchIf 1 hAct1
        (branchIf 2 hAct2
          (branchIf 3 hAct3
            (branchIf 4 hAct4
              (branchIf 5 hAct5
                (branchIf 6 hAct6
                  (branchIf 7 hAct7 hBase)))))))
  have hTailCmds : ComputableInDegree
      (fun st : List ℕ × List (List Bool) ↦ st.1.tail) encGridState (encList encNat) 1 1 :=
    ((ComputableInDegree.listTail encNat).comp hCmds).mono
  have hStepDeg : ComputableInDegree (gridMachineStep hB sigEquiv) encGridState encGridState 1 1 :=
    ((hTailCmds.prod hExec).mono).of_enc_eq fun _ ↦ rfl
  exact hStepDeg.inO_one

end GridVM

end Papers.arxiv_2210_06845
