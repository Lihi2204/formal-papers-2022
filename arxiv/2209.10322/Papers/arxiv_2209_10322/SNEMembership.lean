module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.PathMembership
public import CslibFrontier.Computability.Complexity.Classes.Alternation.GuessVerify
public import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen

/-!
# Algorithm `Algo:emptymulti`: `SNE ∈ AP` and `SNE ∈ PSPACE`

Formalizes the Strategy Non-Emptiness decision problem `SNE` (Section 5 of `arXiv:2209.10322`)
and proves that Algorithm 1 (`Algo:emptymulti`, Lemma `main.tex:964-966`) places `SNE` in
alternating polynomial time `AP`, and hence in `PSPACE` via `AP ⊆ PSPACE`:

## Main definitions

* `Papers.arxiv_2209_10322.SNEInstance`, `Papers.arxiv_2209_10322.encSNEInstance`,
  `Papers.arxiv_2209_10322.SNE`: concrete instances and decision problem for Strategy
  Non-Emptiness.
* `Papers.arxiv_2209_10322.sneVerifier`: polynomial-time alternating game verifier implementing
  Algorithm `Algo:emptymulti`.

## Main results

* `Papers.arxiv_2209_10322.isGameVerifier_sneVerifier`,
  `Papers.arxiv_2209_10322.computableInPolyTime_sneVerifier`: correctness and polynomial-time
  computability of `sneVerifier`.
* `Papers.arxiv_2209_10322.SNE_mem_AP`: Lemma `main.tex:964-966` (`SNE ∈ AP`).
* `Papers.arxiv_2209_10322.SNE_mem_PSPACE`: `SNE ∈ PSPACE` (upper bound for Theorem `thm:sne`).
-/

public section

namespace Papers.arxiv_2209_10322

open Turing.MultiTapeTM Cslib.Complexity Cslib.Complexity.GeneralizedGeography

/-! ### Strategy Non-Emptiness (`SNE`) instances and problem -/

section SNEProblem

/-- An instance of the Strategy Non-Emptiness problem `SNE`: a concrete finite concurrent game
arena `arena` and an attack tree `tree`. -/
@[ext]
structure SNEInstance : Type where
  /-- Concrete concurrent game arena `G`. -/
  arena : ConcreteGameArena
  /-- Attack tree `τ`. -/
  tree : AttackTree ℕ
  deriving DecidableEq

/-- Standard binary encoding of `SNEInstance`. -/
def encSNEInstance : SNEInstance ↪ List Bool :=
  (⟨fun x => (x.arena, x.tree), fun a b h => by
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]⟩ : SNEInstance ↪ ConcreteGameArena × AttackTree ℕ).trans
    (encPair encConcreteGameArena encAttackTree)

/-- Explicit formula for `encSNEInstance`. -/
theorem encSNEInstance_apply (x : SNEInstance) :
    encSNEInstance x = encPair encConcreteGameArena encAttackTree (x.arena, x.tree) := by rfl

/-- The **Strategy Non-Emptiness problem `SNE`** (Section 5 of `arXiv:2209.10322`):
`(G, τ) ∈ SNE` iff `Strat_G(τ) ≠ ∅`. -/
@[expose]
def SNE : Set SNEInstance :=
  {x | (strategySemantics x.arena.toGameArena x.tree).Nonempty}

/-- Membership characterization of `SNE`. -/
theorem mem_SNE (x : SNEInstance) :
    x ∈ SNE ↔ (strategySemantics x.arena.toGameArena x.tree).Nonempty := Iff.rfl

end SNEProblem

/-! ### Alternating polynomial-time game verifier (`Algo:emptymulti`) -/

section SNEVerifier

/-- Block width `B` sufficient to select an initial position (`< |Pos|`), an Attacker choice
(`0` for break or `a₁ + 1` for action `a₁ ∈ Act₁`), or a Defender reply (`a₂ ∈ Act₂`). -/
@[expose]
def sneBlockWidth (x : SNEInstance) : ℕ :=
  max x.arena.val.length (max (x.arena.numAct₁ + 2) (x.arena.numAct₂ + 1))

/-- Step budget `|Pos| × numLeaves(τ) - 1` matching Algorithm `Algo:emptymulti` and
`strategySemantics_nonempty_iff_winningGame`. -/
@[expose]
def sneSteps (x : SNEInstance) : ℕ :=
  x.arena.val.length * x.tree.numLeaves - 1

/-- Replay state during Algorithm `Algo:emptymulti`: `(attackerTurn, stopped, pendingAct₁, revHist)`
where `revHist` stores the history in reverse order (current position at the head). -/
abbrev SNEPlay : Type := Bool × Bool × ℕ × List ℕ

/-- One block of `2 * B` single-bit moves in Algorithm `Algo:emptymulti`. When `stopped = true`
the history stays frozen; on an Attacker block `c = 0` triggers break (`stopped := true`) and
`c ≥ 1` selects action `min (c - 1) G.numAct₁`; on a Defender block `min c G.numAct₂` is chosen
and the resulting successor position is prepended to `revHist`. -/
def sneStep (G : ConcreteGameArena) (B : ℕ) (st : SNEPlay) (blk : List Bool) : SNEPlay :=
  let atkTurn := st.1
  let stopped := st.2.1
  let a₁ := st.2.2.1
  let revHist := st.2.2.2
  if stopped then
    (!atkTurn, true, a₁, revHist)
  else
    let c := choice (moverBits B atkTurn blk)
    if atkTurn then
      if c == 0 then
        (false, true, 0, revHist)
      else
        (false, false, min (c - 1) G.numAct₁, revHist)
    else
      let a₂ := min c G.numAct₂
      let u := G.stepPos (revHist.headD 0) a₁ a₂
      (true, false, 0, u :: revHist)

/-- Game verifier for `SNE` implementing Algorithm `Algo:emptymulti`: block `0` selects the
initial position `v₀`, followed by `2 * sneSteps x` alternating Attacker/Defender blocks, ending
with the polynomial-time path-membership check `evalPathDP`. -/
def sneVerifier (p : SNEInstance × List Bool) : Bool :=
  let x := p.1
  let z := p.2
  if x.arena.val.isEmpty then
    false
  else
    let B := sneBlockWidth x
    let v₀ := min (choice (moverBits B true (z.take (2 * B)))) (x.arena.val.length - 1)
    let init : SNEPlay := (true, false, 0, [v₀])
    let final := (blocks B (2 * sneSteps x) (z.drop (2 * B))).foldl (sneStep x.arena B) init
    evalPathDP x.arena.val final.2.2.2.reverse x.tree

/-! ### Correctness of `sneVerifier` -/

private def sneIndicator (B i : ℕ) : List Bool :=
  List.replicate i false ++ true :: List.replicate (B - i - 1) false

private theorem length_sneIndicator {B i : ℕ} (h : i < B) : (sneIndicator B i).length = B := by
  simp only [sneIndicator, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem choice_sneIndicator (B i : ℕ) : choice (sneIndicator B i) = i := by
  rw [choice, sneIndicator, List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self]
  simp

private theorem moverBits_take_eq (B : ℕ) (first : Bool) (z : List Bool) :
    moverBits B first (z.take (2 * B)) = moverBits B first z := by
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by split <;> omega)]

private theorem blocks_succ_eq (B R : ℕ) (z : List Bool) :
    blocks B (R + 1) z = z.take (2 * B) :: blocks B R (z.drop (2 * B)) := by
  simp only [blocks, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
    List.drop_zero]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.drop_drop, Nat.succ_eq_add_one]
  congr 2
  ring

private theorem blocks_take_eq (B R : ℕ) (z : List Bool) :
    blocks B R (z.take (2 * B * R)) = blocks B R z := by
  refine List.map_congr_left fun r hr => ?_
  rw [List.mem_range] at hr
  rw [List.drop_take, List.take_take]
  congr 1
  have : 2 * B * r + 2 * B ≤ 2 * B * R := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hr
  omega

private theorem foldl_sneStep_stopped (G : ConcreteGameArena) (B : ℕ) :
    ∀ (bs : List (List Bool)) (atk : Bool) (a₁ : ℕ) (revHist : List ℕ),
      (bs.foldl (sneStep G B) (atk, true, a₁, revHist)).2.2.2 = revHist
  | [], _, _, _ => rfl
  | _ :: bs, atk, a₁, revHist => by
    simp only [List.foldl_cons, sneStep, ↓reduceIte]
    exact foldl_sneStep_stopped G B bs (!atk) a₁ revHist

private theorem exists_min_choice_iff {B n : ℕ} (hpos : 0 < n) (hB : n ≤ B) {P : Fin n → Prop} :
    (∃ x : List Bool, x.length = B ∧ P ⟨min (choice x) (n - 1), by omega⟩) ↔
      ∃ v : Fin n, P v := by
  constructor
  · rintro ⟨x, -, hP⟩
    exact ⟨⟨min (choice x) (n - 1), by omega⟩, hP⟩
  · rintro ⟨v, hP⟩
    refine ⟨sneIndicator B v.val, length_sneIndicator (by omega), ?_⟩
    have hmin : min (choice (sneIndicator B v.val)) (n - 1) = v.val := by
      rw [choice_sneIndicator]
      omega
    have hfin : (⟨min (choice (sneIndicator B v.val)) (n - 1), by omega⟩ : Fin n) = v :=
      Fin.ext hmin
    rwa [hfin]

private theorem forall_min_choice_iff {B n : ℕ} (hpos : 0 < n) (hB : n ≤ B) {P : Fin n → Prop} :
    (∀ y : List Bool, y.length = B → P ⟨min (choice y) (n - 1), by omega⟩) ↔
      ∀ v : Fin n, P v := by
  have h := not_iff_not.mpr (exists_min_choice_iff hpos hB (P := fun v => ¬P v))
  simpa only [not_exists, not_and, Classical.not_not] using h

private theorem liftPath_append_singleton (n : ℕ) (π : List ℕ) (u : ℕ)
    (h : ∀ s ∈ π ++ [u], s < n) (hπ : ∀ s ∈ π, s < n) (hu : u < n) :
    liftPath n (π ++ [u]) h = liftPath n π hπ ++ [⟨u, hu⟩] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    apply Fin.ext
    rw [getElem_liftPath]
    by_cases hi : i < π.length
    · rw [List.getElem_append_left hi, List.getElem_append_left (by simp [hi]), getElem_liftPath]
    · have hieq : i = π.length := by
        simp only [length_liftPath, List.length_append, List.length_singleton] at hi₁
        omega
      subst hieq
      simp [List.getElem_append_right (le_refl _)]

private theorem alternation_sneSteps (G : ConcreteGameArena) (τ : AttackTree ℕ) (B : ℕ)
    (hpos : 0 < G.val.length) (hB₁ : G.numAct₁ + 2 ≤ B) (hB₂ : G.numAct₂ + 1 ≤ B) :
    ∀ (k : ℕ) (revHist : List ℕ) (_hne : revHist ≠ [])
      (hbound : ∀ s ∈ revHist.reverse, s < G.val.length)
      (_hpath : G.toGameArena.toTransitionSystem.IsPath
        (liftPath G.val.length revHist.reverse hbound)),
      Alternation true (List.replicate (2 * B * (2 * k)) 1) (fun z =>
          evalPathDP G.val
            ((blocks B (2 * k) z).foldl (sneStep G B) (true, false, 0, revHist)).2.2.2.reverse τ =
            true) ↔
        WinningGame G.toGameArena τ k (liftPath G.val.length revHist.reverse hbound)
  | 0, revHist, _, hbound, hpath => by
    simp only [Nat.mul_zero, List.replicate_zero, alternation_nil, blocks, List.range_zero,
      List.map_nil, List.foldl_nil, WinningGame, arenaPathSemantics]
    exact evalPathDP_eq_true_iff G.val G.toGameArena.toTransitionSystem (fun _ => rfl)
      revHist.reverse hbound hpath τ
  | k + 1, revHist, hne, hbound, hpath => by
    have hsplit : 2 * B * (2 * (k + 1)) = 2 * B + (2 * B + 2 * B * (2 * k)) := by ring
    rw [hsplit, List.replicate_add, List.replicate_add]
    have hstep1 (z : List Bool) :
        ((blocks B (2 * (k + 1)) z).foldl (sneStep G B) (true, false, 0, revHist)).2.2.2 =
          ((blocks B (2 * k) ((z.drop (2 * B)).drop (2 * B))).foldl (sneStep G B)
            (sneStep G B
              (sneStep G B (true, false, 0, revHist) (z.take (2 * B)))
              ((z.drop (2 * B)).take (2 * B)))).2.2.2 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, blocks_succ_eq, List.foldl_cons,
        blocks_succ_eq, List.foldl_cons]
    have hcongr1 : Alternation true
        (List.replicate (2 * B) 1 ++
          (List.replicate (2 * B) 1 ++ List.replicate (2 * B * (2 * k)) 1))
        (fun z => evalPathDP G.val
          ((blocks B (2 * (k + 1)) z).foldl (sneStep G B) (true, false, 0, revHist)).2.2.2.reverse τ
            = true) ↔
        Alternation true
          (List.replicate (2 * B) 1 ++
            (List.replicate (2 * B) 1 ++ List.replicate (2 * B * (2 * k)) 1))
          (fun z =>
            let x := moverBits B true z
            let z1 := z.drop (2 * B)
            if choice x == 0 then
              evalPathDP G.val revHist.reverse τ = true
            else
              let a₁ := min (choice x - 1) G.numAct₁
              let y := moverBits B false z1
              let a₂ := min (choice y) G.numAct₂
              let u := G.stepPos (revHist.headD 0) a₁ a₂
              evalPathDP G.val
                ((blocks B (2 * k) (z1.drop (2 * B))).foldl (sneStep G B)
                  (true, false, 0, u :: revHist)).2.2.2.reverse τ = true) := by
      refine alternation_congr fun z => ?_
      rw [hstep1 z]
      by_cases hc : (choice (moverBits B true z) == 0) = true
      · simp only [sneStep, Bool.false_eq_true, ↓reduceIte, moverBits_take_eq, hc,
          foldl_sneStep_stopped]
      · simp only [sneStep, Bool.false_eq_true, ↓reduceIte, moverBits_take_eq, hc]
    rw [hcongr1]
    rw [alternation_moverBits_true (F := fun x z1 =>
      if choice x == 0 then
        evalPathDP G.val revHist.reverse τ = true
      else
        let a₁ := min (choice x - 1) G.numAct₁
        let y := moverBits B false z1
        let a₂ := min (choice y) G.numAct₂
        let u := G.stepPos (revHist.headD 0) a₁ a₂
        evalPathDP G.val
          ((blocks B (2 * k) (z1.drop (2 * B))).foldl (sneStep G B)
            (true, false, 0, u :: revHist)).2.2.2.reverse τ = true)]
    have hinner (x : List Bool) :
        Alternation true (List.replicate (2 * B) 1 ++ List.replicate (2 * B * (2 * k)) 1) (fun z1 =>
          if choice x == 0 then
            evalPathDP G.val revHist.reverse τ = true
          else
            let a₁ := min (choice x - 1) G.numAct₁
            let y := moverBits B false z1
            let a₂ := min (choice y) G.numAct₂
            let u := G.stepPos (revHist.headD 0) a₁ a₂
            evalPathDP G.val
              ((blocks B (2 * k) (z1.drop (2 * B))).foldl (sneStep G B)
                (true, false, 0, u :: revHist)).2.2.2.reverse τ = true) ↔
        if choice x = 0 then
          liftPath G.val.length revHist.reverse hbound ∈ arenaPathSemantics G.toGameArena τ
        else
          let a₁ : Fin (G.numAct₁ + 1) := ⟨min (choice x - 1) G.numAct₁, by omega⟩
          ∀ a₂ : Fin (G.numAct₂ + 1),
            ∃ hneL : liftPath G.val.length revHist.reverse hbound ≠ [],
              WinningGame G.toGameArena τ k
                (liftPath G.val.length revHist.reverse hbound ++
                  [G.toGameArena.trans
                    ((liftPath G.val.length revHist.reverse hbound).getLast hneL) a₁ a₂]) := by
      by_cases hc : choice x = 0
      · simp only [hc, beq_self_eq_true, ↓reduceIte, alternation_const]
        exact evalPathDP_eq_true_iff G.val G.toGameArena.toTransitionSystem (fun _ => rfl)
          revHist.reverse hbound hpath τ
      · simp only [beq_iff_eq, hc, ↓reduceIte]
        rw [alternation_moverBits_false (F := fun y rest =>
          let a₁ := min (choice x - 1) G.numAct₁
          let a₂ := min (choice y) G.numAct₂
          let u := G.stepPos (revHist.headD 0) a₁ a₂
          evalPathDP G.val
            ((blocks B (2 * k) rest).foldl (sneStep G B)
              (true, false, 0, u :: revHist)).2.2.2.reverse τ = true)]
        have hstep_ih : ∀ (a₂ : Fin (G.numAct₂ + 1)),
            let a₁ : Fin (G.numAct₁ + 1) := ⟨min (choice x - 1) G.numAct₁, by omega⟩
            let u := G.stepPos (revHist.headD 0) a₁.val a₂.val
            Alternation true (List.replicate (2 * B * (2 * k)) 1) (fun rest =>
              evalPathDP G.val
                ((blocks B (2 * k) rest).foldl (sneStep G B)
                  (true, false, 0, u :: revHist)).2.2.2.reverse τ = true) ↔
            ∃ hneL : liftPath G.val.length revHist.reverse hbound ≠ [],
              WinningGame G.toGameArena τ k
                (liftPath G.val.length revHist.reverse hbound ++
                  [G.toGameArena.trans
                    ((liftPath G.val.length revHist.reverse hbound).getLast hneL) a₁ a₂]) := by
          intro a₂
          set a₁ : Fin (G.numAct₁ + 1) := ⟨min (choice x - 1) G.numAct₁, by omega⟩
          set u := G.stepPos (revHist.headD 0) a₁.val a₂.val
          have hu_lt : u < G.val.length := G.stepPos_lt hpos _ _ _
          have hbound' : ∀ s ∈ (u :: revHist).reverse, s < G.val.length := by
            intro s hs
            simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at hs
            rcases hs with hs | rfl
            · exact hbound s hs
            · exact hu_lt
          have hneL : liftPath G.val.length revHist.reverse hbound ≠ [] := by
            simp [hne]
          have hlast_val :
              ((liftPath G.val.length revHist.reverse hbound).getLast hneL).val =
                revHist.headD 0 := by
            cases revHist with
            | nil => exact (hne rfl).elim
            | cons hd tl =>
              rw [List.getLast_eq_getElem, getElem_liftPath]
              simp only [List.reverse_cons, List.headD_cons, length_liftPath, List.length_append,
                List.length_reverse, List.length_singleton, Nat.add_sub_cancel]
              simp
          have htrans_eq :
              G.toGameArena.trans ((liftPath G.val.length revHist.reverse hbound).getLast hneL)
                a₁ a₂ = ⟨u, hu_lt⟩ := by
            apply Fin.ext
            simp only [ConcreteGameArena.toGameArena_trans_val, hlast_val, u]
          have hlift_eq : liftPath G.val.length (u :: revHist).reverse hbound' =
              liftPath G.val.length revHist.reverse hbound ++
                [G.toGameArena.trans
                  ((liftPath G.val.length revHist.reverse hbound).getLast hneL) a₁ a₂] := by
            rw [htrans_eq]
            simpa only [List.reverse_cons] using
              liftPath_append_singleton G.val.length revHist.reverse u
                (by simpa only [List.reverse_cons] using hbound') hbound hu_lt
          have hpath' : G.toGameArena.toTransitionSystem.IsPath
              (liftPath G.val.length (u :: revHist).reverse hbound') := by
            rw [hlift_eq]
            exact hpath.append_singleton ⟨a₁, a₂, rfl⟩
          dsimp only
          rw [alternation_sneSteps G τ B hpos hB₁ hB₂ k (u :: revHist) (List.cons_ne_nil _ _)
            hbound' hpath', hlift_eq]
          exact ⟨fun h => ⟨hneL, h⟩, fun ⟨_, h⟩ => h⟩
        have hforall := forall_min_choice_iff (B := B) (n := G.numAct₂ + 1) (Nat.succ_pos _) hB₂
          (P := fun a₂ : Fin (G.numAct₂ + 1) =>
            ∃ hneL : liftPath G.val.length revHist.reverse hbound ≠ [],
              WinningGame G.toGameArena τ k
                (liftPath G.val.length revHist.reverse hbound ++
                  [G.toGameArena.trans
                    ((liftPath G.val.length revHist.reverse hbound).getLast hneL)
                    ⟨min (choice x - 1) G.numAct₁, by omega⟩ a₂]))
        rw [← hforall]
        refine forall_congr' fun y => imp_congr_right fun _ => ?_
        simpa only [Nat.add_sub_cancel] using hstep_ih ⟨min (choice y) G.numAct₂, by omega⟩
    simp only [hinner, winningGame_succ]
    constructor
    · rintro ⟨x, -, hx⟩
      by_cases hc : choice x = 0
      · exact Or.inl (by simpa [hc] using hx)
      · exact Or.inr ⟨⟨min (choice x - 1) G.numAct₁, by omega⟩, by simpa [hc] using hx⟩
    · rintro (hsem | ⟨a₁, ha₁⟩)
      · refine ⟨sneIndicator B 0, length_sneIndicator (by omega), ?_⟩
        simpa [choice_sneIndicator] using hsem
      · refine ⟨sneIndicator B (a₁.val + 1), length_sneIndicator (by omega), ?_⟩
        have hc : choice (sneIndicator B (a₁.val + 1)) = a₁.val + 1 := choice_sneIndicator B _
        have hfin : (⟨min (a₁.val + 1 - 1) G.numAct₁, by omega⟩ : Fin (G.numAct₁ + 1)) = a₁ :=
          Fin.ext (by dsimp only; omega)
        simp only [hc, Nat.succ_ne_zero, ↓reduceIte, hfin]
        exact ha₁

/-- Input-length bounds for `SNEInstance` components. -/
private theorem sne_component_bounds (x : SNEInstance) :
    x.arena.val.length ≤ (encSNEInstance x).length ∧
      x.arena.numAct₁ ≤ (encSNEInstance x).length ∧
      x.arena.numAct₂ ≤ (encSNEInstance x).length ∧
      x.tree.numLeaves ≤ (encSNEInstance x).length := by
  have h1 : x.arena.val.length ≤ (encList (encList encNat) x.arena.val).length :=
    length_le_length_encList _ _
  have h2 : x.arena.numAct₁ = (encUnary x.arena.numAct₁).length := by simp
  have h3 : x.arena.numAct₂ = (encUnary x.arena.numAct₂).length := by simp
  have h4 : x.tree.numLeaves ≤ (encAttackTree x.tree).length :=
    AttackTree.numLeaves_le_length_enc x.tree
  have hL : (encConcreteGameArena x.arena).length ≤ (encSNEInstance x).length := by
    rw [encSNEInstance_apply]
    exact length_le_encPair_left encConcreteGameArena encAttackTree (x.arena, x.tree)
  have hR : (encAttackTree x.tree).length ≤ (encSNEInstance x).length := by
    rw [encSNEInstance_apply]
    exact length_le_encPair_right encConcreteGameArena encAttackTree (x.arena, x.tree)
  have hG := congrArg List.length (encConcreteGameArena_apply x.arena)
  simp only [length_encPair] at hG
  omega

/-- **`sneVerifier` is a sound and complete game verifier for `SNE`**, using
`2 * (4 * (n + 2) ^ 3)` alternating single-bit moves on instances of encoded length `n`. -/
theorem isGameVerifier_sneVerifier :
    IsGameVerifier encSNEInstance (Polynomial.C 4 * (Polynomial.X + 2) ^ 3) sneVerifier SNE := by
  intro x
  obtain ⟨hV, hA₁, hA₂, hL⟩ := sne_component_bounds x
  set n := (encSNEInstance x).length
  by_cases hemp : x.arena.val.isEmpty = true
  · have hzero : x.arena.val.length = 0 := by
      cases h : x.arena.val with
      | nil => rfl
      | cons _ _ => simp [h] at hemp
    have hnot : x ∉ SNE := by
      intro hne
      obtain ⟨v, -⟩ :=
        (strategySemantics_nonempty_iff_winningGame x.arena.toGameArena x.tree).mp hne
      exact Nat.not_lt_zero v.val (hzero ▸ v.isLt)
    have hVfalse : ∀ w, sneVerifier (x, w) = false := fun w => by simp [sneVerifier, hemp]
    simp only [hnot, hVfalse, Bool.false_eq_true, alternation_const]
  · have hpos : 0 < x.arena.val.length := by
      cases h : x.arena.val with
      | nil => simp [h] at hemp
      | cons _ _ => simp
    set B := sneBlockWidth x
    set K := sneSteps x
    have hB_le : B ≤ n + 2 := by
      simp only [B, sneBlockWidth]
      omega
    have hK_le : K ≤ n * n := by
      have hmul : x.arena.val.length * x.tree.numLeaves ≤ n * n := Nat.mul_le_mul hV hL
      change x.arena.val.length * x.tree.numLeaves - 1 ≤ n * n
      omega
    have hmoves_le : 2 * B * (1 + 2 * K) ≤
        2 * (Polynomial.C 4 * (Polynomial.X + 2) ^ 3 : Polynomial ℕ).eval n := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      have h1 : 1 + 2 * K ≤ 4 * (n + 2) ^ 2 := by nlinarith
      have h2 : B * (1 + 2 * K) ≤ (n + 2) * (4 * (n + 2) ^ 2) := Nat.mul_le_mul hB_le h1
      nlinarith
    have htake_ver (z : List Bool) :
        sneVerifier (x, z.take (2 * B * (1 + 2 * K))) = sneVerifier (x, z) := by
      simp only [sneVerifier, hemp, Bool.false_eq_true, ↓reduceIte, B, K]
      have h1 : (z.take (2 * B * (1 + 2 * K))).take (2 * B) = z.take (2 * B) := by
        rw [List.take_take, Nat.min_eq_left (by nlinarith)]
      have h2 : blocks B (2 * K) ((z.take (2 * B * (1 + 2 * K))).drop (2 * B)) =
          blocks B (2 * K) (z.drop (2 * B)) := by
        rw [List.drop_take,
          show 2 * B * (1 + 2 * K) - 2 * B = 2 * B * (2 * K) by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left],
          blocks_take_eq]
      rw [h1, h2]
    rw [← Nat.add_sub_cancel' hmoves_le, List.replicate_add,
      alternation_append_iff fun z => by rw [sum_replicate_one, htake_ver]]
    rw [show 2 * B * (1 + 2 * K) = 2 * B + 2 * B * (2 * K) by ring, List.replicate_add]
    have hcongr0 :
        Alternation true (List.replicate (2 * B) 1 ++ List.replicate (2 * B * (2 * K)) 1)
          (fun z => sneVerifier (x, z) = true) ↔
        Alternation true (List.replicate (2 * B) 1 ++ List.replicate (2 * B * (2 * K)) 1)
          (fun z =>
            let v₀ := min (choice (moverBits B true z)) (x.arena.val.length - 1)
            evalPathDP x.arena.val
              ((blocks B (2 * K) (z.drop (2 * B))).foldl (sneStep x.arena B)
                (true, false, 0, [v₀])).2.2.2.reverse x.tree = true) := by
      refine alternation_congr fun z => ?_
      simp only [sneVerifier, hemp, Bool.false_eq_true, ↓reduceIte, moverBits_take_eq, B, K]
    rw [hcongr0, alternation_moverBits_true (F := fun bits rest =>
      let v₀ := min (choice bits) (x.arena.val.length - 1)
      evalPathDP x.arena.val
        ((blocks B (2 * K) rest).foldl (sneStep x.arena B)
          (true, false, 0, [v₀])).2.2.2.reverse x.tree = true)]
    have hB_pos : x.arena.val.length ≤ B := le_max_left _ _
    have hB₁ : x.arena.numAct₁ + 2 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hB₂ : x.arena.numAct₂ + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hbody (bits : List Bool) :
        let v₀ : Fin x.arena.val.length := ⟨min (choice bits) (x.arena.val.length - 1), by omega⟩
        Alternation true (List.replicate (2 * B * (2 * K)) 1) (fun rest =>
          evalPathDP x.arena.val
            ((blocks B (2 * K) rest).foldl (sneStep x.arena B)
              (true, false, 0, [v₀.val])).2.2.2.reverse x.tree = true) ↔
        WinningGame x.arena.toGameArena x.tree K [v₀] := by
      intro v₀
      have hbd : ∀ s ∈ [v₀.val].reverse, s < x.arena.val.length := by
        intro s hs
        simp only [List.reverse_singleton, List.mem_singleton] at hs
        subst hs
        exact v₀.isLt
      have hlift : liftPath x.arena.val.length [v₀.val].reverse hbd = [v₀] := by
        simpa only [List.reverse_singleton] using liftPath_singleton x.arena.val.length v₀.val
          (by simpa only [List.reverse_singleton] using hbd)
      have hpath0 : x.arena.toGameArena.toTransitionSystem.IsPath
          (liftPath x.arena.val.length [v₀.val].reverse hbd) := by
        rw [hlift]; exact IsStepChain.singleton v₀
      simpa only [hlift] using
        alternation_sneSteps x.arena x.tree B hpos hB₁ hB₂ K [v₀.val]
          (List.cons_ne_nil _ _) hbd hpath0
    have hex := exists_min_choice_iff hpos hB_pos
      (P := fun v : Fin x.arena.val.length => WinningGame x.arena.toGameArena x.tree K [v])
    have hlhs :
        (∃ bits : List Bool, bits.length = B ∧
          Alternation true (List.replicate (2 * B * (2 * K)) 1) (fun rest =>
            evalPathDP x.arena.val
              ((blocks B (2 * K) rest).foldl (sneStep x.arena B)
                (true, false, 0, [min (choice bits) (x.arena.val.length - 1)])).2.2.2.reverse
              x.tree = true)) ↔
        ∃ v : Fin x.arena.val.length, WinningGame x.arena.toGameArena x.tree K [v] := by
      rw [← hex]
      exact exists_congr fun bits => and_congr_right fun _ => hbody bits
    rw [hlhs, SNE, Set.mem_ofPred_eq,
      strategySemantics_nonempty_iff_winningGame x.arena.toGameArena x.tree]
    simp only [Fintype.card_fin, K, sneSteps]

/-! ### Polynomial-time computability of `sneVerifier` -/

section PolyTimeSNE

open ComputableInPolyTime

private abbrev encSNEPlay : SNEPlay ↪ List Bool :=
  encPair encBool (encPair encBool (encPair encUnary (encList encNat)))

private theorem computableInPolyTime_sne_rep :
    ComputableInPolyTime (fun x : SNEInstance => (x.arena, x.tree)) encSNEInstance
      (encPair encConcreteGameArena encAttackTree) :=
  of_eq fun _ => rfl

/-- Projecting `SNEInstance.arena` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_sne_arena :
    ComputableInPolyTime SNEInstance.arena encSNEInstance encConcreteGameArena :=
  (fst _ _).comp computableInPolyTime_sne_rep

/-- Projecting `SNEInstance.tree` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_sne_tree :
    ComputableInPolyTime SNEInstance.tree encSNEInstance encAttackTree :=
  (snd _ _).comp computableInPolyTime_sne_rep

/-- Constructing an `SNEInstance` from its fields is polynomial-time. -/
theorem computableInPolyTime_sne_mk :
    ComputableInPolyTime (fun p : ConcreteGameArena × AttackTree ℕ => SNEInstance.mk p.1 p.2)
      (encPair encConcreteGameArena encAttackTree) encSNEInstance :=
  of_eq fun _ => rfl

private theorem length_encNat_le_of_lt (n u : ℕ) (hu : u < n) : (encNat u).length ≤ n := by
  have h1 : (encNat u).length = u.size := by
    simp only [encNat_apply, Nat.size_eq_bits_len]
  have h2 : u.size ≤ u := Nat.size_le_self u
  omega

private theorem length_encSNEPlay_step_le (G : ConcreteGameArena) (B : ℕ)
    (st : SNEPlay) (blk : List Bool) (hpos : 0 < G.val.length) :
    (encSNEPlay (sneStep G B st blk)).length ≤
      (encSNEPlay st).length + (4 * (encConcreteGameArena G).length + 10) := by
  obtain ⟨atk, stopped, a₁, revHist⟩ := st
  have hGval : G.val.length ≤ (encConcreteGameArena G).length := by
    have h1 := length_le_length_encList (encList encNat) G.val
    have h2 := congrArg List.length (encConcreteGameArena_apply G)
    simp only [length_encPair] at h2
    omega
  have hGA₁ : G.numAct₁ ≤ (encConcreteGameArena G).length := by
    have h2 := congrArg List.length (encConcreteGameArena_apply G)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at h2
    omega
  simp only [sneStep]
  split_ifs with hs hatk hc
  · enc_len
  · enc_len
  · have hmin : min (choice (moverBits B atk blk) - 1) G.numAct₁ ≤ G.numAct₁ := Nat.min_le_right ..
    enc_len [encUnary_apply]
  · have hu_lt : G.stepPos (revHist.headD 0) a₁ (min (choice (moverBits B atk blk)) G.numAct₂) <
        G.val.length := G.stepPos_lt hpos _ _ _
    have hu_len : (encNat (G.stepPos (revHist.headD 0) a₁
        (min (choice (moverBits B atk blk)) G.numAct₂))).length ≤ G.val.length :=
      length_encNat_le_of_lt G.val.length _ hu_lt
    enc_len [encList_cons, encUnary_apply]

/-- **`sneVerifier` is computable in polynomial time**. -/
theorem computableInPolyTime_sneVerifier :
    ComputableInPolyTime sneVerifier (encPair encSNEInstance encBits) encBool := by
  set encIn := encPair encSNEInstance encBits
  have hx : ComputableInPolyTime (fun p : SNEInstance × List Bool => p.1)
      encIn encSNEInstance := fst _ _
  have hz : ComputableInPolyTime (fun p : SNEInstance × List Bool => p.2)
      encIn encBits := snd _ _
  have hG : ComputableInPolyTime (fun p : SNEInstance × List Bool => p.1.arena)
      encIn encConcreteGameArena := computableInPolyTime_sne_arena.comp hx
  have hτ : ComputableInPolyTime (fun p : SNEInstance × List Bool => p.1.tree)
      encIn encAttackTree := computableInPolyTime_sne_tree.comp hx
  have hval : ComputableInPolyTime (fun p : SNEInstance × List Bool => p.1.arena.val)
      encIn (encList (encList encNat)) := computableInPolyTime_arena_val.comp hG
  have hN : ComputableInPolyTime (fun p : SNEInstance × List Bool => p.1.arena.val.length)
      encIn encUnary := (length_list _).comp hval
  have hA₁ : ComputableInPolyTime (fun p : SNEInstance × List Bool => p.1.arena.numAct₁)
      encIn encUnary := computableInPolyTime_arena_numAct₁.comp hG
  have hA₂ : ComputableInPolyTime (fun p : SNEInstance × List Bool => p.1.arena.numAct₂)
      encIn encUnary := computableInPolyTime_arena_numAct₂.comp hG
  have hL : ComputableInPolyTime (fun p : SNEInstance × List Bool => p.1.tree.numLeaves)
      encIn encUnary := computableInPolyTime_numLeaves.comp hτ
  have hB : ComputableInPolyTime (fun p : SNEInstance × List Bool => sneBlockWidth p.1)
      encIn encUnary := by
    unfold sneBlockWidth
    have h1 := unary_add' hA₁ (const 2)
    have h2 := unary_add' hA₂ (const 1)
    exact unary_max.comp (hN.prod (unary_max.comp (h1.prod h2)))
  have hK : ComputableInPolyTime (fun p : SNEInstance × List Bool => sneSteps p.1)
      encIn encUnary := by
    unfold sneSteps
    exact unary_sub' (unary_mul' hN hL) (const 1)
  have h2B : ComputableInPolyTime (fun p : SNEInstance × List Bool => 2 * sneBlockWidth p.1)
      encIn encUnary := unary_mul' (const 2) hB
  have h2K : ComputableInPolyTime (fun p : SNEInstance × List Bool => 2 * sneSteps p.1)
      encIn encUnary := unary_mul' (const 2) hK
  have hinitV : ComputableInPolyTime
      (fun p : SNEInstance × List Bool =>
        min (choice (moverBits (sneBlockWidth p.1) true (p.2.take (2 * sneBlockWidth p.1))))
          (p.1.arena.val.length - 1)) encIn encNat := by
    have hbits : ComputableInPolyTime
        (fun p : SNEInstance × List Bool =>
          moverBits (sneBlockWidth p.1) true (p.2.take (2 * sneBlockWidth p.1)))
        encIn (encList encBool) :=
      computableInPolyTime_moverBits hB (const true) (bitsTakeWithInput hz h2B)
    have hc : ComputableInPolyTime
        (fun p : SNEInstance × List Bool =>
          choice (moverBits (sneBlockWidth p.1) true (p.2.take (2 * sneBlockWidth p.1))))
        encIn encUnary := idxOfWithInput hbits (const true)
    have hminU : ComputableInPolyTime
        (fun p : SNEInstance × List Bool =>
          min (choice (moverBits (sneBlockWidth p.1) true (p.2.take (2 * sneBlockWidth p.1))))
            (p.1.arena.val.length - 1)) encIn encUnary :=
      unary_min.comp (hc.prod (unary_sub' hN (const 1)))
    exact unary_to_binary.comp hminU
  have hinit : ComputableInPolyTime
      (fun p : SNEInstance × List Bool =>
        ((true, false, 0,
          [min (choice (moverBits (sneBlockWidth p.1) true (p.2.take (2 * sneBlockWidth p.1))))
            (p.1.arena.val.length - 1)]) : SNEPlay))
      encIn encSNEPlay :=
    (const true).prod ((const false).prod ((const 0).prod (cons' hinitV (const []))))
  have hblocks : ComputableInPolyTime
      (fun p : SNEInstance × List Bool =>
        blocks (sneBlockWidth p.1) (2 * sneSteps p.1) (p.2.drop (2 * sneBlockWidth p.1)))
      encIn (encList encBits) := by
    unfold blocks
    have h2B' : ComputableInPolyTime
        (fun q : (SNEInstance × List Bool) × ℕ => 2 * sneBlockWidth q.1.1)
        (encPair encIn encUnary) encUnary := h2B.comp (fst _ _)
    have hzdrop : ComputableInPolyTime
        (fun q : (SNEInstance × List Bool) × ℕ => q.1.2.drop (2 * sneBlockWidth q.1.1))
        (encPair encIn encUnary) encBits :=
      (bitsDropWithInput hz h2B).comp (fst _ _)
    exact mapWithInput (range.comp h2K)
      (bitsTakeWithInput (bitsDropWithInput hzdrop (unary_mul' h2B' (snd _ _))) h2B')
  -- Step function on `((G, B), st), blk`.
  set encP := encPair encConcreteGameArena encUnary
  set encStep := encPair (encPair encP encSNEPlay) encBits
  have hstep : ComputableInPolyTime
      (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
        sneStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      encStep encSNEPlay := by
    have hqG : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool => q.1.1.1)
        encStep encConcreteGameArena := (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hqB : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool => q.1.1.2)
        encStep encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hqst : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool => q.1.2)
        encStep encSNEPlay := (snd _ _).comp (fst _ _)
    have hqblk : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool => q.2)
        encStep encBits := snd _ _
    have hatk : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool => q.1.2.1)
        encStep encBool := (fst _ _).comp hqst
    have hstop : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool => q.1.2.2.1)
        encStep encBool := (fst _ _).comp ((snd _ _).comp hqst)
    have ha₁ : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool => q.1.2.2.2.1)
        encStep encUnary := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hqst))
    have hhist : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool => q.1.2.2.2.2)
        encStep (encList encNat) := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hqst))
    have hbits : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
          moverBits q.1.1.2 q.1.2.1 q.2) encStep (encList encBool) :=
      computableInPolyTime_moverBits hqB hatk hqblk
    have hc : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
          choice (moverBits q.1.1.2 q.1.2.1 q.2)) encStep encUnary :=
      idxOfWithInput hbits (const true)
    have hstoppedRes : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
          ((!q.1.2.1, true, q.1.2.2.2.1, q.1.2.2.2.2) : SNEPlay)) encStep encSNEPlay :=
      (bool_not.comp hatk).prod ((const true).prod (ha₁.prod hhist))
    have hatkStop : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
          ((false, true, 0, q.1.2.2.2.2) : SNEPlay)) encStep encSNEPlay :=
      (const false).prod ((const true).prod ((const 0).prod hhist))
    have hmin₁ : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
          min (choice (moverBits q.1.1.2 q.1.2.1 q.2) - 1) q.1.1.1.numAct₁) encStep encUnary :=
      unary_min.comp ((unary_sub' hc (const 1)).prod (computableInPolyTime_arena_numAct₁.comp hqG))
    have hatkCont : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
          ((false, false, min (choice (moverBits q.1.1.2 q.1.2.1 q.2) - 1) q.1.1.1.numAct₁,
            q.1.2.2.2.2) : SNEPlay)) encStep encSNEPlay :=
      (const false).prod ((const false).prod (hmin₁.prod hhist))
    have hatkBranch := ite' (unary_beq hc (const 0)) hatkStop hatkCont
    have hmin₂ : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
          min (choice (moverBits q.1.1.2 q.1.2.1 q.2)) q.1.1.1.numAct₂) encStep encUnary :=
      unary_min.comp (hc.prod (computableInPolyTime_arena_numAct₂.comp hqG))
    have hhead : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool => q.1.2.2.2.2.headD 0)
        encStep encNat := listHeadDWithInput hhist (const 0)
    have hu : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
          q.1.1.1.stepPos (q.1.2.2.2.2.headD 0) q.1.2.2.2.1
            (min (choice (moverBits q.1.1.2 q.1.2.1 q.2)) q.1.1.1.numAct₂))
        encStep encNat := by
      simpa only [Function.comp_def] using
        computableInPolyTime_stepPos.comp (hqG.prod (hhead.prod (ha₁.prod hmin₂)))
    have hdefBranch : ComputableInPolyTime
        (fun q : ((ConcreteGameArena × ℕ) × SNEPlay) × List Bool =>
          ((true, false, 0,
            q.1.1.1.stepPos (q.1.2.2.2.2.headD 0) q.1.2.2.2.1
              (min (choice (moverBits q.1.1.2 q.1.2.1 q.2)) q.1.1.1.numAct₂) ::
              q.1.2.2.2.2) : SNEPlay)) encStep encSNEPlay :=
      (const true).prod ((const false).prod ((const 0).prod (cons' hu hhist)))
    unfold sneStep
    exact ite' hstop hstoppedRes (ite' hatk hatkBranch hdefBranch)
  -- Guard the fold by `if p.1.arena.val.isEmpty then false else ...` via a non-empty-arena bound.
  have hstepBounded : ∀ (p : SNEInstance × List Bool) (st : SNEPlay) (blk : List Bool),
      blk ∈ (if p.1.arena.val.isEmpty then [] else
        blocks (sneBlockWidth p.1) (2 * sneSteps p.1) (p.2.drop (2 * sneBlockWidth p.1))) →
      (encSNEPlay (sneStep p.1.arena (sneBlockWidth p.1) st blk)).length ≤
        (encSNEPlay st).length + (4 * (encIn p).length + 10) := by
    intro p st blk hmem
    by_cases hemp : p.1.arena.val.isEmpty = true
    · simp [hemp] at hmem
    · have hpos : 0 < p.1.arena.val.length := by
        cases h : p.1.arena.val with
        | nil => simp [h] at hemp
        | cons _ _ => simp
      have hG_le : (encConcreteGameArena p.1.arena).length ≤ (encIn p).length := by
        have h1 : (encConcreteGameArena p.1.arena).length ≤ (encSNEInstance p.1).length := by
          rw [encSNEInstance_apply]
          exact length_le_encPair_left encConcreteGameArena encAttackTree (p.1.arena, p.1.tree)
        have h2 : (encSNEInstance p.1).length ≤ (encIn p).length :=
          length_le_encPair_left encSNEInstance encBits p
        omega
      exact (length_encSNEPlay_step_le p.1.arena (sneBlockWidth p.1) st blk hpos).trans (by omega)
  have hempCond : ComputableInPolyTime
      (fun p : SNEInstance × List Bool => p.1.arena.val.isEmpty) encIn encBool := by fun_prop
  have hblocksG : ComputableInPolyTime
      (fun p : SNEInstance × List Bool =>
        if p.1.arena.val.isEmpty then ([] : List (List Bool)) else
          blocks (sneBlockWidth p.1) (2 * sneSteps p.1) (p.2.drop (2 * sneBlockWidth p.1)))
      encIn (encList encBits) := ite' hempCond (const []) hblocks
  have hgrowth : PolyBounded (fun p : SNEInstance × List Bool => (encIn p).length)
      (fun p => 4 * (encIn p).length + 10) :=
    ((PolyBounded.const 4).mul .self).add (.const 10)
  have hfold := foldlWith_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (encB := encSNEPlay) (encP := encP)
    (par := fun p : SNEInstance × List Bool => (p.1.arena, sneBlockWidth p.1))
    (list := fun p : SNEInstance × List Bool =>
      if p.1.arena.val.isEmpty then [] else
        blocks (sneBlockWidth p.1) (2 * sneSteps p.1) (p.2.drop (2 * sneBlockWidth p.1)))
    (init := fun p : SNEInstance × List Bool =>
      ((true, false, 0,
        [min (choice (moverBits (sneBlockWidth p.1) true (p.2.take (2 * sneBlockWidth p.1))))
          (p.1.arena.val.length - 1)]) : SNEPlay))
    (step := fun q => sneStep q.1 q.2)
    (hG.prod hB) hblocksG hinit hstep hgrowth hstepBounded
  have hrevHist : ComputableInPolyTime
      (fun p : SNEInstance × List Bool =>
        ((if p.1.arena.val.isEmpty then [] else
            blocks (sneBlockWidth p.1) (2 * sneSteps p.1) (p.2.drop (2 * sneBlockWidth p.1))).foldl
          (sneStep p.1.arena (sneBlockWidth p.1))
          (true, false, 0,
            [min (choice (moverBits (sneBlockWidth p.1) true (p.2.take (2 * sneBlockWidth p.1))))
              (p.1.arena.val.length - 1)])).2.2.2.reverse)
      encIn (encList encNat) := by
    have hh : ComputableInPolyTime
        (fun p : SNEInstance × List Bool =>
          ((if p.1.arena.val.isEmpty then [] else
              blocks (sneBlockWidth p.1) (2 * sneSteps p.1)
                (p.2.drop (2 * sneBlockWidth p.1))).foldl
            (sneStep p.1.arena (sneBlockWidth p.1))
            (true, false, 0,
              [min (choice (moverBits (sneBlockWidth p.1) true (p.2.take (2 * sneBlockWidth p.1))))
                (p.1.arena.val.length - 1)])).2.2.2)
        encIn (encList encNat) := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hfold))
    fun_prop
  have heval : ComputableInPolyTime
      (fun p : SNEInstance × List Bool =>
        evalPathDP p.1.arena.val
          ((if p.1.arena.val.isEmpty then [] else
              blocks (sneBlockWidth p.1) (2 * sneSteps p.1)
                (p.2.drop (2 * sneBlockWidth p.1))).foldl
            (sneStep p.1.arena (sneBlockWidth p.1))
            (true, false, 0,
              [min (choice (moverBits (sneBlockWidth p.1) true (p.2.take (2 * sneBlockWidth p.1))))
                (p.1.arena.val.length - 1)])).2.2.2.reverse p.1.tree)
      encIn encBool := by
    simpa only [Function.comp_def] using
      computableInPolyTime_evalPathDP.comp (hval.prod (hrevHist.prod hτ))
  have hmain := ite' hempCond (const false) heval
  convert hmain using 1
  funext p
  unfold sneVerifier
  split_ifs with hemp <;> simp [hemp]

end PolyTimeSNE

/-- **Lemma (`main.tex:964-966`)**: Algorithm `Algo:emptymulti` is an alternating polynomial-time
algorithm solving `SNE`, so `SNE ∈ AP`. -/
theorem SNE_mem_AP : SNE ∈ AP encSNEInstance :=
  isGameVerifier_sneVerifier.mem_AP computableInPolyTime_sneVerifier

/-- **Upper bound of Theorem `thm:sne`**: `SNE ∈ PSPACE` (from `SNE ∈ AP` and `AP ⊆ PSPACE`). -/
theorem SNE_mem_PSPACE : SNE ∈ PSPACE encSNEInstance :=
  AP_subset_PSPACE SNE_mem_AP

end SNEVerifier

end Papers.arxiv_2209_10322
