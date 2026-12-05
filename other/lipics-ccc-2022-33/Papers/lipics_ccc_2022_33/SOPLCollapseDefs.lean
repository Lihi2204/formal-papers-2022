/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Further Collapses in TFNP",
   lipics-ccc-2022-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_33.Defs
import Papers.lipics_ccc_2022_33.GridBasics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Shared Transitions and Base-Solution Decoding for Lemma 7 (`SoD ⋏ INJ-PHP ≤ SoPL`)

This module provides the shared constructions used in Lemma 7 of Göös, Hollender, Jain, Maystre,
Pires, Robere, and Tao (CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.33`) and reused for the Section 6
`PPP` collapse `SoD ⋏ Pigeon-Circuit ≤ SoDNoMerge`:

* The quadratic path-length function `fSq t = max (t * t) (t + 1)`.
* Row-padding transitions `padSucc`, `padPred` and solution decoder `padBack` lifting any
  `M = 2`, `N = A = B + 1` pigeonhole instance to `B' = L`.
* Product-grid coordinate encodings `encPairL`, `encRow`, `encCol` on `[L^3] × [I.M * Q.M]`.
* The Lemma 7 successor and predecessor maps `lem7Succ`, `lem7Pred`, their consistency when
  `Q.r = true`, and polynomial-time computability.
* The reusable base-solution back-map `lem7BaseBack` and its correctness theorem
  `lem7BaseBack_correct` (requiring no reversibility hypothesis on `Q`).
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Private polytime & grid combinators -/

private theorem grid_succ_iff_pred {I : GridInstance} (hr : I.r = true) {x x' y : ℕ} :
    I.succ x y = some x' ↔ I.pred x' (y + 1) = some x := by
  change succBar I.N I.M I.r I.S I.P x y = some x' ↔
    predBar I.N I.M I.r I.S I.P x' (y + 1) = some x
  rw [hr]
  exact succBar_eq_some_iff_predBar_eq_some

private theorem polyTime_none {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (fun _ : α => (none : Option ℕ)) enc (encOption encNat) := by polytime

private theorem polyTime_some {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => some (f a)) enc (encOption encNat) := by polytime

private theorem polyTime_le {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool := by polytime

private theorem polyTime_eq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) enc encBool := by polytime

private theorem polyTime_and {α : Type} {enc : α ↪ List Bool} {c₁ c₂ : α → Bool}
    (h₁ : ComputableInPolyTime c₁ enc encBool) (h₂ : ComputableInPolyTime c₂ enc encBool) :
    ComputableInPolyTime (fun a => c₁ a && c₂ a) enc encBool :=
  bool_and.comp (h₁.prod h₂)

private theorem polyTime_consBits {α : Type} {enc : α ↪ List Bool} (b : Bool)
    {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => b :: f a) enc encBits := by polytime

private theorem polyTime_optElim {α : Type} {enc : α ↪ List Bool}
    {opt : α → Option ℕ} {noneVal : α → Option ℕ} {someVal : α × ℕ → Option ℕ}
    (hopt : ComputableInPolyTime opt enc (encOption encNat))
    (hnone : ComputableInPolyTime noneVal enc (encOption encNat))
    (hsome : ComputableInPolyTime someVal (encPair enc encNat) (encOption encNat)) :
    ComputableInPolyTime (fun a => (opt a).elim (noneVal a) fun v => someVal (a, v))
      enc (encOption encNat) := by
  have hid : ComputableInPolyTime (fun a : α => a) enc enc := by polytime
  have hget : ComputableInPolyTime (fun a => (opt a).getD 0) enc encNat :=
    optionGetDWithInput hopt (const 0)
  have h2 := ComputableInPolyTime.ite (optionIsSome hopt) (hsome.comp (hid.prod hget)) hnone
  convert h2 using 1
  funext a
  cases h : opt a <;> simp [h]

private theorem polyTime_optEqSome {α : Type} {enc : α ↪ List Bool}
    {opt : α → Option ℕ} {v : α → ℕ}
    (hopt : ComputableInPolyTime opt enc (encOption encNat))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => decide (opt a = some (v a))) enc encBool := by
  have h2 := polyTime_and (optionIsSome hopt) (polyTime_eq (optionGetDWithInput hopt (const 0)) hv)
  convert h2 using 1
  funext a
  cases opt a <;> simp

private theorem decodeSolBits_fields {N M : ℕ} {b₀ b₁ b₂ : Bool} {x₁ y : ℕ}
    (hx₁ : x₁ ≤ N) (hy : y ≤ M) :
    let w := encodeSolBits N M b₀ b₁ b₂ x₁ 0 y
    w.getD 0 false = b₀ ∧ w.getD 1 false = b₁ ∧ w.getD 2 false = b₂ ∧
      decodeSolX1 N w = x₁ ∧ decodeSolY N w = y := by
  have hrt := decodeSolBits_roundtrip (N := N) (M := M) hx₁ (Nat.zero_le N) hy
    (b₀ := b₀) (b₁ := b₁) (b₂ := b₂)
  dsimp only at hrt; rw [decodeSolTag_eq] at hrt
  exact ⟨congrArg Prod.fst hrt.1, congrArg (fun p => p.2.1) hrt.1,
    congrArg (fun p => p.2.2) hrt.1, hrt.2.1, hrt.2.2.2⟩

/-! ### Step 1: Quadratic path-length function `fSq` -/

/-- Quadratic growth function `fSq t = max (t * t) (t + 1)` strictly exceeding `t` for all `t`
and agreeing with `t * t` for `t ≥ 2`. -/
def fSq (t : ℕ) : ℕ := max (t * t) (t + 1)

theorem fSq_gt (t : ℕ) : t < fSq t := by
  unfold fSq; exact lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _)

theorem fSq_eq_mul {t : ℕ} (ht : 2 ≤ t) : fSq t = t * t := by
  unfold fSq
  have hle : t + 1 ≤ t * t := by nlinarith
  exact max_eq_left hle

theorem computableInPolyTime_fSq : ComputableInPolyTime fSq encNat encNat := by
  have hid : ComputableInPolyTime (fun t : ℕ => t) encNat encNat := by polytime
  have hsq := binary_mul' hid hid
  have hsucc := binary_add' hid (const 1)
  have hite := ComputableInPolyTime.ite (polyTime_le hsq hsucc) hsucc hsq
  convert hite using 1
  funext t
  unfold fSq
  by_cases h : t * t ≤ t + 1
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact max_eq_left (Nat.le_of_not_ge h)

/-! ### Step 2: Row-padding `J` from `B` to `L` -/

/-- Row-padded successor map lifting an `M = 2`, `N = A = B + 1` pigeonhole instance `J`
to `B' = L` holes and `L + 1` pigeons by sending each extra pigeon `x ∈ [J.B + 2, L + 1]`
to hole `x - 1`. -/
def padSucc (J : GridInstance) (L x y : ℕ) : Option ℕ :=
  if decide (y = 1) then
    if decide (1 ≤ x) && decide (x ≤ J.B + 1) then
      (J.succ x 1).elim none fun h => if decide (h ≤ J.B) then some h else none
    else if decide (J.B + 2 ≤ x) && decide (x ≤ L + 1) then
      some (x - 1)
    else none
  else none

/-- Row-padded predecessor map consistent with `padSucc` when `J.r = true`. -/
def padPred (J : GridInstance) (L h y : ℕ) : Option ℕ :=
  if decide (y = 2) then
    if decide (1 ≤ h) && decide (h ≤ J.B) then
      (J.pred h 2).elim none fun x => if decide (x ≤ J.B + 1) then some x else none
    else if decide (J.B + 1 ≤ h) && decide (h ≤ L) then
      some (h + 1)
    else none
  else none

/-- Solution decoder translating a base solution of the row-padded `L + 1`-row instance back
to a solution of `J`. -/
def padBack (J : GridInstance) (L : ℕ) (w : List Bool) : List Bool :=
  let x := decodeSolX1 (L + 1) w
  if (J.succ x 1).isSome then
    encodeSolBits J.N J.M false false true x 0 0
  else
    encodeSolBits J.N J.M false false false x 0 0

theorem padSucc_eq_some_iff {J : GridInstance} {L x y h : ℕ} :
    padSucc J L x y = some h ↔
      y = 1 ∧
        ((1 ≤ x ∧ x ≤ J.B + 1 ∧ J.succ x 1 = some h ∧ h ≤ J.B) ∨
          (J.B + 2 ≤ x ∧ x ≤ L + 1 ∧ h = x - 1)) := by
  unfold padSucc
  by_cases hy : y = 1
  · subst hy
    simp only [decide_true, ↓reduceIte, true_and]
    by_cases hx1 : 1 ≤ x ∧ x ≤ J.B + 1
    · have h1 : (decide (1 ≤ x) && decide (x ≤ J.B + 1)) = true := by simp [hx1]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      cases hS : J.succ x 1 with
      | none =>
        simp only [Option.elim_none, reduceCtorEq, false_iff]
        rintro (⟨_, _, hc, _⟩ | ⟨hge, _, _⟩)
        · cases hc
        · omega
      | some v =>
        simp only [Option.elim_some]
        by_cases hv : v ≤ J.B
        · simp only [hv, decide_true, ↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl; exact Or.inl ⟨hx1.1, hx1.2, rfl, hv⟩
          · rintro (⟨_, _, hveq, _⟩ | ⟨hge, _, _⟩)
            · exact hveq
            · omega
        · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
          rintro (⟨_, _, hveq, hle⟩ | ⟨hge, _, _⟩)
          · cases hveq; exact hv hle
          · omega
    · have h1 : ¬ ((decide (1 ≤ x) && decide (x ≤ J.B + 1)) = true) := by simp [hx1]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases hx2 : J.B + 2 ≤ x ∧ x ≤ L + 1
      · have h2 : (decide (J.B + 2 ≤ x) && decide (x ≤ L + 1)) = true := by simp [hx2]
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), Option.some.injEq]
        constructor
        · intro heq; exact Or.inr ⟨hx2.1, hx2.2, heq.symm⟩
        · rintro (⟨h1a, h1b, _, _⟩ | ⟨_, _, heq⟩)
          · exact (hx1 ⟨h1a, h1b⟩).elim
          · exact heq.symm
      · have h2 : ¬ ((decide (J.B + 2 ≤ x) && decide (x ≤ L + 1)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hx2
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        simp only [reduceCtorEq, false_iff]
        rintro (⟨h1a, h1b, _, _⟩ | ⟨h2a, h2b, _⟩)
        · exact hx1 ⟨h1a, h1b⟩
        · exact hx2 ⟨h2a, h2b⟩
  · simp [hy]

theorem padPred_eq_some_iff {J : GridInstance} {L h y x : ℕ} :
    padPred J L h y = some x ↔
      y = 2 ∧
        ((1 ≤ h ∧ h ≤ J.B ∧ J.pred h 2 = some x ∧ x ≤ J.B + 1) ∨
          (J.B + 1 ≤ h ∧ h ≤ L ∧ x = h + 1)) := by
  unfold padPred
  by_cases hy : y = 2
  · subst hy
    simp only [decide_true, ↓reduceIte, true_and]
    by_cases hh1 : 1 ≤ h ∧ h ≤ J.B
    · have h1 : (decide (1 ≤ h) && decide (h ≤ J.B)) = true := by simp [hh1]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      cases hP : J.pred h 2 with
      | none =>
        simp only [Option.elim_none, reduceCtorEq, false_iff]
        rintro (⟨_, _, hc, _⟩ | ⟨hge, _, _⟩)
        · cases hc
        · omega
      | some v =>
        simp only [Option.elim_some]
        by_cases hv : v ≤ J.B + 1
        · simp only [hv, decide_true, ↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl; exact Or.inl ⟨hh1.1, hh1.2, rfl, hv⟩
          · rintro (⟨_, _, hveq, _⟩ | ⟨hge, _, _⟩)
            · exact hveq
            · omega
        · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
          rintro (⟨_, _, hveq, hle⟩ | ⟨hge, _, _⟩)
          · cases hveq; exact hv hle
          · omega
    · have h1 : ¬ ((decide (1 ≤ h) && decide (h ≤ J.B)) = true) := by simp [hh1]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases hh2 : J.B + 1 ≤ h ∧ h ≤ L
      · have h2 : (decide (J.B + 1 ≤ h) && decide (h ≤ L)) = true := by simp [hh2]
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), Option.some.injEq]
        constructor
        · intro heq; exact Or.inr ⟨hh2.1, hh2.2, heq.symm⟩
        · rintro (⟨h1a, h1b, _, _⟩ | ⟨_, _, heq⟩)
          · exact (hh1 ⟨h1a, h1b⟩).elim
          · exact heq.symm
      · have h2 : ¬ ((decide (J.B + 1 ≤ h) && decide (h ≤ L)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hh2
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        simp only [reduceCtorEq, false_iff]
        rintro (⟨h1a, h1b, _, _⟩ | ⟨h2a, h2b, _⟩)
        · exact hh1 ⟨h1a, h1b⟩
        · exact hh2 ⟨h2a, h2b⟩
  · simp [hy]

theorem padSucc_bounds {J : GridInstance} {L x y h : ℕ} (hBL : J.B ≤ L)
    (hs : padSucc J L x y = some h) : 1 ≤ h ∧ h ≤ L := by
  obtain ⟨_, (⟨_, _, hS, hle⟩ | ⟨hx1, hx2, rfl⟩)⟩ := padSucc_eq_some_iff.mp hs
  · exact ⟨(succBar_eq_some_bounds hS).2.2.2.2.1, hle.trans hBL⟩
  · omega

theorem padSucc_dom_bounds {J : GridInstance} {L x y h : ℕ} (hBL : J.B ≤ L)
    (hs : padSucc J L x y = some h) : 1 ≤ x ∧ x ≤ L + 1 ∧ y = 1 := by
  obtain ⟨hy, (⟨hx1, hx2, _, _⟩ | ⟨hx1, hx2, _⟩)⟩ := padSucc_eq_some_iff.mp hs
  · exact ⟨hx1, by omega, hy⟩
  · exact ⟨by omega, hx2, hy⟩

theorem padPred_bounds {J : GridInstance} {L h y x : ℕ} (hBL : J.B ≤ L)
    (hp : padPred J L h y = some x) : 1 ≤ x ∧ x ≤ L + 1 := by
  obtain ⟨_, (⟨_, _, hP, hle⟩ | ⟨_, hh2, rfl⟩)⟩ := padPred_eq_some_iff.mp hp
  · exact ⟨(predBar_eq_some_bounds hP).2.2.2.2.2.1, by omega⟩
  · omega

theorem padPred_dom_bounds {J : GridInstance} {L h y x : ℕ} (hBL : J.B ≤ L)
    (hp : padPred J L h y = some x) : 1 ≤ h ∧ h ≤ L ∧ y = 2 := by
  obtain ⟨hy, (⟨hh1, hh2, _, _⟩ | ⟨hh1, hh2, _⟩)⟩ := padPred_eq_some_iff.mp hp
  · exact ⟨hh1, hh2.trans hBL, hy⟩
  · exact ⟨by omega, hh2, hy⟩

theorem padSucc_iff_padPred {J : GridInstance} (hr : J.r = true) {L x h : ℕ} :
    padSucc J L x 1 = some h ↔ padPred J L h 2 = some x := by
  rw [padSucc_eq_some_iff, padPred_eq_some_iff]
  simp only [true_and]
  constructor
  · rintro (⟨_, hxB, hS, hhB⟩ | ⟨hx1, hx2, rfl⟩)
    · exact Or.inl ⟨(succBar_eq_some_bounds hS).2.2.2.2.1, hhB,
        (grid_succ_iff_pred hr).mp hS, hxB⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (⟨_, hhB, hP, hxB⟩ | ⟨hh1, hh2, rfl⟩)
    · exact Or.inl ⟨(predBar_eq_some_bounds hP).2.2.2.2.2.1, hxB,
        (grid_succ_iff_pred hr).mpr hP, hhB⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩

theorem padSucc_collision_imp {J : GridInstance} {L x₁ x₂ h : ℕ}
    (h₁ : padSucc J L x₁ 1 = some h) (h₂ : padSucc J L x₂ 1 = some h) (hne : x₁ ≠ x₂) :
    1 ≤ x₁ ∧ x₁ ≤ J.B + 1 ∧ 1 ≤ x₂ ∧ x₂ ≤ J.B + 1 ∧
      J.succ x₁ 1 = some h ∧ J.succ x₂ 1 = some h := by
  obtain ⟨_, c₁⟩ := padSucc_eq_some_iff.mp h₁
  obtain ⟨_, c₂⟩ := padSucc_eq_some_iff.mp h₂
  rcases c₁ with ⟨hx1a, hx1b, hS1, hhB1⟩ | ⟨hx1a, _, rfl⟩
  · rcases c₂ with ⟨hx2a, hx2b, hS2, _⟩ | ⟨hx2a, _, heq⟩
    · exact ⟨hx1a, hx1b, hx2a, hx2b, hS1, hS2⟩
    · omega
  · rcases c₂ with ⟨_, _, _, hhB2⟩ | ⟨hx2a, _, heq⟩
    · omega
    · omega

theorem padBack_correct {J Jpad : GridInstance} {L : ℕ}
    (hJM : J.M = 2) (hJN : J.N = J.B + 1) (hJA : J.A = J.B + 1) (hBL : J.B ≤ L)
    (hPN : Jpad.N = L + 1) (hPM : Jpad.M = 2) (hPA : Jpad.A = L + 1) (hPB : Jpad.B = L)
    (hPb : Jpad.b = false) (hPsucc : ∀ x y, Jpad.succ x y = padSucc J L x y)
    {s : GridSolution} (hs : IsGridSolution Jpad s) :
    GridRel J (padBack J L (encodeGridSolution Jpad.N Jpad.M s)) := by
  cases s with
  | missingPigeon x =>
    rcases isGridSolution_missingPigeon_iff.mp hs with ⟨hx1, hxA, hS⟩
    rw [hPA] at hxA; rw [hPsucc] at hS
    have hxB : x ≤ J.B + 1 := by
      by_contra hgt
      have hsome := (padSucc_eq_some_iff (J := J) (L := L)).mpr ⟨rfl, Or.inr ⟨by omega, hxA, rfl⟩⟩
      rw [hS] at hsome; cases hsome
    have hrt := decodeSolBits_fields (N := L + 1) (M := 2) (b₀ := false) (b₁ := false)
      (b₂ := false) hxA (Nat.zero_le 2)
    rw [encodeGridSolution_missingPigeon, hPN, hPM]
    unfold padBack; dsimp only; rw [hrt.2.2.2.1]
    cases hJS : J.succ x 1 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact gridRel_iff.mpr ⟨.missingPigeon x, encodeGridSolution_missingPigeon _ _ _,
        isGridSolution_missingPigeon_iff.mpr ⟨hx1, by omega, hJS⟩⟩
    | some v =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hv : J.B < v := by
        by_contra hle
        have hsome := (padSucc_eq_some_iff (J := J) (L := L)).mpr
          ⟨rfl, Or.inl ⟨hx1, hxB, hJS, by omega⟩⟩
        rw [hS] at hsome; cases hsome
      exact gridRel_iff.mpr ⟨.invalidHole x, encodeGridSolution_invalidHole _ _ _,
        isGridSolution_invalidHole_iff.mpr ⟨hx1, by omega, v, by rwa [hJM], hv⟩⟩
  | invalidHole x =>
    rcases isGridSolution_invalidHole_iff.mp hs with ⟨_, _, h, hS, hgt⟩
    rw [hPsucc] at hS
    have hb := padSucc_bounds hBL hS
    omega
  | interception x y =>
    rcases isGridSolution_interception_iff.mp hs with ⟨_, _, hy1, hyM, _⟩; omega
  | genesis x y =>
    have hb := (isGridSolution_genesis_iff.mp hs).2.1; rw [hPb] at hb; cases hb
  | emptyHole x =>
    have hb := (isGridSolution_emptyHole_iff.mp hs).2.1; rw [hPb] at hb; cases hb

theorem computableInPolyTime_padSucc {α : Type} {enc : α ↪ List Bool}
    {J : α → GridInstance} {L x y : α → ℕ}
    (hJ : ComputableInPolyTime J enc encGridInstance)
    (hL : ComputableInPolyTime L enc encNat)
    (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => padSucc (J a) (L a) (x a) (y a)) enc (encOption encNat) := by
  have hJB := encGridInstance_B_polyTime hJ
  have hS := computableInPolyTime_succBar
    (encGridInstance_N_polyTime hJ) (encGridInstance_M_polyTime hJ)
    (encGridInstance_r_polyTime hJ) (encGridInstance_S_polyTime hJ)
    (encGridInstance_P_polyTime hJ) hx (const 1)
  have hclean := polyTime_optElim hS polyTime_none
    (ComputableInPolyTime.ite (polyTime_le (snd enc encNat) (hJB.comp (fst enc encNat)))
      (polyTime_some (snd enc encNat)) polyTime_none)
  have hc1 := polyTime_and (polyTime_le (const 1) hx) (polyTime_le hx (binary_add' hJB (const 1)))
  have hc2 := polyTime_and (polyTime_le (binary_add' hJB (const 2)) hx)
    (polyTime_le hx (binary_add' hL (const 1)))
  exact ComputableInPolyTime.ite (polyTime_eq hy (const 1))
    (ComputableInPolyTime.ite hc1 hclean
      (ComputableInPolyTime.ite hc2 (polyTime_some (binary_sub' hx (const 1))) polyTime_none))
    polyTime_none

theorem computableInPolyTime_padPred {α : Type} {enc : α ↪ List Bool}
    {J : α → GridInstance} {L h y : α → ℕ}
    (hJ : ComputableInPolyTime J enc encGridInstance)
    (hL : ComputableInPolyTime L enc encNat)
    (hh : ComputableInPolyTime h enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => padPred (J a) (L a) (h a) (y a)) enc (encOption encNat) := by
  have hJB := encGridInstance_B_polyTime hJ
  have hP := computableInPolyTime_predBar
    (encGridInstance_N_polyTime hJ) (encGridInstance_M_polyTime hJ)
    (encGridInstance_r_polyTime hJ) (encGridInstance_S_polyTime hJ)
    (encGridInstance_P_polyTime hJ) hh (const 2)
  have hclean := polyTime_optElim hP polyTime_none
    (ComputableInPolyTime.ite
      (polyTime_le (snd enc encNat) (binary_add' (hJB.comp (fst enc encNat)) (const 1)))
      (polyTime_some (snd enc encNat)) polyTime_none)
  have hc1 := polyTime_and (polyTime_le (const 1) hh) (polyTime_le hh hJB)
  have hc2 := polyTime_and (polyTime_le (binary_add' hJB (const 1)) hh) (polyTime_le hh hL)
  exact ComputableInPolyTime.ite (polyTime_eq hy (const 2))
    (ComputableInPolyTime.ite hc1 hclean
      (ComputableInPolyTime.ite hc2 (polyTime_some (binary_add' hh (const 1))) polyTime_none))
    polyTime_none

theorem computableInPolyTime_padBack {α : Type} {enc : α ↪ List Bool}
    {J : α → GridInstance} {L : α → ℕ} {w : α → List Bool}
    (hJ : ComputableInPolyTime J enc encGridInstance)
    (hL : ComputableInPolyTime L enc encNat)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => padBack (J a) (L a) (w a)) enc encBits := by
  have hJN := encGridInstance_N_polyTime hJ
  have hJM := encGridInstance_M_polyTime hJ
  have hx := computableInPolyTime_decodeSolX1 (binary_add' hL (const 1)) hw
  have hS := computableInPolyTime_succBar hJN hJM (encGridInstance_r_polyTime hJ)
    (encGridInstance_S_polyTime hJ) (encGridInstance_P_polyTime hJ) hx (const 1)
  exact ComputableInPolyTime.ite (optionIsSome hS)
    (computableInPolyTime_encodeSolBits hJN hJM (const false) (const false) (const true)
      hx (const 0) (const 0))
    (computableInPolyTime_encodeSolBits hJN hJM (const false) (const false) (const false)
      hx (const 0) (const 0))

/-! ### Step 3: Product-grid coordinate encodings -/

/-- Pair encoding `[i, j] = i + (j - 1) * L` mapping `[L] × [L]` bijectively onto `[L^2]`. -/
def encPairL (L i j : ℕ) : ℕ := i + (j - 1) * L

/-- Row encoding `(α, x) ↦ α + (x - 1) * L^2` mapping `[L^2] × [L]` bijectively onto `[L^3]`. -/
def encRow (L α x : ℕ) : ℕ := α + (x - 1) * (L * L)

/-- Column encoding `(k, y) ↦ k + (y - 1) * M'` mapping `[M'] × [M]` bijectively onto `[M * M']`. -/
def encCol (M' k y : ℕ) : ℕ := k + (y - 1) * M'

theorem encPairL_bounds {L i j : ℕ} (hi1 : 1 ≤ i) (hiL : i ≤ L) (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    1 ≤ encPairL L i j ∧ encPairL L i j ≤ L * L := by
  unfold encPairL
  have h1 : (j - 1) * L ≤ (L - 1) * L := Nat.mul_le_mul_right L (by omega)
  have h2 : L + (L - 1) * L = L * L := by
    calc L + (L - 1) * L = (1 + (L - 1)) * L := by ring
      _ = L * L := by rw [show 1 + (L - 1) = L by omega]
  omega

theorem encPairL_decode {L i j : ℕ} (hi1 : 1 ≤ i) (hiL : i ≤ L) (hj1 : 1 ≤ j) :
    (encPairL L i j - 1) % L + 1 = i ∧ (encPairL L i j - 1) / L + 1 = j := by
  have hsub : encPairL L i j - 1 = (i - 1) + (j - 1) * L := by unfold encPairL; omega
  have hlt : i - 1 < L := by omega
  have hLpos : 0 < L := by omega
  rw [hsub]
  exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]; omega,
    by rw [Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hlt]; omega⟩

theorem decode_encPairL {L α : ℕ} (hα1 : 1 ≤ α) :
    encPairL L ((α - 1) % L + 1) ((α - 1) / L + 1) = α := by
  unfold encPairL; simp only [Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (α - 1) L
  have hmul : (α - 1) / L * L = L * ((α - 1) / L) := Nat.mul_comm _ _
  omega

theorem decode_pairL_bounds {L α : ℕ} (hL : 1 ≤ L) (hα1 : 1 ≤ α) (hαL : α ≤ L * L) :
    1 ≤ (α - 1) % L + 1 ∧ (α - 1) % L + 1 ≤ L ∧
      1 ≤ (α - 1) / L + 1 ∧ (α - 1) / L + 1 ≤ L := by
  have hmod : (α - 1) % L < L := Nat.mod_lt _ (by omega)
  have hdiv : (α - 1) / L < L := Nat.div_lt_of_lt_mul (by omega)
  exact ⟨Nat.succ_pos _, hmod, Nat.succ_pos _, hdiv⟩

theorem encRow_bounds {L α x : ℕ} (hα1 : 1 ≤ α) (hαL : α ≤ L * L) (hx1 : 1 ≤ x) (hxL : x ≤ L) :
    1 ≤ encRow L α x ∧ encRow L α x ≤ L * L * L := by
  unfold encRow
  have h1 : (x - 1) * (L * L) ≤ (L - 1) * (L * L) := Nat.mul_le_mul_right (L * L) (by omega)
  have h2 : L * L + (L - 1) * (L * L) = L * L * L := by
    calc L * L + (L - 1) * (L * L) = (1 + (L - 1)) * (L * L) := by ring
      _ = L * (L * L) := by rw [show 1 + (L - 1) = L by omega]
      _ = L * L * L := by ring
  omega

theorem encRow_decode {L α x : ℕ} (hα1 : 1 ≤ α) (hαL : α ≤ L * L) (hx1 : 1 ≤ x) :
    (encRow L α x - 1) % (L * L) + 1 = α ∧ (encRow L α x - 1) / (L * L) + 1 = x := by
  have hsub : encRow L α x - 1 = (α - 1) + (x - 1) * (L * L) := by unfold encRow; omega
  have hlt : α - 1 < L * L := by omega
  have hpos : 0 < L * L := by omega
  rw [hsub]
  exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]; omega,
    by rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt]; omega⟩

theorem decode_encRow {L r : ℕ} (hr1 : 1 ≤ r) :
    encRow L ((r - 1) % (L * L) + 1) ((r - 1) / (L * L) + 1) = r := by
  unfold encRow; simp only [Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (r - 1) (L * L)
  have hmul : (r - 1) / (L * L) * (L * L) = (L * L) * ((r - 1) / (L * L)) := Nat.mul_comm _ _
  omega

theorem decode_row_bounds {L r : ℕ} (hL : 1 ≤ L) (hr1 : 1 ≤ r) (hrL : r ≤ L * L * L) :
    1 ≤ (r - 1) % (L * L) + 1 ∧ (r - 1) % (L * L) + 1 ≤ L * L ∧
      1 ≤ (r - 1) / (L * L) + 1 ∧ (r - 1) / (L * L) + 1 ≤ L := by
  have hLL : 0 < L * L := Nat.mul_pos (by omega) (by omega)
  have hmod : (r - 1) % (L * L) < L * L := Nat.mod_lt _ hLL
  have hdiv : (r - 1) / (L * L) < L := by
    refine Nat.div_lt_of_lt_mul ?_
    calc r - 1 < L * L * L := by omega
      _ = L * L * L := rfl
  exact ⟨Nat.succ_pos _, hmod, Nat.succ_pos _, hdiv⟩

theorem encCol_bounds {M M' k y : ℕ} (hk1 : 1 ≤ k) (hkM' : k ≤ M') (hy1 : 1 ≤ y) (hyM : y ≤ M) :
    1 ≤ encCol M' k y ∧ encCol M' k y ≤ M * M' := by
  unfold encCol
  have h1 : (y - 1) * M' ≤ (M - 1) * M' := Nat.mul_le_mul_right M' (by omega)
  have h2 : M' + (M - 1) * M' = M * M' := by
    calc M' + (M - 1) * M' = (1 + (M - 1)) * M' := by ring
      _ = M * M' := by rw [show 1 + (M - 1) = M by omega]
  omega

theorem encCol_decode {M' k y : ℕ} (hk1 : 1 ≤ k) (hkM' : k ≤ M') (hy1 : 1 ≤ y) :
    (encCol M' k y - 1) % M' + 1 = k ∧ (encCol M' k y - 1) / M' + 1 = y := by
  have hsub : encCol M' k y - 1 = (k - 1) + (y - 1) * M' := by unfold encCol; omega
  have hlt : k - 1 < M' := by omega
  have hpos : 0 < M' := by omega
  rw [hsub]
  exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]; omega,
    by rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt]; omega⟩

theorem decode_encCol {M' c : ℕ} (hc1 : 1 ≤ c) :
    encCol M' ((c - 1) % M' + 1) ((c - 1) / M' + 1) = c := by
  unfold encCol; simp only [Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (c - 1) M'
  have hmul : (c - 1) / M' * M' = M' * ((c - 1) / M') := Nat.mul_comm _ _
  omega

theorem decode_col_bounds {M M' c : ℕ} (hM' : 1 ≤ M') (hc1 : 1 ≤ c) (hcMM : c ≤ M * M') :
    1 ≤ (c - 1) % M' + 1 ∧ (c - 1) % M' + 1 ≤ M' ∧
      1 ≤ (c - 1) / M' + 1 ∧ (c - 1) / M' + 1 ≤ M := by
  have hmod : (c - 1) % M' < M' := Nat.mod_lt _ (by omega)
  have hdiv : (c - 1) / M' < M := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_comm]; omega
  exact ⟨Nat.succ_pos _, hmod, Nat.succ_pos _, hdiv⟩

theorem encCol_succ_lt {M' k y : ℕ} : encCol M' k y + 1 = encCol M' (k + 1) y := by
  unfold encCol; omega

theorem encCol_succ_eq {M' y : ℕ} (hy1 : 1 ≤ y) :
    encCol M' M' y + 1 = encCol M' 1 (y + 1) := by
  unfold encCol; simp only [Nat.add_sub_cancel]
  have : y * M' = M' + (y - 1) * M' := by
    calc y * M' = (1 + (y - 1)) * M' := by rw [show 1 + (y - 1) = y by omega]
      _ = M' + (y - 1) * M' := by ring
  omega

/-! ### Step 4: Lemma 7 transition maps `lem7Succ` and `lem7Pred` -/

/-- Lemma 7 successor map on `[L^3] × [I.M * Q.M]`, combining a `SoD` instance `I` (with
`I.N ≤ L`) and a path-pigeonhole instance `Q` (with `Q.N = Q.A = L^2, Q.B = L`). -/
def lem7Succ (I Q : GridInstance) (L r c : ℕ) : Option ℕ :=
  if decide (1 ≤ r) && decide (r ≤ L * L * L) &&
      decide (1 ≤ c) && decide (c + 1 ≤ I.M * Q.M) then
    let α := (r - 1) % (L * L) + 1
    let x := (r - 1) / (L * L) + 1
    let i := (α - 1) % L + 1
    let j := (α - 1) / L + 1
    let k := (c - 1) % Q.M + 1
    let y := (c - 1) / Q.M + 1
    if decide (k = Q.M) then
      if decide (j = 1) then
        (I.succ x y).elim none fun z => some (encRow L (encPairL L i x) z)
      else none
    else
      if (I.succ x y).isSome then
        (Q.succ α k).elim none fun β => some (encRow L β x)
      else none
  else none

/-- Lemma 7 predecessor map on `[L^3] × [I.M * Q.M]`, consistent with `lem7Succ` when
`Q.r = true`. -/
def lem7Pred (I Q : GridInstance) (L r' c' : ℕ) : Option ℕ :=
  if decide (1 ≤ r') && decide (r' ≤ L * L * L) &&
      decide (2 ≤ c') && decide (c' ≤ I.M * Q.M) then
    let α' := (r' - 1) % (L * L) + 1
    let x' := (r' - 1) / (L * L) + 1
    let i' := (α' - 1) % L + 1
    let j' := (α' - 1) / L + 1
    let k' := (c' - 1) % Q.M + 1
    let y' := (c' - 1) / Q.M + 1
    if decide (k' = 1) then
      if decide (2 ≤ y') && decide (I.succ j' (y' - 1) = some x') then
        some (encRow L (encPairL L i' 1) j')
      else none
    else
      if (I.succ x' y').isSome then
        (Q.pred α' k').elim none fun β => some (encRow L β x')
      else none
  else none

theorem lem7Succ_dom_bounds {I Q : GridInstance} {L r c r' : ℕ}
    (h : lem7Succ I Q L r c = some r') :
    1 ≤ r ∧ r ≤ L * L * L ∧ 1 ≤ c ∧ c + 1 ≤ I.M * Q.M := by
  unfold lem7Succ at h
  split_ifs at h with hdom
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
  exact ⟨hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2⟩

theorem lem7Pred_dom_bounds {I Q : GridInstance} {L r' c' r : ℕ}
    (h : lem7Pred I Q L r' c' = some r) :
    1 ≤ r' ∧ r' ≤ L * L * L ∧ 2 ≤ c' ∧ c' ≤ I.M * Q.M := by
  unfold lem7Pred at h
  split_ifs at h with hdom
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
  exact ⟨hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2⟩

theorem lem7Succ_bounds {I Q : GridInstance} {L r c r' : ℕ}
    (hL : 1 ≤ L) (hINL : I.N ≤ L) (hQN : Q.N = L * L)
    (h : lem7Succ I Q L r c = some r') : 1 ≤ r' ∧ r' ≤ L * L * L := by
  have hdom := lem7Succ_dom_bounds h
  have hrb := decode_row_bounds hL hdom.1 hdom.2.1
  have hpb := decode_pairL_bounds hL hrb.1 hrb.2.1
  unfold lem7Succ at h
  have hdomt : (decide (1 ≤ r) && decide (r ≤ L * L * L) &&
      decide (1 ≤ c) && decide (c + 1 ≤ I.M * Q.M)) = true := by
    simp [hdom]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdomt)] at h
  dsimp only at h
  split_ifs at h with hk hj hs
  · cases hI : I.succ ((r - 1) / (L * L) + 1) ((c - 1) / Q.M + 1) with
    | none => simp [hI] at h
    | some z =>
      simp only [hI, Option.elim_some, Option.some.injEq] at h; subst h
      have hzb := succBar_eq_some_bounds hI
      have hpair := encPairL_bounds hpb.1 hpb.2.1 hrb.2.2.1 hrb.2.2.2
      exact encRow_bounds hpair.1 hpair.2 hzb.2.2.2.2.1 (hzb.2.2.2.2.2.trans hINL)
  · cases hQ : Q.succ ((r - 1) % (L * L) + 1) ((c - 1) % Q.M + 1) with
    | none => simp [hQ] at h
    | some β =>
      simp only [hQ, Option.elim_some, Option.some.injEq] at h; subst h
      have hβb := succBar_eq_some_bounds hQ
      exact encRow_bounds hβb.2.2.2.2.1 (hQN ▸ hβb.2.2.2.2.2) hrb.2.2.1 hrb.2.2.2

theorem lem7Pred_bounds {I Q : GridInstance} {L r' c' r : ℕ}
    (hL : 1 ≤ L) (hQN : Q.N = L * L)
    (h : lem7Pred I Q L r' c' = some r) : 1 ≤ r ∧ r ≤ L * L * L := by
  have hdom := lem7Pred_dom_bounds h
  have hrb := decode_row_bounds hL hdom.1 hdom.2.1
  have hpb := decode_pairL_bounds hL hrb.1 hrb.2.1
  unfold lem7Pred at h
  have hdomt : (decide (1 ≤ r') && decide (r' ≤ L * L * L) &&
      decide (2 ≤ c') && decide (c' ≤ I.M * Q.M)) = true := by
    simp [hdom]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdomt)] at h
  dsimp only at h
  split_ifs at h with hk hy hs
  · cases h
    have hpair := encPairL_bounds hpb.1 hpb.2.1 le_rfl hL
    exact encRow_bounds hpair.1 hpair.2 hpb.2.2.1 hpb.2.2.2
  · cases hQ : Q.pred ((r' - 1) % (L * L) + 1) ((c' - 1) % Q.M + 1) with
    | none => simp [hQ] at h
    | some β =>
      simp only [hQ, Option.elim_some, Option.some.injEq] at h; subst h
      have hβb := predBar_eq_some_bounds hQ
      exact encRow_bounds hβb.2.2.2.2.2.1 (hQN ▸ hβb.2.2.2.2.2.2) hrb.2.2.1 hrb.2.2.2

/-- Evaluation of `lem7Succ` on an encoded block-boundary coordinate `(encRow L (encPairL L i j) x,
encCol Q.M Q.M y)`. -/
theorem lem7Succ_enc_last {I Q : GridInstance} {L i j x y : ℕ}
    (hi1 : 1 ≤ i) (hiL : i ≤ L) (hj1 : 1 ≤ j) (hjL : j ≤ L)
    (hx1 : 1 ≤ x) (hxL : x ≤ L) (hQM : 1 ≤ Q.M) (hy1 : 1 ≤ y) (hyM : y + 1 ≤ I.M) :
    lem7Succ I Q L (encRow L (encPairL L i j) x) (encCol Q.M Q.M y) =
      if j = 1 then
        (I.succ x y).elim none fun z => some (encRow L (encPairL L i x) z)
      else none := by
  have hpair := encPairL_bounds hi1 hiL hj1 hjL
  have hrow := encRow_bounds hpair.1 hpair.2 hx1 hxL
  have hcol := encCol_bounds (M := I.M) hQM le_rfl hy1 (by omega)
  have hcol1 : encCol Q.M Q.M y + 1 ≤ I.M * Q.M := by
    rw [encCol_succ_eq hy1]
    exact (encCol_bounds (M := I.M) le_rfl hQM (by omega) hyM).2
  have hdom : (decide (1 ≤ encRow L (encPairL L i j) x) &&
      decide (encRow L (encPairL L i j) x ≤ L * L * L) &&
      decide (1 ≤ encCol Q.M Q.M y) && decide (encCol Q.M Q.M y + 1 ≤ I.M * Q.M)) = true := by
    simp [hrow, hcol.1, hcol1]
  have hdrow := encRow_decode hpair.1 hpair.2 hx1
  have hdpair := encPairL_decode hi1 hiL hj1
  have hdcol := encCol_decode hQM le_rfl hy1
  unfold lem7Succ
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)]
  dsimp only
  rw [hdrow.1, hdrow.2, hdpair.1, hdpair.2, hdcol.1, hdcol.2]
  simp only [decide_true, ↓reduceIte, decide_eq_true_eq]

/-- Evaluation of `lem7Succ` on an encoded interior coordinate `(encRow L α x, encCol Q.M k y)`
with `k < Q.M`. -/
theorem lem7Succ_enc_mid {I Q : GridInstance} {L α x k y : ℕ}
    (hα1 : 1 ≤ α) (hαL : α ≤ L * L) (hx1 : 1 ≤ x) (hxL : x ≤ L)
    (hk1 : 1 ≤ k) (hklt : k < Q.M) (hy1 : 1 ≤ y) (hyM : y ≤ I.M) :
    lem7Succ I Q L (encRow L α x) (encCol Q.M k y) =
      if (I.succ x y).isSome then
        (Q.succ α k).elim none fun β => some (encRow L β x)
      else none := by
  have hrow := encRow_bounds hα1 hαL hx1 hxL
  have hcol := encCol_bounds (M := I.M) (M' := Q.M) hk1 (by omega) hy1 hyM
  have hcol1 : encCol Q.M k y + 1 ≤ I.M * Q.M := by
    rw [encCol_succ_lt]
    exact (encCol_bounds (M := I.M) (M' := Q.M) (by omega) (by omega) hy1 hyM).2
  have hdom : (decide (1 ≤ encRow L α x) && decide (encRow L α x ≤ L * L * L) &&
      decide (1 ≤ encCol Q.M k y) && decide (encCol Q.M k y + 1 ≤ I.M * Q.M)) = true := by
    simp [hrow, hcol.1, hcol1]
  have hdrow := encRow_decode hα1 hαL hx1
  have hdcol := encCol_decode (M' := Q.M) hk1 (by omega) hy1
  unfold lem7Succ
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)]
  dsimp only
  rw [hdrow.1, hdrow.2, hdcol.1, hdcol.2]
  have hkne : ¬ (decide (k = Q.M) = true) := by simp; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hkne)]

/-- Evaluation of `lem7Pred` on an encoded block-start coordinate `(encRow L (encPairL L i' j') x',
encCol Q.M 1 y')` with `2 ≤ y'`. -/
theorem lem7Pred_enc_first {I Q : GridInstance} {L i' j' x' y' : ℕ}
    (hi1 : 1 ≤ i') (hiL : i' ≤ L) (hj1 : 1 ≤ j') (hjL : j' ≤ L)
    (hx1 : 1 ≤ x') (hxL : x' ≤ L) (hQM : 1 ≤ Q.M) (hy2 : 2 ≤ y') (hyM : y' ≤ I.M) :
    lem7Pred I Q L (encRow L (encPairL L i' j') x') (encCol Q.M 1 y') =
      if I.succ j' (y' - 1) = some x' then
        some (encRow L (encPairL L i' 1) j')
      else none := by
  have hpair := encPairL_bounds hi1 hiL hj1 hjL
  have hrow := encRow_bounds hpair.1 hpair.2 hx1 hxL
  have hcol := encCol_bounds (M := I.M) (M' := Q.M) le_rfl hQM (by omega) hyM
  have hcol2 : 2 ≤ encCol Q.M 1 y' := by
    unfold encCol
    have : 1 * 1 ≤ (y' - 1) * Q.M := Nat.mul_le_mul (by omega) hQM
    omega
  have hdom : (decide (1 ≤ encRow L (encPairL L i' j') x') &&
      decide (encRow L (encPairL L i' j') x' ≤ L * L * L) &&
      decide (2 ≤ encCol Q.M 1 y') && decide (encCol Q.M 1 y' ≤ I.M * Q.M)) = true := by
    simp [hrow, hcol2, hcol.2]
  have hdrow := encRow_decode hpair.1 hpair.2 hx1
  have hdpair := encPairL_decode hi1 hiL hj1
  have hdcol := encCol_decode (M' := Q.M) (k := 1) (y := y') le_rfl hQM (by omega)
  unfold lem7Pred
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)]
  dsimp only
  rw [hdrow.1, hdrow.2, hdpair.1, hdpair.2, hdcol.1, hdcol.2]
  simp only [decide_true, ↓reduceIte, hy2, Bool.true_and, decide_eq_true_eq]

/-- Evaluation of `lem7Pred` on an encoded interior coordinate `(encRow L α' x', encCol Q.M k' y')`
with `2 ≤ k' ≤ Q.M`. -/
theorem lem7Pred_enc_mid {I Q : GridInstance} {L α' x' k' y' : ℕ}
    (hα1 : 1 ≤ α') (hαL : α' ≤ L * L) (hx1 : 1 ≤ x') (hxL : x' ≤ L)
    (hk2 : 2 ≤ k') (hkM' : k' ≤ Q.M) (hy1 : 1 ≤ y') (hyM : y' ≤ I.M) :
    lem7Pred I Q L (encRow L α' x') (encCol Q.M k' y') =
      if (I.succ x' y').isSome then
        (Q.pred α' k').elim none fun β => some (encRow L β x')
      else none := by
  have hrow := encRow_bounds hα1 hαL hx1 hxL
  have hcol := encCol_bounds (M := I.M) (M' := Q.M) (by omega) hkM' hy1 hyM
  have hcol2 : 2 ≤ encCol Q.M k' y' := by unfold encCol; omega
  have hdom : (decide (1 ≤ encRow L α' x') && decide (encRow L α' x' ≤ L * L * L) &&
      decide (2 ≤ encCol Q.M k' y') && decide (encCol Q.M k' y' ≤ I.M * Q.M)) = true := by
    simp [hrow, hcol2, hcol.2]
  have hdrow := encRow_decode hα1 hαL hx1
  have hdcol := encCol_decode (M' := Q.M) (by omega) hkM' hy1
  unfold lem7Pred
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)]
  dsimp only
  rw [hdrow.1, hdrow.2, hdcol.1, hdcol.2]
  have hkne : ¬ (decide (k' = 1) = true) := by simp; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hkne)]

/-- Consistency of `lem7Succ` and `lem7Pred` whenever `Q.r = true`. -/
theorem lem7Succ_iff_lem7Pred {I Q : GridInstance} {L r r' c : ℕ}
    (hQr : Q.r = true) (hL : 1 ≤ L) (hINL : I.N ≤ L) (hQN : Q.N = L * L) (hQM : 1 ≤ Q.M) :
    lem7Succ I Q L r c = some r' ↔ lem7Pred I Q L r' (c + 1) = some r := by
  constructor
  · intro hS
    have hdom := lem7Succ_dom_bounds hS
    have hrb := decode_row_bounds hL hdom.1 hdom.2.1
    have hpb := decode_pairL_bounds hL hrb.1 hrb.2.1
    have hcb := decode_col_bounds (M := I.M) hQM hdom.2.2.1 (by omega)
    set α := (r - 1) % (L * L) + 1
    set x := (r - 1) / (L * L) + 1
    set i := (α - 1) % L + 1
    set j := (α - 1) / L + 1
    set k := (c - 1) % Q.M + 1
    set y := (c - 1) / Q.M + 1
    have hr_eq : r = encRow L α x := (decode_encRow hdom.1).symm
    have hα_eq : α = encPairL L i j := (decode_encPairL hrb.1).symm
    have hc_eq : c = encCol Q.M k y := (decode_encCol hdom.2.2.1).symm
    by_cases hk : k = Q.M
    · have hyM : y + 1 ≤ I.M := by
        have hc_eq' : c = encCol Q.M Q.M y := hk ▸ hc_eq
        have hc1 : encCol Q.M Q.M y + 1 ≤ I.M * Q.M := hc_eq' ▸ hdom.2.2.2
        unfold encCol at hc1
        have : y * Q.M < I.M * Q.M := by
          have hyq : y * Q.M = Q.M + (y - 1) * Q.M := by
            calc y * Q.M = (1 + (y - 1)) * Q.M := by rw [show 1 + (y - 1) = y by omega]
              _ = Q.M + (y - 1) * Q.M := by ring
          omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
      rw [hr_eq, hα_eq, hc_eq, hk,
        lem7Succ_enc_last hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2 hrb.2.2.1 hrb.2.2.2 hQM hcb.2.2.1 hyM]
        at hS
      split_ifs at hS with hj
      cases hI : I.succ x y with
      | none => simp [hI] at hS
      | some z =>
        simp only [hI, Option.elim_some, Option.some.injEq] at hS; subst hS
        have hzb := succBar_eq_some_bounds hI
        rw [hc_eq, hk, encCol_succ_eq hcb.2.2.1,
          lem7Pred_enc_first hpb.1 hpb.2.1 hrb.2.2.1 hrb.2.2.2 hzb.2.2.2.2.1
            (hzb.2.2.2.2.2.trans hINL) hQM (by omega) hyM]
        simp only [Nat.add_sub_cancel, hI, ↓reduceIte, hr_eq, hα_eq, hj]
    · have hklt : k < Q.M := by omega
      rw [hr_eq, hc_eq,
        lem7Succ_enc_mid hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hcb.1 hklt hcb.2.2.1 hcb.2.2.2] at hS
      split_ifs at hS with hIs
      cases hQ : Q.succ α k with
      | none => simp [hQ] at hS
      | some β =>
        simp only [hQ, Option.elim_some, Option.some.injEq] at hS; subst hS
        have hβb := succBar_eq_some_bounds hQ
        rw [hc_eq, encCol_succ_lt,
          lem7Pred_enc_mid hβb.2.2.2.2.1 (hQN ▸ hβb.2.2.2.2.2) hrb.2.2.1 hrb.2.2.2
            (by omega) (by omega) hcb.2.2.1 hcb.2.2.2]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hIs), (grid_succ_iff_pred hQr).mp hQ]
        simp only [Option.elim_some, hr_eq]
  · intro hP
    have hdom := lem7Pred_dom_bounds hP
    have hrb := decode_row_bounds hL hdom.1 hdom.2.1
    have hpb := decode_pairL_bounds hL hrb.1 hrb.2.1
    have hcb := decode_col_bounds hQM (by omega : 1 ≤ c + 1) hdom.2.2.2
    set α' := (r' - 1) % (L * L) + 1
    set x' := (r' - 1) / (L * L) + 1
    set i' := (α' - 1) % L + 1
    set j' := (α' - 1) / L + 1
    set k' := (c + 1 - 1) % Q.M + 1
    set y' := (c + 1 - 1) / Q.M + 1
    have hr'_eq : r' = encRow L α' x' := (decode_encRow hdom.1).symm
    have hα'_eq : α' = encPairL L i' j' := (decode_encPairL hrb.1).symm
    have hc1_eq : c + 1 = encCol Q.M k' y' := (decode_encCol (by omega)).symm
    by_cases hk' : k' = 1
    · have hy2 : 2 ≤ y' := by
        by_contra hlt
        have hy1 : y' = 1 := by omega
        have : c + 1 = 1 := by rw [hc1_eq, hk', hy1]; unfold encCol; omega
        omega
      rw [hr'_eq, hα'_eq, hc1_eq, hk',
        lem7Pred_enc_first hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2 hrb.2.2.1 hrb.2.2.2 hQM hy2
          hcb.2.2.2] at hP
      split_ifs at hP with hI
      cases hP
      have hc_eq : c = encCol Q.M Q.M (y' - 1) := by
        have hc1' : c + 1 = encCol Q.M 1 y' := hk' ▸ hc1_eq
        have hstep := encCol_succ_eq (M' := Q.M) (y := y' - 1) (by omega)
        rw [show y' - 1 + 1 = y' by omega] at hstep
        omega
      rw [hc_eq, lem7Succ_enc_last hpb.1 hpb.2.1 le_rfl hL hpb.2.2.1 hpb.2.2.2 hQM
        (by omega) (by omega)]
      simp only [↓reduceIte, hI, Option.elim_some, hr'_eq, hα'_eq]
    · have hk2 : 2 ≤ k' := by omega
      rw [hr'_eq, hc1_eq,
        lem7Pred_enc_mid hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 hk2 hcb.2.1 hcb.2.2.1 hcb.2.2.2] at hP
      split_ifs at hP with hIs
      cases hQ : Q.pred α' k' with
      | none => simp [hQ] at hP
      | some β =>
        simp only [hQ, Option.elim_some, Option.some.injEq] at hP; subst hP
        have hβb := predBar_eq_some_bounds hQ
        have hc_eq : c = encCol Q.M (k' - 1) y' := by
          have hstep := encCol_succ_lt (M' := Q.M) (k := k' - 1) (y := y')
          rw [show k' - 1 + 1 = k' by omega] at hstep
          omega
        rw [hc_eq, lem7Succ_enc_mid hβb.2.2.2.2.2.1 (hQN ▸ hβb.2.2.2.2.2.2)
          hrb.2.2.1 hrb.2.2.2 (by omega) (by omega) hcb.2.2.1 hcb.2.2.2]
        have hQS : Q.succ β (k' - 1) = some α' :=
          (grid_succ_iff_pred hQr).mpr (by rw [show k' - 1 + 1 = k' by omega]; exact hQ)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hIs), hQS]
        simp only [Option.elim_some, hr'_eq]

theorem computableInPolyTime_lem7Succ {α : Type} {enc : α ↪ List Bool}
    {I Q : α → GridInstance} {L r c : α → ℕ}
    (hI : ComputableInPolyTime I enc encGridInstance)
    (hQ : ComputableInPolyTime Q enc encGridInstance)
    (hL : ComputableInPolyTime L enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => lem7Succ (I a) (Q a) (L a) (r a) (c a))
      enc (encOption encNat) := by
  have hIM := encGridInstance_M_polyTime hI
  have hQM := encGridInstance_M_polyTime hQ
  have hLL := binary_mul' hL hL
  have hLLL := binary_mul' hLL hL
  have hMM := binary_mul' hIM hQM
  have hr1 := binary_sub' hr (const 1)
  have hc1 := binary_sub' hc (const 1)
  have hα := binary_add' (binary_mod' hr1 hLL) (const 1)
  have hx := binary_add' (binary_div' hr1 hLL) (const 1)
  have hα1 := binary_sub' hα (const 1)
  have hi := binary_add' (binary_mod' hα1 hL) (const 1)
  have hj := binary_add' (binary_div' hα1 hL) (const 1)
  have hk := binary_add' (binary_mod' hc1 hQM) (const 1)
  have hy := binary_add' (binary_div' hc1 hQM) (const 1)
  have hIS := computableInPolyTime_succBar
    (encGridInstance_N_polyTime hI) hIM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx hy
  have hQS := computableInPolyTime_succBar
    (encGridInstance_N_polyTime hQ) hQM (encGridInstance_r_polyTime hQ)
    (encGridInstance_S_polyTime hQ) (encGridInstance_P_polyTime hQ) hα hk
  have hdom := polyTime_and (polyTime_and (polyTime_and
    (polyTime_le (const 1) hr) (polyTime_le hr hLLL))
    (polyTime_le (const 1) hc)) (polyTime_le (binary_add' hc (const 1)) hMM)
  have hpair_ix := binary_add' hi (binary_mul' (binary_sub' hx (const 1)) hL)
  have hbr1 : ComputableInPolyTime (fun a =>
      (I a |>.succ ((r a - 1) / (L a * L a) + 1) ((c a - 1) / (Q a).M + 1)).elim none fun z =>
        some (encRow (L a) (encPairL (L a) (((r a - 1) % (L a * L a) + 1 - 1) % L a + 1)
          ((r a - 1) / (L a * L a) + 1)) z)) enc (encOption encNat) :=
    polyTime_optElim hIS polyTime_none (polyTime_some
      (binary_add' (hpair_ix.comp (fst _ _))
        (binary_mul' (binary_sub' (snd _ _) (const 1)) (hLL.comp (fst _ _)))))
  have hbr2 : ComputableInPolyTime (fun a =>
      (Q a |>.succ ((r a - 1) % (L a * L a) + 1) ((c a - 1) % (Q a).M + 1)).elim none fun β =>
        some (encRow (L a) β ((r a - 1) / (L a * L a) + 1))) enc (encOption encNat) :=
    polyTime_optElim hQS polyTime_none (polyTime_some
      (binary_add' (snd _ _)
        (binary_mul' (binary_sub' (hx.comp (fst _ _)) (const 1)) (hLL.comp (fst _ _)))))
  exact ComputableInPolyTime.ite hdom
    (ComputableInPolyTime.ite (polyTime_eq hk hQM)
      (ComputableInPolyTime.ite (polyTime_eq hj (const 1)) hbr1 polyTime_none)
      (ComputableInPolyTime.ite (optionIsSome hIS) hbr2 polyTime_none))
    polyTime_none

theorem computableInPolyTime_lem7Pred {α : Type} {enc : α ↪ List Bool}
    {I Q : α → GridInstance} {L r' c' : α → ℕ}
    (hI : ComputableInPolyTime I enc encGridInstance)
    (hQ : ComputableInPolyTime Q enc encGridInstance)
    (hL : ComputableInPolyTime L enc encNat)
    (hr' : ComputableInPolyTime r' enc encNat)
    (hc' : ComputableInPolyTime c' enc encNat) :
    ComputableInPolyTime (fun a => lem7Pred (I a) (Q a) (L a) (r' a) (c' a))
      enc (encOption encNat) := by
  have hIM := encGridInstance_M_polyTime hI
  have hQM := encGridInstance_M_polyTime hQ
  have hLL := binary_mul' hL hL
  have hLLL := binary_mul' hLL hL
  have hMM := binary_mul' hIM hQM
  have hr1 := binary_sub' hr' (const 1)
  have hc1 := binary_sub' hc' (const 1)
  have hα' := binary_add' (binary_mod' hr1 hLL) (const 1)
  have hx' := binary_add' (binary_div' hr1 hLL) (const 1)
  have hα'1 := binary_sub' hα' (const 1)
  have hi' := binary_add' (binary_mod' hα'1 hL) (const 1)
  have hj' := binary_add' (binary_div' hα'1 hL) (const 1)
  have hk' := binary_add' (binary_mod' hc1 hQM) (const 1)
  have hy' := binary_add' (binary_div' hc1 hQM) (const 1)
  have hIS1 := computableInPolyTime_succBar
    (encGridInstance_N_polyTime hI) hIM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI)
    hj' (binary_sub' hy' (const 1))
  have hIS2 := computableInPolyTime_succBar
    (encGridInstance_N_polyTime hI) hIM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx' hy'
  have hQP := computableInPolyTime_predBar
    (encGridInstance_N_polyTime hQ) hQM (encGridInstance_r_polyTime hQ)
    (encGridInstance_S_polyTime hQ) (encGridInstance_P_polyTime hQ) hα' hk'
  have hdom := polyTime_and (polyTime_and (polyTime_and
    (polyTime_le (const 1) hr') (polyTime_le hr' hLLL))
    (polyTime_le (const 2) hc')) (polyTime_le hc' hMM)
  have hIeq := polyTime_optEqSome hIS1 hx'
  have hbr1_val := polyTime_some (binary_add'
    (binary_add' hi' (binary_mul' (binary_sub' (const 1) (const 1)) hL))
    (binary_mul' (binary_sub' hj' (const 1)) hLL))
  have hbr2 : ComputableInPolyTime (fun a =>
      (Q a |>.pred ((r' a - 1) % (L a * L a) + 1) ((c' a - 1) % (Q a).M + 1)).elim none fun β =>
        some (encRow (L a) β ((r' a - 1) / (L a * L a) + 1))) enc (encOption encNat) :=
    polyTime_optElim hQP polyTime_none (polyTime_some
      (binary_add' (snd _ _)
        (binary_mul' (binary_sub' (hx'.comp (fst _ _)) (const 1)) (hLL.comp (fst _ _)))))
  exact ComputableInPolyTime.ite hdom
    (ComputableInPolyTime.ite (polyTime_eq hk' (const 1))
      (ComputableInPolyTime.ite (polyTime_and (polyTime_le (const 2) hy') hIeq)
        hbr1_val polyTime_none)
      (ComputableInPolyTime.ite (optionIsSome hIS2) hbr2 polyTime_none))
    polyTime_none

/-! ### Step 5: Reusable base-solution back-map `lem7BaseBack` -/

/-- Reusable base-solution decoder for the Lemma 7 product grid `[L^3] × [I.M * Q.M]`.
Given a base `GridSolution` bitstring `w` (for either `SoPL` or `SoDNoMerge`), outputs either
`false :: w_I` (a `GridRel I` witness) or `true :: w_Q` (a `GridRel Q` witness) without
inspecting `Q.pred`. -/
def lem7BaseBack (I Q : GridInstance) (L : ℕ) (w : List Bool) : List Bool :=
  let Nhat := L * L * L
  let b0 := w.getD 0 false
  let b1 := w.getD 1 false
  let b2 := w.getD 2 false
  let r := decodeSolX1 Nhat w
  let c := decodeSolY Nhat w
  if !b0 && !b1 && !b2 then
    if (I.succ 1 1).isSome then
      true :: encodeSolBits Q.N Q.M false false false 1 0 0
    else
      false :: encodeSolBits I.N I.M false false false 1 0 0
  else
    let r' := (lem7Succ I Q L r c).getD 0
    let α := (r - 1) % (L * L) + 1
    let α' := (r' - 1) % (L * L) + 1
    let x' := (r' - 1) / (L * L) + 1
    let j' := (α' - 1) / L + 1
    let k' := c % Q.M + 1
    let y' := c / Q.M + 1
    if decide (k' = 1) then
      if (I.succ x' y').isSome then
        true :: encodeSolBits Q.N Q.M false false false α' 0 0
      else if decide (y' = I.M) then
        false :: encodeSolBits I.N I.M false false true j' 0 0
      else
        false :: encodeSolBits I.N I.M false true false j' 0 (y' - 1)
    else if decide (k' = Q.M) then
      true :: encodeSolBits Q.N Q.M false false true α 0 0
    else
      true :: encodeSolBits Q.N Q.M false true false α 0 (k' - 1)

theorem computableInPolyTime_lem7BaseBack {α : Type} {enc : α ↪ List Bool}
    {I Q : α → GridInstance} {L : α → ℕ} {w : α → List Bool}
    (hI : ComputableInPolyTime I enc encGridInstance)
    (hQ : ComputableInPolyTime Q enc encGridInstance)
    (hL : ComputableInPolyTime L enc encNat)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => lem7BaseBack (I a) (Q a) (L a) (w a)) enc encBits := by
  have hIN := encGridInstance_N_polyTime hI; have hIM := encGridInstance_M_polyTime hI
  have hQN := encGridInstance_N_polyTime hQ; have hQM := encGridInstance_M_polyTime hQ
  have hLL := binary_mul' hL hL
  have hNhat := binary_mul' hLL hL
  have hb0 : ComputableInPolyTime (fun a => (w a).getD 0 false) enc encBool := by polytime
  have hb1 : ComputableInPolyTime (fun a => (w a).getD 1 false) enc encBool := by polytime
  have hb2 : ComputableInPolyTime (fun a => (w a).getD 2 false) enc encBool := by polytime
  have hr := computableInPolyTime_decodeSolX1 hNhat hw
  have hc := computableInPolyTime_decodeSolY hNhat hw
  have hIS11 := computableInPolyTime_succBar hIN hIM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) (const 1) (const 1)
  have hr' := optionGetDWithInput (computableInPolyTime_lem7Succ hI hQ hL hr hc) (const 0)
  have hα := binary_add' (binary_mod' (binary_sub' hr (const 1)) hLL) (const 1)
  have hα' := binary_add' (binary_mod' (binary_sub' hr' (const 1)) hLL) (const 1)
  have hx' := binary_add' (binary_div' (binary_sub' hr' (const 1)) hLL) (const 1)
  have hj' := binary_add' (binary_div' (binary_sub' hα' (const 1)) hL) (const 1)
  have hk' := binary_add' (binary_mod' hc hQM) (const 1)
  have hy' := binary_add' (binary_div' hc hQM) (const 1)
  have hIS' := computableInPolyTime_succBar hIN hIM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx' hy'
  have htag := polyTime_and (polyTime_and (bool_not.comp hb0) (bool_not.comp hb1))
    (bool_not.comp hb2)
  have hout0 := ComputableInPolyTime.ite (optionIsSome hIS11)
    (polyTime_consBits true (computableInPolyTime_encodeSolBits hQN hQM
      (const false) (const false) (const false) (const 1) (const 0) (const 0)))
    (polyTime_consBits false (computableInPolyTime_encodeSolBits hIN hIM
      (const false) (const false) (const false) (const 1) (const 0) (const 0)))
  have hout1a := ComputableInPolyTime.ite (optionIsSome hIS')
    (polyTime_consBits true (computableInPolyTime_encodeSolBits hQN hQM
      (const false) (const false) (const false) hα' (const 0) (const 0)))
    (ComputableInPolyTime.ite (polyTime_eq hy' hIM)
      (polyTime_consBits false (computableInPolyTime_encodeSolBits hIN hIM
        (const false) (const false) (const true) hj' (const 0) (const 0)))
      (polyTime_consBits false (computableInPolyTime_encodeSolBits hIN hIM
        (const false) (const true) (const false) hj' (const 0) (binary_sub' hy' (const 1)))))
  have hout1b := polyTime_consBits true (computableInPolyTime_encodeSolBits hQN hQM
    (const false) (const false) (const true) hα (const 0) (const 0))
  have hout1c := polyTime_consBits true (computableInPolyTime_encodeSolBits hQN hQM
    (const false) (const true) (const false) hα (const 0) (binary_sub' hk' (const 1)))
  exact ComputableInPolyTime.ite htag hout0
    (ComputableInPolyTime.ite (polyTime_eq hk' (const 1)) hout1a
      (ComputableInPolyTime.ite (polyTime_eq hk' hQM) hout1b hout1c))

private theorem lem7BaseBack_missingPigeon {I Q : GridInstance} {L : ℕ}
    (hI : I.IsSoD) (hQM : 2 ≤ Q.M) (hL2 : 2 ≤ L) (hQA : Q.A = L * L)
    (hS : lem7Succ I Q L 1 1 = none) :
    searchMeet GridRel GridRel (I, Q)
      (lem7BaseBack I Q L (encodeSolBits (L * L * L) (I.M * Q.M) false false false 1 0 0)) := by
  have _hIM : 2 ≤ I.M := hI.1.2.2.1
  have hL1 : 1 ≤ L := by omega
  have hLL1 : 1 ≤ L * L := by nlinarith
  have h1r : encRow L 1 1 = 1 := by unfold encRow; simp
  have h1c : encCol Q.M 1 1 = 1 := by unfold encCol; simp
  have hS' : lem7Succ I Q L (encRow L 1 1) (encCol Q.M 1 1) = none := by rwa [h1r, h1c]
  rw [lem7Succ_enc_mid le_rfl hLL1 le_rfl hL1 le_rfl (by omega) le_rfl (by omega)] at hS'
  have hrt := decodeSolBits_fields (N := L * L * L) (M := I.M * Q.M)
    (b₀ := false) (b₁ := false) (b₂ := false) (x₁ := 1) (y := 0) (by nlinarith) (Nat.zero_le _)
  unfold lem7BaseBack; dsimp only
  rw [hrt.1, hrt.2.1, hrt.2.2.1]
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
  cases hIS : I.succ 1 1 with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine searchMeet_false_cons.mpr ?_; dsimp only
    exact gridRel_iff.mpr ⟨.missingPigeon 1, encodeGridSolution_missingPigeon _ _ _,
      isGridSolution_missingPigeon_iff.mpr ⟨le_rfl, by rw [hI.2.2.2.1], hIS⟩⟩
  | some _ =>
    simp only [hIS, Option.isSome_some, ↓reduceIte] at hS' ⊢
    have hQS : Q.succ 1 1 = none := by
      cases hq : Q.succ 1 1 with | none => rfl | some _ => simp [hq] at hS'
    refine searchMeet_true_cons.mpr ?_; dsimp only
    exact gridRel_iff.mpr ⟨.missingPigeon 1, encodeGridSolution_missingPigeon _ _ _,
      isGridSolution_missingPigeon_iff.mpr ⟨le_rfl, by omega, hQS⟩⟩

private theorem lem7BaseBack_invalidHole_false {I Q : GridInstance} {L r r' : ℕ}
    (hIM : 2 ≤ I.M) (hQM : 2 ≤ Q.M) (hL1 : 1 ≤ L) (hr1 : 1 ≤ r) (hrN : r ≤ L * L * L)
    (hS : lem7Succ I Q L r (I.M * Q.M - 1) = some r') : False := by
  have hrb := decode_row_bounds hL1 hr1 hrN
  have hlast : I.M * Q.M - 1 = encCol Q.M (Q.M - 1) I.M := by
    unfold encCol
    have hmul : I.M * Q.M = Q.M + (I.M - 1) * Q.M := by
      calc I.M * Q.M = (1 + (I.M - 1)) * Q.M := by rw [show 1 + (I.M - 1) = I.M by omega]
        _ = Q.M + (I.M - 1) * Q.M := by ring
    omega
  rw [← decode_encRow (L := L) hr1, hlast,
    lem7Succ_enc_mid hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 (by omega) (by omega) (by omega) le_rfl]
    at hS
  have hnone : I.succ ((r - 1) / (L * L) + 1) I.M = none := by
    cases hi : I.succ ((r - 1) / (L * L) + 1) I.M with
    | none => rfl
    | some v => have := (succBar_eq_some_bounds hi).2.2.2.1; omega
  simp [hnone] at hS

private theorem lem7BaseBack_interception_k1 {I Q : GridInstance} {L r r' c : ℕ}
    (hI : I.IsSoD) (hQM : 2 ≤ Q.M) (hL1 : 1 ≤ L) (hINL : I.N ≤ L) (hQA : Q.A = L * L)
    (hr1 : 1 ≤ r) (hrN : r ≤ L * L * L) (hcM : c + 2 ≤ I.M * Q.M)
    (hk'1 : c % Q.M + 1 = 1)
    (hS1 : lem7Succ I Q L r c = some r') (hS2 : lem7Succ I Q L r' (c + 1) = none) :
    let α' := (r' - 1) % (L * L) + 1
    let x' := (r' - 1) / (L * L) + 1
    let j' := (α' - 1) / L + 1
    let y' := c / Q.M + 1
    searchMeet GridRel GridRel (I, Q)
      (if (I.succ x' y').isSome then
        true :: encodeSolBits Q.N Q.M false false false α' 0 0
      else if decide (y' = I.M) then
        false :: encodeSolBits I.N I.M false false true j' 0 0
      else
        false :: encodeSolBits I.N I.M false true false j' 0 (y' - 1)) := by
  dsimp only
  have hrb := decode_row_bounds hL1 hr1 hrN
  have hpb := decode_pairL_bounds hL1 hrb.1 hrb.2.1
  have hcb' := decode_col_bounds (M := I.M) (by omega) (by omega : 1 ≤ c + 1)
    (by omega : c + 1 ≤ I.M * Q.M)
  have hy'M : c / Q.M + 1 ≤ I.M := by simpa only [Nat.add_sub_cancel] using hcb'.2.2.2
  have hc1_eq : c + 1 = encCol Q.M 1 (c / Q.M + 1) := by
    have h0 := (decode_encCol (M' := Q.M) (c := c + 1) (by omega)).symm
    simpa only [Nat.add_sub_cancel, hk'1] using h0
  have hy'2 : 2 ≤ c / Q.M + 1 := by
    cases hq : c / Q.M with
    | zero =>
      have : c + 1 = 1 := by rw [hc1_eq, hq]; unfold encCol; omega
      have hdom := lem7Succ_dom_bounds hS1
      omega
    | succ _ => omega
  have hc_last : c = encCol Q.M Q.M (c / Q.M) := by
    have hstep := encCol_succ_eq (M' := Q.M) (y := c / Q.M) (by omega)
    omega
  have hr_eq : r = encRow L (encPairL L (((r - 1) % (L * L) + 1 - 1) % L + 1)
      (((r - 1) % (L * L) + 1 - 1) / L + 1)) ((r - 1) / (L * L) + 1) := by
    rw [decode_encPairL hrb.1, decode_encRow hr1]
  rw [hr_eq, hc_last, lem7Succ_enc_last hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2 hrb.2.2.1 hrb.2.2.2
    (by omega) (by omega) (by omega)] at hS1
  split_ifs at hS1 with hj1
  cases hIS : I.succ ((r - 1) / (L * L) + 1) (c / Q.M) with
  | none => simp [hIS] at hS1
  | some z =>
    simp only [hIS, Option.elim_some, Option.some.injEq] at hS1; subst hS1
    have hzb := succBar_eq_some_bounds hIS
    have hpair_ix := encPairL_bounds hpb.1 hpb.2.1 hrb.2.2.1 hrb.2.2.2
    have hdr' := encRow_decode hpair_ix.1 hpair_ix.2 hzb.2.2.2.2.1
    have hdp' := encPairL_decode hpb.1 hpb.2.1 hrb.2.2.1
    rw [hdr'.1, hdr'.2, hdp'.2]
    rw [hc1_eq, lem7Succ_enc_mid hpair_ix.1 hpair_ix.2 hzb.2.2.2.2.1
      (hzb.2.2.2.2.2.trans hINL) le_rfl (by omega) (by omega) hy'M] at hS2
    cases hIS2 : I.succ z (c / Q.M + 1) with
    | some _ =>
      rw [hIS2, Option.isSome_some, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hS2
      rw [Option.isSome_some, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have hQS : Q.succ (encPairL L (((r - 1) % (L * L) + 1 - 1) % L + 1)
          ((r - 1) / (L * L) + 1)) 1 = none := by
        cases hq : Q.succ (encPairL L (((r - 1) % (L * L) + 1 - 1) % L + 1)
            ((r - 1) / (L * L) + 1)) 1 with
        | none => rfl
        | some _ => rw [hq] at hS2; cases hS2
      refine searchMeet_true_cons.mpr ?_; dsimp only
      exact gridRel_iff.mpr ⟨.missingPigeon _, encodeGridSolution_missingPigeon _ _ _,
        isGridSolution_missingPigeon_iff.mpr ⟨hpair_ix.1, by omega, hQS⟩⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      by_cases hy'eq : c / Q.M + 1 = I.M
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hy'eq]))]
        have hIS' : I.succ ((r - 1) / (L * L) + 1) (I.M - 1) = some z := by
          rwa [show I.M - 1 = c / Q.M by omega]
        refine searchMeet_false_cons.mpr ?_; dsimp only
        exact gridRel_iff.mpr ⟨.invalidHole _, encodeGridSolution_invalidHole _ _ _,
          isGridSolution_invalidHole_iff.mpr ⟨hzb.1, hzb.2.1, z, hIS', by rw [hI.2.2.2.2]; omega⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hy'eq]))]
        simp only [Nat.add_sub_cancel]
        refine searchMeet_false_cons.mpr ?_; dsimp only
        exact gridRel_iff.mpr ⟨.interception _ (c / Q.M), encodeGridSolution_interception _ _ _ _,
          isGridSolution_interception_iff.mpr ⟨hzb.1, hzb.2.1, by omega, by omega, z, hIS, hIS2⟩⟩

private theorem lem7BaseBack_interception_gt1 {I Q : GridInstance} {L r r' c : ℕ}
    (hQM : 2 ≤ Q.M) (hL1 : 1 ≤ L) (hQN : Q.N = L * L) (hQB : Q.B = L)
    (hr1 : 1 ≤ r) (hrN : r ≤ L * L * L) (hcM : c + 2 ≤ I.M * Q.M)
    (hk'1 : c % Q.M + 1 ≠ 1)
    (hS1 : lem7Succ I Q L r c = some r') (hS2 : lem7Succ I Q L r' (c + 1) = none) :
    let α := (r - 1) % (L * L) + 1
    let k' := c % Q.M + 1
    searchMeet GridRel GridRel (I, Q)
      (if decide (k' = Q.M) then
        true :: encodeSolBits Q.N Q.M false false true α 0 0
      else
        true :: encodeSolBits Q.N Q.M false true false α 0 (k' - 1)) := by
  dsimp only
  have hrb := decode_row_bounds hL1 hr1 hrN
  have hcb' := decode_col_bounds (M := I.M) (by omega) (by omega : 1 ≤ c + 1)
    (by omega : c + 1 ≤ I.M * Q.M)
  have hk'M : c % Q.M + 1 ≤ Q.M := by simpa only [Nat.add_sub_cancel] using hcb'.2.1
  have hy'1 : 1 ≤ c / Q.M + 1 := Nat.succ_pos _
  have hy'M : c / Q.M + 1 ≤ I.M := by simpa only [Nat.add_sub_cancel] using hcb'.2.2.2
  have hc1_eq : c + 1 = encCol Q.M (c % Q.M + 1) (c / Q.M + 1) := by
    have h0 := (decode_encCol (M' := Q.M) (c := c + 1) (by omega)).symm
    simpa only [Nat.add_sub_cancel] using h0
  have hc_mid : c = encCol Q.M (c % Q.M) (c / Q.M + 1) := by
    have hstep := encCol_succ_lt (M' := Q.M) (k := c % Q.M) (y := c / Q.M + 1)
    omega
  rw [← decode_encRow (L := L) hr1, hc_mid,
    lem7Succ_enc_mid hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 (by omega) (by omega) hy'1 hy'M] at hS1
  split_ifs at hS1 with hIs
  cases hQ1 : Q.succ ((r - 1) % (L * L) + 1) (c % Q.M) with
  | none => simp [hQ1] at hS1
  | some β =>
    simp only [hQ1, Option.elim_some, Option.some.injEq] at hS1; subst hS1
    have hβb := succBar_eq_some_bounds hQ1
    have hβL : β ≤ L * L := hQN ▸ hβb.2.2.2.2.2
    by_cases hk'eq : c % Q.M + 1 = Q.M
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hk'eq]))]
      have hβp := decode_pairL_bounds hL1 hβb.2.2.2.2.1 hβL
      have hc1_end : c + 1 = encCol Q.M Q.M (c / Q.M + 1) := by rw [hc1_eq, hk'eq]
      have hy'lt : c / Q.M + 1 + 1 ≤ I.M := by
        have h1 : encCol Q.M Q.M (c / Q.M + 1) + 1 ≤ I.M * Q.M := hc1_end ▸ hcM
        unfold encCol at h1; simp only [Nat.add_sub_cancel] at h1
        have hmul : (c / Q.M + 1) * Q.M = Q.M + (c / Q.M) * Q.M := by ring
        have hlt : (c / Q.M + 1) * Q.M < I.M * Q.M := by omega
        have := Nat.lt_of_mul_lt_mul_right hlt
        omega
      rw [← decode_encPairL (L := L) hβb.2.2.2.2.1, hc1_end,
        lem7Succ_enc_last hβp.1 hβp.2.1 hβp.2.2.1 hβp.2.2.2 hrb.2.2.1 hrb.2.2.2
          (by omega) hy'1 hy'lt] at hS2
      have hj'ne : (β - 1) / L + 1 ≠ 1 := by
        intro hj'1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hj'1)] at hS2
        cases hIxy : I.succ ((r - 1) / (L * L) + 1) (c / Q.M + 1) with
        | none => simp [hIxy] at hIs
        | some _ => simp [hIxy] at hS2
      have hβgt : L < β := by
        have hdiv : 1 ≤ (β - 1) / L := by omega
        have hmul := Nat.div_mul_le_self (β - 1) L
        have h1 : L ≤ (β - 1) / L * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      have hQ1' : Q.succ ((r - 1) % (L * L) + 1) (Q.M - 1) = some β := by
        rwa [show Q.M - 1 = c % Q.M by omega]
      refine searchMeet_true_cons.mpr ?_; dsimp only
      exact gridRel_iff.mpr ⟨.invalidHole _, encodeGridSolution_invalidHole _ _ _,
        isGridSolution_invalidHole_iff.mpr ⟨hrb.1, by omega, β, hQ1', by omega⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hk'eq]))]
      simp only [Nat.add_sub_cancel]
      rw [hc1_eq, lem7Succ_enc_mid hβb.2.2.2.2.1 hβL hrb.2.2.1 hrb.2.2.2
        (by omega) (by omega) hy'1 hy'M] at hS2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hIs)] at hS2
      have hQ2 : Q.succ β (c % Q.M + 1) = none := by
        cases hq : Q.succ β (c % Q.M + 1) with | none => rfl | some _ => simp [hq] at hS2
      refine searchMeet_true_cons.mpr ?_; dsimp only
      exact gridRel_iff.mpr ⟨.interception _ (c % Q.M), encodeGridSolution_interception _ _ _ _,
        isGridSolution_interception_iff.mpr ⟨hrb.1, by omega, by omega, by omega, β, hQ1, hQ2⟩⟩

/-- Correctness of `lem7BaseBack` for any `SoD` instance `I` and any path-pigeonhole instance `Q`
with `Q.N = Q.A = L^2, Q.B = L` (requiring no reversibility hypothesis on `Q`). -/
theorem lem7BaseBack_correct {I Q H : GridInstance} {L : ℕ}
    (hI : I.IsSoD) (hQV : Q.Valid) (hL2 : 2 ≤ L) (hINL : I.N ≤ L)
    (hQN : Q.N = L * L) (hQA : Q.A = L * L) (hQB : Q.B = L)
    (hHN : H.N = L * L * L) (hHM : H.M = I.M * Q.M)
    (hHA : H.A = 1) (hHb : H.b = false)
    (hHsucc : ∀ r c, H.succ r c = lem7Succ I Q L r c)
    {s : GridSolution} (hs : IsGridSolution H s) :
    searchMeet GridRel GridRel (I, Q) (lem7BaseBack I Q L (encodeGridSolution H.N H.M s)) := by
  have hIM : 2 ≤ I.M := hI.1.2.2.1
  have hQM : 2 ≤ Q.M := hQV.2.2.1
  have hL1 : 1 ≤ L := by omega
  cases s with
  | missingPigeon r =>
    rcases isGridSolution_missingPigeon_iff.mp hs with ⟨hr1, hrA, hS⟩
    have hr_eq : r = 1 := by omega
    subst hr_eq; rw [hHsucc] at hS
    rw [encodeGridSolution_missingPigeon, hHN, hHM]
    exact lem7BaseBack_missingPigeon hI hQM hL2 hQA hS
  | invalidHole r =>
    rcases isGridSolution_invalidHole_iff.mp hs with ⟨hr1, hrN, r', hS, _⟩
    rw [hHsucc, hHM] at hS; rw [hHN] at hrN
    exact (lem7BaseBack_invalidHole_false hIM hQM hL1 hr1 hrN hS).elim
  | interception r c =>
    rcases isGridSolution_interception_iff.mp hs with ⟨hr1, hrN, hc1, hcM, r', hS1, hS2⟩
    rw [hHN] at hrN; rw [hHM] at hcM; rw [hHsucc] at hS1 hS2
    have hrt := decodeSolBits_fields (N := L * L * L) (M := I.M * Q.M)
      (b₀ := false) (b₁ := true) (b₂ := false) hrN (by omega : c ≤ I.M * Q.M)
    rw [encodeGridSolution_interception, hHN, hHM]
    unfold lem7BaseBack; dsimp only
    rw [hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2.1, hrt.2.2.2.2, hS1, Option.getD_some]
    simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    by_cases hk'1 : c % Q.M + 1 = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [decide_eq_true_eq]; exact hk'1))]
      exact lem7BaseBack_interception_k1 hI hQM hL1 hINL hQA hr1 hrN hcM hk'1 hS1 hS2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; exact hk'1))]
      exact lem7BaseBack_interception_gt1 hQM hL1 hQN hQB hr1 hrN hcM hk'1 hS1 hS2
  | genesis r c =>
    have hb := (isGridSolution_genesis_iff.mp hs).2.1; rw [hHb] at hb; cases hb
  | emptyHole r =>
    have hb := (isGridSolution_emptyHole_iff.mp hs).2.1; rw [hHb] at hb; cases hb

end Papers.lipics_ccc_2022_33
