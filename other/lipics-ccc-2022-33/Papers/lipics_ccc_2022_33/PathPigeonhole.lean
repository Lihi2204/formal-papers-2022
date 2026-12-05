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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# Path-Pigeonhole Reductions (Lemma 6 and Section 6)

This module proves Lemma 6 (reducing `INJ-PHP`, `BIJ-PHP`, and `Pigeon-Circuit` to their
path-pigeonhole counterparts `Path-INJ-PHP_f`, `Path-BIJ-PHP_f`, and `Path-Pigeon-Circuit_f`
with exact grid dimensions `N = A = f(T)`, `M = f(T) - T + 1`, `B = T`) from Göös, Hollender,
Jain, Maystre, Pires, Robere, and Tao (CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.33`). The Section 6
reverse reduction and completeness/hardness corollaries live in `PathPigeonholeSec6`.

## Main results

* `Papers.«lipics-ccc-2022-33».lemma_6_injPHP_explicit`, `lemma_6_injPHP`:
  Lemma 6 for `INJ-PHP ≤ Path-INJ-PHP_f` with exact output parameters.
* `Papers.«lipics-ccc-2022-33».lemma_6_bijPHP_explicit`, `lemma_6_bijPHP`:
  Lemma 6 for `BIJ-PHP ≤ Path-BIJ-PHP_f` with exact output parameters.
* `Papers.«lipics-ccc-2022-33».lemma_6_pigeonCircuit_explicit`, `lemma_6_pigeonCircuit`:
  Lemma 6 for `Pigeon-Circuit ≤ Path-Pigeon-Circuit_f` with exact output parameters.
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

attribute [local fun_prop]
  encGridInstance_N_polyTime encGridInstance_M_polyTime
  encGridInstance_A_polyTime encGridInstance_B_polyTime
  encGridInstance_r_polyTime encGridInstance_b_polyTime
  encGridInstance_S_polyTime encGridInstance_P_polyTime
  encGridInstance_mk_polyTime

private theorem grid_succ_iff_pred {I : GridInstance} (hr : I.r = true) {x x' y : ℕ} :
    I.succ x y = some x' ↔ I.pred x' (y + 1) = some x := by
  change succBar I.N I.M I.r I.S I.P x y = some x' ↔
    predBar I.N I.M I.r I.S I.P x' (y + 1) = some x
  rw [hr]
  exact succBar_eq_some_iff_predBar_eq_some

/-! ### Part 1: Lemma 6 (reducing pigeonhole problems to path-pigeonhole problems) -/

/-- Sanitized column-1 successor map restricting outputs to `[I.B]`. -/
private def lem6CleanSucc (I : GridInstance) (x : ℕ) : Option ℕ :=
  (I.succ x 1).elim none fun v => if decide (v ≤ I.B) then some v else none

/-- Sanitized column-2 predecessor map restricting outputs to `[I.B + 1]`. -/
private def lem6CleanPred (I : GridInstance) (x' : ℕ) : Option ℕ :=
  (I.pred x' 2).elim none fun x => if decide (x ≤ I.B + 1) then some x else none

/-- Lemma 6 successor transition on the `(f T) × (f T - T + 1)` grid (`T = I.B`). -/
private def lem6Succ (f : ℕ → ℕ) (p : GridInstance × ℕ × ℕ) : Option ℕ :=
  let I := p.1
  let x := p.2.1
  let y := p.2.2
  let T := I.B
  let M' := f T - T + 1
  if decide (1 ≤ y) && decide (y + 1 ≤ M') then
    if decide (1 ≤ x) && decide (x ≤ T + 1) then
      lem6CleanSucc I x
    else if decide (T + 2 ≤ x) && decide (x + y ≤ f T + 1) then
      some (x - 1)
    else none
  else none

/-- Lemma 6 predecessor transition on the `(f T) × (f T - T + 1)` grid (`T = I.B`). -/
private def lem6Pred (f : ℕ → ℕ) (p : GridInstance × ℕ × ℕ) : Option ℕ :=
  let I := p.1
  let x' := p.2.1
  let y' := p.2.2
  let T := I.B
  let M' := f T - T + 1
  if decide (2 ≤ y') && decide (y' ≤ M') then
    if decide (1 ≤ x') && decide (x' ≤ T) then
      lem6CleanPred I x'
    else if decide (T + 1 ≤ x') && decide (x' + y' ≤ f T + 1) then
      some (x' + 1)
    else none
  else none

/-- Convert a pigeon `x ∈ [T + 1]` with `lem6CleanSucc I x = none` into a solution of `I`. -/
private def lem6BadPigeon (I : GridInstance) (x : ℕ) : List Bool :=
  if (I.succ x 1).isSome then
    encodeSolBits I.N I.M false false true x 0 0
  else
    encodeSolBits I.N I.M false false false x 0 0

/-- Solution back-map for Lemma 6 on `GridInstance` (`InjPHP` and `BijPHP`). -/
private def lem6SolBack (f : ℕ → ℕ) (p : GridInstance × List Bool) : List Bool :=
  let I := p.1
  let w := p.2
  let N' := f I.B
  let b₀ := w.getD 0 false
  let b₁ := w.getD 1 false
  let b₂ := w.getD 2 false
  let x₁ := decodeSolX1 N' w
  let y := decodeSolY N' w
  if !b₀ && !b₁ && !b₂ then
    lem6BadPigeon I x₁
  else if !b₀ && b₁ && !b₂ then
    lem6BadPigeon I ((lem6Succ f (I, x₁, y)).getD 0)
  else
    encodeSolBits I.N I.M true false false x₁ 0 0

/-- Solution back-map for Lemma 6 on `ExtGridInstance` (`PigeonCircuit`). -/
private def lem6ExtSolBack (f : ℕ → ℕ) (p : ExtGridInstance × List Bool) : List Bool :=
  let I := p.1
  let w := p.2
  let N' := f I.B
  if w.getD 0 false && !w.getD 1 false && w.getD 2 false then
    encodeSolBits I.N I.M true false true (decodeSolX1 N' w) (decodeSolX2 N' w) 1
  else
    lem6SolBack f (I.toGrid, w)

private theorem lem6CleanSucc_eq_some_iff {I : GridInstance} {x v : ℕ} :
    lem6CleanSucc I x = some v ↔ I.succ x 1 = some v ∧ v ≤ I.B := by
  unfold lem6CleanSucc
  cases h : I.succ x 1 with
  | none => simp
  | some u =>
    simp only [Option.elim_some, Option.some.injEq]
    by_cases hv : u ≤ I.B
    · simp only [hv, decide_true, ↓reduceIte, Option.some.injEq]
      exact ⟨fun he => ⟨he, he ▸ hv⟩, fun ⟨he, _⟩ => he⟩
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨rfl, hle⟩; exact hv hle

private theorem lem6CleanPred_eq_some_iff {I : GridInstance} {x' x : ℕ} :
    lem6CleanPred I x' = some x ↔ I.pred x' 2 = some x ∧ x ≤ I.B + 1 := by
  unfold lem6CleanPred
  cases h : I.pred x' 2 with
  | none => simp
  | some u =>
    simp only [Option.elim_some, Option.some.injEq]
    by_cases hv : u ≤ I.B + 1
    · simp only [hv, decide_true, ↓reduceIte, Option.some.injEq]
      exact ⟨fun he => ⟨he, he ▸ hv⟩, fun ⟨he, _⟩ => he⟩
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨rfl, hle⟩; exact hv hle

private theorem lem6CleanPred_eq_none_imp {I : GridInstance} (hN : I.N = I.B + 1) {x : ℕ}
    (h : lem6CleanPred I x = none) : I.pred x 2 = none := by
  cases hP : I.pred x 2 with
  | none => rfl
  | some u =>
    have hb := predBar_eq_some_bounds hP
    have hs := lem6CleanPred_eq_some_iff.mpr ⟨hP, by omega⟩
    rw [h] at hs; cases hs

private theorem lem6Succ_bounds {f : ℕ → ℕ} (hgt : ∀ t, t < f t)
    (I : GridInstance) (x y v : ℕ) (h : lem6Succ f (I, x, y) = some v) :
    1 ≤ v ∧ v ≤ f I.B := by
  unfold lem6Succ at h; dsimp only at h
  split_ifs at h with hy hx1 hx2
  · obtain ⟨hS, hvB⟩ := lem6CleanSucc_eq_some_iff.mp h
    have hb := succBar_eq_some_bounds hS
    have hlt := hgt I.B
    exact ⟨hb.2.2.2.2.1, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx2
    cases h; omega

private theorem lem6Pred_bounds {f : ℕ → ℕ} (hgt : ∀ t, t < f t)
    (I : GridInstance) (x' y' u : ℕ) (h : lem6Pred f (I, x', y') = some u) :
    1 ≤ u ∧ u ≤ f I.B := by
  unfold lem6Pred at h; dsimp only at h
  split_ifs at h with hy hx1 hx2
  · obtain ⟨hP, huB⟩ := lem6CleanPred_eq_some_iff.mp h
    have hb := predBar_eq_some_bounds hP
    have hlt := hgt I.B
    exact ⟨hb.2.2.2.2.2.1, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx2
    cases h; omega

private theorem lem6Succ_dom_bounds {f : ℕ → ℕ} (hgt : ∀ t, t < f t)
    {I : GridInstance} {x y v : ℕ} (h : lem6Succ f (I, x, y) = some v) :
    1 ≤ x ∧ x ≤ f I.B ∧ 1 ≤ y ∧ y + 1 ≤ f I.B - I.B + 1 := by
  unfold lem6Succ at h; dsimp only at h
  have hlt := hgt I.B
  split_ifs at h with hy hx1 hx2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx1
    exact ⟨hx1.1, by omega, hy.1, hy.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx2
    exact ⟨by omega, by omega, hy.1, hy.2⟩

private theorem lem6Pred_dom_bounds {f : ℕ → ℕ} (hgt : ∀ t, t < f t)
    {I : GridInstance} {x' y' u : ℕ} (h : lem6Pred f (I, x', y') = some u) :
    1 ≤ x' ∧ x' ≤ f I.B ∧ 2 ≤ y' ∧ y' ≤ f I.B - I.B + 1 := by
  unfold lem6Pred at h; dsimp only at h
  have hlt := hgt I.B
  split_ifs at h with hy hx1 hx2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx1
    exact ⟨hx1.1, by omega, hy.1, hy.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx2
    exact ⟨by omega, by omega, hy.1, hy.2⟩

private theorem lem6Succ_iff_lem6Pred {f : ℕ → ℕ} {I : GridInstance}
    (hr : I.r = true) {x x' y : ℕ} :
    lem6Succ f (I, x, y) = some x' ↔ lem6Pred f (I, x', y + 1) = some x := by
  constructor
  · intro h
    unfold lem6Succ at h; dsimp only at h
    unfold lem6Pred; dsimp only
    split_ifs at h with hy hx1 hx2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx1
      obtain ⟨hS, hx'B⟩ := lem6CleanSucc_eq_some_iff.mp h
      have hb := succBar_eq_some_bounds hS
      have hy' : (decide (2 ≤ y + 1) && decide (y + 1 ≤ f I.B - I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hx' : (decide (1 ≤ x') && decide (x' ≤ I.B)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hb.2.2.2.2.1, hx'B⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy'), ite_eq_left_of_eq_true _ _ (eq_true hx')]
      exact lem6CleanPred_eq_some_iff.mpr ⟨(grid_succ_iff_pred hr).mp hS, hx1.2⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx2
      cases h
      have hy' : (decide (2 ≤ y + 1) && decide (y + 1 ≤ f I.B - I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hx1' : ¬ ((decide (1 ≤ x - 1) && decide (x - 1 ≤ I.B)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hx2' : (decide (I.B + 1 ≤ x - 1) && decide (x - 1 + (y + 1) ≤ f I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy'), ite_eq_right_of_eq_false _ _ (eq_false hx1'),
        ite_eq_left_of_eq_true _ _ (eq_true hx2')]
      congr 1; omega
  · intro h
    unfold lem6Pred at h; dsimp only at h
    unfold lem6Succ; dsimp only
    split_ifs at h with hy hx1 hx2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx1
      obtain ⟨hP, hxB⟩ := lem6CleanPred_eq_some_iff.mp h
      have hb := predBar_eq_some_bounds hP
      have hy' : (decide (1 ≤ y) && decide (y + 1 ≤ f I.B - I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hx' : (decide (1 ≤ x) && decide (x ≤ I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hb.2.2.2.2.2.1, hxB⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy'), ite_eq_left_of_eq_true _ _ (eq_true hx')]
      exact lem6CleanSucc_eq_some_iff.mpr ⟨(grid_succ_iff_pred hr).mpr hP, hx1.2⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx2
      cases h
      have hy' : (decide (1 ≤ y) && decide (y + 1 ≤ f I.B - I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hx1' : ¬ ((decide (1 ≤ x' + 1) && decide (x' + 1 ≤ I.B + 1)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hx2' : (decide (I.B + 2 ≤ x' + 1) && decide (x' + 1 + y ≤ f I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy'), ite_eq_right_of_eq_false _ _ (eq_false hx1'),
        ite_eq_left_of_eq_true _ _ (eq_true hx2')]
      rfl

private theorem computableInPolyTime_lem6Succ {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) :
    ComputableInPolyTime (lem6Succ f)
      (encPair encGridInstance (encPair encNat encNat)) (encOption encNat) := by
  have hI : ComputableInPolyTime (Prod.fst : GridInstance × ℕ × ℕ → GridInstance)
      (encPair encGridInstance (encPair encNat encNat)) encGridInstance := fst _ _
  have hxy : ComputableInPolyTime (Prod.snd : GridInstance × ℕ × ℕ → ℕ × ℕ)
      (encPair encGridInstance (encPair encNat encNat)) (encPair encNat encNat) := snd _ _
  have hx : ComputableInPolyTime (fun p : GridInstance × ℕ × ℕ => p.2.1)
      (encPair encGridInstance (encPair encNat encNat)) encNat := (fst _ _).comp hxy
  have hB := encGridInstance_B_polyTime hI
  have _hfB : ComputableInPolyTime (fun p : GridInstance × ℕ × ℕ => f p.1.B)
      (encPair encGridInstance (encPair encNat encNat)) encNat := hf.comp hB
  have _hsucc := computableInPolyTime_succBar (encGridInstance_N_polyTime hI)
    (encGridInstance_M_polyTime hI) (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx (const 1)
  unfold lem6Succ lem6CleanSucc
  polytime

private theorem computableInPolyTime_lem6Pred {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) :
    ComputableInPolyTime (lem6Pred f)
      (encPair encGridInstance (encPair encNat encNat)) (encOption encNat) := by
  have hI : ComputableInPolyTime (Prod.fst : GridInstance × ℕ × ℕ → GridInstance)
      (encPair encGridInstance (encPair encNat encNat)) encGridInstance := fst _ _
  have hxy : ComputableInPolyTime (Prod.snd : GridInstance × ℕ × ℕ → ℕ × ℕ)
      (encPair encGridInstance (encPair encNat encNat)) (encPair encNat encNat) := snd _ _
  have hx : ComputableInPolyTime (fun p : GridInstance × ℕ × ℕ => p.2.1)
      (encPair encGridInstance (encPair encNat encNat)) encNat := (fst _ _).comp hxy
  have hB := encGridInstance_B_polyTime hI
  have _hfB : ComputableInPolyTime (fun p : GridInstance × ℕ × ℕ => f p.1.B)
      (encPair encGridInstance (encPair encNat encNat)) encNat := hf.comp hB
  have _hpred := computableInPolyTime_predBar (encGridInstance_N_polyTime hI)
    (encGridInstance_M_polyTime hI) (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx (const 2)
  unfold lem6Pred lem6CleanPred
  polytime

private theorem computableInPolyTime_lem6BadPigeon {α : Type} {enc : α ↪ List Bool}
    {I : α → GridInstance} {x : α → ℕ}
    (hI : ComputableInPolyTime I enc encGridInstance)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => lem6BadPigeon (I a) (x a)) enc encBits := by
  have _hsucc := computableInPolyTime_succBar (encGridInstance_N_polyTime hI)
    (encGridInstance_M_polyTime hI) (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx (const 1)
  unfold lem6BadPigeon
  polytime

private theorem computableInPolyTime_lem6SolBack {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) :
    ComputableInPolyTime (lem6SolBack f) (encPair encGridInstance encBits) encBits := by
  have hI : ComputableInPolyTime (Prod.fst : GridInstance × List Bool → GridInstance)
      (encPair encGridInstance encBits) encGridInstance := fst _ _
  have hw : ComputableInPolyTime (Prod.snd : GridInstance × List Bool → List Bool)
      (encPair encGridInstance encBits) encBits := snd _ _
  have hfB : ComputableInPolyTime (fun p : GridInstance × List Bool => f p.1.B)
      (encPair encGridInstance encBits) encNat := hf.comp (encGridInstance_B_polyTime hI)
  have hx1 := computableInPolyTime_decodeSolX1 hfB hw
  have hy := computableInPolyTime_decodeSolY hfB hw
  have hstep : ComputableInPolyTime
      (fun p : GridInstance × List Bool =>
        (lem6Succ f (p.1, decodeSolX1 (f p.1.B) p.2, decodeSolY (f p.1.B) p.2)).getD 0)
      (encPair encGridInstance encBits) encNat :=
    optionGetDWithInput
      ((computableInPolyTime_lem6Succ hf).comp (hI.prod (hx1.prod hy))) (const 0)
  have hbad1 := computableInPolyTime_lem6BadPigeon hI hx1
  have hbad2 := computableInPolyTime_lem6BadPigeon hI hstep
  unfold lem6SolBack
  polytime

private theorem computableInPolyTime_lem6ExtSolBack {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) :
    ComputableInPolyTime (lem6ExtSolBack f) (encPair encExtGridInstance encBits) encBits := by
  have hI : ComputableInPolyTime (Prod.fst : ExtGridInstance × List Bool → ExtGridInstance)
      (encPair encExtGridInstance encBits) encExtGridInstance := fst _ _
  have hw : ComputableInPolyTime (Prod.snd : ExtGridInstance × List Bool → List Bool)
      (encPair encExtGridInstance encBits) encBits := snd _ _
  have htoG : ComputableInPolyTime (fun p : ExtGridInstance × List Bool => p.1.toGrid)
      (encPair encExtGridInstance encBits) encGridInstance :=
    encGridInstance_mk_polyTime (encExtGridInstance_N_polyTime hI)
      (encExtGridInstance_M_polyTime hI) (encExtGridInstance_A_polyTime hI)
      (encExtGridInstance_B_polyTime hI) (encExtGridInstance_r_polyTime hI)
      (encExtGridInstance_b_polyTime hI) (encExtGridInstance_S_polyTime hI)
      (encExtGridInstance_P_polyTime hI)
  have _hfB : ComputableInPolyTime (fun p : ExtGridInstance × List Bool => f p.1.B)
      (encPair encExtGridInstance encBits) encNat := hf.comp (encExtGridInstance_B_polyTime hI)
  have hbase := (computableInPolyTime_lem6SolBack hf).comp (htoG.prod hw)
  unfold lem6ExtSolBack
  polytime

private theorem lem6_circuit_codes {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t) :
    ∃ codeS codeP : GridInstance → CircuitCode,
      ComputableInPolyTime codeS encGridInstance encCode ∧
      ComputableInPolyTime codeP encGridInstance encCode ∧
      (∀ I x y, x ≤ f I.B → y ≤ f I.B - I.B + 1 →
        evalRaw (f I.B) (f I.B - I.B + 1) (codeS I) x y = lem6Succ f (I, x, y)) ∧
      (∀ I x y, x ≤ f I.B → y ≤ f I.B - I.B + 1 →
        evalRaw (f I.B) (f I.B - I.B + 1) (codeP I) x y = lem6Pred f (I, x, y)) := by
  have hB : ComputableInPolyTime (fun I : GridInstance => I.B) encGridInstance encNat :=
    encGridInstance_B_polyTime ComputableInPolyTime.id'
  have hN' : ComputableInPolyTime (fun I : GridInstance => f I.B) encGridInstance encNat :=
    hf.comp hB
  have hM' : ComputableInPolyTime (fun I : GridInstance => f I.B - I.B + 1)
      encGridInstance encNat := binary_add' (binary_sub' hN' hB) (const 1)
  obtain ⟨codeS, hcodeS, hsemS⟩ := exists_gridCircuitCode hN' hM'
    (computableInPolyTime_lem6Succ hf) (lem6Succ_bounds hgt)
  obtain ⟨codeP, hcodeP, hsemP⟩ := exists_gridCircuitCode hN' hM'
    (computableInPolyTime_lem6Pred hf) (lem6Pred_bounds hgt)
  exact ⟨codeS, codeP, hcodeS, hcodeP, hsemS, hsemP⟩

private theorem lem6_succBar_eq {f : ℕ → ℕ} (hgt : ∀ t, t < f t)
    {I : GridInstance} {S' P' : CircuitCode}
    (hS : ∀ x y, x ≤ f I.B → y ≤ f I.B - I.B + 1 →
      evalRaw (f I.B) (f I.B - I.B + 1) S' x y = lem6Succ f (I, x, y))
    (hP : ∀ x y, x ≤ f I.B → y ≤ f I.B - I.B + 1 →
      evalRaw (f I.B) (f I.B - I.B + 1) P' x y = lem6Pred f (I, x, y))
    (x y : ℕ) :
    succBar (f I.B) (f I.B - I.B + 1) I.r S' P' x y = lem6Succ f (I, x, y) := by
  apply Option.ext; intro v
  rw [succBar_eq_some_iff]
  constructor
  · rintro ⟨_, hxN, _, hyM, hEv, -⟩
    rw [hS x y hxN (by omega)] at hEv; exact hEv
  · intro hv
    have hd := lem6Succ_dom_bounds hgt hv
    have hb := lem6Succ_bounds hgt I x y v hv
    refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, ?_, fun hr => ?_⟩
    · rw [hS x y hd.2.1 (by omega)]; exact hv
    · rw [hP v (y + 1) hb.2 hd.2.2.2]; exact (lem6Succ_iff_lem6Pred hr).mp hv

private theorem lem6_predBar_eq {f : ℕ → ℕ} (hgt : ∀ t, t < f t)
    {I : GridInstance} (hr : I.r = true) {S' P' : CircuitCode}
    (hS : ∀ x y, x ≤ f I.B → y ≤ f I.B - I.B + 1 →
      evalRaw (f I.B) (f I.B - I.B + 1) S' x y = lem6Succ f (I, x, y))
    (hP : ∀ x y, x ≤ f I.B → y ≤ f I.B - I.B + 1 →
      evalRaw (f I.B) (f I.B - I.B + 1) P' x y = lem6Pred f (I, x, y))
    (x' y' : ℕ) :
    predBar (f I.B) (f I.B - I.B + 1) true S' P' x' y' = lem6Pred f (I, x', y') := by
  apply Option.ext; intro u
  rw [predBar_eq_some_iff]
  constructor
  · rintro ⟨-, _, hxN, _, hyM, hEv, -⟩
    rw [hP x' y' hxN hyM] at hEv; exact hEv
  · intro hu
    have hd := lem6Pred_dom_bounds hgt hu
    have hb := lem6Pred_bounds hgt I x' y' u hu
    refine ⟨rfl, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, ?_, ?_⟩
    · rw [hP x' y' hd.2.1 hd.2.2.2]; exact hu
    · rw [hS u (y' - 1) hb.2 (by omega)]
      exact (lem6Succ_iff_lem6Pred (f := f) (y := y' - 1) hr).mpr
        (by rwa [show y' - 1 + 1 = y' by omega])

private theorem lem6BadPigeon_correct {I : GridInstance}
    (hM : I.M = 2) (hN : I.N = I.B + 1) (hA : I.A = I.B + 1)
    {x : ℕ} (hx1 : 1 ≤ x) (hxB : x ≤ I.B + 1) (hnone : lem6CleanSucc I x = none) :
    GridRel I (lem6BadPigeon I x) := by
  unfold lem6BadPigeon
  cases hS : I.succ x 1 with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact gridRel_iff.mpr ⟨.missingPigeon x, encodeGridSolution_missingPigeon _ _ _,
      isGridSolution_missingPigeon_iff.mpr ⟨hx1, by omega, hS⟩⟩
  | some v =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hv : I.B < v := by
      by_contra hle
      have hsome := lem6CleanSucc_eq_some_iff.mpr ⟨hS, by omega⟩
      rw [hnone] at hsome; cases hsome
    exact gridRel_iff.mpr ⟨.invalidHole x, encodeGridSolution_invalidHole _ _ _,
      isGridSolution_invalidHole_iff.mpr ⟨hx1, by omega, v, by rwa [hM], hv⟩⟩

private theorem lem6_gridRel_of_sol {f : ℕ → ℕ} (hgt : ∀ t, t < f t)
    {I J : GridInstance}
    (hM : I.M = 2) (hN : I.N = I.B + 1) (hA : I.A = I.B + 1)
    (hJN : J.N = f I.B) (hJM : J.M = f I.B - I.B + 1)
    (hJA : J.A = f I.B) (hJB : J.B = I.B) (hJr : J.r = I.r) (hJb : J.b = I.b)
    (hsucc : ∀ x y, J.succ x y = lem6Succ f (I, x, y))
    (hpred : I.r = true → ∀ x y, J.pred x y = lem6Pred f (I, x, y))
    {s : GridSolution} (hs : IsGridSolution J s) :
    GridRel I (lem6SolBack f (I, encodeGridSolution J.N J.M s)) := by
  have hlt := hgt I.B
  cases s with
  | missingPigeon x =>
    rcases isGridSolution_missingPigeon_iff.mp hs with ⟨hx1, hxA, hS⟩
    have hrt := decodeSolBits_roundtrip (by omega : x ≤ J.N) (Nat.zero_le J.N) (Nat.zero_le J.M)
      (b₀ := false) (b₁ := false) (b₂ := false)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    have h0 : (encodeSolBits J.N J.M false false false x 0 0).getD 0 false = false :=
      congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits J.N J.M false false false x 0 0).getD 1 false = false :=
      congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits J.N J.M false false false x 0 0).getD 2 false = false :=
      congrArg (fun p => p.2.2) hrt.1
    rw [encodeGridSolution_missingPigeon]
    unfold lem6SolBack; dsimp only
    rw [h0, h1, h2, ← hJN, hrt.2.1]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [hsucc] at hS
    unfold lem6Succ at hS; dsimp only at hS
    have hy : (decide (1 ≤ 1) && decide (1 + 1 ≤ f I.B - I.B + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hy)] at hS
    by_cases hxB : x ≤ I.B + 1
    · have hxt : (decide (1 ≤ x) && decide (x ≤ I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hx1, hxB⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hxt)] at hS
      exact lem6BadPigeon_correct hM hN hA hx1 hxB hS
    · have hx1f : ¬ ((decide (1 ≤ x) && decide (x ≤ I.B + 1)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hx2t : (decide (I.B + 2 ≤ x) && decide (x + 1 ≤ f I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx1f),
        ite_eq_left_of_eq_true _ _ (eq_true hx2t)] at hS
      cases hS
  | invalidHole x =>
    rcases isGridSolution_invalidHole_iff.mp hs with ⟨_, _, x', hS, hB⟩
    rw [hsucc, hJM] at hS; unfold lem6Succ at hS; dsimp only at hS
    split_ifs at hS with hy hx1 hx2
    · obtain ⟨_, hle⟩ := lem6CleanSucc_eq_some_iff.mp hS; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hx2; omega
  | interception x y =>
    rcases isGridSolution_interception_iff.mp hs with ⟨hx1, hxN, hy1, hyM, x', hS1, hS2⟩
    have hrt := decodeSolBits_roundtrip hxN (Nat.zero_le J.N) (by omega : y ≤ J.M)
      (b₀ := false) (b₁ := true) (b₂ := false)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    rw [hsucc] at hS1 hS2
    have h0 : (encodeSolBits J.N J.M false true false x 0 y).getD 0 false = false :=
      congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits J.N J.M false true false x 0 y).getD 1 false = true :=
      congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits J.N J.M false true false x 0 y).getD 2 false = false :=
      congrArg (fun p => p.2.2) hrt.1
    rw [encodeGridSolution_interception]
    unfold lem6SolBack; dsimp only
    rw [h0, h1, h2, ← hJN, hrt.2.1, hrt.2.2.2, hS1]
    simp only [Option.getD_some, Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.and_self, ↓reduceIte]
    have hy2t : (decide (1 ≤ y + 1) && decide (y + 1 + 1 ≤ f I.B - I.B + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hx'b : 1 ≤ x' ∧ x' ≤ I.B + 1 := by
      unfold lem6Succ at hS1; dsimp only at hS1
      split_ifs at hS1 with hy hx1c hx2c
      · obtain ⟨hSI, hle⟩ := lem6CleanSucc_eq_some_iff.mp hS1
        exact ⟨(succBar_eq_some_bounds hSI).2.2.2.2.1, by omega⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hy hx2c
        cases hS1; refine ⟨by omega, ?_⟩
        by_contra hbig
        unfold lem6Succ at hS2; dsimp only at hS2
        have hx1f : ¬ ((decide (1 ≤ x - 1) && decide (x - 1 ≤ I.B + 1)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        have hx2t : (decide (I.B + 2 ≤ x - 1) && decide (x - 1 + (y + 1) ≤ f I.B + 1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy2t), ite_eq_right_of_eq_false _ _ (eq_false hx1f),
          ite_eq_left_of_eq_true _ _ (eq_true hx2t)] at hS2
        cases hS2
    unfold lem6Succ at hS2; dsimp only at hS2
    have hx1t : (decide (1 ≤ x') && decide (x' ≤ I.B + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hx'b
    rw [ite_eq_left_of_eq_true _ _ (eq_true hy2t), ite_eq_left_of_eq_true _ _ (eq_true hx1t)] at hS2
    exact lem6BadPigeon_correct hM hN hA hx'b.1 hx'b.2 hS2
  | genesis x y =>
    rcases isGridSolution_genesis_iff.mp hs with ⟨hJr1, hJb1, hx1, hxN, hy1, hyM, hns, hS, hP⟩
    have hIr : I.r = true := hJr.symm.trans hJr1
    have hIb : I.b = true := hJb.symm.trans hJb1
    have hy2 : 2 ≤ y := by by_contra hlt2; exact hns ⟨by omega, by omega⟩
    have hrt := decodeSolBits_roundtrip hxN (Nat.zero_le J.N) (by omega : y ≤ J.M)
      (b₀ := false) (b₁ := true) (b₂ := true)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    have h0 : (encodeSolBits J.N J.M false true true x 0 y).getD 0 false = false :=
      congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits J.N J.M false true true x 0 y).getD 1 false = true :=
      congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits J.N J.M false true true x 0 y).getD 2 false = true :=
      congrArg (fun p => p.2.2) hrt.1
    rw [encodeGridSolution_genesis]
    unfold lem6SolBack; dsimp only
    rw [h0, h1, h2, ← hJN, hrt.2.1]
    rw [ite_eq_right_of_eq_false _ _ (by decide), ite_eq_right_of_eq_false _ _ (by decide)]
    rw [hsucc] at hS; rw [hpred hIr] at hP
    have hyt : (decide (2 ≤ y) && decide (y ≤ f I.B - I.B + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hxB : x ≤ I.B := by
      by_contra hbig
      have hxy : x + y ≤ f I.B + 1 := by
        by_cases hxeq : x = I.B + 1
        · omega
        · cases hSv : lem6Succ f (I, x, y) with
          | none => simp [hSv] at hS
          | some _ =>
            unfold lem6Succ at hSv; dsimp only at hSv
            split_ifs at hSv with hyc hx1c hx2c
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hx1c; omega
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hx2c; exact hx2c.2
      unfold lem6Pred at hP; dsimp only at hP
      have hx1f : ¬ ((decide (1 ≤ x) && decide (x ≤ I.B)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hx2t : (decide (I.B + 1 ≤ x) && decide (x + y ≤ f I.B + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyt), ite_eq_right_of_eq_false _ _ (eq_false hx1f),
        ite_eq_left_of_eq_true _ _ (eq_true hx2t)] at hP
      cases hP
    unfold lem6Pred at hP; dsimp only at hP
    have hx1t : (decide (1 ≤ x) && decide (x ≤ I.B)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hx1, hxB⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hyt), ite_eq_left_of_eq_true _ _ (eq_true hx1t)] at hP
    have hPnone := lem6CleanPred_eq_none_imp hN hP
    exact gridRel_iff.mpr ⟨.emptyHole x, encodeGridSolution_emptyHole _ _ _,
      isGridSolution_emptyHole_iff.mpr ⟨hIr, hIb, hx1, hxB, by rwa [hM]⟩⟩
  | emptyHole x =>
    rcases isGridSolution_emptyHole_iff.mp hs with ⟨hJr1, hJb1, hx1, hxB, hP⟩
    have hIr : I.r = true := hJr.symm.trans hJr1
    have hIb : I.b = true := hJb.symm.trans hJb1
    have hrt := decodeSolBits_roundtrip (by omega : x ≤ J.N) (Nat.zero_le J.N) (Nat.zero_le J.M)
      (b₀ := true) (b₁ := false) (b₂ := false)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    have h0 : (encodeSolBits J.N J.M true false false x 0 0).getD 0 false = true :=
      congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits J.N J.M true false false x 0 0).getD 1 false = false :=
      congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits J.N J.M true false false x 0 0).getD 2 false = false :=
      congrArg (fun p => p.2.2) hrt.1
    rw [encodeGridSolution_emptyHole]
    unfold lem6SolBack; dsimp only
    rw [h0, h1, h2, ← hJN, hrt.2.1]
    rw [ite_eq_right_of_eq_false _ _ (by decide), ite_eq_right_of_eq_false _ _ (by decide)]
    rw [hpred hIr, hJM] at hP
    unfold lem6Pred at hP; dsimp only at hP
    have hyt : (decide (2 ≤ f I.B - I.B + 1) &&
        decide (f I.B - I.B + 1 ≤ f I.B - I.B + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hx1t : (decide (1 ≤ x) && decide (x ≤ I.B)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hyt), ite_eq_left_of_eq_true _ _ (eq_true hx1t)] at hP
    have hPnone := lem6CleanPred_eq_none_imp hN hP
    exact gridRel_iff.mpr ⟨.emptyHole x, encodeGridSolution_emptyHole _ _ _,
      isGridSolution_emptyHole_iff.mpr ⟨hIr, hIb, hx1, by omega, by rwa [hM]⟩⟩

private theorem lemma_6_grid_explicit {f : ℕ → ℕ} {P Q : GridInstance → Prop} (b : Bool)
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t)
    (hP : ∀ I, P I → I.r = true ∧ I.b = b ∧ I.M = 2 ∧ I.N = I.A ∧ I.A = I.B + 1)
    (hQ : ∀ I, I.Valid → I.r = true → I.b = b → I.A = f I.B → Q I) :
    ∃ (φ : { I : GridInstance // P I } → { I : GridInstance // Q I })
      (g : { I : GridInstance // P I } × List Bool → List Bool),
      ComputableInPolyTime φ (encGridSubtype P) (encGridSubtype Q) ∧
      ComputableInPolyTime g (encPair (encGridSubtype P) encBits) encBits ∧
      (∀ I, (φ I).1.N = f I.1.B ∧ (φ I).1.M = f I.1.B - I.1.B + 1 ∧
        (φ I).1.A = f I.1.B ∧ (φ I).1.B = I.1.B) ∧
      ∀ I w, GridRel (φ I).1 w → GridRel I.1 (g (I, w)) := by
  obtain ⟨codeS, codeP, hcodeS, hcodeP, hsemS, hsemP⟩ := lem6_circuit_codes hf hgt
  let mkG : { I : GridInstance // P I } → GridInstance := fun I =>
    ⟨f I.1.B, f I.1.B - I.1.B + 1, f I.1.B, I.1.B, true, b, codeS I.1, codeP I.1⟩
  have hvalid : ∀ I, Q (mkG I) := fun I => by
    have hlt := hgt I.1.B
    dsimp only [mkG]
    exact hQ _ ⟨hlt, le_rfl, by dsimp; omega, fun h => by cases h⟩ rfl rfl rfl
  let φ : { I : GridInstance // P I } → { I : GridInstance // Q I } := fun I => ⟨mkG I, hvalid I⟩
  let g : { I : GridInstance // P I } × List Bool → List Bool := fun p => lem6SolBack f (p.1.1, p.2)
  have hval := computableInPolyTime_gridSubtype_val (P := P)
  have hB := encGridInstance_B_polyTime hval
  have hfB : ComputableInPolyTime (fun I : { I : GridInstance // P I } => f I.1.B)
      (encGridSubtype P) encNat := hf.comp hB
  have hM' : ComputableInPolyTime (fun I : { I : GridInstance // P I } => f I.1.B - I.1.B + 1)
      (encGridSubtype P) encNat := binary_add' (binary_sub' hfB hB) (const 1)
  have hmkG : ComputableInPolyTime mkG (encGridSubtype P) encGridInstance :=
    encGridInstance_mk_polyTime hfB hM' hfB hB (const true) (const b)
      (hcodeS.comp hval) (hcodeP.comp hval)
  have hφ : ComputableInPolyTime φ (encGridSubtype P) (encGridSubtype Q) :=
    computableInPolyTime_gridSubtype_mk hmkG hvalid
  have hg : ComputableInPolyTime g (encPair (encGridSubtype P) encBits) encBits :=
    (computableInPolyTime_lem6SolBack hf).comp
      ((computableInPolyTime_gridSubtype_val.comp (fst _ _)).prod (snd _ _))
  refine ⟨φ, g, hφ, hg, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun I w hw => ?_⟩
  obtain ⟨hIr, hIb, hIM, hIN, hIA⟩ := hP I.1 I.2
  obtain ⟨s, rfl, hs⟩ := gridRel_iff.mp hw
  have hsucc : ∀ x y, (φ I).1.succ x y = lem6Succ f (I.1, x, y) := fun x y => by
    change succBar (f I.1.B) (f I.1.B - I.1.B + 1) true (codeS I.1) (codeP I.1) x y = _
    rw [← hIr]
    exact lem6_succBar_eq hgt (hsemS I.1) (hsemP I.1) x y
  have hpred : I.1.r = true → ∀ x y, (φ I).1.pred x y = lem6Pred f (I.1, x, y) := fun hr x y =>
    lem6_predBar_eq hgt hr (hsemS I.1) (hsemP I.1) x y
  dsimp only [g]
  exact lem6_gridRel_of_sol (I := I.1) (J := (φ I).1) hgt hIM (hIN.trans hIA) hIA
    rfl rfl rfl rfl hIr.symm hIb.symm hsucc hpred hs

/-- Lemma 6 for `INJ-PHP` with explicit parameter equalities (`N = A = f(B)`,
`M = f(B) - B + 1`, `B' = B`). -/
theorem lemma_6_injPHP_explicit {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t) :
    ∃ (φ : InjPHPInstance → PathInjPHPInstance f)
      (g : InjPHPInstance × List Bool → List Bool),
      ComputableInPolyTime φ encInjPHP (encPathInjPHP f) ∧
      ComputableInPolyTime g (encPair encInjPHP encBits) encBits ∧
      (∀ I, (φ I).1.N = f I.1.B ∧ (φ I).1.M = f I.1.B - I.1.B + 1 ∧
        (φ I).1.A = f I.1.B ∧ (φ I).1.B = I.1.B) ∧
      ∀ I w, PathInjPHP f (φ I) w → InjPHP I (g (I, w)) :=
  lemma_6_grid_explicit false hf hgt (fun _ h => h.2) fun _ hV hr hb hA => ⟨hV, hr, hb, hA⟩

/-- Lemma 6 for `INJ-PHP`: `INJ-PHP ≤ Path-INJ-PHP_f` for polytime `f` with `t < f t`. -/
theorem lemma_6_injPHP {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t) :
    SearchReducible encInjPHP (encPathInjPHP f) InjPHP (PathInjPHP f) := by
  obtain ⟨φ, g, hφ, hg, _, hsol⟩ := lemma_6_injPHP_explicit hf hgt
  exact SearchReducible.of_isTotalSearch (isTotalSearch_PathInjPHP f) hφ hg hsol

/-- Lemma 6 for `BIJ-PHP` with explicit parameter equalities (`N = A = f(B)`,
`M = f(B) - B + 1`, `B' = B`). -/
theorem lemma_6_bijPHP_explicit {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t) :
    ∃ (φ : BijPHPInstance → PathBijPHPInstance f)
      (g : BijPHPInstance × List Bool → List Bool),
      ComputableInPolyTime φ encBijPHP (encPathBijPHP f) ∧
      ComputableInPolyTime g (encPair encBijPHP encBits) encBits ∧
      (∀ I, (φ I).1.N = f I.1.B ∧ (φ I).1.M = f I.1.B - I.1.B + 1 ∧
        (φ I).1.A = f I.1.B ∧ (φ I).1.B = I.1.B) ∧
      ∀ I w, PathBijPHP f (φ I) w → BijPHP I (g (I, w)) :=
  lemma_6_grid_explicit true hf hgt (fun _ h => h.2) fun _ hV hr hb hA => ⟨hV, hr, hb, hA⟩

/-- Lemma 6 for `BIJ-PHP`: `BIJ-PHP ≤ Path-BIJ-PHP_f` for polytime `f` with `t < f t`. -/
theorem lemma_6_bijPHP {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t) :
    SearchReducible encBijPHP (encPathBijPHP f) BijPHP (PathBijPHP f) := by
  obtain ⟨φ, g, hφ, hg, _, hsol⟩ := lemma_6_bijPHP_explicit hf hgt
  exact SearchReducible.of_isTotalSearch (isTotalSearch_PathBijPHP f) hφ hg hsol

/-- Lemma 6 for `Pigeon-Circuit` (Section 6) with explicit parameter equalities
(`N = A = f(B)`, `M = f(B) - B + 1`, `B' = B`). -/
theorem lemma_6_pigeonCircuit_explicit {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t) :
    ∃ (φ : PigeonCircuitInstance → PathPigeonCircuitInstance f)
      (g : PigeonCircuitInstance × List Bool → List Bool),
      ComputableInPolyTime φ encPigeonCircuit (encPathPigeonCircuit f) ∧
      ComputableInPolyTime g (encPair encPigeonCircuit encBits) encBits ∧
      (∀ I, (φ I).1.N = f I.1.B ∧ (φ I).1.M = f I.1.B - I.1.B + 1 ∧
        (φ I).1.A = f I.1.B ∧ (φ I).1.B = I.1.B) ∧
      ∀ I w, PathPigeonCircuit f (φ I) w → PigeonCircuit I (g (I, w)) := by
  obtain ⟨codeS, codeP, hcodeS, hcodeP, hsemS, hsemP⟩ := lem6_circuit_codes hf hgt
  let mkE : PigeonCircuitInstance → ExtGridInstance := fun I =>
    ⟨f I.1.B, f I.1.B - I.1.B + 1, f I.1.B, I.1.B, false, false, true,
      codeS I.1.toGrid, codeP I.1.toGrid⟩
  have hvalid : ∀ I, (mkE I).IsPathPigeonCircuit f := fun I => by
    have hlt := hgt I.1.B
    dsimp only [mkE]
    exact ⟨⟨hlt, le_rfl, by dsimp; omega, fun _ => rfl, fun h => by cases h.2⟩, rfl, rfl, rfl⟩
  let φ : PigeonCircuitInstance → PathPigeonCircuitInstance f := fun I => ⟨mkE I, hvalid I⟩
  let g : PigeonCircuitInstance × List Bool → List Bool := fun p => lem6ExtSolBack f (p.1.1, p.2)
  have hval := computableInPolyTime_extGridSubtype_val (P := ExtGridInstance.IsPigeonCircuit)
  have hB := encExtGridInstance_B_polyTime hval
  have htoG : ComputableInPolyTime (fun I : PigeonCircuitInstance => I.1.toGrid)
      encPigeonCircuit encGridInstance :=
    encGridInstance_mk_polyTime (encExtGridInstance_N_polyTime hval)
      (encExtGridInstance_M_polyTime hval) (encExtGridInstance_A_polyTime hval) hB
      (encExtGridInstance_r_polyTime hval) (encExtGridInstance_b_polyTime hval)
      (encExtGridInstance_S_polyTime hval) (encExtGridInstance_P_polyTime hval)
  have hfB : ComputableInPolyTime (fun I : PigeonCircuitInstance => f I.1.B)
      encPigeonCircuit encNat := hf.comp hB
  have hM' : ComputableInPolyTime (fun I : PigeonCircuitInstance => f I.1.B - I.1.B + 1)
      encPigeonCircuit encNat := binary_add' (binary_sub' hfB hB) (const 1)
  have hmkE : ComputableInPolyTime mkE encPigeonCircuit encExtGridInstance :=
    encExtGridInstance_mk_polyTime hfB hM' hfB hB (const false) (const false) (const true)
      (hcodeS.comp htoG) (hcodeP.comp htoG)
  have hφ : ComputableInPolyTime φ encPigeonCircuit (encPathPigeonCircuit f) :=
    computableInPolyTime_extGridSubtype_mk hmkE hvalid
  have hg : ComputableInPolyTime g (encPair encPigeonCircuit encBits) encBits :=
    (computableInPolyTime_lem6ExtSolBack hf).comp
      ((computableInPolyTime_extGridSubtype_val.comp (fst _ _)).prod (snd _ _))
  refine ⟨φ, g, hφ, hg, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun I w hw => ?_⟩
  rcases I.2 with ⟨hIV, hIr, hIc, hIM, hIN, hIA⟩
  have hIb : I.1.b = false := hIV.2.2.2.1 hIr
  obtain ⟨s, rfl, hs⟩ := extGridRel_iff.mp hw
  have hsucc : ∀ x y, (φ I).1.succ x y = lem6Succ f (I.1.toGrid, x, y) := fun x y => by
    change succBar (f I.1.B) (f I.1.B - I.1.B + 1) false
      (codeS I.1.toGrid) (codeP I.1.toGrid) x y = _
    have hr0 : I.1.toGrid.r = false := hIr
    rw [← hr0]
    exact lem6_succBar_eq hgt (hsemS I.1.toGrid) (hsemP I.1.toGrid) x y
  cases s with
  | base sb =>
    have hsb := isExtGridSolution_base_iff.mp hs
    have hnotcol : ((encodeGridSolution (φ I).1.N (φ I).1.M sb).getD 0 false &&
        !(encodeGridSolution (φ I).1.N (φ I).1.M sb).getD 1 false &&
        (encodeGridSolution (φ I).1.N (φ I).1.M sb).getD 2 false) = false := by
      cases sb <;> simp [encodeGridSolution_missingPigeon, encodeGridSolution_invalidHole,
        encodeGridSolution_interception, encodeGridSolution_genesis,
        encodeGridSolution_emptyHole, encodeSolBits_eq]
    have hback : g (I, encodeExtGridSolution (φ I).1.N (φ I).1.M (.base sb)) =
        lem6SolBack f (I.1.toGrid, encodeGridSolution (φ I).1.toGrid.N (φ I).1.toGrid.M sb) := by
      dsimp only [g]; rw [encodeExtGridSolution_base]
      unfold lem6ExtSolBack; dsimp only
      have hnc : ¬ (((encodeGridSolution (φ I).1.N (φ I).1.M sb).getD 0 false &&
          !(encodeGridSolution (φ I).1.N (φ I).1.M sb).getD 1 false &&
          (encodeGridSolution (φ I).1.N (φ I).1.M sb).getD 2 false) = true) := by
        rw [hnotcol]; decide
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnc)]
    rw [hback]
    have hbase := lem6_gridRel_of_sol hgt (I := I.1.toGrid) (J := (φ I).1.toGrid)
      hIM (hIN.trans hIA) hIA rfl rfl rfl rfl hIr.symm hIb.symm
      hsucc (fun hr => absurd (hIr.symm.trans hr) (by decide)) hsb
    obtain ⟨s0, hs0eq, hs0⟩ := gridRel_iff.mp hbase
    exact extGridRel_iff.mpr ⟨.base s0, by rw [encodeExtGridSolution_base]; exact hs0eq,
      isExtGridSolution_base_iff.mpr hs0⟩
  | collision x₁ x₂ y =>
    rcases isExtGridSolution_collision_iff.mp hs with
      ⟨_, _, hx1, hx1N, hx2, hx2N, hy1, hyM, hne, x', hS1, hS2⟩
    have hrt := decodeSolBits_roundtrip hx1N hx2N (by omega : y ≤ (φ I).1.M)
      (b₀ := true) (b₁ := false) (b₂ := true)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    dsimp only [g]; rw [encodeExtGridSolution_collision]
    unfold lem6ExtSolBack; dsimp only [φ, mkE] at hrt ⊢
    have h0 : (encodeSolBits (f I.1.B) (f I.1.B - I.1.B + 1) true false true x₁ x₂ y).getD
        0 false = true := congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits (f I.1.B) (f I.1.B - I.1.B + 1) true false true x₁ x₂ y).getD
        1 false = false := congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits (f I.1.B) (f I.1.B - I.1.B + 1) true false true x₁ x₂ y).getD
        2 false = true := congrArg (fun p => p.2.2) hrt.1
    rw [h0, h1, h2, hrt.2.1, hrt.2.2.1]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [hsucc] at hS1 hS2
    unfold lem6Succ at hS1 hS2; dsimp only at hS1 hS2
    have hyc : (decide (1 ≤ y) && decide (y + 1 ≤ f I.1.B - I.1.B + 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; dsimp only [φ, mkE] at hyM; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hyc)] at hS1 hS2
    by_cases hx1a : (decide (1 ≤ x₁) && decide (x₁ ≤ I.1.B + 1)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx1a)] at hS1
      obtain ⟨hI1, hx'B⟩ := lem6CleanSucc_eq_some_iff.mp hS1
      change x' ≤ I.1.B at hx'B
      by_cases hx2a : (decide (1 ≤ x₂) && decide (x₂ ≤ I.1.B + 1)) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx2a)] at hS2
        obtain ⟨hI2, _⟩ := lem6CleanSucc_eq_some_iff.mp hS2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx1a hx2a
        exact extGridRel_iff.mpr ⟨.collision x₁ x₂ 1, encodeExtGridSolution_collision _ _ _ _ _,
          isExtGridSolution_collision_iff.mpr
            ⟨hIr, hIc, hx1, by omega, hx2, by omega, le_rfl, by omega, hne, x', hI1, hI2⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx2a)] at hS2
        split_ifs at hS2 with hx2b
        cases hS2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx2b; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx1a)] at hS1
      split_ifs at hS1 with hx1b
      cases hS1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx1b
      by_cases hx2a : (decide (1 ≤ x₂) && decide (x₂ ≤ I.1.B + 1)) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx2a)] at hS2
        obtain ⟨_, hx'B⟩ := lem6CleanSucc_eq_some_iff.mp hS2
        change x₁ - 1 ≤ I.1.B at hx'B; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx2a)] at hS2
        split_ifs at hS2 with hx2b
        have heq : x₂ - 1 = x₁ - 1 := Option.some.inj hS2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx2b
        omega

/-- Lemma 6 for `Pigeon-Circuit`: `Pigeon-Circuit ≤ Path-Pigeon-Circuit_f`. -/
theorem lemma_6_pigeonCircuit {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t) :
    SearchReducible encPigeonCircuit (encPathPigeonCircuit f)
      PigeonCircuit (PathPigeonCircuit f) := by
  obtain ⟨φ, g, hφ, hg, _, hsol⟩ := lemma_6_pigeonCircuit_explicit hf hgt
  exact SearchReducible.of_isTotalSearch (isTotalSearch_PathPigeonCircuit f) hφ hg hsol


end Papers.lipics_ccc_2022_33
