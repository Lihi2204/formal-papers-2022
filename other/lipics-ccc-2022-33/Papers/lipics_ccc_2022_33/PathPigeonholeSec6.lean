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
import Papers.lipics_ccc_2022_33.PathPigeonhole
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# Section 6 Path-Pigeonhole Completeness and Hardness

This module establishes the Section 6 reduction `Path-INJ-PHP_f ≤ INJ-PHP` together with the
resulting `PPADS`-completeness of `Path-INJ-PHP_f` and `PPAD`-hardness of `Path-BIJ-PHP_f` from
Göös, Hollender, Jain, Maystre, Pires, Robere, and Tao (CCC 2022,
DOI `10.4230/LIPIcs.CCC.2022.33`).

## Main results

* `Papers.«lipics-ccc-2022-33».pathInjPHP_searchReducible_injPHP`:
  Section 6 reduction `Path-INJ-PHP_f ≤ INJ-PHP`.
* `Papers.«lipics-ccc-2022-33».pathInjPHP_searchComplete_of_injPHP`:
  `PPADS`-completeness of `Path-INJ-PHP_f` from `PPADS`-completeness of `INJ-PHP`.
* `Papers.«lipics-ccc-2022-33».pathBijPHP_searchHard_of_bijPHP`:
  `PPAD`-hardness of `Path-BIJ-PHP_f` from `PPAD`-hardness of `BIJ-PHP`.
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
  rw [hr]; exact succBar_eq_some_iff_predBar_eq_some

/-! ### Part 2: Section 6 (`Path-INJ-PHP_f ≤ INJ-PHP`) -/

/-- Index of pigeon `(x, y) ∈ [N] × [M - 1]` in `[1, N * (M - 1)]`. -/
private def pigeonIdx (N x y : ℕ) : ℕ := x + (y - 1) * N

/-- Hole index for column-1 node `(x, 1)` with `A < x ≤ N`. -/
private def holeCol1 (I : GridInstance) (x : ℕ) : ℕ := I.B + (x - I.A)

/-- Hole index for interior node `(x, y)` with `1 ≤ x ≤ N` and `2 ≤ y ≤ M - 1`. -/
private def holeMid (I : GridInstance) (x y : ℕ) : ℕ :=
  I.B + (I.N - I.A) + x + (y - 2) * I.N

/-- Successor map for reducing a `PathInjPHP` instance to `InjPHP`. -/
private def injSucc {f : ℕ → ℕ} (p : PathInjPHPInstance f × ℕ × ℕ) : Option ℕ :=
  let I := p.1.1
  let q := p.2.1
  let col := p.2.2
  let N' := I.N * (I.M - 1)
  if decide (col = 1) && decide (1 ≤ q) && decide (q ≤ N') then
    let x := (q - 1) % I.N + 1
    let y := (q - 1) / I.N + 1
    (I.succ x y).elim
      (if decide (y = 1) then
        if decide (I.A < x) then some (holeCol1 I x) else none
      else if (I.pred x y).isSome then none
      else some (holeMid I x y))
      fun x' =>
        if decide (y = I.M - 1) then
          if decide (x' ≤ I.B) then some x' else none
        else
          some (holeMid I x' (y + 1))
  else none

/-- Predecessor map for reducing a `PathInjPHP` instance to `InjPHP`. -/
private def injPred {f : ℕ → ℕ} (p : PathInjPHPInstance f × ℕ × ℕ) : Option ℕ :=
  let I := p.1.1
  let h := p.2.1
  let col := p.2.2
  let K := I.N * (I.M - 1) - 1
  let c2 := I.B + (I.N - I.A)
  let c3 := c2 + I.N * (I.M - 2)
  if decide (col = 2) && decide (1 ≤ h) && decide (h ≤ K) then
    if decide (h ≤ I.B) then
      (I.pred h I.M).elim none fun x => some (pigeonIdx I.N x (I.M - 1))
    else if decide (h ≤ c2) then
      let x' := I.A + (h - I.B)
      if (I.succ x' 1).isSome then none else some x'
    else if decide (h ≤ c3) then
      let t := h - c2 - 1
      let x' := t % I.N + 1
      let y' := t / I.N + 2
      (I.pred x' y').elim
        (if (I.succ x' y').isSome then none else some (pigeonIdx I.N x' y'))
        fun x => some (pigeonIdx I.N x (y' - 1))
    else none
  else none

/-- Solution back-map from `InjPHP` to `PathInjPHP f`. -/
private def injBack {f : ℕ → ℕ} (p : PathInjPHPInstance f × List Bool) : List Bool :=
  let I := p.1.1
  let w := p.2
  let N' := I.N * (I.M - 1)
  let q := decodeSolX1 N' w
  let x := (q - 1) % I.N + 1
  let y := (q - 1) / I.N + 1
  if decide (y = I.M - 1) && (I.succ x (I.M - 1)).isSome then
    encodeSolBits I.N I.M false false true x 0 0
  else if decide (y = 1) then
    encodeSolBits I.N I.M false false false x 0 0
  else
    encodeSolBits I.N I.M false true false ((I.pred x y).getD 0) 0 (y - 1)

private theorem grid_mul_pos {I : GridInstance} (hV : I.Valid) : 1 ≤ I.N * (I.M - 1) :=
  Nat.mul_pos (by have := hV.1; have := hV.2.1; omega) (by have := hV.2.2.1; omega)

private theorem hole_c3_le_K {I : GridInstance} (hV : I.Valid) :
    I.B + (I.N - I.A) + I.N * (I.M - 2) ≤ I.N * (I.M - 1) - 1 := by
  rcases hV with ⟨hBA, hAN, hM, _⟩
  have hmul : I.N * (I.M - 1) = I.N * (I.M - 2) + I.N := by
    rw [show I.M - 1 = (I.M - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

private theorem pigeonIdx_bounds {N M x y : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N)
    (hy1 : 1 ≤ y) (hyM : y ≤ M - 1) :
    1 ≤ pigeonIdx N x y ∧ pigeonIdx N x y ≤ N * (M - 1) := by
  unfold pigeonIdx; refine ⟨by omega, ?_⟩
  have h1 : (y - 1) * N + N = y * N := by
    rw [← Nat.add_one_mul, show y - 1 + 1 = y by omega]
  have h2 : (y - 1) * N + N ≤ N * (M - 1) := by
    rw [h1]; exact (Nat.mul_le_mul_right N hyM).trans_eq (Nat.mul_comm _ _)
  omega

private theorem decPigeon_pigeonIdx {N x y : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N) (hy1 : 1 ≤ y) :
    (pigeonIdx N x y - 1) % N + 1 = x ∧ (pigeonIdx N x y - 1) / N + 1 = y := by
  have hN : 0 < N := by omega
  have hsub : pigeonIdx N x y - 1 = (x - 1) + N * (y - 1) := by
    unfold pigeonIdx; rw [Nat.mul_comm]; omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hN,
    Nat.mod_eq_of_lt (by omega : x - 1 < N), Nat.div_eq_of_lt (by omega : x - 1 < N)]
  omega

private theorem pigeonIdx_decPigeon {N M q : ℕ} (hN : 1 ≤ N) (_hM : 2 ≤ M)
    (hq1 : 1 ≤ q) (hqN : q ≤ N * (M - 1)) :
    let x := (q - 1) % N + 1
    let y := (q - 1) / N + 1
    1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y ≤ M - 1 ∧ pigeonIdx N x y = q := by
  dsimp only
  have hN0 : 0 < N := by omega
  have hmod : (q - 1) % N < N := Nat.mod_lt _ hN0
  have hdiv : (q - 1) / N < M - 1 :=
    (Nat.div_lt_iff_lt_mul hN0).mpr (by rw [Nat.mul_comm]; omega)
  have hdm := Nat.div_add_mod (q - 1) N
  refine ⟨Nat.succ_pos _, by omega, Nat.succ_pos _, Nat.succ_le_of_lt hdiv, ?_⟩
  unfold pigeonIdx
  rw [Nat.add_sub_cancel, Nat.mul_comm]
  omega

private theorem holeMid_bounds {I : GridInstance} {x y : ℕ}
    (hx1 : 1 ≤ x) (hxN : x ≤ I.N) (hy2 : 2 ≤ y) (hyM : y ≤ I.M - 1) :
    I.B + (I.N - I.A) < holeMid I x y ∧
      holeMid I x y ≤ I.B + (I.N - I.A) + I.N * (I.M - 2) := by
  unfold holeMid; refine ⟨by omega, ?_⟩
  have h1 : (y - 2) * I.N + I.N = (y - 1) * I.N := by
    rw [← Nat.add_one_mul, show y - 2 + 1 = y - 1 by omega]
  have h2 : (y - 2) * I.N + I.N ≤ I.N * (I.M - 2) := by
    rw [h1]; exact (Nat.mul_le_mul_right I.N (by omega)).trans_eq (Nat.mul_comm _ _)
  omega

private theorem decHoleMid_holeMid {I : GridInstance} {x y : ℕ}
    (hx1 : 1 ≤ x) (hxN : x ≤ I.N) (hy2 : 2 ≤ y) :
    let t := holeMid I x y - (I.B + (I.N - I.A)) - 1
    t % I.N + 1 = x ∧ t / I.N + 2 = y := by
  dsimp only
  have hN : 0 < I.N := by omega
  have ht : holeMid I x y - (I.B + (I.N - I.A)) - 1 = (x - 1) + I.N * (y - 2) := by
    unfold holeMid; rw [Nat.mul_comm]; omega
  rw [ht, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hN,
    Nat.mod_eq_of_lt (by omega : x - 1 < I.N), Nat.div_eq_of_lt (by omega : x - 1 < I.N)]
  omega

private theorem holeMid_decHoleMid {I : GridInstance} (hV : I.Valid) {h : ℕ}
    (hgt : I.B + (I.N - I.A) < h) (hle : h ≤ I.B + (I.N - I.A) + I.N * (I.M - 2)) :
    let t := h - (I.B + (I.N - I.A)) - 1
    let x := t % I.N + 1
    let y := t / I.N + 2
    1 ≤ x ∧ x ≤ I.N ∧ 2 ≤ y ∧ y ≤ I.M - 1 ∧ holeMid I x y = h := by
  dsimp only
  have hN : 0 < I.N := by have := hV.1; have := hV.2.1; omega
  have _hM : 2 ≤ I.M := hV.2.2.1
  have hmod : (h - (I.B + (I.N - I.A)) - 1) % I.N < I.N := Nat.mod_lt _ hN
  have hdiv : (h - (I.B + (I.N - I.A)) - 1) / I.N < I.M - 2 :=
    (Nat.div_lt_iff_lt_mul hN).mpr (by rw [Nat.mul_comm]; omega)
  have hdm := Nat.div_add_mod (h - (I.B + (I.N - I.A)) - 1) I.N
  have hy2 : 2 ≤ (h - (I.B + (I.N - I.A)) - 1) / I.N + 2 :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  have hyM : (h - (I.B + (I.N - I.A)) - 1) / I.N + 2 ≤ I.M - 1 := by
    have := Nat.zero_le ((h - (I.B + (I.N - I.A)) - 1) / I.N); omega
  refine ⟨Nat.succ_pos _, by omega, hy2, hyM, ?_⟩
  unfold holeMid
  rw [Nat.add_sub_cancel, Nat.mul_comm]
  omega

private theorem injSucc_le_K {f : ℕ → ℕ} (I : PathInjPHPInstance f) (q col h : ℕ)
    (hS : injSucc (I, q, col) = some h) :
    1 ≤ h ∧ h ≤ I.1.N * (I.1.M - 1) - 1 := by
  have hV := I.2.1
  have hc3 := hole_c3_le_K hV
  unfold injSucc at hS; dsimp only at hS
  by_cases hdom : (decide (col = 1) && decide (1 ≤ q) &&
      decide (q ≤ I.1.N * (I.1.M - 1))) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)] at hS
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    have hN : 1 ≤ I.1.N := by have := hV.1; have := hV.2.1; omega
    have hdec := pigeonIdx_decPigeon hN hV.2.2.1 hdom.1.2 hdom.2
    dsimp only at hdec
    cases hEv : I.1.succ ((q - 1) % I.1.N + 1) ((q - 1) / I.1.N + 1) with
    | none =>
      rw [hEv, Option.elim_none] at hS
      by_cases hy1 : decide ((q - 1) / I.1.N + 1 = 1) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy1)] at hS
        by_cases hAx : decide (I.1.A < (q - 1) % I.1.N + 1) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hAx)] at hS; cases hS
          simp only [decide_eq_true_eq] at hAx; unfold holeCol1; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hAx)] at hS; cases hS
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy1)] at hS
        simp only [decide_eq_true_eq] at hy1
        by_cases hP : (I.1.pred ((q - 1) % I.1.N + 1) ((q - 1) / I.1.N + 1)).isSome = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hP)] at hS; cases hS
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)] at hS; cases hS
          have hm := holeMid_bounds hdec.1 hdec.2.1 (by omega) hdec.2.2.2.1; omega
    | some x' =>
      rw [hEv, Option.elim_some] at hS
      have hb := succBar_eq_some_bounds hEv
      by_cases hyM : decide ((q - 1) / I.1.N + 1 = I.1.M - 1) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hyM)] at hS
        by_cases hxB : decide (x' ≤ I.1.B) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hxB)] at hS; cases hS
          simp only [decide_eq_true_eq] at hxB; exact ⟨hb.2.2.2.2.1, by omega⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hxB)] at hS; cases hS
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hyM)] at hS
        simp only [decide_eq_true_eq] at hyM; cases hS
        have hm := holeMid_bounds (y := (q - 1) / I.1.N + 1 + 1)
          hb.2.2.2.2.1 hb.2.2.2.2.2 (Nat.succ_le_succ (Nat.succ_pos _)) (by omega)
        omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hdom)] at hS; cases hS

private theorem injSucc_bounds {f : ℕ → ℕ} (I : PathInjPHPInstance f) (q col h : ℕ)
    (hS : injSucc (I, q, col) = some h) : 1 ≤ h ∧ h ≤ I.1.N * (I.1.M - 1) :=
  let hk := injSucc_le_K I q col h hS; ⟨hk.1, by omega⟩

private theorem injPred_bounds {f : ℕ → ℕ} (I : PathInjPHPInstance f) (h col q : ℕ)
    (hP : injPred (I, h, col) = some q) : 1 ≤ q ∧ q ≤ I.1.N * (I.1.M - 1) := by
  have hV := I.2.1
  have hN : 1 ≤ I.1.N := by have := hV.1; have := hV.2.1; omega
  have hM : 2 ≤ I.1.M := hV.2.2.1
  unfold injPred at hP; dsimp only at hP
  by_cases hdom : (decide (col = 2) && decide (1 ≤ h) &&
      decide (h ≤ I.1.N * (I.1.M - 1) - 1)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)] at hP
    by_cases hB : decide (h ≤ I.1.B) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hB)] at hP
      cases hEv : I.1.pred h I.1.M with
      | none => rw [hEv, Option.elim_none] at hP; cases hP
      | some x =>
        rw [hEv, Option.elim_some] at hP; cases hP
        have hb := predBar_eq_some_bounds hEv
        exact pigeonIdx_bounds hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 (by omega) le_rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hB)] at hP
      simp only [decide_eq_true_eq] at hB
      by_cases hc2 : decide (h ≤ I.1.B + (I.1.N - I.1.A)) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)] at hP
        simp only [decide_eq_true_eq] at hc2
        by_cases hS : (I.1.succ (I.1.A + (h - I.1.B)) 1).isSome = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hS)] at hP; cases hP
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hS)] at hP; cases hP
          have hmul : I.1.N ≤ I.1.N * (I.1.M - 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)] at hP
        simp only [decide_eq_true_eq] at hc2
        by_cases hc3 : decide (h ≤ I.1.B + (I.1.N - I.1.A) + I.1.N * (I.1.M - 2)) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc3)] at hP
          simp only [decide_eq_true_eq] at hc3
          have hdm := holeMid_decHoleMid hV (by omega) hc3; dsimp only at hdm
          cases hEv : I.1.pred ((h - (I.1.B + (I.1.N - I.1.A)) - 1) % I.1.N + 1)
              ((h - (I.1.B + (I.1.N - I.1.A)) - 1) / I.1.N + 2) with
          | none =>
            rw [hEv, Option.elim_none] at hP
            by_cases hS : (I.1.succ ((h - (I.1.B + (I.1.N - I.1.A)) - 1) % I.1.N + 1)
                ((h - (I.1.B + (I.1.N - I.1.A)) - 1) / I.1.N + 2)).isSome = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hS)] at hP; cases hP
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hS)] at hP; cases hP
              exact pigeonIdx_bounds hdm.1 hdm.2.1 (by omega) hdm.2.2.2.1
          | some x =>
            rw [hEv, Option.elim_some] at hP; cases hP
            have hb := predBar_eq_some_bounds hEv
            exact pigeonIdx_bounds hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 (by omega) (by omega)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc3)] at hP; cases hP
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hdom)] at hP; cases hP

private theorem injPred_holeMid_branch {f : ℕ → ℕ} {I : PathInjPHPInstance f} {x y : ℕ}
    (hx1 : 1 ≤ x) (hxN : x ≤ I.1.N) (hy2 : 2 ≤ y) (hyM : y ≤ I.1.M - 1) :
    injPred (I, holeMid I.1 x y, 2) =
      (I.1.pred x y).elim
        (if (I.1.succ x y).isSome then none else some (pigeonIdx I.1.N x y))
        fun u => some (pigeonIdx I.1.N u (y - 1)) := by
  have hc3 := hole_c3_le_K I.2.1
  have hm := holeMid_bounds hx1 hxN hy2 hyM
  have hrt := decHoleMid_holeMid hx1 hxN hy2; dsimp only at hrt
  unfold injPred; dsimp only
  have hdom : (decide (2 = 2) && decide (1 ≤ holeMid I.1 x y) &&
      decide (holeMid I.1 x y ≤ I.1.N * (I.1.M - 1) - 1)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, by omega⟩, by omega⟩
  have h1f : ¬ (decide (holeMid I.1 x y ≤ I.1.B) = true) := by
    simp only [decide_eq_true_eq]; omega
  have h2f : ¬ (decide (holeMid I.1 x y ≤ I.1.B + (I.1.N - I.1.A)) = true) := by
    simp only [decide_eq_true_eq]; omega
  have h3t : decide (holeMid I.1 x y ≤ I.1.B + (I.1.N - I.1.A) + I.1.N * (I.1.M - 2)) = true := by
    simp only [decide_eq_true_eq]; exact hm.2
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdom), ite_eq_right_of_eq_false _ _ (eq_false h1f),
    ite_eq_right_of_eq_false _ _ (eq_false h2f), ite_eq_left_of_eq_true _ _ (eq_true h3t),
    hrt.1, hrt.2]

private theorem injSucc_pigeonIdx_branch {f : ℕ → ℕ} {I : PathInjPHPInstance f} {x y : ℕ}
    (hx1 : 1 ≤ x) (hxN : x ≤ I.1.N) (hy1 : 1 ≤ y) (hyM : y ≤ I.1.M - 1) :
    injSucc (I, pigeonIdx I.1.N x y, 1) =
      (I.1.succ x y).elim
        (if decide (y = 1) then
          if decide (I.1.A < x) then some (holeCol1 I.1 x) else none
        else if (I.1.pred x y).isSome then none
        else some (holeMid I.1 x y))
        fun x' =>
          if decide (y = I.1.M - 1) then
            if decide (x' ≤ I.1.B) then some x' else none
          else some (holeMid I.1 x' (y + 1)) := by
  have hb := pigeonIdx_bounds hx1 hxN hy1 hyM
  have hrt := decPigeon_pigeonIdx hx1 hxN hy1
  unfold injSucc; dsimp only
  have hdom : (decide (1 = 1) && decide (1 ≤ pigeonIdx I.1.N x y) &&
      decide (pigeonIdx I.1.N x y ≤ I.1.N * (I.1.M - 1))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨trivial, hb.1⟩, hb.2⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdom), hrt.1, hrt.2]

private theorem injSucc_iff_injPred {f : ℕ → ℕ} {I : PathInjPHPInstance f} {q h : ℕ} :
    injSucc (I, q, 1) = some h ↔ injPred (I, h, 2) = some q := by
  have hV := I.2.1
  have hr : I.1.r = true := I.2.2.1
  have hN : 1 ≤ I.1.N := by have := hV.1; have := hV.2.1; omega
  have hM : 2 ≤ I.1.M := hV.2.2.1
  constructor
  · intro hS
    have hK := injSucc_le_K I q 1 h hS
    unfold injSucc at hS; dsimp only at hS
    by_cases hdom : (decide ((1 : ℕ) = 1) && decide (1 ≤ q) &&
        decide (q ≤ I.1.N * (I.1.M - 1))) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)] at hS
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
      have hdec := pigeonIdx_decPigeon hN hM hdom.1.2 hdom.2; dsimp only at hdec
      set x := (q - 1) % I.1.N + 1; set y := (q - 1) / I.1.N + 1
      cases hEv : I.1.succ x y with
      | none =>
        rw [hEv, Option.elim_none] at hS
        by_cases hy1 : decide (y = 1) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hy1)] at hS
          simp only [decide_eq_true_eq] at hy1
          by_cases hAx : decide (I.1.A < x) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hAx)] at hS; cases hS
            simp only [decide_eq_true_eq] at hAx
            unfold injPred; dsimp only
            have hdomP : (decide (2 = 2) && decide (1 ≤ holeCol1 I.1 x) &&
                decide (holeCol1 I.1 x ≤ I.1.N * (I.1.M - 1) - 1)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨trivial, hK.1⟩, hK.2⟩
            have h1f : ¬ (decide (holeCol1 I.1 x ≤ I.1.B) = true) := by
              unfold holeCol1; simp only [decide_eq_true_eq]; omega
            have h2t : decide (holeCol1 I.1 x ≤ I.1.B + (I.1.N - I.1.A)) = true := by
              unfold holeCol1; simp only [decide_eq_true_eq]; omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hdomP),
              ite_eq_right_of_eq_false _ _ (eq_false h1f),
              ite_eq_left_of_eq_true _ _ (eq_true h2t),
              show I.1.A + (holeCol1 I.1 x - I.1.B) = x by unfold holeCol1; omega, ← hy1, hEv]
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
            have hqeq := hdec.2.2.2.2; unfold pigeonIdx at hqeq; rw [hy1] at hqeq; omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hAx)] at hS; cases hS
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hy1)] at hS
          simp only [decide_eq_true_eq] at hy1
          by_cases hP : (I.1.pred x y).isSome = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hP)] at hS; cases hS
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)] at hS; cases hS
            have hPnone : I.1.pred x y = none :=
              Option.isNone_iff_eq_none.mp
                (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr hP))
            rw [injPred_holeMid_branch hdec.1 hdec.2.1 (by omega) hdec.2.2.2.1, hPnone,
              Option.elim_none, hEv]
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
            exact hdec.2.2.2.2
      | some x' =>
        rw [hEv, Option.elim_some] at hS
        have hb := succBar_eq_some_bounds hEv
        have hPred : I.1.pred x' (y + 1) = some x := (grid_succ_iff_pred hr).mp hEv
        by_cases hyM : decide (y = I.1.M - 1) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hyM)] at hS
          simp only [decide_eq_true_eq] at hyM
          by_cases hxB : decide (x' ≤ I.1.B) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hxB)] at hS; cases hS
            simp only [decide_eq_true_eq] at hxB
            unfold injPred; dsimp only
            have hdomP : (decide (2 = 2) && decide (1 ≤ h) &&
                decide (h ≤ I.1.N * (I.1.M - 1) - 1)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨trivial, hK.1⟩, hK.2⟩
            have hBt : decide (h ≤ I.1.B) = true := by
              simp only [decide_eq_true_eq]; exact hxB
            rw [ite_eq_left_of_eq_true _ _ (eq_true hdomP),
              ite_eq_left_of_eq_true _ _ (eq_true hBt),
              show I.1.M = y + 1 by omega, hPred, Option.elim_some, show y + 1 - 1 = y by omega,
              hdec.2.2.2.2]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hxB)] at hS; cases hS
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hyM)] at hS
          simp only [decide_eq_true_eq] at hyM
          cases hS
          rw [injPred_holeMid_branch hb.2.2.2.2.1 hb.2.2.2.2.2 (by omega) (by omega), hPred,
            Option.elim_some, show y + 1 - 1 = y by omega, hdec.2.2.2.2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hdom)] at hS; cases hS
  · intro hP
    unfold injPred at hP; dsimp only at hP
    by_cases hdom : (decide ((2 : ℕ) = 2) && decide (1 ≤ h) &&
        decide (h ≤ I.1.N * (I.1.M - 1) - 1)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)] at hP
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
      by_cases hB : h ≤ I.1.B
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hB]))] at hP
        cases hEv : I.1.pred h I.1.M with
        | none => rw [hEv, Option.elim_none] at hP; cases hP
        | some x =>
          rw [hEv, Option.elim_some] at hP; cases hP
          have hb := predBar_eq_some_bounds hEv
          have hSucc : I.1.succ x (I.1.M - 1) = some h :=
            (grid_succ_iff_pred hr).mpr (by rwa [show I.1.M - 1 + 1 = I.1.M by omega])
          rw [injSucc_pigeonIdx_branch hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 (by omega) le_rfl,
            hSucc, Option.elim_some]
          simp [hB]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hB]))] at hP
        by_cases hc2 : h ≤ I.1.B + (I.1.N - I.1.A)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hc2]))] at hP
          by_cases hS : (I.1.succ (I.1.A + (h - I.1.B)) 1).isSome = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hS)] at hP; cases hP
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hS)] at hP; cases hP
            have hSnone : I.1.succ (I.1.A + (h - I.1.B)) 1 = none :=
              Option.isNone_iff_eq_none.mp
                (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr hS))
            have hp1 : I.1.A + (h - I.1.B) = pigeonIdx I.1.N (I.1.A + (h - I.1.B)) 1 := by
              unfold pigeonIdx; simp
            rw [hp1, injSucc_pigeonIdx_branch (by omega) (by omega) le_rfl (by omega),
              hSnone, Option.elim_none]
            have hAgt : I.1.A < I.1.A + (h - I.1.B) := by omega
            simp only [decide_true, hAgt, ↓reduceIte, Option.some.injEq]
            unfold holeCol1; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hc2]))] at hP
          by_cases hc3 : h ≤ I.1.B + (I.1.N - I.1.A) + I.1.N * (I.1.M - 2)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hc3]))] at hP
            have hdm := holeMid_decHoleMid hV (by omega) hc3; dsimp only at hdm
            set t := h - (I.1.B + (I.1.N - I.1.A)) - 1
            set x' := t % I.1.N + 1; set y' := t / I.1.N + 2
            cases hEv : I.1.pred x' y' with
            | none =>
              rw [hEv, Option.elim_none] at hP
              by_cases hS : (I.1.succ x' y').isSome = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hS)] at hP; cases hP
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hS)] at hP; cases hP
                have hSnone : I.1.succ x' y' = none :=
                  Option.isNone_iff_eq_none.mp
                    (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr hS))
                rw [injSucc_pigeonIdx_branch hdm.1 hdm.2.1 (by omega) hdm.2.2.2.1,
                  hSnone, Option.elim_none]
                have hy1f : ¬ (decide (y' = 1) = true) := by simp only [decide_eq_true_eq]; omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false hy1f), hEv]
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
                exact hdm.2.2.2.2
            | some x =>
              rw [hEv, Option.elim_some] at hP; cases hP
              have hb := predBar_eq_some_bounds hEv
              have hSucc : I.1.succ x (y' - 1) = some x' :=
                (grid_succ_iff_pred hr).mpr (by rwa [show y' - 1 + 1 = y' by omega])
              rw [injSucc_pigeonIdx_branch hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 (by omega) (by omega),
                hSucc, Option.elim_some]
              have hyMf : ¬ (decide (y' - 1 = I.1.M - 1) = true) := by
                simp only [decide_eq_true_eq]; omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hyMf), show y' - 1 + 1 = y' by omega,
                hdm.2.2.2.2]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hc3]))] at hP; cases hP
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hdom)] at hP; cases hP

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

private theorem polyTime_some {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => some (f a)) enc (encOption encNat) := by polytime

private theorem polyTime_eq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) enc encBool := by
  have h := bool_and.comp ((binary_le' hf hg).prod (binary_le' hg hf))
  convert h using 1; funext a; simp [Nat.le_antisymm_iff]

private theorem computableInPolyTime_injSucc (f : ℕ → ℕ) :
    ComputableInPolyTime (injSucc (f := f))
      (encPair (encPathInjPHP f) (encPair encNat encNat)) (encOption encNat) := by
  have hI : ComputableInPolyTime (fun p : PathInjPHPInstance f × ℕ × ℕ => p.1.1)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) encGridInstance :=
    computableInPolyTime_gridSubtype_val.comp (fst _ _)
  have hqc : ComputableInPolyTime (Prod.snd : PathInjPHPInstance f × ℕ × ℕ → ℕ × ℕ)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) (encPair encNat encNat) := snd _ _
  have hq : ComputableInPolyTime (fun p : PathInjPHPInstance f × ℕ × ℕ => p.2.1)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat := (fst _ _).comp hqc
  have hcol : ComputableInPolyTime (fun p : PathInjPHPInstance f × ℕ × ℕ => p.2.2)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat := (snd _ _).comp hqc
  have hN := encGridInstance_N_polyTime hI
  have hM := encGridInstance_M_polyTime hI
  have hA := encGridInstance_A_polyTime hI
  have hB := encGridInstance_B_polyTime hI
  have hr := encGridInstance_r_polyTime hI
  have hS := encGridInstance_S_polyTime hI
  have hP := encGridInstance_P_polyTime hI
  have hx : ComputableInPolyTime (fun p : PathInjPHPInstance f × ℕ × ℕ => (p.2.1 - 1) % p.1.1.N + 1)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat :=
    binary_add' (binary_mod' (binary_sub' hq (const 1)) hN) (const 1)
  have hy : ComputableInPolyTime (fun p : PathInjPHPInstance f × ℕ × ℕ => (p.2.1 - 1) / p.1.1.N + 1)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat :=
    binary_add' (binary_div' (binary_sub' hq (const 1)) hN) (const 1)
  have hsucc := computableInPolyTime_succBar hN hM hr hS hP hx hy
  have hpred := computableInPolyTime_predBar hN hM hr hS hP hx hy
  have hnone : ComputableInPolyTime
      (fun _ : PathInjPHPInstance f × ℕ × ℕ => (none : Option ℕ))
      (encPair (encPathInjPHP f) (encPair encNat encNat)) (encOption encNat) := by polytime
  have hcol1 := ComputableInPolyTime.ite (binary_lt' hA hx)
    (polyTime_some (binary_add' hB (binary_sub' hx hA))) hnone
  have hmidSome : ComputableInPolyTime
      (fun p : PathInjPHPInstance f × ℕ × ℕ =>
        some (holeMid p.1.1 ((p.2.1 - 1) % p.1.1.N + 1) ((p.2.1 - 1) / p.1.1.N + 1)))
      (encPair (encPathInjPHP f) (encPair encNat encNat)) (encOption encNat) := by
    unfold holeMid
    exact polyTime_some (binary_add' (binary_add' (binary_add' hB
      (binary_sub' hN hA)) hx) (binary_mul' (binary_sub' hy (const 2)) hN))
  have hmidNone := ComputableInPolyTime.ite (optionIsSome hpred) hnone hmidSome
  have hnoneVal := ComputableInPolyTime.ite (polyTime_eq hy (const 1)) hcol1 hmidNone
  have hp1 := fst (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat
  have hx' := snd (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat
  have hmidSome2 : ComputableInPolyTime
      (fun p : (PathInjPHPInstance f × ℕ × ℕ) × ℕ =>
        some (holeMid p.1.1.1 p.2 ((p.1.2.1 - 1) / p.1.1.1.N + 1 + 1)))
      (encPair (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat) (encOption encNat) := by
    unfold holeMid
    exact polyTime_some (binary_add' (binary_add' (binary_add' (hB.comp hp1)
      (binary_sub' (hN.comp hp1) (hA.comp hp1))) hx')
      (binary_mul' (binary_sub' (binary_add' (hy.comp hp1) (const 1)) (const 2))
        (hN.comp hp1)))
  have hsomeVal := ComputableInPolyTime.ite
    (polyTime_eq (hy.comp hp1) (binary_sub' (hM.comp hp1) (const 1)))
    (ComputableInPolyTime.ite (binary_le' hx' (hB.comp hp1)) (polyTime_some hx') (hnone.comp hp1))
    hmidSome2
  have hN' := binary_mul' hN (binary_sub' hM (const 1))
  have hdom := bool_and.comp ((bool_and.comp ((polyTime_eq hcol (const 1)).prod
    (binary_le' (const 1) hq))).prod (binary_le' hq hN'))
  have hres := ComputableInPolyTime.ite hdom (polyTime_optElim hsucc hnoneVal hsomeVal) hnone
  exact hres

private theorem computableInPolyTime_injPred (f : ℕ → ℕ) :
    ComputableInPolyTime (injPred (f := f))
      (encPair (encPathInjPHP f) (encPair encNat encNat)) (encOption encNat) := by
  have hI : ComputableInPolyTime (fun p : PathInjPHPInstance f × ℕ × ℕ => p.1.1)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) encGridInstance :=
    computableInPolyTime_gridSubtype_val.comp (fst _ _)
  have hhc : ComputableInPolyTime (Prod.snd : PathInjPHPInstance f × ℕ × ℕ → ℕ × ℕ)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) (encPair encNat encNat) := snd _ _
  have hh : ComputableInPolyTime (fun p : PathInjPHPInstance f × ℕ × ℕ => p.2.1)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat := (fst _ _).comp hhc
  have hcol : ComputableInPolyTime (fun p : PathInjPHPInstance f × ℕ × ℕ => p.2.2)
      (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat := (snd _ _).comp hhc
  have hN := encGridInstance_N_polyTime hI
  have hM := encGridInstance_M_polyTime hI
  have hA := encGridInstance_A_polyTime hI
  have hB := encGridInstance_B_polyTime hI
  have hr := encGridInstance_r_polyTime hI
  have hS := encGridInstance_S_polyTime hI
  have hP := encGridInstance_P_polyTime hI
  have hc2 := binary_add' hB (binary_sub' hN hA)
  have hc3 := binary_add' hc2 (binary_mul' hN (binary_sub' hM (const 2)))
  have ht := binary_sub' (binary_sub' hh hc2) (const 1)
  have hxm := binary_add' (binary_mod' ht hN) (const 1)
  have hym := binary_add' (binary_div' ht hN) (const 2)
  have hxc1 := binary_add' hA (binary_sub' hh hB)
  have hpredM := computableInPolyTime_predBar hN hM hr hS hP hh hM
  have hsucc1 := computableInPolyTime_succBar hN hM hr hS hP hxc1 (const 1)
  have hpredMid := computableInPolyTime_predBar hN hM hr hS hP hxm hym
  have hsuccMid := computableInPolyTime_succBar hN hM hr hS hP hxm hym
  have hnone : ComputableInPolyTime
      (fun _ : PathInjPHPInstance f × ℕ × ℕ => (none : Option ℕ))
      (encPair (encPathInjPHP f) (encPair encNat encNat)) (encOption encNat) := by polytime
  have hp1 := fst (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat
  have hx1 := snd (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat
  have hb1Some : ComputableInPolyTime
      (fun p : (PathInjPHPInstance f × ℕ × ℕ) × ℕ =>
        some (pigeonIdx p.1.1.1.N p.2 (p.1.1.1.M - 1)))
      (encPair (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat) (encOption encNat) := by
    unfold pigeonIdx
    exact polyTime_some (binary_add' hx1 (binary_mul'
      (binary_sub' (binary_sub' (hM.comp hp1) (const 1)) (const 1)) (hN.comp hp1)))
  have hb1 := polyTime_optElim hpredM hnone hb1Some
  have hb2 := ComputableInPolyTime.ite (optionIsSome hsucc1) hnone (polyTime_some hxc1)
  have hb3NoneSome : ComputableInPolyTime
      (fun p : PathInjPHPInstance f × ℕ × ℕ =>
        let c2 := p.1.1.B + (p.1.1.N - p.1.1.A)
        let t := p.2.1 - c2 - 1
        some (pigeonIdx p.1.1.N (t % p.1.1.N + 1) (t / p.1.1.N + 2)))
      (encPair (encPathInjPHP f) (encPair encNat encNat)) (encOption encNat) := by
    unfold pigeonIdx
    exact polyTime_some (binary_add' hxm (binary_mul' (binary_sub' hym (const 1)) hN))
  have hb3None := ComputableInPolyTime.ite (optionIsSome hsuccMid) hnone hb3NoneSome
  have hb3Some : ComputableInPolyTime
      (fun p : (PathInjPHPInstance f × ℕ × ℕ) × ℕ =>
        let c2 := p.1.1.1.B + (p.1.1.1.N - p.1.1.1.A)
        let t := p.1.2.1 - c2 - 1
        some (pigeonIdx p.1.1.1.N p.2 (t / p.1.1.1.N + 2 - 1)))
      (encPair (encPair (encPathInjPHP f) (encPair encNat encNat)) encNat) (encOption encNat) := by
    unfold pigeonIdx
    exact polyTime_some (binary_add' hx1 (binary_mul'
      (binary_sub' (binary_sub' (hym.comp hp1) (const 1)) (const 1)) (hN.comp hp1)))
  have hb3 := polyTime_optElim hpredMid hb3None hb3Some
  have hK := binary_sub' (binary_mul' hN (binary_sub' hM (const 1))) (const 1)
  have hdom := bool_and.comp ((bool_and.comp ((polyTime_eq hcol (const 2)).prod
    (binary_le' (const 1) hh))).prod (binary_le' hh hK))
  have hres := ComputableInPolyTime.ite hdom
    (ComputableInPolyTime.ite (binary_le' hh hB) hb1
      (ComputableInPolyTime.ite (binary_le' hh hc2) hb2
        (ComputableInPolyTime.ite (binary_le' hh hc3) hb3 hnone)))
    hnone
  exact hres

private theorem computableInPolyTime_injBack (f : ℕ → ℕ) :
    ComputableInPolyTime (injBack (f := f)) (encPair (encPathInjPHP f) encBits) encBits := by
  have hI : ComputableInPolyTime (fun p : PathInjPHPInstance f × List Bool => p.1.1)
      (encPair (encPathInjPHP f) encBits) encGridInstance :=
    computableInPolyTime_gridSubtype_val.comp (fst _ _)
  have hw : ComputableInPolyTime (Prod.snd : PathInjPHPInstance f × List Bool → List Bool)
      (encPair (encPathInjPHP f) encBits) encBits := snd _ _
  have hN := encGridInstance_N_polyTime hI
  have hM := encGridInstance_M_polyTime hI
  have hr := encGridInstance_r_polyTime hI
  have hS := encGridInstance_S_polyTime hI
  have hP := encGridInstance_P_polyTime hI
  have hN' : ComputableInPolyTime
      (fun p : PathInjPHPInstance f × List Bool => p.1.1.N * (p.1.1.M - 1))
      (encPair (encPathInjPHP f) encBits) encNat :=
    binary_mul' hN (binary_sub' hM (const 1))
  have hq := computableInPolyTime_decodeSolX1 hN' hw
  have hx : ComputableInPolyTime
      (fun p : PathInjPHPInstance f × List Bool =>
        (decodeSolX1 (p.1.1.N * (p.1.1.M - 1)) p.2 - 1) % p.1.1.N + 1)
      (encPair (encPathInjPHP f) encBits) encNat :=
    binary_add' (binary_mod' (binary_sub' hq (const 1)) hN) (const 1)
  have hy : ComputableInPolyTime
      (fun p : PathInjPHPInstance f × List Bool =>
        (decodeSolX1 (p.1.1.N * (p.1.1.M - 1)) p.2 - 1) / p.1.1.N + 1)
      (encPair (encPathInjPHP f) encBits) encNat :=
    binary_add' (binary_div' (binary_sub' hq (const 1)) hN) (const 1)
  have hsuccM := computableInPolyTime_succBar hN hM hr hS hP hx (binary_sub' hM (const 1))
  have hpred := computableInPolyTime_predBar hN hM hr hS hP hx hy
  have hc1 : ComputableInPolyTime
      (fun p : PathInjPHPInstance f × List Bool =>
        decide ((decodeSolX1 (p.1.1.N * (p.1.1.M - 1)) p.2 - 1) / p.1.1.N + 1 = p.1.1.M - 1) &&
          (p.1.1.succ ((decodeSolX1 (p.1.1.N * (p.1.1.M - 1)) p.2 - 1) % p.1.1.N + 1)
            (p.1.1.M - 1)).isSome)
      (encPair (encPathInjPHP f) encBits) encBool := by
    have hm1 := binary_sub' hM (const 1)
    exact bool_and.comp ((polyTime_eq hy hm1).prod (optionIsSome hsuccM))
  have hc2 : ComputableInPolyTime
      (fun p : PathInjPHPInstance f × List Bool =>
        decide ((decodeSolX1 (p.1.1.N * (p.1.1.M - 1)) p.2 - 1) / p.1.1.N + 1 = 1))
      (encPair (encPathInjPHP f) encBits) encBool :=
    polyTime_eq hy (const 1)
  have hbF : ComputableInPolyTime
      (fun _ : PathInjPHPInstance f × List Bool => false)
      (encPair (encPathInjPHP f) encBits) encBool := const false
  have hbT : ComputableInPolyTime
      (fun _ : PathInjPHPInstance f × List Bool => true)
      (encPair (encPathInjPHP f) encBits) encBool := const true
  have hn0 : ComputableInPolyTime
      (fun _ : PathInjPHPInstance f × List Bool => (0 : ℕ))
      (encPair (encPathInjPHP f) encBits) encNat := const 0
  have hb1 := computableInPolyTime_encodeSolBits hN hM hbF hbF hbT hx hn0 hn0
  have hb2 := computableInPolyTime_encodeSolBits hN hM hbF hbF hbF hx hn0 hn0
  have hb3 := computableInPolyTime_encodeSolBits hN hM hbF hbT hbF
    (optionGetDWithInput hpred (const 0)) hn0 (binary_sub' hy (const 1))
  have hres := ComputableInPolyTime.ite hc1 hb1 (ComputableInPolyTime.ite hc2 hb2 hb3)
  exact hres

/-- Section 6: `Path-INJ-PHP_f` reduces in polynomial time to `INJ-PHP` (for any `f : ℕ → ℕ`). -/
theorem pathInjPHP_searchReducible_injPHP (f : ℕ → ℕ) :
    SearchReducible (encPathInjPHP f) encInjPHP (PathInjPHP f) InjPHP := by
  have hval := computableInPolyTime_gridSubtype_val (P := GridInstance.IsPathInjPHP f)
  have hN := encGridInstance_N_polyTime hval
  have hM := encGridInstance_M_polyTime hval
  have hN' : ComputableInPolyTime (fun I : PathInjPHPInstance f => I.1.N * (I.1.M - 1))
      (encPathInjPHP f) encNat := binary_mul' hN (binary_sub' hM (const 1))
  have hK : ComputableInPolyTime (fun I : PathInjPHPInstance f => I.1.N * (I.1.M - 1) - 1)
      (encPathInjPHP f) encNat := binary_sub' hN' (const 1)
  obtain ⟨codeS, hcodeS, hsemS⟩ := exists_gridCircuitCode hN' (const 2)
    (computableInPolyTime_injSucc f) injSucc_bounds
  obtain ⟨codeP, hcodeP, hsemP⟩ := exists_gridCircuitCode hN' (const 2)
    (computableInPolyTime_injPred f) injPred_bounds
  let mkG : PathInjPHPInstance f → GridInstance := fun I =>
    ⟨I.1.N * (I.1.M - 1), 2, I.1.N * (I.1.M - 1), I.1.N * (I.1.M - 1) - 1,
      true, false, codeS I, codeP I⟩
  have hvalid : ∀ I, (mkG I).IsInjPHP := fun I => by
    have hpos := grid_mul_pos I.2.1
    dsimp only [mkG]
    exact ⟨⟨by dsimp; omega, le_rfl, le_rfl, fun h => by cases h⟩, rfl, rfl, rfl, rfl,
      by dsimp; omega⟩
  let φ : PathInjPHPInstance f → InjPHPInstance := fun I => ⟨mkG I, hvalid I⟩
  have hmkG : ComputableInPolyTime mkG (encPathInjPHP f) encGridInstance :=
    encGridInstance_mk_polyTime hN' (const 2) hN' hK (const true) (const false) hcodeS hcodeP
  have hφ : ComputableInPolyTime φ (encPathInjPHP f) encInjPHP :=
    computableInPolyTime_gridSubtype_mk hmkG hvalid
  refine SearchReducible.of_isTotalSearch isTotalSearch_InjPHP hφ
    (computableInPolyTime_injBack f) fun I w hw => ?_
  have hV := I.2.1
  have hr : I.1.r = true := I.2.2.1
  have hNpos : 1 ≤ I.1.N := by have := hV.1; have := hV.2.1; omega
  have hM2 : 2 ≤ I.1.M := hV.2.2.1
  have hsuccEq : ∀ q, (φ I).1.succ q 1 = injSucc (I, q, 1) := fun q => by
    apply Option.ext; intro h
    change succBar (I.1.N * (I.1.M - 1)) 2 true (codeS I) (codeP I) q 1 = some h ↔ _
    rw [succBar_eq_some_iff]
    constructor
    · rintro ⟨_, hqN, _, _, hEv, _⟩
      rw [hsemS I q 1 hqN (by omega)] at hEv; exact hEv
    · intro hS
      have hhb := injSucc_bounds I q 1 h hS
      have hqb : 1 ≤ q ∧ q ≤ I.1.N * (I.1.M - 1) := by
        by_cases hdom : (decide ((1 : ℕ) = 1) && decide (1 ≤ q) &&
            decide (q ≤ I.1.N * (I.1.M - 1))) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
          exact ⟨hdom.1.2, hdom.2⟩
        · unfold injSucc at hS; dsimp only at hS
          rw [ite_eq_right_of_eq_false _ _ (eq_false hdom)] at hS
          cases hS
      refine ⟨hqb.1, hqb.2, le_rfl, le_rfl, ?_, fun _ => ?_⟩
      · rw [hsemS I q 1 hqb.2 (by omega)]; exact hS
      · rw [hsemP I h 2 hhb.2 le_rfl]; exact injSucc_iff_injPred.mp hS
  obtain ⟨s, rfl, hs⟩ := gridRel_iff.mp hw
  cases s with
  | genesis _ _ => cases (isGridSolution_genesis_iff.mp hs).2.1
  | emptyHole _ => cases (isGridSolution_emptyHole_iff.mp hs).2.1
  | interception _ y =>
    have h := isGridSolution_interception_iff.mp hs
    change _ ∧ _ ∧ 1 ≤ y ∧ y + 2 ≤ 2 ∧ _ at h; omega
  | invalidHole q =>
    rcases isGridSolution_invalidHole_iff.mp hs with ⟨_, _, h, hS, hlt⟩
    change (φ I).1.succ q 1 = some h at hS
    rw [hsuccEq] at hS
    have hk := injSucc_le_K I q 1 h hS
    change I.1.N * (I.1.M - 1) - 1 < h at hlt; omega
  | missingPigeon q =>
    rcases isGridSolution_missingPigeon_iff.mp hs with ⟨hq1, hqN, hS⟩
    change q ≤ I.1.N * (I.1.M - 1) at hqN
    rw [hsuccEq] at hS
    have hrt := decodeSolBits_roundtrip (N := I.1.N * (I.1.M - 1)) (M := 2)
      hqN (Nat.zero_le _) (Nat.zero_le _) (b₀ := false) (b₁ := false) (b₂ := false)
    dsimp only at hrt
    have hdec := pigeonIdx_decPigeon hNpos hM2 hq1 hqN; dsimp only at hdec
    set x := (q - 1) % I.1.N + 1; set y := (q - 1) / I.1.N + 1
    unfold injBack; dsimp only
    simp only [encodeGridSolution_missingPigeon]
    change GridRel I.1 (if decide ((decodeSolX1 (I.1.N * (I.1.M - 1))
        (encodeSolBits (I.1.N * (I.1.M - 1)) 2 false false false q 0 0) - 1) / I.1.N + 1 =
          I.1.M - 1) && _ then _ else _)
    rw [hrt.2.1]
    unfold injSucc at hS; dsimp only at hS
    have hdomS : (decide ((1 : ℕ) = 1) && decide (1 ≤ q) &&
        decide (q ≤ I.1.N * (I.1.M - 1))) = true := by
      rw [decide_eq_true hq1, decide_eq_true hqN]; decide
    rw [ite_eq_left_of_eq_true _ _ (eq_true hdomS)] at hS
    cases hEv : I.1.succ x y with
    | some x' =>
      rw [hEv, Option.elim_some] at hS
      split_ifs at hS with hyM hxB
      simp only [decide_eq_true_eq] at hyM hxB
      have hyM' : y = I.1.M - 1 := hyM
      have hcond : (decide (y = I.1.M - 1) && (I.1.succ x (I.1.M - 1)).isSome) = true := by
        rw [show I.1.M - 1 = y from hyM'.symm, hEv]; simp [hyM']
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      exact gridRel_iff.mpr ⟨.invalidHole x, encodeGridSolution_invalidHole _ _ _,
        isGridSolution_invalidHole_iff.mpr ⟨hdec.1, hdec.2.1, x', hyM' ▸ hEv, by omega⟩⟩
    | none =>
      rw [hEv, Option.elim_none] at hS
      have hcond1 : ¬ ((decide (y = I.1.M - 1) && (I.1.succ x (I.1.M - 1)).isSome) = true) := by
        intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [← hc.1, hEv] at hc; cases hc.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond1)]
      by_cases hy1 : y = 1
      · have hy1t : decide (y = 1) = true := by simp [hy1]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy1t)]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy1t)] at hS
        have hxA : x ≤ I.1.A := by
          by_contra hgt
          have hAgt : decide (I.1.A < x) = true := by simp only [decide_eq_true_eq]; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hAgt)] at hS; cases hS
        exact gridRel_iff.mpr ⟨.missingPigeon x, encodeGridSolution_missingPigeon _ _ _,
          isGridSolution_missingPigeon_iff.mpr ⟨hdec.1, hxA, hy1 ▸ hEv⟩⟩
      · have hy1f : ¬ (decide (y = 1) = true) := by simp [hy1]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hy1f)]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hy1f)] at hS
        cases hPv : I.1.pred x y with
        | none =>
          rw [hPv] at hS
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hS
        | some u =>
          dsimp only [x, y] at hPv
          simp only [Option.getD_some]
          have hpb := predBar_eq_some_bounds hPv
          have hSucc : I.1.succ u (y - 1) = some x :=
            (grid_succ_iff_pred hr).mpr (by rwa [show y - 1 + 1 = y by omega])
          exact gridRel_iff.mpr ⟨.interception u (y - 1), encodeGridSolution_interception _ _ _ _,
            isGridSolution_interception_iff.mpr
              ⟨hpb.2.2.2.2.2.1, hpb.2.2.2.2.2.2, by omega, by omega,
                x, hSucc, by rwa [show y - 1 + 1 = y by omega]⟩⟩

/-! ### Part 3: Section 6 completeness and hardness corollaries -/

/-- Section 6: `Path-INJ-PHP_f` is `PPADS`-complete whenever `INJ-PHP` is `PPADS`-complete
and `f` is polynomial-time computable with `t < f t`. -/
theorem pathInjPHP_searchComplete_of_injPHP {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t)
    (hInj : SearchComplete @PPADS encInjPHP InjPHP) :
    SearchComplete @PPADS (encPathInjPHP f) (PathInjPHP f) :=
  ⟨SearchReducible.mem_PPADS (pathInjPHP_searchReducible_injPHP f)
      (PathInjPHP_mem_FNP f) hInj.1,
    hInj.2.trans (lemma_6_injPHP hf hgt)⟩

/-- Section 6: `Path-BIJ-PHP_f` is `PPAD`-hard whenever `BIJ-PHP` is `PPAD`-hard
and `f` is polynomial-time computable with `t < f t`. -/
theorem pathBijPHP_searchHard_of_bijPHP {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encNat encNat) (hgt : ∀ t, t < f t)
    (hBij : SearchHard @PPAD encBijPHP BijPHP) :
    SearchHard @PPAD (encPathBijPHP f) (PathBijPHP f) :=
  hBij.trans (lemma_6_bijPHP hf hgt)

end Papers.lipics_ccc_2022_33
