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
# Source-Transfer and `EoPL` Transition Functions for `SoPL ⋏ BijPHP ≤ EoPL`

This module provides the auxiliary constructions used in the collapse of `SoPL ⋏ BijPHP` into
`EoPL` (Göös, Hollender, Jain, Maystre, Pires, Robere, and Tao, CCC 2022,
DOI `10.4230/LIPIcs.CCC.2022.33`):

* The sanitized `BijPHP` successor map `succJ`.
* The source-transfer transition maps `succTr` and `predTr` relocating interior sources of a `SoPL`
  instance to the first column.
* The combined `EoPL` successor and predecessor transition maps `eoplSucc` and `eoplPred`, together
  with their consistency and polynomial-time computability proofs.
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Small PolyTime & Grid combinators -/

private theorem grid_succ_iff_pred {I : GridInstance} (hr : I.r = true) {x x' y : ℕ} :
    I.succ x y = some x' ↔ I.pred x' (y + 1) = some x := by
  change succBar I.N I.M I.r I.S I.P x y = some x' ↔ predBar I.N I.M I.r I.S I.P x' (y + 1) = some x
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

/-- Strict natural-number comparison of two polynomial-time functions is polynomial-time. -/
theorem polyTime_lt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a < g a)) enc encBool := by polytime

/-- Equality comparison of two polynomial-time natural-number functions is polynomial-time. -/
theorem polyTime_eq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) enc encBool := by polytime

/-- Boolean conjunction of two polynomial-time predicates is polynomial-time. -/
theorem polyTime_and {α : Type} {enc : α ↪ List Bool} {c₁ c₂ : α → Bool}
    (h₁ : ComputableInPolyTime c₁ enc encBool) (h₂ : ComputableInPolyTime c₂ enc encBool) :
    ComputableInPolyTime (fun a => c₁ a && c₂ a) enc encBool :=
  bool_and.comp (h₁.prod h₂)

/-- Prepending a constant bit to a polynomial-time bitstring function is polynomial-time. -/
theorem polyTime_consBits {α : Type} {enc : α ↪ List Bool} (b : Bool)
    {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => b :: f a) enc encBits := by polytime

private theorem polyTime_optionElim {α : Type} {enc : α ↪ List Bool}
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

/-! ### Step 1: Sanitized `BijPHP` successor map -/

/-- Sanitized successor map of a `BijPHP` instance, restricting image holes to `[1, J.B]`. -/
def succJ (J : GridInstance) (i : ℕ) : Option ℕ :=
  (J.succ i 1).elim none fun j => if decide (j ≤ J.B) then some j else none

private theorem succJ_eq_some_iff {J : GridInstance} {i j : ℕ} :
    succJ J i = some j ↔ J.succ i 1 = some j ∧ j ≤ J.B := by
  unfold succJ
  cases h : J.succ i 1 with
  | none => simp
  | some v =>
    simp only [Option.elim_some]
    by_cases hv : v ≤ J.B
    · simp only [hv, decide_true, ↓reduceIte, Option.some.injEq]
      exact ⟨fun heq => ⟨heq, heq ▸ hv⟩, fun hp => hp.1⟩
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
        not_and]
      intro hveq; cases hveq; exact hv

private theorem succJ_eq_some_bounds {J : GridInstance} (hJ : J.IsBijPHP) {i j : ℕ}
    (h : succJ J i = some j) : 1 ≤ i ∧ i ≤ J.B + 1 ∧ 1 ≤ j ∧ j ≤ J.B := by
  obtain ⟨hS, hjB⟩ := succJ_eq_some_iff.mp h
  have hb := succBar_eq_some_bounds hS
  have hN : J.N = J.B + 1 := hJ.2.2.2.2.1.trans hJ.2.2.2.2.2
  exact ⟨hb.1, hN ▸ hb.2.1, hb.2.2.2.2.1, hjB⟩

private theorem succJ_eq_some_iff_pred {J : GridInstance} (hJ : J.IsBijPHP) {i j : ℕ}
    (hjB : j ≤ J.B) : succJ J i = some j ↔ J.pred j 2 = some i := by
  rw [succJ_eq_some_iff, grid_succ_iff_pred hJ.2.1]
  exact ⟨fun h => h.1, fun h => ⟨h, hjB⟩⟩

/-- Any pigeon `p ∈ [1, J.B + 1]` with `succJ J p = none` yields a valid `BijPHP` solution. -/
theorem badPigeon_gridRel {J : GridInstance} (hJ : J.IsBijPHP) {p : ℕ}
    (hp1 : 1 ≤ p) (hpA : p ≤ J.B + 1) (hnone : succJ J p = none) :
    GridRel J
      (if (J.succ p 1).isSome then encodeSolBits J.N J.M false false true p 0 0
      else encodeSolBits J.N J.M false false false p 0 0) := by
  have hM : J.M = 2 := hJ.2.2.2.1
  have hA : J.A = J.B + 1 := hJ.2.2.2.2.2
  have hN : J.N = J.B + 1 := hJ.2.2.2.2.1.trans hA
  cases hS : J.succ p 1 with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact gridRel_iff.mpr ⟨.missingPigeon p, encodeGridSolution_missingPigeon _ _ _,
      isGridSolution_missingPigeon_iff.mpr ⟨hp1, hA ▸ hpA, hS⟩⟩
  | some j =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hgt : J.B < j := by
      by_contra hle; have hsome := succJ_eq_some_iff.mpr ⟨hS, by omega⟩
      rw [hnone] at hsome; cases hsome
    refine gridRel_iff.mpr ⟨.invalidHole p, encodeGridSolution_invalidHole _ _ _,
      isGridSolution_invalidHole_iff.mpr ⟨hp1, hN ▸ hpA, j, ?_, hgt⟩⟩
    rw [hM]; exact hS

private theorem computableInPolyTime_succJ {α : Type} {enc : α ↪ List Bool}
    {J : α → GridInstance} {i : α → ℕ}
    (hJ : ComputableInPolyTime J enc encGridInstance)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => succJ (J a) (i a)) enc (encOption encNat) := by
  have hsucc := computableInPolyTime_succBar
    (encGridInstance_N_polyTime hJ) (encGridInstance_M_polyTime hJ)
    (encGridInstance_r_polyTime hJ) (encGridInstance_S_polyTime hJ)
    (encGridInstance_P_polyTime hJ) hi (const 1)
  have hB := (encGridInstance_B_polyTime hJ).comp (fst enc encNat)
  exact polyTime_optionElim hsucc polyTime_none
    (ComputableInPolyTime.ite (polyTime_le (snd enc encNat) hB)
      (polyTime_some (snd enc encNat)) polyTime_none)

/-! ### Step 2: Source transfer of `SoPL` to column 1 -/

/-- Height of the source-transferred `SoPL` grid: original rows plus one lane per grid cell. -/
def Ntr (I : GridInstance) : ℕ := I.N + I.N * I.M

private def lane (N x₀ y₀ : ℕ) : ℕ := N + x₀ + (y₀ - 1) * N

private theorem lane_bounds {N M x₀ y₀ : ℕ} (hx1 : 1 ≤ x₀) (hxN : x₀ ≤ N)
    (hy2 : 2 ≤ y₀) (hyM : y₀ + 1 ≤ M) :
    N < lane N x₀ y₀ ∧ lane N x₀ y₀ ≤ N + N * M := by
  unfold lane
  refine ⟨by omega, ?_⟩
  have h1 : (y₀ - 1) * N ≤ (M - 2) * N := Nat.mul_le_mul_right N (by omega)
  have h2 : N + N + (M - 2) * N = N * M := by
    have : 2 + (M - 2) = M := by omega
    calc N + N + (M - 2) * N = (2 + (M - 2)) * N := by ring
      _ = M * N := by rw [this]
      _ = N * M := Nat.mul_comm M N
  omega

private theorem lane_decode {N x₀ y₀ : ℕ} (hx1 : 1 ≤ x₀) (hxN : x₀ ≤ N) (hy1 : 1 ≤ y₀) :
    (lane N x₀ y₀ - N - 1) % N + 1 = x₀ ∧ (lane N x₀ y₀ - N - 1) / N + 1 = y₀ := by
  have hsub : lane N x₀ y₀ - N - 1 = (x₀ - 1) + (y₀ - 1) * N := by unfold lane; omega
  have hlt : x₀ - 1 < N := by omega
  have hNpos : 0 < N := by omega
  rw [hsub]
  exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]; omega,
    by rw [Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt hlt]; omega⟩

private theorem decode_lane {N x : ℕ} (hx : N < x) :
    lane N ((x - N - 1) % N + 1) ((x - N - 1) / N + 1) = x := by
  unfold lane; simp only [Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (x - N - 1) N
  have hmul : (x - N - 1) / N * N = N * ((x - N - 1) / N) := Nat.mul_comm _ _
  omega

private def isTransferredSource (I : GridInstance) (x₀ y₀ : ℕ) : Bool :=
  decide (1 ≤ x₀) && decide (x₀ ≤ I.N) && decide (2 ≤ y₀) && decide (y₀ + 1 ≤ I.M) &&
    (I.succ x₀ y₀).isSome && !(I.pred x₀ y₀).isSome

private theorem isTransferredSource_eq_true_iff {I : GridInstance} {x₀ y₀ : ℕ} :
    isTransferredSource I x₀ y₀ = true ↔
      1 ≤ x₀ ∧ x₀ ≤ I.N ∧ 2 ≤ y₀ ∧ y₀ + 1 ≤ I.M ∧
        (I.succ x₀ y₀).isSome ∧ I.pred x₀ y₀ = none := by
  unfold isTransferredSource
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
  tauto

/-- Successor map on the source-transferred `SoPL` grid of height `Ntr I`. -/
def succTr (I : GridInstance) (x y : ℕ) : Option ℕ :=
  if decide (1 ≤ x) && decide (x ≤ I.N) then
    I.succ x y
  else if decide (I.N < x) && decide (x ≤ Ntr I) && decide (1 ≤ y) && decide (y + 1 ≤ I.M) then
    if isTransferredSource I ((x - I.N - 1) % I.N + 1) ((x - I.N - 1) / I.N + 1) then
      if decide (y + 1 < (x - I.N - 1) / I.N + 1) then some x
      else if decide (y + 1 = (x - I.N - 1) / I.N + 1) then some ((x - I.N - 1) % I.N + 1)
      else none
    else none
  else none

/-- Predecessor map on the source-transferred `SoPL` grid of height `Ntr I`. -/
def predTr (I : GridInstance) (x y : ℕ) : Option ℕ :=
  if decide (1 ≤ x) && decide (x ≤ I.N) then
    (I.pred x y).elim
      (if isTransferredSource I x y then some (lane I.N x y) else none) some
  else if decide (I.N < x) && decide (x ≤ Ntr I) && decide (2 ≤ y) && decide (y ≤ I.M) then
    if isTransferredSource I ((x - I.N - 1) % I.N + 1) ((x - I.N - 1) / I.N + 1) &&
        decide (y < (x - I.N - 1) / I.N + 1) then
      some x
    else none
  else none

/-- On original rows `1 ≤ x ≤ I.N`, `succTr` coincides with `I.succ`. -/
theorem succTr_le_N {I : GridInstance} {x y : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ I.N) :
    succTr I x y = I.succ x y := by
  unfold succTr; exact ite_eq_left_of_eq_true _ _ (eq_true (by simp [hx1, hxN]))

private theorem succTr_gt_N {I : GridInstance} {x y : ℕ} (hx : I.N < x) (hxT : x ≤ Ntr I)
    (hy1 : 1 ≤ y) (hyM : y + 1 ≤ I.M) :
    succTr I x y =
      if isTransferredSource I ((x - I.N - 1) % I.N + 1) ((x - I.N - 1) / I.N + 1) then
        if decide (y + 1 < (x - I.N - 1) / I.N + 1) then some x
        else if decide (y + 1 = (x - I.N - 1) / I.N + 1) then some ((x - I.N - 1) % I.N + 1)
        else none
      else none := by
  unfold succTr
  have h1 : ¬ ((decide (1 ≤ x) && decide (x ≤ I.N)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have h2 : (decide (I.N < x) && decide (x ≤ Ntr I) &&
      decide (1 ≤ y) && decide (y + 1 ≤ I.M)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hx, hxT⟩, hy1⟩, hyM⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]

private theorem predTr_le_N {I : GridInstance} {x y : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ I.N) :
    predTr I x y =
      (I.pred x y).elim
        (if isTransferredSource I x y then some (lane I.N x y) else none) some := by
  unfold predTr; exact ite_eq_left_of_eq_true _ _ (eq_true (by simp [hx1, hxN]))

private theorem predTr_gt_N {I : GridInstance} {x y : ℕ} (hx : I.N < x) (hxT : x ≤ Ntr I)
    (hy2 : 2 ≤ y) (hyM : y ≤ I.M) :
    predTr I x y =
      if isTransferredSource I ((x - I.N - 1) % I.N + 1) ((x - I.N - 1) / I.N + 1) &&
          decide (y < (x - I.N - 1) / I.N + 1) then
        some x
      else none := by
  unfold predTr
  have h1 : ¬ ((decide (1 ≤ x) && decide (x ≤ I.N)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have h2 : (decide (I.N < x) && decide (x ≤ Ntr I) &&
      decide (2 ≤ y) && decide (y ≤ I.M)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hx, hxT⟩, hy2⟩, hyM⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]

/-- Domain and range bounds for `succTr`. -/
theorem succTr_eq_some_bounds {I : GridInstance} {x y x' : ℕ}
    (h : succTr I x y = some x') :
    1 ≤ x ∧ x ≤ Ntr I ∧ 1 ≤ y ∧ y + 1 ≤ I.M ∧ 1 ≤ x' ∧ x' ≤ Ntr I := by
  unfold succTr at h
  split_ifs at h with hx hd hts hlt heq
  · have hb := succBar_eq_some_bounds h; unfold Ntr
    exact ⟨hb.1, by omega, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; cases h
    exact ⟨by omega, hd.1.1.2, hd.1.2, hd.2, by omega, hd.1.1.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    have hts' := isTransferredSource_eq_true_iff.mp hts; cases h; unfold Ntr
    exact ⟨by omega, hd.1.1.2, hd.1.2, hd.2, hts'.1, by omega⟩

/-- Domain and range bounds for `predTr`. -/
theorem predTr_eq_some_bounds {I : GridInstance} {x y x' : ℕ}
    (h : predTr I x y = some x') :
    1 ≤ x ∧ x ≤ Ntr I ∧ 2 ≤ y ∧ y ≤ I.M ∧ 1 ≤ x' ∧ x' ≤ Ntr I := by
  by_cases hx : 1 ≤ x ∧ x ≤ I.N
  · rw [predTr_le_N hx.1 hx.2] at h
    cases hP : I.pred x y with
    | some v =>
      simp only [hP, Option.elim_some, Option.some.injEq] at h; subst h
      have hb := predBar_eq_some_bounds hP; unfold Ntr
      exact ⟨hb.2.1, by omega, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, by omega⟩
    | none =>
      simp only [hP, Option.elim_none] at h
      split_ifs at h with hts; cases h
      have hts' := isTransferredSource_eq_true_iff.mp hts
      have hlb := lane_bounds hts'.1 hts'.2.1 hts'.2.2.1 hts'.2.2.2.1; unfold Ntr
      exact ⟨hts'.1, by omega, hts'.2.2.1, by omega, by omega, hlb.2⟩
  · have hnx : ¬ ((decide (1 ≤ x) && decide (x ≤ I.N)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hx
    unfold predTr at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hnx)] at h
    split_ifs at h with hd hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; cases h
    exact ⟨by omega, hd.1.1.2, hd.1.2, hd.2, by omega, hd.1.1.2⟩

/-- Consistency between `succTr` and `predTr` when the underlying grid has `r = true`. -/
theorem succTr_eq_some_iff_predTr_eq_some {I : GridInstance} (hr : I.r = true)
    {x x' y : ℕ} :
    succTr I x y = some x' ↔ predTr I x' (y + 1) = some x := by
  constructor
  · intro h; unfold succTr at h
    split_ifs at h with hx hd hts hlt heq
    · have hP := (grid_succ_iff_pred hr).mp h
      have hbx' := succBar_eq_some_bounds h
      rw [predTr_le_N hbx'.2.2.2.2.1 hbx'.2.2.2.2.2, hP]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [decide_eq_true_eq] at hlt; cases h
      rw [predTr_gt_N hd.1.1.1 hd.1.1.2 (by omega) hd.2]
      exact ite_eq_left_of_eq_true _ _ (eq_true (by simp [hts, hlt]))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [decide_eq_true_eq] at heq
      have hts' := isTransferredSource_eq_true_iff.mp hts; cases h
      rw [predTr_le_N hts'.1 hts'.2.1, heq, hts'.2.2.2.2.2, Option.elim_none,
        ite_eq_left_of_eq_true _ _ (eq_true hts), decode_lane hd.1.1.1]
  · intro h
    by_cases hx' : 1 ≤ x' ∧ x' ≤ I.N
    · rw [predTr_le_N hx'.1 hx'.2] at h
      cases hP : I.pred x' (y + 1) with
      | some v =>
        simp only [hP, Option.elim_some, Option.some.injEq] at h; subst h
        have hS := (grid_succ_iff_pred hr).mpr hP
        have hbv := succBar_eq_some_bounds hS
        rw [succTr_le_N hbv.1 hbv.2.1]; exact hS
      | none =>
        simp only [hP, Option.elim_none] at h
        split_ifs at h with hts; cases h
        have hts' := isTransferredSource_eq_true_iff.mp hts
        have hlb := lane_bounds hts'.1 hts'.2.1 hts'.2.2.1 hts'.2.2.2.1
        have hdec := lane_decode hts'.1 hts'.2.1 (by omega : 1 ≤ y + 1)
        rw [succTr_gt_N hlb.1 hlb.2 (by omega) (by omega), hdec.1, hdec.2,
          ite_eq_left_of_eq_true _ _ (eq_true hts),
          ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
          ite_eq_left_of_eq_true _ _ (eq_true (by simp))]
    · have hnx' : ¬ ((decide (1 ≤ x') && decide (x' ≤ I.N)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hx'
      unfold predTr at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hnx')] at h
      split_ifs at h with hd hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd hcond; cases h
      rw [succTr_gt_N hd.1.1.1 hd.1.1.2 (by omega) hd.2,
        ite_eq_left_of_eq_true _ _ (eq_true hcond.1),
        ite_eq_left_of_eq_true _ _ (eq_true (by simp [hcond.2]))]

/-- Every vertex in columns `y ≥ 2` with an outgoing `succTr` edge also has an incoming `predTr`
edge. -/
theorem predTr_isSome_of_succTr_isSome {I : GridInstance} {x y : ℕ}
    (hy2 : 2 ≤ y) (hs : (succTr I x y).isSome) : (predTr I x y).isSome := by
  cases hS : succTr I x y with
  | none => simp [hS] at hs
  | some x' =>
    have hb := succTr_eq_some_bounds hS
    unfold succTr at hS
    split_ifs at hS with hx hd hts hlt heq
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      rw [predTr_le_N hx.1 hx.2]
      cases hP : I.pred x y with
      | some _ => rfl
      | none =>
        simp only [Option.elim_none]
        have hts' : isTransferredSource I x y = true :=
          isTransferredSource_eq_true_iff.mpr ⟨hx.1, hx.2, hy2, hb.2.2.2.1, by simp [hS], hP⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hts')]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [decide_eq_true_eq] at hlt
      have hc : (isTransferredSource I ((x - I.N - 1) % I.N + 1) ((x - I.N - 1) / I.N + 1) &&
          decide (y < (x - I.N - 1) / I.N + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hts, by omega⟩
      rw [predTr_gt_N hd.1.1.1 hd.1.1.2 hy2 (by omega), ite_eq_left_of_eq_true _ _ (eq_true hc)]
      rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [decide_eq_true_eq] at heq
      have hc : (isTransferredSource I ((x - I.N - 1) % I.N + 1) ((x - I.N - 1) / I.N + 1) &&
          decide (y < (x - I.N - 1) / I.N + 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hts, by omega⟩
      rw [predTr_gt_N hd.1.1.1 hd.1.1.2 hy2 (by omega), ite_eq_left_of_eq_true _ _ (eq_true hc)]
      rfl

/-- Every sink of the source-transferred grid lies on an original row and corresponds to a sink of
the original `SoPL` instance `I`. -/
theorem sink_of_predTr_some_succTr_none {I : GridInstance} (hr : I.r = true)
    {x y xp : ℕ} (hP : predTr I x y = some xp) (hS : succTr I x y = none) :
    1 ≤ x ∧ x ≤ I.N ∧ 1 ≤ xp ∧ xp ≤ I.N ∧ 2 ≤ y ∧ y ≤ I.M ∧
      I.pred x y = some xp ∧ I.succ xp (y - 1) = some x ∧ I.succ x y = none := by
  have hb := predTr_eq_some_bounds hP
  by_cases hx : 1 ≤ x ∧ x ≤ I.N
  · rw [predTr_le_N hx.1 hx.2] at hP
    have hSI : I.succ x y = none := by rw [← succTr_le_N hx.1 hx.2]; exact hS
    cases hPI : I.pred x y with
    | none =>
      simp only [hPI, Option.elim_none] at hP
      split_ifs at hP with hts
      have hts' := isTransferredSource_eq_true_iff.mp hts
      rw [hSI] at hts'; simp at hts'
    | some v =>
      simp only [hPI, Option.elim_some, Option.some.injEq] at hP; subst hP
      have hbv := predBar_eq_some_bounds hPI
      have hPI' : I.pred x ((y - 1) + 1) = some v := by
        rw [show y - 1 + 1 = y by omega]; exact hPI
      exact ⟨hx.1, hx.2, hbv.2.2.2.2.2.1, hbv.2.2.2.2.2.2, hb.2.2.1, hb.2.2.2.1,
        rfl, (grid_succ_iff_pred hr).mpr hPI', hSI⟩
  · have hnx : ¬ ((decide (1 ≤ x) && decide (x ≤ I.N)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hx
    unfold predTr at hP; rw [ite_eq_right_of_eq_false _ _ (eq_false hnx)] at hP
    split_ifs at hP with hd hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd hcond
    have hts' := isTransferredSource_eq_true_iff.mp hcond.1
    rw [succTr_gt_N hd.1.1.1 hd.1.1.2 (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true hcond.1)] at hS
    by_cases hlt : y + 1 < (x - I.N - 1) / I.N + 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hlt]))] at hS; cases hS
    · have heq : y + 1 = (x - I.N - 1) / I.N + 1 := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlt])),
        ite_eq_left_of_eq_true _ _ (eq_true (by simp [heq]))] at hS
      cases hS

/-- Any `succTr` edge from column `I.M - 1` originates in an original row `1 ≤ x ≤ I.N`. -/
theorem succTr_last_col {I : GridInstance} {x x' : ℕ}
    (h : succTr I x (I.M - 1) = some x') :
    1 ≤ x ∧ x ≤ I.N ∧ I.succ x (I.M - 1) = some x' := by
  unfold succTr at h
  split_ifs at h with hx hd hts hlt heq
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hx; exact ⟨hx.1, hx.2, h⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    simp only [decide_eq_true_eq] at hlt
    have hts' := isTransferredSource_eq_true_iff.mp hts; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    simp only [decide_eq_true_eq] at heq
    have hts' := isTransferredSource_eq_true_iff.mp hts; omega

/-- No vertex in the final column `I.M` has an outgoing `succTr` edge. -/
theorem succTr_M_none {I : GridInstance} {x : ℕ} : succTr I x I.M = none := by
  cases h : succTr I x I.M with
  | none => rfl
  | some v => have hb := succTr_eq_some_bounds h; omega

/-- Computing the source-transferred height `Ntr` is polynomial-time. -/
theorem computableInPolyTime_Ntr {α : Type} {enc : α ↪ List Bool}
    {I : α → GridInstance} (hI : ComputableInPolyTime I enc encGridInstance) :
    ComputableInPolyTime (fun a => Ntr (I a)) enc encNat := by
  have _hN := encGridInstance_N_polyTime hI; have _hM := encGridInstance_M_polyTime hI
  unfold Ntr; polytime

private theorem computableInPolyTime_isTransferredSource {α : Type} {enc : α ↪ List Bool}
    {I : α → GridInstance} {x₀ y₀ : α → ℕ}
    (hI : ComputableInPolyTime I enc encGridInstance)
    (hx : ComputableInPolyTime x₀ enc encNat) (hy : ComputableInPolyTime y₀ enc encNat) :
    ComputableInPolyTime (fun a => isTransferredSource (I a) (x₀ a) (y₀ a)) enc encBool := by
  have hN := encGridInstance_N_polyTime hI; have hM := encGridInstance_M_polyTime hI
  have hsucc := computableInPolyTime_succBar hN hM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx hy
  have hpred := computableInPolyTime_predBar hN hM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx hy
  exact polyTime_and (polyTime_and (polyTime_and (polyTime_and
    (polyTime_and (polyTime_le (const 1) hx) (polyTime_le hx hN))
    (polyTime_le (const 2) hy)) (polyTime_le (binary_add' hy (const 1)) hM))
    (optionIsSome hsucc)) (bool_not.comp (optionIsSome hpred))

private theorem computableInPolyTime_succTr {α : Type} {enc : α ↪ List Bool}
    {I : α → GridInstance} {x y : α → ℕ}
    (hI : ComputableInPolyTime I enc encGridInstance)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => succTr (I a) (x a) (y a)) enc (encOption encNat) := by
  have hN := encGridInstance_N_polyTime hI; have hM := encGridInstance_M_polyTime hI
  have hsucc := computableInPolyTime_succBar hN hM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx hy
  have ht := binary_sub' (binary_sub' hx hN) (const 1)
  have hx₀ := binary_add' (binary_mod' ht hN) (const 1)
  have hy₀ := binary_add' (binary_div' ht hN) (const 1)
  have hy1 := binary_add' hy (const 1)
  have hc1 := polyTime_and (polyTime_le (const 1) hx) (polyTime_le hx hN)
  have hc2 := polyTime_and (polyTime_and (polyTime_and (polyTime_lt hN hx)
    (polyTime_le hx (computableInPolyTime_Ntr hI))) (polyTime_le (const 1) hy))
    (polyTime_le hy1 hM)
  have hinner := ComputableInPolyTime.ite (polyTime_lt hy1 hy₀) (polyTime_some hx)
    (ComputableInPolyTime.ite (polyTime_eq hy1 hy₀) (polyTime_some hx₀) polyTime_none)
  exact ComputableInPolyTime.ite hc1 hsucc
    (ComputableInPolyTime.ite hc2
      (ComputableInPolyTime.ite (computableInPolyTime_isTransferredSource hI hx₀ hy₀)
        hinner polyTime_none) polyTime_none)

private theorem computableInPolyTime_predTr {α : Type} {enc : α ↪ List Bool}
    {I : α → GridInstance} {x y : α → ℕ}
    (hI : ComputableInPolyTime I enc encGridInstance)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => predTr (I a) (x a) (y a)) enc (encOption encNat) := by
  have hN := encGridInstance_N_polyTime hI; have hM := encGridInstance_M_polyTime hI
  have hpred := computableInPolyTime_predBar hN hM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx hy
  have hlane : ComputableInPolyTime (fun a => lane (I a).N (x a) (y a)) enc encNat := by
    unfold lane; polytime
  have hbranch1 := polyTime_optionElim hpred
    (ComputableInPolyTime.ite (computableInPolyTime_isTransferredSource hI hx hy)
      (polyTime_some hlane) polyTime_none) (polyTime_some (snd enc encNat))
  have ht := binary_sub' (binary_sub' hx hN) (const 1)
  have hx₀ := binary_add' (binary_mod' ht hN) (const 1)
  have hy₀ := binary_add' (binary_div' ht hN) (const 1)
  have hc1 := polyTime_and (polyTime_le (const 1) hx) (polyTime_le hx hN)
  have hc2 := polyTime_and (polyTime_and (polyTime_and (polyTime_lt hN hx)
    (polyTime_le hx (computableInPolyTime_Ntr hI))) (polyTime_le (const 2) hy))
    (polyTime_le hy hM)
  have hts2 := polyTime_and (computableInPolyTime_isTransferredSource hI hx₀ hy₀)
    (polyTime_lt hy hy₀)
  exact ComputableInPolyTime.ite hc1 hbranch1
    (ComputableInPolyTime.ite hc2
      (ComputableInPolyTime.ite hts2 (polyTime_some hx) polyTime_none) polyTime_none)

/-! ### Step 3: The `EoPL` instance construction on `[K * N_tr + 1] × [2 * M]` -/

/-- Height of the combined `EoPL` grid: `J.B` blocks of height `Ntr I` plus row `1`. -/
def Nhat (I J : GridInstance) : ℕ := J.B * Ntr I + 1

/-- Definitional equation for the combined `EoPL` grid height `Nhat I J`. -/
theorem Nhat_eq (I J : GridInstance) : Nhat I J = J.B * Ntr I + 1 := by unfold Nhat; rfl

/-- The combined `EoPL` grid height `Nhat I J` is at least `1`. -/
theorem nhat_pos {I J : GridInstance} : 1 ≤ Nhat I J := by
  unfold Nhat; omega

/-- Row encoding mapping block index `i` and local row `x` into `[2, K * ntr + 1]`. -/
def rowEnc (ntr i x : ℕ) : ℕ := 1 + x + (i - 1) * ntr

/-- The source-transferred height `Ntr I.1` of a `SoPL` instance is at least `1`. -/
theorem ntr_pos {I : SoPLInstance} : 1 ≤ Ntr I.1 := by
  have := I.2.1.1; have := I.2.1.2.1; unfold Ntr; omega

/-- Range bounds for `rowEnc ntr i x`. -/
theorem rowEnc_bounds {K ntr i x : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K)
    (hx1 : 1 ≤ x) (hxN : x ≤ ntr) :
    2 ≤ rowEnc ntr i x ∧ rowEnc ntr i x ≤ K * ntr + 1 := by
  unfold rowEnc; refine ⟨by omega, ?_⟩
  have h1 : (i - 1) * ntr ≤ (K - 1) * ntr := Nat.mul_le_mul_right ntr (by omega)
  have h2 : ntr + (K - 1) * ntr = K * ntr := by
    have : 1 + (K - 1) = K := by omega
    calc ntr + (K - 1) * ntr = (1 + (K - 1)) * ntr := by ring
      _ = K * ntr := by rw [this]
  omega

/-- Decoding the block index and local row from `rowEnc ntr i x`. -/
theorem rowEnc_decode {ntr i x : ℕ} (hi1 : 1 ≤ i) (hx1 : 1 ≤ x) (hxN : x ≤ ntr) :
    (rowEnc ntr i x - 2) / ntr + 1 = i ∧ (rowEnc ntr i x - 2) % ntr + 1 = x := by
  have hsub : rowEnc ntr i x - 2 = (x - 1) + (i - 1) * ntr := by unfold rowEnc; omega
  have hlt : x - 1 < ntr := by omega
  have hpos : 0 < ntr := by omega
  rw [hsub]
  exact ⟨by rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt]; omega,
    by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]; omega⟩

private theorem decode_rowEnc {ntr r : ℕ} (hr : 2 ≤ r) :
    rowEnc ntr ((r - 2) / ntr + 1) ((r - 2) % ntr + 1) = r := by
  unfold rowEnc; simp only [Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (r - 2) ntr
  have hmul : (r - 2) / ntr * ntr = ntr * ((r - 2) / ntr) := Nat.mul_comm _ _
  omega

private theorem decode_rowEnc_one {ntr r : ℕ} (hr : 2 ≤ r) (hx1 : (r - 2) % ntr + 1 = 1) :
    rowEnc ntr ((r - 2) / ntr + 1) 1 = r := by
  calc rowEnc ntr ((r - 2) / ntr + 1) 1
      = rowEnc ntr ((r - 2) / ntr + 1) ((r - 2) % ntr + 1) := by rw [hx1]
    _ = r := decode_rowEnc hr

/-- Bounds on the decoded block index and local row of `r ∈ [2, K * ntr + 1]`. -/
theorem eopl_decode_row_bounds {K ntr r : ℕ} (hntr : 1 ≤ ntr) (hr2 : 2 ≤ r)
    (hrN : r ≤ K * ntr + 1) :
    1 ≤ (r - 2) / ntr + 1 ∧ (r - 2) / ntr + 1 ≤ K ∧
      1 ≤ (r - 2) % ntr + 1 ∧ (r - 2) % ntr + 1 ≤ ntr := by
  have hdiv : (r - 2) / ntr < K :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < ntr)).mpr (by omega)
  have hmod : (r - 2) % ntr < ntr := Nat.mod_lt _ (by omega)
  exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt hdiv,
    Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt hmod⟩

/-- Successor transition map of the combined `EoPL` instance constructed from `SoPL` and
`BijPHP`. -/
def eoplSucc (p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ) : Option ℕ :=
  if decide (1 ≤ p.2.1) && decide (p.2.1 ≤ Nhat p.1.1.1 p.1.2.1) &&
      decide (1 ≤ p.2.2) && decide (p.2.2 + 1 ≤ 2 * p.1.1.1.M) then
    if decide (p.2.1 = 1) then
      if decide (p.2.2 < p.1.1.1.M) then some 1
      else if decide (p.2.2 = p.1.1.1.M) then
        (succJ p.1.2.1 (p.1.2.1.B + 1)).elim none fun j => some (rowEnc (Ntr p.1.1.1) j 1)
      else none
    else
      if decide (p.2.2 < p.1.1.1.M) then
        (predTr p.1.1.1 ((p.2.1 - 2) % Ntr p.1.1.1 + 1) (p.1.1.1.M - p.2.2 + 1)).elim none
          fun x' => some (rowEnc (Ntr p.1.1.1) ((p.2.1 - 2) / Ntr p.1.1.1 + 1) x')
      else if decide (p.2.2 = p.1.1.1.M) then
        if decide ((p.2.1 - 2) % Ntr p.1.1.1 + 1 = 1) then
          (succJ p.1.2.1 ((p.2.1 - 2) / Ntr p.1.1.1 + 1)).elim none fun j =>
            some (rowEnc (Ntr p.1.1.1) j 1)
        else
          if (succTr p.1.1.1 ((p.2.1 - 2) % Ntr p.1.1.1 + 1) 1).isSome then some p.2.1 else none
      else
        (succTr p.1.1.1 ((p.2.1 - 2) % Ntr p.1.1.1 + 1) (p.2.2 - p.1.1.1.M)).elim none
          fun x' => some (rowEnc (Ntr p.1.1.1) ((p.2.1 - 2) / Ntr p.1.1.1 + 1) x')
  else none

/-- Predecessor transition map of the combined `EoPL` instance constructed from `SoPL` and
`BijPHP`. -/
def eoplPred (p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ) : Option ℕ :=
  if decide (1 ≤ p.2.1) && decide (p.2.1 ≤ Nhat p.1.1.1 p.1.2.1) &&
      decide (2 ≤ p.2.2) && decide (p.2.2 ≤ 2 * p.1.1.1.M) then
    if decide (p.2.1 = 1) then
      if decide (p.2.2 ≤ p.1.1.1.M) then some 1 else none
    else
      if decide (p.2.2 ≤ p.1.1.1.M) then
        (succTr p.1.1.1 ((p.2.1 - 2) % Ntr p.1.1.1 + 1) (p.1.1.1.M - p.2.2 + 1)).elim none
          fun x' => some (rowEnc (Ntr p.1.1.1) ((p.2.1 - 2) / Ntr p.1.1.1 + 1) x')
      else if decide (p.2.2 = p.1.1.1.M + 1) then
        if decide ((p.2.1 - 2) % Ntr p.1.1.1 + 1 = 1) then
          (p.1.2.1.pred ((p.2.1 - 2) / Ntr p.1.1.1 + 1) 2).elim none fun q =>
            if decide (q = p.1.2.1.B + 1) then some 1 else some (rowEnc (Ntr p.1.1.1) q 1)
        else
          if (succTr p.1.1.1 ((p.2.1 - 2) % Ntr p.1.1.1 + 1) 1).isSome then some p.2.1 else none
      else
        (predTr p.1.1.1 ((p.2.1 - 2) % Ntr p.1.1.1 + 1) (p.2.2 - p.1.1.1.M)).elim none
          fun x' => some (rowEnc (Ntr p.1.1.1) ((p.2.1 - 2) / Ntr p.1.1.1 + 1) x')
  else none

/-- Domain bounds extracted from `eoplSucc (a, r, y) = some v`. -/
theorem eoplSucc_dom {a : SoPLInstance × BijPHPInstance} {r y v : ℕ}
    (h : eoplSucc (a, r, y) = some v) :
    1 ≤ r ∧ r ≤ Nhat a.1.1 a.2.1 ∧ 1 ≤ y ∧ y + 1 ≤ 2 * a.1.1.M := by
  by_contra hnot
  have hf : ¬ ((decide (1 ≤ r) && decide (r ≤ Nhat a.1.1 a.2.1) &&
      decide (1 ≤ y) && decide (y + 1 ≤ 2 * a.1.1.M)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    intro hc; exact hnot ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  unfold eoplSucc at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hf)] at h; cases h

/-- Domain bounds extracted from `eoplPred (a, r, y) = some v`. -/
theorem eoplPred_dom {a : SoPLInstance × BijPHPInstance} {r y v : ℕ}
    (h : eoplPred (a, r, y) = some v) :
    1 ≤ r ∧ r ≤ Nhat a.1.1 a.2.1 ∧ 2 ≤ y ∧ y ≤ 2 * a.1.1.M := by
  by_contra hnot
  have hf : ¬ ((decide (1 ≤ r) && decide (r ≤ Nhat a.1.1 a.2.1) &&
      decide (2 ≤ y) && decide (y ≤ 2 * a.1.1.M)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    intro hc; exact hnot ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  unfold eoplPred at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hf)] at h; cases h

/-- Explicit evaluation of `eoplSucc` on row `r = 1`. -/
theorem eoplSucc_r1 {I : SoPLInstance} {J : BijPHPInstance} {y : ℕ}
    (hy1 : 1 ≤ y) (hy2M : y + 1 ≤ 2 * I.1.M) :
    eoplSucc ((I, J), 1, y) =
      if decide (y < I.1.M) then some 1
      else if decide (y = I.1.M) then
        (succJ J.1 (J.1.B + 1)).elim none fun j => some (rowEnc (Ntr I.1) j 1)
      else none := by
  unfold eoplSucc
  have hd : (decide (1 ≤ 1) && decide (1 ≤ Nhat I.1 J.1) &&
      decide (1 ≤ y) && decide (y + 1 ≤ 2 * I.1.M)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨le_rfl, by unfold Nhat; omega⟩, hy1⟩, hy2M⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), ite_eq_left_of_eq_true _ _ (eq_true (by simp))]

/-- Explicit evaluation of `eoplSucc` on rows `2 ≤ r ≤ Nhat I.1 J.1`. -/
theorem eoplSucc_ge2 {I : SoPLInstance} {J : BijPHPInstance} {r y : ℕ}
    (hr2 : 2 ≤ r) (hrN : r ≤ Nhat I.1 J.1) (hy1 : 1 ≤ y) (hy2M : y + 1 ≤ 2 * I.1.M) :
    eoplSucc ((I, J), r, y) =
      if decide (y < I.1.M) then
        (predTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1)).elim none
          fun x' => some (rowEnc (Ntr I.1) ((r - 2) / Ntr I.1 + 1) x')
      else if decide (y = I.1.M) then
        if decide ((r - 2) % Ntr I.1 + 1 = 1) then
          (succJ J.1 ((r - 2) / Ntr I.1 + 1)).elim none fun j => some (rowEnc (Ntr I.1) j 1)
        else if (succTr I.1 ((r - 2) % Ntr I.1 + 1) 1).isSome then some r else none
      else
        (succTr I.1 ((r - 2) % Ntr I.1 + 1) (y - I.1.M)).elim none
          fun x' => some (rowEnc (Ntr I.1) ((r - 2) / Ntr I.1 + 1) x') := by
  unfold eoplSucc
  have hd : (decide (1 ≤ r) && decide (r ≤ Nhat I.1 J.1) &&
      decide (1 ≤ y) && decide (y + 1 ≤ 2 * I.1.M)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨by omega, hrN⟩, hy1⟩, hy2M⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd),
    ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]

/-- Explicit evaluation of `eoplPred` on row `r = 1`. -/
theorem eoplPred_r1 {I : SoPLInstance} {J : BijPHPInstance} {y : ℕ}
    (hy2 : 2 ≤ y) (hy2M : y ≤ 2 * I.1.M) :
    eoplPred ((I, J), 1, y) = if decide (y ≤ I.1.M) then some 1 else none := by
  unfold eoplPred
  have hd : (decide (1 ≤ 1) && decide (1 ≤ Nhat I.1 J.1) &&
      decide (2 ≤ y) && decide (y ≤ 2 * I.1.M)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨le_rfl, by unfold Nhat; omega⟩, hy2⟩, hy2M⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), ite_eq_left_of_eq_true _ _ (eq_true (by simp))]

/-- Explicit evaluation of `eoplPred` on rows `2 ≤ r ≤ Nhat I.1 J.1`. -/
theorem eoplPred_ge2 {I : SoPLInstance} {J : BijPHPInstance} {r y : ℕ}
    (hr2 : 2 ≤ r) (hrN : r ≤ Nhat I.1 J.1) (hy2 : 2 ≤ y) (hy2M : y ≤ 2 * I.1.M) :
    eoplPred ((I, J), r, y) =
      if decide (y ≤ I.1.M) then
        (succTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1)).elim none
          fun x' => some (rowEnc (Ntr I.1) ((r - 2) / Ntr I.1 + 1) x')
      else if decide (y = I.1.M + 1) then
        if decide ((r - 2) % Ntr I.1 + 1 = 1) then
          (J.1.pred ((r - 2) / Ntr I.1 + 1) 2).elim none fun q =>
            if decide (q = J.1.B + 1) then some 1 else some (rowEnc (Ntr I.1) q 1)
        else if (succTr I.1 ((r - 2) % Ntr I.1 + 1) 1).isSome then some r else none
      else
        (predTr I.1 ((r - 2) % Ntr I.1 + 1) (y - I.1.M)).elim none
          fun x' => some (rowEnc (Ntr I.1) ((r - 2) / Ntr I.1 + 1) x') := by
  unfold eoplPred
  have hd : (decide (1 ≤ r) && decide (r ≤ Nhat I.1 J.1) &&
      decide (2 ≤ y) && decide (y ≤ 2 * I.1.M)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨by omega, hrN⟩, hy2⟩, hy2M⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd),
    ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]

/-- Range bounds for `eoplSucc`. -/
theorem eoplSucc_bounds (a : SoPLInstance × BijPHPInstance) (r y v : ℕ)
    (h : eoplSucc (a, r, y) = some v) : 1 ≤ v ∧ v ≤ Nhat a.1.1 a.2.1 := by
  rcases a with ⟨I, J⟩; have hdom := eoplSucc_dom h; dsimp only at hdom
  have hntr : 1 ≤ Ntr I.1 := ntr_pos
  by_cases hr1 : r = 1
  · subst hr1; rw [eoplSucc_r1 hdom.2.2.1 hdom.2.2.2] at h
    split_ifs at h with hlt heq
    · cases h; unfold Nhat; omega
    · cases hS : succJ J.1 (J.1.B + 1) with
      | none => simp [hS] at h
      | some j =>
        simp only [hS, Option.elim_some, Option.some.injEq] at h; subst h
        have hjb := succJ_eq_some_bounds J.2 hS
        have hrb := rowEnc_bounds hjb.2.2.1 hjb.2.2.2 le_rfl hntr
        exact ⟨by omega, hrb.2⟩
  · have hdb := eopl_decode_row_bounds hntr (by omega : 2 ≤ r) hdom.2.1
    rw [eoplSucc_ge2 (by omega) hdom.2.1 hdom.2.2.1 hdom.2.2.2] at h
    split_ifs at h with hlt heq hx1 hs
    · cases hP : predTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1) with
      | none => simp [hP] at h
      | some x' =>
        simp only [hP, Option.elim_some, Option.some.injEq] at h; subst h
        have hxb := predTr_eq_some_bounds hP
        have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        exact ⟨by omega, hrb.2⟩
    · cases hS : succJ J.1 ((r - 2) / Ntr I.1 + 1) with
      | none => simp [hS] at h
      | some j =>
        simp only [hS, Option.elim_some, Option.some.injEq] at h; subst h
        have hjb := succJ_eq_some_bounds J.2 hS
        have hrb := rowEnc_bounds hjb.2.2.1 hjb.2.2.2 le_rfl hntr
        exact ⟨by omega, hrb.2⟩
    · cases h; exact ⟨hdom.1, hdom.2.1⟩
    · cases hS : succTr I.1 ((r - 2) % Ntr I.1 + 1) (y - I.1.M) with
      | none => simp [hS] at h
      | some x' =>
        simp only [hS, Option.elim_some, Option.some.injEq] at h; subst h
        have hxb := succTr_eq_some_bounds hS
        have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        exact ⟨by omega, hrb.2⟩

/-- Range bounds for `eoplPred`. -/
theorem eoplPred_bounds (a : SoPLInstance × BijPHPInstance) (r y v : ℕ)
    (h : eoplPred (a, r, y) = some v) : 1 ≤ v ∧ v ≤ Nhat a.1.1 a.2.1 := by
  rcases a with ⟨I, J⟩; have hdom := eoplPred_dom h; dsimp only at hdom
  have hntr : 1 ≤ Ntr I.1 := ntr_pos
  have hJN : J.1.N = J.1.B + 1 := J.2.2.2.2.2.1.trans J.2.2.2.2.2.2
  by_cases hr1 : r = 1
  · subst hr1; rw [eoplPred_r1 hdom.2.2.1 hdom.2.2.2] at h
    split_ifs at h with hle; cases h; unfold Nhat; omega
  · have hdb := eopl_decode_row_bounds hntr (by omega : 2 ≤ r) hdom.2.1
    rw [eoplPred_ge2 (by omega) hdom.2.1 hdom.2.2.1 hdom.2.2.2] at h
    split_ifs at h with hle heq hx1 hs
    · cases hS : succTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1) with
      | none => simp [hS] at h
      | some x' =>
        simp only [hS, Option.elim_some, Option.some.injEq] at h; subst h
        have hxb := succTr_eq_some_bounds hS
        have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        exact ⟨by omega, hrb.2⟩
    · cases hP : J.1.pred ((r - 2) / Ntr I.1 + 1) 2 with
      | none => simp [hP] at h
      | some q =>
        simp only [hP, Option.elim_some] at h
        split_ifs at h with hq
        · cases h; unfold Nhat; omega
        · cases h; have hqb := predBar_eq_some_bounds hP
          simp only [decide_eq_true_eq] at hq
          have hrb := rowEnc_bounds hqb.2.2.2.2.2.1 (by omega : q ≤ J.1.B) le_rfl hntr
          exact ⟨by omega, hrb.2⟩
    · cases h; exact ⟨hdom.1, hdom.2.1⟩
    · cases hP : predTr I.1 ((r - 2) % Ntr I.1 + 1) (y - I.1.M) with
      | none => simp [hP] at h
      | some x' =>
        simp only [hP, Option.elim_some, Option.some.injEq] at h; subst h
        have hxb := predTr_eq_some_bounds hP
        have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        exact ⟨by omega, hrb.2⟩

/-- Forward consistency: every `eoplSucc` edge is reversed by `eoplPred`. -/
theorem eoplSucc_imp_eoplPred (a : SoPLInstance × BijPHPInstance) {r r' y : ℕ}
    (h : eoplSucc (a, r, y) = some r') : eoplPred (a, r', y + 1) = some r := by
  rcases a with ⟨I, J⟩; have hdom := eoplSucc_dom h; dsimp only at hdom
  have hntr : 1 ≤ Ntr I.1 := ntr_pos; have hIr : I.1.r = true := I.2.2.1
  by_cases hr1 : r = 1
  · subst hr1; rw [eoplSucc_r1 hdom.2.2.1 hdom.2.2.2] at h
    split_ifs at h with hlt heq
    · simp only [decide_eq_true_eq] at hlt; cases h
      rw [eoplPred_r1 (by omega) hdom.2.2.2,
        ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))]
    · simp only [decide_eq_true_eq] at heq; subst heq
      cases hS : succJ J.1 (J.1.B + 1) with
      | none => simp [hS] at h
      | some j =>
        simp only [hS, Option.elim_some, Option.some.injEq] at h; subst h
        have hjb := succJ_eq_some_bounds J.2 hS
        have hrb := rowEnc_bounds hjb.2.2.1 hjb.2.2.2 le_rfl hntr
        have hdec := rowEnc_decode hjb.2.2.1 le_rfl hntr
        have hP := (succJ_eq_some_iff_pred J.2 hjb.2.2.2).mp hS
        rw [eoplPred_ge2 hrb.1 hrb.2 (by omega) hdom.2.2.2, hdec.1, hdec.2,
          ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
          ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
          ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
          hP, Option.elim_some, ite_eq_left_of_eq_true _ _ (eq_true (by simp))]
  · have hdb := eopl_decode_row_bounds hntr (by omega : 2 ≤ r) hdom.2.1
    rw [eoplSucc_ge2 (by omega) hdom.2.1 hdom.2.2.1 hdom.2.2.2] at h
    split_ifs at h with hlt heq hx1 hs
    · simp only [decide_eq_true_eq] at hlt
      cases hP : predTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1) with
      | none => simp [hP] at h
      | some x' =>
        simp only [hP, Option.elim_some, Option.some.injEq] at h; subst h
        have hxb := predTr_eq_some_bounds hP
        have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        have hdec := rowEnc_decode hdb.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        have hS' : succTr I.1 x' (I.1.M - (y + 1) + 1) = some ((r - 2) % Ntr I.1 + 1) := by
          rw [show I.1.M - (y + 1) + 1 = I.1.M - y by omega]
          exact (succTr_eq_some_iff_predTr_eq_some hIr).mpr hP
        rw [eoplPred_ge2 hrb.1 hrb.2 (by omega) hdom.2.2.2, hdec.1, hdec.2,
          ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)),
          hS', Option.elim_some, decode_rowEnc (by omega)]
    · simp only [decide_eq_true_eq] at heq hx1; subst heq
      cases hS : succJ J.1 ((r - 2) / Ntr I.1 + 1) with
      | none => simp [hS] at h
      | some j =>
        simp only [hS, Option.elim_some, Option.some.injEq] at h; subst h
        have hjb := succJ_eq_some_bounds J.2 hS
        have hrb := rowEnc_bounds hjb.2.2.1 hjb.2.2.2 le_rfl hntr
        have hdec := rowEnc_decode hjb.2.2.1 le_rfl hntr
        have hP := (succJ_eq_some_iff_pred J.2 hjb.2.2.2).mp hS
        rw [eoplPred_ge2 hrb.1 hrb.2 (by omega) hdom.2.2.2, hdec.1, hdec.2,
          ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
          ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
          ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
          hP, Option.elim_some,
          ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; omega)),
          decode_rowEnc_one (by omega) hx1]
    · simp only [decide_eq_true_eq] at heq; subst heq; cases h
      rw [eoplPred_ge2 (by omega) hdom.2.1 (by omega) hdom.2.2.2,
        ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
        ite_eq_right_of_eq_false _ _ (eq_false hx1),
        ite_eq_left_of_eq_true _ _ (eq_true hs)]
    · simp only [decide_eq_true_eq] at hlt heq
      cases hS : succTr I.1 ((r - 2) % Ntr I.1 + 1) (y - I.1.M) with
      | none => simp [hS] at h
      | some x' =>
        simp only [hS, Option.elim_some, Option.some.injEq] at h; subst h
        have hxb := succTr_eq_some_bounds hS
        have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        have hdec := rowEnc_decode hdb.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        have hP' : predTr I.1 x' (y + 1 - I.1.M) = some ((r - 2) % Ntr I.1 + 1) := by
          rw [show y + 1 - I.1.M = (y - I.1.M) + 1 by omega]
          exact (succTr_eq_some_iff_predTr_eq_some hIr).mp hS
        rw [eoplPred_ge2 hrb.1 hrb.2 (by omega) hdom.2.2.2, hdec.1, hdec.2,
          ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
          hP', Option.elim_some, decode_rowEnc (by omega)]

/-- Backward consistency: every `eoplPred` edge is reversed by `eoplSucc`. -/
theorem eoplPred_imp_eoplSucc (a : SoPLInstance × BijPHPInstance) {r r' y : ℕ}
    (h : eoplPred (a, r', y + 1) = some r) : eoplSucc (a, r, y) = some r' := by
  rcases a with ⟨I, J⟩; have hdom := eoplPred_dom h; dsimp only at hdom
  have hntr : 1 ≤ Ntr I.1 := ntr_pos; have hIr : I.1.r = true := I.2.2.1
  have hJN : J.1.N = J.1.B + 1 := J.2.2.2.2.2.1.trans J.2.2.2.2.2.2
  by_cases hr'1 : r' = 1
  · subst hr'1; rw [eoplPred_r1 hdom.2.2.1 hdom.2.2.2] at h
    split_ifs at h with hle; simp only [decide_eq_true_eq] at hle; cases h
    rw [eoplSucc_r1 (by omega) hdom.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))]
  · have hdb := eopl_decode_row_bounds hntr (by omega : 2 ≤ r') hdom.2.1
    rw [eoplPred_ge2 (by omega) hdom.2.1 hdom.2.2.1 hdom.2.2.2] at h
    split_ifs at h with hle heq hx1 hs
    · simp only [decide_eq_true_eq] at hle
      cases hS : succTr I.1 ((r' - 2) % Ntr I.1 + 1) (I.1.M - (y + 1) + 1) with
      | none => simp [hS] at h
      | some x =>
        simp only [hS, Option.elim_some, Option.some.injEq] at h; subst h
        have hxb := succTr_eq_some_bounds hS
        have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        have hdec := rowEnc_decode hdb.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        have hP' : predTr I.1 x (I.1.M - y + 1) = some ((r' - 2) % Ntr I.1 + 1) := by
          rw [show I.1.M - y + 1 = (I.1.M - (y + 1) + 1) + 1 by omega]
          exact (succTr_eq_some_iff_predTr_eq_some hIr).mp hS
        rw [eoplSucc_ge2 hrb.1 hrb.2 (by omega) hdom.2.2.2, hdec.1, hdec.2,
          ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)),
          hP', Option.elim_some, decode_rowEnc (by omega)]
    · simp only [decide_eq_true_eq] at heq hx1
      have hyM : y = I.1.M := by omega
      subst hyM
      cases hP : J.1.pred ((r' - 2) / Ntr I.1 + 1) 2 with
      | none => simp [hP] at h
      | some q =>
        simp only [hP, Option.elim_some] at h
        have hqb := predBar_eq_some_bounds hP
        have hSJ := (succJ_eq_some_iff_pred J.2 hdb.2.1).mpr hP
        split_ifs at h with hq
        · simp only [decide_eq_true_eq] at hq; cases h; subst hq
          rw [eoplSucc_r1 (by omega) hdom.2.2.2,
            ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
            ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
            hSJ, Option.elim_some, decode_rowEnc_one (by omega) hx1]
        · simp only [decide_eq_true_eq] at hq; cases h
          have hrb := rowEnc_bounds hqb.2.2.2.2.2.1 (by omega : q ≤ J.1.B) le_rfl hntr
          have hdec := rowEnc_decode hqb.2.2.2.2.2.1 le_rfl hntr
          rw [eoplSucc_ge2 hrb.1 hrb.2 (by omega) hdom.2.2.2, hdec.1, hdec.2,
            ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
            ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
            ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
            hSJ, Option.elim_some, decode_rowEnc_one (by omega) hx1]
    · simp only [decide_eq_true_eq] at heq
      have hyM : y = I.1.M := by omega
      subst hyM; cases h
      rw [eoplSucc_ge2 (by omega) hdom.2.1 (by omega) hdom.2.2.2,
        ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
        ite_eq_right_of_eq_false _ _ (eq_false hx1),
        ite_eq_left_of_eq_true _ _ (eq_true hs)]
    · simp only [decide_eq_true_eq] at hle heq
      cases hP : predTr I.1 ((r' - 2) % Ntr I.1 + 1) (y + 1 - I.1.M) with
      | none => simp [hP] at h
      | some x =>
        simp only [hP, Option.elim_some, Option.some.injEq] at h; subst h
        have hxb := predTr_eq_some_bounds hP
        have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        have hdec := rowEnc_decode hdb.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
        have hS' : succTr I.1 x (y - I.1.M) = some ((r' - 2) % Ntr I.1 + 1) :=
          (succTr_eq_some_iff_predTr_eq_some hIr).mpr
            (by rw [show y - I.1.M + 1 = y + 1 - I.1.M by omega]; exact hP)
        rw [eoplSucc_ge2 hrb.1 hrb.2 (by omega) hdom.2.2.2, hdec.1, hdec.2,
          ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
          hS', Option.elim_some, decode_rowEnc (by omega)]

/-- Computing the combined grid height `Nhat` is polynomial-time. -/
theorem computableInPolyTime_Nhat {α : Type} {enc : α ↪ List Bool}
    {I J : α → GridInstance}
    (hI : ComputableInPolyTime I enc encGridInstance)
    (hJ : ComputableInPolyTime J enc encGridInstance) :
    ComputableInPolyTime (fun a => Nhat (I a) (J a)) enc encNat := by
  have _hB := encGridInstance_B_polyTime hJ; have hNtr := computableInPolyTime_Ntr hI
  unfold Nhat; polytime

private theorem computableInPolyTime_rowEnc {α : Type} {enc : α ↪ List Bool}
    {ntr i x : α → ℕ}
    (hntr : ComputableInPolyTime ntr enc encNat)
    (hi : ComputableInPolyTime i enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => rowEnc (ntr a) (i a) (x a)) enc encNat := by
  unfold rowEnc; polytime

/-- The combined `EoPL` successor transition function `eoplSucc` is polynomial-time computable. -/
theorem computableInPolyTime_eoplSucc :
    ComputableInPolyTime eoplSucc
      (encPair (encPair encSoPL encBijPHP) (encPair encNat encNat)) (encOption encNat) := by
  let encP := encPair (encPair encSoPL encBijPHP) (encPair encNat encNat)
  have hI : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ => p.1.1.1)
      encP encGridInstance := computableInPolyTime_gridSubtype_val.comp ((fst _ _).comp (fst _ _))
  have hJ : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ => p.1.2.1)
      encP encGridInstance := computableInPolyTime_gridSubtype_val.comp ((snd _ _).comp (fst _ _))
  have hr : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ => p.2.1)
      encP encNat := (fst _ _).comp (snd _ _)
  have hy : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ => p.2.2)
      encP encNat := (snd _ _).comp (snd _ _)
  have hIM := encGridInstance_M_polyTime hI; have hJB := encGridInstance_B_polyTime hJ
  have hNtr := computableInPolyTime_Ntr hI; have hNhat := computableInPolyTime_Nhat hI hJ
  have hi := binary_add' (binary_div' (binary_sub' hr (const 2)) hNtr) (const 1)
  have hx := binary_add' (binary_mod' (binary_sub' hr (const 2)) hNtr) (const 1)
  have hdom := polyTime_and (polyTime_and (polyTime_and (polyTime_le (const 1) hr)
    (polyTime_le hr hNhat)) (polyTime_le (const 1) hy))
    (polyTime_le (binary_add' hy (const 1)) (binary_mul' (const 2) hIM))
  have hrowJ := polyTime_some
    (computableInPolyTime_rowEnc (hNtr.comp (fst encP encNat)) (snd encP encNat) (const 1))
  have hrowI := polyTime_some
    (computableInPolyTime_rowEnc (hNtr.comp (fst encP encNat)) (hi.comp (fst encP encNat))
      (snd encP encNat))
  have hr1b := ComputableInPolyTime.ite (polyTime_lt hy hIM) (polyTime_some (const 1))
    (ComputableInPolyTime.ite (polyTime_eq hy hIM)
      (polyTime_optionElim (computableInPolyTime_succJ hJ (binary_add' hJB (const 1)))
        polyTime_none hrowJ) polyTime_none)
  have hmid := ComputableInPolyTime.ite (polyTime_eq hx (const 1))
    (polyTime_optionElim (computableInPolyTime_succJ hJ hi) polyTime_none hrowJ)
    (ComputableInPolyTime.ite (optionIsSome (computableInPolyTime_succTr hI hx (const 1)))
      (polyTime_some hr) polyTime_none)
  have hr2b := ComputableInPolyTime.ite (polyTime_lt hy hIM)
    (polyTime_optionElim
      (computableInPolyTime_predTr hI hx (binary_add' (binary_sub' hIM hy) (const 1)))
      polyTime_none hrowI)
    (ComputableInPolyTime.ite (polyTime_eq hy hIM) hmid
      (polyTime_optionElim (computableInPolyTime_succTr hI hx (binary_sub' hy hIM))
        polyTime_none hrowI))
  exact ComputableInPolyTime.ite hdom
    (ComputableInPolyTime.ite (polyTime_eq hr (const 1)) hr1b hr2b) polyTime_none

/-- The combined `EoPL` predecessor transition function `eoplPred` is polynomial-time
computable. -/
theorem computableInPolyTime_eoplPred :
    ComputableInPolyTime eoplPred
      (encPair (encPair encSoPL encBijPHP) (encPair encNat encNat)) (encOption encNat) := by
  let encP := encPair (encPair encSoPL encBijPHP) (encPair encNat encNat)
  have hI : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ => p.1.1.1)
      encP encGridInstance := computableInPolyTime_gridSubtype_val.comp ((fst _ _).comp (fst _ _))
  have hJ : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ => p.1.2.1)
      encP encGridInstance := computableInPolyTime_gridSubtype_val.comp ((snd _ _).comp (fst _ _))
  have hr : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ => p.2.1)
      encP encNat := (fst _ _).comp (snd _ _)
  have hy : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × ℕ × ℕ => p.2.2)
      encP encNat := (snd _ _).comp (snd _ _)
  have hIM := encGridInstance_M_polyTime hI; have hJB := encGridInstance_B_polyTime hJ
  have hNtr := computableInPolyTime_Ntr hI; have hNhat := computableInPolyTime_Nhat hI hJ
  have hi := binary_add' (binary_div' (binary_sub' hr (const 2)) hNtr) (const 1)
  have hx := binary_add' (binary_mod' (binary_sub' hr (const 2)) hNtr) (const 1)
  have hdom := polyTime_and (polyTime_and (polyTime_and (polyTime_le (const 1) hr)
    (polyTime_le hr hNhat)) (polyTime_le (const 2) hy))
    (polyTime_le hy (binary_mul' (const 2) hIM))
  have hrowI := polyTime_some
    (computableInPolyTime_rowEnc (hNtr.comp (fst encP encNat)) (hi.comp (fst encP encNat))
      (snd encP encNat))
  have hrowQ := ComputableInPolyTime.ite
    (polyTime_eq (snd encP encNat) (binary_add' (hJB.comp (fst encP encNat)) (const 1)))
    (polyTime_some (const 1))
    (polyTime_some (computableInPolyTime_rowEnc (hNtr.comp (fst encP encNat))
      (snd encP encNat) (const 1)))
  have hPJ := computableInPolyTime_predBar (encGridInstance_N_polyTime hJ)
    (encGridInstance_M_polyTime hJ) (encGridInstance_r_polyTime hJ)
    (encGridInstance_S_polyTime hJ) (encGridInstance_P_polyTime hJ) hi (const 2)
  have hr1b := ComputableInPolyTime.ite (polyTime_le hy hIM) (polyTime_some (const 1)) polyTime_none
  have hmid := ComputableInPolyTime.ite (polyTime_eq hx (const 1))
    (polyTime_optionElim hPJ polyTime_none hrowQ)
    (ComputableInPolyTime.ite (optionIsSome (computableInPolyTime_succTr hI hx (const 1)))
      (polyTime_some hr) polyTime_none)
  have hr2b := ComputableInPolyTime.ite (polyTime_le hy hIM)
    (polyTime_optionElim
      (computableInPolyTime_succTr hI hx (binary_add' (binary_sub' hIM hy) (const 1)))
      polyTime_none hrowI)
    (ComputableInPolyTime.ite (polyTime_eq hy (binary_add' hIM (const 1))) hmid
      (polyTime_optionElim (computableInPolyTime_predTr hI hx (binary_sub' hy hIM))
        polyTime_none hrowI))
  exact ComputableInPolyTime.ite hdom
    (ComputableInPolyTime.ite (polyTime_eq hr (const 1)) hr1b hr2b) polyTime_none

end Papers.lipics_ccc_2022_33
