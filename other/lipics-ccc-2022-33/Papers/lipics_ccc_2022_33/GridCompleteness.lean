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
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.PotentialLineNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size

/-!
# Completeness of Canonical Grid Problems (Remark 4)

This module proves that the three local-search and potential-line restrictions of the `Grid`
problem from Göös, Hollender, Jain, Maystre, Pires, Robere, and Tao (CCC 2022, Remark 4) are
complete for their respective `TFNP` subclasses under polynomial-time search reductions:

* `SoD` is `PLS`-complete (`SoD_searchComplete`);
* `SoPL` is `SOPL`-complete (`SoPL_searchComplete`);
* `EoPL` is `EOPL`-complete (`EoPL_searchComplete`).
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Shared binary word, boolean, and circuit consistency helpers -/

private theorem binaryValue_zeroVertex (k : ℕ) : binaryValue (zeroVertex k) = 0 := by
  have h := binaryValue_replicate_false_append k []; simp only [List.append_nil] at h; exact h

private theorem binaryWord_zero (k : ℕ) : binaryWord k 0 = zeroVertex k :=
  binaryValue_injective_of_length_eq
    (by rw [length_binaryWord (Nat.pos_of_ne_zero (by positivity)), length_zeroVertex])
    (by rw [binaryValue_binaryWord, binaryValue_zeroVertex])

private theorem binaryWord_binaryValue_of_length_eq {k : ℕ} {u : List Bool} (hu : u.length = k) :
    binaryWord k (binaryValue u) = u :=
  binaryValue_injective_of_length_eq
    ((length_binaryWord (hu ▸ binaryValue_lt_two_pow u)).trans hu.symm)
    (binaryValue_binaryWord k (binaryValue u))

private theorem binaryValue_eq_zero_iff {k : ℕ} {u : List Bool} (hu : u.length = k) :
    binaryValue u = 0 ↔ u = zeroVertex k :=
  ⟨fun h => binaryValue_injective_of_length_eq (hu.trans (length_zeroVertex k).symm)
    (h.trans (binaryValue_zeroVertex k).symm), fun h => h ▸ binaryValue_zeroVertex k⟩

private theorem length_gridInput {N M x y : ℕ} (hx : x ≤ N) (hy : y ≤ M) :
    (gridInput N M x y).length = N.size + M.size := by
  rw [gridInput_eq, List.length_append,
    length_binaryWord (hx.trans_lt (Nat.lt_size_self N)),
    length_binaryWord (hy.trans_lt (Nat.lt_size_self M))]

private theorem binaryValue_take_gridInput {N M x y : ℕ} (hx : x ≤ N) :
    binaryValue ((gridInput N M x y).take N.size) = x := by
  rw [gridInput_eq, List.take_left' (length_binaryWord (hx.trans_lt (Nat.lt_size_self N))),
    binaryValue_binaryWord]

private theorem binaryValue_drop_gridInput {N M x y : ℕ} (hx : x ≤ N) :
    binaryValue ((gridInput N M x y).drop N.size) = y := by
  rw [gridInput_eq, List.drop_left' (length_binaryWord (hx.trans_lt (Nat.lt_size_self N))),
    binaryValue_binaryWord]

private theorem bool_and2_false {p q : Prop} [Decidable p] [Decidable q]
    (h : ¬ (p ∧ q)) : (decide p && decide q) = false := by
  cases hp : decide p <;> cases hq : decide q <;> simp_all

private theorem bool_and4_false {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r]
    [Decidable s] (h : ¬ (p ∧ q ∧ r ∧ s)) :
    (decide p && decide q && decide r && decide s) = false := by
  cases hc : decide p && decide q && decide r && decide s
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact (h ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩).elim

private theorem step_branch_ne_none {pu pv y a b : ℕ} (h1 : pu ≤ y) (h2 : y < pv) :
    (if decide (pu ≤ y) && decide (y + 1 < pv) then some a
     else if decide (y + 1 = pv) then some b else none) ≠ none := by
  split_ifs with hm he
  · exact Option.some_ne_none _
  · exact Option.some_ne_none _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hm he; omega

private theorem succBar_predBar_of_consistent {N M : ℕ} {cS cP : CircuitCode}
    {FS FP : ℕ → ℕ → Option ℕ}
    (hsemS : ∀ x y, x ≤ N → y ≤ M → evalRaw N M cS x y = FS x y)
    (hsemP : ∀ x y, x ≤ N → y ≤ M → evalRaw N M cP x y = FP x y)
    (hFS_dom : ∀ x y v, FS x y = some v → 1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y + 1 ≤ M ∧ 1 ≤ v ∧ v ≤ N)
    (hFP_dom : ∀ x y v, FP x y = some v → 1 ≤ x ∧ x ≤ N ∧ 2 ≤ y ∧ y ≤ M ∧ 1 ≤ v ∧ v ≤ N)
    (hcons : ∀ x x' y, FS x y = some x' ↔ FP x' (y + 1) = some x) :
    (∀ x y, succBar N M true cS cP x y = FS x y) ∧
    (∀ x y, predBar N M true cS cP x y = FP x y) := by
  refine ⟨fun x y => Option.ext fun x' => ?_, fun x y => Option.ext fun x' => ?_⟩
  · rw [succBar_eq_some_iff]
    refine ⟨fun ⟨_, h2, _, _h4, hS, _⟩ => by rwa [hsemS x y h2 (by omega)] at hS, fun hF => ?_⟩
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := hFS_dom x y x' hF
    exact ⟨h1, h2, h3, h4, by rw [hsemS x y h2 (by omega), hF],
      fun _ => by rw [hsemP x' (y + 1) h6 h4, (hcons x x' y).mp hF]⟩
  · rw [predBar_eq_some_iff]
    refine ⟨fun ⟨_, _, h2, _, h4, hP, _⟩ => by rwa [hsemP x y h2 h4] at hP, fun hF => ?_⟩
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := hFP_dom x y x' hF
    exact ⟨rfl, h1, h2, h3, h4, by rw [hsemP x y h2 h4, hF],
      by rw [hsemS x' (y - 1) h6 (by omega),
        (hcons x' x (y - 1)).mpr (by rwa [show y - 1 + 1 = y by omega])]⟩

/-! ### Remark 4 (Part 1): `SoD` is `PLS`-complete -/

private def sodWidth (I : SoDInstance) : ℕ := I.1.N.size + I.1.M.size

private def sodActive (I : SoDInstance) (x y : ℕ) : Bool :=
  decide (1 ≤ x) && decide (x ≤ I.1.N) && decide (1 ≤ y) && decide (y + 1 ≤ I.1.M) &&
    ((decide (x = 1) && decide (y = 1)) || (I.1.succ x y).isSome)

private def sodCost (p : SoDInstance × List Bool) : ℕ :=
  let I := p.1; let x := binaryValue (p.2.take I.1.N.size)
  let y := binaryValue (p.2.drop I.1.N.size)
  if sodActive I x y then I.1.M - y else I.1.M + 1

private def sodNeighbor (p : SoDInstance × List Bool) : List Bool :=
  let I := p.1; let u := p.2
  let x := binaryValue (u.take I.1.N.size); let y := binaryValue (u.drop I.1.N.size)
  if decide (1 ≤ x) && decide (x ≤ I.1.N) && decide (1 ≤ y) && decide (y + 1 ≤ I.1.M) then
    let s := I.1.succ x y
    if s.isSome then
      if decide (y + 2 ≤ I.1.M) && (I.1.succ (s.getD 0) (y + 1)).isSome then
        gridInput I.1.N I.1.M (s.getD 0) (y + 1)
      else u
    else if decide (x = 1) && decide (y = 1) then u else gridInput I.1.N I.1.M 1 1
  else gridInput I.1.N I.1.M 1 1

private def sodBack (p : SoDInstance × List Bool) : List Bool :=
  let I := p.1; let x := binaryValue (p.2.take I.1.N.size)
  let y := binaryValue (p.2.drop I.1.N.size)
  if decide (x = 1) && decide (y = 1) && !(I.1.succ 1 1).isSome then
    encodeSolBits I.1.N I.1.M false false false 1 0 0
  else if decide (y + 1 = I.1.M) then encodeSolBits I.1.N I.1.M false false true x 0 0
  else encodeSolBits I.1.N I.1.M false true false x 0 y

private theorem preservesWidth_sodNeighbor : PreservesWidth sodWidth sodNeighbor := by
  intro I u hu
  have hN1 : 1 ≤ I.1.N := by have := I.2.1.1; have := I.2.1.2.1; omega
  have _hM2 : 2 ≤ I.1.M := I.2.1.2.2.1
  unfold sodNeighbor; dsimp only
  split_ifs with hdom hs hnext h11
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hnext
    cases hS : I.1.succ (binaryValue (u.take I.1.N.size)) (binaryValue (u.drop I.1.N.size)) with
    | none => simp [hS] at hs
    | some _ =>
      simp only [Option.getD_some]
      exact length_gridInput (succBar_eq_some_bounds hS).2.2.2.2.2 (by omega)
  · exact hu
  · exact hu
  · exact length_gridInput hN1 (by omega)
  · exact length_gridInput hN1 (by omega)

private theorem sod_of_localOptRel {I : SoDInstance} {u : List Bool}
    (h : localOptRel sodWidth sodNeighbor sodCost I u) : SoD I (sodBack (I, u)) := by
  have hN1 : 1 ≤ I.1.N := by have := I.2.1.1; have := I.2.1.2.1; omega
  have hM2 : 2 ≤ I.1.M := I.2.1.2.2.1
  have hA1 : I.1.A = 1 := I.2.2.2.2.1; have _hB0 : I.1.B = 0 := I.2.2.2.2.2
  obtain ⟨_, hle⟩ := h
  set x := binaryValue (u.take I.1.N.size) with hx_def
  set y := binaryValue (u.drop I.1.N.size) with hy_def
  have hcontra : sodActive I x y = false → sodNeighbor (I, u) = gridInput I.1.N I.1.M 1 1 →
      False := by
    intro hact hnb
    have hcost11 : sodCost (I, gridInput I.1.N I.1.M 1 1) = I.1.M - 1 := by
      unfold sodCost sodActive; dsimp only
      rw [binaryValue_take_gridInput hN1, binaryValue_drop_gridInput hN1]
      simp [hN1, show 1 + 1 ≤ I.1.M by omega]
    have hcu : sodCost (I, u) = I.1.M + 1 := by
      unfold sodCost; dsimp only; rw [← hx_def, ← hy_def, hact]; rfl
    rw [hcu, hnb, hcost11] at hle; omega
  by_cases hdom : 1 ≤ x ∧ x ≤ I.1.N ∧ 1 ≤ y ∧ y + 1 ≤ I.1.M
  · have hdomB : (decide (1 ≤ x) && decide (x ≤ I.1.N) &&
        decide (1 ≤ y) && decide (y + 1 ≤ I.1.M)) = true := by simp [hdom]
    cases hS : I.1.succ x y with
    | none =>
      by_cases h11 : x = 1 ∧ y = 1
      · have hS11 : I.1.succ 1 1 = none := by rwa [h11.1, h11.2] at hS
        refine gridRel_iff.mpr ⟨.missingPigeon 1, ?_,
          isGridSolution_missingPigeon_iff.mpr ⟨le_rfl, hA1 ▸ le_rfl, hS11⟩⟩
        unfold sodBack; dsimp only
        rw [← hx_def, ← hy_def, h11.1, h11.2, hS11, encodeGridSolution_missingPigeon]; rfl
      · have h11F := bool_and2_false h11
        exact (hcontra (by unfold sodActive; rw [hdomB, h11F, hS]; rfl)
          (by unfold sodNeighbor; dsimp only; rw [← hx_def, ← hy_def, hdomB, hS, h11F]; rfl)).elim
    | some x' =>
      have hb := succBar_eq_some_bounds hS
      have hcu : sodCost (I, u) = I.1.M - y := by
        unfold sodCost sodActive; dsimp only; rw [← hx_def, ← hy_def, hdomB, hS]; simp
      by_cases hnext : y + 2 ≤ I.1.M ∧ (I.1.succ x' (y + 1)).isSome = true
      · have hnb : sodNeighbor (I, u) = gridInput I.1.N I.1.M x' (y + 1) := by
          unfold sodNeighbor; dsimp only; rw [← hx_def, ← hy_def, hdomB, hS]; simp [hnext]
        have hcn : sodCost (I, gridInput I.1.N I.1.M x' (y + 1)) = I.1.M - (y + 1) := by
          unfold sodCost sodActive; dsimp only
          rw [binaryValue_take_gridInput hb.2.2.2.2.2, binaryValue_drop_gridInput hb.2.2.2.2.2]
          simp [hb.2.2.2.2.1, hb.2.2.2.2.2, show y + 1 + 1 ≤ I.1.M by omega, hnext.2]
        rw [hcu, hnb, hcn] at hle; omega
      · have hcondF : (decide (x = 1) && decide (y = 1) && !(I.1.succ 1 1).isSome) = false := by
          by_cases h11 : x = 1 ∧ y = 1
          · rw [h11.1, h11.2] at hS; simp [h11.1, h11.2, hS]
          · rw [bool_and2_false h11, Bool.false_and]
        by_cases hyM : y + 1 = I.1.M
        · refine gridRel_iff.mpr ⟨.invalidHole x, ?_,
            isGridSolution_invalidHole_iff.mpr ⟨hdom.1, hdom.2.1, x',
              by rwa [show I.1.M - 1 = y by omega], by omega⟩⟩
          unfold sodBack; dsimp only
          rw [← hx_def, ← hy_def, hcondF, encodeGridSolution_invalidHole]; simp [hyM]
        · have hy2 : y + 2 ≤ I.1.M := by omega
          have hS2 : I.1.succ x' (y + 1) = none := by
            cases h2 : I.1.succ x' (y + 1) with
            | none => rfl
            | some _ => exact (hnext ⟨hy2, by simp [h2]⟩).elim
          refine gridRel_iff.mpr ⟨.interception x y, ?_,
            isGridSolution_interception_iff.mpr ⟨hdom.1, hdom.2.1, hdom.2.2.1, hy2, x', hS, hS2⟩⟩
          unfold sodBack; dsimp only
          rw [← hx_def, ← hy_def, hcondF, encodeGridSolution_interception]; simp [hyM]
  · have hdomF := bool_and4_false hdom
    exact (hcontra (by unfold sodActive; rw [hdomF]; rfl)
      (by unfold sodNeighbor; dsimp only; rw [← hx_def, ← hy_def, hdomF]; rfl)).elim

/-- Grid `SoD` belongs to `PLS`. -/
theorem SoD_mem_PLS : SoD ∈ PLS encSoD := by
  have hval := computableInPolyTime_gridSubtype_val (P := GridInstance.IsSoD)
  have hwn : ComputableInPolyTime sodWidth encSoD encUnary :=
    unary_add.comp ((binary_size.comp (encGridInstance_N_polyTime hval)).prod
      (binary_size.comp (encGridInstance_M_polyTime hval)))
  have hI := hval.comp (fst encSoD encBits); have hu := snd encSoD encBits
  have hN := encGridInstance_N_polyTime hI; have hM := encGridInstance_M_polyTime hI
  have hr := encGridInstance_r_polyTime hI
  have hS := encGridInstance_S_polyTime hI; have hP := encGridInstance_P_polyTime hI
  have hNs := binary_size.comp hN
  have hx := computableInPolyTime_binaryValue_comp (w := fun p : SoDInstance × List Bool =>
    p.2.take p.1.1.N.size) (by polytime)
  have hy := computableInPolyTime_binaryValue_comp (w := fun p : SoDInstance × List Bool =>
    p.2.drop p.1.1.N.size) (by polytime)
  have hsucc := computableInPolyTime_succBar hN hM hr hS hP hx hy
  have hns11 := bool_not.comp
    (optionIsSome (computableInPolyTime_succBar hN hM hr hS hP (const 1) (const 1)))
  have hx' := optionGetDWithInput hsucc (const 0)
  have hsucc2 := computableInPolyTime_succBar hN hM hr hS hP hx' (binary_add' hy (const 1))
  have hact : ComputableInPolyTime (fun p : SoDInstance × List Bool =>
      sodActive p.1 (binaryValue (p.2.take p.1.1.N.size)) (binaryValue (p.2.drop p.1.1.N.size)))
      (encPair encSoD encBits) encBool := by unfold sodActive; polytime
  have hc0 : ComputableInPolyTime (fun p : SoDInstance × List Bool =>
      decide (binaryValue (p.2.take p.1.1.N.size) = 1) &&
      decide (binaryValue (p.2.drop p.1.1.N.size) = 1) &&
      !(p.1.1.succ 1 1).isSome) (encPair encSoD encBits) encBool :=
    bool_and.comp ((by polytime : ComputableInPolyTime (fun p : SoDInstance × List Bool =>
      decide (binaryValue (p.2.take p.1.1.N.size) = 1) &&
      decide (binaryValue (p.2.drop p.1.1.N.size) = 1))
      (encPair encSoD encBits) encBool).prod hns11)
  have hc1 : ComputableInPolyTime (fun p : SoDInstance × List Bool =>
      decide (binaryValue (p.2.drop p.1.1.N.size) + 1 = p.1.1.M))
      (encPair encSoD encBits) encBool := by
    have hy1 := binary_add' hy (ComputableInPolyTime.const (encOut := encNat) 1)
    have h := bool_and.comp ((binary_le' hy1 hM).prod (binary_le' hM hy1))
    convert h using 1; funext p
    simp only [Function.comp_apply, Nat.le_antisymm_iff]
    exact Bool.decide_and _ _
  have hbF := ComputableInPolyTime.const (encIn := encPair encSoD encBits) (encOut := encBool) false
  have hbT := ComputableInPolyTime.const (encIn := encPair encSoD encBits) (encOut := encBool) true
  have hn0 := ComputableInPolyTime.const (encIn := encPair encSoD encBits) (encOut := encNat) 0
  have hn1 := ComputableInPolyTime.const (encIn := encPair encSoD encBits) (encOut := encNat) 1
  have hs0 := computableInPolyTime_encodeSolBits hN hM hbF hbF hbF hn1 hn0 hn0
  have hs1 := computableInPolyTime_encodeSolBits hN hM hbF hbF hbT hx hn0 hn0
  have hs2 := computableInPolyTime_encodeSolBits hN hM hbF hbT hbF hx hn0 hy
  have hback : ComputableInPolyTime sodBack (encPair encSoD encBits) encBits := by
    have h := ComputableInPolyTime.ite hc0 hs0 (ComputableInPolyTime.ite hc1 hs1 hs2)
    convert h using 1; funext p; simp only [sodBack, Function.comp_apply]
  exact mem_PLS.mpr ⟨SoD_mem_FNP, sodWidth, sodNeighbor, sodCost, hwn,
    by unfold sodNeighbor; polytime, by unfold sodCost; polytime, preservesWidth_sodNeighbor,
    SearchReducible.of_isTotalSearch (isTotalSearch_localOptRel preservesWidth_sodNeighbor)
      ComputableInPolyTime.id' hback fun _ _ hw => sod_of_localOptRel hw⟩

private def plsToSoDSucc {α : Type} (n m : α → ℕ) (N : α × List Bool → List Bool)
    (C : α × List Bool → ℕ) (p : α × ℕ × ℕ) : Option ℕ :=
  let a := p.1; let x := p.2.1; let y := p.2.2
  if decide (1 ≤ x) && decide (x ≤ 2 ^ n a) && decide (1 ≤ y) && decide (y + 1 ≤ 2 ^ m a + 2) then
    if decide (x = 1) && decide (y < 2 ^ m a - C (a, zeroVertex (n a))) then some 1
    else
      let u := binaryWord (n a) (x - 1); let v := N (a, u)
      if decide (C (a, v) < C (a, u)) then
        if decide (2 ^ m a - C (a, u) ≤ y) && decide (y + 1 < 2 ^ m a - C (a, v)) then some x
        else if decide (y + 1 = 2 ^ m a - C (a, v)) then some (binaryValue v + 1)
        else none
      else none
  else none

private theorem plsToSoDSucc_dom {α : Type} {n m : α → ℕ} {N : α × List Bool → List Bool}
    {C : α × List Bool → ℕ} (hlen : PreservesWidth n N) (a : α) (x y v : ℕ)
    (h : plsToSoDSucc n m N C (a, x, y) = some v) :
    1 ≤ x ∧ x ≤ 2 ^ n a ∧ 1 ≤ y ∧ y + 1 ≤ 2 ^ m a + 2 ∧ 1 ≤ v ∧ v ≤ 2 ^ n a := by
  unfold plsToSoDSucc at h; dsimp only at h
  split_ifs at h with hdom h1 hlt hmid hend
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    exact ⟨hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2, le_rfl, Nat.one_le_two_pow⟩
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    exact ⟨hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2, hdom.1.1.1, hdom.1.1.2⟩
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    have hv := hlen a _ (length_binaryWord (w := n a) (a := x - 1) (by omega))
    have hlt2 := binaryValue_lt_two_pow (N (a, binaryWord (n a) (x - 1))); rw [hv] at hlt2
    exact ⟨hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2, by omega, by omega⟩

private theorem plsToSoD_opt_of_none {α : Type} {n m : α → ℕ} {N : α × List Bool → List Bool}
    {C : α × List Bool → ℕ} (hlen : PreservesWidth n N) {a : α}
    (hCm : ∀ u, u.length = n a → C (a, u) < 2 ^ m a) {x y : ℕ}
    (hx1 : 1 ≤ x) (hxN : x ≤ 2 ^ n a) (hy : y = 2 ^ m a - C (a, binaryWord (n a) (x - 1)))
    (hnone : plsToSoDSucc n m N C (a, x, y) = none) :
    localOptRel n N C a (binaryWord (n a) (x - 1)) := by
  set u := binaryWord (n a) (x - 1) with hu_def
  have hu : u.length = n a := length_binaryWord (w := n a) (a := x - 1) (by omega)
  have hCu := hCm u hu; have hCv := hCm (N (a, u)) (hlen a u hu)
  refine ⟨hu, ?_⟩; by_contra hlt; push Not at hlt
  have hnot1 : ¬ (x = 1 ∧ y < 2 ^ m a - C (a, zeroVertex (n a))) := by
    rintro ⟨rfl, hltz⟩; rw [show u = zeroVertex (n a) by simp [u, binaryWord_zero]] at hy; omega
  unfold plsToSoDSucc at hnone; dsimp only at hnone
  rw [show (decide (1 ≤ x) && decide (x ≤ 2 ^ n a) && decide (1 ≤ y) &&
      decide (y + 1 ≤ 2 ^ m a + 2)) =
        true by simp [hx1, hxN, show 1 ≤ y by omega, show y + 1 ≤ 2 ^ m a + 2 by omega],
    ite_eq_left_of_eq_true _ _ (eq_true rfl), bool_and2_false hnot1,
    ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ← hu_def,
    ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hlt))] at hnone
  exact step_branch_ne_none (by omega) (by omega) hnone

private theorem localOptRel_searchReducible_SoD {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {N : α × List Bool → List Bool} {C : α × List Bool → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hN : ComputableInPolyTime N (encPair enc encBits) encBits)
    (hC : ComputableInPolyTime C (encPair enc encBits) encNat)
    (hlen : PreservesWidth n N) : SearchReducible enc encSoD (localOptRel n N C) SoD := by
  obtain ⟨m, hm, hCm⟩ := exists_potentialBound hn hC
  have hNg : ComputableInPolyTime (fun a => 2 ^ n a) enc encNat := binary_two_pow.comp hn
  have hMg : ComputableInPolyTime (fun a => 2 ^ m a + 2) enc encNat :=
    binary_add' (binary_two_pow.comp hm) (const 2)
  have hF : ComputableInPolyTime (plsToSoDSucc n m N C)
      (encPair enc (encPair encNat encNat)) (encOption encNat) := by
    let encP := encPair enc (encPair encNat encNat)
    have ha := fst enc (encPair encNat encNat)
    have hx := (fst encNat encNat).comp (snd enc (encPair encNat encNat))
    have hy := (snd encNat encNat).comp (snd enc (encPair encNat encNat))
    have hna := hn.comp ha; have hma := hm.comp ha
    have hz := computableInPolyTime_zeroVertex_comp hna
    have hu := binaryWord_polyTime hna
      (binary_sub' hx (ComputableInPolyTime.const (encOut := encNat) 1))
    have hv := hN.comp (ha.prod hu)
    have hCz := hC.comp (ha.prod hz); have hCu := hC.comp (ha.prod hu)
    have hCv := hC.comp (ha.prod hv)
    have h2n := binary_two_pow.comp hna; have h2m := binary_two_pow.comp hma
    have hcDom : ComputableInPolyTime (fun p : α × ℕ × ℕ =>
        decide (1 ≤ p.2.1) && decide (p.2.1 ≤ 2 ^ n p.1) &&
        decide (1 ≤ p.2.2) && decide (p.2.2 + 1 ≤ 2 ^ m p.1 + 2)) encP encBool := by
      have _ := h2n; have _ := h2m; polytime
    have hc1 : ComputableInPolyTime (fun p : α × ℕ × ℕ =>
        decide (p.2.1 = 1) && decide (p.2.2 < 2 ^ m p.1 - C (p.1, zeroVertex (n p.1))))
        encP encBool := by
      have _ := h2m; have _ := hCz; polytime
    have hcLt : ComputableInPolyTime (fun p : α × ℕ × ℕ =>
        decide (C (p.1, N (p.1, binaryWord (n p.1) (p.2.1 - 1))) <
          C (p.1, binaryWord (n p.1) (p.2.1 - 1)))) encP encBool := by
      have _ := hCu; have _ := hCv; polytime
    have hcMid : ComputableInPolyTime (fun p : α × ℕ × ℕ =>
        decide (2 ^ m p.1 - C (p.1, binaryWord (n p.1) (p.2.1 - 1)) ≤ p.2.2) &&
        decide (p.2.2 + 1 < 2 ^ m p.1 -
          C (p.1, N (p.1, binaryWord (n p.1) (p.2.1 - 1))))) encP encBool := by
      have _ := h2m; have _ := hCu; have _ := hCv; polytime
    have hcEnd : ComputableInPolyTime (fun p : α × ℕ × ℕ =>
        decide (p.2.2 + 1 = 2 ^ m p.1 -
          C (p.1, N (p.1, binaryWord (n p.1) (p.2.1 - 1))))) encP encBool := by
      have he1 := binary_add' hy (ComputableInPolyTime.const (encOut := encNat) 1)
      have he2 := binary_sub' h2m hCv
      have h := bool_and.comp ((binary_le' he1 he2).prod (binary_le' he2 he1))
      convert h using 1; funext p
      simp only [Function.comp_apply, Nat.le_antisymm_iff]
      exact Bool.decide_and _ _
    have hnone := ComputableInPolyTime.const (encIn := encP) (encOut := encOption encNat) none
    have hs1 := ComputableInPolyTime.comp (@optionSome _ encNat)
      (ComputableInPolyTime.const (encIn := encP) (encOut := encNat) 1)
    have hsx := ComputableInPolyTime.comp (@optionSome _ encNat) hx
    have hsv := ComputableInPolyTime.comp (@optionSome _ encNat)
      (binary_add' (computableInPolyTime_binaryValue_comp hv)
        (ComputableInPolyTime.const (encIn := encP) (encOut := encNat) 1))
    have hinner := ComputableInPolyTime.ite hcLt
      (ComputableInPolyTime.ite hcMid hsx (ComputableInPolyTime.ite hcEnd hsv hnone)) hnone
    have hres := ComputableInPolyTime.ite hcDom
      (ComputableInPolyTime.ite hc1 hs1 hinner) hnone
    convert hres using 1
    funext p
    unfold plsToSoDSucc
    simp only [Function.comp_apply]
  obtain ⟨code, hcode, hsem⟩ := exists_gridCircuitCode hNg hMg hF
    fun a x y v h => ⟨(plsToSoDSucc_dom hlen a x y v h).2.2.2.2.1,
      (plsToSoDSucc_dom hlen a x y v h).2.2.2.2.2⟩
  let mkInst (a : α) : GridInstance := ⟨2 ^ n a, 2 ^ m a + 2, 1, 0, false, false, code a, code a⟩
  have hvalid : ∀ a, (mkInst a).IsSoD := fun a =>
    ⟨⟨Nat.zero_lt_one, Nat.one_le_two_pow, Nat.le_add_left 2 _,
      fun _ => ⟨rfl, rfl⟩⟩, rfl, rfl, rfl, rfl⟩
  let f (a : α) : SoDInstance := ⟨mkInst a, hvalid a⟩
  have hf := computableInPolyTime_gridSubtype_mk
    (encGridInstance_mk_polyTime hNg hMg (const 1) (const 0) (const false)
      (const false) hcode hcode) hvalid
  let g (p : α × List Bool) : List Bool :=
    if !p.2.getD 0 false && !p.2.getD 1 false && !p.2.getD 2 false then zeroVertex (n p.1)
    else binaryWord (n p.1)
      ((plsToSoDSucc n m N C (p.1, decodeSolX1 (2 ^ n p.1) p.2,
        decodeSolY (2 ^ n p.1) p.2)).getD 1 - 1)
  have hg : ComputableInPolyTime g (encPair enc encBits) encBits := by
    have ha := fst enc encBits; have hw := snd enc encBits
    have hx := computableInPolyTime_decodeSolX1 (hNg.comp ha) hw
    have hy := computableInPolyTime_decodeSolY (hNg.comp ha) hw
    have hx' := optionGetDWithInput (hF.comp (ha.prod (hx.prod hy))) (const 1)
    have hbw := binaryWord_polyTime (hn.comp ha) (binary_sub' hx' (const 1))
    unfold g; polytime
  refine SearchReducible.of_isTotalSearch isTotalSearch_SoD hf hg fun a w hw => ?_
  have hsucc_eq : ∀ x y, (mkInst a).succ x y = plsToSoDSucc n m N C (a, x, y) := fun x y =>
    Option.ext fun x' => by
      change succBar (2 ^ n a) (2 ^ m a + 2) false (code a) (code a) x y = some x' ↔ _
      rw [succBar_eq_some_iff]
      refine ⟨fun ⟨_, h2, _, _h4, hS, _⟩ => by rwa [hsem a x y h2 (by omega)] at hS, fun hF => ?_⟩
      obtain ⟨h1, h2, h3, h4, _, _⟩ := plsToSoDSucc_dom hlen a x y x' hF
      exact ⟨h1, h2, h3, h4, by rw [hsem a x y h2 (by omega), hF], fun h => by cases h⟩
  rcases gridRel_iff.mp hw with ⟨s, rfl, hs⟩
  cases s with
  | missingPigeon x =>
    obtain ⟨hx1, hxA, hS1⟩ := isGridSolution_missingPigeon_iff.mp hs
    have hx : x = 1 := by change x ≤ 1 at hxA; omega
    subst hx; rw [show (f a).1.succ 1 1 = _ from hsucc_eq 1 1] at hS1
    have hg0 : g (a, encodeGridSolution (f a).1.N (f a).1.M (.missingPigeon 1)) =
      zeroVertex (n a) := by
      simp [g, encodeGridSolution_missingPigeon, encodeSolBits_eq]
    rw [hg0, ← binaryWord_zero (n a)]
    have hCz := hCm a (zeroVertex (n a)) (length_zeroVertex (n a))
    have hpz1 : 2 ^ m a - C (a, zeroVertex (n a)) = 1 := by
      by_contra hne; have hltz : 1 < 2 ^ m a - C (a, zeroVertex (n a)) := by omega
      unfold plsToSoDSucc at hS1; dsimp only at hS1
      have hd : (decide (1 ≤ 1) && decide (1 ≤ 2 ^ n a) && decide (1 ≤ 1) &&
          decide (1 + 1 ≤ 2 ^ m a + 2)) = true := by simp [Nat.one_le_two_pow]
      rw [hd] at hS1; simp [hltz] at hS1
    exact plsToSoD_opt_of_none hlen (hCm a) le_rfl Nat.one_le_two_pow
      (by rw [binaryWord_zero]; exact hpz1.symm) hS1
  | invalidHole x =>
    obtain ⟨_, _, x', hSM, -⟩ := isGridSolution_invalidHole_iff.mp hs
    have hpowM : 1 ≤ 2 ^ m a := Nat.one_le_two_pow
    rw [show (f a).1.succ x ((f a).1.M - 1) = plsToSoDSucc n m N C (a, x, 2 ^ m a + 1) from by
      change (mkInst a).succ x (2 ^ m a + 2 - 1) = _; rw [hsucc_eq]; rfl] at hSM
    unfold plsToSoDSucc at hSM; dsimp only at hSM
    split_ifs at hSM with hdom h1 hlt hmid hend
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid; omega
    · simp only [decide_eq_true_eq] at hend; omega
  | interception x y =>
    obtain ⟨hx1, hxN, _, hyM, x', hS1, hS2⟩ := isGridSolution_interception_iff.mp hs
    change x ≤ 2 ^ n a at hxN; change y + 2 ≤ 2 ^ m a + 2 at hyM
    rw [show (f a).1.succ x y = _ from hsucc_eq x y] at hS1
    rw [show (f a).1.succ x' (y + 1) = _ from hsucc_eq x' (y + 1)] at hS2
    have hrt := decodeSolBits_roundtrip (N := 2 ^ n a) (M := 2 ^ m a + 2)
      (b₀ := false) (b₁ := true) (b₂ := false) (x₁ := x) (x₂ := 0) (y := y)
      hxN (Nat.zero_le _) (by omega)
    have hgw : g (a, encodeGridSolution (f a).1.N (f a).1.M (.interception x y)) =
        binaryWord (n a) (x' - 1) := by
      dsimp only [g, f, mkInst]; rw [encodeGridSolution_interception]
      have htag : (encodeSolBits (2 ^ n a) (2 ^ m a + 2) false true false x 0 y).getD 1 false =
          true := by simp [encodeSolBits_eq]
      rw [htag, Bool.not_true, Bool.and_false, Bool.false_and,
        ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), hrt.2.1, hrt.2.2.2, hS1]; rfl
    rw [hgw]
    have hx'b := plsToSoDSucc_dom hlen a x y x' hS1
    unfold plsToSoDSucc at hS1; dsimp only at hS1
    split_ifs at hS1 with hdom h1 hlt hmid hend
    · cases hS1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      by_cases hy1lt : y + 1 < 2 ^ m a - C (a, zeroVertex (n a))
      · unfold plsToSoDSucc at hS2; dsimp only at hS2
        have hd : (decide (1 ≤ 1) && decide (1 ≤ 2 ^ n a) && decide (1 ≤ y + 1) &&
            decide (y + 1 + 1 ≤ 2 ^ m a + 2)) = true := by
          simp [Nat.one_le_two_pow, show y + 1 + 1 ≤ 2 ^ m a + 2 by omega]
        rw [hd] at hS2; simp [hy1lt] at hS2
      · exact plsToSoD_opt_of_none hlen (hCm a) le_rfl Nat.one_le_two_pow
          (by rw [binaryWord_zero]; omega) hS2
    · cases hS1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
      simp only [decide_eq_true_eq] at hlt; exfalso
      unfold plsToSoDSucc at hS2; dsimp only at hS2
      have hnot1 : ¬ (x = 1 ∧ y + 1 < 2 ^ m a - C (a, zeroVertex (n a))) := by
        rintro ⟨rfl, hltz⟩; rw [binaryWord_zero] at hmid; omega
      rw [show (decide (1 ≤ x) && decide (x ≤ 2 ^ n a) && decide (1 ≤ y + 1) &&
          decide (y + 1 + 1 ≤ 2 ^ m a + 2)) =
            true by simp [hx1, hxN, show y + 1 + 1 ≤ 2 ^ m a + 2 by omega],
        ite_eq_left_of_eq_true _ _ (eq_true rfl), bool_and2_false hnot1,
        ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
        ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hlt))] at hS2
      exact step_branch_ne_none (by omega) hmid.2 hS2
    · cases hS1; simp only [decide_eq_true_eq] at hend
      have hv_len := hlen a _ (length_binaryWord (w := n a) (a := x - 1) (by omega))
      have hbwv : binaryWord (n a) (binaryValue (N (a, binaryWord (n a) (x - 1))) + 1 - 1) =
          N (a, binaryWord (n a) (x - 1)) := by
        simpa only [Nat.add_sub_cancel] using binaryWord_binaryValue_of_length_eq hv_len
      exact plsToSoD_opt_of_none hlen (hCm a) hx'b.2.2.2.2.1 hx'b.2.2.2.2.2
        (by rw [hbwv]; exact hend) hS2
  | genesis _ _ => exact (Bool.false_ne_true (isGridSolution_genesis_iff.mp hs).1).elim
  | emptyHole _ => exact (Bool.false_ne_true (isGridSolution_emptyHole_iff.mp hs).1).elim

/-- **Remark 4 (`PLS`)**: Grid `SoD` is `PLS`-complete. -/
theorem SoD_searchComplete : SearchComplete @PLS encSoD SoD := by
  refine ⟨SoD_mem_PLS, fun _ enc R hR => ?_⟩
  obtain ⟨-, n, N, C, hn, hN, hC, hlen, hred⟩ := mem_PLS.mp hR
  exact hred.trans (localOptRel_searchReducible_SoD hn hN hC hlen)

/-! ### Remark 4 (Part 2): `SoPL` is `SOPL`-complete and `EoPL` is `EOPL`-complete -/

private def plWidth (I : GridInstance) : ℕ := I.N.size + I.M.size

private def plEnc (I : GridInstance) (x y : ℕ) : List Bool :=
  binaryWord I.N.size (x - 1) ++ binaryWord I.M.size (y - 1)

private theorem length_plEnc {I : GridInstance} {x y : ℕ} (hx : x ≤ I.N) (hy : y ≤ I.M) :
    (plEnc I x y).length = plWidth I := by
  unfold plEnc plWidth
  rw [List.length_append, length_binaryWord (by have := Nat.lt_size_self I.N; omega),
    length_binaryWord (by have := Nat.lt_size_self I.M; omega)]

private theorem binaryValue_take_plEnc {I : GridInstance} {x y : ℕ} (hx : x ≤ I.N) :
    binaryValue ((plEnc I x y).take I.N.size) = x - 1 := by
  unfold plEnc; rw [List.take_left' (length_binaryWord (by have := Nat.lt_size_self I.N; omega)),
    binaryValue_binaryWord]

private theorem binaryValue_drop_plEnc {I : GridInstance} {x y : ℕ} (hx : x ≤ I.N) :
    binaryValue ((plEnc I x y).drop I.N.size) = y - 1 := by
  unfold plEnc; rw [List.drop_left' (length_binaryWord (by have := Nat.lt_size_self I.N; omega)),
    binaryValue_binaryWord]

private theorem plEnc_decode {I : GridInstance} {u : List Bool} (hu : u.length = plWidth I) :
    plEnc I (binaryValue (u.take I.N.size) + 1) (binaryValue (u.drop I.N.size) + 1) = u := by
  unfold plEnc plWidth at *; simp only [Nat.add_sub_cancel]
  rw [binaryWord_binaryValue_of_length_eq (by simp [hu]),
    binaryWord_binaryValue_of_length_eq (by simp [hu]), List.take_append_drop]

private theorem eq_zeroVertex_plWidth_iff {I : GridInstance} {u : List Bool}
    (hu : u.length = plWidth I) :
    u = zeroVertex (plWidth I) ↔
      binaryValue (u.take I.N.size) + 1 = 1 ∧ binaryValue (u.drop I.N.size) + 1 = 1 := by
  have ht : (u.take I.N.size).length = I.N.size := by simp [hu, plWidth]
  have hd : (u.drop I.N.size).length = I.M.size := by simp [hu, plWidth]
  have hz : zeroVertex (plWidth I) = zeroVertex I.N.size ++ zeroVertex I.M.size :=
    List.replicate_add I.N.size I.M.size false
  constructor
  · rintro rfl
    rw [hz, List.take_left' (length_zeroVertex _), List.drop_left' (length_zeroVertex _),
      binaryValue_zeroVertex, binaryValue_zeroVertex]; exact ⟨rfl, rfl⟩
  · rintro ⟨hx, hy⟩
    rw [← List.take_append_drop I.N.size u, (binaryValue_eq_zero_iff ht).mp (by omega),
      (binaryValue_eq_zero_iff hd).mp (by omega), hz]

private def plSucc (p : GridInstance × List Bool) : List Bool :=
  let I := p.1; let u := p.2
  let x := binaryValue (u.take I.N.size) + 1; let y := binaryValue (u.drop I.N.size) + 1
  if decide (x ≤ I.N) && decide (y + 1 ≤ I.M) && (I.succ x y).isSome then
    plEnc I ((I.succ x y).getD 0) (y + 1)
  else u

private def plPred (p : GridInstance × List Bool) : List Bool :=
  let I := p.1; let u := p.2
  let x := binaryValue (u.take I.N.size) + 1; let y := binaryValue (u.drop I.N.size) + 1
  if decide (x ≤ I.N) && decide (2 ≤ y) && decide (y ≤ I.M) && (I.pred x y).isSome then
    plEnc I ((I.pred x y).getD 0) (y - 1)
  else u

private def plPot (p : GridInstance × List Bool) : ℕ := binaryValue (p.2.drop p.1.N.size) + 1

private theorem preservesWidth_plSucc : PreservesWidth plWidth plSucc := by
  intro I u hu; unfold plSucc; dsimp only
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases hS : I.succ (binaryValue (u.take I.N.size) + 1) (binaryValue (u.drop I.N.size) + 1) with
    | none => simp [hS] at hc
    | some _ =>
      simp only [Option.getD_some]
      exact length_plEnc (succBar_eq_some_bounds hS).2.2.2.2.2 hc.1.2
  · exact hu

private theorem preservesWidth_plPred : PreservesWidth plWidth plPred := by
  intro I u hu; unfold plPred; dsimp only
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases hP : I.pred (binaryValue (u.take I.N.size) + 1) (binaryValue (u.drop I.N.size) + 1) with
    | none => simp [hP] at hc
    | some _ =>
      simp only [Option.getD_some]
      exact length_plEnc (predBar_eq_some_bounds hP).2.2.2.2.2.2 (by omega)
  · exact hu

private theorem hasPotentialOut_pl_iff {I : GridInstance} (hr : I.r = true) {u : List Bool}
    (hu : u.length = plWidth I) :
    hasPotentialOut plWidth plPred plSucc plPot I u = true ↔
      binaryValue (u.take I.N.size) + 1 ≤ I.N ∧ binaryValue (u.drop I.N.size) + 1 + 1 ≤ I.M ∧
      (I.succ (binaryValue (u.take I.N.size) + 1)
        (binaryValue (u.drop I.N.size) + 1)).isSome = true := by
  set x := binaryValue (u.take I.N.size) + 1 with hx_def
  set y := binaryValue (u.drop I.N.size) + 1 with hy_def
  constructor
  · intro hout; obtain ⟨_, hne, _, _⟩ := hasPotentialOut_eq_true_iff.mp hout; by_contra hc
    have hcF : (decide (x ≤ I.N) && decide (y + 1 ≤ I.M) && (I.succ x y).isSome) = false := by
      cases h : decide (x ≤ I.N) && decide (y + 1 ≤ I.M) && (I.succ x y).isSome
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact (hc ⟨h.1.1, h.1.2, h.2⟩).elim
    exact hne (by unfold plSucc; dsimp only; rw [← hx_def, ← hy_def, hcF]; rfl)
  · rintro ⟨hxN, hyM, hsome⟩
    cases hS : I.succ x y with
    | none => simp [hS] at hsome
    | some x' =>
      have hb := succBar_eq_some_bounds hS
      have hP : I.pred x' (y + 1) = some x := by
        change predBar I.N I.M I.r I.S I.P x' (y + 1) = some x
        rw [hr]; exact succBar_eq_some_iff_predBar_eq_some.mp (hr ▸ hS)
      have hSv : plSucc (I, u) = plEnc I x' (y + 1) := by
        unfold plSucc; dsimp only; rw [← hx_def, ← hy_def, hS]; simp [hxN, hyM]
      have hPv : plPred (I, plEnc I x' (y + 1)) = u := by
        unfold plPred; dsimp only
        rw [binaryValue_take_plEnc hb.2.2.2.2.2, binaryValue_drop_plEnc hb.2.2.2.2.2,
          Nat.sub_add_cancel hb.2.2.2.2.1, Nat.add_sub_cancel]
        have hc : (decide (x' ≤ I.N) && decide (2 ≤ y + 1) && decide (y + 1 ≤ I.M) &&
            (I.pred x' (y + 1)).isSome) = true := by
          simp [hb.2.2.2.2.2, show 2 ≤ y + 1 by omega, hyM, hP]
        rw [hc, ite_eq_left_of_eq_true _ _ (eq_true rfl), hP, Option.getD_some,
          Nat.add_sub_cancel]; exact plEnc_decode hu
      have hpot_v : plPot (I, plEnc I x' (y + 1)) = y + 1 := by
        unfold plPot; dsimp only; rw [binaryValue_drop_plEnc hb.2.2.2.2.2, Nat.add_sub_cancel]
      refine hasPotentialOut_eq_true_iff.mpr ⟨by rw [hSv, hPv], fun heq => by
          have := congrArg (fun v => plPot (I, v)) heq
          rw [hSv, hpot_v] at this; change _ = y at this; omega,
        fun heq => by
          rw [hSv] at heq
          have hz := (eq_zeroVertex_plWidth_iff (length_plEnc hb.2.2.2.2.2 hyM)).mp heq
          rw [binaryValue_drop_plEnc hb.2.2.2.2.2, Nat.add_sub_cancel] at hz; omega,
        by rw [hSv, hpot_v]; change y < _; omega⟩

private theorem hasPotentialIn_pl_iff {I : GridInstance} (hr : I.r = true) {u : List Bool}
    (hu : u.length = plWidth I) :
    hasPotentialIn plWidth plPred plSucc plPot I u = true ↔
      binaryValue (u.take I.N.size) + 1 ≤ I.N ∧ 2 ≤ binaryValue (u.drop I.N.size) + 1 ∧
      binaryValue (u.drop I.N.size) + 1 ≤ I.M ∧
      (I.pred (binaryValue (u.take I.N.size) + 1)
        (binaryValue (u.drop I.N.size) + 1)).isSome = true := by
  set x := binaryValue (u.take I.N.size) + 1 with hx_def
  set y := binaryValue (u.drop I.N.size) + 1 with hy_def
  constructor
  · intro hin; obtain ⟨_, hne, _, _⟩ := hasPotentialIn_eq_true_iff.mp hin; by_contra hc
    have hcF : (decide (x ≤ I.N) && decide (2 ≤ y) && decide (y ≤ I.M) &&
        (I.pred x y).isSome) = false := by
      cases h : decide (x ≤ I.N) && decide (2 ≤ y) && decide (y ≤ I.M) && (I.pred x y).isSome
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact (hc ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩).elim
    exact hne (by unfold plPred; dsimp only; rw [← hx_def, ← hy_def, hcF]; rfl)
  · rintro ⟨_, hy2, hyM, hsome⟩
    cases hP : I.pred x y with
    | none => simp [hP] at hsome
    | some x' =>
      have hb := predBar_eq_some_bounds hP
      have hS : I.succ x' (y - 1) = some x := by
        change succBar I.N I.M I.r I.S I.P x' (y - 1) = some x
        rw [hr]; exact succBar_eq_some_iff_predBar_eq_some.mpr
          (by rw [show y - 1 + 1 = y by omega]; exact hr ▸ hP)
      let v := plEnc I x' (y - 1)
      have hv_len : v.length = plWidth I := length_plEnc hb.2.2.2.2.2.2 (by omega)
      have hvt : binaryValue (v.take I.N.size) + 1 = x' := by
        rw [binaryValue_take_plEnc hb.2.2.2.2.2.2, Nat.sub_add_cancel hb.2.2.2.2.2.1]
      have hvd : binaryValue (v.drop I.N.size) + 1 = y - 1 := by
        rw [binaryValue_drop_plEnc hb.2.2.2.2.2.2]; omega
      have hout_v : hasPotentialOut plWidth plPred plSucc plPot I v = true :=
        (hasPotentialOut_pl_iff hr hv_len).mpr
          ⟨by rw [hvt]; exact hb.2.2.2.2.2.2, by rw [hvd]; omega, by rw [hvt, hvd, hS]; rfl⟩
      have hSv : plSucc (I, v) = u := by
        unfold plSucc; dsimp only; rw [hvt, hvd, hS]
        simp only [hb.2.2.2.2.2.2, show y - 1 + 1 = y by omega, hyM, decide_true, Bool.and_self,
          Option.isSome_some, ↓reduceIte, Option.getD_some]
        exact plEnc_decode hu
      exact hSv ▸ hasPotentialIn_of_hasPotentialOut hout_v

private def plSoPLBack (p : GridInstance × List Bool) : List Bool :=
  let I := p.1; let x := binaryValue (p.2.take I.N.size) + 1
  let y := binaryValue (p.2.drop I.N.size) + 1
  if decide (x = 1) && decide (y = 1) then encodeSolBits I.N I.M false false false 1 0 0
  else if decide (y = I.M) then encodeSolBits I.N I.M false false true ((I.pred x y).getD 0) 0 0
  else encodeSolBits I.N I.M false true false ((I.pred x y).getD 0) 0 (y - 1)

private def plEoPLBack (p : GridInstance × List Bool) : List Bool :=
  if hasPotentialOut plWidth plPred plSucc plPot p.1 p.2 then
    encodeSolBits p.1.N p.1.M false true true
      (binaryValue (p.2.take p.1.N.size) + 1) 0 (binaryValue (p.2.drop p.1.N.size) + 1)
  else plSoPLBack p

private theorem computableInPolyTime_plBase :
    ComputableInPolyTime plWidth encGridInstance encUnary ∧
    ComputableInPolyTime plSucc (encPair encGridInstance encBits) encBits ∧
    ComputableInPolyTime plPred (encPair encGridInstance encBits) encBits ∧
    ComputableInPolyTime plPot (encPair encGridInstance encBits) encNat ∧
    ComputableInPolyTime plSoPLBack (encPair encGridInstance encBits) encBits ∧
    ComputableInPolyTime plEoPLBack (encPair encGridInstance encBits) encBits := by
  have hw : ComputableInPolyTime plWidth encGridInstance encUnary :=
    unary_add.comp ((binary_size.comp (encGridInstance_N_polyTime (id' (encIn :=
      encGridInstance)))).prod
      (binary_size.comp (encGridInstance_M_polyTime (id' (encIn := encGridInstance)))))
  have hI := fst encGridInstance encBits; have hu := snd encGridInstance encBits
  have hN := encGridInstance_N_polyTime hI; have hM := encGridInstance_M_polyTime hI
  have hr := encGridInstance_r_polyTime hI
  have hS := encGridInstance_S_polyTime hI; have hP := encGridInstance_P_polyTime hI
  have hNs := binary_size.comp hN; have hMs := binary_size.comp hM
  have hx := binary_add' (computableInPolyTime_binaryValue_comp
    (w := fun p : GridInstance × List Bool => p.2.take p.1.N.size) (by polytime)) (const 1)
  have hy := binary_add' (computableInPolyTime_binaryValue_comp
    (w := fun p : GridInstance × List Bool => p.2.drop p.1.N.size) (by polytime)) (const 1)
  have hsucc := computableInPolyTime_succBar hN hM hr hS hP hx hy
  have hpred := computableInPolyTime_predBar hN hM hr hS hP hx hy
  have hplSucc : ComputableInPolyTime plSucc (encPair encGridInstance encBits) encBits := by
    have hx' := optionGetDWithInput hsucc (const 0)
    have henc : ComputableInPolyTime (fun p : GridInstance × List Bool =>
        plEnc p.1 ((p.1.succ (binaryValue (p.2.take p.1.N.size) + 1)
          (binaryValue (p.2.drop p.1.N.size) + 1)).getD 0)
          (binaryValue (p.2.drop p.1.N.size) + 1 + 1)) (encPair encGridInstance encBits) encBits :=
      bitsAppend (binaryWord_polyTime hNs (binary_sub' hx' (const 1)))
        (binaryWord_polyTime hMs (binary_sub' (binary_add' hy (const 1)) (const 1)))
    unfold plSucc; polytime
  have hplPred : ComputableInPolyTime plPred (encPair encGridInstance encBits) encBits := by
    have hx' := optionGetDWithInput hpred (const 0)
    have henc : ComputableInPolyTime (fun p : GridInstance × List Bool =>
        plEnc p.1 ((p.1.pred (binaryValue (p.2.take p.1.N.size) + 1)
          (binaryValue (p.2.drop p.1.N.size) + 1)).getD 0)
          (binaryValue (p.2.drop p.1.N.size) + 1 - 1)) (encPair encGridInstance encBits) encBits :=
      bitsAppend (binaryWord_polyTime hNs (binary_sub' hx' (const 1)))
        (binaryWord_polyTime hMs (binary_sub' (binary_sub' hy (const 1)) (const 1)))
    unfold plPred; polytime
  have hbackS : ComputableInPolyTime plSoPLBack (encPair encGridInstance encBits) encBits := by
    have hx' := optionGetDWithInput hpred (const 0)
    have hc0 : ComputableInPolyTime (fun p : GridInstance × List Bool =>
        decide (binaryValue (p.2.take p.1.N.size) + 1 = 1) &&
        decide (binaryValue (p.2.drop p.1.N.size) + 1 = 1))
        (encPair encGridInstance encBits) encBool := by polytime
    have hc1 : ComputableInPolyTime (fun p : GridInstance × List Bool =>
        decide (binaryValue (p.2.drop p.1.N.size) + 1 = p.1.M))
        (encPair encGridInstance encBits) encBool := by
      have h := bool_and.comp ((binary_le' hy hM).prod (binary_le' hM hy))
      convert h using 1; funext p
      simp only [Function.comp_apply, Nat.le_antisymm_iff]
      exact Bool.decide_and _ _
    have hbF := ComputableInPolyTime.const (encIn := encPair encGridInstance encBits)
      (encOut := encBool) false
    have hbT := ComputableInPolyTime.const (encIn := encPair encGridInstance encBits)
      (encOut := encBool) true
    have hn0 := ComputableInPolyTime.const (encIn := encPair encGridInstance encBits)
      (encOut := encNat) 0
    have hn1 := ComputableInPolyTime.const (encIn := encPair encGridInstance encBits)
      (encOut := encNat) 1
    have hs0 := computableInPolyTime_encodeSolBits hN hM hbF hbF hbF hn1 hn0 hn0
    have hs1 := computableInPolyTime_encodeSolBits hN hM hbF hbF hbT hx' hn0 hn0
    have hs2 := computableInPolyTime_encodeSolBits hN hM hbF hbT hbF hx' hn0
      (binary_sub' hy (const 1))
    have h := ComputableInPolyTime.ite hc0 hs0 (ComputableInPolyTime.ite hc1 hs1 hs2)
    convert h using 1; funext p; simp only [plSoPLBack]
  have hbackE : ComputableInPolyTime plEoPLBack (encPair encGridInstance encBits) encBits := by
    have hout := computableInPolyTime_hasPotentialOut hw hplPred hplSucc hy
    have hbF := ComputableInPolyTime.const (encIn := encPair encGridInstance encBits)
      (encOut := encBool) false
    have hbT := ComputableInPolyTime.const (encIn := encPair encGridInstance encBits)
      (encOut := encBool) true
    have hn0 := ComputableInPolyTime.const (encIn := encPair encGridInstance encBits)
      (encOut := encNat) 0
    have hsG := computableInPolyTime_encodeSolBits hN hM hbF hbT hbT hx hn0 hy
    have h := ComputableInPolyTime.ite hout hsG hbackS
    convert h using 1; funext p; simp only [plEoPLBack]; rfl
  exact ⟨hw, hplSucc, hplPred, hy, hbackS, hbackE⟩

private theorem gridRel_plSoPLBack_of_sink {I : GridInstance} (hV : I.Valid) (hr : I.r = true)
    (hA : I.A = 1) {u : List Bool}
    (h : sinkOfPotentialLineRel plWidth plPred plSucc plPot I u) :
    GridRel I (plSoPLBack (I, u)) := by
  have hN1 : 1 ≤ I.N := by have := hV.1; have := hV.2.1; omega
  have hM2 : 2 ≤ I.M := hV.2.2.1
  have _hB0 : I.B = 0 := by have := hV.1; omega
  obtain ⟨hu, hout, hzero | hin⟩ := h
  · have hxy := (eq_zeroVertex_plWidth_iff hu).mp hzero
    have hS11 : I.succ 1 1 = none := by
      cases hS : I.succ 1 1 with
      | none => rfl
      | some _ =>
        have ht := (hasPotentialOut_pl_iff hr hu).mpr
          ⟨by rw [hxy.1]; exact hN1, by rw [hxy.2]; omega, by rw [hxy.1, hxy.2, hS]; rfl⟩
        rw [hout] at ht; cases ht
    refine gridRel_iff.mpr ⟨.missingPigeon 1, ?_,
      isGridSolution_missingPigeon_iff.mpr ⟨le_rfl, hA ▸ le_rfl, hS11⟩⟩
    unfold plSoPLBack; dsimp only; rw [hxy.1, hxy.2, encodeGridSolution_missingPigeon]; rfl
  · obtain ⟨hxN, hy2, hyM, hpsome⟩ := (hasPotentialIn_pl_iff hr hu).mp hin
    set x := binaryValue (u.take I.N.size) + 1 with hx_def
    set y := binaryValue (u.drop I.N.size) + 1 with hy_def
    cases hP : I.pred x y with
    | none => simp [hP] at hpsome
    | some x' =>
      have hb := predBar_eq_some_bounds hP
      have hS : I.succ x' (y - 1) = some x := by
        change succBar I.N I.M I.r I.S I.P x' (y - 1) = some x
        rw [hr]; exact succBar_eq_some_iff_predBar_eq_some.mpr
          (by rw [show y - 1 + 1 = y by omega]; exact hr ▸ hP)
      have hnot11 : ¬ (x = 1 ∧ y = 1) := by omega
      by_cases hyE : y = I.M
      · refine gridRel_iff.mpr ⟨.invalidHole x', ?_,
          isGridSolution_invalidHole_iff.mpr ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2, x,
            hyE ▸ hS, by omega⟩⟩
        unfold plSoPLBack; dsimp only
        rw [← hx_def, ← hy_def, bool_and2_false hnot11, encodeGridSolution_invalidHole,
          ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
          ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hyE)), hP]; rfl
      · have hS2 : I.succ x y = none := by
          cases h2 : I.succ x y with
          | none => rfl
          | some _ =>
            have ht := (hasPotentialOut_pl_iff hr hu).mpr
              ⟨hxN, by omega, by rw [← hx_def, ← hy_def, h2]; rfl⟩
            rw [hout] at ht; cases ht
        refine gridRel_iff.mpr ⟨.interception x' (y - 1), ?_,
          isGridSolution_interception_iff.mpr ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2, by omega,
            by omega, x, hS, by rwa [show y - 1 + 1 = y by omega]⟩⟩
        unfold plSoPLBack; dsimp only
        rw [← hx_def, ← hy_def, bool_and2_false hnot11, encodeGridSolution_interception,
          ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
          decide_eq_false hyE, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), hP]; rfl

private theorem gridRel_plEoPLBack_of_end {I : GridInstance} (hV : I.Valid) (hr : I.r = true)
    (hb : I.b = true) (hA : I.A = 1) {u : List Bool}
    (h : endOfPotentialLineRel plWidth plPred plSucc plPot I u) :
    GridRel I (plEoPLBack (I, u)) := by
  obtain ⟨hlen, hpar⟩ := h
  cases hout : hasPotentialOut plWidth plPred plSucc plPot I u
  · rw [show plEoPLBack (I, u) = plSoPLBack (I, u) by unfold plEoPLBack; simp [hout]]
    refine gridRel_plSoPLBack_of_sink hV hr hA ⟨hlen, hout, ?_⟩
    by_cases hz : u = zeroVertex (plWidth I)
    · exact .inl hz
    · right; cases hin : hasPotentialIn plWidth plPred plSucc plPot I u
      · simp [hout, hin, hz] at hpar
      · rfl
  · rw [show plEoPLBack (I, u) = encodeSolBits I.N I.M false true true
        (binaryValue (u.take I.N.size) + 1) 0 (binaryValue (u.drop I.N.size) + 1) by
      unfold plEoPLBack; simp [hout]]
    have hne : u ≠ zeroVertex (plWidth I) := by
      rintro rfl
      have hin0 := hasPotentialIn_zeroVertex plWidth plPred plSucc plPot I
      simp [hout, hin0] at hpar
    have hin : hasPotentialIn plWidth plPred plSucc plPot I u = false := by
      cases h : hasPotentialIn plWidth plPred plSucc plPot I u
      · rfl
      · simp [hout, h, hne] at hpar
    obtain ⟨hxN, hyM, hsome⟩ := (hasPotentialOut_pl_iff hr hlen).mp hout
    set x := binaryValue (u.take I.N.size) + 1 with hx_def
    set y := binaryValue (u.drop I.N.size) + 1 with hy_def
    have hnot11 : ¬ (x ≤ I.A ∧ y = 1) := fun ⟨_hxA, hy1⟩ =>
      hne ((eq_zeroVertex_plWidth_iff hlen).mpr ⟨by omega, hy1⟩)
    have hPnone : I.pred x y = none := by
      by_cases hy2 : 2 ≤ y
      · cases hP : I.pred x y with
        | none => rfl
        | some _ =>
          have ht := (hasPotentialIn_pl_iff hr hlen).mpr
            ⟨hxN, hy2, by omega, by rw [← hx_def, ← hy_def, hP]; rfl⟩
          rw [hin] at ht; cases ht
      · change predBar I.N I.M I.r I.S I.P x y = none; rw [predBar_eq]
        have hf : ¬ (I.r = true ∧ 1 ≤ x ∧ x ≤ I.N ∧ 2 ≤ y ∧ y ≤ I.M) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
    exact gridRel_iff.mpr ⟨.genesis x y, encodeGridSolution_genesis _ _ _ _,
      isGridSolution_genesis_iff.mpr ⟨hr, hb, by omega, hxN, by omega, hyM, hnot11, hsome, hPnone⟩⟩

/-- Grid `SoPL` belongs to `SOPL`. -/
theorem SoPL_mem_SOPL : SoPL ∈ SOPL encSoPL := by
  obtain ⟨hw, hS, hP, hV, hbackS, _⟩ := computableInPolyTime_plBase
  have hval := computableInPolyTime_gridSubtype_val (P := GridInstance.IsSoPL)
  have hpair := (hval.comp (fst encSoPL encBits)).prod (snd encSoPL encBits)
  exact mem_SOPL.mpr ⟨SoPL_mem_FNP, fun I => plWidth I.1, fun p => plPred (p.1.1, p.2),
    fun p => plSucc (p.1.1, p.2), fun p => plPot (p.1.1, p.2),
    hw.comp hval, hP.comp hpair, hS.comp hpair, hV.comp hpair,
    fun I _ hu => preservesWidth_plPred I.1 _ hu, fun I _ hu => preservesWidth_plSucc I.1 _ hu,
    SearchReducible.of_isTotalSearch
      (isTotalSearch_sinkOfPotentialLineRel fun I _ hu => preservesWidth_plSucc I.1 _ hu)
      ComputableInPolyTime.id' (hbackS.comp hpair) fun I _ hu =>
        gridRel_plSoPLBack_of_sink I.2.1 I.2.2.1 I.2.2.2.2.1 hu⟩

/-- Grid `EoPL` belongs to `EOPL`. -/
theorem EoPL_mem_EOPL : EoPL ∈ EOPL encEoPL := by
  obtain ⟨hw, hS, hP, hV, _, hbackE⟩ := computableInPolyTime_plBase
  have hval := computableInPolyTime_gridSubtype_val (P := GridInstance.IsEoPL)
  have hpair := (hval.comp (fst encEoPL encBits)).prod (snd encEoPL encBits)
  exact mem_EOPL.mpr ⟨EoPL_mem_FNP, fun I => plWidth I.1, fun p => plPred (p.1.1, p.2),
    fun p => plSucc (p.1.1, p.2), fun p => plPot (p.1.1, p.2),
    hw.comp hval, hP.comp hpair, hS.comp hpair, hV.comp hpair,
    fun I _ hu => preservesWidth_plPred I.1 _ hu, fun I _ hu => preservesWidth_plSucc I.1 _ hu,
    SearchReducible.of_isTotalSearch
      (isTotalSearch_endOfPotentialLineRel fun I _ hu => preservesWidth_plSucc I.1 _ hu)
      ComputableInPolyTime.id' (hbackE.comp hpair) fun I _ hu =>
        gridRel_plEoPLBack_of_end I.2.1 I.2.2.1 I.2.2.2.1 I.2.2.2.2.1 hu⟩

private def plToGridSucc {α : Type} (n' m' : α → ℕ) (P' S' : α × List Bool → List Bool)
    (V' : α × List Bool → ℕ) (p : α × ℕ × ℕ) : Option ℕ :=
  let a := p.1; let x := p.2.1; let y := p.2.2
  if decide (1 ≤ x) && decide (x ≤ 2 ^ n' a) && decide (1 ≤ y) && decide (y + 1 ≤ 2 ^ m' a + 1) then
    let u := binaryWord (n' a) (x - 1)
    if hasPotentialOut n' P' S' V' a u then
      let v := S' (a, u)
      if decide (V' (a, u) + 1 ≤ y) && decide (y + 1 < V' (a, v) + 1) then some x
      else if decide (y + 1 = V' (a, v) + 1) then some (binaryValue v + 1)
      else none
    else none
  else none

private def plToGridPred {α : Type} (n' m' : α → ℕ) (P' S' : α × List Bool → List Bool)
    (V' : α × List Bool → ℕ) (p : α × ℕ × ℕ) : Option ℕ :=
  let a := p.1; let x := p.2.1; let y := p.2.2
  if decide (1 ≤ x) && decide (x ≤ 2 ^ n' a) && decide (2 ≤ y) && decide (y ≤ 2 ^ m' a + 1) then
    let u := binaryWord (n' a) (x - 1)
    if hasPotentialOut n' P' S' V' a u &&
        decide (V' (a, u) + 1 < y) && decide (y < V' (a, S' (a, u)) + 1) then some x
    else if hasPotentialIn n' P' S' V' a u && decide (y = V' (a, u) + 1) then
      some (binaryValue (P' (a, u)) + 1)
    else none
  else none

private theorem plToGridSucc_dom {α : Type} {n' m' : α → ℕ} {P' S' : α × List Bool → List Bool}
    {V' : α × List Bool → ℕ} (hS_len : PreservesWidth n' S') (a : α) (x y v : ℕ)
    (h : plToGridSucc n' m' P' S' V' (a, x, y) = some v) :
    1 ≤ x ∧ x ≤ 2 ^ n' a ∧ 1 ≤ y ∧ y + 1 ≤ 2 ^ m' a + 1 ∧ 1 ≤ v ∧ v ≤ 2 ^ n' a := by
  unfold plToGridSucc at h; dsimp only at h
  split_ifs at h with hdom hout hmid hend
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    exact ⟨hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2, hdom.1.1.1, hdom.1.1.2⟩
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    have hv := hS_len a _ (length_binaryWord (w := n' a) (a := x - 1) (by omega))
    have hlt := binaryValue_lt_two_pow (S' (a, binaryWord (n' a) (x - 1))); rw [hv] at hlt
    exact ⟨hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2, by omega, by omega⟩

private theorem plToGridPred_dom {α : Type} {n' m' : α → ℕ} {P' S' : α × List Bool → List Bool}
    {V' : α × List Bool → ℕ} (hP_len : PreservesWidth n' P') (a : α) (x y v : ℕ)
    (h : plToGridPred n' m' P' S' V' (a, x, y) = some v) :
    1 ≤ x ∧ x ≤ 2 ^ n' a ∧ 2 ≤ y ∧ y ≤ 2 ^ m' a + 1 ∧ 1 ≤ v ∧ v ≤ 2 ^ n' a := by
  unfold plToGridPred at h; dsimp only at h
  split_ifs at h with hdom h1 h2
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    exact ⟨hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2, hdom.1.1.1, hdom.1.1.2⟩
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    have hv := hP_len a _ (length_binaryWord (w := n' a) (a := x - 1) (by omega))
    have hlt := binaryValue_lt_two_pow (P' (a, binaryWord (n' a) (x - 1))); rw [hv] at hlt
    exact ⟨hdom.1.1.1, hdom.1.1.2, hdom.1.2, hdom.2, by omega, by omega⟩

private theorem plToGridSucc_iff_plToGridPred {α : Type} {n' m' : α → ℕ}
    {P' S' : α × List Bool → List Bool} {V' : α × List Bool → ℕ}
    (hP_len : PreservesWidth n' P') (hS_len : PreservesWidth n' S') (a : α) (x x' y : ℕ) :
    plToGridSucc n' m' P' S' V' (a, x, y) = some x' ↔
      plToGridPred n' m' P' S' V' (a, x', y + 1) = some x := by
  constructor
  · intro hS
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := plToGridSucc_dom hS_len a x y x' hS
    unfold plToGridSucc at hS; dsimp only at hS
    split_ifs at hS with _ hout hmid hend
    · cases hS; simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
      unfold plToGridPred; dsimp only
      simp [h1, h2, show 2 ≤ y + 1 by omega, h4, hout,
        show V' (a, binaryWord (n' a) (x - 1)) + 1 < y + 1 by omega, hmid.2]
    · cases hS; simp only [decide_eq_true_eq] at hend
      set u := binaryWord (n' a) (x - 1)
      have hv_len := hS_len a u (length_binaryWord (w := n' a) (a := x - 1) (by omega))
      have hbwv : binaryWord (n' a) (binaryValue (S' (a, u)) + 1 - 1) = S' (a, u) := by
        simpa only [Nat.add_sub_cancel] using binaryWord_binaryValue_of_length_eq hv_len
      unfold plToGridPred; dsimp only
      have hnf : decide (V' (a, S' (a, u)) + 1 < y + 1) = false := decide_eq_false (by omega)
      simp only [h5, h6, show 2 ≤ y + 1 by omega, h4, decide_true, Bool.and_self, ↓reduceIte,
        hbwv, hnf, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        hasPotentialIn_of_hasPotentialOut hout, decide_eq_true hend,
        (hasPotentialOut_eq_true_iff.mp hout).1]
      simp [u, Nat.sub_add_cancel h1]
  · intro hP
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := plToGridPred_dom hP_len a x' (y + 1) x hP
    unfold plToGridPred at hP; dsimp only at hP
    split_ifs at hP with _ h1c h2c
    · cases hP; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1c
      unfold plToGridSucc; dsimp only
      simp [h1, h2, show 1 ≤ y by omega, h4, h1c.1.1,
        show V' (a, binaryWord (n' a) (x - 1)) + 1 ≤ y by omega, h1c.2]
    · cases hP; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2c
      set u' := binaryWord (n' a) (x' - 1)
      have hw_len := hP_len a u' (length_binaryWord (w := n' a) (a := x' - 1) (by omega))
      have hbww : binaryWord (n' a) (binaryValue (P' (a, u')) + 1 - 1) = P' (a, u') := by
        simpa only [Nat.add_sub_cancel] using binaryWord_binaryValue_of_length_eq hw_len
      unfold plToGridSucc; dsimp only
      have hnf : decide (y + 1 < V' (a, u') + 1) = false := decide_eq_false (by omega)
      simp only [h5, h6, show 1 ≤ y by omega, h4, decide_true, Bool.and_self, ↓reduceIte,
        hbww, hasPotentialOut_of_hasPotentialIn h2c.1, (hasPotentialIn_eq_true_iff.mp h2c.1).1,
        hnf, Bool.and_false, Bool.false_eq_true, decide_eq_true h2c.2]
      simp [u', Nat.sub_add_cancel h1]

private theorem computableInPolyTime_plToGrid {α : Type} {enc : α ↪ List Bool}
    {n' m' : α → ℕ} {P' S' : α × List Bool → List Bool} {V' : α × List Bool → ℕ}
    (hn' : ComputableInPolyTime n' enc encUnary) (hm' : ComputableInPolyTime m' enc encUnary)
    (hP' : ComputableInPolyTime P' (encPair enc encBits) encBits)
    (hS' : ComputableInPolyTime S' (encPair enc encBits) encBits)
    (hV' : ComputableInPolyTime V' (encPair enc encBits) encNat) :
    ComputableInPolyTime (plToGridSucc n' m' P' S' V')
      (encPair enc (encPair encNat encNat)) (encOption encNat) ∧
    ComputableInPolyTime (plToGridPred n' m' P' S' V')
      (encPair enc (encPair encNat encNat)) (encOption encNat) := by
  have ha := fst enc (encPair encNat encNat)
  have hx := (fst encNat encNat).comp (snd enc (encPair encNat encNat))
  have _hy := (snd encNat encNat).comp (snd enc (encPair encNat encNat))
  have hna := hn'.comp ha; have _hma := hm'.comp ha
  have hu := binaryWord_polyTime hna (binary_sub' hx (const 1))
  have hpair := ha.prod hu; have hSu := hS'.comp hpair; have hPu := hP'.comp hpair
  have hVu := hV'.comp hpair; have hVSu := hV'.comp (ha.prod hSu)
  have hout := (computableInPolyTime_hasPotentialOut hn' hP' hS' hV').comp hpair
  have hin := (computableInPolyTime_hasPotentialIn hn' hP' hS' hV').comp hpair
  exact ⟨by unfold plToGridSucc; polytime, by unfold plToGridPred; polytime⟩

private theorem plGrid_interception_sol {α : Type} {n' m' : α → ℕ}
    {P' S' : α × List Bool → List Bool} {V' : α × List Bool → ℕ}
    (hS'_len : PreservesWidth n' S') {a : α} {x y x' : ℕ}
    (hx1 : 1 ≤ x) (hxN : x ≤ 2 ^ n' a) (hyM : y + 2 ≤ 2 ^ m' a + 1)
    (hS1 : plToGridSucc n' m' P' S' V' (a, x, y) = some x')
    (hS2 : plToGridSucc n' m' P' S' V' (a, x', y + 1) = none) :
    sinkOfPotentialLineRel n' P' S' V' a (binaryWord (n' a) (x' - 1)) := by
  have hS1' := hS1; unfold plToGridSucc at hS1'; dsimp only at hS1'
  split_ifs at hS1' with _ hout hmid hend
  · cases hS1'; exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
    unfold plToGridSucc at hS2; dsimp only at hS2
    simp only [hx1, hxN, show 1 ≤ y + 1 by omega, show y + 1 + 1 ≤ 2 ^ m' a + 1 by omega,
      decide_true, Bool.and_self, ↓reduceIte, hout] at hS2
    exact step_branch_ne_none (by omega) hmid.2 hS2
  · cases hS1'; simp only [decide_eq_true_eq] at hend
    have hv_len := hS'_len a _ (length_binaryWord (w := n' a) (a := x - 1) (by omega))
    have hbwv : binaryWord (n' a) (binaryValue (S' (a, binaryWord (n' a) (x - 1))) + 1 - 1) =
        S' (a, binaryWord (n' a) (x - 1)) := by
      simpa only [Nat.add_sub_cancel] using binaryWord_binaryValue_of_length_eq hv_len
    rw [hbwv]
    refine ⟨hv_len, ?_, .inr (hasPotentialIn_of_hasPotentialOut hout)⟩
    cases ho : hasPotentialOut n' P' S' V' a (S' (a, binaryWord (n' a) (x - 1)))
    · rfl
    · exfalso
      have hxb := plToGridSucc_dom hS'_len a x y _ hS1
      have hVlt := (hasPotentialOut_eq_true_iff.mp ho).2.2.2
      unfold plToGridSucc at hS2; dsimp only at hS2
      simp only [hxb.2.2.2.2.1, hxb.2.2.2.2.2, show 1 ≤ y + 1 by omega,
        show y + 1 + 1 ≤ 2 ^ m' a + 1 by omega, decide_true, Bool.and_self, ↓reduceIte,
        hbwv, ho] at hS2
      exact step_branch_ne_none (by omega) (by omega) hS2

private theorem plGrid_genesis_sol {α : Type} {n' m' : α → ℕ}
    {P' S' : α × List Bool → List Bool} {V' : α × List Bool → ℕ}
    {a : α} (hV0 : V' (a, zeroVertex (n' a)) = 0) {x y : ℕ}
    (hx1 : 1 ≤ x) (hxN : x ≤ 2 ^ n' a) (hy1 : 1 ≤ y) (hyM : y + 1 ≤ 2 ^ m' a + 1)
    (hnot11 : ¬ (x ≤ 1 ∧ y = 1))
    (hSsome : (plToGridSucc n' m' P' S' V' (a, x, y)).isSome = true)
    (hPnone : plToGridPred n' m' P' S' V' (a, x, y) = none) :
    endOfPotentialLineRel n' P' S' V' a (binaryWord (n' a) (x - 1)) := by
  set u := binaryWord (n' a) (x - 1) with hu_def
  have hu_len : u.length = n' a := length_binaryWord (w := n' a) (a := x - 1) (by omega)
  have hout : hasPotentialOut n' P' S' V' a u = true := by
    cases ho : hasPotentialOut n' P' S' V' a u
    · unfold plToGridSucc at hSsome; dsimp only at hSsome
      simp [hx1, hxN, hy1, hyM, ← hu_def, ho] at hSsome
    · rfl
  have hyle : V' (a, u) + 1 ≤ y ∧ y < V' (a, S' (a, u)) + 1 := by
    have hVlt := (hasPotentialOut_eq_true_iff.mp hout).2.2.2
    unfold plToGridSucc at hSsome; dsimp only at hSsome
    simp only [hx1, hxN, hy1, hyM, decide_true, Bool.and_self, ↓reduceIte, ← hu_def, hout] at hSsome
    split_ifs at hSsome with hmid hend
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid; omega
    · simp only [decide_eq_true_eq] at hend; omega
    · simp at hSsome
  have hy_eq : y = V' (a, u) + 1 := by
    by_contra hne; have hlt : V' (a, u) + 1 < y := by omega
    unfold plToGridPred at hPnone; dsimp only at hPnone
    simp [hx1, hxN, show 2 ≤ y by omega, show y ≤ 2 ^ m' a + 1 by omega,
      ← hu_def, hout, hlt, hyle.2] at hPnone
  have hnez : u ≠ zeroVertex (n' a) := fun hz => by
    have hx1' : x = 1 := by
      have := congrArg binaryValue hz
      rw [hu_def, binaryValue_binaryWord, binaryValue_zeroVertex] at this; omega
    exact hnot11 ⟨by omega, by rw [hy_eq, hz, hV0]⟩
  have hin : hasPotentialIn n' P' S' V' a u = false := by
    cases hi : hasPotentialIn n' P' S' V' a u
    · rfl
    · exfalso
      have hVpos : 0 < V' (a, u) := by have := (hasPotentialIn_eq_true_iff.mp hi).2.2.2; omega
      unfold plToGridPred at hPnone; dsimp only at hPnone
      have hnf : decide (V' (a, u) + 1 < y) = false := decide_eq_false (by omega)
      simp [hx1, hxN, show 2 ≤ y by omega, show y ≤ 2 ^ m' a + 1 by omega,
        ← hu_def, hnf, hi, decide_eq_true hy_eq] at hPnone
  exact ⟨hu_len, by simp [hin, hout, hnez]⟩

private theorem plGrid_no_missing_or_invalid {α : Type} {n' m' : α → ℕ}
    {P' S' : α × List Bool → List Bool} {V' : α × List Bool → ℕ}
    (hS'_len : PreservesWidth n' S') {a : α}
    (hV0 : V' (a, zeroVertex (n' a)) = 0)
    (hout0 : hasPotentialOut n' P' S' V' a (zeroVertex (n' a)) = true)
    (hBm : ∀ w, w.length = n' a → V' (a, w) < 2 ^ m' a) :
    plToGridSucc n' m' P' S' V' (a, 1, 1) ≠ none ∧
      ∀ x, plToGridSucc n' m' P' S' V' (a, x, 2 ^ m' a) = none := by
  refine ⟨fun hS1 => ?_, fun x => ?_⟩
  · have hVlt : 0 < V' (a, S' (a, zeroVertex (n' a))) :=
      hV0 ▸ (hasPotentialOut_eq_true_iff.mp hout0).2.2.2
    unfold plToGridSucc at hS1; dsimp only at hS1
    simp only [le_rfl, Nat.one_le_two_pow, Nat.add_le_add_right Nat.one_le_two_pow 1, decide_true,
      Bool.and_self, ↓reduceIte, Nat.sub_self, binaryWord_zero, hout0] at hS1
    exact step_branch_ne_none (by omega) (by omega) hS1
  · unfold plToGridSucc; dsimp only
    split_ifs with hdom _ hmid hend
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom hmid
      have hB := hBm _ (hS'_len a _ (length_binaryWord (w := n' a) (a := x - 1) (by omega))); omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom; simp only [decide_eq_true_eq] at hend
      have hB := hBm _ (hS'_len a _ (length_binaryWord (w := n' a) (a := x - 1) (by omega))); omega
    · rfl
    · rfl
    · rfl

private theorem exists_plGrid_codes {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {P S : α × List Bool → List Bool} {V : α × List Bool → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encPair enc encBits) encBits)
    (hS : ComputableInPolyTime S (encPair enc encBits) encBits)
    (hV : ComputableInPolyTime V (encPair enc encBits) encNat)
    (hP_len : PreservesWidth n P) (hS_len : PreservesWidth n S) :
    ∃ (m' : α → ℕ) (cS cP : α → CircuitCode),
      ComputableInPolyTime m' enc encUnary ∧
      ComputableInPolyTime cS enc encCode ∧ ComputableInPolyTime cP enc encCode ∧
      ComputableInPolyTime (plToGridSucc (normalizedPotentialWidth n) m'
        (normalizedPotentialPred n P S V) (normalizedPotentialSucc n P S V)
        (normalizedPotential V)) (encPair enc (encPair encNat encNat)) (encOption encNat) ∧
      (∀ a w, w.length = normalizedPotentialWidth n a → normalizedPotential V (a, w) < 2 ^ m' a) ∧
      (∀ a x y, succBar (2 ^ normalizedPotentialWidth n a) (2 ^ m' a + 1) true (cS a) (cP a) x y =
        plToGridSucc (normalizedPotentialWidth n) m' (normalizedPotentialPred n P S V)
          (normalizedPotentialSucc n P S V) (normalizedPotential V) (a, x, y)) ∧
      (∀ a x y, predBar (2 ^ normalizedPotentialWidth n a) (2 ^ m' a + 1) true (cS a) (cP a) x y =
        plToGridPred (normalizedPotentialWidth n) m' (normalizedPotentialPred n P S V)
          (normalizedPotentialSucc n P S V) (normalizedPotential V) (a, x, y)) := by
  have hn' := computableInPolyTime_normalizedPotentialWidth hn
  have hP' := computableInPolyTime_normalizedPotentialPred hn hP hS hV
  have hS' := computableInPolyTime_normalizedPotentialSucc hn hP hS hV
  have hV' := computableInPolyTime_normalizedPotential hV
  have hP'_len : PreservesWidth (normalizedPotentialWidth n) (normalizedPotentialPred n P S V) :=
    fun a _ hw => length_normalizedPotentialPred (hP_len a) hw
  have hS'_len : PreservesWidth (normalizedPotentialWidth n) (normalizedPotentialSucc n P S V) :=
    fun a _ hw => length_normalizedPotentialSucc (hS_len a) hw
  obtain ⟨m', hm', hBm⟩ := exists_normalizedPotentialBound hn hV
  have hNg : ComputableInPolyTime (fun a => 2 ^ normalizedPotentialWidth n a) enc encNat :=
    binary_two_pow.comp hn'
  have hMg : ComputableInPolyTime (fun a => 2 ^ m' a + 1) enc encNat :=
    binary_add' (binary_two_pow.comp hm') (const 1)
  obtain ⟨hFS, hFP⟩ := computableInPolyTime_plToGrid hn' hm' hP' hS' hV'
  obtain ⟨cS, hcS, hsemS⟩ := exists_gridCircuitCode hNg hMg hFS fun a x y v h =>
    ⟨(plToGridSucc_dom hS'_len a x y v h).2.2.2.2.1, (plToGridSucc_dom hS'_len a x y v h).2.2.2.2.2⟩
  obtain ⟨cP, hcP, hsemP⟩ := exists_gridCircuitCode hNg hMg hFP fun a x y v h =>
    ⟨(plToGridPred_dom hP'_len a x y v h).2.2.2.2.1, (plToGridPred_dom hP'_len a x y v h).2.2.2.2.2⟩
  have hcons := fun a => succBar_predBar_of_consistent (hsemS a) (hsemP a)
    (plToGridSucc_dom hS'_len a) (plToGridPred_dom hP'_len a)
    (plToGridSucc_iff_plToGridPred hP'_len hS'_len a)
  exact ⟨m', cS, cP, hm', hcS, hcP, hFS, hBm, fun a => (hcons a).1, fun a => (hcons a).2⟩

/-- **Remark 4 (`SOPL`)**: Grid `SoPL` is `SOPL`-complete. -/
theorem SoPL_searchComplete : SearchComplete @SOPL encSoPL SoPL := by
  refine ⟨SoPL_mem_SOPL, fun α enc R hR => ?_⟩
  obtain ⟨-, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len, hred⟩ := mem_SOPL.mp hR
  obtain ⟨m', cS, cP, hm', hcS, hcP, hFS, hBm, hsuccEq, _⟩ :=
    exists_plGrid_codes hn hP hS hV hP_len hS_len
  let n' := normalizedPotentialWidth n
  have hn' := computableInPolyTime_normalizedPotentialWidth hn
  have hS'_len : PreservesWidth n' (normalizedPotentialSucc n P S V) :=
    fun a _ hw => length_normalizedPotentialSucc (hS_len a) hw
  have hNg : ComputableInPolyTime (fun a => 2 ^ n' a) enc encNat := binary_two_pow.comp hn'
  have hMg : ComputableInPolyTime (fun a => 2 ^ m' a + 1) enc encNat :=
    binary_add' (binary_two_pow.comp hm') (const 1)
  let mkInst (a : α) : GridInstance := ⟨2 ^ n' a, 2 ^ m' a + 1, 1, 0, true, false, cS a, cP a⟩
  have hvalid : ∀ a, (mkInst a).IsSoPL := fun a =>
    ⟨⟨Nat.zero_lt_one, Nat.one_le_two_pow,
      by dsimp [mkInst]; have := @Nat.one_le_two_pow (m' a); omega, fun h => by cases h⟩,
      rfl, rfl, rfl, rfl⟩
  have hf := computableInPolyTime_gridSubtype_mk
    (encGridInstance_mk_polyTime hNg hMg (const 1) (const 0) (const true)
      (const false) hcS hcP) hvalid
  let g (p : α × List Bool) : List Bool :=
    (binaryWord (n' p.1) ((plToGridSucc n' m' (normalizedPotentialPred n P S V)
      (normalizedPotentialSucc n P S V) (normalizedPotential V)
      (p.1, decodeSolX1 (2 ^ n' p.1) p.2, decodeSolY (2 ^ n' p.1) p.2)).getD 1 - 1)).tail
  have hg : ComputableInPolyTime g (encPair enc encBits) encBits := by
    have ha := fst enc encBits; have hw := snd enc encBits
    have hx := computableInPolyTime_decodeSolX1 (hNg.comp ha) hw
    have hy := computableInPolyTime_decodeSolY (hNg.comp ha) hw
    have hx' := optionGetDWithInput (hFS.comp (ha.prod (hx.prod hy))) (const 1)
    have hbw := binaryWord_polyTime (hn'.comp ha) (binary_sub' hx' (const 1))
    unfold g; polytime
  refine hred.trans (SearchReducible.of_isTotalSearch isTotalSearch_SoPL hf hg fun a w hw => ?_)
  have hno := plGrid_no_missing_or_invalid hS'_len (normalizedPotential_zeroVertex n V a)
    (hasPotentialOut_normalized_zeroVertex n P S V a) (hBm a)
  rcases gridRel_iff.mp hw with ⟨s, rfl, hs⟩
  cases s with
  | missingPigeon x =>
    obtain ⟨hx1, hxA, hS1⟩ := isGridSolution_missingPigeon_iff.mp hs
    have hx : x = 1 := by dsimp only [mkInst] at hxA; omega
    subst hx; exact (hno.1 (by rw [← hsuccEq a 1 1]; exact hS1)).elim
  | invalidHole x =>
    obtain ⟨_, _, x', hSM, -⟩ := isGridSolution_invalidHole_iff.mp hs
    change succBar (2 ^ n' a) (2 ^ m' a + 1) true (cS a) (cP a) x (2 ^ m' a + 1 - 1) =
      some x' at hSM
    rw [hsuccEq, Nat.add_sub_cancel, hno.2 x] at hSM; cases hSM
  | interception x y =>
    obtain ⟨hx1, hxN, _, hyM, x', hS1, hS2⟩ := isGridSolution_interception_iff.mp hs
    have hb := isGridSolution_bounds (hvalid a).1 hs
    have hrt := decodeSolBits_roundtrip (N := 2 ^ n' a) (M := 2 ^ m' a + 1)
      (b₀ := false) (b₁ := true) (b₂ := false) (x₁ := x) (x₂ := 0) (y := y)
      hb.1 (Nat.zero_le _) hb.2
    rw [show (mkInst a).succ x y = _ from hsuccEq a x y] at hS1
    rw [show (mkInst a).succ x' (y + 1) = _ from hsuccEq a x' (y + 1)] at hS2
    obtain ⟨u0, hu0, hsol⟩ := sinkOfPotentialLineRel_normalized_iff.mp
      (plGrid_interception_sol hS'_len hx1 hxN hyM hS1 hS2)
    dsimp only [g, mkInst]; rw [encodeGridSolution_interception, hrt.2.1, hrt.2.2.2, hS1,
      Option.getD_some, hu0]; exact hsol
  | genesis _ _ => exact (Bool.false_ne_true (isGridSolution_genesis_iff.mp hs).2.1).elim
  | emptyHole _ => exact (Bool.false_ne_true (isGridSolution_emptyHole_iff.mp hs).2.1).elim

/-- **Remark 4 (`EOPL`)**: Grid `EoPL` is `EOPL`-complete. -/
theorem EoPL_searchComplete : SearchComplete @EOPL encEoPL EoPL := by
  refine ⟨EoPL_mem_EOPL, fun α enc R hR => ?_⟩
  obtain ⟨-, n, P, S, V, hn, hP, hS, hV, hP_len, hS_len, hred⟩ := mem_EOPL.mp hR
  obtain ⟨m', cS, cP, hm', hcS, hcP, hFS, hBm, hsuccEq, hpredEq⟩ :=
    exists_plGrid_codes hn hP hS hV hP_len hS_len
  let n' := normalizedPotentialWidth n
  have hn' := computableInPolyTime_normalizedPotentialWidth hn
  have hS'_len : PreservesWidth n' (normalizedPotentialSucc n P S V) :=
    fun a _ hw => length_normalizedPotentialSucc (hS_len a) hw
  have hNg : ComputableInPolyTime (fun a => 2 ^ n' a) enc encNat := binary_two_pow.comp hn'
  have hMg : ComputableInPolyTime (fun a => 2 ^ m' a + 1) enc encNat :=
    binary_add' (binary_two_pow.comp hm') (const 1)
  let mkInst (a : α) : GridInstance := ⟨2 ^ n' a, 2 ^ m' a + 1, 1, 0, true, true, cS a, cP a⟩
  have hvalid : ∀ a, (mkInst a).IsEoPL := fun a =>
    ⟨⟨Nat.zero_lt_one, Nat.one_le_two_pow,
      by dsimp [mkInst]; have := @Nat.one_le_two_pow (m' a); omega, fun h => by cases h⟩,
      rfl, rfl, rfl, rfl⟩
  have hf := computableInPolyTime_gridSubtype_mk
    (encGridInstance_mk_polyTime hNg hMg (const 1) (const 0) (const true)
      (const true) hcS hcP) hvalid
  let g (p : α × List Bool) : List Bool :=
    let x := decodeSolX1 (2 ^ n' p.1) p.2; let y := decodeSolY (2 ^ n' p.1) p.2
    if p.2.getD 2 false then (binaryWord (n' p.1) (x - 1)).tail
    else (binaryWord (n' p.1) ((plToGridSucc n' m' (normalizedPotentialPred n P S V)
      (normalizedPotentialSucc n P S V) (normalizedPotential V) (p.1, x, y)).getD 1 - 1)).tail
  have hg : ComputableInPolyTime g (encPair enc encBits) encBits := by
    have ha := fst enc encBits; have hw := snd enc encBits
    have hx := computableInPolyTime_decodeSolX1 (hNg.comp ha) hw
    have hy := computableInPolyTime_decodeSolY (hNg.comp ha) hw
    have hx' := optionGetDWithInput (hFS.comp (ha.prod (hx.prod hy))) (const 1)
    have hbw1 := binaryWord_polyTime (hn'.comp ha) (binary_sub' hx (const 1))
    have hbw2 := binaryWord_polyTime (hn'.comp ha) (binary_sub' hx' (const 1))
    unfold g; polytime
  refine hred.trans (SearchReducible.of_isTotalSearch isTotalSearch_EoPL hf hg fun a w hw => ?_)
  have hno := plGrid_no_missing_or_invalid hS'_len (normalizedPotential_zeroVertex n V a)
    (hasPotentialOut_normalized_zeroVertex n P S V a) (hBm a)
  rcases gridRel_iff.mp hw with ⟨s, rfl, hs⟩
  cases s with
  | missingPigeon x =>
    obtain ⟨hx1, hxA, hS1⟩ := isGridSolution_missingPigeon_iff.mp hs
    have hx : x = 1 := by dsimp only [mkInst] at hxA; omega
    subst hx; exact (hno.1 (by rw [← hsuccEq a 1 1]; exact hS1)).elim
  | invalidHole x =>
    obtain ⟨_, _, x', hSM, -⟩ := isGridSolution_invalidHole_iff.mp hs
    change succBar (2 ^ n' a) (2 ^ m' a + 1) true (cS a) (cP a) x (2 ^ m' a + 1 - 1) =
      some x' at hSM
    rw [hsuccEq, Nat.add_sub_cancel, hno.2 x] at hSM; cases hSM
  | interception x y =>
    obtain ⟨hx1, hxN, _, hyM, x', hS1, hS2⟩ := isGridSolution_interception_iff.mp hs
    have hb := isGridSolution_bounds (hvalid a).1 hs
    have hrt := decodeSolBits_roundtrip (N := 2 ^ n' a) (M := 2 ^ m' a + 1)
      (b₀ := false) (b₁ := true) (b₂ := false) (x₁ := x) (x₂ := 0) (y := y)
      hb.1 (Nat.zero_le _) hb.2
    rw [show (mkInst a).succ x y = _ from hsuccEq a x y] at hS1
    rw [show (mkInst a).succ x' (y + 1) = _ from hsuccEq a x' (y + 1)] at hS2
    obtain ⟨u0, hu0, hsol⟩ := sinkOfPotentialLineRel_normalized_iff.mp
      (plGrid_interception_sol hS'_len hx1 hxN hyM hS1 hS2)
    dsimp only [g, mkInst]; rw [encodeGridSolution_interception]
    have htag : (encodeSolBits (2 ^ n' a) (2 ^ m' a + 1) false true false x 0 y).getD 2 false =
        false := by simp [encodeSolBits_eq]
    rw [htag, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), hrt.2.1, hrt.2.2.2,
      hS1, Option.getD_some, hu0]
    exact endOfPotentialLineRel_of_sinkOfPotentialLineRel hsol
  | genesis x y =>
    obtain ⟨_, _, hx1, hxN, hy1, hyM, hnot11, hSsome, hPnone⟩ := isGridSolution_genesis_iff.mp hs
    have hb := isGridSolution_bounds (hvalid a).1 hs
    have hrt := decodeSolBits_roundtrip (N := 2 ^ n' a) (M := 2 ^ m' a + 1)
      (b₀ := false) (b₁ := true) (b₂ := true) (x₁ := x) (x₂ := 0) (y := y)
      hb.1 (Nat.zero_le _) hb.2
    rw [show (mkInst a).succ x y = _ from hsuccEq a x y] at hSsome
    rw [show (mkInst a).pred x y = _ from hpredEq a x y] at hPnone
    obtain ⟨u0, hu0, hsol⟩ := endOfPotentialLineRel_normalized_iff.mp
      (plGrid_genesis_sol (normalizedPotential_zeroVertex n V a)
        hx1 hxN hy1 hyM hnot11 hSsome hPnone)
    dsimp only [g, mkInst]; rw [encodeGridSolution_genesis]
    have htag : (encodeSolBits (2 ^ n' a) (2 ^ m' a + 1) false true true x 0 y).getD 2 false =
        true := by simp [encodeSolBits_eq]
    rw [htag, ite_eq_left_of_eq_true _ _ (eq_true rfl), hrt.2.1, hu0]; exact hsol
  | emptyHole x =>
    obtain ⟨_, _, hx1, hxB, _⟩ :=
      isGridSolution_emptyHole_iff.mp hs; dsimp only [mkInst] at hxB; omega

end Papers.lipics_ccc_2022_33
