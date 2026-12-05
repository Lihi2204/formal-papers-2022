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
import Papers.lipics_ccc_2022_33.GridCompleteness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size

/-!
# Section 6: Extended Grid, `Pigeon-Circuit`, and `PPP` / `PLS` Membership

This module formalizes the first part of Section 6 of Göös, Hollender, Jain, Maystre, Pires,
Robere, and Tao (CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.33`):

* Extended `Grid` with `r = 0, c = 1` (`CollidingGrid`) lies in `PPP` (`CollidingGrid_mem_PPP`).
* `Pigeon-Circuit` lies in `PPP` (`PigeonCircuit_mem_PPP`) and is `PPP`-complete
  (`PigeonCircuit_searchComplete`).
* `SoD` without merging (`SoDNoMerge`) lies in `PLS` (`SoDNoMerge_mem_PLS`) and in `PPP`
  (`SoDNoMerge_mem_PPP`).
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Shared helpers -/

private theorem binaryValue_zeroVertex (k : ℕ) : binaryValue (zeroVertex k) = 0 := by
  have h := binaryValue_replicate_false_append k []; simp only [List.append_nil] at h; exact h

private theorem binaryWord_binaryValue_of_length_eq {k : ℕ} {u : List Bool}
    (hu : u.length = k) : binaryWord k (binaryValue u) = u :=
  binaryValue_injective_of_length_eq
    ((length_binaryWord (hu ▸ binaryValue_lt_two_pow u)).trans hu.symm)
    (binaryValue_binaryWord k (binaryValue u))

private theorem binaryValue_eq_zero_iff {k : ℕ} {u : List Bool} (hu : u.length = k) :
    binaryValue u = 0 ↔ u = zeroVertex k :=
  ⟨fun h => binaryValue_injective_of_length_eq (hu.trans (length_zeroVertex k).symm)
    (h.trans (binaryValue_zeroVertex k).symm), fun h => h ▸ binaryValue_zeroVertex k⟩

private theorem polyTime_eq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) enc encBool := by
  have h := bool_and.comp ((binary_le' hf hg).prod (binary_le' hg hf))
  convert h using 1; funext a; simp [Nat.le_antisymm_iff]

private theorem polyTime_some {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => some (f a)) enc (encOption encNat) := by polytime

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

private theorem polyTime_optElimNat {α : Type} {enc : α ↪ List Bool}
    {opt : α → Option ℕ} {noneVal : α → ℕ} {someVal : α × ℕ → ℕ}
    (hopt : ComputableInPolyTime opt enc (encOption encNat))
    (hnone : ComputableInPolyTime noneVal enc encNat)
    (hsome : ComputableInPolyTime someVal (encPair enc encNat) encNat) :
    ComputableInPolyTime (fun a => (opt a).elim (noneVal a) fun v => someVal (a, v))
      enc encNat := by
  have hid : ComputableInPolyTime (fun a : α => a) enc enc := by polytime
  have hget : ComputableInPolyTime (fun a => (opt a).getD 0) enc encNat :=
    optionGetDWithInput hopt (const 0)
  have h2 := ComputableInPolyTime.ite (optionIsSome hopt) (hsome.comp (hid.prod hget)) hnone
  convert h2 using 1
  funext a
  cases h : opt a <;> simp [h]

/-! ### Part 1: `CollidingGrid ∈ PPP` -/

private def cgWidth (I : CollidingGridInstance) : ℕ :=
  (I.1.N * (I.1.M - 1)).size

private def cgHoleMid (I : ExtGridInstance) (x y : ℕ) : ℕ :=
  I.B + (I.N - I.A) + x + (y - 2) * I.N

private def cgTarget (I : ExtGridInstance) (idx : ℕ) : ℕ :=
  let N' := I.N * (I.M - 1)
  if decide (N' ≤ idx) then idx
  else
    let q := idx + 1
    let x := (q - 1) % I.N + 1
    let y := (q - 1) / I.N + 1
    (I.succ x y).elim
      (if decide (y = 1) then
        if decide (x ≤ I.A) then 0 else I.B + (x - I.A)
      else cgHoleMid I x y)
      fun x' =>
        if decide (y = I.M - 1) then
          if decide (x' ≤ I.B) then x' else 0
        else cgHoleMid I x' (y + 1)

private def cgMap (p : CollidingGridInstance × List Bool) : List Bool :=
  binaryWord (cgWidth p.1) (cgTarget p.1.1 (binaryValue p.2))

private def cgBack (p : CollidingGridInstance × List Bool) : List Bool :=
  let I := p.1.1
  let n := cgWidth p.1
  let u := p.2.take n
  let v := p.2.drop n
  let iu := binaryValue u
  let iv := binaryValue v
  let xu := iu % I.N + 1
  let yu := iu / I.N + 1
  let xv := iv % I.N + 1
  let yv := iv / I.N + 1
  if decide (cgTarget I iu = 0) then
    if (I.succ xu yu).isSome then
      encodeSolBits I.N I.M false false true xu 0 0
    else
      encodeSolBits I.N I.M false false false xu 0 0
  else
    match I.succ xu yu, I.succ xv yv with
    | some _, some _ => encodeSolBits I.N I.M true false true xu xv yu
    | some _, none => encodeSolBits I.N I.M false true false xu 0 yu
    | none, some _ => encodeSolBits I.N I.M false true false xv 0 yv
    | none, none => encodeSolBits I.N I.M false false false 1 0 0

private theorem cgWidth_pos (I : CollidingGridInstance) : 1 ≤ cgWidth I := by
  have hV := I.2.1
  have hpos : 0 < I.1.N * (I.1.M - 1) :=
    Nat.mul_pos (by have := hV.1; have := hV.2.1; omega) (by have := hV.2.2.1; omega)
  unfold cgWidth
  exact Nat.size_pos.mpr hpos

private theorem cgHoleMid_bounds {I : ExtGridInstance} (hV : I.Valid) {x y : ℕ}
    (hx1 : 1 ≤ x) (hxN : x ≤ I.N) (hy2 : 2 ≤ y) (hyM : y ≤ I.M - 1) :
    I.B + (I.N - I.A) < cgHoleMid I x y ∧ cgHoleMid I x y < I.N * (I.M - 1) := by
  rcases hV with ⟨hBA, hAN, hM, _, _⟩
  unfold cgHoleMid
  have h1 : (y - 2) * I.N + I.N = (y - 1) * I.N := by
    rw [← Nat.add_one_mul, show y - 2 + 1 = y - 1 by omega]
  have h2 : (y - 2) * I.N + I.N ≤ I.N * (I.M - 2) := by
    rw [h1]; exact (Nat.mul_le_mul_right I.N (by omega)).trans_eq (Nat.mul_comm _ _)
  have h3 : I.N * (I.M - 1) = I.N * (I.M - 2) + I.N := by
    rw [show I.M - 1 = (I.M - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

private theorem cgHoleMid_inj {I : ExtGridInstance} {x₁ y₁ x₂ y₂ : ℕ}
    (hx₁1 : 1 ≤ x₁) (hx₁N : x₁ ≤ I.N) (hx₂1 : 1 ≤ x₂) (hx₂N : x₂ ≤ I.N)
    (hy₁2 : 2 ≤ y₁) (hy₂2 : 2 ≤ y₂)
    (heq : cgHoleMid I x₁ y₁ = cgHoleMid I x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  unfold cgHoleMid at heq
  have hsub : (x₁ - 1) + (y₁ - 2) * I.N = (x₂ - 1) + (y₂ - 2) * I.N := by omega
  have hN0 : 0 < I.N := by omega
  have hm := congrArg (· % I.N) hsub
  have hd := congrArg (· / I.N) hsub
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
  rw [Nat.add_mul_div_right _ _ hN0, Nat.add_mul_div_right _ _ hN0,
    Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hd
  omega

private theorem cgIdx_dec {N M idx : ℕ} (hN : 1 ≤ N) (_hM : 2 ≤ M)
    (hidx : idx < N * (M - 1)) :
    let q := idx + 1
    let x := (q - 1) % N + 1
    let y := (q - 1) / N + 1
    1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y ≤ M - 1 ∧ (y - 1) * N + (x - 1) = idx := by
  dsimp only
  simp only [Nat.add_sub_cancel]
  have hN0 : 0 < N := by omega
  have hmod : idx % N < N := Nat.mod_lt _ hN0
  have hdiv : idx / N < M - 1 := (Nat.div_lt_iff_lt_mul hN0).mpr (by rw [Nat.mul_comm]; exact hidx)
  have hdm := Nat.div_add_mod idx N
  refine ⟨Nat.succ_pos _, by omega, Nat.succ_pos _, Nat.succ_le_of_lt hdiv, ?_⟩
  rw [Nat.mul_comm]; omega

private theorem cgTarget_lt_of_lt {I : ExtGridInstance} (hV : I.Valid) {idx : ℕ}
    (hidx : idx < I.N * (I.M - 1)) : cgTarget I idx < I.N * (I.M - 1) := by
  have hN : 1 ≤ I.N := by have := hV.1; have := hV.2.1; omega
  have hdec := cgIdx_dec hN hV.2.2.1 hidx; dsimp only at hdec
  simp only [Nat.add_sub_cancel] at hdec
  unfold cgTarget; dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [show ¬ I.N * (I.M - 1) ≤ idx by omega])),
    Nat.add_sub_cancel]
  set x := idx % I.N + 1; set y := idx / I.N + 1
  cases hEv : I.succ x y with
  | none =>
    rw [Option.elim_none]
    by_cases hy1 : decide (y = 1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hy1)]
      by_cases hxA : decide (x ≤ I.A) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hxA)]
        exact Nat.mul_pos (by omega) (by have := hV.2.2.1; omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxA)]
        have hmul : I.N ≤ I.N * (I.M - 1) := Nat.le_mul_of_pos_right _ (by have := hV.2.2.1; omega)
        have := hV.1; have := hV.2.1; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hy1)]
      simp only [decide_eq_true_eq] at hy1
      exact (cgHoleMid_bounds hV hdec.1 hdec.2.1 (by omega) hdec.2.2.2.1).2
  | some x' =>
    rw [Option.elim_some]
    have hb := succBar_eq_some_bounds hEv
    by_cases hyM : decide (y = I.M - 1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyM)]
      by_cases hxB : decide (x' ≤ I.B) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hxB)]
        simp only [decide_eq_true_eq] at hxB
        have hmul : I.N ≤ I.N * (I.M - 1) := Nat.le_mul_of_pos_right _ (by have := hV.2.2.1; omega)
        have := hV.1; have := hV.2.1; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxB)]
        exact Nat.mul_pos (by omega) (by have := hV.2.2.1; omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyM)]
      simp only [decide_eq_true_eq] at hyM
      exact (cgHoleMid_bounds hV hb.2.2.2.2.1 hb.2.2.2.2.2
        (Nat.succ_le_succ (Nat.succ_pos _)) (by omega)).2

private theorem cgTarget_lt_two_pow {I : ExtGridInstance} (hV : I.Valid) {u : List Bool}
    (hu : u.length = (I.N * (I.M - 1)).size) :
    cgTarget I (binaryValue u) < 2 ^ (I.N * (I.M - 1)).size := by
  by_cases hlt : binaryValue u < I.N * (I.M - 1)
  · exact (cgTarget_lt_of_lt hV hlt).trans (Nat.lt_size_self _)
  · unfold cgTarget; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [decide_eq_true_eq]; omega))]
    exact hu ▸ binaryValue_lt_two_pow u

private theorem preservesWidth_cgMap : PreservesWidth cgWidth cgMap := by
  intro I u hu
  unfold cgMap
  exact length_binaryWord (cgTarget_lt_two_pow I.2.1 hu)

private theorem computableInPolyTime_cgWidth :
    ComputableInPolyTime cgWidth encCollidingGrid encUnary := by
  have hval := computableInPolyTime_extGridSubtype_val (P := ExtGridInstance.IsCollidingGrid)
  have hN := encExtGridInstance_N_polyTime hval
  have hM := encExtGridInstance_M_polyTime hval
  unfold cgWidth
  exact binary_size.comp (binary_mul' hN (binary_sub' hM (const 1)))

private theorem computableInPolyTime_cgTarget :
    ComputableInPolyTime (fun p : CollidingGridInstance × ℕ => cgTarget p.1.1 p.2)
      (encPair encCollidingGrid encNat) encNat := by
  let encP := encPair encCollidingGrid encNat
  have hI : ComputableInPolyTime (fun p : CollidingGridInstance × ℕ => p.1.1)
      encP encExtGridInstance := computableInPolyTime_extGridSubtype_val.comp (fst _ _)
  have hidx : ComputableInPolyTime (Prod.snd : CollidingGridInstance × ℕ → ℕ) encP encNat :=
    snd _ _
  have hN := encExtGridInstance_N_polyTime hI
  have hM := encExtGridInstance_M_polyTime hI
  have hA := encExtGridInstance_A_polyTime hI
  have hB := encExtGridInstance_B_polyTime hI
  have hr := encExtGridInstance_r_polyTime hI
  have hS := encExtGridInstance_S_polyTime hI
  have hP := encExtGridInstance_P_polyTime hI
  have hx : ComputableInPolyTime (fun p : CollidingGridInstance × ℕ => p.2 % p.1.1.N + 1)
      encP encNat := binary_add' (binary_mod' hidx hN) (const 1)
  have hy : ComputableInPolyTime (fun p : CollidingGridInstance × ℕ => p.2 / p.1.1.N + 1)
      encP encNat := binary_add' (binary_div' hidx hN) (const 1)
  have hsucc := computableInPolyTime_succBar hN hM hr hS hP hx hy
  have hp1 := fst encP encNat
  have hx' := snd encP encNat
  have hnoneMid : ComputableInPolyTime
      (fun p : CollidingGridInstance × ℕ =>
        cgHoleMid p.1.1 (p.2 % p.1.1.N + 1) (p.2 / p.1.1.N + 1)) encP encNat := by
    unfold cgHoleMid
    exact binary_add' (binary_add' (binary_add' hB (binary_sub' hN hA)) hx)
      (binary_mul' (binary_sub' hy (const 2)) hN)
  have hnoneVal := ComputableInPolyTime.ite (polyTime_eq hy (const 1))
    (ComputableInPolyTime.ite (binary_le' hx hA) (const 0)
      (binary_add' hB (binary_sub' hx hA)))
    hnoneMid
  have hsomeMid : ComputableInPolyTime
      (fun p : (CollidingGridInstance × ℕ) × ℕ =>
        cgHoleMid p.1.1.1 p.2 (p.1.2 / p.1.1.1.N + 1 + 1))
      (encPair encP encNat) encNat := by
    unfold cgHoleMid
    exact binary_add' (binary_add' (binary_add' (hB.comp hp1)
      (binary_sub' (hN.comp hp1) (hA.comp hp1))) hx')
      (binary_mul' (binary_sub' (binary_add' (hy.comp hp1) (const 1)) (const 2))
        (hN.comp hp1))
  have hsomeVal := ComputableInPolyTime.ite
    (polyTime_eq (hy.comp hp1) (binary_sub' (hM.comp hp1) (const 1)))
    (ComputableInPolyTime.ite (binary_le' hx' (hB.comp hp1)) hx' (const 0))
    hsomeMid
  have hN' := binary_mul' hN (binary_sub' hM (const 1))
  have hres := ComputableInPolyTime.ite (binary_le' hN' hidx) hidx
    (polyTime_optElimNat hsucc hnoneVal hsomeVal)
  convert hres using 1
  funext ⟨I, idx⟩
  simp only [cgTarget, Nat.add_sub_cancel, Function.comp_apply]

private theorem computableInPolyTime_cgMap :
    ComputableInPolyTime cgMap (encPair encCollidingGrid encBits) encBits := by
  have h1 := fst encCollidingGrid encBits
  have h2 := snd encCollidingGrid encBits
  have hw := computableInPolyTime_cgWidth.comp h1
  have ht := computableInPolyTime_cgTarget.comp (h1.prod (computableInPolyTime_binaryValue_comp h2))
  exact binaryWord_polyTime hw ht

private theorem computableInPolyTime_cgBack :
    ComputableInPolyTime cgBack (encPair encCollidingGrid encBits) encBits := by
  let encP := encPair encCollidingGrid encBits
  have hI : ComputableInPolyTime (fun p : CollidingGridInstance × List Bool => p.1.1)
      encP encExtGridInstance := computableInPolyTime_extGridSubtype_val.comp (fst _ _)
  have _hw : ComputableInPolyTime (Prod.snd : CollidingGridInstance × List Bool → List Bool)
      encP encBits := snd _ _
  have hn := computableInPolyTime_cgWidth.comp (fst encCollidingGrid encBits)
  have hN := encExtGridInstance_N_polyTime hI
  have hM := encExtGridInstance_M_polyTime hI
  have hr := encExtGridInstance_r_polyTime hI
  have hS := encExtGridInstance_S_polyTime hI
  have hP := encExtGridInstance_P_polyTime hI
  have hu : ComputableInPolyTime
      (fun p : CollidingGridInstance × List Bool => p.2.take (cgWidth p.1))
      encP encBits := by polytime
  have hv : ComputableInPolyTime
      (fun p : CollidingGridInstance × List Bool => p.2.drop (cgWidth p.1))
      encP encBits := by polytime
  have hiu := computableInPolyTime_binaryValue_comp hu
  have hiv := computableInPolyTime_binaryValue_comp hv
  have hxu := binary_add' (binary_mod' hiu hN) (const 1)
  have hyu := binary_add' (binary_div' hiu hN) (const 1)
  have hxv := binary_add' (binary_mod' hiv hN) (const 1)
  have hyv := binary_add' (binary_div' hiv hN) (const 1)
  have hSu := computableInPolyTime_succBar hN hM hr hS hP hxu hyu
  have hSv := computableInPolyTime_succBar hN hM hr hS hP hxv hyv
  have htu := computableInPolyTime_cgTarget.comp ((fst _ _).prod hiu)
  have hbF : ComputableInPolyTime (fun _ : CollidingGridInstance × List Bool => false)
      encP encBool := const false
  have hbT : ComputableInPolyTime (fun _ : CollidingGridInstance × List Bool => true)
      encP encBool := const true
  have hn0 : ComputableInPolyTime (fun _ : CollidingGridInstance × List Bool => (0 : ℕ))
      encP encNat := const 0
  have hn1 : ComputableInPolyTime (fun _ : CollidingGridInstance × List Bool => (1 : ℕ))
      encP encNat := const 1
  have hinv := computableInPolyTime_encodeSolBits hN hM hbF hbF hbT hxu hn0 hn0
  have hmis := computableInPolyTime_encodeSolBits hN hM hbF hbF hbF hxu hn0 hn0
  have hcol := computableInPolyTime_encodeSolBits hN hM hbT hbF hbT hxu hxv hyu
  have hiuu := computableInPolyTime_encodeSolBits hN hM hbF hbT hbF hxu hn0 hyu
  have hivv := computableInPolyTime_encodeSolBits hN hM hbF hbT hbF hxv hn0 hyv
  have hm1 := computableInPolyTime_encodeSolBits hN hM hbF hbF hbF hn1 hn0 hn0
  have hbr1 := ComputableInPolyTime.ite (optionIsSome hSu) hinv hmis
  have hbr2 := ComputableInPolyTime.ite (optionIsSome hSu)
    (ComputableInPolyTime.ite (optionIsSome hSv) hcol hiuu)
    (ComputableInPolyTime.ite (optionIsSome hSv) hivv hm1)
  have hres := ComputableInPolyTime.ite (polyTime_eq htu (const 0)) hbr1 hbr2
  convert hres using 1
  funext p
  cases h1 : p.1.1.succ (binaryValue (p.2.take (cgWidth p.1)) % p.1.1.N + 1)
      (binaryValue (p.2.take (cgWidth p.1)) / p.1.1.N + 1) <;>
  cases h2 : p.1.1.succ (binaryValue (p.2.drop (cgWidth p.1)) % p.1.1.N + 1)
      (binaryValue (p.2.drop (cgWidth p.1)) / p.1.1.N + 1) <;>
  simp [cgBack, h1, h2]

private theorem cgTarget_eq_zero_sol {I : CollidingGridInstance} {iu : ℕ}
    (hz : cgTarget I.1 iu = 0) :
    let x := iu % I.1.N + 1
    let y := iu / I.1.N + 1
    iu < I.1.N * (I.1.M - 1) ∧
    (if (I.1.succ x y).isSome then
      IsExtGridSolution I.1 (.base (.invalidHole x))
    else IsExtGridSolution I.1 (.base (.missingPigeon x))) := by
  have hV := I.2.1
  have hN : 1 ≤ I.1.N := by have := hV.1; have := hV.2.1; omega
  have hM : 2 ≤ I.1.M := hV.2.2.1
  have hlt : iu < I.1.N * (I.1.M - 1) := by
    by_contra hge
    unfold cgTarget at hz; dsimp only at hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [decide_eq_true_eq]; omega))] at hz
    have hpos : 1 ≤ I.1.N * (I.1.M - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hdec := cgIdx_dec hN hM hlt; dsimp only at hdec
  simp only [Nat.add_sub_cancel] at hdec
  refine ⟨hlt, ?_⟩
  unfold cgTarget at hz; dsimp only at hz
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; omega)),
    Nat.add_sub_cancel] at hz
  set x := iu % I.1.N + 1; set y := iu / I.1.N + 1
  cases hEv : I.1.succ x y with
  | none =>
    rw [hEv, Option.elim_none] at hz
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    by_cases hy1 : decide (y = 1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hy1)] at hz
      simp only [decide_eq_true_eq] at hy1
      by_cases hxA : decide (x ≤ I.1.A) = true
      · simp only [decide_eq_true_eq] at hxA
        exact isExtGridSolution_base_iff.mpr (isGridSolution_missingPigeon_iff.mpr
          ⟨hdec.1, hxA, hy1 ▸ hEv⟩)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxA)] at hz
        simp only [decide_eq_true_eq] at hxA; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hy1)] at hz
      simp only [decide_eq_true_eq] at hy1
      have hmb := (cgHoleMid_bounds hV hdec.1 hdec.2.1 (by omega) hdec.2.2.2.1).1
      have := hV.1; have := hV.2.1; omega
  | some x' =>
    rw [hEv, Option.elim_some] at hz
    simp only [Option.isSome_some, ↓reduceIte]
    have hb := succBar_eq_some_bounds hEv
    by_cases hyM : decide (y = I.1.M - 1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyM)] at hz
      simp only [decide_eq_true_eq] at hyM
      by_cases hxB : decide (x' ≤ I.1.B) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hxB)] at hz; omega
      · simp only [decide_eq_true_eq] at hxB
        exact isExtGridSolution_base_iff.mpr (isGridSolution_invalidHole_iff.mpr
          ⟨hdec.1, hdec.2.1, x', hyM ▸ hEv, by change I.1.B < x'; omega⟩)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyM)] at hz
      simp only [decide_eq_true_eq] at hyM
      have hmb := (cgHoleMid_bounds (y := y + 1) hV hb.2.2.2.2.1 hb.2.2.2.2.2
        (Nat.succ_le_succ (Nat.succ_pos _)) (by omega)).1
      have := hV.1; have := hV.2.1; omega

private theorem cgTarget_eq_nz_sol {I : CollidingGridInstance} {iu iv : ℕ}
    (hne : iu ≠ iv) (hnz : cgTarget I.1 iu ≠ 0) (heq : cgTarget I.1 iu = cgTarget I.1 iv) :
    let xu := iu % I.1.N + 1; let yu := iu / I.1.N + 1
    let xv := iv % I.1.N + 1; let yv := iv / I.1.N + 1
    match I.1.succ xu yu, I.1.succ xv yv with
    | some _, some _ => IsExtGridSolution I.1 (.collision xu xv yu)
    | some _, none => IsExtGridSolution I.1 (.base (.interception xu yu))
    | none, some _ => IsExtGridSolution I.1 (.base (.interception xv yv))
    | none, none => False := by
  have hV := I.2.1
  have hr : I.1.r = false := I.2.2.1
  have hc : I.1.c = true := I.2.2.2
  have hN : 1 ≤ I.1.N := by have := hV.1; have := hV.2.1; omega
  have hM : 2 ≤ I.1.M := hV.2.2.1
  have hboth : iu < I.1.N * (I.1.M - 1) ∧ iv < I.1.N * (I.1.M - 1) := by
    by_contra hnot
    by_cases hiu : iu < I.1.N * (I.1.M - 1)
    · have hiv : I.1.N * (I.1.M - 1) ≤ iv := by omega
      have hlt := cgTarget_lt_of_lt hV hiu
      have hiv_eq : cgTarget I.1 iv = iv := by
        unfold cgTarget; dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [decide_eq_true_eq]; exact hiv))]
      omega
    · by_cases hiv : iv < I.1.N * (I.1.M - 1)
      · have hlt := cgTarget_lt_of_lt hV hiv
        have hiu_eq : cgTarget I.1 iu = iu := by
          unfold cgTarget; dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [decide_eq_true_eq]; omega))]
        omega
      · have hiu_eq : cgTarget I.1 iu = iu := by
          unfold cgTarget; dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [decide_eq_true_eq]; omega))]
        have hiv_eq : cgTarget I.1 iv = iv := by
          unfold cgTarget; dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [decide_eq_true_eq]; omega))]
        exact hne (hiu_eq.symm.trans (heq.trans hiv_eq))
  have hdu := cgIdx_dec hN hM hboth.1; dsimp only at hdu
  simp only [Nat.add_sub_cancel] at hdu
  have hdv := cgIdx_dec hN hM hboth.2; dsimp only at hdv
  simp only [Nat.add_sub_cancel] at hdv
  have hxy_ne : ¬ (iu % I.1.N + 1 = iv % I.1.N + 1 ∧ iu / I.1.N + 1 = iv / I.1.N + 1) := by
    rintro ⟨hx, hy⟩
    have h1 := hdu.2.2.2.2; have h2 := hdv.2.2.2.2
    rw [show iu % I.1.N = iv % I.1.N by omega, show iu / I.1.N = iv / I.1.N by omega] at h1
    exact hne (h1.symm.trans h2)
  dsimp only
  set xu := iu % I.1.N + 1; set yu := iu / I.1.N + 1
  set xv := iv % I.1.N + 1; set yv := iv / I.1.N + 1
  have huEq : cgTarget I.1 iu =
      (I.1.succ xu yu).elim
        (if decide (yu = 1) then
          if decide (xu ≤ I.1.A) then 0 else I.1.B + (xu - I.1.A)
        else cgHoleMid I.1 xu yu)
        fun x' =>
          if decide (yu = I.1.M - 1) then
            if decide (x' ≤ I.1.B) then x' else 0
          else cgHoleMid I.1 x' (yu + 1) := by
    unfold cgTarget; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; omega)),
      Nat.add_sub_cancel]
  have hvEq : cgTarget I.1 iv =
      (I.1.succ xv yv).elim
        (if decide (yv = 1) then
          if decide (xv ≤ I.1.A) then 0 else I.1.B + (xv - I.1.A)
        else cgHoleMid I.1 xv yv)
        fun x' =>
          if decide (yv = I.1.M - 1) then
            if decide (x' ≤ I.1.B) then x' else 0
          else cgHoleMid I.1 x' (yv + 1) := by
    unfold cgTarget; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; omega)),
      Nat.add_sub_cancel]
  cases hSu : I.1.succ xu yu <;> cases hSv : I.1.succ xv yv
  · rw [huEq, hSu, Option.elim_none] at heq hnz
    rw [hvEq, hSv, Option.elim_none] at heq
    by_cases hyu1 : decide (yu = 1) = true <;> by_cases hyv1 : decide (yv = 1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyu1)] at heq hnz
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyv1)] at heq
      simp only [decide_eq_true_eq] at hyu1 hyv1
      split_ifs at heq with hxu hxv
      · exact False.elim (hnz (by rw [ite_eq_left_of_eq_true _ _ (eq_true hxu)]))
      · exact False.elim (hnz (by rw [ite_eq_left_of_eq_true _ _ (eq_true hxu)]))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxu)] at hnz
        exact False.elim (hnz heq)
      · simp only [decide_eq_true_eq] at hxu
        exact False.elim (hxy_ne ⟨by omega, hyu1.trans hyv1.symm⟩)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyu1)] at heq hnz
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyv1)] at heq
      simp only [decide_eq_true_eq] at hyu1 hyv1
      have hmb := (cgHoleMid_bounds hV hdv.1 hdv.2.1 (by omega) hdv.2.2.2.1).1
      split_ifs at heq with hxu
      · exact False.elim (hnz (by rw [ite_eq_left_of_eq_true _ _ (eq_true hxu)]))
      · have := hV.2.1; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyu1)] at heq hnz
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyv1)] at heq
      simp only [decide_eq_true_eq] at hyu1 hyv1
      have hmb := (cgHoleMid_bounds hV hdu.1 hdu.2.1 (by omega) hdu.2.2.2.1).1
      split_ifs at heq with hxv
      · exact False.elim (hnz heq)
      · have := hV.2.1; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyu1)] at heq
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyv1)] at heq
      simp only [decide_eq_true_eq] at hyu1 hyv1
      exact False.elim
        (hxy_ne (cgHoleMid_inj hdu.1 hdu.2.1 hdv.1 hdv.2.1 (by omega) (by omega) heq))
  · rename_i x'
    rw [huEq, hSu, Option.elim_none] at heq hnz
    rw [hvEq, hSv, Option.elim_some] at heq
    have hb := succBar_eq_some_bounds hSv
    by_cases hyu1 : decide (yu = 1) = true <;> by_cases hyvM : decide (yv = I.1.M - 1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyu1)] at heq hnz
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyvM)] at heq
      split_ifs at heq with hxu hxB
      · exact False.elim (hnz (by rw [ite_eq_left_of_eq_true _ _ (eq_true hxu)]))
      · exact False.elim (hnz (by rw [ite_eq_left_of_eq_true _ _ (eq_true hxu)]))
      · simp only [decide_eq_true_eq] at *; have := hV.1; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxu)] at hnz
        exact False.elim (hnz heq)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyu1)] at heq hnz
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyvM)] at heq
      simp only [decide_eq_true_eq] at hyu1 hyvM
      have hmb := (cgHoleMid_bounds (y := yv + 1) hV hb.2.2.2.2.1 hb.2.2.2.2.2
        (Nat.succ_le_succ (Nat.succ_pos _)) (by omega)).1
      split_ifs at heq with hxu
      · exact False.elim (hnz (by rw [ite_eq_left_of_eq_true _ _ (eq_true hxu)]))
      · have := hV.2.1; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyu1)] at heq hnz
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyvM)] at heq
      simp only [decide_eq_true_eq] at hyu1 hyvM
      have hmb := (cgHoleMid_bounds hV hdu.1 hdu.2.1 (by omega) hdu.2.2.2.1).1
      split_ifs at heq with hxB
      · simp only [decide_eq_true_eq] at hxB; omega
      · exact False.elim (hnz heq)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyu1)] at heq
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyvM)] at heq
      simp only [decide_eq_true_eq] at hyu1 hyvM
      have hinj := cgHoleMid_inj hdu.1 hdu.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        (by omega) (Nat.succ_le_succ (Nat.succ_pos _)) heq
      have hx_eq : x' = xu := hinj.1.symm
      have hy_eq : yv + 1 = yu := hinj.2.symm
      exact isExtGridSolution_base_iff.mpr (isGridSolution_interception_iff.mpr
        ⟨hdv.1, hdv.2.1, hdv.2.2.1, by change yv + 2 ≤ I.1.M; omega, x', hSv,
          by show I.1.toGrid.succ x' (yv + 1) = none; rw [hx_eq, hy_eq]; exact hSu⟩)
  · rename_i x'
    rw [huEq, hSu, Option.elim_some] at heq hnz
    rw [hvEq, hSv, Option.elim_none] at heq
    have hb := succBar_eq_some_bounds hSu
    by_cases hyuM : decide (yu = I.1.M - 1) = true <;> by_cases hyv1 : decide (yv = 1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyuM),
        ite_eq_left_of_eq_true _ _ (eq_true hyv1)] at heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyuM)] at hnz
      split_ifs at heq with hxB hxv
      · exact False.elim (hnz (by rw [ite_eq_left_of_eq_true _ _ (eq_true hxB)]; exact heq))
      · simp only [decide_eq_true_eq] at hxB hxv; have := hV.1; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxB)] at hnz; exact False.elim (hnz rfl)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxB)] at hnz; exact False.elim (hnz rfl)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyuM),
        ite_eq_right_of_eq_false _ _ (eq_false hyv1)] at heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyuM)] at hnz
      simp only [decide_eq_true_eq] at hyuM hyv1
      have hmb := (cgHoleMid_bounds hV hdv.1 hdv.2.1 (by omega) hdv.2.2.2.1).1
      split_ifs at heq with hxB
      · simp only [decide_eq_true_eq] at hxB; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxB)] at hnz; exact False.elim (hnz rfl)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyuM),
        ite_eq_left_of_eq_true _ _ (eq_true hyv1)] at heq
      simp only [decide_eq_true_eq] at hyuM hyv1
      have hmb := (cgHoleMid_bounds (y := yu + 1) hV hb.2.2.2.2.1 hb.2.2.2.2.2
        (Nat.succ_le_succ (Nat.succ_pos _)) (by omega)).1
      split_ifs at heq with hxv
      · omega
      · have := hV.2.1; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyuM),
        ite_eq_right_of_eq_false _ _ (eq_false hyv1)] at heq
      simp only [decide_eq_true_eq] at hyuM hyv1
      have hinj := cgHoleMid_inj hb.2.2.2.2.1 hb.2.2.2.2.2 hdv.1 hdv.2.1
        (Nat.succ_le_succ (Nat.succ_pos _)) (by omega) heq
      have hx_eq : x' = xv := hinj.1
      have hy_eq : yu + 1 = yv := hinj.2
      exact isExtGridSolution_base_iff.mpr (isGridSolution_interception_iff.mpr
        ⟨hdu.1, hdu.2.1, hdu.2.2.1, by change yu + 2 ≤ I.1.M; omega, x', hSu,
          by show I.1.toGrid.succ x' (yu + 1) = none; rw [hx_eq, hy_eq]; exact hSv⟩)
  · rename_i x₁' x₂'
    rw [huEq, hSu, Option.elim_some] at heq hnz
    rw [hvEq, hSv, Option.elim_some] at heq
    have hb1 := succBar_eq_some_bounds hSu
    have hb2 := succBar_eq_some_bounds hSv
    by_cases hyuM : decide (yu = I.1.M - 1) = true <;>
        by_cases hyvM : decide (yv = I.1.M - 1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyuM),
        ite_eq_left_of_eq_true _ _ (eq_true hyvM)] at heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyuM)] at hnz
      simp only [decide_eq_true_eq] at hyuM hyvM
      split_ifs at heq with h1B h2B
      · have hneX : xu ≠ xv := fun hx => hxy_ne ⟨hx, hyuM.trans hyvM.symm⟩
        exact isExtGridSolution_collision_iff.mpr
          ⟨hr, hc, hdu.1, hdu.2.1, hdv.1, hdv.2.1, hdu.2.2.1, by omega, hneX,
            x₁', hSu, hyuM.symm ▸ hyvM.symm ▸ heq ▸ hSv⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1B)] at hnz; exact False.elim (hnz heq)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1B)] at hnz; exact False.elim (hnz rfl)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1B)] at hnz; exact False.elim (hnz rfl)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyuM),
        ite_eq_right_of_eq_false _ _ (eq_false hyvM)] at heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyuM)] at hnz
      simp only [decide_eq_true_eq] at hyuM hyvM
      have hmb := (cgHoleMid_bounds (y := yv + 1) hV hb2.2.2.2.2.1 hb2.2.2.2.2.2
        (Nat.succ_le_succ (Nat.succ_pos _)) (by omega)).1
      split_ifs at heq with h1B
      · simp only [decide_eq_true_eq] at h1B; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1B)] at hnz; exact False.elim (hnz rfl)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyuM),
        ite_eq_left_of_eq_true _ _ (eq_true hyvM)] at heq
      simp only [decide_eq_true_eq] at hyuM hyvM
      have hmb := (cgHoleMid_bounds (y := yu + 1) hV hb1.2.2.2.2.1 hb1.2.2.2.2.2
        (Nat.succ_le_succ (Nat.succ_pos _)) (by omega)).1
      split_ifs at heq with h2B
      · simp only [decide_eq_true_eq] at h2B; omega
      · omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyuM),
        ite_eq_right_of_eq_false _ _ (eq_false hyvM)] at heq
      simp only [decide_eq_true_eq] at hyuM hyvM
      have hinj := cgHoleMid_inj hb1.2.2.2.2.1 hb1.2.2.2.2.2 hb2.2.2.2.2.1 hb2.2.2.2.2.2
        (Nat.succ_le_succ (Nat.succ_pos _)) (Nat.succ_le_succ (Nat.succ_pos _)) heq
      have hyeq : yu = yv := by omega
      have hneX : xu ≠ xv := fun hx => hxy_ne ⟨hx, hyeq⟩
      exact isExtGridSolution_collision_iff.mpr
        ⟨hr, hc, hdu.1, hdu.2.1, hdv.1, hdv.2.1, hdu.2.2.1, by omega, hneX,
          x₁', hSu, hyeq ▸ hinj.1 ▸ hSv⟩

/-- **Section 6 (`CollidingGrid ∈ PPP`)**: Extended Grid with `r = 0, c = 1` lies in `PPP`. -/
theorem CollidingGrid_mem_PPP : CollidingGrid ∈ PPP encCollidingGrid := by
  refine mem_PPP.mpr ⟨CollidingGrid_mem_FNP, cgWidth, cgMap, computableInPolyTime_cgWidth,
    computableInPolyTime_cgMap, preservesWidth_cgMap,
    SearchReducible.of_isTotalSearch (isTotalSearch_pigeonRel preservesWidth_cgMap)
      ComputableInPolyTime.id' computableInPolyTime_cgBack fun I w hw => ?_⟩
  rcases hw with ⟨hwlen, hzero | ⟨hne, hcoll⟩⟩
  · have hlenu : (w.take (cgWidth I)).length = cgWidth I := by
      simp only [List.length_take]; omega
    have htu : cgTarget I.1 (binaryValue (w.take (cgWidth I))) = 0 := by
      change cgMap (I, w.take (cgWidth I)) = zeroVertex (cgWidth I) at hzero
      unfold cgMap at hzero; dsimp only at hzero
      have hz := (binaryValue_eq_zero_iff (length_binaryWord
        (cgTarget_lt_two_pow I.2.1 hlenu))).mpr hzero
      rwa [binaryValue_binaryWord] at hz
    obtain ⟨hlt, hsol⟩ := cgTarget_eq_zero_sol htu
    have hdec := cgIdx_dec (by have := I.2.1; have := I.2.1.2.1; omega) I.2.1.2.2.1 hlt
    dsimp only at hdec
    unfold cgBack; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true htu))]
    cases hS : I.1.succ (binaryValue (w.take (cgWidth I)) % I.1.N + 1)
        (binaryValue (w.take (cgWidth I)) / I.1.N + 1) with
    | none =>
      simp only [hS, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsol ⊢
      exact extGridRel_iff.mpr ⟨.base (.missingPigeon _),
        by rw [encodeExtGridSolution_base, encodeGridSolution_missingPigeon], hsol⟩
    | some x' =>
      simp only [hS, Option.isSome_some, ↓reduceIte] at hsol ⊢
      exact extGridRel_iff.mpr ⟨.base (.invalidHole _),
        by rw [encodeExtGridSolution_base, encodeGridSolution_invalidHole], hsol⟩
  · have hlenu : (w.take (cgWidth I)).length = cgWidth I := by
      simp only [List.length_take]; omega
    have hlenv : (w.drop (cgWidth I)).length = cgWidth I := by
      simp only [List.length_drop]; omega
    have hneval : binaryValue (w.take (cgWidth I)) ≠ binaryValue (w.drop (cgWidth I)) :=
      fun heqv => hne (by rw [← binaryWord_binaryValue_of_length_eq hlenu,
        ← binaryWord_binaryValue_of_length_eq hlenv, heqv])
    have heqt : cgTarget I.1 (binaryValue (w.take (cgWidth I))) =
        cgTarget I.1 (binaryValue (w.drop (cgWidth I))) := by
      change cgMap (I, w.take (cgWidth I)) = cgMap (I, w.drop (cgWidth I)) at hcoll
      unfold cgMap at hcoll; dsimp only at hcoll
      have hbv := congrArg binaryValue hcoll
      rwa [binaryValue_binaryWord, binaryValue_binaryWord] at hbv
    by_cases htu : cgTarget I.1 (binaryValue (w.take (cgWidth I))) = 0
    · obtain ⟨-, hsol⟩ := cgTarget_eq_zero_sol htu
      unfold cgBack; dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true htu))]
      cases hS : I.1.succ (binaryValue (w.take (cgWidth I)) % I.1.N + 1)
          (binaryValue (w.take (cgWidth I)) / I.1.N + 1) with
      | none =>
        simp only [hS, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsol ⊢
        exact extGridRel_iff.mpr ⟨.base (.missingPigeon _),
          by rw [encodeExtGridSolution_base, encodeGridSolution_missingPigeon], hsol⟩
      | some x' =>
        simp only [hS, Option.isSome_some, ↓reduceIte] at hsol ⊢
        exact extGridRel_iff.mpr ⟨.base (.invalidHole _),
          by rw [encodeExtGridSolution_base, encodeGridSolution_invalidHole], hsol⟩
    · have hsol := cgTarget_eq_nz_sol hneval htu heqt
      unfold cgBack; dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [htu]))]
      cases hSu : I.1.succ (binaryValue (w.take (cgWidth I)) % I.1.N + 1)
          (binaryValue (w.take (cgWidth I)) / I.1.N + 1) <;>
      cases hSv : I.1.succ (binaryValue (w.drop (cgWidth I)) % I.1.N + 1)
          (binaryValue (w.drop (cgWidth I)) / I.1.N + 1)
      · simp only [hSu, hSv] at hsol
      · simp only [hSu, hSv] at hsol ⊢
        exact extGridRel_iff.mpr ⟨.base (.interception _ _),
          by rw [encodeExtGridSolution_base, encodeGridSolution_interception], hsol⟩
      · simp only [hSu, hSv] at hsol ⊢
        exact extGridRel_iff.mpr ⟨.base (.interception _ _),
          by rw [encodeExtGridSolution_base, encodeGridSolution_interception], hsol⟩
      · simp only [hSu, hSv] at hsol ⊢
        exact extGridRel_iff.mpr ⟨.collision _ _ _, encodeExtGridSolution_collision _ _ _ _ _, hsol⟩

/-! ### Part 2: `Pigeon-Circuit` is `PPP`-complete -/

/-- **Section 6 (`Pigeon-Circuit ∈ PPP`)**: `Pigeon-Circuit` lies in `PPP`. -/
theorem PigeonCircuit_mem_PPP : PigeonCircuit ∈ PPP encPigeonCircuit := by
  let f : PigeonCircuitInstance → CollidingGridInstance := fun I =>
    ⟨I.1, ⟨I.2.1, I.2.2.1, I.2.2.2.1⟩⟩
  have hf : ComputableInPolyTime f encPigeonCircuit encCollidingGrid :=
    computableInPolyTime_extGridSubtype_mk
      (computableInPolyTime_extGridSubtype_val (P := ExtGridInstance.IsPigeonCircuit))
      fun I => ⟨I.2.1, I.2.2.1, I.2.2.2.1⟩
  have hred : SearchReducible encPigeonCircuit encCollidingGrid PigeonCircuit CollidingGrid :=
    SearchReducible.of_isTotalSearch isTotalSearch_CollidingGrid hf (snd _ _)
      fun _ _ hw => hw
  exact hred.mem_PPP PigeonCircuit_mem_FNP CollidingGrid_mem_PPP

private def pcSucc {α : Type} (n : α → ℕ) (F : α × List Bool → List Bool)
    (p : α × ℕ × ℕ) : Option ℕ :=
  let N := 2 ^ n p.1
  let x := p.2.1
  let y := p.2.2
  if 1 ≤ x ∧ x ≤ N ∧ y = 1 then
    let v := binaryValue (F (p.1, binaryWord (n p.1) (x - 1)))
    if v = 0 then none else some v
  else none

private def pcBack {α : Type} (n : α → ℕ) (p : α × List Bool) : List Bool :=
  let N := 2 ^ n p.1
  let x₁ := decodeSolX1 N p.2
  let x₂ := decodeSolX2 N p.2
  if p.2.getD 0 false then
    binaryWord (n p.1) (x₁ - 1) ++ binaryWord (n p.1) (x₂ - 1)
  else
    binaryWord (n p.1) (x₁ - 1) ++ zeroVertex (n p.1)

/-- **Section 6 (`Pigeon-Circuit` is `PPP`-complete)**: `Pigeon-Circuit` is complete for `PPP`
under polynomial-time search reductions. -/
theorem PigeonCircuit_searchComplete : SearchComplete @PPP encPigeonCircuit PigeonCircuit := by
  refine ⟨PigeonCircuit_mem_PPP, fun α enc R hR => ?_⟩
  obtain ⟨-, n, F, hn, hF, hlen, hred⟩ := mem_PPP.mp hR
  have hN : ComputableInPolyTime (fun a => 2 ^ n a) enc encNat := binary_two_pow.comp hn
  have hB : ComputableInPolyTime (fun a => 2 ^ n a - 1) enc encNat := binary_sub' hN (const 1)
  have hpcF : ComputableInPolyTime (pcSucc n F) (encPair enc (encPair encNat encNat))
      (encOption encNat) := by
    let _encP := encPair enc (encPair encNat encNat)
    have ha := fst enc (encPair encNat encNat)
    have hxy := snd enc (encPair encNat encNat)
    have hx := (fst encNat encNat).comp hxy
    have hy := (snd encNat encNat).comp hxy
    have hNa := hN.comp ha
    have hv := computableInPolyTime_binaryValue_comp
      (hF.comp (ha.prod (binaryWord_polyTime (hn.comp ha) (binary_sub' hx (const 1)))))
    unfold pcSucc
    have _ := hNa; have _ := hv
    polytime
  have hbounds : ∀ a x y v, pcSucc n F (a, x, y) = some v → 1 ≤ v ∧ v ≤ 2 ^ n a := by
    intro a x y v hv
    unfold pcSucc at hv; dsimp only at hv
    split_ifs at hv with hdom h0
    cases hv
    have hl := hlen a _ (length_binaryWord (w := n a) (a := x - 1) (by omega))
    have hlt := binaryValue_lt_two_pow (F (a, binaryWord (n a) (x - 1)))
    rw [hl] at hlt
    exact ⟨Nat.pos_of_ne_zero h0, hlt.le⟩
  obtain ⟨codeS, hcodeS, hsemS⟩ := exists_gridCircuitCode hN (const 2) hpcF hbounds
  let mkExt (a : α) : ExtGridInstance :=
    ⟨2 ^ n a, 2, 2 ^ n a, 2 ^ n a - 1, false, false, true, codeS a, default⟩
  have hvalid : ∀ a, (mkExt a).IsPigeonCircuit := fun a =>
    ⟨⟨by dsimp [mkExt]; have := @Nat.one_le_two_pow (n a); omega, le_rfl, le_rfl,
      fun _ => rfl, fun h => by cases h.2⟩, rfl, rfl, rfl, rfl,
      by dsimp [mkExt]; have := @Nat.one_le_two_pow (n a); omega⟩
  let φ : α → PigeonCircuitInstance := fun a => ⟨mkExt a, hvalid a⟩
  have hφ : ComputableInPolyTime φ enc encPigeonCircuit :=
    computableInPolyTime_extGridSubtype_mk
      (encExtGridInstance_mk_polyTime hN (const 2) hN hB (const false) (const false) (const true)
        hcodeS (const default)) hvalid
  have hback : ComputableInPolyTime (pcBack n) (encPair enc encBits) encBits := by
    have ha := fst enc encBits; have hw := snd enc encBits
    have hx1 := computableInPolyTime_decodeSolX1 (hN.comp ha) hw
    have hx2 := computableInPolyTime_decodeSolX2 (hN.comp ha) hw
    have hw1 := binaryWord_polyTime (hn.comp ha) (binary_sub' hx1 (const 1))
    have hw2 := binaryWord_polyTime (hn.comp ha) (binary_sub' hx2 (const 1))
    have hz := computableInPolyTime_zeroVertex_comp (hn.comp ha)
    unfold pcBack
    have _ := hw1; have _ := hw2; have _ := hz
    polytime
  refine hred.trans (SearchReducible.of_isTotalSearch isTotalSearch_PigeonCircuit hφ hback
    fun a w hw => ?_)
  have hsuccEq : ∀ x y, (φ a).1.succ x y = pcSucc n F (a, x, y) := fun x y => by
    apply Option.ext; intro v
    change succBar (2 ^ n a) 2 false (codeS a) default x y = some v ↔ _
    rw [succBar_eq_some_iff]
    constructor
    · rintro ⟨_, h2, _, _, hS, _⟩
      rwa [hsemS a x y h2 (by omega)] at hS
    · intro hp
      have hdom : 1 ≤ x ∧ x ≤ 2 ^ n a ∧ y = 1 := by
        unfold pcSucc at hp; dsimp only at hp; split_ifs at hp with hd; exact hd
      exact ⟨hdom.1, hdom.2.1, hdom.2.2 ▸ le_rfl, by rw [hdom.2.2],
        by rw [hsemS a x y hdom.2.1 (by omega), hp], fun h => by cases h⟩
  obtain ⟨s, rfl, hs⟩ := extGridRel_iff.mp hw
  cases s with
  | base sb =>
    rw [isExtGridSolution_base_iff] at hs
    cases sb with
    | missingPigeon x =>
      obtain ⟨hx1, hxA, hS1⟩ := isGridSolution_missingPigeon_iff.mp hs
      change x ≤ 2 ^ n a at hxA
      change (φ a).1.succ x 1 = none at hS1
      rw [hsuccEq] at hS1
      have hF0 : F (a, binaryWord (n a) (x - 1)) = zeroVertex (n a) := by
        unfold pcSucc at hS1; dsimp only at hS1
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hx1, hxA, rfl⟩)] at hS1
        split_ifs at hS1 with h0
        exact (binaryValue_eq_zero_iff
          (hlen a _ (length_binaryWord (w := n a) (a := x - 1) (by omega)))).mp h0
      have hrt := decodeSolBits_roundtrip (N := 2 ^ n a) (M := 2)
        hxA (Nat.zero_le _) (Nat.zero_le _) (b₀ := false) (b₁ := false) (b₂ := false)
      dsimp only at hrt; rw [decodeSolTag_eq] at hrt
      have hb0 : (encodeSolBits (2 ^ n a) 2 false false false x 0 0).getD 0 false = false :=
        congrArg Prod.fst hrt.1
      rw [encodeExtGridSolution_base, encodeGridSolution_missingPigeon]
      unfold pcBack; dsimp only [φ, mkExt]
      rw [hb0, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), hrt.2.1]
      have hl1 : (binaryWord (n a) (x - 1)).length = n a :=
        length_binaryWord (w := n a) (a := x - 1) (by omega)
      refine ⟨by simp [hl1, length_zeroVertex]; omega, .inl ?_⟩
      rwa [List.take_left' hl1]
    | invalidHole x =>
      obtain ⟨hx1, hxN, x', hS1, hgt⟩ := isGridSolution_invalidHole_iff.mp hs
      change x ≤ 2 ^ n a at hxN; change 2 ^ n a - 1 < x' at hgt
      change (φ a).1.succ x (2 - 1) = some x' at hS1
      rw [hsuccEq] at hS1
      unfold pcSucc at hS1; dsimp only at hS1
      split_ifs at hS1 with _ h0
      cases hS1
      have hl := hlen a _ (length_binaryWord (w := n a) (a := x - 1) (by omega))
      have hlt := binaryValue_lt_two_pow (F (a, binaryWord (n a) (x - 1)))
      rw [hl] at hlt; omega
    | interception _ y =>
      obtain ⟨_, _, _, hyM, _⟩ := isGridSolution_interception_iff.mp hs
      change y + 2 ≤ 2 at hyM; omega
    | genesis _ _ => cases (isGridSolution_genesis_iff.mp hs).2.1
    | emptyHole _ => cases (isGridSolution_emptyHole_iff.mp hs).2.1
  | collision x₁ x₂ y =>
    obtain ⟨_, _, hx1, hx1N, hx2, hx2N, hy1, hyM, hne, x', hS1, hS2⟩ :=
      isExtGridSolution_collision_iff.mp hs
    change x₁ ≤ 2 ^ n a at hx1N; change x₂ ≤ 2 ^ n a at hx2N; change y + 1 ≤ 2 at hyM
    have hy : y = 1 := by omega
    subst hy
    change (φ a).1.succ x₁ 1 = some x' at hS1
    change (φ a).1.succ x₂ 1 = some x' at hS2
    rw [hsuccEq] at hS1 hS2
    have hv1 : binaryValue (F (a, binaryWord (n a) (x₁ - 1))) = x' := by
      unfold pcSucc at hS1; dsimp only at hS1
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hx1, hx1N, rfl⟩)] at hS1
      split_ifs at hS1; exact Option.some.inj hS1
    have hv2 : binaryValue (F (a, binaryWord (n a) (x₂ - 1))) = x' := by
      unfold pcSucc at hS2; dsimp only at hS2
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hx2, hx2N, rfl⟩)] at hS2
      split_ifs at hS2; exact Option.some.inj hS2
    have hrt := decodeSolBits_roundtrip (N := 2 ^ n a) (M := 2)
      hx1N hx2N (by omega : 1 ≤ 2) (b₀ := true) (b₁ := false) (b₂ := true)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    have hb0 : (encodeSolBits (2 ^ n a) 2 true false true x₁ x₂ 1).getD 0 false = true :=
      congrArg Prod.fst hrt.1
    rw [encodeExtGridSolution_collision]
    unfold pcBack; dsimp only [φ, mkExt]
    rw [hb0, ite_eq_left_of_eq_true _ _ (eq_true rfl), hrt.2.1, hrt.2.2.1]
    have hl1 : (binaryWord (n a) (x₁ - 1)).length = n a :=
      length_binaryWord (w := n a) (a := x₁ - 1) (by omega)
    have hl2 : (binaryWord (n a) (x₂ - 1)).length = n a :=
      length_binaryWord (w := n a) (a := x₂ - 1) (by omega)
    refine ⟨by simp [hl1, hl2]; omega, .inr ⟨?_, ?_⟩⟩
    · rw [List.take_left' hl1, List.drop_left' hl1]
      intro heq
      have hbv := congrArg binaryValue heq
      rw [binaryValue_binaryWord, binaryValue_binaryWord] at hbv; omega
    · rw [List.take_left' hl1, List.drop_left' hl1]
      exact binaryValue_injective_of_length_eq ((hlen a _ hl1).trans (hlen a _ hl2).symm)
        (hv1.trans hv2.symm)

/-! ### Part 3: `SoDNoMerge` lies in `PLS` and `PPP` -/

/-- **Section 6 (`SoDNoMerge ∈ PLS`)**: `SoD` without merging lies in `PLS`. -/
theorem SoDNoMerge_mem_PLS : SoDNoMerge ∈ PLS encSoDNoMerge := by
  let f : SoDNoMergeInstance → SoDInstance := fun I =>
    ⟨I.1.toGrid, ⟨⟨I.2.1.1, I.2.1.2.1, I.2.1.2.2.1,
      fun hr => ⟨I.2.1.2.2.2.1 hr, I.2.2.2.2.2⟩⟩,
      I.2.2.1, I.2.1.2.2.2.1 I.2.2.1, I.2.2.2.2.1, I.2.2.2.2.2⟩⟩
  have hval := computableInPolyTime_extGridSubtype_val (P := ExtGridInstance.IsSoDNoMerge)
  have hfRaw : ComputableInPolyTime (fun I : SoDNoMergeInstance => I.1.toGrid)
      encSoDNoMerge encGridInstance :=
    encGridInstance_mk_polyTime (encExtGridInstance_N_polyTime hval)
      (encExtGridInstance_M_polyTime hval) (encExtGridInstance_A_polyTime hval)
      (encExtGridInstance_B_polyTime hval) (encExtGridInstance_r_polyTime hval)
      (encExtGridInstance_b_polyTime hval) (encExtGridInstance_S_polyTime hval)
      (encExtGridInstance_P_polyTime hval)
  have hf : ComputableInPolyTime f encSoDNoMerge encSoD :=
    computableInPolyTime_gridSubtype_mk hfRaw _
  have hred : SearchReducible encSoDNoMerge encSoD SoDNoMerge SoD :=
    SearchReducible.of_isTotalSearch isTotalSearch_SoD hf (snd _ _) fun I w hw => by
      obtain ⟨s, rfl, hs⟩ := gridRel_iff.mp hw
      exact extGridRel_iff.mpr ⟨.base s, encodeExtGridSolution_base _ _ _,
        isExtGridSolution_base_iff.mpr hs⟩
  exact hred.mem_PLS SoDNoMerge_mem_FNP SoD_mem_PLS

/-- **Section 6 (`SoDNoMerge ∈ PPP`)**: `SoD` without merging lies in `PPP`. -/
theorem SoDNoMerge_mem_PPP : SoDNoMerge ∈ PPP encSoDNoMerge := by
  let f : SoDNoMergeInstance → CollidingGridInstance := fun I =>
    ⟨I.1, ⟨I.2.1, I.2.2.1, I.2.2.2.1⟩⟩
  have hf : ComputableInPolyTime f encSoDNoMerge encCollidingGrid :=
    computableInPolyTime_extGridSubtype_mk
      (computableInPolyTime_extGridSubtype_val (P := ExtGridInstance.IsSoDNoMerge))
      fun I => ⟨I.2.1, I.2.2.1, I.2.2.2.1⟩
  have hred : SearchReducible encSoDNoMerge encCollidingGrid SoDNoMerge CollidingGrid :=
    SearchReducible.of_isTotalSearch isTotalSearch_CollidingGrid hf (snd _ _)
      fun _ _ hw => hw
  exact hred.mem_PPP SoDNoMerge_mem_FNP CollidingGrid_mem_PPP

end Papers.lipics_ccc_2022_33
