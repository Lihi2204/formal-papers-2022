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
import Papers.lipics_ccc_2022_33.EOPLCollapseDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# Collapse of `SoPL ⋏ BijPHP` into `EoPL`

This module formalizes Lemma 8 of Göös, Hollender, Jain, Maystre, Pires, Robere, and Tao
(CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.33`): the search-problem meet `SoPL ⋏ BijPHP`
reduces in polynomial time to `EoPL`, building on `EOPLCollapseDefs`.

## Main results

* `Papers.«lipics-ccc-2022-33».lemma_8_sopl_meet_bijPHP_reducible_eoPL`:
  `SearchReducible (encPair encSoPL encBijPHP) encEoPL (searchMeet SoPL BijPHP) EoPL`.
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Step 4: Solution back-map and Lemma 8 -/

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

private def eoplBackMap (p : (SoPLInstance × BijPHPInstance) × List Bool) : List Bool :=
  if !(p.1.1.1.succ 1 1).isSome then
    false :: encodeSolBits p.1.1.1.N p.1.1.1.M false false false 1 0 0
  else if !(p.2.getD 0 false) && !(p.2.getD 1 false) && p.2.getD 2 false then
    false :: encodeSolBits p.1.1.1.N p.1.1.1.M false false true
      ((decodeSolX1 (Nhat p.1.1.1 p.1.2.1) p.2 - 2) % Ntr p.1.1.1 + 1) 0 0
  else if !(p.2.getD 0 false) && p.2.getD 1 false && !(p.2.getD 2 false) then
    if decide (decodeSolY (Nhat p.1.1.1 p.1.2.1) p.2 + 1 = p.1.1.1.M) then
      let q := if decide (decodeSolX1 (Nhat p.1.1.1 p.1.2.1) p.2 = 1) then p.1.2.1.B + 1
        else (decodeSolX1 (Nhat p.1.1.1 p.1.2.1) p.2 - 2) / Ntr p.1.1.1 + 1
      if (p.1.2.1.succ q 1).isSome then
        true :: encodeSolBits p.1.2.1.N p.1.2.1.M false false true q 0 0
      else
        true :: encodeSolBits p.1.2.1.N p.1.2.1.M false false false q 0 0
    else
      false :: encodeSolBits p.1.1.1.N p.1.1.1.M false true false
        ((decodeSolX1 (Nhat p.1.1.1 p.1.2.1) p.2 - 2) % Ntr p.1.1.1 + 1) 0
        (decodeSolY (Nhat p.1.1.1 p.1.2.1) p.2 - p.1.1.1.M)
  else if decide (decodeSolY (Nhat p.1.1.1 p.1.2.1) p.2 = 1) then
    false :: encodeSolBits p.1.1.1.N p.1.1.1.M false false true
      ((p.1.1.1.pred ((decodeSolX1 (Nhat p.1.1.1 p.1.2.1) p.2 - 2) % Ntr p.1.1.1 + 1)
        p.1.1.1.M).getD 0) 0 0
  else if decide (decodeSolY (Nhat p.1.1.1 p.1.2.1) p.2 < p.1.1.1.M) then
    false :: encodeSolBits p.1.1.1.N p.1.1.1.M false true false
      ((p.1.1.1.pred ((decodeSolX1 (Nhat p.1.1.1 p.1.2.1) p.2 - 2) % Ntr p.1.1.1 + 1)
        (p.1.1.1.M - decodeSolY (Nhat p.1.1.1 p.1.2.1) p.2 + 1)).getD 0) 0
      (p.1.1.1.M - decodeSolY (Nhat p.1.1.1 p.1.2.1) p.2)
  else
    true :: encodeSolBits p.1.2.1.N p.1.2.1.M true false false
      ((decodeSolX1 (Nhat p.1.1.1 p.1.2.1) p.2 - 2) / Ntr p.1.1.1 + 1) 0 0

private theorem computableInPolyTime_eoplBackMap :
    ComputableInPolyTime eoplBackMap
      (encPair (encPair encSoPL encBijPHP) encBits) encBits := by
  let encP := encPair (encPair encSoPL encBijPHP) encBits
  have hI : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × List Bool => p.1.1.1)
      encP encGridInstance := computableInPolyTime_gridSubtype_val.comp ((fst _ _).comp (fst _ _))
  have hJ : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × List Bool => p.1.2.1)
      encP encGridInstance := computableInPolyTime_gridSubtype_val.comp ((snd _ _).comp (fst _ _))
  have hw : ComputableInPolyTime (fun p : (SoPLInstance × BijPHPInstance) × List Bool => p.2)
      encP encBits := snd _ _
  have hIN := encGridInstance_N_polyTime hI; have hIM := encGridInstance_M_polyTime hI
  have hJN := encGridInstance_N_polyTime hJ; have hJM := encGridInstance_M_polyTime hJ
  have hJB := encGridInstance_B_polyTime hJ; have hNtr := computableInPolyTime_Ntr hI
  have hNhat := computableInPolyTime_Nhat hI hJ
  have hr := computableInPolyTime_decodeSolX1 hNhat hw
  have hy := computableInPolyTime_decodeSolY hNhat hw
  have hi := binary_add' (binary_div' (binary_sub' hr (const 2)) hNtr) (const 1)
  have hx := binary_add' (binary_mod' (binary_sub' hr (const 2)) hNtr) (const 1)
  have hS11 := computableInPolyTime_succBar hIN hIM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) (const 1) (const 1)
  have hq := ComputableInPolyTime.ite (polyTime_eq hr (const 1)) (binary_add' hJB (const 1)) hi
  have hJSq := computableInPolyTime_succBar hJN hJM (encGridInstance_r_polyTime hJ)
    (encGridInstance_S_polyTime hJ) (encGridInstance_P_polyTime hJ) hq (const 1)
  have hIPxM := computableInPolyTime_predBar hIN hIM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx hIM
  have hIPxy := computableInPolyTime_predBar hIN hIM (encGridInstance_r_polyTime hI)
    (encGridInstance_S_polyTime hI) (encGridInstance_P_polyTime hI) hx
    (binary_add' (binary_sub' hIM hy) (const 1))
  have hb0 : ComputableInPolyTime
      (fun p : (SoPLInstance × BijPHPInstance) × List Bool => p.2.getD 0 false) encP encBool := by
    polytime
  have hb1 : ComputableInPolyTime
      (fun p : (SoPLInstance × BijPHPInstance) × List Bool => p.2.getD 1 false) encP encBool := by
    polytime
  have hb2 : ComputableInPolyTime
      (fun p : (SoPLInstance × BijPHPInstance) × List Bool => p.2.getD 2 false) encP encBool := by
    polytime
  have htag1 := polyTime_and (polyTime_and (bool_not.comp hb0) (bool_not.comp hb1)) hb2
  have htag2 := polyTime_and (polyTime_and (bool_not.comp hb0) hb1) (bool_not.comp hb2)
  have hout0 := polyTime_consBits false (computableInPolyTime_encodeSolBits hIN hIM
    (const false) (const false) (const false) (const 1) (const 0) (const 0))
  have hout1 := polyTime_consBits false (computableInPolyTime_encodeSolBits hIN hIM
    (const false) (const false) (const true) hx (const 0) (const 0))
  have hout2a := ComputableInPolyTime.ite (optionIsSome hJSq)
    (polyTime_consBits true (computableInPolyTime_encodeSolBits hJN hJM
      (const false) (const false) (const true) hq (const 0) (const 0)))
    (polyTime_consBits true (computableInPolyTime_encodeSolBits hJN hJM
      (const false) (const false) (const false) hq (const 0) (const 0)))
  have hout2b := polyTime_consBits false (computableInPolyTime_encodeSolBits hIN hIM
    (const false) (const true) (const false) hx (const 0) (binary_sub' hy hIM))
  have hout2 := ComputableInPolyTime.ite (polyTime_eq (binary_add' hy (const 1)) hIM) hout2a hout2b
  have hout3a := polyTime_consBits false (computableInPolyTime_encodeSolBits hIN hIM
    (const false) (const false) (const true) (optionGetDWithInput hIPxM (const 0))
    (const 0) (const 0))
  have hout3b := polyTime_consBits false (computableInPolyTime_encodeSolBits hIN hIM
    (const false) (const true) (const false) (optionGetDWithInput hIPxy (const 0))
    (const 0) (binary_sub' hIM hy))
  have hout3c := polyTime_consBits true (computableInPolyTime_encodeSolBits hJN hJM
    (const true) (const false) (const false) hi (const 0) (const 0))
  have hout3 := ComputableInPolyTime.ite (polyTime_eq hy (const 1)) hout3a
    (ComputableInPolyTime.ite (polyTime_lt hy hIM) hout3b hout3c)
  exact ComputableInPolyTime.ite (bool_not.comp (optionIsSome hS11)) hout0
    (ComputableInPolyTime.ite htag1 hout1 (ComputableInPolyTime.ite htag2 hout2 hout3))

private theorem backMap_invalidHole (I : SoPLInstance) (J : BijPHPInstance) {r r' : ℕ}
    (hr1 : 1 ≤ r) (hrN : r ≤ Nhat I.1 J.1)
    (hS : eoplSucc ((I, J), r, 2 * I.1.M - 1) = some r') :
    IsGridSolution I.1 (.invalidHole ((r - 2) % Ntr I.1 + 1)) := by
  have hM : 2 ≤ I.1.M := I.2.1.2.2.1; have hB0 : I.1.B = 0 := I.2.2.2.2.2
  by_cases hreq : r = 1
  · subst hreq
    rw [eoplSucc_r1 (by omega) (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))] at hS
    cases hS
  · rw [eoplSucc_ge2 (by omega) hrN (by omega) (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
      show 2 * I.1.M - 1 - I.1.M = I.1.M - 1 by omega] at hS
    cases hST : succTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - 1) with
    | none => simp [hST] at hS
    | some x' =>
      have hlc := succTr_last_col hST
      have hxb := succBar_eq_some_bounds hlc.2.2
      exact isGridSolution_invalidHole_iff.mpr ⟨hlc.1, hlc.2.1, x', hlc.2.2, by omega⟩

private theorem backMap_interception_lt_M (I : SoPLInstance) (J : BijPHPInstance) {r r' y : ℕ}
    (hy1 : 1 ≤ y) (hylt : y + 1 < I.1.M)
    (hS : eoplSucc ((I, J), r, y) = some r')
    (hS2 : eoplSucc ((I, J), r', y + 1) = none) : False := by
  have hP := eoplSucc_imp_eoplPred (I, J) hS
  have hr'b := eoplSucc_bounds (I, J) r y r' hS; dsimp only at hr'b
  have hM : 2 ≤ I.1.M := I.2.1.2.2.1
  by_cases hr'1 : r' = 1
  · subst hr'1
    rw [eoplSucc_r1 (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (by simp [hylt]))] at hS2
    cases hS2
  · rw [eoplSucc_ge2 (by omega) hr'b.2 (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (by simp [hylt]))] at hS2
    rw [eoplPred_ge2 (by omega) hr'b.2 (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))] at hP
    cases hST : succTr I.1 ((r' - 2) % Ntr I.1 + 1) (I.1.M - (y + 1) + 1) with
    | none => simp [hST] at hP
    | some _ =>
      have hPT := predTr_isSome_of_succTr_isSome (by omega : 2 ≤ I.1.M - (y + 1) + 1)
        (by rw [hST]; rfl)
      cases hPTv : predTr I.1 ((r' - 2) % Ntr I.1 + 1) (I.1.M - (y + 1) + 1) with
      | none => simp [hPTv] at hPT
      | some _ => simp [hPTv] at hS2

private theorem backMap_interception_eq_M (I : SoPLInstance) (J : BijPHPInstance) {r r' y : ℕ}
    (hr1 : 1 ≤ r) (hrN : r ≤ Nhat I.1 J.1) (hyM : y + 1 = I.1.M)
    (hS : eoplSucc ((I, J), r, y) = some r')
    (hS2 : eoplSucc ((I, J), r', y + 1) = none) :
    let q := if decide (r = 1) then J.1.B + 1 else (r - 2) / Ntr I.1 + 1
    1 ≤ q ∧ q ≤ J.1.B + 1 ∧ succJ J.1 q = none := by
  have hM : 2 ≤ I.1.M := I.2.1.2.2.1; have hntr : 1 ≤ Ntr I.1 := ntr_pos
  rw [hyM] at hS2
  by_cases hreq : r = 1
  · subst hreq; simp only [decide_true, ↓reduceIte]
    rw [eoplSucc_r1 (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))] at hS
    cases hS
    rw [eoplSucc_r1 (by omega) (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
      ite_eq_left_of_eq_true _ _ (eq_true (by simp))] at hS2
    refine ⟨by omega, le_rfl, ?_⟩
    cases hSJ : succJ J.1 (J.1.B + 1) with | none => rfl | some _ => simp [hSJ] at hS2
  · simp only [hreq, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hdb := eopl_decode_row_bounds hntr (by omega : 2 ≤ r) (Nhat_eq I.1 J.1 ▸ hrN)
    rw [eoplSucc_ge2 (by omega) hrN (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))] at hS
    cases hPT : predTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1) with
    | none => simp [hPT] at hS
    | some x' =>
      simp only [hPT, Option.elim_some, Option.some.injEq] at hS; subst hS
      have hxb := predTr_eq_some_bounds hPT
      have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
      have hdec := rowEnc_decode hdb.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
      have hS' : succTr I.1 x' 1 = some ((r - 2) % Ntr I.1 + 1) :=
        (succTr_eq_some_iff_predTr_eq_some I.2.2.1).mpr
          (by rw [show (1 + 1 : ℕ) = I.1.M - y + 1 by omega]; exact hPT)
      rw [eoplSucc_ge2 hrb.1 ((Nhat_eq I.1 J.1).symm ▸ hrb.2) (by omega) (by omega), hdec.1, hdec.2,
        ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_left_of_eq_true _ _ (eq_true (by simp))] at hS2
      by_cases hx'1 : x' = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hx'1]))] at hS2
        refine ⟨hdb.1, by omega, ?_⟩
        cases hSJ : succJ J.1 ((r - 2) / Ntr I.1 + 1) with
        | none => rfl | some _ => simp [hSJ] at hS2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hx'1])),
          ite_eq_left_of_eq_true _ _ (eq_true (by simp [hS']))] at hS2
        cases hS2

private theorem backMap_interception_eq_M1 (I : SoPLInstance) (J : BijPHPInstance) {r r' y : ℕ}
    (hS11 : (I.1.succ 1 1).isSome) (hyM : y = I.1.M)
    (hS : eoplSucc ((I, J), r, y) = some r')
    (hS2 : eoplSucc ((I, J), r', y + 1) = none) : False := by
  have _hM : 2 ≤ I.1.M := I.2.1.2.2.1
  have hN1 : 1 ≤ I.1.N := by have := I.2.1.1; have := I.2.1.2.1; omega
  have hr'b := eoplSucc_bounds (I, J) r y r' hS; dsimp only at hr'b
  have hP := eoplSucc_imp_eoplPred (I, J) hS
  subst hyM
  by_cases hr'1 : r' = 1
  · subst hr'1
    rw [eoplPred_r1 (by omega) (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp))] at hP
    cases hP
  · rw [eoplSucc_ge2 (by omega) hr'b.2 (by omega) (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
      show I.1.M + 1 - I.1.M = 1 by omega] at hS2
    rw [eoplPred_ge2 (by omega) hr'b.2 (by omega) (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
      ite_eq_left_of_eq_true _ _ (eq_true (by simp))] at hP
    by_cases hx1 : (r' - 2) % Ntr I.1 + 1 = 1
    · rw [hx1, succTr_le_N le_rfl hN1] at hS2
      cases hI11 : I.1.succ 1 1 with | none => simp [hI11] at hS11 | some _ => simp [hI11] at hS2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; exact hx1))]
        at hP
      split_ifs at hP with hST
      cases hSTv : succTr I.1 ((r' - 2) % Ntr I.1 + 1) 1 with
      | none => simp [hSTv] at hST | some _ => simp [hSTv] at hS2

private theorem backMap_interception_gt_M (I : SoPLInstance) (J : BijPHPInstance) {r r' y : ℕ}
    (hr1 : 1 ≤ r) (hrN : r ≤ Nhat I.1 J.1) (hygt : I.1.M + 1 ≤ y) (hy2M : y + 2 ≤ 2 * I.1.M)
    (hS : eoplSucc ((I, J), r, y) = some r')
    (hS2 : eoplSucc ((I, J), r', y + 1) = none) :
    IsGridSolution I.1 (.interception ((r - 2) % Ntr I.1 + 1) (y - I.1.M)) := by
  have hM : 2 ≤ I.1.M := I.2.1.2.2.1; have hIr : I.1.r = true := I.2.2.1
  by_cases hreq : r = 1
  · subst hreq
    rw [eoplSucc_r1 (by omega) (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))] at hS
    cases hS
  · have hdb := eopl_decode_row_bounds (ntr_pos (I := I)) (by omega : 2 ≤ r) (Nhat_eq I.1 J.1 ▸ hrN)
    rw [eoplSucc_ge2 (by omega) hrN (by omega) (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))] at hS
    cases hST : succTr I.1 ((r - 2) % Ntr I.1 + 1) (y - I.1.M) with
    | none => simp [hST] at hS
    | some x' =>
      simp only [hST, Option.elim_some, Option.some.injEq] at hS; subst hS
      have hxb := succTr_eq_some_bounds hST
      have hrb := rowEnc_bounds hdb.1 hdb.2.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
      have hdec := rowEnc_decode hdb.1 hxb.2.2.2.2.1 hxb.2.2.2.2.2
      rw [eoplSucc_ge2 hrb.1 ((Nhat_eq I.1 J.1).symm ▸ hrb.2) (by omega) hy2M, hdec.1, hdec.2,
        ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
        show y + 1 - I.1.M = y - I.1.M + 1 by omega] at hS2
      have hST2 : succTr I.1 x' (y - I.1.M + 1) = none := by
        cases h2 : succTr I.1 x' (y - I.1.M + 1) with | none => rfl | some _ => simp [h2] at hS2
      have hsink := sink_of_predTr_some_succTr_none hIr
        ((succTr_eq_some_iff_predTr_eq_some hIr).mp hST) hST2
      rw [show y - I.1.M + 1 - 1 = y - I.1.M by omega] at hsink
      exact isGridSolution_interception_iff.mpr
        ⟨hsink.2.2.1, hsink.2.2.2.1, by omega, by omega, x', hsink.2.2.2.2.2.2.2.1,
          hsink.2.2.2.2.2.2.2.2⟩

private theorem backMap_genesis_r_ne_one (I : SoPLInstance) (J : BijPHPInstance) {r y : ℕ}
    (hy1 : 1 ≤ y) (hy2M : y + 1 ≤ 2 * I.1.M) (hns : ¬ (r ≤ 1 ∧ y = 1))
    (hS : (eoplSucc ((I, J), r, y)).isSome) (hP : eoplPred ((I, J), r, y) = none) : r ≠ 1 := by
  intro hr1; subst hr1; have hy2 : 2 ≤ y := by omega
  rw [eoplSucc_r1 hy1 hy2M] at hS; rw [eoplPred_r1 hy2 (by omega)] at hP
  by_cases hyle : y ≤ I.1.M
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hyle]))] at hP; cases hP
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))] at hS
    simp at hS

private theorem backMap_genesis_y_lt_M (I : SoPLInstance) (J : BijPHPInstance) {r y : ℕ}
    (hr2 : 2 ≤ r) (hrN : r ≤ Nhat I.1 J.1) (hy1 : 1 ≤ y) (hylt : y < I.1.M)
    (hS : (eoplSucc ((I, J), r, y)).isSome) (hP : eoplPred ((I, J), r, y) = none) :
    let x := (r - 2) % Ntr I.1 + 1
    let xp := (I.1.pred x (I.1.M - y + 1)).getD 0
    1 ≤ x ∧ x ≤ I.1.N ∧ 1 ≤ xp ∧ xp ≤ I.1.N ∧
      I.1.succ xp (I.1.M - y) = some x ∧ I.1.succ x (I.1.M - y + 1) = none := by
  rw [eoplSucc_ge2 hr2 hrN hy1 (by omega),
    ite_eq_left_of_eq_true _ _ (eq_true (by simp [hylt]))] at hS
  cases hPT : predTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1) with
  | none => simp [hPT] at hS
  | some xp =>
    have hSTnone : succTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1) = none := by
      by_cases hy1eq : y = 1
      · rw [hy1eq, show I.1.M - 1 + 1 = I.1.M by omega]; exact succTr_M_none
      · rw [eoplPred_ge2 hr2 hrN (by omega) (by omega),
          ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))] at hP
        cases hST : succTr I.1 ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1) with
        | none => rfl | some _ => simp [hST] at hP
    have hsink := sink_of_predTr_some_succTr_none I.2.2.1 hPT hSTnone
    dsimp only; rw [hsink.2.2.2.2.2.2.1, Option.getD_some]
    rw [show I.1.M - y + 1 - 1 = I.1.M - y by omega] at hsink
    exact ⟨hsink.1, hsink.2.1, hsink.2.2.1, hsink.2.2.2.1,
      hsink.2.2.2.2.2.2.2.1, hsink.2.2.2.2.2.2.2.2⟩

private theorem backMap_genesis_y_ge_M (I : SoPLInstance) (J : BijPHPInstance) {r y : ℕ}
    (hS11 : (I.1.succ 1 1).isSome)
    (hr2 : 2 ≤ r) (hrN : r ≤ Nhat I.1 J.1) (hyM : I.1.M ≤ y) (hy2M : y + 1 ≤ 2 * I.1.M)
    (hS : (eoplSucc ((I, J), r, y)).isSome) (hP : eoplPred ((I, J), r, y) = none) :
    y = I.1.M + 1 ∧ IsGridSolution J.1 (.emptyHole ((r - 2) / Ntr I.1 + 1)) := by
  have hM : 2 ≤ I.1.M := I.2.1.2.2.1
  have hN1 : 1 ≤ I.1.N := by have := I.2.1.1; have := I.2.1.2.1; omega
  have hdb := eopl_decode_row_bounds (ntr_pos (I := I)) hr2 (Nhat_eq I.1 J.1 ▸ hrN)
  rw [eoplSucc_ge2 hr2 hrN (by omega) hy2M] at hS
  rw [eoplPred_ge2 hr2 hrN (by omega) (by omega)] at hP
  by_cases hyeqM : y = I.1.M
  · exfalso; subst hyeqM
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
      ite_eq_left_of_eq_true _ _ (eq_true (by simp))] at hS
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp)),
      show I.1.M - I.1.M + 1 = 1 by omega] at hP
    by_cases hx1 : (r - 2) % Ntr I.1 + 1 = 1
    · rw [hx1, succTr_le_N le_rfl hN1] at hP
      cases hI11 : I.1.succ 1 1 with | none => simp [hI11] at hS11 | some _ => simp [hI11] at hP
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; exact hx1))]
        at hS
      split_ifs at hS with hST
      · cases hSTv : succTr I.1 ((r - 2) % Ntr I.1 + 1) 1 with
        | none => simp [hSTv] at hST | some _ => simp [hSTv] at hP
      · simp at hS
  · by_cases hyeqM1 : y = I.1.M + 1
    · subst hyeqM1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        show I.1.M + 1 - I.1.M = 1 by omega] at hS
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_left_of_eq_true _ _ (eq_true (by simp))] at hP
      by_cases hx1 : (r - 2) % Ntr I.1 + 1 = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hx1]))] at hP
        have hPJnone : J.1.pred ((r - 2) / Ntr I.1 + 1) 2 = none := by
          cases hPJ : J.1.pred ((r - 2) / Ntr I.1 + 1) 2 with
          | none => rfl | some _ => simp only [hPJ, Option.elim_some] at hP; split_ifs at hP
        refine ⟨rfl, isGridSolution_emptyHole_iff.mpr
          ⟨J.2.2.1, J.2.2.2.1, hdb.1, hdb.2.1, ?_⟩⟩
        rw [J.2.2.2.2.1]; exact hPJnone
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; exact hx1))]
          at hP
        cases hSTv : succTr I.1 ((r - 2) % Ntr I.1 + 1) 1 with
        | none => simp [hSTv] at hS
        | some _ => rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hSTv]))] at hP; cases hP
    · exfalso
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by simp [hyeqM]))] at hS
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by simp [hyeqM1]))] at hP
      cases hSTv : succTr I.1 ((r - 2) % Ntr I.1 + 1) (y - I.1.M) with
      | none => simp [hSTv] at hS
      | some _ =>
        have hPT := predTr_isSome_of_succTr_isSome (by omega : 2 ≤ y - I.1.M) (by rw [hSTv]; rfl)
        cases hPTv : predTr I.1 ((r - 2) % Ntr I.1 + 1) (y - I.1.M) with
        | none => simp [hPTv] at hPT | some _ => simp [hPTv] at hP

private theorem eoplBackMap_correct (I : SoPLInstance) (J : BijPHPInstance)
    (H : EoPLInstance) (hHN : H.1.N = Nhat I.1 J.1) (hHM : H.1.M = 2 * I.1.M)
    (hHsucc : ∀ r y, H.1.succ r y = eoplSucc ((I, J), r, y))
    (hHpred : ∀ r y, H.1.pred r y = eoplPred ((I, J), r, y))
    (w : List Bool) (hw : EoPL H w) :
    searchMeet SoPL BijPHP (I, J) (eoplBackMap ((I, J), w)) := by
  by_cases hS11 : (I.1.succ 1 1).isSome
  · obtain ⟨s, rfl, hs⟩ := gridRel_iff.mp hw
    have hb := isGridSolution_bounds H.2.1 hs
    have _hM : 2 ≤ I.1.M := I.2.1.2.2.1; have _hB0 : I.1.B = 0 := I.2.2.2.2.2
    unfold eoplBackMap
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hS11]))]
    cases s with
    | missingPigeon r =>
      rw [isGridSolution_missingPigeon_iff, H.2.2.2.2.1, hHsucc] at hs
      have hr1 : r = 1 := by omega
      subst hr1; rw [eoplSucc_r1 le_rfl (by omega),
        ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega))] at hs
      cases hs.2.2
    | emptyHole r =>
      rw [isGridSolution_emptyHole_iff, H.2.2.2.2.2] at hs; omega
    | invalidHole r =>
      rw [isGridSolution_invalidHole_iff, hHN, hHM] at hs
      rcases hs with ⟨hr1, hrN, r', hS, _⟩; rw [hHsucc] at hS
      obtain ⟨h0, h1, h2, hx1, _⟩ := decodeSolBits_fields hb (Nat.zero_le H.1.M)
        (b₀ := false) (b₁ := false) (b₂ := true)
      simp only [encodeGridSolution_invalidHole]
      rw [h0, h1, h2, ← hHN, hx1]
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte, searchMeet_false_cons]
      exact gridRel_iff.mpr ⟨.invalidHole ((r - 2) % Ntr I.1 + 1),
        encodeGridSolution_invalidHole _ _ _, backMap_invalidHole I J hr1 hrN hS⟩
    | interception r y =>
      rw [isGridSolution_interception_iff, hHN, hHM] at hs
      rcases hs with ⟨hr1, hrN, hy1, hy2M, r', hS, hS2⟩; rw [hHsucc] at hS hS2
      obtain ⟨h0, h1, h2, hx1, hy'⟩ := decodeSolBits_fields hb.1 hb.2
        (b₀ := false) (b₁ := true) (b₂ := false)
      simp only [encodeGridSolution_interception]
      rw [h0, h1, h2, ← hHN, hx1, hy']
      simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_self]
      by_cases hyM : y + 1 = I.1.M
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hyM]))]
        have hbp := backMap_interception_eq_M I J hr1 hrN hyM hS hS2
        have hrel := badPigeon_gridRel J.2 hbp.1 hbp.2.1 hbp.2.2
        split_ifs at hrel ⊢ <;> exact searchMeet_true_cons.mpr hrel
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hyM]))]
        by_cases hylt : y + 1 < I.1.M
        · exact (backMap_interception_lt_M I J hy1 hylt hS hS2).elim
        · by_cases hyeqM : y = I.1.M
          · exact (backMap_interception_eq_M1 I J hS11 hyeqM hS hS2).elim
          · exact searchMeet_false_cons.mpr (gridRel_iff.mpr
              ⟨.interception ((r - 2) % Ntr I.1 + 1) (y - I.1.M),
                encodeGridSolution_interception _ _ _ _,
                backMap_interception_gt_M I J hr1 hrN (by omega) hy2M hS hS2⟩)
    | genesis r y =>
      rw [isGridSolution_genesis_iff, hHN, hHM, H.2.2.2.2.1] at hs
      rcases hs with ⟨_, _, hr1, hrN, hy1, hy2M, hns, hS, hP⟩
      rw [hHsucc] at hS; rw [hHpred] at hP
      obtain ⟨h0, h1, h2, hx1, hy'⟩ := decodeSolBits_fields hb.1 hb.2
        (b₀ := false) (b₁ := true) (b₂ := true)
      simp only [encodeGridSolution_genesis]
      rw [h0, h1, h2, ← hHN, hx1, hy']
      simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte]
      have hrne1 := backMap_genesis_r_ne_one I J hy1 hy2M hns hS hP
      have hr2 : 2 ≤ r := by omega
      by_cases hy1eq : y = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hy1eq]))]
        have hlt := backMap_genesis_y_lt_M I J hr2 hrN hy1 (by omega) hS hP
        rw [hy1eq, show I.1.M - 1 + 1 = I.1.M by omega] at hlt
        refine searchMeet_false_cons.mpr ?_; dsimp only
        exact gridRel_iff.mpr
          ⟨.invalidHole ((I.1.pred ((r - 2) % Ntr I.1 + 1) I.1.M).getD 0),
            encodeGridSolution_invalidHole _ _ _,
            isGridSolution_invalidHole_iff.mpr
              ⟨hlt.2.2.1, hlt.2.2.2.1, (r - 2) % Ntr I.1 + 1, hlt.2.2.2.2.1, by omega⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hy1eq]))]
        by_cases hylt : y < I.1.M
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hylt]))]
          have hlt := backMap_genesis_y_lt_M I J hr2 hrN hy1 hylt hS hP
          refine searchMeet_false_cons.mpr ?_; dsimp only
          exact gridRel_iff.mpr
            ⟨.interception ((I.1.pred ((r - 2) % Ntr I.1 + 1) (I.1.M - y + 1)).getD 0) (I.1.M - y),
              encodeGridSolution_interception _ _ _ _,
              isGridSolution_interception_iff.mpr
                ⟨hlt.2.2.1, hlt.2.2.2.1, by omega, by omega,
                  (r - 2) % Ntr I.1 + 1, hlt.2.2.2.2.1, hlt.2.2.2.2.2⟩⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hylt]))]
          have hge := backMap_genesis_y_ge_M I J hS11 hr2 hrN (by omega) hy2M hS hP
          exact searchMeet_true_cons.mpr (gridRel_iff.mpr
            ⟨.emptyHole ((r - 2) / Ntr I.1 + 1), encodeGridSolution_emptyHole _ _ _, hge.2⟩)
  · have hnone : I.1.succ 1 1 = none := by
      cases h : I.1.succ 1 1 with | none => rfl | some _ => exact (hS11 (by simp [h])).elim
    unfold eoplBackMap
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hnone]))]
    exact searchMeet_false_cons.mpr (gridRel_iff.mpr
      ⟨.missingPigeon 1, encodeGridSolution_missingPigeon _ _ _,
        isGridSolution_missingPigeon_iff.mpr ⟨le_rfl, by rw [I.2.2.2.2.1], hnone⟩⟩)

/-- **Lemma 8** (Göös et al., CCC 2022): `SoPL ⋏ BijPHP` reduces in polynomial time to `EoPL`. -/
theorem lemma_8_sopl_meet_bijPHP_reducible_eoPL :
    SearchReducible (encPair encSoPL encBijPHP) encEoPL (searchMeet SoPL BijPHP) EoPL := by
  let encA := encPair encSoPL encBijPHP
  have hI : ComputableInPolyTime (fun a : SoPLInstance × BijPHPInstance => a.1.1)
      encA encGridInstance := computableInPolyTime_gridSubtype_val.comp (fst _ _)
  have hJ : ComputableInPolyTime (fun a : SoPLInstance × BijPHPInstance => a.2.1)
      encA encGridInstance := computableInPolyTime_gridSubtype_val.comp (snd _ _)
  have hNhat := computableInPolyTime_Nhat hI hJ
  have hMhat := binary_mul' (const 2) (encGridInstance_M_polyTime hI)
  obtain ⟨codeS, hcodeS, hevalS⟩ :=
    exists_gridCircuitCode hNhat hMhat computableInPolyTime_eoplSucc eoplSucc_bounds
  obtain ⟨codeP, hcodeP, hevalP⟩ :=
    exists_gridCircuitCode hNhat hMhat computableInPolyTime_eoplPred eoplPred_bounds
  let rawF : SoPLInstance × BijPHPInstance → GridInstance := fun a =>
    ⟨Nhat a.1.1 a.2.1, 2 * a.1.1.M, 1, 0, true, true, codeS a, codeP a⟩
  have hrawF : ComputableInPolyTime rawF encA encGridInstance :=
    encGridInstance_mk_polyTime hNhat hMhat (const 1) (const 0)
      (const true) (const true) hcodeS hcodeP
  have hIsEoPL : ∀ a, (rawF a).IsEoPL := fun a => by
    have hM : 2 ≤ a.1.1.M := a.1.2.1.2.2.1
    refine ⟨⟨?_, ?_, ?_, fun h => by cases h⟩, rfl, rfl, rfl, rfl⟩
    · change 0 < 1; omega
    · exact nhat_pos
    · change 2 ≤ 2 * a.1.1.M; omega
  let f : SoPLInstance × BijPHPInstance → EoPLInstance := fun a => ⟨rawF a, hIsEoPL a⟩
  have hf : ComputableInPolyTime f encA encEoPL :=
    computableInPolyTime_gridSubtype_mk hrawF hIsEoPL
  refine SearchReducible.of_isTotalSearch isTotalSearch_EoPL hf
    computableInPolyTime_eoplBackMap fun a w hw => ?_
  have hHsucc : ∀ r y, (f a).1.succ r y = eoplSucc (a, r, y) := fun r y => by
    cases hE : eoplSucc (a, r, y) with
    | none =>
      cases hS : (f a).1.succ r y with
      | none => rfl
      | some v =>
        have hb := succBar_eq_some_bounds hS
        have hSraw := (succBar_eq_some_iff.mp hS).2.2.2.2.1
        change evalRaw (Nhat a.1.1 a.2.1) (2 * a.1.1.M) (codeS a) r y = some v at hSraw
        have hle1 : r ≤ Nhat a.1.1 a.2.1 := hb.2.1
        have hle2 : y ≤ 2 * a.1.1.M := by
          have := hb.2.2.2.1; change y + 1 ≤ 2 * a.1.1.M at this; omega
        rw [hevalS a r y hle1 hle2, hE] at hSraw; cases hSraw
    | some v =>
      have hvb := eoplSucc_bounds a r y v hE; have hdom := eoplSucc_dom hE
      have hP := eoplSucc_imp_eoplPred a hE
      exact succBar_eq_some_iff.mpr
        ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2,
          by change evalRaw _ _ (codeS a) r y = some v; rw [hevalS a r y hdom.2.1 (by omega), hE],
          fun _ => by
            change evalRaw _ _ (codeP a) v (y + 1) = some r
            rw [hevalP a v (y + 1) hvb.2 hdom.2.2.2, hP]⟩
  have hHpred : ∀ r y, (f a).1.pred r y = eoplPred (a, r, y) := fun r y => by
    cases hE : eoplPred (a, r, y) with
    | none =>
      cases hP : (f a).1.pred r y with
      | none => rfl
      | some v =>
        have hb := predBar_eq_some_bounds hP
        have hPraw := (predBar_eq_some_iff.mp hP).2.2.2.2.2.1
        change evalRaw (Nhat a.1.1 a.2.1) (2 * a.1.1.M) (codeP a) r y = some v at hPraw
        rw [hevalP a r y hb.2.2.1 hb.2.2.2.2.1, hE] at hPraw; cases hPraw
    | some v =>
      have hvb := eoplPred_bounds a r y v hE; have hdom := eoplPred_dom hE
      have hE' : eoplPred (a, r, (y - 1) + 1) = some v := by
        rw [show y - 1 + 1 = y by omega]; exact hE
      have hS := eoplPred_imp_eoplSucc a hE'
      exact predBar_eq_some_iff.mpr
        ⟨rfl, hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2,
          by change evalRaw _ _ (codeP a) r y = some v; rw [hevalP a r y hdom.2.1 hdom.2.2.2, hE],
          by change evalRaw _ _ (codeS a) v (y - 1) = some r
             rw [hevalS a v (y - 1) hvb.2 (by omega), hS]⟩
  exact eoplBackMap_correct a.1 a.2 (f a) rfl rfl hHsucc hHpred w hw

end Papers.lipics_ccc_2022_33
