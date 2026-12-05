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
import Papers.lipics_ccc_2022_33.SOPLCollapseDefs
import Papers.lipics_ccc_2022_33.PathPigeonhole
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# Collapse of `SoD ⋏ INJ-PHP` into `SoPL` (Lemma 7)

This module formalizes Lemma 7 of Göös, Hollender, Jain, Maystre, Pires, Robere, and Tao
(CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.33`): the search-problem meet `SoD ⋏ INJ-PHP` reduces
in polynomial time to `SoPL`, building on `SOPLCollapseDefs` and `PathPigeonhole`.

## Main results

* `Papers.«lipics-ccc-2022-33».lemma_7_sod_meet_injPHP_reducible_soPL`:
  `SearchReducible (encPair encSoD encInjPHP) encSoPL (searchMeet SoD InjPHP) SoPL`.
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Private polytime & padding helpers -/

private theorem polyTime_max {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => max (f a) (g a)) enc encNat := by
  have hle : ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool := by polytime
  have hite := ComputableInPolyTime.ite hle hg hf
  convert hite using 1
  funext a
  by_cases h : f a ≤ g a
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact max_eq_left (Nat.le_of_not_ge h)

private def lem7L (p : SoDInstance × InjPHPInstance) : ℕ :=
  max (max p.1.1.N p.2.1.B) 2

private theorem lem7L_ge_two (p : SoDInstance × InjPHPInstance) : 2 ≤ lem7L p :=
  le_max_right _ _

private theorem lem7L_ge_IN (p : SoDInstance × InjPHPInstance) : p.1.1.N ≤ lem7L p :=
  (le_max_left _ _).trans (le_max_left _ _)

private theorem lem7L_ge_JB (p : SoDInstance × InjPHPInstance) : p.2.1.B ≤ lem7L p :=
  (le_max_right _ _).trans (le_max_left _ _)

private theorem computableInPolyTime_lem7L :
    ComputableInPolyTime lem7L (encPair encSoD encInjPHP) encNat := by
  have hI : ComputableInPolyTime (fun p : SoDInstance × InjPHPInstance => p.1.1)
      (encPair encSoD encInjPHP) encGridInstance :=
    computableInPolyTime_gridSubtype_val.comp (fst _ _)
  have hJ : ComputableInPolyTime (fun p : SoDInstance × InjPHPInstance => p.2.1)
      (encPair encSoD encInjPHP) encGridInstance :=
    computableInPolyTime_gridSubtype_val.comp (snd _ _)
  exact polyTime_max (polyTime_max (encGridInstance_N_polyTime hI) (encGridInstance_B_polyTime hJ))
    (const 2)

/-- Compile the row-padded `INJ-PHP` instance with `B' = lem7L p` and `A' = N' = lem7L p + 1`. -/
private theorem exists_padded_injPHP :
    ∃ padInst : SoDInstance × InjPHPInstance → InjPHPInstance,
      ComputableInPolyTime padInst (encPair encSoD encInjPHP) encInjPHP ∧
      (∀ p, (padInst p).1.N = lem7L p + 1 ∧ (padInst p).1.M = 2 ∧
        (padInst p).1.A = lem7L p + 1 ∧ (padInst p).1.B = lem7L p) ∧
      (∀ p w, InjPHP (padInst p) w → InjPHP p.2 (padBack p.2.1 (lem7L p) w)) := by
  let encA := encPair encSoD encInjPHP
  let encArg := encPair encA (encPair encNat encNat)
  have hL : ComputableInPolyTime lem7L encA encNat := computableInPolyTime_lem7L
  have hNpad : ComputableInPolyTime (fun p => lem7L p + 1) encA encNat :=
    binary_add' hL (const 1)
  have hMpad : ComputableInPolyTime (fun _ : SoDInstance × InjPHPInstance => 2) encA encNat :=
    const 2
  have hJarg : ComputableInPolyTime
      (fun q : (SoDInstance × InjPHPInstance) × ℕ × ℕ => q.1.2.1) encArg encGridInstance :=
    computableInPolyTime_gridSubtype_val.comp ((snd _ _).comp (fst _ _))
  have hLarg : ComputableInPolyTime
      (fun q : (SoDInstance × InjPHPInstance) × ℕ × ℕ => lem7L q.1) encArg encNat :=
    hL.comp (fst _ _)
  have hxarg : ComputableInPolyTime
      (fun q : (SoDInstance × InjPHPInstance) × ℕ × ℕ => q.2.1) encArg encNat :=
    (fst _ _).comp (snd _ _)
  have hyarg : ComputableInPolyTime
      (fun q : (SoDInstance × InjPHPInstance) × ℕ × ℕ => q.2.2) encArg encNat :=
    (snd _ _).comp (snd _ _)
  have hSpoly : ComputableInPolyTime
      (fun q : (SoDInstance × InjPHPInstance) × ℕ × ℕ =>
        padSucc q.1.2.1 (lem7L q.1) q.2.1 q.2.2) encArg (encOption encNat) :=
    computableInPolyTime_padSucc hJarg hLarg hxarg hyarg
  have hPpoly : ComputableInPolyTime
      (fun q : (SoDInstance × InjPHPInstance) × ℕ × ℕ =>
        padPred q.1.2.1 (lem7L q.1) q.2.1 q.2.2) encArg (encOption encNat) :=
    computableInPolyTime_padPred hJarg hLarg hxarg hyarg
  obtain ⟨codeS, hcodeS, hevalS⟩ := exists_gridCircuitCode hNpad hMpad hSpoly
    fun p x y h hS => by
      have hb := padSucc_bounds (lem7L_ge_JB p) hS
      exact ⟨hb.1, by omega⟩
  obtain ⟨codeP, hcodeP, hevalP⟩ := exists_gridCircuitCode hNpad hMpad hPpoly
    fun p h y x hP => padPred_bounds (lem7L_ge_JB p) hP
  let mkPad : SoDInstance × InjPHPInstance → GridInstance := fun p =>
    ⟨lem7L p + 1, 2, lem7L p + 1, lem7L p, true, false, codeS p, codeP p⟩
  have hIsInj : ∀ p, (mkPad p).IsInjPHP := fun p =>
    ⟨⟨Nat.lt_succ_self _, le_rfl, le_rfl, fun h => by cases h⟩, rfl, rfl, rfl, rfl, rfl⟩
  let padInst : SoDInstance × InjPHPInstance → InjPHPInstance := fun p => ⟨mkPad p, hIsInj p⟩
  have hmkPoly : ComputableInPolyTime mkPad encA encGridInstance :=
    encGridInstance_mk_polyTime hNpad hMpad hNpad hL (const true) (const false) hcodeS hcodeP
  have hpadPoly : ComputableInPolyTime padInst encA encInjPHP :=
    computableInPolyTime_gridSubtype_mk hmkPoly hIsInj
  refine ⟨padInst, hpadPoly, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun p w hw => ?_⟩
  have hPsucc : ∀ x y, (padInst p).1.succ x y = padSucc p.2.1 (lem7L p) x y := fun x y => by
    apply Option.ext; intro h
    rw [succBar_eq_some_iff]
    constructor
    · rintro ⟨_, hxN, _, hyM, hEv, -⟩
      change x ≤ lem7L p + 1 at hxN
      change y + 1 ≤ 2 at hyM
      change evalRaw (lem7L p + 1) 2 (codeS p) x y = some h at hEv
      rw [hevalS p x y hxN (by omega)] at hEv; exact hEv
    · intro hS
      have hdom := padSucc_dom_bounds (lem7L_ge_JB p) hS
      have hb := padSucc_bounds (lem7L_ge_JB p) hS
      refine ⟨hdom.1, hdom.2.1, by omega, by change y + 1 ≤ 2; omega, ?_, fun _ => ?_⟩
      · change evalRaw (lem7L p + 1) 2 (codeS p) x y = some h
        rw [hevalS p x y hdom.2.1 (by omega)]; exact hS
      · change evalRaw (lem7L p + 1) 2 (codeP p) h (y + 1) = some x
        rw [hevalP p h (y + 1) (by omega) (by omega), hdom.2.2]
        exact (padSucc_iff_padPred p.2.2.2.1).mp (hdom.2.2 ▸ hS)
  obtain ⟨s, rfl, hs⟩ := gridRel_iff.mp hw
  have hJM : p.2.1.M = 2 := p.2.2.2.2.2.1
  have hJA : p.2.1.A = p.2.1.B + 1 := p.2.2.2.2.2.2.2
  have hJN : p.2.1.N = p.2.1.B + 1 := p.2.2.2.2.2.2.1.trans hJA
  exact padBack_correct hJM hJN hJA (lem7L_ge_JB p) rfl rfl rfl rfl rfl hPsucc hs

private theorem polyTime_consBits {α : Type} {enc : α ↪ List Bool} (b : Bool)
    {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => b :: f a) enc encBits := by polytime

private theorem polyTime_headD_tail_ite {α : Type} {enc : α ↪ List Bool}
    {u : α → List Bool} {branch : α × List Bool → List Bool}
    (hu : ComputableInPolyTime u enc encBits)
    (hbr : ComputableInPolyTime branch (encPair enc encBits) encBits) :
    ComputableInPolyTime
      (fun a => if (u a).headD false then true :: branch (a, (u a).tail) else u a) enc encBits := by
  have hid : ComputableInPolyTime (fun a : α => a) enc enc := by polytime
  have hhead : ComputableInPolyTime (fun a => (u a).headD false) enc encBool := by polytime
  have htail : ComputableInPolyTime (fun a => (u a).tail) enc encBits := by polytime
  exact ComputableInPolyTime.ite hhead (polyTime_consBits true (hbr.comp (hid.prod htail))) hu

private theorem lem7_succBar_eq {I Q : GridInstance} {L : ℕ} {S' P' : CircuitCode}
    (hQr : Q.r = true) (hL1 : 1 ≤ L) (hINL : I.N ≤ L) (hQN : Q.N = L * L) (hQM1 : 1 ≤ Q.M)
    (hS : ∀ r c, r ≤ L * L * L → c ≤ I.M * Q.M →
      evalRaw (L * L * L) (I.M * Q.M) S' r c = lem7Succ I Q L r c)
    (hP : ∀ r c, r ≤ L * L * L → c ≤ I.M * Q.M →
      evalRaw (L * L * L) (I.M * Q.M) P' r c = lem7Pred I Q L r c)
    (r c : ℕ) :
    succBar (L * L * L) (I.M * Q.M) true S' P' r c = lem7Succ I Q L r c := by
  apply Option.ext; intro r'
  rw [succBar_eq_some_iff]
  constructor
  · rintro ⟨_, hrN, _, hcM, hEv, -⟩
    rw [hS r c hrN (by omega)] at hEv; exact hEv
  · intro hEv
    have hdom := lem7Succ_dom_bounds hEv
    have hb := lem7Succ_bounds hL1 hINL hQN hEv
    refine ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2, ?_, fun _ => ?_⟩
    · rw [hS r c hdom.2.1 (by omega)]; exact hEv
    · rw [hP r' (c + 1) hb.2 hdom.2.2.2]
      exact (lem7Succ_iff_lem7Pred hQr hL1 hINL hQN hQM1).mp hEv

/-! ### Lemma 7 (`SoD ⋏ INJ-PHP ≤ SoPL`) -/

/-- **Lemma 7** (Göös et al., CCC 2022): `SoD ⋏ INJ-PHP` reduces in polynomial time to `SoPL`. -/
theorem lemma_7_sod_meet_injPHP_reducible_soPL :
    SearchReducible (encPair encSoD encInjPHP) encSoPL (searchMeet SoD InjPHP) SoPL := by
  let encA := encPair encSoD encInjPHP
  let encArg := encPair encA (encPair encNat encNat)
  obtain ⟨padInst, hpadPoly, hpadParams, hpadBack⟩ := exists_padded_injPHP
  obtain ⟨φ₆, g₆, hφ₆, hg₆, hφ₆Params, hφ₆Sol⟩ :=
    lemma_6_injPHP_explicit computableInPolyTime_fSq fSq_gt
  let QInst : SoDInstance × InjPHPInstance → PathInjPHPInstance fSq := fun p => φ₆ (padInst p)
  have hQInstPoly : ComputableInPolyTime QInst encA (encPathInjPHP fSq) := hφ₆.comp hpadPoly
  have hQval : ComputableInPolyTime (fun p => (QInst p).1) encA encGridInstance :=
    computableInPolyTime_gridSubtype_val.comp hQInstPoly
  have hIval : ComputableInPolyTime (fun p : SoDInstance × InjPHPInstance => p.1.1)
      encA encGridInstance := computableInPolyTime_gridSubtype_val.comp (fst _ _)
  have hJval : ComputableInPolyTime (fun p : SoDInstance × InjPHPInstance => p.2.1)
      encA encGridInstance := computableInPolyTime_gridSubtype_val.comp (snd _ _)
  have hL : ComputableInPolyTime lem7L encA encNat := computableInPolyTime_lem7L
  have hNhat : ComputableInPolyTime (fun p => lem7L p * lem7L p * lem7L p) encA encNat :=
    binary_mul' (binary_mul' hL hL) hL
  have hMhat : ComputableInPolyTime (fun p => p.1.1.M * (QInst p).1.M) encA encNat :=
    binary_mul' (encGridInstance_M_polyTime hIval) (encGridInstance_M_polyTime hQval)
  have hQN : ∀ p, (QInst p).1.N = lem7L p * lem7L p := fun p => by
    have h1 := (hφ₆Params (padInst p)).1
    rw [(hpadParams p).2.2.2, fSq_eq_mul (lem7L_ge_two p)] at h1; exact h1
  have hQA : ∀ p, (QInst p).1.A = lem7L p * lem7L p := fun p => by
    have h1 := (hφ₆Params (padInst p)).2.2.1
    rw [(hpadParams p).2.2.2, fSq_eq_mul (lem7L_ge_two p)] at h1; exact h1
  have hQB : ∀ p, (QInst p).1.B = lem7L p := fun p => by
    have h1 := (hφ₆Params (padInst p)).2.2.2
    rw [(hpadParams p).2.2.2] at h1; exact h1
  have hSpoly : ComputableInPolyTime
      (fun q : (SoDInstance × InjPHPInstance) × ℕ × ℕ =>
        lem7Succ q.1.1.1 (QInst q.1).1 (lem7L q.1) q.2.1 q.2.2) encArg (encOption encNat) :=
    computableInPolyTime_lem7Succ (hIval.comp (fst _ _)) (hQval.comp (fst _ _))
      (hL.comp (fst _ _)) ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _))
  have hPpoly : ComputableInPolyTime
      (fun q : (SoDInstance × InjPHPInstance) × ℕ × ℕ =>
        lem7Pred q.1.1.1 (QInst q.1).1 (lem7L q.1) q.2.1 q.2.2) encArg (encOption encNat) :=
    computableInPolyTime_lem7Pred (hIval.comp (fst _ _)) (hQval.comp (fst _ _))
      (hL.comp (fst _ _)) ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _))
  obtain ⟨codeS, hcodeS, hevalS⟩ := exists_gridCircuitCode hNhat hMhat hSpoly
    fun p r c r' hS => lem7Succ_bounds (by have := lem7L_ge_two p; omega) (lem7L_ge_IN p) (hQN p) hS
  obtain ⟨codeP, hcodeP, hevalP⟩ := exists_gridCircuitCode hNhat hMhat hPpoly
    fun p r' c' r hP => lem7Pred_bounds (by have := lem7L_ge_two p; omega) (hQN p) hP
  let mkH : SoDInstance × InjPHPInstance → GridInstance := fun p =>
    ⟨lem7L p * lem7L p * lem7L p, p.1.1.M * (QInst p).1.M, 1, 0, true, false, codeS p, codeP p⟩
  have hIsSoPL : ∀ p, (mkH p).IsSoPL := fun p => by
    have hL2 := lem7L_ge_two p
    have hIM : 2 ≤ p.1.1.M := p.1.2.1.2.2.1
    have hQM : 2 ≤ (QInst p).1.M := (QInst p).2.1.2.2.1
    refine ⟨⟨Nat.zero_lt_one, ?_, ?_, fun h => by cases h⟩, rfl, rfl, rfl, rfl⟩
    · change 1 ≤ lem7L p * lem7L p * lem7L p; nlinarith
    · change 2 ≤ p.1.1.M * (QInst p).1.M; nlinarith
  let f : SoDInstance × InjPHPInstance → SoPLInstance := fun p => ⟨mkH p, hIsSoPL p⟩
  have hf : ComputableInPolyTime f encA encSoPL :=
    computableInPolyTime_gridSubtype_mk
      (encGridInstance_mk_polyTime hNhat hMhat (const 1) (const 0)
        (const true) (const false) hcodeS hcodeP) hIsSoPL
  let g : (SoDInstance × InjPHPInstance) × List Bool → List Bool := fun q =>
    let u := lem7BaseBack q.1.1.1 (QInst q.1).1 (lem7L q.1) q.2
    if u.headD false then
      true :: padBack q.1.2.1 (lem7L q.1) (g₆ (padInst q.1, u.tail))
    else u
  have hg : ComputableInPolyTime g (encPair encA encBits) encBits := by
    let encB := encPair encA encBits
    have hu : ComputableInPolyTime
        (fun q : (SoDInstance × InjPHPInstance) × List Bool =>
          lem7BaseBack q.1.1.1 (QInst q.1).1 (lem7L q.1) q.2) encB encBits :=
      computableInPolyTime_lem7BaseBack (hIval.comp (fst _ _)) (hQval.comp (fst _ _))
        (hL.comp (fst _ _)) (snd _ _)
    have hbr : ComputableInPolyTime
        (fun x : ((SoDInstance × InjPHPInstance) × List Bool) × List Bool =>
          padBack x.1.1.2.1 (lem7L x.1.1) (g₆ (padInst x.1.1, x.2)))
        (encPair encB encBits) encBits :=
      computableInPolyTime_padBack
        (hJval.comp ((fst _ _).comp (fst _ _))) (hL.comp ((fst _ _).comp (fst _ _)))
        (hg₆.comp ((hpadPoly.comp ((fst _ _).comp (fst _ _))).prod (snd _ _)))
    exact polyTime_headD_tail_ite hu hbr
  refine SearchReducible.of_isTotalSearch isTotalSearch_SoPL hf hg fun p w hw => ?_
  have hHsucc : ∀ r c, (f p).1.succ r c = lem7Succ p.1.1 (QInst p).1 (lem7L p) r c := fun r c =>
    lem7_succBar_eq (QInst p).2.2.1 (by have := lem7L_ge_two p; omega) (lem7L_ge_IN p) (hQN p)
      (by have := (QInst p).2.1.2.2.1; omega) (hevalS p) (hevalP p) r c
  obtain ⟨s, rfl, hs⟩ := gridRel_iff.mp hw
  have hbase := lem7BaseBack_correct p.1.2 (QInst p).2.1 (lem7L_ge_two p) (lem7L_ge_IN p)
    (hQN p) (hQA p) (hQB p) rfl rfl rfl rfl hHsucc hs
  dsimp only [g]
  generalize hu : lem7BaseBack p.1.1 (QInst p).1 (lem7L p)
      (encodeGridSolution (f p).1.N (f p).1.M s) = u at hbase ⊢
  cases u with
  | nil => exact (searchMeet_nil hbase).elim
  | cons b rest =>
    cases b with
    | false =>
      simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
      have hIsol : GridRel p.1.1 rest := searchMeet_false_cons.mp hbase
      exact searchMeet_false_cons.mpr hIsol
    | true =>
      simp only [List.headD_cons, ↓reduceIte, List.tail_cons]
      have hQsol : PathInjPHP fSq (QInst p) rest := searchMeet_true_cons.mp hbase
      have hpadSol : InjPHP (padInst p) (g₆ (padInst p, rest)) := hφ₆Sol (padInst p) rest hQsol
      exact searchMeet_true_cons.mpr (hpadBack p _ hpadSol)

end Papers.lipics_ccc_2022_33
