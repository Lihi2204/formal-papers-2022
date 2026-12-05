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
import Papers.lipics_ccc_2022_33.SOPLCollapseDefs
import Papers.lipics_ccc_2022_33.PathPigeonhole
import Papers.lipics_ccc_2022_33.PPPExtensionsBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Section 6: `PLS ∩ PPP`-Completeness of `SoD` Without Merging

This module proves the Section 6 completeness theorems of Göös, Hollender, Jain, Maystre, Pires,
Robere, and Tao (CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.33`):

## Main results

* `Papers.«lipics-ccc-2022-33».sod_meet_pigeonCircuit_reducible_soDNoMerge`:
  `SoD ⋏ Pigeon-Circuit ≤ SoDNoMerge`.
* `Papers.«lipics-ccc-2022-33».SoDNoMerge_searchComplete_PLS_inter_PPP`:
  `SoDNoMerge` is complete for `PLS ∩ PPP`.
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Private polytime & bitstring helpers -/

private theorem polyTime_max {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => max (f a) (g a)) enc encNat := by
  have hite := ComputableInPolyTime.ite (by polytime : ComputableInPolyTime
    (fun a => decide (f a ≤ g a)) enc encBool) hg hf
  convert hite using 1; funext a
  by_cases h : f a ≤ g a
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact max_eq_left (by omega)

private theorem polyTime_eq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) enc encBool := by
  have h := bool_and.comp ((binary_le' hf hg).prod (binary_le' hg hf))
  convert h using 1; funext a; simp [Nat.le_antisymm_iff]

private theorem polyTime_and {α : Type} {enc : α ↪ List Bool} {c₁ c₂ : α → Bool}
    (h₁ : ComputableInPolyTime c₁ enc encBool) (h₂ : ComputableInPolyTime c₂ enc encBool) :
    ComputableInPolyTime (fun a => c₁ a && c₂ a) enc encBool :=
  bool_and.comp (h₁.prod h₂)

private theorem polyTime_consBits {α : Type} {enc : α ↪ List Bool} (b : Bool)
    {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => b :: f a) enc encBits := by polytime

private theorem polyTime_extToGrid {α : Type} {enc : α ↪ List Bool}
    {J : α → ExtGridInstance} (hJ : ComputableInPolyTime J enc encExtGridInstance) :
    ComputableInPolyTime (fun a => (J a).toGrid) enc encGridInstance :=
  encGridInstance_mk_polyTime (encExtGridInstance_N_polyTime hJ)
    (encExtGridInstance_M_polyTime hJ) (encExtGridInstance_A_polyTime hJ)
    (encExtGridInstance_B_polyTime hJ) (encExtGridInstance_r_polyTime hJ)
    (encExtGridInstance_b_polyTime hJ) (encExtGridInstance_S_polyTime hJ)
    (encExtGridInstance_P_polyTime hJ)

private theorem decodeSolBits_fields {N M : ℕ} {b₀ b₁ b₂ : Bool} {x₁ x₂ y : ℕ}
    (hx₁ : x₁ ≤ N) (hx₂ : x₂ ≤ N) (hy : y ≤ M) :
    let w := encodeSolBits N M b₀ b₁ b₂ x₁ x₂ y
    w.getD 0 false = b₀ ∧ w.getD 1 false = b₁ ∧ w.getD 2 false = b₂ ∧
      decodeSolX1 N w = x₁ ∧ decodeSolX2 N w = x₂ ∧ decodeSolY N w = y := by
  have hrt := decodeSolBits_roundtrip (N := N) (M := M) hx₁ hx₂ hy
    (b₀ := b₀) (b₁ := b₁) (b₂ := b₂)
  dsimp only at hrt; rw [decodeSolTag_eq] at hrt
  exact ⟨congrArg Prod.fst hrt.1, congrArg (fun p => p.2.1) hrt.1,
    congrArg (fun p => p.2.2) hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2⟩

private theorem encodeGridSolution_not_collision {N M : ℕ} (sb : GridSolution) :
    ((encodeGridSolution N M sb).getD 0 false && !(encodeGridSolution N M sb).getD 1 false &&
      (encodeGridSolution N M sb).getD 2 false) = false := by
  cases sb <;> simp [encodeGridSolution_missingPigeon, encodeGridSolution_invalidHole,
    encodeGridSolution_interception, encodeGridSolution_genesis,
    encodeGridSolution_emptyHole, encodeSolBits_eq]

/-! ### Row-padding for `Pigeon-Circuit` -/

private def pppL (p : SoDInstance × PigeonCircuitInstance) : ℕ := max (max p.1.1.N p.2.1.B) 2

private theorem pppL_ge_two (p : SoDInstance × PigeonCircuitInstance) : 2 ≤ pppL p :=
  le_max_right _ _

private theorem pppL_ge_IN (p : SoDInstance × PigeonCircuitInstance) : p.1.1.N ≤ pppL p :=
  (le_max_left _ _).trans (le_max_left _ _)

private theorem pppL_ge_JB (p : SoDInstance × PigeonCircuitInstance) : p.2.1.B ≤ pppL p :=
  (le_max_right _ _).trans (le_max_left _ _)

private theorem computableInPolyTime_pppL_comp {α : Type} {enc : α ↪ List Bool}
    {p : α → SoDInstance × PigeonCircuitInstance}
    (hp : ComputableInPolyTime p enc (encPair encSoD encPigeonCircuit)) :
    ComputableInPolyTime (fun a => pppL (p a)) enc encNat :=
  polyTime_max (polyTime_max
    (encGridInstance_N_polyTime (computableInPolyTime_gridSubtype_val.comp ((fst _ _).comp hp)))
    (encExtGridInstance_B_polyTime
      (computableInPolyTime_extGridSubtype_val.comp ((snd _ _).comp hp)))) (const 2)

private def padExtBack (J : ExtGridInstance) (L : ℕ) (w : List Bool) : List Bool :=
  if w.getD 0 false && !w.getD 1 false && w.getD 2 false then
    encodeSolBits J.N J.M true false true (decodeSolX1 (L + 1) w) (decodeSolX2 (L + 1) w) 1
  else padBack J.toGrid L w

private theorem computableInPolyTime_padExtBack {α : Type} {enc : α ↪ List Bool}
    {J : α → ExtGridInstance} {L : α → ℕ} {w : α → List Bool}
    (hJ : ComputableInPolyTime J enc encExtGridInstance)
    (hL : ComputableInPolyTime L enc encNat) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => padExtBack (J a) (L a) (w a)) enc encBits := by
  have hL1 := binary_add' hL (const 1)
  have hb0 : ComputableInPolyTime (fun a => (w a).getD 0 false) enc encBool := by polytime
  have hb1 : ComputableInPolyTime (fun a => (w a).getD 1 false) enc encBool := by polytime
  have hb2 : ComputableInPolyTime (fun a => (w a).getD 2 false) enc encBool := by polytime
  have htag := polyTime_and (polyTime_and hb0 (bool_not.comp hb1)) hb2
  have hcol := computableInPolyTime_encodeSolBits (encExtGridInstance_N_polyTime hJ)
    (encExtGridInstance_M_polyTime hJ) (const true) (const false) (const true)
    (computableInPolyTime_decodeSolX1 hL1 hw) (computableInPolyTime_decodeSolX2 hL1 hw) (const 1)
  have hite := ComputableInPolyTime.ite htag hcol
    (computableInPolyTime_padBack (polyTime_extToGrid hJ) hL hw)
  convert hite using 1; funext a; unfold padExtBack; rfl

private theorem exists_padded_pigeonCircuit :
    ∃ padInst : SoDInstance × PigeonCircuitInstance → PigeonCircuitInstance,
      ComputableInPolyTime padInst (encPair encSoD encPigeonCircuit) encPigeonCircuit ∧
      (∀ p, (padInst p).1.N = pppL p + 1 ∧ (padInst p).1.M = 2 ∧
        (padInst p).1.A = pppL p + 1 ∧ (padInst p).1.B = pppL p) ∧
      (∀ p w, PigeonCircuit (padInst p) w →
        PigeonCircuit p.2 (padExtBack p.2.1 (pppL p) w)) := by
  let encA := encPair encSoD encPigeonCircuit
  let encArg := encPair encA (encPair encNat encNat)
  have hL : ComputableInPolyTime pppL encA encNat := computableInPolyTime_pppL_comp .id'
  have hNpad := binary_add' hL (const 1)
  have hJarg : ComputableInPolyTime
      (fun q : (SoDInstance × PigeonCircuitInstance) × ℕ × ℕ => q.1.2.1.toGrid)
      encArg encGridInstance :=
    polyTime_extToGrid (computableInPolyTime_extGridSubtype_val.comp ((snd _ _).comp (fst _ _)))
  have hSpoly := computableInPolyTime_padSucc hJarg (hL.comp (fst _ _))
    ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _))
  obtain ⟨codeS, hcodeS, hevalS⟩ := exists_gridCircuitCode hNpad (const 2) hSpoly
    fun p x y h hS => by
      have hb := padSucc_bounds (pppL_ge_JB p) hS; change 1 ≤ h ∧ h ≤ pppL p at hb
      exact ⟨hb.1, by omega⟩
  let mkPad : SoDInstance × PigeonCircuitInstance → ExtGridInstance := fun p =>
    ⟨pppL p + 1, 2, pppL p + 1, pppL p, false, false, true, codeS p, codeS p⟩
  have hIsPC : ∀ p, (mkPad p).IsPigeonCircuit := fun p =>
    ⟨⟨Nat.lt_succ_self _, le_rfl, le_rfl, fun _ => rfl, fun h => by cases h.2⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  let padInst : SoDInstance × PigeonCircuitInstance → PigeonCircuitInstance :=
    fun p => ⟨mkPad p, hIsPC p⟩
  have hpadPoly : ComputableInPolyTime padInst encA encPigeonCircuit :=
    computableInPolyTime_extGridSubtype_mk (encExtGridInstance_mk_polyTime hNpad (const 2) hNpad hL
      (const false) (const false) (const true) hcodeS hcodeS) hIsPC
  refine ⟨padInst, hpadPoly, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun p w hw => ?_⟩
  have hPsucc : ∀ x y, (padInst p).1.succ x y = padSucc p.2.1.toGrid (pppL p) x y := fun x y => by
    apply Option.ext; intro h; rw [succBar_eq_some_iff]; constructor
    · rintro ⟨_, hxN, _, hyM, hEv, -⟩
      change x ≤ pppL p + 1 at hxN; change y + 1 ≤ 2 at hyM
      change evalRaw (pppL p + 1) 2 (codeS p) x y = some h at hEv
      rwa [hevalS p x y hxN (by omega)] at hEv
    · intro hS; have hdom := padSucc_dom_bounds (pppL_ge_JB p) hS
      refine ⟨hdom.1, hdom.2.1, by omega, by change y + 1 ≤ 2; omega, ?_, fun hr => by cases hr⟩
      change evalRaw (pppL p + 1) 2 (codeS p) x y = some h
      rw [hevalS p x y hdom.2.1 (by omega)]; exact hS
  have hJM := p.2.2.2.2.2.1; have hJN' := p.2.2.2.2.2.2.1; have hJA := p.2.2.2.2.2.2.2
  have hJN : p.2.1.N = p.2.1.B + 1 := hJN'.trans hJA
  obtain ⟨s, rfl, hs⟩ := extGridRel_iff.mp hw
  cases s with
  | base sb =>
    have hsb : IsGridSolution (padInst p).1.toGrid sb := isExtGridSolution_base_iff.mp hs
    have hnc : ¬ (((encodeGridSolution (pppL p + 1) 2 sb).getD 0 false &&
        !(encodeGridSolution (pppL p + 1) 2 sb).getD 1 false &&
        (encodeGridSolution (pppL p + 1) 2 sb).getD 2 false) = true) := by
      rw [encodeGridSolution_not_collision]; decide
    have hback : padExtBack p.2.1 (pppL p)
        (encodeExtGridSolution (padInst p).1.N (padInst p).1.M (.base sb)) =
        padBack p.2.1.toGrid (pppL p)
          (encodeGridSolution (padInst p).1.toGrid.N (padInst p).1.toGrid.M sb) := by
      rw [encodeExtGridSolution_base]; unfold padExtBack; dsimp only [padInst, mkPad] at hnc ⊢
      exact ite_eq_right_of_eq_false _ _ (eq_false hnc)
    rw [hback]
    obtain ⟨s0, hs0eq, hs0⟩ := gridRel_iff.mp
      (padBack_correct hJM hJN hJA (pppL_ge_JB p) rfl rfl rfl rfl rfl hPsucc hsb)
    exact extGridRel_iff.mpr ⟨.base s0, by rw [encodeExtGridSolution_base]; exact hs0eq,
      isExtGridSolution_base_iff.mpr hs0⟩
  | collision x₁ x₂ y =>
    rcases isExtGridSolution_collision_iff.mp hs with
      ⟨_, _, _, hx1N, _, hx2N, hy1, hyM, hne, h, hS1, hS2⟩
    change x₁ ≤ pppL p + 1 at hx1N; change x₂ ≤ pppL p + 1 at hx2N; change y + 1 ≤ 2 at hyM
    have hy : y = 1 := by omega
    subst hy; rw [hPsucc] at hS1 hS2
    obtain ⟨hx1', hx1B, hx2', hx2B, hJ1, hJ2⟩ := padSucc_collision_imp hS1 hS2 hne
    change x₁ ≤ p.2.1.B + 1 at hx1B; change x₂ ≤ p.2.1.B + 1 at hx2B
    have hrt := decodeSolBits_fields (N := pppL p + 1) (M := 2)
      (b₀ := true) (b₁ := false) (b₂ := true) hx1N hx2N (by omega : 1 ≤ 2)
    rw [encodeExtGridSolution_collision]; unfold padExtBack; dsimp only [padInst, mkPad]
    rw [hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2.1, hrt.2.2.2.2.1]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    exact extGridRel_iff.mpr ⟨.collision x₁ x₂ 1, encodeExtGridSolution_collision _ _ _ _ _,
      isExtGridSolution_collision_iff.mpr ⟨p.2.2.2.1, p.2.2.2.2.1, hx1', by omega,
        hx2', by omega, le_rfl, by omega, hne, h, hJ1, hJ2⟩⟩

/-! ### Base-solution back-map (without `Q.Valid` reversibility restriction) -/

private def baseBack (I Q : GridInstance) (L : ℕ) (w : List Bool) : List Bool :=
  let Nhat := L * L * L
  let r := decodeSolX1 Nhat w; let c := decodeSolY Nhat w
  if !w.getD 0 false && !w.getD 1 false && !w.getD 2 false then
    if (I.succ 1 1).isSome then true :: encodeSolBits Q.N Q.M false false false 1 0 0
    else false :: encodeSolBits I.N I.M false false false 1 0 0
  else
    let r' := (lem7Succ I Q L r c).getD 0
    let α := (r - 1) % (L * L) + 1; let α' := (r' - 1) % (L * L) + 1
    let x' := (r' - 1) / (L * L) + 1; let j' := (α' - 1) / L + 1
    let k' := c % Q.M + 1; let y' := c / Q.M + 1
    if decide (k' = 1) then
      if (I.succ x' y').isSome then true :: encodeSolBits Q.N Q.M false false false α' 0 0
      else if decide (y' = I.M) then false :: encodeSolBits I.N I.M false false true j' 0 0
      else false :: encodeSolBits I.N I.M false true false j' 0 (y' - 1)
    else if decide (k' = Q.M) then true :: encodeSolBits Q.N Q.M false false true α 0 0
    else true :: encodeSolBits Q.N Q.M false true false α 0 (k' - 1)

private theorem computableInPolyTime_baseBack {α : Type} {enc : α ↪ List Bool}
    {I Q : α → GridInstance} {L : α → ℕ} {w : α → List Bool}
    (hI : ComputableInPolyTime I enc encGridInstance)
    (hQ : ComputableInPolyTime Q enc encGridInstance)
    (hL : ComputableInPolyTime L enc encNat) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => baseBack (I a) (Q a) (L a) (w a)) enc encBits := by
  have hIN := encGridInstance_N_polyTime hI; have hIM := encGridInstance_M_polyTime hI
  have hQN := encGridInstance_N_polyTime hQ; have hQM := encGridInstance_M_polyTime hQ
  have hLL := binary_mul' hL hL; have hNhat := binary_mul' hLL hL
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

private theorem baseBack_interception_k1 {I Q : GridInstance} {L r r' c : ℕ}
    (hI : I.IsSoD) (hQM : 2 ≤ Q.M) (hL1 : 1 ≤ L) (hINL : I.N ≤ L) (hQA : Q.A = L * L)
    (hr1 : 1 ≤ r) (hrN : r ≤ L * L * L) (hcM : c + 2 ≤ I.M * Q.M) (hk'1 : c % Q.M + 1 = 1)
    (hS1 : lem7Succ I Q L r c = some r') (hS2 : lem7Succ I Q L r' (c + 1) = none) :
    let α' := (r' - 1) % (L * L) + 1; let x' := (r' - 1) / (L * L) + 1
    let j' := (α' - 1) / L + 1; let y' := c / Q.M + 1
    searchMeet GridRel GridRel (I, Q)
      (if (I.succ x' y').isSome then true :: encodeSolBits Q.N Q.M false false false α' 0 0
      else if decide (y' = I.M) then false :: encodeSolBits I.N I.M false false true j' 0 0
      else false :: encodeSolBits I.N I.M false true false j' 0 (y' - 1)) := by
  dsimp only
  have hrb := decode_row_bounds hL1 hr1 hrN; have hpb := decode_pairL_bounds hL1 hrb.1 hrb.2.1
  have hy'M : c / Q.M + 1 ≤ I.M := by
    simpa only [Nat.add_sub_cancel] using
      (decode_col_bounds (M := I.M) (M' := Q.M) (by omega) (by omega : 1 ≤ c + 1) (by omega)).2.2.2
  have hc1_eq : c + 1 = encCol Q.M 1 (c / Q.M + 1) := by
    simpa only [Nat.add_sub_cancel, hk'1] using
      (decode_encCol (M' := Q.M) (c := c + 1) (by omega)).symm
  have hy'2 : 2 ≤ c / Q.M + 1 := by
    cases hq : c / Q.M with
    | zero =>
      have hdm := Nat.div_add_mod c Q.M; have hdom := lem7Succ_dom_bounds hS1
      rw [hq, show c % Q.M = 0 by omega] at hdm; simp only [mul_zero, add_zero] at hdm; omega
    | succ _ => omega
  have hc_last : c = encCol Q.M Q.M (c / Q.M) := by
    have hstep := encCol_succ_eq (M' := Q.M) (y := c / Q.M) (by omega); omega
  set α := (r - 1) % (L * L) + 1; set x := (r - 1) / (L * L) + 1
  set i := (α - 1) % L + 1; set j := (α - 1) / L + 1
  rw [show r = encRow L (encPairL L i j) x from by rw [decode_encPairL hrb.1, decode_encRow hr1],
    hc_last, lem7Succ_enc_last hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2 hrb.2.2.1 hrb.2.2.2
      (by omega) (by omega) (by omega)] at hS1
  split_ifs at hS1 with hj1
  cases hIS : I.succ x (c / Q.M) with
  | none => simp [hIS] at hS1
  | some z =>
    simp only [hIS, Option.elim_some, Option.some.injEq] at hS1; subst hS1
    have hzb := succBar_eq_some_bounds hIS
    have hp := encPairL_bounds hpb.1 hpb.2.1 hrb.2.2.1 hrb.2.2.2
    have hdr' := encRow_decode hp.1 hp.2 hzb.2.2.2.2.1
    have hdp' := encPairL_decode hpb.1 hpb.2.1 hrb.2.2.1
    rw [hdr'.1, hdr'.2, hdp'.2]
    rw [hc1_eq, lem7Succ_enc_mid hp.1 hp.2 hzb.2.2.2.2.1 (hzb.2.2.2.2.2.trans hINL)
      le_rfl (by omega) (by omega) hy'M] at hS2
    cases hIS2 : I.succ z (c / Q.M + 1) with
    | some _ =>
      simp only [hIS2, Option.isSome_some, ↓reduceIte] at hS2 ⊢
      have hQS : Q.succ (encPairL L i x) 1 = none := by
        cases hq : Q.succ (encPairL L i x) 1 with | none => rfl | some _ => simp [hq] at hS2
      refine searchMeet_true_cons.mpr ?_; dsimp only
      exact gridRel_iff.mpr ⟨.missingPigeon _, encodeGridSolution_missingPigeon _ _ _,
        isGridSolution_missingPigeon_iff.mpr ⟨hp.1, by rw [hQA]; exact hp.2, hQS⟩⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      by_cases hy'eq : c / Q.M + 1 = I.M
      · simp only [hy'eq, decide_true, ↓reduceIte]
        have hIS' : I.succ x (I.M - 1) = some z := by rwa [show I.M - 1 = c / Q.M by omega]
        refine searchMeet_false_cons.mpr ?_; dsimp only
        exact gridRel_iff.mpr ⟨.invalidHole _, encodeGridSolution_invalidHole _ _ _,
          isGridSolution_invalidHole_iff.mpr ⟨hzb.1, hzb.2.1, z, hIS', by rw [hI.2.2.2.2]; omega⟩⟩
      · simp only [hy'eq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        refine searchMeet_false_cons.mpr ?_; dsimp only
        exact gridRel_iff.mpr ⟨.interception _ (c / Q.M), encodeGridSolution_interception _ _ _ _,
          isGridSolution_interception_iff.mpr ⟨hzb.1, hzb.2.1, by omega, by omega, z, hIS, hIS2⟩⟩

private theorem baseBack_interception_gt1 {I Q : GridInstance} {L r r' c : ℕ}
    (hQM : 2 ≤ Q.M) (hL1 : 1 ≤ L) (hQN : Q.N = L * L) (hQB : Q.B = L)
    (hr1 : 1 ≤ r) (hrN : r ≤ L * L * L) (hcM : c + 2 ≤ I.M * Q.M) (hk'1 : c % Q.M + 1 ≠ 1)
    (hS1 : lem7Succ I Q L r c = some r') (hS2 : lem7Succ I Q L r' (c + 1) = none) :
    let α := (r - 1) % (L * L) + 1; let k' := c % Q.M + 1
    searchMeet GridRel GridRel (I, Q)
      (if decide (k' = Q.M) then true :: encodeSolBits Q.N Q.M false false true α 0 0
      else true :: encodeSolBits Q.N Q.M false true false α 0 (k' - 1)) := by
  dsimp only
  have hrb := decode_row_bounds hL1 hr1 hrN
  have hcb' := decode_col_bounds (M := I.M) (M' := Q.M) (by omega) (by omega : 1 ≤ c + 1) (by omega)
  have hk'M : c % Q.M + 1 ≤ Q.M := by simpa only [Nat.add_sub_cancel] using hcb'.2.1
  have hy'1 : 1 ≤ c / Q.M + 1 := Nat.succ_pos _
  have hy'M : c / Q.M + 1 ≤ I.M := by simpa only [Nat.add_sub_cancel] using hcb'.2.2.2
  have hc1_eq : c + 1 = encCol Q.M (c % Q.M + 1) (c / Q.M + 1) := by
    simpa only [Nat.add_sub_cancel] using (decode_encCol (M' := Q.M) (c := c + 1) (by omega)).symm
  have hc_mid : c = encCol Q.M (c % Q.M) (c / Q.M + 1) := by
    have hstep := encCol_succ_lt (M' := Q.M) (k := c % Q.M) (y := c / Q.M + 1); omega
  rw [← decode_encRow (L := L) hr1, hc_mid,
    lem7Succ_enc_mid hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2 (by omega) (by omega) hy'1 hy'M] at hS1
  split_ifs at hS1 with hIs
  cases hQ1 : Q.succ ((r - 1) % (L * L) + 1) (c % Q.M) with
  | none => simp [hQ1] at hS1
  | some β =>
    simp only [hQ1, Option.elim_some, Option.some.injEq] at hS1; subst hS1
    have hβb := succBar_eq_some_bounds hQ1; have hβL : β ≤ L * L := hQN ▸ hβb.2.2.2.2.2
    by_cases hk'eq : c % Q.M + 1 = Q.M
    · simp only [hk'eq, decide_true, ↓reduceIte]
      have hβp := decode_pairL_bounds hL1 hβb.2.2.2.2.1 hβL
      have hc1_end : c + 1 = encCol Q.M Q.M (c / Q.M + 1) := by rw [hc1_eq, hk'eq]
      have hy'lt : c / Q.M + 1 + 1 ≤ I.M := by
        have hstep : c + 2 = encCol Q.M 1 (c / Q.M + 1 + 1) := by
          have := encCol_succ_eq (M' := Q.M) (y := c / Q.M + 1) hy'1; omega
        have hcb2 := decode_col_bounds (M := I.M) (M' := Q.M) (by omega) (by omega : 1 ≤ c + 2) hcM
        have hdc := encCol_decode (M' := Q.M) (k := 1) (y := c / Q.M + 1 + 1) le_rfl (by omega)
          (by omega)
        rw [← hstep] at hdc; simpa only [hdc.2] using hcb2.2.2.2
      rw [← decode_encPairL (L := L) hβb.2.2.2.2.1, hc1_end,
        lem7Succ_enc_last hβp.1 hβp.2.1 hβp.2.2.1 hβp.2.2.2 hrb.2.2.1 hrb.2.2.2
          (by omega) hy'1 hy'lt] at hS2
      have hj'ne : (β - 1) / L + 1 ≠ 1 := fun hj'1 => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true hj'1)] at hS2
        cases hIxy : I.succ ((r - 1) / (L * L) + 1) (c / Q.M + 1) with
        | none => simp [hIxy] at hIs | some _ => simp [hIxy] at hS2
      have hβgt : L < β := by
        have := Nat.div_mul_le_self (β - 1) L
        have : L ≤ (β - 1) / L * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      have hQ1' : Q.succ ((r - 1) % (L * L) + 1) (Q.M - 1) = some β := by
        rwa [show Q.M - 1 = c % Q.M by omega]
      refine searchMeet_true_cons.mpr ?_; dsimp only
      exact gridRel_iff.mpr ⟨.invalidHole _, encodeGridSolution_invalidHole _ _ _,
        isGridSolution_invalidHole_iff.mpr ⟨hrb.1, by omega, β, hQ1', by omega⟩⟩
    · simp only [hk'eq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      rw [hc1_eq, lem7Succ_enc_mid hβb.2.2.2.2.1 hβL hrb.2.2.1 hrb.2.2.2
        (by omega) (by omega) hy'1 hy'M, ite_eq_left_of_eq_true _ _ (eq_true hIs)] at hS2
      have hQ2 : Q.succ β (c % Q.M + 1) = none := by
        cases hq : Q.succ β (c % Q.M + 1) with | none => rfl | some _ => simp [hq] at hS2
      refine searchMeet_true_cons.mpr ?_; dsimp only
      exact gridRel_iff.mpr ⟨.interception _ (c % Q.M), encodeGridSolution_interception _ _ _ _,
        isGridSolution_interception_iff.mpr ⟨hrb.1, by omega, by omega, by omega, β, hQ1, hQ2⟩⟩

private theorem baseBack_correct {I Q H : GridInstance} {L : ℕ}
    (hI : I.IsSoD) (hQM : 2 ≤ Q.M) (hL2 : 2 ≤ L) (hINL : I.N ≤ L)
    (hQN : Q.N = L * L) (hQA : Q.A = L * L) (hQB : Q.B = L)
    (hHN : H.N = L * L * L) (hHM : H.M = I.M * Q.M)
    (hHA : H.A = 1) (hHb : H.b = false) (hHsucc : ∀ r c, H.succ r c = lem7Succ I Q L r c)
    {s : GridSolution} (hs : IsGridSolution H s) :
    searchMeet GridRel GridRel (I, Q) (baseBack I Q L (encodeGridSolution H.N H.M s)) := by
  have _hIM : 2 ≤ I.M := hI.1.2.2.1; have hL1 : 1 ≤ L := by omega
  cases s with
  | missingPigeon r =>
    rcases isGridSolution_missingPigeon_iff.mp hs with ⟨hr1, hrA, hS⟩
    have hr_eq : r = 1 := by omega
    subst hr_eq; rw [hHsucc] at hS; rw [encodeGridSolution_missingPigeon, hHN, hHM]
    have h1r : encRow L 1 1 = 1 := by simpa using decode_encRow (L := L) le_rfl
    have h1c : encCol Q.M 1 1 = 1 := by simpa using decode_encCol (M' := Q.M) le_rfl
    have hS' : lem7Succ I Q L (encRow L 1 1) (encCol Q.M 1 1) = none := by rwa [h1r, h1c]
    rw [lem7Succ_enc_mid le_rfl (by nlinarith) le_rfl hL1 le_rfl (by omega) le_rfl (by omega)]
      at hS'
    have hrt := decodeSolBits_fields (N := L * L * L) (M := I.M * Q.M)
      (b₀ := false) (b₁ := false) (b₂ := false) (x₁ := 1) (x₂ := 0) (y := 0)
      (by nlinarith) (Nat.zero_le _) (Nat.zero_le _)
    unfold baseBack; dsimp only; rw [hrt.1, hrt.2.1, hrt.2.2.1]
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
        isGridSolution_missingPigeon_iff.mpr ⟨le_rfl, by rw [hQA]; nlinarith, hQS⟩⟩
  | invalidHole r =>
    rcases isGridSolution_invalidHole_iff.mp hs with ⟨hr1, hrN, r', hS, _⟩
    rw [hHsucc, hHM] at hS; rw [hHN] at hrN
    have hrb := decode_row_bounds hL1 hr1 hrN
    have hm : (I.M - 1) * Q.M + Q.M = I.M * Q.M := by
      rw [← Nat.succ_mul, show (I.M - 1).succ = I.M by omega]
    have hsub : I.M * Q.M - 1 = (Q.M - 1) + (I.M - 1) * Q.M := by omega
    have hlast : I.M * Q.M - 1 = encCol Q.M (Q.M - 1) I.M := by
      have hdc := decode_encCol (M' := Q.M) (c := I.M * Q.M) (by nlinarith)
      have hmod : (I.M * Q.M - 1) % Q.M + 1 = Q.M := by
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hdiv : (I.M * Q.M - 1) / Q.M + 1 = I.M := by
        rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
      rw [hmod, hdiv] at hdc
      have hstep := encCol_succ_lt (M' := Q.M) (k := Q.M - 1) (y := I.M)
      rw [show Q.M - 1 + 1 = Q.M by omega, hdc] at hstep; omega
    rw [← decode_encRow (L := L) hr1, hlast, lem7Succ_enc_mid hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2
      (by omega) (by omega) (by omega) le_rfl] at hS
    have hnone : I.succ ((r - 1) / (L * L) + 1) I.M = none := by
      cases hi : I.succ ((r - 1) / (L * L) + 1) I.M with
      | none => rfl | some v => have := (succBar_eq_some_bounds hi).2.2.2.1; omega
    simp [hnone] at hS
  | interception r c =>
    rcases isGridSolution_interception_iff.mp hs with ⟨hr1, hrN, hc1, hcM, r', hS1, hS2⟩
    rw [hHN] at hrN; rw [hHM] at hcM; rw [hHsucc] at hS1 hS2
    have hrt := decodeSolBits_fields (N := L * L * L) (M := I.M * Q.M)
      (b₀ := false) (b₁ := true) (b₂ := false) hrN (Nat.zero_le _) (by omega : c ≤ I.M * Q.M)
    rw [encodeGridSolution_interception, hHN, hHM]; unfold baseBack; dsimp only
    rw [hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2.1, hrt.2.2.2.2.2, hS1, Option.getD_some]
    simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    by_cases hk'1 : c % Q.M + 1 = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [decide_eq_true_eq]; exact hk'1))]
      exact baseBack_interception_k1 hI hQM hL1 hINL hQA hr1 hrN hcM hk'1 hS1 hS2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [decide_eq_true_eq]; exact hk'1))]
      exact baseBack_interception_gt1 hQM hL1 hQN hQB hr1 hrN hcM hk'1 hS1 hS2
  | genesis _ _ => cases hHb.symm.trans (isGridSolution_genesis_iff.mp hs).2.1
  | emptyHole _ => cases hHb.symm.trans (isGridSolution_emptyHole_iff.mp hs).2.1

/-! ### Collision extraction on the Lemma 7 product grid -/

private theorem lem7Succ_collision_imp {I : GridInstance} {Q : ExtGridInstance} {L r₁ r₂ c r' : ℕ}
    (hQr : Q.r = false) (hQc : Q.c = true) (hL : 1 ≤ L) (hQN : Q.N = L * L) (hQM : 1 ≤ Q.M)
    (hr1a : 1 ≤ r₁) (hr1b : r₁ ≤ L * L * L) (hr2a : 1 ≤ r₂) (hr2b : r₂ ≤ L * L * L)
    (hc1 : 1 ≤ c) (hcM : c + 1 ≤ I.M * Q.M) (hne : r₁ ≠ r₂)
    (hS1 : lem7Succ I Q.toGrid L r₁ c = some r') (hS2 : lem7Succ I Q.toGrid L r₂ c = some r') :
    IsExtGridSolution Q (.collision ((r₁ - 1) % (L * L) + 1) ((r₂ - 1) % (L * L) + 1)
      ((c - 1) % Q.M + 1)) := by
  have hrb1 := decode_row_bounds hL hr1a hr1b; have hrb2 := decode_row_bounds hL hr2a hr2b
  have hcb := decode_col_bounds (M := I.M) (M' := Q.M) hQM hc1 (by omega)
  set α₁ := (r₁ - 1) % (L * L) + 1; set x₁ := (r₁ - 1) / (L * L) + 1
  set α₂ := (r₂ - 1) % (L * L) + 1; set x₂ := (r₂ - 1) / (L * L) + 1
  set k := (c - 1) % Q.M + 1; set y := (c - 1) / Q.M + 1
  have hr1_eq : r₁ = encRow L α₁ x₁ := (decode_encRow hr1a).symm
  have hr2_eq : r₂ = encRow L α₂ x₂ := (decode_encRow hr2a).symm
  have hc_eq : c = encCol Q.M k y := (decode_encCol hc1).symm
  by_cases hk : k = Q.M
  · exfalso
    have hyM : y + 1 ≤ I.M := by
      have hstep : c + 1 = encCol Q.M 1 (y + 1) := by rw [hc_eq, hk]; exact encCol_succ_eq hcb.2.2.1
      have hcb1 := decode_col_bounds (M := I.M) (M' := Q.M) hQM (by omega : 1 ≤ c + 1) hcM
      have hdc := encCol_decode (M' := Q.M) (k := 1) (y := y + 1) le_rfl hQM (by omega)
      rw [← hstep] at hdc; simpa only [hdc.2] using hcb1.2.2.2
    have hpb1 := decode_pairL_bounds hL hrb1.1 hrb1.2.1
    have hpb2 := decode_pairL_bounds hL hrb2.1 hrb2.2.1
    set i₁ := (α₁ - 1) % L + 1; set j₁ := (α₁ - 1) / L + 1
    set i₂ := (α₂ - 1) % L + 1; set j₂ := (α₂ - 1) / L + 1
    have hα1_eq : α₁ = encPairL L i₁ j₁ := (decode_encPairL hrb1.1).symm
    have hα2_eq : α₂ = encPairL L i₂ j₂ := (decode_encPairL hrb2.1).symm
    rw [hr1_eq, hα1_eq, hc_eq, hk, lem7Succ_enc_last hpb1.1 hpb1.2.1 hpb1.2.2.1 hpb1.2.2.2
      hrb1.2.2.1 hrb1.2.2.2 hQM hcb.2.2.1 hyM] at hS1
    rw [hr2_eq, hα2_eq, hc_eq, hk, lem7Succ_enc_last hpb2.1 hpb2.2.1 hpb2.2.2.1 hpb2.2.2.2
      hrb2.2.2.1 hrb2.2.2.2 hQM hcb.2.2.1 hyM] at hS2
    split_ifs at hS1 with hj1; split_ifs at hS2 with hj2
    cases hI1 : I.succ x₁ y with
    | none => simp [hI1] at hS1
    | some z₁ =>
      cases hI2 : I.succ x₂ y with
      | none => simp [hI2] at hS2
      | some z₂ =>
        simp only [hI1, Option.elim_some, Option.some.injEq] at hS1
        simp only [hI2, Option.elim_some, Option.some.injEq] at hS2
        have hp1 := encPairL_bounds hpb1.1 hpb1.2.1 hrb1.2.2.1 hrb1.2.2.2
        have hp2 := encPairL_bounds hpb2.1 hpb2.2.1 hrb2.2.2.1 hrb2.2.2.2
        have hd1 := encRow_decode hp1.1 hp1.2 (succBar_eq_some_bounds hI1).2.2.2.2.1
        have hd2 := encRow_decode hp2.1 hp2.2 (succBar_eq_some_bounds hI2).2.2.2.2.1
        rw [hS1] at hd1; rw [hS2] at hd2
        have hdp1 := encPairL_decode hpb1.1 hpb1.2.1 hrb1.2.2.1
        have hdp2 := encPairL_decode hpb2.1 hpb2.2.1 hrb2.2.2.1
        rw [hd1.1.symm.trans hd2.1] at hdp1
        exact hne (by rw [hr1_eq, hr2_eq, hα1_eq, hα2_eq, hj1, hj2,
          hdp1.1.symm.trans hdp2.1, hdp1.2.symm.trans hdp2.2])
  · have hklt : k < Q.M := by omega
    rw [hr1_eq, hc_eq, lem7Succ_enc_mid hrb1.1 hrb1.2.1 hrb1.2.2.1 hrb1.2.2.2
      hcb.1 hklt hcb.2.2.1 hcb.2.2.2] at hS1
    rw [hr2_eq, hc_eq, lem7Succ_enc_mid hrb2.1 hrb2.2.1 hrb2.2.2.1 hrb2.2.2.2
      hcb.1 hklt hcb.2.2.1 hcb.2.2.2] at hS2
    split_ifs at hS1 with hIs1; split_ifs at hS2 with hIs2
    cases hQ1 : Q.succ α₁ k with
    | none => simp [hQ1] at hS1
    | some β₁ =>
      cases hQ2 : Q.succ α₂ k with
      | none => simp [hQ2] at hS2
      | some β₂ =>
        change Q.toGrid.succ α₁ k = some β₁ at hQ1
        change Q.toGrid.succ α₂ k = some β₂ at hQ2
        simp only [hQ1, Option.elim_some, Option.some.injEq] at hS1
        simp only [hQ2, Option.elim_some, Option.some.injEq] at hS2
        have hβ1 := succBar_eq_some_bounds hQ1; have hβ2 := succBar_eq_some_bounds hQ2
        have hQN' : Q.toGrid.N = L * L := hQN
        have hd1 := encRow_decode hβ1.2.2.2.2.1 (hQN' ▸ hβ1.2.2.2.2.2) hrb1.2.2.1
        have hd2 := encRow_decode hβ2.2.2.2.2.1 (hQN' ▸ hβ2.2.2.2.2.2) hrb2.2.2.1
        rw [hS1] at hd1; rw [hS2] at hd2
        have hα_ne : α₁ ≠ α₂ := fun h => hne (by rw [hr1_eq, hr2_eq, h, hd1.2.symm.trans hd2.2])
        exact isExtGridSolution_collision_iff.mpr ⟨hQr, hQc, hrb1.1, by omega,
          hrb2.1, by omega, hcb.1, by omega, hα_ne, β₁, hQ1, (hd1.1.symm.trans hd2.1) ▸ hQ2⟩

/-! ### Section 6 completeness theorems -/

private def snmBack
    (padInst : SoDInstance × PigeonCircuitInstance → PigeonCircuitInstance)
    (g₆ : PigeonCircuitInstance × List Bool → List Bool)
    (Q : SoDInstance × PigeonCircuitInstance → ExtGridInstance)
    (q : (SoDInstance × PigeonCircuitInstance) × List Bool) : List Bool :=
  let L := pppL q.1
  if q.2.getD 0 false && !q.2.getD 1 false && q.2.getD 2 false then
    let r₁ := decodeSolX1 (L * L * L) q.2; let r₂ := decodeSolX2 (L * L * L) q.2
    let c := decodeSolY (L * L * L) q.2
    true :: padExtBack q.1.2.1 L (g₆ (padInst q.1, encodeSolBits (Q q.1).N (Q q.1).M
      true false true ((r₁ - 1) % (L * L) + 1) ((r₂ - 1) % (L * L) + 1) ((c - 1) % (Q q.1).M + 1)))
  else
    let u := baseBack q.1.1.1 (Q q.1).toGrid L q.2
    if u.headD false then true :: padExtBack q.1.2.1 L (g₆ (padInst q.1, u.tail)) else u

private theorem computableInPolyTime_snmBack
    {padInst : SoDInstance × PigeonCircuitInstance → PigeonCircuitInstance}
    {g₆ : PigeonCircuitInstance × List Bool → List Bool}
    {Q : SoDInstance × PigeonCircuitInstance → ExtGridInstance}
    (hpad : ComputableInPolyTime padInst (encPair encSoD encPigeonCircuit) encPigeonCircuit)
    (hg₆ : ComputableInPolyTime g₆ (encPair encPigeonCircuit encBits) encBits)
    (hQ : ComputableInPolyTime Q (encPair encSoD encPigeonCircuit) encExtGridInstance) :
    ComputableInPolyTime (snmBack padInst g₆ Q)
      (encPair (encPair encSoD encPigeonCircuit) encBits) encBits := by
  let encA := encPair encSoD encPigeonCircuit; let encB := encPair encA encBits
  have hp : ComputableInPolyTime (Prod.fst : _ → SoDInstance × PigeonCircuitInstance) encB encA :=
    fst _ _
  have hw : ComputableInPolyTime (Prod.snd : (SoDInstance × PigeonCircuitInstance) ×
      List Bool → List Bool) encB encBits := snd _ _
  have hIval : ComputableInPolyTime (fun q => q.1.1.1) encB encGridInstance :=
    (computableInPolyTime_gridSubtype_val.comp (fst _ _)).comp hp
  have hJval : ComputableInPolyTime (fun q => q.1.2.1) encB encExtGridInstance :=
    (computableInPolyTime_extGridSubtype_val.comp (snd _ _)).comp hp
  have hQb := hQ.comp hp; have hLb := computableInPolyTime_pppL_comp hp
  have hLL := binary_mul' hLb hLb; have hNhat := binary_mul' hLL hLb
  have hr1 := computableInPolyTime_decodeSolX1 hNhat hw
  have hr2 := computableInPolyTime_decodeSolX2 hNhat hw
  have hc := computableInPolyTime_decodeSolY hNhat hw
  have hcolBits := computableInPolyTime_encodeSolBits
    (encExtGridInstance_N_polyTime hQb) (encExtGridInstance_M_polyTime hQb)
    (const true) (const false) (const true)
    (binary_add' (binary_mod' (binary_sub' hr1 (const 1)) hLL) (const 1))
    (binary_add' (binary_mod' (binary_sub' hr2 (const 1)) hLL) (const 1))
    (binary_add' (binary_mod' (binary_sub' hc (const 1)) (encExtGridInstance_M_polyTime hQb))
      (const 1))
  have hb0 : ComputableInPolyTime (fun q : (SoDInstance × PigeonCircuitInstance) ×
      List Bool => q.2.getD 0 false) encB encBool := by polytime
  have hb1 : ComputableInPolyTime (fun q : (SoDInstance × PigeonCircuitInstance) ×
      List Bool => q.2.getD 1 false) encB encBool := by polytime
  have hb2 : ComputableInPolyTime (fun q : (SoDInstance × PigeonCircuitInstance) ×
      List Bool => q.2.getD 2 false) encB encBool := by polytime
  have htag := polyTime_and (polyTime_and hb0 (bool_not.comp hb1)) hb2
  have hcolBr := polyTime_consBits true (computableInPolyTime_padExtBack hJval hLb
    (hg₆.comp ((hpad.comp hp).prod hcolBits)))
  have hu := computableInPolyTime_baseBack hIval (polyTime_extToGrid hQb) hLb hw
  have hid : ComputableInPolyTime (fun a : (SoDInstance × PigeonCircuitInstance) ×
      List Bool => a) encB encB := by polytime
  have hhead : ComputableInPolyTime (fun a => (baseBack a.1.1.1 (Q a.1).toGrid (pppL a.1)
      a.2).headD false) encB encBool := by polytime
  have htail : ComputableInPolyTime (fun a => (baseBack a.1.1.1 (Q a.1).toGrid (pppL a.1)
      a.2).tail) encB encBits := by polytime
  have hbr := computableInPolyTime_padExtBack (hJval.comp (fst _ _)) (hLb.comp (fst _ _))
    (hg₆.comp (((hpad.comp hp).comp (fst _ _)).prod (snd _ _)))
  have hite := ComputableInPolyTime.ite htag hcolBr
    (ComputableInPolyTime.ite hhead (polyTime_consBits true (hbr.comp (hid.prod htail))) hu)
  convert hite using 1; funext q; unfold snmBack; rfl

/-- **Section 6 (`SoD ⋏ Pigeon-Circuit ≤ SoDNoMerge`)**: `SoD ⋏ Pigeon-Circuit` reduces in
polynomial time to `SoD` without merging. -/
theorem sod_meet_pigeonCircuit_reducible_soDNoMerge :
    SearchReducible (encPair encSoD encPigeonCircuit) encSoDNoMerge
      (searchMeet SoD PigeonCircuit) SoDNoMerge := by
  let encA := encPair encSoD encPigeonCircuit
  obtain ⟨padInst, hpadPoly, hpadParams, hpadBack⟩ := exists_padded_pigeonCircuit
  obtain ⟨φ₆, g₆, hφ₆, hg₆, hφ₆Params, hφ₆Sol⟩ :=
    lemma_6_pigeonCircuit_explicit computableInPolyTime_fSq fSq_gt
  let QInst : SoDInstance × PigeonCircuitInstance → PathPigeonCircuitInstance fSq :=
    fun p => φ₆ (padInst p)
  have hQext : ComputableInPolyTime (fun p => (QInst p).1) encA encExtGridInstance :=
    computableInPolyTime_extGridSubtype_val.comp (hφ₆.comp hpadPoly)
  have hIval : ComputableInPolyTime (fun p : SoDInstance × PigeonCircuitInstance => p.1.1)
      encA encGridInstance := computableInPolyTime_gridSubtype_val.comp (fst _ _)
  have hL : ComputableInPolyTime pppL encA encNat := computableInPolyTime_pppL_comp .id'
  have hNhat := binary_mul' (binary_mul' hL hL) hL
  have hMhat := binary_mul' (encGridInstance_M_polyTime hIval) (encExtGridInstance_M_polyTime hQext)
  have hQN : ∀ p, (QInst p).1.N = pppL p * pppL p := fun p => by
    have h1 := (hφ₆Params (padInst p)).1
    rwa [(hpadParams p).2.2.2, fSq_eq_mul (pppL_ge_two p)] at h1
  have hQA : ∀ p, (QInst p).1.A = pppL p * pppL p := fun p => by
    have h1 := (hφ₆Params (padInst p)).2.2.1
    rwa [(hpadParams p).2.2.2, fSq_eq_mul (pppL_ge_two p)] at h1
  have hQB : ∀ p, (QInst p).1.B = pppL p := fun p => by
    have h1 := (hφ₆Params (padInst p)).2.2.2; rwa [(hpadParams p).2.2.2] at h1
  have hSpoly := computableInPolyTime_lem7Succ (hIval.comp (fst _ _))
    ((polyTime_extToGrid hQext).comp (fst _ _)) (hL.comp (fst _ _))
    ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _))
  obtain ⟨codeS, hcodeS, hevalS⟩ := exists_gridCircuitCode hNhat hMhat hSpoly
    fun p r c r' hS => lem7Succ_bounds (by have := pppL_ge_two p; omega) (pppL_ge_IN p) (hQN p) hS
  let mkH : SoDInstance × PigeonCircuitInstance → ExtGridInstance := fun p =>
    ⟨pppL p * pppL p * pppL p, p.1.1.M * (QInst p).1.M, 1, 0, false, false, true, codeS p, codeS p⟩
  have hIsSNM : ∀ p, (mkH p).IsSoDNoMerge := fun p => by
    have hL2 := pppL_ge_two p; have hIM := p.1.2.1.2.2.1; have hQM := (QInst p).2.1.2.2.1
    refine ⟨⟨Nat.zero_lt_one, ?_, ?_, fun _ => rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl⟩
    · change 1 ≤ pppL p * pppL p * pppL p; nlinarith
    · change 2 ≤ p.1.1.M * (QInst p).1.M; nlinarith
  let f : SoDInstance × PigeonCircuitInstance → SoDNoMergeInstance := fun p => ⟨mkH p, hIsSNM p⟩
  have hf : ComputableInPolyTime f encA encSoDNoMerge :=
    computableInPolyTime_extGridSubtype_mk (encExtGridInstance_mk_polyTime hNhat hMhat (const 1)
      (const 0) (const false) (const false) (const true) hcodeS hcodeS) hIsSNM
  refine SearchReducible.of_isTotalSearch isTotalSearch_SoDNoMerge hf
    (computableInPolyTime_snmBack hpadPoly hg₆ hQext) fun p w hw => ?_
  have hHsucc : ∀ r c, (f p).1.succ r c =
      lem7Succ p.1.1 (QInst p).1.toGrid (pppL p) r c := fun r c => by
    apply Option.ext; intro r'; rw [succBar_eq_some_iff]; constructor
    · rintro ⟨_, hrN, _, hcM, hEv, -⟩
      change r ≤ pppL p * pppL p * pppL p at hrN; change c + 1 ≤ p.1.1.M * (QInst p).1.M at hcM
      change evalRaw (pppL p * pppL p * pppL p) (p.1.1.M * (QInst p).1.M) (codeS p) r c =
        some r' at hEv
      rwa [hevalS p r c hrN (by omega)] at hEv
    · intro hEv; have hdom := lem7Succ_dom_bounds hEv
      have hcM : c + 1 ≤ p.1.1.M * (QInst p).1.M := hdom.2.2.2
      refine ⟨hdom.1, hdom.2.1, hdom.2.2.1, hcM, ?_, fun hr => by cases hr⟩
      change evalRaw (pppL p * pppL p * pppL p) (p.1.1.M * (QInst p).1.M) (codeS p) r c = some r'
      rw [hevalS p r c hdom.2.1 (by omega)]; exact hEv
  obtain ⟨s, rfl, hs⟩ := extGridRel_iff.mp hw
  cases s with
  | base sb =>
    have hsb : IsGridSolution (f p).1.toGrid sb := isExtGridSolution_base_iff.mp hs
    have hnc : ¬ (((encodeGridSolution (f p).1.N (f p).1.M sb).getD 0 false &&
        !(encodeGridSolution (f p).1.N (f p).1.M sb).getD 1 false &&
        (encodeGridSolution (f p).1.N (f p).1.M sb).getD 2 false) = true) := by
      rw [encodeGridSolution_not_collision]; decide
    have hbase := baseBack_correct p.1.2 (QInst p).2.1.2.2.1 (pppL_ge_two p) (pppL_ge_IN p)
      (hQN p) (hQA p) (hQB p) rfl rfl rfl rfl hHsucc hsb
    unfold snmBack; dsimp only
    rw [encodeExtGridSolution_base, ite_eq_right_of_eq_false _ _ (eq_false hnc)]
    generalize hu : baseBack p.1.1 (QInst p).1.toGrid (pppL p)
        (encodeGridSolution (f p).1.N (f p).1.M sb) = u at hbase ⊢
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
        obtain ⟨s0, hs0eq, hs0⟩ := gridRel_iff.mp (searchMeet_true_cons.mp hbase)
        have hQsol : PathPigeonCircuit fSq (QInst p) rest := extGridRel_iff.mpr ⟨.base s0,
          by rw [encodeExtGridSolution_base]; exact hs0eq, isExtGridSolution_base_iff.mpr hs0⟩
        exact searchMeet_true_cons.mpr (hpadBack p _ (hφ₆Sol (padInst p) rest hQsol))
  | collision r₁ r₂ c =>
    rcases isExtGridSolution_collision_iff.mp hs with
      ⟨_, _, hr1a, hr1b, hr2a, hr2b, hc1, hcM, hne, r', hS1, hS2⟩
    change r₁ ≤ pppL p * pppL p * pppL p at hr1b; change r₂ ≤ pppL p * pppL p * pppL p at hr2b
    change c + 1 ≤ p.1.1.M * (QInst p).1.M at hcM; rw [hHsucc] at hS1 hS2
    have hcLe : c ≤ p.1.1.M * (QInst p).1.M := by omega
    have hrt := decodeSolBits_fields (N := pppL p * pppL p * pppL p) (M := p.1.1.M * (QInst p).1.M)
      (b₀ := true) (b₁ := false) (b₂ := true) hr1b hr2b hcLe
    unfold snmBack; dsimp only; rw [encodeExtGridSolution_collision]
    dsimp only [f, mkH] at hrt ⊢
    rw [hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2.1, hrt.2.2.2.2.1, hrt.2.2.2.2.2]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    have hQcol := lem7Succ_collision_imp (QInst p).2.2.1 (QInst p).2.2.2.1
      (by have := pppL_ge_two p; omega) (hQN p) (by have := (QInst p).2.1.2.2.1; omega)
      hr1a hr1b hr2a hr2b hc1 hcM hne hS1 hS2
    have hQsol : PathPigeonCircuit fSq (QInst p)
        (encodeSolBits (QInst p).1.N (QInst p).1.M true false true
          ((r₁ - 1) % (pppL p * pppL p) + 1) ((r₂ - 1) % (pppL p * pppL p) + 1)
          ((c - 1) % (QInst p).1.M + 1)) :=
      extGridRel_iff.mpr ⟨_, encodeExtGridSolution_collision _ _ _ _ _, hQcol⟩
    exact searchMeet_true_cons.mpr (hpadBack p _ (hφ₆Sol (padInst p) _ hQsol))

/-- **Section 6 (`SoDNoMerge` is `PLS ∩ PPP`-complete)**: `SoD` without merging lies in
`PLS ∩ PPP` and every problem in `PLS ∩ PPP` search-reduces to it in polynomial time. -/
theorem SoDNoMerge_searchComplete_PLS_inter_PPP :
    SearchComplete (fun {_} enc => PLS enc ∩ PPP enc) encSoDNoMerge SoDNoMerge := by
  refine ⟨⟨SoDNoMerge_mem_PLS, SoDNoMerge_mem_PPP⟩, fun _ enc R ⟨hPLS, hPPP⟩ => ?_⟩
  exact (searchReducible_searchMeet (SoD_searchComplete.2 enc R hPLS)
    (PigeonCircuit_searchComplete.2 enc R hPPP) isTotalSearch_SoD).trans
    sod_meet_pigeonCircuit_reducible_soDNoMerge

end Papers.lipics_ccc_2022_33
