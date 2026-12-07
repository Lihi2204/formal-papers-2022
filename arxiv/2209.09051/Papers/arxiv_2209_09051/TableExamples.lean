module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, Qin Huang, "Derivative
   Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding", arXiv:2209.09051
   (v1), https://arxiv.org/abs/2209.09051. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09051.CodeExamples
public import Papers.arxiv_2209_09051.DerivCertBridge
public import Papers.arxiv_2209_09051.MinimalDescendants

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Table 1 Extended BCH Codes and Their Derivative Descendants

Faithful formalization of all three rows of Table 1 (`tb: eBCH codes`, Section 5.3) of
`arXiv:2209.09051v2` (*"Derivative Descendants and Ascendants of Binary Cyclic Codes, and
Derivative Decoding"*, Bin Zhang and Qin Huang), strictly inside
`namespace Papers.«arxiv-2209.09051»`:

1. `(128, 36)` eBCH (`d_{C, BCH} = 32`, `k_D = 22`, `d_{D, BCH} = 48`, `k_{D_1} = 14`).
2. `(256, 37)` eBCH (`d_{C, BCH} = 92`, `k_D = 25`, `d_{D, BCH} = 96`, `k_{D_1} = 16`).
3. `(256, 79)` eBCH (`d_{C, BCH} = 56`, `k_D = 45`, `d_{D, BCH} = 64`, `k_{D_1} = 31`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2209_09051

open InformationTheory.Coding

/-! ### 1. Explicit-length certificate wrappers -/

section TableCertWrappers

private lemma exponentSet_list_of_poly2_cert_n {P : (ZMod 2)[X]} {m : ℕ} (n : ℕ)
    (hn : n = 2 ^ m - 1) [NeZero n] {pTail : List ℕ} (hP : P = polyOfExps (m :: pTail))
    (hp : sortedDesc (m :: pTail) = true) (hm : 2 ≤ m) [hirr : Fact (Irreducible P)]
    {α : AdjoinRoot P} (hα_eq : α = AdjoinRoot.root P) (hα : IsPrimitiveRoot α n)
    (sq : List (List ℕ)) (hsq_len : sq.length = m) (hsq : isSqChain m pTail [1] sq = true)
    {gHead : ℕ} {gTail : List ℕ} (hg : sortedDesc (gHead :: gTail) = true)
    (hdvd_Xn : modPStep gHead gTail (2 ^ m) [n, 0] = []) (L_in L_out : List ℕ)
    (hpart : isCosetPart m L_in L_out = true)
    (hcard_in : (L_in.map (cosetSizeNat n m)).sum = n - gHead)
    (certs : List (ℕ × List ℕ)) (hcerts_map : certs.map Prod.fst = L_out)
    (hcerts : certs.all (fun c ↦
      let xr := powFromSqP m pTail sq (if c.1 = 0 then 0 else n - c.1)
      match c.2 with
      | [] => false
      | mh :: mt => sortedDesc c.2 && (c.2.all (· ≤ m)) &&
          (modPStep mh mt (gHead + 1) (gHead :: gTail) == []) &&
          (evalModPAux m pTail xr c.2 0 (m + 1) == [])) = true) :
    polyOfExps (gHead :: gTail) ∣ Polynomial.X ^ n - 1 ∧
      exponentSet n α (polyOfExps (gHead :: gTail)) = cosetClosure n 2 (listSet n L_in) := by
  subst hn; subst hα_eq
  exact exponentSet_list_of_poly2_cert hP hp hm hα sq hsq_len hsq hg hdvd_Xn L_in L_out hpart
    hcard_in certs hcerts_map hcerts

private lemma finrank_minimalDerivativeDescendant_of_cert_n {P : (ZMod 2)[X]} {m : ℕ} (n : ℕ)
    (hn : n = 2 ^ m - 1) [NeZero n] (hm : 1 ≤ m) {pTail : List ℕ}
    (hP : P = polyOfExps (m :: pTail)) (hp : sortedDesc (m :: pTail) = true)
    [hirr : Fact (Irreducible P)] [hft : Fintype (AdjoinRoot P)]
    (hcard : Fintype.card (AdjoinRoot P) = n + 1)
    {α : AdjoinRoot P} (hα_eq : α = AdjoinRoot.root P) (hα : IsPrimitiveRoot α n)
    {gHead : ℕ} {gTail : List ℕ} (hg_s : sortedDesc (gHead :: gTail) = true)
    (hodd : (gHead :: gTail).length % 2 = 1) (h0 : 0 ∈ gHead :: gTail)
    (hdvd : polyOfExps (gHead :: gTail) ∣ Polynomial.X ^ n - 1)
    {k r : ℕ} (hk : gHead + k = n) (addOneTab dRowsList : List ℕ)
    (htab : checkAddConstTab m (maskOfExps (m :: pTail)) 1 addOneTab = true)
    (hdRows : dRowsList = (List.range k).map fun i ↦
      derivMask (shiftCodewordMask (maskOfExps (gHead :: gTail)) i) addOneTab)
    (rangeMasks rangePivs : Fin r → ℕ)
    (hrpiv_lt : ∀ j, rangePivs j < 2 ^ m) (hrpiv_inj : Function.Injective rangePivs)
    (hrcert : (let pm := maskOfFin rangePivs
      (List.finRange r).all
        (fun j ↦ (xorFoldList (rangeMasks j) dRowsList &&& pm) == (1 <<< rangePivs j))) = true)
    (kerMasks kerPivs : Fin (k - r) → ℕ)
    (hkpiv_lt : ∀ t, kerPivs t < k) (hkpiv_inj : Function.Injective kerPivs)
    (hkcert : (let pm := maskOfFin kerPivs
      (List.finRange (k - r)).all (fun t ↦
        ((kerMasks t &&& pm) == (1 <<< kerPivs t)) &&
          (xorFoldList (kerMasks t) dRowsList == 0))) = true) :
    Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα
      (extendedCode α (exponentSet n α (polyOfExps (gHead :: gTail)))) 1) = r := by
  subst hn; subst hα_eq
  exact finrank_minimalDerivativeDescendant_of_cert hm hP hp hcard hα hg_s hodd h0 hdvd hk
    addOneTab dRowsList htab hdRows rangeMasks rangePivs hrpiv_lt hrpiv_inj hrcert
    kerMasks kerPivs hkpiv_lt hkpiv_inj hkcert

end TableCertWrappers

/-! ### 2. Table 1 Row 1: `(128, 36)` eBCH code and descendants -/

section Table128_36

/-- Narrow-sense generator polynomial of the `(128, 36)` eBCH code (`d_{C, BCH} = 32`) in
Table 1 (`tb: eBCH codes`). -/
noncomputable def g128_36 : (ZMod 2)[X] :=
  polyOfExps [91, 90, 88, 86, 84, 81, 80, 74, 73, 71, 70, 68, 66, 65, 63, 61, 60, 59, 58, 57, 56,
    55, 54, 52, 51, 49, 48, 47, 46, 43, 38, 36, 34, 33, 32, 30, 26, 25, 24, 20, 19, 16, 15, 14, 13,
    10, 9, 8, 3, 2, 0]

theorem g128_36_def :
    g128_36 = polyOfExps [91, 90, 88, 86, 84, 81, 80, 74, 73, 71, 70, 68, 66, 65, 63, 61, 60, 59,
      58, 57, 56, 55, 54, 52, 51, 49, 48, 47, 46, 43, 38, 36, 34, 33, 32, 30, 26, 25, 24, 20, 19,
      16, 15, 14, 13, 10, 9, 8, 3, 2, 0] := (rfl)

private def t128_36_gTail : List ℕ :=
  [90, 88, 86, 84, 81, 80, 74, 73, 71, 70, 68, 66, 65, 63, 61, 60, 59, 58, 57, 56, 55, 54, 52,
   51, 49, 48, 47, 46, 43, 38, 36, 34, 33, 32, 30, 26, 25, 24, 20, 19, 16, 15, 14, 13, 10, 9, 8,
   3, 2, 0]

private lemma t128_36_gTail_eq :
    91 :: t128_36_gTail =
      [91, 90, 88, 86, 84, 81, 80, 74, 73, 71, 70, 68, 66, 65, 63, 61, 60, 59, 58, 57, 56, 55, 54,
       52, 51, 49, 48, 47, 46, 43, 38, 36, 34, 33, 32, 30, 26, 25, 24, 20, 19, 16, 15, 14, 13, 10,
       9, 8, 3, 2, 0] := (rfl)

private def t128_36_Lin : List ℕ := [0, 1, 3, 5, 9, 21]
private def t128_36_Lout : List ℕ := [7, 11, 13, 15, 19, 23, 27, 29, 31, 43, 47, 55, 63]
private def t128_36_Ldd : List ℕ := [0, 1, 5, 9]
private def t128_36_Ldd_out : List ℕ :=
  [3, 7, 11, 13, 15, 19, 21, 23, 27, 29, 31, 43, 47, 55, 63]

private def t128_36_ddWits : List (ℕ × ℕ × ℕ) := [(0, 1, 0), (1, 3, 1), (5, 21, 5), (9, 21, 17)]

private def t128_36_certs : List (ℕ × List ℕ) :=
  [(7, [7, 5, 4, 3, 2, 1, 0]), (11, [7, 4, 0]), (13, [7, 5, 2, 1, 0]),
   (15, [7, 6, 5, 4, 3, 2, 0]), (19, [7, 6, 5, 4, 2, 1, 0]), (23, [7, 6, 5, 2, 0]),
   (27, [7, 6, 5, 3, 2, 1, 0]), (29, [7, 3, 0]), (31, [7, 5, 3, 1, 0]),
   (43, [7, 6, 3, 1, 0]), (47, [7, 3, 2, 1, 0]), (55, [7, 5, 4, 3, 0]), (63, [7, 1, 0])]

private def t128_36_rM : List ℕ :=
  [4205651, 541073571, 8428, 8564, 4196794, 4202583, 536873314, 117, 536881388, 541073665,
   2435, 536882307, 536874312, 536871255]

private def t128_36_rP : List ℕ := [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16]

private def t128_36_kM : List ℕ :=
  [11945377793, 6878675074, 20906524676, 49561993224, 37616631952, 1241530528, 52646920256,
   6710886656, 19497222656, 26843546624, 12215928832, 22682816512, 1476403200, 13390348288,
   11811225600, 1409417216, 12182618112, 7585923072, 1242562560, 4970250240, 3128950784,
   6257901568]

private def t128_36_kP : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24]

private lemma t128_36_Lpart : isCosetPart 7 t128_36_Lin t128_36_Lout = true := by decide
private lemma t128_36_dd_Lpart : isCosetPart 7 t128_36_Ldd t128_36_Ldd_out = true := by decide

/-- Table 1 Row 1 (`tb: eBCH codes`): the `(128, 36)` eBCH code over `GF(128)` has BCH distance
bound `32`, cyclic DD parameters `(128, 22)` with BCH distance bound `48`, and minimal DD
parameters `(128, 14)` with minimum Hamming distance at least `48` for every `β ≠ 0`. -/
theorem table1_ebch128_36 {β : GF128} (hβ : β ≠ 0) :
    let C := extendedCode α128 (exponentSet 127 α128 g128_36)
    let D := cyclicDerivativeDescendant card_gf128 isPrimitiveRoot_α128 C β
    let Dβ := minimalDerivativeDescendant card_gf128 isPrimitiveRoot_α128 C β
    exponentSet 127 α128 g128_36 = bchExponentSet 127 32 ∧
    Module.finrank (ZMod 2) C = 36 ∧
    32 ≤ Set.hammingMinDist (C : Set (Option (Fin 127) → ZMod 2)) ∧
    Module.finrank (ZMod 2) D = 22 ∧
    48 ≤ Set.hammingMinDist (D : Set (Option (Fin 127) → ZMod 2)) ∧
    Module.finrank (ZMod 2) Dβ = 14 ∧
    48 ≤ Set.hammingMinDist (Dβ : Set (Option (Fin 127) → ZMod 2)) := by
  dsimp only
  have : NeZero (2 ^ 7 - 1) := ⟨by decide⟩
  have hpoly : polyOfExps (91 :: t128_36_gTail) ∣ Polynomial.X ^ 127 - 1 ∧
      exponentSet 127 α128 g128_36 = cosetClosure 127 2 (listSet 127 t128_36_Lin) := by
    have h := exponentSet_list_of_poly2_cert_n (m := 7) 127 rfl primPoly7_eq rfl (by omega) α128_def
      isPrimitiveRoot_α128 sq128 rfl (by decide)
      (gHead := 91) (gTail := t128_36_gTail) (by decide) (by decide +kernel)
      t128_36_Lin t128_36_Lout t128_36_Lpart (by decide) t128_36_certs rfl (by decide +kernel)
    simpa only [g128_36_def, t128_36_gTail_eq] using h
  have hdvd : polyOfExps (91 :: t128_36_gTail) ∣ Polynomial.X ^ 127 - 1 := hpoly.1
  have hexp : exponentSet 127 α128 g128_36 =
      cosetClosure 127 2 (listSet 127 t128_36_Lin) := hpoly.2
  have hbch : bchExponentSet 127 32 = cosetClosure 127 2 (listSet 127 t128_36_Lin) :=
    bchExponentSet_list_of_cert (m := 7) (by omega) (by omega) t128_36_Lin t128_36_Lout
      t128_36_Lpart (by decide) (by decide)
  have hclC : ∀ s ∈ cosetClosure 127 2 (listSet 127 t128_36_Lin),
      (2 : ZMod 127) * s ∈ cosetClosure 127 2 (listSet 127 t128_36_Lin) :=
    fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have hclD : ∀ s ∈ cosetClosure 127 2 (listSet 127 t128_36_Ldd),
      (2 : ZMod 127) * s ∈ cosetClosure 127 2 (listSet 127 t128_36_Ldd) :=
    fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have hdd := cyclicDescendant_list_of_cert (m := 7) (by omega) t128_36_Lin
    t128_36_Ldd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t128_36_ddWits rfl (by decide)
  have hdd1 : cyclicDescendantExponentSet 7 (cosetClosure 127 2 (listSet 127 t128_36_Lin)) =
      cosetClosure 127 2 (listSet 127 t128_36_Ldd) := hdd.1
  have hcardD : #(cosetClosure 127 2 (listSet 127 t128_36_Ldd)) =
      (List.map (cosetSizeNat (2 ^ 7 - 1) 7) t128_36_Ldd).sum := by
    have hc := hdd.2.2; rwa [hdd.1] at hc
  have hdd_eq : cyclicDerivativeDescendant card_gf128 isPrimitiveRoot_α128
        (extendedCode α128 (exponentSet 127 α128 g128_36)) β =
      extendedCode α128 (cosetClosure 127 2 (listSet 127 t128_36_Ldd)) := by
    rw [cyclicDerivativeDescendant_eq_extendedCode (m := 7) card_gf128 isPrimitiveRoot_α128
        (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α128 _) hβ,
      hexp, extendedCodeExponentSet_extendedCode isPrimitiveRoot_α128 hclC, hdd1]
  have havoidC : ∀ j ∈ Finset.range 30,
      -((1 + j : ℕ) : ZMod 127) ∉ cosetClosure 127 2 (listSet 127 t128_36_Lin) :=
    consec_zeros_list_of_cert (m := 7) (δ := 31) (by omega) (by omega) t128_36_Lin
      t128_36_Lout t128_36_Lpart (by decide)
  have havoidD : ∀ j ∈ Finset.range 46,
      -((1 + j : ℕ) : ZMod 127) ∉ cosetClosure 127 2 (listSet 127 t128_36_Ldd) :=
    consec_zeros_list_of_cert (m := 7) (δ := 47) (by omega) (by omega) t128_36_Ldd
      t128_36_Ldd_out t128_36_dd_Lpart (by decide)
  have hdimD1_one : Module.finrank (ZMod 2)
      (minimalDerivativeDescendant card_gf128 isPrimitiveRoot_α128
        (extendedCode α128 (exponentSet 127 α128 g128_36)) 1) = 14 := by
    let tab := buildAddConstTab 7 (maskOfExps [7, 1, 0]) 1
    let dRows := (List.range 36).map fun i ↦
      derivMask (shiftCodewordMask (maskOfExps (91 :: t128_36_gTail)) i) tab
    have htab : checkAddConstTab 7 (maskOfExps [7, 1, 0]) 1 tab = true := by decide +kernel
    have hrc : (let pm := maskOfFin (fun j : Fin 14 ↦ t128_36_rP[j.1]!)
        (List.finRange 14).all (fun j ↦
          (xorFoldList t128_36_rM[j.1]! dRows &&& pm) == (1 <<< t128_36_rP[j.1]!))) = true := by
      decide +kernel
    have hkc : (let pm := maskOfFin (fun t : Fin 22 ↦ t128_36_kP[t.1]!)
        (List.finRange 22).all (fun t ↦
          ((t128_36_kM[t.1]! &&& pm) == (1 <<< t128_36_kP[t.1]!)) &&
            (xorFoldList t128_36_kM[t.1]! dRows == 0))) = true := by
      decide +kernel
    rw [g128_36_def, ← t128_36_gTail_eq]
    exact finrank_minimalDerivativeDescendant_of_cert_n (m := 7) 127 rfl (by omega) primPoly7_eq
      rfl card_gf128 α128_def isPrimitiveRoot_α128 (gHead := 91) (gTail := t128_36_gTail)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hdvd (k := 36) (r := 14) rfl
      tab dRows htab rfl (fun j ↦ t128_36_rM[j.1]!) (fun j ↦ t128_36_rP[j.1]!)
      (by decide +kernel) (by decide +kernel) hrc
      (fun t ↦ t128_36_kM[t.1]!) (fun t ↦ t128_36_kP[t.1]!)
      (by decide +kernel) (by decide +kernel) hkc
  have hdimD1 : Module.finrank (ZMod 2)
      (minimalDerivativeDescendant card_gf128 isPrimitiveRoot_α128
        (extendedCode α128 (exponentSet 127 α128 g128_36)) β) = 14 := by
    rw [finrank_minimalDerivativeDescendant_eq card_gf128 isPrimitiveRoot_α128
      (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α128 _) hβ one_ne_zero]
    exact hdimD1_one
  have hDβ_ne : minimalDerivativeDescendant card_gf128 isPrimitiveRoot_α128
      (extendedCode α128 (exponentSet 127 α128 g128_36)) β ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdimD1; omega
  refine ⟨hexp.trans hbch.symm, ?_, ?_, ?_, ?_, hdimD1, ?_⟩
  · have hcs : #(cosetClosure 127 2 (listSet 127 t128_36_Lin)) =
        (List.map (cosetSizeNat (2 ^ 7 - 1) 7) t128_36_Lin).sum :=
      (cosetPart_spec (m := 7) (by omega) t128_36_Lpart).2.2.2.2.2.2.1
    rw [hexp, finrank_extendedCode isPrimitiveRoot_α128 hclC, hcs]; decide
  · rw [hexp]
    exact add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α128 hclC
      ⟨0, subset_cosetClosure _ 2 _ (by simp [listSet_def, t128_36_Lin])⟩ (by omega)
      (by decide) havoidC
  · rw [hdd_eq, finrank_extendedCode isPrimitiveRoot_α128 hclD, hcardD]; decide
  · rw [hdd_eq]
    exact add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α128 hclD
      ⟨0, subset_cosetClosure _ 2 _ (by simp [listSet_def, t128_36_Ldd])⟩ (by omega)
      (by decide) havoidD
  · exact add_one_le_hammingMinDist_minimalDerivativeDescendant_of_bch_of_odd card_gf128
      isPrimitiveRoot_α128 (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α128 _)
      hβ hDβ_ne hclD hdd_eq (by omega) (by decide) havoidD

end Table128_36

private def tab256_1 : List ℕ :=
  [1, 0, 26, 51, 224, 101, 139, 192, 113, 201, 121, 22, 246, 128, 100, 225, 34, 146, 69, 241, 93,
   43, 11, 236, 197, 255, 2, 199, 105, 194, 182, 67, 46, 36, 16, 137, 33, 226, 180, 185, 107, 85,
   158, 21, 122, 216, 32, 138, 102, 254, 198, 3, 239, 142, 148, 209, 64, 132, 84, 108, 83, 133,
   187, 91, 56, 71, 163, 31, 217, 18, 131, 65, 110, 196, 237, 104, 200, 114, 229, 213, 175, 169,
   161, 60, 58, 41, 171, 243, 168, 176, 204, 63, 210, 20, 159, 203, 177, 252, 191, 140, 14, 5, 48,
   222, 75, 28, 249, 40, 59, 162, 72, 127, 247, 8, 77, 167, 244, 215, 123, 165, 154, 10, 44, 118,
   184, 181, 195, 111, 13, 141, 240, 70, 57, 61, 251, 178, 145, 35, 47, 6, 99, 129, 53, 219, 151,
   136, 17, 218, 54, 207, 189, 144, 179, 227, 120, 202, 160, 170, 42, 94, 156, 82, 109, 66, 183,
   119, 228, 115, 88, 81, 157, 86, 212, 230, 233, 80, 89, 96, 135, 152, 38, 125, 30, 164, 124, 39,
   250, 62, 205, 150, 220, 98, 7, 248, 29, 126, 73, 24, 50, 27, 76, 9, 155, 95, 90, 188, 208, 149,
   206, 55, 92, 242, 172, 79, 234, 117, 45, 68, 147, 143, 190, 253, 103, 238, 4, 15, 37, 153, 166,
   78, 173, 232, 231, 174, 214, 245, 23, 74, 223, 52, 130, 19, 211, 87, 116, 235, 12, 112, 193,
   106, 186, 134, 97, 221, 49, 25]

private lemma tab256_1_ok :
    checkAddConstTab 8 (maskOfExps [8, 4, 3, 2, 0]) 1 tab256_1 = true := by
  decide +kernel

/-! ### 3. Table 1 Row 2: `(256, 37)` eBCH code and descendants -/

section Table256_37

/-- Narrow-sense generator polynomial of the `(256, 37)` eBCH code (`d_{C, BCH} = 92`) in
Table 1 (`tb: eBCH codes`). -/
noncomputable def g256_37 : (ZMod 2)[X] :=
  polyOfExps [218, 216, 213, 211, 210, 209, 208, 205, 204, 202, 201, 196, 194, 192, 191, 189, 185,
    184, 182, 181, 180, 173, 172, 171, 170, 165, 164, 159, 158, 157, 156, 155, 154, 153, 152, 149,
    146, 145, 144, 142, 140, 137, 135, 134, 130, 129, 128, 127, 126, 125, 123, 121, 120, 116, 112,
    107, 106, 105, 103, 102, 101, 99, 98, 97, 96, 92, 91, 87, 86, 85, 84, 83, 79, 78, 76, 73, 72,
    71, 67, 66, 64, 61, 60, 59, 56, 55, 54, 53, 52, 50, 47, 43, 42, 41, 39, 38, 35, 34, 33, 31, 30,
    29, 28, 27, 26, 19, 18, 14, 11, 1, 0]

theorem g256_37_def :
    g256_37 = polyOfExps [218, 216, 213, 211, 210, 209, 208, 205, 204, 202, 201, 196, 194, 192,
      191, 189, 185, 184, 182, 181, 180, 173, 172, 171, 170, 165, 164, 159, 158, 157, 156, 155,
      154, 153, 152, 149, 146, 145, 144, 142, 140, 137, 135, 134, 130, 129, 128, 127, 126, 125,
      123, 121, 120, 116, 112, 107, 106, 105, 103, 102, 101, 99, 98, 97, 96, 92, 91, 87, 86, 85,
      84, 83, 79, 78, 76, 73, 72, 71, 67, 66, 64, 61, 60, 59, 56, 55, 54, 53, 52, 50, 47, 43, 42,
      41, 39, 38, 35, 34, 33, 31, 30, 29, 28, 27, 26, 19, 18, 14, 11, 1, 0] := (rfl)

private def t256_37_gTail : List ℕ :=
  [216, 213, 211, 210, 209, 208, 205, 204, 202, 201, 196, 194, 192, 191, 189, 185, 184, 182, 181,
   180, 173, 172, 171, 170, 165, 164, 159, 158, 157, 156, 155, 154, 153, 152, 149, 146, 145, 144,
   142, 140, 137, 135, 134, 130, 129, 128, 127, 126, 125, 123, 121, 120, 116, 112, 107, 106, 105,
   103, 102, 101, 99, 98, 97, 96, 92, 91, 87, 86, 85, 84, 83, 79, 78, 76, 73, 72, 71, 67, 66, 64,
   61, 60, 59, 56, 55, 54, 53, 52, 50, 47, 43, 42, 41, 39, 38, 35, 34, 33, 31, 30, 29, 28, 27, 26,
   19, 18, 14, 11, 1, 0]

private lemma t256_37_gTail_eq :
    218 :: t256_37_gTail =
      [218, 216, 213, 211, 210, 209, 208, 205, 204, 202, 201, 196, 194, 192, 191, 189, 185, 184,
       182, 181, 180, 173, 172, 171, 170, 165, 164, 159, 158, 157, 156, 155, 154, 153, 152, 149,
       146, 145, 144, 142, 140, 137, 135, 134, 130, 129, 128, 127, 126, 125, 123, 121, 120, 116,
       112, 107, 106, 105, 103, 102, 101, 99, 98, 97, 96, 92, 91, 87, 86, 85, 84, 83, 79, 78, 76,
       73, 72, 71, 67, 66, 64, 61, 60, 59, 56, 55, 54, 53, 52, 50, 47, 43, 42, 41, 39, 38, 35, 34,
       33, 31, 30, 29, 28, 27, 26, 19, 18, 14, 11, 1, 0] := (rfl)

private def t256_37_Lin : List ℕ := [0, 1, 5, 9, 17, 37]
private def t256_37_Lout : List ℕ :=
  [3, 7, 11, 13, 15, 19, 21, 23, 25, 27, 29, 31, 39, 43, 45, 47, 51, 53, 55, 59, 61, 63, 85,
   87, 91, 95, 111, 119, 127]
private def t256_37_Ldd : List ℕ := [0, 1, 5, 9]
private def t256_37_Ldd_out : List ℕ :=
  [3, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 37, 39, 43, 45, 47, 51, 53, 55, 59, 61,
   63, 85, 87, 91, 95, 111, 119, 127]

private def t256_37_ddWits : List (ℕ × ℕ × ℕ) := [(0, 1, 0), (1, 5, 1), (5, 37, 5), (9, 37, 33)]

private def t256_37_certs : List (ℕ × List ℕ) :=
  [(3, [8, 7, 6, 4, 3, 2, 0]), (7, [8, 5, 3, 2, 0]), (11, [8, 7, 6, 3, 2, 1, 0]),
   (13, [8, 7, 5, 3, 0]), (15, [8, 7, 6, 4, 2, 1, 0]), (19, [8, 6, 3, 2, 0]),
   (21, [8, 7, 5, 1, 0]), (23, [8, 7, 3, 2, 0]), (25, [8, 7, 5, 4, 0]),
   (27, [8, 7, 6, 5, 4, 3, 0]), (29, [8, 6, 5, 1, 0]), (31, [8, 6, 5, 3, 0]),
   (39, [8, 5, 4, 3, 2, 1, 0]), (43, [8, 7, 2, 1, 0]), (45, [8, 5, 4, 3, 0]),
   (47, [8, 5, 3, 1, 0]), (51, [4, 3, 2, 1, 0]), (53, [8, 7, 6, 1, 0]),
   (55, [8, 4, 3, 1, 0]), (59, [8, 6, 5, 2, 0]), (61, [8, 7, 6, 5, 2, 1, 0]),
   (63, [8, 6, 5, 4, 2, 1, 0]), (85, [2, 1, 0]), (87, [8, 7, 3, 1, 0]),
   (91, [8, 6, 4, 3, 2, 1, 0]), (95, [8, 7, 6, 5, 4, 1, 0]), (111, [8, 7, 5, 4, 3, 2, 0]),
   (119, [4, 1, 0]), (127, [8, 4, 3, 2, 0])]

private def t256_37_rM : List ℕ :=
  [7868, 75075, 69802, 82474, 9030, 7232, 85862, 3984, 24450, 338, 90212, 1056, 68910, 88323,
   74817, 85330]

private def t256_37_rP : List ℕ := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18]

private def t256_37_kM : List ℕ :=
  [85316337665, 47009759234, 58588135428, 6579027976, 32212516880, 79926919200, 137074049088,
   3261071488, 13354664192, 132731109888, 89992987648, 58758006784, 43826548736, 8711577600,
   64059621376, 123933327360, 53687156736, 116484341760, 68254433280, 21750611968, 85505081344]

private def t256_37_kP : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23]

private def t256_37_dRows : List ℕ :=
  [0x174f265a54e968b7fda4e570a65c56bdb3a6d79ec1b9afc37f68ca1f3d2bf58c,
   0x450da27453afdc4245a16fde6c26792eb12cb0b89fd6e47dadbe64258407406f,
   0x220d2645245b4de102d8fe30291e67270cc0466088f31520a4ed9aec596728bb,
   0xf19160f11f2985a44705608a6a50a6461345f50c492ab2c2c8d297ed0e7c85b,
   0x3e83d420f161539c4cb08117d483574de705a58a4d05fa69c130bc48a8ac2603,
   0xdc84042512e9f15176820c31f0f35f5008e7430b4c48fb9b9366c4ad920101d3,
   0xca85603ed0affa8070828052427271478865cfc9b405edaa00e34d259e35a207,
   0x6b0a205935003f635ba0ae7bfa18704bb0848e18e4ef346d516e6f97957d6a9f,
   0xb9d96564468a496bacee27c8d6e29fe8595e5f548a3abe6e2191ab268a6c06b,
   0x7295e600a9595ba1aa6fd82315c1deb4a397962fae653421eb3aa29a59540feb,
   0xf9d880153830b15f533293e6c0a5fe72f49bb14b4daf9a09bb37d6e9a20211d3,
   0x31405462b4c28367c81d2a0f153c2ab28966a9060a5e7805f7cc494925a293cf,
   0x3d90e5bde8f4b0deb5a593588662c9e1fd718bc6571bcea7353d19203824205b,
   0xde99e1b9c612b8c49f089560a3382e7e9693cde6e5814d7862d7d99baa340573,
   0x469c61d590bb74fcf69430d15cd124924b7f0d342cb0ae2987c6cff3ad344537,
   0x648807e77dc3cab04c716e8ca038fc0b222b69f8cada4be6d4ebe9614924e77b,
   0x2034882e31383fb0796a99aa8b42712a309a4339e545dbc6603868335930c32b,
   0x5813f3d087a6b9d4b168ec6bf5ff697e3ff01326dc7d9e75bffe3612788e046b,
   0x7236cb95e519c3d9287351e390ef1d38eed8868b6b3412e2e616f273581e06d3,
   0x639c75a3bdecb25b79bd0c15356ce4ba77317e4016c0c7406a2ff94510a3869b,
   0x57884636c473eb5fbd1f57c9f56c74a3d50f86dfebaaf286f0afde613072eb8b,
   0x4f25bc7d096b554fad96a6f33ed3a5f7d38ad7752c27dda2eadfa26030d46dbb,
   0x430b023702a141662150c747b444783f17207d6841afd9d23a2f1364610ba47b,
   0x90348fce51c889544845e68ea230729a0e7c68dac22f334c527d3b28e220c40b,
   0xb0bbd844f9a1e470d2f5a4b9bca7e39f2bfd00a642a9a24c123c2afac7aa242f,
   0x10b83de44172156002d4371c2c95348b01137bca25aaddee18c5a3e0d5962107,
   0x2e8410786229c5692e41a5edbe60784bc18be4986b31d1f7c5244281419461c3,
   0xfdbf189da21cfcf44d782979a20a4d6401f3eb1ca8fb4bb9b14c141f88c53b3,
   0x2d30a9923604ba8a770b8dcbf1682443d21ec231ff65259e80108e809830e723,
   0x777fca0daa0c3b161f0e48264387e38f9292e42394c41378403204a8a00e3733,
   0x5eaafbfa8c342648b79bf7feafcba74bd58dbd475ba7ecef8917d3c9808ca203,
   0x2936580df38c186262290f2df3d13e43a0b0e288f76a011c104caeba91b8205b,
   0x14e7c863d42dd961e76b2ca26168283ebcc9d297be64d1cbab1c1696d119d0db,
   0x131516561e49cddb4038646f392ef91e6ad62f7aa81c3aff972501649897c5e3,
   0x6271998d2d909c9da1b99714effba5167f723c64c72302a30b53f773288415b3,
   0x6b7349aeef24bb4fbafa01939768ea7fef589dd5d50cd8797b2731fae00cf6c3,
   0x98fec9889439571d617d9c217fcb7deb7fd3106a26d192482c399440e21837eb]

private lemma t256_37_Lpart : isCosetPart 8 t256_37_Lin t256_37_Lout = true := by decide
private lemma t256_37_dd_Lpart : isCosetPart 8 t256_37_Ldd t256_37_Ldd_out = true := by decide

private lemma t256_37_poly_cert :
    polyOfExps (218 :: t256_37_gTail) ∣ Polynomial.X ^ 255 - 1 ∧
      exponentSet 255 α256 g256_37 = cosetClosure 255 2 (listSet 255 t256_37_Lin) := by
  have : NeZero (2 ^ 8 - 1) := ⟨by decide⟩
  have h := exponentSet_list_of_poly2_cert_n (m := 8) 255 rfl primPoly8_eq rfl (by omega) α256_def
    isPrimitiveRoot_α256 sq256 rfl (by decide)
    (gHead := 218) (gTail := t256_37_gTail) (by decide +kernel) (by decide +kernel)
    t256_37_Lin t256_37_Lout t256_37_Lpart (by decide) t256_37_certs rfl (by decide +kernel)
  simpa only [g256_37_def, t256_37_gTail_eq] using h

private lemma t256_37_dRows_eq :
    t256_37_dRows = (List.range 37).map fun i ↦
      derivMask (shiftCodewordMask (maskOfExps (218 :: t256_37_gTail)) i) tab256_1 := by
  decide +kernel

private lemma t256_37_rc_ok :
    (let pm := maskOfFin (fun j : Fin 16 ↦ t256_37_rP[j.1]!);
      (List.finRange 16).all (fun j ↦
        (xorFoldList t256_37_rM[j.1]! t256_37_dRows &&& pm) ==
          (1 <<< t256_37_rP[j.1]!))) = true := by
  decide +kernel

private lemma t256_37_kc_ok :
    (let pm := maskOfFin (fun t : Fin 21 ↦ t256_37_kP[t.1]!);
      (List.finRange 21).all (fun t ↦
        ((t256_37_kM[t.1]! &&& pm) == (1 <<< t256_37_kP[t.1]!)) &&
          (xorFoldList t256_37_kM[t.1]! t256_37_dRows == 0))) = true := by
  decide +kernel

private lemma t256_37_dimD1_one :
    Module.finrank (ZMod 2)
      (minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
        (extendedCode α256 (exponentSet 255 α256 g256_37)) 1) = 16 := by
  have : NeZero (2 ^ 8 - 1) := ⟨by decide⟩
  have hs_g : sortedDesc (218 :: t256_37_gTail) = true := by decide +kernel
  have ho_g : (218 :: t256_37_gTail).length % 2 = 1 := by decide +kernel
  have h0_g : 0 ∈ 218 :: t256_37_gTail := by decide +kernel
  have hr_lt : ∀ j : Fin 16, t256_37_rP[j.1]! < 2 ^ 8 := by decide +kernel
  have hr_inj : Function.Injective (fun j : Fin 16 ↦ t256_37_rP[j.1]!) := by decide +kernel
  have hk_lt : ∀ t : Fin 21, t256_37_kP[t.1]! < 37 := by decide +kernel
  have hk_inj : Function.Injective (fun t : Fin 21 ↦ t256_37_kP[t.1]!) := by decide +kernel
  rw [g256_37_def, ← t256_37_gTail_eq]
  exact finrank_minimalDerivativeDescendant_of_cert_n (m := 8) 255 rfl (by omega) primPoly8_eq
    rfl card_gf256 α256_def isPrimitiveRoot_α256 (gHead := 218) (gTail := t256_37_gTail)
    hs_g ho_g h0_g t256_37_poly_cert.1 (k := 37) (r := 16) rfl tab256_1 t256_37_dRows
    tab256_1_ok t256_37_dRows_eq (fun j ↦ t256_37_rM[j.1]!) (fun j ↦ t256_37_rP[j.1]!)
    hr_lt hr_inj t256_37_rc_ok (fun t ↦ t256_37_kM[t.1]!) (fun t ↦ t256_37_kP[t.1]!)
    hk_lt hk_inj t256_37_kc_ok

/-- Table 1 Row 2 (`tb: eBCH codes`): the `(256, 37)` eBCH code over `GF(256)` has BCH distance
bound `92`, cyclic DD parameters `(256, 25)` with BCH distance bound `96`, and minimal DD
parameters `(256, 16)` with minimum Hamming distance at least `96` for every `β ≠ 0`. -/
theorem table1_ebch256_37 {β : GF256} (hβ : β ≠ 0) :
    let C := extendedCode α256 (exponentSet 255 α256 g256_37)
    let D := cyclicDerivativeDescendant card_gf256 isPrimitiveRoot_α256 C β
    let Dβ := minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256 C β
    exponentSet 255 α256 g256_37 = bchExponentSet 255 92 ∧
    Module.finrank (ZMod 2) C = 37 ∧
    92 ≤ Set.hammingMinDist (C : Set (Option (Fin 255) → ZMod 2)) ∧
    Module.finrank (ZMod 2) D = 25 ∧
    96 ≤ Set.hammingMinDist (D : Set (Option (Fin 255) → ZMod 2)) ∧
    Module.finrank (ZMod 2) Dβ = 16 ∧
    96 ≤ Set.hammingMinDist (Dβ : Set (Option (Fin 255) → ZMod 2)) := by
  dsimp only
  have : NeZero (2 ^ 8 - 1) := ⟨by decide⟩
  have hexp : exponentSet 255 α256 g256_37 = cosetClosure 255 2 (listSet 255 t256_37_Lin) :=
    t256_37_poly_cert.2
  have hbch : bchExponentSet 255 92 = cosetClosure 255 2 (listSet 255 t256_37_Lin) :=
    bchExponentSet_list_of_cert (m := 8) (by omega) (by omega) t256_37_Lin t256_37_Lout
      t256_37_Lpart (by decide) (by decide)
  have hclC : ∀ s ∈ cosetClosure 255 2 (listSet 255 t256_37_Lin),
      (2 : ZMod 255) * s ∈ cosetClosure 255 2 (listSet 255 t256_37_Lin) :=
    fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have hclD : ∀ s ∈ cosetClosure 255 2 (listSet 255 t256_37_Ldd),
      (2 : ZMod 255) * s ∈ cosetClosure 255 2 (listSet 255 t256_37_Ldd) :=
    fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have hdd := cyclicDescendant_list_of_cert (m := 8) (by omega) t256_37_Lin t256_37_Ldd
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t256_37_ddWits rfl (by decide)
  have hdd1 : cyclicDescendantExponentSet 8 (cosetClosure 255 2 (listSet 255 t256_37_Lin)) =
      cosetClosure 255 2 (listSet 255 t256_37_Ldd) := hdd.1
  have hcardD : #(cosetClosure 255 2 (listSet 255 t256_37_Ldd)) =
      (List.map (cosetSizeNat (2 ^ 8 - 1) 8) t256_37_Ldd).sum := by
    have hc := hdd.2.2; rwa [hdd.1] at hc
  have hdd_eq : cyclicDerivativeDescendant card_gf256 isPrimitiveRoot_α256
        (extendedCode α256 (exponentSet 255 α256 g256_37)) β =
      extendedCode α256 (cosetClosure 255 2 (listSet 255 t256_37_Ldd)) := by
    rw [cyclicDerivativeDescendant_eq_extendedCode (m := 8) card_gf256 isPrimitiveRoot_α256
        (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α256 _) hβ,
      hexp, extendedCodeExponentSet_extendedCode isPrimitiveRoot_α256 hclC, hdd1]
  have havoidC : ∀ j ∈ Finset.range 90,
      -((1 + j : ℕ) : ZMod 255) ∉ cosetClosure 255 2 (listSet 255 t256_37_Lin) :=
    consec_zeros_list_of_cert (m := 8) (δ := 91) (by omega) (by omega) t256_37_Lin
      t256_37_Lout t256_37_Lpart (by decide)
  have havoidD : ∀ j ∈ Finset.range 94,
      -((1 + j : ℕ) : ZMod 255) ∉ cosetClosure 255 2 (listSet 255 t256_37_Ldd) :=
    consec_zeros_list_of_cert (m := 8) (δ := 95) (by omega) (by omega) t256_37_Ldd
      t256_37_Ldd_out t256_37_dd_Lpart (by decide)
  have hdimD1 : Module.finrank (ZMod 2)
      (minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
        (extendedCode α256 (exponentSet 255 α256 g256_37)) β) = 16 := by
    rw [finrank_minimalDerivativeDescendant_eq card_gf256 isPrimitiveRoot_α256
      (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α256 _) hβ one_ne_zero]
    exact t256_37_dimD1_one
  have hDβ_ne : minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
      (extendedCode α256 (exponentSet 255 α256 g256_37)) β ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdimD1; omega
  refine ⟨hexp.trans hbch.symm, ?_, ?_, ?_, ?_, hdimD1, ?_⟩
  · have hcs : #(cosetClosure 255 2 (listSet 255 t256_37_Lin)) =
        (List.map (cosetSizeNat (2 ^ 8 - 1) 8) t256_37_Lin).sum :=
      (cosetPart_spec (m := 8) (by omega) t256_37_Lpart).2.2.2.2.2.2.1
    rw [hexp, finrank_extendedCode isPrimitiveRoot_α256 hclC, hcs]; decide
  · rw [hexp]
    exact add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α256 hclC
      ⟨0, subset_cosetClosure _ 2 _ (by simp [listSet_def, t256_37_Lin])⟩ (by omega)
      (by decide) havoidC
  · rw [hdd_eq, finrank_extendedCode isPrimitiveRoot_α256 hclD, hcardD]; decide
  · rw [hdd_eq]
    exact add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α256 hclD
      ⟨0, subset_cosetClosure _ 2 _ (by simp [listSet_def, t256_37_Ldd])⟩ (by omega)
      (by decide) havoidD
  · exact add_one_le_hammingMinDist_minimalDerivativeDescendant_of_bch_of_odd card_gf256
      isPrimitiveRoot_α256 (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α256 _)
      hβ hDβ_ne hclD hdd_eq (by omega) (by decide) havoidD

end Table256_37

/-! ### 4. Table 1 Row 3: `(256, 79)` eBCH code and descendants -/

section Table256_79

/-- Narrow-sense generator polynomial of the `(256, 79)` eBCH code (`d_{C, BCH} = 56`) in
Table 1 (`tb: eBCH codes`). -/
noncomputable def g256_79 : (ZMod 2)[X] :=
  polyOfExps [176, 175, 173, 172, 170, 169, 168, 157, 156, 155, 153, 152, 151, 148, 147, 146, 145,
    144, 143, 142, 140, 138, 137, 136, 135, 134, 132, 121, 115, 113, 112, 111, 106, 105, 104, 101,
    97, 92, 91, 90, 88, 87, 86, 85, 83, 82, 78, 77, 76, 75, 74, 71, 70, 67, 63, 57, 56, 54, 52, 51,
    49, 47, 46, 44, 43, 42, 39, 36, 35, 34, 33, 32, 31, 29, 28, 26, 24, 23, 18, 16, 15, 14, 10, 7,
    6, 5, 3, 2, 0]

theorem g256_79_def :
    g256_79 = polyOfExps [176, 175, 173, 172, 170, 169, 168, 157, 156, 155, 153, 152, 151, 148, 147,
      146, 145, 144, 143, 142, 140, 138, 137, 136, 135, 134, 132, 121, 115, 113, 112, 111, 106,
      105, 104, 101, 97, 92, 91, 90, 88, 87, 86, 85, 83, 82, 78, 77, 76, 75, 74, 71, 70, 67, 63,
      57, 56, 54, 52, 51, 49, 47, 46, 44, 43, 42, 39, 36, 35, 34, 33, 32, 31, 29, 28, 26, 24, 23,
      18, 16, 15, 14, 10, 7, 6, 5, 3, 2, 0] := (rfl)

private def t256_79_gTail : List ℕ :=
  [175, 173, 172, 170, 169, 168, 157, 156, 155, 153, 152, 151, 148, 147, 146, 145, 144, 143, 142,
   140, 138, 137, 136, 135, 134, 132, 121, 115, 113, 112, 111, 106, 105, 104, 101, 97, 92, 91, 90,
   88, 87, 86, 85, 83, 82, 78, 77, 76, 75, 74, 71, 70, 67, 63, 57, 56, 54, 52, 51, 49, 47, 46, 44,
   43, 42, 39, 36, 35, 34, 33, 32, 31, 29, 28, 26, 24, 23, 18, 16, 15, 14, 10, 7, 6, 5, 3, 2, 0]

private lemma t256_79_gTail_eq :
    176 :: t256_79_gTail =
      [176, 175, 173, 172, 170, 169, 168, 157, 156, 155, 153, 152, 151, 148, 147, 146, 145, 144,
       143, 142, 140, 138, 137, 136, 135, 134, 132, 121, 115, 113, 112, 111, 106, 105, 104, 101,
       97, 92, 91, 90, 88, 87, 86, 85, 83, 82, 78, 77, 76, 75, 74, 71, 70, 67, 63, 57, 56, 54, 52,
       51, 49, 47, 46, 44, 43, 42, 39, 36, 35, 34, 33, 32, 31, 29, 28, 26, 24, 23, 18, 16, 15, 14,
       10, 7, 6, 5, 3, 2, 0] := (rfl)

private def t256_79_Lin : List ℕ := [0, 1, 3, 5, 9, 11, 17, 19, 21, 25, 37, 85]
private def t256_79_Lout : List ℕ :=
  [7, 13, 15, 23, 27, 29, 31, 39, 43, 45, 47, 51, 53, 55, 59, 61, 63, 87, 91, 95, 111, 119,
   127]
private def t256_79_Ldd : List ℕ := [0, 1, 3, 5, 9, 17, 21]
private def t256_79_Ldd_out : List ℕ :=
  [7, 11, 13, 15, 19, 23, 25, 27, 29, 31, 37, 39, 43, 45, 47, 51, 53, 55, 59, 61, 63, 85, 87,
   91, 95, 111, 119, 127]

private def t256_79_ddWits : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 0), (1, 3, 1), (3, 11, 3), (5, 11, 10), (9, 11, 9), (17, 19, 17), (21, 85, 21)]

private def t256_79_certs : List (ℕ × List ℕ) :=
  [(7, [8, 5, 3, 2, 0]), (13, [8, 7, 5, 3, 0]), (15, [8, 7, 6, 4, 2, 1, 0]),
   (23, [8, 7, 3, 2, 0]), (27, [8, 7, 6, 5, 4, 3, 0]), (29, [8, 6, 5, 1, 0]),
   (31, [8, 6, 5, 3, 0]), (39, [8, 5, 4, 3, 2, 1, 0]), (43, [8, 7, 2, 1, 0]),
   (45, [8, 5, 4, 3, 0]), (47, [8, 5, 3, 1, 0]), (51, [4, 3, 2, 1, 0]),
   (53, [8, 7, 6, 1, 0]), (55, [8, 4, 3, 1, 0]), (59, [8, 6, 5, 2, 0]),
   (61, [8, 7, 6, 5, 2, 1, 0]), (63, [8, 6, 5, 4, 2, 1, 0]), (87, [8, 7, 3, 1, 0]),
   (91, [8, 6, 4, 3, 2, 1, 0]), (95, [8, 7, 6, 5, 4, 1, 0]), (111, [8, 7, 5, 4, 3, 2, 0]),
   (119, [4, 1, 0]), (127, [8, 4, 3, 2, 0])]

private def t256_79_rM : List ℕ :=
  [306262521605242491, 306315298580808104, 18032145314728598, 306244929955651913,
   88098912706621, 306262367385119365, 288230514128379040, 288318354804968937,
   306315143546680293, 18084905382662808, 306262522009242354, 18084785106770556,
   18014415689873963, 70369417797412, 306262384031536066, 70523503976432, 288230530924576089,
   288318354268134135, 18032128276013509, 87978250797939, 18032128287819505,
   306244929951490690, 288300762754171687, 18014415840717426, 88098388414638,
   18032128672398904, 288230513591115401, 288248106450791726, 288300762766413293,
   18102359578949551, 288230513727807150]

private def t256_79_rP : List ℕ :=
  [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27,
   28, 29, 31, 32, 35, 37]

private def t256_79_kM : List ℕ :=
  [65927727696649713090561, 457550409937293706002434, 1955608203698922061828,
   68996587482779175878664, 551440231119921707221008, 141762327490930476580896,
   180853392147740020965440, 35412092139981403848832, 297651691525331566461184,
   565497442737614244282880, 115908603182111612994560, 437672891406665046296576,
   160284913339059769708544, 255721017271089155284992, 90359107191938324905984,
   451291811578366851579904, 411893530534858895458304, 400228667063658927489024,
   8842331519207617069056, 101622752849323088150528, 150578827444586346971136,
   416012089247437839925248, 85189874418183598768128, 535007496764379294072832,
   148895778225014773383168, 12420640672218353762304, 86875121363527133036544,
   27515984916917736439808, 4374112170510781513728, 74403249998190635646976,
   216545788288907855527936, 286452356144742958891008, 140519406086623349178368,
   63932993389380268720128, 5363247885602133114880, 194361957209767355088896,
   245524111111041516044288, 279945770452182116597760, 61422397605068503252992,
   60159157023501216382976, 240173725606305589100544, 108297701218045522870272,
   250898238807961638010880, 16791509644014262419456, 113414043581479957561344,
   84511636778275819225088, 82500838091450048577536, 127733560604077806583808]

private def t256_79_kP : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26,
   27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 51, 52, 53, 54]

private def t256_79_dRows : List ℕ :=
  [0x829a826f0f2681e5804e630157b9e0b201114705398ad993b3fc6c217b788898,
   0xca48022d45b49711205759804ee90cc00d684ee117c0d38b010bf561d20012fb,
   0x4012a0640d329ed42318338c0debb11b1b5a2938ad2ace6c929e2bf6ac3d672f,
   0x1a226504b69ec12260fea4287e332222b87978bcdbcdabbdcd09a8c83e46bb,
   0x525a924e0ea4990d2a2c670067ebffb2ef729f2a9daa9819fb3a9facb0e99deb,
   0x50c0820c49868374aa36472c2674be932be760cf1122332442d7eae921263743,
   0xd0c030280c049e41a202822f1a7ebb2a8ec7a91fbc0f6c4cb04e518982d25fcb,
   0x80902e08221c60ab3d080c4b46e5933c453b04ae50e82dcfbcddf795b7a00f,
   0x924b901e0d268fa002f48cfeea2ef3a6228e2c6ad0c5b08721b96dff4beb9f2b,
   0xd458801a05040c30ace68f773ecb01b9a9d0ba7791d702486e136901d720f027,
   0x9498203c4f8284cc863b0e4f3fabd701697138ff2afe44be9ca5e3e9ae546827,
   0x105a000247a2bc80ba890eb66de9160085baba8e8efe8010dc88ff9b1c68990f,
   0x4c0a901e4582bd8c9d4382428abb15585c6451fdeeb739c2ced3f2376899c023,
   0x560200141304906c4dbf095e81b174ba78442d2b776c28557366a36421190023,
   0xd291003a5414b44c71d911f5dfff0535d799feb25f104183af4ed5537242ec2b,
   0x460a904843b630511dc8339e03913603922ae5a835968bb644dee80944fc2daf,
   0x450bb24853148cf36e88f2331fe576370784039890bf2eba763eba9a99ee6c8b,
   0xc701b25850042c66f58beddaaf506c16194814b5d34d048f1b7e8804a3a1406b,
   0x9a13821c03123d79b1a2d0f15ad15674f8d8ce2fac111310a6fca53e175908af,
   0xd388b05050923d93f9fdbdf4ed5062bab7adae86e7c936ea72fa5d5fdef50c8f,
   0x5b80927c53160cce62a576fffa5217e868cf7e8ad21e61d63cd6adba3ca00107,
   0x988022741b2601914099e3d8c510d251894fd15a7333ff340ee9267a0a54698b,
   0xdb00b214002214df0b4943675d93315b5182253a27368eeb47de46b3ee9461af,
   0x39980300212084382cf1d5a21007e9f8215d53d83dc69d71fb4808c440164e7,
   0xc191204042b40ae60235382d901665bea4b7a2b0d278a4f6366edac13b26432b,
   0x5091827046920688086dff4939182ea664334af2237341be64d3d309dc144367,
   0x1080226441b21c6c881cfc0269101c91486753ee8c65eda3cbcdee773125216b,
   0xa10a250483093708b497dcf75308a489d5ab4c4077c96c65c5d5e9f4121034b,
   0xe918270439637fc3df5705a0cc126d6f735ce901e34731dc794fb5ff9214603,
   0x1e98225409b16cd01623ff6e2c91a26aabf7e773abc7afe6a04520a818144523,
   0x461822740983fb9095d36ad680b7c709163a2f65cec65ec381e3f16d58032723,
   0x200223c4eb3de40280edc6c6fe9b08205a47d898c41ed1cc884152480010203,
   0x4c19004052221f006c0c2f0e29d709f48214a0d085f6b0be66cb0a008026464b,
   0x5490823416974958e55bd46c254e1d10d3b5fb6f92117bbe0e978176d0070463,
   0x468c206417b9d8496ccfb49f757e7bba472f7e4986a5e5ff6b6f3728d00605cb,
   0x38c8260462e804ba2ede83241e962ab66871d8432c5e87929bc5d9bc034258b,
   0x98082441a05411740d361b88410806909cf511173103b742c5808606034618b,
   0x59da64819781816cec0769e2610a82f0f5b7a64849687ee6c513980f0242563,
   0x461526601b59d805e4c1f3975470f016831ea54ca70f6c1812636401e0100583,
   0x15192208420165639ffcc898cb16279f341c018640c93cf65244dcc941262083,
   0x159c244807e8396fbea721b5164e61a365bd6047a798b5ba742d7881a136208b,
   0x4d95a628195c25fefe7c5f24eb54bcefecd7a34c796a7e41f157b6c079122143,
   0x5e0d2020181cbc94fe1b982bd9f1e05f0ac21557d6f54eee4e634ec1a8246503,
   0x4c0904200950bee1157b9d81bd2084543b485931efd149088e0ee141c91046ab,
   0x3199a43025c6a6239afd87f0edaf579daffd802e539b64e256b8b4c8410626ab,
   0x7d10a420316436e75cfd8794ed8367d32f5e6112772bed20523ef6496914678b,
   0x4901c0288b200c9f22c78b175a40face46046029a34fe35010323488681004e3,
   0x3d096009a72682d78efc80b117384ceca58cc3161089afd371ecb0c0780042db,
   0x6f90802b2e077b271e068725321ebbda88d5f739b53b79da5eda0288b112c2fb,
   0x1700e026caa7cb270e67022590a3a7a3a2a2ade3f232dc92649183a86110a7a3,
   0x3d08601df030a0f67e289c47b3620f51ae40bbd260ed8eab5b0d93a8b914645b,
   0x2e0980732a0150f5a586af55f0d1eedf9c40a4254deb425892749608a900a0f3,
   0x31194226fa201afacb874e36e081cc8dd8d4fbd7ceeeebfbd92587a09904e243,
   0x160d405d928fd3f565232be3d2745a25b2ac863b77e6323020e40628391666f3,
   0x138d41eb9c3e9ff360283e862b6ec704ac49ad629cc6da2080a59108090682b3,
   0x98d203f5c1fe7df58039eed3abdfc56c8cbaad912e3568743e583203802c3d3,
   0xb0007ee4c63efbfb903ec0a6afbc969500644b5a265f3cf61e00620a910e3e3,
   0x198c239c1aabea4f70ad44da23f590d1622d0b7aa28cac9713c50120301266a3,
   0xb3d2a38458966a638944df2aa4c42c484bec7e069ec6da3d121324839160323,
   0xab53b804f2cb47d38afc53ea9fdd6c468d52cc97715a69e4465a108a1920083,
   0x118831b8498623fa114e006cc3168fb958e77a9378b077cfafc4a708d9926343,
   0x12306a3888a62cf4b8a848fc0fd1be32a9faf72eb860cfafebc48208b9140163,
   0x1aaddc289f6a27f0f186893d9adfafee10816e4741c1d3f620d5a10819860243,
   0x3a1d97a07ffa0bd0e20556a930cdecc60afa5c96a282d3bf09b4a18088964743,
   0x34b76e18f9dfeba0f418d96193f3e91f86b5d8b6f94935489ae0314089186663,
   0x30a2980864a2865088278a07da3a43a0242332f7425782a26cf51408108c4323,
   0xa38dc4994e60290e1d62f36e6cb77ca93b2a47d79ee826890b18648c8944733,
   0x309f166b73683910519e6a9243065d84941dc8fb8cdef3929421b540008ac073,
   0x30aace57afd7f7089158f0c2892c9810d22bd27e74bd11b21e912260501ec773,
   0x22fd8e06237cb11813eb55b2e1b7232ef69bc66177b49350245136a850129523,
   0x1ed7e4358b7a211115e29fdf7016f547b41bef5b0167df9600f1b720500a7193,
   0x2af6c5bd3fe0c08ea013feffe546807c3a9feb4d3c6851448e02580100ae473,
   0x35f30a573307451666ade5deed522186a519ba625b0d121498c135a030089033,
   0x30c925fe3ff29100cab53f72a63aa38f23a75a5647d6f5504cc121e81000f503,
   0x2bbc4864ae2e301ab930a68970cff55a7e595c2c3ca3c354caa0976000120423,
   0x3bf54e41f1597122d8da7b384185187504915fdf0d4a1904fa01354051027053,
   0x1c7c49fb8e9e2c49356cb3cb9b58b0ebfa7ed23af99f6154bcc400005010f5b3,
   0x46614bdfc5308480a466746eaa7a019426866de5603ca9041643332048109533,
   0xeb255857bb888d0fe33420659c66c1edf7a6fe44e03031502c2333e03292a593]

private lemma t256_79_Lpart : isCosetPart 8 t256_79_Lin t256_79_Lout = true := by decide
private lemma t256_79_dd_Lpart : isCosetPart 8 t256_79_Ldd t256_79_Ldd_out = true := by decide

private lemma t256_79_poly_cert :
    polyOfExps (176 :: t256_79_gTail) ∣ Polynomial.X ^ 255 - 1 ∧
      exponentSet 255 α256 g256_79 = cosetClosure 255 2 (listSet 255 t256_79_Lin) := by
  have : NeZero (2 ^ 8 - 1) := ⟨by decide⟩
  have h := exponentSet_list_of_poly2_cert_n (m := 8) 255 rfl primPoly8_eq rfl (by omega) α256_def
    isPrimitiveRoot_α256 sq256 rfl (by decide)
    (gHead := 176) (gTail := t256_79_gTail) (by decide +kernel) (by decide +kernel)
    t256_79_Lin t256_79_Lout t256_79_Lpart (by decide) t256_79_certs rfl (by decide +kernel)
  simpa only [g256_79_def, t256_79_gTail_eq] using h

private lemma t256_79_dRows_eq :
    t256_79_dRows = (List.range 79).map fun i ↦
      derivMask (shiftCodewordMask (maskOfExps (176 :: t256_79_gTail)) i) tab256_1 := by
  decide +kernel

private lemma t256_79_rc_ok :
    (let pm := maskOfFin (fun j : Fin 31 ↦ t256_79_rP[j.1]!);
      (List.finRange 31).all (fun j ↦
        (xorFoldList t256_79_rM[j.1]! t256_79_dRows &&& pm) ==
          (1 <<< t256_79_rP[j.1]!))) = true := by
  decide +kernel

private lemma t256_79_kc_ok :
    (let pm := maskOfFin (fun t : Fin 48 ↦ t256_79_kP[t.1]!);
      (List.finRange 48).all (fun t ↦
        ((t256_79_kM[t.1]! &&& pm) == (1 <<< t256_79_kP[t.1]!)) &&
          (xorFoldList t256_79_kM[t.1]! t256_79_dRows == 0))) = true := by
  decide +kernel

private lemma t256_79_dimD1_one :
    Module.finrank (ZMod 2)
      (minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
        (extendedCode α256 (exponentSet 255 α256 g256_79)) 1) = 31 := by
  have : NeZero (2 ^ 8 - 1) := ⟨by decide⟩
  have hs_g : sortedDesc (176 :: t256_79_gTail) = true := by decide +kernel
  have ho_g : (176 :: t256_79_gTail).length % 2 = 1 := by decide +kernel
  have h0_g : 0 ∈ 176 :: t256_79_gTail := by decide +kernel
  have hr_lt : ∀ j : Fin 31, t256_79_rP[j.1]! < 2 ^ 8 := by decide +kernel
  have hr_inj : Function.Injective (fun j : Fin 31 ↦ t256_79_rP[j.1]!) := by decide +kernel
  have hk_lt : ∀ t : Fin 48, t256_79_kP[t.1]! < 79 := by decide +kernel
  have hk_inj : Function.Injective (fun t : Fin 48 ↦ t256_79_kP[t.1]!) := by decide +kernel
  rw [g256_79_def, ← t256_79_gTail_eq]
  exact finrank_minimalDerivativeDescendant_of_cert_n (m := 8) 255 rfl (by omega) primPoly8_eq
    rfl card_gf256 α256_def isPrimitiveRoot_α256 (gHead := 176) (gTail := t256_79_gTail)
    hs_g ho_g h0_g t256_79_poly_cert.1 (k := 79) (r := 31) rfl tab256_1 t256_79_dRows
    tab256_1_ok t256_79_dRows_eq (fun j ↦ t256_79_rM[j.1]!) (fun j ↦ t256_79_rP[j.1]!)
    hr_lt hr_inj t256_79_rc_ok (fun t ↦ t256_79_kM[t.1]!) (fun t ↦ t256_79_kP[t.1]!)
    hk_lt hk_inj t256_79_kc_ok

/-- Table 1 Row 3 (`tb: eBCH codes`): the `(256, 79)` eBCH code over `GF(256)` has BCH distance
bound `56`, cyclic DD parameters `(256, 45)` with BCH distance bound `64`, and minimal DD
parameters `(256, 31)` with minimum Hamming distance at least `64` for every `β ≠ 0`. -/
theorem table1_ebch256_79 {β : GF256} (hβ : β ≠ 0) :
    let C := extendedCode α256 (exponentSet 255 α256 g256_79)
    let D := cyclicDerivativeDescendant card_gf256 isPrimitiveRoot_α256 C β
    let Dβ := minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256 C β
    exponentSet 255 α256 g256_79 = bchExponentSet 255 56 ∧
    Module.finrank (ZMod 2) C = 79 ∧
    56 ≤ Set.hammingMinDist (C : Set (Option (Fin 255) → ZMod 2)) ∧
    Module.finrank (ZMod 2) D = 45 ∧
    64 ≤ Set.hammingMinDist (D : Set (Option (Fin 255) → ZMod 2)) ∧
    Module.finrank (ZMod 2) Dβ = 31 ∧
    64 ≤ Set.hammingMinDist (Dβ : Set (Option (Fin 255) → ZMod 2)) := by
  dsimp only
  have : NeZero (2 ^ 8 - 1) := ⟨by decide⟩
  have hexp : exponentSet 255 α256 g256_79 = cosetClosure 255 2 (listSet 255 t256_79_Lin) :=
    t256_79_poly_cert.2
  have hbch : bchExponentSet 255 56 = cosetClosure 255 2 (listSet 255 t256_79_Lin) :=
    bchExponentSet_list_of_cert (m := 8) (by omega) (by omega) t256_79_Lin t256_79_Lout
      t256_79_Lpart (by decide) (by decide)
  have hclC : ∀ s ∈ cosetClosure 255 2 (listSet 255 t256_79_Lin),
      (2 : ZMod 255) * s ∈ cosetClosure 255 2 (listSet 255 t256_79_Lin) :=
    fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have hclD : ∀ s ∈ cosetClosure 255 2 (listSet 255 t256_79_Ldd),
      (2 : ZMod 255) * s ∈ cosetClosure 255 2 (listSet 255 t256_79_Ldd) :=
    fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have hdd := cyclicDescendant_list_of_cert (m := 8) (by omega) t256_79_Lin t256_79_Ldd
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t256_79_ddWits rfl (by decide)
  have hdd1 : cyclicDescendantExponentSet 8 (cosetClosure 255 2 (listSet 255 t256_79_Lin)) =
      cosetClosure 255 2 (listSet 255 t256_79_Ldd) := hdd.1
  have hcardD : #(cosetClosure 255 2 (listSet 255 t256_79_Ldd)) =
      (List.map (cosetSizeNat (2 ^ 8 - 1) 8) t256_79_Ldd).sum := by
    have hc := hdd.2.2; rwa [hdd.1] at hc
  have hdd_eq : cyclicDerivativeDescendant card_gf256 isPrimitiveRoot_α256
        (extendedCode α256 (exponentSet 255 α256 g256_79)) β =
      extendedCode α256 (cosetClosure 255 2 (listSet 255 t256_79_Ldd)) := by
    rw [cyclicDerivativeDescendant_eq_extendedCode (m := 8) card_gf256 isPrimitiveRoot_α256
        (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α256 _) hβ,
      hexp, extendedCodeExponentSet_extendedCode isPrimitiveRoot_α256 hclC, hdd1]
  have havoidC : ∀ j ∈ Finset.range 54,
      -((1 + j : ℕ) : ZMod 255) ∉ cosetClosure 255 2 (listSet 255 t256_79_Lin) :=
    consec_zeros_list_of_cert (m := 8) (δ := 55) (by omega) (by omega) t256_79_Lin
      t256_79_Lout t256_79_Lpart (by decide)
  have havoidD : ∀ j ∈ Finset.range 62,
      -((1 + j : ℕ) : ZMod 255) ∉ cosetClosure 255 2 (listSet 255 t256_79_Ldd) :=
    consec_zeros_list_of_cert (m := 8) (δ := 63) (by omega) (by omega) t256_79_Ldd
      t256_79_Ldd_out t256_79_dd_Lpart (by decide)
  have hdimD1 : Module.finrank (ZMod 2)
      (minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
        (extendedCode α256 (exponentSet 255 α256 g256_79)) β) = 31 := by
    rw [finrank_minimalDerivativeDescendant_eq card_gf256 isPrimitiveRoot_α256
      (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α256 _) hβ one_ne_zero]
    exact t256_79_dimD1_one
  have hDβ_ne : minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
      (extendedCode α256 (exponentSet 255 α256 g256_79)) β ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdimD1; omega
  refine ⟨hexp.trans hbch.symm, ?_, ?_, ?_, ?_, hdimD1, ?_⟩
  · have hcs : #(cosetClosure 255 2 (listSet 255 t256_79_Lin)) =
        (List.map (cosetSizeNat (2 ^ 8 - 1) 8) t256_79_Lin).sum :=
      (cosetPart_spec (m := 8) (by omega) t256_79_Lpart).2.2.2.2.2.2.1
    rw [hexp, finrank_extendedCode isPrimitiveRoot_α256 hclC, hcs]; decide
  · rw [hexp]
    exact add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α256 hclC
      ⟨0, subset_cosetClosure _ 2 _ (by simp [listSet_def, t256_79_Lin])⟩ (by omega)
      (by decide) havoidC
  · rw [hdd_eq, finrank_extendedCode isPrimitiveRoot_α256 hclD, hcardD]; decide
  · rw [hdd_eq]
    exact add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α256 hclD
      ⟨0, subset_cosetClosure _ 2 _ (by simp [listSet_def, t256_79_Ldd])⟩ (by omega)
      (by decide) havoidD
  · exact add_one_le_hammingMinDist_minimalDerivativeDescendant_of_bch_of_odd card_gf256
      isPrimitiveRoot_α256 (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α256 _)
      hβ hDβ_ne hclD hdd_eq (by omega) (by decide) havoidD

end Table256_79

end Papers.arxiv_2209_09051
