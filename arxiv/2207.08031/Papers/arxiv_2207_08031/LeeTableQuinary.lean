module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, Benjamin Morine, "MWS and FWS
   Codes for Coordinate-Wise Weight Functions", arXiv:2207.08031 (v3),
   https://arxiv.org/abs/2207.08031. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08031.Defs
public import Papers.arxiv_2207_08031.GeneralBounds
public import Papers.arxiv_2207_08031.LeeWeight
public import Papers.arxiv_2207_08031.LeeExistence

import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module

/-!
# Quinary Dimension-2 Table 4 Lee Weight-Spectrum Values

This module proves all six quinary dimension-2 entries of Table 4 (`table: optimap bounds for Lee
Metric`) in Alderson–Morine (`arXiv:2207.08031v3`) under standard Lean axioms:
* `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 2 2 = 4`
* `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 3 2 = 6`
* `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 4 2 = 8`
* `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 5 2 = 8`
* `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 6 2 = 9`
* `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 7 2 = 9`
together with explicit full-length `[5, 2]_5`, `[6, 2]_5`, and `[7, 2]_5` codes achieving weight-set
cardinalities `8`, `9`, and `9`.

## Source correspondence

* `CoordinatewiseRevisedSept23Arxiv.tex`: Subsection 4.2 Table 4
  (`table: optimap bounds for Lee Metric`, lines 580–607), column `q = 5`, rows `n = 2..7`.
-/

public section

open Finset Function Matrix Set TauCeti InformationTheory.Coding

namespace Papers.arxiv_2207_08031

local instance instFactPrimeFiveQuinary : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 1. Exact `n = 2, 3, 4` entries and `[5, 2]_5`, `[6, 2]_5`, `[7, 2]_5` witnesses -/

section WitnessesAndShortLengths

private def fin2ZMod5EquivQ : (Fin 2 → ZMod 5) ≃ ZMod 5 × ZMod 5 where
  toFun u := (u 0, u 1)
  invFun p := ![p.1, p.2]
  left_inv u := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

private lemma repeatCol_weightSet_eq_image_pairQ {r : ℕ} (cols : Fin r → Fin 2 → ZMod 5)
    (mult : Fin r → ℕ)
    (hinj : ∀ u : Fin 2 → ZMod 5, (∀ j : Fin r, mult j ≠ 0 → dotProduct u (cols j) = 0) →
      u = 0)
    (g : ZMod 5 × ZMod 5 → ℕ)
    (hfg : ∀ u : Fin 2 → ZMod 5,
      (∑ j : Fin r, mult j * ZMod.leeWeight (dotProduct u (cols j))) = g (fin2ZMod5EquivQ u)) :
    weightSet ZMod.leeWeight
      (repeatColCode cols mult : Set (Fin (∑ j : Fin r, mult j) → ZMod 5)) =
      (((Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image g : Finset ℕ) : Set ℕ) := by
  rw [weightSet_repeatColCode_eq_of_inj ZMod.leeWeight hinj]
  ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fin2ZMod5EquivQ u, fun he ↦ hu (fin2ZMod5EquivQ.injective
      (he.trans (by ext <;> rfl))), (hfg u).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fin2ZMod5EquivQ.symm p, fun he ↦ hp (by
      rw [← fin2ZMod5EquivQ.apply_symm_apply p, he]; ext <;> rfl), ?_⟩
    rw [hfg, fin2ZMod5EquivQ.apply_symm_apply]

private lemma image_five_two_five_vals :
    (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image
        (fun p : ZMod 5 × ZMod 5 ↦ 4 * ZMod.leeWeight p.1 + ZMod.leeWeight p.2) =
      ({1, 2, 4, 5, 6, 8, 9, 10} : Finset ℕ) := by
  decide

private lemma image_six_two_five_vals :
    (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image
        (fun p : ZMod 5 × ZMod 5 ↦
          4 * ZMod.leeWeight p.1 + ZMod.leeWeight p.2 + ZMod.leeWeight (2 * p.1 + 2 * p.2)) =
      ({3, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) := by
  decide

private lemma image_seven_two_five_vals :
    (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image
        (fun p : ZMod 5 × ZMod 5 ↦
          5 * ZMod.leeWeight p.1 + ZMod.leeWeight p.2 + ZMod.leeWeight (2 * p.1 + 2 * p.2)) =
      ({3, 6, 7, 8, 9, 11, 12, 13, 14} : Finset ℕ) := by
  decide

/-- Explicit full-length `[5, 2]_5` code achieving 8 distinct nonzero Lee weights. -/
theorem exists_leeCode_five_two_five :
    ∃ C : LinearCode (ZMod 5) (Fin 5),
      C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 5 → ZMod 5))).ncard = 8 := by
  let cols : Fin 2 → Fin 2 → ZMod 5 := ![![1, 0], ![0, 1]]
  let mult : Fin 2 → ℕ := ![4, 1]
  have hlen : ∑ j : Fin 2, mult j = 5 := by decide
  let C0 := repeatColCode cols mult
  have hfull0 : C0.IsFullLength :=
    isFullLength_repeatColCode (F := ZMod 5) fun j _ ↦ by fin_cases j <;> decide
  have hinj : ∀ u : Fin 2 → ZMod 5,
      (∀ j : Fin 2, mult j ≠ 0 → dotProduct u (cols j) = 0) → u = 0 := by
    intro u hu; ext i; fin_cases i
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 0 (by decide)
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 1 (by decide)
  have hdim0 : Module.finrank (ZMod 5) C0 = 2 := finrank_repeatColCode_of_inj hinj
  let g : ZMod 5 × ZMod 5 → ℕ := fun p ↦ 4 * ZMod.leeWeight p.1 + ZMod.leeWeight p.2
  have hfg : ∀ u : Fin 2 → ZMod 5,
      (∑ j : Fin 2, mult j * ZMod.leeWeight (dotProduct u (cols j))) = g (fin2ZMod5EquivQ u) :=
    fun u ↦ by
      have he : fin2ZMod5EquivQ u = (u 0, u 1) := rfl
      rw [he]
      simp [g, Fin.sum_univ_two, mult, cols, dotProduct]
  have hcard0 : (weightSet ZMod.leeWeight (C0 : Set (Fin (∑ j : Fin 2, mult j) → ZMod 5))).ncard =
      8 := by
    rw [repeatCol_weightSet_eq_image_pairQ cols mult hinj g hfg,
      show (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image g =
        ({1, 2, 4, 5, 6, 8, 9, 10} : Finset ℕ) from image_five_two_five_vals,
      Set.ncard_coe_finset]
    decide
  let C : LinearCode (ZMod 5) (Fin 5) := TauCeti.reindex C0 (finCongr hlen.symm)
  exact ⟨C, (LinearCode.isFullLength_reindex_iff _).mpr hfull0,
    by rw [TauCeti.finrank_reindex]; exact hdim0, by simpa [C, weightSet_reindex] using hcard0⟩

/-- Explicit full-length `[6, 2]_5` code achieving 9 distinct nonzero Lee weights. -/
theorem exists_leeCode_six_two_five :
    ∃ C : LinearCode (ZMod 5) (Fin 6),
      C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 6 → ZMod 5))).ncard = 9 := by
  let cols : Fin 3 → Fin 2 → ZMod 5 := ![![1, 0], ![0, 1], ![2, 2]]
  let mult : Fin 3 → ℕ := ![4, 1, 1]
  have hlen : ∑ j : Fin 3, mult j = 6 := by decide
  let C0 := repeatColCode cols mult
  have hfull0 : C0.IsFullLength :=
    isFullLength_repeatColCode (F := ZMod 5) fun j _ ↦ by fin_cases j <;> decide
  have hinj : ∀ u : Fin 2 → ZMod 5,
      (∀ j : Fin 3, mult j ≠ 0 → dotProduct u (cols j) = 0) → u = 0 := by
    intro u hu; ext i; fin_cases i
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 0 (by decide)
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 1 (by decide)
  have hdim0 : Module.finrank (ZMod 5) C0 = 2 := finrank_repeatColCode_of_inj hinj
  let g : ZMod 5 × ZMod 5 → ℕ := fun p ↦
    4 * ZMod.leeWeight p.1 + ZMod.leeWeight p.2 + ZMod.leeWeight (2 * p.1 + 2 * p.2)
  have hfg : ∀ u : Fin 2 → ZMod 5,
      (∑ j : Fin 3, mult j * ZMod.leeWeight (dotProduct u (cols j))) = g (fin2ZMod5EquivQ u) :=
    fun u ↦ by
      have he : fin2ZMod5EquivQ u = (u 0, u 1) := rfl
      rw [he]
      simp [g, Fin.sum_univ_three, mult, cols, dotProduct, Fin.sum_univ_two, mul_comm (u 0),
        mul_comm (u 1), add_assoc]
  have hcard0 : (weightSet ZMod.leeWeight (C0 : Set (Fin (∑ j : Fin 3, mult j) → ZMod 5))).ncard =
      9 := by
    rw [repeatCol_weightSet_eq_image_pairQ cols mult hinj g hfg,
      show (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image g =
        ({3, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) from image_six_two_five_vals,
      Set.ncard_coe_finset]
    decide
  let C : LinearCode (ZMod 5) (Fin 6) := TauCeti.reindex C0 (finCongr hlen.symm)
  exact ⟨C, (LinearCode.isFullLength_reindex_iff _).mpr hfull0,
    by rw [TauCeti.finrank_reindex]; exact hdim0, by simpa [C, weightSet_reindex] using hcard0⟩

/-- Explicit full-length `[7, 2]_5` code achieving 9 distinct nonzero Lee weights. -/
theorem exists_leeCode_seven_two_five :
    ∃ C : LinearCode (ZMod 5) (Fin 7),
      C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 7 → ZMod 5))).ncard = 9 := by
  let cols : Fin 3 → Fin 2 → ZMod 5 := ![![1, 0], ![0, 1], ![2, 2]]
  let mult : Fin 3 → ℕ := ![5, 1, 1]
  have hlen : ∑ j : Fin 3, mult j = 7 := by decide
  let C0 := repeatColCode cols mult
  have hfull0 : C0.IsFullLength :=
    isFullLength_repeatColCode (F := ZMod 5) fun j _ ↦ by fin_cases j <;> decide
  have hinj : ∀ u : Fin 2 → ZMod 5,
      (∀ j : Fin 3, mult j ≠ 0 → dotProduct u (cols j) = 0) → u = 0 := by
    intro u hu; ext i; fin_cases i
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 0 (by decide)
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 1 (by decide)
  have hdim0 : Module.finrank (ZMod 5) C0 = 2 := finrank_repeatColCode_of_inj hinj
  let g : ZMod 5 × ZMod 5 → ℕ := fun p ↦
    5 * ZMod.leeWeight p.1 + ZMod.leeWeight p.2 + ZMod.leeWeight (2 * p.1 + 2 * p.2)
  have hfg : ∀ u : Fin 2 → ZMod 5,
      (∑ j : Fin 3, mult j * ZMod.leeWeight (dotProduct u (cols j))) = g (fin2ZMod5EquivQ u) :=
    fun u ↦ by
      have he : fin2ZMod5EquivQ u = (u 0, u 1) := rfl
      rw [he]
      simp [g, Fin.sum_univ_three, mult, cols, dotProduct, Fin.sum_univ_two, mul_comm (u 0),
        mul_comm (u 1), add_assoc]
  have hcard0 : (weightSet ZMod.leeWeight (C0 : Set (Fin (∑ j : Fin 3, mult j) → ZMod 5))).ncard =
      9 := by
    rw [repeatCol_weightSet_eq_image_pairQ cols mult hinj g hfg,
      show (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image g =
        ({3, 6, 7, 8, 9, 11, 12, 13, 14} : Finset ℕ) from image_seven_two_five_vals,
      Set.ncard_coe_finset]
    decide
  let C : LinearCode (ZMod 5) (Fin 7) := TauCeti.reindex C0 (finCongr hlen.symm)
  exact ⟨C, (LinearCode.isFullLength_reindex_iff _).mpr hfull0,
    by rw [TauCeti.finrank_reindex]; exact hdim0, by simpa [C, weightSet_reindex] using hcard0⟩

private lemma maxWeightSetCardAtLen_leeWeight_five_of_le_four {n : ℕ} (hn2 : 2 ≤ n)
    (hn4 : n ≤ 4) :
    maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight n 2 = 2 * n := by
  have hfws_ex : ∃ C : LinearCode (ZMod 5) (Fin n),
      C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧
        IsFWS ZMod.leeWeight (C : Set (Fin n → ZMod 5)) :=
    (exists_isFWS_leeWeight_iff_of_two_lt (q := 5) (n := n) (k := 2) (by decide)).mpr
      ⟨hn2, by norm_num; exact hn4⟩
  obtain ⟨C, hfull, hdim, hfws⟩ := hfws_ex
  have hcard : (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod 5))).ncard = 2 * n := by
    rw [isFWS_iff_ncard_weightSet_eq isCoordWeight_leeWeight (elemWeightSet_leeWeight 5)] at hfws
    simpa [mul_comm] using hfws
  have hub : ∀ D : LinearCode (ZMod 5) (Fin n),
      D.IsFullLength → Module.finrank (ZMod 5) D = 2 →
      (weightSet ZMod.leeWeight (D : Set (Fin n → ZMod 5))).ncard ≤ 2 * n := by
    intro D _ _
    have hle := ncard_weightSet_le isCoordWeight_leeWeight (D : Set (Fin n → ZMod 5))
    rw [Fintype.card_fin, maxElemWeight_leeWeight] at hle
    simpa [mul_comm] using hle
  rw [maxWeightSetCardAtLen_def]
  exact le_antisymm
    (csSup_le ⟨2 * n, C, hfull, hdim, hcard⟩ fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd)
    (le_csSup ⟨2 * n, fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd⟩ ⟨C, hfull, hdim, hcard⟩)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 2 2 = 4`. -/
theorem maxWeightSetCardAtLen_leeWeight_two_two_five :
    maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 2 2 = 4 :=
  maxWeightSetCardAtLen_leeWeight_five_of_le_four (by decide) (by decide)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 3 2 = 6`. -/
theorem maxWeightSetCardAtLen_leeWeight_three_two_five :
    maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 3 2 = 6 :=
  maxWeightSetCardAtLen_leeWeight_five_of_le_four (by decide) (by decide)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 4 2 = 8`. -/
theorem maxWeightSetCardAtLen_leeWeight_four_two_five :
    maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 4 2 = 8 :=
  maxWeightSetCardAtLen_leeWeight_five_of_le_four (by decide) (by decide)

end WitnessesAndShortLengths

/-! ### 2. General `[n, 2]_5` line-partition analysis and `Case 1` (`∀ t, z t ≤ 2`) -/

section QuinaryLineAnalysis

private def lineCoeff : Fin 6 → ZMod 5 × ZMod 5 :=
  ![(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)]

private def lineVec {n : ℕ} (b0 b1 : Fin n → ZMod 5) (t : Fin 6) : Fin n → ZMod 5 :=
  (lineCoeff t).1 • b0 + (lineCoeff t).2 • b1

private lemma lineCoeff_ne_zero : ∀ t : Fin 6, lineCoeff t ≠ (0, 0) := by decide

private lemma exists_lineCoeff_scale :
    ∀ p : ZMod 5 × ZMod 5, p ≠ (0, 0) →
      ∃ (t : Fin 6) (r : Bool),
        let sc : ZMod 5 := if r then 2 else 1
        p = (sc * (lineCoeff t).1, sc * (lineCoeff t).2) ∨
          p = (-(sc * (lineCoeff t).1), -(sc * (lineCoeff t).2)) := by
  decide

private lemma existsUnique_lineCoeff_dot_zero_aux :
    ∀ a c : ZMod 5, (a ≠ 0 ∨ c ≠ 0) →
      ∃ t : Fin 6, (lineCoeff t).1 * a + (lineCoeff t).2 * c = 0 ∧
        ∀ t' : Fin 6, (lineCoeff t').1 * a + (lineCoeff t').2 * c = 0 → t' = t := by
  decide

private lemma existsUnique_lineCoeff_dot_zero (a c : ZMod 5) (hac : a ≠ 0 ∨ c ≠ 0) :
    ∃! t : Fin 6, (lineCoeff t).1 * a + (lineCoeff t).2 * c = 0 :=
  existsUnique_lineCoeff_dot_zero_aux a c hac

private lemma exists_changeOfBasis_coeff :
    ∀ (t i0 : Fin 6), t ≠ i0 → ∀ p : ZMod 5 × ZMod 5,
      ∃ q : ZMod 5 × ZMod 5,
        p.1 = q.1 * (lineCoeff t).1 + q.2 * (lineCoeff i0).1 ∧
          p.2 = q.1 * (lineCoeff t).2 + q.2 * (lineCoeff i0).2 := by
  decide

private def Q12 : Finset (ZMod 5 × ZMod 5) :=
  (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).filter
    fun q ↦ (q.2 = 0 ∧ (q.1 = 1 ∨ q.1 = 2)) ∨ q.2 = 1 ∨ q.2 = 2

private lemma mem_or_neg_mem_Q12 :
    ∀ p : ZMod 5 × ZMod 5, p ≠ (0, 0) → p ∈ Q12 ∨ -p ∈ Q12 := by
  decide

private lemma leeWeight_add_two_mul (a : ZMod 5) :
    ZMod.leeWeight a + ZMod.leeWeight (2 * a) = if a = 0 then 0 else 3 := by
  fin_cases a <;> decide

private lemma leeWeight_le_two_zmod5 (a : ZMod 5) : ZMod.leeWeight a ≤ 2 := by
  fin_cases a <;> decide

private lemma one_le_leeWeight_of_ne_zero_zmod5 {a : ZMod 5} (ha : a ≠ 0) :
    1 ≤ ZMod.leeWeight a :=
  isCoordWeight_leeWeight.one_le ha

private lemma leeNorm_bounds_and_pair {n : ℕ} (v : Fin n → ZMod 5) :
    n - (Finset.univ.filter fun j ↦ v j = 0).card ≤ leeNorm v ∧
      leeNorm v ≤ 2 * (n - (Finset.univ.filter fun j ↦ v j = 0).card) ∧
      leeNorm v + leeNorm ((2 : ZMod 5) • v) =
        3 * (n - (Finset.univ.filter fun j ↦ v j = 0).card) := by
  let zf := Finset.univ.filter fun j : Fin n ↦ v j = 0
  let nz := Finset.univ.filter fun j : Fin n ↦ v j ≠ 0
  have hdisj : Disjoint zf nz := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
  have hunion : (Finset.univ : Finset (Fin n)) = zf ∪ nz := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, zf, nz]
    exact eq_or_ne (v j) 0
  have hpart : nz.card = n - zf.card := by
    have hsum := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj] at hsum
    omega
  have hrew : leeNorm v = ∑ j ∈ nz, ZMod.leeWeight (v j) := by
    rw [leeNorm_def, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (fun j ↦ v j ≠ 0)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬v j ≠ 0), ZMod.leeWeight (v j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hv0 : v j = 0 := by simpa using (Finset.mem_filter.mp hj).2
      simp [hv0]
    rw [h0, add_zero]
  have hrew2 : leeNorm ((2 : ZMod 5) • v) = ∑ j ∈ nz, ZMod.leeWeight (2 * v j) := by
    rw [leeNorm_def, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (fun j ↦ v j ≠ 0)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬v j ≠ 0),
        ZMod.leeWeight (((2 : ZMod 5) • v) j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hv0 : v j = 0 := by simpa using (Finset.mem_filter.mp hj).2
      simp [hv0]
    rw [h0, add_zero]
    rfl
  have h1 : n - zf.card ≤ leeNorm v := by
    rw [← hpart, hrew]
    calc
      nz.card = ∑ _j ∈ nz, 1 := by simp
      _ ≤ ∑ j ∈ nz, ZMod.leeWeight (v j) :=
          Finset.sum_le_sum fun j hj ↦ one_le_leeWeight_of_ne_zero_zmod5 (Finset.mem_filter.mp hj).2
  have h2 : leeNorm v ≤ 2 * (n - zf.card) := by
    rw [← hpart, hrew]
    calc
      ∑ j ∈ nz, ZMod.leeWeight (v j) ≤ ∑ _j ∈ nz, 2 :=
          Finset.sum_le_sum fun j _ ↦ leeWeight_le_two_zmod5 (v j)
      _ = 2 * nz.card := by simp [mul_comm]
  have h3 : leeNorm v + leeNorm ((2 : ZMod 5) • v) = 3 * (n - zf.card) := by
    rw [hrew, hrew2, ← hpart, ← Finset.sum_add_distrib]
    calc
      ∑ j ∈ nz, (ZMod.leeWeight (v j) + ZMod.leeWeight (2 * v j))
        = ∑ _j ∈ nz, 3 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [leeWeight_add_two_mul, ite_eq_right_iff.mpr fun h ↦ absurd h
            (Finset.mem_filter.mp hj).2]
      _ = 3 * nz.card := by simp [mul_comm]
  exact ⟨h1, h2, h3⟩

private lemma sum_zeroCounts_lines {n : ℕ} {b0 b1 : Fin n → ZMod 5}
    (hfull : ∀ j : Fin n, b0 j ≠ 0 ∨ b1 j ≠ 0) :
    (∑ t : Fin 6, (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card) = n := by
  let Z : Fin 6 → Finset (Fin n) := fun t ↦ Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0
  have hdisj : ∀ t₁ ∈ (Finset.univ : Finset (Fin 6)),
      ∀ t₂ ∈ (Finset.univ : Finset (Fin 6)), t₁ ≠ t₂ → Disjoint (Z t₁) (Z t₂) := by
    intro t₁ _ t₂ _ hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h01 : (lineCoeff t₁).1 * b0 j + (lineCoeff t₁).2 * b1 j = 0 := by
      simpa [Z, lineVec] using (Finset.mem_filter.mp hj1).2
    have h02 : (lineCoeff t₂).1 * b0 j + (lineCoeff t₂).2 * b1 j = 0 := by
      simpa [Z, lineVec] using (Finset.mem_filter.mp hj2).2
    obtain ⟨t, _, huniq⟩ := existsUnique_lineCoeff_dot_zero (b0 j) (b1 j) (hfull j)
    exact hne ((huniq t₁ h01).trans (huniq t₂ h02).symm)
  have huniv : (Finset.univ : Finset (Fin n)) = (Finset.univ : Finset (Fin 6)).biUnion Z := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff, Z, Finset.mem_filter]
    obtain ⟨t, ht, _⟩ := existsUnique_lineCoeff_dot_zero (b0 j) (b1 j) (hfull j)
    exact ⟨t, by simpa [lineVec] using ht⟩
  have hcard : (Finset.univ : Finset (Fin n)).card = ∑ t : Fin 6, (Z t).card := by
    rw [huniv]
    exact Finset.card_biUnion hdisj
  simpa [Z] using hcard.symm

private lemma case1_five_two_five_le {b0 b1 : Fin 5 → ZMod 5}
    (W : Finset ℕ)
    (hW : W = Finset.univ.image fun tb : Fin 6 × Bool ↦
      leeNorm ((if tb.2 then (2 : ZMod 5) else 1) • lineVec b0 b1 tb.1))
    (hzle : ∀ t : Fin 6, (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card ≤ 2) :
    W.card ≤ 8 := by
  have hsub : W ⊆ Finset.Icc 3 10 := by
    intro w hw
    rw [hW, Finset.mem_image] at hw
    obtain ⟨⟨t, r⟩, -, rfl⟩ := hw
    have hb := leeNorm_bounds_and_pair (lineVec b0 b1 t)
    have hzt := hzle t
    rcases r
    · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · simp only [↓reduceIte]
      have hb2 := leeNorm_bounds_and_pair ((2 : ZMod 5) • lineVec b0 b1 t)
      have hz2 : (Finset.univ.filter fun j ↦ ((2 : ZMod 5) • lineVec b0 b1 t) j = 0).card =
          (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card := by
        congr 1; ext j; simp [(by decide : (2 : ZMod 5) ≠ 0)]
      rw [hz2] at hb2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact (Finset.card_le_card hsub).trans (by decide : (Finset.Icc 3 10).card ≤ 8)

private lemma case1_six_two_five_le {b0 b1 : Fin 6 → ZMod 5}
    (W : Finset ℕ)
    (hW : W = Finset.univ.image fun tb : Fin 6 × Bool ↦
      leeNorm ((if tb.2 then (2 : ZMod 5) else 1) • lineVec b0 b1 tb.1))
    (hzle : ∀ t : Fin 6, (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card ≤ 2) :
    W.card ≤ 9 := by
  have hsub : W ⊆ Finset.Icc 4 12 := by
    intro w hw
    rw [hW, Finset.mem_image] at hw
    obtain ⟨⟨t, r⟩, -, rfl⟩ := hw
    have hb := leeNorm_bounds_and_pair (lineVec b0 b1 t)
    have hzt := hzle t
    rcases r
    · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · simp only [↓reduceIte]
      have hb2 := leeNorm_bounds_and_pair ((2 : ZMod 5) • lineVec b0 b1 t)
      have hz2 : (Finset.univ.filter fun j ↦ ((2 : ZMod 5) • lineVec b0 b1 t) j = 0).card =
          (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card := by
        congr 1; ext j; simp [(by decide : (2 : ZMod 5) ≠ 0)]
      rw [hz2] at hb2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact (Finset.card_le_card hsub).trans (by decide : (Finset.Icc 4 12).card ≤ 9)

private lemma case1_seven_two_five_le {b0 b1 : Fin 7 → ZMod 5}
    (W : Finset ℕ)
    (hW : W = Finset.univ.image fun tb : Fin 6 × Bool ↦
      leeNorm ((if tb.2 then (2 : ZMod 5) else 1) • lineVec b0 b1 tb.1))
    (hsum : (∑ t : Fin 6, (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card) = 7)
    (hzle : ∀ t : Fin 6, (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card ≤ 2) :
    W.card ≤ 9 := by
  let z : Fin 6 → ℕ := fun t ↦ (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card
  change (∑ t : Fin 6, z t) = 7 at hsum
  have hzle' : ∀ t : Fin 6, z t ≤ 2 := hzle
  let f : Fin 6 × Bool → ℕ :=
    fun tb ↦ leeNorm ((if tb.2 then (2 : ZMod 5) else 1) • lineVec b0 b1 tb.1)
  have hW_eq : W = Finset.univ.image f := hW
  have hf_bounds : ∀ tb : Fin 6 × Bool, 7 - z tb.1 ≤ f tb ∧ f tb ≤ 2 * (7 - z tb.1) := by
    rintro ⟨t, r⟩
    rcases r
    · have hb := leeNorm_bounds_and_pair (lineVec b0 b1 t)
      change 7 - z t ≤ leeNorm ((1 : ZMod 5) • lineVec b0 b1 t) ∧
        leeNorm ((1 : ZMod 5) • lineVec b0 b1 t) ≤ 2 * (7 - z t)
      rw [one_smul]
      exact ⟨hb.1, hb.2.1⟩
    · have hb2 := leeNorm_bounds_and_pair ((2 : ZMod 5) • lineVec b0 b1 t)
      have hz2 : (Finset.univ.filter fun j ↦ ((2 : ZMod 5) • lineVec b0 b1 t) j = 0).card =
          z t := by
        congr 1; ext j; simp [(by decide : (2 : ZMod 5) ≠ 0)]
      rw [hz2] at hb2
      exact ⟨hb2.1, hb2.2.1⟩
  have hf_sum : ∀ t : Fin 6, f (t, false) + f (t, true) = 3 * (7 - z t) := fun t ↦ by
    have hb := (leeNorm_bounds_and_pair (lineVec b0 b1 t)).2.2
    simpa only [f, Bool.false_eq_true, ↓reduceIte, one_smul] using hb
  have hsub14 : W ⊆ Finset.Icc 5 14 := by
    intro w hw
    rw [hW_eq, Finset.mem_image] at hw
    obtain ⟨tb, -, rfl⟩ := hw
    have hb := hf_bounds tb
    have hzt := hzle' tb.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let T2 := Finset.univ.filter fun t : Fin 6 ↦ z t = 2
  let T1 := Finset.univ.filter fun t : Fin 6 ↦ z t = 1
  let T0 := Finset.univ.filter fun t : Fin 6 ↦ z t = 0
  have hsum_parts : 2 * T2.card + T1.card = 7 := by
    have hpart : (Finset.univ : Finset (Fin 6)).sum z =
        T2.sum z + T1.sum z + T0.sum z := by
      have hu : Finset.univ = T2 ∪ T1 ∪ T0 := by
        ext t
        have hzt := hzle' t
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
          T2, T1, T0]
        omega
      have hd12 : Disjoint T2 T1 := by
        rw [Finset.disjoint_left]
        intro t h2 h1
        simp only [T2, T1, Finset.mem_filter] at h2 h1
        omega
      have hd120 : Disjoint (T2 ∪ T1) T0 := by
        rw [Finset.disjoint_left]
        intro t h12 h0
        simp only [T2, T1, T0, Finset.mem_union, Finset.mem_filter] at h12 h0
        omega
      rw [hu, Finset.sum_union hd120, Finset.sum_union hd12]
    have hs2 : T2.sum z = 2 * T2.card := by
      calc
        T2.sum z = T2.sum (fun _ ↦ 2) :=
          Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
        _ = 2 * T2.card := by simp [mul_comm]
    have hs1 : T1.sum z = T1.card := by
      calc
        T1.sum z = T1.sum (fun _ ↦ 1) :=
          Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2
        _ = T1.card := by simp
    have hs0 : T0.sum z = 0 := Finset.sum_eq_zero fun t ht ↦ (Finset.mem_filter.mp ht).2
    rw [hpart, hs2, hs1, hs0, add_zero] at hsum
    exact hsum
  have hcard_parts : T2.card + T1.card + T0.card = 6 := by
    have h12 : Disjoint T2 T1 := by
      rw [Finset.disjoint_left]; intro t h2 h1
      simp only [T2, T1, Finset.mem_filter] at h2 h1; omega
    have h120 : Disjoint (T2 ∪ T1) T0 := by
      rw [Finset.disjoint_left]; intro t h12' h0
      simp only [T2, T1, T0, Finset.mem_union, Finset.mem_filter] at h12' h0; omega
    have hu : Finset.univ = T2 ∪ T1 ∪ T0 := by
      ext t; have hzt := hzle' t
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        T2, T1, T0]; omega
    have h6 := congrArg Finset.card hu
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint h120,
      Finset.card_union_of_disjoint h12] at h6
    exact h6.symm
  rcases le_or_gt T2.card 2 with hT2 | hT2
  · have hT0 : T0.card ≤ 1 := by omega
    by_cases h13 : 13 ∈ W
    · by_cases h14 : 14 ∈ W
      · rw [hW_eq, Finset.mem_image] at h13 h14
        obtain ⟨⟨t13, r13⟩, -, hr13⟩ := h13
        obtain ⟨⟨t14, r14⟩, -, hr14⟩ := h14
        have hz13 : z t13 = 0 := by
          have hb := (hf_bounds (t13, r13)).2; dsimp only at hb; have := hzle' t13; omega
        have hz14 : z t14 = 0 := by
          have hb := (hf_bounds (t14, r14)).2; dsimp only at hb; have := hzle' t14; omega
        have ht_eq : t13 = t14 := by
          have ht13m : t13 ∈ T0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz13⟩
          have ht14m : t14 ∈ T0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz14⟩
          exact Finset.card_le_one.mp hT0 t13 ht13m t14 ht14m
        subst ht_eq
        have hr_ne : r13 ≠ r14 := by rintro rfl; omega
        have hsum13 : f (t13, false) + f (t13, true) = 21 := by
          have := hf_sum t13; rw [hz13] at this; exact this
        rcases r13 <;> rcases r14 <;> simp at hr_ne <;> omega
      · have hsub : W ⊆ (Finset.Icc 5 14).erase 14 := Finset.subset_erase.mpr ⟨hsub14, h14⟩
        exact (Finset.card_le_card hsub).trans (by decide : ((Finset.Icc 5 14).erase 14).card ≤ 9)
    · have hsub : W ⊆ (Finset.Icc 5 14).erase 13 := Finset.subset_erase.mpr ⟨hsub14, h13⟩
      exact (Finset.card_le_card hsub).trans (by decide : ((Finset.Icc 5 14).erase 13).card ≤ 9)
  · have hT2_eq : T2.card = 3 := by omega
    have hT01 : (T1 ∪ T0).card = 3 := by
      have hd : Disjoint T1 T0 := by
        rw [Finset.disjoint_left]; intro t h1 h0
        simp only [T1, T0, Finset.mem_filter] at h1 h0; omega
      rw [Finset.card_union_of_disjoint hd]; omega
    let bigT := T1 ∪ T0
    let Wbig := W ∩ Finset.Icc 11 14
    let Wsmall := W ∩ Finset.Icc 5 10
    have hW_split : W.card = Wsmall.card + Wbig.card := by
      have hd : Disjoint Wsmall Wbig := by
        rw [Finset.disjoint_left]; intro w hs hb
        simp only [Wsmall, Wbig, Finset.mem_inter, Finset.mem_Icc] at hs hb; omega
      have hu : W = Wsmall ∪ Wbig := by
        ext w
        simp only [Wsmall, Wbig, Finset.mem_union, Finset.mem_inter, Finset.mem_Icc]
        constructor
        · intro hw
          have hi := Finset.mem_Icc.mp (hsub14 hw)
          rcases le_or_gt w 10 with hw10 | hw11
          · exact Or.inl ⟨hw, hi.1, hw10⟩
          · exact Or.inr ⟨hw, hw11, hi.2⟩
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      rw [hu, Finset.card_union_of_disjoint hd]
    have hsmall_le : Wsmall.card ≤ 6 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide : (Finset.Icc 5 10).card ≤ 6)
    have hbig_le : Wbig.card ≤ 3 := by
      let hit : Fin 6 → Finset ℕ := fun t ↦
        ({f (t, false), f (t, true)} : Finset ℕ) ∩ Finset.Icc 11 14
      have hhit_le : ∀ t ∈ bigT, (hit t).card ≤ 1 := by
        intro t _
        have hsum_t := hf_sum t
        have hzt := hzle' t
        by_contra hgt
        have hcard_pair_le : ({f (t, false), f (t, true)} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        have hhit_le2 : (hit t).card ≤ ({f (t, false), f (t, true)} : Finset ℕ).card :=
          Finset.card_le_card Finset.inter_subset_left
        have h2 : (hit t).card = 2 := by omega
        have hmem_f : f (t, false) ∈ hit t ∧ f (t, true) ∈ hit t := by
          by_cases hne : f (t, false) = f (t, true)
          · exfalso
            have hc1 : ({f (t, false), f (t, true)} : Finset ℕ).card ≤ 1 := by rw [hne]; simp
            omega
          · have hcard2 : ({f (t, false), f (t, true)} : Finset ℕ).card = 2 := Finset.card_pair hne
            have hsub2 : hit t = {f (t, false), f (t, true)} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            rw [hsub2]
            exact ⟨by simp, by simp⟩
        have h11a : 11 ≤ f (t, false) := (Finset.mem_Icc.mp (Finset.mem_inter.mp hmem_f.1).2).1
        have h11b : 11 ≤ f (t, true) := (Finset.mem_Icc.mp (Finset.mem_inter.mp hmem_f.2).2).1
        omega
      have hWbig_sub : Wbig ⊆ bigT.biUnion hit := by
        intro w hw
        obtain ⟨hwW, hw11⟩ := Finset.mem_inter.mp hw
        rw [hW_eq, Finset.mem_image] at hwW
        obtain ⟨⟨t, r⟩, -, rfl⟩ := hwW
        have ht_not2 : t ∉ T2 := by
          intro ht2
          have hz2 : z t = 2 := (Finset.mem_filter.mp ht2).2
          have hb := (hf_bounds (t, r)).2
          dsimp only at hb
          have hw11' := (Finset.mem_Icc.mp hw11).1
          omega
        have ht_big : t ∈ bigT := by
          have hzt := hzle' t
          simp only [bigT, T1, T0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and] at ht_not2
          omega
        refine Finset.mem_biUnion.mpr ⟨t, ht_big, Finset.mem_inter.mpr ⟨?_, hw11⟩⟩
        rcases r <;> simp
      calc
        Wbig.card ≤ (bigT.biUnion hit).card := Finset.card_le_card hWbig_sub
        _ ≤ ∑ t ∈ bigT, (hit t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ bigT, 1 := Finset.sum_le_sum hhit_le
        _ = 3 := by simp [bigT, hT01]
    omega

end QuinaryLineAnalysis

/-! ### 3. `Case 2` (`∃ t, 3 ≤ z t`): `k = 1` general bound and kernel-checked `k ≥ 2` evaluator -/

section QuinaryCaseTwo

private def w5Nat (x : ℕ) : ℕ :=
  let r := x % 5
  if r ≤ 2 then r else 5 - r

private lemma w5Nat_eq_leeWeight (m : ℕ) : w5Nat m = ZMod.leeWeight (m : ZMod 5) := by
  rw [ZMod.leeWeight_def, ZMod.val_natCast]
  dsimp [w5Nat]
  have hm : m % 5 < 5 := Nat.mod_lt m (by decide)
  split_ifs <;> omega

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortNatList xs)

private lemma length_insertSorted (x : ℕ) (l : List ℕ) :
    (insertSorted x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    dsimp [insertSorted]
    split_ifs <;> simp [ih]

private lemma length_sortNatList (l : List ℕ) : (sortNatList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortNatList, length_insertSorted, ih]

private lemma mem_insertSorted (x a : ℕ) (l : List ℕ) :
    a ∈ insertSorted x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    dsimp [insertSorted]
    split_ifs
    · simp
    · simp [ih, or_left_comm]

private lemma mem_sortNatList (a : ℕ) (l : List ℕ) : a ∈ sortNatList l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortNatList]
  | cons x xs ih => simp [sortNatList, mem_insertSorted, ih]

private lemma pairwise_insertSorted {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSorted x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    dsimp [insertSorted]
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hxy
        · exact hxy.trans ((List.pairwise_cons.mp hl).1 z hzs), hl⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih (List.pairwise_cons.mp hl).2⟩
      rw [mem_insertSorted] at hz
      rcases hz with rfl | hzs
      · omega
      · exact (List.pairwise_cons.mp hl).1 z hzs

private lemma pairwise_sortNatList (l : List ℕ) : (sortNatList l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortNatList]
  | cons x xs ih => exact pairwise_insertSorted ih

private lemma sum_map_insertSorted (f : ℕ → ℕ) (x : ℕ) (l : List ℕ) :
    ((insertSorted x l).map f).sum = f x + (l.map f).sum := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    dsimp [insertSorted]
    split_ifs
    · simp
    · simp [ih, add_left_comm]

private lemma sum_map_sortNatList (f : ℕ → ℕ) (l : List ℕ) :
    ((sortNatList l).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp [sortNatList]
  | cons x xs ih => simp [sortNatList, sum_map_insertSorted, ih]

private lemma sum_fin_eq_sum_map_finRange :
    ∀ (n : ℕ) (f : Fin n → ℕ), ∑ i : Fin n, f i = ((List.finRange n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, sum_fin_eq_sum_map_finRange n (fun i ↦ f i.succ)]

private def boundedLists (lo m hi : ℕ) : List (List ℕ) :=
  match m with
  | 0 => [[]]
  | m + 1 =>
    ((List.range hi).filter fun x ↦ decide (lo ≤ x)).flatMap
      fun x ↦ (boundedLists x m hi).map (x :: ·)

private lemma mem_boundedLists :
    ∀ (m lo hi : ℕ) (L : List ℕ),
      L.length = m → L.Pairwise (· ≤ ·) → (∀ x ∈ L, lo ≤ x ∧ x < hi) →
      L ∈ boundedLists lo m hi
  | 0, _, _, [], _, _, _ => by simp [boundedLists]
  | 0, _, _, _ :: _, hlen, _, _ => by simp at hlen
  | m + 1, _, _, [], hlen, _, _ => by simp at hlen
  | m + 1, lo, hi, x :: xs, hlen, hpw, hbd => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    obtain ⟨hx_pw, hxs_pw⟩ := List.pairwise_cons.mp hpw
    have hx_bd := hbd x (List.mem_cons_self)
    have hxs_bd : ∀ y ∈ xs, x ≤ y ∧ y < hi := fun y hy ↦
      ⟨hx_pw y hy, (hbd y (List.mem_cons_of_mem x hy)).2⟩
    have hxs_mem := mem_boundedLists m x hi xs hlen hxs_pw hxs_bd
    simp only [boundedLists, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_map]
    exact ⟨x, ⟨hx_bd.2, hx_bd.1⟩, xs, hxs_mem, rfl⟩

private def evalCode (n k p aNat cNat : ℕ) (L : List ℕ) : ℕ :=
  let s0 := if cNat = 0 then 0 else if cNat = 1 then p + 2 * (n - k - p) else 2 * p + (n - k - p)
  s0 + w5Nat aNat + (L.map fun x ↦ w5Nat (aNat * (x / 5 + 1) + cNat * (x % 5))).sum

private def insertUniq (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: xs => if a = x then x :: xs else x :: insertUniq a xs

private lemma mem_insertUniq_self (a : ℕ) (l : List ℕ) : a ∈ insertUniq a l := by
  induction l with
  | nil => simp [insertUniq]
  | cons x xs ih =>
    dsimp [insertUniq]
    split_ifs with h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem x ih

private lemma mem_insertUniq_of_mem {a b : ℕ} {l : List ℕ} (hb : b ∈ l) :
    b ∈ insertUniq a l := by
  induction l with
  | nil => cases hb
  | cons x xs ih =>
    dsimp [insertUniq]
    split_ifs
    · exact hb
    · rcases List.mem_cons.mp hb with rfl | hbs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih hbs)

private def pairs12 : List (ℕ × ℕ) :=
  [(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1),
   (0, 2), (1, 2), (2, 2), (3, 2), (4, 2)]

private def distinctCount (n k p : ℕ) (L : List ℕ) : ℕ :=
  (pairs12.foldl (fun acc ac ↦ insertUniq (evalCode n k p ac.1 ac.2 L) acc) []).length

private lemma card_image_pairs12_le (g : ℕ × ℕ → ℕ) (B : ℕ)
    (hacc : (pairs12.foldl (fun acc ac ↦ insertUniq (g ac) acc) []).length ≤ B) :
    (pairs12.toFinset.image g).card ≤ B := by
  have hmem_fold : ∀ (l : List (ℕ × ℕ)) (init : List ℕ) (x : ℕ),
      (x ∈ init ∨ ∃ ac ∈ l, g ac = x) →
      x ∈ l.foldl (fun acc ac ↦ insertUniq (g ac) acc) init := by
    intro l
    induction l with
    | nil =>
      intro init x hx
      rcases hx with hx | ⟨ac, hac, _⟩
      · exact hx
      · cases hac
    | cons y ys ih =>
      intro init x hx
      rw [List.foldl_cons]
      refine ih (insertUniq (g y) init) x ?_
      rcases hx with hx | ⟨ac, hac, rfl⟩
      · exact Or.inl (mem_insertUniq_of_mem hx)
      · rcases List.mem_cons.mp hac with rfl | hac'
        · exact Or.inl (mem_insertUniq_self (g ac) init)
        · exact Or.inr ⟨ac, hac', rfl⟩
  have hsub : pairs12.toFinset.image g ⊆
      (pairs12.foldl (fun acc ac ↦ insertUniq (g ac) acc) []).toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨ac, hac, rfl⟩ := hx
    rw [List.mem_toFinset] at hac ⊢
    exact hmem_fold pairs12 [] (g ac) (Or.inr ⟨ac, hac, rfl⟩)
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hacc)

private lemma check_five_two :
    (List.range 4).all (fun p ↦
      (boundedLists 0 1 10).all (fun L ↦ decide (distinctCount 5 2 p L ≤ 8))) = true := by
  decide

private lemma check_six_two :
    (List.range 5).all (fun p ↦
      (boundedLists 0 1 10).all (fun L ↦ decide (distinctCount 6 2 p L ≤ 9))) = true := by
  decide

private lemma check_six_three :
    (List.range 4).all (fun p ↦
      (boundedLists 0 2 10).all (fun L ↦ decide (distinctCount 6 3 p L ≤ 9))) = true := by
  decide

private lemma check_seven_two :
    (List.range 6).all (fun p ↦
      (boundedLists 0 1 10).all (fun L ↦ decide (distinctCount 7 2 p L ≤ 9))) = true := by
  decide

private lemma check_seven_three :
    (List.range 5).all (fun p ↦
      (boundedLists 0 2 10).all (fun L ↦ decide (distinctCount 7 3 p L ≤ 9))) = true := by
  decide

private lemma check_seven_four_0 :
    (boundedLists 0 3 10).all (fun L ↦ decide (distinctCount 7 4 0 L ≤ 9)) = true := by
  decide

private lemma check_seven_four_1 :
    (boundedLists 0 3 10).all (fun L ↦ decide (distinctCount 7 4 1 L ≤ 9)) = true := by
  decide

private lemma check_seven_four_2 :
    (boundedLists 0 3 10).all (fun L ↦ decide (distinctCount 7 4 2 L ≤ 9)) = true := by
  decide

private lemma check_seven_four_3 :
    (boundedLists 0 3 10).all (fun L ↦ decide (distinctCount 7 4 3 L ≤ 9)) = true := by
  decide

private lemma check_seven_four :
    (List.range 4).all (fun p ↦
      (boundedLists 0 3 10).all (fun L ↦ decide (distinctCount 7 4 p L ≤ 9))) = true := by
  have h0 := check_seven_four_0
  have h1 := check_seven_four_1
  have h2 := check_seven_four_2
  have h3 := check_seven_four_3
  simp [List.range_succ, List.all_cons, h0, h1, h2, h3]

private lemma distinctCount_le_of_check {n k r m B : ℕ} (hr : n - k + 1 = r) (hm : k - 1 = m)
    (hcheck : (List.range r).all (fun p ↦
      (boundedLists 0 m 10).all (fun L ↦ decide (distinctCount n k p L ≤ B))) = true)
    {p : ℕ} (hp : p ≤ n - k) {L : List ℕ}
    (hLmem : L ∈ boundedLists 0 (k - 1) 10) :
    distinctCount n k p L ≤ B := by
  rw [hm] at hLmem
  rw [List.all_eq_true] at hcheck
  have hL := hcheck p (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at hL
  exact decide_eq_true_eq.mp (hL L hLmem)

private lemma sign_normalize_zmod5 (x : ZMod 5) (hx : x ≠ 0) :
    let s : ZMod 5 := if x.val ≤ 2 then 1 else -1
    (s = 1 ∨ s = -1) ∧ 1 ≤ (s * x).val ∧ (s * x).val ≤ 2 := by
  revert x hx; decide

private lemma leeWeight_mul_sign {s : ZMod 5} (hs : s = 1 ∨ s = -1) (x : ZMod 5) :
    ZMod.leeWeight (s * x) = ZMod.leeWeight x := by
  rcases hs with rfl | rfl
  · simp
  · rw [neg_one_mul, ZMod.leeWeight_neg]

private lemma zmod5_pairs12_eq_Q12 :
    ∀ q ∈ Q12, (q.1.val, q.2.val) ∈ pairs12 := by
  decide

private lemma case2_card_le {n B : ℕ} {v0 v1 : Fin n → ZMod 5}
    (hfull : ∀ j : Fin n, v0 j ≠ 0 ∨ v1 j ≠ 0)
    (hv0_ne : v0 ≠ 0)
    (hz_ge : 3 ≤ (Finset.univ.filter fun j ↦ v0 j = 0).card)
    (hB8 : 8 ≤ B)
    (hchk : ∀ (k : ℕ), 2 ≤ k → k ≤ n - 3 →
      ∀ (p : ℕ), p ≤ n - k → ∀ L ∈ boundedLists 0 (k - 1) 10, distinctCount n k p L ≤ B) :
    (Q12.image fun q ↦ leeNorm (q.1 • v0 + q.2 • v1)).card ≤ B := by
  let S0 : Finset (Fin n) := Finset.univ.filter fun j ↦ v0 j = 0
  let S1 : Finset (Fin n) := Finset.univ.filter fun j ↦ v0 j ≠ 0
  have hpart_disj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro j h0 h1
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hpart_univ : Finset.univ = S0 ∪ S1 := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S0, S1]
    exact eq_or_ne (v0 j) 0
  have hS01_sum : S0.card + S1.card = n := by
    have h := congrArg Finset.card hpart_univ
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hpart_disj] at h
    exact h.symm
  have hS1_pos : 0 < S1.card := by
    rw [Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv0_ne; ext j
    by_contra hj
    have hjS1 : j ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hemp] at hjS1
    cases hjS1
  rcases Nat.eq_or_lt_of_le hS1_pos with hS1_one | hS1_ge2
  · obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp hS1_one.symm
    let A1 : ℕ := ∑ j ∈ S0, ZMod.leeWeight (v1 j)
    let A2 : ℕ := ∑ j ∈ S0, ZMod.leeWeight (2 * v1 j)
    have hsub : Q12.image (fun q ↦ leeNorm (q.1 • v0 + q.2 • v1)) ⊆
        {1, 2} ∪ {A1, A1 + 1, A1 + 2} ∪ {A2, A2 + 1, A2 + 2} := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨q, hqQ, rfl⟩ := hw
      have hsplit : leeNorm (q.1 • v0 + q.2 • v1) =
          (∑ j ∈ S0, ZMod.leeWeight (q.2 * v1 j)) +
            ZMod.leeWeight (q.1 * v0 j0 + q.2 * v1 j0) := by
        rw [leeNorm_def, hpart_univ, Finset.sum_union hpart_disj, hj0_eq, Finset.sum_singleton]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : v0 j = 0 := (Finset.mem_filter.mp hj).2
        simp [hj0]
      rw [hsplit]
      have hq_cases : (q.2 = 0 ∧ (q.1 = 1 ∨ q.1 = 2)) ∨ q.2 = 1 ∨ q.2 = 2 :=
        (Finset.mem_filter.mp hqQ).2
      have hv0j0 : v0 j0 ≠ 0 := by
        have : j0 ∈ S1 := by rw [hj0_eq]; exact Finset.mem_singleton_self j0
        exact (Finset.mem_filter.mp this).2
      rcases hq_cases with ⟨hq2, hq1⟩ | hq2 | hq2
      · have hzero : ∑ j ∈ S0, ZMod.leeWeight ((0 : ZMod 5) * v1 j) = 0 := by simp
        rw [hq2, hzero, zero_add, zero_mul, add_zero]
        have hnz : q.1 * v0 j0 ≠ 0 := by
          rcases hq1 with h1 | h1 <;> rw [h1] <;> exact mul_ne_zero (by decide) hv0j0
        have hw1 := one_le_leeWeight_of_ne_zero_zmod5 hnz
        have hw2 := leeWeight_le_two_zmod5 (q.1 * v0 j0)
        have hval : ZMod.leeWeight (q.1 * v0 j0) = 1 ∨ ZMod.leeWeight (q.1 * v0 j0) = 2 := by
          omega
        rcases hval with h | h <;> simp [h]
      · have hs : ∑ j ∈ S0, ZMod.leeWeight ((1 : ZMod 5) * v1 j) = A1 := by simp [A1]
        rw [hq2, hs]
        have hw2 := leeWeight_le_two_zmod5 (q.1 * v0 j0 + 1 * v1 j0)
        interval_cases ZMod.leeWeight (q.1 * v0 j0 + 1 * v1 j0) <;> simp
      · have hs : ∑ j ∈ S0, ZMod.leeWeight ((2 : ZMod 5) * v1 j) = A2 := rfl
        rw [hq2, hs]
        have hw2 := leeWeight_le_two_zmod5 (q.1 * v0 j0 + 2 * v1 j0)
        interval_cases ZMod.leeWeight (q.1 * v0 j0 + 2 * v1 j0) <;> simp
    have hcard8 : ({1, 2} ∪ {A1, A1 + 1, A1 + 2} ∪ {A2, A2 + 1, A2 + 2} : Finset ℕ).card ≤ 8 := by
      have c1 : ({1, 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      have c2 : ({A1, A1 + 1, A1 + 2} : Finset ℕ).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      have c3 : ({A2, A2 + 1, A2 + 2} : Finset ℕ).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add c1 c2)) c3)
    exact ((Finset.card_le_card hsub).trans hcard8).trans hB8
  · set k := S1.card
    have hk2 : 2 ≤ k := hS1_ge2
    have hkz : k ≤ n - 3 := by
      have : 3 ≤ S0.card := hz_ge
      omega
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hS1_pos
    have hv0j0 : v0 j0 ≠ 0 := (Finset.mem_filter.mp hj0).2
    let α : ZMod 5 := (v0 j0)⁻¹
    let v0' : Fin n → ZMod 5 := α • v0
    let v1' : Fin n → ZMod 5 := v1 - (v1 j0) • v0'
    have hα : α ≠ 0 := inv_ne_zero hv0j0
    have hv0'_j0 : v0' j0 = 1 := by simp [v0', α, inv_mul_cancel₀ hv0j0]
    have hv1'_j0 : v1' j0 = 0 := by simp [v1', hv0'_j0]
    have hv0'_S0 : ∀ j ∈ S0, v0' j = 0 := fun j hj ↦ by
      simp [v0', (Finset.mem_filter.mp hj).2]
    have hv1'_S0 : ∀ j ∈ S0, v1' j = v1 j := fun j hj ↦ by
      simp [v1', hv0'_S0 j hj]
    have hv1'_S0_ne : ∀ j ∈ S0, v1' j ≠ 0 := fun j hj ↦ by
      rw [hv1'_S0 j hj]
      rcases hfull j with h | h
      · exact absurd (Finset.mem_filter.mp hj).2 h
      · exact h
    have hv0'_S1 : ∀ j ∈ S1, v0' j ≠ 0 := fun j hj ↦ by
      simp [v0', hα, (Finset.mem_filter.mp hj).2]
    let S0_1 := S0.filter fun j ↦ ZMod.leeWeight (v1' j) = 1
    let p : ℕ := S0_1.card
    have hp_le : p ≤ n - k := by
      have h1 : p ≤ S0.card := Finset.card_filter_le _ _
      omega
    let S1' := S1.erase j0
    have hS1'_card : S1'.card = k - 1 := Finset.card_erase_of_mem hj0
    let sgn : Fin n → ZMod 5 := fun j ↦ if (v0' j).val ≤ 2 then 1 else -1
    let b : Fin n → ZMod 5 := fun j ↦ sgn j * v0' j
    let d : Fin n → ZMod 5 := fun j ↦ sgn j * v1' j
    let code : Fin n → ℕ := fun j ↦ ((b j).val - 1) * 5 + (d j).val
    let e : S1' ≃ Fin (k - 1) := S1'.equivFin.trans (finCongr hS1'_card)
    let rawL : List ℕ := (List.finRange (k - 1)).map fun i ↦ code (e.symm i).1
    let L : List ℕ := sortNatList rawL
    have hL_mem : L ∈ boundedLists 0 (k - 1) 10 := by
      refine mem_boundedLists (k - 1) 0 10 L ?_ (pairwise_sortNatList rawL) ?_
      · simp [L, length_sortNatList, rawL]
      · intro x hx
        rw [mem_sortNatList, List.mem_map] at hx
        obtain ⟨i, -, rfl⟩ := hx
        have hjS1' : (e.symm i).1 ∈ S1' := (e.symm i).2
        have hjS1 : (e.symm i).1 ∈ S1 := Finset.mem_of_mem_erase hjS1'
        have hsn := sign_normalize_zmod5 (v0' (e.symm i).1) (hv0'_S1 _ hjS1)
        have hb_le : (b (e.symm i).1).val ≤ 2 := hsn.2.2
        have hd_lt : (d (e.symm i).1).val < 5 := ZMod.val_lt _
        exact ⟨Nat.zero_le _, by dsimp [code]; omega⟩
    have hS0_eval : ∀ c : ZMod 5, (c = 0 ∨ c = 1 ∨ c = 2) →
        (∑ j ∈ S0, ZMod.leeWeight (c * v1' j)) =
          if c.val = 0 then 0 else
            if c.val = 1 then p + 2 * (n - k - p) else 2 * p + (n - k - p) := by
      intro c hc
      let S0_2 := S0.filter fun j ↦ ¬ZMod.leeWeight (v1' j) = 1
      have hS0_disj : Disjoint S0_1 S0_2 := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hS0_union : S0 = S0_1 ∪ S0_2 := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, S0_1, S0_2]
        tauto
      have hS02_card : S0_2.card = n - k - p := by
        have hs := congrArg Finset.card hS0_union
        rw [Finset.card_union_of_disjoint hS0_disj] at hs
        change S0.card = p + S0_2.card at hs
        omega
      have hv2 : ∀ j ∈ S0_2, ZMod.leeWeight (v1' j) = 2 := by
        intro j hj
        have hmem := (Finset.mem_filter.mp hj).1
        have hne1 : ZMod.leeWeight (v1' j) ≠ 1 := (Finset.mem_filter.mp hj).2
        have h1 := one_le_leeWeight_of_ne_zero_zmod5 (hv1'_S0_ne j hmem)
        have h2 := leeWeight_le_two_zmod5 (v1' j)
        omega
      rcases hc with rfl | rfl | rfl
      · simp
      · have h1sum : ∑ j ∈ S0_1, ZMod.leeWeight ((1 : ZMod 5) * v1' j) = p := by
          calc
            ∑ j ∈ S0_1, ZMod.leeWeight ((1 : ZMod 5) * v1' j)
              = ∑ _j ∈ S0_1, 1 := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  simpa using (Finset.mem_filter.mp hj).2
            _ = p := by simp [p]
        have h2sum : ∑ j ∈ S0_2, ZMod.leeWeight ((1 : ZMod 5) * v1' j) = 2 * (n - k - p) := by
          calc
            ∑ j ∈ S0_2, ZMod.leeWeight ((1 : ZMod 5) * v1' j)
              = ∑ _j ∈ S0_2, 2 := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  simpa using hv2 j hj
            _ = 2 * (n - k - p) := by simp [hS02_card, mul_comm]
        rw [hS0_union, Finset.sum_union hS0_disj, h1sum, h2sum]
        rfl
      · have h1sum : ∑ j ∈ S0_1, ZMod.leeWeight ((2 : ZMod 5) * v1' j) = 2 * p := by
          calc
            ∑ j ∈ S0_1, ZMod.leeWeight ((2 : ZMod 5) * v1' j)
              = ∑ _j ∈ S0_1, 2 := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hjS0 := (Finset.mem_filter.mp hj).1
                  have hj1 : ZMod.leeWeight (v1' j) = 1 := (Finset.mem_filter.mp hj).2
                  have hadd := leeWeight_add_two_mul (v1' j)
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hv1'_S0_ne j hjS0)] at hadd
                  omega
            _ = 2 * p := by simp [p, mul_comm]
        have h2sum : ∑ j ∈ S0_2, ZMod.leeWeight ((2 : ZMod 5) * v1' j) = n - k - p := by
          calc
            ∑ j ∈ S0_2, ZMod.leeWeight ((2 : ZMod 5) * v1' j)
              = ∑ _j ∈ S0_2, 1 := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hjS0 := (Finset.mem_filter.mp hj).1
                  have hj2 := hv2 j hj
                  have hadd := leeWeight_add_two_mul (v1' j)
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hv1'_S0_ne j hjS0)] at hadd
                  omega
            _ = n - k - p := by simp [hS02_card]
        rw [hS0_union, Finset.sum_union hS0_disj, h1sum, h2sum]
        rfl
    have hS1'_eval : ∀ a c : ZMod 5,
        (∑ j ∈ S1', ZMod.leeWeight (a * v0' j + c * v1' j)) =
          (L.map fun x ↦ w5Nat (a.val * (x / 5 + 1) + c.val * (x % 5))).sum := by
      intro a c
      let hfn : ℕ → ℕ := fun x ↦ w5Nat (a.val * (x / 5 + 1) + c.val * (x % 5))
      have hterm : ∀ j ∈ S1', ZMod.leeWeight (a * v0' j + c * v1' j) = hfn (code j) := by
        intro j hj
        have hjS1 := Finset.mem_of_mem_erase hj
        have hsn := sign_normalize_zmod5 (v0' j) (hv0'_S1 j hjS1)
        have hb1 : 1 ≤ (b j).val := hsn.2.1
        have hb2 : (b j).val ≤ 2 := hsn.2.2
        have hd5 : (d j).val < 5 := ZMod.val_lt _
        have hdiv : code j / 5 + 1 = (b j).val := by dsimp [code]; omega
        have hmod : code j % 5 = (d j).val := by dsimp [code]; omega
        have hcast : ((a.val * (code j / 5 + 1) + c.val * (code j % 5) : ℕ) : ZMod 5) =
            a * b j + c * d j := by
          rw [hdiv, hmod]
          push_cast
          simp only [ZMod.natCast_zmod_val]
        have hlin : a * b j + c * d j = sgn j * (a * v0' j + c * v1' j) := by
          dsimp [b, d]; ring
        rw [show hfn (code j) = ZMod.leeWeight (a * b j + c * d j) by
          dsimp [hfn]; rw [w5Nat_eq_leeWeight, hcast]]
        rw [hlin, leeWeight_mul_sign hsn.1]
      calc
        ∑ j ∈ S1', ZMod.leeWeight (a * v0' j + c * v1' j)
          = ∑ j ∈ S1', hfn (code j) := Finset.sum_congr rfl hterm
        _ = ∑ j : S1', hfn (code j.1) := (Finset.sum_coe_sort S1' (fun j ↦ hfn (code j))).symm
        _ = ∑ i : Fin (k - 1), hfn (code (e.symm i).1) :=
            (Equiv.sum_comp e.symm (fun j : S1' ↦ hfn (code j.1))).symm
        _ = ((rawL.map hfn)).sum := by
            rw [sum_fin_eq_sum_map_finRange]
            simp only [rawL, List.map_map, Function.comp_def]
        _ = (L.map hfn).sum := (sum_map_sortNatList hfn rawL).symm
    have himg_sub : Q12.image (fun q ↦ leeNorm (q.1 • v0 + q.2 • v1)) ⊆
        pairs12.toFinset.image (fun ac ↦ evalCode n k p ac.1 ac.2 L) := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨q, hqQ, rfl⟩ := hw
      let q' : ZMod 5 × ZMod 5 := (q.1 * v0 j0 + q.2 * v1 j0, q.2)
      have hvec : q.1 • v0 + q.2 • v1 = q'.1 • v0' + q'.2 • v1' := by
        ext j
        have hlin : q'.1 * v0' j + q'.2 * v1' j = q.1 * v0 j + q.2 * v1 j := by
          dsimp [q', v0', v1', α]
          have hinv : v0 j0 * (v0 j0)⁻¹ = 1 := mul_inv_cancel₀ hv0j0
          calc
            (q.1 * v0 j0 + q.2 * v1 j0) * ((v0 j0)⁻¹ * v0 j) +
                q.2 * (v1 j - v1 j0 * ((v0 j0)⁻¹ * v0 j))
              = q.1 * (v0 j0 * (v0 j0)⁻¹) * v0 j + q.2 * v1 j := by ring
            _ = q.1 * 1 * v0 j + q.2 * v1 j := by rw [hinv]
            _ = q.1 * v0 j + q.2 * v1 j := by ring
        simpa using hlin.symm
      have hq'Q : q' ∈ Q12 ∨ -q' ∈ Q12 := by
        refine mem_or_neg_mem_Q12 q' ?_
        intro h0
        have h20 : q'.2 = 0 := congrArg Prod.snd h0
        have h10 : q'.1 = 0 := congrArg Prod.fst h0
        have hq20 : q.2 = 0 := h20
        have hq_cases := (Finset.mem_filter.mp hqQ).2
        have hq1_ne : q.1 ≠ 0 := by
          rcases hq_cases with ⟨-, hq1⟩ | hq2 | hq2
          · rcases hq1 with h1 | h1 <;> rw [h1] <;> decide
          · rw [hq20] at hq2; exact absurd hq2 (by decide)
          · rw [hq20] at hq2; exact absurd hq2 (by decide)
        have hmul0 : q.1 * v0 j0 = 0 := by
          have h10' : q.1 * v0 j0 + q.2 * v1 j0 = 0 := h10
          rw [hq20, zero_mul, add_zero] at h10'
          exact h10'
        exact mul_ne_zero hq1_ne hv0j0 hmul0
      obtain ⟨r, hrQ, hr_eq⟩ : ∃ r ∈ Q12, leeNorm (q'.1 • v0' + q'.2 • v1') =
          leeNorm (r.1 • v0' + r.2 • v1') := by
        rcases hq'Q with h | h
        · exact ⟨q', h, rfl⟩
        · refine ⟨-q', h, ?_⟩
          rw [← leeNorm_neg (q'.1 • v0' + q'.2 • v1')]
          congr 1; ext j; simp; ring
      rw [hvec, hr_eq]
      rw [Finset.mem_image]
      refine ⟨(r.1.val, r.2.val), List.mem_toFinset.mpr (zmod5_pairs12_eq_Q12 r hrQ), ?_⟩
      have hsplit : leeNorm (r.1 • v0' + r.2 • v1') =
          (∑ j ∈ S0, ZMod.leeWeight (r.2 * v1' j)) +
            ZMod.leeWeight r.1 +
            (∑ j ∈ S1', ZMod.leeWeight (r.1 * v0' j + r.2 * v1' j)) := by
        have hS1_eq : S1 = insert j0 S1' := (Finset.insert_erase hj0).symm
        have hS1_sum : ∑ j ∈ S1, ZMod.leeWeight (r.1 * v0' j + r.2 * v1' j) =
            ZMod.leeWeight r.1 + ∑ j ∈ S1', ZMod.leeWeight (r.1 * v0' j + r.2 * v1' j) := by
          rw [hS1_eq, Finset.sum_insert (Finset.notMem_erase j0 S1)]
          simp [hv0'_j0, hv1'_j0, S1']
        rw [leeNorm_def, hpart_univ, Finset.sum_union hpart_disj]
        have hS0_sum : ∑ j ∈ S0, ZMod.leeWeight ((r.1 • v0' + r.2 • v1') j) =
            ∑ j ∈ S0, ZMod.leeWeight (r.2 * v1' j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [hv0'_S0 j hj]
        rw [hS0_sum]
        have hS1_sum' : ∑ j ∈ S1, ZMod.leeWeight ((r.1 • v0' + r.2 • v1') j) =
            ∑ j ∈ S1, ZMod.leeWeight (r.1 * v0' j + r.2 * v1' j) := rfl
        rw [hS1_sum', hS1_sum]
        ring
      have hr2_cases : r.2 = 0 ∨ r.2 = 1 ∨ r.2 = 2 := by
        rcases (Finset.mem_filter.mp hrQ).2 with ⟨h2, _⟩ | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h2)
      rw [hsplit, hS0_eval r.2 hr2_cases, hS1'_eval r.1 r.2]
      have hw5 : w5Nat r.1.val = ZMod.leeWeight r.1 := by
        rw [w5Nat_eq_leeWeight, ZMod.natCast_zmod_val]
      rw [← hw5]
      rfl
    have hBacc : distinctCount n k p L ≤ B := hchk k hk2 hkz p hp_le L hL_mem
    exact (Finset.card_le_card himg_sub).trans
      (card_image_pairs12_le (fun ac ↦ evalCode n k p ac.1 ac.2 L) B hBacc)

end QuinaryCaseTwo

/-! ### 4. Main `L_L(n, 2, 5)` theorems for `n = 5, 6, 7` -/

section QuinaryTableMain

private lemma quinary_dim2_weightSet_upper {n B : ℕ}
    (C : LinearCode (ZMod 5) (Fin n)) (hfull : C.IsFullLength)
    (hdim : Module.finrank (ZMod 5) C = 2)
    (hcase1 : ∀ b0 b1 : Fin n → ZMod 5,
      (∀ j : Fin n, b0 j ≠ 0 ∨ b1 j ≠ 0) →
      (∀ t : Fin 6, (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card ≤ 2) →
      (Finset.univ.image fun tb : Fin 6 × Bool ↦
        leeNorm ((if tb.2 then (2 : ZMod 5) else 1) • lineVec b0 b1 tb.1)).card ≤ B)
    (hB8 : 8 ≤ B)
    (hchk : ∀ k : ℕ, 2 ≤ k → k ≤ n - 3 →
      ∀ p : ℕ, p ≤ n - k → ∀ L ∈ boundedLists 0 (k - 1) 10, distinctCount n k p L ≤ B) :
    (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod 5))).ncard ≤ B := by
  let bas := Module.finBasisOfFinrankEq (ZMod 5) C hdim
  let b0 : Fin n → ZMod 5 := (bas 0).1
  let b1 : Fin n → ZMod 5 := (bas 1).1
  have hspan : ∀ x ∈ C, ∃ p : ZMod 5 × ZMod 5, x = p.1 • b0 + p.2 • b1 := by
    intro x hx
    let r := bas.repr ⟨x, hx⟩
    refine ⟨(r 0, r 1), ?_⟩
    have hsum := bas.sum_repr ⟨x, hx⟩
    rw [Fin.sum_univ_two] at hsum
    exact congrArg Subtype.val hsum.symm
  have hfull_b : ∀ j : Fin n, b0 j ≠ 0 ∨ b1 j ≠ 0 := by
    intro j
    by_contra h0
    push Not at h0
    obtain ⟨c, hcC, hcj⟩ := LinearCode.isFullLength_iff.mp hfull j
    obtain ⟨p, rfl⟩ := hspan c hcC
    exact hcj (by simp [h0.1, h0.2])
  have hlin_ind : ∀ p : ZMod 5 × ZMod 5, p.1 • b0 + p.2 • b1 = 0 → p = (0, 0) := by
    intro p hp
    have h0 : p.1 • bas 0 + p.2 • bas 1 = 0 := Subtype.ext hp
    have hrep : bas.repr (p.1 • bas 0 + p.2 • bas 1) = 0 := by rw [h0, map_zero]
    rw [map_add, map_smul, map_smul, bas.repr_self, bas.repr_self] at hrep
    have h0' : p.1 = 0 := by simpa using Finsupp.ext_iff.mp hrep 0
    have h1' : p.2 = 0 := by simpa using Finsupp.ext_iff.mp hrep 1
    exact Prod.ext h0' h1'
  by_cases hcase : ∀ t : Fin 6, (Finset.univ.filter fun j ↦ lineVec b0 b1 t j = 0).card ≤ 2
  · let W := Finset.univ.image fun tb : Fin 6 × Bool ↦
      leeNorm ((if tb.2 then (2 : ZMod 5) else 1) • lineVec b0 b1 tb.1)
    have hsub : weightSet ZMod.leeWeight (C : Set (Fin n → ZMod 5)) ⊆ (W : Set ℕ) := by
      intro d hd
      obtain ⟨c, hcC, hc0, rfl⟩ := mem_weightSet.mp hd
      obtain ⟨p, rfl⟩ := hspan c hcC
      have hp0 : p ≠ (0, 0) := by rintro rfl; exact hc0 (by simp)
      obtain ⟨t, r, htr⟩ := exists_lineCoeff_scale p hp0
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨(t, r), Finset.mem_univ _, ?_⟩
      rw [coordWeight_leeWeight]
      rcases htr with heq | heq
      · have hveq : (if r then (2 : ZMod 5) else 1) • lineVec b0 b1 t = p.1 • b0 + p.2 • b1 := by
          ext j
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only [lineVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at *
          rw [h1, h2]
          ring
        rw [hveq]
      · have hveq : (if r then (2 : ZMod 5) else 1) • lineVec b0 b1 t =
            -(p.1 • b0 + p.2 • b1) := by
          ext j
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only [lineVec, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at *
          rw [h1, h2]
          ring
        rw [hveq, leeNorm_neg]
    calc
      (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod 5))).ncard
        ≤ (W : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet W)
      _ = W.card := Set.ncard_coe_finset W
      _ ≤ B := hcase1 b0 b1 hfull_b hcase
  · push Not at hcase
    obtain ⟨t, hzt⟩ := hcase
    let i0 : Fin 6 := if t = 0 then 1 else 0
    have hti0 : t ≠ i0 := by
      dsimp [i0]
      split_ifs with h
      · subst h; decide
      · exact h
    let v0 := lineVec b0 b1 t
    let v1 := lineVec b0 b1 i0
    have hv0_ne : v0 ≠ 0 := fun h0 ↦ lineCoeff_ne_zero t (hlin_ind (lineCoeff t) h0)
    have hfull_v : ∀ j : Fin n, v0 j ≠ 0 ∨ v1 j ≠ 0 := by
      intro j
      by_contra h0
      push Not at h0
      obtain ⟨t', _, huniq⟩ := existsUnique_lineCoeff_dot_zero (b0 j) (b1 j) (hfull_b j)
      have ht1 : t = t' := huniq t h0.1
      have ht2 : i0 = t' := huniq i0 h0.2
      exact hti0 (ht1.trans ht2.symm)
    have hsub : weightSet ZMod.leeWeight (C : Set (Fin n → ZMod 5)) ⊆
        (Q12.image fun q ↦ leeNorm (q.1 • v0 + q.2 • v1) : Set ℕ) := by
      intro w hw
      obtain ⟨c, hcC, hc0, rfl⟩ := mem_weightSet.mp hw
      obtain ⟨p, rfl⟩ := hspan c hcC
      have hp0 : p ≠ (0, 0) := by rintro rfl; exact hc0 (by simp)
      obtain ⟨q, hq1, hq2⟩ := exists_changeOfBasis_coeff t i0 hti0 p
      have hvec : p.1 • b0 + p.2 • b1 = q.1 • v0 + q.2 • v1 := by
        ext j
        dsimp only [v0, v1, lineVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rw [hq1, hq2]
        ring
      have hq0 : q ≠ (0, 0) := by
        rintro rfl
        apply hp0
        ext <;> simp [hq1, hq2]
      rw [Finset.mem_coe, Finset.mem_image]
      rcases mem_or_neg_mem_Q12 q hq0 with hqQ | hnqQ
      · refine ⟨q, hqQ, ?_⟩
        rw [coordWeight_leeWeight, hvec]
      · refine ⟨-q, hnqQ, ?_⟩
        rw [coordWeight_leeWeight, hvec, ← leeNorm_neg]
        congr 1; ext j; simp; ring
    have hz_ge : 3 ≤ (Finset.univ.filter fun j ↦ v0 j = 0).card := hzt
    have hcard_le := case2_card_le hfull_v hv0_ne hz_ge hB8 hchk
    calc
      (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod 5))).ncard
        ≤ (Q12.image fun q ↦ leeNorm (q.1 • v0 + q.2 • v1) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Q12.image fun q ↦ leeNorm (q.1 • v0 + q.2 • v1)).card := Set.ncard_coe_finset _
      _ ≤ B := hcard_le

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 5 2 = 8`. -/
theorem maxWeightSetCardAtLen_leeWeight_five_two_five :
    maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 5 2 = 8 := by
  obtain ⟨C, hfull, hdim, hcard⟩ := exists_leeCode_five_two_five
  have hub : ∀ D : LinearCode (ZMod 5) (Fin 5), D.IsFullLength →
      Module.finrank (ZMod 5) D = 2 →
      (weightSet ZMod.leeWeight (D : Set (Fin 5 → ZMod 5))).ncard ≤ 8 := by
    intro D hDf hDd
    refine quinary_dim2_weightSet_upper D hDf hDd
      (fun _ _ _ hz ↦ case1_five_two_five_le _ rfl hz) le_rfl ?_
    intro k hk2 hkz p hp L hL
    have hk_eq : k = 2 := by omega
    subst hk_eq
    exact distinctCount_le_of_check (by decide) (by decide) check_five_two hp hL
  rw [maxWeightSetCardAtLen_def]
  exact le_antisymm
    (csSup_le ⟨8, C, hfull, hdim, hcard⟩ fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd)
    (le_csSup ⟨8, fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd⟩ ⟨C, hfull, hdim, hcard⟩)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 6 2 = 9`. -/
theorem maxWeightSetCardAtLen_leeWeight_six_two_five :
    maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 6 2 = 9 := by
  obtain ⟨C, hfull, hdim, hcard⟩ := exists_leeCode_six_two_five
  have hub : ∀ D : LinearCode (ZMod 5) (Fin 6), D.IsFullLength →
      Module.finrank (ZMod 5) D = 2 →
      (weightSet ZMod.leeWeight (D : Set (Fin 6 → ZMod 5))).ncard ≤ 9 := by
    intro D hDf hDd
    refine quinary_dim2_weightSet_upper D hDf hDd
      (fun _ _ _ hz ↦ case1_six_two_five_le _ rfl hz) (by decide) ?_
    intro k hk2 hkz p hp L hL
    have hcases : k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl
    · exact distinctCount_le_of_check (by decide) (by decide) check_six_two hp hL
    · exact distinctCount_le_of_check (by decide) (by decide) check_six_three hp hL
  rw [maxWeightSetCardAtLen_def]
  exact le_antisymm
    (csSup_le ⟨9, C, hfull, hdim, hcard⟩ fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd)
    (le_csSup ⟨9, fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd⟩ ⟨C, hfull, hdim, hcard⟩)

/-- Table 4 entry: `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 7 2 = 9`. -/
theorem maxWeightSetCardAtLen_leeWeight_seven_two_five :
    maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 7 2 = 9 := by
  obtain ⟨C, hfull, hdim, hcard⟩ := exists_leeCode_seven_two_five
  have hub : ∀ D : LinearCode (ZMod 5) (Fin 7), D.IsFullLength →
      Module.finrank (ZMod 5) D = 2 →
      (weightSet ZMod.leeWeight (D : Set (Fin 7 → ZMod 5))).ncard ≤ 9 := by
    intro D hDf hDd
    refine quinary_dim2_weightSet_upper D hDf hDd
      (fun _ _ hfb hz ↦ case1_seven_two_five_le _ rfl (sum_zeroCounts_lines hfb) hz) (by decide) ?_
    intro k hk2 hkz p hp L hL
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact distinctCount_le_of_check (by decide) (by decide) check_seven_two hp hL
    · exact distinctCount_le_of_check (by decide) (by decide) check_seven_three hp hL
    · exact distinctCount_le_of_check (by decide) (by decide) check_seven_four hp hL
  rw [maxWeightSetCardAtLen_def]
  exact le_antisymm
    (csSup_le ⟨9, C, hfull, hdim, hcard⟩ fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd)
    (le_csSup ⟨9, fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd⟩ ⟨C, hfull, hdim, hcard⟩)

end QuinaryTableMain

end Papers.arxiv_2207_08031

end
