module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12371.ComponentDeterminant
public import Papers.arxiv_2210_12371.UpsetStructure
public import Papers.arxiv_2210_12371.UpsetTournaments
public import Papers.arxiv_2210_12371.SmallScoreClassifications
public import Papers.arxiv_2210_12371.TournamentBasics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Classification and Properties of Nonsingular Minimizers of `C₃` (`arXiv:2210.12371v1`)

This module formalizes Section 3 (main theorem and corollaries) of Matt Burnham, *Structure of
singular and nonsingular tournament matrices* (`arXiv:2210.12371v1`, `main.tex`), working under
standard Lean axioms on canonical `Digraph` and `Matrix` types.

## Main declarations

- `threeCycleCount_ge_card_sub_two_mul_div_three`,
  `threeCycleCount_ge_card_sub_two_mul_div_three_of_isTournamentMatrix`,
  `nonsingular_threeCycleCount_eq_iff`,
  `nonsingular_threeCycleCount_eq_iff_of_isTournamentMatrix`: lower bound and structural
  classification of nonsingular tournament matrices minimizing `C₃` for all finite orders `n : ℕ`
  (generalizing `n ≥ 3` in `thm:nonsingularextreme`, `main.tex`, lines 152–155, 342–385).
- `det_adjMatrix_eq_of_threeCycleCount_eq`, `det_adjMatrix_eq_one_or_neg_one_of_threeCycleCount_eq`,
  `det_eq_of_isTournamentMatrix_threeCycleCount_eq`,
  `det_eq_one_or_neg_one_of_isTournamentMatrix_threeCycleCount_eq`: exact determinant formula
  `det(M) = (-1)^{n % 3}` (equivalently `±1`) for nonsingular minimizers of `C₃` (unlabelled
  Corollary 1, `main.tex`, lines 387–395).
- `det_induce_adjMatrix_mem_range_signType_of_threeCycleCount_eq`,
  `det_induce_adjMatrix_eq_cases_of_threeCycleCount_eq`,
  `det_submatrix_mem_of_isTournamentMatrix_threeCycleCount_eq`: every subtournament matrix of a
  nonsingular minimizer of `C₃` has determinant in `{-1, 0, 1}` (unlabelled Corollary 2,
  `main.tex`, lines 399–404).
- `upsetOrder3Mat_nonsingular_minimizer`, `upsetOrder4Mat_nonsingular_minimizer`,
  `upsetOrder5MatA_nonsingular_minimizer`, `upsetOrder5MatB_nonsingular_minimizer`,
  `isEmpty_iso_upsetOrder5MatA_upsetOrder5MatB`, `threeCycleChain9Mat_rowSums`,
  `threeCycleChain9Mat_threeCycleCount`, `threeCycleChain9Mat_nonsingular_minimizer_not_TU`:
  explicit upset-block witnesses, non-isomorphism of `F₃` and `F₄`, and the `9 × 9`
  non-totally-unimodular nonsingular minimizer `F₁ → F₁ → F₁` (`main.tex`, lines 353–397).

## Source correspondence

- `main.tex`:
  - Lines 152–155, 342–385 (`thm:nonsingularextreme`):
    `threeCycleCount_ge_card_sub_two_mul_div_three`, `nonsingular_threeCycleCount_eq_iff`, and
    their `IsTournamentMatrix` counterparts.
  - Lines 387–395 (Corollary 1): `det_adjMatrix_eq_of_threeCycleCount_eq` and variants.
  - Lines 399–404 (Corollary 2): `det_induce_adjMatrix_mem_range_signType_of_threeCycleCount_eq`,
    `det_submatrix_mem_of_isTournamentMatrix_threeCycleCount_eq`, and variants.
  - Lines 353–397: `upsetOrder{3,4,5}Mat*_nonsingular_minimizer`,
    `isEmpty_iso_upsetOrder5MatA_upsetOrder5MatB`, `threeCycleChain9Mat_*`.

## Formalization notes

- Section 3 (`main.tex`, line 397) prints "Singular minimizers of `C₃` are not totally unimodular"
  where the context concerns nonsingular minimizers;
  `threeCycleChain9Mat_nonsingular_minimizer_not_TU` supplies the order-`9` nonsingular minimizer
  witness that is not totally unimodular.
-/

public section

namespace Papers.arxiv_2210_12371

open Matrix Finset

/-! ### 1. SCC Cardinality Accounting and Upset-Block Decomposition Helpers -/

private lemma card_scc_carrier_eq_card_finset {V : Type*} [Fintype V] {D : Digraph V}
    (K : D.SCC) [Fintype K.carrier] : Fintype.card K.carrier = K.finset.card :=
  (Fintype.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ K.mem_carrier.trans K.mem_finset.symm)).trans
    (Fintype.card_coe K.finset)

private lemma sum_card_scc_carrier {V : Type*} [Fintype V] {D : Digraph V}
    [Fintype D.SCC] [∀ K : D.SCC, Fintype K.carrier] :
    ∑ K : D.SCC, Fintype.card K.carrier = Fintype.card V := by
  calc ∑ K : D.SCC, Fintype.card K.carrier
      = ∑ K : D.SCC, K.finset.card :=
        Finset.sum_congr rfl fun K _ ↦ card_scc_carrier_eq_card_finset K
    _ = Fintype.card V := Digraph.SCC.sum_card_finset

private lemma card_scc_le_five_of_upset_and_card_eq {V : Type*} [Fintype V] {D : Digraph V}
    [Fintype D.SCC] [∀ K : D.SCC, Fintype K.carrier]
    (hup : ∀ K : D.SCC, IsUpsetTournament (D.induce K.carrier))
    (hk : Fintype.card D.SCC = Fintype.card V / 3) (K₀ : D.SCC) :
    3 ≤ Fintype.card K₀.carrier ∧ Fintype.card K₀.carrier ≤ 5 := by
  classical
  refine ⟨(hup K₀).three_le_card, ?_⟩
  have hsum : ∑ K : D.SCC, Fintype.card K.carrier = Fintype.card V := sum_card_scc_carrier
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset D.SCC)
    (fun K : D.SCC ↦ Fintype.card K.carrier) (Finset.mem_univ K₀)
  have hrest : 3 * (Fintype.card D.SCC - 1) ≤
      ∑ K ∈ Finset.univ.erase K₀, Fintype.card K.carrier := by
    calc 3 * (Fintype.card D.SCC - 1)
        = ∑ _ ∈ Finset.univ.erase K₀, 3 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ K₀),
            Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ Finset.univ.erase K₀, Fintype.card K.carrier :=
          Finset.sum_le_sum fun K _ ↦ (hup K).three_le_card
  have hpos : 1 ≤ Fintype.card D.SCC := Fintype.card_pos_iff.mpr ⟨K₀⟩
  omega

private lemma scc_exists_iso_upsetOrder_tu {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {K : D.SCC} [Fintype K.carrier]
    (hup : IsUpsetTournament (D.induce K.carrier)) (hle5 : Fintype.card K.carrier ≤ 5) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ),
      IsTournamentMatrix A ∧ A.IsTotallyUnimodular ∧
        Nonempty ((D.induce K.carrier).Iso (matrixToDigraph A)) ∧
        A.det = (-1 : ℤ) ^ (Fintype.card K.carrier - 3) := by
  have h3 := hup.three_le_card
  have hTK : (D.induce K.carrier).IsTournament := hD.induce K.carrier
  rcases (by omega : Fintype.card K.carrier = 3 ∨
      Fintype.card K.carrier = 4 ∨ Fintype.card K.carrier = 5) with hc3 | hc4 | hc5
  · have hseq : ∀ i : Fin 3, (D.induce K.carrier).sortedOutDegreeSeq (i.cast hc3.symm) = 1 :=
      fun i ↦ by
        have hcomp := congrFun (hup.sortedOutDegreeSeq_card_three hc3) i
        simp only [Function.comp_apply] at hcomp
        rw [hcomp]
        fin_cases i <;> rfl
    obtain ⟨φ⟩ := exists_iso_upsetOrder3Mat_of_sortedOutDegreeSeq hTK hc3 hseq
    exact ⟨3, upsetOrder3Mat, isTournamentMatrix_upsetOrder3Mat,
      isTotallyUnimodular_upsetOrder3Mat, ⟨φ⟩,
      by rw [det_upsetOrder3Mat, hc3]; norm_num⟩
  · have hseq : ∀ i : Fin 4,
        (D.induce K.carrier).sortedOutDegreeSeq (i.cast hc4.symm) = ![1, 1, 2, 2] i := fun i ↦ by
      have hcomp := congrFun (hup.sortedOutDegreeSeq_card_four hc4) i
      simpa [Function.comp_apply] using hcomp
    obtain ⟨φ⟩ := exists_iso_upsetOrder4Mat_of_sortedOutDegreeSeq hTK hc4 hseq
    exact ⟨4, upsetOrder4Mat, isTournamentMatrix_upsetOrder4Mat,
      isTotallyUnimodular_upsetOrder4Mat, ⟨φ⟩,
      by rw [det_upsetOrder4Mat, hc4]; norm_num⟩
  · have hseq : ∀ i : Fin 5,
        (D.induce K.carrier).sortedOutDegreeSeq (i.cast hc5.symm) = ![1, 1, 2, 3, 3] i :=
      fun i ↦ by
        have hcomp := congrFun (hup.sortedOutDegreeSeq_card_five hc5) i
        simpa [Function.comp_apply] using hcomp
    rcases exists_iso_upsetOrder5Mat_of_sortedOutDegreeSeq hTK hc5 hseq with hφ | hφ
    · obtain ⟨φ⟩ := hφ
      exact ⟨5, upsetOrder5MatA, isTournamentMatrix_upsetOrder5MatA,
        isTotallyUnimodular_upsetOrder5MatA, ⟨φ⟩,
        by rw [det_upsetOrder5MatA, hc5]; norm_num⟩
    · obtain ⟨φ⟩ := hφ
      exact ⟨5, upsetOrder5MatB, isTournamentMatrix_upsetOrder5MatB,
        isTotallyUnimodular_upsetOrder5MatB, ⟨φ⟩,
        by rw [det_upsetOrder5MatB, hc5]; norm_num⟩

private lemma scc_det_eq_of_upset_le_five {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {K : D.SCC} [Fintype K.carrier] [DecidableEq K.carrier]
    (hup : IsUpsetTournament (D.induce K.carrier)) (hle5 : Fintype.card K.carrier ≤ 5)
    (R : Type*) [CommRing R] :
    ((D.induce K.carrier).adjMatrix R).det = (-1 : R) ^ (Fintype.card K.carrier - 3) := by
  obtain ⟨m, A, hA, _, ⟨φ⟩, hdet⟩ := scc_exists_iso_upsetOrder_tu hD hup hle5
  rw [det_adjMatrix_of_iso_matrixToDigraph hA φ R, ← (Int.castRingHom R).mapMatrix_apply,
    ← RingHom.map_det, hdet]
  simp

private lemma prod_neg_one_pow {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (-1 : R) ^ f i) = (-1 : R) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

private lemma prod_mem_range_signType {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ∈ Set.range (SignType.cast : SignType → R)) :
    (∏ i ∈ s, f i) ∈ Set.range (SignType.cast : SignType → R) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨sa, hsa⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨sb, hsb⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨sa * sb, ?_⟩
    rw [← hsa, ← hsb]
    cases sa <;> cases sb <;> simp

private lemma reflTransGen_induce_val {V : Type*} {D : Digraph V} {S : Set V} {a b : S}
    (h : Relation.ReflTransGen (D.induce S).Adj a b) : Relation.ReflTransGen D.Adj a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (Digraph.induce_adj.mp hbc)

/-! ### 2. Nonsingular Minimizers of `C₃` (`thm:nonsingularextreme`) -/

/-- **Main Theorem (`thm:nonsingularextreme`, lower bound, `main.tex:152-155, 342-349`)**:
every nonsingular tournament of any finite order `n : ℕ` over an integral domain `R` satisfies
`n - 2 * ⌊n / 3⌋ ≤ C₃(D)` (generalizing `n ≥ 3`). -/
theorem threeCycleCount_ge_card_sub_two_mul_div_three {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [IsDomain R] {D : Digraph V} (hD : D.IsTournament)
    (hdet : (D.adjMatrix R).det ≠ 0) :
    Fintype.card V - 2 * (Fintype.card V / 3) ≤ threeCycleCount D := by
  classical
  have _ : Fintype D.SCC := Fintype.ofSurjective D.toSCC D.toSCC_surjective
  have _ : ∀ K : D.SCC, Fintype K.carrier := fun K ↦ Fintype.ofFinite K.carrier
  have hscc3 := three_le_card_scc_of_det_adjMatrix_ne_zero hD R hdet
  have hsum_card : ∑ K : D.SCC, Fintype.card K.carrier = Fintype.card V := sum_card_scc_carrier
  have hK_le : 3 * Fintype.card D.SCC ≤ Fintype.card V := by
    calc 3 * Fintype.card D.SCC
        = ∑ _ : D.SCC, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ K : D.SCC, Fintype.card K.carrier := Finset.sum_le_sum fun K _ ↦ hscc3 K
      _ = Fintype.card V := hsum_card
  have hC3_K : ∀ K : D.SCC, Fintype.card K.carrier - 2 ≤ threeCycleCount (D.induce K.carrier) :=
    fun K ↦ threeCycleCount_ge_card_sub_two_of_isStronglyConnected
      (hD.induce K.carrier) (Digraph.isStronglyConnected_induce_scc K) (hscc3 K)
  have hsum_C3 : ∑ K : D.SCC, (Fintype.card K.carrier - 2) ≤ threeCycleCount D := by
    rw [threeCycleCount_eq_sum_scc]
    exact Finset.sum_le_sum fun K _ ↦ hC3_K K
  have hsum_split :
      (∑ K : D.SCC, (Fintype.card K.carrier - 2)) + 2 * Fintype.card D.SCC = Fintype.card V := by
    have hpt : ∑ K : D.SCC, (Fintype.card K.carrier - 2 + 2) = Fintype.card V := by
      rw [← hsum_card]
      exact Finset.sum_congr rfl fun K _ ↦ by have := hscc3 K; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hpt
    exact hpt
  omega

/-- **Main Theorem (`thm:nonsingularextreme`, lower bound, matrix form)** over any integral
domain `R` with `2 ≠ 0`, holding for all finite orders `n : ℕ` (generalizing `n ≥ 3`). -/
theorem threeCycleCount_ge_card_sub_two_mul_div_three_of_isTournamentMatrix {V R : Type*}
    [Fintype V] [DecidableEq V] [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R}
    (hM : IsTournamentMatrix M) (hdet : M.det ≠ 0) :
    Fintype.card V - 2 * (Fintype.card V / 3) ≤ threeCycleCount (matrixToDigraph M) :=
  threeCycleCount_ge_card_sub_two_mul_div_three (hM.isTournament_toDigraph h2)
    (by rwa [hM.adjMatrix_toDigraph])

/-- **Main Theorem (`thm:nonsingularextreme`, classification, `main.tex:152-155, 351-385`)**:
for a tournament `D` of any finite order `n : ℕ` (generalizing `n ≥ 3`) and an integral domain `R`,
`D` is nonsingular over `R` and achieves `C₃(D) = n - 2 * ⌊n / 3⌋` iff every SCC of `D` is an
upset tournament and `D` has `⌊n / 3⌋` SCCs. -/
theorem nonsingular_threeCycleCount_eq_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [IsDomain R] {D : Digraph V} (hD : D.IsTournament)
    [Fintype D.SCC] [∀ K : D.SCC, Fintype K.carrier] :
    ((D.adjMatrix R).det ≠ 0 ∧ threeCycleCount D = Fintype.card V - 2 * (Fintype.card V / 3)) ↔
      (∀ K : D.SCC, IsUpsetTournament (D.induce K.carrier)) ∧
        Fintype.card D.SCC = Fintype.card V / 3 := by
  constructor
  · rintro ⟨hdet, hC3⟩
    have hscc3 := three_le_card_scc_of_det_adjMatrix_ne_zero hD R hdet
    have hsum_card : ∑ K : D.SCC, Fintype.card K.carrier = Fintype.card V := sum_card_scc_carrier
    have hK_le : 3 * Fintype.card D.SCC ≤ Fintype.card V := by
      calc 3 * Fintype.card D.SCC
          = ∑ _ : D.SCC, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ K : D.SCC, Fintype.card K.carrier := Finset.sum_le_sum fun K _ ↦ hscc3 K
        _ = Fintype.card V := hsum_card
    have hC3_K : ∀ K : D.SCC, Fintype.card K.carrier - 2 ≤ threeCycleCount (D.induce K.carrier) :=
      fun K ↦ threeCycleCount_ge_card_sub_two_of_isStronglyConnected
        (hD.induce K.carrier) (Digraph.isStronglyConnected_induce_scc K) (hscc3 K)
    have hsum_split :
        (∑ K : D.SCC, (Fintype.card K.carrier - 2)) + 2 * Fintype.card D.SCC = Fintype.card V := by
      have hpt : ∑ K : D.SCC, (Fintype.card K.carrier - 2 + 2) = Fintype.card V := by
        rw [← hsum_card]
        exact Finset.sum_congr rfl fun K _ ↦ by have := hscc3 K; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hpt
      exact hpt
    have hsum_C3 : threeCycleCount D = ∑ K : D.SCC, threeCycleCount (D.induce K.carrier) :=
      threeCycleCount_eq_sum_scc D
    have hsum_eq : ∑ K : D.SCC, threeCycleCount (D.induce K.carrier) =
        ∑ K : D.SCC, (Fintype.card K.carrier - 2) := by
      have hge : ∑ K : D.SCC, (Fintype.card K.carrier - 2) ≤
          ∑ K : D.SCC, threeCycleCount (D.induce K.carrier) := Finset.sum_le_sum fun K _ ↦ hC3_K K
      omega
    have hcard_scc : Fintype.card D.SCC = Fintype.card V / 3 := by omega
    refine ⟨fun K ↦ ?_, hcard_scc⟩
    have hK_eq : threeCycleCount (D.induce K.carrier) = Fintype.card K.carrier - 2 := by
      by_contra hne
      have hlt : Fintype.card K.carrier - 2 < threeCycleCount (D.induce K.carrier) :=
        lt_of_le_of_ne (hC3_K K) (Ne.symm hne)
      have hstrict : ∑ K' : D.SCC, (Fintype.card K'.carrier - 2) <
          ∑ K' : D.SCC, threeCycleCount (D.induce K'.carrier) :=
        Finset.sum_lt_sum (fun K' _ ↦ hC3_K K') ⟨K, Finset.mem_univ K, hlt⟩
      omega
    exact (threeCycleCount_eq_card_sub_two_iff_isUpsetTournament
      (hD.induce K.carrier) (Digraph.isStronglyConnected_induce_scc K) (hscc3 K)).mp hK_eq
  · rintro ⟨hup, hk⟩
    have hle5 : ∀ K : D.SCC, 3 ≤ Fintype.card K.carrier ∧ Fintype.card K.carrier ≤ 5 :=
      card_scc_le_five_of_upset_and_card_eq hup hk
    have hdet_K : ∀ K : D.SCC,
        ((D.induce K.carrier).adjMatrix R).det = (-1 : R) ^ (Fintype.card K.carrier - 3) :=
      fun K ↦ scc_det_eq_of_upset_le_five hD (hup K) (hle5 K).2 R
    have hdet : (D.adjMatrix R).det ≠ 0 := by
      rw [det_adjMatrix_eq_prod_scc D R]
      have hprod : ∏ K : D.SCC, ((D.induce K.carrier).adjMatrix R).det =
          ∏ K : D.SCC, (-1 : R) ^ (Fintype.card K.carrier - 3) :=
        Finset.prod_congr rfl fun K _ ↦ hdet_K K
      rw [hprod, prod_neg_one_pow]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    refine ⟨hdet, ?_⟩
    rw [threeCycleCount_eq_sum_scc D]
    have hC3_K : ∑ K : D.SCC, threeCycleCount (D.induce K.carrier) =
        ∑ K : D.SCC, (Fintype.card K.carrier - 2) :=
      Finset.sum_congr rfl fun K _ ↦ (hup K).threeCycleCount_eq
    have hsum_card : ∑ K : D.SCC, Fintype.card K.carrier = Fintype.card V := sum_card_scc_carrier
    have hsum_split :
        (∑ K : D.SCC, (Fintype.card K.carrier - 2)) + 2 * Fintype.card D.SCC = Fintype.card V := by
      have hpt : ∑ K : D.SCC, (Fintype.card K.carrier - 2 + 2) = Fintype.card V := by
        rw [← hsum_card]
        exact Finset.sum_congr rfl fun K _ ↦ by have := (hle5 K).1; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hpt
      exact hpt
    omega

/-- **Main Theorem (`thm:nonsingularextreme`, classification, matrix form)** over any integral
domain `R` with `2 ≠ 0`, holding for all finite orders `n : ℕ` (generalizing `n ≥ 3`). -/
theorem nonsingular_threeCycleCount_eq_iff_of_isTournamentMatrix {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R}
    (hM : IsTournamentMatrix M)
    [Fintype (matrixToDigraph M).SCC] [∀ K : (matrixToDigraph M).SCC, Fintype K.carrier] :
    (M.det ≠ 0 ∧ threeCycleCount (matrixToDigraph M) = Fintype.card V - 2 * (Fintype.card V / 3)) ↔
      (∀ K : (matrixToDigraph M).SCC, IsUpsetTournament ((matrixToDigraph M).induce K.carrier)) ∧
        Fintype.card (matrixToDigraph M).SCC = Fintype.card V / 3 := by
  simpa [hM.adjMatrix_toDigraph] using
    nonsingular_threeCycleCount_eq_iff (R := R) (hM.isTournament_toDigraph h2)

/-! ### 3. Determinant and Subtournament Corollaries (`main.tex:387-404`) -/

/-- **Unlabelled Corollary 1 (`main.tex:387-395`)**: any nonsingular minimizer of `C₃` of any order
`n : ℕ` has determinant `-1` if `n ≡ 1 (mod 3)` and `1` otherwise. -/
theorem det_adjMatrix_eq_of_threeCycleCount_eq {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [IsDomain R] {D : Digraph V} (hD : D.IsTournament)
    (hdet : (D.adjMatrix R).det ≠ 0)
    (hc : threeCycleCount D = Fintype.card V - 2 * (Fintype.card V / 3)) :
    (D.adjMatrix R).det = if Fintype.card V % 3 = 1 then -1 else 1 := by
  by_cases hemp : IsEmpty V
  · have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [Matrix.det_isEmpty, hcard0]
    simp
  · classical
    have _ : Fintype D.SCC := Fintype.ofSurjective D.toSCC D.toSCC_surjective
    have _ : ∀ K : D.SCC, Fintype K.carrier := fun K ↦ Fintype.ofFinite K.carrier
    obtain ⟨hup, hk⟩ :=
      (nonsingular_threeCycleCount_eq_iff (R := R) hD).mp ⟨hdet, hc⟩
    have hbounds := card_scc_le_five_of_upset_and_card_eq hup hk
    rw [det_adjMatrix_eq_prod_scc D R]
    have hprod : ∏ K : D.SCC, ((D.induce K.carrier).adjMatrix R).det =
        ∏ K : D.SCC, (-1 : R) ^ (Fintype.card K.carrier - 3) :=
      Finset.prod_congr rfl fun K _ ↦
        scc_det_eq_of_upset_le_five hD (hup K) (hbounds K).2 R
    have hsum_card : ∑ K : D.SCC, Fintype.card K.carrier = Fintype.card V := sum_card_scc_carrier
    have hsum_sub : (∑ K : D.SCC, (Fintype.card K.carrier - 3)) = Fintype.card V % 3 := by
      have hpt : (∑ K : D.SCC, (Fintype.card K.carrier - 3)) + 3 * Fintype.card D.SCC =
          Fintype.card V := by
        have h1 : ∑ K : D.SCC, (Fintype.card K.carrier - 3 + 3) = Fintype.card V := by
          rw [← hsum_card]
          exact Finset.sum_congr rfl fun K _ ↦ by have := (hbounds K).1; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          mul_comm] at h1
        exact h1
      omega
    rw [hprod, prod_neg_one_pow, hsum_sub]
    rcases (by omega : Fintype.card V % 3 = 0 ∨
        Fintype.card V % 3 = 1 ∨ Fintype.card V % 3 = 2) with hr | hr | hr <;> simp [hr]

/-- **Unlabelled Corollary 1 (unimodularity form, `main.tex:387-395`)**: any nonsingular minimizer
of `C₃` is unimodular (`det = 1 ∨ det = -1`). -/
theorem det_adjMatrix_eq_one_or_neg_one_of_threeCycleCount_eq {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [IsDomain R] {D : Digraph V} (hD : D.IsTournament)
    (hdet : (D.adjMatrix R).det ≠ 0)
    (hc : threeCycleCount D = Fintype.card V - 2 * (Fintype.card V / 3)) :
    (D.adjMatrix R).det = 1 ∨ (D.adjMatrix R).det = -1 := by
  rw [det_adjMatrix_eq_of_threeCycleCount_eq hD hdet hc]
  split_ifs <;> simp

/-- **Unlabelled Corollary 1 (tournament matrix form)** over any integral domain `R` with
`2 ≠ 0`. -/
theorem det_eq_of_isTournamentMatrix_threeCycleCount_eq {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R} (hM : IsTournamentMatrix M)
    (hdet : M.det ≠ 0)
    (hc : threeCycleCount (matrixToDigraph M) = Fintype.card V - 2 * (Fintype.card V / 3)) :
    M.det = if Fintype.card V % 3 = 1 then -1 else 1 := by
  rw [← hM.adjMatrix_toDigraph]
  exact det_adjMatrix_eq_of_threeCycleCount_eq (hM.isTournament_toDigraph h2)
    (by rwa [hM.adjMatrix_toDigraph]) hc

/-- **Unlabelled Corollary 1 (unimodular tournament matrix form)** over any integral domain `R` with
`2 ≠ 0`. -/
theorem det_eq_one_or_neg_one_of_isTournamentMatrix_threeCycleCount_eq {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R}
    (hM : IsTournamentMatrix M) (hdet : M.det ≠ 0)
    (hc : threeCycleCount (matrixToDigraph M) = Fintype.card V - 2 * (Fintype.card V / 3)) :
    M.det = 1 ∨ M.det = -1 := by
  rw [det_eq_of_isTournamentMatrix_threeCycleCount_eq h2 hM hdet hc]
  split_ifs <;> simp

/-- **Unlabelled Corollary 2 (`main.tex:399-404`)**: every induced subtournament of a nonsingular
minimizer of `C₃` has adjacency determinant in `Set.range (SignType.cast : SignType → R)`. -/
theorem det_induce_adjMatrix_mem_range_signType_of_threeCycleCount_eq {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [IsDomain R] {D : Digraph V} (hD : D.IsTournament)
    (hdet : (D.adjMatrix R).det ≠ 0)
    (hc : threeCycleCount D = Fintype.card V - 2 * (Fintype.card V / 3))
    (S : Set V) [Fintype S] [DecidableEq S] :
    ((D.induce S).adjMatrix R).det ∈ Set.range (SignType.cast : SignType → R) := by
  by_cases hemp : IsEmpty S
  · exact ⟨1, by rw [Matrix.det_isEmpty]; simp⟩
  · classical
    have _ : Fintype D.SCC := Fintype.ofSurjective D.toSCC D.toSCC_surjective
    have _ : ∀ K : D.SCC, Fintype K.carrier := fun K ↦ Fintype.ofFinite K.carrier
    obtain ⟨hup, hk⟩ :=
      (nonsingular_threeCycleCount_eq_iff (R := R) hD).mp ⟨hdet, hc⟩
    have hbounds := card_scc_le_five_of_upset_and_card_eq hup hk
    have _ : Fintype (D.induce S).SCC :=
      Fintype.ofSurjective (D.induce S).toSCC (D.induce S).toSCC_surjective
    have _ : ∀ L : (D.induce S).SCC, Fintype L.carrier := fun L ↦ Fintype.ofFinite L.carrier
    rw [det_adjMatrix_eq_prod_scc (D.induce S) R]
    refine prod_mem_range_signType Finset.univ _ fun L _ ↦ ?_
    obtain ⟨a₀, ha₀L⟩ := L.carrier_nonempty
    let K : D.SCC := D.toSCC a₀.1
    have hLK : ∀ y : S, y ∈ L.carrier → y.1 ∈ K.carrier := fun y hyL ↦ by
      have hreach := Digraph.toSCC_eq_iff.mp ((Digraph.SCC.mem_carrier.mp hyL).trans
        (Digraph.SCC.mem_carrier.mp ha₀L).symm)
      exact Digraph.SCC.mem_carrier.mpr (Digraph.toSCC_eq_iff.mpr
        ⟨reflTransGen_induce_val hreach.1, reflTransGen_induce_val hreach.2⟩)
    let S' : Set K.carrier := {z : K.carrier | ∃ h : z.1 ∈ S, (⟨z.1, h⟩ : S) ∈ L.carrier}
    let ψ : ((D.induce S).induce L.carrier).Iso ((D.induce K.carrier).induce S') :=
      { toFun := fun y ↦ ⟨⟨y.1.1, hLK y.1 y.2⟩, ⟨y.1.2, y.2⟩⟩
        invFun := fun z ↦ ⟨⟨z.1.1, z.2.choose⟩, z.2.choose_spec⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by intro u v; simp [Digraph.induce_adj] }
    have hmat : ((D.induce S).induce L.carrier).adjMatrix R =
        (((D.induce K.carrier).induce S').adjMatrix R).reindex ψ.toEquiv.symm ψ.toEquiv.symm := by
      ext u v
      have hadj : ((D.induce S).induce L.carrier).Adj u v ↔
          ((D.induce K.carrier).induce S').Adj (ψ u) (ψ v) := ψ.map_rel_iff.symm
      rw [Digraph.adjMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      change (if ((D.induce S).induce L.carrier).Adj u v then (1 : R) else 0) =
        ((D.induce K.carrier).induce S').adjMatrix R (ψ u) (ψ v)
      rw [Digraph.adjMatrix_apply, hadj]
    have _ : Fintype S' := Fintype.ofFinite S'
    rw [hmat, Matrix.det_reindex_self]
    obtain ⟨m, A, hA, hTU, ⟨φ⟩, _⟩ :=
      scc_exists_iso_upsetOrder_tu hD (hup K) (hbounds K).2
    exact det_induce_adjMatrix_map_mem_range_signType_of_iso hA hTU φ S' R

/-- **Unlabelled Corollary 2 (explicit `{-1, 0, 1}` form, `main.tex:399-404`)**: every induced
subtournament of a nonsingular minimizer of `C₃` has determinant `-1`, `0`, or `1`. -/
theorem det_induce_adjMatrix_eq_cases_of_threeCycleCount_eq {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [IsDomain R] {D : Digraph V} (hD : D.IsTournament)
    (hdet : (D.adjMatrix R).det ≠ 0)
    (hc : threeCycleCount D = Fintype.card V - 2 * (Fintype.card V / 3))
    (S : Set V) [Fintype S] [DecidableEq S] :
    ((D.induce S).adjMatrix R).det = -1 ∨ ((D.induce S).adjMatrix R).det = 0 ∨
      ((D.induce S).adjMatrix R).det = 1 := by
  obtain ⟨s, hs⟩ :=
    det_induce_adjMatrix_mem_range_signType_of_threeCycleCount_eq hD hdet hc S
  rw [← hs]
  cases s with
  | zero => exact .inr (.inl (by simp))
  | neg => exact .inl (by simp)
  | pos => exact .inr (.inr (by simp))

/-- **Unlabelled Corollary 2 (submatrix form, `main.tex:399-404`)**: every principal
submatrix of a nonsingular minimizer `M` along an embedding `f : W ↪ V` has determinant `-1`,
`0`, or `1`. -/
theorem det_submatrix_mem_of_isTournamentMatrix_threeCycleCount_eq {V W R : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0)
    {M : Matrix V V R} (hM : IsTournamentMatrix M) (hdet : M.det ≠ 0)
    (hc : threeCycleCount (matrixToDigraph M) = Fintype.card V - 2 * (Fintype.card V / 3))
    (f : W ↪ V) :
    (M.submatrix f f).det = -1 ∨ (M.submatrix f f).det = 0 ∨ (M.submatrix f f).det = 1 := by
  classical
  let S : Set V := Set.range f
  have _ : Fintype S := Set.fintypeRange f
  let e : W ≃ S := Equiv.ofInjective f f.injective
  have hsub : M.submatrix f f = (((matrixToDigraph M).induce S).adjMatrix R).submatrix e e := by
    ext i j
    simp [adjMatrix_induce_eq_submatrix, hM.adjMatrix_toDigraph]
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self e]
  exact det_induce_adjMatrix_eq_cases_of_threeCycleCount_eq
    (hM.isTournament_toDigraph h2) (by rwa [hM.adjMatrix_toDigraph]) hc S

/-! ### 4. Nonsingular Minimizer Witnesses (`F₁, F₂, F₃, F₄` and `F₁ → F₁ → F₁`) -/

/-- `upsetOrder3Mat` (`F₁`) is a nonsingular minimizer of `C₃` over `ℤ`. -/
theorem upsetOrder3Mat_nonsingular_minimizer :
    IsTournamentMatrix upsetOrder3Mat ∧ upsetOrder3Mat.det ≠ 0 ∧
      threeCycleCount (matrixToDigraph upsetOrder3Mat) = 3 - 2 * (3 / 3) := by
  refine ⟨isTournamentMatrix_upsetOrder3Mat, by rw [det_upsetOrder3Mat]; decide, ?_⟩
  rw [threeCycleCount_matrixToDigraph_eq_of_rowSums isTournamentMatrix_upsetOrder3Mat
    upsetOrder_rowSums.1]
  decide

/-- `upsetOrder4Mat` (`F₂`) is a nonsingular minimizer of `C₃` over `ℤ`. -/
theorem upsetOrder4Mat_nonsingular_minimizer :
    IsTournamentMatrix upsetOrder4Mat ∧ upsetOrder4Mat.det ≠ 0 ∧
      threeCycleCount (matrixToDigraph upsetOrder4Mat) = 4 - 2 * (4 / 3) := by
  refine ⟨isTournamentMatrix_upsetOrder4Mat, by rw [det_upsetOrder4Mat]; decide, ?_⟩
  rw [threeCycleCount_matrixToDigraph_eq_of_rowSums (s := ![1, 1, 2, 2])
    isTournamentMatrix_upsetOrder4Mat
    (fun i ↦ by rw [upsetOrder_rowSums.2.1 i]; fin_cases i <;> rfl)]
  decide

/-- `upsetOrder5MatA` (`F₃`) is a nonsingular minimizer of `C₃` over `ℤ`. -/
theorem upsetOrder5MatA_nonsingular_minimizer :
    IsTournamentMatrix upsetOrder5MatA ∧ upsetOrder5MatA.det ≠ 0 ∧
      threeCycleCount (matrixToDigraph upsetOrder5MatA) = 5 - 2 * (5 / 3) := by
  refine ⟨isTournamentMatrix_upsetOrder5MatA, by rw [det_upsetOrder5MatA]; decide, ?_⟩
  rw [threeCycleCount_matrixToDigraph_eq_of_rowSums (s := ![1, 1, 2, 3, 3])
    isTournamentMatrix_upsetOrder5MatA
    (fun i ↦ by rw [upsetOrder_rowSums.2.2.1 i]; fin_cases i <;> rfl)]
  decide

/-- `upsetOrder5MatB` (`F₄`) is a nonsingular minimizer of `C₃` over `ℤ`. -/
theorem upsetOrder5MatB_nonsingular_minimizer :
    IsTournamentMatrix upsetOrder5MatB ∧ upsetOrder5MatB.det ≠ 0 ∧
      threeCycleCount (matrixToDigraph upsetOrder5MatB) = 5 - 2 * (5 / 3) := by
  refine ⟨isTournamentMatrix_upsetOrder5MatB, by rw [det_upsetOrder5MatB]; decide, ?_⟩
  rw [threeCycleCount_matrixToDigraph_eq_of_rowSums (s := ![1, 1, 2, 3, 3])
    isTournamentMatrix_upsetOrder5MatB
    (fun i ↦ by rw [upsetOrder_rowSums.2.2.2 i]; fin_cases i <;> rfl)]
  decide

private lemma upsetOrder5_perm_bounds :
    ∀ p : Fin 5 × Fin 5,
      (![1, 1, 2, 3, 3] : Fin 5 → ℤ) p.1 = (![1, 1, 2, 3, 3] : Fin 5 → ℤ) p.2 →
        (p.2 = 0 → p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 1 → p.1 = 0 ∨ p.1 = 1) ∧
          (p.2 = 2 → p.1 = 2) := by
  decide

/-- `upsetOrder5MatA` (`F₃`) and `upsetOrder5MatB` (`F₄`) define non-isomorphic tournaments. -/
theorem isEmpty_iso_upsetOrder5MatA_upsetOrder5MatB :
    IsEmpty ((matrixToDigraph upsetOrder5MatA).Iso (matrixToDigraph upsetOrder5MatB)) := by
  refine isEmpty_iso_matrixToDigraph_of_not_submatrix_perm
    isTournamentMatrix_upsetOrder5MatA isTournamentMatrix_upsetOrder5MatB fun σ h ↦ ?_
  have hscore : ∀ i : Fin 5,
      (![1, 1, 2, 3, 3] : Fin 5 → ℤ) (σ i) = (![1, 1, 2, 3, 3] : Fin 5 → ℤ) i := fun i ↦ by
    have hi : ∑ j : Fin 5, (upsetOrder5MatA.submatrix σ σ) i j =
        ∑ j : Fin 5, upsetOrder5MatB i j := by rw [h]
    have hsum : ∑ j : Fin 5, upsetOrder5MatA (σ i) (σ j) =
        ∑ j : Fin 5, upsetOrder5MatA (σ i) j :=
      Equiv.sum_comp σ (fun j ↦ upsetOrder5MatA (σ i) j)
    simp only [Matrix.submatrix_apply] at hi
    rwa [hsum, upsetOrder_rowSums.2.2.1 (σ i), upsetOrder_rowSums.2.2.2 i] at hi
  have h2 : σ 2 = 2 := (upsetOrder5_perm_bounds (σ 2, 2) (hscore 2)).2.2 rfl
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := (upsetOrder5_perm_bounds (σ 0, 0) (hscore 0)).1 rfl
  have h1 : σ 1 = 0 ∨ σ 1 = 1 := (upsetOrder5_perm_bounds (σ 1, 1) (hscore 1)).2.1 rfl
  have hB02 : upsetOrder5MatB 0 2 = 0 := by simp [upsetOrder5MatB_apply]
  have hB12 : upsetOrder5MatB 1 2 = 0 := by simp [upsetOrder5MatB_apply]
  have hA12 : upsetOrder5MatA 1 2 ≠ 0 := by simp [upsetOrder5MatA_apply]
  have h02 : upsetOrder5MatA (σ 0) 2 = 0 := by
    have e := congrFun (congrFun h 0) 2
    simpa [Matrix.submatrix_apply, h2, hB02] using e
  have h12 : upsetOrder5MatA (σ 1) 2 = 0 := by
    have e := congrFun (congrFun h 1) 2
    simpa [Matrix.submatrix_apply, h2, hB12] using e
  rcases h0 with h00 | h01
  · have h11 : σ 1 = 1 := h1.resolve_left fun h10 ↦
      (by decide : (0 : Fin 5) ≠ 1) (σ.injective (h00.trans h10.symm))
    rw [h11] at h12
    exact hA12 h12
  · rw [h01] at h02
    exact hA12 h02

/-- Row sums (score vector) of `threeCycleChain9Mat` (`F₁ → F₁ → F₁`) are
`(7, 7, 7, 4, 4, 4, 1, 1, 1)`. -/
theorem threeCycleChain9Mat_rowSums (i : Fin 9) :
    ∑ j : Fin 9, threeCycleChain9Mat i j =
      ((![7, 7, 7, 4, 4, 4, 1, 1, 1] : Fin 9 → ℕ) i : ℤ) := by
  simp_rw [threeCycleChain9Mat_apply]
  fin_cases i <;> decide

/-- `threeCycleChain9Mat` (`F₁ → F₁ → F₁`) has `3` directed `3`-cycles. -/
theorem threeCycleChain9Mat_threeCycleCount :
    threeCycleCount (matrixToDigraph threeCycleChain9Mat) = 3 := by
  rw [threeCycleCount_matrixToDigraph_eq_of_rowSums isTournamentMatrix_threeCycleChain9Mat
    threeCycleChain9Mat_rowSums]
  decide

/-- `threeCycleChain9Mat` is an explicit order-`9` nonsingular minimizer of `C₃` that is not
totally unimodular (showing nonsingular minimizers need not be totally unimodular even though
their induced subtournament matrices have determinant `0` or `±1`). -/
theorem threeCycleChain9Mat_nonsingular_minimizer_not_TU :
    IsTournamentMatrix threeCycleChain9Mat ∧ threeCycleChain9Mat.det = 1 ∧
      threeCycleChain9Mat.det ≠ 0 ∧
      threeCycleCount (matrixToDigraph threeCycleChain9Mat) = 9 - 2 * (9 / 3) ∧
      ¬ threeCycleChain9Mat.IsTotallyUnimodular :=
  ⟨isTournamentMatrix_threeCycleChain9Mat, det_threeCycleChain9Mat,
    by rw [det_threeCycleChain9Mat]; decide,
    by rw [threeCycleChain9Mat_threeCycleCount],
    not_isTotallyUnimodular_threeCycleChain9Mat⟩

end Papers.arxiv_2210_12371
