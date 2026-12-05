module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CoNP
public import Papers.arxiv_2205_02749.Encoding
public import Papers.arxiv_2205_02749.ProofSearch
public import Papers.arxiv_2205_02749.SimMachine
public import Papers.arxiv_2205_02749.SimRel

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Papers.arxiv_2205_02749.SimSpec
import Papers.arxiv_2205_02749.SimTables

/-!
# $\mathrm{coNP}$-Membership, $\mathrm{coNP}$-Completeness, and Complexity Optimality

Assembles the polynomial-time bit-string verifier `proveVerifier` over `proveVerifierBits`,
`simTables`, and `coloringOfBits`, establishes the quartic $O(|I|^4)$ proof-thread and bit-state
size bounds `proofThread_bitSize_le_quartic`, and proves:

- `Papers.arxiv_2205_02749.standpointLogic_inCoNP`: $\mathrm{SL}_{\mathcal{V}} \in \mathrm{coNP}$
  under `encodeStandpointImplication S` (Corollary 1, item 3).
- `Papers.arxiv_2205_02749.isCoNPComplete_standpointLogic`: $\mathrm{coNP}$-completeness of
  $\mathrm{SL}_{\mathcal{V}}$ (Corollary 1, item 4).
- `Papers.arxiv_2205_02749.inP_standpointLogic_iff_eq`,
  `Papers.arxiv_2205_02749.inP_standpointLogic_iff_p_eq_np`,
  `Papers.arxiv_2205_02749.inNP_standpointLogic_iff_eq`: worst-case complexity optimality
  characterizations ($\mathrm{P} = \mathrm{coNP}$, $\mathrm{P} = \mathrm{NP}$, and
  $\mathrm{NP} = \mathrm{coNP}$ collapse equivalences).

All declarations are proved under standard Lean axioms.

## Source correspondence

- `proof-search.tex` (, items
  3--4 and proof lines 365--367): `proveVerifier`, `computableInPolyTime_proveVerifier`,
  `proveVerifier_eq_proofSearch`, `proofThread_bitSize_le_quartic`, `standpointLogic_inCoNP`,
  `isCoNPComplete_standpointLogic`, `inP_standpointLogic_iff_eq`,
  `inP_standpointLogic_iff_p_eq_np`, `inNP_standpointLogic_iff_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02749

open Computability

/-! ### Section 1: Polynomial-Time Bit-String Verifier -/

/-- Polynomial-time verifier taking `(I, w)` consisting of a standpoint implication
`I : StandpointImplication ℕ S` and a Boolean coloring witness `w : List Bool`, running
`proveVerifierBits` on `(encodeStandpointImplication S I, w)`. -/
noncomputable def proveVerifier (S : Type) [Fintype S] (star : S)
    (p : StandpointImplication ℕ S × List Bool) : Bool :=
  proveVerifierBits (Fintype.card S) (standpointEquivFin S star).1
    (encodeStandpointImplication S p.1, p.2)

lemma proveVerifier_def (S : Type) [Fintype S] (star : S)
    (p : StandpointImplication ℕ S × List Bool) :
    proveVerifier S star p =
      proveVerifierBits (Fintype.card S) (standpointEquivFin S star).1
        (encodeStandpointImplication S p.1, p.2) := by
  rfl

/-- `proveVerifier S star` is computable in polynomial time under
`encodeProdList (encodeStandpointImplication S) id`. -/
theorem computableInPolyTime_proveVerifier (S : Type) [Fintype S] (star : S) :
    ComputableInPolyTime
      (encodeProdList (encodeStandpointImplication S) (id : List Bool → List Bool))
      encodeBool (proveVerifier S star) := by
  have h1 : ComputableInPolyTime
      (encodeProdList (encodeStandpointImplication S) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ encodeStandpointImplication S p.1) :=
    (computableInPolyTime_fst (encodeStandpointImplication S) (id : List Bool → List Bool)).comp
      (standpointImplication_encode_id S)
  have h2 : ComputableInPolyTime
      (encodeProdList (encodeStandpointImplication S) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.2) :=
    computableInPolyTime_snd (encodeStandpointImplication S) (id : List Bool → List Bool)
  exact ((h1.prodMk h2).comp
    (computableInPolyTime_proveVerifierBits (Fintype.card S)
      (standpointEquivFin S star).1)).of_eq fun _ ↦ rfl

/-- `proveVerifier S star (I, w)` agrees with the acceptance bit of `proofSearch` on
`I.normalizeStar star` under the bit-decoded component coloring `coloringOfBits S star I w`. -/
theorem proveVerifier_eq_proofSearch (S : Type) [Fintype S] [DecidableEq S] (star : S)
    (I : StandpointImplication ℕ S) (w : List Bool) :
    proveVerifier S star (I, w) =
      (proofSearch star (I.normalizeStar star).antecedent (I.normalizeStar star).succedent
        (coloringOfBits S star I w)).1 := by
  rw [proveVerifier_def]
  exact proveVerifierBits_eq_proofSearch S star I w

/-! ### Section 2: Quartic $O(|I|^4)$ Thread Size and Bit-Vector Bounds -/

private lemma size_le_astComplexity {P S : Type*} [Fintype S] [DecidableEq P] [DecidableEq S]
    (I : StandpointImplication P S) : I.size ≤ I.astComplexity := by
  rw [StandpointImplication.size_def, StandpointImplication.astComplexity_def]
  exact Nat.add_le_add_left I.succedent.sufoCard_le_astSize _

private lemma size_normalizeStar_le_astComplexity {P S : Type*} [Fintype S] [DecidableEq P]
    [DecidableEq S] (star : S) (I : StandpointImplication P S) :
    (I.normalizeStar star).size ≤ I.astComplexity := by
  rw [StandpointImplication.size_def, StandpointImplication.astComplexity_def]
  exact Nat.add_le_add_left
    ((I.sufoCard_normalizeStar_le star).trans I.succedent.sufoCard_le_astSize) _

private lemma one_add_astComplexity_le_length_encode (S : Type) [Fintype S] (star : S)
    (I : StandpointImplication ℕ S) :
    1 + I.astComplexity ≤ (encodeStandpointImplication S I).length := by
  have hkpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨star⟩
  have hksq : Fintype.card S ≤ Fintype.card S * Fintype.card S := by
    calc Fintype.card S = Fintype.card S * 1 := (Nat.mul_one _).symm
      _ ≤ Fintype.card S * Fintype.card S := Nat.mul_le_mul_left _ hkpos
  have hm : 1 ≤ I.succedent.astSize := I.succedent.one_le_astSize
  have hlen := le_length_encodeStandpointImplication S I
  rw [StandpointImplication.astComplexity_def]
  omega

/-- Quartic $O(|I|^4)$ bounds on proof threads and bit-string simulation tables in both
`I.astComplexity` and `(encodeStandpointImplication S I).length` (Corollary 1, item 3). -/
theorem proofThread_bitSize_le_quartic (S : Type) [Fintype S] [DecidableEq S] (star : S)
    (I : StandpointImplication ℕ S) (c : ComponentColoring ℕ S) :
    let I' := I.normalizeStar star
    let A := I.astComplexity
    let L := (encodeStandpointImplication S I).length
    ((proofThread star I'.antecedent I'.succedent c).map SearchSequent.formulaCount).sum ≤
      (1 + A * (1 + 2 * A)) * (1 + 2 * A * (1 + 2 * A)) ∧
    (proofThread star I'.antecedent I'.succedent c).length *
        simStateLen (Fintype.card S) (encodeStandpointImplication S I) ≤
      (1 + A * (1 + 2 * A)) * (2 + (1 + A) * (1 + A)) ∧
    ((proofThread star I'.antecedent I'.succedent c).map SearchSequent.formulaCount).sum ≤
      (1 + L * (1 + 2 * L)) * (1 + 2 * L * (1 + 2 * L)) ∧
    (proofThread star I'.antecedent I'.succedent c).length *
        simStateLen (Fintype.card S) (encodeStandpointImplication S I) ≤
      (1 + L * (1 + 2 * L)) * (2 + L * L) := by
  intro I' A L
  have hI'A : I'.size ≤ A := size_normalizeStar_le_astComplexity star I
  have h1AL : 1 + A ≤ L := one_add_astComplexity_le_length_encode S star I
  have hAL : A ≤ L := by omega
  have htot := proofThread_totalFormulas_le_quartic star I' c
  have htotA :
      ((proofThread star I'.antecedent I'.succedent c).map SearchSequent.formulaCount).sum ≤
        (1 + A * (1 + 2 * A)) * (1 + 2 * A * (1 + 2 * A)) := by
    refine Nat.le_trans htot (Nat.mul_le_mul ?_ ?_)
    · exact Nat.add_le_add_left (Nat.mul_le_mul hI'A (by omega)) _
    · exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
  have htotL :
      ((proofThread star I'.antecedent I'.succedent c).map SearchSequent.formulaCount).sum ≤
        (1 + L * (1 + 2 * L)) * (1 + 2 * L * (1 + 2 * L)) := by
    refine Nat.le_trans htotA (Nat.mul_le_mul ?_ ?_)
    · exact Nat.add_le_add_left (Nat.mul_le_mul hAL (by omega)) _
    · exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
  have hlen : (proofThread star I'.antecedent I'.succedent c).length ≤
      1 + A * (1 + 2 * A) := by
    rw [proofThread_length_eq]
    have hsteps := proofSearch_steps_le_size_quadratic star I' c
    have hquad : I'.size * (1 + 2 * I'.size) ≤ A * (1 + 2 * A) :=
      Nat.mul_le_mul hI'A (by omega)
    omega
  have hst : simStateLen (Fintype.card S) (encodeStandpointImplication S I) =
      2 + (1 + A) * (1 + A) := by
    rw [simStateLen_enc]
    simp [A, StandpointImplication.astComplexity_def, add_assoc]
  have hbitA : (proofThread star I'.antecedent I'.succedent c).length *
      simStateLen (Fintype.card S) (encodeStandpointImplication S I) ≤
      (1 + A * (1 + 2 * A)) * (2 + (1 + A) * (1 + A)) := by
    rw [hst]
    exact Nat.mul_le_mul_right _ hlen
  have hbitL : (proofThread star I'.antecedent I'.succedent c).length *
      simStateLen (Fintype.card S) (encodeStandpointImplication S I) ≤
      (1 + L * (1 + 2 * L)) * (2 + L * L) := by
    refine Nat.le_trans hbitA (Nat.mul_le_mul ?_ ?_)
    · exact Nat.add_le_add_left (Nat.mul_le_mul hAL (by omega)) _
    · exact Nat.add_le_add_left (Nat.mul_le_mul h1AL h1AL) _
  exact ⟨htotA, hbitA, htotL, hbitL⟩

/-! ### Section 3: $\mathrm{coNP}$-Membership, $\mathrm{coNP}$-Completeness, and Optimality -/

/-- Corollary 1, item 3: for any finite standpoint alphabet `S` and universal standpoint
`star : S`, standpoint logic validity `standpointLogic ℕ star` belongs to `InCoNP` under
`encodeStandpointImplication S`. -/
theorem standpointLogic_inCoNP (S : Type) [Fintype S] (star : S) :
    InCoNP (encodeStandpointImplication S) (standpointLogic ℕ star) := by
  classical
  rw [inCoNP_iff]
  let k := Fintype.card S
  let q : Polynomial ℕ := (Polynomial.C (1 + k) + Polynomial.X) * Polynomial.X
  refine ⟨q, proveVerifier S star, computableInPolyTime_proveVerifier S star, fun I ↦ ?_⟩
  let I' := I.normalizeStar star
  let ψ := I'.succedent
  let m := I.succedent.astSize
  rw [mem_standpointLogic_iff, ← prove_normalizeStar_eq_true_iff_valid star I, prove_eq_true_iff]
  constructor
  · intro hall w _
    rw [proveVerifier_eq_proofSearch S star I w]
    exact hall (coloringOfBits S star I w)
  · intro hw c
    let w : List Bool := (List.range ((1 + k + m) * m)).map fun pos ↦
      c (pos / m) (ψ.subformulaList.getD (pos % m) (.atom 0))
    have hmL : m ≤ (encodeStandpointImplication S I).length :=
      astSize_le_length_encodeStandpointImplication S I
    have hw_len : w.length ≤ q.eval (encodeStandpointImplication S I).length := by
      simp only [w, List.length_map, List.length_range, q, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      exact Nat.mul_le_mul (by omega) hmL
    have hacc := hw w hw_len
    rw [proveVerifier_eq_proofSearch S star I w] at hacc
    have hmψ : ψ.astSize = m := StandpointImplication.astSize_normalizeStar star I
    have hsufo : ψ.sufoCard ≤ m := hmψ ▸ ψ.sufoCard_le_astSize
    have hm0 : 0 < m := I.succedent.one_le_astSize
    have hagree : ∀ (comp : ℕ), comp < 1 + k + ψ.sufoCard → ∀ χ ∈ ψ.subformulas,
        coloringOfBits S star I w comp χ = c comp χ := by
      intro comp hcomp' χ hχ
      have hcomp : comp < 1 + k + m := lt_of_lt_of_le hcomp' (Nat.add_le_add_left hsufo _)
      have hmem_list : χ ∈ ψ.subformulaList := (Formula.mem_subformulaList_iff χ ψ).mpr hχ
      rcases List.mem_iff_getElem.mp hmem_list with ⟨j, hj, hget⟩
      have hjψ : j < ψ.astSize := by rwa [← Formula.length_subformulaList ψ]
      rw [coloringOfBits_def S star I w]
      dsimp only
      set P : Unit × ℕ → Bool := fun (_, v) ↦ decide (ψ.subformulaList[v]? = some χ)
      have hex : ∃ idx < ψ.astSize, P ((), idx) = true := by
        refine ⟨j, hjψ, ?_⟩
        simp only [P, List.getElem?_eq_getElem hj, hget, decide_true]
      obtain ⟨hidx_lt, hidx_true, _⟩ :=
        firstLT_spec (bound := fun _ : Unit ↦ ψ.astSize) (P := P) (x := ()) hex
      set idx := firstLT (fun _ : Unit ↦ ψ.astSize) P ()
      have hidx_some : ψ.subformulaList[idx]? = some χ := by
        simpa [P] using hidx_true
      have hidx_m : idx < m := hmψ ▸ hidx_lt
      have hpos_lt : comp * m + idx < (1 + k + m) * m := by
        calc comp * m + idx < comp * m + m := by omega
          _ = (comp + 1) * m := by rw [Nat.succ_mul]
          _ ≤ (1 + k + m) * m := Nat.mul_le_mul_right m hcomp
      have hdiv : (comp * m + idx) / m = comp := by
        rw [Nat.mul_comm comp m, Nat.mul_add_div hm0, Nat.div_eq_of_lt hidx_m, Nat.add_zero]
      have hmod : (comp * m + idx) % m = idx := by
        rw [Nat.mul_comm comp m, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx_m]
      have hgetD_χ : ψ.subformulaList.getD idx (.atom 0) = χ := by
        rw [List.getD_eq_getElem?_getD, hidx_some]; rfl
      rw [hmψ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpos_lt]
      simp only [Option.map_some, Option.getD_some, hdiv, hmod, hgetD_χ]
    let cf₁ : FiniteColoring (1 + k + ψ.sufoCard) ψ.subformulas :=
      fun p ↦ coloringOfBits S star I w p.1.1 p.2.1
    let cf₂ : FiniteColoring (1 + k + ψ.sufoCard) ψ.subformulas :=
      fun p ↦ c p.1.1 p.2.1
    have hcf : cf₁ = cf₂ := funext fun p ↦ hagree p.1.1 p.1.2 p.2.1 p.2.2
    rw [← proofSearch_eq_toComponentColoring star I'.antecedent ψ (coloringOfBits S star I w)]
      at hacc
    change (proofSearch star I'.antecedent ψ cf₁.toComponentColoring).1 = true at hacc
    rw [hcf, proofSearch_eq_toComponentColoring star I'.antecedent ψ c] at hacc
    exact hacc

/-- Corollary 1, item 4: for any finite standpoint alphabet `S` and universal standpoint
`star : S`, standpoint logic validity `standpointLogic ℕ star` is $\mathrm{coNP}$-complete under
`encodeStandpointImplication S`. -/
theorem isCoNPComplete_standpointLogic (S : Type) [Fintype S] (star : S) :
    IsCoNPComplete (encodeStandpointImplication S) (standpointLogic ℕ star) := by
  exact IsCoNPComplete.of_compl_threeSAT_reducible
    (standpointLogic_inCoNP S star)
    (polyTimeManyOneReducible_threeSAT_compl_standpointLogic S star)

/-- Worst-case complexity optimality ($\mathrm{P} = \mathrm{coNP}$): `standpointLogic ℕ star` is
decidable in polynomial time if and only if $\mathrm{P} = \mathrm{coNP}$ on
`StandpointImplication ℕ S` (`proof-search.tex:366-367`). -/
theorem inP_standpointLogic_iff_eq (S : Type) [Fintype S] (star : S) :
    InP (encodeStandpointImplication S) (standpointLogic ℕ star) ↔
      {L : Set (StandpointImplication ℕ S) | InP (encodeStandpointImplication S) L} =
        {L : Set (StandpointImplication ℕ S) | InCoNP (encodeStandpointImplication S) L} := by
  rcases isCoNPComplete_standpointLogic S star with ⟨hCoNP, hHard⟩
  refine ⟨fun hP ↦ Set.ext fun L ↦ ⟨fun hL ↦ hL.inCoNP, fun hL ↦ ?_⟩, fun hEq ↦ ?_⟩
  · exact InP.of_manyOneReducible (isCoNPHard_iff.mp hHard L hL) hP
  · have hmem : standpointLogic ℕ star ∈
        {L : Set (StandpointImplication ℕ S) | InCoNP (encodeStandpointImplication S) L} :=
      hCoNP
    rwa [← hEq] at hmem

/-- Worst-case complexity optimality ($\mathrm{P} = \mathrm{NP}$): `standpointLogic ℕ star` is
decidable in polynomial time if and only if $\mathrm{P} = \mathrm{NP}$ on
`StandpointImplication ℕ S`. -/
theorem inP_standpointLogic_iff_p_eq_np (S : Type) [Fintype S] (star : S) :
    InP (encodeStandpointImplication S) (standpointLogic ℕ star) ↔
      {L : Set (StandpointImplication ℕ S) | InP (encodeStandpointImplication S) L} =
        {L : Set (StandpointImplication ℕ S) | InNP (encodeStandpointImplication S) L} := by
  exact (isCoNPComplete_standpointLogic S star).inP_iff_eq

/-- Worst-case complexity optimality ($\mathrm{NP} = \mathrm{coNP}$): `standpointLogic ℕ star` is
in $\mathrm{NP}$ if and only if $\mathrm{NP} = \mathrm{coNP}$ on `StandpointImplication ℕ S`. -/
theorem inNP_standpointLogic_iff_eq (S : Type) [Fintype S] (star : S) :
    InNP (encodeStandpointImplication S) (standpointLogic ℕ star) ↔
      {L : Set (StandpointImplication ℕ S) | InNP (encodeStandpointImplication S) L} =
        {L : Set (StandpointImplication ℕ S) | InCoNP (encodeStandpointImplication S) L} := by
  rcases isCoNPComplete_standpointLogic S star with ⟨hCoNP, hHard⟩
  refine ⟨fun hNP ↦ Set.ext fun L ↦ ⟨fun hL ↦ ?_, fun hL ↦ ?_⟩, fun hEq ↦ ?_⟩
  · have hLc : InCoNP (encodeStandpointImplication S) Lᶜ := by
      rwa [inCoNP_iff_compl_inNP, compl_compl]
    exact inCoNP_iff_compl_inNP.mpr
      (InNP.of_manyOneReducible (isCoNPHard_iff.mp hHard Lᶜ hLc) hNP)
  · exact InNP.of_manyOneReducible (isCoNPHard_iff.mp hHard L hL) hNP
  · have hmem : standpointLogic ℕ star ∈
        {L : Set (StandpointImplication ℕ S) | InCoNP (encodeStandpointImplication S) L} :=
      hCoNP
    rwa [← hEq] at hmem

end Papers.arxiv_2205_02749
