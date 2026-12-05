module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Slobodan Vujošević, "Logic
   of the Ontological Argument", arXiv:2205.10632, https://arxiv.org/abs/2205.10632v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10632.ModalConsequence
public import Papers.arxiv_2205_10632.OntologicalArgument

/-!
# Two-Part $\mathrm{S5}$ Consequence and Necessitation in the Ontological Argument

This module unifies the propositional $\mathrm{S5}$ consequence and two-part Fitting–Mendelsohn
proof theory with the analysis of Anselm's principle and Gödel's second-order $\mathrm{S5}$
ontological argument from Filip D. Jevtić and Slobodan Vujošević, *Logic of the Ontological
Argument* (`arXiv:2205.10632v1`), under standard Lean axioms.

1. **Propositional general ontological argument in $\mathrm{S5}$ proof theory and consequence**:
   global Hilbert derivations and global $\mathrm{S5}$ consequence of $\Box Q$ from
   `generalOntologicalPremises Q` ($\{\Diamond Q, Q \to \Box Q\}$), two-part Fitting–Mendelsohn
   derivability with global Anselm principle and local $\Diamond Q$, refutation of local
   $\mathrm{S5}$ consequence and local derivability from unnecessitated premises, local
   derivability from `repairedOntologicalPremises Q` ($\{\Diamond Q, \Box(Q \to \Box Q)\}$),
   deductive equivalence with full $\Box$-prefixing `boxSet (generalOntologicalPremises Q)`, pure
   $\mathrm{S5}$ theoremhood of $\Box(Q \to \Box Q) \leftrightarrow (\Diamond Q \to \Box Q)$, and
   exact syntactic and semantic minimality of $\Box(Q \to \Box Q)$ among local premise extensions
   deriving $\Box Q$ from $\Diamond Q$.
2. **Second-order $\mathrm{S5}$ prefixing equivalence and partial necessitation of Gödel's axioms**:
   converse reduction from local derivations over $\Box \Gamma'$ to global derivations over
   $\Gamma'$, the exact closed-theory biconditional between `SOGlobalDerivable Γ A` and
   `SOLocalDerivable (soBoxSet Γ) A` (specialized to `godelAxiomSet` and
   `necessitatedGodelAxiomSet`), sufficiency of partial necessitation leaving `godelAx3`
   ($\mathcal{P}(G)$) unnecessitated while necessitating `godelStructuralAxiomSet`, and
   insufficiency of partial necessitation when `godelDefNE` is left unnecessitated even with all
   seven remaining axioms necessitated.
3. **Modal collapse, direct three-step derivations, Sobel frame collapse, and nontrivial
   countermodel**: full propositional $\mathrm{S5}$ modal collapse $A \leftrightarrow \Box A$ under
   unrestricted local necessitation with a consistent witness, direct second-order local
   derivations and refutations for Gödel's three steps, Sobel's frame-collapse theorem
   $M.R = \mathrm{id}$ for full second-order $\mathrm{S5}$ models of `godelAxiomSet`, and a
   non-degenerate `Fin 2` × `Fin 2` local countermodel.

## Main declarations

- Propositional ontological consequence and proof theory:
  `s5GlobalDerivable_generalOntologicalPremises_dia_imp_dia_box`,
  `s5GlobalDerivable_generalOntologicalPremises_dia_imp_box`,
  `s5GlobalDerivable_generalOntologicalPremises_box`,
  `s5GlobalConsequence_generalOntologicalPremises_box`,
  `s5TwoPartDerivable_anselm_global_dia_local`,
  `nonempty_s5FiniteTwoPartProof_anselm_global_dia_local`,
  `not_s5LocalConsequence_generalOntologicalPremises_box`,
  `not_s5LocalDerivable_generalOntologicalPremises_box`,
  `isEmpty_s5FiniteTwoPartProof_local_generalOntologicalPremises`,
  `s5LocalDerivable_repairedOntologicalPremises_box`,
  `s5LocalConsequence_repairedOntologicalPremises_box`,
  `s5GlobalDerivable_generalOntologicalPremises_iff_s5LocalDerivable_repaired`,
  `s5Theorem_necessitatedAnselmPrinciple_iff_dia_imp_box`,
  `s5LocalDerivable_insert_dia_box_iff_necessitatedAnselmPrinciple`,
  `s5LocalConsequence_insert_dia_box_iff_necessitatedAnselmPrinciple`.
- Second-order prefixing equivalence and partial necessitation of Gödel's axioms:
  `soGlobalDerivable_of_soTwoPartDerivable_soBoxSet`,
  `soGlobalDerivable_iff_soLocalDerivable_soBoxSet`,
  `soGlobalDerivable_godelAxiomSet_iff_soLocalDerivable_necessitated`,
  `soTwoPartDerivable_iff_soLocalDerivable_union_soBoxSet`, `godelStructuralAxiomSet`,
  `soTwoPartDerivable_godelStructural_global_ax3_local`,
  `soLocalDerivable_ax3_and_necessitated_godelStructural`,
  `validInModel_godelLocalCountermodel_of_ne_godelDefNE`,
  `validInModel_godelLocalCountermodel_iff_ne_godelDefNE`,
  `not_soLocalDerivable_unnecessitated_defNE_conclusion`.
- Modal collapse, direct Gödel three-step derivations, and nontrivial countermodels:
  `s5_collapse_modalIff_of_unrestricted_local_nec`, `exists_consistent_s5_collapse_relation`,
  `soLocalDerivable_step2_of_box_step1`, `soLocalDerivable_step3_of_box_step1`,
  `soLocalDerivable_conclusion_of_box_step1`, `not_soLocalDerivable_step1_and_dia_step2`,
  `not_soLocalDerivable_step1_and_dia_conclusion`,
  `not_soLocalDerivable_conditional_and_dia_conclusion`, `eq_id_of_validInModel_godelAxiomSet`,
  `exists_nontrivial_s5_soKripkeModel_local_godelAxiomSet_not_conclusion`.

## Source correspondence

- `main.tex` (`arXiv:2205.10632v1`, Abstract, lines 12–14):
  damage to modal consequence under unrestricted necessitation on assumptions and preservation of
  $\mathrm{S5}$ by assuming some axioms of the ontological argument in necessitated form.
- `main.tex` (`arXiv:2205.10632v1`, Section 2, lines 29–47):
  propositional $\mathrm{S5}$ Hilbert system, local versus global consequence, and two-part
  Fitting–Mendelsohn modal derivations.
- `main.tex` (`arXiv:2205.10632v1`, Section 3, lines 48–65):
  $\Box$-prefixing of global $\mathrm{S5}$ theories, repair and minimality of
  $\Box(Q \to \Box Q)$, and necessitation of Gödel's ontological axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10632

/-! ### Part 1: Propositional General Ontological Argument in S5 Consequence and Proof Theory -/

section PropositionalOntologicalConsequence
universe u
variable {K : Type u}

/-- Global $\mathrm{S5}$ derivation of $\Diamond Q \to \Diamond\Box Q$ from
`generalOntologicalPremises Q` via necessitation on Anselm's principle $Q \to \Box Q$. -/
theorem s5GlobalDerivable_generalOntologicalPremises_dia_imp_dia_box (Q : ModalFormula K) :
    S5GlobalDerivable (generalOntologicalPremises Q) (Q.dia.imp Q.box.dia) := by
  have hAns : S5GlobalDerivable (generalOntologicalPremises Q) (anselmPrinciple Q) :=
    .globalPrem (mem_generalOntologicalPremises_iff.mpr (.inr rfl))
  rw [anselmPrinciple_def] at hAns
  exact S5GlobalDerivable.dia_imp hAns

/-- Global $\mathrm{S5}$ derivation of $\Diamond Q \to \Box Q$ from `generalOntologicalPremises Q`
by combining necessitation on Anselm's principle with the $\mathrm{S5}$ axiom
$\Diamond\Box Q \to \Box Q$. -/
theorem s5GlobalDerivable_generalOntologicalPremises_dia_imp_box (Q : ModalFormula K) :
    S5GlobalDerivable (generalOntologicalPremises Q) (Q.dia.imp Q.box) :=
  (s5GlobalDerivable_generalOntologicalPremises_dia_imp_dia_box Q).imp_trans (.axiomS5 Q)

/-- Global $\mathrm{S5}$ derivation of $\Box Q$ from the unnecessitated premises
`generalOntologicalPremises Q` ($\{\Diamond Q, Q \to \Box Q\}$). -/
theorem s5GlobalDerivable_generalOntologicalPremises_box (Q : ModalFormula K) :
    S5GlobalDerivable (generalOntologicalPremises Q) Q.box :=
  .mp (s5GlobalDerivable_generalOntologicalPremises_dia_imp_box Q)
    (.globalPrem (mem_generalOntologicalPremises_iff.mpr (.inl rfl)))

/-- Global $\mathrm{S5}$ semantic consequence of $\Box Q$ from `generalOntologicalPremises Q`. -/
theorem s5GlobalConsequence_generalOntologicalPremises_box (Q : ModalFormula K) :
    S5GlobalConsequence (generalOntologicalPremises Q) Q.box :=
  (s5GlobalDerivable_generalOntologicalPremises_box Q).sound

/-- Two-part Fitting–Mendelsohn $\mathrm{S5}$ derivability of $\Box Q$ taking Anselm's principle
$Q \to \Box Q$ as a global assumption and $\Diamond Q$ as a local assumption. -/
theorem s5TwoPartDerivable_anselm_global_dia_local (Q : ModalFormula K) :
    S5TwoPartDerivable {anselmPrinciple Q} {Q.dia} Q.box := by
  have hAns : S5GlobalDerivable {anselmPrinciple Q} (Q.imp Q.box) := by
    rw [← anselmPrinciple_def]; exact .globalPrem rfl
  exact .mp (.ofGlobal ((S5GlobalDerivable.dia_imp hAns).imp_trans (.axiomS5 Q))) (.localPrem rfl)

/-- Existence of an explicit finite two-part Fitting–Mendelsohn proof of $\Box Q$ from global
premise $\{Q \to \Box Q\}$ and local premise $\{\Diamond Q\}$. -/
theorem nonempty_s5FiniteTwoPartProof_anselm_global_dia_local (Q : ModalFormula K) :
    Nonempty (S5FiniteTwoPartProof {anselmPrinciple Q} {Q.dia} Q.box) :=
  exists_s5FiniteTwoPartProof_iff_s5TwoPartDerivable.mpr
    (s5TwoPartDerivable_anselm_global_dia_local Q)

/-- Failure of local $\mathrm{S5}$ semantic consequence for the unnecessitated general ontological
argument: $\Box p_k$ is not a local $\mathrm{S5}$ consequence of
`generalOntologicalPremises (ModalFormula.var k)`. -/
theorem not_s5LocalConsequence_generalOntologicalPremises_box (k : K) :
    ¬ S5LocalConsequence (generalOntologicalPremises (ModalFormula.var k))
      (ModalFormula.var k).box := by
  intro h
  rcases s5_general_ontological_local_counterexample k with
    ⟨hRefl, hTrans, hSymm, hPrem, -, -, -, hNotBox⟩
  exact hNotBox ((s5LocalConsequence_iff_s5TwoTierConsequence.mp h).satisfies_any_univ
    ⟨hRefl, hTrans, hSymm⟩ (validInModelSet_empty _ _) (satisfiesSet_iff.mpr hPrem))

/-- Failure of local $\mathrm{S5}$ derivability (without necessitation on local assumptions) for
the unnecessitated general ontological argument. -/
theorem not_s5LocalDerivable_generalOntologicalPremises_box (k : K) :
    ¬ S5LocalDerivable (generalOntologicalPremises (ModalFormula.var k))
      (ModalFormula.var k).box :=
  fun h ↦ not_s5LocalConsequence_generalOntologicalPremises_box k h.sound

/-- Nonexistence of any finite two-part Fitting–Mendelsohn proof of $\Box p_k$ with empty global
part and local premises `generalOntologicalPremises (ModalFormula.var k)`. -/
theorem isEmpty_s5FiniteTwoPartProof_local_generalOntologicalPremises (k : K) :
    IsEmpty (S5FiniteTwoPartProof ∅ (generalOntologicalPremises (ModalFormula.var k))
      (ModalFormula.var k).box) :=
  ⟨fun p ↦ not_s5LocalDerivable_generalOntologicalPremises_box k
    (s5LocalDerivable_iff.mpr (exists_s5FiniteTwoPartProof_iff_s5TwoPartDerivable.mp ⟨p⟩))⟩

/-- Local $\mathrm{S5}$ derivability of $\Box Q$ from `repairedOntologicalPremises Q`
($\{\Diamond Q, \Box(Q \to \Box Q)\}$), without applying necessitation to local premises. -/
theorem s5LocalDerivable_repairedOntologicalPremises_box (Q : ModalFormula K) :
    S5LocalDerivable (repairedOntologicalPremises Q) Q.box := by
  rw [s5LocalDerivable_iff]
  have hNecAns : S5TwoPartDerivable ∅ (repairedOntologicalPremises Q) (Q.imp Q.box).box := by
    rw [← anselmPrinciple_def, ← necessitatedAnselmPrinciple_def]
    exact .localPrem (mem_repairedOntologicalPremises_iff.mpr (.inr rfl))
  have hDia : S5TwoPartDerivable ∅ (repairedOntologicalPremises Q) Q.dia :=
    .localPrem (mem_repairedOntologicalPremises_iff.mpr (.inl rfl))
  exact .mp (.ofGlobal (.axiomS5 Q)) (.mp (.dia_imp_dia_of_box_imp hNecAns) hDia)

/-- Existence of an explicit finite purely local Fitting–Mendelsohn proof of $\Box Q$ from
`repairedOntologicalPremises Q`. -/
theorem nonempty_s5FiniteTwoPartProof_local_repairedOntologicalPremises (Q : ModalFormula K) :
    Nonempty (S5FiniteTwoPartProof ∅ (repairedOntologicalPremises Q) Q.box) :=
  exists_s5FiniteTwoPartProof_iff_s5TwoPartDerivable.mpr
    (s5LocalDerivable_iff.mp (s5LocalDerivable_repairedOntologicalPremises_box Q))

/-- Local $\mathrm{S5}$ semantic consequence of $\Box Q$ from `repairedOntologicalPremises Q`. -/
theorem s5LocalConsequence_repairedOntologicalPremises_box (Q : ModalFormula K) :
    S5LocalConsequence (repairedOntologicalPremises Q) Q.box :=
  (s5LocalDerivable_repairedOntologicalPremises_box Q).sound

/-- Because $\Diamond Q \leftrightarrow \Box\Diamond Q$ is an $\mathrm{S5}$ theorem, local
$\mathrm{S5}$ derivability from `repairedOntologicalPremises Q` coincides with local derivability
from the fully $\Box$-prefixed set `boxSet (generalOntologicalPremises Q)`. -/
theorem s5LocalDerivable_repaired_iff_boxSet_generalOntologicalPremises
    {Q A : ModalFormula K} :
    S5LocalDerivable (repairedOntologicalPremises Q) A ↔
      S5LocalDerivable (boxSet (generalOntologicalPremises Q)) A := by
  simp only [s5LocalDerivable_iff]
  refine ⟨S5TwoPartDerivable.trans_local fun B hB ↦ ?_,
    S5TwoPartDerivable.trans_local fun B hB ↦ ?_⟩
  · rcases mem_repairedOntologicalPremises_iff.mp hB with rfl | rfl
    · have hBoxDia : S5TwoPartDerivable ∅ (boxSet (generalOntologicalPremises Q)) Q.dia.box :=
        .localPrem (mem_boxSet_iff.mpr ⟨Q.dia, mem_generalOntologicalPremises_iff.mpr (.inl rfl),
          rfl⟩)
      exact .mp (.ofGlobal (.axiomT Q.dia)) hBoxDia
    · rw [necessitatedAnselmPrinciple_def]
      exact .localPrem (mem_boxSet_iff.mpr
        ⟨anselmPrinciple Q, mem_generalOntologicalPremises_iff.mpr (.inr rfl), rfl⟩)
  · rcases mem_boxSet_iff.mp hB with ⟨C, hC, rfl⟩
    rcases mem_generalOntologicalPremises_iff.mp hC with rfl | rfl
    · exact .mp (.ofGlobal (.axiomFive ∅ Q))
        (.localPrem (mem_repairedOntologicalPremises_iff.mpr (.inl rfl)))
    · rw [← necessitatedAnselmPrinciple_def]
      exact .localPrem (mem_repairedOntologicalPremises_iff.mpr (.inr rfl))

/-- Global $\mathrm{S5}$ derivability from `generalOntologicalPremises Q` coincides with local
$\mathrm{S5}$ derivability from `repairedOntologicalPremises Q` (necessitating Anselm's principle
alone suffices). -/
theorem s5GlobalDerivable_generalOntologicalPremises_iff_s5LocalDerivable_repaired
    {Q A : ModalFormula K} :
    S5GlobalDerivable (generalOntologicalPremises Q) A ↔
      S5LocalDerivable (repairedOntologicalPremises Q) A :=
  s5GlobalDerivable_iff_s5LocalDerivable_boxSet.trans
    s5LocalDerivable_repaired_iff_boxSet_generalOntologicalPremises.symm

/-- Pure $\mathrm{S5}$ theoremhood of the biconditional
$\Box(Q \to \Box Q) \leftrightarrow (\Diamond Q \to \Box Q)$. -/
theorem s5Theorem_necessitatedAnselmPrinciple_iff_dia_imp_box (Q : ModalFormula K) :
    S5Theorem (modalIff (necessitatedAnselmPrinciple Q) (Q.dia.imp Q.box)) := by
  refine s5Theorem_iff_validOnAllS5Frames.mpr fun W R hR V w ↦ ?_
  have : R.IsTrans := hR.isTrans
  have : R.IsSymm := hR.isSymm
  rw [satisfies_modalIff]
  exact s5_necessitatedAnselmPrinciple_iff_dia_imp_box V w Q

/-- Syntactic minimality of $\Box(Q \to \Box Q)$: a local $\mathrm{S5}$ assumption set $\Delta$
together with $\Diamond Q$ locally derives $\Box Q$ iff $\Delta$ locally derives
`necessitatedAnselmPrinciple Q`. -/
theorem s5LocalDerivable_insert_dia_box_iff_necessitatedAnselmPrinciple
    {Δ : Set (ModalFormula K)} {Q : ModalFormula K} :
    S5LocalDerivable (insert Q.dia Δ) Q.box ↔
      S5LocalDerivable Δ (necessitatedAnselmPrinciple Q) := by
  rw [s5LocalDerivable_insert_iff_imp, s5LocalDerivable_iff, s5LocalDerivable_iff]
  have hIff : S5GlobalDerivable ∅ (modalIff (necessitatedAnselmPrinciple Q) (Q.dia.imp Q.box)) :=
    s5Theorem_iff.mp (s5Theorem_necessitatedAnselmPrinciple_iff_dia_imp_box Q)
  exact ⟨fun h ↦ .mp (.ofGlobal hIff.modalIff_mpr) h,
    fun h ↦ .mp (.ofGlobal hIff.modalIff_mp) h⟩

/-- Semantic minimality of $\Box(Q \to \Box Q)$: a local $\mathrm{S5}$ assumption set $\Delta$
together with $\Diamond Q$ locally entails $\Box Q$ iff $\Delta$ locally entails
`necessitatedAnselmPrinciple Q`. -/
theorem s5LocalConsequence_insert_dia_box_iff_necessitatedAnselmPrinciple
    {Δ : Set (ModalFormula K)} {Q : ModalFormula K} :
    S5LocalConsequence (insert Q.dia Δ) Q.box ↔
      S5LocalConsequence Δ (necessitatedAnselmPrinciple Q) := by
  rw [← s5LocalDerivable_iff_s5LocalConsequence, ← s5LocalDerivable_iff_s5LocalConsequence]
  exact s5LocalDerivable_insert_dia_box_iff_necessitatedAnselmPrinciple

end PropositionalOntologicalConsequence

/-! ### Part 2: Second-Order S5 Prefixing Equivalence and Partial Necessitation of Gödel's Axioms -/

section SecondOrderPartialNecessitation

private lemma isClosed_box_of_isClosed {B : SOModalFormula} (hB : B.IsClosed) :
    B.box.IsClosed := by
  rw [SOModalFormula.isClosed_iff] at hB ⊢
  exact ⟨fun x ↦ hB.1 x, fun p ↦ hB.2 p⟩

private lemma soTwoPartDerivable_trans_local_of_isClosed {Γ Δ₁ Δ₂ : Set SOModalFormula}
    (hClosed : ∀ D ∈ Δ₂, D.IsClosed) (hsub : ∀ C ∈ Δ₁, SOTwoPartDerivable Γ Δ₂ C)
    {A : SOModalFormula} (h : SOTwoPartDerivable Γ Δ₁ A) :
    SOTwoPartDerivable Γ Δ₂ A := by
  induction h with
  | ofGlobal hA => exact .ofGlobal hA
  | localPremise hC => exact hsub _ hC
  | mp _ _ ihAB ihA => exact .mp ihAB ihA
  | genInd x _ _ ihA =>
    exact .genInd x (fun D hD ↦ (SOModalFormula.isClosed_iff.mp (hClosed D hD)).1 x) ihA
  | genPred p _ _ ihA =>
    exact .genPred p (fun D hD ↦ (SOModalFormula.isClosed_iff.mp (hClosed D hD)).2 p) ihA

/-- Any second-order two-part $\mathrm{S5}$ derivation from global premises $\Gamma$ and
$\Box$-prefixed local premises `soBoxSet Γ'` yields a global derivation from $\Gamma \cup \Gamma'$.
-/
theorem soGlobalDerivable_of_soTwoPartDerivable_soBoxSet {Γ Γ' : Set SOModalFormula}
    {A : SOModalFormula} (h : SOTwoPartDerivable Γ (soBoxSet Γ') A) :
    SOGlobalDerivable (Γ ∪ Γ') A := by
  induction h with
  | ofGlobal hA => exact hA.mono Set.subset_union_left
  | localPremise hC =>
    rcases mem_soBoxSet_iff.mp hC with ⟨B, hB, rfl⟩
    exact .nec (.premise (.inr hB))
  | mp _ _ ihAB ihA => exact .mp ihAB ihA
  | genInd x _ _ ihA => exact .genInd x ihA
  | genPred p _ _ ihA => exact .genPred p ihA

/-- Closed-theory $\mathrm{S5}$ prefixing equivalence in second-order modal logic: when every
formula in $\Gamma$ is closed, global derivability from $\Gamma$ (with unrestricted necessitation)
coincides with purely local derivability from $\Box\Gamma$ (without necessitation on premises). -/
theorem soGlobalDerivable_iff_soLocalDerivable_soBoxSet {Γ : Set SOModalFormula}
    (hClosed : ∀ B ∈ Γ, B.IsClosed) {A : SOModalFormula} :
    SOGlobalDerivable Γ A ↔ SOLocalDerivable (soBoxSet Γ) A := by
  refine ⟨soLocalDerivable_soBoxSet_of_soGlobalDerivable hClosed, fun h ↦ ?_⟩
  have hu := soGlobalDerivable_of_soTwoPartDerivable_soBoxSet (soLocalDerivable_iff.mp h)
  rwa [Set.empty_union] at hu

/-- Exact syntactic equivalence between global second-order $\mathrm{S5}$ derivability from
`godelAxiomSet` and local second-order $\mathrm{S5}$ derivability from `necessitatedGodelAxiomSet`.
-/
theorem soGlobalDerivable_godelAxiomSet_iff_soLocalDerivable_necessitated
    {A : SOModalFormula} :
    SOGlobalDerivable godelAxiomSet A ↔ SOLocalDerivable necessitatedGodelAxiomSet A := by
  rw [necessitatedGodelAxiomSet_def]
  exact soGlobalDerivable_iff_soLocalDerivable_soBoxSet fun _ hB ↦
    isClosed_of_mem_godelAxiomSet hB

/-- Two-part second-order $\mathrm{S5}$ prefixing equivalence for closed premise sets $\Gamma$ and
$\Delta$: `SOTwoPartDerivable Γ Δ A` holds iff `SOLocalDerivable (Δ ∪ soBoxSet Γ) A`. -/
theorem soTwoPartDerivable_iff_soLocalDerivable_union_soBoxSet {Γ Δ : Set SOModalFormula}
    (hClosedΓ : ∀ B ∈ Γ, B.IsClosed) (hClosedΔ : ∀ D ∈ Δ, D.IsClosed) {A : SOModalFormula} :
    SOTwoPartDerivable Γ Δ A ↔ SOLocalDerivable (Δ ∪ soBoxSet Γ) A := by
  have hClosedUnion : ∀ C ∈ Δ ∪ soBoxSet Γ, C.IsClosed := by
    rintro C (hD | hBox)
    · exact hClosedΔ C hD
    · rcases mem_soBoxSet_iff.mp hBox with ⟨B, hB, rfl⟩
      exact isClosed_box_of_isClosed (hClosedΓ B hB)
  rw [soLocalDerivable_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | ofGlobal hA =>
      exact soTwoPartDerivable_trans_local_of_isClosed hClosedUnion
        (fun _ hC ↦ .localPremise (.inr hC))
        (soLocalDerivable_iff.mp (soLocalDerivable_soBoxSet_of_soGlobalDerivable hClosedΓ hA))
    | localPremise hC => exact .localPremise (.inl hC)
    | mp _ _ ihAB ihA => exact .mp ihAB ihA
    | genInd x _ _ ihA =>
      exact .genInd x (fun C hC ↦ (SOModalFormula.isClosed_iff.mp (hClosedUnion C hC)).1 x) ihA
    | genPred p _ _ ihA =>
      exact .genPred p (fun C hC ↦ (SOModalFormula.isClosed_iff.mp (hClosedUnion C hC)).2 p) ihA
  · induction h with
    | ofGlobal hA => exact .ofGlobal (hA.mono (Set.empty_subset Γ))
    | localPremise hC =>
      rcases hC with hD | hBox
      · exact .localPremise hD
      · rcases mem_soBoxSet_iff.mp hBox with ⟨B, hB, rfl⟩
        exact .ofGlobal (.nec (.premise hB))
    | mp _ _ ihAB ihA => exact .mp ihAB ihA
    | genInd x _ _ ihA =>
      exact .genInd x (fun D hD ↦ (SOModalFormula.isClosed_iff.mp (hClosedΔ D hD)).1 x) ihA
    | genPred p _ _ ihA =>
      exact .genPred p (fun D hD ↦ (SOModalFormula.isClosed_iff.mp (hClosedΔ D hD)).2 p) ihA

/-- Structural subset of Gödel's axioms and definitions excluding the positivity assertion
$\mathcal{P}(G)$ (`godelAx3`). -/
@[expose] def godelStructuralAxiomSet : Set SOModalFormula :=
  {godelDefG, godelDefNE, godelAx1a, godelAx1b, godelAx2, godelAx4, godelAx5}

/-- Definitional expansion of `godelStructuralAxiomSet`. -/
lemma godelStructuralAxiomSet_def : godelStructuralAxiomSet =
    {godelDefG, godelDefNE, godelAx1a, godelAx1b, godelAx2, godelAx4, godelAx5} := rfl

/-- Membership characterization for `godelStructuralAxiomSet`. -/
@[simp, grind =] theorem mem_godelStructuralAxiomSet_iff {A : SOModalFormula} :
    A ∈ godelStructuralAxiomSet ↔
      A = godelDefG ∨ A = godelDefNE ∨ A = godelAx1a ∨ A = godelAx1b ∨
        A = godelAx2 ∨ A = godelAx4 ∨ A = godelAx5 := by
  simp [godelStructuralAxiomSet_def]

/-- `godelStructuralAxiomSet` is a subset of `godelAxiomSet`. -/
theorem godelStructuralAxiomSet_subset_godelAxiomSet :
    godelStructuralAxiomSet ⊆ godelAxiomSet := by
  intro B hB
  rcases mem_godelStructuralAxiomSet_iff.mp hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

/-- Adding `godelAx3` to `godelStructuralAxiomSet` recovers the full `godelAxiomSet`. -/
theorem insert_godelAx3_godelStructuralAxiomSet :
    insert godelAx3 godelStructuralAxiomSet = godelAxiomSet := by
  ext B; simp only [Set.mem_insert_iff, mem_godelStructuralAxiomSet_iff, mem_godelAxiomSet_iff]
  grind

/-- Every formula in `godelStructuralAxiomSet` is closed. -/
theorem isClosed_of_mem_godelStructuralAxiomSet {B : SOModalFormula}
    (hB : B ∈ godelStructuralAxiomSet) : B.IsClosed :=
  isClosed_of_mem_godelAxiomSet (godelStructuralAxiomSet_subset_godelAxiomSet hB)

/-- Partial necessitation equivalence for `godelAx3`: because $\Box\mathrm{Ax}_4$ locally entails
$\mathcal{P}(G) \to \Box\mathcal{P}(G)$, leaving `godelAx3` unnecessitated alongside
`soBoxSet godelStructuralAxiomSet` has the exact same local deductive consequences as
`necessitatedGodelAxiomSet`. -/
theorem soLocalDerivable_ax3_and_necessitated_godelStructural_iff {A : SOModalFormula} :
    SOLocalDerivable (insert godelAx3 (soBoxSet godelStructuralAxiomSet)) A ↔
      SOLocalDerivable necessitatedGodelAxiomSet A := by
  let Δ : Set SOModalFormula := insert godelAx3 (soBoxSet godelStructuralAxiomSet)
  have hClosedΔ : ∀ D ∈ Δ, D.IsClosed := by
    intro D hD; rcases Set.mem_insert_iff.mp hD with rfl | hBox
    · exact isClosed_of_mem_godelAxiomSet (by simp)
    · rcases mem_soBoxSet_iff.mp hBox with ⟨B, hB, rfl⟩
      exact isClosed_box_of_isClosed (isClosed_of_mem_godelStructuralAxiomSet hB)
  have hClosedFull : ∀ D ∈ necessitatedGodelAxiomSet, D.IsClosed := by
    intro D hD; rcases mem_necessitatedGodelAxiomSet_iff.mp hD with ⟨B, hB, rfl⟩
    exact isClosed_box_of_isClosed (isClosed_of_mem_godelAxiomSet hB)
  simp only [soLocalDerivable_iff]
  refine ⟨soTwoPartDerivable_trans_local_of_isClosed hClosedFull fun C hC ↦ ?_,
    soTwoPartDerivable_trans_local_of_isClosed hClosedΔ fun C hC ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hC with rfl | hBox
    · exact .mp (.ofGlobal (.axTModal godelAx3))
        (.localPremise (mem_necessitatedGodelAxiomSet_iff.mpr ⟨godelAx3, by simp, rfl⟩))
    · rcases mem_soBoxSet_iff.mp hBox with ⟨B, hB, rfl⟩
      exact .localPremise (mem_necessitatedGodelAxiomSet_iff.mpr
        ⟨B, godelStructuralAxiomSet_subset_godelAxiomSet hB, rfl⟩)
  · rcases mem_necessitatedGodelAxiomSet_iff.mp hC with ⟨B, hB, rfl⟩
    rw [← insert_godelAx3_godelStructuralAxiomSet, Set.mem_insert_iff] at hB
    rcases hB with rfl | hStruct
    · have hAx4Box : SOTwoPartDerivable ∅ Δ godelAx4.box :=
        .localPremise (Set.mem_insert_of_mem _ (mem_soBoxSet_iff.mpr ⟨godelAx4, by simp, rfl⟩))
      have hAx4 : SOTwoPartDerivable ∅ Δ godelAx4 :=
        .mp (.ofGlobal (.axTModal godelAx4)) hAx4Box
      have hImp : SOTwoPartDerivable ∅ Δ (godelAx3.imp godelAx3.box) := by
        rw [godelAx4_def] at hAx4
        rw [godelAx3_def]
        exact .mp (.ofGlobal (.axAllPredElim 0 .godlike
          ((SOModalFormula.pos (.var 0)).imp ((SOModalFormula.pos (.var 0)).box)) rfl)) hAx4
      exact .mp hImp (.localPremise (Set.mem_insert godelAx3 _))
    · exact .localPremise (Set.mem_insert_of_mem _ (mem_soBoxSet_iff.mpr ⟨B, hStruct, rfl⟩))

/-- Partial necessitation suffices for Gödel's conclusion when `godelStructuralAxiomSet` is
necessitated and `godelAx3` ($\mathcal{P}(G)$) is assumed locally without $\Box$. -/
theorem soLocalDerivable_ax3_and_necessitated_godelStructural :
    SOLocalDerivable (insert godelAx3 (soBoxSet godelStructuralAxiomSet))
      godelConclusionFormula :=
  soLocalDerivable_ax3_and_necessitated_godelStructural_iff.mpr
    godel_local_derivable_conclusion_of_necessitated

/-- Two-part Fitting–Mendelsohn derivability of Gödel's conclusion $\Box \exists x_1\, G(x_1)$
from global `godelStructuralAxiomSet` and purely local `{godelAx3}`. -/
theorem soTwoPartDerivable_godelStructural_global_ax3_local :
    SOTwoPartDerivable godelStructuralAxiomSet {godelAx3} godelConclusionFormula := by
  have hClosedS : ∀ B ∈ godelStructuralAxiomSet, B.IsClosed :=
    fun _ hB ↦ isClosed_of_mem_godelStructuralAxiomSet hB
  have hClosed3 : ∀ D ∈ ({godelAx3} : Set SOModalFormula), D.IsClosed := by
    intro D hD; rw [Set.mem_singleton_iff] at hD; subst hD
    exact isClosed_of_mem_godelAxiomSet (by simp)
  rw [soTwoPartDerivable_iff_soLocalDerivable_union_soBoxSet hClosedS hClosed3,
    Set.singleton_union]
  exact soLocalDerivable_ax3_and_necessitated_godelStructural

/-- Deductive consistency of the partially necessitated premise set
`insert godelAx3 (soBoxSet godelStructuralAxiomSet)`. -/
theorem not_soLocalDerivable_ax3_and_necessitated_godelStructural_bot :
    ¬ SOLocalDerivable (insert godelAx3 (soBoxSet godelStructuralAxiomSet))
      SOModalFormula.bot :=
  fun h ↦ not_soLocalDerivable_necessitatedGodelAxiomSet_bot
    (soLocalDerivable_ax3_and_necessitated_godelStructural_iff.mp h)

/-- Every axiom and definition in `godelAxiomSet` except `godelDefNE` holds globally across all
worlds of `godelLocalCountermodel`. -/
theorem validInModel_godelLocalCountermodel_of_ne_godelDefNE {B : SOModalFormula}
    (hB : B ∈ godelAxiomSet) (hne : B ≠ godelDefNE) :
    B.ValidInModel godelLocalCountermodel := by
  rw [SOModalFormula.validInModel_iff]
  intro ρI ρP w
  rcases mem_godelAxiomSet_iff.mp hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [godelDefG_def, godelLocalCountermodel_def]
    intro d
    rw [SOModalFormula.satisfies_iff]
    refine ⟨fun hd X hX ↦ ?_, fun h ↦ ?_⟩
    · have hw1 : w = 1 := by simpa using hd
      subst hw1
      simpa using hX
    · have h1 := h (fun u ↦ if u = 1 then Set.univ else ∅) (by simp)
      simpa using h1
  · exact False.elim (hne rfl)
  · rw [godelAx1a_def, godelLocalCountermodel_def]
    exact fun _ hneg hpos ↦ hneg hpos
  · rw [godelAx1b_def, godelLocalCountermodel_def]
    intro X hnot
    simpa using hnot
  · rw [godelAx2_def, godelLocalCountermodel_def]
    intro X Y hconj
    rw [SOModalFormula.satisfies_and] at hconj
    have h1X : () ∈ X 1 := by simpa using hconj.1
    have hstep := hconj.2 1 trivial ()
    simpa using hstep (by simpa using h1X)
  · rw [godelAx3_def, godelLocalCountermodel_def]; simp
  · rw [godelAx4_def, godelLocalCountermodel_def]
    intro X hX v _
    simpa using hX
  · rw [godelAx5_def, godelLocalCountermodel_def]; simp

private lemma not_soTwoPartDerivable_godelLocalCountermodel_conclusion
    {Γ Δ : Set SOModalFormula}
    (hΓ : ∀ B ∈ Γ, B.ValidInModel godelLocalCountermodel)
    (hΔ : ∀ C ∈ Δ, C.Satisfies godelLocalCountermodel (fun _ ↦ ()) (fun _ _ ↦ ∅) 0) :
    ¬ SOTwoPartDerivable Γ Δ godelConclusionFormula := by
  intro hderiv
  rcases exists_s5_soKripkeModel_local_godelAxiomSet_not_conclusion with
    ⟨hRefl, hTrans, hSymm, -, -, -, -, -, -, -, hNotConcl⟩
  have : godelLocalCountermodel.R.IsRefl := hRefl
  have : godelLocalCountermodel.R.IsTrans := hTrans
  have : godelLocalCountermodel.R.IsSymm := hSymm
  exact hNotConcl (hderiv.sound hΓ hΔ)

/-- Sharp characterization in `godelLocalCountermodel`: a member $B \in \mathrm{godelAxiomSet}$ is
globally valid in `godelLocalCountermodel` iff $B \ne \mathrm{godelDefNE}$. -/
theorem validInModel_godelLocalCountermodel_iff_ne_godelDefNE {B : SOModalFormula}
    (hB : B ∈ godelAxiomSet) :
    B.ValidInModel godelLocalCountermodel ↔ B ≠ godelDefNE := by
  refine ⟨fun hValid hEq ↦ ?_, validInModel_godelLocalCountermodel_of_ne_godelDefNE hB⟩
  subst hEq
  refine not_soTwoPartDerivable_godelLocalCountermodel_conclusion (Δ := ∅) (fun D hD ↦ ?_)
    (fun _ h ↦ False.elim h) (.ofGlobal godel_global_derivable_conclusion)
  by_cases hDEq : D = godelDefNE
  · exact hDEq ▸ hValid
  · exact validInModel_godelLocalCountermodel_of_ne_godelDefNE hD hDEq

/-- At world `0` of `godelLocalCountermodel`, unnecessitated `godelDefNE` holds alongside the
necessitated form of all seven remaining members of `godelAxiomSet`. -/
theorem satisfies_godelLocalCountermodel_zero_unnecessitated_defNE {C : SOModalFormula}
    (hC : C ∈ insert godelDefNE (soBoxSet (godelAxiomSet \ {godelDefNE})))
    (ρI : ℕ → Unit) (ρP : ℕ → (Fin 2 → Set Unit)) :
    C.Satisfies godelLocalCountermodel ρI ρP 0 := by
  rcases Set.mem_insert_iff.mp hC with rfl | hBox
  · exact satisfies_godelLocalCountermodel_zero_of_mem_godelAxiomSet (by simp) ρI ρP
  · rcases mem_soBoxSet_iff.mp hBox with ⟨B, hBdiff, rfl⟩
    rcases Set.mem_sdiff_singleton.mp hBdiff with ⟨hB, hne⟩
    exact fun v _ ↦ validInModel_godelLocalCountermodel_of_ne_godelDefNE hB hne ρI ρP v

/-- Leaving `godelDefNE` unnecessitated prevents locally deriving Gödel's conclusion
$\Box \exists x_1\, G(x_1)$, even when all seven remaining axioms and definitions in
`godelAxiomSet` are assumed in necessitated form. -/
theorem not_soLocalDerivable_unnecessitated_defNE_conclusion :
    ¬ SOLocalDerivable (insert godelDefNE (soBoxSet (godelAxiomSet \ {godelDefNE})))
      godelConclusionFormula :=
  fun hderiv ↦ not_soTwoPartDerivable_godelLocalCountermodel_conclusion (Γ := ∅)
    (fun _ h ↦ False.elim h)
    (fun _ hC ↦ satisfies_godelLocalCountermodel_zero_unnecessitated_defNE hC _ _)
    (soLocalDerivable_iff.mp hderiv)

/-- Leaving `godelDefNE` as a purely local premise while taking `godelAxiomSet \ {godelDefNE}`
globally fails to derive `godelConclusionFormula` in `SOTwoPartDerivable`. -/
theorem not_soTwoPartDerivable_except_defNE_global_defNE_local_conclusion :
    ¬ SOTwoPartDerivable (godelAxiomSet \ {godelDefNE}) {godelDefNE} godelConclusionFormula :=
  not_soTwoPartDerivable_godelLocalCountermodel_conclusion
    (fun _ hBdiff ↦
      let ⟨hB, hne⟩ := Set.mem_sdiff_singleton.mp hBdiff
      validInModel_godelLocalCountermodel_of_ne_godelDefNE hB hne)
    (fun _ hC ↦ Set.mem_singleton_iff.mp hC ▸
      satisfies_godelLocalCountermodel_zero_of_mem_godelAxiomSet (by simp) _ _)

end SecondOrderPartialNecessitation

/-! ### Part 3: Modal Collapse, Direct Gödel Three-Step Derivations, and Nontrivial Countermodels -/

section ModalCollapseAndDirectDerivations
universe u w d

/-- Full modal collapse $A \leftrightarrow \Box A$ under unrestricted local necessitation: any
consequence relation `Der` containing local premises, deduction, unrestricted necessitation,
modus ponens, and all $\mathrm{S5}$ theorems derives `modalIff A A.box` from `∅`. -/
theorem s5_collapse_modalIff_of_unrestricted_local_nec {K : Type u}
    (Der : Set (ModalFormula K) → ModalFormula K → Prop)
    (hPrem : ∀ S₀ A, A ∈ S₀ → Der S₀ A)
    (hDed : ∀ S₀ A B, Der (insert A S₀) B → Der S₀ (A.imp B))
    (hNec : ∀ S₀ A, Der S₀ A → Der S₀ A.box)
    (hMp : ∀ S₀ A B, Der S₀ (A.imp B) → Der S₀ A → Der S₀ B)
    (hThm : ∀ S₀ A, S5Theorem A → Der S₀ A) (A : ModalFormula K) :
    Der ∅ (modalIff A A.box) := by
  have hImp := hDed ∅ A A.box (hNec (insert A ∅) A (hPrem _ _ (Set.mem_insert A ∅)))
  have hAnd : Der ∅ ((A.imp A.box).imp ((A.box.imp A).imp (modalIff A A.box))) := by
    rw [modalIff_def]; exact hThm ∅ _ (S5GlobalDerivable.andIntro (A.imp A.box) (A.box.imp A))
  exact hMp ∅ _ _ (hMp ∅ _ _ hAnd hImp) (hThm ∅ _ (S5GlobalDerivable.axiomT A))

/-- Non-vacuity witness for `s5_collapse_modalIff_of_unrestricted_local_nec`: there exists a
consistent consequence relation over `ModalFormula K` satisfying local premises, deduction,
unrestricted necessitation, modus ponens, and all $\mathrm{S5}$ theorems. -/
theorem exists_consistent_s5_collapse_relation {K : Type u} :
    ∃ Der : Set (ModalFormula K) → ModalFormula K → Prop,
      (∀ S₀ A, A ∈ S₀ → Der S₀ A) ∧
      (∀ S₀ A B, Der (insert A S₀) B → Der S₀ (A.imp B)) ∧
      (∀ S₀ A, Der S₀ A → Der S₀ A.box) ∧
      (∀ S₀ A B, Der S₀ (A.imp B) → Der S₀ A → Der S₀ B) ∧
      (∀ S₀ A, S5Theorem A → Der S₀ A) ∧ ¬ Der ∅ .bot := by
  let Der : Set (ModalFormula K) → ModalFormula K → Prop :=
    fun S₀ A ↦ ∀ (V : K → Set (ULift.{u} Bool)) (w : ULift.{u} Bool),
      SatisfiesSet SetRel.id V w S₀ → A.Satisfies SetRel.id V w
  have hIdS5 : IsS5Frame (SetRel.id : SetRel (ULift.{u} Bool) (ULift.{u} Bool)) :=
    ⟨⟨fun _ ↦ rfl⟩, ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩, ⟨fun _ _ h ↦ h.symm⟩⟩
  refine ⟨Der, fun _ _ hA _ _ hS ↦ hS _ hA,
    fun _ _ _ h V w hS ↦
      ModalFormula.satisfies_imp.mpr fun hA ↦ h V w (satisfiesSet_insert.mpr ⟨hA, hS⟩),
    fun _ _ h V w hS ↦ ModalFormula.satisfies_box.mpr fun _ hwv ↦
      (SetRel.mem_id.mp hwv) ▸ h V w hS,
    fun _ _ _ hAB hA V w hS ↦ ModalFormula.satisfies_imp.mp (hAB V w hS) (hA V w hS),
    fun _ _ hThm V w _ ↦ (s5Theorem_iff.mp hThm).validInModel hIdS5 (validInModelSet_empty _ _) w,
    fun hBot ↦ hBot (fun _ ↦ ∅) (ULift.up true) (satisfiesSet_empty _ _ _)⟩

private lemma so_imp_trans {Γ : Set SOModalFormula} {A B C : SOModalFormula}
    (h1 : SOGlobalDerivable Γ (A.imp B)) (h2 : SOGlobalDerivable Γ (B.imp C)) :
    SOGlobalDerivable Γ (A.imp C) :=
  .mp (.mp (.axSProp A B C) (.mp (.axKProp (B.imp C) A) h2)) h1
private lemma so_comp_imp {Γ : Set SOModalFormula} (A B C : SOModalFormula) :
    SOGlobalDerivable Γ ((B.imp C).imp ((A.imp B).imp (A.imp C))) :=
  so_imp_trans (.axKProp (B.imp C) A) (.axSProp A B C)
private lemma so_contrapos_ax {Γ : Set SOModalFormula} (A B : SOModalFormula) :
    SOGlobalDerivable Γ ((A.imp B).imp (B.neg.imp A.neg)) :=
  so_imp_trans (.axKProp (A.imp B) B.neg)
    (.mp (.axSProp B.neg (A.imp B) A.neg) (so_comp_imp A B SOModalFormula.bot))
private lemma so_box_imp_dia (A B : SOModalFormula) :
    SOGlobalDerivable ∅ ((A.imp B).box.imp (A.dia.imp B.dia)) :=
  so_imp_trans
    (so_imp_trans (.mp (.axKModal _ _) (.nec (so_contrapos_ax A B))) (.axKModal B.neg A.neg))
    (so_contrapos_ax B.neg.box A.neg.box)
private lemma soTwoPartDerivable_step2_of_box_step1 {Δ : Set SOModalFormula}
    (h : SOTwoPartDerivable ∅ Δ godelStep1Formula.box) :
    SOTwoPartDerivable ∅ Δ godelStep2Formula := by
  rw [godelStep1Formula_def] at h; rw [godelStep2Formula_def, godelDiaExistsFormula_def]
  exact .mp (.ofGlobal (so_box_imp_dia _ _)) h
private lemma soTwoPartDerivable_step3_of_box_step1 {Δ : Set SOModalFormula}
    (h : SOTwoPartDerivable ∅ Δ godelStep1Formula.box) :
    SOTwoPartDerivable ∅ Δ godelStep3Formula :=
  .mp (.mp (.ofGlobal (so_comp_imp _ _ _)) (.ofGlobal (.axS5Modal godelExistsFormula)))
    (soTwoPartDerivable_step2_of_box_step1 h)

/-- Direct local derivation of `godelStep2Formula` from necessitated `godelStep1Formula.box`. -/
theorem soLocalDerivable_step2_of_box_step1 :
    SOLocalDerivable {godelStep1Formula.box} godelStep2Formula :=
  soTwoPartDerivable_step2_of_box_step1 (.localPremise (Set.mem_singleton _))

/-- Direct local derivation of `godelStep3Formula` from necessitated `godelStep1Formula.box`. -/
theorem soLocalDerivable_step3_of_box_step1 :
    SOLocalDerivable {godelStep1Formula.box} godelStep3Formula :=
  soTwoPartDerivable_step3_of_box_step1 (.localPremise (Set.mem_singleton _))

/-- Direct local derivation of `godelConclusionFormula` from
`{godelStep1Formula.box, godelDiaExistsFormula}`. -/
theorem soLocalDerivable_conclusion_of_box_step1 :
    SOLocalDerivable {godelStep1Formula.box, godelDiaExistsFormula} godelConclusionFormula :=
  .mp (soTwoPartDerivable_step3_of_box_step1 (.localPremise (by simp))) (.localPremise (by simp))

private lemma not_local_pair {A B C : SOModalFormula}
    (hA : A.Satisfies godelLocalCountermodel (fun _ ↦ ()) (fun _ _ ↦ ∅) 0)
    (hB : B.Satisfies godelLocalCountermodel (fun _ ↦ ()) (fun _ _ ↦ ∅) 0)
    (hNotC : ¬ C.Satisfies godelLocalCountermodel (fun _ ↦ ()) (fun _ _ ↦ ∅) 0) :
    ¬ SOLocalDerivable {A, B} C := fun hderiv ↦ by
  rcases exists_s5_soKripkeModel_local_godelAxiomSet_not_conclusion with ⟨hR, hT, hS, -⟩
  have : godelLocalCountermodel.R.IsRefl := hR; have : godelLocalCountermodel.R.IsTrans := hT
  have : godelLocalCountermodel.R.IsSymm := hS
  exact hNotC (hderiv.sound fun _ hD ↦
    (Set.mem_insert_iff.mp hD).elim (fun h ↦ h ▸ hA) fun h ↦ Set.mem_singleton_iff.mp h ▸ hB)

/-- Local unprovability of `godelStep2Formula` from unnecessitated step 1 and $\Diamond$. -/
theorem not_soLocalDerivable_step1_and_dia_step2 :
    ¬ SOLocalDerivable {godelStep1Formula, godelDiaExistsFormula} godelStep2Formula :=
  let h := exists_s5_soKripkeModel_local_godelAxiomSet_not_conclusion
  not_local_pair h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1

/-- Local unprovability of `godelConclusionFormula` from unnecessitated step 1 and $\Diamond$. -/
theorem not_soLocalDerivable_step1_and_dia_conclusion :
    ¬ SOLocalDerivable {godelStep1Formula, godelDiaExistsFormula} godelConclusionFormula :=
  let h := exists_s5_soKripkeModel_local_godelAxiomSet_not_conclusion
  not_local_pair h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2

/-- Local unprovability of `godelConclusionFormula` from conditional necessity and $\Diamond$. -/
theorem not_soLocalDerivable_conditional_and_dia_conclusion :
    ¬ SOLocalDerivable {godelConditionalFormula, godelDiaExistsFormula} godelConclusionFormula :=
  let h := exists_s5_soKripkeModel_local_godelAxiomSet_not_conclusion
  not_local_pair h.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2

/-- Sobel's frame-collapse theorem for full second-order $\mathrm{S5}$ semantics: any
nonempty-domain second-order $\mathrm{S5}$ Kripke model validating every axiom in `godelAxiomSet`
has discrete accessibility relation $M.R = \mathrm{id}$. -/
theorem eq_id_of_validInModel_godelAxiomSet {W : Type w} {D : Type d} [Nonempty D]
    {M : SOKripkeModel W D} [M.R.IsRefl] [M.R.IsTrans] [M.R.IsSymm]
    (hValid : ∀ B ∈ godelAxiomSet, B.ValidInModel M) : M.R = SetRel.id := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  ext ⟨w, v⟩; refine ⟨fun hwv ↦ ?_, fun hEq ↦ (SetRel.mem_id.mp hEq) ▸ M.R.refl w⟩
  obtain ⟨g, hg⟩ := SOModalFormula.satisfies_existsInd.mp
    (godel_global_derivable_exists_godlike.sound hValid (fun _ ↦ d₀) (fun _ _ ↦ ∅) w)
  have hEssW := godel_global_derivable_godlike_imp_ess.sound hValid (fun _ ↦ g) (fun _ _ ↦ ∅) w
    (by simpa using hg)
  rw [godelEssFormula_def, SOModalFormula.satisfies_and] at hEssW
  obtain ⟨y, hy⟩ := SOModalFormula.satisfies_existsInd.mp
    (godel_global_derivable_exists_godlike.sound hValid (fun _ ↦ d₀) (fun _ _ ↦ ∅) v)
  have hvw : v = w := by
    simpa using hEssW.2 (fun u ↦ {d : D | u = w}) (by simp) v hwv y (by simpa using hy)
  exact SetRel.mem_id.mpr hvw.symm

/-- Non-degenerate multi-world and multi-individual second-order $\mathrm{S5}$ local countermodel
witnessing failure of Gödel's steps 2 and 3, existence, and conclusion at world `0` while
satisfying all of `godelAxiomSet` locally at `0` and globally validating all axioms except
`godelDefNE`. -/
theorem exists_nontrivial_s5_soKripkeModel_local_godelAxiomSet_not_conclusion :
    ∃ (W D : Type) (_ : Nontrivial W) (_ : Nontrivial D) (M : SOKripkeModel W D) (w₀ : W)
      (ρI : ℕ → D) (ρP : ℕ → (W → Set D)),
      M.R.IsRefl ∧ M.R.IsTrans ∧ M.R.IsSymm ∧ M.R ≠ SetRel.id ∧
        (∃ w : W, (∃ d : D, d ∈ M.godlikeExt w) ∧ (∃ d : D, d ∉ M.godlikeExt w)) ∧
        (∀ B ∈ godelAxiomSet, B ≠ godelDefNE → B.ValidInModel M) ∧
        (∀ B ∈ godelAxiomSet, B.Satisfies M ρI ρP w₀) ∧
        godelConditionalFormula.Satisfies M ρI ρP w₀ ∧
        godelStep1Formula.Satisfies M ρI ρP w₀ ∧ godelDiaExistsFormula.Satisfies M ρI ρP w₀ ∧
        ¬ godelStep2Formula.Satisfies M ρI ρP w₀ ∧ ¬ godelStep3Formula.Satisfies M ρI ρP w₀ ∧
        ¬ godelExistsFormula.Satisfies M ρI ρP w₀ ∧
        ¬ godelConclusionFormula.Satisfies M ρI ρP w₀ := by
  let M : SOKripkeModel (Fin 2) (Fin 2) :=
    { R := Set.univ, posExt := fun _ ↦ {X : Fin 2 → Set (Fin 2) | (0 : Fin 2) ∈ X 1}
      godlikeExt := fun w ↦ if w = 1 then {(0 : Fin 2)} else ∅
      necExistExt := fun w ↦ if w = 1 then {(0 : Fin 2)} else ∅ }
  let ρI : ℕ → Fin 2 := fun _ ↦ 0; let ρP : ℕ → (Fin 2 → Set (Fin 2)) := fun _ _ ↦ ∅
  have hValidOther : ∀ B ∈ godelAxiomSet, B ≠ godelDefNE → B.ValidInModel M := by
    intro B hB hne _ _ w
    rcases mem_godelAxiomSet_iff.mp hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [godelDefG_def]; intro d; rw [SOModalFormula.satisfies_iff]
      refine ⟨fun hd X hX ↦ ?_, fun h ↦ by
        simpa [M] using h (fun u ↦ if u = 1 then {(0 : Fin 2)} else ∅) (by simp [M])⟩
      by_cases hw1 : w = 1
      · subst hw1; have hd0 : d = 0 := by simpa [M] using hd
        subst hd0; simpa [M] using hX
      · simp [M, hw1] at hd
    · exact False.elim (hne rfl)
    · exact fun _ hneg hpos ↦ hneg hpos
    · exact fun _ hnot ↦ hnot
    · rw [godelAx2_def]; intro X Y hconj; rw [SOModalFormula.satisfies_and] at hconj
      exact hconj.2 1 trivial 0 (by simpa [M] using hconj.1)
    · simp [godelAx3_def, M]
    · exact fun _ hX _ _ ↦ hX
    · simp [godelAx5_def, M]
  have hLocal : ∀ B ∈ godelAxiomSet, B.Satisfies M ρI ρP 0 := by
    intro B hB; by_cases hne : B = godelDefNE
    · subst hne; rw [godelDefNE_def]; intro d; rw [SOModalFormula.satisfies_iff]
      refine ⟨fun hd ↦ by simp [M] at hd, fun h ↦ ?_⟩
      let X₀ : Fin 2 → Set (Fin 2) := fun u ↦ if u = 0 then {d} else ∅
      have hEss : (godelEssFormula (.var 0) 0).Satisfies M
          (Function.update ρI 0 d) (Function.update ρP 0 X₀) 0 := by
        rw [godelEssFormula_def, SOModalFormula.satisfies_and]
        refine ⟨by simp [X₀], fun Y hY v _ y hy ↦ ?_⟩
        match v with
        | ⟨0, _⟩ => have hyd : y = d := (by simpa [X₀] using hy); subst hyd; simpa using hY
        | ⟨1, _⟩ => simp [X₀] at hy
      obtain ⟨_, hy⟩ := SOModalFormula.satisfies_existsInd.mp (h X₀ hEss 1 trivial)
      simp [X₀] at hy
    · exact hValidOther B hB hne ρI ρP 0
  have hDia : godelDiaExistsFormula.Satisfies M ρI ρP 0 :=
    SOModalFormula.satisfies_dia.mpr
      ⟨1, trivial, SOModalFormula.satisfies_existsInd.mpr ⟨0, by simp [M]⟩⟩
  have hNoEx0 : ¬ godelExistsFormula.Satisfies M ρI ρP 0 := by
    rw [godelExistsFormula_def, SOModalFormula.satisfies_existsInd]; rintro ⟨_, hd⟩; simp [M] at hd
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, M, 0, ρI, ρP,
    ⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩, ⟨fun _ _ _ ↦ trivial⟩,
    fun hEq ↦ Fin.zero_ne_one (SetRel.mem_id.mp (by rw [← hEq]; trivial)),
    ⟨1, ⟨0, by simp [M]⟩, ⟨1, by simp [M]⟩⟩, hValidOther, hLocal,
    fun h0 ↦ by simp [M] at h0,
    fun hEx ↦ by obtain ⟨_, hd⟩ := SOModalFormula.satisfies_existsInd.mp hEx; simp [M] at hd, hDia,
    fun h2 ↦ by obtain ⟨_, -, hu⟩ :=
      SOModalFormula.satisfies_dia.mp (h2 hDia); exact hNoEx0 (hu 0 trivial),
    fun h3 ↦ hNoEx0 (h3 hDia 0 trivial), hNoEx0, fun hBox ↦ hNoEx0 (hBox 0 trivial)⟩

end ModalCollapseAndDirectDerivations

end Papers.arxiv_2205_10632
