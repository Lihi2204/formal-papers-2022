module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguang Zhao,
   "Correspondence and Canonicity Theory of Quasi-Inequalities and \Pi_2-Statements
   in Modal Subordination Algebras", arXiv:2206.05509 (v1),
   https://arxiv.org/abs/2206.05509. Original paper copyright (c) 2022 Zhiguang Zhao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2206_05509.Duality
public import Papers.arxiv_2206_05509.AlbaSoundness
public import Papers.arxiv_2206_05509.InductiveQuasi

/-!
# Topological Ackermann Lemmas and Canonicity for Quasi-Inequalities

Formalizes Section 9.1 (canonicity, the U-shaped canonicity-via-correspondence argument, and
equivalence with preservation under canonical extensions of modal subordination algebras) and
Section 9.3 (topological truth-set classification, Esakia continuity lemmas, right-handed and
left-handed topological Ackermann lemmas, and admissible soundness of topologically correct
Ackermann rules and $\mathsf{ALBA}$ executions) of Zhiguang Zhao, *Correspondence and Canonicity
Theory of Quasi-Inequalities and $\Pi_2$-Statements in Modal Subordination Algebras*
(`arXiv:2206.05509v1`, lines 1639–1683 and 1789–1887).

## Main declarations

- Truth-set classification: `isClosed_truthSet_of_isSyntacticallyClosed`,
  `isOpen_truthSet_of_isSyntacticallyOpen`, `isClosed_truthSet_updateProp_of_isClosed`,
  `isOpen_truthSet_updateProp_of_isClosed`, `isClosed_truthSet_updateProp_of_isOpen`,
  `isOpen_truthSet_updateProp_of_isOpen`.
- Esakia lemmas & clopen approximation: `preimage_iInter_of_directed_isClosed`,
  `image_iInter_of_directed_isClosed`, `core_iUnion_of_directed_isOpen`,
  `inv_core_iUnion_of_directed_isOpen`, `iInter_union_iInter_of_directed`,
  `iUnion_inter_iUnion_of_directed`,
  `truthSet_updateProp_iInter_of_isSyntacticallyClosed_isPositiveIn`,
  `truthSet_updateProp_iInter_of_isSyntacticallyOpen_isNegativeIn`,
  `truthSet_updateProp_iUnion_of_isSyntacticallyClosed_isNegativeIn`,
  `truthSet_updateProp_iUnion_of_isSyntacticallyOpen_isPositiveIn`,
  `iInter_clopens_superset_eq`, `iUnion_clopens_subset_eq`.
- Topological Ackermann & admissible soundness: `right_topological_ackermann_lemma`,
  `left_topological_ackermann_lemma`, `exists_admissible_iff_of_rightAckermannStep`,
  `exists_admissible_iff_of_leftAckermannStep`,
  `admissiblyValidQuasi_iff_of_topologicallyCorrect_stage2Trace`,
  `admissiblyValidQuasi_iff_of_topologicallyCorrect_albaExecution`,
  `admissiblyValidQuasi_iff_albaOutputFO_of_topologicallyCorrect`.
- Canonicity & algebraic bridge: `QuasiInequality.IsCanonical`,
  `admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_topologicallyCorrect`,
  `isCanonical_of_topologicallyCorrect_albaExecution`, `SubordFormula.evalAlg`,
  `HybridFormula.evalAlg`, `AlgebraicallyValidQuasi`,
  `QuasiInequality.PreservedUnderCanonicalExtensions`,
  `algebraicallyValidQuasi_iff_admissiblyValidQuasi_dualSpace`,
  `algebraicallyValidQuasi_canonicalExtension_iff_arbitrarilyValidQuasi_dualSpace`,
  `isCanonical_iff_preservedUnderCanonicalExtensions`, `isCanonical_reflexiveSubordQuasi`.

## Source correspondence

Corresponds to `arXiv:2206.05509v1` (`Modal_Subord_Algebra.tex`):
Section 9 (lines 1647–1651: canonicity and canonical-extension equivalence), Section 9.1
(, , lines 1653–1667: U-shaped argument),
Section 9.2 (line 1682: closed/open truth sets), and Section 9.3
(, , , lines
1789–1887: Esakia lemmas, topological Ackermann lemmas, and admissible soundness).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_05509.ModalSubord

open Papers.arxiv_2206_05509
open FirstOrder FirstOrder.Language

universe u v w w'

/-! ## Section 1: Topological Truth-Set Classification -/

section TopologicalTruthSets

variable {X : Type w} {P : Type u} {N : Type v} [TopologicalSpace X]

private def IsTopSigned (s : Polarity) (S : Set X) : Prop :=
  match s with | .pos => IsClosed S | .neg => IsOpen S

private lemma isTopSigned_compl_iff {s : Polarity} {S : Set X} :
    IsTopSigned s Sᶜ ↔ IsTopSigned s.flip S := by
  cases s with | pos => exact isClosed_compl_iff | neg => exact isOpen_compl_iff

private lemma isTopSigned_inter {s : Polarity} {S T : Set X}
    (hS : IsTopSigned s S) (hT : IsTopSigned s T) : IsTopSigned s (S ∩ T) := by
  cases s <;> exact hS.inter hT

private lemma isTopSigned_union {s : Polarity} {S T : Set X}
    (hS : IsTopSigned s S) (hT : IsTopSigned s T) : IsTopSigned s (S ∪ T) := by
  cases s <;> exact hS.union hT

private lemma isTopSigned_truthSet_aux {R R' : SetRel X X} [h : IsBirelationalStoneSpace X R R']
    (V : ArbitraryValuation X P) (J : NominalValuation X N) :
    ∀ {s : Polarity} (φ : HybridFormula P N),
      φ.IsSyntacticallySigned s →
      (∀ q, φ.OccursWithPolarity .pos q → IsTopSigned s (V q)) →
      (∀ q, φ.OccursWithPolarity .neg q → IsTopSigned s.flip (V q)) →
      IsTopSigned s (φ.truthSet R R' V J) := by
  have := h.compactSpace; have := h.t2Space; have := h.totallyDisconnectedSpace
  intro s φ; induction φ generalizing s with
  | var q => exact fun _ hpos _ ↦ hpos q ⟨rfl, rfl⟩
  | nom _ => intro hφ _ _; cases hφ; exact isClosed_singleton
  | bot => intro _ _ _; cases s with | pos => exact isClosed_empty | neg => exact isOpen_empty
  | top => intro _ _ _; cases s with | pos => exact isClosed_univ | neg => exact isOpen_univ
  | neg _ ih =>
    intro hφ hpos hneg; rw [HybridFormula.truthSet_neg, isTopSigned_compl_iff]
    exact ih hφ (fun q hq ↦ hneg q hq) (fun q hq ↦ by simpa using hpos q hq)
  | and _ _ ih₁ ih₂ =>
    intro hφ hpos hneg; rw [HybridFormula.truthSet_and]
    exact isTopSigned_inter
      (ih₁ hφ.1 (fun q hq ↦ hpos q (Or.inl hq)) (fun q hq ↦ hneg q (Or.inl hq)))
      (ih₂ hφ.2 (fun q hq ↦ hpos q (Or.inr hq)) (fun q hq ↦ hneg q (Or.inr hq)))
  | or _ _ ih₁ ih₂ =>
    intro hφ hpos hneg; rw [HybridFormula.truthSet_or]
    exact isTopSigned_union
      (ih₁ hφ.1 (fun q hq ↦ hpos q (Or.inl hq)) (fun q hq ↦ hneg q (Or.inl hq)))
      (ih₂ hφ.2 (fun q hq ↦ hpos q (Or.inr hq)) (fun q hq ↦ hneg q (Or.inr hq)))
  | imp _ _ ih₁ ih₂ =>
    intro hφ hpos hneg; rw [HybridFormula.truthSet_imp]
    refine isTopSigned_union (isTopSigned_compl_iff.mpr ?_)
      (ih₂ hφ.2 (fun q hq ↦ hpos q (Or.inr hq)) (fun q hq ↦ hneg q (Or.inr hq)))
    exact ih₁ hφ.1 (fun q hq ↦ hneg q (Or.inl hq)) (fun q hq ↦ by simpa using hpos q (Or.inl hq))
  | box _ ih =>
    intro hφ hpos hneg; have hψ := ih hφ hpos hneg; rw [HybridFormula.truthSet_box]
    cases s
    · exact Rel.isClosed_core_of_isClosed h.isClopenModalRel hψ
    · exact Rel.isOpen_core_of_isOpen h.isClopenModalRel hψ
  | dia _ ih =>
    intro hφ hpos hneg; have hψ := ih hφ hpos hneg; rw [HybridFormula.truthSet_dia]
    cases s
    · exact h.isClosedRel_right.isClosed_preimage hψ
    · exact Rel.isOpen_preimage_of_isOpen h.isClopenModalRel hψ
  | dotDia _ ih =>
    rintro ⟨rfl, hψ⟩ h₁ h₂; rw [HybridFormula.truthSet_dotDia]
    exact h.isClosedRel.isClosed_image (ih hψ h₁ h₂)
  | blackDia _ ih =>
    rintro ⟨rfl, hψ⟩ h₁ h₂; rw [HybridFormula.truthSet_blackDia]
    exact h.isClosedRel_right.isClosed_image (ih hψ h₁ h₂)
  | blackDotDia _ ih =>
    rintro ⟨rfl, hψ⟩ h₁ h₂; rw [HybridFormula.truthSet_blackDotDia]
    exact h.isClosedRel.isClosed_preimage (ih hψ h₁ h₂)
  | dotBox _ ih =>
    rintro ⟨rfl, hψ⟩ h₁ h₂; exact h.isClosedRel.isOpen_inv_core_of_isOpen (ih hψ h₁ h₂)
  | blackBox _ ih =>
    rintro ⟨rfl, hψ⟩ h₁ h₂; exact h.isClosedRel_right.isOpen_inv_core_of_isOpen (ih hψ h₁ h₂)
  | blackDotBox _ ih =>
    rintro ⟨rfl, hψ⟩ h₁ h₂; exact h.isClosedRel.isOpen_core_of_isOpen (ih hψ h₁ h₂)

private lemma isTopSigned_truthSet_updateProp {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {s t : Polarity} {p : P} {φ : HybridFormula P N} {A : Set X}
    (hφ : φ.IsSyntacticallySigned s) (hp : ¬ φ.OccursWithPolarity (s.mul t).flip p)
    (hA : IsTopSigned t A) :
    IsTopSigned s (φ.truthSet R R' (updateProp V.toArbitrary p A) J) := by
  classical
  refine isTopSigned_truthSet_aux (updateProp V.toArbitrary p A) J φ hφ (fun q hq ↦ ?_)
    (fun q hq ↦ ?_)
  · by_cases hqp : q = p
    · subst hqp; rw [updateProp_self]; cases s <;> cases t <;> first | exact hA | exact (hp hq).elim
    · rw [updateProp_ne _ hqp]
      cases s with | pos => exact (V q).isClosed | neg => exact (V q).isOpen
  · by_cases hqp : q = p
    · subst hqp; rw [updateProp_self]; cases s <;> cases t <;> first | exact hA | exact (hp hq).elim
    · rw [updateProp_ne _ hqp]
      cases s with | pos => exact (V q).isOpen | neg => exact (V q).isClosed

/-- Under any admissible (clopen) valuation on a birelational Stone space, the truth set of a
syntactically closed formula is closed. -/
theorem isClosed_truthSet_of_isSyntacticallyClosed {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {φ : HybridFormula P N} (hφ : φ.IsSyntacticallyClosed) :
    IsClosed (φ.truthSet R R' V.toArbitrary J) :=
  isTopSigned_truthSet_aux V.toArbitrary J φ hφ (fun q _ ↦ (V q).isClosed) (fun q _ ↦ (V q).isOpen)

/-- Under any admissible (clopen) valuation on a birelational Stone space, the truth set of a
syntactically open formula is open. -/
theorem isOpen_truthSet_of_isSyntacticallyOpen {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {φ : HybridFormula P N} (hφ : φ.IsSyntacticallyOpen) :
    IsOpen (φ.truthSet R R' V.toArbitrary J) :=
  isTopSigned_truthSet_aux V.toArbitrary J φ hφ (fun q _ ↦ (V q).isOpen) (fun q _ ↦ (V q).isClosed)

/-- Updating an admissible valuation at `p` by a closed set preserves closedness of the truth set
of a syntactically closed formula positive in `p`. -/
theorem isClosed_truthSet_updateProp_of_isClosed {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {φ : HybridFormula P N} {A : Set X}
    (hφ : φ.IsSyntacticallyClosed) (hp : φ.IsPositiveIn p) (hA : IsClosed A) :
    IsClosed (φ.truthSet R R' (updateProp V.toArbitrary p A) J) :=
  isTopSigned_truthSet_updateProp V J (s := .pos) (t := .pos) hφ hp hA

/-- Updating an admissible valuation at `p` by a closed set preserves openness of the truth set
of a syntactically open formula negative in `p`. -/
theorem isOpen_truthSet_updateProp_of_isClosed {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {φ : HybridFormula P N} {A : Set X}
    (hφ : φ.IsSyntacticallyOpen) (hp : φ.IsNegativeIn p) (hA : IsClosed A) :
    IsOpen (φ.truthSet R R' (updateProp V.toArbitrary p A) J) :=
  isTopSigned_truthSet_updateProp V J (s := .neg) (t := .pos) hφ hp hA

/-- Updating an admissible valuation at `p` by an open set preserves closedness of the truth set
of a syntactically closed formula negative in `p`. -/
theorem isClosed_truthSet_updateProp_of_isOpen {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {φ : HybridFormula P N} {U : Set X}
    (hφ : φ.IsSyntacticallyClosed) (hp : φ.IsNegativeIn p) (hU : IsOpen U) :
    IsClosed (φ.truthSet R R' (updateProp V.toArbitrary p U) J) :=
  isTopSigned_truthSet_updateProp V J (s := .pos) (t := .neg) hφ hp hU

/-- Updating an admissible valuation at `p` by an open set preserves openness of the truth set
of a syntactically open formula positive in `p`. -/
theorem isOpen_truthSet_updateProp_of_isOpen {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {φ : HybridFormula P N} {U : Set X}
    (hφ : φ.IsSyntacticallyOpen) (hp : φ.IsPositiveIn p) (hU : IsOpen U) :
    IsOpen (φ.truthSet R R' (updateProp V.toArbitrary p U) J) :=
  isTopSigned_truthSet_updateProp V J (s := .neg) (t := .neg) hφ hp hU

end TopologicalTruthSets

/-! ## Section 2: Esakia Lemmas and Directed Continuity -/

section EsakiaLemmas

section DirectedSetOperations

variable {X : Type w} {ι : Type*}

/-- Distributivity of binary union over jointly downward-directed indexed intersections. -/
theorem iInter_union_iInter_of_directed {C D : ι → Set X}
    (hdir : ∀ i j : ι, ∃ k : ι, C k ⊆ C i ∧ D k ⊆ D j) :
    (⋂ i, C i) ∪ (⋂ i, D i) = ⋂ i, (C i ∪ D i) := by
  ext x; simp only [Set.mem_union, Set.mem_iInter]
  refine ⟨fun h i ↦ h.imp (fun hC ↦ hC i) (fun hD ↦ hD i), fun h ↦ ?_⟩
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; rcases hdir i j with ⟨k, hki, hkj⟩
  exact (h k).elim (fun hCk ↦ hi (hki hCk)) (fun hDk ↦ hj (hkj hDk))

/-- Distributivity of binary intersection over jointly upward-directed indexed unions. -/
theorem iUnion_inter_iUnion_of_directed {U W : ι → Set X}
    (hdir : ∀ i j : ι, ∃ k : ι, U i ⊆ U k ∧ W j ⊆ W k) :
    (⋃ i, U i) ∩ (⋃ i, W i) = ⋃ i, (U i ∩ W i) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion]
  refine ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ?_, fun ⟨k, hUk, hWk⟩ ↦ ⟨⟨k, hUk⟩, ⟨k, hWk⟩⟩⟩
  rcases hdir i j with ⟨k, hik, hjk⟩; exact ⟨k, hik hi, hjk hj⟩

private lemma core_iInter (S : SetRel X X) (F : ι → Set X) :
    S.core (⋂ i, F i) = ⋂ i, S.core (F i) := by
  ext x; simp only [SetRel.mem_core, Set.mem_iInter]
  exact ⟨fun h i y hxy ↦ h hxy i, fun h y hxy i ↦ h i hxy⟩

private def setDirRel (t : Polarity) (A B : Set X) : Prop :=
  match t with | .pos => A ⊇ B | .neg => A ⊆ B

private def setLim (s : Polarity) (F : ι → Set X) : Set X :=
  match s with | .pos => ⋂ i, F i | .neg => ⋃ i, F i

private lemma setLim_compl (s : Polarity) (F : ι → Set X) :
    (setLim s.flip F)ᶜ = setLim s (fun i ↦ (F i)ᶜ) := by
  cases s with | pos => exact Set.compl_iUnion F | neg => exact Set.compl_iInter F

private lemma setLim_const [Nonempty ι] (s : Polarity) (S : Set X) :
    setLim s (fun _ : ι ↦ S) = S := by
  cases s with | pos => exact Set.iInter_const S | neg => exact Set.iUnion_const S

private lemma truthSet_step_mono {P : Type u} {N : Type v} {R R' : SetRel X X}
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {s t : Polarity} {p : P}
    {φ : HybridFormula P N} (hp : ¬ φ.OccursWithPolarity (s.mul t).flip p) {A B : Set X}
    (hAB : setDirRel t A B) :
    setDirRel s (φ.truthSet R R' (updateProp V p A) J)
      (φ.truthSet R R' (updateProp V p B) J) := by
  cases s <;> cases t
  · exact HybridFormula.truthSet_mono_of_isPositiveIn R R' V J hp hAB
  · exact HybridFormula.truthSet_anti_of_isNegativeIn R R' V J hp hAB
  · exact HybridFormula.truthSet_anti_of_isNegativeIn R R' V J hp hAB
  · exact HybridFormula.truthSet_mono_of_isPositiveIn R R' V J hp hAB

private lemma truthSet_directed_of_directed {P : Type u} {N : Type v} {R R' : SetRel X X}
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {s t : Polarity} {p : P}
    (φ : HybridFormula P N) (hp : ¬ φ.OccursWithPolarity (s.mul t).flip p) {A : ι → Set X}
    (hdir : Directed (setDirRel t) A) :
    Directed (setDirRel s) (fun i ↦ φ.truthSet R R' (updateProp V p (A i)) J) := fun i j ↦ by
  rcases hdir i j with ⟨k, hki, hkj⟩
  exact ⟨k, truthSet_step_mono V J hp hki, truthSet_step_mono V J hp hkj⟩

end DirectedSetOperations

section RelationalEsakia

variable {X : Type w} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {ι : Type*} [Nonempty ι]

/-- Relational Esakia lemma for preimages: on a compact Hausdorff space, the preimage under a
closed relation commutes with nonempty downward-directed intersections of closed sets. -/
theorem preimage_iInter_of_directed_isClosed {S : SetRel X X} (hS : Rel.IsClosedRel S)
    {C : ι → Set X} (hdir : Directed (· ⊇ ·) C) (hC : ∀ i, IsClosed (C i)) :
    S.preimage (⋂ i, C i) = ⋂ i, S.preimage (C i) := by
  ext x; simp only [SetRel.mem_preimage, Set.mem_iInter]
  refine ⟨fun ⟨y, hy, hxy⟩ i ↦ ⟨y, hy i, hxy⟩, fun h ↦ ?_⟩
  let K : ι → Set X := fun i ↦ S.succ x ∩ C i
  have hKdir : Directed (· ⊇ ·) K := fun i j ↦ by
    rcases hdir i j with ⟨k, hki, hkj⟩
    exact ⟨k, Set.inter_subset_inter_right _ hki, Set.inter_subset_inter_right _ hkj⟩
  have hKcl : ∀ i, IsClosed (K i) := fun i ↦ (hS.isClosed_succ x).inter (hC i)
  have hKne : ∀ i, (K i).Nonempty := fun i ↦ by rcases h i with ⟨y, hy, hxy⟩; exact ⟨y, hxy, hy⟩
  rcases IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hKdir hKne
      (fun i ↦ (hKcl i).isCompact) hKcl with ⟨y, hy⟩
  rw [Set.mem_iInter] at hy
  exact ⟨y, fun i ↦ (hy i).2, (hy (Classical.arbitrary ι)).1⟩

/-- Relational Esakia lemma for images: on a compact Hausdorff space, the forward image under a
closed relation commutes with nonempty downward-directed intersections of closed sets. -/
theorem image_iInter_of_directed_isClosed {S : SetRel X X} (hS : Rel.IsClosedRel S)
    {C : ι → Set X} (hdir : Directed (· ⊇ ·) C) (hC : ∀ i, IsClosed (C i)) :
    S.image (⋂ i, C i) = ⋂ i, S.image (C i) :=
  preimage_iInter_of_directed_isClosed hS.inv hdir hC

/-- Dual relational Esakia lemma for cores: on a compact Hausdorff space, the core `S.core` of a
closed relation commutes with nonempty upward-directed unions of open sets. -/
theorem core_iUnion_of_directed_isOpen {S : SetRel X X} (hS : Rel.IsClosedRel S)
    {U : ι → Set X} (hdir : Directed (· ⊆ ·) U) (hU : ∀ i, IsOpen (U i)) :
    S.core (⋃ i, U i) = ⋃ i, S.core (U i) := by
  have hCdir : Directed (· ⊇ ·) (fun i ↦ (U i)ᶜ) := fun i j ↦ by
    rcases hdir i j with ⟨k, hik, hjk⟩
    exact ⟨k, Set.compl_subset_compl.mpr hik, Set.compl_subset_compl.mpr hjk⟩
  rw [Rel.core_eq_compl_preimage_compl, Set.compl_iUnion,
    preimage_iInter_of_directed_isClosed hS hCdir (fun i ↦ (hU i).isClosed_compl), Set.compl_iInter]
  simp_rw [← Rel.core_eq_compl_preimage_compl]

/-- Dual relational Esakia lemma for inverse cores: on a compact Hausdorff space, `S.inv.core` of
a closed relation commutes with nonempty upward-directed unions of open sets. -/
theorem inv_core_iUnion_of_directed_isOpen {S : SetRel X X} (hS : Rel.IsClosedRel S)
    {U : ι → Set X} (hdir : Directed (· ⊆ ·) U) (hU : ∀ i, IsOpen (U i)) :
    S.inv.core (⋃ i, U i) = ⋃ i, S.inv.core (U i) :=
  core_iUnion_of_directed_isOpen hS.inv hdir hU

end RelationalEsakia

section FormulaEsakia

variable {X : Type w} {P : Type u} {N : Type v} [TopologicalSpace X] {ι : Type*} [Nonempty ι]

private lemma truthSet_updateProp_esakia_aux {R R' : SetRel X X}
    [h : IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {t : Polarity} {p : P} {A : ι → Set X}
    (hdir : Directed (setDirRel t) A) (hA : ∀ i, IsTopSigned t (A i)) :
    ∀ {s : Polarity} (φ : HybridFormula P N),
      φ.IsSyntacticallySigned s →
      ¬ φ.OccursWithPolarity (s.mul t).flip p →
      φ.truthSet R R' (updateProp V.toArbitrary p (setLim t A)) J =
        setLim s (fun i ↦ φ.truthSet R R' (updateProp V.toArbitrary p (A i)) J) := by
  have := h.compactSpace; have := h.t2Space; have := h.totallyDisconnectedSpace
  have hdir_of : ∀ {s' : Polarity} (ψ : HybridFormula P N),
      ¬ ψ.OccursWithPolarity (s'.mul t).flip p →
      Directed (setDirRel s') (fun i ↦ ψ.truthSet R R' (updateProp V.toArbitrary p (A i)) J) :=
    fun ψ hp ↦ truthSet_directed_of_directed V.toArbitrary J ψ hp hdir
  have htop_of : ∀ {s' : Polarity} (ψ : HybridFormula P N), ψ.IsSyntacticallySigned s' →
      ¬ ψ.OccursWithPolarity (s'.mul t).flip p →
      ∀ i, IsTopSigned s' (ψ.truthSet R R' (updateProp V.toArbitrary p (A i)) J) :=
    fun ψ hψ hp i ↦ isTopSigned_truthSet_updateProp V J hψ hp (hA i)
  intro s φ; induction φ generalizing s with
  | var q =>
    intro _ hp; classical
    by_cases hqp : q = p
    · subst hqp; simp only [HybridFormula.truthSet_var, updateProp_self]
      cases s <;> cases t <;> first | rfl | exact (hp ⟨rfl, rfl⟩).elim
    · simp only [HybridFormula.truthSet_var, updateProp_ne _ hqp]
      exact (setLim_const s (V.toArbitrary q)).symm
  | nom i => exact fun _ _ ↦ (setLim_const s {J i}).symm
  | bot => exact fun _ _ ↦ (setLim_const s ∅).symm
  | top => exact fun _ _ ↦ (setLim_const s Set.univ).symm
  | neg _ ih =>
    intro hφ hp; simp only [HybridFormula.truthSet_neg]
    rw [ih hφ (by simpa using hp), setLim_compl]
  | and _ _ ih₁ ih₂ =>
    intro hφ hp
    have hp₁ : ¬ _ := fun h ↦ hp (Or.inl h)
    have hp₂ : ¬ _ := fun h ↦ hp (Or.inr h)
    simp only [HybridFormula.truthSet_and]; rw [ih₁ hφ.1 hp₁, ih₂ hφ.2 hp₂]
    cases s
    · exact (Set.iInter_inter_distrib _ _).symm
    · refine iUnion_inter_iUnion_of_directed fun i j ↦ ?_
      rcases hdir i j with ⟨k, hki, hkj⟩
      exact ⟨k, truthSet_step_mono V.toArbitrary J (s := .neg) hp₁ hki,
        truthSet_step_mono V.toArbitrary J (s := .neg) hp₂ hkj⟩
  | or _ _ ih₁ ih₂ =>
    intro hφ hp
    have hp₁ : ¬ _ := fun h ↦ hp (Or.inl h)
    have hp₂ : ¬ _ := fun h ↦ hp (Or.inr h)
    simp only [HybridFormula.truthSet_or]; rw [ih₁ hφ.1 hp₁, ih₂ hφ.2 hp₂]
    cases s
    · refine iInter_union_iInter_of_directed fun i j ↦ ?_
      rcases hdir i j with ⟨k, hki, hkj⟩
      exact ⟨k, truthSet_step_mono V.toArbitrary J (s := .pos) hp₁ hki,
        truthSet_step_mono V.toArbitrary J (s := .pos) hp₂ hkj⟩
    · exact (Set.iUnion_union_distrib _ _).symm
  | imp ψ _ ih₁ ih₂ =>
    intro hφ hp
    have hp₁ : ¬ ψ.OccursWithPolarity (s.flip.mul t).flip p :=
      fun h ↦ hp (Or.inl (by simpa using h))
    have hp₂ : ¬ _ := fun h ↦ hp (Or.inr h)
    simp only [HybridFormula.truthSet_imp]; rw [ih₁ hφ.1 hp₁, ih₂ hφ.2 hp₂, setLim_compl]
    cases s
    · refine iInter_union_iInter_of_directed fun i j ↦ ?_
      rcases hdir i j with ⟨k, hki, hkj⟩
      exact ⟨k, Set.compl_subset_compl.mpr
          (truthSet_step_mono V.toArbitrary J (s := .neg) hp₁ hki),
        truthSet_step_mono V.toArbitrary J (s := .pos) hp₂ hkj⟩
    · exact (Set.iUnion_union_distrib _ _).symm
  | box ψ ih =>
    intro hφ hp; simp only [HybridFormula.truthSet_box]; rw [ih hφ hp]
    cases s
    · exact core_iInter R' _
    · exact core_iUnion_of_directed_isOpen h.isClosedRel_right (hdir_of ψ hp) (htop_of ψ hφ hp)
  | dia ψ ih =>
    intro hφ hp; simp only [HybridFormula.truthSet_dia]; rw [ih hφ hp]
    cases s
    · exact preimage_iInter_of_directed_isClosed h.isClosedRel_right
        (hdir_of ψ hp) (htop_of ψ hφ hp)
    · exact SetRel.preimage_iUnion R' _
  | dotDia ψ ih =>
    rintro ⟨rfl, hψ⟩ hp; simp only [HybridFormula.truthSet_dotDia]; rw [ih hψ hp]
    exact image_iInter_of_directed_isClosed h.isClosedRel (hdir_of ψ hp) (htop_of ψ hψ hp)
  | blackDia ψ ih =>
    rintro ⟨rfl, hψ⟩ hp; simp only [HybridFormula.truthSet_blackDia]; rw [ih hψ hp]
    exact image_iInter_of_directed_isClosed h.isClosedRel_right (hdir_of ψ hp) (htop_of ψ hψ hp)
  | blackDotDia ψ ih =>
    rintro ⟨rfl, hψ⟩ hp; simp only [HybridFormula.truthSet_blackDotDia]; rw [ih hψ hp]
    exact preimage_iInter_of_directed_isClosed h.isClosedRel (hdir_of ψ hp) (htop_of ψ hψ hp)
  | dotBox ψ ih =>
    rintro ⟨rfl, hψ⟩ hp; simp only [HybridFormula.truthSet_dotBox]; rw [ih hψ hp]
    exact inv_core_iUnion_of_directed_isOpen h.isClosedRel (hdir_of ψ hp) (htop_of ψ hψ hp)
  | blackBox ψ ih =>
    rintro ⟨rfl, hψ⟩ hp; simp only [HybridFormula.truthSet_blackBox]; rw [ih hψ hp]
    exact inv_core_iUnion_of_directed_isOpen h.isClosedRel_right (hdir_of ψ hp) (htop_of ψ hψ hp)
  | blackDotBox ψ ih =>
    rintro ⟨rfl, hψ⟩ hp; simp only [HybridFormula.truthSet_blackDotBox]; rw [ih hψ hp]
    exact core_iUnion_of_directed_isOpen h.isClosedRel (hdir_of ψ hp) (htop_of ψ hψ hp)

/-- Esakia continuity (closed + positive): a syntactically closed formula positive in `p`
preserves nonempty downward-directed intersections of closed sets substituted for `p`. -/
theorem truthSet_updateProp_iInter_of_isSyntacticallyClosed_isPositiveIn {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {φ : HybridFormula P N} {C : ι → Set X}
    (hφ : φ.IsSyntacticallyClosed) (hp : φ.IsPositiveIn p)
    (hdir : Directed (· ⊇ ·) C) (hC : ∀ i, IsClosed (C i)) :
    φ.truthSet R R' (updateProp V.toArbitrary p (⋂ i, C i)) J =
      ⋂ i, φ.truthSet R R' (updateProp V.toArbitrary p (C i)) J :=
  truthSet_updateProp_esakia_aux V J (t := .pos) (s := .pos) hdir hC φ hφ hp

/-- Esakia continuity (open + negative): a syntactically open formula negative in `p` maps
nonempty downward-directed intersections of closed sets substituted for `p` to unions. -/
theorem truthSet_updateProp_iInter_of_isSyntacticallyOpen_isNegativeIn {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {φ : HybridFormula P N} {C : ι → Set X}
    (hφ : φ.IsSyntacticallyOpen) (hp : φ.IsNegativeIn p)
    (hdir : Directed (· ⊇ ·) C) (hC : ∀ i, IsClosed (C i)) :
    φ.truthSet R R' (updateProp V.toArbitrary p (⋂ i, C i)) J =
      ⋃ i, φ.truthSet R R' (updateProp V.toArbitrary p (C i)) J :=
  truthSet_updateProp_esakia_aux V J (t := .pos) (s := .neg) hdir hC φ hφ hp

/-- Esakia continuity (closed + negative): a syntactically closed formula negative in `p` maps
nonempty upward-directed unions of open sets substituted for `p` to intersections. -/
theorem truthSet_updateProp_iUnion_of_isSyntacticallyClosed_isNegativeIn {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {φ : HybridFormula P N} {U : ι → Set X}
    (hφ : φ.IsSyntacticallyClosed) (hp : φ.IsNegativeIn p)
    (hdir : Directed (· ⊆ ·) U) (hU : ∀ i, IsOpen (U i)) :
    φ.truthSet R R' (updateProp V.toArbitrary p (⋃ i, U i)) J =
      ⋂ i, φ.truthSet R R' (updateProp V.toArbitrary p (U i)) J :=
  truthSet_updateProp_esakia_aux V J (t := .neg) (s := .pos) hdir hU φ hφ hp

/-- Esakia continuity (open + positive): a syntactically open formula positive in `p` preserves
nonempty upward-directed unions of open sets substituted for `p`. -/
theorem truthSet_updateProp_iUnion_of_isSyntacticallyOpen_isPositiveIn {R R' : SetRel X X}
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {φ : HybridFormula P N} {U : ι → Set X}
    (hφ : φ.IsSyntacticallyOpen) (hp : φ.IsPositiveIn p)
    (hdir : Directed (· ⊆ ·) U) (hU : ∀ i, IsOpen (U i)) :
    φ.truthSet R R' (updateProp V.toArbitrary p (⋃ i, U i)) J =
      ⋃ i, φ.truthSet R R' (updateProp V.toArbitrary p (U i)) J :=
  truthSet_updateProp_esakia_aux V J (t := .neg) (s := .neg) hdir hU φ hφ hp

end FormulaEsakia

end EsakiaLemmas

/-! ## Section 3: Stone Space Clopen Approximation -/

section ClopenApproximation

variable {X : Type w} [TopologicalSpace X]

/-- The family of clopen supersets of any subset `K ⊆ X` is nonempty (witnessed by `⊤`). -/
theorem nonempty_clopens_superset (K : Set X) :
    Nonempty {a : TopologicalSpace.Clopens X // K ⊆ (a : Set X)} := ⟨⟨⊤, Set.subset_univ K⟩⟩

/-- The family of clopen supersets of any subset `K ⊆ X` is downward-directed under `⊓`. -/
theorem directed_clopens_superset (K : Set X) :
    Directed (· ⊇ ·)
      (fun a : {a : TopologicalSpace.Clopens X // K ⊆ (a : Set X)} ↦ (a.1 : Set X)) :=
  fun a b ↦ ⟨⟨a.1 ⊓ b.1, Set.subset_inter a.2 b.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩

/-- In a Stone space, every closed subset equals the intersection of its clopen supersets. -/
theorem iInter_clopens_superset_eq [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {K : Set X} (hK : IsClosed K) :
    (⋂ a : {a : TopologicalSpace.Clopens X // K ⊆ (a : Set X)}, (a.1 : Set X)) = K := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_iInter fun a ↦ a.2)
  by_contra hxK
  obtain ⟨V, hVcl, hxV, hVK⟩ := exists_isClopen_mem_of_isOpen hK.isOpen_compl hxK
  exact Set.mem_iInter.mp hx ⟨⟨Vᶜ, hVcl.compl⟩, Set.subset_compl_comm.mp hVK⟩ hxV

/-- The family of clopen subsets of any subset `G ⊆ X` is nonempty (witnessed by `⊥`). -/
theorem nonempty_clopens_subset (G : Set X) :
    Nonempty {a : TopologicalSpace.Clopens X // (a : Set X) ⊆ G} := ⟨⟨⊥, Set.empty_subset G⟩⟩

/-- The family of clopen subsets of any subset `G ⊆ X` is upward-directed under `⊔`. -/
theorem directed_clopens_subset (G : Set X) :
    Directed (· ⊆ ·)
      (fun a : {a : TopologicalSpace.Clopens X // (a : Set X) ⊆ G} ↦ (a.1 : Set X)) :=
  fun a b ↦ ⟨⟨a.1 ⊔ b.1, Set.union_subset a.2 b.2⟩, Set.subset_union_left, Set.subset_union_right⟩

/-- In a Stone space, every open subset equals the union of its clopen subsets. -/
theorem iUnion_clopens_subset_eq [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {G : Set X} (hG : IsOpen G) :
    (⋃ a : {a : TopologicalSpace.Clopens X // (a : Set X) ⊆ G}, (a.1 : Set X)) = G := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun a ↦ a.2) (fun x hx ↦ ?_)
  obtain ⟨V, hVcl, hxV, hVG⟩ := exists_isClopen_mem_of_isOpen hG hx
  exact Set.mem_iUnion.mpr ⟨⟨⟨V, hVcl⟩, hVG⟩, hxV⟩

end ClopenApproximation

/-! ## Section 4: Right-Handed and Left-Handed Topological Ackermann Lemmas -/

section TopologicalAckermann

variable {X : Type w} {P : Type u} {N : Type v} [TopologicalSpace X]

private lemma exists_subset_of_iInter_subset_iUnion [CompactSpace X] {ι : Type*} [Nonempty ι]
    {F G : ι → Set X}
    (hdir : ∀ i j : ι, ∃ k : ι, F k ⊆ F i ∧ F k ⊆ F j ∧ G i ⊆ G k ∧ G j ⊆ G k)
    (hFcl : ∀ i, IsClosed (F i)) (hGop : ∀ i, IsOpen (G i)) (hsub : (⋂ i, F i) ⊆ ⋃ i, G i) :
    ∃ i : ι, F i ⊆ G i := by
  by_contra hnot; push Not at hnot
  let H : ι → Set X := fun i ↦ F i ∩ (G i)ᶜ
  have hHdir : Directed (· ⊇ ·) H := fun i j ↦ by
    rcases hdir i j with ⟨k, hFki, hFkj, hGik, hGjk⟩
    exact ⟨k, Set.inter_subset_inter hFki (Set.compl_subset_compl.mpr hGik),
      Set.inter_subset_inter hFkj (Set.compl_subset_compl.mpr hGjk)⟩
  have hHcl : ∀ i, IsClosed (H i) := fun i ↦ (hFcl i).inter (hGop i).isClosed_compl
  rcases IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed H hHdir
      (fun i ↦ Set.not_subset.mp (hnot i)) (fun i ↦ (hHcl i).isCompact) hHcl with ⟨x, hx⟩
  rw [Set.mem_iInter] at hx
  rcases Set.mem_iUnion.mp (hsub (Set.mem_iInter.mpr fun i ↦ (hx i).1)) with ⟨i, hxG⟩
  exact (hx i).2 hxG

private lemma exists_clopen_dir_for_list {R R' : SetRel X X} (V : AdmissibleValuation X P)
    (J : NominalValuation X N) {t : Polarity} {p : P} {S₀ : Set X} (rest : System P N)
    (hrest : ∀ ineq ∈ rest, ineq.rel = .le ∧
      ¬ ineq.lhs.OccursWithPolarity (Polarity.pos.mul t).flip p ∧
      ¬ ineq.rhs.OccursWithPolarity (Polarity.neg.mul t).flip p)
    (hsingle : ∀ ineq ∈ rest,
      ∃ a : {a : TopologicalSpace.Clopens X // setDirRel t (a : Set X) S₀},
        SatisfiesIneq R R' (updateAdmissible V p a.1).toArbitrary J ineq) :
    ∃ a₀ : {a : TopologicalSpace.Clopens X // setDirRel t (a : Set X) S₀},
      SatisfiesMetaConj R R' (updateAdmissible V p a₀.1).toArbitrary J rest := by
  have hmono : ∀ {ineq : Inequality P N} {a b : TopologicalSpace.Clopens X},
      ineq.rel = .le → ¬ ineq.lhs.OccursWithPolarity (Polarity.pos.mul t).flip p →
      ¬ ineq.rhs.OccursWithPolarity (Polarity.neg.mul t).flip p →
      setDirRel t (a : Set X) (b : Set X) →
      SatisfiesIneq R R' (updateAdmissible V p a).toArbitrary J ineq →
      SatisfiesIneq R R' (updateAdmissible V p b).toArbitrary J ineq := by
    intro ineq a b hr hl hnr hab ha
    simp only [AdmissibleValuation.toArbitrary_updateAdmissible, satisfiesIneq_def, hr] at ha ⊢
    exact (truthSet_step_mono V.toArbitrary J (s := .pos) hl hab).trans
      (ha.trans (truthSet_step_mono V.toArbitrary J (s := .neg) hnr hab))
  induction rest with
  | nil =>
    cases t
    · exact ⟨⟨⊤, Set.subset_univ S₀⟩, by simp⟩
    · exact ⟨⟨⊥, Set.empty_subset S₀⟩, by simp⟩
  | cons ineq tl ih =>
    rcases hsingle ineq (by simp) with ⟨a₁, ha₁⟩
    rcases ih (fun i hi ↦ hrest i (List.mem_cons_of_mem _ hi))
      (fun i hi ↦ hsingle i (List.mem_cons_of_mem _ hi)) with ⟨a₂, ha₂⟩
    cases t with
    | pos =>
      refine ⟨⟨a₁.1 ⊓ a₂.1, Set.subset_inter a₁.2 a₂.2⟩, fun i hi ↦ ?_⟩
      rcases hrest i hi with ⟨hr, hl, hnr⟩
      rcases List.mem_cons.mp hi with rfl | htl
      · exact hmono hr hl hnr Set.inter_subset_left ha₁
      · exact hmono hr hl hnr Set.inter_subset_right (ha₂ i htl)
    | neg =>
      refine ⟨⟨a₁.1 ⊔ a₂.1, Set.union_subset a₁.2 a₂.2⟩, fun i hi ↦ ?_⟩
      rcases hrest i hi with ⟨hr, hl, hnr⟩
      rcases List.mem_cons.mp hi with rfl | htl
      · exact hmono hr hl hnr Set.subset_union_left ha₁
      · exact hmono hr hl hnr Set.subset_union_right (ha₂ i htl)

private lemma topological_ackermann_forward {R R' : SetRel X X}
    [h : IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {t : Polarity} {p : P} {θ : HybridFormula P N} (hθ : θ.IsSyntacticallySigned t)
    (hp : p ∉ θ.propVars) {rest : System P N}
    (hrest : ∀ ineq ∈ rest, ineq.rel = .le ∧
      ineq.lhs.IsSyntacticallyClosed ∧ ¬ ineq.lhs.OccursWithPolarity (Polarity.pos.mul t).flip p ∧
      ineq.rhs.IsSyntacticallyOpen ∧ ¬ ineq.rhs.OccursWithPolarity (Polarity.neg.mul t).flip p)
    (hsub : SatisfiesMetaConj R R' V.toArbitrary J (rest.map fun ineq ↦ ineq.subst p θ)) :
    ∃ a₀ : TopologicalSpace.Clopens X,
      setDirRel t (a₀ : Set X) (θ.truthSet R R' (updateAdmissible V p a₀).toArbitrary J) ∧
        SatisfiesMetaConj R R' (updateAdmissible V p a₀).toArbitrary J rest := by
  have := h.compactSpace; have := h.t2Space; have := h.totallyDisconnectedSpace
  let S₀ : Set X := θ.truthSet R R' V.toArbitrary J
  let ι := {a : TopologicalSpace.Clopens X // setDirRel t (a : Set X) S₀}
  have hne : Nonempty ι := by cases t with
    | pos => exact nonempty_clopens_superset S₀ | neg => exact nonempty_clopens_subset S₀
  have hdir : Directed (setDirRel t) (fun a : ι ↦ (a.1 : Set X)) := by cases t with
    | pos => exact directed_clopens_superset S₀ | neg => exact directed_clopens_subset S₀
  have htop : ∀ a : ι, IsTopSigned t (a.1 : Set X) := fun a ↦ by
    cases t with | pos => exact a.1.isClosed | neg => exact a.1.isOpen
  have hS₀ : setLim t (fun a : ι ↦ (a.1 : Set X)) = S₀ := by
    cases t
    · exact iInter_clopens_superset_eq (isClosed_truthSet_of_isSyntacticallyClosed V J hθ)
    · exact iUnion_clopens_subset_eq (isOpen_truthSet_of_isSyntacticallyOpen V J hθ)
  have hsingle : ∀ ineq ∈ rest,
      ∃ a : ι, SatisfiesIneq R R' (updateAdmissible V p a.1).toArbitrary J ineq := by
    intro ineq hineq
    rcases hrest ineq hineq with ⟨hrel, hlcl, hlpol, hrop, hrpol⟩
    have hsat : ineq.lhs.truthSet R R' (updateProp V.toArbitrary p S₀) J ⊆
        ineq.rhs.truthSet R R' (updateProp V.toArbitrary p S₀) J := by
      have h0 := hsub (ineq.subst p θ) (List.mem_map.mpr ⟨ineq, hineq, rfl⟩)
      simpa only [satisfiesIneq_def, Inequality.subst_def, hrel, HybridFormula.truthSet_subst]
        using h0
    rw [← hS₀,
      truthSet_updateProp_esakia_aux V J (t := t) (s := .pos) hdir htop ineq.lhs hlcl hlpol,
      truthSet_updateProp_esakia_aux V J (t := t) (s := .neg) hdir htop ineq.rhs hrop hrpol]
      at hsat
    obtain ⟨a, ha⟩ := exists_subset_of_iInter_subset_iUnion (fun a b ↦ by
        rcases hdir a b with ⟨c, hca, hcb⟩
        exact ⟨c, truthSet_step_mono V.toArbitrary J (s := .pos) hlpol hca,
          truthSet_step_mono V.toArbitrary J (s := .pos) hlpol hcb,
          truthSet_step_mono V.toArbitrary J (s := .neg) hrpol hca,
          truthSet_step_mono V.toArbitrary J (s := .neg) hrpol hcb⟩)
      (fun a ↦ isTopSigned_truthSet_updateProp V J (s := .pos) hlcl hlpol (htop a))
      (fun a ↦ isTopSigned_truthSet_updateProp V J (s := .neg) hrop hrpol (htop a)) hsat
    exact ⟨a, by
      simpa only [satisfiesIneq_def, hrel,
        AdmissibleValuation.toArbitrary_updateAdmissible] using ha⟩
  obtain ⟨a₀, ha₀⟩ := exists_clopen_dir_for_list V J (t := t) (S₀ := S₀) rest
    (fun i hi ↦ ⟨(hrest i hi).1, (hrest i hi).2.2.1, (hrest i hi).2.2.2.2⟩) hsingle
  refine ⟨a₀.1, ?_, ha₀⟩
  rw [AdmissibleValuation.toArbitrary_updateAdmissible,
    HybridFormula.truthSet_updateProp_of_notMem_propVars R R' V.toArbitrary J hp]
  exact a₀.2

/-- Right-handed topological Ackermann lemma: on any birelational Stone
space, when $\theta$ is syntactically closed with $p \notin \mathsf{Prop}(\theta)$ and every
inequality $\eta \le \iota \in \mathrm{rest}$ has $\eta$ syntactically closed and positive in $p$
and $\iota$ syntactically open and negative in $p$, satisfaction of
$\overline{\eta(\theta / p) \le \iota(\theta / p)}$ under an admissible valuation $V$ is equivalent
to existence of a clopen set $a_0 \in \mathrm{Clop}(X)$ with
$\llbracket \theta \rrbracket^{V_{a_0}^p, J} \subseteq a_0$ and
$(V_{a_0}^p, J) \Vdash \mathrm{rest}$. -/
theorem right_topological_ackermann_lemma (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {p : P} {θ : HybridFormula P N}
    (hθc : θ.IsSyntacticallyClosed) (hp : p ∉ θ.propVars) {rest : System P N}
    (hrest : ∀ ineq ∈ rest,
      ineq.rel = .le ∧ ineq.lhs.IsSyntacticallyClosed ∧ ineq.lhs.IsPositiveIn p ∧
        ineq.rhs.IsSyntacticallyOpen ∧ ineq.rhs.IsNegativeIn p) :
    SatisfiesMetaConj R R' V.toArbitrary J (rest.map fun ineq ↦ ineq.subst p θ) ↔
      ∃ a₀ : TopologicalSpace.Clopens X,
        θ.truthSet R R' (updateAdmissible V p a₀).toArbitrary J ⊆ (a₀ : Set X) ∧
          SatisfiesMetaConj R R' (updateAdmissible V p a₀).toArbitrary J rest :=
  ⟨topological_ackermann_forward V J (t := .pos) hθc hp hrest, fun ⟨a₀, hθa₀, ha₀⟩ ↦
    (right_ackermann_lemma R R' V.toArbitrary J hp
      (fun i hi ↦ ⟨(hrest i hi).1, (hrest i hi).2.2.1, (hrest i hi).2.2.2.2⟩)).mpr
      ⟨(a₀ : Set X), by simpa only [AdmissibleValuation.toArbitrary_updateAdmissible] using hθa₀,
        by simpa only [AdmissibleValuation.toArbitrary_updateAdmissible] using ha₀⟩⟩

/-- Left-handed topological Ackermann lemma: on any birelational Stone space,
when $\theta$ is syntactically open with $p \notin \mathsf{Prop}(\theta)$ and every inequality
$\eta \le \iota \in \mathrm{rest}$ has $\eta$ syntactically closed and negative in $p$ and $\iota$
syntactically open and positive in $p$, satisfaction of
$\overline{\eta(\theta / p) \le \iota(\theta / p)}$ under an admissible valuation $V$ is equivalent
to existence of a clopen set $a_0 \in \mathrm{Clop}(X)$ with
$a_0 \subseteq \llbracket \theta \rrbracket^{V_{a_0}^p, J}$ and
$(V_{a_0}^p, J) \Vdash \mathrm{rest}$. -/
theorem left_topological_ackermann_lemma (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    (V : AdmissibleValuation X P) (J : NominalValuation X N) {p : P} {θ : HybridFormula P N}
    (hθo : θ.IsSyntacticallyOpen) (hp : p ∉ θ.propVars) {rest : System P N}
    (hrest : ∀ ineq ∈ rest,
      ineq.rel = .le ∧ ineq.lhs.IsSyntacticallyClosed ∧ ineq.lhs.IsNegativeIn p ∧
        ineq.rhs.IsSyntacticallyOpen ∧ ineq.rhs.IsPositiveIn p) :
    SatisfiesMetaConj R R' V.toArbitrary J (rest.map fun ineq ↦ ineq.subst p θ) ↔
      ∃ a₀ : TopologicalSpace.Clopens X,
        (a₀ : Set X) ⊆ θ.truthSet R R' (updateAdmissible V p a₀).toArbitrary J ∧
          SatisfiesMetaConj R R' (updateAdmissible V p a₀).toArbitrary J rest :=
  ⟨topological_ackermann_forward V J (t := .neg) hθo hp hrest, fun ⟨a₀, ha₀θ, ha₀⟩ ↦
    (left_ackermann_lemma R R' V.toArbitrary J hp
      (fun i hi ↦ ⟨(hrest i hi).1, (hrest i hi).2.2.1, (hrest i hi).2.2.2.2⟩)).mpr
      ⟨(a₀ : Set X), by simpa only [AdmissibleValuation.toArbitrary_updateAdmissible] using ha₀θ,
        by simpa only [AdmissibleValuation.toArbitrary_updateAdmissible] using ha₀⟩⟩

end TopologicalAckermann

/-! ## Section 5: Admissible Soundness of Topologically Correct Ackermann Rules and Executions -/

section AdmissibleSoundness

variable {X : Type w} {P : Type u} {N : Type v}

private lemma satisfiesMetaConj_of_perm_adm (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {S₁ S₂ : System P N} (hperm : List.Perm S₁ S₂) :
    SatisfiesMetaConj R R' V J S₁ ↔ SatisfiesMetaConj R R' V J S₂ := by
  simp only [satisfiesMetaConj_def]
  exact forall_congr' fun _ ↦ imp_congr_left hperm.mem_iff

private lemma satisfiesMetaConj_map_subst_split (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (p : P) (θ : HybridFormula P N) (rest restNP : System P N)
    (hNP : ∀ ineq, ineq ∈ restNP ↔ ineq ∈ rest ∧ ¬ ineq.IsPure) :
    SatisfiesMetaConj R R' V J (rest.map fun ineq ↦ ineq.subst p θ) ↔
      SatisfiesMetaConj R R' V J (restNP.map fun ineq ↦ ineq.subst p θ) ∧
        ∀ ineq ∈ rest, ineq.IsPure → SatisfiesIneq R R' V J ineq := by
  simp only [satisfiesMetaConj_def, List.mem_map]
  refine ⟨fun H ↦ ⟨fun _ ⟨i, hi, heq⟩ ↦ H _ ⟨i, (hNP i).mp hi |>.1, heq⟩, fun i hi hpi ↦ ?_⟩,
    fun ⟨Hnp, Hp⟩ _ ⟨i, hi, heq⟩ ↦ ?_⟩
  · have hi' := H (i.subst p θ) ⟨i, hi, rfl⟩
    rwa [Inequality.subst_of_isPure hpi] at hi'
  · subst heq
    by_cases hpi : i.IsPure
    · rw [Inequality.subst_of_isPure hpi]; exact Hp i hi hpi
    · exact Hnp (i.subst p θ) ⟨i, (hNP i).mpr ⟨hi, hpi⟩, rfl⟩

variable [TopologicalSpace X]

private lemma updateAdmissible_eq_self (V : AdmissibleValuation X P) (p : P) :
    updateAdmissible V p (V p) = V := by
  classical ext q w; by_cases h : q = p <;> simp [h]

private lemma admissiblyValidQuasi_iff_of_exists_admissible (R R' : SetRel X X) (i₀ i₁ : N)
    {p : P} {S S' : System P N}
    (hex : ∀ (V : AdmissibleValuation X P) (J : NominalValuation X N),
      SatisfiesMetaConj R R' V.toArbitrary J S' ↔
        ∃ a₀ : TopologicalSpace.Clopens X,
          SatisfiesMetaConj R R' (updateAdmissible V p a₀).toArbitrary J S) :
    AdmissiblyValidQuasi R R' ⟨S, [goalIneq i₀ i₁]⟩ ↔
      AdmissiblyValidQuasi R R' ⟨S', [goalIneq i₀ i₁]⟩ := by
  refine ⟨fun hvalid V J hS' _ hc ↦ ?_, fun hvalid V J hS _ hc ↦ ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc
    rcases (hex V J).mp hS' with ⟨a₀, ha₀⟩
    simpa only [satisfiesIneq_goalIneq_iff] using
      hvalid (updateAdmissible V p a₀) J ha₀ _ (List.mem_singleton.mpr rfl)
  · simp only [List.mem_singleton] at hc; subst hc
    exact hvalid V J
      ((hex V J).mpr ⟨V p, by simpa only [updateAdmissible_eq_self] using hS⟩) _
      (List.mem_singleton.mpr rfl)

private lemma exists_admissible_iff_of_ackermann_aux (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {t : Polarity} {p : P} {θ : HybridFormula P N} {bound rest S : System P N}
    (hperm : List.Perm S (bound ++ rest)) (hθ : θ.IsSyntacticallySigned t) (hp : p ∉ θ.propVars)
    (hrest : ∀ ineq ∈ rest, ineq.rel = .le ∧
      ¬ ineq.lhs.OccursWithPolarity (Polarity.pos.mul t).flip p ∧
      ¬ ineq.rhs.OccursWithPolarity (Polarity.neg.mul t).flip p)
    (htc : System.IsTopologicallyCorrect S)
    (hbound : ∀ a₀ : TopologicalSpace.Clopens X,
      setDirRel t (a₀ : Set X) (θ.truthSet R R' (updateAdmissible V p a₀).toArbitrary J) ↔
        SatisfiesMetaConj R R' (updateAdmissible V p a₀).toArbitrary J bound) :
    SatisfiesMetaConj R R' V.toArbitrary J (rest.map fun ineq ↦ ineq.subst p θ) ↔
      ∃ a₀ : TopologicalSpace.Clopens X,
        SatisfiesMetaConj R R' (updateAdmissible V p a₀).toArbitrary J S := by
  classical
  let restNP : System P N := rest.filter fun ineq ↦ decide (¬ ineq.IsPure)
  have hNP : ∀ ineq, ineq ∈ restNP ↔ ineq ∈ rest ∧ ¬ ineq.IsPure := fun _ ↦ by
    simp only [restNP, List.mem_filter, decide_eq_true_eq]
  have hrestNP : ∀ ineq ∈ restNP, ineq.rel = .le ∧
      ineq.lhs.IsSyntacticallyClosed ∧ ¬ ineq.lhs.OccursWithPolarity (Polarity.pos.mul t).flip p ∧
      ineq.rhs.IsSyntacticallyOpen ∧ ¬ ineq.rhs.OccursWithPolarity (Polarity.neg.mul t).flip p :=
    fun ineq hi ↦ by
      rcases (hNP ineq).mp hi with ⟨hr₁, hnp⟩
      have hr := hrest ineq hr₁
      have hti := htc ineq (hperm.mem_iff.mpr (List.mem_append_right _ hr₁)) hnp
      exact ⟨hr.1, hti.1, hr.2.1, hti.2, hr.2.2⟩
  have hack : SatisfiesMetaConj R R' V.toArbitrary J (restNP.map fun ineq ↦ ineq.subst p θ) ↔
      ∃ a₀ : TopologicalSpace.Clopens X,
        setDirRel t (a₀ : Set X) (θ.truthSet R R' (updateAdmissible V p a₀).toArbitrary J) ∧
          SatisfiesMetaConj R R' (updateAdmissible V p a₀).toArbitrary J restNP := by
    cases t
    · exact right_topological_ackermann_lemma R R' V J hθ hp hrestNP
    · exact left_topological_ackermann_lemma R R' V J hθ hp hrestNP
  rw [satisfiesMetaConj_map_subst_split R R' V.toArbitrary J p θ rest restNP hNP, hack]
  refine ⟨fun ⟨⟨a₀, hθa₀, ha₀np⟩, hpure⟩ ↦ ⟨a₀, ?_⟩, fun ⟨a₀, ha₀⟩ ↦ ?_⟩
  · rw [satisfiesMetaConj_of_perm_adm R R' (updateAdmissible V p a₀).toArbitrary J hperm]
    intro ineq hineq
    rcases List.mem_append.mp hineq with hleft | hright
    · exact (hbound a₀).mp hθa₀ ineq hleft
    · by_cases hpi : ineq.IsPure
      · exact (satisfiesIneq_congr_of_isPure R R' _ V.toArbitrary J hpi).mpr
          (hpure ineq hright hpi)
      · exact ha₀np ineq ((hNP ineq).mpr ⟨hright, hpi⟩)
  · rw [satisfiesMetaConj_of_perm_adm R R' (updateAdmissible V p a₀).toArbitrary J hperm] at ha₀
    exact ⟨⟨a₀, (hbound a₀).mpr fun i hi ↦ ha₀ i (List.mem_append_left _ hi),
      fun i hi ↦ ha₀ i (List.mem_append_right _ ((hNP i).mp hi).1)⟩,
      fun i hi hpi ↦ (satisfiesIneq_congr_of_isPure R R' V.toArbitrary _ J hpi).mpr
        (ha₀ i (List.mem_append_right _ hi))⟩

/-- Two-way admissible-valuation equivalence for a topologically correct `RightAckermannStep`
at any fixed nominal valuation `J` on a birelational Stone space. -/
theorem exists_admissible_iff_of_rightAckermannStep (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {θs : List (HybridFormula P N)} {rest S S' : System P N}
    (h : RightAckermannStep p θs rest S S') (htc : System.IsTopologicallyCorrect S) :
    SatisfiesMetaConj R R' V.toArbitrary J S' ↔
      ∃ a₀ : TopologicalSpace.Clopens X,
        SatisfiesMetaConj R R' (updateAdmissible V p a₀).toArbitrary J S := by
  rcases h with ⟨hperm, hθs, hrest, rfl⟩
  refine exists_admissible_iff_of_ackermann_aux R R' V J (t := .pos) hperm
    (isSyntacticallyClosed_disjList fun ψ hψ ↦
      (htc (.leIneq ψ (.var p))
        (hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))) (by simp)).1)
    (HybridFormula.notMem_propVars_disjList hθs) hrest htc fun a₀ ↦ ?_
  change (HybridFormula.disjList θs).truthSet R R' (updateAdmissible V p a₀).toArbitrary J ⊆
      (a₀ : Set X) ↔ _
  rw [HybridFormula.truthSet_disjList, Set.iUnion₂_subset_iff]
  simp only [satisfiesMetaConj_def, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, satisfiesIneq_def, HybridFormula.truthSet_var,
    AdmissibleValuation.toArbitrary_apply, updateAdmissible_self]

/-- Two-way admissible-valuation equivalence for a topologically correct `LeftAckermannStep`
at any fixed nominal valuation `J` on a birelational Stone space. -/
theorem exists_admissible_iff_of_leftAckermannStep (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {p : P} {θs : List (HybridFormula P N)} {rest S S' : System P N}
    (h : LeftAckermannStep p θs rest S S') (htc : System.IsTopologicallyCorrect S) :
    SatisfiesMetaConj R R' V.toArbitrary J S' ↔
      ∃ a₀ : TopologicalSpace.Clopens X,
        SatisfiesMetaConj R R' (updateAdmissible V p a₀).toArbitrary J S := by
  rcases h with ⟨hperm, hθs, hrest, rfl⟩
  refine exists_admissible_iff_of_ackermann_aux R R' V J (t := .neg) hperm
    (isSyntacticallyOpen_conjList fun ψ hψ ↦
      (htc (.leIneq (.var p) ψ)
        (hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))) (by simp)).2)
    (HybridFormula.notMem_propVars_conjList hθs) hrest htc fun a₀ ↦ ?_
  rw [setDirRel, HybridFormula.truthSet_conjList, Set.subset_iInter₂_iff]
  simp only [satisfiesMetaConj_def, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, satisfiesIneq_def, HybridFormula.truthSet_var,
    AdmissibleValuation.toArbitrary_apply, updateAdmissible_self]

/-- Admissible-valuation soundness of a topologically correct right-handed Ackermann step on a
birelational Stone space. -/
theorem admissiblyValidQuasi_iff_of_topologicallyCorrect_rightAckermannStep (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] (i₀ i₁ : N) {p : P} {θs : List (HybridFormula P N)}
    {rest S S' : System P N} (h : RightAckermannStep p θs rest S S')
    (htc : System.IsTopologicallyCorrect S) :
    AdmissiblyValidQuasi R R' ⟨S, [goalIneq i₀ i₁]⟩ ↔
      AdmissiblyValidQuasi R R' ⟨S', [goalIneq i₀ i₁]⟩ :=
  admissiblyValidQuasi_iff_of_exists_admissible R R' i₀ i₁ fun V J ↦
    exists_admissible_iff_of_rightAckermannStep R R' V J h htc

/-- Admissible-valuation soundness of a topologically correct left-handed Ackermann step on a
birelational Stone space. -/
theorem admissiblyValidQuasi_iff_of_topologicallyCorrect_leftAckermannStep (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] (i₀ i₁ : N) {p : P} {θs : List (HybridFormula P N)}
    {rest S S' : System P N} (h : LeftAckermannStep p θs rest S S')
    (htc : System.IsTopologicallyCorrect S) :
    AdmissiblyValidQuasi R R' ⟨S, [goalIneq i₀ i₁]⟩ ↔
      AdmissiblyValidQuasi R R' ⟨S', [goalIneq i₀ i₁]⟩ :=
  admissiblyValidQuasi_iff_of_exists_admissible R R' i₀ i₁ fun V J ↦
    exists_admissible_iff_of_leftAckermannStep R R' V J h htc

/-- Admissible-valuation soundness of any topologically correct `Stage2Trace` on a birelational
Stone space. -/
theorem admissiblyValidQuasi_iff_of_topologicallyCorrect_stage2Trace (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] {allowBlack : Bool} {i₀ i₁ : N} {S₁ S₂ : System P N}
    (t : Stage2Trace allowBlack i₀ i₁ S₁ S₂) (htc : t.IsTopologicallyCorrect) :
    AdmissiblyValidQuasi R R' ⟨S₁, [goalIneq i₀ i₁]⟩ ↔
      AdmissiblyValidQuasi R R' ⟨S₂, [goalIneq i₀ i₁]⟩ := by
  induction t with
  | refl _ => exact Iff.rfl
  | nonAck h _ ih => exact (admissiblyValidQuasi_iff_of_nonAckermannStep R R' h).trans (ih htc)
  | @rightAck S₁ _ _ _ _ _ h _ ih =>
    exact (admissiblyValidQuasi_iff_of_topologicallyCorrect_rightAckermannStep R R' i₀ i₁ h
      (htc S₁ (by simp))).trans (ih fun S hS ↦ htc S (by simp [hS]))
  | @leftAck S₁ _ _ _ _ _ h _ ih =>
    exact (admissiblyValidQuasi_iff_of_topologicallyCorrect_leftAckermannStep R R' i₀ i₁ h
      (htc S₁ (by simp))).trans (ih fun S hS ↦ htc S (by simp [hS]))

private lemma admissiblyValidQuasi_branch_iff (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] {allowBlack : Bool} {ants : MetaConjIneq P N}
    {α β : HybridFormula P N} (b : AlbaBranch allowBlack ants α β)
    (htc : b.trace.IsTopologicallyCorrect) :
    AdmissiblyValidQuasi R R' ⟨ants, [.leIneq α β]⟩ ↔ AdmissiblyValidQuasi R R' b.outputQuasi :=
  (admissiblyValidQuasi_initSystem_iff R R' b.i₀_fresh b.i₁_fresh b.i₀_ne_i₁).trans
    (admissiblyValidQuasi_iff_of_topologicallyCorrect_stage2Trace R R' b.trace htc)

private lemma admissiblyValidQuasi_branchList_iff (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] {allowBlack : Bool} {ants : MetaConjIneq P N}
    {pairs : List (HybridFormula P N × HybridFormula P N)}
    (bs : AlbaBranchList allowBlack ants pairs)
    (htc : ∀ S ∈ bs.ackermannSystems, System.IsTopologicallyCorrect S) :
    (∀ p ∈ pairs, AdmissiblyValidQuasi R R' ⟨ants, [.leIneq p.1 p.2]⟩) ↔
      (∀ q_out ∈ bs.outputQuasis, AdmissiblyValidQuasi R R' q_out) := by
  induction bs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.mem_cons, forall_eq_or_imp, AlbaBranchList.outputQuasis_cons]
    exact and_congr
      (admissiblyValidQuasi_branch_iff R R' hd fun S hS ↦ htc S (List.mem_append_left _ hS))
      (ih fun S hS ↦ htc S (List.mem_append_right _ hS))

/-- Admissible-valuation soundness of any topologically correct $\mathsf{ALBA}$ execution on a
birelational Stone space (left arm of the U-shaped diagram ). -/
theorem admissiblyValidQuasi_iff_of_topologicallyCorrect_albaExecution (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] {allowBlack : Bool} {q : QuasiInequality P N}
    {outQuasis : List (QuasiInequality P N)} (exec : AlbaExecution allowBlack q outQuasis)
    (htc : exec.IsTopologicallyCorrect) :
    AdmissiblyValidQuasi R R' q ↔
      ∀ q_out ∈ outQuasis, ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (standardTranslationQuasi q_out) := by
  rw [admissiblyValidQuasi_iff_of_stage1Reduces R R' exec.stage1,
    admissiblyValidQuasi_iff_preprocessSplit R R' exec.preprocessed_allLe.2,
    admissiblyValidQuasi_branchList_iff R R' exec.branches htc, ← exec.outQuasis_eq]
  exact forall₂_congr fun q_out hmem ↦
    admissiblyValidQuasi_iff_pure_realize R R' (exec.isPure_of_mem_outQuasis q_out hmem)

/-- Admissible-valuation soundness of a topologically correct $\mathsf{ALBA}$ execution formulated
via the conjunctive first-order sentence `albaOutputFO outQuasis`. -/
theorem admissiblyValidQuasi_iff_albaOutputFO_of_topologicallyCorrect (R R' : SetRel X X)
    [IsBirelationalStoneSpace X R R'] {allowBlack : Bool} {q : QuasiInequality P N}
    {outQuasis : List (QuasiInequality P N)} (exec : AlbaExecution allowBlack q outQuasis)
    (htc : exec.IsTopologicallyCorrect) :
    AdmissiblyValidQuasi R R' q ↔
      ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (albaOutputFO outQuasis) := by
  rw [admissiblyValidQuasi_iff_of_topologicallyCorrect_albaExecution R R' exec htc]
  simp only [realize_albaOutputFO_iff]
  exact ⟨fun h J q_out hq ↦ h q_out hq J, fun h q_out hq J ↦ h J q_out hq⟩

end AdmissibleSoundness

/-! ## Section 6: Canonicity, U-Shaped Argument, and Algebraic Equivalence -/

section CanonicityAndAlgebraicBridge

section UShapedCanonicity

variable {P : Type u} {N : Type v}

/-- Spatial canonicity of a quasi-inequality: `q` is canonical at universe `w` if whenever `q` is
admissibly valid on a birelational Stone space `(X, R, R')` with `X : Type w`, it is also
arbitrarily valid on `(X, R, R')`. -/
def QuasiInequality.IsCanonical.{w₁, u₁, v₁} {P : Type u₁} {N : Type v₁}
    (q : QuasiInequality P N) : Prop :=
  ∀ (X : Type w₁) [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'],
    AdmissiblyValidQuasi R R' q → ArbitrarilyValidQuasi R R' q

lemma QuasiInequality.isCanonical_def.{w₁, u₁, v₁} {P : Type u₁} {N : Type v₁}
    (q : QuasiInequality P N) :
    q.IsCanonical.{w₁} =
      ∀ (X : Type w₁) [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'],
        AdmissiblyValidQuasi R R' q → ArbitrarilyValidQuasi R R' q := rfl

/-- U-shaped canonicity-via-correspondence equivalence: if `q` admits a topologically correct
$\mathsf{ALBA}$ execution, then on
any birelational Stone space `(X, R, R')`, admissible validity and arbitrary validity of `q`
coincide. -/
theorem admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_topologicallyCorrect
    {X : Type w} [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    {allowBlack : Bool} {q : QuasiInequality P N}
    (h : ∃ outQuasis, ∃ exec : AlbaExecution allowBlack q outQuasis,
      exec.IsTopologicallyCorrect) :
    AdmissiblyValidQuasi R R' q ↔ ArbitrarilyValidQuasi R R' q := by
  rcases h with ⟨_, exec, htc⟩
  exact (admissiblyValidQuasi_iff_of_topologicallyCorrect_albaExecution R R' exec htc).trans
    (alba_soundness R R' exec).symm

/-- Any quasi-inequality admitting a topologically correct $\mathsf{ALBA}$ execution is canonical
at every universe `w`. -/
theorem isCanonical_of_topologicallyCorrect_albaExecution {allowBlack : Bool}
    {q : QuasiInequality P N}
    (h : ∃ outQuasis, ∃ exec : AlbaExecution allowBlack q outQuasis,
      exec.IsTopologicallyCorrect) :
    q.IsCanonical.{w} :=
  fun _ _ R R' _ hadm ↦
    (admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_topologicallyCorrect R R' h).mp hadm

end UShapedCanonicity

section AlgebraicSemantics

variable {P : Type u} {N : Type v}

/-- Algebraic valuation $v : P \to B$ into a Boolean algebra carrier `B`. -/
abbrev AlgebraicValuation (B : Type w) (P : Type u) : Type (max u w) := P → B

/-- Algebraic interpretation of a `SubordFormula` on any Boolean algebra `B` with `ModalOp B`
(evaluating `.var, .bot, .top, .neg, .and, .or, .imp, .box, .dia`, defaulting to `⊥` on dotted
connectives `.dotDia`/`.dotBox`). -/
@[simp, grind =]
def SubordFormula.evalAlg {B : Type w} [BooleanAlgebra B] [ModalOp B]
    (v : AlgebraicValuation B P) : SubordFormula P → B
  | .var p => v p | .bot => ⊥ | .top => ⊤ | .neg φ => (φ.evalAlg v)ᶜ
  | .and φ ψ => φ.evalAlg v ⊓ ψ.evalAlg v | .or φ ψ => φ.evalAlg v ⊔ ψ.evalAlg v
  | .imp φ ψ => (φ.evalAlg v)ᶜ ⊔ ψ.evalAlg v
  | .box φ => ModalOp.box (φ.evalAlg v) | .dia φ => ModalOp.dia (φ.evalAlg v)
  | .dotDia _ | .dotBox _ => ⊥

/-- Algebraic interpretation of a `HybridFormula` on any Boolean algebra `B` with `ModalOp B`,
intended for formulas satisfying `HasNoNominals ∧ HasNoBlack ∧ HasNoDotted` (defaulting to `⊥`
on nominals, dotted modalities, and black modalities). -/
@[simp, grind =]
def HybridFormula.evalAlg {B : Type w} [BooleanAlgebra B] [ModalOp B]
    (v : AlgebraicValuation B P) : HybridFormula P N → B
  | .var p => v p | .bot => ⊥ | .top => ⊤ | .neg φ => (φ.evalAlg v)ᶜ
  | .and φ ψ => φ.evalAlg v ⊓ ψ.evalAlg v | .or φ ψ => φ.evalAlg v ⊔ ψ.evalAlg v
  | .imp φ ψ => (φ.evalAlg v)ᶜ ⊔ ψ.evalAlg v
  | .box φ => ModalOp.box (φ.evalAlg v) | .dia φ => ModalOp.dia (φ.evalAlg v)
  | .nom _ | .dotDia _ | .dotBox _
  | .blackBox _ | .blackDia _ | .blackDotBox _ | .blackDotDia _ => ⊥

/-- Embedding `SubordFormula.toHybrid` commutes with algebraic evaluation `evalAlg`. -/
@[simp, grind =]
theorem HybridFormula.evalAlg_toHybrid {B : Type w} [BooleanAlgebra B] [ModalOp B]
    (v : AlgebraicValuation B P) (φ : SubordFormula P) :
    (φ.toHybrid : HybridFormula P N).evalAlg v = φ.evalAlg v := by
  induction φ with
  | var _ | bot | top | dotDia _ | dotBox _ => rfl
  | neg _ ih | box _ ih | dia _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

section AlgebraicSatisfaction

variable (B : Type w) [BooleanAlgebra B] [Subordination B] [ModalOp B]

/-- Algebraic satisfaction of an inequality $\varphi \triangleleft \psi$ in `(B, ≺, ⋄)` under
valuation `v : P → B` (intended when `ineq` satisfies `HasNoNominals ∧ HasNoBlack ∧ HasNoDotted`).
-/
@[simp, grind =]
def SatisfiesIneqAlg (v : AlgebraicValuation B P) (ineq : Inequality P N) : Prop :=
  match ineq.rel with
  | .le => ineq.lhs.evalAlg v ≤ ineq.rhs.evalAlg v
  | .subord => Subordination.subord (ineq.lhs.evalAlg v) (ineq.rhs.evalAlg v)

lemma satisfiesIneqAlg_def (v : AlgebraicValuation B P) (ineq : Inequality P N) :
    SatisfiesIneqAlg B v ineq = match ineq.rel with
      | .le => ineq.lhs.evalAlg v ≤ ineq.rhs.evalAlg v
      | .subord => Subordination.subord (ineq.lhs.evalAlg v) (ineq.rhs.evalAlg v) := rfl

/-- Algebraic satisfaction of a meta-conjunction of inequalities in `(B, ≺, ⋄)` under `v`. -/
@[simp, grind =]
def SatisfiesMetaConjAlg (v : AlgebraicValuation B P) (L : MetaConjIneq P N) : Prop :=
  ∀ ineq ∈ L, SatisfiesIneqAlg B v ineq

lemma satisfiesMetaConjAlg_def (v : AlgebraicValuation B P) (L : MetaConjIneq P N) :
    SatisfiesMetaConjAlg B v L = ∀ ineq ∈ L, SatisfiesIneqAlg B v ineq := rfl

/-- Algebraic satisfaction of a quasi-inequality in `(B, ≺, ⋄)` under valuation `v : P → B`. -/
@[simp, grind =]
def SatisfiesQuasiAlg (v : AlgebraicValuation B P) (q : QuasiInequality P N) : Prop :=
  SatisfiesMetaConjAlg B v q.antecedents → SatisfiesMetaConjAlg B v q.consequents

lemma satisfiesQuasiAlg_def (v : AlgebraicValuation B P) (q : QuasiInequality P N) :
    SatisfiesQuasiAlg B v q =
      (SatisfiesMetaConjAlg B v q.antecedents → SatisfiesMetaConjAlg B v q.consequents) := rfl

/-- Algebraic validity of a quasi-inequality on `(B, ≺, ⋄)` (intended for quasi-inequalities
satisfying `HasNoNominals ∧ HasNoBlack ∧ HasNoDotted`). -/
def AlgebraicallyValidQuasi (q : QuasiInequality P N) : Prop :=
  ∀ v : AlgebraicValuation B P, SatisfiesQuasiAlg B v q

lemma algebraicallyValidQuasi_def (q : QuasiInequality P N) :
    AlgebraicallyValidQuasi B q = ∀ v : AlgebraicValuation B P, SatisfiesQuasiAlg B v q := rfl

end AlgebraicSatisfaction

/-- Preservation of a quasi-inequality under taking canonical extensions of modal subordination
algebras at universe `w`. -/
def QuasiInequality.PreservedUnderCanonicalExtensions.{w₁, u₁, v₁} {P : Type u₁} {N : Type v₁}
    (q : QuasiInequality P N) : Prop :=
  ∀ (B : Type w₁) [BooleanAlgebra B] [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
    (Bδ : Type w₁) [CompleteBooleanAlgebra Bδ] (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb],
      AlgebraicallyValidQuasi B q →
        @AlgebraicallyValidQuasi P N Bδ _ (SubordinationAlgebra.piSubordination emb)
          (SubordinationAlgebra.piModalOp emb) q

lemma QuasiInequality.preservedUnderCanonicalExtensions_def.{w₁, u₁, v₁}
    {P : Type u₁} {N : Type v₁} (q : QuasiInequality P N) :
    q.PreservedUnderCanonicalExtensions.{w₁} =
      ∀ (B : Type w₁) [BooleanAlgebra B] [Subordination B] [ModalOp B]
        [IsModalSubordinationAlgebra B] (Bδ : Type w₁) [CompleteBooleanAlgebra Bδ]
        (emb : BoundedLatticeHom B Bδ) [CanExt.IsCanonicalExtension emb],
          AlgebraicallyValidQuasi B q →
            @AlgebraicallyValidQuasi P N Bδ _ (SubordinationAlgebra.piSubordination emb)
              (SubordinationAlgebra.piModalOp emb) q := rfl

end AlgebraicSemantics

section SpatialInvarianceAndDualityBridge

variable {P : Type u} {N : Type v}

private lemma orderIso_map_compl {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) (a : A) : e aᶜ = (e a)ᶜ :=
  (compl_unique (by rw [← e.map_inf a aᶜ, inf_compl_eq_bot, e.map_bot])
    (by rw [← e.map_sup a aᶜ, sup_compl_eq_top, e.map_top])).symm

private lemma forall_equiv_rel {X : Type w} {Y : Type w'} (e : X ≃ Y)
    {p₁ : X → Prop} {p₂ : Y → Prop} {q₁ : X → Prop} {q₂ : Y → Prop}
    (hp : ∀ x, p₂ (e x) ↔ p₁ x) (hq : ∀ x, q₁ x ↔ q₂ (e x)) :
    (∀ x : X, p₁ x → q₁ x) ↔ (∀ y : Y, p₂ y → q₂ y) :=
  ⟨fun h y hy ↦ by rw [← e.apply_symm_apply y] at hy ⊢; exact (hq _).mp (h _ ((hp _).mp hy)),
    fun h x hx ↦ (hq x).mpr (h (e x) ((hp x).mpr hx))⟩

private lemma exists_equiv_rel {X : Type w} {Y : Type w'} (e : X ≃ Y)
    {p₁ : X → Prop} {p₂ : Y → Prop} {q₁ : X → Prop} {q₂ : Y → Prop}
    (hp : ∀ x, p₂ (e x) ↔ p₁ x) (hq : ∀ x, q₁ x ↔ q₂ (e x)) :
    (∃ x : X, p₁ x ∧ q₁ x) ↔ (∃ y : Y, p₂ y ∧ q₂ y) :=
  ⟨fun ⟨x, hx, hqx⟩ ↦ ⟨e x, (hp x).mpr hx, (hq x).mp hqx⟩, fun ⟨y, hy, hqy⟩ ↦ by
    rw [← e.apply_symm_apply y] at hy hqy; exact ⟨e.symm y, (hp _).mp hy, (hq _).mpr hqy⟩⟩

private lemma satisfies_of_equiv {X : Type w} {Y : Type w'}
    {R₁ R₁' : SetRel X X} {R₂ R₂' : SetRel Y Y} (e : X ≃ Y)
    (hR : ∀ x y : X, (e x, e y) ∈ R₂ ↔ (x, y) ∈ R₁)
    (hR' : ∀ x y : X, (e x, e y) ∈ R₂' ↔ (x, y) ∈ R₁')
    (V : ArbitraryValuation Y P) (J : NominalValuation Y N) (φ : HybridFormula P N) (x : X) :
    φ.Satisfies R₁ R₁' (fun p ↦ e ⁻¹' V p) (fun i ↦ e.symm (J i)) x ↔
      φ.Satisfies R₂ R₂' V J (e x) := by
  induction φ generalizing x with
  | var _ | bot | top => rfl
  | nom _ => exact e.eq_symm_apply
  | neg _ ih => exact not_congr (ih x)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ x) (ih₂ x)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ x) (ih₂ x)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ x) (ih₂ x)
  | box _ ih => exact forall_equiv_rel e (fun y ↦ hR' x y) ih
  | dia _ ih => exact exists_equiv_rel e (fun y ↦ hR' x y) ih
  | dotDia _ ih => exact exists_equiv_rel e (fun y ↦ hR y x) ih
  | dotBox _ ih => exact forall_equiv_rel e (fun y ↦ hR y x) ih
  | blackBox _ ih => exact forall_equiv_rel e (fun y ↦ hR' y x) ih
  | blackDia _ ih => exact exists_equiv_rel e (fun y ↦ hR' y x) ih
  | blackDotBox _ ih => exact forall_equiv_rel e (fun y ↦ hR x y) ih
  | blackDotDia _ ih => exact exists_equiv_rel e (fun y ↦ hR x y) ih

private lemma satisfiesQuasi_of_equiv {X : Type w} {Y : Type w'}
    {R₁ R₁' : SetRel X X} {R₂ R₂' : SetRel Y Y} (e : X ≃ Y)
    (hR : ∀ x y : X, (e x, e y) ∈ R₂ ↔ (x, y) ∈ R₁)
    (hR' : ∀ x y : X, (e x, e y) ∈ R₂' ↔ (x, y) ∈ R₁')
    (V : ArbitraryValuation Y P) (J : NominalValuation Y N) (q : QuasiInequality P N) :
    SatisfiesQuasi R₁ R₁' (fun p ↦ e ⁻¹' V p) (fun i ↦ e.symm (J i)) q ↔
      SatisfiesQuasi R₂ R₂' V J q := by
  have hineq : ∀ ineq : Inequality P N,
      SatisfiesIneq R₁ R₁' (fun p ↦ e ⁻¹' V p) (fun i ↦ e.symm (J i)) ineq ↔
        SatisfiesIneq R₂ R₂' V J ineq := by
    intro ineq
    have hlhs : ineq.lhs.truthSet R₁ R₁' (fun p ↦ e ⁻¹' V p) (fun i ↦ e.symm (J i)) =
        e ⁻¹' (ineq.lhs.truthSet R₂ R₂' V J) :=
      Set.ext fun x ↦ satisfies_of_equiv e hR hR' V J ineq.lhs x
    have hrhs : ineq.rhs.truthSet R₁ R₁' (fun p ↦ e ⁻¹' V p) (fun i ↦ e.symm (J i)) =
        e ⁻¹' (ineq.rhs.truthSet R₂ R₂' V J) :=
      Set.ext fun x ↦ satisfies_of_equiv e hR hR' V J ineq.rhs x
    cases hrel : ineq.rel with
    | le =>
      simp only [satisfiesIneq_def, hrel, hlhs, hrhs]
      exact e.surjective.preimage_subset_preimage_iff
    | subord =>
      simp only [satisfiesIneq_def, hrel, hlhs, hrhs]
      have himg : R₁.image (e ⁻¹' (ineq.lhs.truthSet R₂ R₂' V J)) =
          e ⁻¹' (R₂.image (ineq.lhs.truthSet R₂ R₂' V J)) := by
        ext x; simp only [SetRel.mem_image, Set.mem_preimage]
        exact exists_equiv_rel e (fun _ ↦ Iff.rfl) (fun y ↦ (hR y x).symm)
      rw [himg]; exact e.surjective.preimage_subset_preimage_iff
  exact imp_congr (forall₂_congr fun i _ ↦ hineq i) (forall₂_congr fun i _ ↦ hineq i)

/-- Arbitrary validity of a quasi-inequality is invariant under birelational frame isomorphisms. -/
theorem arbitrarilyValidQuasi_iff_of_equiv {X : Type w} {Y : Type w'}
    {R₁ R₁' : SetRel X X} {R₂ R₂' : SetRel Y Y} (e : X ≃ Y)
    (hR : ∀ x y : X, (e x, e y) ∈ R₂ ↔ (x, y) ∈ R₁)
    (hR' : ∀ x y : X, (e x, e y) ∈ R₂' ↔ (x, y) ∈ R₁') (q : QuasiInequality P N) :
    ArbitrarilyValidQuasi R₁ R₁' q ↔ ArbitrarilyValidQuasi R₂ R₂' q := by
  refine ⟨fun h V J ↦ (satisfiesQuasi_of_equiv e hR hR' V J q).mp
      (h (fun p ↦ e ⁻¹' V p) (fun i ↦ e.symm (J i))), fun h V J ↦ ?_⟩
  have hback := (satisfiesQuasi_of_equiv e hR hR' (fun p ↦ e.symm ⁻¹' V p) (fun i ↦ e (J i)) q).mpr
    (h (fun p ↦ e.symm ⁻¹' V p) (fun i ↦ e (J i)))
  have hV : (fun p ↦ e ⁻¹' (e.symm ⁻¹' V p)) = V := by funext p; ext x; simp
  have hJ : (fun i ↦ e.symm (e (J i))) = J := by funext i; simp
  rwa [hV, hJ] at hback

/-- Admissible validity of a quasi-inequality is invariant under birelational homeomorphisms. -/
theorem admissiblyValidQuasi_iff_of_homeomorph {X : Type w} {Y : Type w'}
    [TopologicalSpace X] [TopologicalSpace Y] {R₁ R₁' : SetRel X X} {R₂ R₂' : SetRel Y Y}
    (e : X ≃ₜ Y)
    (hR : ∀ x y : X, (e x, e y) ∈ R₂ ↔ (x, y) ∈ R₁)
    (hR' : ∀ x y : X, (e x, e y) ∈ R₂' ↔ (x, y) ∈ R₁') (q : QuasiInequality P N) :
    AdmissiblyValidQuasi R₁ R₁' q ↔ AdmissiblyValidQuasi R₂ R₂' q := by
  refine ⟨fun h V J ↦ ?_, fun h V J ↦ ?_⟩
  · let V' : AdmissibleValuation X P :=
      fun p ↦ ⟨e ⁻¹' (V p : Set Y), (V p).isClopen.preimage e.continuous⟩
    exact (satisfiesQuasi_of_equiv e.toEquiv hR hR' V.toArbitrary J q).mp
      (h V' (fun i ↦ e.symm (J i)))
  · let V' : AdmissibleValuation Y P :=
      fun p ↦ ⟨e.symm ⁻¹' (V p : Set X), (V p).isClopen.preimage e.symm.continuous⟩
    have hback := (satisfiesQuasi_of_equiv e.toEquiv hR hR' V'.toArbitrary (fun i ↦ e (J i)) q).mpr
      (h V' (fun i ↦ e (J i)))
    have hV : (fun p ↦ e.toEquiv ⁻¹' V'.toArbitrary p) = V.toArbitrary := by
      funext p; ext x; simp [V']
    have hJ : (fun i ↦ e.toEquiv.symm (e (J i))) = J := by funext i; simp
    rwa [hV, hJ] at hback

private lemma truthSet_dualSpace_eq_clopensOrderIso {B : Type w} [BooleanAlgebra B]
    [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
    (v : AlgebraicValuation B P) (J : NominalValuation (StoneSpectrum B) N)
    {φ : HybridFormula P N}
    (hnn : φ.HasNoNominals) (hnb : φ.HasNoBlack) (hnd : φ.HasNoDotted) :
    φ.truthSet (DualSpace.subordRel B) (DualSpace.modalRel B)
        (fun p ↦ (StoneSpectrum.clopensOrderIso B (v p) : Set (StoneSpectrum B))) J =
      (StoneSpectrum.clopensOrderIso B (φ.evalAlg v) : Set (StoneSpectrum B)) := by
  induction φ with
  | var _ => rfl | nom _ => cases hnn | bot | top => simp
  | neg _ ih =>
    rw [HybridFormula.truthSet_neg, HybridFormula.evalAlg, orderIso_map_compl,
      TopologicalSpace.Clopens.coe_compl, ih hnn hnb hnd]
  | and _ _ ih₁ ih₂ =>
    rw [HybridFormula.truthSet_and, HybridFormula.evalAlg, map_inf,
      TopologicalSpace.Clopens.coe_inf, ih₁ hnn.1 hnb.1 hnd.1, ih₂ hnn.2 hnb.2 hnd.2]
  | or _ _ ih₁ ih₂ =>
    rw [HybridFormula.truthSet_or, HybridFormula.evalAlg, map_sup,
      TopologicalSpace.Clopens.coe_sup, ih₁ hnn.1 hnb.1 hnd.1, ih₂ hnn.2 hnb.2 hnd.2]
  | imp _ _ ih₁ ih₂ =>
    rw [HybridFormula.truthSet_imp, HybridFormula.evalAlg, map_sup, orderIso_map_compl,
      TopologicalSpace.Clopens.coe_sup, TopologicalSpace.Clopens.coe_compl,
      ih₁ hnn.1 hnb.1 hnd.1, ih₂ hnn.2 hnb.2 hnd.2]
  | box _ ih =>
    rw [HybridFormula.truthSet_box, HybridFormula.evalAlg,
      SubordinationAlgebra.clopensOrderIso_box, SubordinationAlgebra.coe_clopenBox, ih hnn hnb hnd]
  | dia _ ih =>
    rw [HybridFormula.truthSet_dia, HybridFormula.evalAlg,
      SubordinationAlgebra.clopensOrderIso_dia, SubordinationAlgebra.coe_clopenDia, ih hnn hnb hnd]
  | dotDia _ | dotBox _ => cases hnd
  | blackBox _ | blackDia _ | blackDotBox _ | blackDotDia _ => cases hnb

private lemma evalAlg_canonicalExtension_eq_stoneSetOrderIso {B : Type w} {Bδ : Type w'}
    [BooleanAlgebra B] [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
    [CompleteBooleanAlgebra Bδ] (emb : BoundedLatticeHom B Bδ) [CanExt.IsCanonicalExtension emb]
    (V : ArbitraryValuation (StoneSpectrum B) P) (J : NominalValuation (StoneSpectrum B) N)
    {φ : HybridFormula P N}
    (hnn : φ.HasNoNominals) (hnb : φ.HasNoBlack) (hnd : φ.HasNoDotted) :
    @HybridFormula.evalAlg P N Bδ _ (SubordinationAlgebra.piModalOp emb)
        (fun p ↦ CanExt.stoneSetOrderIso emb (V p)) φ =
      CanExt.stoneSetOrderIso emb
        (φ.truthSet (DualSpace.subordRel B) (DualSpace.modalRel B) V J) := by
  let _ : ModalOp Bδ := SubordinationAlgebra.piModalOp emb
  induction φ with
  | var _ => rfl | nom _ => cases hnn
  | bot => exact (CanExt.stoneSetOrderIso emb).map_bot.symm
  | top => exact (CanExt.stoneSetOrderIso emb).map_top.symm
  | neg _ ih =>
    rw [HybridFormula.truthSet_neg, HybridFormula.evalAlg, orderIso_map_compl, ih hnn hnb hnd]
  | and _ _ ih₁ ih₂ =>
    rw [HybridFormula.truthSet_and, HybridFormula.evalAlg, map_inf,
      ih₁ hnn.1 hnb.1 hnd.1, ih₂ hnn.2 hnb.2 hnd.2]
  | or _ _ ih₁ ih₂ =>
    rw [HybridFormula.truthSet_or, HybridFormula.evalAlg, map_sup,
      ih₁ hnn.1 hnb.1 hnd.1, ih₂ hnn.2 hnb.2 hnd.2]
  | imp _ _ ih₁ ih₂ =>
    rw [HybridFormula.truthSet_imp, HybridFormula.evalAlg, map_sup, orderIso_map_compl,
      ih₁ hnn.1 hnb.1 hnd.1, ih₂ hnn.2 hnb.2 hnd.2]
  | box _ ih =>
    rw [HybridFormula.truthSet_box, Rel.core_eq_compl_preimage_compl, HybridFormula.evalAlg,
      ModalOp.box_def, ih hnn hnb hnd, orderIso_map_compl, ← orderIso_map_compl,
      ← SubordinationAlgebra.circDia_def]
    exact congrArg compl (SubordinationAlgebra.stoneSetOrderIso_circDia emb _).symm
  | dia _ ih =>
    rw [HybridFormula.truthSet_dia, HybridFormula.evalAlg, ih hnn hnb hnd,
      ← SubordinationAlgebra.circDia_def]
    exact (SubordinationAlgebra.stoneSetOrderIso_circDia emb _).symm
  | dotDia _ | dotBox _ => cases hnd
  | blackBox _ | blackDia _ | blackDotBox _ | blackDotDia _ => cases hnb

private lemma algebraicallyValidQuasi_of_subsingleton {B : Type w} [BooleanAlgebra B]
    [Subordination B] [ModalOp B] [IsSubordinationAlgebra B] [Subsingleton B]
    (q : QuasiInequality P N) : AlgebraicallyValidQuasi B q := fun v _ ineq _ ↦ by
  cases hrel : ineq.rel with
  | le => simp [hrel, Subsingleton.elim (ineq.lhs.evalAlg v) (ineq.rhs.evalAlg v)]
  | subord =>
    simp only [satisfiesIneqAlg_def, hrel]
    rw [Subsingleton.elim (ineq.lhs.evalAlg v) ⊥, Subsingleton.elim (ineq.rhs.evalAlg v) ⊥]
    exact IsSubordinationAlgebra.bot_subord_bot

/-- Algebraic-to-dual validity equivalence: for any modal subordination algebra `B` and any
nominal-, black-, and dotted-free quasi-inequality `q`, algebraic validity on `B` is equivalent to
admissible validity on the dual birelational Stone space
`(StoneSpectrum B, DualSpace.subordRel B, DualSpace.modalRel B)`. -/
theorem algebraicallyValidQuasi_iff_admissiblyValidQuasi_dualSpace {B : Type w}
    [BooleanAlgebra B] [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
    {q : QuasiInequality P N}
    (hnn : q.HasNoNominals) (hnb : q.HasNoBlack) (hnd : q.HasNoDotted) :
    AlgebraicallyValidQuasi B q ↔
      AdmissiblyValidQuasi (DualSpace.subordRel B) (DualSpace.modalRel B) q := by
  by_cases hnt : Nontrivial B
  · obtain ⟨x₀⟩ : Nonempty (StoneSpectrum B) := StoneSpectrum.nonempty_iff_nontrivial.mpr hnt
    have hsat_iff : ∀ (v : AlgebraicValuation B P) (J : NominalValuation (StoneSpectrum B) N),
        SatisfiesQuasiAlg B v q ↔
          SatisfiesQuasi (DualSpace.subordRel B) (DualSpace.modalRel B)
            (AdmissibleValuation.toArbitrary
              fun p ↦ StoneSpectrum.clopensOrderIso B (v p)) J q := by
      intro v J
      have hineq : ∀ ineq : Inequality P N,
          ineq.HasNoNominals → ineq.HasNoBlack → ineq.HasNoDotted →
          (SatisfiesIneqAlg B v ineq ↔
            SatisfiesIneq (DualSpace.subordRel B) (DualSpace.modalRel B)
              (AdmissibleValuation.toArbitrary
                fun p ↦ StoneSpectrum.clopensOrderIso B (v p)) J ineq) := fun ineq h1 h2 h3 ↦ by
        have hl := truthSet_dualSpace_eq_clopensOrderIso v J h1.1 h2.1 h3.1
        have hr := truthSet_dualSpace_eq_clopensOrderIso v J h1.2 h2.2 h3.2
        cases hrel : ineq.rel <;> simp only [satisfiesIneqAlg_def, satisfiesIneq_def, hrel,
          AdmissibleValuation.toArbitrary_def] <;> rw [hl, hr]
        · exact (StoneSpectrum.clopensOrderIso B).le_iff_le.symm
        · exact SubordinationAlgebra.subord_iff_clopenSubord
      exact imp_congr
        (forall₂_congr fun i hi ↦ hineq i (hnn.1 i hi) (hnb.1 i hi) (hnd.1 i hi))
        (forall₂_congr fun i hi ↦ hineq i (hnn.2 i hi) (hnb.2 i hi) (hnd.2 i hi))
    refine ⟨fun halg V J ↦ ?_, fun hadm v ↦ (hsat_iff v (fun _ ↦ x₀)).mpr
      (hadm (fun p ↦ StoneSpectrum.clopensOrderIso B (v p)) (fun _ ↦ x₀))⟩
    let v : AlgebraicValuation B P := fun p ↦ (StoneSpectrum.clopensOrderIso B).symm (V p)
    have hVeq : (fun p ↦ StoneSpectrum.clopensOrderIso B (v p) :
        AdmissibleValuation (StoneSpectrum B) P) = V := by funext p; simp [v]
    have h := (hsat_iff v J).mp (halg v); rwa [hVeq] at h
  · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
    have : IsEmpty (StoneSpectrum B) :=
      not_nonempty_iff.mp (mt StoneSpectrum.nonempty_iff_nontrivial.mp hnt)
    exact iff_of_true (algebraicallyValidQuasi_of_subsingleton q)
      fun _ _ _ ineq _ ↦ by cases hrel : ineq.rel <;> simp [hrel]

/-- Canonical-extension-to-dual validity equivalence: for any modal subordination algebra `B`, any
canonical extension `emb : BoundedLatticeHom B Bδ` equipped with `piSubordination emb` and
`piModalOp emb`, and any nominal-, black-, and dotted-free quasi-inequality `q`, algebraic validity
on `Bδ` is equivalent to arbitrary validity on the dual birelational Stone space
`(StoneSpectrum B, DualSpace.subordRel B, DualSpace.modalRel B)`. -/
theorem algebraicallyValidQuasi_canonicalExtension_iff_arbitrarilyValidQuasi_dualSpace
    {B : Type w} {Bδ : Type w'} [BooleanAlgebra B] [Subordination B] [ModalOp B]
    [IsModalSubordinationAlgebra B] [CompleteBooleanAlgebra Bδ] (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb] {q : QuasiInequality P N}
    (hnn : q.HasNoNominals) (hnb : q.HasNoBlack) (hnd : q.HasNoDotted) :
    @AlgebraicallyValidQuasi P N Bδ _ (SubordinationAlgebra.piSubordination emb)
        (SubordinationAlgebra.piModalOp emb) q ↔
      ArbitrarilyValidQuasi (DualSpace.subordRel B) (DualSpace.modalRel B) q := by
  let _ : Subordination Bδ := SubordinationAlgebra.piSubordination emb
  let _ : ModalOp Bδ := SubordinationAlgebra.piModalOp emb
  have _ : IsModalSubordinationAlgebra Bδ :=
    SubordinationAlgebra.isModalSubordinationAlgebra_canonicalExtension emb
  by_cases hnt : Nontrivial B
  · obtain ⟨x₀⟩ : Nonempty (StoneSpectrum B) := StoneSpectrum.nonempty_iff_nontrivial.mpr hnt
    have hsat_iff : ∀ (V : ArbitraryValuation (StoneSpectrum B) P)
        (J : NominalValuation (StoneSpectrum B) N),
        SatisfiesQuasiAlg Bδ (fun p ↦ CanExt.stoneSetOrderIso emb (V p)) q ↔
          SatisfiesQuasi (DualSpace.subordRel B) (DualSpace.modalRel B) V J q := by
      intro V J
      have hineq : ∀ ineq : Inequality P N,
          ineq.HasNoNominals → ineq.HasNoBlack → ineq.HasNoDotted →
          (SatisfiesIneqAlg Bδ (fun p ↦ CanExt.stoneSetOrderIso emb (V p)) ineq ↔
            SatisfiesIneq (DualSpace.subordRel B) (DualSpace.modalRel B) V J ineq) :=
        fun ineq h1 h2 h3 ↦ by
          have hl := evalAlg_canonicalExtension_eq_stoneSetOrderIso emb V J h1.1 h2.1 h3.1
          have hr := evalAlg_canonicalExtension_eq_stoneSetOrderIso emb V J h1.2 h2.2 h3.2
          cases hrel : ineq.rel <;> simp only [satisfiesIneqAlg_def, satisfiesIneq_def, hrel] <;>
            rw [hl, hr]
          · exact OrderIso.le_iff_le _
          · exact SubordinationAlgebra.piSubord_stoneSetOrderIso_iff emb
      exact imp_congr
        (forall₂_congr fun i hi ↦ hineq i (hnn.1 i hi) (hnb.1 i hi) (hnd.1 i hi))
        (forall₂_congr fun i hi ↦ hineq i (hnn.2 i hi) (hnb.2 i hi) (hnd.2 i hi))
    refine ⟨fun halg V J ↦ (hsat_iff V J).mp (halg _), fun harb v ↦ ?_⟩
    let V : ArbitraryValuation (StoneSpectrum B) P :=
      fun p ↦ (CanExt.stoneSetOrderIso emb).symm (v p)
    have hveq : (fun p ↦ CanExt.stoneSetOrderIso emb (V p)) = v := by funext p; simp [V]
    rw [← hveq]; exact (hsat_iff V (fun _ ↦ x₀)).mpr (harb V (fun _ ↦ x₀))
  · have : IsEmpty (StoneSpectrum B) :=
      not_nonempty_iff.mp (mt StoneSpectrum.nonempty_iff_nontrivial.mp hnt)
    have : Subsingleton Bδ :=
      (CanExt.stoneSetOrderIso emb).toEquiv.subsingleton_congr.mp inferInstance
    exact iff_of_true (algebraicallyValidQuasi_of_subsingleton q)
      fun _ _ _ ineq _ ↦ by cases hrel : ineq.rel <;> simp [hrel]

/-- Spatial canonicity at universe `w` implies preservation under canonical extensions from any
modal subordination algebra `B : Type w` to any canonical extension `Bδ : Type w'`. -/
theorem algebraicallyValidQuasi_canonicalExtension_of_isCanonical
    {q : QuasiInequality P N} (hnn : q.HasNoNominals) (hnb : q.HasNoBlack) (hnd : q.HasNoDotted)
    (hcan : q.IsCanonical.{w})
    {B : Type w} [BooleanAlgebra B] [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
    {Bδ : Type w'} [CompleteBooleanAlgebra Bδ] (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb] (hvalid : AlgebraicallyValidQuasi B q) :
    @AlgebraicallyValidQuasi P N Bδ _ (SubordinationAlgebra.piSubordination emb)
      (SubordinationAlgebra.piModalOp emb) q :=
  (algebraicallyValidQuasi_canonicalExtension_iff_arbitrarilyValidQuasi_dualSpace emb
    hnn hnb hnd).mpr
    (hcan (StoneSpectrum B) (DualSpace.subordRel B) (DualSpace.modalRel B)
      ((algebraicallyValidQuasi_iff_admissiblyValidQuasi_dualSpace hnn hnb hnd).mp hvalid))

/-- Equivalence of spatial canonicity and algebraic canonical-extension preservation: for any
nominal-, black-, and dotted-free quasi-inequality `q`, spatial canonicity `q.IsCanonical` is
equivalent to `q.PreservedUnderCanonicalExtensions`. -/
theorem isCanonical_iff_preservedUnderCanonicalExtensions {q : QuasiInequality P N}
    (hnn : q.HasNoNominals) (hnb : q.HasNoBlack) (hnd : q.HasNoDotted) :
    q.IsCanonical.{w} ↔ q.PreservedUnderCanonicalExtensions.{w} := by
  refine ⟨fun hcan B _ _ _ _ Bδ _ emb _ hvalid ↦
    algebraicallyValidQuasi_canonicalExtension_of_isCanonical hnn hnb hnd hcan emb hvalid,
    fun hpres X _ R R' h hadm ↦ ?_⟩
  have := h.compactSpace; have := h.t2Space; have := h.totallyDisconnectedSpace
  let _ : Subordination (TopologicalSpace.Clopens X) := SubordinationAlgebra.clopenSubordination R
  let _ : ModalOp (TopologicalSpace.Clopens X) :=
    SubordinationAlgebra.clopenModalOp R' h.isClopenModalRel
  have _ : IsModalSubordinationAlgebra (TopologicalSpace.Clopens X) :=
    SubordinationAlgebra.isModalSubordinationAlgebra_clopens R R'
  let e : X ≃ₜ StoneSpectrum (TopologicalSpace.Clopens X) := StoneSpectrum.evalHomeomorph X
  have hR : ∀ x y : X, (e x, e y) ∈ DualSpace.subordRel (TopologicalSpace.Clopens X) ↔
      (x, y) ∈ R := fun _ _ ↦ DualSpace.evalHomeomorph_mem_subordRel_iff R R'
  have hR' : ∀ x y : X, (e x, e y) ∈ DualSpace.modalRel (TopologicalSpace.Clopens X) ↔
      (x, y) ∈ R' := fun _ _ ↦ DualSpace.evalHomeomorph_mem_modalRel_iff R R'
  have halg : AlgebraicallyValidQuasi (TopologicalSpace.Clopens X) q :=
    (algebraicallyValidQuasi_iff_admissiblyValidQuasi_dualSpace hnn hnb hnd).mpr
      ((admissiblyValidQuasi_iff_of_homeomorph e hR hR' q).mp hadm)
  have halgδ := hpres (TopologicalSpace.Clopens X)
    (Set (StoneSpectrum (TopologicalSpace.Clopens X)))
    (StoneSpectrum.setEmbedding (TopologicalSpace.Clopens X)) halg
  exact (arbitrarilyValidQuasi_iff_of_equiv e.toEquiv hR hR' q).mpr
    ((algebraicallyValidQuasi_canonicalExtension_iff_arbitrarilyValidQuasi_dualSpace
      (StoneSpectrum.setEmbedding (TopologicalSpace.Clopens X)) hnn hnb hnd).mp halgδ)

end SpatialInvarianceAndDualityBridge

/-! ### Non-Vacuity Witness: Canonicity of $p \prec q \Rightarrow p \le q$ -/

section NonVacuity

/-- The concrete $\mathsf{ALBA}$ execution `reflexiveSubordExecution` on
$p \prec q \Rightarrow p \le q$ is topologically correct. -/
theorem isTopologicallyCorrect_reflexiveSubordExecution :
    reflexiveSubordExecution.IsTopologicallyCorrect := by
  intro S hS ineq hineq _
  change S ∈ [
    [.leIneq (.dotDia (.var false)) (.var true),
      .leIneq (.nom 0) (.var false), .leIneq (.var true) (.neg (.nom 1))],
    [.leIneq (.dotDia (.nom 0)) (.var true), .leIneq (.var true) (.neg (.nom 1))] ] at hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hineq
  · rcases hineq with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
  · rcases hineq with rfl | rfl <;> exact ⟨by simp, by simp⟩

/-- End-to-end canonicity witness: $p \prec q \Rightarrow p \le q$ (`reflexiveSubordQuasi`) is
spatially canonical at every universe `w`. -/
theorem isCanonical_reflexiveSubordQuasi :
    reflexiveSubordQuasi.IsCanonical.{w} :=
  isCanonical_of_topologicallyCorrect_albaExecution
    ⟨[reflexiveSubordOutputQuasi], reflexiveSubordExecution,
      isTopologicallyCorrect_reflexiveSubordExecution⟩

/-- End-to-end algebraic canonicity witness: $p \prec q \Rightarrow p \le q$ is preserved under
canonical extensions of modal subordination algebras at every universe `w`. -/
theorem preservedUnderCanonicalExtensions_reflexiveSubordQuasi :
    reflexiveSubordQuasi.PreservedUnderCanonicalExtensions.{w} :=
  (isCanonical_iff_preservedUnderCanonicalExtensions
    ⟨fun _ h ↦ by rcases List.mem_singleton.mp h with rfl; exact ⟨trivial, trivial⟩,
      fun _ h ↦ by rcases List.mem_singleton.mp h with rfl; exact ⟨trivial, trivial⟩⟩
    ⟨fun _ h ↦ by rcases List.mem_singleton.mp h with rfl; exact ⟨trivial, trivial⟩,
      fun _ h ↦ by rcases List.mem_singleton.mp h with rfl; exact ⟨trivial, trivial⟩⟩
    ⟨fun _ h ↦ by rcases List.mem_singleton.mp h with rfl; exact ⟨trivial, trivial⟩,
      fun _ h ↦ by rcases List.mem_singleton.mp h with rfl; exact ⟨trivial, trivial⟩⟩).mp
    isCanonical_reflexiveSubordQuasi

end NonVacuity

end CanonicityAndAlgebraicBridge

end Papers.arxiv_2206_05509.ModalSubord
