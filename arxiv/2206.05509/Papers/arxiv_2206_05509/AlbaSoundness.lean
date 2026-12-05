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


public import Papers.arxiv_2206_05509.AlbaRules

/-!
# Soundness of $\mathsf{ALBA}$ for Quasi-Inequalities

This module establishes the soundness of the algorithm $\mathsf{ALBA}$ (Section 7 of
`arXiv:2206.05509v1`) over birelational frames and Stone spaces with two relations:

- Semantic equivalence of Stage 1 reductions (`ModalSubord.Stage1Step`,
  `ModalSubord.Stage1Reduces`, and consequent splitting `ModalSubord.preprocessSplit`) under both
  arbitrary and admissible valuations.
- Soundness of first approximation (`ModalSubord.initSystem`) and of all non-Ackermann Stage 2
  steps (`ModalSubord.NonAckermannStep`) under both arbitrary and admissible valuations via the
  two-way nominal-valuation extension property preserving $J(\nomi_0)$ and $J(\nomi_1)$.
- The right-handed and left-handed Ackermann lemmas (`ModalSubord.right_ackermann_lemma`,
  `ModalSubord.left_ackermann_lemma`), arbitrary-valuation soundness of Ackermann steps and Stage 2
  traces, full soundness of $\mathsf{ALBA}$ (`ModalSubord.alba_soundness`,
  `ModalSubord.alba_soundness_albaOutputFO`, `ModalSubord.pureAlba_soundness`), and a concrete
  execution witness on $p \prec q \Rightarrow p \le q$ deriving reflexivity of $R$.

## Main declarations

- `ModalSubord.arbitrarilyValidQuasi_iff_of_stage1Step`,
  `ModalSubord.admissiblyValidQuasi_iff_of_stage1Step`,
  `ModalSubord.arbitrarilyValidQuasi_iff_of_stage1Reduces`,
  `ModalSubord.admissiblyValidQuasi_iff_of_stage1Reduces`,
  `ModalSubord.arbitrarilyValidQuasi_iff_preprocessSplit`,
  `ModalSubord.admissiblyValidQuasi_iff_preprocessSplit`.
- `ModalSubord.arbitrarilyValidQuasi_initSystem_iff`,
  `ModalSubord.admissiblyValidQuasi_initSystem_iff`,
  `ModalSubord.exists_nom_of_nonAckermannStep_forward`,
  `ModalSubord.exists_nom_of_nonAckermannStep_backward`,
  `ModalSubord.arbitrarilyValidQuasi_iff_of_nonAckermannStep`,
  `ModalSubord.admissiblyValidQuasi_iff_of_nonAckermannStep`.
- `ModalSubord.right_ackermann_lemma`, `ModalSubord.left_ackermann_lemma`,
  `ModalSubord.arbitrarilyValidQuasi_iff_of_ackermannStep`,
  `ModalSubord.arbitrarilyValidQuasi_iff_of_stage2Step`,
  `ModalSubord.arbitrarilyValidQuasi_iff_of_stage2Trace`,
  `ModalSubord.alba_soundness`, `ModalSubord.alba_soundness_albaOutputFO`,
  `ModalSubord.pureAlba_soundness`, `ModalSubord.reflexiveSubordExecution`,
  `ModalSubord.arbitrarilyValidQuasi_reflexiveSubordQuasi_iff_refl`.

## Source correspondence

- `Modal_Subord_Algebra.tex` (Section 7 ,
  Proposition 33 ,
  Proposition 34 ,
  Proposition 35 , Proposition 36 ,
  Lemma 37 , Theorem 7.1 ,
  lines 1287–1439): `ModalSubord.arbitrarilyValidQuasi_iff_of_stage1Reduces`,
  `ModalSubord.admissiblyValidQuasi_iff_of_stage1Reduces`,
  `ModalSubord.arbitrarilyValidQuasi_initSystem_iff`,
  `ModalSubord.admissiblyValidQuasi_initSystem_iff`,
  `ModalSubord.exists_nom_of_nonAckermannStep_forward`,
  `ModalSubord.exists_nom_of_nonAckermannStep_backward`,
  `ModalSubord.arbitrarilyValidQuasi_iff_of_nonAckermannStep`,
  `ModalSubord.admissiblyValidQuasi_iff_of_nonAckermannStep`,
  `ModalSubord.right_ackermann_lemma`, `ModalSubord.left_ackermann_lemma`,
  `ModalSubord.arbitrarilyValidQuasi_iff_of_ackermannStep`,
  `ModalSubord.alba_soundness`, `ModalSubord.alba_soundness_albaOutputFO`,
  `ModalSubord.pureAlba_soundness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_05509.ModalSubord

open FirstOrder FirstOrder.Language

universe u v w

/-! ## Section 4: Soundness of $\mathsf{ALBA}$ (Section 7) -/

section Soundness

variable {X : Type w} {P : Type u} {N : Type v}

/-! ### Private meta-conjunction and monotonicity helpers -/

private lemma satisfiesMetaConj_replace_one (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (L₁ L₂ : MetaConjIneq P N) {ineq ineq' : Inequality P N}
    (h : SatisfiesIneq R R' V J ineq ↔ SatisfiesIneq R R' V J ineq') :
    SatisfiesMetaConj R R' V J (L₁ ++ ineq :: L₂) ↔
      SatisfiesMetaConj R R' V J (L₁ ++ ineq' :: L₂) := by
  simp only [satisfiesMetaConj_def, List.mem_append, List.mem_cons]
  exact ⟨fun H x hx ↦ by
      rcases hx with h₁ | rfl | h₂
      · exact H x (Or.inl h₁)
      · exact h.mp (H ineq (Or.inr (Or.inl rfl)))
      · exact H x (Or.inr (Or.inr h₂)),
    fun H x hx ↦ by
      rcases hx with h₁ | rfl | h₂
      · exact H x (Or.inl h₁)
      · exact h.mpr (H ineq' (Or.inr (Or.inl rfl)))
      · exact H x (Or.inr (Or.inr h₂))⟩

private lemma satisfiesMetaConj_replace_two (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (L₁ L₂ : MetaConjIneq P N) {ineq ineq₁ ineq₂ : Inequality P N}
    (h : SatisfiesIneq R R' V J ineq ↔
      SatisfiesIneq R R' V J ineq₁ ∧ SatisfiesIneq R R' V J ineq₂) :
    SatisfiesMetaConj R R' V J (L₁ ++ ineq :: L₂) ↔
      SatisfiesMetaConj R R' V J (L₁ ++ ineq₁ :: ineq₂ :: L₂) := by
  simp only [satisfiesMetaConj_def, List.mem_append, List.mem_cons]
  exact ⟨fun H x hx ↦ by
      rcases hx with h₁ | rfl | rfl | h₂
      · exact H x (Or.inl h₁)
      · exact (h.mp (H ineq (Or.inr (Or.inl rfl)))).1
      · exact (h.mp (H ineq (Or.inr (Or.inl rfl)))).2
      · exact H x (Or.inr (Or.inr h₂)),
    fun H x hx ↦ by
      rcases hx with h₁ | rfl | h₂
      · exact H x (Or.inl h₁)
      · exact h.mpr ⟨H ineq₁ (Or.inr (Or.inl rfl)), H ineq₂ (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact H x (Or.inr (Or.inr (Or.inr h₂)))⟩

private lemma satisfiesMetaConj_of_perm (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {S₁ S₂ : MetaConjIneq P N} (hperm : List.Perm S₁ S₂) :
    SatisfiesMetaConj R R' V J S₁ ↔ SatisfiesMetaConj R R' V J S₂ := by
  simp only [satisfiesMetaConj_def]
  exact forall_congr' fun ineq ↦ imp_congr_left hperm.mem_iff

private lemma satisfiesIneq_subst_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (ineq : Inequality P N) (p : P) (η : HybridFormula P N) :
    SatisfiesIneq R R' V J (ineq.subst p η) ↔
      SatisfiesIneq R R' (updateProp V p (η.truthSet R R' V J)) J ineq := by
  cases hrel : ineq.rel <;>
    simp [Inequality.subst_def, hrel, HybridFormula.truthSet_subst]

private lemma satisfiesMetaConj_subst_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (L : MetaConjIneq P N) (p : P) (η : HybridFormula P N) :
    SatisfiesMetaConj R R' V J (L.map fun ineq ↦ ineq.subst p η) ↔
      SatisfiesMetaConj R R' (updateProp V p (η.truthSet R R' V J)) J L := by
  simp only [satisfiesMetaConj_def, List.mem_map]
  refine ⟨fun H ineq hineq ↦ (satisfiesIneq_subst_iff R R' V J ineq p η).mp
      (H (ineq.subst p η) ⟨ineq, hineq, rfl⟩),
    fun H _ hmem ↦ ?_⟩
  rcases hmem with ⟨ineq, hineq, rfl⟩
  exact (satisfiesIneq_subst_iff R R' V J ineq p η).mpr (H ineq hineq)

private lemma satisfiesQuasi_subst_iff (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) (q : QuasiInequality P N) (p : P) (η : HybridFormula P N) :
    SatisfiesQuasi R R' V J (q.subst p η) ↔
      SatisfiesQuasi R R' (updateProp V p (η.truthSet R R' V J)) J q := by
  rw [satisfiesQuasi_def, satisfiesQuasi_def, QuasiInequality.subst_def]
  exact imp_congr (satisfiesMetaConj_subst_iff R R' V J q.antecedents p η)
    (satisfiesMetaConj_subst_iff R R' V J q.consequents p η)

private lemma setRel_image_mono (R : SetRel X X) {A B : Set X} (h : A ⊆ B) :
    R.image A ⊆ R.image B := by
  intro y hy
  rcases SetRel.mem_image.mp hy with ⟨x, hx, hxy⟩
  exact SetRel.mem_image.mpr ⟨x, h hx, hxy⟩

private lemma satisfiesIneq_of_pos_neg_subset (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {p : P} {ineq : Inequality P N}
    (hpos : ineq.lhs.IsPositiveIn p) (hneg : ineq.rhs.IsNegativeIn p)
    {A B : Set X} (hAB : A ⊆ B)
    (hB : SatisfiesIneq R R' (updateProp V p B) J ineq) :
    SatisfiesIneq R R' (updateProp V p A) J ineq := by
  have hlhs := HybridFormula.truthSet_mono_of_isPositiveIn R R' V J hpos hAB
  have hrhs := HybridFormula.truthSet_anti_of_isNegativeIn R R' V J hneg hAB
  cases hrel : ineq.rel with
  | le =>
    simp only [satisfiesIneq_def, hrel] at hB ⊢
    exact hlhs.trans (hB.trans hrhs)
  | subord =>
    simp only [satisfiesIneq_def, hrel] at hB ⊢
    exact (setRel_image_mono R hlhs).trans (hB.trans hrhs)

private lemma satisfiesIneq_of_neg_pos_subset (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {p : P} {ineq : Inequality P N}
    (hneg : ineq.lhs.IsNegativeIn p) (hpos : ineq.rhs.IsPositiveIn p)
    {A B : Set X} (hAB : A ⊆ B)
    (hA : SatisfiesIneq R R' (updateProp V p A) J ineq) :
    SatisfiesIneq R R' (updateProp V p B) J ineq := by
  have hlhs := HybridFormula.truthSet_anti_of_isNegativeIn R R' V J hneg hAB
  have hrhs := HybridFormula.truthSet_mono_of_isPositiveIn R R' V J hpos hAB
  cases hrel : ineq.rel with
  | le =>
    simp only [satisfiesIneq_def, hrel] at hA ⊢
    exact hlhs.trans (hA.trans hrhs)
  | subord =>
    simp only [satisfiesIneq_def, hrel] at hA ⊢
    exact (setRel_image_mono R hlhs).trans (hA.trans hrhs)

private lemma updateProp_eq_self (V : ArbitraryValuation X P) (p : P) :
    updateProp V p (V p) = V := by
  classical ext q w; by_cases h : q = p <;> simp [h]

/-! ### Subsection 4.1: Stage 1 Soundness (Proposition 33 & Consequent Splitting) -/

private lemma satisfiesQuasi_of_subst_bot_isMonotoneEliminable (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {p : P} {q : QuasiInequality P N}
    (hmono : q.IsMonotoneEliminable p) (hbot : SatisfiesQuasi R R' V J (q.subst p .bot)) :
    SatisfiesQuasi R R' V J q := by
  rcases hmono with ⟨hants, hcons⟩
  rw [satisfiesQuasi_subst_iff, HybridFormula.truthSet_bot] at hbot
  intro hVq cons hcons_mem
  have hA : SatisfiesMetaConj R R' (updateProp V p ∅) J q.antecedents := by
    intro ineq hineq
    have hVp : SatisfiesIneq R R' (updateProp V p (V p)) J ineq := by
      simpa only [updateProp_eq_self] using hVq ineq hineq
    exact satisfiesIneq_of_pos_neg_subset R R' V J (hants ineq hineq).1 (hants ineq hineq).2
      (Set.empty_subset (V p)) hVp
  have hC := hbot hA cons hcons_mem
  have hVp_cons := satisfiesIneq_of_neg_pos_subset R R' V J (hcons cons hcons_mem).1
    (hcons cons hcons_mem).2 (Set.empty_subset (V p)) hC
  simpa only [updateProp_eq_self] using hVp_cons

private lemma satisfiesQuasi_of_subst_top_isAntitoneEliminable (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {p : P} {q : QuasiInequality P N}
    (hanti : q.IsAntitoneEliminable p) (htop : SatisfiesQuasi R R' V J (q.subst p .top)) :
    SatisfiesQuasi R R' V J q := by
  rcases hanti with ⟨hants, hcons⟩
  rw [satisfiesQuasi_subst_iff, HybridFormula.truthSet_top] at htop
  intro hVq cons hcons_mem
  have hB : SatisfiesMetaConj R R' (updateProp V p Set.univ) J q.antecedents := by
    intro ineq hineq
    have hVp : SatisfiesIneq R R' (updateProp V p (V p)) J ineq := by
      simpa only [updateProp_eq_self] using hVq ineq hineq
    exact satisfiesIneq_of_neg_pos_subset R R' V J (hants ineq hineq).1 (hants ineq hineq).2
      (Set.subset_univ (V p)) hVp
  have hC := htop hB cons hcons_mem
  have hVp_cons := satisfiesIneq_of_pos_neg_subset R R' V J (hcons cons hcons_mem).1
    (hcons cons hcons_mem).2 (Set.subset_univ (V p)) hC
  simpa only [updateProp_eq_self] using hVp_cons

/-- Arbitrary-valuation soundness of a single Stage 1 preprocessing step. -/
theorem arbitrarilyValidQuasi_iff_of_stage1Step (R R' : SetRel X X) {allowBlack : Bool}
    {q q' : QuasiInequality P N} (h : Stage1Step allowBlack q q') :
    ArbitrarilyValidQuasi R R' q ↔ ArbitrarilyValidQuasi R R' q' := by
  cases h with
  | distribAnt L₁ L₂ cons hd =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_left
      (satisfiesMetaConj_replace_one R R' V J L₁ L₂
        (satisfiesIneq_iff_of_ineqDistribStep hd R R' V J))
  | distribCons ants L₁ L₂ hd =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦
      satisfiesMetaConj_replace_one R R' V J L₁ L₂
        (satisfiesIneq_iff_of_ineqDistribStep hd R R' V J)
  | splitAnt L₁ L₂ cons hs =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_left
      (satisfiesMetaConj_replace_two R R' V J L₁ L₂ (satisfiesIneq_iff_of_splitIneq hs R R' V J))
  | splitCons ants L₁ L₂ hs =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦
      satisfiesMetaConj_replace_two R R' V J L₁ L₂ (satisfiesIneq_iff_of_splitIneq hs R R' V J)
  | monoElim p q₀ hmono =>
    refine ⟨fun hvalid V J ↦ ?_, fun hvalid V J ↦
      satisfiesQuasi_of_subst_bot_isMonotoneEliminable R R' V J hmono (hvalid V J)⟩
    rw [satisfiesQuasi_subst_iff, HybridFormula.truthSet_bot]
    exact hvalid (updateProp V p ∅) J
  | antiElim p q₀ hanti =>
    refine ⟨fun hvalid V J ↦ ?_, fun hvalid V J ↦
      satisfiesQuasi_of_subst_top_isAntitoneEliminable R R' V J hanti (hvalid V J)⟩
    rw [satisfiesQuasi_subst_iff, HybridFormula.truthSet_top]
    exact hvalid (updateProp V p Set.univ) J
  | rewriteSubordAnt L₁ L₂ θ η cons =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_left
      (satisfiesMetaConj_replace_one R R' V J L₁ L₂
        (satisfiesIneq_subord_iff_dotDia R R' V J θ η))
  | rewriteSubordCons ants L₁ L₂ θ η =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦
      satisfiesMetaConj_replace_one R R' V J L₁ L₂ (satisfiesIneq_subord_iff_dotDia R R' V J θ η)

/-- Admissible-valuation soundness of a single Stage 1 preprocessing step on any topological
space with two relations. -/
theorem admissiblyValidQuasi_iff_of_stage1Step [TopologicalSpace X] (R R' : SetRel X X)
    {allowBlack : Bool} {q q' : QuasiInequality P N} (h : Stage1Step allowBlack q q') :
    AdmissiblyValidQuasi R R' q ↔ AdmissiblyValidQuasi R R' q' := by
  cases h with
  | distribAnt L₁ L₂ cons hd =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_left
      (satisfiesMetaConj_replace_one R R' V.toArbitrary J L₁ L₂
        (satisfiesIneq_iff_of_ineqDistribStep hd R R' V.toArbitrary J))
  | distribCons ants L₁ L₂ hd =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦
      satisfiesMetaConj_replace_one R R' V.toArbitrary J L₁ L₂
        (satisfiesIneq_iff_of_ineqDistribStep hd R R' V.toArbitrary J)
  | splitAnt L₁ L₂ cons hs =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_left
      (satisfiesMetaConj_replace_two R R' V.toArbitrary J L₁ L₂
        (satisfiesIneq_iff_of_splitIneq hs R R' V.toArbitrary J))
  | splitCons ants L₁ L₂ hs =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦
      satisfiesMetaConj_replace_two R R' V.toArbitrary J L₁ L₂
        (satisfiesIneq_iff_of_splitIneq hs R R' V.toArbitrary J)
  | monoElim p q₀ hmono =>
    refine ⟨fun hvalid V J ↦ ?_, fun hvalid V J ↦
      satisfiesQuasi_of_subst_bot_isMonotoneEliminable R R' V.toArbitrary J hmono (hvalid V J)⟩
    rw [satisfiesQuasi_subst_iff, HybridFormula.truthSet_bot]
    have hbot : ((⊥ : TopologicalSpace.Clopens X) : Set X) = ∅ := rfl
    rw [← hbot, ← AdmissibleValuation.toArbitrary_updateAdmissible]
    exact hvalid (updateAdmissible V p ⊥) J
  | antiElim p q₀ hanti =>
    refine ⟨fun hvalid V J ↦ ?_, fun hvalid V J ↦
      satisfiesQuasi_of_subst_top_isAntitoneEliminable R R' V.toArbitrary J hanti (hvalid V J)⟩
    rw [satisfiesQuasi_subst_iff, HybridFormula.truthSet_top]
    have htop : ((⊤ : TopologicalSpace.Clopens X) : Set X) = Set.univ := rfl
    rw [← htop, ← AdmissibleValuation.toArbitrary_updateAdmissible]
    exact hvalid (updateAdmissible V p ⊤) J
  | rewriteSubordAnt L₁ L₂ θ η cons =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_left
      (satisfiesMetaConj_replace_one R R' V.toArbitrary J L₁ L₂
        (satisfiesIneq_subord_iff_dotDia R R' V.toArbitrary J θ η))
  | rewriteSubordCons ants L₁ L₂ θ η =>
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦
      satisfiesMetaConj_replace_one R R' V.toArbitrary J L₁ L₂
        (satisfiesIneq_subord_iff_dotDia R R' V.toArbitrary J θ η)

/-- Arbitrary-valuation soundness of Stage 1 reductions. -/
theorem arbitrarilyValidQuasi_iff_of_stage1Reduces (R R' : SetRel X X) {allowBlack : Bool}
    {q q' : QuasiInequality P N} (h : Stage1Reduces allowBlack q q') :
    ArbitrarilyValidQuasi R R' q ↔ ArbitrarilyValidQuasi R R' q' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (arbitrarilyValidQuasi_iff_of_stage1Step R R' hstep)

/-- Admissible-valuation soundness of Stage 1 reductions. -/
theorem admissiblyValidQuasi_iff_of_stage1Reduces [TopologicalSpace X] (R R' : SetRel X X)
    {allowBlack : Bool} {q q' : QuasiInequality P N} (h : Stage1Reduces allowBlack q q') :
    AdmissiblyValidQuasi R R' q ↔ AdmissiblyValidQuasi R R' q' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (admissiblyValidQuasi_iff_of_stage1Step R R' hstep)

/-- Pointwise equivalence of consequent splitting `preprocessSplit` when every consequent uses
$\le$. -/
theorem satisfiesQuasi_iff_preprocessSplit (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {q : QuasiInequality P N} (hcons : System.AllLe q.consequents) :
    SatisfiesQuasi R R' V J q ↔
      ∀ p ∈ preprocessSplit q,
        SatisfiesQuasi R R' V J ⟨q.antecedents, [.leIneq p.1 p.2]⟩ := by
  simp only [satisfiesQuasi_def, satisfiesMetaConj_def, mem_preprocessSplit_iff,
    List.mem_singleton]
  refine ⟨fun h p ⟨ineq, hineq, hp⟩ hants c hc ↦ ?_, fun h hants ineq hineq ↦ ?_⟩
  · subst hc; subst hp
    have hle : ineq = .leIneq ineq.lhs ineq.rhs := by
      ext <;> simp [hcons ineq hineq]
    exact hle ▸ h hants ineq hineq
  · have hle : ineq = .leIneq ineq.lhs ineq.rhs := by
      ext <;> simp [hcons ineq hineq]
    rw [hle]
    exact h (ineq.lhs, ineq.rhs) ⟨ineq, hineq, rfl⟩ hants _ rfl

/-- Arbitrary-valuation equivalence of consequent splitting `preprocessSplit`. -/
theorem arbitrarilyValidQuasi_iff_preprocessSplit (R R' : SetRel X X) {q : QuasiInequality P N}
    (hcons : System.AllLe q.consequents) :
    ArbitrarilyValidQuasi R R' q ↔
      ∀ p ∈ preprocessSplit q,
        ArbitrarilyValidQuasi R R' ⟨q.antecedents, [.leIneq p.1 p.2]⟩ := by
  simp only [arbitrarilyValidQuasi_def]
  exact ⟨fun h p hp V J ↦ (satisfiesQuasi_iff_preprocessSplit R R' V J hcons).mp (h V J) p hp,
    fun h V J ↦ (satisfiesQuasi_iff_preprocessSplit R R' V J hcons).mpr fun p hp ↦ h p hp V J⟩

/-- Admissible-valuation equivalence of consequent splitting `preprocessSplit`. -/
theorem admissiblyValidQuasi_iff_preprocessSplit [TopologicalSpace X] (R R' : SetRel X X)
    {q : QuasiInequality P N} (hcons : System.AllLe q.consequents) :
    AdmissiblyValidQuasi R R' q ↔
      ∀ p ∈ preprocessSplit q,
        AdmissiblyValidQuasi R R' ⟨q.antecedents, [.leIneq p.1 p.2]⟩ := by
  simp only [admissiblyValidQuasi_def]
  exact ⟨fun h p hp V J ↦
      (satisfiesQuasi_iff_preprocessSplit R R' V.toArbitrary J hcons).mp (h V J) p hp,
    fun h V J ↦
      (satisfiesQuasi_iff_preprocessSplit R R' V.toArbitrary J hcons).mpr fun p hp ↦ h p hp V J⟩

/-! ### Subsection 4.2: First-Approximation Soundness (Proposition 34) -/

private lemma forall_satisfiesQuasi_initSystem_iff (R R' : SetRel X X)
    (V : ArbitraryValuation X P) {ants : MetaConjIneq P N} {α β : HybridFormula P N}
    {i₀ i₁ : N} (hi₀ : i₀ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩)
    (hi₁ : i₁ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩) (hne : i₀ ≠ i₁) :
    (∀ J : NominalValuation X N, SatisfiesQuasi R R' V J ⟨ants, [.leIneq α β]⟩) ↔
      (∀ J : NominalValuation X N,
        SatisfiesQuasi R R' V J ⟨initSystem ants i₀ α i₁ β, [goalIneq i₀ i₁]⟩) := by
  simp only [QuasiInequality.mem_nomVars_iff, List.mem_singleton, exists_eq_left,
    Inequality.mem_nomVars_iff, not_or, not_exists, not_and] at hi₀ hi₁
  refine ⟨fun h J hinit _ hc ↦ ?_, fun h J hants _ hc ↦ ?_⟩
  · simp only [List.mem_singleton] at hc
    subst hc
    have hants : SatisfiesMetaConj R R' V J ants := fun ineq hineq ↦
      hinit ineq (mem_initSystem_iff.mpr (Or.inl hineq))
    have hi₀_α : SatisfiesIneq R R' V J (.leIneq (.nom i₀) α) :=
      hinit _ (mem_initSystem_iff.mpr (Or.inr (Or.inl rfl)))
    have hβ_i₁ : SatisfiesIneq R R' V J (.leIneq β (.neg (.nom i₁))) :=
      hinit _ (mem_initSystem_iff.mpr (Or.inr (Or.inr rfl)))
    have hαβ : SatisfiesIneq R R' V J (.leIneq α β) := h J hants _ (List.mem_singleton.mpr rfl)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_neg,
      Set.singleton_subset_iff, Set.subset_compl_singleton_iff] at hi₀_α hβ_i₁ hαβ
    rw [satisfiesIneq_goalIneq_iff]
    intro heq
    exact hβ_i₁ (heq ▸ hαβ hi₀_α)
  · simp only [List.mem_singleton] at hc
    subst hc
    simp only [satisfiesIneq_def]
    intro w hwα
    by_contra hwβ
    let J' : NominalValuation X N := updateNom (updateNom J i₀ w) i₁ w
    have hJ'₀ : J' i₀ = w := by simp [J', updateNom_ne _ hne]
    have hJ'₁ : J' i₁ = w := by simp [J']
    have hinit : SatisfiesMetaConj R R' V J' (initSystem ants i₀ α i₁ β) := by
      intro ineq hineq
      rcases mem_initSystem_iff.mp hineq with hm | rfl | rfl
      · have hni₀ : i₀ ∉ ineq.nomVars := by
          simp [Inequality.mem_nomVars_iff, (hi₀.1 ineq hm).1, (hi₀.1 ineq hm).2]
        have hni₁ : i₁ ∉ ineq.nomVars := by
          simp [Inequality.mem_nomVars_iff, (hi₁.1 ineq hm).1, (hi₁.1 ineq hm).2]
        rw [satisfiesIneq_updateNom_of_notMem_nomVars R R' V _ hni₁,
          satisfiesIneq_updateNom_of_notMem_nomVars R R' V _ hni₀]
        exact hants ineq hm
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, hJ'₀, Set.singleton_subset_iff]
        rwa [HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V _ hi₁.2.1,
          HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V _ hi₀.2.1]
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_neg, HybridFormula.truthSet_nom,
          hJ'₁, Set.subset_compl_singleton_iff]
        rwa [HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V _ hi₁.2.2,
          HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V _ hi₀.2.2]
    have hgoal := h J' hinit _ (List.mem_singleton.mpr rfl)
    rw [satisfiesIneq_goalIneq_iff] at hgoal
    exact hgoal (hJ'₀.trans hJ'₁.symm)

/-- Arbitrary-valuation soundness of the first-approximation rule. -/
theorem arbitrarilyValidQuasi_initSystem_iff (R R' : SetRel X X) {ants : MetaConjIneq P N}
    {α β : HybridFormula P N} {i₀ i₁ : N}
    (hi₀ : i₀ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩)
    (hi₁ : i₁ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩) (hne : i₀ ≠ i₁) :
    ArbitrarilyValidQuasi R R' ⟨ants, [.leIneq α β]⟩ ↔
      ArbitrarilyValidQuasi R R' ⟨initSystem ants i₀ α i₁ β, [goalIneq i₀ i₁]⟩ :=
  forall_congr' fun V ↦ forall_satisfiesQuasi_initSystem_iff R R' V hi₀ hi₁ hne

/-- Admissible-valuation soundness of the first-approximation rule. -/
theorem admissiblyValidQuasi_initSystem_iff [TopologicalSpace X] (R R' : SetRel X X)
    {ants : MetaConjIneq P N} {α β : HybridFormula P N} {i₀ i₁ : N}
    (hi₀ : i₀ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩)
    (hi₁ : i₁ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩) (hne : i₀ ≠ i₁) :
    AdmissiblyValidQuasi R R' ⟨ants, [.leIneq α β]⟩ ↔
      AdmissiblyValidQuasi R R' ⟨initSystem ants i₀ α i₁ β, [goalIneq i₀ i₁]⟩ :=
  forall_congr' fun V ↦ forall_satisfiesQuasi_initSystem_iff R R' V.toArbitrary hi₀ hi₁ hne

/-! ### Subsection 4.3: Non-Ackermann Stage 2 Soundness (Proposition 35) -/

private lemma satisfiesMetaConj_insert_two_of_fresh (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) (L₁ L₂ : System P N)
    {oldIneq new₁ new₂ : Inequality P N} {j i₀ i₁ : N} (u : X)
    (hfresh : IsFreshNom j (L₁ ++ oldIneq :: L₂) i₀ i₁)
    (hS : SatisfiesMetaConj R R' V J (L₁ ++ oldIneq :: L₂))
    (h₁ : SatisfiesIneq R R' V (updateNom J j u) new₁)
    (h₂ : SatisfiesIneq R R' V (updateNom J j u) new₂) :
    (updateNom J j u) i₀ = J i₀ ∧ (updateNom J j u) i₁ = J i₁ ∧
      SatisfiesMetaConj R R' V (updateNom J j u) (L₁ ++ new₁ :: new₂ :: L₂) := by
  rcases hfresh with ⟨hnom, hj₀, hj₁⟩
  refine ⟨updateNom_ne J hj₀.symm u, updateNom_ne J hj₁.symm u, ?_⟩
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hm | rfl | rfl | hm
  · rw [satisfiesIneq_updateNom_of_notMem_nomVars R R' V J (hnom x (by simp [hm])) u]
    exact hS x (by simp [hm])
  · exact h₁
  · exact h₂
  · rw [satisfiesIneq_updateNom_of_notMem_nomVars R R' V J (hnom x (by simp [hm])) u]
    exact hS x (by simp [hm])

private lemma satisfiesMetaConj_uninsert_two (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J' : NominalValuation X N) (L₁ L₂ : System P N) {oldIneq new₁ new₂ : Inequality P N}
    (hS' : SatisfiesMetaConj R R' V J' (L₁ ++ new₁ :: new₂ :: L₂))
    (hold : SatisfiesIneq R R' V J' new₁ → SatisfiesIneq R R' V J' new₂ →
      SatisfiesIneq R R' V J' oldIneq) :
    SatisfiesMetaConj R R' V J' (L₁ ++ oldIneq :: L₂) := by
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hm | rfl | hm
  · exact hS' x (by simp [hm])
  · exact hold (hS' new₁ (by simp)) (hS' new₂ (by simp))
  · exact hS' x (by simp [hm])

private lemma notMem_nomVars_of_le_nom_right {i j : N} {ψ : HybridFormula P N}
    (h : j ∉ (Inequality.leIneq ψ (.neg (.nom i))).nomVars) :
    j ∉ ψ.nomVars ∧ j ≠ i := by
  simp only [Inequality.mem_nomVars_iff, not_or] at h
  have hneg := h.2
  rw [HybridFormula.mem_nomVars_iff] at hneg
  dsimp only at hneg
  rw [HybridFormula.mem_nomVars_iff] at hneg
  exact ⟨h.1, hneg⟩

private lemma notMem_nomVars_of_le_nom_left {i j : N} {ψ : HybridFormula P N}
    (h : j ∉ (Inequality.leIneq (.nom i) ψ).nomVars) :
    j ≠ i ∧ j ∉ ψ.nomVars := by
  simp only [Inequality.mem_nomVars_iff, not_or] at h
  have hnom := h.1
  rw [HybridFormula.mem_nomVars_iff] at hnom
  exact ⟨hnom, h.2⟩

private lemma notMem_nomVars_of_dia {j : N} {θ : HybridFormula P N}
    (h : j ∉ θ.dia.nomVars) : j ∉ θ.nomVars := by
  rwa [HybridFormula.mem_nomVars_iff] at h

private lemma notMem_nomVars_of_box {j : N} {θ : HybridFormula P N}
    (h : j ∉ θ.box.nomVars) : j ∉ θ.nomVars := by
  rwa [HybridFormula.mem_nomVars_iff] at h

private lemma notMem_nomVars_of_dotDia {j : N} {θ : HybridFormula P N}
    (h : j ∉ θ.dotDia.nomVars) : j ∉ θ.nomVars := by
  rwa [HybridFormula.mem_nomVars_iff] at h

private lemma notMem_nomVars_of_dotBox {j : N} {θ : HybridFormula P N}
    (h : j ∉ θ.dotBox.nomVars) : j ∉ θ.nomVars := by
  rwa [HybridFormula.mem_nomVars_iff] at h

private lemma notMem_nomVars_of_blackDia {j : N} {θ : HybridFormula P N}
    (h : j ∉ θ.blackDia.nomVars) : j ∉ θ.nomVars := by
  rwa [HybridFormula.mem_nomVars_iff] at h

private lemma notMem_nomVars_of_blackBox {j : N} {θ : HybridFormula P N}
    (h : j ∉ θ.blackBox.nomVars) : j ∉ θ.nomVars := by
  rwa [HybridFormula.mem_nomVars_iff] at h

private lemma notMem_nomVars_of_blackDotDia {j : N} {θ : HybridFormula P N}
    (h : j ∉ θ.blackDotDia.nomVars) : j ∉ θ.nomVars := by
  rwa [HybridFormula.mem_nomVars_iff] at h

private lemma notMem_nomVars_of_blackDotBox {j : N} {θ : HybridFormula P N}
    (h : j ∉ θ.blackDotBox.nomVars) : j ∉ θ.nomVars := by
  rwa [HybridFormula.mem_nomVars_iff] at h

private lemma notMem_nomVars_of_imp {j : N} {α β : HybridFormula P N}
    (h : j ∉ (α.imp β).nomVars) : j ∉ α.nomVars ∧ j ∉ β.nomVars := by
  rw [HybridFormula.mem_nomVars_iff] at h
  exact not_or.mp h

private lemma approx_forward_aux (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {i₀ i₁ : N} {S S' : System P N} (h : ApproxStep S i₀ i₁ S')
    (hS : SatisfiesMetaConj R R' V J S) :
    ∃ J' : NominalValuation X N,
      J' i₀ = J i₀ ∧ J' i₁ = J i₁ ∧ SatisfiesMetaConj R R' V J' S' := by
  cases h with
  | diaApprox L₁ L₂ i j _ _ θ hfresh =>
    have hold := hS (.leIneq (.nom i) (.dia θ)) (by simp)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dia,
      Set.singleton_subset_iff, SetRel.mem_preimage, HybridFormula.mem_truthSet_iff] at hold
    rcases hold with ⟨u, huθ, hiu⟩
    have hj_old := notMem_nomVars_of_le_nom_left
      (hfresh.1 (.leIneq (.nom i) (.dia θ)) (by simp))
    refine ⟨updateNom J j u,
      satisfiesMetaConj_insert_two_of_fresh R R' V J L₁ L₂ u hfresh hS ?_ ?_⟩
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, updateNom_self,
        HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J
          (notMem_nomVars_of_dia hj_old.2) u,
        Set.singleton_subset_iff, HybridFormula.mem_truthSet_iff]
      exact huθ
    · simp [SetRel.mem_preimage, updateNom_ne J (Ne.symm hj_old.1), hiu]
  | boxApprox L₁ L₂ i j _ _ θ hfresh =>
    have hold := hS (.leIneq (.box θ) (.neg (.nom i))) (by simp)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_box, HybridFormula.truthSet_neg,
      HybridFormula.truthSet_nom, Set.subset_compl_singleton_iff, SetRel.mem_core,
      HybridFormula.mem_truthSet_iff, not_forall] at hold
    rcases hold with ⟨u, hiu, huθ⟩
    have hj_old := notMem_nomVars_of_le_nom_right
      (hfresh.1 (.leIneq (.box θ) (.neg (.nom i))) (by simp))
    refine ⟨updateNom J j u,
      satisfiesMetaConj_insert_two_of_fresh R R' V J L₁ L₂ u hfresh hS ?_ ?_⟩
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_neg, HybridFormula.truthSet_nom,
        updateNom_self, HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J
          (notMem_nomVars_of_box hj_old.1) u,
        Set.subset_compl_singleton_iff, HybridFormula.mem_truthSet_iff]
      exact huθ
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_box, HybridFormula.truthSet_neg,
        HybridFormula.truthSet_nom, updateNom_self, updateNom_ne J (Ne.symm hj_old.2),
        Set.subset_compl_singleton_iff, SetRel.mem_core, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      intro hall
      exact hall hiu rfl
  | dotDiaApprox L₁ L₂ i j _ _ θ hfresh =>
    have hold := hS (.leIneq (.nom i) (.dotDia θ)) (by simp)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dotDia,
      Set.singleton_subset_iff, SetRel.mem_image, HybridFormula.mem_truthSet_iff] at hold
    rcases hold with ⟨u, huθ, hui⟩
    have hj_old := notMem_nomVars_of_le_nom_left
      (hfresh.1 (.leIneq (.nom i) (.dotDia θ)) (by simp))
    refine ⟨updateNom J j u,
      satisfiesMetaConj_insert_two_of_fresh R R' V J L₁ L₂ u hfresh hS ?_ ?_⟩
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, updateNom_self,
        HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J
          (notMem_nomVars_of_dotDia hj_old.2) u,
        Set.singleton_subset_iff, HybridFormula.mem_truthSet_iff]
      exact huθ
    · simp [SetRel.mem_image, updateNom_ne J (Ne.symm hj_old.1), hui]
  | dotBoxApprox L₁ L₂ i j _ _ θ hfresh =>
    have hold := hS (.leIneq (.dotBox θ) (.neg (.nom i))) (by simp)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_dotBox, HybridFormula.truthSet_neg,
      HybridFormula.truthSet_nom, Set.subset_compl_singleton_iff, SetRel.mem_core,
      SetRel.mem_inv, HybridFormula.mem_truthSet_iff, not_forall] at hold
    rcases hold with ⟨u, hui, huθ⟩
    have hj_old := notMem_nomVars_of_le_nom_right
      (hfresh.1 (.leIneq (.dotBox θ) (.neg (.nom i))) (by simp))
    refine ⟨updateNom J j u,
      satisfiesMetaConj_insert_two_of_fresh R R' V J L₁ L₂ u hfresh hS ?_ ?_⟩
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_neg, HybridFormula.truthSet_nom,
        updateNom_self, HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J
          (notMem_nomVars_of_dotBox hj_old.1) u,
        Set.subset_compl_singleton_iff, HybridFormula.mem_truthSet_iff]
      exact huθ
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_dotBox, HybridFormula.truthSet_neg,
        HybridFormula.truthSet_nom, updateNom_self, updateNom_ne J (Ne.symm hj_old.2),
        Set.subset_compl_singleton_iff, SetRel.mem_core, SetRel.mem_inv, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      intro hall
      exact hall hui rfl
  | impApprox L₁ L₂ i j k _ _ α β hfj hfk hjk =>
    have hold := hS (.leIneq (.imp α β) (.neg (.nom i))) (by simp)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_imp, HybridFormula.truthSet_neg,
      HybridFormula.truthSet_nom, Set.subset_compl_singleton_iff, Set.mem_union,
      Set.mem_compl_iff, not_or, not_not] at hold
    rcases hold with ⟨hiα, hiβ⟩
    have hj_old := notMem_nomVars_of_le_nom_right
      (hfj.1 (.leIneq (.imp α β) (.neg (.nom i))) (by simp))
    have hk_old := notMem_nomVars_of_le_nom_right
      (hfk.1 (.leIneq (.imp α β) (.neg (.nom i))) (by simp))
    have hjαβ := notMem_nomVars_of_imp hj_old.1
    have hkαβ := notMem_nomVars_of_imp hk_old.1
    let J' := updateNom (updateNom J j (J i)) k (J i)
    have hJ'j : J' j = J i := by simp [J', updateNom_ne _ hjk]
    have hJ'k : J' k = J i := by simp [J']
    have hJ'i : J' i = J i := by
      simp [J', updateNom_ne _ (Ne.symm hk_old.2), updateNom_ne _ (Ne.symm hj_old.2)]
    refine ⟨J', ?_, ?_, ?_⟩
    · simp [J', updateNom_ne _ hfk.2.1.symm, updateNom_ne _ hfj.2.1.symm]
    · simp [J', updateNom_ne _ hfk.2.2.symm, updateNom_ne _ hfj.2.2.symm]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hm | rfl | rfl | rfl | hm
      · rw [satisfiesIneq_updateNom_of_notMem_nomVars R R' V _ (hfk.1 x (by simp [hm])),
          satisfiesIneq_updateNom_of_notMem_nomVars R R' V _ (hfj.1 x (by simp [hm]))]
        exact hS x (by simp [hm])
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, hJ'j, Set.singleton_subset_iff]
        rwa [HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V _ hkαβ.1,
          HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V _ hjαβ.1]
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_neg, HybridFormula.truthSet_nom,
          hJ'k, Set.subset_compl_singleton_iff]
        rwa [HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V _ hkαβ.2,
          HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V _ hjαβ.2]
      · simp [hJ'j, hJ'k, hJ'i]
      · rw [satisfiesIneq_updateNom_of_notMem_nomVars R R' V _ (hfk.1 x (by simp [hm])),
          satisfiesIneq_updateNom_of_notMem_nomVars R R' V _ (hfj.1 x (by simp [hm]))]
        exact hS x (by simp [hm])

private lemma blackApprox_forward_aux (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {i₀ i₁ : N} {S S' : System P N} (h : BlackApproxStep S i₀ i₁ S')
    (hS : SatisfiesMetaConj R R' V J S) :
    ∃ J' : NominalValuation X N,
      J' i₀ = J i₀ ∧ J' i₁ = J i₁ ∧ SatisfiesMetaConj R R' V J' S' := by
  cases h with
  | blackDiaApprox L₁ L₂ i j _ _ θ hfresh =>
    have hold := hS (.leIneq (.nom i) (.blackDia θ)) (by simp)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_blackDia,
      Set.singleton_subset_iff, SetRel.mem_image, HybridFormula.mem_truthSet_iff] at hold
    rcases hold with ⟨u, huθ, hui⟩
    have hj_old := notMem_nomVars_of_le_nom_left
      (hfresh.1 (.leIneq (.nom i) (.blackDia θ)) (by simp))
    refine ⟨updateNom J j u,
      satisfiesMetaConj_insert_two_of_fresh R R' V J L₁ L₂ u hfresh hS ?_ ?_⟩
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, updateNom_self,
        HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J
          (notMem_nomVars_of_blackDia hj_old.2) u,
        Set.singleton_subset_iff, HybridFormula.mem_truthSet_iff]
      exact huθ
    · simp [SetRel.mem_image, updateNom_ne J (Ne.symm hj_old.1), hui]
  | blackBoxApprox L₁ L₂ i j _ _ θ hfresh =>
    have hold := hS (.leIneq (.blackBox θ) (.neg (.nom i))) (by simp)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_blackBox, HybridFormula.truthSet_neg,
      HybridFormula.truthSet_nom, Set.subset_compl_singleton_iff, SetRel.mem_core,
      SetRel.mem_inv, HybridFormula.mem_truthSet_iff, not_forall] at hold
    rcases hold with ⟨u, hui, huθ⟩
    have hj_old := notMem_nomVars_of_le_nom_right
      (hfresh.1 (.leIneq (.blackBox θ) (.neg (.nom i))) (by simp))
    refine ⟨updateNom J j u,
      satisfiesMetaConj_insert_two_of_fresh R R' V J L₁ L₂ u hfresh hS ?_ ?_⟩
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_neg, HybridFormula.truthSet_nom,
        updateNom_self, HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J
          (notMem_nomVars_of_blackBox hj_old.1) u,
        Set.subset_compl_singleton_iff, HybridFormula.mem_truthSet_iff]
      exact huθ
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_blackBox, HybridFormula.truthSet_neg,
        HybridFormula.truthSet_nom, updateNom_self, updateNom_ne J (Ne.symm hj_old.2),
        Set.subset_compl_singleton_iff, SetRel.mem_core, SetRel.mem_inv, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      intro hall
      exact hall hui rfl
  | blackDotDiaApprox L₁ L₂ i j _ _ θ hfresh =>
    have hold := hS (.leIneq (.nom i) (.blackDotDia θ)) (by simp)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom,
      HybridFormula.truthSet_blackDotDia, Set.singleton_subset_iff, SetRel.mem_preimage,
      HybridFormula.mem_truthSet_iff] at hold
    rcases hold with ⟨u, huθ, hiu⟩
    have hj_old := notMem_nomVars_of_le_nom_left
      (hfresh.1 (.leIneq (.nom i) (.blackDotDia θ)) (by simp))
    refine ⟨updateNom J j u,
      satisfiesMetaConj_insert_two_of_fresh R R' V J L₁ L₂ u hfresh hS ?_ ?_⟩
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, updateNom_self,
        HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J
          (notMem_nomVars_of_blackDotDia hj_old.2) u,
        Set.singleton_subset_iff, HybridFormula.mem_truthSet_iff]
      exact huθ
    · simp [SetRel.mem_preimage, updateNom_ne J (Ne.symm hj_old.1), hiu]
  | blackDotBoxApprox L₁ L₂ i j _ _ θ hfresh =>
    have hold := hS (.leIneq (.blackDotBox θ) (.neg (.nom i))) (by simp)
    simp only [satisfiesIneq_def, HybridFormula.truthSet_blackDotBox, HybridFormula.truthSet_neg,
      HybridFormula.truthSet_nom, Set.subset_compl_singleton_iff, SetRel.mem_core,
      HybridFormula.mem_truthSet_iff, not_forall] at hold
    rcases hold with ⟨u, hiu, huθ⟩
    have hj_old := notMem_nomVars_of_le_nom_right
      (hfresh.1 (.leIneq (.blackDotBox θ) (.neg (.nom i))) (by simp))
    refine ⟨updateNom J j u,
      satisfiesMetaConj_insert_two_of_fresh R R' V J L₁ L₂ u hfresh hS ?_ ?_⟩
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_neg, HybridFormula.truthSet_nom,
        updateNom_self, HybridFormula.truthSet_updateNom_of_notMem_nomVars R R' V J
          (notMem_nomVars_of_blackDotBox hj_old.1) u,
        Set.subset_compl_singleton_iff, HybridFormula.mem_truthSet_iff]
      exact huθ
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_blackDotBox,
        HybridFormula.truthSet_neg, HybridFormula.truthSet_nom, updateNom_self,
        updateNom_ne J (Ne.symm hj_old.2), Set.subset_compl_singleton_iff, SetRel.mem_core,
        Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hall
      exact hall hiu rfl

private lemma approx_backward_aux (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J' : NominalValuation X N) {i₀ i₁ : N} {S S' : System P N} (h : ApproxStep S i₀ i₁ S')
    (hS' : SatisfiesMetaConj R R' V J' S') :
    SatisfiesMetaConj R R' V J' S := by
  cases h with
  | diaApprox L₁ L₂ i j _ _ θ _ =>
    refine satisfiesMetaConj_uninsert_two R R' V J' L₁ L₂ hS' fun h₁ h₂ ↦ ?_
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dia,
      Set.singleton_subset_iff, SetRel.mem_preimage, Set.mem_singleton_iff] at h₁ h₂ ⊢
    rcases h₂ with ⟨u, rfl, hiu⟩
    exact ⟨J' j, h₁, hiu⟩
  | boxApprox L₁ L₂ i j _ _ θ _ =>
    refine satisfiesMetaConj_uninsert_two R R' V J' L₁ L₂ hS' fun h₁ h₂ ↦ ?_
    simp only [satisfiesIneq_def, HybridFormula.truthSet_box, HybridFormula.truthSet_neg,
      HybridFormula.truthSet_nom, Set.subset_compl_singleton_iff, SetRel.mem_core,
      Set.mem_compl_iff, Set.mem_singleton_iff] at h₁ h₂ ⊢
    exact fun hall ↦ h₂ fun u hiu heq ↦ h₁ (heq ▸ hall hiu)
  | dotDiaApprox L₁ L₂ i j _ _ θ _ =>
    refine satisfiesMetaConj_uninsert_two R R' V J' L₁ L₂ hS' fun h₁ h₂ ↦ ?_
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dotDia,
      Set.singleton_subset_iff, SetRel.mem_image, Set.mem_singleton_iff] at h₁ h₂ ⊢
    rcases h₂ with ⟨u, rfl, hui⟩
    exact ⟨J' j, h₁, hui⟩
  | dotBoxApprox L₁ L₂ i j _ _ θ _ =>
    refine satisfiesMetaConj_uninsert_two R R' V J' L₁ L₂ hS' fun h₁ h₂ ↦ ?_
    simp only [satisfiesIneq_def, HybridFormula.truthSet_dotBox, HybridFormula.truthSet_neg,
      HybridFormula.truthSet_nom, Set.subset_compl_singleton_iff, SetRel.mem_core,
      SetRel.mem_inv, Set.mem_compl_iff, Set.mem_singleton_iff] at h₁ h₂ ⊢
    exact fun hall ↦ h₂ fun u hui heq ↦ h₁ (heq ▸ hall hui)
  | impApprox L₁ L₂ i j k _ _ α β _ _ _ =>
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hm | rfl | hm
    · exact hS' x (by simp [hm])
    · have h₁ := hS' (.leIneq (.nom j) α) (by simp)
      have h₂ := hS' (.leIneq β (.neg (.nom k))) (by simp)
      have h₃ := hS' (.leIneq (.imp (.nom j) (.neg (.nom k))) (.neg (.nom i))) (by simp)
      simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_neg,
        HybridFormula.truthSet_imp, Set.singleton_subset_iff, Set.subset_compl_singleton_iff,
        Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, not_or, not_not] at h₁ h₂ h₃ ⊢
      exact ⟨h₃.1 ▸ h₁, h₃.2 ▸ h₂⟩
    · exact hS' x (by simp [hm])

private lemma blackApprox_backward_aux (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J' : NominalValuation X N) {i₀ i₁ : N} {S S' : System P N}
    (h : BlackApproxStep S i₀ i₁ S') (hS' : SatisfiesMetaConj R R' V J' S') :
    SatisfiesMetaConj R R' V J' S := by
  cases h with
  | blackDiaApprox L₁ L₂ i j _ _ θ _ =>
    refine satisfiesMetaConj_uninsert_two R R' V J' L₁ L₂ hS' fun h₁ h₂ ↦ ?_
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_blackDia,
      Set.singleton_subset_iff, SetRel.mem_image, Set.mem_singleton_iff] at h₁ h₂ ⊢
    rcases h₂ with ⟨u, rfl, hui⟩
    exact ⟨J' j, h₁, hui⟩
  | blackBoxApprox L₁ L₂ i j _ _ θ _ =>
    refine satisfiesMetaConj_uninsert_two R R' V J' L₁ L₂ hS' fun h₁ h₂ ↦ ?_
    simp only [satisfiesIneq_def, HybridFormula.truthSet_blackBox, HybridFormula.truthSet_neg,
      HybridFormula.truthSet_nom, Set.subset_compl_singleton_iff, SetRel.mem_core,
      SetRel.mem_inv, Set.mem_compl_iff, Set.mem_singleton_iff] at h₁ h₂ ⊢
    exact fun hall ↦ h₂ fun u hui heq ↦ h₁ (heq ▸ hall hui)
  | blackDotDiaApprox L₁ L₂ i j _ _ θ _ =>
    refine satisfiesMetaConj_uninsert_two R R' V J' L₁ L₂ hS' fun h₁ h₂ ↦ ?_
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom,
      HybridFormula.truthSet_blackDotDia, Set.singleton_subset_iff, SetRel.mem_preimage,
      Set.mem_singleton_iff] at h₁ h₂ ⊢
    rcases h₂ with ⟨u, rfl, hiu⟩
    exact ⟨J' j, h₁, hiu⟩
  | blackDotBoxApprox L₁ L₂ i j _ _ θ _ =>
    refine satisfiesMetaConj_uninsert_two R R' V J' L₁ L₂ hS' fun h₁ h₂ ↦ ?_
    simp only [satisfiesIneq_def, HybridFormula.truthSet_blackDotBox,
      HybridFormula.truthSet_neg, HybridFormula.truthSet_nom, Set.subset_compl_singleton_iff,
      SetRel.mem_core, Set.mem_compl_iff, Set.mem_singleton_iff] at h₁ h₂ ⊢
    exact fun hall ↦ h₂ fun u hiu heq ↦ h₁ (heq ▸ hall hiu)

/-- Forward valuation-extension property (line 1407) for any non-Ackermann Stage 2 step,
holding at fixed propositional valuation $V$ (hence both arbitrary and admissible): if
$(V, J) \Vdash S$, there exists $J'$ agreeing with $J$ on $\nomi_0, \nomi_1$ such that
$(V, J') \Vdash S'$. -/
theorem exists_nom_of_nonAckermannStep_forward (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {allowBlack : Bool} {i₀ i₁ : N}
    {S S' : System P N} (h : NonAckermannStep allowBlack i₀ i₁ S S')
    (hS : SatisfiesMetaConj R R' V J S) :
    ∃ J' : NominalValuation X N,
      J' i₀ = J i₀ ∧ J' i₁ = J i₁ ∧ SatisfiesMetaConj R R' V J' S' := by
  cases h with
  | split L₁ L₂ _ hs =>
    exact ⟨J, rfl, rfl,
      (satisfiesMetaConj_replace_two R R' V J L₁ L₂
        (satisfiesIneq_iff_of_splitIneq hs R R' V J)).mp hS⟩
  | residuation L₁ L₂ hr =>
    exact ⟨J, rfl, rfl,
      (satisfiesMetaConj_replace_one R R' V J L₁ L₂
        (satisfiesIneq_iff_of_residuationRule hr R R' V J)).mp hS⟩
  | blackResiduation _ L₁ L₂ hr =>
    exact ⟨J, rfl, rfl,
      (satisfiesMetaConj_replace_one R R' V J L₁ L₂
        (satisfiesIneq_iff_of_blackResiduationRule hr R R' V J)).mp hS⟩
  | approx ha => exact approx_forward_aux R R' V J ha hS
  | blackApprox _ ha => exact blackApprox_forward_aux R R' V J ha hS

/-- Backward valuation-extension property (line 1408) for any non-Ackermann Stage 2 step,
holding at fixed propositional valuation $V$: if $(V, J') \Vdash S'$, there exists $J$ agreeing
with $J'$ on $\nomi_0, \nomi_1$ such that $(V, J) \Vdash S$. -/
theorem exists_nom_of_nonAckermannStep_backward (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J' : NominalValuation X N) {allowBlack : Bool} {i₀ i₁ : N}
    {S S' : System P N} (h : NonAckermannStep allowBlack i₀ i₁ S S')
    (hS' : SatisfiesMetaConj R R' V J' S') :
    ∃ J : NominalValuation X N,
      J i₀ = J' i₀ ∧ J i₁ = J' i₁ ∧ SatisfiesMetaConj R R' V J S := by
  cases h with
  | split L₁ L₂ _ hs =>
    exact ⟨J', rfl, rfl,
      (satisfiesMetaConj_replace_two R R' V J' L₁ L₂
        (satisfiesIneq_iff_of_splitIneq hs R R' V J')).mpr hS'⟩
  | residuation L₁ L₂ hr =>
    exact ⟨J', rfl, rfl,
      (satisfiesMetaConj_replace_one R R' V J' L₁ L₂
        (satisfiesIneq_iff_of_residuationRule hr R R' V J')).mpr hS'⟩
  | blackResiduation _ L₁ L₂ hr =>
    exact ⟨J', rfl, rfl,
      (satisfiesMetaConj_replace_one R R' V J' L₁ L₂
        (satisfiesIneq_iff_of_blackResiduationRule hr R R' V J')).mpr hS'⟩
  | approx ha => exact ⟨J', rfl, rfl, approx_backward_aux R R' V J' ha hS'⟩
  | blackApprox _ ha => exact ⟨J', rfl, rfl, blackApprox_backward_aux R R' V J' ha hS'⟩

private lemma forall_satisfiesQuasi_of_nonAckermannStep (R R' : SetRel X X)
    (V : ArbitraryValuation X P) {allowBlack : Bool} {i₀ i₁ : N} {S S' : System P N}
    (h : NonAckermannStep allowBlack i₀ i₁ S S') :
    (∀ J : NominalValuation X N, SatisfiesQuasi R R' V J ⟨S, [goalIneq i₀ i₁]⟩) ↔
      (∀ J : NominalValuation X N, SatisfiesQuasi R R' V J ⟨S', [goalIneq i₀ i₁]⟩) := by
  refine ⟨fun hvalid J' hS' _ hc ↦ ?_, fun hvalid J hS _ hc ↦ ?_⟩
  · simp only [List.mem_singleton] at hc
    subst hc
    rcases exists_nom_of_nonAckermannStep_backward R R' V J' h hS' with ⟨J, hj₀, hj₁, hSJ⟩
    have hgoal := hvalid J hSJ _ (List.mem_singleton.mpr rfl)
    rw [satisfiesIneq_goalIneq_iff] at hgoal ⊢
    rwa [← hj₀, ← hj₁]
  · simp only [List.mem_singleton] at hc
    subst hc
    rcases exists_nom_of_nonAckermannStep_forward R R' V J h hS with ⟨J', hj₀, hj₁, hS'J'⟩
    have hgoal := hvalid J' hS'J' _ (List.mem_singleton.mpr rfl)
    rw [satisfiesIneq_goalIneq_iff] at hgoal ⊢
    rwa [hj₀, hj₁] at hgoal

/-- Arbitrary-valuation soundness of all non-Ackermann Stage 2 rules.
-/
theorem arbitrarilyValidQuasi_iff_of_nonAckermannStep (R R' : SetRel X X) {allowBlack : Bool}
    {i₀ i₁ : N} {S S' : System P N} (h : NonAckermannStep allowBlack i₀ i₁ S S') :
    ArbitrarilyValidQuasi R R' ⟨S, [goalIneq i₀ i₁]⟩ ↔
      ArbitrarilyValidQuasi R R' ⟨S', [goalIneq i₀ i₁]⟩ :=
  forall_congr' fun V ↦ forall_satisfiesQuasi_of_nonAckermannStep R R' V h

/-- Admissible-valuation soundness of all non-Ackermann Stage 2 rules.
-/
theorem admissiblyValidQuasi_iff_of_nonAckermannStep [TopologicalSpace X] (R R' : SetRel X X)
    {allowBlack : Bool} {i₀ i₁ : N} {S S' : System P N}
    (h : NonAckermannStep allowBlack i₀ i₁ S S') :
    AdmissiblyValidQuasi R R' ⟨S, [goalIneq i₀ i₁]⟩ ↔
      AdmissiblyValidQuasi R R' ⟨S', [goalIneq i₀ i₁]⟩ :=
  forall_congr' fun V ↦ forall_satisfiesQuasi_of_nonAckermannStep R R' V.toArbitrary h

/-! ### Subsection 4.4: Ackermann Lemmas and Stage 2 Soundness (Lemma 37 & Proposition 36) -/

/-- Right-handed Ackermann lemma: when $p \notin
\mathsf{Prop}(\theta)$ and every $\eta_i \le \iota_i \in \mathrm{rest}$ has $\eta_i$ positive in
$p$ and $\iota_i$ negative in $p$, satisfaction of $\overline{\eta(\theta / p) \le
\iota(\theta / p)}$ under $(V, J)$ is equivalent to existence of $a_0 \subseteq X$ with
$\llbracket \theta \rrbracket^{V_{a_0}^p, J} \subseteq a_0$ and $(V_{a_0}^p, J) \Vdash
\mathrm{rest}$. -/
theorem right_ackermann_lemma (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {p : P} {θ : HybridFormula P N} (hp : p ∉ θ.propVars)
    {rest : System P N}
    (hrest : ∀ ineq ∈ rest, ineq.rel = .le ∧ ineq.lhs.IsPositiveIn p ∧ ineq.rhs.IsNegativeIn p) :
    SatisfiesMetaConj R R' V J (rest.map fun ineq ↦ ineq.subst p θ) ↔
      ∃ a₀ : Set X,
        θ.truthSet R R' (updateProp V p a₀) J ⊆ a₀ ∧
          SatisfiesMetaConj R R' (updateProp V p a₀) J rest := by
  refine ⟨fun hsub ↦ ?_, fun ⟨a₀, hθa₀, ha₀⟩ ↦ ?_⟩
  · refine ⟨θ.truthSet R R' V J, ?_, ?_⟩
    · rw [HybridFormula.truthSet_updateProp_of_notMem_propVars R R' V J hp]
    · exact (satisfiesMetaConj_subst_iff R R' V J rest p θ).mp hsub
  · rw [satisfiesMetaConj_subst_iff]
    have hθ : θ.truthSet R R' V J ⊆ a₀ := by
      rwa [HybridFormula.truthSet_updateProp_of_notMem_propVars R R' V J hp a₀] at hθa₀
    intro ineq hineq
    exact satisfiesIneq_of_pos_neg_subset R R' V J (hrest ineq hineq).2.1 (hrest ineq hineq).2.2
      hθ (ha₀ ineq hineq)

/-- Left-handed Ackermann lemma: when $p \notin \mathsf{Prop}(\theta)$ and every
$\eta_i \le \iota_i \in \mathrm{rest}$ has $\eta_i$ negative in $p$ and $\iota_i$ positive in $p$,
satisfaction of $\overline{\eta(\theta / p) \le \iota(\theta / p)}$ under $(V, J)$ is equivalent
to existence of $a_0 \subseteq X$ with
$a_0 \subseteq \llbracket \theta \rrbracket^{V_{a_0}^p, J}$ and $(V_{a_0}^p, J) \Vdash
\mathrm{rest}$. -/
theorem left_ackermann_lemma (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {p : P} {θ : HybridFormula P N} (hp : p ∉ θ.propVars)
    {rest : System P N}
    (hrest : ∀ ineq ∈ rest, ineq.rel = .le ∧ ineq.lhs.IsNegativeIn p ∧ ineq.rhs.IsPositiveIn p) :
    SatisfiesMetaConj R R' V J (rest.map fun ineq ↦ ineq.subst p θ) ↔
      ∃ a₀ : Set X,
        a₀ ⊆ θ.truthSet R R' (updateProp V p a₀) J ∧
          SatisfiesMetaConj R R' (updateProp V p a₀) J rest := by
  refine ⟨fun hsub ↦ ?_, fun ⟨a₀, ha₀θ, ha₀⟩ ↦ ?_⟩
  · refine ⟨θ.truthSet R R' V J, ?_, ?_⟩
    · rw [HybridFormula.truthSet_updateProp_of_notMem_propVars R R' V J hp]
    · exact (satisfiesMetaConj_subst_iff R R' V J rest p θ).mp hsub
  · rw [satisfiesMetaConj_subst_iff]
    have hθ : a₀ ⊆ θ.truthSet R R' V J := by
      rwa [HybridFormula.truthSet_updateProp_of_notMem_propVars R R' V J hp a₀] at ha₀θ
    intro ineq hineq
    exact satisfiesIneq_of_neg_pos_subset R R' V J (hrest ineq hineq).2.1 (hrest ineq hineq).2.2
      hθ (ha₀ ineq hineq)

/-- Two-way arbitrary-valuation equivalence for `RightAckermannStep` at any fixed nominal
valuation $J$ (lines 1406–1409). -/
theorem exists_valuation_iff_of_rightAckermannStep (R R' : SetRel X X)
    (V : ArbitraryValuation X P) (J : NominalValuation X N) {p : P}
    {θs : List (HybridFormula P N)} {rest S S' : System P N}
    (h : RightAckermannStep p θs rest S S') :
    SatisfiesMetaConj R R' V J S' ↔
      ∃ a₀ : Set X, SatisfiesMetaConj R R' (updateProp V p a₀) J S := by
  rcases h with ⟨hperm, hθs, hrest, rfl⟩
  have hp : p ∉ (HybridFormula.disjList θs).propVars :=
    HybridFormula.notMem_propVars_disjList hθs
  rw [right_ackermann_lemma R R' V J hp hrest]
  refine exists_congr fun a₀ ↦ ?_
  rw [satisfiesMetaConj_of_perm R R' (updateProp V p a₀) J hperm]
  simp only [satisfiesMetaConj_def, List.mem_append, List.mem_map]
  refine ⟨fun ⟨hdisj, hr⟩ ineq hineq ↦ ?_, fun H ↦ ⟨?_, fun ineq hineq ↦ H ineq (Or.inr hineq)⟩⟩
  · rcases hineq with ⟨θ, hθ, rfl⟩ | hmem
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_var, updateProp_self]
      rw [HybridFormula.truthSet_disjList] at hdisj
      exact fun w hw ↦ hdisj (Set.mem_iUnion₂.mpr ⟨θ, hθ, hw⟩)
    · exact hr ineq hmem
  · rw [HybridFormula.truthSet_disjList, Set.iUnion₂_subset_iff]
    intro θ hθ
    have hθp := H (.leIneq θ (.var p)) (Or.inl ⟨θ, hθ, rfl⟩)
    simpa only [satisfiesIneq_def, HybridFormula.truthSet_var, updateProp_self] using hθp

/-- Two-way arbitrary-valuation equivalence for `LeftAckermannStep` at any fixed nominal
valuation $J$ (lines 1406–1409). -/
theorem exists_valuation_iff_of_leftAckermannStep (R R' : SetRel X X) (V : ArbitraryValuation X P)
    (J : NominalValuation X N) {p : P} {θs : List (HybridFormula P N)} {rest S S' : System P N}
    (h : LeftAckermannStep p θs rest S S') :
    SatisfiesMetaConj R R' V J S' ↔
      ∃ a₀ : Set X, SatisfiesMetaConj R R' (updateProp V p a₀) J S := by
  rcases h with ⟨hperm, hθs, hrest, rfl⟩
  have hp : p ∉ (HybridFormula.conjList θs).propVars :=
    HybridFormula.notMem_propVars_conjList hθs
  rw [left_ackermann_lemma R R' V J hp hrest]
  refine exists_congr fun a₀ ↦ ?_
  rw [satisfiesMetaConj_of_perm R R' (updateProp V p a₀) J hperm]
  simp only [satisfiesMetaConj_def, List.mem_append, List.mem_map]
  refine ⟨fun ⟨hconj, hr⟩ ineq hineq ↦ ?_, fun H ↦ ⟨?_, fun ineq hineq ↦ H ineq (Or.inr hineq)⟩⟩
  · rcases hineq with ⟨θ, hθ, rfl⟩ | hmem
    · simp only [satisfiesIneq_def, HybridFormula.truthSet_var, updateProp_self]
      rw [HybridFormula.truthSet_conjList] at hconj
      exact fun w hw ↦ Set.mem_iInter₂.mp (hconj hw) θ hθ
    · exact hr ineq hmem
  · rw [HybridFormula.truthSet_conjList, Set.subset_iInter₂_iff]
    intro θ hθ
    have hpθ := H (.leIneq (.var p) θ) (Or.inl ⟨θ, hθ, rfl⟩)
    simpa only [satisfiesIneq_def, HybridFormula.truthSet_var, updateProp_self] using hpθ

/-- Arbitrary-valuation soundness of right-handed and left-handed Ackermann steps. -/
theorem arbitrarilyValidQuasi_iff_of_ackermannStep (R R' : SetRel X X) (i₀ i₁ : N)
    {S S' : System P N} (h : AckermannStep S S') :
    ArbitrarilyValidQuasi R R' ⟨S, [goalIneq i₀ i₁]⟩ ↔
      ArbitrarilyValidQuasi R R' ⟨S', [goalIneq i₀ i₁]⟩ := by
  cases h with
  | right p θs rest _ _ hr =>
    refine ⟨fun hvalid V J hS' _ hc ↦ ?_, fun hvalid V J hS _ hc ↦ ?_⟩
    · simp only [List.mem_singleton] at hc
      subst hc
      rcases (exists_valuation_iff_of_rightAckermannStep R R' V J hr).mp hS' with ⟨a₀, ha₀⟩
      have hgoal := hvalid (updateProp V p a₀) J ha₀ _ (List.mem_singleton.mpr rfl)
      simpa only [satisfiesIneq_goalIneq_iff] using hgoal
    · simp only [List.mem_singleton] at hc
      subst hc
      have hS' : SatisfiesMetaConj R R' V J S' :=
        (exists_valuation_iff_of_rightAckermannStep R R' V J hr).mpr
          ⟨V p, by simpa only [updateProp_eq_self] using hS⟩
      exact hvalid V J hS' _ (List.mem_singleton.mpr rfl)
  | left p θs rest _ _ hl =>
    refine ⟨fun hvalid V J hS' _ hc ↦ ?_, fun hvalid V J hS _ hc ↦ ?_⟩
    · simp only [List.mem_singleton] at hc
      subst hc
      rcases (exists_valuation_iff_of_leftAckermannStep R R' V J hl).mp hS' with ⟨a₀, ha₀⟩
      have hgoal := hvalid (updateProp V p a₀) J ha₀ _ (List.mem_singleton.mpr rfl)
      simpa only [satisfiesIneq_goalIneq_iff] using hgoal
    · simp only [List.mem_singleton] at hc
      subst hc
      have hS' : SatisfiesMetaConj R R' V J S' :=
        (exists_valuation_iff_of_leftAckermannStep R R' V J hl).mpr
          ⟨V p, by simpa only [updateProp_eq_self] using hS⟩
      exact hvalid V J hS' _ (List.mem_singleton.mpr rfl)

/-- Arbitrary-valuation soundness of any single `Stage2Step`. -/
theorem arbitrarilyValidQuasi_iff_of_stage2Step (R R' : SetRel X X) {allowBlack : Bool}
    {i₀ i₁ : N} {S S' : System P N} (h : Stage2Step allowBlack i₀ i₁ S S') :
    ArbitrarilyValidQuasi R R' ⟨S, [goalIneq i₀ i₁]⟩ ↔
      ArbitrarilyValidQuasi R R' ⟨S', [goalIneq i₀ i₁]⟩ := by
  cases h with
  | nonAck hn => exact arbitrarilyValidQuasi_iff_of_nonAckermannStep R R' hn
  | ack ha => exact arbitrarilyValidQuasi_iff_of_ackermannStep R R' i₀ i₁ ha

/-- Arbitrary-valuation soundness of reflexive-transitive `Stage2Reduces`. -/
theorem arbitrarilyValidQuasi_iff_of_stage2Reduces (R R' : SetRel X X) {allowBlack : Bool}
    {i₀ i₁ : N} {S S' : System P N} (h : Stage2Reduces allowBlack i₀ i₁ S S') :
    ArbitrarilyValidQuasi R R' ⟨S, [goalIneq i₀ i₁]⟩ ↔
      ArbitrarilyValidQuasi R R' ⟨S', [goalIneq i₀ i₁]⟩ := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (arbitrarilyValidQuasi_iff_of_stage2Step R R' hstep)

/-- Arbitrary-valuation soundness of any constructive `Stage2Trace`. -/
theorem arbitrarilyValidQuasi_iff_of_stage2Trace (R R' : SetRel X X) {allowBlack : Bool}
    {i₀ i₁ : N} {S S' : System P N} (t : Stage2Trace allowBlack i₀ i₁ S S') :
    ArbitrarilyValidQuasi R R' ⟨S, [goalIneq i₀ i₁]⟩ ↔
      ArbitrarilyValidQuasi R R' ⟨S', [goalIneq i₀ i₁]⟩ :=
  arbitrarilyValidQuasi_iff_of_stage2Reduces R R' t.toReduces

/-! ### Subsection 4.5: Main Soundness Theorem of $\mathsf{ALBA}$ (Theorem 7.1) -/

private lemma arbitrarilyValidQuasi_branch_iff (R R' : SetRel X X) {allowBlack : Bool}
    {ants : MetaConjIneq P N} {α β : HybridFormula P N} (b : AlbaBranch allowBlack ants α β) :
    ArbitrarilyValidQuasi R R' ⟨ants, [.leIneq α β]⟩ ↔
      ArbitrarilyValidQuasi R R' b.outputQuasi :=
  (arbitrarilyValidQuasi_initSystem_iff R R' b.i₀_fresh b.i₁_fresh b.i₀_ne_i₁).trans
    (arbitrarilyValidQuasi_iff_of_stage2Trace R R' b.trace)

private lemma arbitrarilyValidQuasi_branchList_iff (R R' : SetRel X X) {allowBlack : Bool}
    {ants : MetaConjIneq P N} {pairs : List (HybridFormula P N × HybridFormula P N)}
    (bs : AlbaBranchList allowBlack ants pairs) :
    (∀ p ∈ pairs, ArbitrarilyValidQuasi R R' ⟨ants, [.leIneq p.1 p.2]⟩) ↔
      (∀ q_out ∈ bs.outputQuasis, ArbitrarilyValidQuasi R R' q_out) := by
  induction bs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.mem_cons, forall_eq_or_imp, AlbaBranchList.outputQuasis_cons]
    exact and_congr (arbitrarilyValidQuasi_branch_iff R R' hd) ih

/-- Soundness of $\mathsf{ALBA}$: if `exec` is a complete execution of
$\mathsf{ALBA}$ on `q` producing `outQuasis`, then on any birelational frame (and in particular on
any Stone space with two relations) $(X, R, R')$, arbitrary validity of `q` is equivalent to
first-order realization of `standardTranslationQuasi q_out` for every `q_out ∈ outQuasis` and
every nominal valuation $J : N \to X$. -/
theorem alba_soundness (R R' : SetRel X X) {allowBlack : Bool} {q : QuasiInequality P N}
    {outQuasis : List (QuasiInequality P N)} (exec : AlbaExecution allowBlack q outQuasis) :
    ArbitrarilyValidQuasi R R' q ↔
      ∀ q_out ∈ outQuasis, ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (standardTranslationQuasi q_out) := by
  rw [arbitrarilyValidQuasi_iff_of_stage1Reduces R R' exec.stage1,
    arbitrarilyValidQuasi_iff_preprocessSplit R R' exec.preprocessed_allLe.2,
    arbitrarilyValidQuasi_branchList_iff R R' exec.branches, ← exec.outQuasis_eq]
  exact forall₂_congr fun q_out hmem ↦
    arbitrarilyValidQuasi_iff_pure_realize R R' (exec.isPure_of_mem_outQuasis q_out hmem)

/-- Soundness of $\mathsf{ALBA}$ formulated via the single conjunctive
first-order sentence `albaOutputFO outQuasis`. -/
theorem alba_soundness_albaOutputFO (R R' : SetRel X X) {allowBlack : Bool}
    {q : QuasiInequality P N} {outQuasis : List (QuasiInequality P N)}
    (exec : AlbaExecution allowBlack q outQuasis) :
    ArbitrarilyValidQuasi R R' q ↔
      ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (albaOutputFO outQuasis) := by
  rw [alba_soundness R R' exec]
  simp only [realize_albaOutputFO_iff]
  exact ⟨fun h J q_out hq ↦ h q_out hq J, fun h q_out hq J ↦ h J q_out hq⟩

/-- Soundness of the Section 6 algorithm $\mathsf{ALBA}$ (`PureAlbaExecution`,
`allowBlack = false`) with respect to arbitrary valuations. -/
theorem pureAlba_soundness (R R' : SetRel X X) {q : QuasiInequality P N}
    {outQuasis : List (QuasiInequality P N)} (exec : PureAlbaExecution q outQuasis) :
    ArbitrarilyValidQuasi R R' q ↔
      ∀ q_out ∈ outQuasis, ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (standardTranslationQuasi q_out) :=
  alba_soundness R R' exec

end Soundness

/-! ## Section 5: Concrete Execution Witness and Correspondence Sanity Check -/

section ConcreteWitness

variable {X : Type w}

/-- The modal subordination quasi-inequality $p \prec q \Rightarrow p \le q$ over `P = Bool`
(`false` for $p$, `true` for $q$) and `N = Fin 2` (`0` for $\nomi_0$, `1` for $\nomi_1$). -/
def reflexiveSubordQuasi : QuasiInequality Bool (Fin 2) :=
  ⟨[.subordIneq (.var false) (.var true)], [.leIneq (.var false) (.var true)]⟩

/-- Pure output quasi-inequality ${\diamdot}\nomi_0 \le \neg\nomi_1 \Rightarrow \nomi_0 \le
\neg\nomi_1$ produced by running $\mathsf{ALBA}$ on `reflexiveSubordQuasi`. -/
def reflexiveSubordOutputQuasi : QuasiInequality Bool (Fin 2) :=
  ⟨[.leIneq (.dotDia (.nom 0)) (.neg (.nom 1))], [goalIneq 0 1]⟩

/-- Concrete non-trivial `PureAlbaExecution` witness executing Stage 1 subordination rewriting,
first approximation, and two right-handed Ackermann steps on $p \prec q \Rightarrow p \le q$. -/
noncomputable def reflexiveSubordExecution :
    PureAlbaExecution reflexiveSubordQuasi [reflexiveSubordOutputQuasi] where
  preprocessed := ⟨[.leIneq (.dotDia (.var false)) (.var true)],
    [.leIneq (.var false) (.var true)]⟩
  stage1 := Stage1Reduces.single
    (Stage1Step.rewriteSubordAnt [] [] (.var false) (.var true)
      [.leIneq (.var false) (.var true)])
  preprocessed_allLe := by simp
  branches :=
    .cons
      { i₀ := 0
        i₁ := 1
        i₀_ne_i₁ := by decide
        i₀_fresh := by simp
        i₁_fresh := by simp
        reducedSystem := [.leIneq (.dotDia (.nom 0)) (.neg (.nom 1))]
        trace :=
          .rightAck false [.nom 0]
            [.leIneq (.dotDia (.var false)) (.var true),
              .leIneq (.var true) (.neg (.nom 1))]
            ⟨List.Perm.swap _ _ _, by simp, by simp, by simp [Inequality.subst_def]⟩
            (.rightAck true [.dotDia (.nom 0)]
              [.leIneq (.var true) (.neg (.nom 1))]
              ⟨List.Perm.refl _, by simp, by simp, by simp [Inequality.subst_def]⟩
              (.refl _))
        reduced_isPure := by simp }
      .nil
  outQuasis_eq := rfl

/-- End-to-end correspondence verification via `pureAlba_soundness`: the quasi-inequality
$p \prec q \Rightarrow p \le q$ is arbitrarily valid on $(X, R, R')$ if and only if $R$ is
reflexive. -/
theorem arbitrarilyValidQuasi_reflexiveSubordQuasi_iff_refl (R R' : SetRel X X) :
    ArbitrarilyValidQuasi R R' reflexiveSubordQuasi ↔ ∀ x : X, (x, x) ∈ R := by
  rw [pureAlba_soundness R R' reflexiveSubordExecution]
  simp only [List.mem_singleton, forall_eq,
    ← satisfiesQuasi_iff_realize_standardTranslationQuasi]
  refine ⟨fun h x ↦ ?_, fun hrefl J hant _ hc ↦ ?_⟩
  · by_contra hxx
    let J : NominalValuation X (Fin 2) := fun _ ↦ x
    have hant : SatisfiesMetaConj R R' (fun _ ↦ ∅) J
        reflexiveSubordOutputQuasi.antecedents := by
      intro ineq hineq
      simp only [reflexiveSubordOutputQuasi, List.mem_singleton] at hineq
      subst hineq
      simp only [satisfiesIneq_def, HybridFormula.truthSet_dotDia, HybridFormula.truthSet_nom,
        HybridFormula.truthSet_neg, Set.subset_compl_singleton_iff, SetRel.mem_image,
        Set.mem_singleton_iff, exists_eq_left]
      exact hxx
    have hgoal := h J hant _ (List.mem_singleton.mpr rfl)
    rw [satisfiesIneq_goalIneq_iff] at hgoal
    exact hgoal rfl
  · simp only [reflexiveSubordOutputQuasi, List.mem_singleton] at hc
    subst hc
    rw [satisfiesIneq_goalIneq_iff]
    intro heq
    have h₀ :=
      hant (.leIneq (.dotDia (.nom 0)) (.neg (.nom 1))) (by simp [reflexiveSubordOutputQuasi])
    simp only [satisfiesIneq_def, HybridFormula.truthSet_dotDia, HybridFormula.truthSet_nom,
      HybridFormula.truthSet_neg, Set.subset_compl_singleton_iff, SetRel.mem_image,
      Set.mem_singleton_iff, exists_eq_left, heq] at h₀
    exact h₀ (hrefl (J 1))

end ConcreteWitness

end Papers.arxiv_2206_05509.ModalSubord

