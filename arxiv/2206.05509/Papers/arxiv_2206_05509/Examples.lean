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

public import Papers.arxiv_2206_05509.Canonicity
public import Papers.arxiv_2206_05509.Pi2Alba

/-!
# Worked Correspondence and Canonicity Examples

Formalizes all three worked correspondence and canonicity examples from Section 10
(, lines 1888–1963) and Section 17 (,
lines 2407–2434) of Zhiguang Zhao, *Correspondence and Canonicity Theory of Quasi-Inequalities and
$\Pi_2$-Statements in Modal Subordination Algebras* (`arXiv:2206.05509v1`):

1. **Section 10, Example 1 (Proximity preservation)**:
   Step-by-step topologically correct $\mathsf{ALBA}$ execution on
   $a \prec b \Rightarrow \Diamond a \prec \Diamond b$, arbitrary and admissible correspondence
   with $\forall w\,(R[R'^{-1}(w)] \subseteq R'^{-1}[R(w)])$ (equivalently
   $\forall u, v, w\,(v R' w \land v R u \to \exists t\,(w R t \land u R' t))$), spatial and
   canonical-extension canonicity, and the algebraic-to-dual Stone-space biconditional on every
   modal subordination algebra $(B, \prec, \Diamond)$.
2. **Section 10, Example 2 (Reflexivity and symmetry, `[Sa16, Lemma 2.1.12]`)**:
   Admissible correspondence and algebraic-to-dual Stone-space biconditional for reflexivity
   ($a \prec b \Rightarrow a \le b$ iff $R$ is reflexive), plus step-by-step topologically correct
   $\mathsf{ALBA}$ execution, correspondence, canonicity, and Stone-duality biconditional for
   symmetry ($a \prec b \Rightarrow \neg b \prec \neg a$ iff $R$ is symmetric).
3. **Section 17, Example 3 (Transitivity / density $\Pi_2$-statement, `[Sa16, Lemma 2.1.12]`)**:
   Step-by-step topologically correct two-half $\mathsf{ALBA}^{\Pi_2}$ execution on
   $a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$, arbitrary and
   admissible correspondence with transitivity of $R$, spatial and canonical-extension canonicity,
   and the algebraic-to-dual Stone-space biconditional on every modal subordination algebra.

## Main declarations

- **Example 1**: `proximityPreservingOutputQuasi`, `proximityPreservingExecution`,
  `isTopologicallyCorrect_proximityPreservingExecution`, `proximityPreserving_frameCond_iff`,
  `arbitrarilyValidQuasi_proximityPreserving_iff`, `admissiblyValidQuasi_proximityPreserving_iff`,
  `isCanonical_proximityPreservingExample`,
  `preservedUnderCanonicalExtensions_proximityPreservingQuasi`,
  `isProximityPreserving_iff_dualSpace`, `isProximityPreserving_iff_dualSpace_subset`,
  `isProximityPreserving_canonicalExtension`.
- **Example 2**: `admissiblyValidQuasi_reflexiveSubord_iff_refl`,
  `subord_imp_le_iff_refl_dualSpace`, `subord_imp_le_canonicalExtension`,
  `symmetricSubordQuasi`, `symmetricSubordOutputQuasi`, `symmetricSubordExecution`,
  `isTopologicallyCorrect_symmetricSubordExecution`,
  `arbitrarilyValidQuasi_symmetricSubord_iff_symm`,
  `admissiblyValidQuasi_symmetricSubord_iff_symm`, `isCanonical_symmetricSubordQuasi`,
  `preservedUnderCanonicalExtensions_symmetricSubordQuasi`,
  `subord_contrapos_iff_symm_dualSpace`, `subord_contrapos_canonicalExtension`.
- **Example 3**: `transitivityPi2Stmt`, `transitivityPi2OutputQuasi`,
  `transitivityPi2StmtFirstHalf`, `transitivityPi2SecondHalf`, `transitivityPi2Execution`,
  `isTopologicallyCorrect_transitivityPi2Execution`, `arbitrarilyValidPi2_transitivity_iff_trans`,
  `admissiblyValidPi2_transitivity_iff_trans`, `isCanonical_transitivityPi2Stmt`,
  `subord_dense_iff_trans_dualSpace`, `subord_dense_canonicalExtension`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_05509.ModalSubord

open Papers.arxiv_2206_05509
open FirstOrder FirstOrder.Language

universe w w'

/-! ## Section 10, Example 1: Proximity Preservation -/

section Example1ProximityPreserving

/-- Pure output quasi-inequality produced by $\mathsf{ALBA}$ on
$a \prec b \Rightarrow \Diamond a \prec \Diamond b$ over `P = Bool` and `N = Fin 4`
(`0` for $\nomi$, `1` for $\nomj$, `2` for $\nomk_1$, `3` for $\nomk_2$). -/
def proximityPreservingOutputQuasi : QuasiInequality Bool (Fin 4) :=
  ⟨[.leIneq (.nom 2) (.dia (.nom 3)),
    .leIneq (.nom 0) (.dotDia (.nom 2)),
    .leIneq (.dia (.dotDia (.nom 3))) (.neg (.nom 1))],
   [goalIneq 0 1]⟩

/-- Definitional unfolding of `proximityPreservingOutputQuasi`. -/
lemma proximityPreservingOutputQuasi_def :
    proximityPreservingOutputQuasi =
      ⟨[.leIneq (.nom 2) (.dia (.nom 3)),
        .leIneq (.nom 0) (.dotDia (.nom 2)),
        .leIneq (.dia (.dotDia (.nom 3))) (.neg (.nom 1))],
       [goalIneq 0 1]⟩ := rfl

/-- Step-by-step $\mathsf{ALBA}$ execution on $a \prec b \Rightarrow \Diamond a \prec \Diamond b$
(Section 10, Example 1, lines 1901–1907): Stage 1 subordination rewriting, first approximation
with nominals `0, 1`, two approximation steps (`dotDiaApprox` with fresh `2` and `diaApprox` with
fresh `3`), and two right-handed Ackermann steps eliminating `false` ($a$) and `true` ($b$). -/
noncomputable def proximityPreservingExecution :
    PureAlbaExecution (proximityPreservingQuasi (N := Fin 4) false true)
      [proximityPreservingOutputQuasi] where
  preprocessed :=
    ⟨[.leIneq (.dotDia (.var false)) (.var true)],
     [.leIneq (.dotDia (.dia (.var false))) (.dia (.var true))]⟩
  stage1 := stage1Reduces_rewriteSubord_all false (proximityPreservingQuasi (N := Fin 4) false true)
  preprocessed_allLe := by simp
  branches :=
    .cons
      { i₀ := 0
        i₁ := 1
        i₀_ne_i₁ := by decide
        i₀_fresh := by simp
        i₁_fresh := by simp
        reducedSystem :=
          [.leIneq (.nom 2) (.dia (.nom 3)),
           .leIneq (.nom 0) (.dotDia (.nom 2)),
           .leIneq (.dia (.dotDia (.nom 3))) (.neg (.nom 1))]
        trace :=
          .nonAck
            (.approx (.dotDiaApprox
              [.leIneq (.dotDia (.var false)) (.var true)]
              [.leIneq (.dia (.var true)) (.neg (.nom 1))]
              0 2 0 1 (.dia (.var false))
              (by simp)))
            (.nonAck
              (.approx (.diaApprox
                [.leIneq (.dotDia (.var false)) (.var true)]
                [.leIneq (.nom 0) (.dotDia (.nom 2)),
                 .leIneq (.dia (.var true)) (.neg (.nom 1))]
                2 3 0 1 (.var false)
                (by simp)))
              (.rightAck false [.nom 3]
                [.leIneq (.dotDia (.var false)) (.var true),
                 .leIneq (.nom 2) (.dia (.nom 3)),
                 .leIneq (.nom 0) (.dotDia (.nom 2)),
                 .leIneq (.dia (.var true)) (.neg (.nom 1))]
                ⟨List.Perm.swap _ _ _, by simp, by simp, by simp [Inequality.subst_def]⟩
                (.rightAck true [.dotDia (.nom 3)]
                  [.leIneq (.nom 2) (.dia (.nom 3)),
                   .leIneq (.nom 0) (.dotDia (.nom 2)),
                   .leIneq (.dia (.var true)) (.neg (.nom 1))]
                  ⟨List.Perm.refl _, by simp, by simp, by simp [Inequality.subst_def]⟩
                  (.refl _))))
        reduced_isPure := by simp }
      .nil
  outQuasis_eq := rfl

/-- The $\mathsf{ALBA}$ execution `proximityPreservingExecution` is topologically correct. -/
theorem isTopologicallyCorrect_proximityPreservingExecution :
    proximityPreservingExecution.IsTopologicallyCorrect := by
  intro S hS ineq hineq hnp
  change S ∈ [
    [.leIneq (.dotDia (.var false)) (.var true),
     .leIneq (.nom 3) (.var false),
     .leIneq (.nom 2) (.dia (.nom 3)),
     .leIneq (.nom 0) (.dotDia (.nom 2)),
     .leIneq (.dia (.var true)) (.neg (.nom 1))],
    [.leIneq (.dotDia (.nom 3)) (.var true),
     .leIneq (.nom 2) (.dia (.nom 3)),
     .leIneq (.nom 0) (.dotDia (.nom 2)),
     .leIneq (.dia (.var true)) (.neg (.nom 1))] ] at hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hineq
  · rcases hineq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact absurd (by simp) hnp
    · exact absurd (by simp) hnp
    · exact ⟨by simp, by simp⟩
  · rcases hineq with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by simp⟩
    · exact absurd (by simp) hnp
    · exact absurd (by simp) hnp
    · exact ⟨by simp, by simp⟩

/-- Equivalence between the set-inclusion and pointwise forms of the proximity-preservation frame
interaction condition (Section 10, Example 1, lines 1891–1892). -/
theorem proximityPreserving_frameCond_iff {X : Type w} (R R' : SetRel X X) :
    (∀ w : X, R.image (R'.preimage {w}) ⊆ R'.preimage (R.image {w})) ↔
      ∀ u v w : X, (v, w) ∈ R' → (v, u) ∈ R → ∃ t : X, (w, t) ∈ R ∧ (u, t) ∈ R' := by
  refine ⟨fun h u v w hvw hvu ↦ ?_, fun h w u hu ↦ ?_⟩
  · have hu : u ∈ R.image (R'.preimage {w}) :=
      SetRel.mem_image.mpr ⟨v, SetRel.mem_preimage.mpr ⟨w, rfl, hvw⟩, hvu⟩
    obtain ⟨t, ht, hut⟩ := SetRel.mem_preimage.mp (h w hu)
    obtain ⟨w', hw', hwt⟩ := SetRel.mem_image.mp ht
    rw [Set.mem_singleton_iff] at hw'
    exact ⟨t, hw' ▸ hwt, hut⟩
  · obtain ⟨v, hv, hvu⟩ := SetRel.mem_image.mp hu
    obtain ⟨w', hw', hvw'⟩ := SetRel.mem_preimage.mp hv
    rw [Set.mem_singleton_iff] at hw'
    obtain ⟨t, hwt, hut⟩ := h u v w (hw' ▸ hvw') hvu
    exact SetRel.mem_preimage.mpr ⟨t, SetRel.mem_image.mpr ⟨w, rfl, hwt⟩, hut⟩

/-- Arbitrary-valuation correspondence for proximity preservation on any birelational frame
`(X, R, R')` (pointwise form). -/
theorem arbitrarilyValidQuasi_proximityPreserving_iff_pointwise {X : Type w} (R R' : SetRel X X) :
    ArbitrarilyValidQuasi R R' (proximityPreservingQuasi (N := Fin 4) false true) ↔
      ∀ u v w : X, (v, w) ∈ R' → (v, u) ∈ R → ∃ t : X, (w, t) ∈ R ∧ (u, t) ∈ R' := by
  rw [pureAlba_soundness R R' proximityPreservingExecution]
  simp only [List.mem_singleton, forall_eq, ← satisfiesQuasi_iff_realize_standardTranslationQuasi]
  refine ⟨fun h u v w hvw hvu ↦ ?_, fun h J hant _ hc ↦ ?_⟩
  · by_contra hno
    let J : NominalValuation X (Fin 4) := fun n ↦
      match n with
      | ⟨0, _⟩ => u
      | ⟨1, _⟩ => u
      | ⟨2, _⟩ => v
      | ⟨3, _⟩ => w
    have hant : SatisfiesMetaConj R R' (fun _ ↦ ∅) J
        proximityPreservingOutputQuasi.antecedents := by
      intro ineq hineq
      simp only [proximityPreservingOutputQuasi, List.mem_cons, List.not_mem_nil,
        or_false] at hineq
      rcases hineq with rfl | rfl | rfl
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dia,
          Set.singleton_subset_iff, SetRel.mem_preimage, Set.mem_singleton_iff, exists_eq_left]
        exact hvw
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dotDia,
          Set.singleton_subset_iff, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left]
        exact hvu
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_dia, HybridFormula.truthSet_dotDia,
          HybridFormula.truthSet_nom, HybridFormula.truthSet_neg, Set.subset_compl_singleton_iff,
          SetRel.mem_preimage, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left]
        exact fun ⟨t, hwt, hut⟩ ↦ hno ⟨t, hwt, hut⟩
    have hgoal := h J hant _ (List.mem_singleton.mpr rfl)
    rw [satisfiesIneq_goalIneq_iff] at hgoal
    exact hgoal rfl
  · simp only [proximityPreservingOutputQuasi, List.mem_singleton] at hc
    subst hc
    rw [satisfiesIneq_goalIneq_iff]
    intro heq
    have h₁ := hant (.leIneq (.nom 2) (.dia (.nom 3))) (by simp [proximityPreservingOutputQuasi])
    have h₂ := hant (.leIneq (.nom 0) (.dotDia (.nom 2))) (by simp [proximityPreservingOutputQuasi])
    have h₃ := hant (.leIneq (.dia (.dotDia (.nom 3))) (.neg (.nom 1)))
      (by simp [proximityPreservingOutputQuasi])
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dia,
      Set.singleton_subset_iff, SetRel.mem_preimage, Set.mem_singleton_iff, exists_eq_left] at h₁
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dotDia,
      Set.singleton_subset_iff, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left] at h₂
    simp only [satisfiesIneq_def, HybridFormula.truthSet_dia, HybridFormula.truthSet_dotDia,
      HybridFormula.truthSet_nom, HybridFormula.truthSet_neg, Set.subset_compl_singleton_iff,
      SetRel.mem_preimage, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left] at h₃
    obtain ⟨t, hwt, hut⟩ := h (J 0) (J 2) (J 3) h₁ h₂
    exact h₃ ⟨t, hwt, heq ▸ hut⟩

/-- Arbitrary-valuation correspondence for proximity preservation on any birelational frame
`(X, R, R')` (set-inclusion form $\forall w\,(R[R'^{-1}(w)] \subseteq R'^{-1}[R(w)])$). -/
theorem arbitrarilyValidQuasi_proximityPreserving_iff {X : Type w} (R R' : SetRel X X) :
    ArbitrarilyValidQuasi R R' (proximityPreservingQuasi (N := Fin 4) false true) ↔
      ∀ w : X, R.image (R'.preimage {w}) ⊆ R'.preimage (R.image {w}) :=
  (arbitrarilyValidQuasi_proximityPreserving_iff_pointwise R R').trans
    (proximityPreserving_frameCond_iff R R').symm

/-- Admissible-valuation correspondence for proximity preservation on any birelational Stone space
`(X, R, R')` (set-inclusion form $\forall w\,(R[R'^{-1}(w)] \subseteq R'^{-1}[R(w)])$). -/
theorem admissiblyValidQuasi_proximityPreserving_iff {X : Type w} [TopologicalSpace X]
    (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'] :
    AdmissiblyValidQuasi R R' (proximityPreservingQuasi (N := Fin 4) false true) ↔
      ∀ w : X, R.image (R'.preimage {w}) ⊆ R'.preimage (R.image {w}) :=
  (admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_topologicallyCorrect R R'
    ⟨[proximityPreservingOutputQuasi], proximityPreservingExecution,
      isTopologicallyCorrect_proximityPreservingExecution⟩).trans
    (arbitrarilyValidQuasi_proximityPreserving_iff R R')

/-- Admissible-valuation correspondence for proximity preservation on any birelational Stone space
`(X, R, R')` (pointwise form). -/
theorem admissiblyValidQuasi_proximityPreserving_iff_pointwise {X : Type w} [TopologicalSpace X]
    (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'] :
    AdmissiblyValidQuasi R R' (proximityPreservingQuasi (N := Fin 4) false true) ↔
      ∀ u v w : X, (v, w) ∈ R' → (v, u) ∈ R → ∃ t : X, (w, t) ∈ R ∧ (u, t) ∈ R' :=
  (admissiblyValidQuasi_proximityPreserving_iff R R').trans (proximityPreserving_frameCond_iff R R')

/-- Spatial canonicity of the proximity-preserving quasi-inequality at every universe `w`. -/
theorem isCanonical_proximityPreservingExample :
    (proximityPreservingQuasi (N := Fin 4) false true).IsCanonical.{w} :=
  isCanonical_of_topologicallyCorrect_albaExecution
    ⟨[proximityPreservingOutputQuasi], proximityPreservingExecution,
      isTopologicallyCorrect_proximityPreservingExecution⟩

private lemma proximityPreservingQuasi_syntaxFlags :
    (proximityPreservingQuasi (N := Fin 4) false true).HasNoNominals ∧
      (proximityPreservingQuasi (N := Fin 4) false true).HasNoBlack ∧
      (proximityPreservingQuasi (N := Fin 4) false true).HasNoDotted := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    intro ineq hineq <;> rcases List.mem_singleton.mp hineq with rfl <;> exact ⟨trivial, trivial⟩

/-- Preservation of the proximity-preserving quasi-inequality under canonical extensions of modal
subordination algebras at every universe `w`. -/
theorem preservedUnderCanonicalExtensions_proximityPreservingQuasi :
    (proximityPreservingQuasi (N := Fin 4) false true).PreservedUnderCanonicalExtensions.{w} :=
  (isCanonical_iff_preservedUnderCanonicalExtensions
    proximityPreservingQuasi_syntaxFlags.1
    proximityPreservingQuasi_syntaxFlags.2.1
    proximityPreservingQuasi_syntaxFlags.2.2).mp isCanonical_proximityPreservingExample

/-- Algebraic validity of `proximityPreservingQuasi false true` on `(B, ≺, ⋄)` coincides with
`SubordinationAlgebra.IsProximityPreserving B`. -/
theorem isProximityPreserving_iff_algebraicallyValidQuasi {B : Type w} [BooleanAlgebra B]
    [Subordination B] [ModalOp B] :
    SubordinationAlgebra.IsProximityPreserving B ↔
      AlgebraicallyValidQuasi B (proximityPreservingQuasi (N := Fin 4) false true) := by
  refine ⟨fun hprox v hant ineq hineq ↦ ?_, fun halg a b hab ↦ ?_⟩
  · rcases List.mem_singleton.mp hineq with rfl
    have h := hant (.subordIneq (.var false) (.var true)) (List.mem_singleton.mpr rfl)
    exact hprox (v false) (v true) h
  · let v : AlgebraicValuation B Bool := fun x ↦ cond x b a
    have h := halg v (fun ineq hineq ↦ by
      rcases List.mem_singleton.mp hineq with rfl; exact hab)
      (.subordIneq (.dia (.var false)) (.dia (.var true))) (List.mem_singleton.mpr rfl)
    exact h

/-- Section 10, Example 1 (lines 1889–1893, pointwise form): a modal subordination algebra
`(B, ≺, ⋄)` is proximity preserving if and only if its dual birelational Stone space satisfies
$\forall u, v, w\,(v R' w \land v R u \to \exists t\,(w R t \land u R' t))$. -/
theorem isProximityPreserving_iff_dualSpace {B : Type w} [BooleanAlgebra B] [Subordination B]
    [ModalOp B] [IsModalSubordinationAlgebra B] :
    SubordinationAlgebra.IsProximityPreserving B ↔
      ∀ u v w : StoneSpectrum B,
        (v, w) ∈ DualSpace.modalRel B → (v, u) ∈ DualSpace.subordRel B →
          ∃ t : StoneSpectrum B,
            (w, t) ∈ DualSpace.subordRel B ∧ (u, t) ∈ DualSpace.modalRel B := by
  rw [isProximityPreserving_iff_algebraicallyValidQuasi,
    algebraicallyValidQuasi_iff_admissiblyValidQuasi_dualSpace
      proximityPreservingQuasi_syntaxFlags.1
      proximityPreservingQuasi_syntaxFlags.2.1
      proximityPreservingQuasi_syntaxFlags.2.2,
    admissiblyValidQuasi_proximityPreserving_iff_pointwise]

/-- Section 10, Example 1 (lines 1889–1891, set-inclusion form): a modal subordination algebra
`(B, ≺, ⋄)` is proximity preserving if and only if its dual birelational Stone space satisfies
$\forall w\,(R[R'^{-1}(w)] \subseteq R'^{-1}[R(w)])$. -/
theorem isProximityPreserving_iff_dualSpace_subset {B : Type w} [BooleanAlgebra B]
    [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B] :
    SubordinationAlgebra.IsProximityPreserving B ↔
      ∀ w : StoneSpectrum B,
        (DualSpace.subordRel B).image ((DualSpace.modalRel B).preimage {w}) ⊆
          (DualSpace.modalRel B).preimage ((DualSpace.subordRel B).image {w}) :=
  isProximityPreserving_iff_dualSpace.trans
    (proximityPreserving_frameCond_iff (DualSpace.subordRel B) (DualSpace.modalRel B)).symm

/-- Algebraic canonical-extension preservation of proximity preservation: if `(B, ≺, ⋄)` is
proximity preserving, then so is every canonical extension `(Bδ, piSubord emb, piDia emb)`. -/
theorem isProximityPreserving_canonicalExtension {B : Type w} {Bδ : Type w'}
    [BooleanAlgebra B] [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
    [CompleteBooleanAlgebra Bδ] (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb] (hprox : SubordinationAlgebra.IsProximityPreserving B) :
    @SubordinationAlgebra.IsProximityPreserving Bδ
      (SubordinationAlgebra.piSubordination emb) (SubordinationAlgebra.piModalOp emb) := by
  let _ : Subordination Bδ := SubordinationAlgebra.piSubordination emb
  let _ : ModalOp Bδ := SubordinationAlgebra.piModalOp emb
  rw [isProximityPreserving_iff_algebraicallyValidQuasi]
  exact algebraicallyValidQuasi_canonicalExtension_of_isCanonical
    proximityPreservingQuasi_syntaxFlags.1
    proximityPreservingQuasi_syntaxFlags.2.1
    proximityPreservingQuasi_syntaxFlags.2.2
    isCanonical_proximityPreservingExample emb
    (isProximityPreserving_iff_algebraicallyValidQuasi.mp hprox)

end Example1ProximityPreserving

/-! ## Section 10, Example 2: Reflexivity and Symmetry (`[Sa16, Lemma 2.1.12]`) -/

section Example2ReflexivityAndSymmetry

/-! ### Part 1: Reflexivity ($a \prec b \Rightarrow a \le b$) -/

/-- Admissible-valuation correspondence for reflexivity on any birelational Stone space
`(X, R, R')`: $a \prec b \Rightarrow a \le b$ is admissibly valid iff $R$ is reflexive. -/
theorem admissiblyValidQuasi_reflexiveSubord_iff_refl {X : Type w} [TopologicalSpace X]
    (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'] :
    AdmissiblyValidQuasi R R' reflexiveSubordQuasi ↔ ∀ w : X, (w, w) ∈ R :=
  (admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_topologicallyCorrect R R'
    ⟨[reflexiveSubordOutputQuasi], reflexiveSubordExecution,
      isTopologicallyCorrect_reflexiveSubordExecution⟩).trans
    (arbitrarilyValidQuasi_reflexiveSubordQuasi_iff_refl R R')

private lemma reflexiveSubordQuasi_syntaxFlags :
    reflexiveSubordQuasi.HasNoNominals ∧
      reflexiveSubordQuasi.HasNoBlack ∧
      reflexiveSubordQuasi.HasNoDotted := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    intro ineq hineq <;> rcases List.mem_singleton.mp hineq with rfl <;> exact ⟨trivial, trivial⟩

/-- Algebraic validity of `reflexiveSubordQuasi` on `(B, ≺, ⋄)` coincides with
$\forall a, b \in B,\, (a \prec b \to a \le b)$. -/
theorem subord_imp_le_iff_algebraicallyValidQuasi {B : Type w} [BooleanAlgebra B]
    [Subordination B] [ModalOp B] :
    (∀ a b : B, Subordination.subord a b → a ≤ b) ↔
      AlgebraicallyValidQuasi B reflexiveSubordQuasi := by
  refine ⟨fun h v hant ineq hineq ↦ ?_, fun halg a b hab ↦ ?_⟩
  · rcases List.mem_singleton.mp hineq with rfl
    exact h (v false) (v true)
      (hant (.subordIneq (.var false) (.var true)) (List.mem_singleton.mpr rfl))
  · let v : AlgebraicValuation B Bool := fun x ↦ cond x b a
    exact halg v (fun ineq hineq ↦ by rcases List.mem_singleton.mp hineq with rfl; exact hab)
      (.leIneq (.var false) (.var true)) (List.mem_singleton.mpr rfl)

/-- Section 10, Example 2(1) (lines 1916, 1923–1938): a modal subordination algebra `(B, ≺, ⋄)`
satisfies $a \prec b \Rightarrow a \le b$ if and only if its dual subordination relation
`DualSpace.subordRel B` is reflexive. -/
theorem subord_imp_le_iff_refl_dualSpace {B : Type w} [BooleanAlgebra B] [Subordination B]
    [ModalOp B] [IsModalSubordinationAlgebra B] :
    (∀ a b : B, Subordination.subord a b → a ≤ b) ↔
      ∀ w : StoneSpectrum B, (w, w) ∈ DualSpace.subordRel B := by
  rw [subord_imp_le_iff_algebraicallyValidQuasi,
    algebraicallyValidQuasi_iff_admissiblyValidQuasi_dualSpace
      reflexiveSubordQuasi_syntaxFlags.1
      reflexiveSubordQuasi_syntaxFlags.2.1
      reflexiveSubordQuasi_syntaxFlags.2.2,
    admissiblyValidQuasi_reflexiveSubord_iff_refl]

/-- Canonical-extension preservation of the reflexivity axiom $a \prec b \Rightarrow a \le b$. -/
theorem subord_imp_le_canonicalExtension {B : Type w} {Bδ : Type w'}
    [BooleanAlgebra B] [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
    [CompleteBooleanAlgebra Bδ] (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb]
    (hrefl : ∀ a b : B, Subordination.subord a b → a ≤ b) :
    ∀ u v : Bδ, SubordinationAlgebra.piSubord emb u v → u ≤ v := by
  let _ : Subordination Bδ := SubordinationAlgebra.piSubordination emb
  let _ : ModalOp Bδ := SubordinationAlgebra.piModalOp emb
  exact subord_imp_le_iff_algebraicallyValidQuasi.mpr
    (algebraicallyValidQuasi_canonicalExtension_of_isCanonical
      reflexiveSubordQuasi_syntaxFlags.1
      reflexiveSubordQuasi_syntaxFlags.2.1
      reflexiveSubordQuasi_syntaxFlags.2.2
      isCanonical_reflexiveSubordQuasi emb
      (subord_imp_le_iff_algebraicallyValidQuasi.mp hrefl))

/-! ### Part 2: Symmetry ($a \prec b \Rightarrow \neg b \prec \neg a$) -/

/-- The symmetry quasi-inequality $a \prec b \Rightarrow \neg b \prec \neg a$ over `P = Bool`
(`false` for $a$, `true` for $b$) and `N = Fin 3` (`0` for $\nomi$, `1` for $\nomj$, `2` for
$\nomk$). -/
def symmetricSubordQuasi : QuasiInequality Bool (Fin 3) :=
  ⟨[.subordIneq (.var false) (.var true)],
   [.subordIneq (.neg (.var true)) (.neg (.var false))]⟩

/-- Definitional unfolding of `symmetricSubordQuasi`. -/
lemma symmetricSubordQuasi_def :
    symmetricSubordQuasi =
      ⟨[.subordIneq (.var false) (.var true)],
       [.subordIneq (.neg (.var true)) (.neg (.var false))]⟩ := rfl

/-- Pure output quasi-inequality produced by $\mathsf{ALBA}$ on `symmetricSubordQuasi`:
$\nomk \le \neg{\diamdot}\nomj \mathbin{\&} \nomi \le {\diamdot}\nomk \Rightarrow
\nomi \le \neg\nomj$. -/
def symmetricSubordOutputQuasi : QuasiInequality Bool (Fin 3) :=
  ⟨[.leIneq (.nom 2) (.neg (.dotDia (.nom 1))),
    .leIneq (.nom 0) (.dotDia (.nom 2))],
   [goalIneq 0 1]⟩

/-- Definitional unfolding of `symmetricSubordOutputQuasi`. -/
lemma symmetricSubordOutputQuasi_def :
    symmetricSubordOutputQuasi =
      ⟨[.leIneq (.nom 2) (.neg (.dotDia (.nom 1))),
        .leIneq (.nom 0) (.dotDia (.nom 2))],
       [goalIneq 0 1]⟩ := rfl

/-- Step-by-step $\mathsf{ALBA}$ execution on $a \prec b \Rightarrow \neg b \prec \neg a$
(Section 10, Example 2(2), lines 1945–1951): Stage 1 subordination rewriting, first approximation
with nominals `0, 1`, `dotDiaApprox` introducing fresh `2`, contraposition `negResContrapos` on
$\neg a \le \neg\nomj \mapsto \nomj \le a$, and two right-handed Ackermann steps eliminating
`false` ($a$) and `true` ($b$). -/
noncomputable def symmetricSubordExecution :
    PureAlbaExecution symmetricSubordQuasi [symmetricSubordOutputQuasi] where
  preprocessed :=
    ⟨[.leIneq (.dotDia (.var false)) (.var true)],
     [.leIneq (.dotDia (.neg (.var true))) (.neg (.var false))]⟩
  stage1 := stage1Reduces_rewriteSubord_all false symmetricSubordQuasi
  preprocessed_allLe := by simp
  branches :=
    .cons
      { i₀ := 0
        i₁ := 1
        i₀_ne_i₁ := by decide
        i₀_fresh := by simp
        i₁_fresh := by simp
        reducedSystem :=
          [.leIneq (.nom 2) (.neg (.dotDia (.nom 1))),
           .leIneq (.nom 0) (.dotDia (.nom 2))]
        trace :=
          .nonAck
            (.approx (.dotDiaApprox
              [.leIneq (.dotDia (.var false)) (.var true)]
              [.leIneq (.neg (.var false)) (.neg (.nom 1))]
              0 2 0 1 (.neg (.var true))
              (by simp)))
            (.nonAck
              (.residuation
                [.leIneq (.dotDia (.var false)) (.var true),
                 .leIneq (.nom 2) (.neg (.var true)),
                 .leIneq (.nom 0) (.dotDia (.nom 2))]
                []
                (.negResContrapos (.var false) (.nom 1)))
              (.rightAck false [.nom 1]
                [.leIneq (.dotDia (.var false)) (.var true),
                 .leIneq (.nom 2) (.neg (.var true)),
                 .leIneq (.nom 0) (.dotDia (.nom 2))]
                ⟨List.perm_append_singleton _ _, by simp, by simp, by simp [Inequality.subst_def]⟩
                (.rightAck true [.dotDia (.nom 1)]
                  [.leIneq (.nom 2) (.neg (.var true)),
                   .leIneq (.nom 0) (.dotDia (.nom 2))]
                  ⟨List.Perm.refl _, by simp, by simp, by simp [Inequality.subst_def]⟩
                  (.refl _))))
        reduced_isPure := by simp }
      .nil
  outQuasis_eq := rfl

/-- The $\mathsf{ALBA}$ execution `symmetricSubordExecution` is topologically correct. -/
theorem isTopologicallyCorrect_symmetricSubordExecution :
    symmetricSubordExecution.IsTopologicallyCorrect := by
  intro S hS ineq hineq hnp
  change S ∈ [
    [.leIneq (.dotDia (.var false)) (.var true),
     .leIneq (.nom 2) (.neg (.var true)),
     .leIneq (.nom 0) (.dotDia (.nom 2)),
     .leIneq (.nom 1) (.var false)],
    [.leIneq (.dotDia (.nom 1)) (.var true),
     .leIneq (.nom 2) (.neg (.var true)),
     .leIneq (.nom 0) (.dotDia (.nom 2))] ] at hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hineq
  · rcases hineq with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact absurd (by simp) hnp
    · exact ⟨by simp, by simp⟩
  · rcases hineq with rfl | rfl | rfl
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact absurd (by simp) hnp

/-- Arbitrary-valuation correspondence for symmetry on any birelational frame `(X, R, R')`:
$a \prec b \Rightarrow \neg b \prec \neg a$ is arbitrarily valid iff $R$ is symmetric. -/
theorem arbitrarilyValidQuasi_symmetricSubord_iff_symm {X : Type w} (R R' : SetRel X X) :
    ArbitrarilyValidQuasi R R' symmetricSubordQuasi ↔
      ∀ w v : X, (v, w) ∈ R → (w, v) ∈ R := by
  rw [pureAlba_soundness R R' symmetricSubordExecution]
  simp only [List.mem_singleton, forall_eq, ← satisfiesQuasi_iff_realize_standardTranslationQuasi]
  refine ⟨fun h w v hvw ↦ ?_, fun hsymm J hant _ hc ↦ ?_⟩
  · by_contra hwv
    let J : NominalValuation X (Fin 3) := fun n ↦
      match n with
      | ⟨0, _⟩ => w
      | ⟨1, _⟩ => w
      | ⟨2, _⟩ => v
    have hant : SatisfiesMetaConj R R' (fun _ ↦ ∅) J
        symmetricSubordOutputQuasi.antecedents := by
      intro ineq hineq
      simp only [symmetricSubordOutputQuasi, List.mem_cons, List.not_mem_nil, or_false] at hineq
      rcases hineq with rfl | rfl
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_neg,
          HybridFormula.truthSet_dotDia, Set.singleton_subset_iff, Set.mem_compl_iff,
          SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left]
        exact hwv
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dotDia,
          Set.singleton_subset_iff, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left]
        exact hvw
    have hgoal := h J hant _ (List.mem_singleton.mpr rfl)
    rw [satisfiesIneq_goalIneq_iff] at hgoal
    exact hgoal rfl
  · simp only [symmetricSubordOutputQuasi, List.mem_singleton] at hc
    subst hc
    rw [satisfiesIneq_goalIneq_iff]
    intro heq
    have h₁ := hant (.leIneq (.nom 2) (.neg (.dotDia (.nom 1))))
      (by simp [symmetricSubordOutputQuasi])
    have h₂ := hant (.leIneq (.nom 0) (.dotDia (.nom 2)))
      (by simp [symmetricSubordOutputQuasi])
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_neg,
      HybridFormula.truthSet_dotDia, Set.singleton_subset_iff, Set.mem_compl_iff,
      SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left] at h₁
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dotDia,
      Set.singleton_subset_iff, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left] at h₂
    exact h₁ (hsymm (J 1) (J 2) (heq ▸ h₂))

/-- Admissible-valuation correspondence for symmetry on any birelational Stone space `(X, R, R')`:
$a \prec b \Rightarrow \neg b \prec \neg a$ is admissibly valid iff $R$ is symmetric. -/
theorem admissiblyValidQuasi_symmetricSubord_iff_symm {X : Type w} [TopologicalSpace X]
    (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'] :
    AdmissiblyValidQuasi R R' symmetricSubordQuasi ↔
      ∀ w v : X, (v, w) ∈ R → (w, v) ∈ R :=
  (admissiblyValidQuasi_iff_arbitrarilyValidQuasi_of_topologicallyCorrect R R'
    ⟨[symmetricSubordOutputQuasi], symmetricSubordExecution,
      isTopologicallyCorrect_symmetricSubordExecution⟩).trans
    (arbitrarilyValidQuasi_symmetricSubord_iff_symm R R')

/-- Spatial canonicity of the symmetry quasi-inequality $a \prec b \Rightarrow \neg b \prec \neg a$
at every universe `w`. -/
theorem isCanonical_symmetricSubordQuasi :
    symmetricSubordQuasi.IsCanonical.{w} :=
  isCanonical_of_topologicallyCorrect_albaExecution
    ⟨[symmetricSubordOutputQuasi], symmetricSubordExecution,
      isTopologicallyCorrect_symmetricSubordExecution⟩

private lemma symmetricSubordQuasi_syntaxFlags :
    symmetricSubordQuasi.HasNoNominals ∧
      symmetricSubordQuasi.HasNoBlack ∧
      symmetricSubordQuasi.HasNoDotted := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    intro ineq hineq <;> rcases List.mem_singleton.mp hineq with rfl <;> exact ⟨trivial, trivial⟩

/-- Preservation of the symmetry quasi-inequality under canonical extensions of modal subordination
algebras at every universe `w`. -/
theorem preservedUnderCanonicalExtensions_symmetricSubordQuasi :
    symmetricSubordQuasi.PreservedUnderCanonicalExtensions.{w} :=
  (isCanonical_iff_preservedUnderCanonicalExtensions
    symmetricSubordQuasi_syntaxFlags.1
    symmetricSubordQuasi_syntaxFlags.2.1
    symmetricSubordQuasi_syntaxFlags.2.2).mp isCanonical_symmetricSubordQuasi

/-- Algebraic validity of `symmetricSubordQuasi` on `(B, ≺, ⋄)` coincides with
$\forall a, b \in B,\, (a \prec b \to b^{\mathrm{c}} \prec a^{\mathrm{c}})$. -/
theorem subord_contrapos_iff_algebraicallyValidQuasi {B : Type w} [BooleanAlgebra B]
    [Subordination B] [ModalOp B] :
    (∀ a b : B, Subordination.subord a b → Subordination.subord bᶜ aᶜ) ↔
      AlgebraicallyValidQuasi B symmetricSubordQuasi := by
  refine ⟨fun h v hant ineq hineq ↦ ?_, fun halg a b hab ↦ ?_⟩
  · rcases List.mem_singleton.mp hineq with rfl
    exact h (v false) (v true)
      (hant (.subordIneq (.var false) (.var true)) (by simp [symmetricSubordQuasi]))
  · let v : AlgebraicValuation B Bool := fun x ↦ cond x b a
    exact halg v (fun ineq hineq ↦ by rcases List.mem_singleton.mp hineq with rfl; exact hab)
      (.subordIneq (.neg (.var true)) (.neg (.var false))) (by simp [symmetricSubordQuasi])

/-- Section 10, Example 2(2) (lines 1917, 1939–1960): a modal subordination algebra `(B, ≺, ⋄)`
satisfies $a \prec b \Rightarrow \neg b \prec \neg a$ if and only if its dual subordination
relation `DualSpace.subordRel B` is symmetric. -/
theorem subord_contrapos_iff_symm_dualSpace {B : Type w} [BooleanAlgebra B] [Subordination B]
    [ModalOp B] [IsModalSubordinationAlgebra B] :
    (∀ a b : B, Subordination.subord a b → Subordination.subord bᶜ aᶜ) ↔
      ∀ w v : StoneSpectrum B,
        (v, w) ∈ DualSpace.subordRel B → (w, v) ∈ DualSpace.subordRel B := by
  rw [subord_contrapos_iff_algebraicallyValidQuasi,
    algebraicallyValidQuasi_iff_admissiblyValidQuasi_dualSpace
      symmetricSubordQuasi_syntaxFlags.1
      symmetricSubordQuasi_syntaxFlags.2.1
      symmetricSubordQuasi_syntaxFlags.2.2,
    admissiblyValidQuasi_symmetricSubord_iff_symm]

/-- Canonical-extension preservation of the symmetry axiom
$a \prec b \Rightarrow \neg b \prec \neg a$. -/
theorem subord_contrapos_canonicalExtension {B : Type w} {Bδ : Type w'}
    [BooleanAlgebra B] [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
    [CompleteBooleanAlgebra Bδ] (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb]
    (hsymm : ∀ a b : B, Subordination.subord a b → Subordination.subord bᶜ aᶜ) :
    ∀ u v : Bδ, SubordinationAlgebra.piSubord emb u v →
      SubordinationAlgebra.piSubord emb vᶜ uᶜ := by
  let _ : Subordination Bδ := SubordinationAlgebra.piSubordination emb
  let _ : ModalOp Bδ := SubordinationAlgebra.piModalOp emb
  exact subord_contrapos_iff_algebraicallyValidQuasi.mpr
    (algebraicallyValidQuasi_canonicalExtension_of_isCanonical
      symmetricSubordQuasi_syntaxFlags.1
      symmetricSubordQuasi_syntaxFlags.2.1
      symmetricSubordQuasi_syntaxFlags.2.2
      isCanonical_symmetricSubordQuasi emb
      (subord_contrapos_iff_algebraicallyValidQuasi.mp hsymm))

end Example2ReflexivityAndSymmetry

/-! ## Section 17, Example 3: Transitivity / Density $\Pi_2$-Statement (`[Sa16, Lemma 2.1.12]`) -/

section Example3TransitivityPi2

private lemma satisfiesExistsAdm_iff_of_topologicallyCorrect_stage2Trace
    {X : Type w} [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    {P N : Type*} (V : AdmissibleValuation X P) (J : NominalValuation X N)
    {es es' : ExistsStatement P N} (t : ExistsStage2Trace es es')
    (htc : t.IsTopologicallyCorrect) :
    SatisfiesExistsAdm R R' V J es.qVars es.body ↔
      SatisfiesExistsAdm R R' V J es'.qVars es'.body := by
  induction t generalizing V with
  | refl _ => exact Iff.rfl
  | nonAck h _ ih =>
    rw [ExistsStage2Trace.isTopologicallyCorrect_iff,
      ExistsStage2Trace.ackermannSystems_nonAck] at htc
    exact (satisfiesExistsAdm_iff_of_nonAckStep R R' V J h).trans
      (ih V (ExistsStage2Trace.isTopologicallyCorrect_iff.mpr htc))
  | @rightAck qVars qs body body' _ q θs rest hperm _ hr _ ih =>
    rw [ExistsStage2Trace.isTopologicallyCorrect_iff,
      ExistsStage2Trace.ackermannSystems_rightAck] at htc
    exact ((satisfiesExistsAdm_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsAdm_append_singleton_iff R R' V J qs q fun V' ↦
        (exists_admissible_iff_of_rightAckermannStep R R' V' J hr
          (htc body (by simp))).symm)).trans
      (ih V (ExistsStage2Trace.isTopologicallyCorrect_iff.mpr
        fun S hS ↦ htc S (by simp [hS])))
  | @leftAck qVars qs body body' _ q θs rest hperm _ hl _ ih =>
    rw [ExistsStage2Trace.isTopologicallyCorrect_iff,
      ExistsStage2Trace.ackermannSystems_leftAck] at htc
    exact ((satisfiesExistsAdm_of_perm_qVars R R' V J
        (hperm.trans (List.perm_append_singleton q qs).symm) body).trans
      (satisfiesExistsAdm_append_singleton_iff R R' V J qs q fun V' ↦
        (exists_admissible_iff_of_leftAckermannStep R R' V' J hl
          (htc body (by simp))).symm)).trans
      (ih V (ExistsStage2Trace.isTopologicallyCorrect_iff.mpr
        fun S hS ↦ htc S (by simp [hS])))

private lemma admissiblyValidPi2_iff_of_topologicallyCorrect_pi2AlbaExecution
    {X : Type w} [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R']
    {P N : Type*} {stmt : Pi2Statement P N} {outQuasis : List (QuasiInequality P N)}
    (exec : Pi2AlbaExecution stmt outQuasis) (htc : exec.IsTopologicallyCorrect) :
    AdmissiblyValidPi2 R R' stmt ↔
      ∀ q_out ∈ outQuasis, ∀ J : NominalValuation X N,
        @Sentence.Realize (birelLanguage P N) X (toBirelStructure R R' (fun _ ↦ ∅) J)
          (standardTranslationQuasi q_out) := by
  rw [Pi2AlbaExecution.isTopologicallyCorrect_iff] at htc
  have hmid : AdmissiblyValidPi2 R R' stmt ↔
      AdmissiblyValidQuasi R R' ⟨stmt.antecedents, exec.midBody⟩ := by
    rw [admissiblyValidPi2_iff]
    exact forall_congr' fun V ↦ forall_congr' fun J ↦ by
      rw [satisfiesPi2Adm_iff]
      exact imp_congr_right fun _ ↦
        (satisfiesExistsAdm_iff_of_stage1Reduces R R' V J exec.firstHalf.stage1).trans <|
          (satisfiesExistsAdm_iff_of_topologicallyCorrect_stage2Trace R R' V J
            exec.firstHalf.trace htc.1).trans
            (satisfiesExistsAdm_nil R R' V J exec.midBody)
  exact hmid.trans (admissiblyValidQuasi_iff_of_topologicallyCorrect_albaExecution R R'
    exec.secondHalf htc.2)

/-- The concrete transitivity $\Pi_2$-statement
$a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$ over `P = Fin 3`
(`0` for $a$, `1` for $b$, `2` for $c$) and `N = Fin 4` (`0` for $\nomi$, `1` for $\nomj$,
`2` for $\nomk_1$, `3` for $\nomk_2$). -/
def transitivityPi2Stmt : Pi2Statement (Fin 3) (Fin 4) :=
  ⟨[.subordIneq (.var 0) (.var 1)],
   ⟨[2], [.subordIneq (.var 0) (.var 2), .subordIneq (.var 2) (.var 1)]⟩⟩

/-- Definitional unfolding of `transitivityPi2Stmt`. -/
lemma transitivityPi2Stmt_def :
    transitivityPi2Stmt =
      ⟨[.subordIneq (.var 0) (.var 1)],
       ⟨[2], [.subordIneq (.var 0) (.var 2), .subordIneq (.var 2) (.var 1)]⟩⟩ := rfl

/-- Pure output quasi-inequality produced by $\mathsf{ALBA}^{\Pi_2}$ on `transitivityPi2Stmt`:
$\nomk_1 \le {\diamdot}\nomk_2 \mathbin{\&} \nomi \le {\diamdot}\nomk_1 \mathbin{\&}
{\diamdot}\nomk_2 \le \neg\nomj \Rightarrow \nomi \le \neg\nomj$. -/
def transitivityPi2OutputQuasi : QuasiInequality (Fin 3) (Fin 4) :=
  ⟨[.leIneq (.nom 2) (.dotDia (.nom 3)),
    .leIneq (.nom 0) (.dotDia (.nom 2)),
    .leIneq (.dotDia (.nom 3)) (.neg (.nom 1))],
   [goalIneq 0 1]⟩

/-- Definitional unfolding of `transitivityPi2OutputQuasi`. -/
lemma transitivityPi2OutputQuasi_def :
    transitivityPi2OutputQuasi =
      ⟨[.leIneq (.nom 2) (.dotDia (.nom 3)),
        .leIneq (.nom 0) (.dotDia (.nom 2)),
        .leIneq (.dotDia (.nom 3)) (.neg (.nom 1))],
       [goalIneq 0 1]⟩ := rfl

/-- First Half $\mathsf{ALBA}^{\Pi_2}$ execution on the existential consequent of
`transitivityPi2Stmt`, eliminating $c$ (`2 : Fin 3`) via right-handed Ackermann to produce
${\diamdot}{\diamdot}a \le b$ (Section 17, Example 3, lines 2422–2423). -/
noncomputable def transitivityPi2StmtFirstHalf :
    Pi2FirstHalfExecution transitivityPi2Stmt.existsPart
      [.leIneq (.dotDia (.dotDia (.var 0))) (.var 1)] where
  preprocessed :=
    ⟨[2], [.leIneq (.dotDia (.var 0)) (.var 2), .leIneq (.dotDia (.var 2)) (.var 1)]⟩
  stage1 := ExistsStage1Reduces.trans
    (ExistsStage1Reduces.single
      (ExistsStage1Step.rewriteSubord [2] [] [.subordIneq (.var 2) (.var 1)] (.var 0) (.var 2)))
    (ExistsStage1Reduces.single
      (ExistsStage1Step.rewriteSubord [2] [.leIneq (.dotDia (.var 0)) (.var 2)] []
        (.var 2) (.var 1)))
  preprocessed_allLe := by simp
  trace :=
    .rightAck (2 : Fin 3) [.dotDia (.var 0)] [.leIneq (.dotDia (.var 2)) (.var 1)]
      (List.Perm.refl _) (by simp)
      (rightAckermannStep_iff.mpr
        ⟨List.Perm.refl _, by simp, by simp, by simp [Inequality.subst_def]⟩)
      (.refl _)

/-- The First Half execution `transitivityPi2StmtFirstHalf` is topologically correct. -/
theorem isTopologicallyCorrect_transitivityPi2StmtFirstHalf :
    transitivityPi2StmtFirstHalf.trace.IsTopologicallyCorrect := by
  rw [ExistsStage2Trace.isTopologicallyCorrect_iff]
  intro S hS ineq hineq _
  dsimp only [transitivityPi2StmtFirstHalf] at hS
  rw [ExistsStage2Trace.ackermannSystems_rightAck,
    ExistsStage2Trace.ackermannSystems_refl, List.mem_singleton] at hS
  subst hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hineq
  rcases hineq with rfl | rfl <;> exact ⟨by simp, by simp⟩

/-- Second Half $\mathsf{ALBA}$ execution on the intermediate quasi-inequality
$a \prec b \Rightarrow {\diamdot}{\diamdot}a \le b$ (Section 17, Example 3, lines 2423–2428):
Stage 1 subordination rewriting, first approximation with nominals `0, 1`, two `dotDiaApprox`
steps introducing fresh `2, 3`, and two right-handed Ackermann steps eliminating `0` ($a$) and
`1` ($b$). -/
noncomputable def transitivityPi2SecondHalf :
    AlbaExecution true
      ⟨transitivityPi2Stmt.antecedents,
       [.leIneq (.dotDia (.dotDia (.var 0))) (.var 1)]⟩
      [transitivityPi2OutputQuasi] where
  preprocessed :=
    ⟨[.leIneq (.dotDia (.var (0 : Fin 3))) (.var 1)],
     [.leIneq (.dotDia (.dotDia (.var 0))) (.var 1)]⟩
  stage1 := Stage1Reduces.single
    (Stage1Step.rewriteSubordAnt [] [] (.var 0) (.var 1)
      [.leIneq (.dotDia (.dotDia (.var 0))) (.var 1)])
  preprocessed_allLe := by simp
  branches :=
    .cons
      { i₀ := 0
        i₁ := 1
        i₀_ne_i₁ := by decide
        i₀_fresh := by simp
        i₁_fresh := by simp
        reducedSystem :=
          [.leIneq (.nom 2) (.dotDia (.nom 3)),
           .leIneq (.nom 0) (.dotDia (.nom 2)),
           .leIneq (.dotDia (.nom 3)) (.neg (.nom 1))]
        trace :=
          .nonAck
            (.approx (.dotDiaApprox
              [.leIneq (.dotDia (.var (0 : Fin 3))) (.var 1)]
              [.leIneq (.var 1) (.neg (.nom 1))]
              0 2 0 1 (.dotDia (.var 0))
              (by simp)))
            (.nonAck
              (.approx (.dotDiaApprox
                [.leIneq (.dotDia (.var (0 : Fin 3))) (.var 1)]
                [.leIneq (.nom 0) (.dotDia (.nom 2)),
                 .leIneq (.var 1) (.neg (.nom 1))]
                2 3 0 1 (.var 0)
                (by simp)))
              (.rightAck (0 : Fin 3) [.nom 3]
                [.leIneq (.dotDia (.var (0 : Fin 3))) (.var 1),
                 .leIneq (.nom 2) (.dotDia (.nom 3)),
                 .leIneq (.nom 0) (.dotDia (.nom 2)),
                 .leIneq (.var 1) (.neg (.nom 1))]
                ⟨List.Perm.swap _ _ _, by simp, by simp, by simp [Inequality.subst_def]⟩
                (.rightAck (1 : Fin 3) [.dotDia (.nom 3)]
                  [.leIneq (.nom 2) (.dotDia (.nom 3)),
                   .leIneq (.nom 0) (.dotDia (.nom 2)),
                   .leIneq (.var 1) (.neg (.nom 1))]
                  ⟨List.Perm.refl _, by simp, by simp, by simp [Inequality.subst_def]⟩
                  (.refl _))))
        reduced_isPure := by simp }
      .nil
  outQuasis_eq := rfl

/-- Complete two-half $\mathsf{ALBA}^{\Pi_2}$ execution on
$a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$ (Section 17, Example 3,
lines 2421–2428). -/
noncomputable def transitivityPi2Execution :
    Pi2AlbaExecution transitivityPi2Stmt [transitivityPi2OutputQuasi] where
  midBody := [.leIneq (.dotDia (.dotDia (.var 0))) (.var 1)]
  firstHalf := transitivityPi2StmtFirstHalf
  secondHalf := transitivityPi2SecondHalf

/-- The complete two-half $\mathsf{ALBA}^{\Pi_2}$ execution `transitivityPi2Execution` is
topologically correct. -/
theorem isTopologicallyCorrect_transitivityPi2Execution :
    transitivityPi2Execution.IsTopologicallyCorrect := by
  rw [Pi2AlbaExecution.isTopologicallyCorrect_iff]
  refine ⟨isTopologicallyCorrect_transitivityPi2StmtFirstHalf, ?_⟩
  intro S hS ineq hineq hnp
  change S ∈ [
    [.leIneq (.dotDia (.var (0 : Fin 3))) (.var 1),
     .leIneq (.nom 3) (.var 0),
     .leIneq (.nom 2) (.dotDia (.nom 3)),
     .leIneq (.nom 0) (.dotDia (.nom 2)),
     .leIneq (.var 1) (.neg (.nom 1))],
    [.leIneq (.dotDia (.nom 3)) (.var 1),
     .leIneq (.nom 2) (.dotDia (.nom 3)),
     .leIneq (.nom 0) (.dotDia (.nom 2)),
     .leIneq (.var 1) (.neg (.nom 1))] ] at hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hineq
  · rcases hineq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · exact absurd (by simp) hnp
    · exact absurd (by simp) hnp
    · exact ⟨by simp, by simp⟩
  · rcases hineq with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by simp⟩
    · exact absurd (by simp) hnp
    · exact absurd (by simp) hnp
    · exact ⟨by simp, by simp⟩

private lemma transitivityPi2OutputQuasi_realize_iff {X : Type w} (R R' : SetRel X X) :
    (∀ q_out ∈ [transitivityPi2OutputQuasi], ∀ J : NominalValuation X (Fin 4),
      @Sentence.Realize (birelLanguage (Fin 3) (Fin 4)) X (toBirelStructure R R' (fun _ ↦ ∅) J)
        (standardTranslationQuasi q_out)) ↔
      ∀ w v u : X, (w, v) ∈ R → (v, u) ∈ R → (w, u) ∈ R := by
  simp only [List.mem_singleton, forall_eq, ← satisfiesQuasi_iff_realize_standardTranslationQuasi]
  refine ⟨fun h w v u hwv hvu ↦ ?_, fun htrans J hant _ hc ↦ ?_⟩
  · by_contra hwu
    let J : NominalValuation X (Fin 4) := fun n ↦
      match n with
      | ⟨0, _⟩ => u
      | ⟨1, _⟩ => u
      | ⟨2, _⟩ => v
      | ⟨3, _⟩ => w
    have hant : SatisfiesMetaConj R R' (fun _ ↦ ∅) J
        transitivityPi2OutputQuasi.antecedents := by
      intro ineq hineq
      simp only [transitivityPi2OutputQuasi, List.mem_cons, List.not_mem_nil, or_false] at hineq
      rcases hineq with rfl | rfl | rfl
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dotDia,
          Set.singleton_subset_iff, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left]
        exact hwv
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dotDia,
          Set.singleton_subset_iff, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left]
        exact hvu
      · simp only [satisfiesIneq_def, HybridFormula.truthSet_dotDia, HybridFormula.truthSet_nom,
          HybridFormula.truthSet_neg, Set.subset_compl_singleton_iff, SetRel.mem_image,
          Set.mem_singleton_iff, exists_eq_left]
        exact hwu
    have hgoal := h J hant _ (List.mem_singleton.mpr rfl)
    rw [satisfiesIneq_goalIneq_iff] at hgoal
    exact hgoal rfl
  · simp only [transitivityPi2OutputQuasi, List.mem_singleton] at hc
    subst hc
    rw [satisfiesIneq_goalIneq_iff]
    intro heq
    have h₁ := hant (.leIneq (.nom 2) (.dotDia (.nom 3))) (by simp [transitivityPi2OutputQuasi])
    have h₂ := hant (.leIneq (.nom 0) (.dotDia (.nom 2))) (by simp [transitivityPi2OutputQuasi])
    have h₃ := hant (.leIneq (.dotDia (.nom 3)) (.neg (.nom 1)))
      (by simp [transitivityPi2OutputQuasi])
    simp only [satisfiesIneq_def, HybridFormula.truthSet_nom, HybridFormula.truthSet_dotDia,
      Set.singleton_subset_iff, SetRel.mem_image, Set.mem_singleton_iff, exists_eq_left] at h₁ h₂
    simp only [satisfiesIneq_def, HybridFormula.truthSet_dotDia, HybridFormula.truthSet_nom,
      HybridFormula.truthSet_neg, Set.subset_compl_singleton_iff, SetRel.mem_image,
      Set.mem_singleton_iff, exists_eq_left] at h₃
    exact h₃ (htrans (J 3) (J 2) (J 1) h₁ (heq ▸ h₂))

/-- Arbitrary-valuation correspondence for the transitivity $\Pi_2$-statement on any birelational
frame `(X, R, R')`: $a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$ is
arbitrarily valid iff $R$ is transitive. -/
theorem arbitrarilyValidPi2_transitivity_iff_trans {X : Type w} (R R' : SetRel X X) :
    ArbitrarilyValidPi2 R R' transitivityPi2Stmt ↔
      ∀ w v u : X, (w, v) ∈ R → (v, u) ∈ R → (w, u) ∈ R :=
  (pi2Alba_soundness R R' transitivityPi2Execution).trans
    (transitivityPi2OutputQuasi_realize_iff R R')

/-- Admissible-valuation correspondence for the transitivity $\Pi_2$-statement on any birelational
Stone space `(X, R, R')`: $a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$
is admissibly valid iff $R$ is transitive. -/
theorem admissiblyValidPi2_transitivity_iff_trans {X : Type w} [TopologicalSpace X]
    (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'] :
    AdmissiblyValidPi2 R R' transitivityPi2Stmt ↔
      ∀ w v u : X, (w, v) ∈ R → (v, u) ∈ R → (w, u) ∈ R :=
  (admissiblyValidPi2_iff_of_topologicallyCorrect_pi2AlbaExecution R R'
    transitivityPi2Execution isTopologicallyCorrect_transitivityPi2Execution).trans
    (transitivityPi2OutputQuasi_realize_iff R R')

/-- Spatial canonicity of the transitivity $\Pi_2$-statement: on every birelational Stone space
`(X, R, R')`, admissible validity implies arbitrary validity. -/
theorem isCanonical_transitivityPi2Stmt :
    ∀ (X : Type w) [TopologicalSpace X] (R R' : SetRel X X) [IsBirelationalStoneSpace X R R'],
      AdmissiblyValidPi2 R R' transitivityPi2Stmt →
        ArbitrarilyValidPi2 R R' transitivityPi2Stmt :=
  fun _ _ R R' _ hadm ↦
    (arbitrarilyValidPi2_transitivity_iff_trans R R').mpr
      ((admissiblyValidPi2_transitivity_iff_trans R R').mp hadm)

private lemma subord_dense_iff_admissiblyValidPi2_dualSpace {B : Type w} [BooleanAlgebra B]
    [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B] :
    (∀ a b : B, Subordination.subord a b →
        ∃ c : B, Subordination.subord a c ∧ Subordination.subord c b) ↔
      AdmissiblyValidPi2 (DualSpace.subordRel B) (DualSpace.modalRel B) transitivityPi2Stmt := by
  rw [admissiblyValidPi2_iff]
  by_cases hnt : Nontrivial B
  · obtain ⟨x₀⟩ : Nonempty (StoneSpectrum B) := StoneSpectrum.nonempty_iff_nontrivial.mpr hnt
    let e := StoneSpectrum.clopensOrderIso B
    refine ⟨fun hdense V J ↦ ?_, fun hadm a b hab ↦ ?_⟩
    · rw [satisfiesPi2Adm_iff]
      intro hant
      have hab_clop : SubordinationAlgebra.clopenSubord (DualSpace.subordRel B) (V 0) (V 1) :=
        hant (.subordIneq (.var 0) (.var 1)) (by simp [transitivityPi2Stmt])
      have hab : Subordination.subord (e.symm (V 0)) (e.symm (V 1)) := by
        rw [SubordinationAlgebra.subord_iff_clopenSubord]
        simpa [e] using hab_clop
      obtain ⟨c, hac, hcb⟩ := hdense (e.symm (V 0)) (e.symm (V 1)) hab
      rw [transitivityPi2Stmt, satisfiesExistsAdm_cons]
      refine ⟨e c, ?_⟩
      rw [satisfiesExistsAdm_nil]
      intro ineq hineq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hineq
      rcases hineq with rfl | rfl
      · have h := (SubordinationAlgebra.subord_iff_clopenSubord (B := B)).mp hac
        have hne : (0 : Fin 3) ≠ 2 := by decide
        simpa [e, satisfiesIneq_def, updateAdmissible_ne _ hne] using h
      · have h := (SubordinationAlgebra.subord_iff_clopenSubord (B := B)).mp hcb
        have hne : (1 : Fin 3) ≠ 2 := by decide
        simpa [e, satisfiesIneq_def, updateAdmissible_ne _ hne] using h
    · let V : AdmissibleValuation (StoneSpectrum B) (Fin 3) := fun n ↦
        match n with
        | ⟨0, _⟩ => e a
        | ⟨1, _⟩ => e b
        | ⟨2, _⟩ => ⊥
      have hant : SatisfiesMetaConj (DualSpace.subordRel B) (DualSpace.modalRel B)
          V.toArbitrary (fun _ ↦ x₀) transitivityPi2Stmt.antecedents := by
        intro ineq hineq
        rcases List.mem_singleton.mp hineq with rfl
        exact (SubordinationAlgebra.subord_iff_clopenSubord (B := B)).mp hab
      have hsat := (satisfiesPi2Adm_iff ..).mp (hadm V (fun _ ↦ x₀)) hant
      rw [transitivityPi2Stmt, satisfiesExistsAdm_cons] at hsat
      obtain ⟨C, hC⟩ := hsat
      rw [satisfiesExistsAdm_nil] at hC
      have h₁ : SubordinationAlgebra.clopenSubord (DualSpace.subordRel B) (e a) C := by
        have h := hC (.subordIneq (.var 0) (.var 2)) (by simp)
        have hne : (0 : Fin 3) ≠ 2 := by decide
        simpa [V, satisfiesIneq_def, updateAdmissible_ne _ hne] using h
      have h₂ : SubordinationAlgebra.clopenSubord (DualSpace.subordRel B) C (e b) := by
        have h := hC (.subordIneq (.var 2) (.var 1)) (by simp)
        have hne : (1 : Fin 3) ≠ 2 := by decide
        simpa [V, satisfiesIneq_def, updateAdmissible_ne _ hne] using h
      refine ⟨e.symm C, ?_, ?_⟩
      · rw [SubordinationAlgebra.subord_iff_clopenSubord]
        simpa [e] using h₁
      · rw [SubordinationAlgebra.subord_iff_clopenSubord]
        simpa [e] using h₂
  · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
    have hEmpty : IsEmpty (StoneSpectrum B) :=
      not_nonempty_iff.mp (mt StoneSpectrum.nonempty_iff_nontrivial.mp hnt)
    refine iff_of_true (fun a b hab ↦ ⟨a, Subsingleton.elim b a ▸ hab, hab⟩) fun _ _ ↦ ?_
    rw [satisfiesPi2Adm_iff]
    intro _
    rw [transitivityPi2Stmt, satisfiesExistsAdm_cons]
    refine ⟨⊥, ?_⟩
    rw [satisfiesExistsAdm_nil]
    intro ineq hineq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hineq
    rcases hineq with rfl | rfl <;> exact fun x _ ↦ hEmpty.elim x

/-- Section 17, Example 3 (lines 2409–2432): a modal subordination algebra `(B, ≺, ⋄)` satisfies
density $a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$ if and only if its
dual subordination relation `DualSpace.subordRel B` is transitive. -/
theorem subord_dense_iff_trans_dualSpace {B : Type w} [BooleanAlgebra B] [Subordination B]
    [ModalOp B] [IsModalSubordinationAlgebra B] :
    (∀ a b : B, Subordination.subord a b →
        ∃ c : B, Subordination.subord a c ∧ Subordination.subord c b) ↔
      ∀ w v u : StoneSpectrum B,
        (w, v) ∈ DualSpace.subordRel B → (v, u) ∈ DualSpace.subordRel B →
          (w, u) ∈ DualSpace.subordRel B :=
  subord_dense_iff_admissiblyValidPi2_dualSpace.trans
    (admissiblyValidPi2_transitivity_iff_trans (DualSpace.subordRel B) (DualSpace.modalRel B))

/-- Canonical-extension preservation of the density $\Pi_2$-statement: if `(B, ≺, ⋄)` satisfies
$a \prec b \Rightarrow \exists c\,(a \prec c \mathbin{\&} c \prec b)$, then so does every
canonical extension `(Bδ, piSubord emb, piDia emb)`. -/
theorem subord_dense_canonicalExtension {B : Type w} {Bδ : Type w'}
    [BooleanAlgebra B] [Subordination B] [ModalOp B] [IsModalSubordinationAlgebra B]
    [CompleteBooleanAlgebra Bδ] (emb : BoundedLatticeHom B Bδ)
    [CanExt.IsCanonicalExtension emb]
    (hdense : ∀ a b : B, Subordination.subord a b →
      ∃ c : B, Subordination.subord a c ∧ Subordination.subord c b) :
    ∀ u v : Bδ, SubordinationAlgebra.piSubord emb u v →
      ∃ c : Bδ, SubordinationAlgebra.piSubord emb u c ∧ SubordinationAlgebra.piSubord emb c v := by
  have htrans := subord_dense_iff_trans_dualSpace.mp hdense
  intro u v huv
  rw [SubordinationAlgebra.piSubord_iff_circSubord_stoneSetOrderIso_symm emb] at huv
  let U := (CanExt.stoneSetOrderIso emb).symm u
  let V := (CanExt.stoneSetOrderIso emb).symm v
  refine ⟨CanExt.stoneSetOrderIso emb ((DualSpace.subordRel B).image U), ?_, ?_⟩
  · rw [SubordinationAlgebra.piSubord_iff_circSubord_stoneSetOrderIso_symm emb,
      OrderIso.symm_apply_apply]
    exact subset_rfl
  · rw [SubordinationAlgebra.piSubord_iff_circSubord_stoneSetOrderIso_symm emb,
      OrderIso.symm_apply_apply]
    intro x hx
    obtain ⟨y, hy, hyx⟩ := SetRel.mem_image.mp hx
    obtain ⟨z, hz, hzy⟩ := SetRel.mem_image.mp hy
    exact huv (SetRel.mem_image.mpr ⟨z, hz, htrans z y x hzy hyx⟩)

end Example3TransitivityPi2

end Papers.arxiv_2206_05509.ModalSubord
