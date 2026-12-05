module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.PrincipalMinors

/-!
# Generalized Matchings and Bapat–Grossman–Kulkarni Decomposition (Lemmas 3.1 and 3.2)

Formalizes the non-singular substructure and (quasi-)generalized matching definitions from
Section 3 of `arXiv:2207.07214`, proves Lemmas 3.1 and 3.2 characterizing generalized matchings
by their connected components, and constructs the canonical component-preserving bijection
`matchingVertexEquiv` between `V₁` and `V₂` together with its permutation sign `matchingSign`.

## Main declarations

- `IsNonsingularSubstructureI`, `IsNonsingularSubstructureII`,
  `isNonsingularSubstructureI_iff`, `isNonsingularSubstructureII_iff`
- `IsGeneralizedMatchingI`, `IsGeneralizedMatchingII`,
  `isGeneralizedMatchingI_iff_isSubstructureI`, `isGeneralizedMatchingII_iff_isSubstructureII`
- `IsMatchingTreeComp`, `IsCommonSubstructureIComp`, `IsCommonSubstructureIIComp`,
  `IsMatchingComponents`
- `isGeneralizedMatchingI_iff_components` (Lemma 3.1),
  `isGeneralizedMatchingII_iff_components` (Lemma 3.2)
- `matchingVertexEquiv`, `matchingSign`, `matchingTreeVertexU`, `matchingTreeVertexV`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Section 3 definitions (lines 471–473): `IsNonsingularSubstructureI`,
    `IsNonsingularSubstructureII`, `IsGeneralizedMatchingI`, `IsGeneralizedMatchingII`.
  - Lemma 3.1 (lines 477–478): `isGeneralizedMatchingI_iff_components`.
  - Lemma 3.2 (lines 479–480): `isGeneralizedMatchingII_iff_components`.

## Formalization Notes

None for Lemmas 3.1 and 3.2. (Note that lines 471 and 473 write `S[V₁, E₁] S[V₂, E₁]*` and
`T[V₁, E₁] T[V₂, E₁]*` where `E` is the full edge set; the matrix factorizations over `E` are
proved in `Incidence.lean` and used for Cauchy–Binet in `NonPrincipalMinors.lean`.)
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Non-Singular Substructures and Generalized Matchings -/

section MatchingDefs

variable {V : Type*} [Fintype V]

/-- Substructure `𝕊(V', E')` is non-singular relative to `V'` (Section 3, line 471):
`E' ⊆ E(X)`, `|V'| = |E'|`, and `det S[V', E'] ≠ 0` for every `S` satisfying `IsIncidenceS X S`. -/
def IsNonsingularSubstructureI (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V' : Finset V) (E' : Finset (Sym2 V)) : Prop :=
  ∃ hsub : E' ⊆ X.underlyingGraph.edgeFinset,
    V'.card = E'.card ∧
    ∀ (S : Matrix V X.underlyingGraph.edgeFinset ℂ), IsIncidenceS X S →
      ∀ (eV : Fin V'.card ≃ V') (eE : Fin V'.card ≃ E'),
        (Matrix.of fun i j : Fin V'.card ↦ S (eV i).1 ⟨(eE j).1, hsub (eE j).2⟩).det ≠ 0

/-- Substructure `𝕋(V', E')` is non-singular relative to `V'` (Section 3, line 473):
`E' ⊆ E(X)`, `|V'| = |E'|`, and `det T[V', E'] ≠ 0` for every `Tmat` satisfying
`IsIncidenceT X Tmat`. -/
def IsNonsingularSubstructureII (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V' : Finset V) (E' : Finset (Sym2 V)) : Prop :=
  ∃ hsub : E' ⊆ X.underlyingGraph.edgeFinset,
    V'.card = E'.card ∧
    ∀ (Tmat : Matrix V X.underlyingGraph.edgeFinset ℂ), IsIncidenceT X Tmat →
      ∀ (eV : Fin V'.card ≃ V') (eE : Fin V'.card ≃ E'),
        (Matrix.of fun i j : Fin V'.card ↦ Tmat (eV i).1 ⟨(eE j).1, hsub (eE j).2⟩).det ≠ 0

private lemma phi_weight_pos (a b : ℕ) :
    0 < (Real.sqrt 3) ^ a * (2 : ℝ) ^ b :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) a) (pow_pos (by norm_num) b)

/-- `IsNonsingularSubstructureI X V' E'` is equivalent to `IsSubstructureI X V' E'`. -/
theorem isNonsingularSubstructureI_iff (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V' : Finset V) (E' : Finset (Sym2 V)) :
    IsNonsingularSubstructureI X V' E' ↔ IsSubstructureI X V' E' := by
  classical
  constructor
  · rintro ⟨hsub, hcard, hdet⟩
    obtain ⟨o⟩ := DigonOrientation.nonempty X
    let eV : Fin V'.card ≃ V' := (Fintype.equivFinOfCardEq (Fintype.card_coe V')).symm
    let eE : Fin V'.card ≃ E' :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe E').trans hcard.symm)).symm
    have hnz : (Matrix.of fun i j : Fin V'.card ↦
        incidenceS X o (eV i).1 ⟨(eE j).1, hsub (eE j).2⟩).det ≠ 0 :=
      hdet (incidenceS X o) (isIncidenceS_incidenceS X o) eV eE
    have hnorm :=
      norm_det_isIncidenceS_substructure X (isIncidenceS_incidenceS X o) V' E' hsub eV eE
    by_contra hnot
    simp only [hnot, ↓reduceIte, norm_eq_zero] at hnorm
    exact hnz hnorm
  · intro hSI
    have hsub : E' ⊆ X.underlyingGraph.edgeFinset := ((isSubstructureI_iff X V' E').mp hSI).1
    refine ⟨hsub, isSubstructureI_card_eq X hSI, fun S hS eV eE hzero ↦ ?_⟩
    have hnorm := norm_det_isIncidenceS_substructure X hS V' E' hsub eV eE
    simp only [hSI, ↓reduceIte, hzero, norm_zero] at hnorm
    exact (phi_weight_pos _ _).ne hnorm

/-- `IsNonsingularSubstructureII X V' E'` is equivalent to `IsSubstructureII X V' E'`. -/
theorem isNonsingularSubstructureII_iff (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V' : Finset V) (E' : Finset (Sym2 V)) :
    IsNonsingularSubstructureII X V' E' ↔ IsSubstructureII X V' E' := by
  classical
  constructor
  · rintro ⟨hsub, hcard, hdet⟩
    let eV : Fin V'.card ≃ V' := (Fintype.equivFinOfCardEq (Fintype.card_coe V')).symm
    let eE : Fin V'.card ≃ E' :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe E').trans hcard.symm)).symm
    have hnz : (Matrix.of fun i j : Fin V'.card ↦
        incidenceT X (eV i).1 ⟨(eE j).1, hsub (eE j).2⟩).det ≠ 0 :=
      hdet (incidenceT X) (isIncidenceT_incidenceT X) eV eE
    have hnorm :=
      norm_det_isIncidenceT_substructure X (isIncidenceT_incidenceT X) V' E' hsub eV eE
    by_contra hnot
    simp only [hnot, ↓reduceIte, norm_eq_zero] at hnorm
    exact hnz hnorm
  · intro hSII
    have hsub : E' ⊆ X.underlyingGraph.edgeFinset := ((isSubstructureII_iff X V' E').mp hSII).1
    refine ⟨hsub, isSubstructureII_card_eq X hSII, fun Tmat hTmat eV eE hzero ↦ ?_⟩
    have hnorm := norm_det_isIncidenceT_substructure X hTmat V' E' hsub eV eE
    simp only [hSII, ↓reduceIte, hzero, norm_zero] at hnorm
    exact (phi_weight_pos _ _).ne hnorm

/-- Generalized matching between `V₁` and `V₂` (`𝕊(V₁ ∪ V₂, E₁)` non-singular relative to `V₁`
and `V₂`, Section 3, line 471). -/
def IsGeneralizedMatchingI (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) : Prop :=
  IsNonsingularSubstructureI X V₁ E₁ ∧ IsNonsingularSubstructureI X V₂ E₁

/-- Quasi-generalized matching between `V₁` and `V₂` (`𝕋(V₁ ∪ V₂, E₁)` non-singular relative to
`V₁` and `V₂`, Section 3, line 473). -/
def IsGeneralizedMatchingII (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) : Prop :=
  IsNonsingularSubstructureII X V₁ E₁ ∧ IsNonsingularSubstructureII X V₂ E₁

/-- `IsGeneralizedMatchingI X V₁ V₂ E₁` holds iff `E₁` is `SI` relative to both `V₁` and `V₂`. -/
theorem isGeneralizedMatchingI_iff_isSubstructureI (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) :
    IsGeneralizedMatchingI X V₁ V₂ E₁ ↔ IsSubstructureI X V₁ E₁ ∧ IsSubstructureI X V₂ E₁ := by
  rw [IsGeneralizedMatchingI, isNonsingularSubstructureI_iff, isNonsingularSubstructureI_iff]

/-- `IsGeneralizedMatchingII X V₁ V₂ E₁` holds iff `E₁` is `SII` relative to both `V₁` and `V₂`. -/
theorem isGeneralizedMatchingII_iff_isSubstructureII (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) :
    IsGeneralizedMatchingII X V₁ V₂ E₁ ↔ IsSubstructureII X V₁ E₁ ∧ IsSubstructureII X V₂ E₁ := by
  rw [IsGeneralizedMatchingII, isNonsingularSubstructureII_iff, isNonsingularSubstructureII_iff]

/-- Finset of all generalized matchings `E₁ ⊆ E(X)` between `V₁` and `V₂` for `L(M_G)`. -/
noncomputable def generalizedMatchingIFinset (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ V₂ : Finset V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact X.underlyingGraph.edgeFinset.powerset.filter (fun E₁ ↦ IsGeneralizedMatchingI X V₁ V₂ E₁)

/-- Membership characterization of `generalizedMatchingIFinset`. -/
@[simp] theorem mem_generalizedMatchingIFinset (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) :
    E₁ ∈ generalizedMatchingIFinset X V₁ V₂ ↔ IsGeneralizedMatchingI X V₁ V₂ E₁ := by
  classical
  unfold generalizedMatchingIFinset
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    have hSI := (isGeneralizedMatchingI_iff_isSubstructureI X V₁ V₂ E₁).mp h
    exact ⟨((isSubstructureI_iff X V₁ E₁).mp hSI.1).1, h⟩

/-- Finset of all quasi-generalized matchings `E₁ ⊆ E(X)` between `V₁` and `V₂` for `Q(M_G)`. -/
noncomputable def generalizedMatchingIIFinset (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ V₂ : Finset V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact X.underlyingGraph.edgeFinset.powerset.filter (fun E₁ ↦ IsGeneralizedMatchingII X V₁ V₂ E₁)

/-- Membership characterization of `generalizedMatchingIIFinset`. -/
@[simp] theorem mem_generalizedMatchingIIFinset (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) :
    E₁ ∈ generalizedMatchingIIFinset X V₁ V₂ ↔ IsGeneralizedMatchingII X V₁ V₂ E₁ := by
  classical
  unfold generalizedMatchingIIFinset
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    have hSII := (isGeneralizedMatchingII_iff_isSubstructureII X V₁ V₂ E₁).mp h
    exact ⟨((isSubstructureII_iff X V₁ E₁).mp hSII.1).1, h⟩

end MatchingDefs

/-! ### 2. Component Characterization: Lemmas 3.1 and 3.2 -/

section Lemmas31And32

variable {V : Type*} [DecidableEq V]

/-- Component `c` of `edgeSubgraph X E₁` is a matching tree between `V₁` and `V₂`:
its induced graph is a tree, all its vertices lie in `V₁ ∪ V₂`, and it contains a unique vertex
in `V₁ \ V₂` and a unique vertex in `V₂ \ V₁`. -/
def IsMatchingTreeComp (X : MixedGraph V) (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : Prop :=
  (compGraph X E₁ c).IsTree ∧
  (∀ w : c.supp, w.1 ∈ V₁ ∪ V₂) ∧
  (∃! u : c.supp, u.1 ∈ V₁ \ V₂) ∧
  (∃! v : c.supp, v.1 ∈ V₂ \ V₁)

/-- Component `c` of `edgeSubgraph X E₁` is a common `SI` component supported on `V₁ ∩ V₂`:
either a rootless tree relative to `V₁ ∩ V₂` whose remaining vertices inside `V₁ ∪ V₂` all lie in
`V₁ ∩ V₂` (equivalently its unique root lies outside `V₁ ∪ V₂`), or a unicyclic component in
`V₁ ∩ V₂` avoiding `Φ₄`. -/
def IsCommonSubstructureIComp [Fintype V] (X : MixedGraph V) [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : Prop :=
  (IsRootlessTreeComp X (V₁ ∩ V₂) E₁ c ∧ ∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) ∨
  (IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∧
    ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
      walkPhiClass X (compWalkMap X E₁ c p) ≠ .phi4)

/-- Component `c` of `edgeSubgraph X E₁` is a common `SII` component supported on `V₁ ∩ V₂`:
either a rootless tree relative to `V₁ ∩ V₂` with root outside `V₁ ∪ V₂`, or a unicyclic
component in `V₁ ∩ V₂` avoiding `Ψ₄`. -/
def IsCommonSubstructureIIComp [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) : Prop :=
  (IsRootlessTreeComp X (V₁ ∩ V₂) E₁ c ∧ ∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) ∨
  (IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∧
    ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
      walkPsiClass X (compWalkMap X E₁ c p) ≠ .psi4)

/-- Structural component partition condition shared by generalized and quasi-generalized matchings:
every component is either a tree with root outside `V₁ ∪ V₂` and all other vertices in `V₁ ∩ V₂`,
a unicyclic component inside `V₁ ∩ V₂`, or a matching tree between `V₁ \ V₂` and `V₂ \ V₁`. -/
def IsMatchingComponents [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) : Prop :=
  E₁ ⊆ X.underlyingGraph.edgeFinset ∧
  ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
    (IsRootlessTreeComp X (V₁ ∩ V₂) E₁ c ∧ ∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) ∨
    IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∨
    IsMatchingTreeComp X V₁ V₂ E₁ c

theorem isMatchingTreeComp_iff (X : MixedGraph V) (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    IsMatchingTreeComp X V₁ V₂ E₁ c ↔
      (compGraph X E₁ c).IsTree ∧
      (∀ w : c.supp, w.1 ∈ V₁ ∪ V₂) ∧
      (∃! u : c.supp, u.1 ∈ V₁ \ V₂) ∧
      (∃! v : c.supp, v.1 ∈ V₂ \ V₁) := by rfl

theorem IsMatchingTreeComp.isTree {X : MixedGraph V} {V₁ V₂ : Finset V} {E₁ : Finset (Sym2 V)}
    {c : (edgeSubgraph X E₁).ConnectedComponent}
    (h : IsMatchingTreeComp X V₁ V₂ E₁ c) : (compGraph X E₁ c).IsTree := h.1

theorem IsMatchingTreeComp.mem_union {X : MixedGraph V} {V₁ V₂ : Finset V}
    {E₁ : Finset (Sym2 V)} {c : (edgeSubgraph X E₁).ConnectedComponent}
    (h : IsMatchingTreeComp X V₁ V₂ E₁ c) (w : c.supp) : w.1 ∈ V₁ ∪ V₂ := h.2.1 w

theorem isCommonSubstructureIComp_iff [Fintype V] (X : MixedGraph V) [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    IsCommonSubstructureIComp X V₁ V₂ E₁ c ↔
      (IsRootlessTreeComp X (V₁ ∩ V₂) E₁ c ∧ ∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) ∨
      (IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∧
        ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
          walkPhiClass X (compWalkMap X E₁ c p) ≠ .phi4) := by rfl

theorem isCommonSubstructureIIComp_iff [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    IsCommonSubstructureIIComp X V₁ V₂ E₁ c ↔
      (IsRootlessTreeComp X (V₁ ∩ V₂) E₁ c ∧ ∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) ∨
      (IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∧
        ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
          walkPsiClass X (compWalkMap X E₁ c p) ≠ .psi4) := by rfl

theorem isMatchingComponents_iff [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) :
    IsMatchingComponents X V₁ V₂ E₁ ↔
      E₁ ⊆ X.underlyingGraph.edgeFinset ∧
      ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        (IsRootlessTreeComp X (V₁ ∩ V₂) E₁ c ∧ ∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) ∨
        IsUnicyclicComp X (V₁ ∩ V₂) E₁ c ∨
        IsMatchingTreeComp X V₁ V₂ E₁ c := by rfl

theorem IsMatchingComponents.subset [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V₁ V₂ : Finset V} {E₁ : Finset (Sym2 V)}
    (h : IsMatchingComponents X V₁ V₂ E₁) : E₁ ⊆ X.underlyingGraph.edgeFinset := h.1

private lemma tree_pair_iff_matchingOrCommon (X : MixedGraph V)
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    (IsRootlessTreeComp X V₁ E₁ c ∧ IsRootlessTreeComp X V₂ E₁ c) ↔
      ((IsRootlessTreeComp X (V₁ ∩ V₂) E₁ c ∧ ∀ w : c.supp, w.1 ∈ V₁ ∪ V₂ → w.1 ∈ V₁ ∩ V₂) ∨
        IsMatchingTreeComp X V₁ V₂ E₁ c) := by
  classical
  rw [isRootlessTreeComp_iff, isRootlessTreeComp_iff, isRootlessTreeComp_iff]
  constructor
  · rintro ⟨⟨hT, r₁, hr₁, huniq₁⟩, ⟨_, r₂, hr₂, huniq₂⟩⟩
    by_cases hreq : r₁ = r₂
    · subst hreq
      left
      have hnot : r₁.1 ∉ V₁ ∩ V₂ := fun hm ↦ hr₁ (Finset.mem_inter.mp hm).1
      have huniq : ∀ y : c.supp, y.1 ∉ V₁ ∩ V₂ → y = r₁ := fun y hy ↦ by
        rw [Finset.mem_inter, not_and_or] at hy
        rcases hy with hy1 | hy2
        · exact huniq₁ y hy1
        · exact huniq₂ y hy2
      refine ⟨⟨hT, ⟨r₁, hnot, huniq⟩⟩, fun w hw ↦ by_contra fun hnot_inter ↦ ?_⟩
      have hwr := huniq w hnot_inter
      subst hwr
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact hr₁ h1
      · exact hr₂ h2
    · right
      have hr₁_in : r₁.1 ∈ V₂ \ V₁ :=
        Finset.mem_sdiff.mpr ⟨by_contra fun h2 ↦ hreq (huniq₂ r₁ h2), hr₁⟩
      have hr₂_in : r₂.1 ∈ V₁ \ V₂ :=
        Finset.mem_sdiff.mpr ⟨by_contra fun h1 ↦ hreq (huniq₁ r₂ h1).symm, hr₂⟩
      refine ⟨hT, fun w ↦ ?_, ⟨r₂, hr₂_in, fun y hy ↦ huniq₂ y (Finset.mem_sdiff.mp hy).2⟩,
        ⟨r₁, hr₁_in, fun y hy ↦ huniq₁ y (Finset.mem_sdiff.mp hy).2⟩⟩
      by_cases hw1 : w.1 ∈ V₁
      · exact Finset.mem_union_left _ hw1
      · have hwr : w = r₁ := huniq₁ w hw1
        rw [hwr]
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hr₁_in).1
  · rintro (⟨⟨hT, r, hrnot, huniq⟩, hunion⟩ | ⟨hT, hunion, ⟨u, hu, hu_uniq⟩, ⟨v, hv, hv_uniq⟩⟩)
    · have hrnot1 : r.1 ∉ V₁ := fun hr1 ↦ hrnot (hunion r (Finset.mem_union_left _ hr1))
      have hrnot2 : r.1 ∉ V₂ := fun hr2 ↦ hrnot (hunion r (Finset.mem_union_right _ hr2))
      have h1 : ∀ y : c.supp, y.1 ∉ V₁ → y = r := fun y hy ↦
        huniq y (fun hm ↦ hy (Finset.mem_inter.mp hm).1)
      have h2 : ∀ y : c.supp, y.1 ∉ V₂ → y = r := fun y hy ↦
        huniq y (fun hm ↦ hy (Finset.mem_inter.mp hm).2)
      exact ⟨⟨hT, ⟨r, hrnot1, h1⟩⟩, ⟨hT, ⟨r, hrnot2, h2⟩⟩⟩
    · have hvnot1 : v.1 ∉ V₁ := (Finset.mem_sdiff.mp hv).2
      have hunot2 : u.1 ∉ V₂ := (Finset.mem_sdiff.mp hu).2
      have hv_uniq' : ∀ y : c.supp, y.1 ∉ V₁ → y = v := fun y hy ↦
        hv_uniq y (Finset.mem_sdiff.mpr ⟨by
          rcases Finset.mem_union.mp (hunion y) with hy1 | hy2
          · exact absurd hy1 hy
          · exact hy2, hy⟩)
      have hu_uniq' : ∀ y : c.supp, y.1 ∉ V₂ → y = u := fun y hy ↦
        hu_uniq y (Finset.mem_sdiff.mpr ⟨by
          rcases Finset.mem_union.mp (hunion y) with hy1 | hy2
          · exact hy1
          · exact absurd hy2 hy, hy⟩)
      exact ⟨⟨hT, ⟨v, hvnot1, hv_uniq'⟩⟩, ⟨hT, ⟨u, hunot2, hu_uniq'⟩⟩⟩

private lemma isUnicyclicComp_inter_iff [Fintype V] (X : MixedGraph V)
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) (c : (edgeSubgraph X E₁).ConnectedComponent) :
    (IsUnicyclicComp X V₁ E₁ c ∧ IsUnicyclicComp X V₂ E₁ c) ↔
      IsUnicyclicComp X (V₁ ∩ V₂) E₁ c := by
  classical
  rw [isUnicyclicComp_iff, isUnicyclicComp_iff, isUnicyclicComp_iff]
  constructor
  · rintro ⟨⟨huni, h1⟩, ⟨_, h2⟩⟩
    exact ⟨huni, fun w ↦ Finset.mem_inter.mpr ⟨h1 w, h2 w⟩⟩
  · rintro ⟨huni, h12⟩
    exact ⟨⟨huni, fun w ↦ (Finset.mem_inter.mp (h12 w)).1⟩,
      ⟨huni, fun w ↦ (Finset.mem_inter.mp (h12 w)).2⟩⟩

/-- **Lemma 3.1** (lines 477–478, Bapat–Grossman–Kulkarni): `𝕊(V₁ ∪ V₂, E₁)` is a generalized
matching between `V₁` and `V₂` iff `E₁ ⊆ E(X)` and each component of `edgeSubgraph X E₁` is either
a non-singular substructure of `𝕊(V₁ ∩ V₂, E₁)` (with no vertices in `V₁ \ V₂` or `V₂ \ V₁`) or
a tree inside `V₁ ∪ V₂` with exactly one vertex in each of `V₁ \ V₂` and `V₂ \ V₁`. -/
theorem isGeneralizedMatchingI_iff_components [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) :
    IsGeneralizedMatchingI X V₁ V₂ E₁ ↔
      E₁ ⊆ X.underlyingGraph.edgeFinset ∧
      ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        IsCommonSubstructureIComp X V₁ V₂ E₁ c ∨ IsMatchingTreeComp X V₁ V₂ E₁ c := by
  classical
  rw [isGeneralizedMatchingI_iff_isSubstructureI, isSubstructureI_iff, isSubstructureI_iff]
  constructor
  · rintro ⟨⟨hsub, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hsub, fun c ↦ ?_⟩
    rcases h1 c with ht1 | ⟨hu1, hc1⟩ <;> rcases h2 c with ht2 | ⟨hu2, _⟩
    · rcases (tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mp ⟨ht1, ht2⟩ with hc | hm
      · exact Or.inl (Or.inl hc)
      · exact Or.inr hm
    · rw [isRootlessTreeComp_iff] at ht1
      rw [isUnicyclicComp_iff] at hu2
      exact absurd ht1.1.isAcyclic hu2.1.not_isAcyclic
    · rw [isRootlessTreeComp_iff] at ht2
      rw [isUnicyclicComp_iff] at hu1
      exact absurd ht2.1.isAcyclic hu1.1.not_isAcyclic
    · exact Or.inl (Or.inr ⟨(isUnicyclicComp_inter_iff X V₁ V₂ E₁ c).mp ⟨hu1, hu2⟩, hc1⟩)
  · rintro ⟨hsub, hcomp⟩
    refine ⟨⟨hsub, fun c ↦ ?_⟩, ⟨hsub, fun c ↦ ?_⟩⟩
    · rcases hcomp c with (hc | ⟨hu, hno4⟩) | hm
      · exact Or.inl ((tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mpr (Or.inl hc)).1
      · exact Or.inr ⟨((isUnicyclicComp_inter_iff X V₁ V₂ E₁ c).mpr hu).1, hno4⟩
      · exact Or.inl ((tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mpr (Or.inr hm)).1
    · rcases hcomp c with (hc | ⟨hu, hno4⟩) | hm
      · exact Or.inl ((tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mpr (Or.inl hc)).2
      · exact Or.inr ⟨((isUnicyclicComp_inter_iff X V₁ V₂ E₁ c).mpr hu).2, hno4⟩
      · exact Or.inl ((tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mpr (Or.inr hm)).2

/-- **Lemma 3.2** (lines 479–480, Bapat–Grossman–Kulkarni): `𝕋(V₁ ∪ V₂, E₁)` is a
quasi-generalized matching between `V₁` and `V₂` iff `E₁ ⊆ E(X)` and each component of
`edgeSubgraph X E₁` is either a non-singular substructure of `𝕋(V₁ ∩ V₂, E₁)` (with no vertices
in `V₁ \ V₂` or `V₂ \ V₁`) or a tree inside `V₁ ∪ V₂` with exactly one vertex in each of
`V₁ \ V₂` and `V₂ \ V₁`. -/
theorem isGeneralizedMatchingII_iff_components [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) :
    IsGeneralizedMatchingII X V₁ V₂ E₁ ↔
      E₁ ⊆ X.underlyingGraph.edgeFinset ∧
      ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        IsCommonSubstructureIIComp X V₁ V₂ E₁ c ∨ IsMatchingTreeComp X V₁ V₂ E₁ c := by
  classical
  rw [isGeneralizedMatchingII_iff_isSubstructureII, isSubstructureII_iff, isSubstructureII_iff]
  constructor
  · rintro ⟨⟨hsub, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hsub, fun c ↦ ?_⟩
    rcases h1 c with ht1 | ⟨hu1, hc1⟩ <;> rcases h2 c with ht2 | ⟨hu2, _⟩
    · rcases (tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mp ⟨ht1, ht2⟩ with hc | hm
      · exact Or.inl (Or.inl hc)
      · exact Or.inr hm
    · rw [isRootlessTreeComp_iff] at ht1
      rw [isUnicyclicComp_iff] at hu2
      exact absurd ht1.1.isAcyclic hu2.1.not_isAcyclic
    · rw [isRootlessTreeComp_iff] at ht2
      rw [isUnicyclicComp_iff] at hu1
      exact absurd ht2.1.isAcyclic hu1.1.not_isAcyclic
    · exact Or.inl (Or.inr ⟨(isUnicyclicComp_inter_iff X V₁ V₂ E₁ c).mp ⟨hu1, hu2⟩, hc1⟩)
  · rintro ⟨hsub, hcomp⟩
    refine ⟨⟨hsub, fun c ↦ ?_⟩, ⟨hsub, fun c ↦ ?_⟩⟩
    · rcases hcomp c with (hc | ⟨hu, hno4⟩) | hm
      · exact Or.inl ((tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mpr (Or.inl hc)).1
      · exact Or.inr ⟨((isUnicyclicComp_inter_iff X V₁ V₂ E₁ c).mpr hu).1, hno4⟩
      · exact Or.inl ((tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mpr (Or.inr hm)).1
    · rcases hcomp c with (hc | ⟨hu, hno4⟩) | hm
      · exact Or.inl ((tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mpr (Or.inl hc)).2
      · exact Or.inr ⟨((isUnicyclicComp_inter_iff X V₁ V₂ E₁ c).mpr hu).2, hno4⟩
      · exact Or.inl ((tree_pair_iff_matchingOrCommon X V₁ V₂ E₁ c).mpr (Or.inr hm)).2

/-- Every generalized matching `E₁` satisfies the shared `IsMatchingComponents` condition. -/
theorem IsGeneralizedMatchingI.isMatchingComponents [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {V₁ V₂ : Finset V} {E₁ : Finset (Sym2 V)}
    (h : IsGeneralizedMatchingI X V₁ V₂ E₁) : IsMatchingComponents X V₁ V₂ E₁ := by
  obtain ⟨hsub, hcomp⟩ := (isGeneralizedMatchingI_iff_components X V₁ V₂ E₁).mp h
  refine ⟨hsub, fun c ↦ ?_⟩
  rcases hcomp c with (hc | ⟨hu, _⟩) | hm
  · exact Or.inl hc
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr hm)

/-- Every quasi-generalized matching `E₁` satisfies the shared `IsMatchingComponents` condition. -/
theorem IsGeneralizedMatchingII.isMatchingComponents [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {V₁ V₂ : Finset V} {E₁ : Finset (Sym2 V)}
    (h : IsGeneralizedMatchingII X V₁ V₂ E₁) : IsMatchingComponents X V₁ V₂ E₁ := by
  obtain ⟨hsub, hcomp⟩ := (isGeneralizedMatchingII_iff_components X V₁ V₂ E₁).mp h
  refine ⟨hsub, fun c ↦ ?_⟩
  rcases hcomp c with (hc | ⟨hu, _⟩) | hm
  · exact Or.inl hc
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr hm)

end Lemmas31And32

/-! ### 3. Canonical Vertex Matching and Permutation Sign -/

section MatchingBijection

variable {V : Type*} [DecidableEq V]

/-- The unique vertex in `V₁ \ V₂` of a matching tree component `c`. -/
noncomputable def matchingTreeVertexU (X : MixedGraph V) (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    c.supp :=
  hc.2.2.1.choose

/-- The unique vertex in `V₂ \ V₁` of a matching tree component `c`. -/
noncomputable def matchingTreeVertexV (X : MixedGraph V) (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    c.supp :=
  hc.2.2.2.choose

theorem matchingTreeVertexU_mem (X : MixedGraph V) (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    (matchingTreeVertexU X V₁ V₂ E₁ hc).1 ∈ V₁ \ V₂ :=
  hc.2.2.1.choose_spec.1

theorem matchingTreeVertexU_unique (X : MixedGraph V) (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c)
    {w : c.supp} (hw : w.1 ∈ V₁ \ V₂) : w = matchingTreeVertexU X V₁ V₂ E₁ hc :=
  hc.2.2.1.choose_spec.2 w hw

theorem matchingTreeVertexV_mem (X : MixedGraph V) (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    (matchingTreeVertexV X V₁ V₂ E₁ hc).1 ∈ V₂ \ V₁ :=
  hc.2.2.2.choose_spec.1

theorem matchingTreeVertexV_unique (X : MixedGraph V) (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c)
    {w : c.supp} (hw : w.1 ∈ V₂ \ V₁) : w = matchingTreeVertexV X V₁ V₂ E₁ hc :=
  hc.2.2.2.choose_spec.2 w hw

theorem matchingTreeVertexU_ne_V (X : MixedGraph V) (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    matchingTreeVertexU X V₁ V₂ E₁ hc ≠ matchingTreeVertexV X V₁ V₂ E₁ hc := by
  intro heq
  have hu := Finset.mem_sdiff.mp (matchingTreeVertexU_mem X V₁ V₂ E₁ hc)
  have hv := Finset.mem_sdiff.mp (matchingTreeVertexV_mem X V₁ V₂ E₁ hc)
  rw [← heq] at hv
  exact hu.2 hv.1

/-- In a matching component structure `IsMatchingComponents X V₁ V₂ E₁`, every vertex `x ∈ V₁ \ V₂`
lies in a matching tree component. -/
theorem isMatchingTreeComp_of_mem_sdiff_left [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) (hM : IsMatchingComponents X V₁ V₂ E₁)
    {x : V} (hx : x ∈ V₁ \ V₂) :
    IsMatchingTreeComp X V₁ V₂ E₁ ((edgeSubgraph X E₁).connectedComponentMk x) := by
  classical
  have hmem : x ∈ ((edgeSubgraph X E₁).connectedComponentMk x).supp := rfl
  rcases hM.2 ((edgeSubgraph X E₁).connectedComponentMk x) with hc | hu | hm
  · exfalso
    have h12 := hc.2 ⟨x, hmem⟩ (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1)
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h12).2
  · exfalso
    rw [isUnicyclicComp_iff] at hu
    have h12 := hu.2 ⟨x, hmem⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h12).2
  · exact hm

/-- In a matching component structure `IsMatchingComponents X V₁ V₂ E₁`, every vertex `y ∈ V₂ \ V₁`
lies in a matching tree component. -/
theorem isMatchingTreeComp_of_mem_sdiff_right [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) (hM : IsMatchingComponents X V₁ V₂ E₁)
    {y : V} (hy : y ∈ V₂ \ V₁) :
    IsMatchingTreeComp X V₁ V₂ E₁ ((edgeSubgraph X E₁).connectedComponentMk y) := by
  classical
  have hmem : y ∈ ((edgeSubgraph X E₁).connectedComponentMk y).supp := rfl
  rcases hM.2 ((edgeSubgraph X E₁).connectedComponentMk y) with hc | hu | hm
  · exfalso
    have h12 := hc.2 ⟨y, hmem⟩ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hy).1)
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp h12).1
  · exfalso
    rw [isUnicyclicComp_iff] at hu
    have h12 := hu.2 ⟨y, hmem⟩
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp h12).1
  · exact hm

/-- Canonical bijection `V₁ ≃ V₂` induced by `IsMatchingComponents X V₁ V₂ E₁`:
fixes `V₁ ∩ V₂` pointwise and pairs the unique vertex `u ∈ V₁ \ V₂` with the unique vertex
`v ∈ V₂ \ V₁` inside each matching tree component. -/
noncomputable def matchingVertexEquiv [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) (hM : IsMatchingComponents X V₁ V₂ E₁) : V₁ ≃ V₂ :=
  let fwd : V₁ → V₂ := fun x ↦
    if hx2 : x.1 ∈ V₂ then ⟨x.1, hx2⟩
    else
      let hm := isMatchingTreeComp_of_mem_sdiff_left X V₁ V₂ E₁ hM
        (Finset.mem_sdiff.mpr ⟨x.2, hx2⟩)
      ⟨(matchingTreeVertexV X V₁ V₂ E₁ hm).1,
        (Finset.mem_sdiff.mp (matchingTreeVertexV_mem X V₁ V₂ E₁ hm)).1⟩
  let bwd : V₂ → V₁ := fun y ↦
    if hy1 : y.1 ∈ V₁ then ⟨y.1, hy1⟩
    else
      let hm := isMatchingTreeComp_of_mem_sdiff_right X V₁ V₂ E₁ hM
        (Finset.mem_sdiff.mpr ⟨y.2, hy1⟩)
      ⟨(matchingTreeVertexU X V₁ V₂ E₁ hm).1,
        (Finset.mem_sdiff.mp (matchingTreeVertexU_mem X V₁ V₂ E₁ hm)).1⟩
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      dsimp only [fwd, bwd]
      by_cases hx2 : x.1 ∈ V₂
      · rw [dite_eq_left hx2]; dsimp only; rw [dite_eq_left x.2]
      · rw [dite_eq_right hx2]
        dsimp only
        set hm := isMatchingTreeComp_of_mem_sdiff_left X V₁ V₂ E₁ hM
          (Finset.mem_sdiff.mpr ⟨x.2, hx2⟩)
        set v := matchingTreeVertexV X V₁ V₂ E₁ hm
        have hv_not : v.1 ∉ V₁ :=
          (Finset.mem_sdiff.mp (matchingTreeVertexV_mem X V₁ V₂ E₁ hm)).2
        rw [dite_eq_right hv_not]
        have hcomp_eq : (edgeSubgraph X E₁).connectedComponentMk v.1 =
            (edgeSubgraph X E₁).connectedComponentMk x.1 :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ v.1).mp v.2
        apply Subtype.ext
        have hux : (⟨x.1, rfl⟩ : ((edgeSubgraph X E₁).connectedComponentMk x.1).supp) =
            matchingTreeVertexU X V₁ V₂ E₁ hm :=
          matchingTreeVertexU_unique X V₁ V₂ E₁ hm (Finset.mem_sdiff.mpr ⟨x.2, hx2⟩)
        set hm' := isMatchingTreeComp_of_mem_sdiff_right X V₁ V₂ E₁ hM
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (matchingTreeVertexV_mem X V₁ V₂ E₁ hm)).1,
            hv_not⟩)
        set u' := matchingTreeVertexU X V₁ V₂ E₁ hm'
        have hu'_mem : u'.1 ∈ ((edgeSubgraph X E₁).connectedComponentMk x.1).supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
            (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp u'.2).trans hcomp_eq)
        have hu'_eq : (⟨u'.1, hu'_mem⟩ :
            ((edgeSubgraph X E₁).connectedComponentMk x.1).supp) =
            matchingTreeVertexU X V₁ V₂ E₁ hm :=
          matchingTreeVertexU_unique X V₁ V₂ E₁ hm (matchingTreeVertexU_mem X V₁ V₂ E₁ hm')
        change u'.1 = x.1
        exact congrArg Subtype.val (hu'_eq.trans hux.symm)
    right_inv := fun y ↦ by
      dsimp only [fwd, bwd]
      by_cases hy1 : y.1 ∈ V₁
      · rw [dite_eq_left hy1]; dsimp only; rw [dite_eq_left y.2]
      · rw [dite_eq_right hy1]
        dsimp only
        set hm := isMatchingTreeComp_of_mem_sdiff_right X V₁ V₂ E₁ hM
          (Finset.mem_sdiff.mpr ⟨y.2, hy1⟩)
        set u := matchingTreeVertexU X V₁ V₂ E₁ hm
        have hu_not : u.1 ∉ V₂ :=
          (Finset.mem_sdiff.mp (matchingTreeVertexU_mem X V₁ V₂ E₁ hm)).2
        rw [dite_eq_right hu_not]
        have hcomp_eq : (edgeSubgraph X E₁).connectedComponentMk u.1 =
            (edgeSubgraph X E₁).connectedComponentMk y.1 :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ u.1).mp u.2
        apply Subtype.ext
        have hvy : (⟨y.1, rfl⟩ : ((edgeSubgraph X E₁).connectedComponentMk y.1).supp) =
            matchingTreeVertexV X V₁ V₂ E₁ hm :=
          matchingTreeVertexV_unique X V₁ V₂ E₁ hm (Finset.mem_sdiff.mpr ⟨y.2, hy1⟩)
        set hm' := isMatchingTreeComp_of_mem_sdiff_left X V₁ V₂ E₁ hM
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (matchingTreeVertexU_mem X V₁ V₂ E₁ hm)).1,
            hu_not⟩)
        set v' := matchingTreeVertexV X V₁ V₂ E₁ hm'
        have hv'_mem : v'.1 ∈ ((edgeSubgraph X E₁).connectedComponentMk y.1).supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
            (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp v'.2).trans hcomp_eq)
        have hv'_eq : (⟨v'.1, hv'_mem⟩ :
            ((edgeSubgraph X E₁).connectedComponentMk y.1).supp) =
            matchingTreeVertexV X V₁ V₂ E₁ hm :=
          matchingTreeVertexV_unique X V₁ V₂ E₁ hm (matchingTreeVertexV_mem X V₁ V₂ E₁ hm')
        change v'.1 = y.1
        exact congrArg Subtype.val (hv'_eq.trans hvy.symm) }

/-- On vertices in `V₁ ∩ V₂`, `matchingVertexEquiv` is the identity. -/
theorem matchingVertexEquiv_of_mem [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) (hM : IsMatchingComponents X V₁ V₂ E₁)
    {x : V₁} (hx : x.1 ∈ V₂) :
    (matchingVertexEquiv X V₁ V₂ E₁ hM x).1 = x.1 := by
  unfold matchingVertexEquiv
  dsimp only [Equiv.coe_fn_mk]
  rw [dite_eq_left hx]

/-- `matchingVertexEquiv` preserves connected components of `edgeSubgraph X E₁`. -/
theorem matchingVertexEquiv_comp [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) (hM : IsMatchingComponents X V₁ V₂ E₁) (x : V₁) :
    (edgeSubgraph X E₁).connectedComponentMk (matchingVertexEquiv X V₁ V₂ E₁ hM x).1 =
      (edgeSubgraph X E₁).connectedComponentMk x.1 := by
  by_cases hx2 : x.1 ∈ V₂
  · rw [matchingVertexEquiv_of_mem X V₁ V₂ E₁ hM hx2]
  · unfold matchingVertexEquiv
    dsimp only [Equiv.coe_fn_mk]
    rw [dite_eq_right hx2]
    set hm := isMatchingTreeComp_of_mem_sdiff_left X V₁ V₂ E₁ hM (Finset.mem_sdiff.mpr ⟨x.2, hx2⟩)
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp
      (matchingTreeVertexV X V₁ V₂ E₁ hm).2

/-- On a matching tree component `c`, `matchingVertexEquiv` sends the unique `u ∈ V₁ \ V₂` to
the unique `v ∈ V₂ \ V₁`. -/
theorem matchingVertexEquiv_matchingTreeVertexU [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V)) (hM : IsMatchingComponents X V₁ V₂ E₁)
    {c : (edgeSubgraph X E₁).ConnectedComponent} (hc : IsMatchingTreeComp X V₁ V₂ E₁ c) :
    (matchingVertexEquiv X V₁ V₂ E₁ hM
      ⟨(matchingTreeVertexU X V₁ V₂ E₁ hc).1,
        (Finset.mem_sdiff.mp (matchingTreeVertexU_mem X V₁ V₂ E₁ hc)).1⟩).1 =
      (matchingTreeVertexV X V₁ V₂ E₁ hc).1 := by
  set u := matchingTreeVertexU X V₁ V₂ E₁ hc
  have hu_mem : u.1 ∈ V₁ \ V₂ := matchingTreeVertexU_mem X V₁ V₂ E₁ hc
  have hu_not : u.1 ∉ V₂ := (Finset.mem_sdiff.mp hu_mem).2
  unfold matchingVertexEquiv
  dsimp only [Equiv.coe_fn_mk]
  rw [dite_eq_right hu_not]
  dsimp only
  set hm' := isMatchingTreeComp_of_mem_sdiff_left X V₁ V₂ E₁ hM
    (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu_mem).1, hu_not⟩)
  set v' := matchingTreeVertexV X V₁ V₂ E₁ hm'
  have hceq : (edgeSubgraph X E₁).connectedComponentMk u.1 = c :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff c u.1).mp u.2
  have hv'_mem : v'.1 ∈ c.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp v'.2).trans hceq)
  exact congrArg Subtype.val
    (matchingTreeVertexV_unique X V₁ V₂ E₁ hc (w := ⟨v'.1, hv'_mem⟩)
      (matchingTreeVertexV_mem X V₁ V₂ E₁ hm'))

/-- The permutation sign `ε(Γ) ∈ {1, -1}` of a matching `E₁` relative to vertex orderings
`e₁ : α ≃ V₁` and `e₂ : α ≃ V₂`. -/
noncomputable def matchingSign [Fintype V] {α : Type*} [Fintype α] [DecidableEq α]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (hM : IsMatchingComponents X V₁ V₂ E₁) (e₁ : α ≃ V₁) (e₂ : α ≃ V₂) : ℤˣ :=
  Equiv.Perm.sign (e₁.trans ((matchingVertexEquiv X V₁ V₂ E₁ hM).trans e₂.symm))

/-- Definitional expansion of `matchingSign`. -/
theorem matchingSign_def [Fintype V] {α : Type*} [Fintype α] [DecidableEq α]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (hM : IsMatchingComponents X V₁ V₂ E₁) (e₁ : α ≃ V₁) (e₂ : α ≃ V₂) :
    matchingSign X V₁ V₂ E₁ hM e₁ e₂ =
      Equiv.Perm.sign (e₁.trans ((matchingVertexEquiv X V₁ V₂ E₁ hM).trans e₂.symm)) := by rfl

end MatchingBijection

end Papers.arxiv_2207_07214
