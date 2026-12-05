module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otfried Cheong, Xavier Goaoc, Andreas F.
   Holmsen, "No weak epsilon nets for lines and convex sets in space", arXiv:2202.02719 (v12),
   https://arxiv.org/abs/2202.02719, DOI: https://doi.org/10.1007/s00454-023-00573-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Compactness
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2202_02719.LineSpace

/-!
# Compactness for Line Transversals

This module formalizes the hypergraph compactness argument for affine-line transversals
corresponding to Section 3 of `arXiv:2202.02719v12` ("No weak
$\varepsilon$-nets for lines and convex sets in space" by Otfried Cheong, Xavier Goaoc, and
Andreas F. Holmsen).

## Main declarations

- `HasLineTransversal`, `hasLineTransversal_def`, `hasLineTransversal_iff`,
  `HasLineTransversal.mono`, `not_hasLineTransversal_of_empty_mem`,
  `nonempty_affineLine_iff_nontrivial`, `hasLineTransversal_empty_iff`: line transversal predicate
  and basic API (inside `Papers.arxiv_2202_02719`).
- `exists_minimal_not_hasLineTransversal_of_finite`: minimal non-transversal subfamily extraction
  from any finite family without a line transversal.
- `exists_finite_not_hasLineTransversal`: finite intersection property for line transversals of
  compact families via compactness of hitting sets in `AffineLine E`.
- `transversalHypergraph`, `transversalHypergraph_def`, `transversalHypergraph_vertexSet`,
  `transversalHypergraph_edgeSet`, `mem_transversalHypergraph_edgeSet_iff`,
  `transversalHypergraph_induce`, `finite_of_mem_transversalHypergraph_edgeSet`,
  `hasLineTransversal_iff_forall_notMem_transversalHypergraph_edgeSet`,
  `transversalHypergraph_isKColorable_iff`: hypergraph of minimal non-transversal subfamilies,
  finiteness of its hyperedges, independence characterization, and equivalence between
  `k`-colorability and piercing by at most `k` lines.
- `finite_subfamily_misses_k_lines_of_isCompact`, `finite_subfamily_misses_k_lines`,
  `finite_subfamily_misses_k_lines_three`, `infinite_affineLine_of_two_le_finrank`,
  `finite_subfamily_misses_exact_k_lines_three`: finiteness lemma for families missed by every set
  of `k` lines, both in general finite-dimensional real inner product spaces and in
  `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

-  (`arXiv:2202.02719v12`, Section 3): `exists_finite_not_hasLineTransversal`,
  `transversalHypergraph`, `finite_of_mem_transversalHypergraph_edgeSet`,
  `hasLineTransversal_iff_forall_notMem_transversalHypergraph_edgeSet`,
  `transversalHypergraph_isKColorable_iff`, `finite_subfamily_misses_k_lines`,
  `finite_subfamily_misses_k_lines_three`, `finite_subfamily_misses_exact_k_lines_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_02719

open scoped Hypergraph

section LineTransversal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A family `G` of subsets of `E` *has a line transversal* if there exists an affine line
`ℓ : AffineLine E` meeting every member `K ∈ G`. -/
def HasLineTransversal (G : Set (Set E)) : Prop :=
  ∃ ℓ : AffineLine E, ∀ K ∈ G, (K ∩ (ℓ : Set E)).Nonempty

/-- Definitional unfolding of `HasLineTransversal`. -/
lemma hasLineTransversal_def (G : Set (Set E)) :
    HasLineTransversal G ↔ ∃ ℓ : AffineLine E, ∀ K ∈ G, (K ∩ (ℓ : Set E)).Nonempty :=
  Iff.rfl

/-- Characterization of `HasLineTransversal`. -/
@[simp, grind =]
theorem hasLineTransversal_iff {G : Set (Set E)} :
    HasLineTransversal G ↔ ∃ ℓ : AffineLine E, ∀ K ∈ G, (K ∩ (ℓ : Set E)).Nonempty :=
  Iff.rfl

/-- Any subfamily of a family admitting a line transversal also admits a line transversal. -/
theorem HasLineTransversal.mono {G₁ G₂ : Set (Set E)}
    (h : HasLineTransversal G₂) (hsub : G₁ ⊆ G₂) : HasLineTransversal G₁ := by
  obtain ⟨ℓ, hℓ⟩ := h
  exact ⟨ℓ, fun K hK ↦ hℓ K (hsub hK)⟩

/-- A family containing the empty set admits no line transversal. -/
theorem not_hasLineTransversal_of_empty_mem {G : Set (Set E)} (h : ∅ ∈ G) :
    ¬ HasLineTransversal G := by
  rintro ⟨ℓ, hℓ⟩
  simpa using hℓ ∅ h

/-- The space of affine lines in `E` is nonempty if and only if `E` is nontrivial. -/
theorem nonempty_affineLine_iff_nontrivial : Nonempty (AffineLine E) ↔ Nontrivial E := by
  constructor
  · rintro ⟨ℓ⟩
    have hne : ℓ.toAffineSubspace.direction ≠ ⊥ := fun hbot ↦ by
      have h1 := ℓ.finrank_direction
      rw [hbot, finrank_bot] at h1
      exact absurd h1 (by decide)
    obtain ⟨v, -, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨⟨v, 0, hv0⟩⟩
  · intro _
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    exact ⟨AffineLine.mkLine 0 u hu⟩

/-- The empty family admits a line transversal if and only if `E` is nontrivial. -/
theorem hasLineTransversal_empty_iff :
    HasLineTransversal (∅ : Set (Set E)) ↔ Nontrivial E := by
  rw [hasLineTransversal_iff, ← nonempty_affineLine_iff_nontrivial]
  simp

/-- Every finite family `G` admitting no line transversal contains an inclusion-minimal subfamily
admitting no line transversal. -/
theorem exists_minimal_not_hasLineTransversal_of_finite {G : Set (Set E)}
    (hG : G.Finite) (hno : ¬ HasLineTransversal G) :
    ∃ e ⊆ G, ¬ HasLineTransversal e ∧ ∀ e' ⊂ e, HasLineTransversal e' := by
  classical
  have hfinset : ∀ S : Finset (Set E), ¬ HasLineTransversal (S : Set (Set E)) →
      ∃ e ⊆ (S : Set (Set E)), ¬ HasLineTransversal e ∧ ∀ e' ⊂ e, HasLineTransversal e' := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hSno
      by_cases hmin : ∀ T ⊂ S, HasLineTransversal (T : Set (Set E))
      · refine ⟨(S : Set (Set E)), Set.Subset.rfl, hSno, fun e' he' ↦ ?_⟩
        have he'fin : e'.Finite := S.finite_toSet.subset he'.subset
        have hTss : he'fin.toFinset ⊂ S := by
          rw [← Finset.coe_ssubset]
          simpa using he'
        simpa using hmin he'fin.toFinset hTss
      · push Not at hmin
        obtain ⟨T, hTS, hTno⟩ := hmin
        obtain ⟨e, heT, heno, hemin⟩ := ih T hTS hTno
        exact ⟨e, heT.trans (Finset.coe_subset.mpr hTS.subset), heno, hemin⟩
  simpa using hfinset hG.toFinset (by simpa using hno)

end LineTransversal

section Compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite intersection property for line transversals.** If a family `G` of compact subsets of a
finite-dimensional real inner product space admits no line transversal, then some finite subfamily
`G₀ ⊆ G` already admits no line transversal. -/
theorem exists_finite_not_hasLineTransversal {G : Set (Set E)}
    (hcomp : ∀ K ∈ G, IsCompact K) (hno : ¬ HasLineTransversal G) :
    ∃ G₀ ⊆ G, G₀.Finite ∧ ¬ HasLineTransversal G₀ := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨K₀, hK₀⟩
  · exact ⟨∅, Set.Subset.rfl, Set.finite_empty, hno⟩
  · let hitting : Set E → Set (AffineLine E) :=
      fun K ↦ {ℓ : AffineLine E | (K ∩ (ℓ : Set E)).Nonempty}
    have hhit_compact : ∀ K ∈ G, IsCompact (hitting K) := fun K hK ↦ by
      have heq : hitting K = {ℓ : AffineLine E | ((ℓ : Set E) ∩ K).Nonempty} := by
        ext ℓ
        simp [hitting, Set.inter_comm]
      rw [heq]
      exact AffineLine.isCompact_hitting (hcomp K hK)
    have hhit_closed : ∀ K : G, IsClosed (hitting K.1) :=
      fun K ↦ (hhit_compact K.1 K.2).isClosed
    have hdisj : Disjoint (hitting K₀) (⋂ K : G, hitting K.1) := by
      rw [Set.disjoint_left]
      intro ℓ _ hℓ
      exact hno ⟨ℓ, fun K hK ↦ Set.mem_iInter.mp hℓ ⟨K, hK⟩⟩
    obtain ⟨u, hu⟩ := (hhit_compact K₀ hK₀).elim_finite_subfamily_closed
      (fun K : G ↦ hitting K.1) hhit_closed hdisj
    let G₀ : Set (Set E) := insert K₀ (Subtype.val '' (u : Set G))
    refine ⟨G₀, ?_, (u.finite_toSet.image Subtype.val).insert K₀, ?_⟩
    · refine Set.insert_subset hK₀ ?_
      rintro _ ⟨K, -, rfl⟩
      exact K.2
    · rintro ⟨ℓ, hℓ⟩
      have hℓ₀ : ℓ ∈ hitting K₀ := hℓ K₀ (Set.mem_insert _ _)
      have hℓu : ℓ ∈ ⋂ K ∈ u, hitting K.1 := by
        simp only [Set.mem_iInter]
        intro K hKu
        exact hℓ K.1 (Set.mem_insert_of_mem _ ⟨K, hKu, rfl⟩)
      exact Set.disjoint_left.mp hu hℓ₀ hℓu

end Compactness

section TransversalHypergraph

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The hypergraph on vertex set `Fhat : Set (Set E)` whose hyperedges are the inclusion-minimal
subfamilies `G ⊆ Fhat` admitting no line transversal. -/
def transversalHypergraph (Fhat : Set (Set E)) : Hypergraph (Set E) where
  vertexSet := Fhat
  edgeSet :=
    { G : Set (Set E) | G ⊆ Fhat ∧ ¬ HasLineTransversal G ∧ ∀ G' ⊂ G, HasLineTransversal G' }
  subset_vertexSet_of_mem_edgeSet' _ hG := hG.1

/-- Definitional unfolding of `transversalHypergraph`. -/
lemma transversalHypergraph_def (Fhat : Set (Set E)) :
    transversalHypergraph Fhat =
      { vertexSet := Fhat
        edgeSet :=
          { G : Set (Set E) | G ⊆ Fhat ∧ ¬ HasLineTransversal G ∧ ∀ G' ⊂ G, HasLineTransversal G' }
        subset_vertexSet_of_mem_edgeSet' := fun _ hG ↦ hG.1 } :=
  rfl

/-- The vertex set of `transversalHypergraph Fhat` is `Fhat`. -/
@[simp]
theorem transversalHypergraph_vertexSet (Fhat : Set (Set E)) :
    V(transversalHypergraph Fhat) = Fhat :=
  rfl

/-- The hyperedge set of `transversalHypergraph Fhat`. -/
theorem transversalHypergraph_edgeSet (Fhat : Set (Set E)) :
    E(transversalHypergraph Fhat) =
      { G : Set (Set E) | G ⊆ Fhat ∧ ¬ HasLineTransversal G ∧ ∀ G' ⊂ G, HasLineTransversal G' } :=
  rfl

/-- Membership characterization for hyperedges of `transversalHypergraph Fhat`. -/
@[simp, grind =]
theorem mem_transversalHypergraph_edgeSet_iff {Fhat : Set (Set E)} {G : Set (Set E)} :
    G ∈ E(transversalHypergraph Fhat) ↔
      G ⊆ Fhat ∧ ¬ HasLineTransversal G ∧ ∀ G' ⊂ G, HasLineTransversal G' :=
  Iff.rfl

/-- Inducing `transversalHypergraph Fhat` on `W` yields `transversalHypergraph (Fhat ∩ W)`. -/
theorem transversalHypergraph_induce (Fhat W : Set (Set E)) :
    (transversalHypergraph Fhat).induce W = transversalHypergraph (Fhat ∩ W) := by
  ext x
  · simp only [Hypergraph.induce_vertexSet, transversalHypergraph_vertexSet, Set.mem_inter_iff]
  · simp only [Hypergraph.mem_induce_edgeSet_iff, mem_transversalHypergraph_edgeSet_iff,
      Set.subset_inter_iff]
    tauto

end Module

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When every member of `Fhat` is compact, every hyperedge of `transversalHypergraph Fhat` is
finite. -/
theorem finite_of_mem_transversalHypergraph_edgeSet {Fhat : Set (Set E)}
    (hcomp : ∀ K ∈ Fhat, IsCompact K) {G : Set (Set E)}
    (hG : G ∈ E(transversalHypergraph Fhat)) : G.Finite := by
  rw [mem_transversalHypergraph_edgeSet_iff] at hG
  obtain ⟨hGF, hno, hmin⟩ := hG
  obtain ⟨G₀, hG₀G, hG₀fin, hG₀no⟩ :=
    exists_finite_not_hasLineTransversal (fun K hK ↦ hcomp K (hGF hK)) hno
  have heq : G₀ = G := by
    by_contra hne
    exact hG₀no (hmin G₀ (ssubset_iff_subset_ne.mpr ⟨hG₀G, hne⟩))
  exact heq ▸ hG₀fin

/-- A subfamily `G ⊆ Fhat` of compact sets is independent in `transversalHypergraph Fhat`
(contains no hyperedge) if and only if `G` admits a line transversal. -/
theorem hasLineTransversal_iff_forall_notMem_transversalHypergraph_edgeSet
    {Fhat : Set (Set E)} (hcomp : ∀ K ∈ Fhat, IsCompact K)
    {G : Set (Set E)} (hG : G ⊆ Fhat) :
    HasLineTransversal G ↔ ∀ e ∈ E(transversalHypergraph Fhat), ¬ e ⊆ G := by
  constructor
  · intro htrans e he heG
    rw [mem_transversalHypergraph_edgeSet_iff] at he
    exact he.2.1 (htrans.mono heG)
  · intro hnoedge
    by_contra hno
    obtain ⟨G₀, hG₀G, hG₀fin, hG₀no⟩ :=
      exists_finite_not_hasLineTransversal (fun K hK ↦ hcomp K (hG hK)) hno
    obtain ⟨e, heG₀, heno, hemin⟩ :=
      exists_minimal_not_hasLineTransversal_of_finite hG₀fin hG₀no
    have heG : e ⊆ G := heG₀.trans hG₀G
    have he_mem : e ∈ E(transversalHypergraph Fhat) :=
      mem_transversalHypergraph_edgeSet_iff.mpr ⟨heG.trans hG, heno, hemin⟩
    exact hnoedge e he_mem heG

/-- In a nontrivial finite-dimensional real inner product space, `transversalHypergraph Fhat` (for
a family `Fhat` of compact sets) is `k`-colorable (`1 ≤ k`) if and only if there exists a set of
at most `k` affine lines hitting every member of `Fhat`. -/
theorem transversalHypergraph_isKColorable_iff [Nontrivial E]
    {Fhat : Set (Set E)} (hcomp : ∀ K ∈ Fhat, IsCompact K) {k : ℕ} (hk : 1 ≤ k) :
    (transversalHypergraph Fhat).IsKColorable k ↔
      ∃ R : Finset (AffineLine E), R.card ≤ k ∧
        ∀ K ∈ Fhat, ∃ ℓ ∈ R, (K ∩ (ℓ : Set E)).Nonempty := by
  classical
  constructor
  · intro hcol
    obtain ⟨c, hc⟩ := Hypergraph.isKColorable_iff.mp hcol
    have htrans : ∀ i : Fin k, HasLineTransversal { K ∈ Fhat | c K = i } := by
      intro i
      rw [hasLineTransversal_iff_forall_notMem_transversalHypergraph_edgeSet hcomp
        (G := { K ∈ Fhat | c K = i }) (fun _ hK ↦ hK.1)]
      intro e he hesub
      obtain ⟨K₁, hK₁, K₂, hK₂, hne⟩ :=
        (Hypergraph.isProperColoring_def (transversalHypergraph Fhat) c).mp hc e he
      exact hne ((hesub hK₁).2.trans (hesub hK₂).2.symm)
    choose ℓ hℓ using fun i : Fin k ↦ hasLineTransversal_iff.mp (htrans i)
    refine ⟨Finset.univ.image ℓ, Finset.card_image_le.trans (by simp), fun K hK ↦ ?_⟩
    exact ⟨ℓ (c K), Finset.mem_image_of_mem ℓ (Finset.mem_univ _), hℓ (c K) K ⟨hK, rfl⟩⟩
  · rintro ⟨R, hRk, hhit⟩
    rcases Fhat.eq_empty_or_nonempty with rfl | _
    · refine Hypergraph.isKColorable_of_empty_edges hk (Set.eq_empty_iff_forall_notMem.mpr ?_)
      intro e he
      rw [mem_transversalHypergraph_edgeSet_iff, Set.subset_empty_iff] at he
      rcases he with ⟨rfl, hno, -⟩
      exact hno ((hasLineTransversal_empty_iff (E := E)).mpr inferInstance)
    · have hline : ∀ K ∈ Fhat, ∃ ℓ : R, (K ∩ (ℓ.1 : Set E)).Nonempty := fun K hK ↦
        let ⟨ℓ, hℓR, hKℓ⟩ := hhit K hK
        ⟨⟨ℓ, hℓR⟩, hKℓ⟩
      choose f hf using fun K : Fhat ↦ hline K.1 K.2
      let eR : R ≃ Fin R.card := R.equivFin
      let colorOf : R → Fin k := fun ℓ ↦ ⟨(eR ℓ).val, lt_of_lt_of_le (eR ℓ).isLt hRk⟩
      have hinj : Function.Injective colorOf := fun a b hab ↦
        eR.injective (Fin.ext (congrArg (fun x : Fin k ↦ x.val) hab))
      let c : Set E → Fin k := fun K ↦
        if hK : K ∈ Fhat then colorOf (f ⟨K, hK⟩) else ⟨0, hk⟩
      refine ⟨c, (Hypergraph.isProperColoring_def _ c).mpr fun e he ↦ ?_⟩
      rw [mem_transversalHypergraph_edgeSet_iff] at he
      rcases he with ⟨heF, heno, -⟩
      have hene : e.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        subst hemp
        exact heno ((hasLineTransversal_empty_iff (E := E)).mpr inferInstance)
      obtain ⟨K₀, hK₀⟩ := hene
      have hK₀F : K₀ ∈ Fhat := heF hK₀
      have hex_miss : ∃ K ∈ e, ¬ (K ∩ ((f ⟨K₀, hK₀F⟩).1 : Set E)).Nonempty := by
        by_contra hall
        push Not at hall
        exact heno ⟨(f ⟨K₀, hK₀F⟩).1, hall⟩
      obtain ⟨K₁, hK₁, hmiss₁⟩ := hex_miss
      have hK₁F : K₁ ∈ Fhat := heF hK₁
      refine ⟨K₀, hK₀, K₁, hK₁, fun heq ↦ ?_⟩
      simp only [c, hK₀F, hK₁F, ↓reduceDIte] at heq
      have hf_eq : f ⟨K₀, hK₀F⟩ = f ⟨K₁, hK₁F⟩ := hinj heq
      exact hmiss₁ (hf_eq ▸ hf ⟨K₁, hK₁F⟩)

end InnerProduct

end TransversalHypergraph

section LemmaThree

/-- Compactness finiteness lemma without convexity: if `Fhat` is a family of compact subsets of a
finite-dimensional real inner product space `E` such that any set of at most `k` lines misses at
least one member of `Fhat`, then some finite subfamily `F ⊆ Fhat` has the same property. -/
theorem finite_subfamily_misses_k_lines_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Fhat : Set (Set E))
    (hcomp : ∀ K ∈ Fhat, IsCompact K)
    (k : ℕ)
    (hmiss : ∀ R : Finset (AffineLine E), R.card ≤ k →
      ∃ K ∈ Fhat, ∀ ℓ ∈ R, Disjoint K (ℓ : Set E)) :
    ∃ F : Finset (Set E), (F : Set (Set E)) ⊆ Fhat ∧
      ∀ R : Finset (AffineLine E), R.card ≤ k →
        ∃ K ∈ F, ∀ ℓ ∈ R, Disjoint K (ℓ : Set E) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨K₀, hK₀, -⟩ := hmiss ∅ le_rfl
    refine ⟨{K₀}, by simpa using hK₀, fun R hR0 ↦ ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero] at hR0
    subst hR0
    exact ⟨K₀, Finset.mem_singleton_self K₀, fun ℓ hℓ ↦ False.elim (Finset.notMem_empty ℓ hℓ)⟩
  by_cases hne : Nontrivial E
  · have : Nontrivial E := hne
    let H := transversalHypergraph Fhat
    have hnotcol : ¬ H.IsKColorable k := by
      intro hcol
      obtain ⟨R, hRk, hhit⟩ := (transversalHypergraph_isKColorable_iff hcomp hk).mp hcol
      obtain ⟨K, hKF, hdisj⟩ := hmiss R hRk
      obtain ⟨ℓ, hℓR, hinter⟩ := hhit K hKF
      exact Set.not_disjoint_iff_nonempty_inter.mpr hinter (hdisj ℓ hℓR)
    have hfin : ∀ e ∈ E(H), e.Finite :=
      fun e he ↦ finite_of_mem_transversalHypergraph_edgeSet hcomp he
    by_contra hnot
    push Not at hnot
    apply hnotcol
    refine Hypergraph.isKColorable_of_forall_finite_induce hfin fun W hW ↦ ?_
    have hWfin : (Fhat ∩ W).Finite := hW.subset Set.inter_subset_right
    obtain ⟨R, hRk, hhit⟩ := hnot hWfin.toFinset (by simp)
    rw [transversalHypergraph_induce,
      transversalHypergraph_isKColorable_iff (Fhat := Fhat ∩ W) (fun K hK ↦ hcomp K hK.1) hk]
    refine ⟨R, hRk, fun K hKW ↦ ?_⟩
    obtain ⟨ℓ, hℓR, hnd⟩ := hhit K (hWfin.mem_toFinset.mpr hKW)
    exact ⟨ℓ, hℓR, Set.not_disjoint_iff_nonempty_inter.mp hnd⟩
  · have hEmpty : IsEmpty (AffineLine E) :=
      not_nonempty_iff.mp fun h ↦ hne (nonempty_affineLine_iff_nontrivial.mp h)
    obtain ⟨K₀, hK₀, -⟩ := hmiss ∅ (Nat.zero_le k)
    exact ⟨{K₀}, by simpa using hK₀, fun R _ ↦
      ⟨K₀, Finset.mem_singleton_self K₀, fun ℓ _ ↦ False.elim (hEmpty.false ℓ)⟩⟩

/-- **Finiteness lemma for line transversals of compact convex families.** Let `Fhat` be a family
of compact convex sets in a finite-dimensional real inner product space `E` such that every set of
at most `k` affine lines misses at least one member of `Fhat`. Then there exists a finite subfamily
`F ⊆ Fhat` such that every set of at most `k` affine lines misses at least one member of `F`. -/
theorem finite_subfamily_misses_k_lines
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Fhat : Set (Set E))
    (hcomp : ∀ K ∈ Fhat, IsCompact K)
    (hconv : ∀ K ∈ Fhat, Convex ℝ K)
    (k : ℕ)
    (hmiss : ∀ R : Finset (AffineLine E), R.card ≤ k →
      ∃ K ∈ Fhat, ∀ ℓ ∈ R, Disjoint K (ℓ : Set E)) :
    ∃ F : Finset (Set E), (F : Set (Set E)) ⊆ Fhat ∧
      ∀ R : Finset (AffineLine E), R.card ≤ k →
        ∃ K ∈ F, ∀ ℓ ∈ R, Disjoint K (ℓ : Set E) := by
  let Fhat' : Set (Set E) := { K ∈ Fhat | Convex ℝ K }
  have hsub : Fhat' ⊆ Fhat := fun _ hK ↦ hK.1
  have hcomp' : ∀ K ∈ Fhat', IsCompact K := fun K hK ↦ hcomp K hK.1
  have hmiss' : ∀ R : Finset (AffineLine E), R.card ≤ k →
      ∃ K ∈ Fhat', ∀ ℓ ∈ R, Disjoint K (ℓ : Set E) := fun R hRk ↦ by
    obtain ⟨K, hKF, hdisj⟩ := hmiss R hRk
    exact ⟨K, ⟨hKF, hconv K hKF⟩, hdisj⟩
  obtain ⟨F, hFF', hFmiss⟩ := finite_subfamily_misses_k_lines_of_isCompact Fhat' hcomp' k hmiss'
  exact ⟨F, hFF'.trans hsub, hFmiss⟩

/-- Specialization of `finite_subfamily_misses_k_lines` to `EuclideanSpace ℝ (Fin 3)`. -/
theorem finite_subfamily_misses_k_lines_three
    (Fhat : Set (Set (EuclideanSpace ℝ (Fin 3))))
    (hcomp : ∀ K ∈ Fhat, IsCompact K)
    (hconv : ∀ K ∈ Fhat, Convex ℝ K)
    (k : ℕ)
    (hmiss : ∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))), R.card ≤ k →
      ∃ K ∈ Fhat, ∀ ℓ ∈ R, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ F : Finset (Set (EuclideanSpace ℝ (Fin 3))),
      (F : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆ Fhat ∧
        ∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))), R.card ≤ k →
          ∃ K ∈ F, ∀ ℓ ∈ R, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin 3))) :=
  finite_subfamily_misses_k_lines Fhat hcomp hconv k hmiss

/-- Any real vector space of `Module.finrank` at least `2` contains infinitely many affine lines. -/
theorem infinite_affineLine_of_two_le_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) : Infinite (AffineLine E) := by
  have hne : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hex : ∃ v : E, v ∉ ℝ ∙ u := by
    by_contra h
    push Not at h
    have h1 : Module.finrank ℝ E = 1 := by
      rw [← finrank_top ℝ E, ← Submodule.eq_top_iff'.mpr h, finrank_span_singleton hu]
    omega
  obtain ⟨v, hv_not⟩ := hex
  have hv : v ≠ 0 := fun h0 ↦ hv_not (h0 ▸ (ℝ ∙ u).zero_mem)
  refine Infinite.of_injective (fun t : ℝ ↦ AffineLine.mkLine (t • u) v hv) fun t₁ t₂ h ↦ ?_
  dsimp only at h
  obtain ⟨s, hs⟩ := (AffineLine.mem_mkLine_iff (t₁ • u) (t₂ • u) v hv).mp
    (h ▸ AffineLine.self_mem_mkLine (t₁ • u) v hv)
  have hsv : s • v = (t₁ - t₂) • u := by rw [sub_smul]; exact eq_sub_of_add_eq' hs.symm
  by_cases hs0 : s = 0
  · rw [hs0, zero_smul] at hsv
    exact (smul_eq_zero.mp hsv.symm).elim sub_eq_zero.mp fun hu0 ↦ absurd hu0 hu
  · exfalso
    have hv_eq : v = (s⁻¹ * (t₁ - t₂)) • u := by
      rw [← smul_smul, ← hsv, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    exact hv_not (hv_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))

/-- Exact-cardinality variant of `finite_subfamily_misses_k_lines_three` for sets of `k` distinct
lines in `EuclideanSpace ℝ (Fin 3)`. -/
theorem finite_subfamily_misses_exact_k_lines_three
    (Fhat : Set (Set (EuclideanSpace ℝ (Fin 3))))
    (hcomp : ∀ K ∈ Fhat, IsCompact K)
    (hconv : ∀ K ∈ Fhat, Convex ℝ K)
    (k : ℕ)
    (hmiss : ∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))), R.card = k →
      ∃ K ∈ Fhat, ∀ ℓ ∈ R, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ F : Finset (Set (EuclideanSpace ℝ (Fin 3))),
      (F : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆ Fhat ∧
        ∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))), R.card = k →
          ∃ K ∈ F, ∀ ℓ ∈ R, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  have hinf : Infinite (AffineLine (EuclideanSpace ℝ (Fin 3))) :=
    infinite_affineLine_of_two_le_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  have hmiss_le : ∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))), R.card ≤ k →
      ∃ K ∈ Fhat, ∀ ℓ ∈ R, Disjoint K (ℓ : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro R hRk
    obtain ⟨T, hTc, hTcard⟩ := (R.finite_toSet.infinite_compl).exists_subset_card_eq (k - R.card)
    have hdisj : Disjoint R T := Finset.disjoint_left.mpr fun ℓ hℓR hℓT ↦
      (Set.mem_compl_iff _ _).mp (hTc hℓT) hℓR
    have hcard : (R ∪ T).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hTcard]
      omega
    obtain ⟨K, hKF, hKdisj⟩ := hmiss (R ∪ T) hcard
    exact ⟨K, hKF, fun ℓ hℓR ↦ hKdisj ℓ (Finset.mem_union_left T hℓR)⟩
  obtain ⟨F, hFFhat, hFmiss⟩ := finite_subfamily_misses_k_lines Fhat hcomp hconv k hmiss_le
  exact ⟨F, hFFhat, fun R hRk ↦ hFmiss R hRk.le⟩

end LemmaThree

end Papers.arxiv_2202_02719
