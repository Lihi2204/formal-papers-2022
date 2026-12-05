module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Michał Lipiński, Marian
   Mrozek, Ryan Slechta, "Tracking Dynamical Features via Continuation and Persistence",
   arXiv:2203.05727, https://arxiv.org/abs/2203.05727v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2203_05727.CombinatorialDynamics

/-!
# Tracking Protocol and Atomic Rearrangements of Multivector Fields

This module formalizes Section 3 of Dey, Lipiński, Mrozek, and Slechta (`arXiv:2203.05727`):

- **Proposition 3**: for every face-convex and
  $\mathcal{V}$-compatible set $A \subseteq K$, $\mathrm{Inv}_{\mathcal{V}}(A)$ is an isolated
  invariant set under $\mathcal{V}$, with isolating set $\mathrm{cl}_K(A)$
  (`invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible`).
- **Convex $\mathcal{V}$-compatible hull $\langle X \rangle_{\mathcal{V}}$**: minimal face-convex
  and $\mathcal{V}$-compatible superset of $X \subseteq K$ (`convexVCompatibleHull`).
- **Atomic refinements, coarsenings, and rearrangements**: splitting/merging a single multivector
  (`IsAtomicRefinement`, `IsAtomicCoarsening`, `IsAtomicRearrangement`, `mergedMultivector`).
- **Tracking Protocol (Steps 1(a–e) and 2(f–g))**: canonical selection of a tracked isolated
  invariant set $S'$ under $\mathcal{V}'$ from a nonempty isolated invariant set $S$ under
  $\mathcal{V}$ (`TrackingProtocolStep`, `trackingProtocolStep`).
- **Proposition 4**: any two multivector fields $\mathcal{V}$ and $\mathcal{V}'$ on a finite
  simplicial complex $K$ are connected by a finite sequence of atomic rearrangements via the
  singleton multivector field $\mathcal{W} = \{\{\sigma\} \mid \sigma \in K\}$
  (`exists_atomicRearrangement_chain`).

## Formalization Notes

None. Note that in Step 2(f) of `3trackingprotocol.tex`, the source writes
$A := \langle S \cup V \rangle_{\mathcal{V}}$ with a typographical subscript $\mathcal{V}$
instead of $\mathcal{V}'$ (compare line 13 of `3trackingprotocol.tex` and line 190 of
`5general.tex`, which both write $\langle S \cup V \rangle_{\mathcal{V}'}$); we use
$\langle S \cup V \rangle_{\mathcal{V}'}$ throughout.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_05727

/-! ### 1. Proposition 3 and the convex $\mathcal{V}$-compatible hull -/

section HullAndProp3

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type*) [Field 𝔽]

/-- **Proposition 3 (`\label{prop:invariant_part_of_convex_vcomp}`, citing `[LKMW2020]` /
`[lipinski_phd, Corollary 4.1.22]`)**: if $A \subseteq K$ is face-convex and
$\mathcal{V}$-compatible, then $\mathrm{cl}_K(A)$ is an isolating set for
$\mathrm{Inv}_{\mathcal{V}}(A)$. -/
theorem isIsolatingSet_closure_invPart {𝒱 : MultivectorField K} {A : Set (Finset ι)}
    (hconv : IsConvex K A) (hcomp : IsVCompatible K 𝒱 A) :
    IsIsolatingSet K 𝔽 𝒱 (invPart K 𝔽 𝒱 A) (closure K A) := by
  refine ⟨isInvariantSet_invPart K 𝔽 𝒱 hcomp.1, isClosedSet_closure K A, ?_, ?_⟩
  · exact (mvMapSet_mono K 𝒱 (invPart_subset K 𝔽 𝒱 A)).trans
      (mvMapSet_eq_closure_of_isVCompatible K hcomp).le
  · intro n γ hγ hγ0 hγn i hi0 hin
    have hγA : ∀ j : ℤ, 0 ≤ j → j ≤ (n : ℤ) → γ j ∈ A :=
      path_mem_of_isConvex_isVCompatible K hconv hcomp hγ (invPart_subset K 𝔽 𝒱 A hγn)
    obtain ⟨_, ρ_neg, hnegA, hneg_ess, i₀, hi₀⟩ := hγ0
    obtain ⟨_, ρ_pos, hposA, hpos_ess, i₁, hi₁⟩ := hγn
    let ρ_neg' : ℤ → Finset ι := fun t ↦ ρ_neg (t + i₀)
    let ρ_pos' : ℤ → Finset ι := fun t ↦ ρ_pos (t + (i₁ - (n : ℤ)))
    have hneg'_ess : IsEssentialSolution K 𝔽 𝒱 ρ_neg' :=
      IsEssentialSolution.shift K 𝔽 hneg_ess i₀
    have hpos'_ess : IsEssentialSolution K 𝔽 𝒱 ρ_pos' :=
      IsEssentialSolution.shift K 𝔽 hpos_ess (i₁ - (n : ℤ))
    have hneg'_0 : ρ_neg' 0 = γ 0 := by simp [ρ_neg', hi₀]
    have hpos'_n : ρ_pos' n = γ n := by
      dsimp [ρ_pos']
      have hidx : (n : ℤ) + (i₁ - (n : ℤ)) = i₁ := by lia
      rw [hidx, hi₁]
    obtain ⟨r, hrA, hress, hr_eq⟩ := IsEssentialSolution.gluePath K 𝔽 hcomp.1
      (fun t ↦ hnegA (t + i₀)) hneg'_ess ⟨hγA, hγ.2⟩ hneg'_0 hpos'_n
      (fun t ↦ hposA (t + (i₁ - (n : ℤ)))) hpos'_ess
    exact ⟨hγA i hi0 hin, r, hrA, hress, i, hr_eq i hi0 hin⟩

/-- **Proposition 3**: for every face-convex and
$\mathcal{V}$-compatible set $A \subseteq K$, $\mathrm{Inv}_{\mathcal{V}}(A)$ is an isolated
invariant set under $\mathcal{V}$. -/
theorem invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible
    {𝒱 : MultivectorField K} {A : Set (Finset ι)}
    (hconv : IsConvex K A) (hcomp : IsVCompatible K 𝒱 A) :
    IsIsolatedInvariantSet K 𝔽 𝒱 (invPart K 𝔽 𝒱 A) :=
  ⟨closure K A, isIsolatingSet_closure_invPart K 𝔽 hconv hcomp⟩

omit [LinearOrder ι] in
/-- The convex $\mathcal{V}$-compatible hull $\langle X \rangle_{\mathcal{V}}$ of $X \subseteq K$:
the intersection of all face-convex and $\mathcal{V}$-compatible subsets of $K$ containing $X$. -/
def convexVCompatibleHull (𝒱 : MultivectorField K) (X : Set (Finset ι)) : Set (Finset ι) :=
  ⋂₀ {A : Set (Finset ι) | X ⊆ A ∧ IsConvex K A ∧ IsVCompatible K 𝒱 A}

omit [LinearOrder ι] in
lemma subset_convexVCompatibleHull (𝒱 : MultivectorField K) (X : Set (Finset ι)) :
    X ⊆ convexVCompatibleHull K 𝒱 X :=
  fun _ hσ _ hA ↦ hA.1 hσ

omit [LinearOrder ι] in
lemma isConvex_convexVCompatibleHull {𝒱 : MultivectorField K} {X : Set (Finset ι)}
    (hX : X ⊆ K.faces) :
    IsConvex K (convexVCompatibleHull K 𝒱 X) :=
  isConvex_sInter
    ⟨K.faces, hX, isConvex_faces K, isVCompatible_faces K 𝒱⟩
    (fun _ hA ↦ hA.2.1)

omit [LinearOrder ι] in
lemma isVCompatible_convexVCompatibleHull {𝒱 : MultivectorField K} {X : Set (Finset ι)}
    (hX : X ⊆ K.faces) :
    IsVCompatible K 𝒱 (convexVCompatibleHull K 𝒱 X) :=
  isVCompatible_sInter K
    ⟨K.faces, hX, isConvex_faces K, isVCompatible_faces K 𝒱⟩
    (fun _ hA ↦ hA.2.2)

omit [LinearOrder ι] in
lemma convexVCompatibleHull_minimal {𝒱 : MultivectorField K} {X A : Set (Finset ι)}
    (hXA : X ⊆ A) (hconv : IsConvex K A) (hcomp : IsVCompatible K 𝒱 A) :
    convexVCompatibleHull K 𝒱 X ⊆ A :=
  fun _ hσ ↦ hσ A ⟨hXA, hconv, hcomp⟩

end HullAndProp3

/-! ### 2. Atomic refinements, atomic coarsenings, and atomic rearrangements -/

section AtomicRearrangements

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- $\mathcal{V}'$ is an *atomic refinement* of $\mathcal{V}$ if every multivector of
$\mathcal{V}'$ is contained in a multivector of $\mathcal{V}$,
$|\mathcal{V} \setminus \mathcal{V}'| = 1$, and $|\mathcal{V}' \setminus \mathcal{V}| = 2$. -/
def IsAtomicRefinement (𝒱 𝒱' : MultivectorField K) : Prop :=
  (∀ V' ∈ 𝒱'.parts, ∃ V ∈ 𝒱.parts, V' ⊆ V) ∧
    (𝒱.parts \ 𝒱'.parts).ncard = 1 ∧
    (𝒱'.parts \ 𝒱.parts).ncard = 2

/-- $\mathcal{V}'$ is an *atomic coarsening* of $\mathcal{V}$ if $\mathcal{V}$ is an atomic
refinement of $\mathcal{V}'$. -/
def IsAtomicCoarsening (𝒱 𝒱' : MultivectorField K) : Prop :=
  IsAtomicRefinement K 𝒱' 𝒱

/-- $\mathcal{V}$ and $\mathcal{V}'$ are *atomic rearrangements* of each other if $\mathcal{V}'$ is
either an atomic refinement or an atomic coarsening of $\mathcal{V}$. -/
def IsAtomicRearrangement (𝒱 𝒱' : MultivectorField K) : Prop :=
  IsAtomicRefinement K 𝒱 𝒱' ∨ IsAtomicCoarsening K 𝒱 𝒱'

lemma IsAtomicRearrangement.symm {𝒱 𝒱' : MultivectorField K}
    (h : IsAtomicRearrangement K 𝒱 𝒱') : IsAtomicRearrangement K 𝒱' 𝒱 :=
  Or.symm h

/-- Structural splitting characterization of an atomic refinement: a unique multivector
$W \in \mathcal{V} \setminus \mathcal{V}'$ splits into two distinct disjoint nonempty multivectors
$W_1, W_2 \in \mathcal{V}' \setminus \mathcal{V}$ with $W = W_1 \cup W_2$. -/
theorem IsAtomicRefinement.exists_split {𝒱 𝒱' : MultivectorField K}
    (href : IsAtomicRefinement K 𝒱 𝒱') :
    ∃ (W W₁ W₂ : Set (Finset ι)),
      W ∈ 𝒱.parts ∧ W ∉ 𝒱'.parts ∧
      W₁ ∈ 𝒱'.parts ∧ W₁ ∉ 𝒱.parts ∧
      W₂ ∈ 𝒱'.parts ∧ W₂ ∉ 𝒱.parts ∧
      W₁ ≠ W₂ ∧ W = W₁ ∪ W₂ ∧ Disjoint W₁ W₂ ∧
      𝒱.parts \ 𝒱'.parts = {W} ∧ 𝒱'.parts \ 𝒱.parts = {W₁, W₂} := by
  obtain ⟨hsub, hcard1, hcard2⟩ := href
  obtain ⟨W, hW_eq⟩ := Set.ncard_eq_one.mp hcard1
  have hW_mem : W ∈ 𝒱.parts \ 𝒱'.parts := by rw [hW_eq]; exact Set.mem_singleton W
  obtain ⟨W₁, W₂, hne12, hW12_eq⟩ := Set.ncard_eq_two.mp hcard2
  have hW₁_mem : W₁ ∈ 𝒱'.parts \ 𝒱.parts := by rw [hW12_eq]; simp
  have hW₂_mem : W₂ ∈ 𝒱'.parts \ 𝒱.parts := by rw [hW12_eq]; simp
  have hW₁_sub : W₁ ⊆ W := by
    obtain ⟨V₁, hV₁, hsub₁⟩ := hsub W₁ hW₁_mem.1
    have hV₁_not : V₁ ∉ 𝒱'.parts := by
      intro hV₁'
      obtain ⟨σ, hσ₁⟩ := 𝒱'.nonempty_of_mem hW₁_mem.1
      have heq : W₁ = V₁ := by
        by_contra hne
        exact Set.disjoint_left.mp (𝒱'.pairwiseDisjoint hW₁_mem.1 hV₁' hne) hσ₁ (hsub₁ hσ₁)
      exact hW₁_mem.2 (heq ▸ hV₁)
    have hV₁_sdiff : V₁ ∈ 𝒱.parts \ 𝒱'.parts := ⟨hV₁, hV₁_not⟩
    rw [hW_eq, Set.mem_singleton_iff] at hV₁_sdiff
    rwa [hV₁_sdiff] at hsub₁
  have hW₂_sub : W₂ ⊆ W := by
    obtain ⟨V₂, hV₂, hsub₂⟩ := hsub W₂ hW₂_mem.1
    have hV₂_not : V₂ ∉ 𝒱'.parts := by
      intro hV₂'
      obtain ⟨σ, hσ₂⟩ := 𝒱'.nonempty_of_mem hW₂_mem.1
      have heq : W₂ = V₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (𝒱'.pairwiseDisjoint hW₂_mem.1 hV₂' hne) hσ₂ (hsub₂ hσ₂)
      exact hW₂_mem.2 (heq ▸ hV₂)
    have hV₂_sdiff : V₂ ∈ 𝒱.parts \ 𝒱'.parts := ⟨hV₂, hV₂_not⟩
    rw [hW_eq, Set.mem_singleton_iff] at hV₂_sdiff
    rwa [hV₂_sdiff] at hsub₂
  have hW_union : W = W₁ ∪ W₂ := by
    apply Set.Subset.antisymm _ (Set.union_subset hW₁_sub hW₂_sub)
    intro σ hσW
    have hσK : σ ∈ K.faces := (𝒱.convex_of_mem hW_mem.1).1 hσW
    have hV'mem := multivectorOf_mem_parts 𝒱' hσK
    have hσV' := mem_multivectorOf 𝒱' hσK
    have hV'_not : multivectorOf 𝒱' σ ∉ 𝒱.parts := by
      intro hV'V
      have heq : W = multivectorOf 𝒱' σ := by
        by_contra hne
        exact Set.disjoint_left.mp (𝒱.pairwiseDisjoint hW_mem.1 hV'V hne) hσW hσV'
      exact hW_mem.2 (heq ▸ hV'mem)
    have hV'_sdiff : multivectorOf 𝒱' σ ∈ 𝒱'.parts \ 𝒱.parts := ⟨hV'mem, hV'_not⟩
    rw [hW12_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hV'_sdiff
    rcases hV'_sdiff with h1 | h2
    · exact Or.inl (h1 ▸ hσV')
    · exact Or.inr (h2 ▸ hσV')
  exact ⟨W, W₁, W₂, hW_mem.1, hW_mem.2, hW₁_mem.1, hW₁_mem.2, hW₂_mem.1, hW₂_mem.2,
    hne12, hW_union, 𝒱'.pairwiseDisjoint hW₁_mem.1 hW₂_mem.1 hne12, hW_eq, hW12_eq⟩

/-- Every multivector of $\mathcal{V}$ is contained in a multivector of $\mathcal{V}'$ when
$\mathcal{V}'$ is an atomic coarsening of $\mathcal{V}$, so $F_{\mathcal{V}} \subseteq
F_{\mathcal{V}'}$. -/
lemma IsAtomicCoarsening.multivectorOf_subset {𝒱 𝒱' : MultivectorField K}
    (hcoars : IsAtomicCoarsening K 𝒱 𝒱') (σ : Finset ι) :
    multivectorOf 𝒱 σ ⊆ multivectorOf 𝒱' σ := by
  by_cases hσ : σ ∈ K.faces
  · obtain ⟨V', hV', hsub⟩ := hcoars.1 (multivectorOf 𝒱 σ) (multivectorOf_mem_parts 𝒱 hσ)
    have heq : multivectorOf 𝒱' σ = V' :=
      multivectorOf_eq_of_mem 𝒱' hV' (hsub (mem_multivectorOf 𝒱 hσ))
    rwa [heq]
  · rw [multivectorOf_of_notMem 𝒱 hσ]
    exact Set.empty_subset _

lemma IsAtomicCoarsening.mvMap_subset {𝒱 𝒱' : MultivectorField K}
    (hcoars : IsAtomicCoarsening K 𝒱 𝒱') (σ : Finset ι) :
    mvMap K 𝒱 σ ⊆ mvMap K 𝒱' σ :=
  Set.union_subset_union_right _ (hcoars.multivectorOf_subset K σ)

/-- The unique merged multivector $V \in \mathcal{V}' \setminus \mathcal{V}$ when $\mathcal{V}'$
is an atomic coarsening of $\mathcal{V}$ (and $\emptyset$ otherwise). -/
def mergedMultivector (𝒱 𝒱' : MultivectorField K) : Set (Finset ι) :=
  @dite _ ((𝒱'.parts \ 𝒱.parts).Nonempty) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ ∅)

/-- Definitional unfolding of `mergedMultivector`. -/
lemma mergedMultivector_def (𝒱 𝒱' : MultivectorField K) :
    mergedMultivector K 𝒱 𝒱' =
      @dite _ ((𝒱'.parts \ 𝒱.parts).Nonempty) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h)
        (fun _ ↦ ∅) := rfl

/-- When $\mathcal{V}' \setminus \mathcal{V}$ is empty, `mergedMultivector K 𝒱 𝒱' = ∅`. -/
@[simp]
lemma mergedMultivector_of_not_nonempty {𝒱 𝒱' : MultivectorField K}
    (h : ¬ (𝒱'.parts \ 𝒱.parts).Nonempty) :
    mergedMultivector K 𝒱 𝒱' = ∅ := by
  simp [mergedMultivector, h]

/-- When $\mathcal{V}' \setminus \mathcal{V}$ is nonempty, `mergedMultivector K 𝒱 𝒱'` belongs to
$\mathcal{V}' \setminus \mathcal{V}$. -/
lemma mergedMultivector_mem_of_nonempty {𝒱 𝒱' : MultivectorField K}
    (h : (𝒱'.parts \ 𝒱.parts).Nonempty) :
    mergedMultivector K 𝒱 𝒱' ∈ 𝒱'.parts \ 𝒱.parts := by
  simp only [mergedMultivector, h, ↓reduceDIte]
  exact Classical.choose_spec h

lemma IsAtomicCoarsening.mergedMultivector_mem_sdiff {𝒱 𝒱' : MultivectorField K}
    (hcoars : IsAtomicCoarsening K 𝒱 𝒱') :
    mergedMultivector K 𝒱 𝒱' ∈ 𝒱'.parts \ 𝒱.parts := by
  have hne : (𝒱'.parts \ 𝒱.parts).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hcoars.2.1]; exact one_ne_zero)
  simp only [mergedMultivector, hne, ↓reduceDIte]
  exact Classical.choose_spec hne

lemma IsAtomicCoarsening.sdiff_eq_singleton_mergedMultivector {𝒱 𝒱' : MultivectorField K}
    (hcoars : IsAtomicCoarsening K 𝒱 𝒱') :
    𝒱'.parts \ 𝒱.parts = {mergedMultivector K 𝒱 𝒱'} := by
  obtain ⟨V, hV⟩ := Set.ncard_eq_one.mp hcoars.2.1
  have hmem := hcoars.mergedMultivector_mem_sdiff K
  rw [hV, Set.mem_singleton_iff] at hmem
  rw [hV, hmem]

end AtomicRearrangements

/-! ### 3. The Tracking Protocol (Section 3) -/

section TrackingProtocol

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type*) [Field 𝔽]

/-- Classification of the four continuation cases in Step 1(a–d) of the Tracking Protocol. -/
inductive ContinuationCase : Type
  | refinement : ContinuationCase
  | coarsenWithin : ContinuationCase
  | coarsenOutside : ContinuationCase
  | coarsenBetween : ContinuationCase
  deriving DecidableEq, Repr

/-- Outcome of one step of the Tracking Protocol (Steps 1(a–e) and 2(f–g)) applied to an isolated
invariant set $S$ under $\mathcal{V}$ across an atomic rearrangement $\mathcal{V}'$. -/
inductive TrackingOutcome (ι : Type*) : Type _
  | continuation (case : ContinuationCase) (S' : Set (Finset ι)) : TrackingOutcome ι
  | persistence (S' : Set (Finset ι)) : TrackingOutcome ι
  | impossible (S' : Set (Finset ι)) : TrackingOutcome ι

/-- The tracked isolated invariant set $S'$ under $\mathcal{V}'$ produced by a tracking step. -/
def TrackingOutcome.targetSet {ι : Type*} : TrackingOutcome ι → Set (Finset ι)
  | .continuation _ S' => S'
  | .persistence S' => S'
  | .impossible S' => S'

/-- **Tracking Protocol (Section 3, Steps 1(a–e) and 2(f–g))**: given a nonempty isolated
invariant set $S$ under $\mathcal{V}$ and an atomic rearrangement $\mathcal{V}'$ of $\mathcal{V}$,
selects the tracked isolated invariant set $S'$ under $\mathcal{V}'$ via continuation
(Step 1) or persistence (Step 2). -/
def trackingProtocolStep (𝒱 𝒱' : MultivectorField K) (S : Set (Finset ι)) :
    TrackingOutcome ι :=
  @dite _ (IsAtomicRefinement K 𝒱 𝒱') (Classical.propDecidable _)
    (fun _ ↦ .continuation .refinement (invPart K 𝔽 𝒱' S))
    (fun _ ↦
      let V := mergedMultivector K 𝒱 𝒱'
      @dite _ (V ⊆ S) (Classical.propDecidable _)
        (fun _ ↦ .continuation .coarsenWithin (invPart K 𝔽 𝒱' S))
        (fun _ ↦
          @dite _ (Disjoint V S) (Classical.propDecidable _)
            (fun _ ↦ .continuation .coarsenOutside (invPart K 𝔽 𝒱' S))
            (fun _ ↦
              let A := convexVCompatibleHull K 𝒱' (S ∪ V)
              let S' := invPart K 𝔽 𝒱' A
              @dite _ (invPart K 𝔽 𝒱 A = S) (Classical.propDecidable _)
                (fun _ ↦ .continuation .coarsenBetween S')
                (fun _ ↦
                  let B := closure K S ∪ closure K S'
                  @dite _ (IsIsolatingSet K 𝔽 𝒱 S B ∧ IsIsolatingSet K 𝔽 𝒱' S' B)
                    (Classical.propDecidable _)
                    (fun _ ↦ .persistence S')
                    (fun _ ↦ .impossible S')))))

/-- Definitional unfolding of `trackingProtocolStep`. -/
lemma trackingProtocolStep_def (𝒱 𝒱' : MultivectorField K) (S : Set (Finset ι)) :
    trackingProtocolStep K 𝔽 𝒱 𝒱' S =
      @dite _ (IsAtomicRefinement K 𝒱 𝒱') (Classical.propDecidable _)
        (fun _ ↦ .continuation .refinement (invPart K 𝔽 𝒱' S))
        (fun _ ↦
          let V := mergedMultivector K 𝒱 𝒱'
          @dite _ (V ⊆ S) (Classical.propDecidable _)
            (fun _ ↦ .continuation .coarsenWithin (invPart K 𝔽 𝒱' S))
            (fun _ ↦
              @dite _ (Disjoint V S) (Classical.propDecidable _)
                (fun _ ↦ .continuation .coarsenOutside (invPart K 𝔽 𝒱' S))
                (fun _ ↦
                  let A := convexVCompatibleHull K 𝒱' (S ∪ V)
                  let S' := invPart K 𝔽 𝒱' A
                  @dite _ (invPart K 𝔽 𝒱 A = S) (Classical.propDecidable _)
                    (fun _ ↦ .continuation .coarsenBetween S')
                    (fun _ ↦
                      let B := closure K S ∪ closure K S'
                      @dite _ (IsIsolatingSet K 𝔽 𝒱 S B ∧ IsIsolatingSet K 𝔽 𝒱' S' B)
                        (Classical.propDecidable _)
                        (fun _ ↦ .persistence S')
                        (fun _ ↦ .impossible S'))))) := rfl

omit [LinearOrder ι] in
/-- An atomic refinement cannot simultaneously be an atomic coarsening. -/
lemma IsAtomicRefinement.not_isAtomicCoarsening {𝒱 𝒱' : MultivectorField K}
    (href : IsAtomicRefinement K 𝒱 𝒱') : ¬ IsAtomicCoarsening K 𝒱 𝒱' := by
  intro hcoars
  have h1 := href.2.1
  have h2 := hcoars.2.2
  omega

/-- Exact characterization of continuation outcomes of `trackingProtocolStep`. -/
lemma trackingProtocolStep_eq_continuation_iff
    {𝒱 𝒱' : MultivectorField K}
    (S S' : Set (Finset ι)) (c : ContinuationCase) :
    trackingProtocolStep K 𝔽 𝒱 𝒱' S = .continuation c S' ↔
      (c = .refinement ∧ IsAtomicRefinement K 𝒱 𝒱' ∧ S' = invPart K 𝔽 𝒱' S) ∨
      (c = .coarsenWithin ∧ ¬ IsAtomicRefinement K 𝒱 𝒱' ∧
        mergedMultivector K 𝒱 𝒱' ⊆ S ∧ S' = invPart K 𝔽 𝒱' S) ∨
      (c = .coarsenOutside ∧ ¬ IsAtomicRefinement K 𝒱 𝒱' ∧
        ¬ (mergedMultivector K 𝒱 𝒱' ⊆ S) ∧ Disjoint (mergedMultivector K 𝒱 𝒱') S ∧
        S' = invPart K 𝔽 𝒱' S) ∨
      (c = .coarsenBetween ∧ ¬ IsAtomicRefinement K 𝒱 𝒱' ∧
        ¬ (mergedMultivector K 𝒱 𝒱' ⊆ S) ∧ ¬ Disjoint (mergedMultivector K 𝒱 𝒱') S ∧
        invPart K 𝔽 𝒱 (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')) = S ∧
        S' = invPart K 𝔽 𝒱' (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱'))) := by
  dsimp only [trackingProtocolStep]
  by_cases href : IsAtomicRefinement K 𝒱 𝒱'
  · rw [dite_eq_left href]
    refine ⟨(by rintro ⟨⟩; exact Or.inl ⟨rfl, href, rfl⟩), ?_⟩
    rintro (⟨rfl, -, rfl⟩ | ⟨-, h, -, -⟩ | ⟨-, h, -, -, -⟩ | ⟨-, h, -, -, -, -⟩) <;>
      first | rfl | exact (h href).elim
  · rw [dite_eq_right href]
    by_cases hsub : mergedMultivector K 𝒱 𝒱' ⊆ S
    · rw [dite_eq_left hsub]
      refine ⟨(by rintro ⟨⟩; exact Or.inr (Or.inl ⟨rfl, href, hsub, rfl⟩)), ?_⟩
      rintro (⟨-, h, -⟩ | ⟨rfl, -, -, rfl⟩ | ⟨-, -, h, -, -⟩ | ⟨-, -, h, -, -, -⟩) <;>
        first | rfl | exact (href h).elim | exact (h hsub).elim
    · rw [dite_eq_right hsub]
      by_cases hdisj : Disjoint (mergedMultivector K 𝒱 𝒱') S
      · rw [dite_eq_left hdisj]
        refine ⟨(by rintro ⟨⟩; exact Or.inr (Or.inr (Or.inl ⟨rfl, href, hsub, hdisj, rfl⟩))), ?_⟩
        rintro (⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨rfl, -, -, -, rfl⟩ | ⟨-, -, -, h, -, -⟩) <;>
          first | rfl | exact (href h).elim | exact (hsub h).elim | exact (h hdisj).elim
      · rw [dite_eq_right hdisj]
        by_cases hinv :
            invPart K 𝔽 𝒱 (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')) = S
        · rw [dite_eq_left hinv]
          refine ⟨(by
            rintro ⟨⟩
            exact Or.inr (Or.inr (Or.inr ⟨rfl, href, hsub, hdisj, hinv, rfl⟩))), ?_⟩
          rintro (⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨rfl, -, -, -, -, rfl⟩) <;>
            first | rfl | exact (href h).elim | exact (hsub h).elim | exact (hdisj h).elim
        · rw [dite_eq_right hinv]
          refine ⟨?_, ?_⟩
          · by_cases hisol :
              IsIsolatingSet K 𝔽 𝒱 S
                (closure K S ∪ closure K (invPart K 𝔽 𝒱'
                  (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')))) ∧
              IsIsolatingSet K 𝔽 𝒱'
                (invPart K 𝔽 𝒱' (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')))
                (closure K S ∪ closure K (invPart K 𝔽 𝒱'
                  (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱'))))
            · rw [dite_eq_left hisol]; intro h; cases h
            · rw [dite_eq_right hisol]; intro h; cases h
          · rintro (⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, -, -, h, -⟩) <;>
              first | exact (href h).elim | exact (hsub h).elim |
                      exact (hdisj h).elim | exact (hinv h).elim

/-- Exact characterization of persistence outcomes of `trackingProtocolStep`. -/
lemma trackingProtocolStep_eq_persistence_iff
    {𝒱 𝒱' : MultivectorField K} (S S' : Set (Finset ι)) :
    trackingProtocolStep K 𝔽 𝒱 𝒱' S = .persistence S' ↔
      let V := mergedMultivector K 𝒱 𝒱'
      let A := convexVCompatibleHull K 𝒱' (S ∪ V)
      let T := invPart K 𝔽 𝒱' A
      let B := closure K S ∪ closure K T
      ¬ IsAtomicRefinement K 𝒱 𝒱' ∧
      ¬ (V ⊆ S) ∧ ¬ Disjoint V S ∧ invPart K 𝔽 𝒱 A ≠ S ∧
      IsIsolatingSet K 𝔽 𝒱 S B ∧ IsIsolatingSet K 𝔽 𝒱' T B ∧ S' = T := by
  dsimp only [trackingProtocolStep]
  by_cases href : IsAtomicRefinement K 𝒱 𝒱'
  · rw [dite_eq_left href]
    exact ⟨(by intro h; cases h), (by rintro ⟨h, -⟩; exact (h href).elim)⟩
  · rw [dite_eq_right href]
    by_cases hsub : mergedMultivector K 𝒱 𝒱' ⊆ S
    · rw [dite_eq_left hsub]
      exact ⟨(by intro h; cases h), (by rintro ⟨-, h, -⟩; exact (h hsub).elim)⟩
    · rw [dite_eq_right hsub]
      by_cases hdisj : Disjoint (mergedMultivector K 𝒱 𝒱') S
      · rw [dite_eq_left hdisj]
        exact ⟨(by intro h; cases h), (by rintro ⟨-, -, h, -⟩; exact (h hdisj).elim)⟩
      · rw [dite_eq_right hdisj]
        by_cases hinv :
            invPart K 𝔽 𝒱 (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')) = S
        · rw [dite_eq_left hinv]
          exact ⟨(by intro h; cases h), (by rintro ⟨-, -, -, h, -⟩; exact (h hinv).elim)⟩
        · rw [dite_eq_right hinv]
          by_cases hisol :
            IsIsolatingSet K 𝔽 𝒱 S
              (closure K S ∪ closure K (invPart K 𝔽 𝒱'
                (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')))) ∧
            IsIsolatingSet K 𝔽 𝒱'
              (invPart K 𝔽 𝒱' (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')))
              (closure K S ∪ closure K (invPart K 𝔽 𝒱'
                (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱'))))
          · rw [dite_eq_left hisol]
            exact ⟨(by rintro ⟨⟩; exact ⟨href, hsub, hdisj, hinv, hisol.1, hisol.2, rfl⟩),
                   (by rintro ⟨-, -, -, -, -, -, rfl⟩; rfl)⟩
          · rw [dite_eq_right hisol]
            exact ⟨(by intro h; cases h),
                   (by rintro ⟨-, -, -, -, h1, h2, -⟩; exact (hisol ⟨h1, h2⟩).elim)⟩

omit [LinearOrder ι] in
/-- If $\mathcal{V}'$ is an atomic refinement of $\mathcal{V}$, every $\mathcal{V}$-compatible set
$A$ is also $\mathcal{V}'$-compatible. -/
lemma IsVCompatible.of_isAtomicRefinement {𝒱 𝒱' : MultivectorField K}
    (href : IsAtomicRefinement K 𝒱 𝒱') {A : Set (Finset ι)}
    (hA : IsVCompatible K 𝒱 A) : IsVCompatible K 𝒱' A := by
  refine ⟨hA.1, fun σ hσ ↦ ?_⟩
  have hσK : σ ∈ K.faces := hA.1 hσ
  obtain ⟨W, hWV, hsub⟩ := href.1 (multivectorOf 𝒱' σ) (multivectorOf_mem_parts 𝒱' hσK)
  have heq : multivectorOf 𝒱 σ = W :=
    multivectorOf_eq_of_mem 𝒱 hWV (hsub (mem_multivectorOf 𝒱' hσK))
  exact hsub.trans (heq ▸ hA.2 hσ)

omit [LinearOrder ι] in
/-- If $\mathcal{V}'$ is an atomic coarsening of $\mathcal{V}$ with merged multivector $V$, and
$V \subseteq A$ or $V \cap A = \emptyset$, then every $\mathcal{V}$-compatible set $A$ is also
$\mathcal{V}'$-compatible. -/
lemma IsVCompatible.of_isAtomicCoarsening {𝒱 𝒱' : MultivectorField K}
    (hcoars : IsAtomicCoarsening K 𝒱 𝒱') {A : Set (Finset ι)}
    (hA : IsVCompatible K 𝒱 A)
    (hV : mergedMultivector K 𝒱 𝒱' ⊆ A ∨ Disjoint (mergedMultivector K 𝒱 𝒱') A) :
    IsVCompatible K 𝒱' A := by
  refine ⟨hA.1, fun σ hσ ↦ ?_⟩
  have hσK : σ ∈ K.faces := hA.1 hσ
  by_cases hmem : multivectorOf 𝒱' σ ∈ 𝒱.parts
  · have heq : multivectorOf 𝒱 σ = multivectorOf 𝒱' σ :=
      multivectorOf_eq_of_mem 𝒱 hmem (mem_multivectorOf 𝒱' hσK)
    exact heq ▸ hA.2 hσ
  · have hsdiff : multivectorOf 𝒱' σ ∈ 𝒱'.parts \ 𝒱.parts :=
      ⟨multivectorOf_mem_parts 𝒱' hσK, hmem⟩
    rw [hcoars.sdiff_eq_singleton_mergedMultivector K, Set.mem_singleton_iff] at hsdiff
    rw [hsdiff]
    rcases hV with hsub | hdisj
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj (hsdiff ▸ mem_multivectorOf 𝒱' hσK) hσ).elim

/-- Every outcome of the Tracking Protocol applied to an isolated invariant set $S$ under
$\mathcal{V}$ across an atomic rearrangement $\mathcal{V}'$ produces an isolated invariant set
$S'$ under $\mathcal{V}'$. -/
theorem trackingProtocolStep_targetSet_isIsolatedInvariantSet
    {𝒱 𝒱' : MultivectorField K} (hrearr : IsAtomicRearrangement K 𝒱 𝒱')
    {S : Set (Finset ι)} (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) :
    IsIsolatedInvariantSet K 𝔽 𝒱' (trackingProtocolStep K 𝔽 𝒱 𝒱' S).targetSet := by
  obtain ⟨hconvS, hcompS⟩ :=
    (hS.isInvariantSet.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible K 𝔽).mp hS
  dsimp [trackingProtocolStep]
  by_cases href : IsAtomicRefinement K 𝒱 𝒱'
  · simp only [href, TrackingOutcome.targetSet]
    exact invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible K 𝔽 hconvS
      (hcompS.of_isAtomicRefinement K href)
  · simp only [href]
    have hcoars : IsAtomicCoarsening K 𝒱 𝒱' := hrearr.resolve_left href
    by_cases hsub : mergedMultivector K 𝒱 𝒱' ⊆ S
    · simp only [hsub, TrackingOutcome.targetSet]
      exact invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible K 𝔽 hconvS
        (hcompS.of_isAtomicCoarsening K hcoars (Or.inl hsub))
    · simp only [hsub]
      by_cases hdisj : Disjoint (mergedMultivector K 𝒱 𝒱') S
      · simp only [hdisj, TrackingOutcome.targetSet]
        exact invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible K 𝔽 hconvS
          (hcompS.of_isAtomicCoarsening K hcoars (Or.inr hdisj))
      · simp only [hdisj]
        have hVK : mergedMultivector K 𝒱 𝒱' ⊆ K.faces :=
          (𝒱'.convex_of_mem (hcoars.mergedMultivector_mem_sdiff K).1).1
        have hSVK : S ∪ mergedMultivector K 𝒱 𝒱' ⊆ K.faces :=
          Set.union_subset hS.subset_faces hVK
        have hconvA := isConvex_convexVCompatibleHull K (𝒱 := 𝒱') hSVK
        have hcompA := isVCompatible_convexVCompatibleHull K (𝒱 := 𝒱') hSVK
        split_ifs with h1
        · exact h1.elim
        · dsimp [TrackingOutcome.targetSet]
          exact invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible K 𝔽 hconvA hcompA
        · dsimp [TrackingOutcome.targetSet]
          exact invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible K 𝔽 hconvA hcompA
        · dsimp [TrackingOutcome.targetSet]
          exact invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible K 𝔽 hconvA hcompA

end TrackingProtocol

/-! ### 4. Proposition 4: connectivity of multivector fields via atomic rearrangements -/

section Connectivity

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The finest multivector field $\mathcal{W} = \{\{\sigma\} \mid \sigma \in K\}$ in which every
simplex forms a singleton multivector. -/
def singletonMultivectorField : MultivectorField K where
  parts := Set.range (fun σ : K.faces ↦ ({σ.1} : Set (Finset ι)))
  nonempty_of_mem := by
    rintro _ ⟨σ, rfl⟩
    exact Set.singleton_nonempty σ.1
  convex_of_mem := by
    rintro _ ⟨σ, rfl⟩
    exact isConvex_singleton K σ.2
  pairwiseDisjoint := by
    rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ hne
    dsimp [Function.onFun, id] at hne ⊢
    rw [Set.disjoint_singleton]
    intro heq
    exact hne (congrArg singleton heq)
  sUnion_eq := by
    apply Set.Subset.antisymm
    · rintro τ ⟨_, ⟨σ, rfl⟩, hτ⟩
      rw [Set.mem_singleton_iff] at hτ
      exact hτ ▸ σ.2
    · intro σ hσ
      exact ⟨{σ}, ⟨⟨σ, hσ⟩, rfl⟩, Set.mem_singleton σ⟩

/-- Splitting a multivector $V \in \mathcal{V}$ along a maximal face $\sigma \in V$ (when
$|V| \ge 2$) yields a valid multivector field $\mathcal{V}_1$ that is an atomic refinement of
$\mathcal{V}$. -/
lemma exists_atomicRefinement_step {𝒱 : MultivectorField K} {V : Set (Finset ι)}
    (hV : V ∈ 𝒱.parts) {σ : Finset ι} (hσV : σ ∈ V)
    (hmax : ∀ τ ∈ V, σ ⊆ τ → τ = σ) (hne : (V \ {σ}).Nonempty) :
    ∃ 𝒱₁ : MultivectorField K,
      IsAtomicRefinement K 𝒱 𝒱₁ ∧
      𝒱₁.parts = (𝒱.parts \ {V}) ∪ {{σ}, V \ {σ}} := by
  have hσK : σ ∈ K.faces := (𝒱.convex_of_mem hV).1 hσV
  have hconv_rem : IsConvex K (V \ {σ}) := by
    refine ⟨Set.sdiff_subset.trans (𝒱.convex_of_mem hV).1, fun τ₁ τ₂ ρ hτ₁ hτ₂ hρK h₁ρ hρ₂ ↦ ?_⟩
    refine ⟨(𝒱.convex_of_mem hV).2 hτ₁.1 hτ₂.1 hρK h₁ρ hρ₂, fun hρσ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hρσ
    subst hρσ
    exact hτ₂.2 (Set.mem_singleton_iff.mpr (hmax τ₂ hτ₂.1 hρ₂))
  have hnot_sing : ({σ} : Set (Finset ι)) ∉ 𝒱.parts := by
    intro hmem
    have heq : V = {σ} := by
      by_contra hneV
      exact Set.disjoint_left.mp (𝒱.pairwiseDisjoint hV hmem hneV) hσV (Set.mem_singleton σ)
    obtain ⟨τ, hτ⟩ := hne
    rw [heq] at hτ
    exact hτ.2 hτ.1
  have hnot_rem : V \ {σ} ∉ 𝒱.parts := by
    intro hmem
    obtain ⟨τ, hτ⟩ := hne
    have heq : V = V \ {σ} := by
      by_contra hneV
      exact Set.disjoint_left.mp (𝒱.pairwiseDisjoint hV hmem hneV) hτ.1 hτ
    have hσ_in : σ ∈ V \ {σ} := heq ▸ hσV
    exact hσ_in.2 (Set.mem_singleton σ)
  let parts₁ : Set (Set (Finset ι)) := (𝒱.parts \ {V}) ∪ {{σ}, V \ {σ}}
  have hdisj_sr : Disjoint ({σ} : Set (Finset ι)) (V \ {σ}) :=
    Set.disjoint_singleton_left.mpr fun h ↦ h.2 (Set.mem_singleton σ)
  let 𝒱₁ : MultivectorField K :=
    { parts := parts₁
      nonempty_of_mem := by
        rintro U (hU | hU | hU)
        · exact 𝒱.nonempty_of_mem hU.1
        · rw [hU]; exact Set.singleton_nonempty σ
        · rw [Set.mem_singleton_iff] at hU; rwa [hU]
      convex_of_mem := by
        rintro U (hU | hU | hU)
        · exact 𝒱.convex_of_mem hU.1
        · rw [hU]; exact isConvex_singleton K hσK
        · rw [Set.mem_singleton_iff] at hU; rwa [hU]
      pairwiseDisjoint := by
        rintro U₁ (hU₁ | hU₁ | hU₁) U₂ (hU₂ | hU₂ | hU₂) hneU
        · exact 𝒱.pairwiseDisjoint hU₁.1 hU₂.1 hneU
        · rw [hU₂]
          exact Disjoint.mono_right (Set.singleton_subset_iff.mpr hσV)
            (𝒱.pairwiseDisjoint hU₁.1 hV hU₁.2)
        · rw [Set.mem_singleton_iff] at hU₂; rw [hU₂]
          exact Disjoint.mono_right Set.sdiff_subset (𝒱.pairwiseDisjoint hU₁.1 hV hU₁.2)
        · rw [hU₁]
          exact Disjoint.mono_left (Set.singleton_subset_iff.mpr hσV)
            (𝒱.pairwiseDisjoint hV hU₂.1 (Ne.symm hU₂.2))
        · exact (hneU (hU₁.trans hU₂.symm)).elim
        · rw [Set.mem_singleton_iff] at hU₂; rw [hU₁, hU₂]
          exact hdisj_sr
        · rw [Set.mem_singleton_iff] at hU₁; rw [hU₁]
          exact Disjoint.mono_left Set.sdiff_subset
            (𝒱.pairwiseDisjoint hV hU₂.1 (Ne.symm hU₂.2))
        · rw [Set.mem_singleton_iff] at hU₁; rw [hU₁, hU₂]
          exact hdisj_sr.symm
        · rw [Set.mem_singleton_iff] at hU₁ hU₂
          exact (hneU (hU₁.trans hU₂.symm)).elim
      sUnion_eq := by
        apply Set.Subset.antisymm
        · rintro τ ⟨U, (hU | hU | hU), hτU⟩
          · exact (𝒱.convex_of_mem hU.1).1 hτU
          · rw [hU, Set.mem_singleton_iff] at hτU; exact hτU ▸ hσK
          · rw [Set.mem_singleton_iff] at hU; rw [hU] at hτU
            exact (hconv_rem.1) hτU
        · intro τ hτK
          have hτV := mem_multivectorOf 𝒱 hτK
          have hτV_mem := multivectorOf_mem_parts 𝒱 hτK
          by_cases heqV : multivectorOf 𝒱 τ = V
          · rw [heqV] at hτV
            by_cases hτσ : τ = σ
            · subst hτσ
              exact ⟨{τ}, Or.inr (Or.inl rfl), Set.mem_singleton τ⟩
            · exact ⟨V \ {σ}, Or.inr (Or.inr rfl), ⟨hτV, hτσ⟩⟩
          · exact ⟨multivectorOf 𝒱 τ, Or.inl ⟨hτV_mem, heqV⟩, hτV⟩ }
  refine ⟨𝒱₁, ⟨?_, ?_, ?_⟩, rfl⟩
  · rintro U (hU | hU | hU)
    · exact ⟨U, hU.1, Set.Subset.refl U⟩
    · rw [hU]; exact ⟨V, hV, Set.singleton_subset_iff.mpr hσV⟩
    · rw [Set.mem_singleton_iff] at hU; rw [hU]; exact ⟨V, hV, Set.sdiff_subset⟩
  · have hsdiff : 𝒱.parts \ 𝒱₁.parts = {V} := by
      apply Set.Subset.antisymm
      · intro U hU
        by_contra hneV
        exact hU.2 (Or.inl ⟨hU.1, hneV⟩)
      · rintro U hU
        rw [Set.mem_singleton_iff] at hU
        subst hU
        refine ⟨hV, ?_⟩
        rintro (h1 | h1 | h1)
        · exact h1.2 rfl
        · exact hnot_sing (h1 ▸ hV)
        · rw [Set.mem_singleton_iff] at h1
          exact hnot_rem (h1 ▸ hV)
    rw [hsdiff, Set.ncard_singleton]
  · have hsdiff : 𝒱₁.parts \ 𝒱.parts = {{σ}, V \ {σ}} := by
      apply Set.Subset.antisymm
      · rintro U ⟨(hU | hU | hU), hUnot⟩
        · exact (hUnot hU.1).elim
        · exact Or.inl hU
        · exact Or.inr hU
      · rintro U (hU | hU)
        · rw [hU]; exact ⟨Or.inr (Or.inl rfl), hnot_sing⟩
        · rw [Set.mem_singleton_iff] at hU; rw [hU]
          exact ⟨Or.inr (Or.inr rfl), hnot_rem⟩
    have hne_pair : ({σ} : Set (Finset ι)) ≠ V \ {σ} := by
      intro heq
      have hmem : σ ∈ V \ {σ} := heq ▸ Set.mem_singleton σ
      exact hmem.2 (Set.mem_singleton σ)
    rw [hsdiff, Set.ncard_pair hne_pair]

/-- Every multivector field $\mathcal{V}$ on a finite simplicial complex $K$ refines to the
singleton multivector field $\mathcal{W} = \{\{\sigma\} \mid \sigma \in K\}$ through a finite
sequence of atomic refinements. -/
theorem exists_atomicRefinement_chain_to_singleton [Finite K.faces] (𝒱 : MultivectorField K) :
    ∃ (m : ℕ) (seq : Fin (m + 1) → MultivectorField K),
      seq 0 = 𝒱 ∧
      seq (Fin.last m) = singletonMultivectorField K ∧
      ∀ i : Fin m, IsAtomicRefinement K (seq i.castSucc) (seq i.succ) := by
  have : Fintype K.faces := Fintype.ofFinite K.faces
  let excess (𝒰 : MultivectorField K) : ℕ :=
    ∑ V ∈ ((Set.toFinite K.faces).powerset.subset
      (fun V hV ↦ (𝒰.convex_of_mem hV).1)).toFinset, (V.ncard - 1)
  suffices hgen : ∀ (k : ℕ) (𝒰 : MultivectorField K), excess 𝒰 ≤ k →
      ∃ (m : ℕ) (seq : Fin (m + 1) → MultivectorField K),
        seq 0 = 𝒰 ∧
        seq (Fin.last m) = singletonMultivectorField K ∧
        ∀ i : Fin m, IsAtomicRefinement K (seq i.castSucc) (seq i.succ) from
    hgen (excess 𝒱) 𝒱 le_rfl
  intro k
  induction k with
  | zero =>
    intro 𝒰 hk
    have hzero : excess 𝒰 = 0 := Nat.eq_zero_of_le_zero hk
    refine ⟨0, fun _ ↦ 𝒰, rfl, ?_, fun i ↦ Fin.elim0 i⟩
    have hfin : 𝒰.parts.Finite :=
      (Set.toFinite K.faces).powerset.subset (fun V hV ↦ (𝒰.convex_of_mem hV).1)
    have hall1 : ∀ V ∈ 𝒰.parts, V.ncard ≤ 1 := by
      intro V hV
      have hmem : V ∈ hfin.toFinset := hfin.mem_toFinset.mpr hV
      have hterm : V.ncard - 1 = 0 :=
        Finset.sum_eq_zero_iff.mp hzero V hmem
      omega
    ext V
    constructor
    · intro hV
      have hVfin : V.Finite := (Set.toFinite K.faces).subset (𝒰.convex_of_mem hV).1
      obtain ⟨σ, hσV⟩ := 𝒰.nonempty_of_mem hV
      have hsub : V ⊆ {σ} := by
        intro τ hτV
        by_contra hne
        have hpair : ({σ, τ} : Set (Finset ι)) ⊆ V := Set.pair_subset hσV hτV
        have h2 : 2 ≤ V.ncard := by
          rw [← Set.ncard_pair (Ne.symm hne)]
          exact Set.ncard_le_ncard hpair hVfin
        have := hall1 V hV
        omega
      have hVeq : V = {σ} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hσV)
      exact ⟨⟨σ, (𝒰.convex_of_mem hV).1 hσV⟩, hVeq.symm⟩
    · rintro ⟨⟨σ, hσK⟩, rfl⟩
      have hmem := multivectorOf_mem_parts 𝒰 hσK
      have hσmv := mem_multivectorOf 𝒰 hσK
      have hVfin : (multivectorOf 𝒰 σ).Finite :=
        (Set.toFinite K.faces).subset (multivectorOf_subset_faces 𝒰 σ)
      have hsub : multivectorOf 𝒰 σ ⊆ {σ} := by
        intro τ hτV
        by_contra hne
        have hpair : ({σ, τ} : Set (Finset ι)) ⊆ multivectorOf 𝒰 σ :=
          Set.pair_subset hσmv hτV
        have h2 : 2 ≤ (multivectorOf 𝒰 σ).ncard := by
          rw [← Set.ncard_pair (Ne.symm hne)]
          exact Set.ncard_le_ncard hpair hVfin
        have := hall1 _ hmem
        omega
      have heq : multivectorOf 𝒰 σ = {σ} :=
        Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hσmv)
      dsimp
      rwa [← heq]
  | succ k ih =>
    intro 𝒰 hk
    by_cases hle : excess 𝒰 ≤ k
    · exact ih 𝒰 hle
    · have hgt : 0 < excess 𝒰 := by omega
      have hfin : 𝒰.parts.Finite :=
        (Set.toFinite K.faces).powerset.subset
          (fun V hV ↦ (𝒰.convex_of_mem hV).1)
      obtain ⟨V, hV_mem, hV_pos⟩ := Finset.sum_pos_iff.mp hgt
      have hV : V ∈ 𝒰.parts := hfin.mem_toFinset.mp hV_mem
      have hV2 : 2 ≤ V.ncard := by omega
      have hVfin : V.Finite := (Set.toFinite K.faces).subset (𝒰.convex_of_mem hV).1
      have hVne_fin : hVfin.toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := 𝒰.nonempty_of_mem hV
        exact ⟨x, hVfin.mem_toFinset.mpr hx⟩
      obtain ⟨σ, hσ_fin, hmax_fin⟩ := hVfin.toFinset.exists_maximal hVne_fin
      have hσV : σ ∈ V := hVfin.mem_toFinset.mp hσ_fin
      have hmax : ∀ τ ∈ V, σ ⊆ τ → τ = σ := by
        intro τ hτV hστ
        exact Finset.Subset.antisymm (hmax_fin (hVfin.mem_toFinset.mpr hτV) hστ) hστ
      have hrem_ne : (V \ {σ}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have hle1 : V.ncard ≤ 1 :=
          (Set.ncard_le_ncard hempty (Set.finite_singleton σ)).trans
            (by rw [Set.ncard_singleton])
        omega
      obtain ⟨𝒰₁, href, hparts₁⟩ := exists_atomicRefinement_step K hV hσV hmax hrem_ne
      have hfin₁ : 𝒰₁.parts.Finite :=
        (Set.toFinite K.faces).powerset.subset
          (fun U hU ↦ (𝒰₁.convex_of_mem hU).1)
      have hnot_sing : ({σ} : Set (Finset ι)) ∉ 𝒰.parts := by
        intro hmem
        have heq : V = {σ} := by
          by_contra hneV
          exact Set.disjoint_left.mp (𝒰.pairwiseDisjoint hV hmem hneV) hσV (Set.mem_singleton σ)
        rw [heq, Set.ncard_singleton] at hV2
        omega
      have hnot_rem : V \ {σ} ∉ 𝒰.parts := by
        intro hmem
        obtain ⟨τ, hτ⟩ := hrem_ne
        have heq : V = V \ {σ} := by
          by_contra hneV
          exact Set.disjoint_left.mp (𝒰.pairwiseDisjoint hV hmem hneV) hτ.1 hτ
        have hσ_in : σ ∈ V \ {σ} := heq ▸ hσV
        exact hσ_in.2 (Set.mem_singleton σ)
      have hne_pair : ({σ} : Set (Finset ι)) ≠ V \ {σ} := by
        intro heq
        have hmem : σ ∈ V \ {σ} := heq ▸ Set.mem_singleton σ
        exact hmem.2 (Set.mem_singleton σ)
      have hrem_card : (V \ {σ}).ncard = V.ncard - 1 :=
        Set.ncard_sdiff_singleton_of_mem hσV
      have htoFinset₁ : hfin₁.toFinset =
          insert {σ} (insert (V \ {σ}) (hfin.toFinset.erase V)) := by
        ext U
        simp only [Set.Finite.mem_toFinset, hparts₁, Finset.mem_insert, Finset.mem_erase,
          Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
        tauto
      have hexcess₁ : excess 𝒰₁ + 1 = excess 𝒰 := by
        dsimp [excess]
        rw [htoFinset₁,
          Finset.sum_insert (by simp [hnot_sing, hne_pair]),
          Finset.sum_insert (by simp [hnot_rem]),
          Set.ncard_singleton, Nat.sub_self, zero_add, hrem_card]
        have hV_split := Finset.add_sum_erase hfin.toFinset (fun U ↦ U.ncard - 1) hV_mem
        omega
      obtain ⟨m, seq, hseq0, hseqm, hseq_step⟩ := ih 𝒰₁ (by omega)
      refine ⟨m + 1, Fin.cons 𝒰 seq, rfl, ?_, fun i ↦ ?_⟩
      · have hlast : (Fin.last (m + 1) : Fin (m + 1 + 1)) = (Fin.last m).succ := rfl
        rw [hlast, Fin.cons_succ]
        exact hseqm
      · refine Fin.cases ?_ ?_ i
        · simpa [hseq0] using href
        · intro j
          simpa using hseq_step j

/-- **Proposition 4**: for any two multivector fields $\mathcal{V}$ and $\mathcal{V}'$ on a
finite simplicial complex $K$, there exists a sequence $\mathcal{V} = \mathcal{V}_0,
\mathcal{V}_1, \ldots, \mathcal{V}_m = \mathcal{V}'$ where each $\mathcal{V}_{i+1}$ is an atomic
rearrangement of $\mathcal{V}_i$. -/
theorem exists_atomicRearrangement_chain [Finite K.faces] (𝒱 𝒱' : MultivectorField K) :
    ∃ (m : ℕ) (seq : Fin (m + 1) → MultivectorField K),
      seq 0 = 𝒱 ∧
      seq (Fin.last m) = 𝒱' ∧
      ∀ i : Fin m, IsAtomicRearrangement K (seq i.castSucc) (seq i.succ) := by
  obtain ⟨m₁, seq₁, h1_0, h1_end, h1_step⟩ := exists_atomicRefinement_chain_to_singleton K 𝒱
  obtain ⟨m₂, seq₂, h2_0, h2_end, h2_step⟩ := exists_atomicRefinement_chain_to_singleton K 𝒱'
  let seq : Fin (m₁ + m₂ + 1) → MultivectorField K := fun idx ↦
    if h : idx.1 ≤ m₁ then
      seq₁ ⟨idx.1, Nat.lt_succ_of_le h⟩
    else
      seq₂ ⟨m₁ + m₂ - idx.1, by omega⟩
  refine ⟨m₁ + m₂, seq, ?_, ?_, fun i ↦ ?_⟩
  · simp [seq, h1_0]
  · by_cases hm2 : m₂ = 0
    · subst hm2
      dsimp [Fin.last, seq]
      split_ifs with hle
      · have hidx : (⟨m₁, Nat.lt_succ_of_le hle⟩ : Fin (m₁ + 1)) =
            Fin.last m₁ := Fin.ext rfl
        rw [hidx, h1_end, ← h2_end]
        exact h2_0
      · exact (hle le_rfl).elim
    · have hnot : ¬ (m₁ + m₂ ≤ m₁) := by omega
      dsimp [Fin.last, seq]
      split_ifs
      have hidx : (⟨m₁ + m₂ - (m₁ + m₂), by omega⟩ : Fin (m₂ + 1)) = 0 :=
        Fin.ext (Nat.sub_self _)
      rw [hidx, h2_0]
  · by_cases hi1 : i.1 < m₁
    · have hle0 : i.castSucc.1 ≤ m₁ := Nat.le_of_lt hi1
      have hle1 : i.succ.1 ≤ m₁ := hi1
      simp only [seq, hle0, hle1, ↓reduceDIte]
      exact Or.inl (h1_step ⟨i.1, hi1⟩)
    · by_cases hi_eq : i.1 = m₁
      · have hle0 : i.castSucc.1 ≤ m₁ := by simp [hi_eq]
        have hgt1 : ¬ (i.succ.1 ≤ m₁) := by simp [hi_eq]
        simp only [seq, hle0, hgt1, ↓reduceDIte]
        have hleft : seq₁ ⟨i.castSucc.1, Nat.lt_succ_of_le hle0⟩ = singletonMultivectorField K := by
          have hidx : (⟨i.castSucc.1, Nat.lt_succ_of_le hle0⟩ : Fin (m₁ + 1)) = Fin.last m₁ :=
            Fin.ext hi_eq
          rw [hidx, h1_end]
        have hright : seq₂ ⟨m₁ + m₂ - i.succ.1, by omega⟩ =
            seq₂ ⟨m₂ - 1, by omega⟩ := by
          congr 1; ext; simp [hi_eq]; omega
        have hm2_pos : 0 < m₂ := by
          have := i.2
          omega
        let j : Fin m₂ := ⟨m₂ - 1, Nat.sub_lt hm2_pos Nat.zero_lt_one⟩
        have hsucc_eq : j.succ = Fin.last m₂ := by
          ext; simp [j]; omega
        have hcast_eq : j.castSucc = ⟨m₂ - 1, by omega⟩ := by
          ext; simp [j]
        rw [hleft, hright, ← h2_end, ← hsucc_eq, ← hcast_eq]
        exact Or.inr (h2_step j)
      · have hgt0 : ¬ (i.castSucc.1 ≤ m₁) := by simp; omega
        have hgt1 : ¬ (i.succ.1 ≤ m₁) := by simp; omega
        simp only [seq, hgt0, hgt1, ↓reduceDIte]
        have hm2_pos : 0 < m₂ := by
          have := i.2
          omega
        let j : Fin m₂ := ⟨m₁ + m₂ - i.succ.1, by simp; omega⟩
        have hcast_eq : j.castSucc = ⟨m₁ + m₂ - i.succ.1, by omega⟩ := rfl
        have hsucc_eq : j.succ = ⟨m₁ + m₂ - i.castSucc.1, by omega⟩ := by
          ext; simp [j]; omega
        rw [← hcast_eq, ← hsucc_eq]
        exact Or.inr (h2_step j)

end Connectivity

end Papers.arxiv_2203_05727
