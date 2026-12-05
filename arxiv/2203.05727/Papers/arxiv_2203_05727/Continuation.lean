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

public import Papers.arxiv_2203_05727.TrackingProtocol

/-!
# Index Pairs, Combinatorial Continuation, and Tracking Protocol Soundness

This module formalizes Section 4 of Dey, Lipiński, Mrozek, and Slechta (`arXiv:2203.05727`):

- **Definition 5**: index pairs $(P, E)$ for an isolated invariant set
  $S$ under $\mathcal{V}$ (`IsIndexPair`) and the $k$-dimensional Conley index
  $H_k(P, E; \mathbb{F})$ (`ConleyIndex`).
- **Proposition 8 & Proposition 6**: for every convex and $\mathcal{V}$-compatible set $A$,
  $(\mathrm{cl}_K(A), \mathrm{mo}_K(A))$ is an index pair for $\mathrm{Inv}_{\mathcal{V}}(A)$
  (`isIndexPair_closure_mouth_of_isConvex_isVCompatible`); in particular,
  $(\mathrm{cl}_K(S), \mathrm{mo}_K(S))$ is an index pair for every isolated invariant set $S$
  (`isIndexPair_closure_mouth`).
- **Proposition 7**: for every index pair $(P, E)$,
  $P \setminus E$ is face-convex and $\mathcal{V}$-compatible
  (`isConvex_and_isVCompatible_sdiff_of_isIndexPair`).
- **Definition 9**: connecting sequences of index pairs and combinatorial continuation
  (`IsConnectingIndexPairSeq`, `Continues`).
- **Theorems 10 & 11**:
  common index pair $(\mathrm{cl}_K(A), \mathrm{mo}_K(A))$ under atomic refinements and under
  atomic coarsenings with $V \subseteq A$ or $V \cap A = \emptyset$.
- **Theorem 12**: characterization of when continuation is
  possible in Step 1(d)–(e) of the Tracking Protocol
  (`no_common_indexPair_of_coarsenBetween_ne`,
  `trackingProtocolStep_continuation_iff_exists_common_indexPair`).
- **Propositions 13, 14, Theorem 15, and Proposition 16**: inclusion
  trichotomy ($S \subseteq S'$ or $S' \subseteq S$) and inclusion-minimality of the tracked
  isolated invariant set $S'$ selected by Step 1 of the Tracking Protocol.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_05727

/-! ### 1. Index pairs and the Conley index (Section 4.1) -/

section IndexPairs

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type*) [Field 𝔽]

/-- **Definition 5**: a pair of closed sets $(P, E)$ with $E \subseteq P$
is an *index pair* for an isolated invariant set $S$ under $\mathcal{V}$ if:
1. $F_{\mathcal{V}}(P \setminus E) \subseteq P$,
2. $F_{\mathcal{V}}(E) \cap P \subseteq E$, and
3. $S = \mathrm{Inv}_{\mathcal{V}}(P \setminus E)$. -/
structure IsIndexPair (𝒱 : MultivectorField K) (S P E : Set (Finset ι)) : Prop where
  /-- $S$ is an isolated invariant set under $\mathcal{V}$. -/
  isolated : IsIsolatedInvariantSet K 𝔽 𝒱 S
  /-- $P$ is closed in $K$. -/
  closed_P : IsClosedSet K P
  /-- $E$ is closed in $K$. -/
  closed_E : IsClosedSet K E
  /-- $E \subseteq P$. -/
  subset : E ⊆ P
  /-- Condition (1): $F_{\mathcal{V}}(P \setminus E) \subseteq P$. -/
  forward_sdiff : mvMapSet K 𝒱 (P \ E) ⊆ P
  /-- Condition (2): $F_{\mathcal{V}}(E) \cap P \subseteq E$. -/
  exit_trap : mvMapSet K 𝒱 E ∩ P ⊆ E
  /-- Condition (3): $\mathrm{Inv}_{\mathcal{V}}(P \setminus E) = S$. -/
  invPart_sdiff_eq : invPart K 𝔽 𝒱 (P \ E) = S

/-- The $k$-dimensional Conley index $H_k(P, E; \mathbb{F})$ associated with an index pair
$(P, E)$. -/
abbrev ConleyIndex {𝒱 : MultivectorField K} {S P E : Set (Finset ι)}
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) (k : ℕ) : Type _ :=
  RelativeHomology K P E 𝔽 hPE.closed_P hPE.closed_E k

/-- **Proposition 8**: if $A \subseteq K$
is face-convex and $\mathcal{V}$-compatible, then $(\mathrm{cl}_K(A), \mathrm{mo}_K(A))$ is an
index pair for $\mathrm{Inv}_{\mathcal{V}}(A)$ under $\mathcal{V}$. -/
theorem isIndexPair_closure_mouth_of_isConvex_isVCompatible
    {𝒱 : MultivectorField K} {A : Set (Finset ι)}
    (hconv : IsConvex K A) (hcomp : IsVCompatible K 𝒱 A) :
    IsIndexPair K 𝔽 𝒱 (invPart K 𝔽 𝒱 A) (closure K A) (mouth K A) where
  isolated := invariantPart_isIsolatedInvariantSet_of_isConvex_isVCompatible K 𝔽 hconv hcomp
  closed_P := isClosedSet_closure K A
  closed_E := hconv.isClosedSet_mouth
  subset := mouth_subset_closure K A
  forward_sdiff := by
    rw [closure_sdiff_mouth K hconv.1, mvMapSet_eq_closure_of_isVCompatible K hcomp]
  exit_trap := by
    rintro x ⟨⟨_, ⟨a, rfl⟩, _, ⟨ha_mo, rfl⟩, hx | hx⟩, hx_cl⟩
    · exact hconv.isClosedSet_mouth.mem_of_subset ha_mo hx.1 (by
        obtain ⟨_, ρ, hρ, hxρ⟩ := hx
        rw [Set.mem_singleton_iff] at hρ
        rwa [hρ] at hxρ)
    · refine ⟨hx_cl, fun hxA ↦ ha_mo.2 ?_⟩
      exact hcomp.2 hxA (multivectorOf_symm 𝒱 ha_mo.1.1 hx)
  invPart_sdiff_eq := by
    rw [closure_sdiff_mouth K hconv.1]

/-- **Proposition 6 (`\label{prop:closure-mouth}`, citing `[LKMW2020, Proposition 5.3]`)**: for
every isolated invariant set $S$ under $\mathcal{V}$, $(\mathrm{cl}_K(S), \mathrm{mo}_K(S))$ is an
index pair for $S$. -/
theorem isIndexPair_closure_mouth {𝒱 : MultivectorField K} {S : Set (Finset ι)}
    (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) :
    IsIndexPair K 𝔽 𝒱 S (closure K S) (mouth K S) := by
  obtain ⟨hconv, hcomp⟩ :=
    (hS.isInvariantSet.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible K 𝔽).mp hS
  have hip := isIndexPair_closure_mouth_of_isConvex_isVCompatible K 𝔽 hconv hcomp
  rwa [hS.isInvariantSet.2] at hip

/-- **Proposition 7 (`\label{prop:P_minus_E_convex_vcomp}`, citing `[LKMW2020, Proposition 5.6]`)**:
for any index pair $(P, E)$ under $\mathcal{V}$, $P \setminus E$ is face-convex and
$\mathcal{V}$-compatible. -/
theorem isConvex_and_isVCompatible_sdiff_of_isIndexPair
    {𝒱 : MultivectorField K} {S P E : Set (Finset ι)}
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) :
    IsConvex K (P \ E) ∧ IsVCompatible K 𝒱 (P \ E) := by
  refine ⟨⟨Set.sdiff_subset.trans hPE.closed_P.subset_faces, ?_⟩,
    ⟨Set.sdiff_subset.trans hPE.closed_P.subset_faces, ?_⟩⟩
  · intro σ τ ρ hσ hτ hρK hσρ hρτ
    refine ⟨hPE.closed_P.mem_of_subset hτ.1 hρK hρτ, fun hρE ↦ hσ.2 ?_⟩
    exact hPE.closed_E.mem_of_subset hρE (hPE.closed_P.subset_faces hσ.1) hσρ
  · intro σ hσ τ hτ
    have hτP : τ ∈ P := hPE.forward_sdiff (Set.mem_biUnion hσ (Or.inr hτ))
    refine ⟨hτP, fun hτE ↦ hσ.2 ?_⟩
    have hsymm : σ ∈ multivectorOf 𝒱 τ :=
      multivectorOf_symm 𝒱 (hPE.closed_P.subset_faces hσ.1) hτ
    exact hPE.exit_trap ⟨Set.mem_biUnion hτE (Or.inr hsymm), hσ.1⟩

end IndexPairs

/-! ### 2. Combinatorial continuation and Step 1 of the Tracking Protocol (Section 4.2) -/

section Continuation

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type*) [Field 𝔽]

/-- **Definition 9 (Sequence of Connecting Index Pairs)**: given isolated invariant sets
$S_0, \ldots, S_m$ under $\mathcal{V}_0, \ldots, \mathcal{V}_m$, a sequence of pairs
$(P_0, E_0), \ldots, (P_{m-1}, E_{m-1})$ is a *connecting sequence of index pairs* if each
$(P_i, E_i)$ is an index pair for both $S_i$ under $\mathcal{V}_i$ and $S_{i+1}$ under
$\mathcal{V}_{i+1}$. -/
def IsConnectingIndexPairSeq (m : ℕ)
    (𝒱 : Fin (m + 1) → MultivectorField K)
    (S : Fin (m + 1) → Set (Finset ι))
    (P E : Fin m → Set (Finset ι)) : Prop :=
  (∀ i : Fin (m + 1), IsIsolatedInvariantSet K 𝔽 (𝒱 i) (S i)) ∧
    ∀ i : Fin m,
      IsIndexPair K 𝔽 (𝒱 i.castSucc) (S i.castSucc) (P i) (E i) ∧
      IsIndexPair K 𝔽 (𝒱 i.succ) (S i.succ) (P i) (E i)

/-- **Definition 9 (Continuation)**: isolated invariant set $S_0$ under $\mathcal{V}_0$
*continues* to $S_1$ under $\mathcal{V}_1$ if there exists a connecting sequence of index pairs
linking $(\mathcal{V}_0, S_0)$ to $(\mathcal{V}_1, S_1)$. -/
def Continues (𝒱₀ : MultivectorField K) (S₀ : Set (Finset ι))
    (𝒱₁ : MultivectorField K) (S₁ : Set (Finset ι)) : Prop :=
  ∃ (m : ℕ) (𝒱 : Fin (m + 1) → MultivectorField K)
    (S : Fin (m + 1) → Set (Finset ι)) (P E : Fin m → Set (Finset ι)),
    𝒱 0 = 𝒱₀ ∧ S 0 = S₀ ∧ 𝒱 (Fin.last m) = 𝒱₁ ∧ S (Fin.last m) = S₁ ∧
      IsConnectingIndexPairSeq K 𝔽 m 𝒱 S P E

lemma Continues.refl {𝒱 : MultivectorField K} {S : Set (Finset ι)}
    (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) :
    Continues K 𝔽 𝒱 S 𝒱 S :=
  ⟨0, fun _ ↦ 𝒱, fun _ ↦ S, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    rfl, rfl, rfl, rfl, ⟨fun _ ↦ hS, fun i ↦ Fin.elim0 i⟩⟩

lemma Continues.of_common_indexPair {𝒱₀ 𝒱₁ : MultivectorField K}
    {S₀ S₁ P E : Set (Finset ι)}
    (h0 : IsIndexPair K 𝔽 𝒱₀ S₀ P E) (h1 : IsIndexPair K 𝔽 𝒱₁ S₁ P E) :
    Continues K 𝔽 𝒱₀ S₀ 𝒱₁ S₁ := by
  refine ⟨1, ![𝒱₀, 𝒱₁], ![S₀, S₁], fun _ ↦ P, fun _ ↦ E,
    rfl, rfl, rfl, rfl, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · fin_cases i
    · exact h0.isolated
    · exact h1.isolated
  · fin_cases i
    exact ⟨h0, h1⟩

/-- **Theorem 10**: if $\mathcal{V}'$ is an atomic refinement of
$\mathcal{V}$ and $A$ is face-convex and $\mathcal{V}$-compatible, then
$(\mathrm{cl}_K(A), \mathrm{mo}_K(A))$ is an index pair for both $\mathrm{Inv}_{\mathcal{V}}(A)$
under $\mathcal{V}$ and $\mathrm{Inv}_{\mathcal{V}'}(A)$ under $\mathcal{V}'$. -/
theorem isIndexPair_closure_mouth_of_isAtomicRefinement
    {𝒱 𝒱' : MultivectorField K} (href : IsAtomicRefinement K 𝒱 𝒱')
    {A : Set (Finset ι)} (hconv : IsConvex K A) (hcomp : IsVCompatible K 𝒱 A) :
    IsIndexPair K 𝔽 𝒱 (invPart K 𝔽 𝒱 A) (closure K A) (mouth K A) ∧
      IsIndexPair K 𝔽 𝒱' (invPart K 𝔽 𝒱' A) (closure K A) (mouth K A) :=
  ⟨isIndexPair_closure_mouth_of_isConvex_isVCompatible K 𝔽 hconv hcomp,
   isIndexPair_closure_mouth_of_isConvex_isVCompatible K 𝔽 hconv
     (hcomp.of_isAtomicRefinement K href)⟩

/-- **Theorem 11**: if $\mathcal{V}'$ is an atomic coarsening
of $\mathcal{V}$ with unique merged multivector $V \in \mathcal{V}' \setminus \mathcal{V}$, $A$ is
face-convex and $\mathcal{V}$-compatible, and $V \subseteq A$ or $V \cap A = \emptyset$, then
$(\mathrm{cl}_K(A), \mathrm{mo}_K(A))$ is an index pair for both $\mathrm{Inv}_{\mathcal{V}}(A)$
under $\mathcal{V}$ and $\mathrm{Inv}_{\mathcal{V}'}(A)$ under $\mathcal{V}'$. -/
theorem isIndexPair_closure_mouth_of_isAtomicCoarsening
    {𝒱 𝒱' : MultivectorField K} (hcoars : IsAtomicCoarsening K 𝒱 𝒱')
    {A : Set (Finset ι)} (hconv : IsConvex K A) (hcomp : IsVCompatible K 𝒱 A)
    (hV : mergedMultivector K 𝒱 𝒱' ⊆ A ∨ Disjoint (mergedMultivector K 𝒱 𝒱') A) :
    IsIndexPair K 𝔽 𝒱 (invPart K 𝔽 𝒱 A) (closure K A) (mouth K A) ∧
      IsIndexPair K 𝔽 𝒱' (invPart K 𝔽 𝒱' A) (closure K A) (mouth K A) :=
  ⟨isIndexPair_closure_mouth_of_isConvex_isVCompatible K 𝔽 hconv hcomp,
   isIndexPair_closure_mouth_of_isConvex_isVCompatible K 𝔽 hconv
     (hcomp.of_isAtomicCoarsening K hcoars hV)⟩

/-- In Step 1(d) (`coarsenBetween`), when $A = \langle S \cup V \rangle_{\mathcal{V}'}$
satisfies $\mathrm{Inv}_{\mathcal{V}}(A) = S$, the pair $(\mathrm{cl}_K(A), \mathrm{mo}_K(A))$
is a common index pair for $S$ under $\mathcal{V}$ and $S' = \mathrm{Inv}_{\mathcal{V}'}(A)$ under
$\mathcal{V}'$. -/
theorem isIndexPair_closure_mouth_of_coarsenBetween
    {𝒱 𝒱' : MultivectorField K} (hcoars : IsAtomicCoarsening K 𝒱 𝒱')
    {S : Set (Finset ι)} (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S)
    (hinv : invPart K 𝔽 𝒱 (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')) = S) :
    let A := convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')
    IsIndexPair K 𝔽 𝒱 S (closure K A) (mouth K A) ∧
      IsIndexPair K 𝔽 𝒱' (invPart K 𝔽 𝒱' A) (closure K A) (mouth K A) := by
  intro A
  have hVK : mergedMultivector K 𝒱 𝒱' ⊆ K.faces :=
    (𝒱'.convex_of_mem (hcoars.mergedMultivector_mem_sdiff K).1).1
  have hSVK : S ∪ mergedMultivector K 𝒱 𝒱' ⊆ K.faces :=
    Set.union_subset hS.subset_faces hVK
  have hconvA : IsConvex K A := isConvex_convexVCompatibleHull K (𝒱 := 𝒱') hSVK
  have hcompA' : IsVCompatible K 𝒱' A := isVCompatible_convexVCompatibleHull K (𝒱 := 𝒱') hSVK
  have hcompA : IsVCompatible K 𝒱 A := by
    refine ⟨hcompA'.1, fun σ hσ ↦ ?_⟩
    exact (hcoars.multivectorOf_subset K σ).trans (hcompA'.2 hσ)
  refine ⟨?_, isIndexPair_closure_mouth_of_isConvex_isVCompatible K 𝔽 hconvA hcompA'⟩
  have hip := isIndexPair_closure_mouth_of_isConvex_isVCompatible K 𝔽 hconvA hcompA
  rwa [hinv] at hip

/-- **Theorem 12**: let $S$ be an isolated invariant set
under $\mathcal{V}$ and let $\mathcal{V}'$ be an atomic coarsening of $\mathcal{V}$ with unique
merged multivector $V \in \mathcal{V}' \setminus \mathcal{V}$ satisfying $V \cap S \neq \emptyset$
and $V \not\subseteq S$. Set $A := \langle S \cup V \rangle_{\mathcal{V}'}$. If
$S \neq \mathrm{Inv}_{\mathcal{V}}(A)$, then there do not exist an isolated invariant set $S'$
under $\mathcal{V}'$ and closed sets $(P, E)$ forming an index pair for both $S$ under
$\mathcal{V}$ and $S'$ under $\mathcal{V}'$. -/
theorem no_common_indexPair_of_coarsenBetween_ne
    {𝒱 𝒱' : MultivectorField K} (hcoars : IsAtomicCoarsening K 𝒱 𝒱')
    {S : Set (Finset ι)} (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S)
    (hVS_inter : (mergedMultivector K 𝒱 𝒱' ∩ S).Nonempty)
    (hne : invPart K 𝔽 𝒱 (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')) ≠ S) :
    ¬ ∃ (S' P E : Set (Finset ι)),
      IsIndexPair K 𝔽 𝒱 S P E ∧ IsIndexPair K 𝔽 𝒱' S' P E := by
  rintro ⟨S', P, E, hPE, hPE'⟩
  obtain ⟨hconvPE, hcompPE'⟩ := isConvex_and_isVCompatible_sdiff_of_isIndexPair K 𝔽 hPE'
  have hSPE : S ⊆ P \ E := by
    rw [← hPE.invPart_sdiff_eq]
    exact invPart_subset K 𝔽 𝒱 (P \ E)
  let V := mergedMultivector K 𝒱 𝒱'
  have hV_parts : V ∈ 𝒱'.parts := (hcoars.mergedMultivector_mem_sdiff K).1
  obtain ⟨τ, hτV, hτS⟩ := hVS_inter
  have hV_PE : V ⊆ P \ E := by
    have heqV : multivectorOf 𝒱' τ = V := multivectorOf_eq_of_mem 𝒱' hV_parts hτV
    rw [← heqV]
    exact hcompPE'.2 (hSPE hτS)
  have hAPE : convexVCompatibleHull K 𝒱' (S ∪ V) ⊆ P \ E :=
    convexVCompatibleHull_minimal K (Set.union_subset hSPE hV_PE) hconvPE hcompPE'
  have hinv_sub : invPart K 𝔽 𝒱 (convexVCompatibleHull K 𝒱' (S ∪ V)) ⊆ S := by
    nth_rw 2 [← hPE.invPart_sdiff_eq]
    exact invPart_mono K 𝔽 𝒱 hAPE
  have hS_sub : S ⊆ invPart K 𝔽 𝒱 (convexVCompatibleHull K 𝒱' (S ∪ V)) := by
    calc S = invPart K 𝔽 𝒱 S := hS.isInvariantSet.2.symm
      _ ⊆ invPart K 𝔽 𝒱 (S ∪ V) := invPart_mono K 𝔽 𝒱 Set.subset_union_left
      _ ⊆ invPart K 𝔽 𝒱 (convexVCompatibleHull K 𝒱' (S ∪ V)) :=
        invPart_mono K 𝔽 𝒱 (subset_convexVCompatibleHull K 𝒱' (S ∪ V))
  exact hne (Set.Subset.antisymm hinv_sub hS_sub)

/-- Whenever Step 1 of the Tracking Protocol selects $S'$, there exists a common index pair
$(P, E)$ for $S$ under $\mathcal{V}$ and $S'$ under $\mathcal{V}'$, and hence $S$ continues to
$S'$. -/
theorem trackingProtocolStep_continuation_common_indexPair
    {𝒱 𝒱' : MultivectorField K} (hrearr : IsAtomicRearrangement K 𝒱 𝒱')
    {S : Set (Finset ι)} (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S)
    {c : ContinuationCase} {S' : Set (Finset ι)}
    (hstep : trackingProtocolStep K 𝔽 𝒱 𝒱' S = .continuation c S') :
    ∃ P E : Set (Finset ι),
      IsIndexPair K 𝔽 𝒱 S P E ∧ IsIndexPair K 𝔽 𝒱' S' P E := by
  obtain ⟨hconvS, hcompS⟩ :=
    (hS.isInvariantSet.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible K 𝔽).mp hS
  rw [trackingProtocolStep_eq_continuation_iff] at hstep
  rcases hstep with ⟨_, href, rfl⟩ | ⟨_, hnref, hsub, rfl⟩ | ⟨_, hnref, _, hdisj, rfl⟩ |
      ⟨_, hnref, _, _, hinv, rfl⟩
  · obtain ⟨h1, h2⟩ := isIndexPair_closure_mouth_of_isAtomicRefinement K 𝔽 href hconvS hcompS
    rw [hS.isInvariantSet.2] at h1
    exact ⟨closure K S, mouth K S, h1, h2⟩
  · have hcoars : IsAtomicCoarsening K 𝒱 𝒱' := hrearr.resolve_left hnref
    obtain ⟨h1, h2⟩ := isIndexPair_closure_mouth_of_isAtomicCoarsening K 𝔽 hcoars hconvS hcompS
      (Or.inl hsub)
    rw [hS.isInvariantSet.2] at h1
    exact ⟨closure K S, mouth K S, h1, h2⟩
  · have hcoars : IsAtomicCoarsening K 𝒱 𝒱' := hrearr.resolve_left hnref
    obtain ⟨h1, h2⟩ := isIndexPair_closure_mouth_of_isAtomicCoarsening K 𝔽 hcoars hconvS hcompS
      (Or.inr hdisj)
    rw [hS.isInvariantSet.2] at h1
    exact ⟨closure K S, mouth K S, h1, h2⟩
  · have hcoars : IsAtomicCoarsening K 𝒱 𝒱' := hrearr.resolve_left hnref
    obtain ⟨hip1, hip2⟩ :=
      isIndexPair_closure_mouth_of_coarsenBetween K 𝔽 hcoars hS hinv
    exact ⟨_, _, hip1, hip2⟩

theorem continues_of_trackingProtocolStep_continuation
    {𝒱 𝒱' : MultivectorField K} (hrearr : IsAtomicRearrangement K 𝒱 𝒱')
    {S : Set (Finset ι)} (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S)
    {c : ContinuationCase} {S' : Set (Finset ι)}
    (hstep : trackingProtocolStep K 𝔽 𝒱 𝒱' S = .continuation c S') :
    Continues K 𝔽 𝒱 S 𝒱' S' := by
  obtain ⟨P, E, hPE, hPE'⟩ :=
    trackingProtocolStep_continuation_common_indexPair K 𝔽 hrearr hS hstep
  exact Continues.of_common_indexPair K 𝔽 hPE hPE'

/-- **Equivalence for Step 1 of the Tracking Protocol (Theorems 10, 11, and 12)**: across an
atomic rearrangement $\mathcal{V}'$ of $\mathcal{V}$, Step 1 of the Tracking Protocol succeeds if
and only if there exists an isolated invariant set $S'$ under $\mathcal{V}'$ sharing a common
index pair with $S$. -/
theorem trackingProtocolStep_continuation_iff_exists_common_indexPair
    {𝒱 𝒱' : MultivectorField K} (hrearr : IsAtomicRearrangement K 𝒱 𝒱')
    {S : Set (Finset ι)} (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) :
    (∃ (c : ContinuationCase) (S' : Set (Finset ι)),
      trackingProtocolStep K 𝔽 𝒱 𝒱' S = .continuation c S') ↔
    (∃ (S' P E : Set (Finset ι)),
      IsIndexPair K 𝔽 𝒱 S P E ∧ IsIndexPair K 𝔽 𝒱' S' P E) := by
  constructor
  · rintro ⟨c, S', hstep⟩
    obtain ⟨P, E, h1, h2⟩ :=
      trackingProtocolStep_continuation_common_indexPair K 𝔽 hrearr hS hstep
    exact ⟨S', P, E, h1, h2⟩
  · rintro ⟨S', P, E, hPE, hPE'⟩
    by_cases href : IsAtomicRefinement K 𝒱 𝒱'
    · refine ⟨.refinement, invPart K 𝔽 𝒱' S, ?_⟩
      rw [trackingProtocolStep_eq_continuation_iff]
      exact Or.inl ⟨rfl, href, rfl⟩
    · have hcoars : IsAtomicCoarsening K 𝒱 𝒱' := hrearr.resolve_left href
      by_cases hsub : mergedMultivector K 𝒱 𝒱' ⊆ S
      · refine ⟨.coarsenWithin, invPart K 𝔽 𝒱' S, ?_⟩
        rw [trackingProtocolStep_eq_continuation_iff]
        exact Or.inr (Or.inl ⟨rfl, href, hsub, rfl⟩)
      · by_cases hdisj : Disjoint (mergedMultivector K 𝒱 𝒱') S
        · refine ⟨.coarsenOutside, invPart K 𝔽 𝒱' S, ?_⟩
          rw [trackingProtocolStep_eq_continuation_iff]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, href, hsub, hdisj, rfl⟩))
        · have hVS_inter : (mergedMultivector K 𝒱 𝒱' ∩ S).Nonempty :=
            Set.not_disjoint_iff_nonempty_inter.mp hdisj
          by_cases hinv :
              invPart K 𝔽 𝒱 (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')) = S
          · refine ⟨.coarsenBetween,
              invPart K 𝔽 𝒱' (convexVCompatibleHull K 𝒱' (S ∪ mergedMultivector K 𝒱 𝒱')), ?_⟩
            rw [trackingProtocolStep_eq_continuation_iff]
            exact Or.inr (Or.inr (Or.inr ⟨rfl, href, hsub, hdisj, hinv, rfl⟩))
          · exact (no_common_indexPair_of_coarsenBetween_ne K 𝔽 hcoars hS hVS_inter hinv
              ⟨S', P, E, hPE, hPE'⟩).elim

end Continuation

/-! ### 3. Inclusion trichotomy and minimality of tracked invariant sets (Section 4.3) -/

section CharacterizingTracked

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type*) [Field 𝔽]

/-- **Proposition 13**: if $S'$ is obtained from $S$ via Step 1(a) (`refinement`), Step 1(b)
(`coarsenWithin`), or Step 1(c) (`coarsenOutside`), then $S' \subseteq S$. -/
theorem subset_of_trackingProtocolStep_abc
    {𝒱 𝒱' : MultivectorField K} {S S' : Set (Finset ι)} {c : ContinuationCase}
    (hc : c = .refinement ∨ c = .coarsenWithin ∨ c = .coarsenOutside)
    (hstep : trackingProtocolStep K 𝔽 𝒱 𝒱' S = .continuation c S') :
    S' ⊆ S := by
  rw [trackingProtocolStep_eq_continuation_iff] at hstep
  rcases hstep with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨rfl, _⟩
  · exact invPart_subset K 𝔽 𝒱' S
  · exact invPart_subset K 𝔽 𝒱' S
  · exact invPart_subset K 𝔽 𝒱' S
  · rcases hc with h | h | h <;> cases h

private lemma exists_trapped_index_of_not_isEssentialSolution
    {𝒱' : MultivectorField K} {ρ : ℤ → Finset ι}
    (hsol : IsSolution K 𝒱' K.faces ρ)
    (hnot : ¬ IsEssentialSolution K 𝔽 𝒱' ρ) :
    ∃ (j : ℤ) (hj : ρ j ∈ K.faces),
      ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱' hj) ∧
      ((∀ i : ℤ, i ≤ j → multivectorOf 𝒱' (ρ i) = multivectorOf 𝒱' (ρ j)) ∨
       (∀ i : ℤ, j ≤ i → multivectorOf 𝒱' (ρ i) = multivectorOf 𝒱' (ρ j))) := by
  rw [isEssentialSolution_def] at hnot
  push Not at hnot
  obtain ⟨j, hj, hnc, htrap⟩ := hnot hsol
  refine ⟨j, hj, hnc, ?_⟩
  by_cases hneg : ∃ i_neg : ℤ, i_neg < j ∧ multivectorOf 𝒱' (ρ i_neg) ≠ multivectorOf 𝒱' (ρ j)
  · right
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rfl
    · exact (htrap hneg i hgt).symm
  · left
    push Not at hneg
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact hneg i hlt
    · rfl

/-- Given a solution $\rho_0 : \mathbb{Z} \to A$ under $\mathcal{V}'$ that is essential under
$\mathcal{V}$, enters $V$ at $j$ ($\rho_0(j) \in V$) while $\sigma = \rho_0(0) \notin V$, and
remains in $V$ for all $i \ge j$, together with an essential solution $\rho'_0 : \mathbb{Z} \to A$
under $\mathcal{V}'$ starting at $\tau = \rho'_0(0) \in V$, constructs an essential solution in
$A$ under $\mathcal{V}'$ passing through $\sigma$. -/
private lemma mem_invPart_of_right_trapped_outside
    {𝒱 𝒱' : MultivectorField K} (hcoars : IsAtomicCoarsening K 𝒱 𝒱')
    {A : Set (Finset ι)} (hAK : A ⊆ K.faces)
    {σ τ : Finset ι} (hσA : σ ∈ A)
    (hτV : τ ∈ mergedMultivector K 𝒱 𝒱')
    {ρ₀ : ℤ → Finset ι} (hρ₀A : ∀ t : ℤ, ρ₀ t ∈ A)
    (hρ₀_ess : IsEssentialSolution K 𝔽 𝒱 ρ₀)
    (hρ₀_0 : ρ₀ 0 = σ) (hσ_not_V : σ ∉ mergedMultivector K 𝒱 𝒱')
    {j : ℤ} (hright : ∀ i : ℤ, j ≤ i → ρ₀ i ∈ mergedMultivector K 𝒱 𝒱')
    {ρ'₀ : ℤ → Finset ι} (hρ'₀A : ∀ t : ℤ, ρ'₀ t ∈ A)
    (hρ'₀_ess : IsEssentialSolution K 𝔽 𝒱' ρ'₀) (hρ'₀_0 : ρ'₀ 0 = τ) :
    σ ∈ invPart K 𝔽 𝒱' A := by
  classical
  let V := mergedMultivector K 𝒱 𝒱'
  have hV_parts : V ∈ 𝒱'.parts := (hcoars.mergedMultivector_mem_sdiff K).1
  have hj_pos : 0 < j := by
    by_contra hle
    have h0V : ρ₀ 0 ∈ V := hright 0 (by lia)
    exact hσ_not_V (hρ₀_0 ▸ h0V)
  -- Find the last index `m` in `0 ≤ m < j` with `ρ₀ m ∉ V`.
  have hex_m : ∃ m : ℤ, 0 ≤ m ∧ m < j ∧ ρ₀ m ∉ V ∧ ∀ i : ℤ, m < i → ρ₀ i ∈ V := by
    let P : ℕ → Prop := fun d ↦ d < j.toNat ∧ ρ₀ (j - (d : ℤ) - 1) ∉ V
    have hex_d : ∃ d : ℕ, P d := by
      refine ⟨j.toNat - 1, by omega, ?_⟩
      have hidx : j - ((j.toNat - 1 : ℕ) : ℤ) - 1 = 0 := by lia
      rw [hidx, hρ₀_0]
      exact hσ_not_V
    let d₀ := Nat.find hex_d
    have hd₀ : P d₀ := Nat.find_spec hex_d
    refine ⟨j - (d₀ : ℤ) - 1, by lia, by lia, hd₀.2, fun i hi ↦ ?_⟩
    by_cases hij : j ≤ i
    · exact hright i hij
    · by_contra hiV
      have hlt_d₀ : (j - i - 1).toNat < d₀ := by lia
      apply Nat.find_min hex_d hlt_d₀
      refine ⟨by lia, ?_⟩
      have hidx : j - (((j - i - 1).toNat : ℕ) : ℤ) - 1 = i := by lia
      rwa [hidx]
  obtain ⟨m, hm0, hmj, hm_not_V, hm_after⟩ := hex_m
  -- Either `ρ₀` escapes `V` infinitely often to the left, or `ρ₀ s ∈ V` for all `s ≤ N`.
  by_cases hinf_left : ∀ N : ℤ, N < 0 → ∃ s : ℤ, s < N ∧ ρ₀ s ∉ V
  · -- Splice `ρ₀` (on `t ≤ m + 1`) with `ρ'₀` (on `t ≥ m + 2`).
    let r : ℤ → Finset ι := fun t ↦ if t ≤ m + 1 then ρ₀ t else ρ'₀ (t - (m + 2))
    have hrA : ∀ t : ℤ, r t ∈ A := fun t ↦ by
      dsimp [r]; split_ifs
      · exact hρ₀A t
      · exact hρ'₀A _
    have hr_sol' : IsSolution K 𝒱' K.faces r := by
      refine ⟨fun t ↦ hAK (hrA t), fun t ↦ ?_⟩
      by_cases ht1 : t + 1 ≤ m + 1
      · dsimp [r]
        rw [ite_eq_left_iff.mpr fun h ↦ by lia, ite_eq_left_iff.mpr fun h ↦ by lia]
        exact hcoars.mvMap_subset K (ρ₀ t) (hρ₀_ess.1.2 t)
      · by_cases ht : t ≤ m + 1
        · have hrt1 : r (t + 1) = ρ'₀ ((t + 1) - (m + 2)) := ite_eq_right_iff.mpr fun h ↦ by lia
          have hrt : r t = ρ₀ t := ite_eq_left_iff.mpr fun h ↦ by lia
          rw [hrt1, hrt]
          have hsub0 : (t + 1) - (m + 2) = 0 := by lia
          rw [hsub0, hρ'₀_0]
          refine Or.inr ?_
          have hm1V : ρ₀ t ∈ V := hm_after t (by lia)
          rw [multivectorOf_eq_of_mem 𝒱' hV_parts hm1V]
          exact hτV
        · dsimp [r]
          rw [ite_eq_right_iff.mpr fun h ↦ by lia, ite_eq_right_iff.mpr fun h ↦ by lia]
          have hidx : (t + 1) - (m + 2) = (t - (m + 2)) + 1 := by lia
          rw [hidx]
          exact hρ'₀_ess.1.2 (t - (m + 2))
    refine ⟨hσA, r, hrA, ⟨hr_sol', fun t htK hnc' ↦ ?_⟩, 0, ?_⟩
    · by_cases htm : t ≤ m + 1
      · have hrt : r t = ρ₀ t := ite_eq_left_iff.mpr fun h ↦ by lia
        refine ⟨?_, ?_⟩
        · -- Left escape for `t ≤ m + 1`
          by_cases htV : multivectorOf 𝒱' (r t) = V
          · obtain ⟨s, hs_lt, hs_not_V⟩ := hinf_left (min t (-1)) (by lia)
            have hs_lt_t : s < t := by lia
            have hrs : r s = ρ₀ s := ite_eq_left_iff.mpr fun h ↦ by lia
            refine ⟨s, hs_lt_t, ?_⟩
            rw [hrs, htV]
            intro heq
            exact hs_not_V (heq ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A s)))
          · have hmem_parts : multivectorOf 𝒱' (r t) ∈ 𝒱.parts := by
              by_contra hnot
              have hsdiff : multivectorOf 𝒱' (r t) ∈ 𝒱'.parts \ 𝒱.parts :=
                ⟨multivectorOf_mem_parts 𝒱' htK, hnot⟩
              rw [hcoars.sdiff_eq_singleton_mergedMultivector K, Set.mem_singleton_iff] at hsdiff
              exact htV hsdiff
            have hmv_eq : multivectorOf 𝒱 (ρ₀ t) = multivectorOf 𝒱' (r t) := by
              rw [← hrt]
              exact multivectorOf_eq_of_mem 𝒱 hmem_parts (mem_multivectorOf 𝒱' htK)
            have hnc : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱 (hAK (hρ₀A t))) := by
              convert hnc' using 2
            obtain ⟨⟨s, hs_lt, hne_s⟩, _⟩ := hρ₀_ess.2 t (hAK (hρ₀A t)) hnc
            have hrs : r s = ρ₀ s := ite_eq_left_iff.mpr fun h ↦ by lia
            refine ⟨s, hs_lt, ?_⟩
            rw [hrs, ← hmv_eq]
            intro heq
            apply hne_s
            have hs_in : ρ₀ s ∈ multivectorOf 𝒱' (r t) :=
              hmv_eq ▸ (heq ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A s)))
            exact (multivectorOf_eq_of_mem 𝒱 hmem_parts hs_in).trans hmv_eq.symm
        · -- Right escape for `t ≤ m + 1`
          by_cases htV : multivectorOf 𝒱' (r t) = V
          · have hnc_τ : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A 0))) := by
              convert hnc' using 2
              rw [hρ'₀_0, htV, multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
            obtain ⟨_, ⟨u, hu_gt, hne_u⟩⟩ := hρ'₀_ess.2 0 (hAK (hρ'₀A 0)) hnc_τ
            refine ⟨m + 2 + u, by lia, ?_⟩
            have hru : r (m + 2 + u) = ρ'₀ u := by
              dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia]
              have hidx : (m + 2 + u) - (m + 2) = u := by lia
              rw [hidx]
            rw [htV, hru]
            have hτ_mv : multivectorOf 𝒱' (ρ'₀ 0) = V := by
              rw [hρ'₀_0]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
            rw [← hτ_mv]
            exact hne_u
          · have ht_ne : t ≠ m + 1 := by
              intro heq
              rw [heq] at htV
              apply htV
              have hrm1 : r (m + 1) = ρ₀ (m + 1) := ite_eq_left_iff.mpr fun h ↦ by lia
              rw [hrm1]
              exact multivectorOf_eq_of_mem 𝒱' hV_parts (hm_after (m + 1) (by lia))
            refine ⟨m + 1, by lia, ?_⟩
            have hrm1 : r (m + 1) = ρ₀ (m + 1) := ite_eq_left_iff.mpr fun h ↦ by lia
            have hm1V : multivectorOf 𝒱' (r (m + 1)) = V := by
              rw [hrm1]; exact multivectorOf_eq_of_mem 𝒱' hV_parts (hm_after (m + 1) (by lia))
            rwa [hm1V]
      · -- `t ≥ m + 2`: `r t = ρ'₀ (t - (m + 2))`
        have hrt : r t = ρ'₀ (t - (m + 2)) := ite_eq_right_iff.mpr fun h ↦ by lia
        have hnc_shift : ¬ IsCritical K 𝔽
            (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A (t - (m + 2))))) := by
          convert hnc' using 2
          exact congrArg (multivectorOf 𝒱') hrt.symm
        obtain ⟨⟨u_neg, hneg_lt, hne_neg⟩, ⟨u_pos, hpos_gt, hne_pos⟩⟩ :=
          hρ'₀_ess.2 (t - (m + 2)) (hAK (hρ'₀A (t - (m + 2)))) hnc_shift
        refine ⟨?_, ?_⟩
        · by_cases hu0 : 0 ≤ u_neg
          · have hru : r (m + 2 + u_neg) = ρ'₀ u_neg := by
              dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia]
              have hidx : (m + 2 + u_neg) - (m + 2) = u_neg := by lia
              rw [hidx]
            refine ⟨m + 2 + u_neg, by lia, ?_⟩
            rwa [hru, hrt]
          · by_cases htV : multivectorOf 𝒱' (r t) = V
            · refine ⟨m, by lia, ?_⟩
              have hrm : r m = ρ₀ m := ite_eq_left_iff.mpr fun h ↦ by lia
              rw [hrm, htV]
              intro heq
              exact hm_not_V (heq ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A m)))
            · refine ⟨m + 1, by lia, ?_⟩
              have hrm1 : r (m + 1) = ρ₀ (m + 1) := ite_eq_left_iff.mpr fun h ↦ by lia
              have hm1V : multivectorOf 𝒱' (r (m + 1)) = V := by
                rw [hrm1]; exact multivectorOf_eq_of_mem 𝒱' hV_parts (hm_after (m + 1) (by lia))
              rw [hm1V]
              exact Ne.symm htV
        · have hru : r (m + 2 + u_pos) = ρ'₀ u_pos := by
            dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia]
            have hidx : (m + 2 + u_pos) - (m + 2) = u_pos := by lia
            rw [hidx]
          refine ⟨m + 2 + u_pos, by lia, ?_⟩
          rwa [hrt, hru]
    · dsimp [r]
      rw [ite_eq_left_iff.mpr fun h ↦ by lia, hρ₀_0]
  · -- `∃ N < 0, ∀ s ≤ N, ρ₀ s ∈ V`: splice `ρ'₀`, `ρ₀`, `ρ'₀`
    push Not at hinf_left
    obtain ⟨N₀, hN₀0, hN₀V⟩ := hinf_left
    let N := N₀ - 1
    have hN0 : N < 0 := by dsimp [N]; lia
    have hNV : ∀ s ≤ N, ρ₀ s ∈ V := fun s hs ↦ hN₀V s (by dsimp [N] at hs; lia)
    let r : ℤ → Finset ι := fun t ↦
      if t ≤ N - 1 then ρ'₀ (t - (N - 1))
      else if t ≤ m + 1 then ρ₀ t
      else ρ'₀ (t - (m + 2))
    have hrA : ∀ t : ℤ, r t ∈ A := fun t ↦ by
      dsimp [r]; split_ifs
      · exact hρ'₀A _
      · exact hρ₀A t
      · exact hρ'₀A _
    have hr_sol' : IsSolution K 𝒱' K.faces r := by
      refine ⟨fun t ↦ hAK (hrA t), fun t ↦ ?_⟩
      by_cases htN1 : t + 1 ≤ N - 1
      · dsimp [r]
        rw [ite_eq_left_iff.mpr fun h ↦ by lia, ite_eq_left_iff.mpr fun h ↦ by lia]
        have hidx : (t + 1) - (N - 1) = (t - (N - 1)) + 1 := by lia
        rw [hidx]
        exact hρ'₀_ess.1.2 (t - (N - 1))
      · by_cases htN : t ≤ N - 1
        · have hrt1 : r (t + 1) = ρ₀ (t + 1) := by
            dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
              ite_eq_left_iff.mpr fun h ↦ by lia]
          have hrt : r t = ρ'₀ (t - (N - 1)) := ite_eq_left_iff.mpr fun h ↦ by lia
          rw [hrt1, hrt]
          have h0 : t - (N - 1) = 0 := by lia
          have hN : t + 1 = N := by lia
          rw [h0, hρ'₀_0, hN]
          refine Or.inr ?_
          rw [multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
          exact hNV N le_rfl
        · by_cases htm1 : t + 1 ≤ m + 1
          · have hrt1 : r (t + 1) = ρ₀ (t + 1) := by
              dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                ite_eq_left_iff.mpr fun h ↦ by lia]
            have hrt : r t = ρ₀ t := by
              dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                ite_eq_left_iff.mpr fun h ↦ by lia]
            rw [hrt1, hrt]
            exact hcoars.mvMap_subset K (ρ₀ t) (hρ₀_ess.1.2 t)
          · by_cases htm : t ≤ m + 1
            · have hrt1 : r (t + 1) = ρ'₀ ((t + 1) - (m + 2)) := by
                dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                  ite_eq_right_iff.mpr fun h ↦ by lia]
              have hrt : r t = ρ₀ t := by
                dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                  ite_eq_left_iff.mpr fun h ↦ by lia]
              rw [hrt1, hrt]
              have h0 : (t + 1) - (m + 2) = 0 := by lia
              rw [h0, hρ'₀_0]
              refine Or.inr ?_
              rw [multivectorOf_eq_of_mem 𝒱' hV_parts (hm_after t (by lia))]
              exact hτV
            · dsimp [r]
              rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                ite_eq_right_iff.mpr fun h ↦ by lia,
                ite_eq_right_iff.mpr fun h ↦ by lia,
                ite_eq_right_iff.mpr fun h ↦ by lia]
              have hidx : (t + 1) - (m + 2) = (t - (m + 2)) + 1 := by lia
              rw [hidx]
              exact hρ'₀_ess.1.2 (t - (m + 2))
    refine ⟨hσA, r, hrA, ⟨hr_sol', fun t htK hnc' ↦ ?_⟩, 0, ?_⟩
    · by_cases htN : t ≤ N - 1
      · have hrt : r t = ρ'₀ (t - (N - 1)) := ite_eq_left_iff.mpr fun h ↦ by lia
        have hnc_shift : ¬ IsCritical K 𝔽
            (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A (t - (N - 1))))) := by
          convert hnc' using 2
          exact congrArg (multivectorOf 𝒱') hrt.symm
        obtain ⟨⟨u_neg, hneg_lt, hne_neg⟩, ⟨u_pos, hpos_gt, hne_pos⟩⟩ :=
          hρ'₀_ess.2 (t - (N - 1)) (hAK (hρ'₀A (t - (N - 1)))) hnc_shift
        refine ⟨?_, ?_⟩
        · have hru : r (N - 1 + u_neg) = ρ'₀ u_neg := by
            dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
            have hidx : (N - 1 + u_neg) - (N - 1) = u_neg := by lia
            rw [hidx]
          refine ⟨N - 1 + u_neg, by lia, ?_⟩
          rwa [hru, hrt]
        · by_cases hu0 : u_pos ≤ 0
          · have hru : r (N - 1 + u_pos) = ρ'₀ u_pos := by
              dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
              have hidx : (N - 1 + u_pos) - (N - 1) = u_pos := by lia
              rw [hidx]
            refine ⟨N - 1 + u_pos, by lia, ?_⟩
            rwa [hrt, hru]
          · by_cases htV : multivectorOf 𝒱' (r t) = V
            · refine ⟨m, by lia, ?_⟩
              have hrm : r m = ρ₀ m := by
                dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                  ite_eq_left_iff.mpr fun h ↦ by lia]
              rw [htV, hrm]
              intro heq
              exact hm_not_V (heq.symm ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A m)))
            · refine ⟨m + 1, by lia, ?_⟩
              have hrm1 : r (m + 1) = ρ₀ (m + 1) := by
                dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                  ite_eq_left_iff.mpr fun h ↦ by lia]
              have hm1V : multivectorOf 𝒱' (r (m + 1)) = V := by
                rw [hrm1]; exact multivectorOf_eq_of_mem 𝒱' hV_parts (hm_after (m + 1) (by lia))
              rwa [hm1V]
      · by_cases htm : t ≤ m + 1
        · have hrt : r t = ρ₀ t := by
            dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
              ite_eq_left_iff.mpr fun h ↦ by lia]
          refine ⟨?_, ?_⟩
          · by_cases htV : multivectorOf 𝒱' (r t) = V
            · have hnc_τ : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A 0))) := by
                convert hnc' using 2
                rw [hρ'₀_0, htV, multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
              obtain ⟨⟨u_neg, hneg_lt, hne_neg⟩, _⟩ :=
                hρ'₀_ess.2 0 (hAK (hρ'₀A 0)) hnc_τ
              refine ⟨N - 1 + u_neg, by lia, ?_⟩
              have hru : r (N - 1 + u_neg) = ρ'₀ u_neg := by
                dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                have hidx : (N - 1 + u_neg) - (N - 1) = u_neg := by lia
                rw [hidx]
              have hτ_mv : multivectorOf 𝒱' (ρ'₀ 0) = V := by
                rw [hρ'₀_0]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
              rw [hru, htV, ← hτ_mv]
              exact hne_neg
            · refine ⟨N - 1, by lia, ?_⟩
              have hrN1 : r (N - 1) = τ := by
                dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                have h0 : (N - 1) - (N - 1) = 0 := by lia
                rw [h0, hρ'₀_0]
              have hN1V : multivectorOf 𝒱' (r (N - 1)) = V := by
                rw [hrN1]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
              rw [hN1V]
              exact Ne.symm htV
          · by_cases htV : multivectorOf 𝒱' (r t) = V
            · have hnc_τ : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A 0))) := by
                convert hnc' using 2
                rw [hρ'₀_0, htV, multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
              obtain ⟨_, ⟨u_pos, hpos_gt, hne_pos⟩⟩ :=
                hρ'₀_ess.2 0 (hAK (hρ'₀A 0)) hnc_τ
              refine ⟨m + 2 + u_pos, by lia, ?_⟩
              have hru : r (m + 2 + u_pos) = ρ'₀ u_pos := by
                dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                  ite_eq_right_iff.mpr fun h ↦ by lia]
                have hidx : (m + 2 + u_pos) - (m + 2) = u_pos := by lia
                rw [hidx]
              have hτ_mv : multivectorOf 𝒱' (ρ'₀ 0) = V := by
                rw [hρ'₀_0]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
              rw [htV, hru, ← hτ_mv]
              exact hne_pos
            · have ht_ne : t ≠ m + 1 := by
                intro heq
                rw [heq] at htV
                apply htV
                have hrm1 : r (m + 1) = ρ₀ (m + 1) := by
                  dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                    ite_eq_left_iff.mpr fun h ↦ by lia]
                rw [hrm1]
                exact multivectorOf_eq_of_mem 𝒱' hV_parts (hm_after (m + 1) (by lia))
              refine ⟨m + 1, by lia, ?_⟩
              have hrm1 : r (m + 1) = ρ₀ (m + 1) := by
                dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                  ite_eq_left_iff.mpr fun h ↦ by lia]
              have hm1V : multivectorOf 𝒱' (r (m + 1)) = V := by
                rw [hrm1]; exact multivectorOf_eq_of_mem 𝒱' hV_parts (hm_after (m + 1) (by lia))
              rwa [hm1V]
        · have hrt : r t = ρ'₀ (t - (m + 2)) := by
            dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
              ite_eq_right_iff.mpr fun h ↦ by lia]
          have hnc_shift : ¬ IsCritical K 𝔽
              (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A (t - (m + 2))))) := by
            convert hnc' using 2
            exact congrArg (multivectorOf 𝒱') hrt.symm
          obtain ⟨⟨u_neg, hneg_lt, hne_neg⟩, ⟨u_pos, hpos_gt, hne_pos⟩⟩ :=
            hρ'₀_ess.2 (t - (m + 2)) (hAK (hρ'₀A (t - (m + 2)))) hnc_shift
          refine ⟨?_, ?_⟩
          · by_cases hu0 : 0 ≤ u_neg
            · have hru : r (m + 2 + u_neg) = ρ'₀ u_neg := by
                dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                  ite_eq_right_iff.mpr fun h ↦ by lia]
                have hidx : (m + 2 + u_neg) - (m + 2) = u_neg := by lia
                rw [hidx]
              refine ⟨m + 2 + u_neg, by lia, ?_⟩
              rwa [hru, hrt]
            · by_cases htV : multivectorOf 𝒱' (r t) = V
              · refine ⟨m, by lia, ?_⟩
                have hrm : r m = ρ₀ m := by
                  dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                    ite_eq_left_iff.mpr fun h ↦ by lia]
                rw [hrm, htV]
                intro heq
                exact hm_not_V (heq ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A m)))
              · refine ⟨m + 1, by lia, ?_⟩
                have hrm1 : r (m + 1) = ρ₀ (m + 1) := by
                  dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                    ite_eq_left_iff.mpr fun h ↦ by lia]
                have hm1V : multivectorOf 𝒱' (r (m + 1)) = V := by
                  rw [hrm1]; exact multivectorOf_eq_of_mem 𝒱' hV_parts (hm_after (m + 1) (by lia))
                rw [hm1V]
                exact Ne.symm htV
          · have hru : r (m + 2 + u_pos) = ρ'₀ u_pos := by
              dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                ite_eq_right_iff.mpr fun h ↦ by lia]
              have hidx : (m + 2 + u_pos) - (m + 2) = u_pos := by lia
              rw [hidx]
            refine ⟨m + 2 + u_pos, by lia, ?_⟩
            rwa [hrt, hru]
    · dsimp [r]
      rw [ite_eq_right_iff.mpr fun h ↦ by lia,
        ite_eq_left_iff.mpr fun h ↦ by lia, hρ₀_0]

/-- **Proposition 14**: if $S'$ is obtained
from $S$ via Step 1(d) (`coarsenBetween`) of the Tracking Protocol, then $S \subseteq S'$ or
$S' \subseteq S$. -/
theorem subset_or_superset_of_coarsenBetween
    {𝒱 𝒱' : MultivectorField K} (hcoars : IsAtomicCoarsening K 𝒱 𝒱')
    {S S' : Set (Finset ι)} (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S)
    (hstep : trackingProtocolStep K 𝔽 𝒱 𝒱' S = .continuation .coarsenBetween S') :
    S ⊆ S' ∨ S' ⊆ S := by
  classical
  let V := mergedMultivector K 𝒱 𝒱'
  let A := convexVCompatibleHull K 𝒱' (S ∪ V)
  have hstep' : invPart K 𝔽 𝒱 A = S ∧ S' = invPart K 𝔽 𝒱' A := by
    rw [trackingProtocolStep_eq_continuation_iff] at hstep
    rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, hinv, rfl⟩
    all_goals first | cases h | exact ⟨hinv, rfl⟩
  obtain ⟨hinvA_eq, rfl⟩ := hstep'
  have hV_parts : V ∈ 𝒱'.parts := (hcoars.mergedMultivector_mem_sdiff K).1
  have hVK : V ⊆ K.faces := (𝒱'.convex_of_mem hV_parts).1
  have hSVK : S ∪ V ⊆ K.faces := Set.union_subset hS.subset_faces hVK
  have hSA : S ⊆ A := Set.subset_union_left.trans (subset_convexVCompatibleHull K 𝒱' (S ∪ V))
  have hVA : V ⊆ A := Set.subset_union_right.trans (subset_convexVCompatibleHull K 𝒱' (S ∪ V))
  have hAK : A ⊆ K.faces := (isConvex_convexVCompatibleHull K (𝒱 := 𝒱') hSVK).1
  by_cases hsub : S ⊆ invPart K 𝔽 𝒱' A
  · exact Or.inl hsub
  · right
    rw [Set.not_subset] at hsub
    obtain ⟨σ, hσS, hσ_not_S'⟩ := hsub
    -- Step 1: prove `Disjoint V (invPart K 𝔽 𝒱' A)`
    have hdisj : Disjoint V (invPart K 𝔽 𝒱' A) := by
      rw [Set.disjoint_left]
      intro τ hτV hτS'
      apply hσ_not_S'
      have hσ_in_S : σ ∈ invPart K 𝔽 𝒱 S := by
        rwa [hS.isInvariantSet.2]
      obtain ⟨_, ρ, hρS, hρ_ess, i₀, hi₀⟩ := hσ_in_S
      let ρ₀ : ℤ → Finset ι := fun t ↦ ρ (t + i₀)
      have hρ₀A : ∀ t : ℤ, ρ₀ t ∈ A := fun t ↦ hSA (hρS (t + i₀))
      have hρ₀_ess : IsEssentialSolution K 𝔽 𝒱 ρ₀ := IsEssentialSolution.shift K 𝔽 hρ_ess i₀
      have hρ₀_0 : ρ₀ 0 = σ := by simp [ρ₀, hi₀]
      have hρ₀_sol' : IsSolution K 𝒱' K.faces ρ₀ :=
        ⟨fun t ↦ hAK (hρ₀A t), fun t ↦ hcoars.mvMap_subset K (ρ₀ t) (hρ₀_ess.1.2 t)⟩
      have hρ₀_not_ess' : ¬ IsEssentialSolution K 𝔽 𝒱' ρ₀ := by
        intro hess'
        exact hσ_not_S' ⟨hSA hσS, ρ₀, hρ₀A, hess', 0, hρ₀_0⟩
      obtain ⟨j, hjK, hnc', htrap⟩ :=
        exists_trapped_index_of_not_isEssentialSolution K 𝔽 hρ₀_sol' hρ₀_not_ess'
      have hmv_j_eq_V : multivectorOf 𝒱' (ρ₀ j) = V := by
        by_contra hneV
        have hmem_parts : multivectorOf 𝒱' (ρ₀ j) ∈ 𝒱.parts := by
          by_contra hnot_parts
          have hsdiff : multivectorOf 𝒱' (ρ₀ j) ∈ 𝒱'.parts \ 𝒱.parts :=
            ⟨multivectorOf_mem_parts 𝒱' hjK, hnot_parts⟩
          rw [hcoars.sdiff_eq_singleton_mergedMultivector K, Set.mem_singleton_iff] at hsdiff
          exact hneV hsdiff
        have hmv_eq : multivectorOf 𝒱 (ρ₀ j) = multivectorOf 𝒱' (ρ₀ j) :=
          multivectorOf_eq_of_mem 𝒱 hmem_parts (mem_multivectorOf 𝒱' hjK)
        have hnc : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱 (hAK (hρ₀A j))) := by
          convert hnc' using 2
        obtain ⟨⟨i_neg, hlt, hne_neg⟩, ⟨i_pos, hgt, hne_pos⟩⟩ :=
          hρ₀_ess.2 j (hAK (hρ₀A j)) hnc
        rcases htrap with hleft | hright
        · have heq' := hleft i_neg (le_of_lt hlt)
          have hmv_neg : multivectorOf 𝒱 (ρ₀ i_neg) = multivectorOf 𝒱' (ρ₀ j) :=
            multivectorOf_eq_of_mem 𝒱 hmem_parts (heq' ▸ mem_multivectorOf 𝒱' (hρ₀_sol'.1 i_neg))
          exact hne_neg (hmv_neg.trans hmv_eq.symm)
        · have heq' := hright i_pos (le_of_lt hgt)
          have hmv_pos : multivectorOf 𝒱 (ρ₀ i_pos) = multivectorOf 𝒱' (ρ₀ j) :=
            multivectorOf_eq_of_mem 𝒱 hmem_parts (heq' ▸ mem_multivectorOf 𝒱' (hρ₀_sol'.1 i_pos))
          exact hne_pos (hmv_eq.trans hmv_pos.symm)
      obtain ⟨_, ρ', hρ'A, hρ'_ess, i₁, hi₁⟩ := hτS'
      let ρ'₀ : ℤ → Finset ι := fun t ↦ ρ' (t + i₁)
      have hρ'₀A : ∀ t : ℤ, ρ'₀ t ∈ A := fun t ↦ hρ'A (t + i₁)
      have hρ'₀_ess : IsEssentialSolution K 𝔽 𝒱' ρ'₀ := IsEssentialSolution.shift K 𝔽 hρ'_ess i₁
      have hρ'₀_0 : ρ'₀ 0 = τ := by simp [ρ'₀, hi₁]
      by_cases hσV : σ ∈ V
      · -- Cycle `τ → σ → τ` inside `V`
        let γ : ℤ → Finset ι := fun t ↦ if t = 1 then σ else τ
        have hγ : IsPath K 𝒱' A 2 γ := by
          refine ⟨fun t _ _ ↦ ?_, fun t ht0 ht2 ↦ ?_⟩
          · dsimp [γ]; split_ifs
            · exact hVA hσV
            · exact hVA hτV
          · have htc : t = 0 ∨ t = 1 := by lia
            rcases htc with rfl | rfl
            · have h0 : γ 0 = τ := by simp [γ]
              have h1 : γ (0 + 1) = σ := by simp [γ]
              rw [h0, h1]
              refine Or.inr ?_
              rw [multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
              exact hσV
            · have h1 : γ 1 = σ := by simp [γ]
              have h2 : γ (1 + 1) = τ := by simp [γ]
              rw [h1, h2]
              refine Or.inr ?_
              rw [multivectorOf_eq_of_mem 𝒱' hV_parts hσV]
              exact hτV
        let ρ'₂ : ℤ → Finset ι := fun t ↦ ρ'₀ (t - 2)
        have hρ'₂_ess : IsEssentialSolution K 𝔽 𝒱' ρ'₂ :=
          IsEssentialSolution.shift K 𝔽 hρ'₀_ess (-2)
        have hρ'₂_2 : ρ'₂ 2 = γ 2 := by
          dsimp [ρ'₂, γ]; norm_num [hρ'₀_0]
        obtain ⟨r, hrA, hress, hr_eq⟩ := IsEssentialSolution.gluePath K 𝔽 hAK
          hρ'₀A hρ'₀_ess hγ (hρ'₀_0.trans (by simp [γ])) hρ'₂_2
          (fun t ↦ hρ'₀A (t - 2)) hρ'₂_ess
        exact ⟨hSA hσS, r, hrA, hress, 1, hr_eq 1 (by lia) (by lia)⟩
      · rcases htrap with hleft | hright
        · have hj_neg : j < 0 := by
            by_contra hge
            have h0V : ρ₀ 0 ∈ V :=
              hmv_j_eq_V ▸ (hleft 0 (by lia) ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A 0)))
            exact hσV (hρ₀_0 ▸ h0V)
          have hleft_V : ∀ i : ℤ, i ≤ j → ρ₀ i ∈ V := fun i hi ↦
            hmv_j_eq_V ▸ (hleft i hi ▸ mem_multivectorOf 𝒱' (hρ₀_sol'.1 i))
          -- Find the first index `m` in `j < m ≤ 0` with `ρ₀ m ∉ V`.
          have hex_m : ∃ m : ℤ, j < m ∧ m ≤ 0 ∧ ρ₀ m ∉ V ∧ ∀ i : ℤ, i < m → ρ₀ i ∈ V := by
            let P : ℕ → Prop := fun d ↦ d ≤ (-j).toNat ∧ ρ₀ (j + (d : ℤ)) ∉ V
            have hex_d : ∃ d : ℕ, P d := by
              refine ⟨(-j).toNat, le_rfl, ?_⟩
              have hidx : j + ((-j).toNat : ℤ) = 0 := by lia
              rw [hidx, hρ₀_0]
              exact hσV
            let d₀ := Nat.find hex_d
            have hd₀ : P d₀ := Nat.find_spec hex_d
            refine ⟨j + (d₀ : ℤ), ?_, by lia, hd₀.2, fun i hi ↦ ?_⟩
            · by_contra hle
              have hd0 : d₀ = 0 := by lia
              have hjV : ρ₀ j ∈ V := hleft_V j le_rfl
              have hnot := hd₀.2
              rw [hd0, Nat.cast_zero, add_zero] at hnot
              exact hnot hjV
            · by_cases hij : i ≤ j
              · exact hleft_V i hij
              · by_contra hiV
                have hlt_d₀ : (i - j).toNat < d₀ := by lia
                apply Nat.find_min hex_d hlt_d₀
                refine ⟨by lia, ?_⟩
                have hidx : j + (((i - j).toNat : ℕ) : ℤ) = i := by lia
                rwa [hidx]
          obtain ⟨m, hjm, hm0, hm_not_V, hm_before⟩ := hex_m
          by_cases hinf_right : ∀ N : ℤ, 0 < N → ∃ s : ℤ, N < s ∧ ρ₀ s ∉ V
          · let r : ℤ → Finset ι := fun t ↦ if t ≤ m - 2 then ρ'₀ (t - (m - 2)) else ρ₀ t
            have hrA : ∀ t : ℤ, r t ∈ A := fun t ↦ by
              dsimp [r]; split_ifs
              · exact hρ'₀A _
              · exact hρ₀A t
            have hr_sol' : IsSolution K 𝒱' K.faces r := by
              refine ⟨fun t ↦ hAK (hrA t), fun t ↦ ?_⟩
              by_cases ht1 : t + 1 ≤ m - 2
              · dsimp [r]
                rw [ite_eq_left_iff.mpr fun h ↦ by lia, ite_eq_left_iff.mpr fun h ↦ by lia]
                have hidx : (t + 1) - (m - 2) = (t - (m - 2)) + 1 := by lia
                rw [hidx]
                exact hρ'₀_ess.1.2 (t - (m - 2))
              · by_cases ht : t ≤ m - 2
                · have hrt1 : r (t + 1) = ρ₀ (t + 1) := ite_eq_right_iff.mpr fun h ↦ by lia
                  have hrt : r t = ρ'₀ (t - (m - 2)) := ite_eq_left_iff.mpr fun h ↦ by lia
                  rw [hrt1, hrt]
                  have h0 : t - (m - 2) = 0 := by lia
                  have hm1 : t + 1 = m - 1 := by lia
                  rw [h0, hρ'₀_0, hm1]
                  refine Or.inr ?_
                  rw [multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
                  exact hm_before (m - 1) (by lia)
                · dsimp [r]
                  rw [ite_eq_right_iff.mpr fun h ↦ by lia, ite_eq_right_iff.mpr fun h ↦ by lia]
                  exact hcoars.mvMap_subset K (ρ₀ t) (hρ₀_ess.1.2 t)
            refine ⟨hSA hσS, r, hrA, ⟨hr_sol', fun t htK hnc' ↦ ?_⟩, 0, ?_⟩
            · by_cases htm : t ≤ m - 2
              · have hrt : r t = ρ'₀ (t - (m - 2)) := ite_eq_left_iff.mpr fun h ↦ by lia
                have hnc_shift : ¬ IsCritical K 𝔽
                    (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A (t - (m - 2))))) := by
                  convert hnc' using 2
                  exact congrArg (multivectorOf 𝒱') hrt.symm
                obtain ⟨⟨u_neg, hneg_lt, hne_neg⟩, ⟨u_pos, hpos_gt, hne_pos⟩⟩ :=
                  hρ'₀_ess.2 (t - (m - 2)) (hAK (hρ'₀A (t - (m - 2)))) hnc_shift
                refine ⟨?_, ?_⟩
                · have hru : r (m - 2 + u_neg) = ρ'₀ u_neg := by
                    dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                    have hidx : (m - 2 + u_neg) - (m - 2) = u_neg := by lia
                    rw [hidx]
                  refine ⟨m - 2 + u_neg, by lia, ?_⟩
                  rwa [hru, hrt]
                · by_cases hu0 : u_pos ≤ 0
                  · have hru : r (m - 2 + u_pos) = ρ'₀ u_pos := by
                      dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                      have hidx : (m - 2 + u_pos) - (m - 2) = u_pos := by lia
                      rw [hidx]
                    refine ⟨m - 2 + u_pos, by lia, ?_⟩
                    rwa [hrt, hru]
                  · by_cases htV : multivectorOf 𝒱' (r t) = V
                    · refine ⟨m, by lia, ?_⟩
                      have hrm : r m = ρ₀ m := ite_eq_right_iff.mpr fun h ↦ by lia
                      rw [htV, hrm]
                      intro heq
                      exact hm_not_V (heq.symm ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A m)))
                    · refine ⟨m - 1, by lia, ?_⟩
                      have hrm1 : r (m - 1) = ρ₀ (m - 1) := ite_eq_right_iff.mpr fun h ↦ by lia
                      have hm1V : multivectorOf 𝒱' (r (m - 1)) = V := by
                        rw [hrm1]
                        exact multivectorOf_eq_of_mem 𝒱' hV_parts (hm_before (m - 1) (by lia))
                      rwa [hm1V]
              · have hrt : r t = ρ₀ t := ite_eq_right_iff.mpr fun h ↦ by lia
                refine ⟨?_, ?_⟩
                · by_cases htV : multivectorOf 𝒱' (r t) = V
                  · have hnc_τ : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A 0))) := by
                      convert hnc' using 2
                      rw [hρ'₀_0, htV, multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
                    obtain ⟨⟨u_neg, hneg_lt, hne_neg⟩, _⟩ :=
                      hρ'₀_ess.2 0 (hAK (hρ'₀A 0)) hnc_τ
                    refine ⟨m - 2 + u_neg, by lia, ?_⟩
                    have hru : r (m - 2 + u_neg) = ρ'₀ u_neg := by
                      dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                      have hidx : (m - 2 + u_neg) - (m - 2) = u_neg := by lia
                      rw [hidx]
                    have hτ_mv : multivectorOf 𝒱' (ρ'₀ 0) = V := by
                      rw [hρ'₀_0]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
                    rw [hru, htV, ← hτ_mv]
                    exact hne_neg
                  · refine ⟨m - 2, by lia, ?_⟩
                    have hrm2 : r (m - 2) = τ := by
                      dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                      have h0 : (m - 2) - (m - 2) = 0 := by lia
                      rw [h0, hρ'₀_0]
                    have hm2V : multivectorOf 𝒱' (r (m - 2)) = V := by
                      rw [hrm2]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
                    rw [hm2V]
                    exact Ne.symm htV
                · by_cases htV : multivectorOf 𝒱' (r t) = V
                  · obtain ⟨s, hs_gt, hs_not_V⟩ := hinf_right (max t 1) (by lia)
                    have hrs : r s = ρ₀ s := ite_eq_right_iff.mpr fun h ↦ by lia
                    refine ⟨s, by lia, ?_⟩
                    rw [htV, hrs]
                    intro heq
                    exact hs_not_V (heq.symm ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A s)))
                  · have hmem_parts : multivectorOf 𝒱' (r t) ∈ 𝒱.parts := by
                      by_contra hnot
                      have hsdiff : multivectorOf 𝒱' (r t) ∈ 𝒱'.parts \ 𝒱.parts :=
                        ⟨multivectorOf_mem_parts 𝒱' htK, hnot⟩
                      rw [hcoars.sdiff_eq_singleton_mergedMultivector K,
                        Set.mem_singleton_iff] at hsdiff
                      exact htV hsdiff
                    have hmv_eq : multivectorOf 𝒱 (ρ₀ t) = multivectorOf 𝒱' (r t) := by
                      rw [← hrt]
                      exact multivectorOf_eq_of_mem 𝒱 hmem_parts (mem_multivectorOf 𝒱' htK)
                    have hnc : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱 (hAK (hρ₀A t))) := by
                      convert hnc' using 2
                    obtain ⟨_, ⟨s, hs_gt, hne_s⟩⟩ := hρ₀_ess.2 t (hAK (hρ₀A t)) hnc
                    have hrs : r s = ρ₀ s := ite_eq_right_iff.mpr fun h ↦ by lia
                    refine ⟨s, hs_gt, ?_⟩
                    rw [hrs, ← hmv_eq]
                    intro heq
                    apply hne_s
                    have hs_in : ρ₀ s ∈ multivectorOf 𝒱' (r t) :=
                      hmv_eq ▸ (heq ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A s)))
                    exact hmv_eq.trans (multivectorOf_eq_of_mem 𝒱 hmem_parts hs_in).symm
            · dsimp [r]
              rw [ite_eq_right_iff.mpr fun h ↦ by lia, hρ₀_0]
          · push Not at hinf_right
            obtain ⟨N₀, hN₀0, hN₀V⟩ := hinf_right
            let N := N₀ + 1
            have hN0 : 0 < N := by lia
            have hNV : ∀ s : ℤ, N ≤ s → ρ₀ s ∈ V := fun s hs ↦ hN₀V s (by lia)
            let r : ℤ → Finset ι := fun t ↦
              if t ≤ m - 2 then ρ'₀ (t - (m - 2))
              else if t ≤ N then ρ₀ t
              else ρ'₀ (t - (N + 1))
            have hrA : ∀ t : ℤ, r t ∈ A := fun t ↦ by
              dsimp [r]; split_ifs
              · exact hρ'₀A _
              · exact hρ₀A t
              · exact hρ'₀A _
            have hr_sol' : IsSolution K 𝒱' K.faces r := by
              refine ⟨fun t ↦ hAK (hrA t), fun t ↦ ?_⟩
              by_cases ht1 : t + 1 ≤ m - 2
              · dsimp [r]
                rw [ite_eq_left_iff.mpr fun h ↦ by lia, ite_eq_left_iff.mpr fun h ↦ by lia]
                have hidx : (t + 1) - (m - 2) = (t - (m - 2)) + 1 := by lia
                rw [hidx]
                exact hρ'₀_ess.1.2 (t - (m - 2))
              · by_cases ht : t ≤ m - 2
                · have hrt1 : r (t + 1) = ρ₀ (t + 1) := by
                    dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                      ite_eq_left_iff.mpr fun h ↦ by lia]
                  have hrt : r t = ρ'₀ (t - (m - 2)) := ite_eq_left_iff.mpr fun h ↦ by lia
                  rw [hrt1, hrt]
                  have h0 : t - (m - 2) = 0 := by lia
                  have hm1 : t + 1 = m - 1 := by lia
                  rw [h0, hρ'₀_0, hm1]
                  refine Or.inr ?_
                  rw [multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
                  exact hm_before (m - 1) (by lia)
                · by_cases htN1 : t + 1 ≤ N
                  · have hrt1 : r (t + 1) = ρ₀ (t + 1) := by
                      dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                        ite_eq_left_iff.mpr fun h ↦ by lia]
                    have hrt : r t = ρ₀ t := by
                      dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                        ite_eq_left_iff.mpr fun h ↦ by lia]
                    rw [hrt1, hrt]
                    exact hcoars.mvMap_subset K (ρ₀ t) (hρ₀_ess.1.2 t)
                  · by_cases htN : t ≤ N
                    · have hrt1 : r (t + 1) = ρ'₀ ((t + 1) - (N + 1)) := by
                        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                          ite_eq_right_iff.mpr fun h ↦ by lia]
                      have hrt : r t = ρ₀ t := by
                        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                          ite_eq_left_iff.mpr fun h ↦ by lia]
                      rw [hrt1, hrt]
                      have h0 : (t + 1) - (N + 1) = 0 := by lia
                      rw [h0, hρ'₀_0]
                      refine Or.inr ?_
                      rw [multivectorOf_eq_of_mem 𝒱' hV_parts (hNV t (by lia))]
                      exact hτV
                    · have hrt1 : r (t + 1) = ρ'₀ ((t + 1) - (N + 1)) := by
                        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                          ite_eq_right_iff.mpr fun h ↦ by lia]
                      have hrt : r t = ρ'₀ (t - (N + 1)) := by
                        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                          ite_eq_right_iff.mpr fun h ↦ by lia]
                      rw [hrt1, hrt]
                      have hidx : (t + 1) - (N + 1) = (t - (N + 1)) + 1 := by lia
                      rw [hidx]
                      exact hρ'₀_ess.1.2 (t - (N + 1))
            refine ⟨hSA hσS, r, hrA, ⟨hr_sol', fun t htK hnc' ↦ ?_⟩, 0, ?_⟩
            · by_cases htm : t ≤ m - 2
              · have hrt : r t = ρ'₀ (t - (m - 2)) := ite_eq_left_iff.mpr fun h ↦ by lia
                have hnc_shift : ¬ IsCritical K 𝔽
                    (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A (t - (m - 2))))) := by
                  convert hnc' using 2
                  exact congrArg (multivectorOf 𝒱') hrt.symm
                obtain ⟨⟨u_neg, hneg_lt, hne_neg⟩, ⟨u_pos, hpos_gt, hne_pos⟩⟩ :=
                  hρ'₀_ess.2 (t - (m - 2)) (hAK (hρ'₀A (t - (m - 2)))) hnc_shift
                refine ⟨?_, ?_⟩
                · have hru : r (m - 2 + u_neg) = ρ'₀ u_neg := by
                    dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                    have hidx : (m - 2 + u_neg) - (m - 2) = u_neg := by lia
                    rw [hidx]
                  refine ⟨m - 2 + u_neg, by lia, ?_⟩
                  rwa [hru, hrt]
                · by_cases hu0 : u_pos ≤ 0
                  · have hru : r (m - 2 + u_pos) = ρ'₀ u_pos := by
                      dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                      have hidx : (m - 2 + u_pos) - (m - 2) = u_pos := by lia
                      rw [hidx]
                    refine ⟨m - 2 + u_pos, by lia, ?_⟩
                    rwa [hrt, hru]
                  · by_cases htV : multivectorOf 𝒱' (r t) = V
                    · refine ⟨m, by lia, ?_⟩
                      have hrm : r m = ρ₀ m := by
                        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                          ite_eq_left_iff.mpr fun h ↦ by lia]
                      rw [htV, hrm]
                      intro heq
                      exact hm_not_V (heq.symm ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A m)))
                    · refine ⟨m - 1, by lia, ?_⟩
                      have hrm1 : r (m - 1) = ρ₀ (m - 1) := by
                        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                          ite_eq_left_iff.mpr fun h ↦ by lia]
                      have hm1V : multivectorOf 𝒱' (r (m - 1)) = V := by
                        rw [hrm1]
                        exact multivectorOf_eq_of_mem 𝒱' hV_parts (hm_before (m - 1) (by lia))
                      rwa [hm1V]
              · by_cases htN : t ≤ N
                · have hrt : r t = ρ₀ t := by
                    dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                      ite_eq_left_iff.mpr fun h ↦ by lia]
                  refine ⟨?_, ?_⟩
                  · by_cases htV : multivectorOf 𝒱' (r t) = V
                    · have hnc_τ :
                          ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A 0))) := by
                        convert hnc' using 2
                        rw [hρ'₀_0, htV, multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
                      obtain ⟨⟨u_neg, hneg_lt, hne_neg⟩, _⟩ :=
                        hρ'₀_ess.2 0 (hAK (hρ'₀A 0)) hnc_τ
                      refine ⟨m - 2 + u_neg, by lia, ?_⟩
                      have hru : r (m - 2 + u_neg) = ρ'₀ u_neg := by
                        dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                        have hidx : (m - 2 + u_neg) - (m - 2) = u_neg := by lia
                        rw [hidx]
                      have hτ_mv : multivectorOf 𝒱' (ρ'₀ 0) = V := by
                        rw [hρ'₀_0]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
                      rw [hru, htV, ← hτ_mv]
                      exact hne_neg
                    · refine ⟨m - 2, by lia, ?_⟩
                      have hrm2 : r (m - 2) = τ := by
                        dsimp [r]; rw [ite_eq_left_iff.mpr fun h ↦ by lia]
                        have h0 : (m - 2) - (m - 2) = 0 := by lia
                        rw [h0, hρ'₀_0]
                      have hm2V : multivectorOf 𝒱' (r (m - 2)) = V := by
                        rw [hrm2]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
                      rw [hm2V]
                      exact Ne.symm htV
                  · by_cases htV : multivectorOf 𝒱' (r t) = V
                    · have hnc_τ :
                          ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A 0))) := by
                        convert hnc' using 2
                        rw [hρ'₀_0, htV, multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
                      obtain ⟨_, ⟨u_pos, hpos_gt, hne_pos⟩⟩ :=
                        hρ'₀_ess.2 0 (hAK (hρ'₀A 0)) hnc_τ
                      refine ⟨N + 1 + u_pos, by lia, ?_⟩
                      have hru : r (N + 1 + u_pos) = ρ'₀ u_pos := by
                        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                          ite_eq_right_iff.mpr fun h ↦ by lia]
                        have hidx : (N + 1 + u_pos) - (N + 1) = u_pos := by lia
                        rw [hidx]
                      have hτ_mv : multivectorOf 𝒱' (ρ'₀ 0) = V := by
                        rw [hρ'₀_0]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
                      rw [htV, hru, ← hτ_mv]
                      exact hne_pos
                    · refine ⟨N + 1, by lia, ?_⟩
                      have hrN1 : r (N + 1) = τ := by
                        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                          ite_eq_right_iff.mpr fun h ↦ by lia]
                        have h0 : (N + 1) - (N + 1) = 0 := by lia
                        rw [h0, hρ'₀_0]
                      have hN1V : multivectorOf 𝒱' (r (N + 1)) = V := by
                        rw [hrN1]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
                      rwa [hN1V]
                · have hrt : r t = ρ'₀ (t - (N + 1)) := by
                    dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                      ite_eq_right_iff.mpr fun h ↦ by lia]
                  have hnc_shift : ¬ IsCritical K 𝔽
                      (isConvex_multivectorOf 𝒱' (hAK (hρ'₀A (t - (N + 1))))) := by
                    convert hnc' using 2
                    exact congrArg (multivectorOf 𝒱') hrt.symm
                  obtain ⟨⟨u_neg, hneg_lt, hne_neg⟩, ⟨u_pos, hpos_gt, hne_pos⟩⟩ :=
                    hρ'₀_ess.2 (t - (N + 1)) (hAK (hρ'₀A (t - (N + 1)))) hnc_shift
                  refine ⟨?_, ?_⟩
                  · by_cases hu0 : 0 ≤ u_neg
                    · have hru : r (N + 1 + u_neg) = ρ'₀ u_neg := by
                        dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                          ite_eq_right_iff.mpr fun h ↦ by lia]
                        have hidx : (N + 1 + u_neg) - (N + 1) = u_neg := by lia
                        rw [hidx]
                      refine ⟨N + 1 + u_neg, by lia, ?_⟩
                      rwa [hru, hrt]
                    · by_cases htV : multivectorOf 𝒱' (r t) = V
                      · refine ⟨m, by lia, ?_⟩
                        have hrm : r m = ρ₀ m := by
                          dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                            ite_eq_left_iff.mpr fun h ↦ by lia]
                        rw [htV, hrm]
                        intro heq
                        exact hm_not_V (heq.symm ▸ mem_multivectorOf 𝒱' (hAK (hρ₀A m)))
                      · have ht_ne : t ≠ N + 1 := by
                          intro heq
                          rw [heq] at htV
                          apply htV
                          have hrN1 : r (N + 1) = τ := by
                            dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                              ite_eq_right_iff.mpr fun h ↦ by lia]
                            have h0 : (N + 1) - (N + 1) = 0 := by lia
                            rw [h0, hρ'₀_0]
                          rw [hrN1]
                          exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
                        refine ⟨N + 1, by lia, ?_⟩
                        have hrN1 : r (N + 1) = τ := by
                          dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                            ite_eq_right_iff.mpr fun h ↦ by lia]
                          have h0 : (N + 1) - (N + 1) = 0 := by lia
                          rw [h0, hρ'₀_0]
                        have hN1V : multivectorOf 𝒱' (r (N + 1)) = V := by
                          rw [hrN1]; exact multivectorOf_eq_of_mem 𝒱' hV_parts hτV
                        rw [hN1V]
                        exact Ne.symm htV
                  · have hru : r (N + 1 + u_pos) = ρ'₀ u_pos := by
                      dsimp [r]; rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                        ite_eq_right_iff.mpr fun h ↦ by lia]
                      have hidx : (N + 1 + u_pos) - (N + 1) = u_pos := by lia
                      rw [hidx]
                    refine ⟨N + 1 + u_pos, by lia, ?_⟩
                    rwa [hrt, hru]
            · dsimp [r]
              rw [ite_eq_right_iff.mpr fun h ↦ by lia,
                ite_eq_left_iff.mpr fun h ↦ by lia, hρ₀_0]
        · refine mem_invPart_of_right_trapped_outside K 𝔽 hcoars hAK (hSA hσS) hτV
            hρ₀A hρ₀_ess hρ₀_0 hσV (j := j) ?_ hρ'₀A hρ'₀_ess hρ'₀_0
          intro i hi
          have hiV : multivectorOf 𝒱' (ρ₀ i) = V := (hright i hi).trans hmv_j_eq_V
          have hmem := mem_multivectorOf 𝒱' (hAK (hρ₀A i))
          rw [hiV] at hmem
          exact hmem
    -- Step 2: deduce `invPart K 𝔽 𝒱' A ⊆ invPart K 𝔽 𝒱 A = S` from `Disjoint V (invPart K 𝔽 𝒱' A)`
    rw [← hinvA_eq]
    rintro ω ⟨hωA, γ, hγA, hγ_ess', i_ω, hi_ω⟩
    have hγ_ess : IsEssentialSolution K 𝔽 𝒱 γ := by
      have hγ_sol : IsSolution K 𝒱 K.faces γ := by
        refine ⟨fun t ↦ hAK (hγA t), fun t ↦ ?_⟩
        have hstep := hγ_ess'.1.2 t
        rcases hstep with hcl | hmv
        · exact Or.inl hcl
        · refine Or.inr ?_
          have ht_in_S' : γ t ∈ invPart K 𝔽 𝒱' A := ⟨hγA t, γ, hγA, hγ_ess', t, rfl⟩
          have hnotV : multivectorOf 𝒱' (γ t) ≠ V := by
            intro heq
            exact Set.disjoint_left.mp hdisj
              (heq ▸ mem_multivectorOf 𝒱' (hAK (hγA t))) ht_in_S'
          have hmem_parts : multivectorOf 𝒱' (γ t) ∈ 𝒱.parts := by
            by_contra hnot
            have hsdiff : multivectorOf 𝒱' (γ t) ∈ 𝒱'.parts \ 𝒱.parts :=
              ⟨multivectorOf_mem_parts 𝒱' (hAK (hγA t)), hnot⟩
            rw [hcoars.sdiff_eq_singleton_mergedMultivector K, Set.mem_singleton_iff] at hsdiff
            exact hnotV hsdiff
          have hmv_eq : multivectorOf 𝒱 (γ t) = multivectorOf 𝒱' (γ t) :=
            multivectorOf_eq_of_mem 𝒱 hmem_parts (mem_multivectorOf 𝒱' (hAK (hγA t)))
          rwa [hmv_eq]
      refine ⟨hγ_sol, fun t htK hnc ↦ ?_⟩
      have ht_in_S' : γ t ∈ invPart K 𝔽 𝒱' A := ⟨hγA t, γ, hγA, hγ_ess', t, rfl⟩
      have hnotV : multivectorOf 𝒱' (γ t) ≠ V := by
        intro heq
        exact Set.disjoint_left.mp hdisj
          (heq ▸ mem_multivectorOf 𝒱' (hAK (hγA t))) ht_in_S'
      have hmem_parts : multivectorOf 𝒱' (γ t) ∈ 𝒱.parts := by
        by_contra hnot
        have hsdiff : multivectorOf 𝒱' (γ t) ∈ 𝒱'.parts \ 𝒱.parts :=
          ⟨multivectorOf_mem_parts 𝒱' (hAK (hγA t)), hnot⟩
        rw [hcoars.sdiff_eq_singleton_mergedMultivector K, Set.mem_singleton_iff] at hsdiff
        exact hnotV hsdiff
      have hmv_eq : multivectorOf 𝒱 (γ t) = multivectorOf 𝒱' (γ t) :=
        multivectorOf_eq_of_mem 𝒱 hmem_parts (mem_multivectorOf 𝒱' (hAK (hγA t)))
      have hnc' : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱' (hAK (hγA t))) := by
        convert hnc using 2
        exact hmv_eq.symm
      obtain ⟨⟨s_neg, hlt, hne_neg⟩, ⟨s_pos, hgt, hne_pos⟩⟩ :=
        hγ_ess'.2 t (hAK (hγA t)) hnc'
      refine ⟨⟨s_neg, hlt, ?_⟩, ⟨s_pos, hgt, ?_⟩⟩
      · intro heq
        apply hne_neg
        have hs_in : γ s_neg ∈ multivectorOf 𝒱' (γ t) :=
          hmv_eq ▸ (heq ▸ mem_multivectorOf 𝒱 (hAK (hγA s_neg)))
        exact multivectorOf_eq_of_mem 𝒱' (multivectorOf_mem_parts 𝒱' (hAK (hγA t))) hs_in
      · intro heq
        apply hne_pos
        have hs_in : γ s_pos ∈ multivectorOf 𝒱' (γ t) :=
          hmv_eq ▸ (heq ▸ mem_multivectorOf 𝒱 (hAK (hγA s_pos)))
        exact (multivectorOf_eq_of_mem 𝒱' (multivectorOf_mem_parts 𝒱' (hAK (hγA t))) hs_in).symm
    exact ⟨hωA, γ, hγA, hγ_ess, i_ω, hi_ω⟩

/-- **Theorem 15**: if $S'$ is obtained by applying Step 1 of the
Tracking Protocol to an isolated invariant set $S$ under $\mathcal{V}$ across an atomic
rearrangement $\mathcal{V}'$, then $S \subseteq S'$ or $S' \subseteq S$. -/
theorem subset_or_superset_of_trackingProtocolStep_continuation
    {𝒱 𝒱' : MultivectorField K} (hrearr : IsAtomicRearrangement K 𝒱 𝒱')
    {S S' : Set (Finset ι)} (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S)
    {c : ContinuationCase}
    (hstep : trackingProtocolStep K 𝔽 𝒱 𝒱' S = .continuation c S') :
    S ⊆ S' ∨ S' ⊆ S := by
  cases c with
  | refinement =>
    exact Or.inr (subset_of_trackingProtocolStep_abc K 𝔽 (Or.inl rfl) hstep)
  | coarsenWithin =>
    exact Or.inr (subset_of_trackingProtocolStep_abc K 𝔽 (Or.inr (Or.inl rfl)) hstep)
  | coarsenOutside =>
    exact Or.inr (subset_of_trackingProtocolStep_abc K 𝔽 (Or.inr (Or.inr rfl)) hstep)
  | coarsenBetween =>
    have hstep' := hstep
    rw [trackingProtocolStep_eq_continuation_iff] at hstep'
    rcases hstep' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hnref, _⟩
    all_goals first | cases h | exact (subset_or_superset_of_coarsenBetween K 𝔽
      (hrearr.resolve_left hnref) hS hstep)

/-- **Proposition 16**: let $S$ be an isolated invariant set
under $\mathcal{V}$, and let $S'$ be obtained by applying Step 1 of the Tracking Protocol to $S$
across an atomic rearrangement $\mathcal{V}'$. If $S''$ is any isolated invariant set under
$\mathcal{V}'$ sharing a common index pair with $S$, then $S' \subseteq S''$; moreover, if
$S'' \subseteq S$, then $S' = S''$. -/
theorem trackingProtocolStep_continuation_minimal
    {𝒱 𝒱' : MultivectorField K} (hrearr : IsAtomicRearrangement K 𝒱 𝒱')
    {S S' S'' P E : Set (Finset ι)}
    {c : ContinuationCase}
    (hstep : trackingProtocolStep K 𝔽 𝒱 𝒱' S = .continuation c S')
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) (hPE' : IsIndexPair K 𝔽 𝒱' S'' P E) :
    S' ⊆ S'' ∧ (S'' ⊆ S → S' = S'') := by
  have hSPE : S ⊆ P \ E := by
    rw [← hPE.invPart_sdiff_eq]
    exact invPart_subset K 𝔽 𝒱 (P \ E)
  have hS''_inv : invPart K 𝔽 𝒱' S'' = S'' := hPE'.isolated.isInvariantSet.2
  rw [trackingProtocolStep_eq_continuation_iff] at hstep
  rcases hstep with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨_, hnref, _, hnot_disj, _, rfl⟩
  · refine ⟨?_, fun hS''_sub_S ↦ Set.Subset.antisymm ?_ ?_⟩
    · rw [← hPE'.invPart_sdiff_eq]; exact invPart_mono K 𝔽 𝒱' hSPE
    · rw [← hPE'.invPart_sdiff_eq]; exact invPart_mono K 𝔽 𝒱' hSPE
    · rw [← hS''_inv]; exact invPart_mono K 𝔽 𝒱' hS''_sub_S
  · refine ⟨?_, fun hS''_sub_S ↦ Set.Subset.antisymm ?_ ?_⟩
    · rw [← hPE'.invPart_sdiff_eq]; exact invPart_mono K 𝔽 𝒱' hSPE
    · rw [← hPE'.invPart_sdiff_eq]; exact invPart_mono K 𝔽 𝒱' hSPE
    · rw [← hS''_inv]; exact invPart_mono K 𝔽 𝒱' hS''_sub_S
  · refine ⟨?_, fun hS''_sub_S ↦ Set.Subset.antisymm ?_ ?_⟩
    · rw [← hPE'.invPart_sdiff_eq]; exact invPart_mono K 𝔽 𝒱' hSPE
    · rw [← hPE'.invPart_sdiff_eq]; exact invPart_mono K 𝔽 𝒱' hSPE
    · rw [← hS''_inv]; exact invPart_mono K 𝔽 𝒱' hS''_sub_S
  · have hcoars : IsAtomicCoarsening K 𝒱 𝒱' := hrearr.resolve_left hnref
    let V := mergedMultivector K 𝒱 𝒱'
    obtain ⟨hconvPE, hcompPE'⟩ := isConvex_and_isVCompatible_sdiff_of_isIndexPair K 𝔽 hPE'
    obtain ⟨τ, hτV, hτS⟩ := Set.not_disjoint_iff_nonempty_inter.mp hnot_disj
    have hV_PE : V ⊆ P \ E := by
      have heqV : multivectorOf 𝒱' τ = V :=
        multivectorOf_eq_of_mem 𝒱' (hcoars.mergedMultivector_mem_sdiff K).1 hτV
      rw [← heqV]
      exact hcompPE'.2 (hSPE hτS)
    have hAPE : convexVCompatibleHull K 𝒱' (S ∪ V) ⊆ P \ E :=
      convexVCompatibleHull_minimal K (Set.union_subset hSPE hV_PE) hconvPE hcompPE'
    have hsub : invPart K 𝔽 𝒱' (convexVCompatibleHull K 𝒱' (S ∪ V)) ⊆ S'' := by
      rw [← hPE'.invPart_sdiff_eq]
      exact invPart_mono K 𝔽 𝒱' hAPE
    refine ⟨hsub, fun hS''_sub_S ↦ Set.Subset.antisymm hsub ?_⟩
    have hS''_sub_A : S'' ⊆ convexVCompatibleHull K 𝒱' (S ∪ V) :=
      hS''_sub_S.trans
        (Set.subset_union_left.trans (subset_convexVCompatibleHull K 𝒱' (S ∪ V)))
    rw [← hS''_inv]
    exact invPart_mono K 𝔽 𝒱' hS''_sub_A

end CharacterizingTracked

end Papers.arxiv_2203_05727
