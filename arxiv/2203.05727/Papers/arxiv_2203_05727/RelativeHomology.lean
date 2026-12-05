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

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Closed Subcomplexes and Relative Simplicial Homology

This module formalizes simplex closure (`closure`), mouth (`mouth`), closed subsets (`IsClosedSet`)
of an `AbstractSimplicialComplex`, the ordered relative simplicial chain complex
`relativeChainComplex` of a closed pair `(P, E)` over a field `𝔽`, relative simplicial homology
`RelativeHomology`, functoriality for pair inclusions, simplicial excision (`(A ∪ B, B)` vs.
`(A, A ∩ B)`), the two canonical short exact sequences for triples `(P', E) ⊆ (P, E)` and
`(P, E') ⊆ (P, E)`, and finite-dimensionality on finite simplicial complexes.

## Main declarations

- `Papers.arxiv_2203_05727.closure`, `Papers.arxiv_2203_05727.mouth`,
  `Papers.arxiv_2203_05727.IsClosedSet`: face-closure, mouth $\mathrm{cl}(A) \setminus A$, and
  closedness of subsets of simplices in an abstract simplicial complex.
- `Papers.arxiv_2203_05727.RelativeCell`, `Papers.arxiv_2203_05727.RelativeChain`,
  `Papers.arxiv_2203_05727.relativeChainComplex`, `Papers.arxiv_2203_05727.RelativeHomology`:
  relative ordered simplicial chain complex and homology $H_k(P, E; \mathbb{F})$ of a closed pair.
- `Papers.arxiv_2203_05727.relativeChainComplexMap`,
  `Papers.arxiv_2203_05727.relativeHomologyMap`: functorial chain and homology maps induced by
  inclusions of closed pairs $(P', E') \subseteq (P, E)$.
- `Papers.arxiv_2203_05727.relativeChainComplexExcisionIso`,
  `Papers.arxiv_2203_05727.isIso_relativeHomologyMap_excision`: simplicial excision isomorphism
  $H_k(A, A \cap B; \mathbb{F}) \xrightarrow{\cong} H_k(A \cup B, B; \mathbb{F})$ for closed sets.
- `Papers.arxiv_2203_05727.isIso_relativeHomologyMap_of_right_acyclic`,
  `Papers.arxiv_2203_05727.isIso_relativeHomologyMap_of_left_acyclic`: isomorphism criteria on
  $H_k(P', E) \to H_k(P, E)$ when $H_*(P, P') = 0$ and on $H_k(P, E') \to H_k(P, E)$ when
  $H_*(E, E') = 0$.
- `Papers.arxiv_2203_05727.finiteDimensional_relativeHomology`: finite-dimensionality of relative
  simplicial homology over a field on a finite simplicial complex.

## Source correspondence

- `2prelim.tex` (Section 2): simplicial closure, mouth, closed
  subsets, and relative simplicial homology over a field.
- `4continuation.tex` (Section 4.1) and
  `5general.tex` (Section 5.2): relative homology of index pairs,
  functoriality under pair inclusions, and simplicial excision.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp

universe u v

namespace Papers.arxiv_2203_05727

/-! ### 1. Simplicial closure, mouth, and closed subsets -/

section ClosedSets

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

/-- The simplicial closure $\mathrm{cl}_K(A)$ of a set of simplices $A \subseteq K$, consisting of
all nonempty faces $\tau \in K$ contained in some $\sigma \in A$. -/
def closure (A : Set (Finset ι)) : Set (Finset ι) :=
  {τ : Finset ι | τ ∈ K.faces ∧ ∃ σ ∈ A, τ ⊆ σ}

/-- Definitional unfolding of `closure`. -/
lemma closure_def (A : Set (Finset ι)) :
    closure K A = {τ : Finset ι | τ ∈ K.faces ∧ ∃ σ ∈ A, τ ⊆ σ} := rfl

/-- Membership characterization for `closure`. -/
@[simp, grind =]
lemma mem_closure_iff {A : Set (Finset ι)} {τ : Finset ι} :
    τ ∈ closure K A ↔ τ ∈ K.faces ∧ ∃ σ ∈ A, τ ⊆ σ := Iff.rfl

/-- Every simplex of $A \subseteq K$ belongs to $\mathrm{cl}_K(A)$. -/
lemma subset_closure {A : Set (Finset ι)} (hA : A ⊆ K.faces) : A ⊆ closure K A :=
  fun σ hσ ↦ ⟨hA hσ, σ, hσ, Finset.Subset.refl σ⟩

/-- Simplicial closure is monotone. -/
lemma closure_mono {A B : Set (Finset ι)} (hAB : A ⊆ B) : closure K A ⊆ closure K B :=
  fun _ ⟨hτ, σ, hσ, hτσ⟩ ↦ ⟨hτ, σ, hAB hσ, hτσ⟩

/-- Simplicial closure of the empty set is empty. -/
@[simp]
lemma closure_empty : closure K ∅ = ∅ := by
  ext τ; simp

/-- Simplicial closure distributes over binary unions. -/
lemma closure_union (A B : Set (Finset ι)) :
    closure K (A ∪ B) = closure K A ∪ closure K B := by
  ext τ
  simp only [mem_closure_iff, Set.mem_union]
  constructor
  · rintro ⟨hτ, σ, hσ | hσ, hτσ⟩
    · exact Or.inl ⟨hτ, σ, hσ, hτσ⟩
    · exact Or.inr ⟨hτ, σ, hσ, hτσ⟩
  · rintro (⟨hτ, σ, hσ, hτσ⟩ | ⟨hτ, σ, hσ, hτσ⟩)
    · exact ⟨hτ, σ, Or.inl hσ, hτσ⟩
    · exact ⟨hτ, σ, Or.inr hσ, hτσ⟩

/-- Simplicial closure is idempotent. -/
@[simp]
lemma closure_closure (A : Set (Finset ι)) : closure K (closure K A) = closure K A := by
  apply Set.Subset.antisymm
  · rintro τ ⟨hτ, ρ, ⟨_, σ, hσ, hρσ⟩, hτρ⟩
    exact ⟨hτ, σ, hσ, hτρ.trans hρσ⟩
  · exact subset_closure K (fun _ h ↦ h.1)

/-- The mouth $\mathrm{mo}_K(A) = \mathrm{cl}_K(A) \setminus A$ of a set of simplices $A$. -/
def mouth (A : Set (Finset ι)) : Set (Finset ι) :=
  closure K A \ A

/-- Definitional unfolding of `mouth`. -/
lemma mouth_def (A : Set (Finset ι)) : mouth K A = closure K A \ A := rfl

/-- Membership characterization for `mouth`. -/
@[simp, grind =]
lemma mem_mouth_iff {A : Set (Finset ι)} {τ : Finset ι} :
    τ ∈ mouth K A ↔ τ ∈ closure K A ∧ τ ∉ A := Iff.rfl

/-- The mouth of $A$ is disjoint from $A$. -/
lemma mouth_disjoint {A : Set (Finset ι)} : Disjoint (mouth K A) A :=
  Set.disjoint_sdiff_left

/-- The mouth of $A$ is contained in $\mathrm{cl}_K(A)$. -/
lemma mouth_subset_closure (A : Set (Finset ι)) : mouth K A ⊆ closure K A :=
  Set.sdiff_subset

/-- Removing $\mathrm{mo}_K(A)$ from $\mathrm{cl}_K(A)$ recovers $A$ when $A \subseteq K$. -/
lemma closure_sdiff_mouth {A : Set (Finset ι)} (hA : A ⊆ K.faces) :
    closure K A \ mouth K A = A := by
  ext σ
  simp only [Set.mem_sdiff, mem_mouth_iff, not_and, Classical.not_not]
  exact ⟨fun ⟨h1, h2⟩ ↦ h2 h1, fun h ↦ ⟨subset_closure K hA h, fun _ ↦ h⟩⟩

/-- A set of simplices $A \subseteq K$ is closed in $K$ if $\mathrm{cl}_K(A) = A$. -/
def IsClosedSet (A : Set (Finset ι)) : Prop :=
  closure K A = A

/-- Definitional unfolding of `IsClosedSet`. -/
lemma isClosedSet_def {A : Set (Finset ι)} : IsClosedSet K A ↔ closure K A = A := Iff.rfl

/-- A set $A$ is closed in $K$ if and only if $A \subseteq K$ and $A$ contains every face in $K$
of every simplex in $A$. -/
lemma isClosedSet_iff {A : Set (Finset ι)} :
    IsClosedSet K A ↔ A ⊆ K.faces ∧ ∀ ⦃σ : Finset ι⦄, σ ∈ A → ∀ ⦃τ : Finset ι⦄,
      τ ∈ K.faces → τ ⊆ σ → τ ∈ A := by
  constructor
  · intro hA
    refine ⟨?_, fun σ hσ τ hτ hτσ ↦ ?_⟩
    · rw [← hA]; exact fun _ h ↦ h.1
    · rw [← hA]; exact ⟨hτ, σ, hσ, hτσ⟩
  · rintro ⟨hsub, hdown⟩
    apply Set.Subset.antisymm
    · rintro τ ⟨hτ, σ, hσ, hτσ⟩
      exact hdown hσ hτ hτσ
    · exact subset_closure K hsub

variable {K}

/-- Every closed set in $K$ is a subset of $K.\mathrm{faces}$. -/
lemma IsClosedSet.subset_faces {A : Set (Finset ι)} (hA : IsClosedSet K A) : A ⊆ K.faces :=
  (isClosedSet_iff K).mp hA |>.1

/-- A closed set contains every face in $K$ of any of its simplices. -/
lemma IsClosedSet.mem_of_subset {A : Set (Finset ι)} (hA : IsClosedSet K A)
    {σ τ : Finset ι} (hσ : σ ∈ A) (hτ : τ ∈ K.faces) (hτσ : τ ⊆ σ) : τ ∈ A :=
  (isClosedSet_iff K).mp hA |>.2 hσ hτ hτσ

variable (K)

/-- The empty set is closed. -/
lemma isClosedSet_empty : IsClosedSet K ∅ := closure_empty K

/-- The full face set $K.\mathrm{faces}$ is closed. -/
lemma isClosedSet_faces : IsClosedSet K K.faces := by
  rw [isClosedSet_iff]
  exact ⟨Set.Subset.refl _, fun _ _ _ hτ _ ↦ hτ⟩

/-- The simplicial closure of any set is closed. -/
lemma isClosedSet_closure (A : Set (Finset ι)) : IsClosedSet K (closure K A) :=
  closure_closure K A

variable {K}

/-- The intersection of two closed sets is closed. -/
lemma IsClosedSet.inter {A B : Set (Finset ι)} (hA : IsClosedSet K A) (hB : IsClosedSet K B) :
    IsClosedSet K (A ∩ B) := by
  rw [isClosedSet_iff]
  refine ⟨Set.inter_subset_left.trans hA.subset_faces, fun σ hσ τ hτ hτσ ↦ ?_⟩
  exact ⟨hA.mem_of_subset hσ.1 hτ hτσ, hB.mem_of_subset hσ.2 hτ hτσ⟩

/-- The union of two closed sets is closed. -/
lemma IsClosedSet.union {A B : Set (Finset ι)} (hA : IsClosedSet K A) (hB : IsClosedSet K B) :
    IsClosedSet K (A ∪ B) := by
  rw [isClosedSet_def, closure_union, hA, hB]

variable (K)

/-- A set of simplices $A \subseteq K$ is face-convex if whenever $\sigma, \tau \in A$ and
$\rho \in K$ satisfies $\sigma \subseteq \rho \subseteq \tau$, we have $\rho \in A$. -/
def IsConvex (A : Set (Finset ι)) : Prop :=
  A ⊆ K.faces ∧ ∀ ⦃σ τ ρ : Finset ι⦄,
    σ ∈ A → τ ∈ A → ρ ∈ K.faces → σ ⊆ ρ → ρ ⊆ τ → ρ ∈ A

/-- Definitional unfolding of `IsConvex`. -/
lemma isConvex_def {A : Set (Finset ι)} :
    IsConvex K A ↔ A ⊆ K.faces ∧ ∀ ⦃σ τ ρ : Finset ι⦄,
      σ ∈ A → τ ∈ A → ρ ∈ K.faces → σ ⊆ ρ → ρ ⊆ τ → ρ ∈ A := Iff.rfl

variable {K}

/-- Every face-convex subset of $K$ lies inside $K.\mathrm{faces}$. -/
lemma IsConvex.subset_faces {A : Set (Finset ι)} (hA : IsConvex K A) : A ⊆ K.faces := hA.1

variable (K)

/-- The empty set is face-convex. -/
lemma isConvex_empty : IsConvex K ∅ :=
  ⟨Set.empty_subset _, fun _ _ _ h ↦ h.elim⟩

/-- The full face set $K.\mathrm{faces}$ is face-convex. -/
lemma isConvex_faces : IsConvex K K.faces :=
  ⟨Set.Subset.refl _, fun _ _ _ _ _ hρ _ _ ↦ hρ⟩

/-- Any singleton $\{\sigma\}$ with $\sigma \in K$ is face-convex. -/
lemma isConvex_singleton {σ : Finset ι} (hσ : σ ∈ K.faces) : IsConvex K {σ} := by
  refine ⟨Set.singleton_subset_iff.mpr hσ, ?_⟩
  rintro α β ρ rfl rfl _ hαρ hρβ
  exact Set.mem_singleton_iff.mpr (Finset.Subset.antisymm hρβ hαρ)

variable {K}

/-- The intersection of two face-convex sets is face-convex. -/
lemma IsConvex.inter {A B : Set (Finset ι)} (hA : IsConvex K A) (hB : IsConvex K B) :
    IsConvex K (A ∩ B) := by
  refine ⟨Set.inter_subset_left.trans hA.1, fun σ τ ρ hσ hτ hρ hσρ hρτ ↦ ?_⟩
  exact ⟨hA.2 hσ.1 hτ.1 hρ hσρ hρτ, hB.2 hσ.2 hτ.2 hρ hσρ hρτ⟩

/-- The intersection of any nonempty family of face-convex sets is face-convex. -/
lemma isConvex_sInter {ℱ : Set (Set (Finset ι))} (hne : ℱ.Nonempty)
    (hℱ : ∀ A ∈ ℱ, IsConvex K A) : IsConvex K (⋂₀ ℱ) := by
  obtain ⟨A₀, hA₀⟩ := hne
  refine ⟨fun σ hσ ↦ (hℱ A₀ hA₀).1 (hσ A₀ hA₀), fun σ τ ρ hσ hτ hρ hσρ hρτ A hA ↦ ?_⟩
  exact (hℱ A hA).2 (hσ A hA) (hτ A hA) hρ hσρ hρτ

/-- Removing a closed set $E$ from a face-convex set $A$ leaves a face-convex set
$A \setminus E$. -/
lemma IsConvex.sdiff_closed {A E : Set (Finset ι)} (hA : IsConvex K A) (hE : IsClosedSet K E) :
    IsConvex K (A \ E) := by
  refine ⟨Set.sdiff_subset.trans hA.1, fun σ τ ρ hσ hτ hρ hσρ hρτ ↦ ?_⟩
  refine ⟨hA.2 hσ.1 hτ.1 hρ hσρ hρτ, fun hρE ↦ hσ.2 ?_⟩
  exact hE.mem_of_subset hρE (hA.1 hσ.1) hσρ

/-- The mouth of any face-convex set is closed in $K$. -/
lemma IsConvex.isClosedSet_mouth {A : Set (Finset ι)} (hA : IsConvex K A) :
    IsClosedSet K (mouth K A) := by
  rw [isClosedSet_iff]
  refine ⟨fun _ h ↦ h.1.1, fun σ hσ τ hτ hτσ ↦ ?_⟩
  obtain ⟨⟨hσK, ρ, hρ, hσρ⟩, hσA⟩ := hσ
  refine ⟨⟨hτ, ρ, hρ, hτσ.trans hσρ⟩, fun hτA ↦ hσA ?_⟩
  exact hA.2 hτA hρ hσK hτσ hσρ

end ClosedSets

/-! ### 2. Relative ordered simplicial chain complex and homology -/

section RelativeChainsBase

variable {ι : Type u} (K : AbstractSimplicialComplex ι)
variable (P E : Set (Finset ι)) (𝔽 : Type v) [Field 𝔽]

/-- Complementary $n$-cells of a pair $(P, E)$: ordered $n$-simplices of $K$ belonging to $P$
and outside $E$. -/
abbrev RelativeCell (n : ℕ) :=
  {c : K.RealizationCell n // c.1.1 ∈ P ∧ c.1.1 ∉ E}

/-- Relative ordered simplicial $n$-chains $C_n(P, E; \mathbb{F})$: finitely supported
$\mathbb{F}$-linear combinations of complementary $n$-cells. -/
abbrev RelativeChain (n : ℕ) :=
  RelativeCell K P E n →₀ 𝔽

/-- Embedding of relative chains $C_n(P, E; \mathbb{F})$ into ambient ordered simplicial chains
$C_n(K; \mathbb{F})$. -/
def embedRelativeChain (n : ℕ) :
    RelativeChain K P E 𝔽 n →ₗ[𝔽] TauCeti.OrderedSimplicialChain K 𝔽 n :=
  Finsupp.lmapDomain 𝔽 𝔽 Subtype.val

/-- Single-cell projection from ordered $n$-cells of $K$ into $C_n(P, E; \mathbb{F})$. -/
def projectCell (n : ℕ) (c : K.RealizationCell n) : RelativeChain K P E 𝔽 n :=
  @dite _ (c.1.1 ∈ P ∧ c.1.1 ∉ E) (Classical.propDecidable _)
    (fun h ↦ Finsupp.single ⟨c, h⟩ 1) (fun _ ↦ 0)

/-- Projection of ambient ordered simplicial chains $C_n(K; \mathbb{F})$ onto relative chains
$C_n(P, E; \mathbb{F})$ by discarding cells outside $P \setminus E$. -/
def projectRelativeChain (n : ℕ) :
    TauCeti.OrderedSimplicialChain K 𝔽 n →ₗ[𝔽] RelativeChain K P E 𝔽 n :=
  Finsupp.linearCombination 𝔽 (projectCell K P E 𝔽 n)

@[simp]
lemma embedRelativeChain_single {n : ℕ} (c : RelativeCell K P E n) (a : 𝔽) :
    embedRelativeChain K P E 𝔽 n (Finsupp.single c a) = Finsupp.single c.1 a :=
  Finsupp.mapDomain_single

@[simp]
lemma projectRelativeChain_single_of_mem {n : ℕ} {c : K.RealizationCell n}
    (hc : c.1.1 ∈ P ∧ c.1.1 ∉ E) (a : 𝔽) :
    projectRelativeChain K P E 𝔽 n (Finsupp.single c a) = Finsupp.single ⟨c, hc⟩ a := by
  simp [projectRelativeChain, projectCell, hc]

@[simp]
lemma projectRelativeChain_single_of_not_mem {n : ℕ} {c : K.RealizationCell n}
    (hc : ¬(c.1.1 ∈ P ∧ c.1.1 ∉ E)) (a : 𝔽) :
    projectRelativeChain K P E 𝔽 n (Finsupp.single c a) = 0 := by
  simp [projectRelativeChain, projectCell, hc]

@[simp]
lemma projectRelativeChain_comp_embedRelativeChain (n : ℕ)
    (x : RelativeChain K P E 𝔽 n) :
    projectRelativeChain K P E 𝔽 n (embedRelativeChain K P E 𝔽 n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single c a => simp [c.2]

end RelativeChainsBase

section RelativeChainComplex

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
variable (P E : Set (Finset ι)) (𝔽 : Type v) [Field 𝔽]

private lemma face_mem_of_isClosedSet {A : Set (Finset ι)} (hA : IsClosedSet K A)
    {n : ℕ} {c : K.RealizationCell (n + 1)} (hc : c.1.1 ∈ A) (j : Fin (n + 2)) :
    (c.face j).1.1 ∈ A := by
  refine hA.mem_of_subset hc (c.face j).1.2 ?_
  rw [AbstractSimplicialComplex.RealizationCell.face_val]
  exact Finset.erase_subset _ _

private lemma embed_project_boundary_eq (hP : IsClosedSet K P) (_hE : IsClosedSet K E)
    {n : ℕ} (c : RelativeCell K P E (n + 1)) :
    embedRelativeChain K P E 𝔽 n
      (projectRelativeChain K P E 𝔽 n
        (TauCeti.OrderedSimplicialChain.boundary 𝔽 n (embedRelativeChain K P E 𝔽 (n + 1)
          (Finsupp.single c 1)))) -
    TauCeti.OrderedSimplicialChain.boundary 𝔽 n
      (embedRelativeChain K P E 𝔽 (n + 1) (Finsupp.single c 1)) =
    -∑ j : Fin (n + 2),
      @ite _ ((c.1.face j).1.1 ∈ E) (Classical.propDecidable _)
        ((-1 : 𝔽) ^ (j : ℕ) • Finsupp.single (c.1.face j) 1) 0 := by
  classical
  rw [embedRelativeChain_single, TauCeti.OrderedSimplicialChain.boundary_single,
    map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjP : (c.1.face j).1.1 ∈ P := face_mem_of_isClosedSet K hP c.2.1 j
  by_cases hjE : (c.1.face j).1.1 ∈ E
  · have hnot : ¬((c.1.face j).1.1 ∈ P ∧ (c.1.face j).1.1 ∉ E) := fun h ↦ h.2 hjE
    simp only [map_smul, projectRelativeChain_single_of_not_mem _ _ _ _ hnot, smul_zero,
      map_zero, zero_sub, hjE, ↓reduceIte]
  · have hmem : (c.1.face j).1.1 ∈ P ∧ (c.1.face j).1.1 ∉ E := ⟨hjP, hjE⟩
    simp only [map_smul, projectRelativeChain_single_of_mem _ _ _ _ hmem,
      embedRelativeChain_single, sub_self, hjE, ↓reduceIte, neg_zero]

private lemma projectRelativeChain_boundary_eq_zero_of_mem_E (hE : IsClosedSet K E)
    {n : ℕ} {d : K.RealizationCell (n + 1)} (hd : d.1.1 ∈ E) (a : 𝔽) :
    projectRelativeChain K P E 𝔽 n
      (TauCeti.OrderedSimplicialChain.boundary 𝔽 n (Finsupp.single d a)) = 0 := by
  rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hjE : (d.face j).1.1 ∈ E := face_mem_of_isClosedSet K hE hd j
  rw [map_smul, projectRelativeChain_single_of_not_mem _ _ _ _ (fun h ↦ h.2 hjE), smul_zero]

/-- The relative ordered simplicial boundary differential
$\partial_n : C_{n+1}(P, E; \mathbb{F}) \to_{\mathbb{F}} C_n(P, E; \mathbb{F})$. -/
def relativeBoundary (n : ℕ) : RelativeChain K P E 𝔽 (n + 1) →ₗ[𝔽] RelativeChain K P E 𝔽 n :=
  projectRelativeChain K P E 𝔽 n ∘ₗ
    TauCeti.OrderedSimplicialChain.boundary 𝔽 n ∘ₗ
    embedRelativeChain K P E 𝔽 (n + 1)

/-- The relative boundary differential squares to zero on closed pairs $(P, E)$. -/
theorem relativeBoundary_comp_relativeBoundary
    (hP : IsClosedSet K P) (hE : IsClosedSet K E) (n : ℕ) :
    relativeBoundary K P E 𝔽 n ∘ₗ relativeBoundary K P E 𝔽 (n + 1) = 0 := by
  classical
  refine Finsupp.lhom_ext fun c a ↦ ?_
  rw [LinearMap.zero_apply, LinearMap.comp_apply, ← mul_one a, ← smul_eq_mul,
    ← Finsupp.smul_single, map_smul, map_smul, smul_eq_zero]
  right
  have hdiff := embed_project_boundary_eq K P E 𝔽 hP hE c
  rw [sub_eq_iff_eq_add] at hdiff
  have hsub : embedRelativeChain K P E 𝔽 (n + 1) (relativeBoundary K P E 𝔽 (n + 1)
      (Finsupp.single c 1)) =
      TauCeti.OrderedSimplicialChain.boundary 𝔽 (n + 1)
        (embedRelativeChain K P E 𝔽 (n + 2) (Finsupp.single c 1)) -
      ∑ j : Fin (n + 3),
        if (c.1.face j).1.1 ∈ E then (-1 : 𝔽) ^ (j : ℕ) • Finsupp.single (c.1.face j) 1 else 0 := by
    rw [relativeBoundary, LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply,
      Function.comp_apply, sub_eq_add_neg,
      add_comm (TauCeti.OrderedSimplicialChain.boundary 𝔽 (n + 1) _)]
    exact hdiff
  rw [relativeBoundary, LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply,
    Function.comp_apply, hsub, map_sub, map_sub]
  have hbb : TauCeti.OrderedSimplicialChain.boundary 𝔽 n
      (TauCeti.OrderedSimplicialChain.boundary 𝔽 (n + 1)
        (embedRelativeChain K P E 𝔽 (n + 2) (Finsupp.single c 1))) = 0 := by
    have h := LinearMap.congr_fun
      (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) 𝔽 n)
      (embedRelativeChain K P E 𝔽 (n + 2) (Finsupp.single c 1))
    simpa using h
  rw [hbb, map_zero, zero_sub, neg_eq_zero, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hjE
  · rw [map_smul, map_smul, projectRelativeChain_boundary_eq_zero_of_mem_E K P E 𝔽 hE hjE,
      smul_zero]
  · simp

/-- The relative ordered simplicial chain complex $C_*(P, E; \mathbb{F})$ in
`ChainComplex (ModuleCat.{max u v} 𝔽) ℕ` for a closed pair $(P, E)$. -/
def relativeChainComplex (hP : IsClosedSet K P) (hE : IsClosedSet K E) :
    ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of 𝔽 (RelativeChain K P E 𝔽 n))
    (fun n ↦ ModuleCat.ofHom (relativeBoundary K P E 𝔽 n))
    (fun n ↦ ModuleCat.hom_ext (relativeBoundary_comp_relativeBoundary K P E 𝔽 hP hE n))

@[simp]
lemma relativeChainComplex_X (hP : IsClosedSet K P) (hE : IsClosedSet K E) (n : ℕ) :
    (relativeChainComplex K P E 𝔽 hP hE).X n = ModuleCat.of 𝔽 (RelativeChain K P E 𝔽 n) := rfl

@[simp]
lemma relativeChainComplex_d (hP : IsClosedSet K P) (hE : IsClosedSet K E) (n : ℕ) :
    (relativeChainComplex K P E 𝔽 hP hE).d (n + 1) n =
      ModuleCat.ofHom (relativeBoundary K P E 𝔽 n) := by
  dsimp [relativeChainComplex]
  exact ChainComplex.of_d _ _ _

/-- The $k$-th relative simplicial homology vector space $H_k(P, E; \mathbb{F})$ of a closed pair
$(P, E)$. -/
abbrev RelativeHomology (hP : IsClosedSet K P) (hE : IsClosedSet K E) (k : ℕ) :
    Type (max u v) :=
  ((relativeChainComplex K P E 𝔽 hP hE).homology k : Type (max u v))

end RelativeChainComplex

/-! ### 3. Functoriality, excision, and long exact sequence isomorphisms -/

section ChainMapsBase

variable {ι : Type u} (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [Field 𝔽]

/-- Single-cell image under a pair inclusion $(P', E') \subseteq (P, E)$. -/
def mapCell {P' E' P E : Set (Finset ι)} (hPP' : P' ⊆ P) (n : ℕ)
    (c : RelativeCell K P' E' n) : RelativeChain K P E 𝔽 n :=
  @dite _ (c.1.1.1 ∈ E) (Classical.propDecidable _)
    (fun _ ↦ 0) (fun h ↦ Finsupp.single ⟨c.1, hPP' c.2.1, h⟩ 1)

/-- Degree-$n$ linear map on relative chains induced by a pair inclusion
$(P', E') \subseteq (P, E)$. -/
def relativeChainMap {P' E' P E : Set (Finset ι)} (hPP' : P' ⊆ P) (_hEE' : E' ⊆ E) (n : ℕ) :
    RelativeChain K P' E' 𝔽 n →ₗ[𝔽] RelativeChain K P E 𝔽 n :=
  Finsupp.linearCombination 𝔽 (mapCell K 𝔽 hPP' n)

@[simp]
lemma relativeChainMap_single_of_mem {P' E' P E : Set (Finset ι)}
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) {n : ℕ} (c : RelativeCell K P' E' n)
    (hc : c.1.1.1 ∈ E) (a : 𝔽) :
    relativeChainMap K 𝔽 hPP' hEE' n (Finsupp.single c a) = 0 := by
  simp only [relativeChainMap, Finsupp.linearCombination_single, mapCell, hc, ↓reduceDIte,
    smul_zero]

@[simp]
lemma relativeChainMap_single_of_not_mem {P' E' P E : Set (Finset ι)}
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) {n : ℕ} (c : RelativeCell K P' E' n)
    (hc : c.1.1.1 ∉ E) (a : 𝔽) :
    relativeChainMap K 𝔽 hPP' hEE' n (Finsupp.single c a) =
      Finsupp.single ⟨c.1, hPP' c.2.1, hc⟩ a := by
  simp only [relativeChainMap, Finsupp.linearCombination_single, mapCell, hc, ↓reduceDIte,
    smul_single, smul_eq_mul, mul_one]

lemma relativeChainMap_id {P E : Set (Finset ι)} (n : ℕ) :
    relativeChainMap K 𝔽 (Set.Subset.refl P) (Set.Subset.refl E) n = LinearMap.id := by
  refine Finsupp.lhom_ext fun c a ↦ ?_
  simp [relativeChainMap_single_of_not_mem K 𝔽 _ _ c c.2.2 a]

lemma relativeChainMap_comp {P₁ E₁ P₂ E₂ P₃ E₃ : Set (Finset ι)}
    (hP₁₂ : P₁ ⊆ P₂) (hE₁₂ : E₁ ⊆ E₂) (hP₂₃ : P₂ ⊆ P₃) (hE₂₃ : E₂ ⊆ E₃) (n : ℕ) :
    relativeChainMap K 𝔽 hP₂₃ hE₂₃ n ∘ₗ relativeChainMap K 𝔽 hP₁₂ hE₁₂ n =
      relativeChainMap K 𝔽 (hP₁₂.trans hP₂₃) (hE₁₂.trans hE₂₃) n := by
  refine Finsupp.lhom_ext fun c a ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply]
  by_cases h2 : c.1.1.1 ∈ E₂
  · simp [relativeChainMap_single_of_mem, h2, hE₂₃ h2]
  · by_cases h3 : c.1.1.1 ∈ E₃
    · simp [relativeChainMap_single_of_not_mem, relativeChainMap_single_of_mem, h2, h3]
    · simp [relativeChainMap_single_of_not_mem, h2, h3]

private lemma relativeChainMap_apply_of_not_mem {P' E' P E : Set (Finset ι)}
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) {n : ℕ} (x : RelativeChain K P' E' 𝔽 n)
    (d : RelativeCell K P E n) (hd : d.1.1.1 ∈ E) :
    relativeChainMap K 𝔽 hPP' hEE' n x d = 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single c a =>
    by_cases hc : c.1.1.1 ∈ E
    · simp [relativeChainMap_single_of_mem _ _ _ _ _ hc]
    · rw [relativeChainMap_single_of_not_mem _ _ _ _ _ hc, Finsupp.single_apply,
        ite_eq_right_iff]
      intro hcd
      have hval : c.1.1.1 = d.1.1.1 := congrArg (fun z : RelativeCell K P E n ↦ z.1.1.1) hcd
      exact (hc (hval ▸ hd)).elim

private lemma relativeChainMap_apply_of_not_mem_left {P' E' P E : Set (Finset ι)}
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) {n : ℕ} (y : RelativeChain K P' E' 𝔽 n)
    (d : RelativeCell K P E n) (hd : d.1.1.1 ∉ P') :
    relativeChainMap K 𝔽 hPP' hEE' n y d = 0 := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single b a =>
    by_cases hb : b.1.1.1 ∈ E
    · simp [relativeChainMap_single_of_mem _ _ _ _ _ hb]
    · rw [relativeChainMap_single_of_not_mem _ _ _ _ _ hb, Finsupp.single_apply,
        ite_eq_right_iff]
      intro hbd
      have hval : b.1.1.1 = d.1.1.1 := congrArg (fun z : RelativeCell K P E n ↦ z.1.1.1) hbd
      exact (hd (hval ▸ b.2.1)).elim

private lemma relativeChainMap_apply_of_mem {P' E' P E : Set (Finset ι)}
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) {n : ℕ} (x : RelativeChain K P' E' 𝔽 n)
    (c : RelativeCell K P' E' n) (hc : c.1.1.1 ∉ E) :
    relativeChainMap K 𝔽 hPP' hEE' n x ⟨c.1, hPP' c.2.1, hc⟩ = x c := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single b a =>
    by_cases hb : b.1.1.1 ∈ E
    · rw [relativeChainMap_single_of_mem _ _ _ _ _ hb, Finsupp.zero_apply, Finsupp.single_apply,
        ite_eq_right (fun hbc : b = c ↦ (hc (hbc ▸ hb)).elim)]
    · rw [relativeChainMap_single_of_not_mem _ _ _ _ _ hb, Finsupp.single_apply,
        Finsupp.single_apply]
      have heq : (⟨b.1, hPP' b.2.1, hb⟩ : RelativeCell K P E n) = ⟨c.1, hPP' c.2.1, hc⟩ ↔
          b = c :=
        ⟨fun h ↦ Subtype.ext (congrArg (fun z : RelativeCell K P E n ↦ z.1) h),
         fun h ↦ by subst h; rfl⟩
      simp [heq]

end ChainMapsBase

section FunctorialityAndExcision

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [Field 𝔽]

/-- Naturality of `relativeChainMap` with respect to the relative boundary differential. -/
theorem relativeChainMap_comm_boundary {P' E' P E : Set (Finset ι)}
    (hP' : IsClosedSet K P') (_hE' : IsClosedSet K E')
    (_hP : IsClosedSet K P) (hE : IsClosedSet K E)
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) (n : ℕ) :
    relativeBoundary K P E 𝔽 n ∘ₗ relativeChainMap K 𝔽 hPP' hEE' (n + 1) =
      relativeChainMap K 𝔽 hPP' hEE' n ∘ₗ relativeBoundary K P' E' 𝔽 n := by
  refine Finsupp.lhom_ext fun c a ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, relativeBoundary]
  by_cases hcE : c.1.1.1 ∈ E
  · rw [relativeChainMap_single_of_mem _ _ _ _ _ hcE, map_zero, map_zero,
      embedRelativeChain_single, TauCeti.OrderedSimplicialChain.boundary_single,
      map_sum, map_sum]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    have hjE : (c.1.face j).1.1 ∈ E := face_mem_of_isClosedSet K hE hcE j
    by_cases hjE' : (c.1.face j).1.1 ∈ E'
    · rw [map_smul, projectRelativeChain_single_of_not_mem _ _ _ _ (fun h ↦ h.2 hjE'),
        smul_zero, map_zero]
    · have hjP' : (c.1.face j).1.1 ∈ P' := face_mem_of_isClosedSet K hP' c.2.1 j
      rw [map_smul, projectRelativeChain_single_of_mem _ _ _ _ ⟨hjP', hjE'⟩, map_smul,
        relativeChainMap_single_of_mem _ _ _ _ _ hjE, smul_zero]
  · rw [relativeChainMap_single_of_not_mem _ _ _ _ _ hcE, embedRelativeChain_single,
      embedRelativeChain_single, TauCeti.OrderedSimplicialChain.boundary_single,
      map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjP' : (c.1.face j).1.1 ∈ P' := face_mem_of_isClosedSet K hP' c.2.1 j
    have hjP : (c.1.face j).1.1 ∈ P := hPP' hjP'
    by_cases hjE' : (c.1.face j).1.1 ∈ E'
    · have hjE : (c.1.face j).1.1 ∈ E := hEE' hjE'
      rw [map_smul, projectRelativeChain_single_of_not_mem _ _ _ _ (fun h ↦ h.2 hjE),
        smul_zero, map_smul, projectRelativeChain_single_of_not_mem _ _ _ _ (fun h ↦ h.2 hjE'),
        smul_zero, map_zero]
    · by_cases hjE : (c.1.face j).1.1 ∈ E
      · rw [map_smul, projectRelativeChain_single_of_not_mem _ _ _ _ (fun h ↦ h.2 hjE),
          smul_zero, map_smul, projectRelativeChain_single_of_mem _ _ _ _ ⟨hjP', hjE'⟩,
          map_smul, relativeChainMap_single_of_mem _ _ _ _ _ hjE, smul_zero]
      · rw [map_smul, projectRelativeChain_single_of_mem _ _ _ _ ⟨hjP, hjE⟩,
          map_smul, projectRelativeChain_single_of_mem _ _ _ _ ⟨hjP', hjE'⟩,
          map_smul, relativeChainMap_single_of_not_mem _ _ _ _ _ hjE]

/-- Chain map $C_*(P', E'; \mathbb{F}) \longrightarrow C_*(P, E; \mathbb{F})$ induced by a closed
pair inclusion $(P', E') \subseteq (P, E)$. -/
def relativeChainComplexMap {P' E' P E : Set (Finset ι)}
    (hP' : IsClosedSet K P') (hE' : IsClosedSet K E')
    (hP : IsClosedSet K P) (hE : IsClosedSet K E)
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) :
    relativeChainComplex K P' E' 𝔽 hP' hE' ⟶ relativeChainComplex K P E 𝔽 hP hE :=
  ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (relativeChainMap K 𝔽 hPP' hEE' n))
    (fun n ↦ by
      rw [relativeChainComplex_d, relativeChainComplex_d]
      exact ModuleCat.hom_ext
        (relativeChainMap_comm_boundary K 𝔽 hP' hE' hP hE hPP' hEE' n))

lemma relativeChainComplexMap_id {P E : Set (Finset ι)}
    (hP : IsClosedSet K P) (hE : IsClosedSet K E) :
    relativeChainComplexMap K 𝔽 hP hE hP hE (Set.Subset.refl P) (Set.Subset.refl E) = 𝟙 _ := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  simp only [HomologicalComplex.id_f]
  dsimp [relativeChainComplex, relativeChainComplexMap, ChainComplex.ofHom]
  exact ModuleCat.hom_ext (relativeChainMap_id (P := P) (E := E) K 𝔽 n)

lemma relativeChainComplexMap_comp {P₁ E₁ P₂ E₂ P₃ E₃ : Set (Finset ι)}
    (hP₁ : IsClosedSet K P₁) (hE₁ : IsClosedSet K E₁)
    (hP₂ : IsClosedSet K P₂) (hE₂ : IsClosedSet K E₂)
    (hP₃ : IsClosedSet K P₃) (hE₃ : IsClosedSet K E₃)
    (hP₁₂ : P₁ ⊆ P₂) (hE₁₂ : E₁ ⊆ E₂) (hP₂₃ : P₂ ⊆ P₃) (hE₂₃ : E₂ ⊆ E₃) :
    relativeChainComplexMap K 𝔽 hP₁ hE₁ hP₂ hE₂ hP₁₂ hE₁₂ ≫
      relativeChainComplexMap K 𝔽 hP₂ hE₂ hP₃ hE₃ hP₂₃ hE₂₃ =
    relativeChainComplexMap K 𝔽 hP₁ hE₁ hP₃ hE₃ (hP₁₂.trans hP₂₃) (hE₁₂.trans hE₂₃) := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  simp only [HomologicalComplex.comp_f]
  dsimp [relativeChainComplex, relativeChainComplexMap, ChainComplex.ofHom]
  exact ModuleCat.hom_ext
    (relativeChainMap_comp (P₁ := P₁) (E₁ := E₁) (P₂ := P₂) (E₂ := E₂)
      (P₃ := P₃) (E₃ := E₃) K 𝔽 hP₁₂ hE₁₂ hP₂₃ hE₂₃ n)

/-- Induced $\mathbb{F}$-linear map on relative homology
$H_k(P', E'; \mathbb{F}) \to_{\mathbb{F}} H_k(P, E; \mathbb{F})$ for $(P', E') \subseteq (P, E)$. -/
def relativeHomologyMap {P' E' P E : Set (Finset ι)}
    (hP' : IsClosedSet K P') (hE' : IsClosedSet K E')
    (hP : IsClosedSet K P) (hE : IsClosedSet K E)
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) (k : ℕ) :
    RelativeHomology K P' E' 𝔽 hP' hE' k →ₗ[𝔽] RelativeHomology K P E 𝔽 hP hE k :=
  (HomologicalComplex.homologyMap
    (relativeChainComplexMap K 𝔽 hP' hE' hP hE hPP' hEE') k).hom

lemma relativeHomologyMap_id {P E : Set (Finset ι)}
    (hP : IsClosedSet K P) (hE : IsClosedSet K E) (k : ℕ) :
    relativeHomologyMap K 𝔽 hP hE hP hE (Set.Subset.refl P) (Set.Subset.refl E) k =
      LinearMap.id := by
  ext x
  simp [relativeHomologyMap, relativeChainComplexMap_id]

lemma relativeHomologyMap_comp {P₁ E₁ P₂ E₂ P₃ E₃ : Set (Finset ι)}
    (hP₁ : IsClosedSet K P₁) (hE₁ : IsClosedSet K E₁)
    (hP₂ : IsClosedSet K P₂) (hE₂ : IsClosedSet K E₂)
    (hP₃ : IsClosedSet K P₃) (hE₃ : IsClosedSet K E₃)
    (hP₁₂ : P₁ ⊆ P₂) (hE₁₂ : E₁ ⊆ E₂) (hP₂₃ : P₂ ⊆ P₃) (hE₂₃ : E₂ ⊆ E₃) (k : ℕ) :
    relativeHomologyMap K 𝔽 hP₂ hE₂ hP₃ hE₃ hP₂₃ hE₂₃ k ∘ₗ
      relativeHomologyMap K 𝔽 hP₁ hE₁ hP₂ hE₂ hP₁₂ hE₁₂ k =
    relativeHomologyMap K 𝔽 hP₁ hE₁ hP₃ hE₃ (hP₁₂.trans hP₂₃) (hE₁₂.trans hE₂₃) k := by
  ext x
  have h := HomologicalComplex.homologyMap_comp
    (relativeChainComplexMap K 𝔽 hP₁ hE₁ hP₂ hE₂ hP₁₂ hE₁₂)
    (relativeChainComplexMap K 𝔽 hP₂ hE₂ hP₃ hE₃ hP₂₃ hE₂₃) k
  rw [relativeChainComplexMap_comp] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h.symm) x

/-- Inverse single-cell map for simplicial excision $(A \cup B, B) \to (A, A \cap B)$. -/
def excisionInvCell {A B : Set (Finset ι)} (n : ℕ)
    (c : RelativeCell K (A ∪ B) B n) : RelativeChain K A (A ∩ B) 𝔽 n :=
  Finsupp.single ⟨c.1, Or.resolve_right c.2.1 c.2.2, fun h ↦ c.2.2 h.2⟩ 1

lemma excisionInvCell_comm_boundary {A B : Set (Finset ι)}
    (hA : IsClosedSet K A) (n : ℕ) :
    relativeBoundary K A (A ∩ B) 𝔽 n ∘ₗ
        Finsupp.linearCombination 𝔽 (excisionInvCell K 𝔽 (n + 1)) =
      Finsupp.linearCombination 𝔽 (excisionInvCell K 𝔽 n) ∘ₗ
        relativeBoundary K (A ∪ B) B 𝔽 n := by
  refine Finsupp.lhom_ext fun c a ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.linearCombination_single]
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
    smul_eq_mul, mul_one]
  simp only [excisionInvCell, relativeBoundary, LinearMap.coe_comp, Function.comp_apply,
    embedRelativeChain_single, TauCeti.OrderedSimplicialChain.boundary_single]
  rw [map_smul, map_sum, map_sum, map_sum]
  refine congrArg (a • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hjA : (c.1.face j).1.1 ∈ A :=
    face_mem_of_isClosedSet K hA (Or.resolve_right c.2.1 c.2.2) j
  by_cases hjB : (c.1.face j).1.1 ∈ B
  · rw [map_smul, map_smul,
      projectRelativeChain_single_of_not_mem K (A ∪ B) B 𝔽 (c := c.1.face j) (fun h ↦ h.2 hjB) 1,
      projectRelativeChain_single_of_not_mem K A (A ∩ B) 𝔽 (c := c.1.face j)
        (fun h ↦ h.2 ⟨hjA, hjB⟩) 1,
      smul_zero, smul_zero, map_zero]
  · rw [map_smul, map_smul,
      projectRelativeChain_single_of_mem K (A ∪ B) B 𝔽 (c := c.1.face j) ⟨Or.inl hjA, hjB⟩ 1,
      projectRelativeChain_single_of_mem K A (A ∩ B) 𝔽 (c := c.1.face j)
        ⟨hjA, fun h ↦ hjB h.2⟩ 1,
      map_smul, Finsupp.linearCombination_single]
    rw [one_smul]
    rfl

/-- Inverse chain map $C_*(A \cup B, B; \mathbb{F}) \longrightarrow C_*(A, A \cap B; \mathbb{F})$
for simplicial excision. -/
def excisionInvChainMap {A B : Set (Finset ι)}
    (hA : IsClosedSet K A) (hB : IsClosedSet K B) :
    relativeChainComplex K (A ∪ B) B 𝔽 (hA.union hB) hB ⟶
      relativeChainComplex K A (A ∩ B) 𝔽 hA (hA.inter hB) :=
  ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (Finsupp.linearCombination 𝔽 (excisionInvCell K 𝔽 n)))
    (fun n ↦ by
      rw [relativeChainComplex_d, relativeChainComplex_d]
      exact ModuleCat.hom_ext (excisionInvCell_comm_boundary K 𝔽 hA n))

/-- **Simplicial excision (chain level)**: for closed sets $A, B \subseteq K$, the inclusion
$(A, A \cap B) \hookrightarrow (A \cup B, B)$ is a chain isomorphism
$C_*(A, A \cap B; \mathbb{F}) \cong C_*(A \cup B, B; \mathbb{F})$. -/
def relativeChainComplexExcisionIso {A B : Set (Finset ι)}
    (hA : IsClosedSet K A) (hB : IsClosedSet K B) :
    relativeChainComplex K A (A ∩ B) 𝔽 hA (hA.inter hB) ≅
      relativeChainComplex K (A ∪ B) B 𝔽 (hA.union hB) hB where
  hom := relativeChainComplexMap K 𝔽 hA (hA.inter hB) (hA.union hB) hB
    Set.subset_union_left Set.inter_subset_right
  inv := excisionInvChainMap K 𝔽 hA hB
  hom_inv_id := by
    refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    dsimp [relativeChainComplex, relativeChainComplexMap, excisionInvChainMap, ChainComplex.ofHom]
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun c a ↦ ?_)
    change Finsupp.linearCombination 𝔽 (excisionInvCell K 𝔽 n)
        (relativeChainMap K 𝔽 Set.subset_union_left Set.inter_subset_right n
          (Finsupp.single c a)) = Finsupp.single c a
    rw [relativeChainMap_single_of_not_mem _ _ _ _ _ (fun h ↦ c.2.2 ⟨c.2.1, h⟩),
      Finsupp.linearCombination_single, excisionInvCell, smul_single, smul_eq_mul, mul_one]
  inv_hom_id := by
    refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    dsimp [relativeChainComplex, relativeChainComplexMap, excisionInvChainMap, ChainComplex.ofHom]
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun c a ↦ ?_)
    change relativeChainMap K 𝔽 Set.subset_union_left Set.inter_subset_right n
      (Finsupp.linearCombination 𝔽 (excisionInvCell K 𝔽 n)
        (Finsupp.single c a)) = Finsupp.single c a
    rw [Finsupp.linearCombination_single, excisionInvCell, smul_single, smul_eq_mul, mul_one]
    exact relativeChainMap_single_of_not_mem K 𝔽 Set.subset_union_left Set.inter_subset_right
      ⟨c.1, Or.resolve_right c.2.1 c.2.2, fun h ↦ c.2.2 h.2⟩ c.2.2 a

/-- **Simplicial excision (homology level)**: for closed sets $A, B \subseteq K$, the inclusion
$(A, A \cap B) \hookrightarrow (A \cup B, B)$ induces an $\mathbb{F}$-linear isomorphism
$H_k(A, A \cap B; \mathbb{F}) \simeq_{\mathbb{F}} H_k(A \cup B, B; \mathbb{F})$ for every
$k \ge 0$. -/
theorem isIso_relativeHomologyMap_excision {A B : Set (Finset ι)}
    (hA : IsClosedSet K A) (hB : IsClosedSet K B) (k : ℕ) :
    Function.Bijective
      (relativeHomologyMap K 𝔽 hA (hA.inter hB) (hA.union hB) hB
        Set.subset_union_left Set.inter_subset_right k) := by
  have hiso : IsIso (HomologicalComplex.homologyMap
      (relativeChainComplexExcisionIso K 𝔽 hA hB).hom k) :=
    inferInstance
  have hisoF : IsIso ((forget (ModuleCat.{max u v} 𝔽)).map (HomologicalComplex.homologyMap
      (relativeChainComplexExcisionIso K 𝔽 hA hB).hom k)) :=
    (forget (ModuleCat.{max u v} 𝔽)).map_isIso _
  dsimp [relativeChainComplexExcisionIso] at hisoF
  exact (isIso_iff_bijective _).mp hisoF

/-- Short exact sequence of chain complexes
$0 \to C_*(P', E; \mathbb{F}) \to C_*(P, E; \mathbb{F}) \to C_*(P, P'; \mathbb{F}) \to 0$
for closed sets $E \subseteq P' \subseteq P$. -/
private def rightTripleShortComplex {P' P E : Set (Finset ι)}
    (hP' : IsClosedSet K P') (hP : IsClosedSet K P) (hE : IsClosedSet K E)
    (hPP' : P' ⊆ P) (hEP' : E ⊆ P') :
    ShortComplex (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  ShortComplex.mk
    (relativeChainComplexMap K 𝔽 hP' hE hP hE hPP' (Set.Subset.refl E))
    (relativeChainComplexMap K 𝔽 hP hE hP hP' (Set.Subset.refl P) hEP')
    (by
      rw [relativeChainComplexMap_comp]
      refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
      simp only [HomologicalComplex.zero_f]
      dsimp [relativeChainComplex, relativeChainComplexMap, ChainComplex.ofHom]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Finsupp.ext fun d ↦ ?_)
      change relativeChainMap K 𝔽 (hPP'.trans (Set.Subset.refl P))
        ((Set.Subset.refl E).trans hEP') n x d = 0
      exact relativeChainMap_apply_of_not_mem_left K 𝔽 _ _ x d d.2.2)

private lemma liftRight_apply {P' P E : Set (Finset ι)} (hPP' : P' ⊆ P) (n : ℕ)
    (x : RelativeChain K P E 𝔽 n) (d : RelativeCell K P' E n) :
    (Finsupp.linearCombination 𝔽 (fun c : RelativeCell K P E n ↦
      @dite _ (c.1.1.1 ∈ P') (Classical.propDecidable _)
        (fun h ↦ Finsupp.single ⟨c.1, h, c.2.2⟩ 1) (fun _ ↦ 0)) x) d =
    x ⟨d.1, hPP' d.2.1, d.2.2⟩ := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single b a =>
    by_cases hb : b.1.1.1 ∈ P'
    · simp only [Finsupp.linearCombination_single, hb, ↓reduceDIte, smul_single, smul_eq_mul,
        mul_one, Finsupp.single_apply]
      have heq : (⟨b.1, hb, b.2.2⟩ : RelativeCell K P' E n) = d ↔
          b = ⟨d.1, hPP' d.2.1, d.2.2⟩ :=
        ⟨fun h ↦ Subtype.ext (congrArg (fun z : RelativeCell K P' E n ↦ z.1) h),
         fun h ↦ by subst h; rfl⟩
      simp [heq]
    · simp only [Finsupp.linearCombination_single, hb, ↓reduceDIte, smul_zero,
        Finsupp.zero_apply, Finsupp.single_apply,
        ite_eq_right (fun hbd : b = ⟨d.1, hPP' d.2.1, d.2.2⟩ ↦ (hb (hbd ▸ d.2.1)).elim)]

private lemma rightTripleShortExact {P' P E : Set (Finset ι)}
    (hP' : IsClosedSet K P') (hP : IsClosedSet K P) (hE : IsClosedSet K E)
    (hPP' : P' ⊆ P) (hEP' : E ⊆ P') :
    (rightTripleShortComplex K 𝔽 hP' hP hE hPP' hEP').ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  refine
    { exact := ?_
      mono_f := ?_
      epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    ext x
    change (∃ y : RelativeChain K P' E 𝔽 n,
        relativeChainMap K 𝔽 hPP' (Set.Subset.refl E) n y = x) ↔
      relativeChainMap K 𝔽 (Set.Subset.refl P) hEP' n x = 0
    constructor
    · rintro ⟨y, rfl⟩
      rw [← LinearMap.comp_apply,
        relativeChainMap_comp K 𝔽 hPP' (Set.Subset.refl E) (Set.Subset.refl P) hEP' n]
      ext d
      exact relativeChainMap_apply_of_not_mem_left K 𝔽 _ _ y d d.2.2
    · intro hx
      let y : RelativeChain K P' E 𝔽 n :=
        Finsupp.linearCombination 𝔽 (fun c : RelativeCell K P E n ↦
          @dite _ (c.1.1.1 ∈ P') (Classical.propDecidable _)
            (fun h ↦ Finsupp.single ⟨c.1, h, c.2.2⟩ 1) (fun _ ↦ 0)) x
      refine ⟨y, ?_⟩
      ext d
      by_cases hd : d.1.1.1 ∈ P'
      · have h1 := relativeChainMap_apply_of_mem K 𝔽 hPP' (Set.Subset.refl E) y
          ⟨d.1, hd, d.2.2⟩ d.2.2
        exact h1.trans (liftRight_apply K 𝔽 hPP' n x ⟨d.1, hd, d.2.2⟩)
      · rw [relativeChainMap_apply_of_not_mem_left K 𝔽 hPP' (Set.Subset.refl E) y d hd]
        have hx0 := DFunLike.congr_fun hx ⟨d.1, d.2.1, hd⟩
        rw [relativeChainMap_apply_of_mem K 𝔽 (Set.Subset.refl P) hEP' x d hd,
          Finsupp.zero_apply] at hx0
        exact hx0.symm
  · rw [ModuleCat.mono_iff_injective]
    intro y₁ y₂ hy
    have hy' : relativeChainMap K 𝔽 hPP' (Set.Subset.refl E) n y₁ =
        relativeChainMap K 𝔽 hPP' (Set.Subset.refl E) n y₂ := hy
    refine Finsupp.ext fun c ↦ ?_
    have h1 := relativeChainMap_apply_of_mem K 𝔽 hPP' (Set.Subset.refl E) y₁ c c.2.2
    have h2 := relativeChainMap_apply_of_mem K 𝔽 hPP' (Set.Subset.refl E) y₂ c c.2.2
    rw [← h1, ← h2]
    exact DFunLike.congr_fun hy' ⟨c.1, hPP' c.2.1, c.2.2⟩
  · rw [ModuleCat.epi_iff_surjective]
    intro z
    refine ⟨Finsupp.linearCombination 𝔽 (fun c : RelativeCell K P P' n ↦
      Finsupp.single ⟨c.1, c.2.1, fun h ↦ c.2.2 (hEP' h)⟩ 1) z, ?_⟩
    change relativeChainMap K 𝔽 (Set.Subset.refl P) hEP' n _ = z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add u v _ _ => simp_all
    | single c a =>
      simp only [Finsupp.linearCombination_single, smul_single, smul_eq_mul, mul_one]
      exact relativeChainMap_single_of_not_mem K 𝔽 (Set.Subset.refl P) hEP'
        ⟨c.1, c.2.1, fun h ↦ c.2.2 (hEP' h)⟩ c.2.2 a

/-- Short exact sequence of chain complexes
$0 \to C_*(E, E'; \mathbb{F}) \to C_*(P, E'; \mathbb{F}) \to C_*(P, E; \mathbb{F}) \to 0$
for closed sets $E' \subseteq E \subseteq P$. -/
private def leftTripleShortComplex {P E' E : Set (Finset ι)}
    (hP : IsClosedSet K P) (hE' : IsClosedSet K E') (hE : IsClosedSet K E)
    (hEP : E ⊆ P) (hE'E : E' ⊆ E) :
    ShortComplex (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  ShortComplex.mk
    (relativeChainComplexMap K 𝔽 hE hE' hP hE' hEP (Set.Subset.refl E'))
    (relativeChainComplexMap K 𝔽 hP hE' hP hE (Set.Subset.refl P) hE'E)
    (by
      rw [relativeChainComplexMap_comp]
      refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
      simp only [HomologicalComplex.zero_f]
      dsimp [relativeChainComplex, relativeChainComplexMap, ChainComplex.ofHom]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Finsupp.ext fun d ↦ ?_)
      change relativeChainMap K 𝔽 (hEP.trans (Set.Subset.refl P))
        ((Set.Subset.refl E').trans hE'E) n x d = 0
      exact relativeChainMap_apply_of_not_mem_left K 𝔽 _ _ x d d.2.2)

private lemma leftTripleShortExact {P E' E : Set (Finset ι)}
    (hP : IsClosedSet K P) (hE' : IsClosedSet K E') (hE : IsClosedSet K E)
    (hEP : E ⊆ P) (hE'E : E' ⊆ E) :
    (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  refine
    { exact := ?_
      mono_f := ?_
      epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    ext x
    change (∃ y : RelativeChain K E E' 𝔽 n,
        relativeChainMap K 𝔽 hEP (Set.Subset.refl E') n y = x) ↔
      relativeChainMap K 𝔽 (Set.Subset.refl P) hE'E n x = 0
    constructor
    · rintro ⟨y, rfl⟩
      rw [← LinearMap.comp_apply,
        relativeChainMap_comp K 𝔽 hEP (Set.Subset.refl E') (Set.Subset.refl P) hE'E n]
      ext d
      exact relativeChainMap_apply_of_not_mem_left K 𝔽 _ _ y d d.2.2
    · intro hx
      let y : RelativeChain K E E' 𝔽 n :=
        Finsupp.linearCombination 𝔽 (fun c : RelativeCell K P E' n ↦
          @dite _ (c.1.1.1 ∈ E) (Classical.propDecidable _)
            (fun h ↦ Finsupp.single ⟨c.1, h, c.2.2⟩ 1) (fun _ ↦ 0)) x
      refine ⟨y, ?_⟩
      ext d
      by_cases hd : d.1.1.1 ∈ E
      · have h1 := relativeChainMap_apply_of_mem K 𝔽 hEP (Set.Subset.refl E') y
          ⟨d.1, hd, d.2.2⟩ d.2.2
        exact h1.trans (liftRight_apply K 𝔽 hEP n x ⟨d.1, hd, d.2.2⟩)
      · rw [relativeChainMap_apply_of_not_mem_left K 𝔽 hEP (Set.Subset.refl E') y d hd]
        have hx0 := DFunLike.congr_fun hx ⟨d.1, d.2.1, hd⟩
        rw [relativeChainMap_apply_of_mem K 𝔽 (Set.Subset.refl P) hE'E x d hd,
          Finsupp.zero_apply] at hx0
        exact hx0.symm
  · rw [ModuleCat.mono_iff_injective]
    intro y₁ y₂ hy
    have hy' : relativeChainMap K 𝔽 hEP (Set.Subset.refl E') n y₁ =
        relativeChainMap K 𝔽 hEP (Set.Subset.refl E') n y₂ := hy
    refine Finsupp.ext fun c ↦ ?_
    have h1 := relativeChainMap_apply_of_mem K 𝔽 hEP (Set.Subset.refl E') y₁ c c.2.2
    have h2 := relativeChainMap_apply_of_mem K 𝔽 hEP (Set.Subset.refl E') y₂ c c.2.2
    rw [← h1, ← h2]
    exact DFunLike.congr_fun hy' ⟨c.1, hEP c.2.1, c.2.2⟩
  · rw [ModuleCat.epi_iff_surjective]
    intro z
    refine ⟨Finsupp.linearCombination 𝔽 (fun c : RelativeCell K P E n ↦
      Finsupp.single ⟨c.1, c.2.1, fun h ↦ c.2.2 (hE'E h)⟩ 1) z, ?_⟩
    change relativeChainMap K 𝔽 (Set.Subset.refl P) hE'E n _ = z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add u v _ _ => simp_all
    | single c a =>
      simp only [Finsupp.linearCombination_single, smul_single, smul_eq_mul, mul_one]
      exact relativeChainMap_single_of_not_mem K 𝔽 (Set.Subset.refl P) hE'E
        ⟨c.1, c.2.1, fun h ↦ c.2.2 (hE'E h)⟩ c.2.2 a

private lemma isIso_of_exact_between_isZero {C : Type*} [Category* C] [Abelian C]
    {X₁ X₂ X₃ X₄ : C} {a : X₁ ⟶ X₂} {f : X₂ ⟶ X₃} {b : X₃ ⟶ X₄}
    {haf : a ≫ f = 0} {hfb : f ≫ b = 0}
    (h1 : (ShortComplex.mk a f haf).Exact) (h2 : (ShortComplex.mk f b hfb).Exact)
    (hz1 : Limits.IsZero X₁) (hz4 : Limits.IsZero X₄) : IsIso f := by
  have ha : a = 0 := hz1.eq_of_src a 0
  have hb : b = 0 := hz4.eq_of_tgt b 0
  have : Mono f := h1.mono_g ha
  have : Epi f := h2.epi_f hb
  exact isIso_of_mono_of_epi f

/-- If $E \subseteq P' \subseteq P$ are closed and $H_k(P, P'; \mathbb{F}) = 0$ for all
$k \ge 0$, then the inclusion $(P', E) \hookrightarrow (P, E)$ induces an $\mathbb{F}$-linear
isomorphism $H_k(P', E; \mathbb{F}) \xrightarrow{\cong} H_k(P, E; \mathbb{F})$ in every degree. -/
theorem isIso_relativeHomologyMap_of_right_acyclic {P' P E : Set (Finset ι)}
    (hP' : IsClosedSet K P') (hP : IsClosedSet K P) (hE : IsClosedSet K E)
    (hPP' : P' ⊆ P) (hEP' : E ⊆ P')
    (hacyc : ∀ m : ℕ, Subsingleton (RelativeHomology K P P' 𝔽 hP hP' m)) (k : ℕ) :
    Function.Bijective
      (relativeHomologyMap K 𝔽 hP' hE hP hE hPP' (Set.Subset.refl E) k) := by
  let hS := rightTripleShortExact K 𝔽 hP' hP hE hPP' hEP'
  have hz : ∀ m : ℕ,
      Limits.IsZero ((rightTripleShortComplex K 𝔽 hP' hP hE hPP' hEP').X₃.homology m) := by
    intro m
    have : Subsingleton ((rightTripleShortComplex K 𝔽 hP' hP hE hPP' hEP').X₃.homology m) :=
      hacyc m
    exact ModuleCat.isZero_of_subsingleton _
  have hiso : IsIso (HomologicalComplex.homologyMap
      (rightTripleShortComplex K 𝔽 hP' hP hE hPP' hEP').f k) :=
    isIso_of_exact_between_isZero
      (hS.homology_exact₁ (k + 1) k rfl) (hS.homology_exact₂ k) (hz (k + 1)) (hz k)
  have hisoF : IsIso ((forget (ModuleCat.{max u v} 𝔽)).map (HomologicalComplex.homologyMap
      (rightTripleShortComplex K 𝔽 hP' hP hE hPP' hEP').f k)) :=
    (forget (ModuleCat.{max u v} 𝔽)).map_isIso _
  exact (isIso_iff_bijective _).mp hisoF

/-- If $E' \subseteq E \subseteq P$ are closed and $H_k(E, E'; \mathbb{F}) = 0$ for all
$k \ge 0$, then the inclusion $(P, E') \hookrightarrow (P, E)$ induces an $\mathbb{F}$-linear
isomorphism $H_k(P, E'; \mathbb{F}) \xrightarrow{\cong} H_k(P, E; \mathbb{F})$ in every degree. -/
theorem isIso_relativeHomologyMap_of_left_acyclic {P E' E : Set (Finset ι)}
    (hP : IsClosedSet K P) (hE' : IsClosedSet K E') (hE : IsClosedSet K E)
    (hEP : E ⊆ P) (hE'E : E' ⊆ E)
    (hacyc : ∀ m : ℕ, Subsingleton (RelativeHomology K E E' 𝔽 hE hE' m)) (k : ℕ) :
    Function.Bijective
      (relativeHomologyMap K 𝔽 hP hE' hP hE (Set.Subset.refl P) hE'E k) := by
  let hS := leftTripleShortExact K 𝔽 hP hE' hE hEP hE'E
  have hz : ∀ m : ℕ,
      Limits.IsZero ((leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).X₁.homology m) := by
    intro m
    have : Subsingleton ((leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).X₁.homology m) :=
      hacyc m
    exact ModuleCat.isZero_of_subsingleton _
  cases k with
  | zero =>
    have : Epi (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g := hS.epi_g
    have : Epi (HomologicalComplex.opcyclesMap
        (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g 0) := inferInstance
    have : IsIso ((leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).X₂.homologyι 0) :=
      ShortComplex.isIso_homologyι _
        ((leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).X₂.shape 0 _ (by simp))
    have : IsIso ((leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).X₃.homologyι 0) :=
      ShortComplex.isIso_homologyι _
        ((leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).X₃.shape 0 _ (by simp))
    have hfac : HomologicalComplex.homologyMap
        (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g 0 =
      ((leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).X₂.homologyι 0 ≫
        HomologicalComplex.opcyclesMap
          (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g 0) ≫
        inv ((leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).X₃.homologyι 0) := by
      rw [IsIso.eq_comp_inv]
      simp
    have : Epi (HomologicalComplex.homologyMap
        (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g 0) := by
      rw [hfac]
      infer_instance
    have : Mono (HomologicalComplex.homologyMap
        (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g 0) :=
      (hS.homology_exact₂ 0).mono_g ((hz 0).eq_of_src _ 0)
    have hiso : IsIso (HomologicalComplex.homologyMap
        (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g 0) :=
      isIso_of_mono_of_epi _
    have hisoF : IsIso ((forget (ModuleCat.{max u v} 𝔽)).map (HomologicalComplex.homologyMap
        (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g 0)) :=
      (forget (ModuleCat.{max u v} 𝔽)).map_isIso _
    exact (isIso_iff_bijective _).mp hisoF
  | succ k =>
    have hiso : IsIso (HomologicalComplex.homologyMap
        (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g (k + 1)) :=
      isIso_of_exact_between_isZero
        (hS.homology_exact₂ (k + 1)) (hS.homology_exact₃ (k + 1) k rfl) (hz (k + 1)) (hz k)
    have hisoF : IsIso ((forget (ModuleCat.{max u v} 𝔽)).map (HomologicalComplex.homologyMap
        (leftTripleShortComplex K 𝔽 hP hE' hE hEP hE'E).g (k + 1))) :=
      (forget (ModuleCat.{max u v} 𝔽)).map_isIso _
    exact (isIso_iff_bijective _).mp hisoF

/-- When the vertex type `ι` is finite, the relative simplicial homology vector space
$H_k(P, E; \mathbb{F})$ is finite-dimensional over $\mathbb{F}$. -/
instance finiteDimensional_relativeHomology [Finite ι] {P E : Set (Finset ι)}
    (hP : IsClosedSet K P) (hE : IsClosedSet K E) (k : ℕ) :
    Module.Finite 𝔽 (RelativeHomology K P E 𝔽 hP hE k) := by
  classical
  have : Finite (Finset ι) := by
    have := Fintype.ofFinite ι
    infer_instance
  have : Finite (K.RealizationCell k) :=
    Finite.of_injective (fun c : K.RealizationCell k ↦ c.1.1)
      fun _ _ h ↦ AbstractSimplicialComplex.RealizationCell.ext h
  have : Finite (RelativeCell K P E k) := Subtype.finite
  have : Module.Finite 𝔽 (RelativeCell K P E k →₀ 𝔽) := inferInstance
  have : Module.Finite 𝔽 ((relativeChainComplex K P E 𝔽 hP hE).X k) :=
    ‹Module.Finite 𝔽 (RelativeCell K P E k →₀ 𝔽)›
  have : Module.Finite 𝔽 ((relativeChainComplex K P E 𝔽 hP hE).cycles k) :=
    Module.Finite.of_injective
      (ModuleCat.Hom.hom ((relativeChainComplex K P E 𝔽 hP hE).iCycles k))
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective
    (ModuleCat.Hom.hom ((relativeChainComplex K P E 𝔽 hP hE).homologyπ k))
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

end FunctorialityAndExcision

end Papers.arxiv_2203_05727
