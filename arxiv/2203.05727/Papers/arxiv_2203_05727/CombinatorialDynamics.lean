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

public import Papers.arxiv_2203_05727.RelativeHomology

/-!
# Combinatorial Dynamical Systems on Simplicial Complexes

This module formalizes Section 2 of Dey, Lipiński, Mrozek, and Slechta (`arXiv:2203.05727`):
face-convex subsets (`IsConvex`), multivectors and multivector fields (`MultivectorField`),
$\mathcal{V}$-compatibility (`IsVCompatible`), the induced multivalued dynamical map
$F_{\mathcal{V}}$ (`mvMap`, `mvMapSet`), paths and solutions (`IsPath`, `IsSolution`), critical
multivectors (`IsCritical`), essential solutions (`IsEssentialSolution`), the invariant part
$\mathrm{Inv}_{\mathcal{V}}(A)$ (`invPart`), isolating sets and isolated invariant sets
(`IsIsolatingSet`, `IsIsolatedInvariantSet`), and the equivalence between isolation and convexity
plus $\mathcal{V}$-compatibility (`prop:isolated_equiv_convex_vcomp`).

## Main declarations

- `Papers.arxiv_2203_05727.IsConvex`: face-poset convexity of a subset of simplices in $K$.
- `Papers.arxiv_2203_05727.MultivectorField`, `Papers.arxiv_2203_05727.multivectorOf`,
  `Papers.arxiv_2203_05727.IsVCompatible`: partition of $K$ into nonempty convex multivectors,
  the unique multivector $[\sigma]_{\mathcal{V}}$ containing $\sigma$, and $\mathcal{V}$-compatible
  sets.
- `Papers.arxiv_2203_05727.mvMap`, `Papers.arxiv_2203_05727.mvMapSet`: the multivalued map
  $F_{\mathcal{V}}(\sigma) = \mathrm{cl}(\sigma) \cup [\sigma]_{\mathcal{V}}$ and its set image.
- `Papers.arxiv_2203_05727.IsPath`, `Papers.arxiv_2203_05727.IsSolution`: finite paths on
  $\mathbb{Z}_{[0, n]}$ and bi-infinite solutions on $\mathbb{Z}$.
- `Papers.arxiv_2203_05727.IsCritical`, `Papers.arxiv_2203_05727.IsEssentialSolution`,
  `Papers.arxiv_2203_05727.IsEssentialSolution.gluePath`: critical multivectors
  ($H_*(\mathrm{cl}(V), \mathrm{mo}(V); \mathbb{F}) \neq 0$), essential solutions
  (Definition 1), and path-gluing for essential solutions.
- `Papers.arxiv_2203_05727.invPart`, `Papers.arxiv_2203_05727.IsInvariantSet`,
  `Papers.arxiv_2203_05727.IsIsolatingSet`, `Papers.arxiv_2203_05727.IsIsolatedInvariantSet`:
  invariant part $\mathrm{Inv}_{\mathcal{V}}(A)$, invariant sets, isolating sets, and isolated
  invariant sets (Definition 2).
- `Papers.arxiv_2203_05727.IsInvariantSet.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible`:
  characterization of isolated invariant sets as convex and $\mathcal{V}$-compatible invariant
  sets.

## Source correspondence

- `2prelim.tex` (Section 2): Definitions 1–2 and Proposition 2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_05727

/-! ### 1. Face-convexity and multivector fields -/

section MultivectorFields

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- A combinatorial multivector field $\mathcal{V}$ on $K$: a partition of $K.\mathrm{faces}$ into
nonempty face-convex subsets (multivectors). -/
@[ext]
structure MultivectorField where
  /-- The multivectors forming the partition of $K.\mathrm{faces}$. -/
  parts : Set (Set (Finset ι))
  /-- Every multivector is nonempty. -/
  nonempty_of_mem : ∀ ⦃V : Set (Finset ι)⦄, V ∈ parts → V.Nonempty
  /-- Every multivector is face-convex in $K$. -/
  convex_of_mem : ∀ ⦃V : Set (Finset ι)⦄, V ∈ parts → IsConvex K V
  /-- Distinct multivectors are pairwise disjoint. -/
  pairwiseDisjoint : parts.PairwiseDisjoint id
  /-- The multivectors cover $K.\mathrm{faces}$. -/
  sUnion_eq : ⋃₀ parts = K.faces

variable {K}

/-- The unique multivector $[\sigma]_{\mathcal{V}} \in \mathcal{V}$ containing $\sigma \in K$
(and $\emptyset$ when $\sigma \notin K$). -/
def multivectorOf (𝒱 : MultivectorField K) (σ : Finset ι) : Set (Finset ι) :=
  @dite _ (σ ∈ K.faces) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (Set.mem_sUnion.mp (𝒱.sUnion_eq.symm ▸ h)))
    (fun _ ↦ ∅)

/-- Definitional unfolding of `multivectorOf`. -/
lemma multivectorOf_def (𝒱 : MultivectorField K) (σ : Finset ι) :
    multivectorOf 𝒱 σ =
      @dite _ (σ ∈ K.faces) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (Set.mem_sUnion.mp (𝒱.sUnion_eq.symm ▸ h)))
        (fun _ ↦ ∅) := rfl

/-- Outside $K.\mathrm{faces}$, $[\sigma]_{\mathcal{V}} = \emptyset$. -/
@[simp]
lemma multivectorOf_of_notMem (𝒱 : MultivectorField K) {σ : Finset ι} (hσ : σ ∉ K.faces) :
    multivectorOf 𝒱 σ = ∅ := by
  simp [multivectorOf, hσ]

lemma multivectorOf_mem_parts (𝒱 : MultivectorField K) {σ : Finset ι} (hσ : σ ∈ K.faces) :
    multivectorOf 𝒱 σ ∈ 𝒱.parts := by
  simp only [multivectorOf, hσ, ↓reduceDIte]
  exact (Classical.choose_spec (Set.mem_sUnion.mp (𝒱.sUnion_eq.symm ▸ hσ))).1

lemma mem_multivectorOf (𝒱 : MultivectorField K) {σ : Finset ι} (hσ : σ ∈ K.faces) :
    σ ∈ multivectorOf 𝒱 σ := by
  simp only [multivectorOf, hσ, ↓reduceDIte]
  exact (Classical.choose_spec (Set.mem_sUnion.mp (𝒱.sUnion_eq.symm ▸ hσ))).2

lemma multivectorOf_subset_faces (𝒱 : MultivectorField K) (σ : Finset ι) :
    multivectorOf 𝒱 σ ⊆ K.faces := by
  by_cases hσ : σ ∈ K.faces
  · exact (𝒱.convex_of_mem (multivectorOf_mem_parts 𝒱 hσ)).1
  · simp [multivectorOf, hσ]

lemma isConvex_multivectorOf (𝒱 : MultivectorField K) {σ : Finset ι} (hσ : σ ∈ K.faces) :
    IsConvex K (multivectorOf 𝒱 σ) :=
  𝒱.convex_of_mem (multivectorOf_mem_parts 𝒱 hσ)

/-- If $V \in \mathcal{V}$ and $\sigma \in V$, then $[\sigma]_{\mathcal{V}} = V$. -/
lemma multivectorOf_eq_of_mem (𝒱 : MultivectorField K) {V : Set (Finset ι)}
    (hV : V ∈ 𝒱.parts) {σ : Finset ι} (hσ : σ ∈ V) :
    multivectorOf 𝒱 σ = V := by
  have hσK : σ ∈ K.faces := (𝒱.convex_of_mem hV).1 hσ
  have hmem := multivectorOf_mem_parts 𝒱 hσK
  have hσmv := mem_multivectorOf 𝒱 hσK
  by_contra hne
  exact Set.disjoint_left.mp (𝒱.pairwiseDisjoint hmem hV hne) hσmv hσ

/-- Symmetry of membership in multivectors: $\tau \in [\sigma]_{\mathcal{V}}$ implies
$\sigma \in [\tau]_{\mathcal{V}}$. -/
lemma multivectorOf_symm (𝒱 : MultivectorField K) {σ τ : Finset ι} (hσ : σ ∈ K.faces)
    (h : τ ∈ multivectorOf 𝒱 σ) : σ ∈ multivectorOf 𝒱 τ := by
  rw [multivectorOf_eq_of_mem 𝒱 (multivectorOf_mem_parts 𝒱 hσ) h]
  exact mem_multivectorOf 𝒱 hσ

/-- Equal multivectors criterion: $\tau \in [\sigma]_{\mathcal{V}} \iff
$[\tau]_{\mathcal{V}} = [\sigma]_{\mathcal{V}}$ for $\sigma \in K$. -/
lemma mem_multivectorOf_iff (𝒱 : MultivectorField K) {σ τ : Finset ι} (hσ : σ ∈ K.faces) :
    τ ∈ multivectorOf 𝒱 σ ↔ multivectorOf 𝒱 τ = multivectorOf 𝒱 σ := by
  refine ⟨fun h ↦ multivectorOf_eq_of_mem 𝒱 (multivectorOf_mem_parts 𝒱 hσ) h, fun h ↦ ?_⟩
  have hτK : τ ∈ K.faces := by
    by_contra hτ
    have hemp : multivectorOf 𝒱 τ = ∅ := by simp [multivectorOf, hτ]
    have hmem := mem_multivectorOf 𝒱 hσ
    rw [← h, hemp] at hmem
    exact hmem
  rw [← h]
  exact mem_multivectorOf 𝒱 hτK

variable (K)

/-- A set $A \subseteq K$ is $\mathcal{V}$-compatible if it is a union of multivectors in
$\mathcal{V}$, equivalently $[\sigma]_{\mathcal{V}} \subseteq A$ for every $\sigma \in A$. -/
def IsVCompatible (𝒱 : MultivectorField K) (A : Set (Finset ι)) : Prop :=
  A ⊆ K.faces ∧ ∀ ⦃σ : Finset ι⦄, σ ∈ A → multivectorOf 𝒱 σ ⊆ A

/-- Definitional unfolding of `IsVCompatible`. -/
lemma isVCompatible_def {𝒱 : MultivectorField K} {A : Set (Finset ι)} :
    IsVCompatible K 𝒱 A ↔ A ⊆ K.faces ∧ ∀ ⦃σ : Finset ι⦄, σ ∈ A → multivectorOf 𝒱 σ ⊆ A :=
  Iff.rfl

/-- A set $A$ is $\mathcal{V}$-compatible if and only if $A = \bigcup_{W \in R} W$ for some
$R \subseteq \mathcal{V}$. -/
lemma isVCompatible_iff_exists_sUnion {𝒱 : MultivectorField K} {A : Set (Finset ι)} :
    IsVCompatible K 𝒱 A ↔ ∃ R ⊆ 𝒱.parts, A = ⋃₀ R := by
  constructor
  · rintro ⟨hAK, hcomp⟩
    refine ⟨{V ∈ 𝒱.parts | ∃ σ ∈ A, V = multivectorOf 𝒱 σ}, fun V hV ↦ hV.1, ?_⟩
    apply Set.Subset.antisymm
    · intro σ hσ
      exact Set.mem_sUnion.mpr ⟨multivectorOf 𝒱 σ,
        ⟨multivectorOf_mem_parts 𝒱 (hAK hσ), σ, hσ, rfl⟩, mem_multivectorOf 𝒱 (hAK hσ)⟩
    · rintro σ ⟨V, ⟨_, τ, hτ, rfl⟩, hσV⟩
      exact hcomp hτ hσV
  · rintro ⟨R, hR, rfl⟩
    refine ⟨fun σ ⟨V, hVR, hσV⟩ ↦ (𝒱.convex_of_mem (hR hVR)).1 hσV, ?_⟩
    rintro σ ⟨V, hVR, hσV⟩ τ hτ
    rw [multivectorOf_eq_of_mem 𝒱 (hR hVR) hσV] at hτ
    exact ⟨V, hVR, hτ⟩

lemma isVCompatible_empty (𝒱 : MultivectorField K) : IsVCompatible K 𝒱 ∅ :=
  ⟨Set.empty_subset _, fun _ h ↦ h.elim⟩

lemma isVCompatible_faces (𝒱 : MultivectorField K) : IsVCompatible K 𝒱 K.faces :=
  ⟨Set.Subset.refl _, fun σ _ ↦ multivectorOf_subset_faces 𝒱 σ⟩

lemma IsVCompatible.inter {𝒱 : MultivectorField K} {A B : Set (Finset ι)}
    (hA : IsVCompatible K 𝒱 A) (hB : IsVCompatible K 𝒱 B) :
    IsVCompatible K 𝒱 (A ∩ B) :=
  ⟨Set.inter_subset_left.trans hA.1, fun _ hσ ↦
    Set.subset_inter (hA.2 hσ.1) (hB.2 hσ.2)⟩

lemma isVCompatible_sInter {𝒱 : MultivectorField K} {ℱ : Set (Set (Finset ι))}
    (hne : ℱ.Nonempty) (hℱ : ∀ A ∈ ℱ, IsVCompatible K 𝒱 A) :
    IsVCompatible K 𝒱 (⋂₀ ℱ) := by
  obtain ⟨A₀, hA₀⟩ := hne
  exact ⟨fun σ hσ ↦ (hℱ A₀ hA₀).1 (hσ A₀ hA₀),
    fun σ hσ τ hτ A hA ↦ (hℱ A hA).2 (hσ A hA) hτ⟩

lemma IsVCompatible.union {𝒱 : MultivectorField K} {A B : Set (Finset ι)}
    (hA : IsVCompatible K 𝒱 A) (hB : IsVCompatible K 𝒱 B) :
    IsVCompatible K 𝒱 (A ∪ B) := by
  refine ⟨Set.union_subset hA.1 hB.1, fun σ hσ ↦ ?_⟩
  rcases hσ with hσ | hσ
  · exact (hA.2 hσ).trans Set.subset_union_left
  · exact (hB.2 hσ).trans Set.subset_union_right

lemma IsVCompatible.sdiff {𝒱 : MultivectorField K} {A B : Set (Finset ι)}
    (hA : IsVCompatible K 𝒱 A) (hB : IsVCompatible K 𝒱 B) :
    IsVCompatible K 𝒱 (A \ B) := by
  refine ⟨Set.sdiff_subset.trans hA.1, fun σ hσ τ hτ ↦ ?_⟩
  refine ⟨hA.2 hσ.1 hτ, fun hτB ↦ hσ.2 ?_⟩
  exact hB.2 hτB (multivectorOf_symm 𝒱 (hA.1 hσ.1) hτ)

end MultivectorFields

/-! ### 2. Multivalued map, paths, solutions, critical multivectors, and essential solutions -/

section Dynamics

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The multivalued dynamical map
$F_{\mathcal{V}}(\sigma) = \mathrm{cl}_K(\sigma) \cup [\sigma]_{\mathcal{V}}$
induced by a multivector field $\mathcal{V}$. -/
def mvMap (𝒱 : MultivectorField K) (σ : Finset ι) : Set (Finset ι) :=
  closure K {σ} ∪ multivectorOf 𝒱 σ

/-- Definitional unfolding of `mvMap`. -/
lemma mvMap_def (𝒱 : MultivectorField K) (σ : Finset ι) :
    mvMap K 𝒱 σ = closure K {σ} ∪ multivectorOf 𝒱 σ := rfl

/-- Set-valued image $F_{\mathcal{V}}(A) = \bigcup_{\sigma \in A} F_{\mathcal{V}}(\sigma)$. -/
def mvMapSet (𝒱 : MultivectorField K) (A : Set (Finset ι)) : Set (Finset ι) :=
  ⋃ σ ∈ A, mvMap K 𝒱 σ

lemma mem_mvMap_self (𝒱 : MultivectorField K) {σ : Finset ι} (hσ : σ ∈ K.faces) :
    σ ∈ mvMap K 𝒱 σ :=
  Or.inr (mem_multivectorOf 𝒱 hσ)

lemma closure_singleton_subset_mvMap (𝒱 : MultivectorField K) (σ : Finset ι) :
    closure K {σ} ⊆ mvMap K 𝒱 σ :=
  Set.subset_union_left

lemma multivectorOf_subset_mvMap (𝒱 : MultivectorField K) (σ : Finset ι) :
    multivectorOf 𝒱 σ ⊆ mvMap K 𝒱 σ :=
  Set.subset_union_right

lemma mvMap_subset_faces (𝒱 : MultivectorField K) {σ : Finset ι} (_hσ : σ ∈ K.faces) :
    mvMap K 𝒱 σ ⊆ K.faces := by
  rintro τ (hτ | hτ)
  · exact hτ.1
  · exact multivectorOf_subset_faces 𝒱 σ hτ

lemma mvMapSet_mono (𝒱 : MultivectorField K) {A B : Set (Finset ι)} (hAB : A ⊆ B) :
    mvMapSet K 𝒱 A ⊆ mvMapSet K 𝒱 B :=
  Set.biUnion_mono hAB fun _ _ ↦ Set.Subset.refl _

/-- For a $\mathcal{V}$-compatible set $A$, $F_{\mathcal{V}}(A) = \mathrm{cl}_K(A)$. -/
lemma mvMapSet_eq_closure_of_isVCompatible {𝒱 : MultivectorField K} {A : Set (Finset ι)}
    (hA : IsVCompatible K 𝒱 A) : mvMapSet K 𝒱 A = closure K A := by
  apply Set.Subset.antisymm
  · rintro τ ⟨_, ⟨σ, rfl⟩, _, ⟨hσ, rfl⟩, hτ | hτ⟩
    · obtain ⟨hτK, ρ, hρ, hτρ⟩ := hτ
      rw [Set.mem_singleton_iff] at hρ
      rw [hρ] at hτρ
      exact ⟨hτK, σ, hσ, hτρ⟩
    · exact subset_closure K hA.1 (hA.2 hσ hτ)
  · rintro τ ⟨hτK, σ, hσ, hτσ⟩
    exact Set.mem_biUnion hσ (Or.inl ⟨hτK, σ, Set.mem_singleton σ, hτσ⟩)

/-- A finite path $\rho : \mathbb{Z}_{[0, n]} \to N$ under $\mathcal{V}$ inside $N \subseteq K$:
$\rho(i) \in N$ for $0 \le i \le n$ and $\rho(i + 1) \in F_{\mathcal{V}}(\rho(i))$ for
$0 \le i < n$. -/
def IsPath (𝒱 : MultivectorField K) (N : Set (Finset ι)) (n : ℕ)
    (ρ : ℤ → Finset ι) : Prop :=
  (∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) → ρ i ∈ N) ∧
    (∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ρ (i + 1) ∈ mvMap K 𝒱 (ρ i))

/-- A bi-infinite solution $\rho : \mathbb{Z} \to A$ under $\mathcal{V}$ inside $A \subseteq K$:
$\rho(i) \in A$ and $\rho(i + 1) \in F_{\mathcal{V}}(\rho(i))$ for all $i \in \mathbb{Z}$. -/
def IsSolution (𝒱 : MultivectorField K) (A : Set (Finset ι)) (ρ : ℤ → Finset ι) : Prop :=
  (∀ i : ℤ, ρ i ∈ A) ∧ (∀ i : ℤ, ρ (i + 1) ∈ mvMap K 𝒱 (ρ i))

lemma IsSolution.mono {𝒱 : MultivectorField K} {A B : Set (Finset ι)} (hAB : A ⊆ B)
    {ρ : ℤ → Finset ι} (hρ : IsSolution K 𝒱 A ρ) : IsSolution K 𝒱 B ρ :=
  ⟨fun i ↦ hAB (hρ.1 i), hρ.2⟩

lemma IsSolution.shift {𝒱 : MultivectorField K} {A : Set (Finset ι)}
    {ρ : ℤ → Finset ι} (hρ : IsSolution K 𝒱 A ρ) (d : ℤ) :
    IsSolution K 𝒱 A (fun i ↦ ρ (i + d)) := by
  refine ⟨fun i ↦ hρ.1 (i + d), fun i ↦ ?_⟩
  have h := hρ.2 (i + d)
  rwa [add_right_comm] at h

section CriticalAndEssential

variable [LinearOrder ι] (𝔽 : Type*) [Field 𝔽]

/-- A face-convex multivector $V$ is critical over $\mathbb{F}$ if its relative simplicial
homology $H_k(\mathrm{cl}(V), \mathrm{mo}(V); \mathbb{F})$ is nontrivial in at least one degree
$k \ge 0$. -/
def IsCritical {V : Set (Finset ι)} (hV : IsConvex K V) : Prop :=
  ∃ k : ℕ, Nontrivial
    (RelativeHomology K (closure K V) (mouth K V) 𝔽
      (isClosedSet_closure K V) hV.isClosedSet_mouth k)

/-- Definitional unfolding of `IsCritical`. -/
lemma isCritical_def {V : Set (Finset ι)} (hV : IsConvex K V) :
    IsCritical K 𝔽 hV ↔
      ∃ k : ℕ, Nontrivial
        (RelativeHomology K (closure K V) (mouth K V) 𝔽
          (isClosedSet_closure K V) hV.isClosedSet_mouth k) := Iff.rfl

/-- **Definition 1 (Essential Solution)**: a solution $\rho : \mathbb{Z} \to K$ under
$\mathcal{V}$ such that whenever $[\rho(i)]_{\mathcal{V}}$ is not critical, there exist
$i^- < i < i^+$ with $[\rho(i^-)]_{\mathcal{V}} \neq [\rho(i)]_{\mathcal{V}}$ and
$[\rho(i)]_{\mathcal{V}} \neq [\rho(i^+)]_{\mathcal{V}}$. -/
def IsEssentialSolution (𝒱 : MultivectorField K) (ρ : ℤ → Finset ι) : Prop :=
  IsSolution K 𝒱 K.faces ρ ∧
    ∀ (i : ℤ) (h : ρ i ∈ K.faces), ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱 h) →
      (∃ i_neg : ℤ, i_neg < i ∧ multivectorOf 𝒱 (ρ i_neg) ≠ multivectorOf 𝒱 (ρ i)) ∧
      (∃ i_pos : ℤ, i < i_pos ∧ multivectorOf 𝒱 (ρ i) ≠ multivectorOf 𝒱 (ρ i_pos))

/-- Definitional unfolding of `IsEssentialSolution`. -/
lemma isEssentialSolution_def {𝒱 : MultivectorField K} {ρ : ℤ → Finset ι} :
    IsEssentialSolution K 𝔽 𝒱 ρ ↔
      IsSolution K 𝒱 K.faces ρ ∧
        ∀ (i : ℤ) (h : ρ i ∈ K.faces), ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱 h) →
          (∃ i_neg : ℤ, i_neg < i ∧ multivectorOf 𝒱 (ρ i_neg) ≠ multivectorOf 𝒱 (ρ i)) ∧
          (∃ i_pos : ℤ, i < i_pos ∧ multivectorOf 𝒱 (ρ i) ≠ multivectorOf 𝒱 (ρ i_pos)) :=
  Iff.rfl

lemma IsEssentialSolution.shift {𝒱 : MultivectorField K} {ρ : ℤ → Finset ι}
    (hρ : IsEssentialSolution K 𝔽 𝒱 ρ) (d : ℤ) :
    IsEssentialSolution K 𝔽 𝒱 (fun i ↦ ρ (i + d)) := by
  refine ⟨IsSolution.shift K hρ.1 d, fun i h hnc ↦ ?_⟩
  obtain ⟨⟨i_neg, hneg, hne1⟩, ⟨i_pos, hpos, hne2⟩⟩ := hρ.2 (i + d) h hnc
  refine ⟨⟨i_neg - d, by lia, ?_⟩, ⟨i_pos - d, by lia, ?_⟩⟩
  · simpa [sub_add_cancel] using hne1
  · simpa [sub_add_cancel] using hne2

/-- Gluing a left-infinite essential solution `ρ_neg` (at `0`), a finite path `γ` of length `n`,
and a right-infinite essential solution `ρ_pos` (at `n`) inside `A ⊆ K` produces an essential
solution in `A` agreeing with `γ` on `0 ≤ i ≤ n`. -/
theorem IsEssentialSolution.gluePath {𝒱 : MultivectorField K} {A : Set (Finset ι)}
    (hAK : A ⊆ K.faces) {n : ℕ} {ρ_neg γ ρ_pos : ℤ → Finset ι}
    (hneg_sol : ∀ i : ℤ, ρ_neg i ∈ A) (hneg_ess : IsEssentialSolution K 𝔽 𝒱 ρ_neg)
    (hγ : IsPath K 𝒱 A n γ) (hγ0 : ρ_neg 0 = γ 0) (hγn : ρ_pos n = γ n)
    (hpos_sol : ∀ i : ℤ, ρ_pos i ∈ A) (hpos_ess : IsEssentialSolution K 𝔽 𝒱 ρ_pos) :
    ∃ r : ℤ → Finset ι,
      (∀ i : ℤ, r i ∈ A) ∧ IsEssentialSolution K 𝔽 𝒱 r ∧
      (∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) → r i = γ i) := by
  let r : ℤ → Finset ι := fun i ↦
    if i ≤ 0 then ρ_neg i else if i ≤ (n : ℤ) then γ i else ρ_pos i
  have hr_mem : ∀ i : ℤ, r i ∈ A := by
    intro i
    dsimp [r]
    split_ifs with h1 h2
    · exact hneg_sol i
    · exact hγ.1 i (by lia) h2
    · exact hpos_sol i
  have hr_eq_γ : ∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) → r i = γ i := by
    intro i hi0 hin
    dsimp [r]
    split_ifs with h1
    · have hi : i = 0 := by lia
      subst hi; exact hγ0
    · rfl
  have hr_sol : IsSolution K 𝒱 K.faces r := by
    refine ⟨fun i ↦ hAK (hr_mem i), fun i ↦ ?_⟩
    by_cases h1 : i + 1 ≤ 0
    · have hi : i ≤ 0 := by lia
      have hri1 : r (i + 1) = ρ_neg (i + 1) := ite_eq_left_iff.mpr fun h ↦ (h h1).elim
      have hri : r i = ρ_neg i := ite_eq_left_iff.mpr fun h ↦ (h hi).elim
      rw [hri1, hri]
      exact hneg_ess.1.2 i
    · by_cases h2 : i < 0
      · have hi0 : i + 1 = 0 := by lia
        have hri : r i = ρ_neg i := ite_eq_left_iff.mpr fun h ↦ (h (by lia)).elim
        have hri1 : r (i + 1) = ρ_neg (i + 1) := by
          rw [hi0]; exact ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim
        rw [hri1, hri]
        exact hneg_ess.1.2 i
      · by_cases h3 : i < (n : ℤ)
        · have hi0 : 0 ≤ i := by lia
          have hri : r i = γ i := hr_eq_γ i hi0 (by lia)
          have hri1 : r (i + 1) = γ (i + 1) := hr_eq_γ (i + 1) (by lia) (by lia)
          rw [hri1, hri]
          exact hγ.2 i hi0 h3
        · by_cases h4 : i = (n : ℤ)
          · have hri : r i = ρ_pos i := by
              rw [h4, hr_eq_γ n (by lia) le_rfl, ← hγn]
            have hri1 : r (i + 1) = ρ_pos (i + 1) := by
              dsimp [r]
              rw [ite_eq_right_iff.mpr (by lia), ite_eq_right_iff.mpr (by lia)]
            rw [hri1, hri]
            exact hpos_ess.1.2 i
          · have hri : r i = ρ_pos i := by
              dsimp [r]; rw [ite_eq_right_iff.mpr (by lia), ite_eq_right_iff.mpr (by lia)]
            have hri1 : r (i + 1) = ρ_pos (i + 1) := by
              dsimp [r]; rw [ite_eq_right_iff.mpr (by lia), ite_eq_right_iff.mpr (by lia)]
            rw [hri1, hri]
            exact hpos_ess.1.2 i
  refine ⟨r, hr_mem, ⟨hr_sol, fun i hriK hnc ↦ ?_⟩, hr_eq_γ⟩
  constructor
  · -- Left escape
    by_cases hi0 : i ≤ 0
    · have hri : r i = ρ_neg i := ite_eq_left_iff.mpr fun h ↦ (h hi0).elim
      have hnc' : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱 (hneg_ess.1.1 i)) := by
        convert hnc using 2
        exact congrArg (multivectorOf 𝒱) hri.symm
      obtain ⟨⟨i_neg, hlt, hne⟩, _⟩ := hneg_ess.2 i (hneg_ess.1.1 i) hnc'
      refine ⟨i_neg, hlt, ?_⟩
      have hrineg : r i_neg = ρ_neg i_neg := ite_eq_left_iff.mpr fun h ↦ (h (by lia)).elim
      rwa [hrineg, hri]
    · by_cases h0 : multivectorOf 𝒱 (r 0) ≠ multivectorOf 𝒱 (r i)
      · exact ⟨0, by lia, h0⟩
      · push Not at h0
        have hr0 : r 0 = ρ_neg 0 := ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim
        have hnc0 : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱 (hneg_ess.1.1 0)) := by
          convert hnc using 2
          rw [← hr0, h0]
        obtain ⟨⟨i_neg, hlt, hne⟩, _⟩ := hneg_ess.2 0 (hneg_ess.1.1 0) hnc0
        refine ⟨i_neg, by lia, ?_⟩
        have hrineg : r i_neg = ρ_neg i_neg := ite_eq_left_iff.mpr fun h ↦ (h (by lia)).elim
        rw [hrineg, ← h0, hr0]
        exact hne
  · -- Right escape
    have hrn : r n = ρ_pos n := by
      rw [hr_eq_γ n (by lia) le_rfl, ← hγn]
    by_cases hin : (n : ℤ) ≤ i
    · have hri : r i = ρ_pos i := by
        by_cases heq : i = (n : ℤ)
        · subst heq; exact hrn
        · dsimp [r]; rw [ite_eq_right_iff.mpr (by lia), ite_eq_right_iff.mpr (by lia)]
      have hnc' : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱 (hpos_ess.1.1 i)) := by
        convert hnc using 2
        exact congrArg (multivectorOf 𝒱) hri.symm
      obtain ⟨_, ⟨i_pos, hgt, hne⟩⟩ := hpos_ess.2 i (hpos_ess.1.1 i) hnc'
      refine ⟨i_pos, hgt, ?_⟩
      have hripos : r i_pos = ρ_pos i_pos := by
        dsimp [r]; rw [ite_eq_right_iff.mpr (by lia), ite_eq_right_iff.mpr (by lia)]
      rwa [hri, hripos]
    · by_cases hn : multivectorOf 𝒱 (r i) ≠ multivectorOf 𝒱 (r n)
      · exact ⟨n, by lia, hn⟩
      · push Not at hn
        have hncn : ¬ IsCritical K 𝔽 (isConvex_multivectorOf 𝒱 (hpos_ess.1.1 n)) := by
          convert hnc using 2
          rw [← hrn, ← hn]
        obtain ⟨_, ⟨i_pos, hgt, hne⟩⟩ := hpos_ess.2 n (hpos_ess.1.1 n) hncn
        refine ⟨i_pos, by lia, ?_⟩
        have hripos : r i_pos = ρ_pos i_pos := by
          dsimp [r]; rw [ite_eq_right_iff.mpr (by lia), ite_eq_right_iff.mpr (by lia)]
        rw [hn, hrn, hripos]
        exact hne

/-! ### 3. Invariant sets, isolating sets, and Proposition 2 -/

/-- The invariant part $\mathrm{Inv}_{\mathcal{V}}(A)$ of $A \subseteq K$: simplices $\sigma \in A$
through which passes an essential solution $\rho : \mathbb{Z} \to A$. -/
def invPart (𝒱 : MultivectorField K) (A : Set (Finset ι)) : Set (Finset ι) :=
  {σ : Finset ι | σ ∈ A ∧ ∃ ρ : ℤ → Finset ι,
    (∀ i : ℤ, ρ i ∈ A) ∧ IsEssentialSolution K 𝔽 𝒱 ρ ∧ ∃ i : ℤ, ρ i = σ}

/-- Definitional unfolding of `invPart`. -/
lemma invPart_def (𝒱 : MultivectorField K) (A : Set (Finset ι)) :
    invPart K 𝔽 𝒱 A = {σ : Finset ι | σ ∈ A ∧ ∃ ρ : ℤ → Finset ι,
      (∀ i : ℤ, ρ i ∈ A) ∧ IsEssentialSolution K 𝔽 𝒱 ρ ∧ ∃ i : ℤ, ρ i = σ} := rfl

lemma invPart_subset (𝒱 : MultivectorField K) (A : Set (Finset ι)) :
    invPart K 𝔽 𝒱 A ⊆ A :=
  fun _ h ↦ h.1

lemma invPart_mono (𝒱 : MultivectorField K) {A B : Set (Finset ι)} (hAB : A ⊆ B) :
    invPart K 𝔽 𝒱 A ⊆ invPart K 𝔽 𝒱 B :=
  fun _ ⟨hσ, ρ, hρA, hρess, i, hρi⟩ ↦ ⟨hAB hσ, ρ, fun j ↦ hAB (hρA j), hρess, i, hρi⟩

@[simp]
lemma invPart_invPart (𝒱 : MultivectorField K) (A : Set (Finset ι)) :
    invPart K 𝔽 𝒱 (invPart K 𝔽 𝒱 A) = invPart K 𝔽 𝒱 A := by
  apply Set.Subset.antisymm (invPart_subset K 𝔽 𝒱 _)
  rintro σ ⟨hσA, ρ, hρA, hρess, i, hρi⟩
  refine ⟨⟨hσA, ρ, hρA, hρess, i, hρi⟩, ρ, fun j ↦ ⟨hρA j, ρ, hρA, hρess, j, rfl⟩,
    hρess, i, hρi⟩

/-- A set $S \subseteq K$ is an invariant set under $\mathcal{V}$ if
$S = \mathrm{Inv}_{\mathcal{V}}(S)$. -/
def IsInvariantSet (𝒱 : MultivectorField K) (S : Set (Finset ι)) : Prop :=
  S ⊆ K.faces ∧ invPart K 𝔽 𝒱 S = S

lemma isInvariantSet_invPart (𝒱 : MultivectorField K) {A : Set (Finset ι)} (hAK : A ⊆ K.faces) :
    IsInvariantSet K 𝔽 𝒱 (invPart K 𝔽 𝒱 A) :=
  ⟨(invPart_subset K 𝔽 𝒱 A).trans hAK, invPart_invPart K 𝔽 𝒱 A⟩

/-- **Definition 2 (Isolating Set)**: a closed set $N \subseteq K$ is an isolating set for an
invariant set $S$ if $F_{\mathcal{V}}(S) \subseteq N$ and every path
$\rho : \mathbb{Z}_{[0, n]} \to N$ with $\rho(0), \rho(n) \in S$ satisfies
$\rho(\mathbb{Z}_{[0, n]}) \subseteq S$. -/
def IsIsolatingSet (𝒱 : MultivectorField K) (S N : Set (Finset ι)) : Prop :=
  IsInvariantSet K 𝔽 𝒱 S ∧ IsClosedSet K N ∧ mvMapSet K 𝒱 S ⊆ N ∧
    ∀ (n : ℕ) (ρ : ℤ → Finset ι), IsPath K 𝒱 N n ρ → ρ 0 ∈ S → ρ n ∈ S →
      ∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) → ρ i ∈ S

/-- **Definition 2 (Isolated Invariant Set)**: an invariant set $S$ admitting at least one
isolating set $N$. -/
def IsIsolatedInvariantSet (𝒱 : MultivectorField K) (S : Set (Finset ι)) : Prop :=
  ∃ N : Set (Finset ι), IsIsolatingSet K 𝔽 𝒱 S N

lemma IsIsolatedInvariantSet.isInvariantSet {𝒱 : MultivectorField K} {S : Set (Finset ι)}
    (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) : IsInvariantSet K 𝔽 𝒱 S := by
  obtain ⟨_, hinv, _⟩ := hS
  exact hinv

lemma IsIsolatedInvariantSet.subset_faces {𝒱 : MultivectorField K} {S : Set (Finset ι)}
    (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) : S ⊆ K.faces :=
  hS.isInvariantSet.1

omit [LinearOrder ι] in
/-- Any path inside $\mathrm{cl}_K(A)$ whose endpoints lie in a convex $\mathcal{V}$-compatible
set $A$ stays entirely inside $A$. -/
lemma path_mem_of_isConvex_isVCompatible {𝒱 : MultivectorField K} {A : Set (Finset ι)}
    (hconv : IsConvex K A) (hcomp : IsVCompatible K 𝒱 A)
    {n : ℕ} {ρ : ℤ → Finset ι} (hρ : IsPath K 𝒱 (closure K A) n ρ)
    (hn : ρ n ∈ A) :
    ∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) → ρ i ∈ A := by
  suffices hstep : ∀ k : ℕ, k ≤ n → ρ ((n - k : ℕ) : ℤ) ∈ A by
    intro i hi0 hin
    have h1 := hstep (n - i.toNat) (Nat.sub_le n i.toNat)
    have heq : (((n - (n - i.toNat) : ℕ) : ℤ)) = i := by lia
    rwa [heq] at h1
  intro k hk
  induction k with
  | zero =>
    simpa using hn
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hnext : ρ ((n - k : ℕ) : ℤ) ∈ A := ih hk'
    set m : ℤ := ((n - (k + 1) : ℕ) : ℤ)
    have hm_succ : m + 1 = ((n - k : ℕ) : ℤ) := by
      dsimp [m]; lia
    have hm_cl : ρ m ∈ closure K A := hρ.1 m (by lia) (by lia)
    have hm_step : ρ (m + 1) ∈ mvMap K 𝒱 (ρ m) := hρ.2 m (by lia) (by lia)
    rw [hm_succ] at hm_step
    rcases hm_step with hcl | hmv
    · obtain ⟨_, σ₀, hρ_eq, hsub⟩ := hcl
      rw [Set.mem_singleton_iff] at hρ_eq
      rw [hρ_eq] at hsub
      obtain ⟨hm_clK, τ, hτA, hm_sub⟩ := hm_cl
      exact hconv.2 hnext hτA hm_clK hsub hm_sub
    · exact hcomp.2 hnext (multivectorOf_symm 𝒱 hm_cl.1 hmv)

/-- **Proposition 2**: an invariant set $S$ under
$\mathcal{V}$ is isolated if and only if $S$ is face-convex and $\mathcal{V}$-compatible. -/
theorem IsInvariantSet.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible
    {𝒱 : MultivectorField K} {S : Set (Finset ι)} (hinv : IsInvariantSet K 𝔽 𝒱 S) :
    IsIsolatedInvariantSet K 𝔽 𝒱 S ↔ IsConvex K S ∧ IsVCompatible K 𝒱 S := by
  constructor
  · rintro ⟨N, _, hNclosed, hFN, hisol⟩
    refine ⟨⟨hinv.1, ?_⟩, ⟨hinv.1, ?_⟩⟩
    · -- Convexity of S
      intro σ τ ρ hσ hτ hρ hσρ hρτ
      let γ : ℤ → Finset ι := fun i ↦ if i ≤ 0 then τ else if i = 1 then ρ else σ
      have hρN : ρ ∈ N := hFN (Set.mem_biUnion hτ
        (Or.inl ⟨hρ, τ, Set.mem_singleton τ, hρτ⟩))
      have hγ : IsPath K 𝒱 N 2 γ := by
        refine ⟨fun i hi0 hi2 ↦ ?_, fun i hi0 hi2 ↦ ?_⟩
        · dsimp [γ]
          split_ifs
          · exact hFN (Set.mem_biUnion hτ (mem_mvMap_self K 𝒱 (hinv.1 hτ)))
          · exact hρN
          · exact hFN (Set.mem_biUnion hσ (mem_mvMap_self K 𝒱 (hinv.1 hσ)))
        · have hic : i = 0 ∨ i = 1 := by lia
          rcases hic with rfl | rfl
          · change ρ ∈ mvMap K 𝒱 τ
            exact Or.inl ⟨hρ, τ, Set.mem_singleton τ, hρτ⟩
          · change σ ∈ mvMap K 𝒱 ρ
            exact Or.inl ⟨hinv.1 hσ, ρ, Set.mem_singleton ρ, hσρ⟩
      have hγ0 : γ 0 = τ := by simp [γ]
      have hγ2 : γ 2 = σ := by simp [γ]
      exact hisol 2 γ hγ (hγ0 ▸ hτ) (hγ2 ▸ hσ) 1 (by lia) (by lia)
    · -- V-compatibility of S
      intro σ hσ τ hτ
      have hτN : τ ∈ N := hFN (Set.mem_biUnion hσ (Or.inr hτ))
      let γ : ℤ → Finset ι := fun i ↦ if i ≤ 0 then σ else if i = 1 then τ else σ
      have hγ : IsPath K 𝒱 N 2 γ := by
        refine ⟨fun i hi0 hi2 ↦ ?_, fun i hi0 hi2 ↦ ?_⟩
        · dsimp [γ]
          split_ifs
          · exact hFN (Set.mem_biUnion hσ (mem_mvMap_self K 𝒱 (hinv.1 hσ)))
          · exact hτN
          · exact hFN (Set.mem_biUnion hσ (mem_mvMap_self K 𝒱 (hinv.1 hσ)))
        · have hic : i = 0 ∨ i = 1 := by lia
          rcases hic with rfl | rfl
          · change τ ∈ mvMap K 𝒱 σ
            exact Or.inr hτ
          · change σ ∈ mvMap K 𝒱 τ
            exact Or.inr (multivectorOf_symm 𝒱 (hinv.1 hσ) hτ)
      have hγ0 : γ 0 = σ := by simp [γ]
      have hγ2 : γ 2 = σ := by simp [γ]
      exact hisol 2 γ hγ (hγ0 ▸ hσ) (hγ2 ▸ hσ) 1 (by lia) (by lia)
  · rintro ⟨hconv, hcomp⟩
    refine ⟨closure K S, hinv, isClosedSet_closure K S, ?_, ?_⟩
    · rw [mvMapSet_eq_closure_of_isVCompatible K hcomp]
    · intro n ρ hρ _ hn i hi0 hin
      exact path_mem_of_isConvex_isVCompatible K hconv hcomp hρ hn i hi0 hin

end CriticalAndEssential

end Dynamics

end Papers.arxiv_2203_05727
