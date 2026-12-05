module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.DoubleBroom
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeBlowUp
public import PaperLib.Combinatorics.ExtremalGraphTheory.FamilyFreeExtremal
public import PaperLib.Combinatorics.SimpleGraph.IndepVertexCover
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Set.Card

/-!
# Core Definitions for `arXiv:2206.05162`

This module defines the paper-specific extremal graph theory objects for Cheng Chi and Long-Tu
Yuan's determination of the Turán number of edge blow-ups of trees (`arXiv:2206.05162`), built on
canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph.FamilyFree`,
`SimpleGraph.singletonFamily`, `SimpleGraph.familyExtremalNum`, `SimpleGraph.IsFamilyExtremal`,
`SimpleGraph.familyChromaticNumber`, `SimpleGraph.vertexCoverNumNat`,
`SimpleGraph.IsIndepVertexCover`, `SimpleGraph.indepCoveringNumber`,
`SimpleGraph.indepVertexCoverNum`, `SimpleGraph.familyIndepCoverNum`, `SimpleGraph.cliqueUnion`,
`SimpleGraph.vertexSplit`, `SimpleGraph.edgeBlowUp`, and `SimpleGraph.doubleBroom`):

1. **Subgraph-copy combinators (`Copy.sum`, `Copy.join`, `turanGraph_castLE_embedding`)**.
2. **Simonovits's decomposition family and vertex-split families (`IsDecompEmbeddable`,
   `simonovitsDecompFamily`, `vertexSplitFamily`)**.
3. **Tree blow-up parameters, boundary family $\mathcal{B}$, and extremal family
   $\mathfrak{U}_n$ (`treeBlowUpDecompFamily`, `treeBlowUpParamQ`, `boundaryFamily`,
   `IsInExtremalBlowUpFamily`)**.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph

/-! ### 1. Canonical Finite Models and Subgraph-Copy Combinators -/

/-- A family of finite simple graphs represented up to concrete models on `Fin m`. -/
abbrev GraphFamily : Type := Set (Σ m : ℕ, SimpleGraph (Fin m))

/-- A concrete model on `Fin |W|` of a finite simple graph `H : SimpleGraph W`. -/
noncomputable def finModelOfFinite {W : Type*} [Finite W] (H : SimpleGraph W) :
    Σ m : ℕ, SimpleGraph (Fin m) :=
  let _ : Fintype W := Fintype.ofFinite W
  ⟨Fintype.card W, H.comap (Fintype.equivFin W).symm⟩

/-- Canonical graph isomorphism between `finModelOfFinite H` and `H`. -/
noncomputable def finModelIso {W : Type*} [Finite W] (H : SimpleGraph W) :
    (finModelOfFinite H).2 ≃g H := by
  let _ : Fintype W := Fintype.ofFinite W
  exact
    { toEquiv := (Fintype.equivFin W).symm
      map_rel_iff' := Iff.rfl }

/-- Subgraph copies respect disjoint graph sums `⊕g`. -/
@[expose] def Copy.sum {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : Copy G₁ G₂) (g : Copy H₁ H₂) : Copy (G₁ ⊕g H₁) (G₂ ⊕g H₂) where
  toHom := Hom.sum f.toHom g.toHom
  injective' := f.injective.sumMap g.injective

/-- Subgraph containment respects disjoint graph sums `⊕g`. -/
theorem IsContained.sum {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hG : G₁ ⊑ G₂) (hH : H₁ ⊑ H₂) :
    G₁ ⊕g H₁ ⊑ G₂ ⊕g H₂ :=
  let ⟨f⟩ := hG; let ⟨g⟩ := hH; ⟨Copy.sum f g⟩

/-- Subgraph copies respect graph joins. -/
@[expose] def Copy.join {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : Copy G₁ G₂) (g : Copy H₁ H₂) : Copy (G₁.join H₁) (G₂.join H₂) where
  toHom :=
    { toFun := Sum.map f g
      map_rel' := by
        intro x y hxy
        cases x with
        | inl u₁ =>
          cases y with
          | inl u₂ => exact join_adj_inl.mpr (f.toHom.map_rel (join_adj_inl.mp hxy))
          | inr w₂ => exact join_adj_inl_inr _ _
        | inr w₁ =>
          cases y with
          | inl u₂ => exact join_adj_inr_inl _ _
          | inr w₂ => exact join_adj_inr.mpr (g.toHom.map_rel (join_adj_inr.mp hxy)) }
  injective' := f.injective.sumMap g.injective

/-- Subgraph containment respects graph joins. -/
theorem IsContained.join {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hG : G₁ ⊑ G₂) (hH : H₁ ⊑ H₂) :
    G₁.join H₁ ⊑ G₂.join H₂ :=
  let ⟨f⟩ := hG; let ⟨g⟩ := hH; ⟨Copy.join f g⟩

/-- Canonical induced embedding `turanGraph t₁ r ↪g turanGraph t₂ r` for `t₁ ≤ t₂`. -/
@[expose] def turanGraph_castLE_embedding {t₁ t₂ r : ℕ} (h : t₁ ≤ t₂) :
    turanGraph t₁ r ↪g turanGraph t₂ r where
  toEmbedding := Fin.castLEEmb h
  map_rel_iff' := by
    intro x y
    simp [turanGraph_adj]

@[simp]
theorem turanGraph_castLE_embedding_apply {t₁ t₂ r : ℕ} (h : t₁ ≤ t₂) (x : Fin t₁) :
    turanGraph_castLE_embedding (r := r) h x = Fin.castLE h x := rfl

/-! ### 2. Simonovits's Decomposition Family and Vertex-Split Family -/

/-- Simonovits decomposability predicate: some member `L ∈ ℒ` embeds as a subgraph into
`(M ⊕g (⊥ : SimpleGraph (Fin v))).join
(turanGraph t ((familyChromaticNumber ℒ).toNat - 2))`. -/
def IsDecompEmbeddable (ℒ : GraphFamily) {U : Type*} (M : SimpleGraph U) : Prop :=
  ∃ t v : ℕ, ∃ L ∈ ℒ,
    L.2 ⊑
      (M ⊕g (⊥ : SimpleGraph (Fin v))).join (turanGraph t ((familyChromaticNumber ℒ).toNat - 2))

/-- Definitional unfolding of `IsDecompEmbeddable`. -/
theorem isDecompEmbeddable_def (ℒ : GraphFamily) {U : Type*} (M : SimpleGraph U) :
    IsDecompEmbeddable ℒ M =
      (∃ t v : ℕ, ∃ L ∈ ℒ,
        L.2 ⊑
          (M ⊕g (⊥ : SimpleGraph (Fin v))).join
            (turanGraph t ((familyChromaticNumber ℒ).toNat - 2))) := by
  rw [IsDecompEmbeddable]

@[grind =]
theorem isDecompEmbeddable_iff {ℒ : GraphFamily} {U : Type*} {M : SimpleGraph U} :
    IsDecompEmbeddable ℒ M ↔
      ∃ t v : ℕ, ∃ L ∈ ℒ,
        L.2 ⊑
          (M ⊕g (⊥ : SimpleGraph (Fin v))).join
            (turanGraph t ((familyChromaticNumber ℒ).toNat - 2)) := by
  rw [IsDecompEmbeddable]

/-- Monotonicity of `IsDecompEmbeddable` with respect to subgraph containment. -/
theorem IsContained.isDecompEmbeddable {ℒ : GraphFamily} {U₁ U₂ : Type*}
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂} (hsub : M₁ ⊑ M₂)
    (hM₁ : IsDecompEmbeddable ℒ M₁) : IsDecompEmbeddable ℒ M₂ := by
  rw [isDecompEmbeddable_iff] at hM₁ ⊢
  obtain ⟨t, v, L, hL, hcont⟩ := hM₁
  exact ⟨t, v, L, hL,
    hcont.trans (IsContained.join (IsContained.sum hsub IsContained.rfl) IsContained.rfl)⟩

/-- Graph isomorphisms preserve `IsDecompEmbeddable`. -/
theorem Iso.isDecompEmbeddable_iff {ℒ : GraphFamily} {U₁ U₂ : Type*}
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂} (e : M₁ ≃g M₂) :
    IsDecompEmbeddable ℒ M₁ ↔ IsDecompEmbeddable ℒ M₂ :=
  ⟨IsContained.isDecompEmbeddable e.isContained,
    IsContained.isDecompEmbeddable e.symm.isContained⟩

/-- Simonovits's decomposition family $\mathcal{M}(\mathcal{L})$: the family of subgraph-minimal
graphs `M` satisfying `IsDecompEmbeddable ℒ M`. -/
def simonovitsDecompFamily (ℒ : GraphFamily) : GraphFamily :=
  {P | IsDecompEmbeddable ℒ P.2 ∧
    ∀ ⦃m' : ℕ⦄ (M' : SimpleGraph (Fin m')), IsDecompEmbeddable ℒ M' → M' ⊑ P.2 → P.2 ⊑ M'}

/-- Definitional unfolding of `simonovitsDecompFamily`. -/
theorem simonovitsDecompFamily_def (ℒ : GraphFamily) :
    simonovitsDecompFamily ℒ =
      {P | IsDecompEmbeddable ℒ P.2 ∧
        ∀ ⦃m' : ℕ⦄ (M' : SimpleGraph (Fin m')),
          IsDecompEmbeddable ℒ M' → M' ⊑ P.2 → P.2 ⊑ M'} := by
  rw [simonovitsDecompFamily]

@[simp, grind =]
theorem mem_simonovitsDecompFamily_iff {ℒ : GraphFamily} {P : Σ m : ℕ, SimpleGraph (Fin m)} :
    P ∈ simonovitsDecompFamily ℒ ↔
      IsDecompEmbeddable ℒ P.2 ∧
        ∀ ⦃m' : ℕ⦄ (M' : SimpleGraph (Fin m')),
          IsDecompEmbeddable ℒ M' → M' ⊑ P.2 → P.2 ⊑ M' := by
  rw [simonovitsDecompFamily]
  rfl

/-- `simonovitsDecompFamily ℒ` is closed under graph isomorphism. -/
theorem Iso.mem_simonovitsDecompFamily_iff {ℒ : GraphFamily}
    {P Q : Σ m : ℕ, SimpleGraph (Fin m)} (e : P.2 ≃g Q.2) :
    P ∈ simonovitsDecompFamily ℒ ↔ Q ∈ simonovitsDecompFamily ℒ := by
  rw [Papers.arxiv_2206_05162.mem_simonovitsDecompFamily_iff,
    Papers.arxiv_2206_05162.mem_simonovitsDecompFamily_iff, Iso.isDecompEmbeddable_iff e]
  refine and_congr_right fun _ ↦ ⟨fun h m' M' hM' hsub ↦ ?_, fun h m' M' hM' hsub ↦ ?_⟩
  · exact e.symm.isContained.trans (h M' hM' (hsub.trans e.symm.isContained))
  · exact e.isContained.trans (h M' hM' (hsub.trans e.isContained))

/-- The vertex-split family $\mathcal{H}(H)$ of all graphs on `Fin m` isomorphic to
`H.vertexSplit U` for some vertex subset `U : Set W`. -/
def vertexSplitFamily {W : Type*} (H : SimpleGraph W) : GraphFamily :=
  {P | ∃ U : Set W, Nonempty (P.2 ≃g H.vertexSplit U)}

/-- Definitional unfolding of `vertexSplitFamily`. -/
theorem vertexSplitFamily_def {W : Type*} (H : SimpleGraph W) :
    vertexSplitFamily H = {P | ∃ U : Set W, Nonempty (P.2 ≃g H.vertexSplit U)} := by
  rw [vertexSplitFamily]

@[simp, grind =]
theorem mem_vertexSplitFamily_iff {W : Type*} {H : SimpleGraph W}
    {P : Σ m : ℕ, SimpleGraph (Fin m)} :
    P ∈ vertexSplitFamily H ↔ ∃ U : Set W, Nonempty (P.2 ≃g H.vertexSplit U) := by
  rw [vertexSplitFamily]
  rfl

/-! ### 3. Tree Blow-Up Parameters $q$, $\mathcal{B}$, and Extremal Family $\mathfrak{U}_n$ -/

/-- The Simonovits decomposition family $\mathcal{M} = \mathcal{M}(T^{p+1})$ of the edge blow-up
`T.edgeBlowUp (p + 1)`. -/
abbrev treeBlowUpDecompFamily {W : Type*} (T : SimpleGraph W) (p : ℕ) : GraphFamily :=
  simonovitsDecompFamily (singletonFamily (T.edgeBlowUp (p + 1)))

/-- The parameter $q = q(\mathcal{M}(T^{p+1}))$ for the edge blow-up `T.edgeBlowUp (p + 1)`. -/
noncomputable def treeBlowUpParamQ {W : Type*} (T : SimpleGraph W) (p : ℕ) : ℕ :=
  familyIndepCoverNum (treeBlowUpDecompFamily T p)

/-- Definitional unfolding of `treeBlowUpParamQ`. -/
theorem treeBlowUpParamQ_def {W : Type*} (T : SimpleGraph W) (p : ℕ) :
    treeBlowUpParamQ T p = familyIndepCoverNum (treeBlowUpDecompFamily T p) := by
  rw [treeBlowUpParamQ]

/-- The boundary forbidden family $\mathcal{B}(T, p)$ on the apex vertices: induced subgraphs on
vertex covers of size at most $q - 1$ of members of $\mathcal{M}(T^{p+1})$ when such a cover
exists, and `singletonFamily (completeGraph (Fin q))` otherwise. -/
noncomputable def boundaryFamily {W : Type*} (T : SimpleGraph W) (p : ℕ) : GraphFamily :=
  @ite GraphFamily
    (∃ P ∈ treeBlowUpDecompFamily T p, P.2.vertexCoverNumNat ≤ treeBlowUpParamQ T p - 1)
    (Classical.propDecidable _)
    {B | ∃ P ∈ treeBlowUpDecompFamily T p, ∃ A : Set (Fin P.1),
      P.2.IsVertexCover A ∧ A.ncard ≤ treeBlowUpParamQ T p - 1 ∧
      Nonempty (B.2 ≃g P.2.induce A)}
    (singletonFamily (completeGraph (Fin (treeBlowUpParamQ T p))))

/-- Definitional unfolding of `boundaryFamily`. -/
theorem boundaryFamily_def {W : Type*} (T : SimpleGraph W) (p : ℕ) :
    boundaryFamily T p =
      @ite GraphFamily
        (∃ P ∈ treeBlowUpDecompFamily T p, P.2.vertexCoverNumNat ≤ treeBlowUpParamQ T p - 1)
        (Classical.propDecidable _)
        {B | ∃ P ∈ treeBlowUpDecompFamily T p, ∃ A : Set (Fin P.1),
          P.2.IsVertexCover A ∧ A.ncard ≤ treeBlowUpParamQ T p - 1 ∧
          Nonempty (B.2 ≃g P.2.induce A)}
        (singletonFamily (completeGraph (Fin (treeBlowUpParamQ T p)))) := by
  rw [boundaryFamily]

/-- Evaluation of `boundaryFamily T p` when some `P ∈ treeBlowUpDecompFamily T p` has
`P.2.vertexCoverNumNat ≤ treeBlowUpParamQ T p - 1`. -/
theorem boundaryFamily_of_exists {W : Type*} {T : SimpleGraph W} {p : ℕ}
    (h : ∃ P ∈ treeBlowUpDecompFamily T p, P.2.vertexCoverNumNat ≤ treeBlowUpParamQ T p - 1) :
    boundaryFamily T p =
      {B | ∃ P ∈ treeBlowUpDecompFamily T p, ∃ A : Set (Fin P.1),
        P.2.IsVertexCover A ∧ A.ncard ≤ treeBlowUpParamQ T p - 1 ∧
        Nonempty (B.2 ≃g P.2.induce A)} := by
  rw [boundaryFamily_def]
  split_ifs
  rfl

/-- Evaluation of `boundaryFamily T p` when no `P ∈ treeBlowUpDecompFamily T p` has
`P.2.vertexCoverNumNat ≤ treeBlowUpParamQ T p - 1`. -/
theorem boundaryFamily_of_not_exists {W : Type*} {T : SimpleGraph W} {p : ℕ}
    (h : ¬ ∃ P ∈ treeBlowUpDecompFamily T p, P.2.vertexCoverNumNat ≤ treeBlowUpParamQ T p - 1) :
    boundaryFamily T p = singletonFamily (completeGraph (Fin (treeBlowUpParamQ T p))) := by
  rw [boundaryFamily_def]
  split_ifs
  rfl

/-- Evaluation of `boundaryFamily T p` when `1 ≤ treeBlowUpParamQ T p` and every
`P ∈ treeBlowUpDecompFamily T p` satisfies `treeBlowUpParamQ T p ≤ P.2.vertexCoverNumNat`. -/
theorem boundaryFamily_of_forall {W : Type*} {T : SimpleGraph W} {p : ℕ}
    (hq : 1 ≤ treeBlowUpParamQ T p)
    (h : ∀ P ∈ treeBlowUpDecompFamily T p, treeBlowUpParamQ T p ≤ P.2.vertexCoverNumNat) :
    boundaryFamily T p = singletonFamily (completeGraph (Fin (treeBlowUpParamQ T p))) := by
  apply boundaryFamily_of_not_exists
  rintro ⟨P, hP, hle⟩
  have hge := h P hP
  omega

/-- Membership in the extremal graph family $\mathfrak{U}_n(T, p)$: `q - 1 ≤ n` and `G` is
isomorphic to `Q.join (turanGraph (n - (q - 1)) p)` for some `Q ∈ EX(q - 1, ℬ(T, p))`. -/
def IsInExtremalBlowUpFamily {W : Type*} (T : SimpleGraph W) (p n : ℕ)
    {V : Type*} (G : SimpleGraph V) : Prop :=
  let q := treeBlowUpParamQ T p
  q - 1 ≤ n ∧ ∃ Q : SimpleGraph (Fin (q - 1)),
    IsFamilyExtremal (boundaryFamily T p) Q ∧
    Nonempty (G ≃g Q.join (turanGraph (n - (q - 1)) p))

/-- Definitional unfolding of `IsInExtremalBlowUpFamily`. -/
theorem isInExtremalBlowUpFamily_def {W : Type*} (T : SimpleGraph W) (p n : ℕ)
    {V : Type*} (G : SimpleGraph V) :
    IsInExtremalBlowUpFamily T p n G =
      (treeBlowUpParamQ T p - 1 ≤ n ∧
        ∃ Q : SimpleGraph (Fin (treeBlowUpParamQ T p - 1)),
          IsFamilyExtremal (boundaryFamily T p) Q ∧
          Nonempty (G ≃g Q.join (turanGraph (n - (treeBlowUpParamQ T p - 1)) p))) := by
  rw [IsInExtremalBlowUpFamily]

@[simp, grind =]
theorem isInExtremalBlowUpFamily_iff {W : Type*} {T : SimpleGraph W} {p n : ℕ}
    {V : Type*} {G : SimpleGraph V} :
    IsInExtremalBlowUpFamily T p n G ↔
      treeBlowUpParamQ T p - 1 ≤ n ∧
        ∃ Q : SimpleGraph (Fin (treeBlowUpParamQ T p - 1)),
          IsFamilyExtremal (boundaryFamily T p) Q ∧
          Nonempty (G ≃g Q.join (turanGraph (n - (treeBlowUpParamQ T p - 1)) p)) := by
  rw [IsInExtremalBlowUpFamily]

end Papers.arxiv_2206_05162
