module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, Michael Levin, Jeremy Siegert,
   "Mardesic factorization theorem for asymptotic dimension", arXiv:2203.03274,
   https://arxiv.org/abs/2203.03274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Coarse.Invariance
public import PaperLib.Topology.Metrizable.ProductWeight
public import Papers.arxiv_2203_03274.Defs

/-!
# Exact Factorization from Coarsely Close Maps and the 4-Collection Split (`arXiv:2203.03274v1`)

This module formalizes Proposition 4.1 and the inductive cover-splitting
construction of Section 4 in Jerzy Dydak, Michael Levin, and Jeremy Siegert, *Mardesic
factorization theorem for asymptotic dimension* (`arXiv:2203.03274v1`), under standard Lean axioms:

1. **Exact factorization from coarsely close maps (Proposition 4.1, )**:
   given coarsely continuous maps $f : X \to Y$, $g : X \to Z$, and $h : Z \to Y$ such that $f$
   and $h \circ g$ are coarsely close, the graph subspace
   $Z' = \{(f(x), g(x)) \mid x \in X\} \subseteq Y \times Z$ yields an exact factorization
   $f = h' \circ g'$ through coarsely continuous maps $g' : X \to Z'$ and $h' : Z' \to Y$ with
   $\mathrm{asdim}(Z') \le \mathrm{asdim}(Z)$ and
   $w(Z') \le \max(\aleph_0, \max(w(Z), w(Y)))$ (and $w(Z') \le \max(w(Z), w(Y))$ whenever
   $w(Y)$ is infinite).
2. **Initial covers $\mathcal{F}^0_{ij}$ (`FactorizationSetup`, `exists_factorizationSetup`)**:
   construction of uniformly bounded covers $\mathcal{F}^Y_i$ of cardinality at most $w(Y)$
   refined by $f(\mathcal{F}^X_i)$ and the induced initial partitions $\mathcal{F}^0_{ij}$ of
   $\mathcal{F}^X_{ij}$.
3. **The 4-collection splitting operation (`splitSetBy`, `splitFamilyBy`, `splitStep`) and the
   diagonal family $\mathcal{F}^p_{ij}$ (`FactorizationSetup.Fp`)**:
   explicit construction of the four disjoint collections (intersecting
   $\mathbb{B}(b, (i+1)r_{p+i})$, contained in $H \in \mathcal{F}^p_{i+1, t}$,
   $(r_{i+1}/10)$-close to $H \in \mathcal{F}^p_{i+1, t}$, and remainder) together with their
   cardinality, disjointness, union, constituent-covering, and ball-restriction invariants.

## Main declarations

- `Papers.arxiv_2203_03274.factorizationGraph`,
  `Papers.arxiv_2203_03274.factorizationGraph_projLeft`,
  `Papers.arxiv_2203_03274.factorizationGraph_projRight`,
  `Papers.arxiv_2203_03274.factorizationGraph_projRight_isCoarseEmbedding`,
  `Papers.arxiv_2203_03274.factorization_of_coarselyClose_lift`,
  `Papers.arxiv_2203_03274.factorization_of_coarselyClose`.
- `Papers.arxiv_2203_03274.FactorizationSetup`,
  `Papers.arxiv_2203_03274.exists_factorizationSetup`.
- `Papers.arxiv_2203_03274.FactorizationSetup.splitSetBy`,
  `Papers.arxiv_2203_03274.FactorizationSetup.splitFamilyBy`,
  `Papers.arxiv_2203_03274.FactorizationSetup.splitStep`,
  `Papers.arxiv_2203_03274.FactorizationSetup.Fp`.
-/

@[expose] public section

namespace Papers.arxiv_2203_03274

open Set
open scoped Cardinal

universe u v w

section CoarselyCloseFactorization

/-- The graph image `{(f x, g x) | x : X} ⊆ Y × Z` used in Proposition 4.1. -/
def factorizationGraph {X : Type u} {Y : Type v} {Z : Type w} (f : X → Y) (g : X → Z) :
    Set (Y × Z) :=
  Set.range fun x : X ↦ (f x, g x)

/-- Canonical map `X → factorizationGraph f g` sending `x` to `(f x, g x)`. -/
def factorizationGraphMap {X : Type u} {Y : Type v} {Z : Type w} (f : X → Y) (g : X → Z) :
    X → factorizationGraph f g :=
  Set.rangeFactorization fun x : X ↦ (f x, g x)

/-- First coordinate projection `factorizationGraph f g → Y`. -/
def factorizationGraphProjLeft {X : Type u} {Y : Type v} {Z : Type w} (f : X → Y) (g : X → Z) :
    factorizationGraph f g → Y :=
  Prod.fst ∘ Subtype.val

/-- Second coordinate projection `factorizationGraph f g → Z`. -/
def factorizationGraphProjRight {X : Type u} {Y : Type v} {Z : Type w} (f : X → Y) (g : X → Z) :
    factorizationGraph f g → Z :=
  Prod.snd ∘ Subtype.val

/-- Exact factorization identity:
`factorizationGraphProjLeft f g ∘ factorizationGraphMap f g = f`. -/
@[simp]
theorem factorizationGraphProjLeft_comp_map {X : Type u} {Y : Type v} {Z : Type w}
    (f : X → Y) (g : X → Z) :
    factorizationGraphProjLeft f g ∘ factorizationGraphMap f g = f :=
  rfl

/-- `factorizationGraphMap f g` is coarsely continuous whenever `f` and `g` are. -/
theorem factorizationGraphMap_isCoarselyContinuous {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {f : X → Y} {g : X → Z}
    (hf : IsCoarselyContinuous f) (hg : IsCoarselyContinuous g) :
    IsCoarselyContinuous (factorizationGraphMap f g) := by
  rw [isCoarselyContinuous_def]
  intro D hD 𝒰 _ h𝒰
  obtain ⟨Sf, hSf₀, hSf⟩ := hf.isBoundedCover_image hD h𝒰
  obtain ⟨Sg, hSg₀, hSg⟩ := hg.isBoundedCover_image hD h𝒰
  refine ⟨max Sf Sg, le_max_of_le_left hSf₀, ?_⟩
  rw [Metric.isBoundedCover_def] at hSf hSg ⊢
  rintro _ ⟨U, hU, rfl⟩ _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  rw [Subtype.dist_eq, Prod.dist_eq]
  refine max_le ?_ ?_
  · exact le_trans (hSf (f '' U) (mem_image_of_mem (Set.image f) hU)
      (f x₁) (mem_image_of_mem f hx₁) (f x₂) (mem_image_of_mem f hx₂)) (le_max_left _ _)
  · exact le_trans (hSg (g '' U) (mem_image_of_mem (Set.image g) hU)
      (g x₁) (mem_image_of_mem g hx₁) (g x₂) (mem_image_of_mem g hx₂)) (le_max_right _ _)

/-- `factorizationGraphProjLeft f g` is coarsely continuous. -/
theorem factorizationGraphProjLeft_isCoarselyContinuous {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace Y] [MetricSpace Z] (f : X → Y) (g : X → Z) :
    IsCoarselyContinuous (factorizationGraphProjLeft f g) := by
  rw [isCoarselyContinuous_def]
  intro D hD 𝒰 _ h𝒰
  refine ⟨D, hD, ?_⟩
  rw [Metric.isBoundedCover_def] at h𝒰 ⊢
  rintro _ ⟨U, hU, rfl⟩ _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
  have h := h𝒰 U hU u₁ hu₁ u₂ hu₂
  rw [Subtype.dist_eq, Prod.dist_eq] at h
  exact le_trans (le_max_left _ _) h

/-- `factorizationGraphProjRight f g` is coarsely continuous. -/
theorem factorizationGraphProjRight_isCoarselyContinuous {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace Y] [MetricSpace Z] (f : X → Y) (g : X → Z) :
    IsCoarselyContinuous (factorizationGraphProjRight f g) := by
  rw [isCoarselyContinuous_def]
  intro D hD 𝒰 _ h𝒰
  refine ⟨D, hD, ?_⟩
  rw [Metric.isBoundedCover_def] at h𝒰 ⊢
  rintro _ ⟨U, hU, rfl⟩ _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
  have h := h𝒰 U hU u₁ hu₁ u₂ hu₂
  rw [Subtype.dist_eq, Prod.dist_eq] at h
  exact le_trans (le_max_right _ _) h

/-- When `h` is coarsely continuous and `f` is coarsely close to `h ∘ g`, the second projection
`factorizationGraphProjRight f g : factorizationGraph f g → Z` is a coarse embedding. -/
theorem factorizationGraphProjRight_isCoarseEmbedding {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace Y] [MetricSpace Z] {f : X → Y} {g : X → Z} {h : Z → Y}
    (hh : IsCoarselyContinuous h) (hclose : IsCoarselyClose f (h ∘ g)) :
    IsCoarseEmbedding (factorizationGraphProjRight f g) := by
  rw [isCoarseEmbedding_iff_preimage_isBounded]
  refine ⟨factorizationGraphProjRight_isCoarselyContinuous f g, fun D hD ℬ hℬ ↦ ?_⟩
  obtain ⟨Sh, hSh₀, hSh⟩ := hh.isBoundedCover_image hD hℬ
  obtain ⟨rc, hrc, hrc_bound⟩ := hclose
  refine ⟨max D (2 * rc + Sh), le_max_of_le_left hD, ?_⟩
  rw [Metric.isBoundedCover_def] at hℬ hSh ⊢
  rintro _ ⟨B, hB, rfl⟩ u₁ hu₁ u₂ hu₂
  obtain ⟨x₁, hx₁⟩ := u₁.2
  obtain ⟨x₂, hx₂⟩ := u₂.2
  have hu₁_fst : u₁.1.1 = f x₁ := (Prod.mk.inj hx₁).1.symm
  have hu₁_snd : u₁.1.2 = g x₁ := (Prod.mk.inj hx₁).2.symm
  have hu₂_fst : u₂.1.1 = f x₂ := (Prod.mk.inj hx₂).1.symm
  have hu₂_snd : u₂.1.2 = g x₂ := (Prod.mk.inj hx₂).2.symm
  have hgB₁ : g x₁ ∈ B := hu₁_snd ▸ hu₁
  have hgB₂ : g x₂ ∈ B := hu₂_snd ▸ hu₂
  have hd_g : dist (g x₁) (g x₂) ≤ D := hℬ B hB (g x₁) hgB₁ (g x₂) hgB₂
  have hd_hg : dist (h (g x₁)) (h (g x₂)) ≤ Sh :=
    hSh (h '' B) (mem_image_of_mem (Set.image h) hB) (h (g x₁)) (mem_image_of_mem h hgB₁)
      (h (g x₂)) (mem_image_of_mem h hgB₂)
  have hd_f : dist (f x₁) (f x₂) ≤ 2 * rc + Sh := by
    have h1 := hrc_bound x₁
    have h2 := hrc_bound x₂
    rw [Function.comp_apply] at h1 h2
    rw [dist_comm] at h2
    have htri := dist_triangle4 (f x₁) (h (g x₁)) (h (g x₂)) (f x₂)
    linarith
  rw [Subtype.dist_eq, Prod.dist_eq, hu₁_fst, hu₁_snd, hu₂_fst, hu₂_snd]
  exact max_le (le_trans hd_f (le_max_right _ _)) (le_trans hd_g (le_max_left _ _))

/-- Universe-polymorphic form of Proposition 4.1: if `f : X → Y`, `g : X → Z`,
and `h : Z → Y` are coarsely continuous and `f` is coarsely close to `h ∘ g`, then `f` factors
exactly through `Z' = factorizationGraph f g : Type (max v w)` with `asdim Z' ≤ asdim Z` and
topological weight bounded by `max ℵ₀ (max (lift w(Y)) (lift w(Z)))`. -/
theorem factorization_of_coarselyClose_lift {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {f : X → Y} {g : X → Z} {h : Z → Y}
    (hf : IsCoarselyContinuous f) (hg : IsCoarselyContinuous g) (hh : IsCoarselyContinuous h)
    (hclose : IsCoarselyClose f (h ∘ g)) :
    ∃ (Z' : Type (max v w)) (_ : MetricSpace Z') (g' : X → Z') (h' : Z' → Y),
      IsCoarselyContinuous g' ∧
      IsCoarselyContinuous h' ∧
      f = h' ∘ g' ∧
      @CoarseSpace.asymptoticDim Z' (CoarseSpace.ofPseudoMetricSpace Z') ≤
        @CoarseSpace.asymptoticDim Z (CoarseSpace.ofPseudoMetricSpace Z) ∧
      TopologicalSpace.topologicalWeight Z' ≤
        max Cardinal.aleph0
          (max (Cardinal.lift.{w} (TopologicalSpace.topologicalWeight Y))
            (Cardinal.lift.{v} (TopologicalSpace.topologicalWeight Z))) := by
  let Z' : Type (max v w) := factorizationGraph f g
  let g' : X → Z' := factorizationGraphMap f g
  let h' : Z' → Y := factorizationGraphProjLeft f g
  let π : Z' → Z := factorizationGraphProjRight f g
  have hπ_emb : IsCoarseEmbedding π := factorizationGraphProjRight_isCoarseEmbedding hh hclose
  refine ⟨Z', inferInstance, g', h',
    factorizationGraphMap_isCoarselyContinuous hf hg,
    factorizationGraphProjLeft_isCoarselyContinuous f g,
    (factorizationGraphProjLeft_comp_map f g).symm,
    @CoarseSpace.IsCoarseEmbedding.asymptoticDim_le Z' Z
      (CoarseSpace.ofPseudoMetricSpace Z') (CoarseSpace.ofPseudoMetricSpace Z) π
      (isCoarseEmbedding_iff.mp hπ_emb), ?_⟩
  have hw_sub : TopologicalSpace.topologicalWeight Z' ≤
      TopologicalSpace.topologicalWeight (Y × Z) := by
    simpa only [Cardinal.lift_id] using
      TopologicalSpace.topologicalWeight_le_of_isEmbedding_lift
        (Topology.IsEmbedding.subtypeVal (p := (· ∈ factorizationGraph f g)))
  exact hw_sub.trans (TopologicalSpace.topologicalWeight_prod_le_max_aleph0_lift Y Z)

/-- Same-universe Proposition 4.1: when `w(Y)` is infinite, `f` factors exactly
through `Z' : Type u` with `asdim Z' ≤ asdim Z` and `w(Z') ≤ max (w(Z)) (w(Y))`. -/
theorem factorization_of_coarselyClose {X Y Z : Type u}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {f : X → Y} {g : X → Z} {h : Z → Y}
    (hf : IsCoarselyContinuous f) (hg : IsCoarselyContinuous g) (hh : IsCoarselyContinuous h)
    (hclose : IsCoarselyClose f (h ∘ g))
    (hY_inf : Cardinal.aleph0 ≤ TopologicalSpace.topologicalWeight Y) :
    ∃ (Z' : Type u) (_ : MetricSpace Z') (g' : X → Z') (h' : Z' → Y),
      IsCoarselyContinuous g' ∧
      IsCoarselyContinuous h' ∧
      f = h' ∘ g' ∧
      @CoarseSpace.asymptoticDim Z' (CoarseSpace.ofPseudoMetricSpace Z') ≤
        @CoarseSpace.asymptoticDim Z (CoarseSpace.ofPseudoMetricSpace Z) ∧
      TopologicalSpace.topologicalWeight Z' ≤
        max (TopologicalSpace.topologicalWeight Z) (TopologicalSpace.topologicalWeight Y) := by
  obtain ⟨Z', instZ', g', h', hg', hh', hcomp, hasdim, hw⟩ :=
    factorization_of_coarselyClose_lift hf hg hh hclose
  rw [Cardinal.lift_id, Cardinal.lift_id] at hw
  have hmax : max Cardinal.aleph0
      (max (TopologicalSpace.topologicalWeight Y) (TopologicalSpace.topologicalWeight Z)) =
      max (TopologicalSpace.topologicalWeight Z) (TopologicalSpace.topologicalWeight Y) := by
    rw [max_comm (TopologicalSpace.topologicalWeight Y) (TopologicalSpace.topologicalWeight Z),
      max_eq_right (le_trans hY_inf (le_max_right _ _))]
  exact ⟨Z', instZ', g', h', hg', hh', hcomp, hasdim, hw.trans_eq hmax⟩

end CoarselyCloseFactorization

section InitialCoversAndSplit

/-- Initial data for the Section 4 inductive splitting construction on a coarsely continuous map
`f : X → Y` from a pointed space `(X, b)` with `asdim X ≤ n` into a space `Y` of infinite
topological weight. -/
structure FactorizationSetup {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (n : ℕ) where
  /-- Chosen basepoint of `X`. -/
  b : X
  /-- Infinite topological weight assumption on `Y`. -/
  hY_inf : Cardinal.aleph0 ≤ TopologicalSpace.topologicalWeight Y
  /-- Witnessing sequence of `(n + 1)`-colored covers of `X`. -/
  ℱX : ℕ → Fin (n + 1) → Set (Set X)
  /-- Upper diameter bounds for `ℱX`. -/
  R : ℕ → ℝ
  /-- Lebesgue numbers and disjointness scales for `ℱX`. -/
  r : ℕ → ℝ
  /-- Witnessing property of `(ℱX, R, r)`. -/
  hW : WitnessesAsymptoticDimLE n ℱX R r
  /-- Uniformly bounded covers `ℱY i` of `Y` of cardinality at most `w(Y)`. -/
  ℱY : ℕ → Set (Set Y)
  /-- Each `ℱY i` covers `Y`. -/
  hℱY_cov : ∀ i : ℕ, Metric.IsCoverFamily (ℱY i)
  /-- Each `ℱY i` is uniformly bounded in `Y`. -/
  hℱY_bdd : ∀ i : ℕ, ∃ D ≥ (0 : ℝ), Metric.IsBoundedCover D (ℱY i)
  /-- `f '' (⋃ j, ℱX i j)` refines `ℱY i`. -/
  hℱY_ref : ∀ i : ℕ, Metric.CoverRefines ((Set.image f) '' (⋃ j, ℱX i j)) (ℱY i)
  /-- Cardinality bound `#(ℱY i) ≤ w(Y)`. -/
  hℱY_card : ∀ i : ℕ, #(ℱY i) ≤ TopologicalSpace.topologicalWeight Y
  /-- Initial partitions `F0 i j` of `ℱX i j` pulled back from `ℱY i`. -/
  F0 : ℕ → Fin (n + 1) → Set (Set X)
  /-- Cardinality bound `#(F0 i j) ≤ w(Y)` (with universe lifts). -/
  hF0_card : ∀ i j,
    Cardinal.lift.{v} #(F0 i j) ≤ Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y)
  /-- Pairwise disjointness of `F0 i j`. -/
  hF0_disj : ∀ i j, (F0 i j).Pairwise Disjoint
  /-- Every member of `F0 i j` is a union of members of `ℱX i j`. -/
  hF0_union : ∀ i j, ∀ A ∈ F0 i j, ∃ 𝒮 ⊆ ℱX i j, A = ⋃₀ 𝒮
  /-- Every member of `ℱX i j` is contained in some member of `F0 i j`. -/
  hF0_cov : ∀ i j, ∀ F ∈ ℱX i j, ∃ A ∈ F0 i j, F ⊆ A
  /-- `f '' (F0 i j)` refines `ℱY i`. -/
  hF0_ref : ∀ i j, Metric.CoverRefines ((Set.image f) '' (F0 i j)) (ℱY i)

/-- Existence of `FactorizationSetup f n` whenever `f : X → Y` is coarsely continuous, `b : X`,
`w(Y)` is infinite, and `asdim X ≤ n`. -/
theorem exists_factorizationSetup {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsCoarselyContinuous f) (b : X)
    (hY_inf : Cardinal.aleph0 ≤ TopologicalSpace.topologicalWeight Y)
    {n : ℕ} (hX : HasAsdimLE n X) :
    Nonempty (FactorizationSetup f n) := by
  classical
  obtain ⟨ℱX, R, r, hW⟩ := exists_witnessing_sequence (hasAsdimLE_iff_hasAsymptoticDimLE.mp hX)
  obtain ⟨ℬ, hℬ, hℬcard⟩ := TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight Y
  have hex_ball : ∀ y : Y, ∃ B ∈ ℬ, y ∈ B ∧ B ⊆ Metric.ball y (1 / 2) := fun y ↦
    hℬ.exists_subset_of_mem_open (Metric.mem_ball_self (by norm_num)) Metric.isOpen_ball
  choose ballB hballB_mem hballB_in hballB_sub using hex_ball
  let 𝒰Y : Set (Set Y) := Set.range ballB
  have h𝒰Y_sub : 𝒰Y ⊆ ℬ := by
    rintro _ ⟨y, rfl⟩
    exact hballB_mem y
  have h𝒰Y_card : #𝒰Y ≤ TopologicalSpace.topologicalWeight Y :=
    (Cardinal.mk_le_mk_of_subset h𝒰Y_sub).trans_eq hℬcard
  have h𝒰Y_diam : Metric.IsBoundedCover 1 𝒰Y := by
    rintro _ ⟨y, rfl⟩ y₁ hy₁ y₂ hy₂
    have h1 : dist y₁ y < 1 / 2 := Metric.mem_ball.mp (hballB_sub y hy₁)
    have h2 : dist y₂ y < 1 / 2 := Metric.mem_ball.mp (hballB_sub y hy₂)
    rw [dist_comm] at h2
    linarith [dist_triangle y₁ y y₂]
  have himg_bdd : ∀ i : ℕ, ∃ S ≥ (0 : ℝ),
      Metric.IsBoundedCover S ((Set.image f) '' (⋃ j, ℱX i j)) := fun i ↦
    hf.isBoundedCover_image (hW.R_pos i).le (hW.isBoundedCover_iUnion i)
  choose S hS₀ hSbdd using himg_bdd
  let starF : ℕ → Set Y → Set Y := fun i U ↦
    U ∪ ⋃₀ {W ∈ (Set.image f) '' (⋃ j, ℱX i j) | (U ∩ W).Nonempty}
  let ℱY : ℕ → Set (Set Y) := fun i ↦ (starF i) '' 𝒰Y
  have hℱY_cov : ∀ i : ℕ, Metric.IsCoverFamily (ℱY i) := fun i y ↦
    ⟨starF i (ballB y), mem_image_of_mem _ ⟨y, rfl⟩, subset_union_left (hballB_in y)⟩
  have hℱY_bdd : ∀ i : ℕ, ∃ D ≥ (0 : ℝ), Metric.IsBoundedCover D (ℱY i) := by
    intro i
    refine ⟨2 * S i + 1, by linarith [hS₀ i], ?_⟩
    rintro _ ⟨U, hU, rfl⟩ y₁ hy₁ y₂ hy₂
    have hU_rad : ∀ z ∈ starF i U, ∃ u ∈ U, dist z u ≤ S i := by
      intro z hz
      rcases hz with hzU | ⟨W, ⟨hWimg, u, huU, huW⟩, hzW⟩
      · exact ⟨z, hzU, by simp [hS₀ i]⟩
      · exact ⟨u, huU, (Metric.isBoundedCover_def _ _).mp (hSbdd i) W hWimg z hzW u huW⟩
    obtain ⟨u₁, hu₁, hzu₁⟩ := hU_rad y₁ hy₁
    obtain ⟨u₂, hu₂, hzu₂⟩ := hU_rad y₂ hy₂
    have hu12 : dist u₁ u₂ ≤ 1 := (Metric.isBoundedCover_def _ _).mp h𝒰Y_diam U hU u₁ hu₁ u₂ hu₂
    have htri := dist_triangle4 y₁ u₁ u₂ y₂
    rw [dist_comm u₂ y₂] at htri
    linarith
  have hℱY_ref : ∀ i : ℕ, Metric.CoverRefines ((Set.image f) '' (⋃ j, ℱX i j)) (ℱY i) := by
    intro i
    rintro _ ⟨F, hF, rfl⟩
    by_cases hFne : F.Nonempty
    · rcases hFne with ⟨x₀, hx₀⟩
      refine ⟨starF i (ballB (f x₀)), mem_image_of_mem _ ⟨f x₀, rfl⟩, fun y hy ↦ ?_⟩
      exact Or.inr (mem_sUnion.mpr ⟨f '' F, ⟨mem_image_of_mem (Set.image f) hF,
        ⟨f x₀, hballB_in (f x₀), mem_image_of_mem f hx₀⟩⟩, hy⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      subst hFne
      exact ⟨starF i (ballB (f b)), mem_image_of_mem _ ⟨f b, rfl⟩, by simp⟩
  have hℱY_card : ∀ i : ℕ, #(ℱY i) ≤ TopologicalSpace.topologicalWeight Y := fun i ↦
    Cardinal.mk_image_le.trans h𝒰Y_card
  have hex_assign : ∀ (i : ℕ) (j : Fin (n + 1)) (F : ↥(ℱX i j)),
      ∃ W ∈ ℱY i, f '' (F : Set X) ⊆ W := fun i j F ↦
    (Metric.coverRefines_def _ _).mp (hℱY_ref i) (f '' F.1)
      (mem_image_of_mem (Set.image f) (mem_iUnion.mpr ⟨j, F.2⟩))
  choose assign hassign_mem hassign_sub using hex_assign
  let groupSet : ∀ (i : ℕ) (j : Fin (n + 1)), ↥(ℱY i) → Set X := fun i j W ↦
    ⋃ (F : ↥(ℱX i j)) (_ : assign i j F = W.1), (F : Set X)
  let F0 : ℕ → Fin (n + 1) → Set (Set X) := fun i j ↦ Set.range (groupSet i j)
  refine ⟨⟨b, hY_inf, ℱX, R, r, hW, ℱY, hℱY_cov, hℱY_bdd, hℱY_ref, hℱY_card, F0,
    fun i j ↦ Cardinal.mk_range_le_lift.trans (Cardinal.lift_le.mpr (hℱY_card i)),
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j F hF ↦ ?_, fun i j ↦ ?_⟩⟩
  · rintro _ ⟨W₁, rfl⟩ _ ⟨W₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_iUnion₂.mp hx₁ with ⟨F₁, hF₁W, hxF₁⟩
    rcases mem_iUnion₂.mp hx₂ with ⟨F₂, hF₂W, hxF₂⟩
    have hF12 : F₁ = F₂ := by
      by_contra hFne
      have hgt := (Metric.isScaleDisjointFamily_iff.mp (hW.isScaleDisjointFamily i j))
        F₁.2 F₂.2 (fun h ↦ hFne (Subtype.ext h)) x hxF₁ x hxF₂
      rw [dist_self] at hgt
      exact (hW.r_pos i).not_gt hgt
    apply hne
    congr 1
    apply Subtype.ext
    rw [← hF₁W, ← hF₂W, hF12]
  · rintro _ ⟨W, rfl⟩
    refine ⟨{F ∈ ℱX i j | ∃ hF : F ∈ ℱX i j, assign i j ⟨F, hF⟩ = W.1},
      fun _ h ↦ h.1, ?_⟩
    ext x
    simp only [groupSet, mem_iUnion, mem_sUnion, mem_ofPred_eq, Subtype.exists, exists_prop]
    exact ⟨fun ⟨F, hF, hW, hx⟩ ↦ ⟨F, ⟨hF, hF, hW⟩, hx⟩,
      fun ⟨F, ⟨_, hF, hW⟩, hx⟩ ↦ ⟨F, hF, hW, hx⟩⟩
  · let W : ↥(ℱY i) := ⟨assign i j ⟨F, hF⟩, hassign_mem i j ⟨F, hF⟩⟩
    refine ⟨groupSet i j W, mem_range_self W, fun x hx ↦ ?_⟩
    exact mem_iUnion₂.mpr ⟨⟨F, hF⟩, rfl, hx⟩
  · rintro _ ⟨_, ⟨W, rfl⟩, rfl⟩
    refine ⟨W.1, W.2, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rcases mem_iUnion₂.mp hx with ⟨F, hFW, hxF⟩
    exact hFW ▸ hassign_sub i j F (mem_image_of_mem f hxF)

namespace FactorizationSetup

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
variable {f : X → Y} {n : ℕ} (S : FactorizationSetup f n)

/-- Given a family `ℋ : Set (Set X)` (intended to be `Fp p (i + 1) t`), `splitSetBy S p i j ℋ A`
splits a set `A` into the four disjoint collections of Section 4:
1. the union of constituents `F ∈ S.ℱX i j` of `A` meeting
   `Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))`;
2. for each `H ∈ ℋ`, the union of remaining constituents contained in `H`;
3. for each `H ∈ ℋ`, the union of remaining constituents not contained in any `H' ∈ ℋ` that are
   `(S.r (i + 1) / 10)`-close to `H`;
4. the union of all other constituents of `A`. -/
noncomputable def splitSetBy (p i : ℕ) (j : Fin (n + 1)) (ℋ : Set (Set X)) (A : Set X) :
    Set (Set X) :=
  let ρ : ℝ := ((i : ℝ) + 1) * S.r (p + i)
  let δ : ℝ := S.r (i + 1) / 10
  let 𝒜 : Set (Set X) := {F ∈ S.ℱX i j | F ⊆ A}
  let 𝒜₁ : Set (Set X) := {F ∈ 𝒜 | (Metric.closedBall S.b ρ ∩ F).Nonempty}
  let 𝒜₂ : Set X → Set (Set X) := fun H ↦ {F ∈ 𝒜 \ 𝒜₁ | F ⊆ H}
  let 𝒜₃ : Set X → Set (Set X) := fun H ↦
    {F ∈ 𝒜 \ 𝒜₁ | (∀ H' ∈ ℋ, ¬ F ⊆ H') ∧ IsRClose F H δ}
  let 𝒜₄ : Set (Set X) := {F ∈ 𝒜 \ 𝒜₁ | ∀ H ∈ ℋ, ¬ F ⊆ H ∧ ¬ IsRClose F H δ}
  ({⋃₀ 𝒜₁} : Set (Set X)) ∪
    (Set.range fun H : ↥ℋ ↦ ⋃₀ (𝒜₂ H.1)) ∪
    (Set.range fun H : ↥ℋ ↦ ⋃₀ (𝒜₃ H.1)) ∪
    ({⋃₀ 𝒜₄} : Set (Set X))

/-- Definitional unfolding of `splitSetBy`. -/
theorem splitSetBy_def (p i : ℕ) (j : Fin (n + 1)) (ℋ : Set (Set X)) (A : Set X) :
    S.splitSetBy p i j ℋ A =
      let ρ : ℝ := ((i : ℝ) + 1) * S.r (p + i)
      let δ : ℝ := S.r (i + 1) / 10
      let 𝒜 : Set (Set X) := {F ∈ S.ℱX i j | F ⊆ A}
      let 𝒜₁ : Set (Set X) := {F ∈ 𝒜 | (Metric.closedBall S.b ρ ∩ F).Nonempty}
      let 𝒜₂ : Set X → Set (Set X) := fun H ↦ {F ∈ 𝒜 \ 𝒜₁ | F ⊆ H}
      let 𝒜₃ : Set X → Set (Set X) := fun H ↦
        {F ∈ 𝒜 \ 𝒜₁ | (∀ H' ∈ ℋ, ¬ F ⊆ H') ∧ IsRClose F H δ}
      let 𝒜₄ : Set (Set X) := {F ∈ 𝒜 \ 𝒜₁ | ∀ H ∈ ℋ, ¬ F ⊆ H ∧ ¬ IsRClose F H δ}
      ({⋃₀ 𝒜₁} : Set (Set X)) ∪
        (Set.range fun H : ↥ℋ ↦ ⋃₀ (𝒜₂ H.1)) ∪
        (Set.range fun H : ↥ℋ ↦ ⋃₀ (𝒜₃ H.1)) ∪
        ({⋃₀ 𝒜₄} : Set (Set X)) := rfl

/-- Cardinality bound for `splitSetBy`: `#(splitSetBy ...) ≤ 1 + #ℋ + #ℋ + 1`. -/
theorem splitSetBy_card_le (p i : ℕ) (j : Fin (n + 1)) (ℋ : Set (Set X)) (A : Set X) :
    #(S.splitSetBy p i j ℋ A) ≤ 1 + #ℋ + #ℋ + 1 := by
  rw [splitSetBy_def]
  dsimp only
  calc Cardinal.mk ((({⋃₀ _} : Set (Set X)) ∪ (Set.range fun H : ↥ℋ ↦ ⋃₀ _) ∪
          (Set.range fun H : ↥ℋ ↦ ⋃₀ _) ∪ ({⋃₀ _} : Set (Set X))) : Set (Set X))
      ≤ Cardinal.mk ((({⋃₀ _} : Set (Set X)) ∪ (Set.range fun H : ↥ℋ ↦ ⋃₀ _) ∪
          (Set.range fun H : ↥ℋ ↦ ⋃₀ _)) : Set (Set X)) +
          Cardinal.mk (({⋃₀ _} : Set (Set X))) :=
        Cardinal.mk_union_le _ _
    _ ≤ (Cardinal.mk ((({⋃₀ _} : Set (Set X)) ∪ (Set.range fun H : ↥ℋ ↦ ⋃₀ _)) : Set (Set X)) +
          Cardinal.mk (Set.range fun H : ↥ℋ ↦ ⋃₀ _)) + 1 := by
        rw [Cardinal.mk_singleton]
        exact add_le_add (Cardinal.mk_union_le _ _) le_rfl
    _ ≤ (Cardinal.mk (({⋃₀ _} : Set (Set X))) + Cardinal.mk (Set.range fun H : ↥ℋ ↦ ⋃₀ _) +
          Cardinal.mk (Set.range fun H : ↥ℋ ↦ ⋃₀ _)) + 1 :=
        add_le_add (add_le_add (Cardinal.mk_union_le _ _) le_rfl) le_rfl
    _ ≤ 1 + #ℋ + #ℋ + 1 := by
        rw [Cardinal.mk_singleton]
        exact add_le_add
          (add_le_add (add_le_add le_rfl Cardinal.mk_range_le) Cardinal.mk_range_le) le_rfl

/-- Every member of `splitSetBy S p i j ℋ A` is a union of elements of `S.ℱX i j` contained in
`A`. -/
theorem splitSetBy_isUnion (p i : ℕ) (j : Fin (n + 1)) (ℋ : Set (Set X)) (A : Set X)
    {E : Set X} (hE : E ∈ S.splitSetBy p i j ℋ A) :
    ∃ 𝒮 ⊆ {F ∈ S.ℱX i j | F ⊆ A}, E = ⋃₀ 𝒮 := by
  let ρ : ℝ := ((i : ℝ) + 1) * S.r (p + i)
  let δ : ℝ := S.r (i + 1) / 10
  let 𝒜 : Set (Set X) := {F ∈ S.ℱX i j | F ⊆ A}
  let 𝒜₁ : Set (Set X) := {F ∈ 𝒜 | (Metric.closedBall S.b ρ ∩ F).Nonempty}
  let 𝒜₂ : Set X → Set (Set X) := fun H ↦ {F ∈ 𝒜 \ 𝒜₁ | F ⊆ H}
  let 𝒜₃ : Set X → Set (Set X) := fun H ↦
    {F ∈ 𝒜 \ 𝒜₁ | (∀ H' ∈ ℋ, ¬ F ⊆ H') ∧ IsRClose F H δ}
  let 𝒜₄ : Set (Set X) := {F ∈ 𝒜 \ 𝒜₁ | ∀ H ∈ ℋ, ¬ F ⊆ H ∧ ¬ IsRClose F H δ}
  dsimp only [splitSetBy] at hE
  rcases hE with ((h1 | ⟨H, rfl⟩) | ⟨H, rfl⟩) | h4
  · rw [mem_singleton_iff] at h1
    exact ⟨𝒜₁, fun _ h ↦ h.1, h1⟩
  · exact ⟨𝒜₂ H.1, fun _ h ↦ h.1.1, rfl⟩
  · exact ⟨𝒜₃ H.1, fun _ h ↦ h.1.1, rfl⟩
  · rw [mem_singleton_iff] at h4
    exact ⟨𝒜₄, fun _ h ↦ h.1.1, h4⟩

/-- When `ℋ` is `S.r (i + 1)`-disjoint, the sets in `splitSetBy S p i j ℋ A` are pairwise
disjoint. -/
theorem splitSetBy_pairwiseDisjoint (p i : ℕ) (j : Fin (n + 1)) {ℋ : Set (Set X)}
    (hℋ_disj : Metric.IsScaleDisjointFamily (S.r (i + 1)) ℋ) (A : Set X) :
    (S.splitSetBy p i j ℋ A).Pairwise Disjoint := by
  have hℱ_disj : (S.ℱX i j).Pairwise Disjoint := by
    intro F₁ hF₁ F₂ hF₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hgt := (Metric.isScaleDisjointFamily_iff.mp (S.hW.isScaleDisjointFamily i j))
      hF₁ hF₂ hne x hx₁ x hx₂
    rw [dist_self] at hgt
    exact (S.hW.r_pos i).not_gt hgt
  have hℋ_pw : ℋ.Pairwise Disjoint := by
    intro H₁ hH₁ H₂ hH₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hgt := (Metric.isScaleDisjointFamily_iff.mp hℋ_disj) hH₁ hH₂ hne x hx₁ x hx₂
    rw [dist_self] at hgt
    exact (S.hW.r_pos (i + 1)).not_gt hgt
  intro E₁ hE₁ E₂ hE₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  dsimp only [splitSetBy] at hE₁ hE₂
  rcases hE₁ with ((hE₁ | ⟨H₁, rfl⟩) | ⟨H₁, rfl⟩) | hE₁
  · rw [mem_singleton_iff] at hE₁; subst hE₁
    rcases mem_sUnion.mp hx₁ with ⟨F₁, hF₁, hxF₁⟩
    rcases hE₂ with ((hE₂ | ⟨H₂, rfl⟩) | ⟨H₂, rfl⟩) | hE₂
    · rw [mem_singleton_iff] at hE₂; exact hne hE₂.symm
    · rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact hF₂.1.2 hF₁
    · rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact hF₂.1.2 hF₁
    · rw [mem_singleton_iff] at hE₂; subst hE₂
      rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact hF₂.1.2 hF₁
  · rcases mem_sUnion.mp hx₁ with ⟨F₁, hF₁, hxF₁⟩
    rcases hE₂ with ((hE₂ | ⟨H₂, rfl⟩) | ⟨H₂, rfl⟩) | hE₂
    · rw [mem_singleton_iff] at hE₂; subst hE₂
      rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact hF₁.1.2 hF₂
    · rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12
      have hH12 : H₁ = H₂ := by
        apply Subtype.ext
        by_contra hHne
        exact Set.disjoint_left.mp (hℋ_pw H₁.2 H₂.2 hHne) (hF₁.2 hxF₁) (hF₂.2 hxF₂)
      apply hne; rw [hH12]
    · rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact hF₂.2.1 H₁.1 H₁.2 hF₁.2
    · rw [mem_singleton_iff] at hE₂; subst hE₂
      rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact (hF₂.2 H₁.1 H₁.2).1 hF₁.2
  · rcases mem_sUnion.mp hx₁ with ⟨F₁, hF₁, hxF₁⟩
    rcases hE₂ with ((hE₂ | ⟨H₂, rfl⟩) | ⟨H₂, rfl⟩) | hE₂
    · rw [mem_singleton_iff] at hE₂; subst hE₂
      rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact hF₁.1.2 hF₂
    · rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact hF₁.2.1 H₂.1 H₂.2 hF₂.2
    · rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12
      have hH12 : H₁ = H₂ := by
        apply Subtype.ext
        by_contra hHne
        obtain ⟨y₁, hy₁, hxy₁⟩ := hF₁.2.2 hxF₁
        obtain ⟨y₂, hy₂, hxy₂⟩ := hF₂.2.2 hxF₂
        have hgt := (Metric.isScaleDisjointFamily_iff.mp hℋ_disj) H₁.2 H₂.2 hHne y₁ hy₁ y₂ hy₂
        have hr_pos := S.hW.r_pos (i + 1)
        have htri : dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
        rw [dist_comm y₁ x] at htri
        linarith
      apply hne; rw [hH12]
    · rw [mem_singleton_iff] at hE₂; subst hE₂
      rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact (hF₂.2 H₁.1 H₁.2).2 hF₁.2.2
  · rw [mem_singleton_iff] at hE₁; subst hE₁
    rcases mem_sUnion.mp hx₁ with ⟨F₁, hF₁, hxF₁⟩
    rcases hE₂ with ((hE₂ | ⟨H₂, rfl⟩) | ⟨H₂, rfl⟩) | hE₂
    · rw [mem_singleton_iff] at hE₂; subst hE₂
      rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact hF₁.1.2 hF₂
    · rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact (hF₁.2 H₂.1 H₂.2).1 hF₂.2
    · rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
      have hF12 : F₁ = F₂ := by
        by_contra hFne
        exact Set.disjoint_left.mp (hℱ_disj hF₁.1.1.1 hF₂.1.1.1 hFne) hxF₁ hxF₂
      subst hF12; exact (hF₁.2 H₂.1 H₂.2).2 hF₂.2.2
    · rw [mem_singleton_iff] at hE₂; exact hne hE₂.symm

/-- Every constituent `F ∈ S.ℱX i j` with `F ⊆ A` is contained in some member of
`splitSetBy S p i j ℋ A`. -/
theorem splitSetBy_covers (p i : ℕ) (j : Fin (n + 1)) (ℋ : Set (Set X)) (A : Set X)
    {F : Set X} (hF : F ∈ S.ℱX i j) (hFA : F ⊆ A) :
    ∃ E ∈ S.splitSetBy p i j ℋ A, F ⊆ E := by
  classical
  let ρ : ℝ := ((i : ℝ) + 1) * S.r (p + i)
  let δ : ℝ := S.r (i + 1) / 10
  dsimp only [splitSetBy]
  by_cases h1 : (Metric.closedBall S.b ρ ∩ F).Nonempty
  · exact ⟨_, Or.inl (Or.inl (Or.inl (mem_singleton _))),
      subset_sUnion_of_mem ⟨⟨hF, hFA⟩, h1⟩⟩
  · have hnot1 : F ∉ {F ∈ {F ∈ S.ℱX i j | F ⊆ A} | (Metric.closedBall S.b ρ ∩ F).Nonempty} :=
      fun h ↦ h1 h.2
    by_cases h2 : ∃ H : ↥ℋ, F ⊆ H.1
    · rcases h2 with ⟨H, hFH⟩
      exact ⟨_, Or.inl (Or.inl (Or.inr (mem_range_self H))),
        subset_sUnion_of_mem ⟨⟨⟨hF, hFA⟩, hnot1⟩, hFH⟩⟩
    · push Not at h2
      by_cases h3 : ∃ H : ↥ℋ, IsRClose F H.1 δ
      · rcases h3 with ⟨H, hFclose⟩
        refine ⟨_, Or.inl (Or.inr (mem_range_self H)),
          subset_sUnion_of_mem ⟨⟨⟨hF, hFA⟩, hnot1⟩, ⟨fun H' hH' ↦ h2 ⟨H', hH'⟩, hFclose⟩⟩⟩
      · push Not at h3
        refine ⟨_, Or.inr (mem_singleton _),
          subset_sUnion_of_mem ⟨⟨⟨hF, hFA⟩, hnot1⟩, fun H hH ↦ ⟨h2 ⟨H, hH⟩, h3 ⟨H, hH⟩⟩⟩⟩

/-- Restricting `splitSetBy S p i j ℋ A` to
`B := Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))` agrees with `A ∩ B` whenever `A` is a
union of elements of `S.ℱX i j`. -/
theorem splitSetBy_ball_eq (p i : ℕ) (j : Fin (n + 1)) (ℋ : Set (Set X)) {A : Set X}
    (hA : ∃ 𝒮 ⊆ S.ℱX i j, A = ⋃₀ 𝒮) :
    let B := Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))
    (A ∩ B).Nonempty →
      ∃ E ∈ S.splitSetBy p i j ℋ A, E ∩ B = A ∩ B := by
  intro B _
  obtain ⟨𝒮, h𝒮, rfl⟩ := hA
  dsimp only [splitSetBy]
  refine ⟨_, Or.inl (Or.inl (Or.inl (mem_singleton _))), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_sUnion]
  refine ⟨fun ⟨⟨F, ⟨⟨_, hFA⟩, _⟩, hxF⟩, hxB⟩ ↦ ⟨hFA hxF, hxB⟩,
    fun ⟨⟨F, hF𝒮, hxF⟩, hxB⟩ ↦ ?_⟩
  exact ⟨⟨F, ⟨⟨h𝒮 hF𝒮, subset_sUnion_of_mem hF𝒮⟩, ⟨x, hxB, hxF⟩⟩, hxF⟩, hxB⟩

/-- Split an entire family `𝒢 : Set (Set X)` by `ℋ`. -/
noncomputable def splitFamilyBy (p i : ℕ) (j : Fin (n + 1)) (ℋ : Set (Set X)) (𝒢 : Set (Set X)) :
    Set (Set X) :=
  ⋃ A ∈ 𝒢, S.splitSetBy p i j ℋ A

/-- One full inductive step from `Fp p i` and `Fp p (i + 1)` to `Fp (p + 1) i`, obtained by
splitting sequentially by `Fp p (i + 1) t` for `t = 0, 1, ..., n`. -/
noncomputable def splitStep (p i : ℕ) (𝒢_prev : Fin (n + 1) → Set (Set X))
    (ℋ_next : Fin (n + 1) → Set (Set X)) (j : Fin (n + 1)) : Set (Set X) :=
  Fin.foldl (n + 1) (fun acc t ↦ S.splitFamilyBy p i j (ℋ_next t) acc) (𝒢_prev j)

/-- Definitional unfolding of `splitStep`. -/
theorem splitStep_def (p i : ℕ) (𝒢_prev : Fin (n + 1) → Set (Set X))
    (ℋ_next : Fin (n + 1) → Set (Set X)) (j : Fin (n + 1)) :
    S.splitStep p i 𝒢_prev ℋ_next j =
      Fin.foldl (n + 1) (fun acc t ↦ S.splitFamilyBy p i j (ℋ_next t) acc) (𝒢_prev j) := rfl

/-- The inductively constructed sequence of `(n + 1)`-colored covers `Fp p i j` (`p, i : ℕ`,
`j : Fin (n + 1)`) of Section 4. -/
noncomputable def Fp (S : FactorizationSetup f n) : ℕ → ℕ → Fin (n + 1) → Set (Set X)
  | 0, i => S.F0 i
  | p + 1, i => S.splitStep p i (Fp S p i) (Fp S p (i + 1))

/-- Base case `p = 0`: `S.Fp 0 i = S.F0 i`. -/
theorem Fp_zero (i : ℕ) : S.Fp 0 i = S.F0 i :=
  rfl

/-- Inductive step `p + 1`: `S.Fp (p + 1) i = S.splitStep p i (S.Fp p i) (S.Fp p (i + 1))`. -/
theorem Fp_succ (p i : ℕ) :
    S.Fp (p + 1) i = S.splitStep p i (S.Fp p i) (S.Fp p (i + 1)) :=
  rfl

end FactorizationSetup

end InitialCoversAndSplit

end Papers.arxiv_2203_03274
