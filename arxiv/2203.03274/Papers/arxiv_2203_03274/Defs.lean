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

public import PaperLib.Topology.Coarse.AsymptoticDimension
public import PaperLib.Topology.Coarse.Maps
public import PaperLib.Topology.Coarse.MetricCover
public import PaperLib.Topology.Metrizable.CardinalInvariants

/-!
# Coarse Definitions, Star Separation, and Witnessing Sequences (`arXiv:2203.03274v1`)

This module formalizes the Section 1 metric coarse definitions and their exact equivalences with
canonical `PaperLib` coarse structures, together with the Section 2 cover-theoretic machinery
(stars, separation, $r$-closeness, Lebesgue colorings, and witnessing and defining sequences) from
Jerzy Dydak, Michael Levin, and Jeremy Siegert, *Mardesic factorization theorem for asymptotic
dimension* (`arXiv:2203.03274v1`), proved under standard Lean axioms.

## Indexing convention

In the source paper, sequences of covers $(\mathcal{F}_i)$ are indexed over $1, 2, 3, \dots$. In
Lean `0`-based indexing `i : ℕ`, index `i` corresponds to $i_{\text{paper}} = i + 1 \ge 1$, so the
growth condition $r_{i+1} > (100 i + 1) R_i$ is written
`(100 * ((i : ℝ) + 1) + 1) * R i < r (i + 1)`, and separating points by $\mathcal{F}_1$ is
expressed at `i = 0`.

## Main declarations

- **Section 1 definitions and bridges**:
  - `Papers.arxiv_2203_03274.IsCoarselyContinuous` and
    `Papers.arxiv_2203_03274.isCoarselyContinuous_iff_isBornologous`;
  - `Papers.arxiv_2203_03274.IsCoarselyClose` and
    `Papers.arxiv_2203_03274.isCoarselyClose_iff`;
  - `Papers.arxiv_2203_03274.IsCoarseEquiv`,
    `Papers.arxiv_2203_03274.isCoarseEquiv_iff`,
    `Papers.arxiv_2203_03274.IsCoarseEmbedding`,
    `Papers.arxiv_2203_03274.isCoarseEmbedding_iff`,
    `Papers.arxiv_2203_03274.isCoarseEmbedding_iff_preimage_isBoundedCover`;
  - `Papers.arxiv_2203_03274.HasAsdimLE` and
    `Papers.arxiv_2203_03274.hasAsdimLE_iff_hasAsymptoticDimLE`.
- **Section 2 stars, separation, $r$-closeness, and Lebesgue colorings**:
  - `Papers.arxiv_2203_03274.starSet`, `Papers.arxiv_2203_03274.starCover`,
    `Papers.arxiv_2203_03274.Separates`, `Papers.arxiv_2203_03274.IsRClose`;
  - `Papers.arxiv_2203_03274.exists_lebesgue_coloring`,
    `Papers.arxiv_2203_03274.exists_lebesgue_coloring_pointed`.
- **Section 2 witnessing and defining sequences**:
  - `Papers.arxiv_2203_03274.WitnessesAsymptoticDimLE`,
    `Papers.arxiv_2203_03274.RespectsBasepoint`,
    `Papers.arxiv_2203_03274.DefinesAsymptoticDimLE`,
    `Papers.arxiv_2203_03274.SeparatesPoints`;
  - `Papers.arxiv_2203_03274.exists_witnessing_sequence`,
    `Papers.arxiv_2203_03274.exists_witnessing_sequence_pointed`,
    `Papers.arxiv_2203_03274.definesAsymptoticDimLE_of_two_mul`,
    `Papers.arxiv_2203_03274.WitnessesAsymptoticDimLE.definesAsymptoticDimLE`.
-/

@[expose] public section

namespace Papers.arxiv_2203_03274

open Set
open scoped Cardinal

section CoarseDefinitions

private lemma isCoverFamily_pairBounded {X : Type*} [PseudoMetricSpace X] {D : ℝ} (hD : 0 ≤ D) :
    Metric.IsCoverFamily {U : Set X | ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D} := by
  rw [Metric.isCoverFamily_def]
  intro x
  refine ⟨{x}, fun a ha b hb ↦ ?_, mem_singleton x⟩
  rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb, dist_self]
  exact hD

private lemma isBoundedCover_pairBounded {X : Type*} [PseudoMetricSpace X] (D : ℝ) :
    Metric.IsBoundedCover D {U : Set X | ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D} := by
  rw [Metric.isBoundedCover_def]
  exact fun _ hU ↦ hU

private lemma pair_mem_pairBounded {X : Type*} [PseudoMetricSpace X] {D : ℝ} (hD : 0 ≤ D)
    {x x' : X} (hxx' : dist x x' ≤ D) :
    ({x, x'} : Set X) ∈ {U : Set X | ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ D} := by
  rintro a (rfl | ha) b (rfl | hb)
  · simpa [dist_self] using hD
  · rw [mem_singleton_iff.mp hb]; exact hxx'
  · rw [mem_singleton_iff.mp ha, dist_comm]; exact hxx'
  · rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb, dist_self]; exact hD

/-- A map `f : X → Y` between metric spaces is **coarsely continuous** if it sends every
uniformly bounded cover of `X` to a uniformly bounded family in `Y`. -/
def IsCoarselyContinuous {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∀ D ≥ (0 : ℝ), ∀ 𝒰 : Set (Set X), Metric.IsCoverFamily 𝒰 → Metric.IsBoundedCover D 𝒰 →
    ∃ S ≥ (0 : ℝ), Metric.IsBoundedCover S ((Set.image f) '' 𝒰)

/-- Definitional unfolding of `IsCoarselyContinuous`. -/
theorem isCoarselyContinuous_def {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    IsCoarselyContinuous f ↔
      ∀ D ≥ (0 : ℝ), ∀ 𝒰 : Set (Set X), Metric.IsCoverFamily 𝒰 → Metric.IsBoundedCover D 𝒰 →
        ∃ S ≥ (0 : ℝ), Metric.IsBoundedCover S ((Set.image f) '' 𝒰) := .rfl

/-- `IsCoarselyContinuous f` coincides with `CoarseSpace.IsBornologous f` for the metric coarse
structures `CoarseSpace.ofPseudoMetricSpace`. -/
theorem isCoarselyContinuous_iff_isBornologous {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} :
    IsCoarselyContinuous f ↔
      @CoarseSpace.IsBornologous X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  rw [isCoarselyContinuous_def, CoarseSpace.isBornologous_ofPseudoMetricSpace_iff]
  refine ⟨fun hf R hR ↦ ?_, fun hf D hD 𝒰 _ h𝒰bdd ↦ ?_⟩
  · obtain ⟨S, hS₀, hS⟩ := hf R hR _ (isCoverFamily_pairBounded hR) (isBoundedCover_pairBounded R)
    refine ⟨S, hS₀, fun x x' hxx' ↦ ?_⟩
    rw [Metric.isBoundedCover_def] at hS
    exact hS (f '' {x, x'}) (mem_image_of_mem _ (pair_mem_pairBounded hR hxx'))
      (f x) (mem_image_of_mem f (mem_insert x {x'}))
      (f x') (mem_image_of_mem f (mem_insert_of_mem x (mem_singleton x')))
  · obtain ⟨S, hS₀, hS⟩ := hf D hD
    refine ⟨S, hS₀, ?_⟩
    rw [Metric.isBoundedCover_def] at h𝒰bdd ⊢
    rintro _ ⟨U, hU, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hS x y (h𝒰bdd U hU x hx y hy)

/-- A coarsely continuous map sends any uniformly bounded family of subsets (not necessarily a
cover) to a uniformly bounded family. -/
theorem IsCoarselyContinuous.isBoundedCover_image {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsCoarselyContinuous f) {D : ℝ} (hD : 0 ≤ D) {𝒰 : Set (Set X)}
    (h𝒰 : Metric.IsBoundedCover D 𝒰) :
    ∃ S ≥ (0 : ℝ), Metric.IsBoundedCover S ((Set.image f) '' 𝒰) := by
  obtain ⟨S, hS₀, hS⟩ :=
    CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mp
      (isCoarselyContinuous_iff_isBornologous.mp hf) D hD
  refine ⟨S, hS₀, ?_⟩
  rw [Metric.isBoundedCover_def] at h𝒰 ⊢
  rintro _ ⟨U, hU, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hS x y (h𝒰 U hU x hx y hy)

/-- The identity map on any metric space is coarsely continuous. -/
theorem isCoarselyContinuous_id {X : Type*} [MetricSpace X] : IsCoarselyContinuous (id : X → X) :=
  isCoarselyContinuous_iff_isBornologous.mpr
    (@CoarseSpace.IsBornologous.id X (CoarseSpace.ofPseudoMetricSpace X))

/-- Composition of coarsely continuous maps is coarsely continuous. -/
theorem IsCoarselyContinuous.comp {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {g : Y → Z} {f : X → Y} (hg : IsCoarselyContinuous g) (hf : IsCoarselyContinuous f) :
    IsCoarselyContinuous (g ∘ f) :=
  isCoarselyContinuous_iff_isBornologous.mpr
    (@CoarseSpace.IsBornologous.comp X Y Z (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) (CoarseSpace.ofPseudoMetricSpace Z) g f
      (isCoarselyContinuous_iff_isBornologous.mp hg)
      (isCoarselyContinuous_iff_isBornologous.mp hf))

/-- Two maps `f, g : X → Y` into a metric space `Y` are **coarsely close** if there exists `r > 0`
such that `dist (f x) (g x) ≤ r` for every `x : X`. -/
def IsCoarselyClose {X Y : Type*} [MetricSpace Y] (f g : X → Y) : Prop :=
  ∃ r > (0 : ℝ), ∀ x : X, dist (f x) (g x) ≤ r

/-- Definitional unfolding of `IsCoarselyClose`. -/
theorem isCoarselyClose_def {X Y : Type*} [MetricSpace Y] (f g : X → Y) :
    IsCoarselyClose f g ↔ ∃ r > (0 : ℝ), ∀ x : X, dist (f x) (g x) ≤ r := .rfl

/-- `IsCoarselyClose f g` coincides with `CoarseSpace.IsCoarselyClose f g` for
`CoarseSpace.ofPseudoMetricSpace Y`. -/
theorem isCoarselyClose_iff {X Y : Type*} [MetricSpace Y] {f g : X → Y} :
    IsCoarselyClose f g ↔
      @CoarseSpace.IsCoarselyClose X Y (CoarseSpace.ofPseudoMetricSpace Y) f g := by
  rw [isCoarselyClose_def, CoarseSpace.isCoarselyClose_ofPseudoMetricSpace_iff]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr.le, h⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C + 1, by linarith, fun x ↦ (h x).trans (by linarith)⟩⟩

/-- Reflexivity of `IsCoarselyClose`. -/
@[refl] theorem IsCoarselyClose.refl {X Y : Type*} [MetricSpace Y] (f : X → Y) :
    IsCoarselyClose f f :=
  isCoarselyClose_iff.mpr
    (@CoarseSpace.IsCoarselyClose.refl X Y (CoarseSpace.ofPseudoMetricSpace Y) f)

/-- Symmetry of `IsCoarselyClose`. -/
@[symm] theorem IsCoarselyClose.symm {X Y : Type*} [MetricSpace Y] {f g : X → Y}
    (h : IsCoarselyClose f g) : IsCoarselyClose g f :=
  isCoarselyClose_iff.mpr
    (@CoarseSpace.IsCoarselyClose.symm X Y (CoarseSpace.ofPseudoMetricSpace Y) f g
      (isCoarselyClose_iff.mp h))

/-- Transitivity of `IsCoarselyClose`. -/
@[trans] theorem IsCoarselyClose.trans {X Y : Type*} [MetricSpace Y] {f g h : X → Y}
    (hfg : IsCoarselyClose f g) (hgh : IsCoarselyClose g h) : IsCoarselyClose f h :=
  isCoarselyClose_iff.mpr
    (@CoarseSpace.IsCoarselyClose.trans X Y (CoarseSpace.ofPseudoMetricSpace Y) f g h
      (isCoarselyClose_iff.mp hfg) (isCoarselyClose_iff.mp hgh))

/-- A coarsely continuous map `f : X → Y` is a **coarse equivalence** if there exists a coarsely
continuous map `g : Y → X` with `g ∘ f` coarsely close to `id` and `f ∘ g` coarsely close to
`id`. -/
def IsCoarseEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  IsCoarselyContinuous f ∧
    ∃ g : Y → X, IsCoarselyContinuous g ∧ IsCoarselyClose (g ∘ f) id ∧ IsCoarselyClose (f ∘ g) id

/-- Definitional unfolding of `IsCoarseEquiv`. -/
theorem isCoarseEquiv_def {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    IsCoarseEquiv f ↔
      IsCoarselyContinuous f ∧
        ∃ g : Y → X, IsCoarselyContinuous g ∧
          IsCoarselyClose (g ∘ f) id ∧ IsCoarselyClose (f ∘ g) id := .rfl

/-- `IsCoarseEquiv f` coincides with `CoarseSpace.IsCoarseEquiv f` for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem isCoarseEquiv_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} :
    IsCoarseEquiv f ↔
      @CoarseSpace.IsCoarseEquiv X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  simp only [isCoarseEquiv_def, CoarseSpace.isCoarseEquiv_def,
    isCoarselyContinuous_iff_isBornologous, isCoarselyClose_iff]

/-- A map `f : X → Y` between metric spaces is a **coarse embedding** if its range factorization
`Set.rangeFactorization f : X → Set.range f` is a coarse equivalence onto `Set.range f`. -/
def IsCoarseEmbedding {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  IsCoarseEquiv (Set.rangeFactorization f)

/-- Definitional unfolding of `IsCoarseEmbedding`. -/
theorem isCoarseEmbedding_def {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    IsCoarseEmbedding f ↔ IsCoarseEquiv (Set.rangeFactorization f) := .rfl

/-- `IsCoarseEmbedding f` coincides with `CoarseSpace.IsCoarseEmbedding f` for
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem isCoarseEmbedding_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} :
    IsCoarseEmbedding f ↔
      @CoarseSpace.IsCoarseEmbedding X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  rw [isCoarseEmbedding_def, isCoarseEquiv_iff]
  let e : X → Set.range f := Set.rangeFactorization f
  have hsub : CoarseSpace.comap (Subtype.val : Set.range f → Y)
      (CoarseSpace.ofPseudoMetricSpace Y) = CoarseSpace.ofPseudoMetricSpace (Set.range f) :=
    CoarseSpace.comap_subtype_ofPseudoMetricSpace_eq (fun y ↦ y ∈ Set.range f)
  refine ⟨fun he ↦ ?_, fun hf ↦ ?_⟩
  · have he_emb : @CoarseSpace.IsCoarseEmbedding X (Set.range f)
        (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace (Set.range f)) e :=
      @CoarseSpace.IsCoarseEquiv.isCoarseEmbedding X (Set.range f)
        (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace (Set.range f)) e he
    rw [@CoarseSpace.isCoarseEmbedding_iff_eq_comap X (Set.range f)
        (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace (Set.range f)) e,
      ← hsub, CoarseSpace.comap_comp] at he_emb
    exact (@CoarseSpace.isCoarseEmbedding_iff_eq_comap X Y
      (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace Y) f).mpr he_emb
  · have hf_eq := (@CoarseSpace.isCoarseEmbedding_iff_eq_comap X Y
        (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace Y) f).mp hf
    have he_eq : CoarseSpace.ofPseudoMetricSpace X =
        CoarseSpace.comap e (CoarseSpace.ofPseudoMetricSpace (Set.range f)) := by
      rw [← hsub, CoarseSpace.comap_comp]
      exact hf_eq
    have he_emb : @CoarseSpace.IsCoarseEmbedding X (Set.range f)
        (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace (Set.range f)) e :=
      (@CoarseSpace.isCoarseEmbedding_iff_eq_comap X (Set.range f)
        (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace (Set.range f)) e).mpr
        he_eq
    refine (@CoarseSpace.isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense X (Set.range f)
        (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace (Set.range f)) e).mpr ⟨he_emb, ?_⟩
    rw [Set.rangeFactorization_surjective.range_eq]
    exact @CoarseSpace.isCoarselyDense_univ (Set.range f)
      (CoarseSpace.ofPseudoMetricSpace (Set.range f))

/-- Every coarse embedding is coarsely continuous. -/
theorem IsCoarseEmbedding.isCoarselyContinuous {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) : IsCoarselyContinuous f :=
  isCoarselyContinuous_iff_isBornologous.mpr
    (@CoarseSpace.IsCoarseEmbedding.isBornologous X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f (isCoarseEmbedding_iff.mp hf))

/-- A coarsely continuous map is a coarse embedding if and only if preimages of uniformly bounded
covers of `Y` are uniformly bounded in `X`. -/
theorem isCoarseEmbedding_iff_preimage_isBoundedCover {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} :
    IsCoarseEmbedding f ↔
      IsCoarselyContinuous f ∧
        ∀ D ≥ (0 : ℝ), ∀ 𝒱 : Set (Set Y), Metric.IsCoverFamily 𝒱 → Metric.IsBoundedCover D 𝒱 →
          ∃ S ≥ (0 : ℝ), Metric.IsBoundedCover S ((Set.preimage f) '' 𝒱) := by
  rw [isCoarseEmbedding_iff,
    @CoarseSpace.isCoarseEmbedding_iff X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f,
    isCoarselyContinuous_iff_isBornologous]
  refine and_congr_right fun _ ↦ ⟨fun hpre D hD 𝒱 _ h𝒱 ↦ ?_, fun hcov F hF ↦ ?_⟩
  · have hE : @CoarseSpace.IsControlled Y (CoarseSpace.ofPseudoMetricSpace Y)
        {p : Y × Y | dist p.1 p.2 ≤ D} :=
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨D, hD, fun _ hp ↦ hp⟩
    obtain ⟨S, hS₀, hS⟩ := CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp (hpre hE)
    refine ⟨S, hS₀, ?_⟩
    rw [Metric.isBoundedCover_def] at h𝒱 ⊢
    rintro _ ⟨V, hV, rfl⟩ x₁ hx₁ x₂ hx₂
    exact hS (x₁, x₂) (h𝒱 V hV (f x₁) hx₁ (f x₂) hx₂)
  · obtain ⟨D, hD₀, hD⟩ := CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hF
    obtain ⟨S, hS₀, hS⟩ :=
      hcov D hD₀ _ (isCoverFamily_pairBounded hD₀) (isBoundedCover_pairBounded D)
    refine CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨S, hS₀, ?_⟩
    rintro ⟨x₁, x₂⟩ hx
    rw [Metric.isBoundedCover_def] at hS
    exact hS (f ⁻¹' {f x₁, f x₂})
      (mem_image_of_mem _ (pair_mem_pairBounded hD₀ (hD (f x₁, f x₂) hx)))
      x₁ (mem_insert (f x₁) {f x₂})
      x₂ (mem_insert_of_mem (f x₁) (mem_singleton (f x₂)))

/-- Variant of `isCoarseEmbedding_iff_preimage_isBoundedCover` for arbitrary uniformly bounded
families in `Y`. -/
theorem isCoarseEmbedding_iff_preimage_isBounded {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} :
    IsCoarseEmbedding f ↔
      IsCoarselyContinuous f ∧
        ∀ D ≥ (0 : ℝ), ∀ 𝒱 : Set (Set Y), Metric.IsBoundedCover D 𝒱 →
          ∃ S ≥ (0 : ℝ), Metric.IsBoundedCover S ((Set.preimage f) '' 𝒱) := by
  refine ⟨fun hf ↦ ⟨hf.isCoarselyContinuous, fun D hD 𝒱 h𝒱 ↦ ?_⟩, fun ⟨hc, hpre⟩ ↦
    isCoarseEmbedding_iff_preimage_isBoundedCover.mpr ⟨hc, fun D hD 𝒱 _ h𝒱 ↦ hpre D hD 𝒱 h𝒱⟩⟩
  have hE : @CoarseSpace.IsControlled Y (CoarseSpace.ofPseudoMetricSpace Y)
      {p : Y × Y | dist p.1 p.2 ≤ D} :=
    CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨D, hD, fun _ hp ↦ hp⟩
  obtain ⟨S, hS₀, hS⟩ :=
    CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp
      (@CoarseSpace.IsCoarseEmbedding.preimage_isControlled X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f (isCoarseEmbedding_iff.mp hf) _ hE)
  refine ⟨S, hS₀, ?_⟩
  rw [Metric.isBoundedCover_def] at h𝒱 ⊢
  rintro _ ⟨V, hV, rfl⟩ x₁ hx₁ x₂ hx₂
  exact hS (x₁, x₂) (h𝒱 V hV (f x₁) hx₁ (f x₂) hx₂)

/-- A metric space `X` has **asymptotic dimension at most `n`** if for every `r > 0` there exist
`D ≥ 0` and an `(n + 1)`-coloring `ℱ` of `X` by `D`-bounded `r`-disjoint families. -/
def HasAsdimLE (n : ℕ) (X : Type*) [MetricSpace X] : Prop :=
  ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ ℱ : Fin (n + 1) → Set (Set X),
    Metric.HasMetricColoring r D n ℱ

/-- Definitional unfolding of `HasAsdimLE`. -/
theorem hasAsdimLE_def (n : ℕ) (X : Type*) [MetricSpace X] :
    HasAsdimLE n X ↔
      ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 ≤ D ∧ ∃ ℱ : Fin (n + 1) → Set (Set X),
        Metric.HasMetricColoring r D n ℱ := .rfl

/-- `HasAsdimLE n X` coincides with `CoarseSpace.HasAsymptoticDimLE n X` for the metric coarse
structure `CoarseSpace.ofPseudoMetricSpace X`. -/
@[simp, grind =] theorem hasAsdimLE_iff_hasAsymptoticDimLE {n : ℕ} {X : Type*} [MetricSpace X] :
    HasAsdimLE n X ↔ @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X) :=
  (CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring).symm

/-- Any topological basis `B` of a space `X` gives an upper bound `w(X) ≤ #B` on the canonical
topological weight `TopologicalSpace.topologicalWeight X`. -/
theorem topologicalWeight_le_card_basis {X : Type*} [TopologicalSpace X] {B : Set (Set X)}
    (hB : TopologicalSpace.IsTopologicalBasis B) :
    TopologicalSpace.topologicalWeight X ≤ #B :=
  TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis hB

end CoarseDefinitions

section StarAndSeparation

/-- The **star** $\mathrm{st}(A, \mathcal{F})$ of a subset `A ⊆ X` with respect to a family
`ℱ : Set (Set X)`, consisting of `A` together with all `F ∈ ℱ` meeting `A`. -/
def starSet {X : Type*} (A : Set X) (ℱ : Set (Set X)) : Set X :=
  A ∪ ⋃₀ {F ∈ ℱ | (A ∩ F).Nonempty}

/-- Definitional unfolding of `starSet`. -/
theorem starSet_def {X : Type*} (A : Set X) (ℱ : Set (Set X)) :
    starSet A ℱ = A ∪ ⋃₀ {F ∈ ℱ | (A ∩ F).Nonempty} := rfl

/-- Membership characterization for `starSet`. -/
@[simp, grind =] theorem mem_starSet_iff {X : Type*} {A : Set X} {ℱ : Set (Set X)} {x : X} :
    x ∈ starSet A ℱ ↔ x ∈ A ∨ ∃ F ∈ ℱ, (A ∩ F).Nonempty ∧ x ∈ F := by
  simp [starSet_def, and_assoc]

/-- Singleton membership characterization for `starSet`. -/
theorem mem_starSet_singleton_iff {X : Type*} {x y : X} {ℱ : Set (Set X)} :
    y ∈ starSet {x} ℱ ↔ y = x ∨ ∃ F ∈ ℱ, x ∈ F ∧ y ∈ F := by
  simp [starSet_def, Set.singleton_inter_nonempty, and_assoc]

/-- Symmetry of singleton star membership: `y ∈ starSet {x} ℱ ↔ x ∈ starSet {y} ℱ`. -/
theorem starSet_singleton_symm {X : Type*} {x y : X} {ℱ : Set (Set X)} :
    y ∈ starSet {x} ℱ ↔ x ∈ starSet {y} ℱ := by
  simp only [mem_starSet_singleton_iff, eq_comm]
  exact or_congr_right ⟨fun ⟨F, hF, hx, hy⟩ ↦ ⟨F, hF, hy, hx⟩,
    fun ⟨F, hF, hy, hx⟩ ↦ ⟨F, hF, hx, hy⟩⟩

/-- Every set `A` is contained in `starSet A ℱ`. -/
theorem subset_starSet {X : Type*} (A : Set X) (ℱ : Set (Set X)) : A ⊆ starSet A ℱ :=
  subset_union_left

/-- Monotonicity of `starSet A ℱ` in the core subset `A`. -/
theorem starSet_mono_left {X : Type*} {A B : Set X} (hAB : A ⊆ B) (ℱ : Set (Set X)) :
    starSet A ℱ ⊆ starSet B ℱ := by
  rintro x hx
  rcases mem_starSet_iff.mp hx with hxA | ⟨F, hF, hAF, hxF⟩
  · exact mem_starSet_iff.mpr (Or.inl (hAB hxA))
  · exact mem_starSet_iff.mpr (Or.inr ⟨F, hF, hAF.mono (inter_subset_inter_left F hAB), hxF⟩)

/-- Monotonicity of `starSet A ℱ` in the family `ℱ`. -/
theorem starSet_mono_right {X : Type*} (A : Set X) {ℱ 𝒢 : Set (Set X)} (hℱ𝒢 : ℱ ⊆ 𝒢) :
    starSet A ℱ ⊆ starSet A 𝒢 := by
  rintro x hx
  rcases mem_starSet_iff.mp hx with hxA | ⟨F, hF, hAF, hxF⟩
  · exact mem_starSet_iff.mpr (Or.inl hxA)
  · exact mem_starSet_iff.mpr (Or.inr ⟨F, hℱ𝒢 hF, hAF, hxF⟩)

/-- The star of `∅` is `∅`. -/
@[simp] theorem starSet_empty_left {X : Type*} (ℱ : Set (Set X)) :
    starSet (∅ : Set X) ℱ = ∅ := by
  ext x; simp

/-- The star with respect to the empty family is the set itself. -/
@[simp] theorem starSet_empty_right {X : Type*} (A : Set X) :
    starSet A (∅ : Set (Set X)) = A := by
  ext x; simp

/-- The **star cover** $\mathrm{st}\,\mathcal{F} = \{\mathrm{st}(\{x\}, \mathcal{F}) \mid x \in X\}$
associated to a family `ℱ : Set (Set X)`. -/
def starCover {X : Type*} (ℱ : Set (Set X)) : Set (Set X) :=
  Set.range fun x : X ↦ starSet {x} ℱ

/-- Definitional unfolding of `starCover`. -/
theorem starCover_def {X : Type*} (ℱ : Set (Set X)) :
    starCover ℱ = Set.range fun x : X ↦ starSet {x} ℱ := rfl

/-- Membership characterization for `starCover`. -/
@[simp, grind =] theorem mem_starCover_iff {X : Type*} {ℱ : Set (Set X)} {U : Set X} :
    U ∈ starCover ℱ ↔ ∃ x : X, starSet {x} ℱ = U := .rfl

/-- `starCover ℱ` is always a cover family of `X`. -/
theorem isCoverFamily_starCover {X : Type*} (ℱ : Set (Set X)) :
    Metric.IsCoverFamily (starCover ℱ) := by
  rw [Metric.isCoverFamily_def]
  exact fun x ↦ ⟨starSet {x} ℱ, mem_range_self x, subset_starSet {x} ℱ (mem_singleton x)⟩

/-- A family `ℱ : Set (Set X)` **separates** subsets `A` and `B` of `X` if
`starSet A ℱ` is disjoint from `B`. -/
def Separates {X : Type*} (ℱ : Set (Set X)) (A B : Set X) : Prop :=
  Disjoint (starSet A ℱ) B

/-- Definitional unfolding of `Separates`. -/
theorem separates_def {X : Type*} (ℱ : Set (Set X)) (A B : Set X) :
    Separates ℱ A B ↔ Disjoint (starSet A ℱ) B := .rfl

/-- Characterization of `Separates` via disjointness of `starSet A ℱ` and `B`. -/
@[simp, grind =] theorem separates_iff {X : Type*} {ℱ : Set (Set X)} {A B : Set X} :
    Separates ℱ A B ↔ Disjoint (starSet A ℱ) B := .rfl

private lemma separates_symm_aux {X : Type*} {ℱ : Set (Set X)} {A B : Set X}
    (h : Separates ℱ A B) : Separates ℱ B A := by
  rw [separates_iff, Set.disjoint_left] at h ⊢
  intro x hxB hxA
  rcases mem_starSet_iff.mp hxB with hxB_mem | ⟨F, hF, ⟨y, hyB, hyF⟩, hxF⟩
  · exact h (subset_starSet A ℱ hxA) hxB_mem
  · exact h (mem_starSet_iff.mpr (Or.inr ⟨F, hF, ⟨x, hxA, hxF⟩, hyF⟩)) hyB

/-- `Separates ℱ A B` is symmetric in `A` and `B`. -/
theorem separates_symm {X : Type*} {ℱ : Set (Set X)} {A B : Set X} :
    Separates ℱ A B ↔ Separates ℱ B A :=
  ⟨separates_symm_aux, separates_symm_aux⟩

/-- Pointwise characterization of `Separates` on singletons `{x}` and `{y}`. -/
theorem separates_singleton_iff {X : Type*} {ℱ : Set (Set X)} {x y : X} :
    Separates ℱ {x} {y} ↔ x ≠ y ∧ ∀ F ∈ ℱ, ¬ (x ∈ F ∧ y ∈ F) := by
  rw [separates_iff, disjoint_singleton_right, mem_starSet_singleton_iff]
  simp only [not_or, not_exists, not_and]
  exact ⟨fun ⟨hne, hall⟩ ↦ ⟨fun h ↦ hne h.symm, fun F hF hx hy ↦ hall F hF hx hy⟩,
    fun ⟨hne, hall⟩ ↦ ⟨fun h ↦ hne h.symm, fun F hF hx hy ↦ hall F hF hx hy⟩⟩

/-- Symmetry of singleton separation: `Separates ℱ {x} {y} ↔ Separates ℱ {y} {x}`. -/
theorem separates_singleton_symm {X : Type*} {ℱ : Set (Set X)} {x y : X} :
    Separates ℱ {x} {y} ↔ Separates ℱ {y} {x} :=
  separates_symm

/-- Antitonicity of `Separates` under enlargement of the family `ℱ`. -/
theorem Separates.anti_right {X : Type*} {ℱ 𝒢 : Set (Set X)} (hℱ𝒢 : ℱ ⊆ 𝒢) {A B : Set X}
    (h : Separates 𝒢 A B) : Separates ℱ A B := by
  rw [separates_iff] at h ⊢
  exact h.mono_left (starSet_mono_right A hℱ𝒢)

/-- A subset `B` of a pseudometric space `X` is **$r$-close** to `A` if `B ⊆ Metric.thicken r A`. -/
def IsRClose {X : Type*} [PseudoMetricSpace X] (B A : Set X) (r : ℝ) : Prop :=
  B ⊆ Metric.thicken r A

/-- Definitional unfolding of `IsRClose`. -/
theorem isRClose_def {X : Type*} [PseudoMetricSpace X] (B A : Set X) (r : ℝ) :
    IsRClose B A r ↔ B ⊆ Metric.thicken r A := .rfl

/-- Characterization of `IsRClose B A r` via `Metric.thicken`. -/
@[simp, grind =] theorem isRClose_iff {X : Type*} [PseudoMetricSpace X]
    {B A : Set X} {r : ℝ} : IsRClose B A r ↔ B ⊆ Metric.thicken r A := .rfl

/-- `Metric.closedBall b r` coincides with `Metric.thicken r {b}`. -/
theorem closedBall_eq_thicken_singleton {X : Type*} [PseudoMetricSpace X] (b : X) (r : ℝ) :
    Metric.closedBall b r = Metric.thicken r {b} := by
  ext x
  simp [Metric.mem_closedBall, Metric.mem_thicken]

end StarAndSeparation

section LebesgueColorings

/-- For any metric space `X` of asymptotic dimension at most `n` and any `r > 0`, there exists a
uniformly `D`-bounded cover with Lebesgue number at least `r` splitting into `n + 1` `r`-disjoint
families. -/
theorem exists_lebesgue_coloring {X : Type*} [MetricSpace X] {n : ℕ}
    (hX : @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X))
    {r : ℝ} (hr : 0 < r) :
    ∃ D ≥ (0 : ℝ), ∃ ℱ : Fin (n + 1) → Set (Set X),
      (∀ j, Metric.IsBoundedCover D (ℱ j)) ∧
      (∀ j, Metric.IsScaleDisjointFamily r (ℱ j)) ∧
      Metric.HasLebesgueNumberGE r (⋃ j, ℱ j) := by
  obtain ⟨D₀, hD₀, ℱ₀, hCol⟩ :=
    CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring.mp hX (3 * r) (by positivity)
  have hBdd₀ := hCol.1
  have hDisj₀ := hCol.2.1
  have hCov₀ := hCol.2.2
  let ℱ : Fin (n + 1) → Set (Set X) := fun j ↦ (Metric.thicken r) '' (ℱ₀ j)
  refine ⟨D₀ + 2 * r, by linarith, ℱ, fun j ↦ Metric.isBoundedCover_image_thicken (hBdd₀ j),
    fun j ↦ ?_, ?_⟩
  · rw [Metric.isScaleDisjointFamily_iff]
    rintro U V ⟨F₁, hF₁, rfl⟩ ⟨F₂, hF₂, rfl⟩ hne x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩
    have hFne : F₁ ≠ F₂ := fun h ↦ hne (congrArg (Metric.thicken r) h)
    have hdisj := (Metric.isScaleDisjointFamily_iff.mp (hDisj₀ j)) hF₁ hF₂ hFne a ha b hb
    have htri : dist a b ≤ dist x a + dist x y + dist y b := by
      calc dist a b ≤ dist a x + dist x y + dist y b := dist_triangle4 a x y b
        _ = dist x a + dist x y + dist y b := by rw [dist_comm a x]
    linarith
  · refine Metric.hasLebesgueNumberGE_of_forall_closedBall fun x ↦ ?_
    rw [Metric.isCoverFamily_def] at hCov₀
    obtain ⟨F, hF, hxF⟩ := hCov₀ x
    rcases mem_iUnion.mp hF with ⟨j, hFj⟩
    exact ⟨Metric.thicken r F, mem_iUnion.mpr ⟨j, mem_image_of_mem _ hFj⟩,
      Metric.closedBall_subset_thicken hxF⟩

/-- Pointed form of `exists_lebesgue_coloring`: given a basepoint `b : X`, the closed ball
`Metric.closedBall b r` is contained in a member of each color family `ℱ j`. -/
theorem exists_lebesgue_coloring_pointed {X : Type*} [MetricSpace X] {n : ℕ}
    (hX : @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X))
    (b : X) {r : ℝ} (hr : 0 < r) :
    ∃ D ≥ (0 : ℝ), ∃ ℱ : Fin (n + 1) → Set (Set X),
      (∀ j, Metric.IsBoundedCover D (ℱ j)) ∧
      (∀ j, Metric.IsScaleDisjointFamily r (ℱ j)) ∧
      Metric.HasLebesgueNumberGE r (⋃ j, ℱ j) ∧
      ∀ j, ∃ F ∈ ℱ j, Metric.closedBall b r ⊆ F := by
  obtain ⟨D', hD', ℱ', hBdd', hDisj', hLeb'⟩ := exists_lebesgue_coloring hX hr
  let extra : Fin (n + 1) → Set X := fun j ↦
    Metric.closedBall b r ∪ ⋃₀ {F ∈ ℱ' j | (Metric.closedBall b (2 * r) ∩ F).Nonempty}
  let ℱ : Fin (n + 1) → Set (Set X) := fun j ↦
    insert (extra j) {F ∈ ℱ' j | ¬ (Metric.closedBall b (2 * r) ∩ F).Nonempty}
  have h_extra_rad : ∀ j, ∀ x ∈ extra j, dist x b ≤ D' + 2 * r := by
    intro j x hx
    rcases hx with hxball | ⟨F, ⟨hF, z, hzB, hzF⟩, hxF⟩
    · exact (Metric.mem_closedBall.mp hxball).trans (by linarith)
    · have hxz : dist x z ≤ D' := (Metric.isBoundedCover_def _ _).mp (hBdd' j) F hF x hxF z hzF
      have hzb : dist z b ≤ 2 * r := Metric.mem_closedBall.mp hzB
      exact (dist_triangle x z b).trans (by linarith)
  have h_extra_far_disj : ∀ j, ∀ {V : Set X}, V ∈ ℱ' j →
      ¬ (Metric.closedBall b (2 * r) ∩ V).Nonempty →
      ∀ x ∈ extra j, ∀ y ∈ V, r < dist x y := by
    intro j V hV hfar x hx y hy
    have hy_far : 2 * r < dist y b := by
      by_contra hle
      push Not at hle
      exact hfar ⟨y, Metric.mem_closedBall.mpr hle, hy⟩
    rcases hx with hxball | ⟨F, ⟨hF, hFnear⟩, hxF⟩
    · have hxb : dist x b ≤ r := Metric.mem_closedBall.mp hxball
      have htri : dist y b ≤ dist x y + dist x b := by
        calc dist y b ≤ dist y x + dist x b := dist_triangle y x b
          _ = dist x y + dist x b := by rw [dist_comm y x]
      linarith
    · have hFV : F ≠ V := fun heq ↦ hfar (heq ▸ hFnear)
      exact (Metric.isScaleDisjointFamily_iff.mp (hDisj' j)) hF hV hFV x hxF y hy
  refine ⟨2 * D' + 4 * r, by linarith, ℱ, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · rw [Metric.isBoundedCover_def]
    rintro U (rfl | ⟨hU, _⟩) x hx y hy
    · have hxb := h_extra_rad j x hx
      have hyb := h_extra_rad j y hy
      calc dist x y ≤ dist x b + dist b y := dist_triangle x b y
        _ = dist x b + dist y b := by rw [dist_comm b y]
        _ ≤ (D' + 2 * r) + (D' + 2 * r) := add_le_add hxb hyb
        _ = 2 * D' + 4 * r := by ring
    · exact ((Metric.isBoundedCover_def _ _).mp (hBdd' j) U hU x hx y hy).trans (by linarith)
  · rw [Metric.isScaleDisjointFamily_iff]
    rintro U V (rfl | ⟨hU, hUfar⟩) (rfl | ⟨hV, hVfar⟩) hne x hx y hy
    · exact (hne rfl).elim
    · exact h_extra_far_disj j hV hVfar x hx y hy
    · rw [dist_comm]
      exact h_extra_far_disj j hU hUfar y hy x hx
    · exact (Metric.isScaleDisjointFamily_iff.mp (hDisj' j)) hU hV hne x hx y hy
  · rw [Metric.hasLebesgueNumberGE_def]
    intro B hBne hB
    obtain ⟨U, hU, hBU⟩ := (Metric.hasLebesgueNumberGE_def _ _).mp hLeb' B hBne hB
    rcases mem_iUnion.mp hU with ⟨j, hUj⟩
    by_cases hnear : (Metric.closedBall b (2 * r) ∩ U).Nonempty
    · refine ⟨extra j, mem_iUnion.mpr ⟨j, mem_insert _ _⟩, hBU.trans fun z hz ↦ ?_⟩
      exact Or.inr (mem_sUnion.mpr ⟨U, ⟨hUj, hnear⟩, hz⟩)
    · exact ⟨U, mem_iUnion.mpr ⟨j, mem_insert_of_mem _ ⟨hUj, hnear⟩⟩, hBU⟩
  · exact fun j ↦ ⟨extra j, mem_insert _ _, subset_union_left⟩

end LebesgueColorings

section WitnessingAndDefining

/-- A sequence of `(n + 1)`-colored covers `ℱ : ℕ → Fin (n + 1) → Set (Set X)` **witnesses**
`asdim X ≤ n` guided by `(R, r)` if `0 < r i < R i`, `(100 * (i + 1) + 1) * R i < r (i + 1)`,
each `ℱ i j` is `R i`-bounded and `r i`-disjoint, and `⋃ j, ℱ i j` has Lebesgue number `r i`. -/
structure WitnessesAsymptoticDimLE {X : Type*} [MetricSpace X] (n : ℕ)
    (ℱ : ℕ → Fin (n + 1) → Set (Set X)) (R r : ℕ → ℝ) : Prop where
  /-- Every Lebesgue scale `r i` is positive. -/
  r_pos : ∀ i, 0 < r i
  /-- Every diameter bound `R i` strictly exceeds `r i`. -/
  r_lt_R : ∀ i, r i < R i
  /-- Rapid growth condition relating `R i` to `r (i + 1)` (under `0`-based indexing). -/
  step_lt : ∀ i : ℕ, (100 * ((i : ℝ) + 1) + 1) * R i < r (i + 1)
  /-- Each color family `ℱ i j` is uniformly `R i`-bounded. -/
  isBoundedCover : ∀ i j, Metric.IsBoundedCover (R i) (ℱ i j)
  /-- Each cover `⋃ j, ℱ i j` has Lebesgue number at least `r i`. -/
  hasLebesgueNumberGE : ∀ i, Metric.HasLebesgueNumberGE (r i) (⋃ j, ℱ i j)
  /-- Each color family `ℱ i j` is `r i`-disjoint. -/
  isScaleDisjointFamily : ∀ i j, Metric.IsScaleDisjointFamily (r i) (ℱ i j)

/-- Every diameter bound `R i` in a witnessing sequence is positive. -/
theorem WitnessesAsymptoticDimLE.R_pos {X : Type*} [MetricSpace X] {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {R r : ℕ → ℝ}
    (h : WitnessesAsymptoticDimLE n ℱ R r) (i : ℕ) : 0 < R i :=
  (h.r_pos i).trans (h.r_lt_R i)

/-- Every witnessing sequence satisfies `2 * R i < r (i + 1)`. -/
theorem WitnessesAsymptoticDimLE.two_mul_R_lt_r_succ {X : Type*} [MetricSpace X] {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {R r : ℕ → ℝ}
    (h : WitnessesAsymptoticDimLE n ℱ R r) (i : ℕ) : 2 * R i < r (i + 1) := by
  have hR : 0 < R i := h.R_pos i
  have h2 : (2 : ℝ) ≤ 100 * ((i : ℝ) + 1) + 1 := by
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  exact (mul_le_mul_of_nonneg_right h2 hR.le).trans_lt (h.step_lt i)

/-- Every cover `⋃ j, ℱ i j` in a witnessing sequence is a cover family of `X`. -/
theorem WitnessesAsymptoticDimLE.isCoverFamily {X : Type*} [MetricSpace X] {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {R r : ℕ → ℝ}
    (h : WitnessesAsymptoticDimLE n ℱ R r) (i : ℕ) : Metric.IsCoverFamily (⋃ j, ℱ i j) :=
  (h.hasLebesgueNumberGE i).isCoverFamily (h.r_pos i).le

/-- Every cover `⋃ j, ℱ i j` in a witnessing sequence is uniformly `R i`-bounded. -/
theorem WitnessesAsymptoticDimLE.isBoundedCover_iUnion {X : Type*} [MetricSpace X] {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {R r : ℕ → ℝ}
    (h : WitnessesAsymptoticDimLE n ℱ R r) (i : ℕ) : Metric.IsBoundedCover (R i) (⋃ j, ℱ i j) := by
  rw [Metric.isBoundedCover_def]
  intro U hU
  rcases mem_iUnion.mp hU with ⟨j, hj⟩
  exact (Metric.isBoundedCover_def _ _).mp (h.isBoundedCover i j) U hj

/-- The scales `r i` in a witnessing sequence are strictly increasing. -/
theorem WitnessesAsymptoticDimLE.r_strictMono {X : Type*} [MetricSpace X] {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {R r : ℕ → ℝ}
    (h : WitnessesAsymptoticDimLE n ℱ R r) : StrictMono r :=
  strictMono_nat_of_lt_succ fun i ↦ by
    have hr := h.r_pos i
    have hlt := h.r_lt_R i
    have h2 := h.two_mul_R_lt_r_succ i
    linarith

/-- The scales `r i` in a witnessing sequence grow unboundedly above every real threshold. -/
theorem WitnessesAsymptoticDimLE.exists_r_gt {X : Type*} [MetricSpace X] {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {R r : ℕ → ℝ}
    (h : WitnessesAsymptoticDimLE n ℱ R r) (C : ℝ) : ∃ i : ℕ, C < r i := by
  have hpow : ∀ i : ℕ, (2 : ℝ) ^ i * r 0 ≤ r i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hr : r i < R i := h.r_lt_R i
      have h2 : 2 * R i < r (i + 1) := h.two_mul_R_lt_r_succ i
      calc (2 : ℝ) ^ (i + 1) * r 0 = 2 * ((2 : ℝ) ^ i * r 0) := by ring
        _ ≤ 2 * r i := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ 2 * R i := mul_le_mul_of_nonneg_left hr.le (by norm_num)
        _ ≤ r (i + 1) := h2.le
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (C / r 0) one_lt_two
  refine ⟨i, ?_⟩
  have hr0 := h.r_pos 0
  calc C = C / r 0 * r 0 := (div_mul_cancel₀ C hr0.ne').symm
    _ < (2 : ℝ) ^ i * r 0 := mul_lt_mul_of_pos_right hi hr0
    _ ≤ r i := hpow i

/-- A sequence of `(n + 1)`-colored covers `ℱ` **respects a basepoint** `b : X` with respect to
scales `r` if `Metric.closedBall b (r i)` is contained in some element of `ℱ i j` for all `i, j`. -/
def RespectsBasepoint {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (ℱ : ℕ → Fin (n + 1) → Set (Set X)) (r : ℕ → ℝ) (b : X) : Prop :=
  ∀ i j, ∃ F ∈ ℱ i j, Metric.closedBall b (r i) ⊆ F

/-- Definitional unfolding of `RespectsBasepoint`. -/
theorem respectsBasepoint_def {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (ℱ : ℕ → Fin (n + 1) → Set (Set X)) (r : ℕ → ℝ) (b : X) :
    RespectsBasepoint ℱ r b ↔ ∀ i j, ∃ F ∈ ℱ i j, Metric.closedBall b (r i) ⊆ F := .rfl

/-- Characterization of `RespectsBasepoint`. -/
@[simp, grind =] theorem respectsBasepoint_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {r : ℕ → ℝ} {b : X} :
    RespectsBasepoint ℱ r b ↔ ∀ i j, ∃ F ∈ ℱ i j, Metric.closedBall b (r i) ⊆ F := .rfl

/-- A sequence of `(n + 1)`-colored covers `ℱ : ℕ → Fin (n + 1) → Set (Set X)` on a set `X`
**defines `asdim ≤ n`** if each `⋃ j, ℱ i j` covers `X`, each `ℱ i j` is pairwise disjoint,
`starCover (⋃ j, ℱ i j)` refines `⋃ j, ℱ (i + 1) j`, distinct sets of `ℱ (i + 1) j` are
separated by `⋃ k, ℱ i k`, and every pair `x, y : X` satisfies `y ∈ starSet {x} (⋃ j, ℱ i j)`
for some `i`. -/
structure DefinesAsymptoticDimLE {X : Type*} (n : ℕ)
    (ℱ : ℕ → Fin (n + 1) → Set (Set X)) : Prop where
  /-- Each `⋃ j, ℱ i j` covers `X`. -/
  isCoverFamily : ∀ i, Metric.IsCoverFamily (⋃ j, ℱ i j)
  /-- Each color family `ℱ i j` is pairwise disjoint. -/
  pairwiseDisjoint : ∀ i j, (ℱ i j).Pairwise Disjoint
  /-- `starCover (⋃ j, ℱ i j)` refines `⋃ j, ℱ (i + 1) j`. -/
  star_refines : ∀ i, Metric.CoverRefines (starCover (⋃ j, ℱ i j)) (⋃ j, ℱ (i + 1) j)
  /-- Distinct sets in `ℱ (i + 1) j` are separated by `⋃ k, ℱ i k`. -/
  separates_succ : ∀ i j, (ℱ (i + 1) j).Pairwise (Separates (⋃ k, ℱ i k))
  /-- Every pair `x, y : X` lies in a common star at some level `i`. -/
  exists_starSet_mem : ∀ x y : X, ∃ i, y ∈ starSet {x} (⋃ j, ℱ i j)

/-- A sequence `ℱ` **separates the points** of `Z ⊆ X` if its initial cover `⋃ j, ℱ 0 j`
separates every pair of distinct points of `Z`. -/
def SeparatesPoints {X : Type*} {n : ℕ} (ℱ : ℕ → Fin (n + 1) → Set (Set X)) (Z : Set X) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → Separates (⋃ j, ℱ 0 j) {x} {y}

/-- Definitional unfolding of `SeparatesPoints`. -/
theorem separatesPoints_def {X : Type*} {n : ℕ} (ℱ : ℕ → Fin (n + 1) → Set (Set X))
    (Z : Set X) :
    SeparatesPoints ℱ Z ↔
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → Separates (⋃ j, ℱ 0 j) {x} {y} := .rfl

/-- Characterization of `SeparatesPoints`. -/
@[simp, grind =] theorem separatesPoints_iff {X : Type*} {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {Z : Set X} :
    SeparatesPoints ℱ Z ↔
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → Separates (⋃ j, ℱ 0 j) {x} {y} := .rfl

private structure WitnessStepState {X : Type*} [MetricSpace X] (n : ℕ)
    (P : ℝ → (Fin (n + 1) → Set (Set X)) → Prop) where
  r : ℝ
  R : ℝ
  ℱ : Fin (n + 1) → Set (Set X)
  hr_pos : 0 < r
  hr_lt_R : r < R
  hBdd : ∀ j, Metric.IsBoundedCover R (ℱ j)
  hDisj : ∀ j, Metric.IsScaleDisjointFamily r (ℱ j)
  hLeb : Metric.HasLebesgueNumberGE r (⋃ j, ℱ j)
  hP : P r ℱ

private noncomputable def buildWitnessStep {X : Type*} [MetricSpace X] {n : ℕ}
    {P : ℝ → (Fin (n + 1) → Set (Set X)) → Prop}
    (hstep : ∀ r : ℝ, 0 < r → ∃ D ≥ (0 : ℝ), ∃ ℱ : Fin (n + 1) → Set (Set X),
      (∀ j, Metric.IsBoundedCover D (ℱ j)) ∧
      (∀ j, Metric.IsScaleDisjointFamily r (ℱ j)) ∧
      Metric.HasLebesgueNumberGE r (⋃ j, ℱ j) ∧ P r ℱ)
    (r : ℝ) (hr : 0 < r) :
    {s : WitnessStepState n P // s.r = r} := by
  classical
  let hex := hstep r hr
  let D : ℝ := Classical.choose hex
  let hex' := Classical.choose_spec hex
  let ℱ : Fin (n + 1) → Set (Set X) := Classical.choose hex'.2
  let hspec := Classical.choose_spec hex'.2
  let R : ℝ := max D (r + 1)
  have hDR : D ≤ R := le_max_left D (r + 1)
  exact ⟨⟨r, R, ℱ, hr, lt_of_lt_of_le (lt_add_one r) (le_max_right D (r + 1)),
    fun j ↦ (hspec.1 j).mono_bound hDR, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩, rfl⟩

private lemma exists_witnessing_sequence_with {X : Type*} [MetricSpace X] {n : ℕ}
    {P : ℝ → (Fin (n + 1) → Set (Set X)) → Prop}
    (hstep : ∀ r : ℝ, 0 < r → ∃ D ≥ (0 : ℝ), ∃ ℱ : Fin (n + 1) → Set (Set X),
      (∀ j, Metric.IsBoundedCover D (ℱ j)) ∧
      (∀ j, Metric.IsScaleDisjointFamily r (ℱ j)) ∧
      Metric.HasLebesgueNumberGE r (⋃ j, ℱ j) ∧ P r ℱ) :
    ∃ (ℱ : ℕ → Fin (n + 1) → Set (Set X)) (R r : ℕ → ℝ),
      WitnessesAsymptoticDimLE n ℱ R r ∧ ∀ i, P (r i) (ℱ i) := by
  let seq : ℕ → WitnessStepState n P :=
    Nat.rec (buildWitnessStep hstep 1 zero_lt_one).1 fun i s ↦
      (buildWitnessStep hstep (max (s.r + 1) ((100 * ((i : ℝ) + 1) + 1) * s.R + 1))
        (lt_of_lt_of_le (lt_add_of_lt_of_pos s.hr_pos zero_lt_one) (le_max_left _ _))).1
  have hseq_r : ∀ i : ℕ,
      (seq (i + 1)).r = max ((seq i).r + 1) ((100 * ((i : ℝ) + 1) + 1) * (seq i).R + 1) :=
    fun i ↦ (buildWitnessStep hstep _ _).2
  refine ⟨fun i ↦ (seq i).ℱ, fun i ↦ (seq i).R, fun i ↦ (seq i).r,
    ⟨fun i ↦ (seq i).hr_pos, fun i ↦ (seq i).hr_lt_R, fun (i : ℕ) ↦ ?_,
      fun i ↦ (seq i).hBdd, fun i ↦ (seq i).hLeb, fun i ↦ (seq i).hDisj⟩,
    fun i ↦ (seq i).hP⟩
  rw [hseq_r i]
  exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)

/-- Any metric space of asymptotic dimension at most `n` admits a witnessing sequence of covers. -/
theorem exists_witnessing_sequence {X : Type*} [MetricSpace X] {n : ℕ}
    (hX : @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X)) :
    ∃ (ℱ : ℕ → Fin (n + 1) → Set (Set X)) (R r : ℕ → ℝ), WitnessesAsymptoticDimLE n ℱ R r := by
  obtain ⟨ℱ, R, r, hw, -⟩ := exists_witnessing_sequence_with
      (P := fun (_ : ℝ) (_ : Fin (n + 1) → Set (Set X)) ↦ True) fun s hs ↦ by
    obtain ⟨D, hD, ℱ₀, hBdd, hDisj, hLeb⟩ := exists_lebesgue_coloring hX hs
    exact ⟨D, hD, ℱ₀, hBdd, hDisj, hLeb, trivial⟩
  exact ⟨ℱ, R, r, hw⟩

/-- Any pointed metric space `(X, b)` of asymptotic dimension at most `n` admits a witnessing
sequence of covers respecting the basepoint `b`. -/
theorem exists_witnessing_sequence_pointed {X : Type*} [MetricSpace X] {n : ℕ}
    (hX : @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X)) (b : X) :
    ∃ (ℱ : ℕ → Fin (n + 1) → Set (Set X)) (R r : ℕ → ℝ),
      WitnessesAsymptoticDimLE n ℱ R r ∧ RespectsBasepoint ℱ r b := by
  obtain ⟨ℱ, R, r, hw, hp⟩ := exists_witnessing_sequence_with
      (P := fun s (ℱ₀ : Fin (n + 1) → Set (Set X)) ↦
        ∀ j, ∃ F ∈ ℱ₀ j, Metric.closedBall b s ⊆ F) fun s hs ↦
    exists_lebesgue_coloring_pointed hX b hs
  exact ⟨ℱ, R, r, hw, hp⟩

/-- Sufficiency under the relaxed scale growth `2 * R i < r (i + 1)`: any sequence of covers
satisfying `0 < r i < R i`, `2 * R i < r (i + 1)`, uniform `R i`-boundedness, Lebesgue number
`r i`, and `r i`-disjointness defines `asdim ≤ n`. -/
theorem definesAsymptoticDimLE_of_two_mul {X : Type*} [MetricSpace X] {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {R r : ℕ → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr_lt_R : ∀ i, r i < R i)
    (hR_step : ∀ i, 2 * R i < r (i + 1))
    (hBdd : ∀ i j, Metric.IsBoundedCover (R i) (ℱ i j))
    (hLeb : ∀ i, Metric.HasLebesgueNumberGE (r i) (⋃ j, ℱ i j))
    (hDisj : ∀ i j, Metric.IsScaleDisjointFamily (r i) (ℱ i j)) :
    DefinesAsymptoticDimLE n ℱ := by
  have hR_pos : ∀ i, 0 < R i := fun i ↦ (hr_pos i).trans (hr_lt_R i)
  have h_disj : ∀ i j, (ℱ i j).Pairwise Disjoint := by
    intro i j U hU V hV hne
    rw [Set.disjoint_left]
    intro x hxU hxV
    have hlt := (Metric.isScaleDisjointFamily_iff.mp (hDisj i j)) hU hV hne x hxU x hxV
    rw [dist_self] at hlt
    exact (hr_pos i).not_gt hlt
  refine ⟨fun i ↦ (hLeb i).isCoverFamily (hr_pos i).le, h_disj, fun i ↦ ?_, fun i j ↦ ?_,
    fun x y ↦ ?_⟩
  · rw [Metric.coverRefines_def]
    rintro U ⟨x, rfl⟩
    have hstar_dist : ∀ z ∈ starSet {x} (⋃ j, ℱ i j), dist z x ≤ R i := by
      intro z hz
      rcases mem_starSet_singleton_iff.mp hz with rfl | ⟨F, hF, hxF, hzF⟩
      · rw [dist_self]; exact (hR_pos i).le
      · rcases mem_iUnion.mp hF with ⟨j, hFj⟩
        exact (Metric.isBoundedCover_def _ _).mp (hBdd i j) F hFj z hzF x hxF
    have hstar_ne : (starSet {x} (⋃ j, ℱ i j)).Nonempty :=
      ⟨x, subset_starSet {x} _ (mem_singleton x)⟩
    refine (Metric.hasLebesgueNumberGE_def _ _).mp (hLeb (i + 1)) _ hstar_ne fun z hz w hw ↦ ?_
    calc dist z w ≤ dist z x + dist x w := dist_triangle z x w
      _ = dist z x + dist w x := by rw [dist_comm x w]
      _ ≤ R i + R i := add_le_add (hstar_dist z hz) (hstar_dist w hw)
      _ = 2 * R i := (two_mul (R i)).symm
      _ ≤ r (i + 1) := (hR_step i).le
  · intro U hU V hV hne
    rw [separates_iff, Set.disjoint_left]
    intro y hyU hyV
    rcases mem_starSet_iff.mp hyU with hyU_mem | ⟨F, hF, ⟨u, huU, huF⟩, hyF⟩
    · exact Set.disjoint_left.mp (h_disj (i + 1) j hU hV hne) hyU_mem hyV
    · rcases mem_iUnion.mp hF with ⟨k, hFk⟩
      have huy_le : dist u y ≤ R i :=
        (Metric.isBoundedCover_def _ _).mp (hBdd i k) F hFk u huF y hyF
      have huy_gt : r (i + 1) < dist u y :=
        (Metric.isScaleDisjointFamily_iff.mp (hDisj (i + 1) j)) hU hV hne u huU y hyV
      have hRi : 0 < R i := hR_pos i
      linarith [hR_step i]
  · have hpow : ∀ i : ℕ, (2 : ℝ) ^ i * r 0 ≤ r i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        calc (2 : ℝ) ^ (i + 1) * r 0 = 2 * ((2 : ℝ) ^ i * r 0) := by ring
          _ ≤ 2 * r i := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ 2 * R i := mul_le_mul_of_nonneg_left (hr_lt_R i).le (by norm_num)
          _ ≤ r (i + 1) := (hR_step i).le
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (dist x y / r 0) one_lt_two
    have hr0 := hr_pos 0
    have hd_lt : dist x y < r i := by
      calc dist x y = dist x y / r 0 * r 0 := (div_mul_cancel₀ (dist x y) hr0.ne').symm
        _ < (2 : ℝ) ^ i * r 0 := mul_lt_mul_of_pos_right hi hr0
        _ ≤ r i := hpow i
    obtain ⟨F, hF, hxyF⟩ := (Metric.hasLebesgueNumberGE_def _ _).mp (hLeb i) {x, y}
        (insert_nonempty x {y}) fun a ha b hb ↦ by
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · simpa [dist_self] using (hr_pos i).le
      · rw [mem_singleton_iff.mp hb]; exact hd_lt.le
      · rw [mem_singleton_iff.mp ha, dist_comm]; exact hd_lt.le
      · rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb, dist_self]; exact (hr_pos i).le
    refine ⟨i, mem_starSet_singleton_iff.mpr (Or.inr ⟨F, hF, ?_, ?_⟩)⟩
    · exact hxyF (mem_insert x {y})
    · exact hxyF (mem_insert_of_mem x (mem_singleton y))

/-- Every sequence of covers witnessing `asdim ≤ n` also defines `asdim ≤ n`. -/
theorem WitnessesAsymptoticDimLE.definesAsymptoticDimLE {X : Type*} [MetricSpace X] {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set X)} {R r : ℕ → ℝ}
    (h : WitnessesAsymptoticDimLE n ℱ R r) : DefinesAsymptoticDimLE n ℱ :=
  definesAsymptoticDimLE_of_two_mul h.r_pos h.r_lt_R h.two_mul_R_lt_r_succ
    h.isBoundedCover h.hasLebesgueNumberGE h.isScaleDisjointFamily

end WitnessingAndDefining

end Papers.arxiv_2203_03274
