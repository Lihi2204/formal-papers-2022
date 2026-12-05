module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Karpinski, "Hyperfiniteness of
   boundary actions of relatively hyperbolic groups", arXiv:2212.00236v1,
   https://arxiv.org/abs/2212.00236v1, DOI: https://doi.org/10.4171/ggd/813. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
public import PaperLib.Geometry.Group.HyperbolicBoundaryAction
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.BowditchBoundary.CompactMetrizable
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.CombGeodesicRay
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.RelativeCayleySlim
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.RelativelyHyperbolicCorollaries
public import PaperLib.SetTheory.Descriptive.Hypersmooth

/-!
# Preliminaries, Bowditch Boundary Embedding, and Geodesic Ray Bundles (`arXiv:2212.00236` §2)

Formalizes Section 2 of Chris Karpinski, *"Hyperfiniteness of boundary actions of relatively
hyperbolic groups"* (`arXiv:2212.00236`):

- The relative Cayley graph $\hat{\Gamma} = \mathrm{Cay}(G, X \cup \mathcal{H})$, its Gromov
  boundary $\partial \hat{\Gamma}$, the left-multiplication action of $G$ by homeomorphisms, and
  the orbit equivalence relation $E_G^{\partial \hat{\Gamma}}$.
- The coned-off Cayley graph $\Gamma_{\mathrm{con}}(G, S, \mathcal{H})$, the Bowditch boundary
  $\partial(G, \mathcal{P})$, and the left-multiplication action of $G$ by homeomorphisms.
- **Theorem 2.1** (`\label{2.bb}`): the canonical $G$-equivariant topological embedding
  $\partial \hat{\Gamma} \hookrightarrow \partial(G, \mathcal{P})$ with countable complement,
  together with the reduction of hyperfiniteness of $E_G^{\partial(G, \mathcal{P})}$ to
  $E_G^{\partial \hat{\Gamma}}$.
- **Definitions 2.2–2.6** (`\label{2.1}`, `\label{2.4}`, `\label{2.5}`, `\label{2.7}`):
  combinatorial geodesic rays $\mathrm{CGR}(x, \eta)$, geodesic ray bundles
  $\mathrm{Geo}_0(x, \eta)$ and $\mathrm{Geo}(x, \eta)$, horofunction limit sets
  $\mathrm{Horo}(x, \eta)$, sectors $S(x, \eta, h)$, special vertices
  $\mathrm{Spec}(x, \eta)$, minimal special sets $M(x, \eta)$, and modified geodesic ray
  bundles $\mathrm{CGR}_1(x, \eta)$ and $\mathrm{Geo}_1(x, \eta)$.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2212_00236

/-! ### 1. Relative Cayley Graph, Gromov Boundary, and Group Action -/

section RelCayleyBoundarySetup

variable {G : Type*} [Group G] {κ : Type*}

/-- Every connected simple graph is `0`-roughly geodesic with respect to its walk metric. -/
theorem isRoughlyGeodesic_of_connected {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) :
    @Metric.IsRoughlyGeodesic V hconn.metricSpace.toPseudoMetricSpace := by
  let _ : MetricSpace V := hconn.metricSpace
  have hrg : Metric.IsRoughlyGeodesicWith 0 V := by
    refine (Metric.isRoughlyGeodesicWith_iff (c := 0) (X := V)).mpr ⟨le_rfl, fun x y ↦ ?_⟩
    let p := hconn.geodesicWalk x y
    have hp : p.IsGeodesic := hconn.isGeodesic_geodesicWalk x y
    refine ⟨p.length, fun n ↦ p.getVert n, by simp, by simp, fun i j hij hj ↦ ?_⟩
    have h1 := hp.dist_getVert hij hj
    change |(j : ℝ) - (i : ℝ) - (Γ.dist (p.getVert i) (p.getVert j) : ℝ)| ≤ 0
    rw [h1, Nat.cast_sub hij]
    simp
  exact hrg.isRoughlyGeodesic

/-- The relative Cayley graph $\hat{\Gamma} = \mathrm{Cay}(G, X \cup \mathcal{H})$ of a group
`G` with respect to a subset `X` and peripheral subgroups `H`. -/
abbrev RelCayleyGraph (X : Set G) (H : κ → Subgroup G) : SimpleGraph G :=
  Group.relCayleyGraph X H

/-- The Gromov boundary $\partial \hat{\Gamma}$ of the relative Cayley graph `RelCayleyGraph X H`
based at the identity `1 : G`. -/
abbrev RelCayleyBoundary {X : Set G} {H : κ → Subgroup G}
    {ν : ℕ} (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :=
  @Metric.GromovBoundary G hrips.connected.metricSpace.toPseudoMetricSpace
    1 hrips.isGromovHyperbolic

/-- Left multiplication by `g : G` induces a homeomorphism of $\partial \hat{\Gamma}$. -/
noncomputable def relBoundaryHomeomorph {X : Set G} {H : κ → Subgroup G}
    {ν : ℕ} (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (g : G) :
    RelCayleyBoundary hrips ≃ₜ RelCayleyBoundary hrips :=
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : Metric.IsRoughlyGeodesic G := isRoughlyGeodesic_of_connected hrips.connected
  Metric.gromovBoundaryHomeomorph
    ((Group.relCayleyLeftMulIso X H g).isometryEquiv
      hrips.connected hrips.connected).isQuasiIsometry 1 1

theorem relBoundaryHomeomorph_def {X : Set G} {H : κ → Subgroup G}
    {ν : ℕ} (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (g : G) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : Metric.IsRoughlyGeodesic G := isRoughlyGeodesic_of_connected hrips.connected
    relBoundaryHomeomorph hrips g =
      Metric.gromovBoundaryHomeomorph
        ((Group.relCayleyLeftMulIso X H g).isometryEquiv
          hrips.connected hrips.connected).isQuasiIsometry 1 1 := rfl

theorem relBoundaryHomeomorph_mk {X : Set G} {H : κ → Subgroup G}
    {ν : ℕ} (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (g : G) {u : ℕ → G}
    (hu : @Metric.IsGromovSeq G hrips.connected.metricSpace.toPseudoMetricSpace 1 u)
    (hgu : @Metric.IsGromovSeq G hrips.connected.metricSpace.toPseudoMetricSpace 1
      (fun n ↦ g * u n)) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    relBoundaryHomeomorph hrips g (Metric.GromovBoundary.mk u hu) =
      Metric.GromovBoundary.mk (fun n ↦ g * u n) hgu := rfl

/-- Left-multiplication action of `G` on $\partial \hat{\Gamma}$. -/
@[instance_reducible]
noncomputable def relBoundaryAction {X : Set G} {H : κ → Subgroup G}
    {ν : ℕ} (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    MulAction G (RelCayleyBoundary hrips) where
  smul g η := relBoundaryHomeomorph hrips g η
  one_smul η := by
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    induction η using Metric.GromovBoundary.ind with
    | h u hu =>
      have h1u : @Metric.IsGromovSeq G hrips.connected.metricSpace.toPseudoMetricSpace 1
          (fun n ↦ (1 : G) * u n) := by simpa using hu
      change relBoundaryHomeomorph hrips 1 (Metric.GromovBoundary.mk u hu) =
        Metric.GromovBoundary.mk u hu
      rw [relBoundaryHomeomorph_mk hrips 1 hu h1u]
      simp only [one_mul]
  mul_smul g₁ g₂ η := by
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    induction η using Metric.GromovBoundary.ind with
    | h u hu =>
      have h2u : @Metric.IsGromovSeq G hrips.connected.metricSpace.toPseudoMetricSpace 1
          (fun n ↦ g₂ * u n) :=
        (Group.relCayleyLeftMulIso X H g₂).isGromovSeq hrips.connected hrips.connected 1 1 hu
      have h12u : @Metric.IsGromovSeq G hrips.connected.metricSpace.toPseudoMetricSpace 1
          (fun n ↦ (g₁ * g₂) * u n) :=
        (Group.relCayleyLeftMulIso X H (g₁ * g₂)).isGromovSeq hrips.connected hrips.connected
          1 1 hu
      have h1_2u : @Metric.IsGromovSeq G hrips.connected.metricSpace.toPseudoMetricSpace 1
          (fun n ↦ g₁ * (g₂ * u n)) := by simpa only [mul_assoc] using h12u
      change relBoundaryHomeomorph hrips (g₁ * g₂) (Metric.GromovBoundary.mk u hu) =
        relBoundaryHomeomorph hrips g₁
          (relBoundaryHomeomorph hrips g₂ (Metric.GromovBoundary.mk u hu))
      rw [relBoundaryHomeomorph_mk hrips (g₁ * g₂) hu h12u,
        relBoundaryHomeomorph_mk hrips g₂ hu h2u,
        relBoundaryHomeomorph_mk hrips g₁ h2u h1_2u]
      simp only [mul_assoc]

theorem relBoundaryAction_smul {X : Set G} {H : κ → Subgroup G}
    {ν : ℕ} (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (g : G) (η : RelCayleyBoundary hrips) :
    let _ := relBoundaryAction hrips
    g • η = relBoundaryHomeomorph hrips g η := rfl

/-- The orbit equivalence relation $E_G^{\partial \hat{\Gamma}}$ on $\partial \hat{\Gamma}$. -/
noncomputable def relBoundaryOrbitRel {X : Set G} {H : κ → Subgroup G}
    {ν : ℕ} (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    Setoid (RelCayleyBoundary hrips) :=
  @MulAction.orbitRel G (RelCayleyBoundary hrips) _ (relBoundaryAction hrips)

theorem relBoundaryOrbitRel_def {X : Set G} {H : κ → Subgroup G}
    {ν : ℕ} (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    relBoundaryOrbitRel hrips =
      @MulAction.orbitRel G (RelCayleyBoundary hrips) _ (relBoundaryAction hrips) := rfl

end RelCayleyBoundarySetup

/-! ### 2. Bowditch Boundary $\partial(G, \mathcal{P})$ and Theorem 2.1 -/

section BowditchBoundarySetup

variable {G : Type*} [Group G] {κ : Type*}

/-- The coned-off Cayley graph $\Gamma_{\mathrm{con}}(G, S, \mathcal{H})$. -/
abbrev ConedOffGraph (S : Set G) (H : κ → Subgroup G) :
    SimpleGraph (G ⊕ Σ k : κ, G ⧸ H k) :=
  Group.conedOffCayleyGraph S H

/-- The Bowditch boundary $\partial(G, \mathcal{P})$ realized as the graph Bowditch boundary of
the coned-off Cayley graph $\Gamma_{\mathrm{con}}(G, S, \mathcal{H})$. -/
abbrev BowditchBoundary {S : Set G} {H : κ → Subgroup G}
    {δ : ℕ} (hrips : (ConedOffGraph S H).IsRipsHyperbolicWith δ) :=
  SimpleGraph.GraphBowditchBoundary hrips (Sum.inl 1)

/-- Left multiplication by `g : G` induces a homeomorphism of $\partial(G, \mathcal{P})$. -/
noncomputable def bowditchBoundaryHomeomorph {S : Set G} {H : κ → Subgroup G}
    {δ : ℕ} (hrips : (ConedOffGraph S H).IsRipsHyperbolicWith δ) (g : G) :
    BowditchBoundary hrips ≃ₜ BowditchBoundary hrips :=
  (Group.conedOffLeftMulIso S H g).graphBowditchBoundaryHomeomorph hrips hrips
    (Sum.inl 1) (Sum.inl 1)

/-- Left-multiplication action of `G` on $\partial(G, \mathcal{P})$. -/
@[instance_reducible]
noncomputable def bowditchBoundaryAction {S : Set G} {H : κ → Subgroup G}
    {δ : ℕ} (hrips : (ConedOffGraph S H).IsRipsHyperbolicWith δ) :
    MulAction G (BowditchBoundary hrips) where
  smul g z := bowditchBoundaryHomeomorph hrips g z
  one_smul z := by
    let _ : MetricSpace (G ⊕ Σ k : κ, G ⧸ H k) := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic (G ⊕ Σ k : κ, G ⧸ H k) := hrips.isGromovHyperbolic
    let _ : Metric.IsRoughlyGeodesic (G ⊕ Σ k : κ, G ⧸ H k) :=
      isRoughlyGeodesic_of_connected hrips.connected
    apply Subtype.ext
    rcases z.1.eq_inl_or_eq_inr with ⟨v, hv⟩ | ⟨ζ, hζ⟩
    · change (Group.conedOffLeftMulIso S H 1).bowditchCompactificationHomeomorph
        hrips hrips (Sum.inl 1) (Sum.inl 1) z.1 = z.1
      rw [hv, SimpleGraph.Iso.bowditchCompactificationHomeomorph_inl]
      congr 1
      cases v with
      | inl x => rw [Group.conedOffLeftMulIso_apply_inl, one_mul]
      | inr c =>
        rcases c with ⟨k, q⟩
        rw [Group.conedOffLeftMulIso_apply_inr, one_smul]
    · change (Group.conedOffLeftMulIso S H 1).bowditchCompactificationHomeomorph
        hrips hrips (Sum.inl 1) (Sum.inl 1) z.1 = z.1
      rw [hζ, SimpleGraph.Iso.bowditchCompactificationHomeomorph_inr]
      congr 1
      induction ζ using Metric.GromovBoundary.ind with
      | h u hu =>
        simp only [Metric.gromovBoundaryHomeomorph_apply, Metric.gromovBoundaryMap_mk]
        congr 1; funext n
        change (Group.conedOffLeftMulIso S H 1) (u n) = u n
        cases u n with
        | inl x => rw [Group.conedOffLeftMulIso_apply_inl, one_mul]
        | inr c =>
          rcases c with ⟨k, q⟩
          rw [Group.conedOffLeftMulIso_apply_inr, one_smul]
  mul_smul g₁ g₂ z := by
    let _ : MetricSpace (G ⊕ Σ k : κ, G ⧸ H k) := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic (G ⊕ Σ k : κ, G ⧸ H k) := hrips.isGromovHyperbolic
    let _ : Metric.IsRoughlyGeodesic (G ⊕ Σ k : κ, G ⧸ H k) :=
      isRoughlyGeodesic_of_connected hrips.connected
    apply Subtype.ext
    rcases z.1.eq_inl_or_eq_inr with ⟨v, hv⟩ | ⟨ζ, hζ⟩
    · change (Group.conedOffLeftMulIso S H (g₁ * g₂)).bowditchCompactificationHomeomorph
        hrips hrips (Sum.inl 1) (Sum.inl 1) z.1 =
        (Group.conedOffLeftMulIso S H g₁).bowditchCompactificationHomeomorph
          hrips hrips (Sum.inl 1) (Sum.inl 1)
          ((Group.conedOffLeftMulIso S H g₂).bowditchCompactificationHomeomorph
            hrips hrips (Sum.inl 1) (Sum.inl 1) z.1)
      rw [hv, SimpleGraph.Iso.bowditchCompactificationHomeomorph_inl,
        SimpleGraph.Iso.bowditchCompactificationHomeomorph_inl,
        SimpleGraph.Iso.bowditchCompactificationHomeomorph_inl]
      congr 1
      cases v with
      | inl x =>
        rw [Group.conedOffLeftMulIso_apply_inl, Group.conedOffLeftMulIso_apply_inl,
          Group.conedOffLeftMulIso_apply_inl, mul_assoc]
      | inr c =>
        rcases c with ⟨k, q⟩
        rw [Group.conedOffLeftMulIso_apply_inr, Group.conedOffLeftMulIso_apply_inr,
          Group.conedOffLeftMulIso_apply_inr, mul_smul]
    · change (Group.conedOffLeftMulIso S H (g₁ * g₂)).bowditchCompactificationHomeomorph
        hrips hrips (Sum.inl 1) (Sum.inl 1) z.1 =
        (Group.conedOffLeftMulIso S H g₁).bowditchCompactificationHomeomorph
          hrips hrips (Sum.inl 1) (Sum.inl 1)
          ((Group.conedOffLeftMulIso S H g₂).bowditchCompactificationHomeomorph
            hrips hrips (Sum.inl 1) (Sum.inl 1) z.1)
      rw [hζ, SimpleGraph.Iso.bowditchCompactificationHomeomorph_inr,
        SimpleGraph.Iso.bowditchCompactificationHomeomorph_inr,
        SimpleGraph.Iso.bowditchCompactificationHomeomorph_inr]
      congr 1
      induction ζ using Metric.GromovBoundary.ind with
      | h u hu =>
        simp only [Metric.gromovBoundaryHomeomorph_apply, Metric.gromovBoundaryMap_mk]
        congr 1; funext n
        change (Group.conedOffLeftMulIso S H (g₁ * g₂)) (u n) =
          (Group.conedOffLeftMulIso S H g₁) ((Group.conedOffLeftMulIso S H g₂) (u n))
        cases u n with
        | inl x =>
          rw [Group.conedOffLeftMulIso_apply_inl, Group.conedOffLeftMulIso_apply_inl,
            Group.conedOffLeftMulIso_apply_inl, mul_assoc]
        | inr c =>
          rcases c with ⟨k, q⟩
          rw [Group.conedOffLeftMulIso_apply_inr, Group.conedOffLeftMulIso_apply_inr,
            Group.conedOffLeftMulIso_apply_inr, mul_smul]

/-- The orbit equivalence relation $E_G^{\partial(G, \mathcal{P})}$ on the Bowditch boundary. -/
noncomputable def bowditchBoundaryOrbitRel {S : Set G} {H : κ → Subgroup G}
    {δ : ℕ} (hrips : (ConedOffGraph S H).IsRipsHyperbolicWith δ) :
    Setoid (BowditchBoundary hrips) :=
  @MulAction.orbitRel G (BowditchBoundary hrips) _ (bowditchBoundaryAction hrips)

/-- The canonical homeomorphism between $\partial \hat{\Gamma}$ and the Gromov boundary of
the coned-off Cayley graph $\Gamma_{\mathrm{con}}(G, S, \mathcal{H})$ induced by the vertex
inclusion $G \hookrightarrow \Gamma_{\mathrm{con}}(G, S, \mathcal{H})$. -/
noncomputable def relToConedOffBoundaryHomeomorph {X S : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    {H : κ → Subgroup G} {ν δ : ℕ}
    (hrips_rel : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (hrips_con : (ConedOffGraph S H).IsRipsHyperbolicWith δ) :
    RelCayleyBoundary hrips_rel ≃ₜ
      @Metric.GromovBoundary (G ⊕ Σ k : κ, G ⧸ H k)
        hrips_con.connected.metricSpace.toPseudoMetricSpace (Sum.inl 1)
        hrips_con.isGromovHyperbolic :=
  let _ : MetricSpace G := hrips_rel.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips_rel.isGromovHyperbolic
  let _ : Metric.IsRoughlyGeodesic G := isRoughlyGeodesic_of_connected hrips_rel.connected
  let _ : MetricSpace (G ⊕ Σ k : κ, G ⧸ H k) := hrips_con.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic (G ⊕ Σ k : κ, G ⧸ H k) := hrips_con.isGromovHyperbolic
  let _ : Metric.IsRoughlyGeodesic (G ⊕ Σ k : κ, G ⧸ H k) :=
    isRoughlyGeodesic_of_connected hrips_con.connected
  have hqi := Group.exists_isQuasiIsometry_inl_relCayley_to_conedOff hX_fin hX_gen hS_fin hS_gen H
  Metric.gromovBoundaryHomeomorph hqi.choose_spec.choose_spec.1 (1 : G) (Sum.inl 1)

/-- **Theorem 2.1 (`\label{2.bb}`)**: The canonical $G$-equivariant map
$\partial \hat{\Gamma} \to \partial(G, \mathcal{P})$ induced by the vertex inclusion
$G \hookrightarrow \Gamma_{\mathrm{con}}(G, S, \mathcal{H})$. -/
noncomputable def bowditchBoundaryEmbedding {X S : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    {H : κ → Subgroup G} {ν δ : ℕ}
    (hrips_rel : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (hrips_con : (ConedOffGraph S H).IsRipsHyperbolicWith δ)
    (η : RelCayleyBoundary hrips_rel) : BowditchBoundary hrips_con :=
  SimpleGraph.GraphBowditchBoundary.inr hrips_con (Sum.inl 1)
    (relToConedOffBoundaryHomeomorph hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con η)

/-- **Theorem 2.1 (`\label{2.bb}`, embedding)**: `bowditchBoundaryEmbedding` is a topological
embedding $\partial \hat{\Gamma} \hookrightarrow \partial(G, \mathcal{P})$. -/
theorem isEmbedding_bowditchBoundaryEmbedding {X S : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    {H : κ → Subgroup G} {ν δ : ℕ}
    (hrips_rel : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (hrips_con : (ConedOffGraph S H).IsRipsHyperbolicWith δ)
    (hfine_con : (ConedOffGraph S H).IsFine) :
    Topology.IsEmbedding
      (bowditchBoundaryEmbedding hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con) :=
  (SimpleGraph.GraphBowditchBoundary.isEmbedding_inr hrips_con hfine_con (Sum.inl 1)).comp
    (relToConedOffBoundaryHomeomorph hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con).isEmbedding

/-- **Theorem 2.1 (`\label{2.bb}`, $G$-equivariance)**: `bowditchBoundaryEmbedding` intertwines
the left-multiplication actions of `G` on $\partial \hat{\Gamma}$ and
$\partial(G, \mathcal{P})$. -/
theorem bowditchBoundaryEmbedding_smul {X S : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    {H : κ → Subgroup G} {ν δ : ℕ}
    (hrips_rel : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (hrips_con : (ConedOffGraph S H).IsRipsHyperbolicWith δ)
    (g : G) (η : RelCayleyBoundary hrips_rel) :
    let _ := relBoundaryAction hrips_rel
    let _ := bowditchBoundaryAction hrips_con
    bowditchBoundaryEmbedding hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con (g • η) =
      g • bowditchBoundaryEmbedding hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con η := by
  let _ : MetricSpace G := hrips_rel.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips_rel.isGromovHyperbolic
  let _ : Metric.IsRoughlyGeodesic G := isRoughlyGeodesic_of_connected hrips_rel.connected
  let _ : MetricSpace (G ⊕ Σ k : κ, G ⧸ H k) := hrips_con.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic (G ⊕ Σ k : κ, G ⧸ H k) := hrips_con.isGromovHyperbolic
  let _ : Metric.IsRoughlyGeodesic (G ⊕ Σ k : κ, G ⧸ H k) :=
    isRoughlyGeodesic_of_connected hrips_con.connected
  apply Subtype.ext
  change SimpleGraph.BowditchCompactification.inr hrips_con (Sum.inl 1) _ =
    (Group.conedOffLeftMulIso S H g).bowditchCompactificationHomeomorph
      hrips_con hrips_con (Sum.inl 1) (Sum.inl 1)
      (SimpleGraph.BowditchCompactification.inr hrips_con (Sum.inl 1) _)
  rw [SimpleGraph.Iso.bowditchCompactificationHomeomorph_inr]
  congr 1
  induction η using Metric.GromovBoundary.ind with
  | h u hu =>
    have hgu := (Group.relCayleyLeftMulIso X H g).isGromovSeq hrips_rel.connected
      hrips_rel.connected 1 1 hu
    change relToConedOffBoundaryHomeomorph hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con
        (relBoundaryHomeomorph hrips_rel g (Metric.GromovBoundary.mk u hu)) =
      Metric.gromovBoundaryHomeomorph
        ((Group.conedOffLeftMulIso S H g).isometryEquiv
          hrips_con.connected hrips_con.connected).isQuasiIsometry
        (Sum.inl 1) (Sum.inl 1)
        (relToConedOffBoundaryHomeomorph hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con
          (Metric.GromovBoundary.mk u hu))
    rw [relBoundaryHomeomorph_mk hrips_rel g hu hgu]
    simp only [relToConedOffBoundaryHomeomorph, Metric.gromovBoundaryHomeomorph_apply,
      Metric.gromovBoundaryMap_mk]
    change Metric.GromovBoundary.mk (fun n ↦ Sum.inl (g * u n)) _ =
      Metric.GromovBoundary.mk (fun n ↦ Group.conedOffLeftMulIso S H g (Sum.inl (u n))) _
    congr 1

/-- **Theorem 2.1 (`\label{2.bb}`, countable complement)**: the image of
$\partial \hat{\Gamma} \hookrightarrow \partial(G, \mathcal{P})$ has countable complement
consisting of cone vertices of infinite peripheral cosets. -/
theorem countable_compl_range_bowditchBoundaryEmbedding [Countable G] [Countable κ] {X S : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    {H : κ → Subgroup G} {ν δ : ℕ}
    (hrips_rel : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (hrips_con : (ConedOffGraph S H).IsRipsHyperbolicWith δ) :
    (Set.range
      (bowditchBoundaryEmbedding hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con))ᶜ.Countable := by
  have _ : ∀ k : κ, Countable (G ⧸ H k) := fun k ↦ Quotient.countable
  let φ := relToConedOffBoundaryHomeomorph hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con
  have hsub : Subtype.val '' (Set.range
      (bowditchBoundaryEmbedding hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con))ᶜ ⊆
      Set.range (SimpleGraph.BowditchCompactification.inl hrips_con (Sum.inl 1)) := by
    rintro _ ⟨z, hz, rfl⟩
    rcases z.1.eq_inl_or_eq_inr with ⟨v, hv⟩ | ⟨ζ, hζ⟩
    · exact ⟨v, hv.symm⟩
    · exfalso; apply hz
      refine ⟨φ.symm ζ, Subtype.ext ?_⟩
      change (SimpleGraph.BowditchCompactification.inr hrips_con (Sum.inl 1)
        (φ (φ.symm ζ))) = z.1
      rw [φ.apply_symm_apply, ← hζ]
  have hinj : Function.Injective (Subtype.val : BowditchBoundary hrips_con → _) :=
    Subtype.val_injective
  have hcnt := ((Set.countable_range _).mono hsub).preimage hinj
  rwa [Set.preimage_image_eq _ hinj] at hcnt

/-- **Theorem 2.1 (`\label{2.bb}`, hyperfiniteness transfer)**: if the action of `G` on
$\partial \hat{\Gamma}$ induces a hyperfinite Borel equivalence relation, then the action of
`G` on the Bowditch boundary $\partial(G, \mathcal{P})$ also induces a hyperfinite Borel
equivalence relation. -/
theorem isHyperfiniteBorel_bowditch_of_relBoundary [Countable G] [Countable κ] {X S : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    {H : κ → Subgroup G} {ν δ : ℕ}
    (hrips_rel : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (hrips_con : (ConedOffGraph S H).IsRipsHyperbolicWith δ)
    (hfine_con : (ConedOffGraph S H).IsFine)
    (hrel_hyp : @Setoid.IsHyperfiniteBorel _ (borel _) (relBoundaryOrbitRel hrips_rel)) :
    @Setoid.IsHyperfiniteBorel _ (borel _) (bowditchBoundaryOrbitRel hrips_con) := by
  have _ : ∀ k : κ, Countable (G ⧸ H k) := fun k ↦ Quotient.countable
  let _ : MeasurableSpace (RelCayleyBoundary hrips_rel) := borel _
  let _ : BorelSpace (RelCayleyBoundary hrips_rel) := ⟨rfl⟩
  let _ : PolishSpace (RelCayleyBoundary hrips_rel) := hrips_rel.polishSpace_gromovBoundary 1
  let _ : MeasurableSpace (BowditchBoundary hrips_con) := borel _
  let _ : BorelSpace (BowditchBoundary hrips_con) := ⟨rfl⟩
  let _ : PolishSpace (BowditchBoundary hrips_con) :=
    SimpleGraph.GraphBowditchBoundary.polishSpace hrips_con hfine_con (Sum.inl 1)
  let _ := relBoundaryAction hrips_rel
  let _ := bowditchBoundaryAction hrips_con
  have _ : MeasurableConstSMul G (BowditchBoundary hrips_con) :=
    ⟨fun g ↦ (bowditchBoundaryHomeomorph hrips_con g).continuous.measurable⟩
  have hemb := isEmbedding_bowditchBoundaryEmbedding hX_fin hX_gen hS_fin hS_gen
    hrips_rel hrips_con hfine_con
  exact MulAction.isHyperfiniteBorel_orbitRel_of_injective_equivariant_countable_compl
    hemb.continuous.measurable hemb.injective
    (bowditchBoundaryEmbedding_smul hX_fin hX_gen hS_fin hS_gen hrips_rel hrips_con)
    (countable_compl_range_bowditchBoundaryEmbedding hX_fin hX_gen hS_fin hS_gen
      hrips_rel hrips_con)
    hrel_hyp

end BowditchBoundarySetup

/-! ### 3. Geodesic Ray Bundles, Horofunctions, Sectors, and Special Vertices (Defs 2.2–2.6) -/

section RayBundleDefs

variable {G : Type*} [Group G] {κ : Type*}

/-- **Definition 2.2 (`\label{2.1}`)**: The set $\mathrm{CGR}(x, \eta)$ of combinatorial
geodesic rays in $\hat{\Gamma}$ starting at $x \in G$ and converging to $\eta \in \partial
\hat{\Gamma}$. -/
def cgrSet {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) : Set (ℕ → G) :=
  SimpleGraph.cgrSet hrips 1 x η

theorem cgrSet_def {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) :
    cgrSet hrips x η = SimpleGraph.cgrSet hrips 1 x η := rfl

/-- **Definition 2.3 (unlabelled, $\mathrm{Geo}_0$)**: The union $\mathrm{Geo}_0(x, \eta) =
\bigcup_{\gamma \in \mathrm{CGR}(x, \eta)} \gamma(\mathbb{N})$ of all combinatorial geodesic rays
from $x$ to $\eta$. -/
def geoZeroSet {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) : Set G :=
  SimpleGraph.geodesicRayBundle hrips 1 x η

theorem geoZeroSet_def {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) :
    geoZeroSet hrips x η = SimpleGraph.geodesicRayBundle hrips 1 x η := rfl

/-- **Definition 2.3 (unlabelled, $\mathrm{Geo}$)**: The $\nu$-neighborhood $\mathrm{Geo}(x, \eta)
= \{y \in \hat{\Gamma} : \exists z \in \mathrm{Geo}_0(x, \eta), d_{\hat{\Gamma}}(y, z) \le \nu\}$.
-/
def geoNuSet {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) : Set G :=
  {y : G | ∃ z ∈ geoZeroSet hrips x η, (RelCayleyGraph X H).dist y z ≤ ν}

/-- **Definition 2.4 (`\label{2.4}`, horoboundary)**: The horofunction boundary
$\partial_h \hat{\Gamma}$ of $\hat{\Gamma}$ based at `1 : G`. -/
abbrev RelHoroboundary {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :=
  @Metric.HorofunctionCompactification G hrips.connected.metricSpace.toPseudoMetricSpace 1

/-- **Definition 2.4 (`\label{2.4}`, $\psi$)**: The map $\psi : \mathrm{CGR}(x, \eta) \to
\partial_h \hat{\Gamma}$ sending a ray $\gamma$ to its Busemann horofunction limit. -/
noncomputable def cgrHoroLimit {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) {γ : ℕ → G}
    (hγ : (RelCayleyGraph X H).IsCombGeodesicRay γ) :
    RelHoroboundary hrips :=
  SimpleGraph.cgrHoroLimit hrips.connected 1 hγ

/-- **Definition 2.4 (`\label{2.4}`, $\mathrm{Horo}(x, \eta)$)**: The image
$\mathrm{Horo}(x, \eta) = \psi(\mathrm{CGR}(x, \eta)) \subseteq \partial_h \hat{\Gamma}$. -/
def horoLimitSet {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) : Set (RelHoroboundary hrips) :=
  SimpleGraph.horoLimitSet hrips 1 η

theorem horoLimitSet_def {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) :
    horoLimitSet hrips η = SimpleGraph.horoLimitSet hrips 1 η := rfl

/-- **Definition 2.5 (`\label{2.5}`)**: The sector $S(x, \eta, h)$ of vertices in
$\mathrm{Geo}_0(x, \eta)$ lying on rays from $x$ to $\eta$ with horofunction limit $h$. -/
def sector {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) (h : RelHoroboundary hrips) : Set G :=
  SimpleGraph.combSector hrips 1 x η h

theorem sector_def {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) (h : RelHoroboundary hrips) :
    sector hrips x η h = SimpleGraph.combSector hrips 1 x η h := rfl

/-- **Definition 2.6 (`\label{2.7}`, special vertices)**: The set $\mathrm{Spec}(x, \eta)$ of
$\eta$-special vertices $y \in \mathrm{Geo}(x, \eta)$ for which $|\mathrm{Horo}(y, \eta)| = 1$. -/
def specialVertices {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) : Set G :=
  SimpleGraph.specialVertices hrips 1 η

theorem specialVertices_def {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) :
    specialVertices hrips η = SimpleGraph.specialVertices hrips 1 η := rfl

/-- **Definition 2.6 (`\label{2.7}`, $h_{y, \eta}$)**: The unique horofunction in
$\mathrm{Horo}(y, \eta)$ for an $\eta$-special vertex $y \in \mathrm{Spec}(x, \eta)$. -/
noncomputable def specialHoroLimit {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    {η : RelCayleyBoundary hrips} {y : G}
    (hy : y ∈ specialVertices hrips η) : RelHoroboundary hrips :=
  SimpleGraph.specialHoroLimit hrips 1 hy

/-- **Definition 2.6 (`\label{2.7}`, $M(x, \eta)$)**: The minimal special set $M(x, \eta)$ of
vertices $y \in \mathrm{Geo}_0(x, \eta) \cap \mathrm{Spec}(x, \eta)$ minimizing
$d_{\hat{\Gamma}}(x, y)$ among vertices with the same special horofunction $h_{y, \eta} = h$. -/
def minSpecialSet {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) (h : RelHoroboundary hrips) : Set G :=
  SimpleGraph.minSpecialSet hrips 1 x η h

theorem minSpecialSet_def {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) (h : RelHoroboundary hrips) :
    minSpecialSet hrips x η h = SimpleGraph.minSpecialSet hrips 1 x η h := rfl

/-- **Definition 2.6 (`\label{2.7}`, $\mathrm{CGR}_1(x, \eta)$)**: The modified bundle of
combinatorial geodesic rays starting at $x$ that pass through some minimal special vertex
$y \in M(x, \eta)$ and thereafter follow a ray in $S(y, \eta, h_{y, \eta})$. -/
def modifiedCgrSet {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) : Set (ℕ → G) :=
  {γ : ℕ → G | ∃ (hγ : γ ∈ cgrSet hrips x η),
    ∃ h ∈ horoLimitSet hrips η, ∃ y ∈ minSpecialSet hrips x η h,
      ∃ n : ℕ, γ n = y ∧ cgrHoroLimit hrips (hγ.1.shift n) = h}

/-- **Definition 2.6 (`\label{2.7}`, $\mathrm{Geo}_1(x, \eta)$)**: The modified geodesic ray
bundle $\mathrm{Geo}_1(x, \eta) = \bigcup_{h \in \mathrm{Horo}(x, \eta)} \bigcup_{y \in M(x, \eta)}
S(y, \eta, h)$. -/
def geoOneSet {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) : Set G :=
  SimpleGraph.modifiedGeodesicRayBundle hrips 1 x η

theorem geoOneSet_def {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) :
    geoOneSet hrips x η = SimpleGraph.modifiedGeodesicRayBundle hrips 1 x η := rfl

end RayBundleDefs

end Papers.arxiv_2212_00236
