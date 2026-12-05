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

public import Papers.arxiv_2212_00236.SequentialCompactness

/-!
# Lusin–Novikov Uniformization and Borel Definability Claims (`arXiv:2212.00236` §4)

Formalizes Borel definability Claims 4.6–4.13 of Chris Karpinski, *"Hyperfiniteness of boundary
actions of relatively hyperbolic groups"* (`arXiv:2212.00236`):

- **Claim 4.6 (`\label{4.6}`)**: Bounded-section Lusin–Novikov uniformization
  $\xi_0, \dots, \xi_{B-1} : \partial \hat{\Gamma} \to \partial_h \hat{\Gamma}$ of $M$ and Borel
  measurability of sector graphs $Q_i = \{(\eta, g, h) \mid h \in Q(g, \xi_i(\eta))\}$
  (`horoSectionFn`, `measurable_horoSectionFn`, `measurableSet_sectorSectionRelSet`).
- **Claim 4.7 (`\label{4.7}`)**: Borel measurability of special vertices
  $P = \{(\eta, h) \mid h \in \hat{\Gamma}_{s, \eta}\}$ (`measurableSet_specialVerticesRelSet`).
- **Claim 4.8 (`\label{4.8}`)**: Borel measurability of canonical horofunction limits
  $P_1 = \{(\xi, \eta, h) \mid h \in \hat{\Gamma}_{s, \eta}, \xi = \xi_{h, \eta}\}$
  (`measurableSet_specialHoroLimitRelSet`).
- **Claim 4.9 (`\label{4.9}`)**: Borel measurability of minimal special sets
  $L = \{(h, \xi, \eta) \mid h \in Y(1, \xi), \xi \in \Xi(\eta)\}$
  (`measurableSet_minSpecialRelSet`).
- **Claim 4.10 (`\label{4.10}`)**: Borel measurability of witness quadruples
  $B = \{(g, h, \xi, \eta) \mid g \in Q(h, \xi), h \in Y(1, \xi), \xi \in \Xi(\eta)\}$
  (`measurableSet_geoOneWitnessRelSet`).
- **Claim 4.11 (`\label{4.11}`)**: Borel measurability of modified geodesic ray bundles
  $A = \{(\eta, g) \mid g \in \mathrm{Geo}_1(1, \eta)\}$ (`measurableSet_geoOneRelSet`).
- **Claim 4.12 (`\label{4.12}`)**: Borel measurability of modified-bundle finite ray prefixes
  $D = \{(\eta, u) \mid u(0) \in \mathrm{Geo}_1(1, \eta), u \text{ extends to }
  \mathrm{CGR}(u(0), \eta)\}$ (`measurableSet_geoOnePrefixCgrSet`).
- **Claim 4.13 (`\label{4.13}`)**: Borel measurability of minimal infinite-occurrence matrix
  graphs $S_n = \{(\eta, s) \mid s = s_n^\eta\}$ (`measurableSet_minInfMatrixGraph`).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology

namespace Papers.arxiv_2212_00236

section BorelClaimsSixToThirteen

variable {G : Type*} [Group G] [Countable G] {κ : Type*}

/-- Bounded-section Lusin–Novikov Borel section maps
$\xi_0, \dots, \xi_{B-1} : \partial \hat{\Gamma} \to \partial_h \hat{\Gamma}$ enumerating
$\Xi(\eta)$ for every $\eta \in \partial \hat{\Gamma}$ (Claim 4.6). -/
noncomputable def horoSectionFn {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (i : Fin (cgrSliceBound X ν)) (η : RelCayleyBoundary hrips) : RelHoroboundary hrips :=
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelHoroboundary hrips) :=
    hrips.connected.polishSpace_horofunctionCompactification 1
  have _ : Nonempty (RelHoroboundary hrips) := ⟨Metric.horofunctionEmb 1 1⟩
  Descriptive.borelSectionFn
    {p : RelCayleyBoundary hrips × RelHoroboundary hrips | p.2 ∈ horoLimitSet hrips p.1}
    (cgrSliceBound X ν) i η

omit [Countable G] in
private theorem horoLimitRelSection_encard_le {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (μ : RelCayleyBoundary hrips) :
    (Descriptive.verticalSection
      {p : RelCayleyBoundary hrips × RelHoroboundary hrips | p.2 ∈ horoLimitSet hrips p.1}
      μ).encard ≤ cgrSliceBound X ν := by
  obtain ⟨hfin, hle⟩ := SimpleGraph.finite_horoLimitSet_and_ncard_le hrips 1 μ fun j ↦ by
    obtain ⟨hfin', hle'⟩ := finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips 1 μ j
    rw [← cgrSet_def, ← hfin'.cast_ncard_eq]
    exact ENat.natCast_le_natCast.mpr hle'
  have hsec : Descriptive.verticalSection
      {p : RelCayleyBoundary hrips × RelHoroboundary hrips | p.2 ∈ horoLimitSet hrips p.1} μ =
      SimpleGraph.horoLimitSet hrips 1 μ := rfl
  rw [hsec, ← hfin.cast_ncard_eq]
  exact ENat.natCast_le_natCast.mpr hle

theorem horoSectionFn_mem_horoLimitSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (i : Fin (cgrSliceBound X ν)) (η : RelCayleyBoundary hrips) :
    horoSectionFn hrips i η ∈ horoLimitSet hrips η := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelHoroboundary hrips) :=
    hrips.connected.polishSpace_horofunctionCompactification 1
  have _ : Nonempty (RelHoroboundary hrips) := ⟨Metric.horofunctionEmb 1 1⟩
  let M : Set (RelCayleyBoundary hrips × RelHoroboundary hrips) :=
    {p | p.2 ∈ horoLimitSet hrips p.1}
  have hη_fst : η ∈ Prod.fst '' M := by
    obtain ⟨γ, hγ⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips 1 η
    exact ⟨(η, SimpleGraph.cgrHoroLimit hrips.connected 1 hγ.1),
      ⟨γ, hγ.1, hγ.2.1, hγ.2.2, rfl⟩, rfl⟩
  have hrng := Descriptive.range_borelSectionFn_eq_verticalSection
    (horoLimitRelSection_encard_le hX_fin hX_gen hslim hrips) hη_fst
  have hmem : horoSectionFn hrips i η ∈
      Set.range (fun j : Fin (cgrSliceBound X ν) ↦ horoSectionFn hrips j η) := ⟨i, rfl⟩
  change horoSectionFn hrips i η ∈
    Set.range (fun j : Fin (cgrSliceBound X ν) ↦
      Descriptive.borelSectionFn M (cgrSliceBound X ν) j η) at hmem
  rw [hrng, Descriptive.mem_verticalSection] at hmem
  exact hmem

theorem exists_horoSectionFn_eq {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    {η : RelCayleyBoundary hrips} {ξ : RelHoroboundary hrips}
    (hξ : ξ ∈ horoLimitSet hrips η) :
    ∃ i : Fin (cgrSliceBound X ν), horoSectionFn hrips i η = ξ := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelHoroboundary hrips) :=
    hrips.connected.polishSpace_horofunctionCompactification 1
  have _ : Nonempty (RelHoroboundary hrips) := ⟨Metric.horofunctionEmb 1 1⟩
  let M : Set (RelCayleyBoundary hrips × RelHoroboundary hrips) :=
    {p | p.2 ∈ horoLimitSet hrips p.1}
  have hη_fst : η ∈ Prod.fst '' M := ⟨(η, ξ), hξ, rfl⟩
  have hrng := Descriptive.range_borelSectionFn_eq_verticalSection
    (horoLimitRelSection_encard_le hX_fin hX_gen hslim hrips) hη_fst
  have hmem : ξ ∈ Descriptive.verticalSection M η := hξ
  rw [← hrng] at hmem
  exact hmem

private theorem polishRelBoundaryOfRips {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    PolishSpace (RelCayleyBoundary hrips) := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  exact hrips.polishSpace_gromovBoundary 1

private theorem polishHoroboundaryOfRips {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    PolishSpace (RelHoroboundary hrips) := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  exact hrips.connected.polishSpace_horofunctionCompactification 1

/-- **Claim 4.6 (`\label{4.6}`, Borel uniformization)**: Each section map `horoSectionFn hrips i`
is Borel measurable. -/
theorem measurable_horoSectionFn {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (i : Fin (cgrSliceBound X ν)) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
    Measurable (horoSectionFn hrips i) := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := polishRelBoundaryOfRips hrips
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelHoroboundary hrips) := polishHoroboundaryOfRips hrips
  have _ : Nonempty (RelHoroboundary hrips) := ⟨Metric.horofunctionEmb 1 1⟩
  let M : Set (RelCayleyBoundary hrips × RelHoroboundary hrips) :=
    {p | p.2 ∈ horoLimitSet hrips p.1}
  have hM_meas : MeasurableSet M := measurableSet_horoLimitRelSet hX_fin hX_gen hslim hrips
  exact hM_meas.measurable_borelSectionFn
    (horoLimitRelSection_encard_le hX_fin hX_gen hslim hrips) i

omit [Countable G] in
private theorem discreteBorelSpaceOfRips {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : MeasurableSpace G := ⊤
    BorelSpace G := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  let _ : MeasurableSpace G := ⊤
  exact ⟨borel_eq_top_of_discrete.symm⟩

/-- **Claim 4.6 (`\label{4.6}`, sector relations $Q_i$)**: For each
$i \in \{0, \dots, B-1\}$, the sector relation
$Q_i = \{(\eta, g, h) \in \partial \hat{\Gamma} \times G^2 : h \in Q(g, \xi_i(\eta))\}$
is Borel in $\partial \hat{\Gamma} \times G^2$. -/
theorem measurableSet_sectorSectionRelSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (i : Fin (cgrSliceBound X ν)) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    let _ : MeasurableSpace G := ⊤
    MeasurableSet {p : RelCayleyBoundary hrips × G × G |
      p.2.2 ∈ sector hrips p.2.1 p.1 (horoSectionFn hrips i p.1)} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  let _ : MeasurableSpace G := ⊤
  have _ : BorelSpace G := discreteBorelSpaceOfRips hrips
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  have hξ_meas := measurable_horoSectionFn hX_fin hX_gen hslim hrips i
  have heq : {p : RelCayleyBoundary hrips × G × G |
      p.2.2 ∈ sector hrips p.2.1 p.1 (horoSectionFn hrips i p.1)} =
      ⋂ (g : G) (h : G),
        ((fun p : RelCayleyBoundary hrips × G × G ↦ (p.2.1, p.2.2)) ⁻¹' {(g, h)}ᶜ) ∪
        {p : RelCayleyBoundary hrips × G × G |
          (horoSectionFn hrips i p.1).1 h - (horoSectionFn hrips i p.1).1 g =
            -((RelCayleyGraph X H).dist g h : ℝ)} := by
    ext ⟨η, g₀, h₀⟩
    have hξ_mem := horoSectionFn_mem_horoLimitSet hX_fin hX_gen hslim hrips i η
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_preimage, mem_compl_iff,
      mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro hsec g h
      by_cases hgh : g₀ = g ∧ h₀ = h
      · rcases hgh with ⟨rfl, rfl⟩
        right
        exact (SimpleGraph.mem_combSector_iff_horofunction hrips 1 g₀ hξ_mem h₀).mp hsec
      · exact Or.inl hgh
    · intro hall
      rcases hall g₀ h₀ with hne | horo
      · exact (hne ⟨rfl, rfl⟩).elim
      · exact (SimpleGraph.mem_combSector_iff_horofunction hrips 1 g₀ hξ_mem h₀).mpr horo
  rw [heq]
  refine MeasurableSet.iInter fun g ↦ MeasurableSet.iInter fun h ↦ ?_
  refine MeasurableSet.union ?_ ?_
  · exact ((isClosed_discrete {(g, h)}ᶜ).preimage continuous_snd).measurableSet
  · have hm1 : Measurable fun p : RelCayleyBoundary hrips × G × G ↦
        (horoSectionFn hrips i p.1).1 h - (horoSectionFn hrips i p.1).1 g :=
      Measurable.sub
        ((((continuous_eval_const h).comp continuous_subtype_val).measurable).comp
          (hξ_meas.comp measurable_fst))
        ((((continuous_eval_const g).comp continuous_subtype_val).measurable).comp
          (hξ_meas.comp measurable_fst))
    exact hm1.measurableSet_eq_of_standardBorel measurable_const

/-- **Claim 4.7 (`\label{4.7}`)**: The set
$P = \{(\eta, h) \in \partial \hat{\Gamma} \times G : h \in \hat{\Gamma}_{s, \eta}\}$
of $\eta$-special vertices is Borel in $\partial \hat{\Gamma} \times G$. -/
theorem measurableSet_specialVerticesRelSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    let _ : MeasurableSpace G := ⊤
    MeasurableSet {p : RelCayleyBoundary hrips × G | p.2 ∈ specialVertices hrips p.1} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace G := ⊤
  have _ : BorelSpace G := discreteBorelSpaceOfRips hrips
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  let _ : MeasurableSpace (FinVertexPrefix G) := ⊤
  have _ : DiscreteMeasurableSpace (FinVertexPrefix G) := ⟨fun _ ↦ trivial⟩
  let F : Set (RelCayleyBoundary hrips × G × FinVertexPrefix G) :=
    {q | ∃ γ ∈ cgrSet hrips q.2.1 q.1, ∀ i : Fin (q.2.2.1 + 1), γ i.1 = q.2.2.2 i}
  let Q : Fin (cgrSliceBound X ν) → Set (RelCayleyBoundary hrips × G × G) := fun i ↦
    {q | q.2.2 ∈ sector hrips q.2.1 q.1 (horoSectionFn hrips i q.1)}
  have hF_meas : MeasurableSet F := measurableSet_finitePrefixCgrSet hX_fin hX_gen hslim hrips
  have hQ_meas : ∀ i, MeasurableSet (Q i) :=
    fun i ↦ measurableSet_sectorSectionRelSet hX_fin hX_gen hslim hrips i
  have heq : {p : RelCayleyBoundary hrips × G | p.2 ∈ specialVertices hrips p.1} =
      ⋂ (n : ℕ), ⋃ (u : Fin (n + 1) → G),
        ((fun p : RelCayleyBoundary hrips × G ↦ (p.1, p.2, (⟨n, u⟩ : FinVertexPrefix G))) ⁻¹' F) ∩
        ⋂ (i : Fin (cgrSliceBound X ν)) (k : Fin (n + 1)),
          ((fun p : RelCayleyBoundary hrips × G ↦ (p.1, p.2, u k)) ⁻¹' Q i) := by
    ext ⟨η, h⟩
    simp only [specialVertices_def, SimpleGraph.mem_specialVertices_iff, mem_ofPred_eq,
      mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨γ, hγ, hγ_sec⟩ n
      refine ⟨fun k : Fin (n + 1) ↦ γ k.1, ⟨γ, hγ, fun _ ↦ rfl⟩, fun i k ↦ ?_⟩
      exact hγ_sec k.1 (horoSectionFn hrips i η)
        (horoSectionFn_mem_horoLimitSet hX_fin hX_gen hslim hrips i η)
    · intro hall
      choose u huF huQ using hall
      choose γs hγs_mem hγs_pref using huF
      obtain ⟨γ, _, ψ, hψ_mono, hγ_tend⟩ :=
        (isCompact_cgrSet hX_fin hX_gen hslim hrips h η).tendsto_subseq hγs_mem
      have hpt : ∀ t : ℕ, ∃ K : ℕ, ∀ m ≥ K, γs (ψ m) t = γ t := fun t ↦ by
        have h := (tendsto_pi_nhds.mp hγ_tend t) ((isOpen_discrete {γ t}).mem_nhds rfl)
        exact eventually_atTop.mp h
      have hγ_in : γ ∈ cgrSet hrips h η :=
        (SimpleGraph.isClosed_cgrSet hrips 1 h η).mem_of_tendsto hγ_tend
          (Eventually.of_forall fun m ↦ hγs_mem (ψ m))
      refine ⟨γ, hγ_in, fun t ξ hξ ↦ ?_⟩
      obtain ⟨i, rfl⟩ := exists_horoSectionFn_eq hX_fin hX_gen hslim hrips hξ
      obtain ⟨K, hK⟩ := hpt t
      let m := max K t
      have hm_ge : t ≤ ψ m := le_trans (le_max_right K t) (hψ_mono.id_le m)
      have ht_eq : γ t = u (ψ m) ⟨t, Nat.lt_succ_of_le hm_ge⟩ := by
        rw [← hK m (le_max_left K t), hγs_pref (ψ m) ⟨t, Nat.lt_succ_of_le hm_ge⟩]
      rw [ht_eq]
      exact huQ (ψ m) i ⟨t, Nat.lt_succ_of_le hm_ge⟩
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun u ↦ ?_
  refine MeasurableSet.inter ?_ ?_
  · exact (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) hF_meas
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun k ↦ ?_
    exact (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) (hQ_meas i)

/-- **Claim 4.8 (`\label{4.8}`)**: The set
$P_1 = \{(\xi, \eta, h) \in \partial_h \hat{\Gamma} \times \partial \hat{\Gamma} \times G :
h \in \hat{\Gamma}_{s, \eta} \text{ and } \xi = \xi_{h, \eta}\}$
is Borel in $\partial_h \hat{\Gamma} \times \partial \hat{\Gamma} \times G$. -/
theorem measurableSet_specialHoroLimitRelSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    let _ : MeasurableSpace G := ⊤
    MeasurableSet {p : RelHoroboundary hrips × RelCayleyBoundary hrips × G |
      ∃ hh : p.2.2 ∈ specialVertices hrips p.2.1, specialHoroLimit hrips hh = p.1} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := polishRelBoundaryOfRips hrips
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelHoroboundary hrips) := polishHoroboundaryOfRips hrips
  let P : Set (RelCayleyBoundary hrips × G) := {q | q.2 ∈ specialVertices hrips q.1}
  let Q : Fin (cgrSliceBound X ν) → Set (RelCayleyBoundary hrips × G × G) := fun i ↦
    {q | q.2.2 ∈ sector hrips q.2.1 q.1 (horoSectionFn hrips i q.1)}
  have hP_meas : MeasurableSet P := measurableSet_specialVerticesRelSet hX_fin hX_gen hslim hrips
  have hQ_meas : ∀ i, MeasurableSet (Q i) :=
    fun i ↦ measurableSet_sectorSectionRelSet hX_fin hX_gen hslim hrips i
  have hξ_meas : ∀ i, Measurable (horoSectionFn hrips i) :=
    fun i ↦ measurable_horoSectionFn hX_fin hX_gen hslim hrips i
  have heq : {p : RelHoroboundary hrips × RelCayleyBoundary hrips × G |
      ∃ hh : p.2.2 ∈ specialVertices hrips p.2.1, specialHoroLimit hrips hh = p.1} =
      ((fun p : RelHoroboundary hrips × RelCayleyBoundary hrips × G ↦ (p.2.1, p.2.2)) ⁻¹' P) ∩
      ⋃ (i : Fin (cgrSliceBound X ν)),
        {p : RelHoroboundary hrips × RelCayleyBoundary hrips × G |
          p.1 = horoSectionFn hrips i p.2.1} ∩
        ⋂ (j : Fin (cgrSliceBound X ν)) (z : G),
          (((fun p : RelHoroboundary hrips × RelCayleyBoundary hrips × G ↦
              (p.2.1, p.2.2, z)) ⁻¹' Q i)ᶜ ∪
            ((fun p : RelHoroboundary hrips × RelCayleyBoundary hrips × G ↦
              (p.2.1, p.2.2, z)) ⁻¹' Q j)) := by
    ext ⟨ξ, η, h⟩
    simp only [P, Q, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion, mem_iInter,
      mem_union, mem_compl_iff]
    constructor
    · rintro ⟨hh, hξ_eq⟩
      refine ⟨hh, ?_⟩
      obtain ⟨i, hi⟩ := exists_horoSectionFn_eq hX_fin hX_gen hslim hrips
        (SimpleGraph.specialHoroLimit_mem_horoLimitSet hrips 1 hh)
      refine ⟨i, hξ_eq.symm.trans hi.symm, fun j z ↦ ?_⟩
      by_cases hz : z ∈ sector hrips h η (horoSectionFn hrips i η)
      · right
        rw [sector_def, hi, SimpleGraph.combSector_specialHoroLimit_eq (hx := hh)] at hz
        exact Set.mem_iInter₂.mp hz (horoSectionFn hrips j η)
          (horoSectionFn_mem_horoLimitSet hX_fin hX_gen hslim hrips j η)
      · exact Or.inl hz
    · rintro ⟨hh, i, rfl, hsub⟩
      refine ⟨hh, SimpleGraph.specialHoroLimit_eq_of_eq hrips 1 hh
        (horoSectionFn_mem_horoLimitSet hX_fin hX_gen hslim hrips i η) ?_⟩
      ext z
      simp only [Set.mem_iInter]
      refine ⟨fun hz ↦ hz (horoSectionFn hrips i η)
        (horoSectionFn_mem_horoLimitSet hX_fin hX_gen hslim hrips i η), fun hz ζ hζ ↦ ?_⟩
      obtain ⟨j, rfl⟩ := exists_horoSectionFn_eq hX_fin hX_gen hslim hrips hζ
      rcases hsub j z with hnot | hmem
      · exact (hnot hz).elim
      · exact hmem
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)) hP_meas
  · refine MeasurableSet.iUnion fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurable_fst.measurableSet_eq_of_standardBorel
        ((hξ_meas i).comp (measurable_fst.comp measurable_snd))
    · refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun z ↦ MeasurableSet.union ?_ ?_
      · exact (((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).prodMk measurable_const)) (hQ_meas i)).compl
      · exact ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).prodMk measurable_const)) (hQ_meas j)

/-- **Claim 4.9 (`\label{4.9}`)**: The set
$L = \{(h, \xi, \eta) \in G \times \partial_h \hat{\Gamma} \times \partial \hat{\Gamma} :
h \in Y(1, \xi), \xi \in \Xi(\eta)\}$
is Borel in $G \times \partial_h \hat{\Gamma} \times \partial \hat{\Gamma}$. -/
theorem measurableSet_minSpecialRelSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace G := ⊤
    let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    MeasurableSet {p : G × RelHoroboundary hrips × RelCayleyBoundary hrips |
      p.1 ∈ minSpecialSet hrips 1 p.2.2 p.2.1 ∧ p.2.1 ∈ horoLimitSet hrips p.2.2} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace G := ⊤
  have _ : BorelSpace G := discreteBorelSpaceOfRips hrips
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  let M : Set (RelCayleyBoundary hrips × RelHoroboundary hrips) :=
    {q | q.2 ∈ horoLimitSet hrips q.1}
  let Q : Fin (cgrSliceBound X ν) → Set (RelCayleyBoundary hrips × G × G) := fun i ↦
    {q | q.2.2 ∈ sector hrips q.2.1 q.1 (horoSectionFn hrips i q.1)}
  let P₁ : Set (RelHoroboundary hrips × RelCayleyBoundary hrips × G) :=
    {q | ∃ hh : q.2.2 ∈ specialVertices hrips q.2.1, specialHoroLimit hrips hh = q.1}
  have hM_meas : MeasurableSet M := measurableSet_horoLimitRelSet hX_fin hX_gen hslim hrips
  have hQ_meas : ∀ i, MeasurableSet (Q i) :=
    fun i ↦ measurableSet_sectorSectionRelSet hX_fin hX_gen hslim hrips i
  have hP₁_meas : MeasurableSet P₁ :=
    measurableSet_specialHoroLimitRelSet hX_fin hX_gen hslim hrips
  have hgeo_iff : ∀ (η : RelCayleyBoundary hrips) (z : G),
      z ∈ geoZeroSet hrips 1 η ↔ ∃ i : Fin (cgrSliceBound X ν), (η, 1, z) ∈ Q i := by
    intro η z
    constructor
    · rintro ⟨γ, hγ, k, rfl⟩
      have hξ_mem : SimpleGraph.cgrHoroLimit hrips.connected 1 hγ.1 ∈ horoLimitSet hrips η :=
        ⟨γ, hγ.1, hγ.2.1, hγ.2.2, rfl⟩
      obtain ⟨i, hi⟩ := exists_horoSectionFn_eq hX_fin hX_gen hslim hrips hξ_mem
      exact ⟨i, γ, hγ.1, hγ.2.1, hγ.2.2, hi.symm, k, rfl⟩
    · rintro ⟨i, γ, hγ, hγ0, hlim, _, k, rfl⟩
      exact ⟨γ, ⟨hγ, hγ0, hlim⟩, k, rfl⟩
  let GeoRel : Set (RelCayleyBoundary hrips × G) :=
    ⋃ (i : Fin (cgrSliceBound X ν)),
      (fun q : RelCayleyBoundary hrips × G ↦ (q.1, (1 : G), q.2)) ⁻¹' Q i
  have hGeoRel_meas : MeasurableSet GeoRel :=
    MeasurableSet.iUnion fun i ↦
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) (hQ_meas i)
  have heq : {p : G × RelHoroboundary hrips × RelCayleyBoundary hrips |
      p.1 ∈ minSpecialSet hrips 1 p.2.2 p.2.1 ∧ p.2.1 ∈ horoLimitSet hrips p.2.2} =
      ((fun p : G × RelHoroboundary hrips × RelCayleyBoundary hrips ↦ (p.2.2, p.2.1)) ⁻¹' M) ∩
      ((fun p : G × RelHoroboundary hrips × RelCayleyBoundary hrips ↦ (p.2.2, p.1)) ⁻¹' GeoRel) ∩
      ((fun p : G × RelHoroboundary hrips × RelCayleyBoundary hrips ↦ (p.2.1, p.2.2, p.1)) ⁻¹' P₁) ∩
      ⋂ (h' : G),
        (((fun p : G × RelHoroboundary hrips × RelCayleyBoundary hrips ↦ (p.2.2, h')) ⁻¹' GeoRel)ᶜ ∪
          ((fun p : G × RelHoroboundary hrips × RelCayleyBoundary hrips ↦
            (p.2.1, p.2.2, h')) ⁻¹' P₁)ᶜ ∪
          {p : G × RelHoroboundary hrips × RelCayleyBoundary hrips |
            (RelCayleyGraph X H).dist 1 p.1 ≤ (RelCayleyGraph X H).dist 1 h'}) := by
    ext ⟨h, ξ, η⟩
    simp only [M, GeoRel, P₁, minSpecialSet_def, SimpleGraph.mem_minSpecialSet_iff,
      mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion, mem_iInter, mem_union,
      mem_compl_iff]
    rw [← geoZeroSet_def, ← hgeo_iff η h]
    constructor
    · rintro ⟨⟨hgeo, hh, hh_eq, hmin⟩, hξ⟩
      refine ⟨⟨⟨hξ, hgeo⟩, hh, hh_eq⟩, fun h' ↦ ?_⟩
      by_cases h'geo : h' ∈ geoZeroSet hrips 1 η
      · by_cases h'sp : ∃ hh' : h' ∈ specialVertices hrips η, specialHoroLimit hrips hh' = ξ
        · exact Or.inr (hmin h' h'geo h'sp.1 h'sp.2)
        · exact Or.inl (Or.inr h'sp)
      · rw [hgeo_iff] at h'geo
        exact Or.inl (Or.inl h'geo)
    · rintro ⟨⟨⟨hξ, hgeo⟩, hh, hh_eq⟩, hmin⟩
      refine ⟨⟨hgeo, hh, hh_eq, fun h' h'geo hh' h'eq ↦ ?_⟩, hξ⟩
      rw [hgeo_iff] at h'geo
      rcases hmin h' with (h1 | h2) | h3
      · exact (h1 h'geo).elim
      · exact (h2 ⟨hh', h'eq⟩).elim
      · exact h3
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_) ?_
  · exact ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd)) hM_meas
  · exact ((measurable_snd.comp measurable_snd).prodMk measurable_fst) hGeoRel_meas
  · exact ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)) hP₁_meas
  · refine MeasurableSet.iInter fun h' ↦ MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
    · exact (((measurable_snd.comp measurable_snd).prodMk measurable_const) hGeoRel_meas).compl
    · exact (((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_const)) hP₁_meas).compl
    · exact ((DiscreteMeasurableSpace.forall_measurableSet {h : G |
        (RelCayleyGraph X H).dist 1 h ≤ (RelCayleyGraph X H).dist 1 h'}).preimage
        measurable_fst)

/-- **Claim 4.10 (`\label{4.10}`)**: The set
$B = \{(g, h, \xi, \eta) \in G^2 \times \partial_h \hat{\Gamma} \times \partial \hat{\Gamma} :
g \in Q(h, \xi), h \in Y(1, \xi), \xi \in \Xi(\eta)\}$
is Borel in $G^2 \times \partial_h \hat{\Gamma} \times \partial \hat{\Gamma}$. -/
theorem measurableSet_geoOneWitnessRelSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace G := ⊤
    let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    MeasurableSet {p : G × G × RelHoroboundary hrips × RelCayleyBoundary hrips |
      p.1 ∈ sector hrips p.2.1 p.2.2.2 p.2.2.1 ∧
        p.2.1 ∈ minSpecialSet hrips 1 p.2.2.2 p.2.2.1 ∧
        p.2.2.1 ∈ horoLimitSet hrips p.2.2.2} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := hrips.polishSpace_gromovBoundary 1
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelHoroboundary hrips) :=
    hrips.connected.polishSpace_horofunctionCompactification 1
  let L : Set (G × RelHoroboundary hrips × RelCayleyBoundary hrips) :=
    {q | q.1 ∈ minSpecialSet hrips 1 q.2.2 q.2.1 ∧ q.2.1 ∈ horoLimitSet hrips q.2.2}
  let Q : Fin (cgrSliceBound X ν) → Set (RelCayleyBoundary hrips × G × G) := fun i ↦
    {q | q.2.2 ∈ sector hrips q.2.1 q.1 (horoSectionFn hrips i q.1)}
  have hL_meas : MeasurableSet L := measurableSet_minSpecialRelSet hX_fin hX_gen hslim hrips
  have hQ_meas : ∀ i, MeasurableSet (Q i) :=
    fun i ↦ measurableSet_sectorSectionRelSet hX_fin hX_gen hslim hrips i
  have hξ_meas : ∀ i, Measurable (horoSectionFn hrips i) :=
    fun i ↦ measurable_horoSectionFn hX_fin hX_gen hslim hrips i
  have heq : {p : G × G × RelHoroboundary hrips × RelCayleyBoundary hrips |
      p.1 ∈ sector hrips p.2.1 p.2.2.2 p.2.2.1 ∧
        p.2.1 ∈ minSpecialSet hrips 1 p.2.2.2 p.2.2.1 ∧
        p.2.2.1 ∈ horoLimitSet hrips p.2.2.2} =
      ((fun p : G × G × RelHoroboundary hrips × RelCayleyBoundary hrips ↦
        (p.2.1, p.2.2.1, p.2.2.2)) ⁻¹' L) ∩
      ⋃ (i : Fin (cgrSliceBound X ν)),
        {p : G × G × RelHoroboundary hrips × RelCayleyBoundary hrips |
          p.2.2.1 = horoSectionFn hrips i p.2.2.2} ∩
        ((fun p : G × G × RelHoroboundary hrips × RelCayleyBoundary hrips ↦
          (p.2.2.2, p.2.1, p.1)) ⁻¹' Q i) := by
    ext ⟨g, h, ξ, η⟩
    simp only [L, Q, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨hg, hh, hξ⟩
      obtain ⟨i, hi⟩ := exists_horoSectionFn_eq hX_fin hX_gen hslim hrips hξ
      refine ⟨⟨hh, hξ⟩, i, hi.symm, ?_⟩
      simpa [hi] using hg
    · rintro ⟨⟨hh, hξ⟩, i, hi, hg⟩
      refine ⟨?_, hh, hξ⟩
      simpa [hi] using hg
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))) hL_meas
  · refine MeasurableSet.iUnion fun i ↦ MeasurableSet.inter ?_ ?_
    · exact
        (measurable_fst.comp (measurable_snd.comp measurable_snd)).measurableSet_eq_of_standardBorel
          ((hξ_meas i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    · exact ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst)) (hQ_meas i)

/-- **Claim 4.11 (`\label{4.11}`)**: The modified geodesic ray bundle relation
$A = \{(\eta, g) \in \partial \hat{\Gamma} \times G : g \in \mathrm{Geo}_1(1, \eta)\}$
is Borel in $\partial \hat{\Gamma} \times G$. -/
theorem measurableSet_geoOneRelSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    let _ : MeasurableSpace G := ⊤
    MeasurableSet {p : RelCayleyBoundary hrips × G | p.2 ∈ geoOneSet hrips 1 p.1} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  have _ : BorelSpace G := ⟨borel_eq_top_of_discrete.symm⟩
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := hrips.polishSpace_gromovBoundary 1
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelHoroboundary hrips) :=
    hrips.connected.polishSpace_horofunctionCompactification 1
  let _ : DecidableEq (RelHoroboundary hrips) := Classical.decEq _
  let B_set : Set (G × G × RelHoroboundary hrips × RelCayleyBoundary hrips) :=
    {q | q.1 ∈ sector hrips q.2.1 q.2.2.2 q.2.2.1 ∧
      q.2.1 ∈ minSpecialSet hrips 1 q.2.2.2 q.2.2.1 ∧
      q.2.2.1 ∈ horoLimitSet hrips q.2.2.2}
  have hB_meas : MeasurableSet B_set :=
    measurableSet_geoOneWitnessRelSet hX_fin hX_gen hslim hrips
  let R_B : Set ((RelCayleyBoundary hrips × G) × (G × RelHoroboundary hrips)) :=
    {q | (q.1.2, q.2.1, q.2.2, q.1.1) ∈ B_set}
  have hRB_meas : MeasurableSet R_B :=
    ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.comp measurable_fst)))) hB_meas
  have hsec_bound : ∀ p : RelCayleyBoundary hrips × G,
      (Descriptive.verticalSection R_B p).encard ≤ cgrSliceBound X ν * cgrSliceBound X ν := by
    rintro ⟨η, g⟩
    have hslice : ∀ x i,
        {v : G | ∃ γ ∈ SimpleGraph.cgrSet hrips 1 x η, γ i = v}.encard ≤
          cgrSliceBound X ν := fun x i ↦ by
      obtain ⟨hfin, hle⟩ := finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips x η i
      rw [← cgrSet_def, ← hfin.cast_ncard_eq]
      exact ENat.natCast_le_natCast.mpr hle
    obtain ⟨hΞ_fin, hΞ_le⟩ := SimpleGraph.finite_horoLimitSet_and_ncard_le hrips 1 η (hslice 1)
    rw [← horoLimitSet_def] at hΞ_fin hΞ_le
    let U : Set (G × RelHoroboundary hrips) :=
      ⋃ ξ ∈ horoLimitSet hrips η, (minSpecialSet hrips 1 η ξ) ×ˢ {ξ}
    have hsub : Descriptive.verticalSection R_B (η, g) ⊆ U := by
      rintro ⟨h, ξ⟩ ⟨_, hh, hξ⟩
      exact Set.mem_iUnion₂.mpr ⟨ξ, hξ, hh, rfl⟩
    have hU_fin : U.Finite := hΞ_fin.biUnion fun ξ _ ↦
      (SimpleGraph.finite_minSpecialSet_and_ncard_le hrips 1 1 (hslice 1) ξ).1.prod
        (Set.finite_singleton ξ)
    have hU_ncard : U.ncard ≤ cgrSliceBound X ν * cgrSliceBound X ν := by
      have hU_eq : U = ⋃ ξ ∈ hΞ_fin.toFinset, (minSpecialSet hrips 1 η ξ) ×ˢ {ξ} := by
        ext x; simp [U, hΞ_fin.mem_toFinset]
      rw [hU_eq]
      calc (⋃ ξ ∈ hΞ_fin.toFinset, (minSpecialSet hrips 1 η ξ) ×ˢ {ξ}).ncard
          ≤ ∑ ξ ∈ hΞ_fin.toFinset, ((minSpecialSet hrips 1 η ξ) ×ˢ {ξ}).ncard := by
            induction hΞ_fin.toFinset using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
              exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
        _ ≤ ∑ _ξ ∈ hΞ_fin.toFinset, cgrSliceBound X ν := by
            refine Finset.sum_le_sum fun ξ _ ↦ ?_
            rw [Set.ncard_prod, Set.ncard_singleton, mul_one]
            exact (SimpleGraph.finite_minSpecialSet_and_ncard_le hrips 1 1 (hslice 1) ξ).2
        _ = hΞ_fin.toFinset.card * cgrSliceBound X ν := by simp
        _ ≤ cgrSliceBound X ν * cgrSliceBound X ν := by
            rw [← Set.ncard_eq_toFinset_card _ hΞ_fin]
            exact Nat.mul_le_mul_right _ hΞ_le
    refine (Set.encard_le_encard hsub).trans ?_
    rw [← hU_fin.cast_ncard_eq]
    exact ENat.natCast_le_natCast.mpr hU_ncard
  have hproj_eq : {p : RelCayleyBoundary hrips × G | p.2 ∈ geoOneSet hrips 1 p.1} =
      Prod.fst '' R_B := by
    ext ⟨η, g⟩
    simp only [geoOneSet_def, SimpleGraph.mem_modifiedGeodesicRayBundle_iff, R_B, B_set,
      mem_ofPred_eq, mem_image, Prod.exists]
    constructor
    · rintro ⟨ξ, hξ, h, hh, hg⟩
      exact ⟨η, g, h, ξ, ⟨hg, hh, hξ⟩, rfl⟩
    · rintro ⟨_, _, h, ξ, ⟨hg, hh, hξ⟩, h_eq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
      exact ⟨ξ, hξ, h, hh, hg⟩
  rw [hproj_eq]
  exact hRB_meas.fst_image_of_encard_verticalSection_le hsec_bound

/-- **Claim 4.12 (`\label{4.12}`)**: The set
$D = \{(\eta, (\gamma(0), \dots, \gamma(n))) \in \partial \hat{\Gamma} \times G^{<\mathbb{N}} :
\gamma(0) \in \mathrm{Geo}_1(1, \eta) \text{ and } \gamma \in \mathrm{CGR}(\gamma(0), \eta)\}$
is Borel in $\partial \hat{\Gamma} \times G^{<\mathbb{N}}$. -/
theorem measurableSet_geoOnePrefixCgrSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    let _ : MeasurableSpace G := ⊤
    let _ : MeasurableSpace (FinVertexPrefix G) := ⊤
    MeasurableSet {p : RelCayleyBoundary hrips × FinVertexPrefix G |
      p.2.2 ⟨0, Nat.succ_pos p.2.1⟩ ∈ geoOneSet hrips 1 p.1 ∧
      ∃ γ ∈ cgrSet hrips (p.2.2 ⟨0, Nat.succ_pos p.2.1⟩) p.1,
        ∀ i : Fin (p.2.1 + 1), γ i.1 = p.2.2 i} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (FinVertexPrefix G) := ⊤
  have _ : DiscreteMeasurableSpace (FinVertexPrefix G) := ⟨fun _ ↦ trivial⟩
  let A : Set (RelCayleyBoundary hrips × G) := {q | q.2 ∈ geoOneSet hrips 1 q.1}
  let F : Set (RelCayleyBoundary hrips × G × FinVertexPrefix G) :=
    {q | ∃ γ ∈ cgrSet hrips q.2.1 q.1, ∀ i : Fin (q.2.2.1 + 1), γ i.1 = q.2.2.2 i}
  have hA_meas : MeasurableSet A := measurableSet_geoOneRelSet hX_fin hX_gen hslim hrips
  have hF_meas : MeasurableSet F := measurableSet_finitePrefixCgrSet hX_fin hX_gen hslim hrips
  let headFn : FinVertexPrefix G → G := fun u ↦ u.2 ⟨0, Nat.succ_pos u.1⟩
  have hhead_meas : Measurable headFn := fun _ _ ↦ trivial
  have heq : {p : RelCayleyBoundary hrips × FinVertexPrefix G |
      p.2.2 ⟨0, Nat.succ_pos p.2.1⟩ ∈ geoOneSet hrips 1 p.1 ∧
      ∃ γ ∈ cgrSet hrips (p.2.2 ⟨0, Nat.succ_pos p.2.1⟩) p.1,
        ∀ i : Fin (p.2.1 + 1), γ i.1 = p.2.2 i} =
      ((fun p : RelCayleyBoundary hrips × FinVertexPrefix G ↦ (p.1, headFn p.2)) ⁻¹' A) ∩
      ((fun p : RelCayleyBoundary hrips × FinVertexPrefix G ↦ (p.1, headFn p.2, p.2)) ⁻¹' F) := by
    ext ⟨η, u⟩; rfl
  rw [heq]
  exact ((measurable_fst.prodMk (hhead_meas.comp measurable_snd)) hA_meas).inter
    ((measurable_fst.prodMk ((hhead_meas.comp measurable_snd).prodMk measurable_snd)) hF_meas)

/-- **Claim 4.13 (`\label{4.13}`)**: For each $n \in \mathbb{N}$, the graph
$S_n = \{(\eta, s) \in \partial \hat{\Gamma} \times (2^n)^n : s = s_n^\eta\}$
is Borel in $\partial \hat{\Gamma} \times (2^n)^n$. -/
theorem measurableSet_minInfMatrixGraph {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (n : ℕ) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    let _ : MeasurableSpace (BinaryMatrix n) := ⊤
    MeasurableSet {p : RelCayleyBoundary hrips × BinaryMatrix n |
      p.2 = minInfMatrix hX_fin hX_gen hslim hrips p.1 n} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (FinVertexPrefix G) := ⊤
  have _ : DiscreteMeasurableSpace (FinVertexPrefix G) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (BinaryMatrix n) := ⊤
  have _ : DiscreteMeasurableSpace (BinaryMatrix n) := ⟨fun _ ↦ trivial⟩
  let D : Set (RelCayleyBoundary hrips × FinVertexPrefix G) :=
    {p | p.2.2 ⟨0, Nat.succ_pos p.2.1⟩ ∈ geoOneSet hrips 1 p.1 ∧
      ∃ γ ∈ cgrSet hrips (p.2.2 ⟨0, Nat.succ_pos p.2.1⟩) p.1,
        ∀ i : Fin (p.2.1 + 1), γ i.1 = p.2.2 i}
  have hD_meas : MeasurableSet D := measurableSet_geoOnePrefixCgrSet hX_fin hX_gen hslim hrips
  let extPrefix : (Fin (n + 1) → G) → ℕ → G := fun u t ↦ u ⟨min t n, by omega⟩
  have htrunc_eq : ∀ (u : Fin (n + 1) → G) (γ : ℕ → G),
      (∀ i : Fin (n + 1), γ i.1 = u i) →
      truncSeq (codedRayLabel (extPrefix u)) n = truncSeq (codedRayLabel γ) n := by
    intro u γ hpref
    ext i j
    simp only [truncSeq_apply, codedRayLabel_def, extPrefix]
    have h0 : min i.1 n = i.1 := Nat.min_eq_left (Nat.le_of_lt i.2)
    have h1 : min (i.1 + 1) n = i.1 + 1 := Nat.min_eq_left (Nat.succ_le_of_lt i.2)
    have hu0 : u ⟨min i.1 n, by omega⟩ = γ i.1 :=
      (congrArg u (Fin.ext h0)).trans (hpref ⟨i.1, Nat.lt_succ_of_lt i.2⟩).symm
    have hu1 : u ⟨min (i.1 + 1) n, by omega⟩ = γ (i.1 + 1) :=
      (congrArg u (Fin.ext h1)).trans (hpref ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).symm
    rw [hu0, hu1]
  let Occ : BinaryMatrix n → Set (RelCayleyBoundary hrips) :=
    fun s ↦ {η | occursInfOften hrips η n s}
  have hOcc_iff : ∀ (s : BinaryMatrix n) (η : RelCayleyBoundary hrips),
      η ∈ Occ s ↔ ∀ m : ℕ, ∃ u : Fin (n + 1) → G,
        m ≤ (RelCayleyGraph X H).dist 1 (u ⟨0, Nat.succ_pos n⟩) ∧
        (η, (⟨n, u⟩ : FinVertexPrefix G)) ∈ D ∧
        truncSeq (codedRayLabel (extPrefix u)) n = s := by
    intro s η
    constructor
    · intro hinf m
      let BallM : Set G :=
        geoZeroSet hrips 1 η ∩ {g : G | (RelCayleyGraph X H).dist 1 g ≤ m}
      have hBallM_fin : BallM.Finite :=
        (finite_geoZeroSet_inter_closedBall_and_ncard_le hX_fin hX_gen hslim hrips 1 1 η m).1
      have hnot_sub : ¬ ({g : G | g ∈ geoOneSet hrips 1 η ∧
          ∃ γ ∈ cgrSet hrips g η, truncSeq (codedRayLabel γ) n = s} ⊆ BallM) :=
        fun hsub ↦ hinf (hBallM_fin.subset hsub)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨g, ⟨hg_geo, γ, hγ, hlab⟩, hg_not⟩ := hnot_sub
      have hg_gt : m < (RelCayleyGraph X H).dist 1 g := by
        by_contra hle; push Not at hle
        exact hg_not ⟨SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle
          hrips 1 1 η hg_geo, hle⟩
      let u : Fin (n + 1) → G := fun i ↦ γ i.1
      have hu0 : u ⟨0, Nat.succ_pos n⟩ = g := hγ.2.1
      refine ⟨u, by rw [hu0]; omega, ?_, ?_⟩
      · change u ⟨0, Nat.succ_pos n⟩ ∈ geoOneSet hrips 1 η ∧
          ∃ γ' ∈ cgrSet hrips (u ⟨0, Nat.succ_pos n⟩) η, ∀ i : Fin (n + 1), γ' i.1 = u i
        rw [hu0]
        exact ⟨hg_geo, γ, hγ, fun _ ↦ rfl⟩
      · rw [htrunc_eq u γ (fun _ ↦ rfl), hlab]
    · intro hall
      let T : Set G := {g : G | g ∈ geoOneSet hrips 1 η ∧
        ∃ γ ∈ cgrSet hrips g η, truncSeq (codedRayLabel γ) n = s}
      change T.Infinite
      by_contra hT_fin
      rw [Set.not_infinite] at hT_fin
      obtain ⟨M, hM⟩ := (hT_fin.image fun g ↦ (RelCayleyGraph X H).dist 1 g).bddAbove
      obtain ⟨u, hdist, ⟨hu_geo, γ, hγ, hpref⟩, hlab⟩ := hall (M + 1)
      have hu0_mem : u ⟨0, Nat.succ_pos n⟩ ∈ T := by
        refine ⟨hu_geo, γ, hγ, ?_⟩
        rw [← htrunc_eq u γ hpref, hlab]
      have hle : (RelCayleyGraph X H).dist 1 (u ⟨0, Nat.succ_pos n⟩) ≤ M :=
        hM ⟨u ⟨0, Nat.succ_pos n⟩, hu0_mem, rfl⟩
      omega
  have hOcc_meas : ∀ s : BinaryMatrix n, MeasurableSet (Occ s) := by
    intro s
    have heq : Occ s = ⋂ (m : ℕ), ⋃ (u : Fin (n + 1) → G)
        (_ : m ≤ (RelCayleyGraph X H).dist 1 (u ⟨0, Nat.succ_pos n⟩) ∧
          truncSeq (codedRayLabel (extPrefix u)) n = s),
        (fun η : RelCayleyBoundary hrips ↦ (η, (⟨n, u⟩ : FinVertexPrefix G))) ⁻¹' D := by
      ext η
      simp only [hOcc_iff s η, mem_iInter, mem_iUnion, mem_preimage]
      constructor
      · intro h m; obtain ⟨u, h1, h2, h3⟩ := h m; exact ⟨u, ⟨h1, h3⟩, h2⟩
      · intro h m; obtain ⟨u, ⟨h1, h3⟩, h2⟩ := h m; exact ⟨u, h1, h2, h3⟩
    rw [heq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun u ↦
      MeasurableSet.iUnion fun _ ↦ ?_
    exact (measurable_id.prodMk measurable_const) hD_meas
  have hgraph : {p : RelCayleyBoundary hrips × BinaryMatrix n |
      p.2 = minInfMatrix hX_fin hX_gen hslim hrips p.1 n} =
      ⋃ (s : BinaryMatrix n),
        (Occ s ∩ ⋂ (s' : BinaryMatrix n)
          (_ : @LT.lt (BinaryMatrix n) (matrixLinearOrder n).toLT s' s),
          (Occ s')ᶜ) ×ˢ {s} := by
    ext ⟨η, s⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨minInfMatrix hX_fin hX_gen hslim hrips η n, ⟨?_, fun s' hlt hs' ↦ ?_⟩, rfl⟩
      · exact occursInfOften_minInfMatrix hX_fin hX_gen hslim hrips η n
      · exact @not_lt_of_ge (BinaryMatrix n) (matrixLinearOrder n).toPreorder _ _
          (minInfMatrix_le_of_occursInfOften hX_fin hX_gen hslim hrips η n hs') hlt
    · rintro ⟨s₀, ⟨hs₀, hmin⟩, rfl⟩
      refine @le_antisymm (BinaryMatrix n) (matrixLinearOrder n).toPartialOrder _ _ ?_ ?_
      · by_contra hnot
        have hlt : @LT.lt (BinaryMatrix n) (matrixLinearOrder n).toLT
            (minInfMatrix hX_fin hX_gen hslim hrips η n) s :=
          @lt_of_not_ge (BinaryMatrix n) (matrixLinearOrder n) _ _ hnot
        exact hmin _ hlt (occursInfOften_minInfMatrix hX_fin hX_gen hslim hrips η n)
      · exact minInfMatrix_le_of_occursInfOften hX_fin hX_gen hslim hrips η n hs₀
  rw [hgraph]
  refine MeasurableSet.iUnion fun s ↦ MeasurableSet.prod ?_ trivial
  exact (hOcc_meas s).inter (MeasurableSet.iInter fun s' ↦
    MeasurableSet.iInter fun _ ↦ (hOcc_meas s').compl)

end BorelClaimsSixToThirteen

end Papers.arxiv_2212_00236
