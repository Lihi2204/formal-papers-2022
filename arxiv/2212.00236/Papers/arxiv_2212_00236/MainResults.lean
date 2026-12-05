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

public import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
public import Papers.arxiv_2212_00236.Hyperfiniteness

/-!
# Theorem A and Corollary B: Hyperfiniteness of Boundary Actions

This module combines the smoothness of the orbit equivalence relation $E$ on the saturation $[Z]_E$
of the non-divergent locus (`isSmooth_relBoundaryOrbitRel_saturation_nonDiv`, Lemma 4.16) with the
Borel homomorphism from $E|_{Y}$ to $E_1$ (`homomorphism_relBoundaryOrbitRel_div_to_eOne`,
Lemma 4.21) and hyperfiniteness of $E'$ (`isHyperfiniteBorel_ePrimeSetoid`, Lemma 4.20) to
establish the main theorems of Chris Karpinski (`arXiv:2212.00236`, Section 1 & Section 4):

- **Theorem A (`\label{A}`)**: `isHyperfiniteBorel_relBoundaryOrbitRel`,
  `relBoundaryOrbitRel_isHyperfiniteBorel_iff_of_finGen`, and
  `isHyperfiniteBorel_relBoundaryOrbitRel_of_isRelativelyHyperbolic` — for any finitely generated
  group $G$ hyperbolic relative to a finite collection of subgroups $\mathcal{P}$ and any finite
  generating set $X$ of $G$, the natural action of $G$ on the geodesic boundary
  $\partial \hat{\Gamma}$ of the relative Cayley graph induces a hyperfinite Borel orbit
  equivalence relation.
- **Corollary B (`\label{B}`)**: `isHyperfiniteBorel_bowditchBoundaryOrbitRel` and
  `exists_bowditchBoundary_isHyperfiniteBorel` — the natural action of $G$ on the Bowditch
  boundary $\partial(G, \mathcal{P})$ induces a hyperfinite Borel orbit equivalence relation.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology

namespace Papers.arxiv_2212_00236

section MainResults

variable {G : Type*} [Group G] {κ : Type*}

/-- **Theorem A (`\label{A}`, word-slim relative Cayley graph)**: For any countable group $G$
with finite generating set $X$ and subgroup family $H : \kappa \to \mathrm{Subgroup}\, G$ whose
relative Cayley graph $\hat{\Gamma}$ has $d_X$-slim geodesic triangles, the left-multiplication
action of $G$ on $\partial \hat{\Gamma}$ induces a hyperfinite Borel orbit equivalence relation. -/
theorem isHyperfiniteBorel_relBoundaryOrbitRel [Countable G] {X : Set G} (hX_fin : X.Finite)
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
    (relBoundaryOrbitRel hrips).IsHyperfiniteBorel := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := hrips.polishSpace_gromovBoundary 1
  let _ := relBoundaryAction hrips
  have _ : MeasurableConstSMul G (RelCayleyBoundary hrips) :=
    ⟨fun g ↦ (relBoundaryHomeomorph hrips g).continuous.measurable⟩
  have hE_cnt : (relBoundaryOrbitRel hrips).IsCountableBorel :=
    (inferInstance : (MulAction.orbitRel G (RelCayleyBoundary hrips)).IsCountableBorel)
  let A : Set (RelCayleyBoundary hrips) :=
    (relBoundaryOrbitRel hrips).saturation (nonDivRelBoundarySet hX_fin hX_gen hslim hrips)
  let Ac : Set (RelCayleyBoundary hrips) := Aᶜ
  have hA_meas : MeasurableSet A :=
    hE_cnt.measurableSet_saturation (measurableSet_nonDivRelBoundarySet hX_fin hX_gen hslim hrips)
  have _ : StandardBorelSpace A := hA_meas.standardBorel
  have _ : StandardBorelSpace Ac := hA_meas.compl.standardBorel
  have hA_inv : ∀ ⦃η θ : RelCayleyBoundary hrips⦄,
      relBoundaryOrbitRel hrips η θ → (η ∈ A ↔ θ ∈ A) :=
    fun _ _ hηθ ↦
      ⟨fun hη ↦ (relBoundaryOrbitRel hrips).isInvariantSet_saturation _ hηθ hη,
       fun hθ ↦ (relBoundaryOrbitRel hrips).isInvariantSet_saturation _
         ((relBoundaryOrbitRel hrips).symm hηθ) hθ⟩
  have hA_hyp :
      ((relBoundaryOrbitRel hrips).comap
        (Subtype.val : A → RelCayleyBoundary hrips)).IsHyperfiniteBorel :=
    (hE_cnt.subtype A).isHyperfiniteBorel_of_isSmooth
      (isSmooth_relBoundaryOrbitRel_saturation_nonDiv hX_fin hX_gen hslim hrips)
  have hAc_hyp :
      ((relBoundaryOrbitRel hrips).comap
        (Subtype.val : Ac → RelCayleyBoundary hrips)).IsHyperfiniteBorel :=
    Setoid.IsHyperfiniteBorel.mono
      (fun η θ hηθ ↦ homomorphism_relBoundaryOrbitRel_div_to_eOne hX_fin hX_gen hslim hrips η.2 hηθ)
      (hE_cnt.subtype Ac).isBorel
      ((isHyperfiniteBorel_ePrimeSetoid hX_fin hX_gen hslim hrips).subtype Ac)
  exact Setoid.IsHyperfiniteBorel.of_compl_cover hA_meas hA_inv hA_hyp hAc_hyp

/-- Canonical $G$-equivariant boundary homeomorphism $\partial \hat{\Gamma}(X, \mathcal{H})
\simeq_t \partial \hat{\Gamma}(X', \mathcal{H})$ between relative Cayley graphs with respect to
two finite generating sets $X$ and $X'$ of $G$. -/
noncomputable def relBoundaryHomeomorphOfFinGen {X X' : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hX'_fin : X'.Finite) (hX'_gen : Subgroup.closure X' = ⊤)
    {H : κ → Subgroup G} {ν ν' : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (hrips' : (RelCayleyGraph X' H).IsRipsHyperbolicWith ν') :
    RelCayleyBoundary hrips ≃ₜ RelCayleyBoundary hrips' :=
  have hqi := Group.exists_isQuasiIsometry_id_relCayleyGraph hX_fin hX_gen hX'_fin hX'_gen H
  @Metric.gromovBoundaryHomeomorph G G
    hrips.connected.metricSpace.toPseudoMetricSpace
    hrips'.connected.metricSpace.toPseudoMetricSpace
    hrips.isGromovHyperbolic hrips'.isGromovHyperbolic
    (@isRoughlyGeodesic_of_connected G (RelCayleyGraph X H) hrips.connected)
    (@isRoughlyGeodesic_of_connected G (RelCayleyGraph X' H) hrips'.connected)
    _ 0 id hqi.choose_spec.2 (1 : G) (1 : G)

/-- $G$-equivariance of `relBoundaryHomeomorphOfFinGen`. -/
theorem relBoundaryHomeomorphOfFinGen_smul {X X' : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hX'_fin : X'.Finite) (hX'_gen : Subgroup.closure X' = ⊤)
    {H : κ → Subgroup G} {ν ν' : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (hrips' : (RelCayleyGraph X' H).IsRipsHyperbolicWith ν')
    (g : G) (η : RelCayleyBoundary hrips) :
    let _ := relBoundaryAction hrips
    let _ := relBoundaryAction hrips'
    relBoundaryHomeomorphOfFinGen hX_fin hX_gen hX'_fin hX'_gen hrips hrips' (g • η) =
      g • relBoundaryHomeomorphOfFinGen hX_fin hX_gen hX'_fin hX'_gen hrips hrips' η := by
  intro _ _
  refine @Metric.GromovBoundary.ind G
      hrips.connected.metricSpace.toPseudoMetricSpace hrips.isGromovHyperbolic 1
      (fun η ↦ relBoundaryHomeomorphOfFinGen hX_fin hX_gen hX'_fin hX'_gen hrips hrips' (g • η) =
        g • relBoundaryHomeomorphOfFinGen hX_fin hX_gen hX'_fin hX'_gen hrips hrips' η)
      ?_ η
  intro u hu
  have hgu := (Group.relCayleyLeftMulIso X H g).isGromovSeq hrips.connected
    hrips.connected 1 1 hu
  have hqi := Group.exists_isQuasiIsometry_id_relCayleyGraph hX_fin hX_gen hX'_fin hX'_gen H
  have hq := @Metric.IsQuasiIsometry.isQuasiIsometricEmbedding G G
    hrips.connected.metricSpace.toPseudoMetricSpace
    hrips'.connected.metricSpace.toPseudoMetricSpace _ 0 id hqi.choose_spec.2
  have hu' := @Metric.IsQuasiIsometricEmbedding.isGromovSeq_comp G G
    hrips.connected.metricSpace.toPseudoMetricSpace
    hrips'.connected.metricSpace.toPseudoMetricSpace
    hrips.isGromovHyperbolic hrips'.isGromovHyperbolic
    (@isRoughlyGeodesic_of_connected G (RelCayleyGraph X H) hrips.connected)
    (@isRoughlyGeodesic_of_connected G (RelCayleyGraph X' H) hrips'.connected)
    _ 0 id hq (1 : G) (1 : G) u hu
  have hgu' := (Group.relCayleyLeftMulIso X' H g).isGromovSeq hrips'.connected
    hrips'.connected 1 1 hu'
  change relBoundaryHomeomorphOfFinGen hX_fin hX_gen hX'_fin hX'_gen hrips hrips'
      (relBoundaryHomeomorph hrips g
        (@Metric.GromovBoundary.mk G hrips.connected.metricSpace.toPseudoMetricSpace
          hrips.isGromovHyperbolic 1 u hu)) =
    relBoundaryHomeomorph hrips' g
      (relBoundaryHomeomorphOfFinGen hX_fin hX_gen hX'_fin hX'_gen hrips hrips'
        (@Metric.GromovBoundary.mk G hrips.connected.metricSpace.toPseudoMetricSpace
          hrips.isGromovHyperbolic 1 u hu))
  rw [relBoundaryHomeomorph_mk hrips g hu hgu]
  simp only [relBoundaryHomeomorphOfFinGen, Metric.gromovBoundaryHomeomorph_apply,
    Metric.gromovBoundaryMap_mk]
  rw [relBoundaryHomeomorph_mk hrips' g hu' hgu']
  congr 1

/-- **Theorem A (`\label{A}`, generating-set invariance)**: Hyperfiniteness of the boundary
orbit equivalence relation on $\partial \hat{\Gamma}$ is invariant under change of finite
generating set $X \leftrightarrow X'$. -/
theorem relBoundaryOrbitRel_isHyperfiniteBorel_iff_of_finGen {X X' : Set G}
    (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (hX'_fin : X'.Finite) (hX'_gen : Subgroup.closure X' = ⊤)
    {H : κ → Subgroup G} {ν ν' : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (hrips' : (RelCayleyGraph X' H).IsRipsHyperbolicWith ν') :
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    let _ : MeasurableSpace (RelCayleyBoundary hrips') := borel _
    (relBoundaryOrbitRel hrips).IsHyperfiniteBorel ↔
      (relBoundaryOrbitRel hrips').IsHyperfiniteBorel := by
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  let _ : MeasurableSpace (RelCayleyBoundary hrips') := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : BorelSpace (RelCayleyBoundary hrips') := ⟨rfl⟩
  let _ := relBoundaryAction hrips
  let _ := relBoundaryAction hrips'
  let φ := relBoundaryHomeomorphOfFinGen hX_fin hX_gen hX'_fin hX'_gen hrips hrips'
  refine Setoid.isHyperfiniteBorel_iff_of_measurableEquiv φ.toMeasurableEquiv fun η₁ η₂ ↦ ?_
  change (relBoundaryOrbitRel hrips) η₁ η₂ ↔ (relBoundaryOrbitRel hrips') (φ η₁) (φ η₂)
  rw [relBoundaryOrbitRel_def, relBoundaryOrbitRel_def, MulAction.orbitRel_apply,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, (relBoundaryHomeomorphOfFinGen_smul
      hX_fin hX_gen hX'_fin hX'_gen hrips hrips' g η₂).symm⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, φ.injective ?_⟩
    rw [relBoundaryHomeomorphOfFinGen_smul]
    exact hg

/-- **Theorem A (`\label{A}`)**: Let $G$ be a finitely generated group hyperbolic relative to a
finite collection of subgroups $\mathcal{P} = \{H_k\}_{k \in \kappa}$
(`Group.IsRelativelyHyperbolic G H`), and let $\hat{\Gamma}$ be the relative Cayley graph with
respect to any finite generating set $X$ of $G$. Then the natural left-multiplication action of
$G$ on the geodesic boundary $\partial \hat{\Gamma}$ induces a hyperfinite Borel orbit
equivalence relation. -/
theorem isHyperfiniteBorel_relBoundaryOrbitRel_of_isRelativelyHyperbolic
    {H : κ → Subgroup G} (hRH : Group.IsRelativelyHyperbolic G H)
    {X : Set G} (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    {ν : ℕ} (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
    (relBoundaryOrbitRel hrips).IsHyperfiniteBorel := by
  have _ : Countable G := hRH.countable
  obtain ⟨ν₀, hslim⟩ := hRH.exists_relCayley_word_slim hX_fin hX_gen
  let hrips₀ := Group.isRipsHyperbolicWith_relCayleyGraph_of_word_slim hX_gen hslim
  have hhyp₀ := isHyperfiniteBorel_relBoundaryOrbitRel hX_fin hX_gen hslim hrips₀
  exact (relBoundaryOrbitRel_isHyperfiniteBorel_iff_of_finGen
    hX_fin hX_gen hX_fin hX_gen hrips₀ hrips).mp hhyp₀

/-- **Corollary B (`\label{B}`)**: Let $G$ be a finitely generated group hyperbolic relative to a
finite collection of subgroups $\mathcal{P} = \{H_k\}_{k \in \kappa}$. Then the natural action of
$G$ on the Bowditch boundary $\partial(G, \mathcal{P})$ induces a hyperfinite Borel orbit
equivalence relation. -/
theorem isHyperfiniteBorel_bowditchBoundaryOrbitRel
    {H : κ → Subgroup G} (hRH : Group.IsRelativelyHyperbolic G H)
    {S : Set G} (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    {δ : ℕ} (hrips_con : (ConedOffGraph S H).IsRipsHyperbolicWith δ)
    (hfine_con : (ConedOffGraph S H).IsFine) :
    let _ : MeasurableSpace (BowditchBoundary hrips_con) := borel _
    (bowditchBoundaryOrbitRel hrips_con).IsHyperfiniteBorel := by
  have _ : Countable G := hRH.countable
  have _ : Countable κ := hRH.1.to_countable
  obtain ⟨ν, hslim⟩ := hRH.exists_relCayley_word_slim hS_fin hS_gen
  let hrips_rel := Group.isRipsHyperbolicWith_relCayleyGraph_of_word_slim hS_gen hslim
  have hrel_hyp := isHyperfiniteBorel_relBoundaryOrbitRel hS_fin hS_gen hslim hrips_rel
  exact isHyperfiniteBorel_bowditch_of_relBoundary hS_fin hS_gen hS_fin hS_gen
    hrips_rel hrips_con hfine_con hrel_hyp

/-- **Corollary B (`\label{B}`, existential form)**: For every relatively hyperbolic pair
$(G, \mathcal{P})$ (`Group.IsRelativelyHyperbolic G H`), there exists a finite generating set $S$
of $G$ whose coned-off Cayley graph $\Gamma_{\mathrm{con}}(G, S, \mathcal{H})$ is Rips hyperbolic
and fine, and the natural $G$-action on the Bowditch boundary $\partial(G, \mathcal{P})$ induces
a hyperfinite Borel orbit equivalence relation. -/
theorem exists_bowditchBoundary_isHyperfiniteBorel
    {H : κ → Subgroup G} (hRH : Group.IsRelativelyHyperbolic G H) :
    ∃ (S : Set G) (_ : S.Finite) (_ : Subgroup.closure S = ⊤) (δ : ℕ)
      (hrips_con : (ConedOffGraph S H).IsRipsHyperbolicWith δ) (_ : (ConedOffGraph S H).IsFine),
      let _ : MeasurableSpace (BowditchBoundary hrips_con) := borel _
      (bowditchBoundaryOrbitRel hrips_con).IsHyperfiniteBorel := by
  obtain ⟨_, _, S, hS_fin, hS_gen, ⟨δ, hrips_con⟩, hfine_con⟩ :=
    show Group.IsRelativelyHyperbolic G H from hRH
  exact ⟨S, hS_fin, hS_gen, δ, hrips_con, hfine_con,
    isHyperfiniteBorel_bowditchBoundaryOrbitRel hRH hS_fin hS_gen hrips_con hfine_con⟩

end MainResults

end Papers.arxiv_2212_00236
