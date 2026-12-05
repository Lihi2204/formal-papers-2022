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

public import Papers.arxiv_2212_00236.BorelClaims

/-!
# Smoothness on the Non-Divergent Locus $[Z]_E$ (`arXiv:2212.00236` §4)

Formalizes the non-divergent locus and smoothness half of Section 4 (Definition 4.14,
Lemmas 4.15–4.16) of Chris Karpinski, *"Hyperfiniteness of boundary actions of relatively
hyperbolic groups"* (`arXiv:2212.00236`):

- **Definition 4.14 (`\label{4.14}`)**: The non-divergent boundary subset
  $Z = \{\eta \in \partial \hat{\Gamma} : k_n^\eta \nrightarrow \infty\}$, its characterization via
  a stable witness $g_\eta \in \bigcap_{n \in \mathbb{N}} T_n^\eta$, and its Borel measurability
  (`nonDivRelBoundarySet`, `mem_nonDivRelBoundarySet_iff_exists_g`,
  `measurableSet_nonDivRelBoundarySet`).
- **Lemma 4.15 (`\label{4.15}`)**: The map $\alpha : (Z, E|_Z) \to (\partial \hat{\Gamma}, =)$
  sending $\eta \mapsto g_\eta^{-1} \cdot \eta$ is a Borel reduction
  (`nonDivReduction`, `borelReducible_relBoundaryOrbitRel_nonDiv`).
- **Lemma 4.16 (`\label{4.16}`)**: $E$ is smooth on the saturation $[Z]_E$
  (`isSmooth_relBoundaryOrbitRel_saturation_nonDiv`).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology

namespace Papers.arxiv_2212_00236

private lemma minInfMatrix_apply_of_le {G : Type*} [Group G] [Countable G] {κ : Type*}
    {X : Set G} (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) {n m : ℕ} (hnm : n ≤ m) (i j : Fin n) :
    minInfMatrix hX_fin hX_gen hslim hrips η m ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩
      ⟨j.1, Nat.lt_of_lt_of_le j.2 hnm⟩ =
    minInfMatrix hX_fin hX_gen hslim hrips η n i j := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
    have hres := congrFun (congrFun (restrictMatrix_minInfMatrix_succ hX_fin hX_gen hslim hrips η k)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 hnk⟩) ⟨j.1, Nat.lt_of_lt_of_le j.2 hnk⟩
    exact hres.trans ih

private lemma codedRayLabel_eq_of_forall_truncSeq_eq {G : Type*} [Group G] [Countable G]
    {γ₁ γ₂ : ℕ → G} (h : ∀ m : ℕ, truncSeq (codedRayLabel γ₁) m = truncSeq (codedRayLabel γ₂) m) :
    codedRayLabel γ₁ = codedRayLabel γ₂ := by
  funext n
  simp only [codedRayLabel_def]
  congr 1
  set k₁ := @Encodable.encode G groupEncodable ((γ₁ n)⁻¹ * γ₁ (n + 1))
  set k₂ := @Encodable.encode G groupEncodable ((γ₂ n)⁻¹ * γ₂ (n + 1))
  let m := max k₁ k₂ + n + 1
  have hget : ∀ j < m, (List.replicate k₁ true).getD j false =
      (List.replicate k₂ true).getD j false := fun j hj ↦ by
    have h1 := congrFun (congrFun (h m) ⟨n, by omega⟩) ⟨j, hj⟩
    simpa [truncSeq_apply, codedRayLabel_def, k₁, k₂] using h1
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hget k₁ (by omega)
    have hleft : (List.replicate k₁ true).getD k₁ false = false := by
      rw [List.getD_eq_getElem?_getD]; simp
    have hright : (List.replicate k₂ true).getD k₁ false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [hlt]
    rw [hleft, hright] at h1
    cases h1
  · have h1 := hget k₂ (by omega)
    have hleft : (List.replicate k₁ true).getD k₂ false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [hgt]
    have hright : (List.replicate k₂ true).getD k₂ false = false := by
      rw [List.getD_eq_getElem?_getD]; simp
    rw [hleft, hright] at h1
    cases h1

/-! ### 1. Non-Divergent Locus $Z$ and Smoothness on $[Z]_E$ (Def. 4.14, Lemmas 4.15–4.16) -/

section NonDivergentSmoothness

variable {G : Type*} [Group G] [Countable G] {κ : Type*}

/-- **Definition 4.14 (`\label{4.14}`)**: The non-divergent boundary locus
$Z = \{\eta \in \partial \hat{\Gamma} : k_n^\eta \nrightarrow \infty\}$. -/
noncomputable def nonDivRelBoundarySet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    Set (RelCayleyBoundary hrips) :=
  {η : RelCayleyBoundary hrips | ¬ Tendsto (kDist hX_fin hX_gen hslim hrips η) atTop atTop}

/-- Characterization of $Z$: $\eta \in Z$ iff there exists $g_\eta \in G$ such that
$g_\eta \in T_n^\eta$ for all $n \in \mathbb{N}$ (equivalently, $(k_n^\eta)$ is bounded). -/
theorem mem_nonDivRelBoundarySet_iff_exists_g {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) :
    η ∈ nonDivRelBoundarySet hX_fin hX_gen hslim hrips ↔
      ∃ g : G, ∀ n : ℕ, g ∈ tSet hX_fin hX_gen hslim hrips η n := by
  let k := kDist hX_fin hX_gen hslim hrips η
  have hk_mono : Monotone k := kDist_mono hX_fin hX_gen hslim hrips η
  constructor
  · intro hnot
    have hbdd : ∃ M : ℕ, ∀ n : ℕ, k n ≤ M := by
      by_contra hnbdd
      push Not at hnbdd
      refine hnot (tendsto_atTop_atTop.mpr fun M ↦ ?_)
      obtain ⟨N, hN⟩ := hnbdd M
      exact ⟨N, fun n hn ↦ le_trans (le_of_lt hN) (hk_mono hn)⟩
    obtain ⟨M, hM⟩ := hbdd
    let BallM : Set G :=
      geoZeroSet hrips 1 η ∩ {g : G | (RelCayleyGraph X H).dist 1 g ≤ M}
    have hBallM_fin : BallM.Finite :=
      (finite_geoZeroSet_inter_closedBall_and_ncard_le hX_fin hX_gen hslim hrips 1 1 η M).1
    have hgMin_mem : ∀ n : ℕ, gMin hX_fin hX_gen hslim hrips η n ∈ BallM := fun n ↦
      ⟨SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle hrips 1 1 η
        (gMin_mem_tSet hX_fin hX_gen hslim hrips η n).1, hM n⟩
    have : Finite BallM := hBallM_fin.to_subtype
    obtain ⟨g, hinf⟩ := Finite.exists_infinite_fiber
      (f := fun n : ℕ ↦ (⟨gMin hX_fin hX_gen hslim hrips η n, hgMin_mem n⟩ : BallM))
    have hg_inf : {n : ℕ | gMin hX_fin hX_gen hslim hrips η n = g.1}.Infinite := by
      have hset :
          {n : ℕ | (⟨gMin hX_fin hX_gen hslim hrips η n, hgMin_mem n⟩ : BallM) = g}.Infinite :=
        Set.infinite_coe_iff.mp hinf
      convert hset using 1
      ext n
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    refine ⟨g.1, fun n ↦ ?_⟩
    obtain ⟨m, hm_eq, hm_ge⟩ := (Set.infinite_iff_exists_gt.mp hg_inf) n
    exact tSet_anti hX_fin hX_gen hslim hrips η (le_of_lt hm_ge)
      (hm_eq ▸ gMin_mem_tSet hX_fin hX_gen hslim hrips η m)
  · rintro ⟨g, hg⟩ htend
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend ((RelCayleyGraph X H).dist 1 g + 1)
    have h1 := hN N le_rfl
    have h2 : k N ≤ (RelCayleyGraph X H).dist 1 g :=
      relDist_le_of_relDistLE X H (gMin_le_of_mem_tSet hX_fin hX_gen hslim hrips η N (hg N))
    dsimp only [k] at h2
    omega

/-- Chosen witness $g_\eta \in \bigcap_{n \in \mathbb{N}} T_n^\eta$ for $\eta \in Z$. -/
noncomputable def stableMinWitness {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    {η : RelCayleyBoundary hrips}
    (hη : η ∈ nonDivRelBoundarySet hX_fin hX_gen hslim hrips) : G :=
  ((mem_nonDivRelBoundarySet_iff_exists_g hX_fin hX_gen hslim hrips η).mp hη).choose

theorem stableMinWitness_mem_tSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    {η : RelCayleyBoundary hrips}
    (hη : η ∈ nonDivRelBoundarySet hX_fin hX_gen hslim hrips) (n : ℕ) :
    stableMinWitness hX_fin hX_gen hslim hrips hη ∈ tSet hX_fin hX_gen hslim hrips η n :=
  ((mem_nonDivRelBoundarySet_iff_exists_g hX_fin hX_gen hslim hrips η).mp hη).choose_spec n

/-- Compactness extraction: for $\eta \in Z$, there exists a combinatorial geodesic ray
$\gamma^\eta \in \mathrm{CGR}(g_\eta, \eta)$ whose label matches $s_n^\eta$ at every scale $n$. -/
theorem exists_ray_stableMinWitness {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    {η : RelCayleyBoundary hrips}
    (hη : η ∈ nonDivRelBoundarySet hX_fin hX_gen hslim hrips) :
    ∃ γ ∈ cgrSet hrips (stableMinWitness hX_fin hX_gen hslim hrips hη) η,
      ∀ n : ℕ, truncSeq (codedRayLabel γ) n = minInfMatrix hX_fin hX_gen hslim hrips η n := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  let g₀ := stableMinWitness hX_fin hX_gen hslim hrips hη
  have hγs : ∀ n : ℕ, ∃ γ ∈ cgrSet hrips g₀ η,
      truncSeq (codedRayLabel γ) n = minInfMatrix hX_fin hX_gen hslim hrips η n :=
    fun n ↦ (stableMinWitness_mem_tSet hX_fin hX_gen hslim hrips hη n).2
  choose γs hγs_mem hγs_lab using hγs
  obtain ⟨γ, _, ψ, hψ, hγ_tend⟩ :=
    (isCompact_cgrSet hX_fin hX_gen hslim hrips g₀ η).tendsto_subseq hγs_mem
  have hpt : ∀ t : ℕ, ∃ K : ℕ, ∀ m ≥ K, γs (ψ m) t = γ t := fun t ↦ by
    have h := (tendsto_pi_nhds.mp hγ_tend t) ((isOpen_discrete {γ t}).mem_nhds rfl)
    exact eventually_atTop.mp h
  have hγ_in : γ ∈ cgrSet hrips g₀ η :=
    (SimpleGraph.isClosed_cgrSet hrips 1 g₀ η).mem_of_tendsto hγ_tend
      (Eventually.of_forall fun m ↦ hγs_mem (ψ m))
  refine ⟨γ, hγ_in, fun n ↦ ?_⟩
  have hpt_all : ∀ t ≤ n + 1, ∃ K : ℕ, ∀ m ≥ K, γs (ψ m) t = γ t := fun t _ ↦ hpt t
  choose Kt hKt using hpt_all
  let K : ℕ :=
    max n ((Finset.range (n + 2)).sup fun t ↦ if ht : t ≤ n + 1 then Kt t ht else 0)
  have hK_ge_n : n ≤ ψ K := le_trans (le_max_left _ _) (hψ.id_le K)
  have h_eq_prefix : ∀ t ≤ n + 1, γs (ψ K) t = γ t := fun t ht ↦ by
    refine hKt t ht K (le_trans ?_ (le_max_right _ _))
    have hmem : t ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    have hsup := Finset.le_sup (f := fun s ↦ if hs : s ≤ n + 1 then Kt s hs else 0) hmem
    simpa [ht] using hsup
  ext i j
  simp only [truncSeq_apply, codedRayLabel_def]
  rw [← h_eq_prefix i.1 (by omega), ← h_eq_prefix (i.1 + 1) (by omega)]
  have h1 := congrFun (congrFun (hγs_lab (ψ K)) ⟨i.1, Nat.lt_of_lt_of_le i.2 hK_ge_n⟩)
    ⟨j.1, Nat.lt_of_lt_of_le j.2 hK_ge_n⟩
  simpa [truncSeq_apply, codedRayLabel_def,
    minInfMatrix_apply_of_le hX_fin hX_gen hslim hrips η hK_ge_n i j] using h1

/-- Helper Borel measurability of the $n$-th level relation $\{(\eta, g) : g \in T_n^\eta\}$. -/
theorem measurableSet_tSetRel {X : Set G} (hX_fin : X.Finite)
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
    let _ : MeasurableSpace G := ⊤
    MeasurableSet {p : RelCayleyBoundary hrips × G |
      p.2 ∈ tSet hX_fin hX_gen hslim hrips p.1 n} := by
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
    {q | q.2.2 ⟨0, Nat.succ_pos q.2.1⟩ ∈ geoOneSet hrips 1 q.1 ∧
      ∃ γ ∈ cgrSet hrips (q.2.2 ⟨0, Nat.succ_pos q.2.1⟩) q.1,
        ∀ i : Fin (q.2.1 + 1), γ i.1 = q.2.2 i}
  let S_n : Set (RelCayleyBoundary hrips × BinaryMatrix n) :=
    {q | q.2 = minInfMatrix hX_fin hX_gen hslim hrips q.1 n}
  have hD_meas : MeasurableSet D := measurableSet_geoOnePrefixCgrSet hX_fin hX_gen hslim hrips
  have hS_meas : MeasurableSet S_n := measurableSet_minInfMatrixGraph hX_fin hX_gen hslim hrips n
  let extPrefix : (Fin (n + 1) → G) → ℕ → G := fun u t ↦ u ⟨min t n, by omega⟩
  have heq : {p : RelCayleyBoundary hrips × G | p.2 ∈ tSet hX_fin hX_gen hslim hrips p.1 n} =
      ⋃ (u : Fin (n + 1) → G),
        {p : RelCayleyBoundary hrips × G | u ⟨0, Nat.succ_pos n⟩ = p.2} ∩
        ((fun p : RelCayleyBoundary hrips × G ↦ (p.1, (⟨n, u⟩ : FinVertexPrefix G))) ⁻¹' D) ∩
        ((fun p : RelCayleyBoundary hrips × G ↦
          (p.1, truncSeq (codedRayLabel (extPrefix u)) n)) ⁻¹' S_n) := by
    ext ⟨η, g⟩
    simp only [mem_tSet_iff, D, S_n, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hg_geo, γ, hγ, hlab⟩
      let u : Fin (n + 1) → G := fun i ↦ γ i.1
      have hu0 : u ⟨0, Nat.succ_pos n⟩ = g := hγ.2.1
      have htrunc : truncSeq (codedRayLabel (extPrefix u)) n = truncSeq (codedRayLabel γ) n := by
        ext i j
        simp only [truncSeq_apply, codedRayLabel_def, extPrefix, u]
        have h0 : min i.1 n = i.1 := Nat.min_eq_left (Nat.le_of_lt i.2)
        have h1 : min (i.1 + 1) n = i.1 + 1 := Nat.min_eq_left (Nat.succ_le_of_lt i.2)
        rw [h0, h1]
      refine ⟨u, ⟨hu0, ?_, γ, ?_, fun _ ↦ rfl⟩, htrunc.trans hlab⟩
      · rwa [hu0]
      · rwa [hu0]
    · rintro ⟨u, ⟨rfl, hu_geo, γ, hγ, hpref⟩, hlab⟩
      refine ⟨hu_geo, γ, hγ, ?_⟩
      have htrunc : truncSeq (codedRayLabel (extPrefix u)) n = truncSeq (codedRayLabel γ) n := by
        ext i j
        simp only [truncSeq_apply, codedRayLabel_def, extPrefix]
        have h0 : min i.1 n = i.1 := Nat.min_eq_left (Nat.le_of_lt i.2)
        have h1 : min (i.1 + 1) n = i.1 + 1 := Nat.min_eq_left (Nat.succ_le_of_lt i.2)
        have hu0 : u ⟨min i.1 n, by omega⟩ = γ i.1 :=
          (congrArg u (Fin.ext h0)).trans (hpref ⟨i.1, Nat.lt_succ_of_lt i.2⟩).symm
        have hu1 : u ⟨min (i.1 + 1) n, by omega⟩ = γ (i.1 + 1) :=
          (congrArg u (Fin.ext h1)).trans (hpref ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).symm
        rw [hu0, hu1]
      exact htrunc.symm.trans hlab
  rw [heq]
  refine MeasurableSet.iUnion fun u ↦ MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · have heq' : {p : RelCayleyBoundary hrips × G | u ⟨0, Nat.succ_pos n⟩ = p.2} =
        Prod.snd ⁻¹' {u ⟨0, Nat.succ_pos n⟩} := by ext p; simp [eq_comm]
    rw [heq']
    exact (DiscreteMeasurableSpace.forall_measurableSet {u ⟨0, Nat.succ_pos n⟩}).preimage
      measurable_snd
  · exact (measurable_fst.prodMk measurable_const) hD_meas
  · exact (measurable_fst.prodMk measurable_const) hS_meas

/-- The non-divergent locus $Z$ is Borel in $\partial \hat{\Gamma}$. -/
theorem measurableSet_nonDivRelBoundarySet {X : Set G} (hX_fin : X.Finite)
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
    MeasurableSet (nonDivRelBoundarySet hX_fin hX_gen hslim hrips) := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  have hT_meas : ∀ n : ℕ, MeasurableSet
      {p : RelCayleyBoundary hrips × G | p.2 ∈ tSet hX_fin hX_gen hslim hrips p.1 n} :=
    measurableSet_tSetRel hX_fin hX_gen hslim hrips
  have heq : nonDivRelBoundarySet hX_fin hX_gen hslim hrips =
      ⋃ (g : G), ⋂ (n : ℕ),
        (fun η : RelCayleyBoundary hrips ↦ (η, g)) ⁻¹'
          {p : RelCayleyBoundary hrips × G | p.2 ∈ tSet hX_fin hX_gen hslim hrips p.1 n} := by
    ext η
    simp only [mem_nonDivRelBoundarySet_iff_exists_g, mem_iUnion, mem_iInter, mem_preimage,
      mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iUnion fun g ↦ MeasurableSet.iInter fun n ↦
    (measurable_id.prodMk measurable_const) (hT_meas n)

/-- **Lemma 4.15 (`\label{4.15}`, reduction map)**: $\alpha : Z \to \partial \hat{\Gamma}$,
$\eta \mapsto g_\eta^{-1} \cdot \eta$. -/
noncomputable def nonDivReduction {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : nonDivRelBoundarySet hX_fin hX_gen hslim hrips) : RelCayleyBoundary hrips :=
  let _ := relBoundaryAction hrips
  (stableMinWitness hX_fin hX_gen hslim hrips η.2)⁻¹ • η.1

/-- $\alpha(\theta) = \alpha(\eta) \iff \theta E \eta$ for all $\eta, \theta \in Z$. -/
theorem nonDivReduction_eq_iff {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η θ : nonDivRelBoundarySet hX_fin hX_gen hslim hrips) :
    nonDivReduction hX_fin hX_gen hslim hrips θ =
      nonDivReduction hX_fin hX_gen hslim hrips η ↔
      relBoundaryOrbitRel hrips η.1 θ.1 := by
  let _ := relBoundaryAction hrips
  let gη := stableMinWitness hX_fin hX_gen hslim hrips η.2
  let gθ := stableMinWitness hX_fin hX_gen hslim hrips θ.2
  constructor
  · intro hα
    refine MulAction.orbitRel_apply.mpr ⟨gη * gθ⁻¹, ?_⟩
    change (gη * gθ⁻¹) • θ.1 = η.1
    rw [mul_smul]
    have hα' : gθ⁻¹ • θ.1 = gη⁻¹ • η.1 := hα
    rw [hα', smul_inv_smul]
  · intro horb
    obtain ⟨g, hθ_eq⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp ((relBoundaryOrbitRel hrips).symm horb))
    obtain ⟨γη, hγη, hγη_lab⟩ := exists_ray_stableMinWitness hX_fin hX_gen hslim hrips η.2
    obtain ⟨γθ, hγθ, hγθ_lab⟩ := exists_ray_stableMinWitness hX_fin hX_gen hslim hrips θ.2
    let γη' : ℕ → G := fun t ↦ gη⁻¹ * γη t
    let γθ' : ℕ → G := fun t ↦ gθ⁻¹ * γθ t
    have hγη'_0 : γη' 0 = 1 := by dsimp [γη']; rw [hγη.2.1, inv_mul_cancel]
    have hγθ'_0 : γθ' 0 = 1 := by dsimp [γθ']; rw [hγθ.2.1, inv_mul_cancel]
    have hlab_eq : codedRayLabel γθ' = codedRayLabel γη' :=
      codedRayLabel_eq_of_forall_truncSeq_eq fun m ↦ by
        rw [codedRayLabel_leftMul, codedRayLabel_leftMul, hγθ_lab m, hγη_lab m,
          ← hθ_eq, minInfMatrix_smul]
    have hray_eq : γθ' = γη' :=
      eq_of_zero_eq_of_codedRayLabel_eq (hγθ'_0.trans hγη'_0.symm) hlab_eq
    have hmapη := SimpleGraph.map_cgrSet_of_iso (Group.relCayleyLeftMulIso X H gη⁻¹)
      hrips hrips 1 1 gη η.1
    have hmemη : γη' ∈ cgrSet hrips 1 (gη⁻¹ • η.1) := by
      have hmem : (fun t ↦ Group.relCayleyLeftMulIso X H gη⁻¹ (γη t)) ∈
          SimpleGraph.cgrSet hrips 1 (Group.relCayleyLeftMulIso X H gη⁻¹ gη)
            (relBoundaryHomeomorph hrips gη⁻¹ η.1) := by
        rw [relBoundaryHomeomorph_def, ← hmapη]; exact ⟨γη, hγη, rfl⟩
      simpa [γη', Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
        cgrSet_def] using hmem
    have hmapθ := SimpleGraph.map_cgrSet_of_iso (Group.relCayleyLeftMulIso X H gθ⁻¹)
      hrips hrips 1 1 gθ θ.1
    have hmemθ : γθ' ∈ cgrSet hrips 1 (gθ⁻¹ • θ.1) := by
      have hmem : (fun t ↦ Group.relCayleyLeftMulIso X H gθ⁻¹ (γθ t)) ∈
          SimpleGraph.cgrSet hrips 1 (Group.relCayleyLeftMulIso X H gθ⁻¹ gθ)
            (relBoundaryHomeomorph hrips gθ⁻¹ θ.1) := by
        rw [relBoundaryHomeomorph_def, ← hmapθ]; exact ⟨γθ, hγθ, rfl⟩
      simpa [γθ', Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
        cgrSet_def] using hmem
    change gθ⁻¹ • θ.1 = gη⁻¹ • η.1
    rw [← hmemθ.2.2, ← hmemη.2.2]
    congr 1

/-- **Lemma 4.15 (`\label{4.15}`)**: $\alpha : (Z, E|_Z) \to (\partial \hat{\Gamma}, =)$ is a
Borel reduction. -/
theorem borelReducible_relBoundaryOrbitRel_nonDiv {X : Set G} (hX_fin : X.Finite)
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
    ((relBoundaryOrbitRel hrips).comap
      (Subtype.val : nonDivRelBoundarySet hX_fin hX_gen hslim hrips →
        RelCayleyBoundary hrips)).BorelReducible
      (⊥ : Setoid (RelCayleyBoundary hrips)) := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  have _ : PolishSpace G := inferInstance
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  have _ : BorelSpace G := ⟨borel_eq_top_of_discrete.symm⟩
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := hrips.polishSpace_gromovBoundary 1
  let _ : MeasurableSpace (List Bool) := ⊤
  have _ : DiscreteMeasurableSpace (List Bool) := ⟨fun _ ↦ trivial⟩
  have hZ_meas : MeasurableSet (nonDivRelBoundarySet hX_fin hX_gen hslim hrips) :=
    measurableSet_nonDivRelBoundarySet hX_fin hX_gen hslim hrips
  have _ : StandardBorelSpace (nonDivRelBoundarySet hX_fin hX_gen hslim hrips) :=
    hZ_meas.standardBorel
  let R : Set (RelCayleyBoundary hrips × G × (ℕ → G)) :=
    {q | q.2.2 ∈ cgrSet hrips q.2.1 q.1}
  have hR_closed : IsClosed R := isClosed_cgrRelSet hX_fin hX_gen hslim hrips
  let U : Set (nonDivRelBoundarySet hX_fin hX_gen hslim hrips × (ℕ → List Bool)) :=
    {p | ∀ n : ℕ, truncSeq p.2 n = minInfMatrix hX_fin hX_gen hslim hrips p.1.1 n}
  have hU_meas : MeasurableSet U := by
    have heq : U = ⋂ (n : ℕ),
        (fun p : nonDivRelBoundarySet hX_fin hX_gen hslim hrips × (ℕ → List Bool) ↦
          (p.1.1, truncSeq p.2 n)) ⁻¹'
          {q : RelCayleyBoundary hrips × BinaryMatrix n |
            q.2 = minInfMatrix hX_fin hX_gen hslim hrips q.1 n} := by
      ext ⟨η, s⟩; simp [U]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ ?_
    let _ : MeasurableSpace (BinaryMatrix n) := ⊤
    have _ : DiscreteMeasurableSpace (BinaryMatrix n) := ⟨fun _ ↦ trivial⟩
    have htrunc_meas : Measurable (fun s : ℕ → List Bool ↦ truncSeq s n) := by
      intro A _
      have hA : (fun s : ℕ → List Bool ↦ truncSeq s n) ⁻¹' A =
          ⋃ w ∈ A, ⋂ (i : Fin n) (j : Fin n),
            {s : ℕ → List Bool | (s i.1).getD j.1 false = w i j} := by
        ext s
        simp only [mem_preimage, mem_iUnion, mem_iInter, mem_ofPred_eq]
        exact ⟨fun hs ↦ ⟨truncSeq s n, hs, fun _ _ ↦ rfl⟩,
          fun ⟨w, hwA, hw⟩ ↦ by
            have heq_w : truncSeq s n = w := funext fun i ↦ funext fun j ↦ hw i j
            rwa [heq_w]⟩
      rw [hA]
      refine MeasurableSet.biUnion (Set.to_countable A) fun w _ ↦
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      have hcomp : Measurable (fun s : ℕ → List Bool ↦ (s i.1).getD j.1 false) :=
        (measurable_of_countable (f := fun l : List Bool ↦ l.getD j.1 false)).comp
          (measurable_pi_apply i.1)
      exact hcomp (DiscreteMeasurableSpace.forall_measurableSet {w i j})
    exact ((measurable_subtype_coe.comp measurable_fst).prodMk
      (htrunc_meas.comp measurable_snd))
      (measurableSet_minInfMatrixGraph hX_fin hX_gen hslim hrips n)
  let T : Set ((nonDivRelBoundarySet hX_fin hX_gen hslim hrips × RelCayleyBoundary hrips) ×
      (ℕ → G)) :=
    {q | (q.1.2, 1, q.2) ∈ R ∧ (q.1.1, codedRayLabel q.2) ∈ U}
  have hT_meas : MeasurableSet T := by
    have h1_cont : Continuous
        (fun q : (nonDivRelBoundarySet hX_fin hX_gen hslim hrips × RelCayleyBoundary hrips) ×
          (ℕ → G) ↦ (q.1.2, (1 : G), q.2)) :=
      (continuous_snd.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
    have hcoded_meas : Measurable (codedRayLabel (G := G)) :=
      Measurable.of_eval fun i ↦ by
        have hstep : Measurable (fun p : G × G ↦
            List.replicate (@Encodable.encode G groupEncodable (p.1⁻¹ * p.2)) true) :=
          measurable_of_countable _
        exact @Measurable.comp (ℕ → G) (G × G) (List Bool) _ _ _ _ _ hstep
          ((measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1)))
    exact (hR_closed.preimage h1_cont).measurableSet.inter
      (((measurable_fst.comp measurable_fst).prodMk
        (hcoded_meas.comp measurable_snd)) hU_meas)
  have hT_sec : ∀ p : nonDivRelBoundarySet hX_fin hX_gen hslim hrips × RelCayleyBoundary hrips,
      (Descriptive.verticalSection T p).encard ≤ 1 := by
    rintro ⟨η, θ⟩
    refine (Set.encard_le_one_iff.mpr fun γ₁ γ₂ h₁ h₂ ↦ ?_)
    have h0 : γ₁ 0 = γ₂ 0 := h₁.1.2.1.trans h₂.1.2.1.symm
    have hlab : codedRayLabel γ₁ = codedRayLabel γ₂ :=
      codedRayLabel_eq_of_forall_truncSeq_eq fun m ↦ (h₁.2 m).trans (h₂.2 m).symm
    exact eq_of_zero_eq_of_codedRayLabel_eq h0 hlab
  have hgraph_eq : {p : nonDivRelBoundarySet hX_fin hX_gen hslim hrips × RelCayleyBoundary hrips |
      p.2 = nonDivReduction hX_fin hX_gen hslim hrips p.1} = Prod.fst '' T := by
    ext ⟨η, θ⟩
    simp only [mem_ofPred_eq, mem_image, Prod.exists, T, R]
    constructor
    · rintro rfl
      let _ := relBoundaryAction hrips
      obtain ⟨γη, hγη, hγη_lab⟩ := exists_ray_stableMinWitness hX_fin hX_gen hslim hrips η.2
      let gη := stableMinWitness hX_fin hX_gen hslim hrips η.2
      let γ' : ℕ → G := fun t ↦ gη⁻¹ * γη t
      have hmap := SimpleGraph.map_cgrSet_of_iso (Group.relCayleyLeftMulIso X H gη⁻¹)
        hrips hrips 1 1 gη η.1
      have hγ'_mem : γ' ∈ cgrSet hrips 1 (gη⁻¹ • η.1) := by
        have hmem : (fun t ↦ Group.relCayleyLeftMulIso X H gη⁻¹ (γη t)) ∈
            SimpleGraph.cgrSet hrips 1 (Group.relCayleyLeftMulIso X H gη⁻¹ gη)
              (relBoundaryHomeomorph hrips gη⁻¹ η.1) := by
          rw [relBoundaryHomeomorph_def, ← hmap]; exact ⟨γη, hγη, rfl⟩
        simpa [γ', Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
          cgrSet_def] using hmem
      refine ⟨η, gη⁻¹ • η.1, γ', ⟨hγ'_mem, fun n ↦ ?_⟩, rfl⟩
      dsimp only [U, mem_ofPred_eq, γ']
      rw [codedRayLabel_leftMul, hγη_lab n]
    · rintro ⟨η', θ', γ, ⟨hγ, hlab⟩, h_eq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
      let _ := relBoundaryAction hrips
      obtain ⟨γη, hγη, hγη_lab⟩ := exists_ray_stableMinWitness hX_fin hX_gen hslim hrips η'.2
      let gη := stableMinWitness hX_fin hX_gen hslim hrips η'.2
      let γ' : ℕ → G := fun t ↦ gη⁻¹ * γη t
      have hmap := SimpleGraph.map_cgrSet_of_iso (Group.relCayleyLeftMulIso X H gη⁻¹)
        hrips hrips 1 1 gη η'.1
      have hγ'_mem : γ' ∈ cgrSet hrips 1 (gη⁻¹ • η'.1) := by
        have hmem : (fun t ↦ Group.relCayleyLeftMulIso X H gη⁻¹ (γη t)) ∈
            SimpleGraph.cgrSet hrips 1 (Group.relCayleyLeftMulIso X H gη⁻¹ gη)
              (relBoundaryHomeomorph hrips gη⁻¹ η'.1) := by
          rw [relBoundaryHomeomorph_def, ← hmap]; exact ⟨γη, hγη, rfl⟩
        simpa [γ', Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
          cgrSet_def] using hmem
      have h0 : γ 0 = γ' 0 := hγ.2.1.trans hγ'_mem.2.1.symm
      have hlab' : codedRayLabel γ = codedRayLabel γ' :=
        codedRayLabel_eq_of_forall_truncSeq_eq fun m ↦ by
          rw [hlab m, codedRayLabel_leftMul, hγη_lab m]
      have hγ_eq : γ = γ' := eq_of_zero_eq_of_codedRayLabel_eq h0 hlab'
      have hlim_eq : hγ.1.limit hrips 1 = hγ'_mem.1.limit hrips 1 := by simp [hγ_eq]
      change _ = gη⁻¹ • η'.1
      exact hγ.2.2.symm.trans (hlim_eq.trans hγ'_mem.2.2)
  have hgraph_meas : MeasurableSet
      {p : nonDivRelBoundarySet hX_fin hX_gen hslim hrips × RelCayleyBoundary hrips |
        p.2 = nonDivReduction hX_fin hX_gen hslim hrips p.1} := by
    rw [hgraph_eq]
    exact hT_meas.fst_image_of_encard_verticalSection_le hT_sec
  have hα_meas : Measurable (nonDivReduction hX_fin hX_gen hslim hrips) := by
    intro B hB
    let G_B : Set (nonDivRelBoundarySet hX_fin hX_gen hslim hrips × RelCayleyBoundary hrips) :=
      {p | p.2 = nonDivReduction hX_fin hX_gen hslim hrips p.1} ∩ (Set.univ ×ˢ B)
    have hGB_meas : MeasurableSet G_B := hgraph_meas.inter (MeasurableSet.univ.prod hB)
    have hpre : nonDivReduction hX_fin hX_gen hslim hrips ⁻¹' B = Prod.fst '' G_B := by
      ext η
      simp only [G_B, mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq, mem_prod,
        mem_univ, true_and, Prod.exists]
      exact ⟨fun hB_η ↦ ⟨η, nonDivReduction hX_fin hX_gen hslim hrips η, ⟨rfl, hB_η⟩, rfl⟩,
        fun ⟨_, _, ⟨h_eq, hB_θ⟩, rfl⟩ ↦ h_eq ▸ hB_θ⟩
    rw [hpre]
    refine hGB_meas.fst_image_of_encard_verticalSection_le (M := 1) fun η ↦ ?_
    exact Set.encard_le_one_iff.mpr fun θ₁ θ₂ h₁ h₂ ↦ h₁.1.trans h₂.1.symm
  refine Setoid.borelReducible_iff.mpr ⟨nonDivReduction hX_fin hX_gen hslim hrips, hα_meas,
    fun η θ ↦ ?_⟩
  change relBoundaryOrbitRel hrips η.1 θ.1 ↔
    nonDivReduction hX_fin hX_gen hslim hrips η =
      nonDivReduction hX_fin hX_gen hslim hrips θ
  rw [eq_comm]
  exact (nonDivReduction_eq_iff hX_fin hX_gen hslim hrips η θ).symm

/-- **Lemma 4.16 (`\label{4.16}`)**: $E$ is smooth on the saturation $[Z]_E$. -/
theorem isSmooth_relBoundaryOrbitRel_saturation_nonDiv {X : Set G} (hX_fin : X.Finite)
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
    ((relBoundaryOrbitRel hrips).comap
      (Subtype.val : (relBoundaryOrbitRel hrips).saturation
        (nonDivRelBoundarySet hX_fin hX_gen hslim hrips) →
        RelCayleyBoundary hrips)).IsSmooth := by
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
  exact hE_cnt.isSmooth_saturation_of_isSmooth
    (measurableSet_nonDivRelBoundarySet hX_fin hX_gen hslim hrips)
    ((borelReducible_relBoundaryOrbitRel_nonDiv hX_fin hX_gen hslim hrips).isSmooth
      (Setoid.isSmooth_bot_iff.mpr inferInstance))

end NonDivergentSmoothness

end Papers.arxiv_2212_00236
