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

public import Papers.arxiv_2212_00236.NonDivergentSmoothness

/-!
# Hyperfiniteness on the Divergent Locus $Y$ (`arXiv:2212.00236` §4)

Formalizes the divergent locus and hyperfiniteness reduction in Section 4 (Definition 4.17,
Lemmas 4.18–4.21) of Chris Karpinski, *"Hyperfiniteness of boundary actions of relatively
hyperbolic groups"* (`arXiv:2212.00236`):

- **Definition 4.17 (`\label{4.17}`)**: The divergent locus $Y = \partial \hat{\Gamma} \setminus
  [Z]_E$, the maps $H_n : \partial \hat{\Gamma} \to 2^G$ defined by
  $H_n(\eta) = (g_n^\eta)^{-1} T_n^\eta$, and the shift action on $2^G$
  (`divRelBoundarySet`, `hSetFn`, `shiftMulAction`).
- **Lemma 4.18 (`\label{4.18}`)**: Uniform bound $K = (4(8\nu + 2\nu) + 1) B$ on the size of
  shift-equivalence classes in $\mathrm{im}\, H_n$ (`shiftClassBound`,
  `dist_le_eight_mul_of_smul_hSetFn_eq`, `ncard_range_hSetFn_inter_orbit_le`).
- **Lemma 4.19 (`\label{4.19}`)**: For each $n \in \mathbb{N}$, $H_n$ is Borel measurable and
  $\mathrm{im}\, H_n$ is analytic (`measurableSet_gMinGraph`, `measurable_hSetFn`).
- **Lemma 4.20 (`\label{4.20}`)**: The Marquis–Sabok finite Borel extension $F'_n \supseteq F_n$,
  Borel smoothness reductions $f_n : (2^G, F'_n) \to (2^{\mathbb{N}}, =)$, the induced map
  $f : \partial \hat{\Gamma} \to (2^{\mathbb{N}})^{\mathbb{N}}$, and the proof that
  $E' = f^{-1}(E_1)$ is a hyperfinite countable Borel equivalence relation
  (`finiteBorelShiftExt`, `shiftExtReductionFn`, `eOneCodingFn`, `ePrimeSetoid`,
  `isHyperfiniteBorel_ePrimeSetoid`).
- **Lemma 4.21 (`\label{4.21}`)**: $f$ is a homomorphism from $E|_Y$ to $E_1$
  (`homomorphism_relBoundaryOrbitRel_div_to_eOne`).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology

namespace Papers.arxiv_2212_00236

/-- Left-shift action of `G` on `2^G` (`G → Bool`): `(g • f) x = f (g⁻¹ * x)`. -/
@[instance_reducible]
def shiftMulAction (G : Type*) [Group G] : MulAction G (G → Bool) where
  smul g f x := f (g⁻¹ * x)
  one_smul f := by ext x; change f ((1 : G)⁻¹ * x) = f x; simp
  mul_smul g₁ g₂ f := by
    ext x
    change f ((g₁ * g₂)⁻¹ * x) = f (g₂⁻¹ * (g₁⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

theorem shiftMulAction_smul_apply {G : Type*} [Group G] (g : G) (f : G → Bool) (x : G) :
    let _ := shiftMulAction G
    (g • f) x = f (g⁻¹ * x) :=
  show f (g⁻¹ * x) = f (g⁻¹ * x) from rfl

section DivergentHyperfiniteness

variable {G : Type*} [Group G] [Countable G] {κ : Type*}

/-- **Definition 4.17 (`\label{4.17}`, divergent locus)**:
$Y = \partial \hat{\Gamma} \setminus [Z]_E$. -/
noncomputable def divRelBoundarySet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    Set (RelCayleyBoundary hrips) :=
  ((relBoundaryOrbitRel hrips).saturation (nonDivRelBoundarySet hX_fin hX_gen hslim hrips))ᶜ

/-- **Definition 4.17 (`\label{4.17}`, $H_n$)**: The map $H_n : \partial \hat{\Gamma} \to 2^G$
sending $\eta \mapsto (g_n^\eta)^{-1} T_n^\eta$, encoded as the indicator function in `G → Bool`. -/
noncomputable def hSetFn {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (n : ℕ) (η : RelCayleyBoundary hrips) (x : G) : Bool :=
  by
    classical
    exact decide (gMin hX_fin hX_gen hslim hrips η n * x ∈ tSet hX_fin hX_gen hslim hrips η n)

theorem hSetFn_apply_eq_true_iff {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (n : ℕ) (η : RelCayleyBoundary hrips) (x : G) :
    hSetFn hX_fin hX_gen hslim hrips n η x = true ↔
      gMin hX_fin hX_gen hslim hrips η n * x ∈ tSet hX_fin hX_gen hslim hrips η n := by
  simp [hSetFn]

/-- Uniform cardinality bound $K = (4(8\nu + 2\nu) + 1) B$ from Lemma 4.18. -/
noncomputable def shiftClassBound (X : Set G) (ν : ℕ) : ℕ :=
  (4 * (8 * ν + 2 * ν) + 1) * cgrSliceBound X ν

omit [Countable G] in
private theorem dist_ray_segment_le {X : Set G} (hX_gen : Subgroup.closure X = ⊤)
    {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    {γ₁ γ₂ : ℕ → G} (hγ₁ : (RelCayleyGraph X H).IsCombGeodesicRay γ₁)
    (hγ₂ : (RelCayleyGraph X H).IsCombGeodesicRay γ₂)
    {k₁ k₂ : ℕ} {x : G} (hk₁ : γ₁ k₁ = x) (hk₂ : γ₂ k₂ = x)
    {t : ℕ} (ht₁ : t ≤ k₁) (_ht₂ : t ≤ k₂) :
    (RelCayleyGraph X H).dist (γ₁ t) (γ₂ t) ≤
      3 * (RelCayleyGraph X H).dist (γ₁ 0) (γ₂ 0) + 2 * ν := by
  obtain ⟨r, hr⟩ := hrips.connected.exists_isGeodesic (γ₁ 0) (γ₂ 0)
  have hd1 : (RelCayleyGraph X H).dist (γ₁ 0) x = k₁ := by
    have h := hγ₁.dist_of_le (Nat.zero_le k₁); rwa [hk₁, Nat.sub_zero] at h
  have hd2 : (RelCayleyGraph X H).dist (γ₂ 0) x = k₂ := by
    have h := hγ₂.dist_of_le (Nat.zero_le k₂); rwa [hk₂, Nat.sub_zero] at h
  let p : (RelCayleyGraph X H).Walk (γ₁ 0) x :=
    (hγ₁.walk 0 k₁).copy (by simp) (by simpa using hk₁)
  let q : (RelCayleyGraph X H).Walk (γ₂ 0) x :=
    (hγ₂.walk 0 k₂).copy (by simp) (by simpa using hk₂)
  have hp_geo : p.IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_copy, hγ₁.walk_length]
    exact hd1.symm
  have hq_geo : q.IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_copy, hγ₂.walk_length]
    exact hd2.symm
  have hu_mem : γ₁ t ∈ p.support := by
    rw [SimpleGraph.Walk.support_copy]
    simpa using hγ₁.mem_support_walk 0 k₁ ht₁
  obtain ⟨v, hv_mem, hv_word⟩ := hslim hp_geo hq_geo.reverse hr (γ₁ t) hu_mem
  have hv_dist : (RelCayleyGraph X H).dist (γ₁ t) v ≤ ν :=
    (Group.relCayleyGraph_dist_le_signedWordDist hX_gen H (γ₁ t) v).trans hv_word
  rcases hv_mem with hv_q | hv_r
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_copy] at hv_q
    obtain ⟨s, rfl, hs_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv_q
    rw [hγ₂.walk_length] at hs_le
    rw [hγ₂.walk_getVert 0 k₂ hs_le, Nat.zero_add] at hv_dist
    have hseg1 : (RelCayleyGraph X H).dist (γ₁ t) x = k₁ - t := by
      have h := hγ₁.dist_of_le ht₁; rwa [hk₁] at h
    have hseg2 : (RelCayleyGraph X H).dist (γ₂ s) x = k₂ - s := by
      have h := hγ₂.dist_of_le hs_le; rwa [hk₂] at h
    have ht_k12 : (RelCayleyGraph X H).dist (γ₁ 0) x ≤
        (RelCayleyGraph X H).dist (γ₁ 0) (γ₂ 0) + (RelCayleyGraph X H).dist (γ₂ 0) x :=
      hrips.connected.dist_triangle
    have ht_k21 : (RelCayleyGraph X H).dist (γ₂ 0) x ≤
        (RelCayleyGraph X H).dist (γ₁ 0) (γ₂ 0) + (RelCayleyGraph X H).dist (γ₁ 0) x := by
      rw [SimpleGraph.dist_comm (u := γ₁ 0) (v := γ₂ 0)]
      exact hrips.connected.dist_triangle
    have ht_ts1 : (RelCayleyGraph X H).dist (γ₁ t) x ≤
        (RelCayleyGraph X H).dist (γ₁ t) (γ₂ s) + (RelCayleyGraph X H).dist (γ₂ s) x :=
      hrips.connected.dist_triangle
    have ht_ts2 : (RelCayleyGraph X H).dist (γ₂ s) x ≤
        (RelCayleyGraph X H).dist (γ₁ t) (γ₂ s) + (RelCayleyGraph X H).dist (γ₁ t) x := by
      rw [SimpleGraph.dist_comm (u := γ₁ t) (v := γ₂ s)]
      exact hrips.connected.dist_triangle
    have hst_dist : (RelCayleyGraph X H).dist (γ₂ s) (γ₂ t) = (s - t) + (t - s) := by
      rw [hγ₂ s t]
      rcases le_total s t with hst | hts
      · rw [Nat.dist_eq_sub_of_le hst, Nat.sub_eq_zero_of_le hst, zero_add]
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hts, Nat.sub_eq_zero_of_le hts, add_zero]
    have htri_out : (RelCayleyGraph X H).dist (γ₁ t) (γ₂ t) ≤
        (RelCayleyGraph X H).dist (γ₁ t) (γ₂ s) + (RelCayleyGraph X H).dist (γ₂ s) (γ₂ t) :=
      hrips.connected.dist_triangle
    omega
  · obtain ⟨i, rfl, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv_r
    have hv_le_d : (RelCayleyGraph X H).dist (γ₁ 0) (r.getVert i) ≤
        (RelCayleyGraph X H).dist (γ₁ 0) (γ₂ 0) := by
      have h1 : (RelCayleyGraph X H).dist (γ₁ 0) (r.getVert i) ≤ (r.take i).length := by
        simpa [SimpleGraph.Walk.take_spec] using SimpleGraph.dist_le (r.take i)
      rw [SimpleGraph.Walk.take_length, hr] at h1
      exact le_trans h1 (Nat.min_le_right _ _)
    have hd_t : (RelCayleyGraph X H).dist (γ₁ 0) (γ₁ t) = t := by
      have h := hγ₁.dist_of_le (Nat.zero_le t); rwa [Nat.sub_zero] at h
    have hd_t2 : (RelCayleyGraph X H).dist (γ₂ 0) (γ₂ t) = t := by
      have h := hγ₂.dist_of_le (Nat.zero_le t); rwa [Nat.sub_zero] at h
    have htri_t : (RelCayleyGraph X H).dist (γ₁ 0) (γ₁ t) ≤
        (RelCayleyGraph X H).dist (γ₁ 0) (r.getVert i) +
          (RelCayleyGraph X H).dist (r.getVert i) (γ₁ t) :=
      hrips.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := r.getVert i) (v := γ₁ t)] at htri_t
    have htri_1 : (RelCayleyGraph X H).dist (γ₁ t) (γ₂ t) ≤
        (RelCayleyGraph X H).dist (γ₁ t) (γ₁ 0) +
          (RelCayleyGraph X H).dist (γ₁ 0) (γ₂ t) :=
      hrips.connected.dist_triangle
    have htri_2 : (RelCayleyGraph X H).dist (γ₁ 0) (γ₂ t) ≤
        (RelCayleyGraph X H).dist (γ₁ 0) (γ₂ 0) +
          (RelCayleyGraph X H).dist (γ₂ 0) (γ₂ t) :=
      hrips.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := γ₁ t) (v := γ₁ 0)] at htri_1
    omega

/-- **Lemma 4.18 (`\label{4.18}`, geometric core)**: If $H_n(\eta) = g H_n(\theta)$ (i.e.,
`g • hSetFn ... θ n = hSetFn ... η n`), then $g \in \mathrm{Geo}_0((g_n^\eta)^{-1},
(g_n^\eta)^{-1} \cdot \eta)$ and $d_{\hat{\Gamma}}(1, g) \le 8\nu$. -/
theorem dist_le_eight_mul_of_smul_hSetFn_eq {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (n : ℕ) (η θ : RelCayleyBoundary hrips) (g : G)
    (hsmul : let _ := shiftMulAction G
      g • hSetFn hX_fin hX_gen hslim hrips n θ = hSetFn hX_fin hX_gen hslim hrips n η) :
    let _ := relBoundaryAction hrips
    let gη := gMin hX_fin hX_gen hslim hrips η n
    g ∈ geoZeroSet hrips gη⁻¹ (gη⁻¹ • η) ∧ (RelCayleyGraph X H).dist 1 g ≤ 8 * ν := by
  let _ := relBoundaryAction hrips
  let _ := shiftMulAction G
  let gη := gMin hX_fin hX_gen hslim hrips η n
  let gθ := gMin hX_fin hX_gen hslim hrips θ n
  have hmem_iff : ∀ x : G,
      gθ * (g⁻¹ * x) ∈ tSet hX_fin hX_gen hslim hrips θ n ↔
        gη * x ∈ tSet hX_fin hX_gen hslim hrips η n := fun x ↦ by
    have hx := congrFun hsmul x
    change hSetFn hX_fin hX_gen hslim hrips n θ (g⁻¹ * x) =
      hSetFn hX_fin hX_gen hslim hrips n η x at hx
    have hx' : hSetFn hX_fin hX_gen hslim hrips n θ (g⁻¹ * x) = true ↔
        hSetFn hX_fin hX_gen hslim hrips n η x = true := by rw [hx]
    simpa [hSetFn_apply_eq_true_iff, gη, gθ] using hx'
  have hg_in_Tη : gη * g ∈ tSet hX_fin hX_gen hslim hrips η n :=
    (hmem_iff g).mp (by
      rw [inv_mul_cancel, mul_one]
      exact gMin_mem_tSet hX_fin hX_gen hslim hrips θ n)
  have hgθ_inv_in_Tθ : gθ * g⁻¹ ∈ tSet hX_fin hX_gen hslim hrips θ n := by
    have h1 := (hmem_iff 1).mpr (by
      rw [mul_one]
      exact gMin_mem_tSet hX_fin hX_gen hslim hrips η n)
    rwa [mul_one] at h1
  let σ : RelCayleyBoundary hrips := gη⁻¹ • η
  let τ : RelCayleyBoundary hrips := (g * gθ⁻¹) • θ
  have hsub_σ : ∀ x : G, gη * x ∈ tSet hX_fin hX_gen hslim hrips η n →
      x ∈ geoZeroSet hrips gη⁻¹ σ := by
    intro x hx
    obtain ⟨γ, hγ, k, hγk⟩ :=
      SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle hrips 1 1 η hx.1
    let φ := Group.relCayleyLeftMulIso X H gη⁻¹
    have hmap := SimpleGraph.map_cgrSet_of_iso φ hrips hrips 1 1 1 η
    have hγ'_mem : (fun t ↦ gη⁻¹ * γ t) ∈ cgrSet hrips gη⁻¹ σ := by
      have hmem : (fun t ↦ φ (γ t)) ∈ SimpleGraph.cgrSet hrips 1 (φ 1)
          (relBoundaryHomeomorph hrips gη⁻¹ η) := by
        rw [relBoundaryHomeomorph_def, ← hmap]; exact ⟨γ, hγ, rfl⟩
      simpa [φ, Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
        cgrSet_def, σ] using hmem
    exact ⟨fun t ↦ gη⁻¹ * γ t, hγ'_mem, k, by simp [hγk]⟩
  have hsub_τ : ∀ x : G, gθ * (g⁻¹ * x) ∈ tSet hX_fin hX_gen hslim hrips θ n →
      x ∈ geoZeroSet hrips (g * gθ⁻¹) τ := by
    intro x hx
    obtain ⟨γ, hγ, k, hγk⟩ :=
      SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle hrips 1 1 θ hx.1
    let φ := Group.relCayleyLeftMulIso X H (g * gθ⁻¹)
    have hmap := SimpleGraph.map_cgrSet_of_iso φ hrips hrips 1 1 1 θ
    have hγ'_mem : (fun t ↦ (g * gθ⁻¹) * γ t) ∈ cgrSet hrips (g * gθ⁻¹) τ := by
      have hmem : (fun t ↦ φ (γ t)) ∈ SimpleGraph.cgrSet hrips 1 (φ 1)
          (relBoundaryHomeomorph hrips (g * gθ⁻¹) θ) := by
        rw [relBoundaryHomeomorph_def, ← hmap]; exact ⟨γ, hγ, rfl⟩
      simpa [φ, Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
        cgrSet_def, τ] using hmem
    refine ⟨fun t ↦ (g * gθ⁻¹) * γ t, hγ'_mem, k, ?_⟩
    dsimp only
    rw [hγk]
    group
  have hστ : σ = τ := by
    obtain ⟨γ₀, hγ₀⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips gη⁻¹ σ
    obtain ⟨lam₀, hlam₀⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips (g * gθ⁻¹) τ
    have hbdd : ∀ t : ℕ, (RelCayleyGraph X H).dist (γ₀ t) (lam₀ t) ≤
        3 * (RelCayleyGraph X H).dist gη⁻¹ (g * gθ⁻¹) + 6 * ν := by
      intro t
      let R := t + 2 * (RelCayleyGraph X H).dist 1 gη⁻¹ +
        2 * (RelCayleyGraph X H).dist 1 (g * gθ⁻¹) + 1
      let BallR : Set G := geoZeroSet hrips 1 η ∩ {y : G | (RelCayleyGraph X H).dist 1 y ≤ R}
      have hBallR_fin : BallR.Finite :=
        (finite_geoZeroSet_inter_closedBall_and_ncard_le hX_fin hX_gen hslim hrips 1 1 η R).1
      have hnot_sub : ¬ (tSet hX_fin hX_gen hslim hrips η n ⊆ BallR) := fun hsub ↦
        (tSet_infinite hX_fin hX_gen hslim hrips η n) (hBallR_fin.subset hsub)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨y, hy_T, hy_not⟩ := hnot_sub
      have hy_gt : R < (RelCayleyGraph X H).dist 1 y := by
        by_contra hle; push Not at hle
        exact hy_not ⟨SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle
          hrips 1 1 η hy_T.1, hle⟩
      let x := gη⁻¹ * y
      have hx_T : gη * x ∈ tSet hX_fin hX_gen hslim hrips η n := by
        simpa [x] using hy_T
      have hx_T0 : gθ * (g⁻¹ * x) ∈ tSet hX_fin hX_gen hslim hrips θ n :=
        (hmem_iff x).mpr hx_T
      obtain ⟨γ, hγ, k₁, hk₁⟩ := hsub_σ x hx_T
      obtain ⟨lam, hlam, k₂, hk₂⟩ := hsub_τ x hx_T0
      have hk₁_ge : t ≤ k₁ := by
        have hd1 := hγ.1.dist_of_le (Nat.zero_le k₁)
        rw [hγ.2.1, hk₁, Nat.sub_zero] at hd1
        have htri := hrips.connected.dist_triangle (u := 1) (v := gη⁻¹) (w := x)
        have hdg : (RelCayleyGraph X H).dist 1 gη⁻¹ = (RelCayleyGraph X H).dist 1 gη := by
          rw [SimpleGraph.dist_comm (u := 1) (v := gη)]
          simpa using ((Group.relCayleyLeftMulIso X H gη).dist_eq 1 gη⁻¹).symm
        have hdy : (RelCayleyGraph X H).dist gη y = (RelCayleyGraph X H).dist 1 x := by
          simpa [x] using ((Group.relCayleyLeftMulIso X H gη⁻¹).dist_eq gη y).symm
        have htri_y := hrips.connected.dist_triangle (u := 1) (v := gη) (w := y)
        dsimp only [R] at hy_gt; omega
      have hk₂_ge : t ≤ k₂ := by
        have hd2 := hlam.1.dist_of_le (Nat.zero_le k₂)
        rw [hlam.2.1, hk₂, Nat.sub_zero] at hd2
        have htri := hrips.connected.dist_triangle (u := 1) (v := g * gθ⁻¹) (w := x)
        have hdy : (RelCayleyGraph X H).dist gη y = (RelCayleyGraph X H).dist 1 x := by
          simpa [x] using ((Group.relCayleyLeftMulIso X H gη⁻¹).dist_eq gη y).symm
        have hdg : (RelCayleyGraph X H).dist 1 gη⁻¹ = (RelCayleyGraph X H).dist 1 gη := by
          rw [SimpleGraph.dist_comm (u := 1) (v := gη)]
          simpa using ((Group.relCayleyLeftMulIso X H gη).dist_eq 1 gη⁻¹).symm
        have htri_y := hrips.connected.dist_triangle (u := 1) (v := gη) (w := y)
        dsimp only [R] at hy_gt; omega
      have hc1 := SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 gη⁻¹ hγ₀ hγ t
      have hc2 := SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 (g * gθ⁻¹) hlam₀ hlam t
      have hmid := dist_ray_segment_le hX_gen hslim hrips hγ.1 hlam.1 hk₁ hk₂ hk₁_ge hk₂_ge
      rw [hγ.2.1, hlam.2.1] at hmid
      have htri_0 := hrips.connected.dist_triangle (u := γ₀ t) (v := γ t) (w := lam₀ t)
      have htri_0' := hrips.connected.dist_triangle (u := γ t) (v := lam t) (w := lam₀ t)
      rw [SimpleGraph.dist_comm (u := lam t) (v := lam₀ t)] at htri_0'
      omega
    exact hγ₀.2.2.symm.trans (((hγ₀.1.limit_eq_iff_bdd_dist hrips 1 hlam₀.1).mpr
      ⟨3 * (RelCayleyGraph X H).dist gη⁻¹ (g * gθ⁻¹) + 6 * ν, hbdd⟩).trans hlam₀.2.2)
  have h1_σ : (1 : G) ∈ geoZeroSet hrips gη⁻¹ σ :=
    hsub_σ 1 (by simpa using gMin_mem_tSet hX_fin hX_gen hslim hrips η n)
  have hg_σ : g ∈ geoZeroSet hrips gη⁻¹ σ := hsub_σ g hg_in_Tη
  have h1_τ : (1 : G) ∈ geoZeroSet hrips (g * gθ⁻¹) σ := by
    rw [hστ]; exact hsub_τ 1 (by simpa using hgθ_inv_in_Tθ)
  have hg_τ : g ∈ geoZeroSet hrips (g * gθ⁻¹) σ := by
    rw [hστ]
    refine hsub_τ g ?_
    simpa using gMin_mem_tSet hX_fin hX_gen hslim hrips θ n
  obtain ⟨lam, hlam, m₁, hm₁⟩ := hg_τ
  obtain ⟨lam', hlam', m₂, hm₂⟩ := h1_τ
  have ⟨γ, hγ, m₃, hm₃⟩ := hg_σ
  obtain ⟨γ', hγ', m₄, hm₄⟩ := h1_σ
  have hm1_le_m2 : m₁ ≤ m₂ := by
    have hd1 := hlam.1.dist_of_le (Nat.zero_le m₁)
    rw [hlam.2.1, hm₁, Nat.sub_zero] at hd1
    have hd2 := hlam'.1.dist_of_le (Nat.zero_le m₂)
    rw [hlam'.2.1, hm₂, Nat.sub_zero] at hd2
    have hdm1 : (RelCayleyGraph X H).dist (g * gθ⁻¹) g = (RelCayleyGraph X H).dist 1 gθ := by
      have h1 : (RelCayleyGraph X H).dist (g * gθ⁻¹) g =
          (RelCayleyGraph X H).dist gθ⁻¹ 1 := by
        simpa using ((Group.relCayleyLeftMulIso X H g⁻¹).dist_eq (g * gθ⁻¹) g).symm
      have h2 : (RelCayleyGraph X H).dist gθ⁻¹ 1 = (RelCayleyGraph X H).dist 1 gθ := by
        simpa using ((Group.relCayleyLeftMulIso X H gθ).dist_eq gθ⁻¹ 1).symm
      exact h1.trans h2
    have hdm2 : (RelCayleyGraph X H).dist (g * gθ⁻¹) 1 =
        (RelCayleyGraph X H).dist 1 (gθ * g⁻¹) := by
      have h1 : (RelCayleyGraph X H).dist (g * gθ⁻¹) 1 =
          (RelCayleyGraph X H).dist 1 (g * gθ⁻¹)⁻¹ := by
        simpa using ((Group.relCayleyLeftMulIso X H (g * gθ⁻¹)⁻¹).dist_eq (g * gθ⁻¹) 1).symm
      simpa [mul_inv_rev] using h1
    have hmin := relDist_le_of_relDistLE X H
      (gMin_le_of_mem_tSet hX_fin hX_gen hslim hrips θ n hgθ_inv_in_Tθ)
    change (RelCayleyGraph X H).dist 1 gθ ≤ (RelCayleyGraph X H).dist 1 (gθ * g⁻¹) at hmin
    omega
  have hm4_le_m3 : m₄ ≤ m₃ := by
    have hd3 := hγ.1.dist_of_le (Nat.zero_le m₃)
    rw [hγ.2.1, hm₃, Nat.sub_zero] at hd3
    have hd4 := hγ'.1.dist_of_le (Nat.zero_le m₄)
    rw [hγ'.2.1, hm₄, Nat.sub_zero] at hd4
    have hdm3 : (RelCayleyGraph X H).dist gη⁻¹ g = (RelCayleyGraph X H).dist 1 (gη * g) := by
      simpa using ((Group.relCayleyLeftMulIso X H gη).dist_eq gη⁻¹ g).symm
    have hdm4 : (RelCayleyGraph X H).dist gη⁻¹ 1 = (RelCayleyGraph X H).dist 1 gη := by
      simpa using ((Group.relCayleyLeftMulIso X H gη).dist_eq gη⁻¹ 1).symm
    have hmin := relDist_le_of_relDistLE X H
      (gMin_le_of_mem_tSet hX_fin hX_gen hslim hrips η n hg_in_Tη)
    change (RelCayleyGraph X H).dist 1 gη ≤ (RelCayleyGraph X H).dist 1 (gη * g) at hmin
    omega
  have hd_1_lamm2 : (RelCayleyGraph X H).dist 1 (lam m₂) ≤ 2 * ν := by
    rw [← hm₂]
    exact SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 (g * gθ⁻¹) hlam' hlam m₂
  have hd_1_gamm4 : (RelCayleyGraph X H).dist 1 (γ m₄) ≤ 2 * ν := by
    rw [← hm₄]
    exact SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 gη⁻¹ hγ' hγ m₄
  let lam_sub : ℕ → G := fun t ↦ lam (m₁ + t)
  let γ_sub : ℕ → G := fun t ↦ γ (m₃ + t)
  have hlam_sub : lam_sub ∈ cgrSet hrips g σ :=
    ⟨hlam.1.shift m₁, by simp [lam_sub, hm₁], (hlam.1.limit_shift hrips 1 m₁).trans hlam.2.2⟩
  have hγ_sub : γ_sub ∈ cgrSet hrips g σ :=
    ⟨hγ.1.shift m₃, by simp [γ_sub, hm₃], (hγ.1.limit_shift hrips 1 m₃).trans hγ.2.2⟩
  let m₅ := m₃ + (m₂ - m₁)
  have hd_lam_γ5 : (RelCayleyGraph X H).dist (lam m₂) (γ m₅) ≤ 2 * ν := by
    have h := SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 g hlam_sub hγ_sub (m₂ - m₁)
    dsimp only [lam_sub, γ_sub] at h
    rwa [Nat.add_sub_of_le hm1_le_m2] at h
  have hd_gamm4_m5 : (RelCayleyGraph X H).dist (γ m₄) (γ m₅) ≤ 6 * ν := by
    have ht1 := hrips.connected.dist_triangle (u := γ m₄) (v := 1) (w := γ m₅)
    have ht2 := hrips.connected.dist_triangle (u := 1) (v := lam m₂) (w := γ m₅)
    rw [SimpleGraph.dist_comm (u := γ m₄) (v := 1)] at ht1
    omega
  have hd_gamm4_m3 : (RelCayleyGraph X H).dist (γ m₄) (γ m₃) ≤ 6 * ν := by
    have h43 := hγ.1.dist_of_le hm4_le_m3
    have h45 := hγ.1.dist_of_le (show m₄ ≤ m₅ by dsimp only [m₅]; omega)
    dsimp only [m₅] at h45 hd_gamm4_m5
    omega
  have hd_1_g : (RelCayleyGraph X H).dist 1 g ≤ 8 * ν := by
    rw [← hm₃]
    have ht := hrips.connected.dist_triangle (u := 1) (v := γ m₄) (w := γ m₃)
    omega
  exact ⟨hg_σ, hd_1_g⟩

/-- **Lemma 4.18 (`\label{4.18}`)**: Every shift equivalence class in $\mathrm{im}\, H_n$ has
cardinality at most `shiftClassBound X ν`. -/
theorem ncard_range_hSetFn_inter_orbit_le {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (n : ℕ) :
    let _ := shiftMulAction G
    ∀ f ∈ Set.range (hSetFn hX_fin hX_gen hslim hrips n),
      (Set.range (hSetFn hX_fin hX_gen hslim hrips n) ∩ MulAction.orbit G f).Finite ∧
        (Set.range (hSetFn hX_fin hX_gen hslim hrips n) ∩ MulAction.orbit G f).ncard ≤
          shiftClassBound X ν := by
  let _ := shiftMulAction G
  let _ := relBoundaryAction hrips
  intro _ f
  rintro ⟨η, h_eq⟩
  subst h_eq
  let gη := gMin hX_fin hX_gen hslim hrips η n
  let σ := gη⁻¹ • η
  let B : Set G :=
    {y ∈ geoZeroSet hrips gη⁻¹ σ | (RelCayleyGraph X H).dist 1 y ≤ 8 * ν}
  obtain ⟨hB_fin, hB_ncard⟩ :=
    finite_geoZeroSet_inter_closedBall_and_ncard_le hX_fin hX_gen hslim hrips 1 gη⁻¹ σ (8 * ν)
  have hsub : Set.range (hSetFn hX_fin hX_gen hslim hrips n) ∩
      MulAction.orbit G (hSetFn hX_fin hX_gen hslim hrips n η) ⊆
      (fun y : G ↦ y⁻¹ • hSetFn hX_fin hX_gen hslim hrips n η) '' B := by
    rintro _ ⟨⟨θ, hθ⟩, ⟨g, hg⟩⟩
    subst hθ
    have hg_inv : g⁻¹ • hSetFn hX_fin hX_gen hslim hrips n θ =
        hSetFn hX_fin hX_gen hslim hrips n η := by
      rw [← hg, inv_smul_smul]
    obtain ⟨hy_geo, hy_d⟩ :=
      dist_le_eight_mul_of_smul_hSetFn_eq hX_fin hX_gen hslim hrips n η θ g⁻¹ hg_inv
    refine ⟨g⁻¹, ⟨hy_geo, hy_d⟩, ?_⟩
    simp [hg]
  refine ⟨(hB_fin.image _).subset hsub, ?_⟩
  exact ((Set.ncard_le_ncard hsub (hB_fin.image _)).trans (Set.ncard_image_le hB_fin)).trans
    hB_ncard

/-- **Lemma 4.19 (`\label{4.19}`, Borel graph of $g_n^\eta$)**: For each $n \in \mathbb{N}$,
the graph $\{(\eta, g) \in \partial \hat{\Gamma} \times G : g = g_n^\eta\}$ is Borel. -/
theorem measurableSet_gMinGraph {X : Set G} (hX_fin : X.Finite)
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
      p.2 = gMin hX_fin hX_gen hslim hrips p.1 n} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  let TRel : Set (RelCayleyBoundary hrips × G) :=
    {q | q.2 ∈ tSet hX_fin hX_gen hslim hrips q.1 n}
  have hTRel_meas : MeasurableSet TRel := measurableSet_tSetRel hX_fin hX_gen hslim hrips n
  have heq' : {p : RelCayleyBoundary hrips × G | p.2 = gMin hX_fin hX_gen hslim hrips p.1 n} =
      TRel ∩ ⋂ (g : G) (g' : G)
        (_ : @LT.lt G (relDistLinearOrder X H).toLT g' g),
        ({p : RelCayleyBoundary hrips × G | p.2 = g}ᶜ ∪
          ((fun p : RelCayleyBoundary hrips × G ↦ (p.1, g')) ⁻¹' TRel)ᶜ) := by
    ext ⟨η, g⟩
    simp only [TRel, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
      mem_preimage]
    constructor
    · rintro rfl
      refine ⟨gMin_mem_tSet hX_fin hX_gen hslim hrips η n, fun g₀ g' hlt ↦ ?_⟩
      by_cases hg₀ : gMin hX_fin hX_gen hslim hrips η n = g₀
      · subst hg₀
        right
        intro hg'
        exact @not_lt_of_ge G (relDistLinearOrder X H).toPreorder _ _
          (gMin_le_of_mem_tSet hX_fin hX_gen hslim hrips η n hg') hlt
      · exact Or.inl hg₀
    · rintro ⟨hg_T, hmin⟩
      refine @le_antisymm G (relDistLinearOrder X H).toPartialOrder _ _ ?_ ?_
      · by_contra hnot
        have hlt : @LT.lt G (relDistLinearOrder X H).toLT
            (gMin hX_fin hX_gen hslim hrips η n) g :=
          @lt_of_not_ge G (relDistLinearOrder X H) _ _ hnot
        rcases hmin g (gMin hX_fin hX_gen hslim hrips η n) hlt with hne | hnotT
        · exact hne rfl
        · exact hnotT (gMin_mem_tSet hX_fin hX_gen hslim hrips η n)
      · exact gMin_le_of_mem_tSet hX_fin hX_gen hslim hrips η n hg_T
  rw [heq']
  refine hTRel_meas.inter (MeasurableSet.iInter fun g ↦ MeasurableSet.iInter fun g' ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.union ?_ ?_)
  · exact ((DiscreteMeasurableSpace.forall_measurableSet {g}).preimage measurable_snd).compl
  · exact ((measurable_fst.prodMk measurable_const) hTRel_meas).compl

/-- **Lemma 4.19 (`\label{4.19}`)**: For each $n \in \mathbb{N}$, $H_n : \partial \hat{\Gamma} \to
2^G$ is Borel measurable and $\mathrm{im}\, H_n$ is analytic. -/
theorem measurable_hSetFn {X : Set G} (hX_fin : X.Finite)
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
    Measurable (hSetFn hX_fin hX_gen hslim hrips n) := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  let GMinRel : Set (RelCayleyBoundary hrips × G) :=
    {q | q.2 = gMin hX_fin hX_gen hslim hrips q.1 n}
  let TRel : Set (RelCayleyBoundary hrips × G) :=
    {q | q.2 ∈ tSet hX_fin hX_gen hslim hrips q.1 n}
  have hGMin_meas : MeasurableSet GMinRel := measurableSet_gMinGraph hX_fin hX_gen hslim hrips n
  have hTRel_meas : MeasurableSet TRel := measurableSet_tSetRel hX_fin hX_gen hslim hrips n
  refine Measurable.of_eval fun x ↦ ?_
  have heq : {η : RelCayleyBoundary hrips | hSetFn hX_fin hX_gen hslim hrips n η x = true} =
      ⋃ (g : G),
        ((fun η : RelCayleyBoundary hrips ↦ (η, g)) ⁻¹' GMinRel) ∩
        ((fun η : RelCayleyBoundary hrips ↦ (η, g * x)) ⁻¹' TRel) := by
    ext η
    simp only [hSetFn_apply_eq_true_iff, GMinRel, TRel, mem_ofPred_eq, mem_iUnion,
      mem_inter_iff, mem_preimage]
    exact ⟨fun hx ↦ ⟨gMin hX_fin hX_gen hslim hrips η n, rfl, hx⟩,
      fun ⟨g, hg, hx⟩ ↦ hg ▸ hx⟩
  have htrue : MeasurableSet {η : RelCayleyBoundary hrips |
      hSetFn hX_fin hX_gen hslim hrips n η x = true} := by
    rw [heq]
    exact MeasurableSet.iUnion fun g ↦
      ((measurable_id.prodMk measurable_const) hGMin_meas).inter
        ((measurable_id.prodMk measurable_const) hTRel_meas)
  exact measurable_to_bool htrue

/-- **Lemma 4.20 (`\label{4.20}`, Marquis–Sabok finite Borel extension $F'_n$)**: For each
$n \in \mathbb{N}$, there exists a finite Borel equivalence relation $F'_n$ on $2^G$ extending the
shift equivalence relation on $\mathrm{im}\, H_n$. -/
noncomputable def finiteBorelShiftExt {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (n : ℕ) :
    Setoid (G → Bool) :=
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := hrips.polishSpace_gromovBoundary 1
  have _ : SecondCountableTopology Bool := inferInstance
  have _ : PolishSpace (G → Bool) := inferInstance
  let _ := shiftMulAction G
  have _ : ContinuousConstSMul G (G → Bool) :=
    ⟨fun g ↦ Pi.continuous_precomp' (fun x ↦ g⁻¹ * x)⟩
  have hHn_ana : AnalyticSet (Set.range (hSetFn hX_fin hX_gen hslim hrips n)) := by
    rw [← Set.image_univ]
    exact MeasurableSet.univ.analyticSet_image
      (measurable_hSetFn hX_fin hX_gen hslim hrips n)
  (Descriptive.exists_isFiniteBorel_of_analyticSet_orbit_ncard_le hHn_ana
    (ncard_range_hSetFn_inter_orbit_le hX_fin hX_gen hslim hrips n)).choose_spec.choose

theorem finiteBorelShiftExt_spec {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (n : ℕ) :
    let _ := shiftMulAction G
    (finiteBorelShiftExt hX_fin hX_gen hslim hrips n).IsFiniteBorel ∧
    (∀ η θ : RelCayleyBoundary hrips,
      MulAction.orbitRel G (G → Bool)
        (hSetFn hX_fin hX_gen hslim hrips n η) (hSetFn hX_fin hX_gen hslim hrips n θ) →
      finiteBorelShiftExt hX_fin hX_gen hslim hrips n
        (hSetFn hX_fin hX_gen hslim hrips n η) (hSetFn hX_fin hX_gen hslim hrips n θ)) := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := hrips.polishSpace_gromovBoundary 1
  have _ : SecondCountableTopology Bool := inferInstance
  have _ : PolishSpace (G → Bool) := inferInstance
  let _ := shiftMulAction G
  have _ : ContinuousConstSMul G (G → Bool) :=
    ⟨fun g ↦ Pi.continuous_precomp' (fun x ↦ g⁻¹ * x)⟩
  have hHn_ana : AnalyticSet (Set.range (hSetFn hX_fin hX_gen hslim hrips n)) := by
    rw [← Set.image_univ]
    exact MeasurableSet.univ.analyticSet_image
      (measurable_hSetFn hX_fin hX_gen hslim hrips n)
  have hspec := (Descriptive.exists_isFiniteBorel_of_analyticSet_orbit_ncard_le hHn_ana
    (ncard_range_hSetFn_inter_orbit_le hX_fin hX_gen hslim hrips n)).choose_spec.choose_spec
  exact ⟨hspec.2.2.2.1, fun η θ horb ↦ hspec.2.2.2.2.2 _ ⟨η, rfl⟩ _ ⟨θ, rfl⟩ horb⟩

/-- Borel smoothness reductions $f_n : (2^G, F'_n) \to (2^{\mathbb{N}}, =)$ (since every finite
Borel equivalence relation is smooth, `Setoid.IsFiniteBorel.isSmooth`). -/
noncomputable def shiftExtReductionFn {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (n : ℕ) :
    (G → Bool) → (ℕ → Bool) :=
  (Setoid.borelReducible_iff.mp
    (Setoid.isSmooth_def.mp
      (finiteBorelShiftExt_spec hX_fin hX_gen hslim hrips n).1.isSmooth)).choose

theorem shiftExtReductionFn_spec {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (n : ℕ) :
    Measurable (shiftExtReductionFn hX_fin hX_gen hslim hrips n) ∧
    ∀ u v : G → Bool,
      finiteBorelShiftExt hX_fin hX_gen hslim hrips n u v ↔
        shiftExtReductionFn hX_fin hX_gen hslim hrips n u =
          shiftExtReductionFn hX_fin hX_gen hslim hrips n v :=
  (Setoid.borelReducible_iff.mp
    (Setoid.isSmooth_def.mp
      (finiteBorelShiftExt_spec hX_fin hX_gen hslim hrips n).1.isSmooth)).choose_spec

/-- The coding map $f : \partial \hat{\Gamma} \to (2^{\mathbb{N}})^{\mathbb{N}}$,
$f(\eta) = (f_n(H_n(\eta)))_{n \in \mathbb{N}}$. -/
noncomputable def eOneCodingFn {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    (η : RelCayleyBoundary hrips) (n : ℕ) : ℕ → Bool :=
  shiftExtReductionFn hX_fin hX_gen hslim hrips n (hSetFn hX_fin hX_gen hslim hrips n η)

/-- The pullback equivalence relation $E' = f^{-1}(E_1)$ on $\partial \hat{\Gamma}$. -/
noncomputable def ePrimeSetoid {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    Setoid (RelCayleyBoundary hrips) :=
  (Descriptive.eventualEqSetoid (ℕ → Bool)).comap
    (eOneCodingFn hX_fin hX_gen hslim hrips)

/-- **Lemma 4.20 (`\label{4.20}`)**: $E' = f^{-1}(E_1)$ is a hyperfinite countable Borel
equivalence relation on $\partial \hat{\Gamma}$. -/
theorem isHyperfiniteBorel_ePrimeSetoid {X : Set G} (hX_fin : X.Finite)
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
    (ePrimeSetoid hX_fin hX_gen hslim hrips).IsHyperfiniteBorel := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := hrips.polishSpace_gromovBoundary 1
  have hf_meas : Measurable (eOneCodingFn hX_fin hX_gen hslim hrips) :=
    Measurable.of_eval fun n ↦
      (shiftExtReductionFn_spec hX_fin hX_gen hslim hrips n).1.comp
        (measurable_hSetFn hX_fin hX_gen hslim hrips n)
  have hHyp : (ePrimeSetoid hX_fin hX_gen hslim hrips).IsHypersmooth :=
    Setoid.borelReducible_iff.mpr
      ⟨eOneCodingFn hX_fin hX_gen hslim hrips, hf_meas, fun _ _ ↦ Iff.rfl⟩
  have hCnt : (ePrimeSetoid hX_fin hX_gen hslim hrips).IsCountableBorel := by
    refine (Setoid.isCountableBorel_iff _).mpr ⟨hHyp.isBorel.measurableSet_setOf, fun θ ↦ ?_⟩
    let E'_n : ℕ → Set (RelCayleyBoundary hrips) := fun n ↦
      {η | ∀ m ≥ n, eOneCodingFn hX_fin hX_gen hslim hrips η m =
        eOneCodingFn hX_fin hX_gen hslim hrips θ m}
    have hsub : {η | ePrimeSetoid hX_fin hX_gen hslim hrips θ η} ⊆ ⋃ n : ℕ, E'_n n := by
      intro η hη
      obtain ⟨N, hN⟩ := Descriptive.eventualEqSetoid_iff_exists.mp hη
      exact Set.mem_iUnion.mpr ⟨N, fun m hm ↦ (hN m hm).symm⟩
    refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
    let C_n : Set (G → Bool) := {w : G → Bool |
      finiteBorelShiftExt hX_fin hX_gen hslim hrips n
        (hSetFn hX_fin hX_gen hslim hrips n θ) w}
    have hFn_fin : C_n.Finite :=
      (finiteBorelShiftExt_spec hX_fin hX_gen hslim hrips n).1.finite_equivClass _
    have hfiber_cnt : ∀ w : G → Bool,
        {η : RelCayleyBoundary hrips | hSetFn hX_fin hX_gen hslim hrips n η = w}.Countable := by
      intro w
      rcases ({η : RelCayleyBoundary hrips |
          hSetFn hX_fin hX_gen hslim hrips n η = w}).eq_empty_or_nonempty with
        hemp | ⟨η₀, hη₀⟩
      · simp [hemp]
      · let _ := relBoundaryAction hrips
        have _ : MeasurableConstSMul G (RelCayleyBoundary hrips) :=
          ⟨fun g ↦ (relBoundaryHomeomorph hrips g).continuous.measurable⟩
        have hE_cnt : (relBoundaryOrbitRel hrips).IsCountableBorel :=
          (inferInstance : (MulAction.orbitRel G (RelCayleyBoundary hrips)).IsCountableBorel)
        refine (hE_cnt.countable_equivClass η₀).mono fun η (hη : hSetFn _ _ _ _ n η = w) ↦ ?_
        have hHn_eq : hSetFn hX_fin hX_gen hslim hrips n η =
            hSetFn hX_fin hX_gen hslim hrips n η₀ := hη.trans hη₀.symm
        let g₀ := gMin hX_fin hX_gen hslim hrips η₀ n
        let g₁ := gMin hX_fin hX_gen hslim hrips η n
        have h_orbit : relBoundaryOrbitRel hrips η₀ η := by
          refine MulAction.orbitRel_apply.mpr ⟨g₀ * g₁⁻¹, ?_⟩
          obtain ⟨ρ₀, hρ₀⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips g₀⁻¹ (g₀⁻¹ • η₀)
          obtain ⟨ρ₁, hρ₁⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips g₁⁻¹ (g₁⁻¹ • η)
          have hbdd : ∀ t : ℕ, (RelCayleyGraph X H).dist (ρ₀ t) (ρ₁ t) ≤
              3 * (RelCayleyGraph X H).dist g₀⁻¹ g₁⁻¹ + 6 * ν := by
            intro t
            let R := t + 2 * (RelCayleyGraph X H).dist 1 g₀⁻¹ +
              2 * (RelCayleyGraph X H).dist 1 g₁⁻¹ + 1
            let BallR : Set G :=
              geoZeroSet hrips 1 η ∩ {y : G | (RelCayleyGraph X H).dist 1 y ≤ R}
            have hBallR_fin : BallR.Finite :=
              (finite_geoZeroSet_inter_closedBall_and_ncard_le
                hX_fin hX_gen hslim hrips 1 1 η R).1
            have hnot_sub : ¬ (tSet hX_fin hX_gen hslim hrips η n ⊆ BallR) := fun hsub ↦
              (tSet_infinite hX_fin hX_gen hslim hrips η n) (hBallR_fin.subset hsub)
            rw [Set.not_subset] at hnot_sub
            obtain ⟨y, hy_T, hy_not⟩ := hnot_sub
            have hy_gt : R < (RelCayleyGraph X H).dist 1 y := by
              by_contra hle; push Not at hle
              exact hy_not ⟨SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle
                hrips 1 1 η hy_T.1, hle⟩
            let x := g₁⁻¹ * y
            have hx_T : g₁ * x ∈ tSet hX_fin hX_gen hslim hrips η n := by
              simpa [x] using hy_T
            have hx_T0 : g₀ * x ∈ tSet hX_fin hX_gen hslim hrips η₀ n :=
              (hSetFn_apply_eq_true_iff hX_fin hX_gen hslim hrips n η₀ x).mp
                (hHn_eq ▸ (hSetFn_apply_eq_true_iff hX_fin hX_gen hslim hrips n η x).mpr hx_T)
            obtain ⟨r₀, hr₀, j₀, hj₀⟩ :=
              SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle hrips 1 1 η₀
                hx_T0.1
            obtain ⟨r₁, hr₁, j₁, hj₁⟩ :=
              SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle hrips 1 1 η
                hx_T.1
            let φ₀ := Group.relCayleyLeftMulIso X H g₀⁻¹
            have hr₀' : (fun s ↦ g₀⁻¹ * r₀ s) ∈ cgrSet hrips g₀⁻¹ (g₀⁻¹ • η₀) := by
              have hmem : (fun s ↦ φ₀ (r₀ s)) ∈ SimpleGraph.cgrSet hrips 1 (φ₀ 1)
                  (relBoundaryHomeomorph hrips g₀⁻¹ η₀) := by
                rw [relBoundaryHomeomorph_def,
                  ← SimpleGraph.map_cgrSet_of_iso φ₀ hrips hrips 1 1 1 η₀]
                exact ⟨r₀, hr₀, rfl⟩
              simpa [φ₀, Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
                cgrSet_def] using hmem
            let φ₁ := Group.relCayleyLeftMulIso X H g₁⁻¹
            have hr₁' : (fun s ↦ g₁⁻¹ * r₁ s) ∈ cgrSet hrips g₁⁻¹ (g₁⁻¹ • η) := by
              have hmem : (fun s ↦ φ₁ (r₁ s)) ∈ SimpleGraph.cgrSet hrips 1 (φ₁ 1)
                  (relBoundaryHomeomorph hrips g₁⁻¹ η) := by
                rw [relBoundaryHomeomorph_def,
                  ← SimpleGraph.map_cgrSet_of_iso φ₁ hrips hrips 1 1 1 η]
                exact ⟨r₁, hr₁, rfl⟩
              simpa [φ₁, Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
                cgrSet_def] using hmem
            have hj₀_ge : t ≤ j₀ := by
              have hd := hr₀'.1.dist_of_le (Nat.zero_le j₀)
              rw [hr₀.2.1, mul_one, hj₀, inv_mul_cancel_left, Nat.sub_zero] at hd
              have htri := hrips.connected.dist_triangle (u := 1) (v := g₀⁻¹) (w := x)
              have hdy : (RelCayleyGraph X H).dist g₁ y = (RelCayleyGraph X H).dist 1 x := by
                simpa [x] using ((Group.relCayleyLeftMulIso X H g₁⁻¹).dist_eq g₁ y).symm
              have hdg : (RelCayleyGraph X H).dist 1 g₁⁻¹ = (RelCayleyGraph X H).dist 1 g₁ := by
                rw [SimpleGraph.dist_comm (u := 1) (v := g₁)]
                simpa using ((Group.relCayleyLeftMulIso X H g₁).dist_eq 1 g₁⁻¹).symm
              have htri_y := hrips.connected.dist_triangle (u := 1) (v := g₁) (w := y)
              dsimp only [R] at hy_gt; omega
            have hj₁_ge : t ≤ j₁ := by
              have hd := hr₁'.1.dist_of_le (Nat.zero_le j₁)
              rw [hr₁.2.1, mul_one, hj₁, inv_mul_cancel_left, Nat.sub_zero] at hd
              have htri := hrips.connected.dist_triangle (u := 1) (v := g₁⁻¹) (w := x)
              have hdy : (RelCayleyGraph X H).dist g₁ y = (RelCayleyGraph X H).dist 1 x := by
                simpa [x] using ((Group.relCayleyLeftMulIso X H g₁⁻¹).dist_eq g₁ y).symm
              have hdg : (RelCayleyGraph X H).dist 1 g₁⁻¹ = (RelCayleyGraph X H).dist 1 g₁ := by
                rw [SimpleGraph.dist_comm (u := 1) (v := g₁)]
                simpa using ((Group.relCayleyLeftMulIso X H g₁).dist_eq 1 g₁⁻¹).symm
              have htri_y := hrips.connected.dist_triangle (u := 1) (v := g₁) (w := y)
              dsimp only [R] at hy_gt; omega
            have hc0 := SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 g₀⁻¹ hρ₀ hr₀' t
            have hc1 := SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 g₁⁻¹ hρ₁ hr₁' t
            have hmid := dist_ray_segment_le hX_gen hslim hrips hr₀'.1 hr₁'.1 (x := x)
              (by simp [hj₀]) (by simp [hj₁]) hj₀_ge hj₁_ge
            rw [hr₀.2.1, hr₁.2.1, mul_one, mul_one] at hmid
            have ht_ρ0 := hrips.connected.dist_triangle
              (u := ρ₀ t) (v := g₀⁻¹ * r₀ t) (w := ρ₁ t)
            have ht_ρ1 := hrips.connected.dist_triangle
              (u := g₀⁻¹ * r₀ t) (v := g₁⁻¹ * r₁ t) (w := ρ₁ t)
            rw [SimpleGraph.dist_comm (u := g₁⁻¹ * r₁ t) (v := ρ₁ t)] at ht_ρ1
            omega
          have hinv_eq : g₀⁻¹ • η₀ = g₁⁻¹ • η :=
            hρ₀.2.2.symm.trans (((hρ₀.1.limit_eq_iff_bdd_dist hrips 1 hρ₁.1).mpr
              ⟨3 * (RelCayleyGraph X H).dist g₀⁻¹ g₁⁻¹ + 6 * ν, hbdd⟩).trans hρ₁.2.2)
          change (g₀ * g₁⁻¹) • η = η₀
          rw [mul_smul, ← hinv_eq, smul_inv_smul]
        exact h_orbit
    have hunion_cnt : (⋃ w ∈ C_n,
        {η : RelCayleyBoundary hrips | hSetFn hX_fin hX_gen hslim hrips n η = w}).Countable :=
      hFn_fin.countable.biUnion fun w _ ↦ hfiber_cnt w
    refine hunion_cnt.mono fun η hη ↦ ?_
    have heq_n : shiftExtReductionFn hX_fin hX_gen hslim hrips n
        (hSetFn hX_fin hX_gen hslim hrips n θ) =
        shiftExtReductionFn hX_fin hX_gen hslim hrips n
          (hSetFn hX_fin hX_gen hslim hrips n η) := (hη n le_rfl).symm
    have hw_rel : finiteBorelShiftExt hX_fin hX_gen hslim hrips n
        (hSetFn hX_fin hX_gen hslim hrips n θ)
        (hSetFn hX_fin hX_gen hslim hrips n η) :=
      ((shiftExtReductionFn_spec hX_fin hX_gen hslim hrips n).2 _ _).mpr heq_n
    exact Set.mem_iUnion₂.mpr ⟨hSetFn hX_fin hX_gen hslim hrips n η, hw_rel, rfl⟩
  exact hCnt.isHyperfiniteBorel_of_isHypersmooth hHyp

/-- **Lemma 4.21 (`\label{4.21}`)**: $f$ is a homomorphism from $E|_Y$ to $E_1$. -/
theorem homomorphism_relBoundaryOrbitRel_div_to_eOne {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    {η θ : RelCayleyBoundary hrips}
    (hη : η ∈ divRelBoundarySet hX_fin hX_gen hslim hrips)
    (horb : relBoundaryOrbitRel hrips η θ) :
    Descriptive.eventualEqSetoid (ℕ → Bool)
      (eOneCodingFn hX_fin hX_gen hslim hrips η)
      (eOneCodingFn hX_fin hX_gen hslim hrips θ) := by
  let _ := relBoundaryAction hrips
  have horb' : θ ∈ MulAction.orbit G η :=
    MulAction.orbitRel_apply.mp ((relBoundaryOrbitRel hrips).symm horb)
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp horb'
  have hη_not_Z : η ∉ nonDivRelBoundarySet hX_fin hX_gen hslim hrips := fun hZ ↦
    hη ((relBoundaryOrbitRel hrips).subset_saturation _ hZ)
  have hθ_not_Z : g • η ∉ nonDivRelBoundarySet hX_fin hX_gen hslim hrips := fun hZ ↦
    hη ⟨g • η, hZ, MulAction.orbitRel_apply.mpr ⟨g, rfl⟩⟩
  have hkη_tend : Tendsto (kDist hX_fin hX_gen hslim hrips η) atTop atTop := by
    by_contra hnot; exact hη_not_Z hnot
  have hkθ_tend : Tendsto (kDist hX_fin hX_gen hslim hrips (g • η)) atTop atTop := by
    by_contra hnot; exact hθ_not_Z hnot
  let φ := Group.relCayleyLeftMulIso X H g
  have himg : (fun y ↦ g * y) '' geoOneSet hrips 1 η = geoOneSet hrips g (g • η) := by
    have h := SimpleGraph.iso_image_modifiedGeodesicRayBundle hrips 1 1 φ η
    have h1 : (fun y ↦ g * y) '' geoOneSet hrips 1 η = φ '' geoOneSet hrips 1 η := rfl
    rw [h1, geoOneSet_def, geoOneSet_def]
    simpa [φ, relBoundaryAction_smul, relBoundaryHomeomorph_def] using h
  have hsymm : (symmDiff (geoOneSet hrips g (g • η)) (geoOneSet hrips 1 (g • η))).Finite :=
    finite_symmDiff_geoOneSet hX_fin hX_gen hslim hrips g 1 (g • η)
  let F_bad : Set G :=
    ((fun y ↦ g⁻¹ * y) '' symmDiff (geoOneSet hrips g (g • η)) (geoOneSet hrips 1 (g • η))) ∪
    symmDiff (geoOneSet hrips g (g • η)) (geoOneSet hrips 1 (g • η))
  have hF_bad_fin : F_bad.Finite := (hsymm.image _).union hsymm
  obtain ⟨M, hM⟩ := (hF_bad_fin.image fun z ↦ (RelCayleyGraph X H).dist 1 z).bddAbove
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hkη_tend (M + 1)
  obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp hkθ_tend (M + 1)
  let N := max N₁ N₂
  refine Descriptive.eventualEqSetoid_iff_exists.mpr ⟨N, fun n hn ↦ ?_⟩
  have hT_eq : (fun y ↦ g * y) '' tSet hX_fin hX_gen hslim hrips η n =
      tSet hX_fin hX_gen hslim hrips (g • η) n := by
    have hcgr_iff : ∀ y : G,
        (∃ γ ∈ cgrSet hrips y η,
          truncSeq (codedRayLabel γ) n = minInfMatrix hX_fin hX_gen hslim hrips η n) ↔
        (∃ γ' ∈ cgrSet hrips (g * y) (g • η),
          truncSeq (codedRayLabel γ') n = minInfMatrix hX_fin hX_gen hslim hrips (g • η) n) := by
      intro y
      have hmap := SimpleGraph.map_cgrSet_of_iso φ hrips hrips 1 1 y η
      rw [minInfMatrix_smul]
      constructor
      · rintro ⟨γ, hγ, hlab⟩
        refine ⟨fun t ↦ g * γ t, ?_, ?_⟩
        · have hmem : (fun t ↦ φ (γ t)) ∈
              SimpleGraph.cgrSet hrips 1 (φ y) (relBoundaryHomeomorph hrips g η) := by
            rw [relBoundaryHomeomorph_def, ← hmap]; exact ⟨γ, hγ, rfl⟩
          simpa [φ, Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
            cgrSet_def] using hmem
        · rw [codedRayLabel_leftMul]; exact hlab
      · rintro ⟨γ', hγ', hlab⟩
        have hmem : γ' ∈
            SimpleGraph.cgrSet hrips 1 (φ y) (relBoundaryHomeomorph hrips g η) := by
          simpa [φ, Group.relCayleyLeftMulIso_apply, relBoundaryAction_smul,
            cgrSet_def] using hγ'
        rw [relBoundaryHomeomorph_def, ← hmap] at hmem
        obtain ⟨γ, hγ, hγ_eq⟩ := hmem
        refine ⟨γ, hγ, ?_⟩
        have hγ_fun : (fun t ↦ g * γ t) = γ' := by funext t; exact congrFun hγ_eq t
        rw [← codedRayLabel_leftMul g γ, hγ_fun]
        exact hlab
    ext z
    simp only [mem_image, mem_tSet_iff]
    constructor
    · rintro ⟨y, ⟨hy_geo, hy_cgr⟩, rfl⟩
      have hgy_geog : g * y ∈ geoOneSet hrips g (g • η) := by
        rw [← himg]; exact ⟨y, hy_geo, rfl⟩
      have hy_gt : M < (RelCayleyGraph X H).dist 1 y := by
        have h1 : M + 1 ≤ kDist hX_fin hX_gen hslim hrips η n :=
          hN₁ n (le_trans (le_max_left N₁ N₂) hn)
        have h2 : kDist hX_fin hX_gen hslim hrips η n ≤ (RelCayleyGraph X H).dist 1 y :=
          relDist_le_of_relDistLE X H
            (gMin_le_of_mem_tSet hX_fin hX_gen hslim hrips η n ⟨hy_geo, hy_cgr⟩)
        omega
      have hy_not_bad : y ∉ F_bad := fun hbad ↦ by
        have hle : (RelCayleyGraph X H).dist 1 y ≤ M := hM ⟨y, hbad, rfl⟩
        omega
      have hgy_geo1 : g * y ∈ geoOneSet hrips 1 (g • η) := by
        by_contra hnot1
        apply hy_not_bad
        exact Or.inl ⟨g * y, Set.mem_symmDiff.mpr (Or.inl ⟨hgy_geog, hnot1⟩),
          inv_mul_cancel_left g y⟩
      exact ⟨hgy_geo1, (hcgr_iff y).mp hy_cgr⟩
    · rintro ⟨hz_geo1, hz_cgr⟩
      have hz_gt : M < (RelCayleyGraph X H).dist 1 z := by
        have h1 : M + 1 ≤ kDist hX_fin hX_gen hslim hrips (g • η) n :=
          hN₂ n (le_trans (le_max_right N₁ N₂) hn)
        have h2 : kDist hX_fin hX_gen hslim hrips (g • η) n ≤ (RelCayleyGraph X H).dist 1 z :=
          relDist_le_of_relDistLE X H
            (gMin_le_of_mem_tSet hX_fin hX_gen hslim hrips (g • η) n ⟨hz_geo1, hz_cgr⟩)
        omega
      have hz_not_bad : z ∉ F_bad := fun hbad ↦ by
        have hle : (RelCayleyGraph X H).dist 1 z ≤ M := hM ⟨z, hbad, rfl⟩
        omega
      have hz_geog : z ∈ geoOneSet hrips g (g • η) := by
        by_contra hnotg
        apply hz_not_bad
        exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hz_geo1, hnotg⟩))
      rw [← himg] at hz_geog
      obtain ⟨y, hy_geo, rfl⟩ := hz_geog
      exact ⟨y, ⟨hy_geo, (hcgr_iff y).mpr hz_cgr⟩, rfl⟩
  let _ := shiftMulAction G
  let gη := gMin hX_fin hX_gen hslim hrips η n
  let gθ := gMin hX_fin hX_gen hslim hrips (g • η) n
  have hshift : (gθ⁻¹ * g * gη) • hSetFn hX_fin hX_gen hslim hrips n η =
      hSetFn hX_fin hX_gen hslim hrips n (g • η) := by
    ext x
    have hx : hSetFn hX_fin hX_gen hslim hrips n η ((gθ⁻¹ * g * gη)⁻¹ * x) = true ↔
        hSetFn hX_fin hX_gen hslim hrips n (g • η) x = true := by
      simp only [hSetFn_apply_eq_true_iff, gη, gθ, mul_inv_rev, inv_inv]
      rw [← hT_eq]
      constructor
      · intro hx
        refine ⟨gη * (gη⁻¹ * (g⁻¹ * (gθ * x))), ?_, by dsimp only [gη, gθ]; group⟩
        convert hx using 2
        dsimp only [gη, gθ]
        group
      · rintro ⟨y, hy, heq⟩
        convert hy using 1
        dsimp only at heq
        apply mul_left_cancel (a := g)
        rw [heq]; group
    exact Bool.eq_iff_iff.mpr hx
  have horb_H : MulAction.orbitRel G (G → Bool)
      (hSetFn hX_fin hX_gen hslim hrips n η)
      (hSetFn hX_fin hX_gen hslim hrips n (g • η)) := by
    refine MulAction.orbitRel_apply.mpr ⟨(gθ⁻¹ * g * gη)⁻¹, ?_⟩
    change (gθ⁻¹ * g * gη)⁻¹ • hSetFn hX_fin hX_gen hslim hrips n (g • η) =
      hSetFn hX_fin hX_gen hslim hrips n η
    rw [← hshift, inv_smul_smul]
  have hF'_rel := (finiteBorelShiftExt_spec hX_fin hX_gen hslim hrips n).2 η (g • η) horb_H
  exact ((shiftExtReductionFn_spec hX_fin hX_gen hslim hrips n).2 _ _).mp hF'_rel

end DivergentHyperfiniteness

end Papers.arxiv_2212_00236
