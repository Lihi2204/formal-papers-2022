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

public import Papers.arxiv_2212_00236.LabelCoding
public import PaperLib.MeasureTheory.Constructions.CoanalyticSet
public import PaperLib.SetTheory.Descriptive.LusinNovikov

/-!
# Sequential Compactness of Ray Bundles and Suslin Borel Claims (`arXiv:2212.00236` §4)

Formalizes Proposition 4.1 and Borel definability Claims 4.2–4.5 of Chris Karpinski,
*"Hyperfiniteness of boundary actions of relatively hyperbolic groups"* (`arXiv:2212.00236`):

- **Proposition 4.1 (`\label{4.1}`)**: Sequential compactness of ray bundles along convergent
  boundary sequences $\eta_n \to \eta$ (`exists_seq_cgrSet_subseq_tendsto`).
- **Claim 4.2 (`\label{4.2}`)**: Closedness of combinatorial geodesic rays and compactness of
  $\mathrm{CGR}(g, \eta)$ (`isClosed_cgrRaySet`, `isCompact_cgrSet`).
- **Claim 4.3 (`\label{4.3}`)**: Closedness of $R = \{(\eta, g, \gamma) \mid \gamma \in
  \mathrm{CGR}(g, \eta)\}$ (`isClosed_cgrRelSet`).
- **Claim 4.4 (`\label{4.4}`)**: Borel measurability of finite ray prefixes
  $F = \{(\eta, g, u) \mid \exists \gamma \in \mathrm{CGR}(g, \eta), \gamma|_{|u|} = u\}$ via
  Suslin's theorem (`measurableSet_finitePrefixCgrSet`).
- **Claim 4.5 (`\label{4.5}`)**: Borel measurability of the horofunction limit relation
  $M = \{(\eta, \xi) \mid \xi \in \Xi(\eta)\}$ via Suslin's theorem
  (`measurableSet_horoLimitRelSet`).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology

namespace Papers.arxiv_2212_00236

/-! ### 1. Sequential Compactness Along Convergent Boundary Sequences (Prop 4.1 & Claims 4.2–4.3) -/

section SequentialCompactnessAndClosedRelations

variable {G : Type*} [Group G] {κ : Type*}

private lemma exists_close_on_cgr_of_close_endpoint {X : Set G}
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (g : G)
    (η : RelCayleyBoundary hrips) {ρ : ℕ → G} (hρ : ρ ∈ cgrSet hrips g η)
    {m : ℕ} (v : Fin (m + 1) → G)
    (hv_geod : ∀ i j : Fin (m + 1), (RelCayleyGraph X H).dist (v i) (v j) = Nat.dist i.1 j.1)
    (hv0 : v ⟨0, Nat.succ_pos m⟩ = g)
    (hvend : (RelCayleyGraph X H).dist (v ⟨m, Nat.lt_succ_self m⟩) (ρ m) ≤ 4 * ν)
    {t : ℕ} (htm : t + 5 * ν + 1 ≤ m) :
    ∃ j : ℕ, j ≤ t + 5 * ν ∧ t ≤ j + 5 * ν ∧
      Group.signedWordDist X (v ⟨t, by omega⟩) (ρ j) ≤ ν := by
  let vt : G := v ⟨t, by omega⟩
  let vm : G := v ⟨m, Nat.lt_succ_self m⟩
  let q := hrips.connected.geodesicWalk vm (ρ m)
  have hq : q.IsGeodesic := hrips.connected.isGeodesic_geodesicWalk _ _
  have hq_len : q.length ≤ 4 * ν := by rw [hq]; exact hvend
  let r : (RelCayleyGraph X H).Walk g (ρ m) :=
    (hρ.1.walk 0 m).copy hρ.2.1 (congrArg ρ (Nat.zero_add m))
  have hr : r.IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_copy, hρ.1.walk_length,
      ← hρ.2.1, hρ.1.dist_of_le (Nat.zero_le m), Nat.sub_zero]
  let p₁ := hrips.connected.geodesicWalk g vt
  let p₂ := hrips.connected.geodesicWalk vt vm
  have hp₁ : p₁.IsGeodesic := hrips.connected.isGeodesic_geodesicWalk _ _
  have hp₂ : p₂.IsGeodesic := hrips.connected.isGeodesic_geodesicWalk _ _
  have h0t : Nat.dist 0 t = t := Nat.dist_zero_left t
  have htm : Nat.dist t m = m - t := Nat.dist_eq_sub_of_le (by omega)
  have h0m : Nat.dist 0 m = m := Nat.dist_zero_left m
  have hp₁₂_len :
      (p₁.append p₂).length = (RelCayleyGraph X H).dist g vm := by
    rw [SimpleGraph.Walk.length_append, hp₁, hp₂, ← hv0,
      hv_geod ⟨0, Nat.succ_pos m⟩ ⟨t, by omega⟩,
      hv_geod ⟨t, by omega⟩ ⟨m, Nat.lt_succ_self m⟩,
      hv_geod ⟨0, Nat.succ_pos m⟩ ⟨m, Nat.lt_succ_self m⟩, h0t, htm, h0m]
    omega
  have hp₁₂_geod : (p₁.append p₂).IsGeodesic :=
    (SimpleGraph.Walk.isGeodesic_iff (p := p₁.append p₂)).mpr hp₁₂_len
  have hvt_mem : vt ∈ (p₁.append p₂).support := by
    rw [SimpleGraph.Walk.support_append, List.mem_append]
    exact Or.inl (SimpleGraph.Walk.end_mem_support p₁)
  obtain ⟨w, hw_side, hdw_X⟩ := hslim hp₁₂_geod hq hr vt hvt_mem
  have hdw_rel : (RelCayleyGraph X H).dist vt w ≤ ν :=
    (Group.relCayleyGraph_dist_le_signedWordDist hX_gen H _ w).trans hdw_X
  rcases hw_side with hw_q | hw_r
  · exfalso
    have hdw_end : (RelCayleyGraph X H).dist w vm ≤ 4 * ν := by
      rw [SimpleGraph.dist_comm]
      obtain ⟨s, hs_lt, rfl⟩ := List.mem_iff_getElem.mp hw_q
      have hs_le : s ≤ q.length := by rw [SimpleGraph.Walk.length_support] at hs_lt; omega
      rw [← q.getVert_eq_support_getElem hs_le]
      have h1 := hq.dist_getVert (Nat.zero_le s) hs_le
      rw [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at h1
      omega
    have hd_tm : (RelCayleyGraph X H).dist vt vm = m - t := by
      rw [hv_geod ⟨t, by omega⟩ ⟨m, Nat.lt_succ_self m⟩, htm]
    have htri := hrips.connected.dist_triangle (u := vt) (v := w) (w := vm)
    omega
  · rw [SimpleGraph.Walk.support_copy] at hw_r
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hw_r
    have hj_le : j ≤ (hρ.1.walk 0 m).length := by
      rw [SimpleGraph.Walk.length_support] at hj_lt; omega
    have hj_le_m : j ≤ m := by rwa [hρ.1.walk_length] at hj_le
    have hw_eq : ρ j = w := by
      have hget := (hρ.1.walk 0 m).getVert_eq_support_getElem hj_le
      rw [hρ.1.walk_getVert 0 m hj_le_m, Nat.zero_add] at hget
      exact hget.trans hj_eq
    subst hw_eq
    have hd_tm : (RelCayleyGraph X H).dist vt vm = m - t := by
      rw [hv_geod ⟨t, by omega⟩ ⟨m, Nat.lt_succ_self m⟩, htm]
    have hd_ρ : (RelCayleyGraph X H).dist (ρ j) (ρ m) = m - j := hρ.1.dist_of_le hj_le_m
    have htri₃ := hrips.connected.dist_triangle (u := vt) (v := ρ j) (w := vm)
    have htri₄ := hrips.connected.dist_triangle (u := ρ j) (v := vm) (w := ρ m)
    have htri₅ := hrips.connected.dist_triangle (u := ρ j) (v := ρ m) (w := vm)
    have htri₆ := hrips.connected.dist_triangle (u := ρ j) (v := vt) (w := vm)
    have hd_comm₁ : (RelCayleyGraph X H).dist (ρ j) vt =
        (RelCayleyGraph X H).dist vt (ρ j) := SimpleGraph.dist_comm
    have hd_comm₂ : (RelCayleyGraph X H).dist (ρ m) vm =
        (RelCayleyGraph X H).dist vm (ρ m) := SimpleGraph.dist_comm
    have hvend' : (RelCayleyGraph X H).dist vm (ρ m) ≤ 4 * ν := hvend
    exact ⟨j, by omega, by omega, hdw_X⟩

omit [Group G] in
private lemma exists_subseq_tendsto_of_finite_slices [TopologicalSpace G] [DiscreteTopology G]
    (γs : ℕ → ℕ → G) (hfin : ∀ t : ℕ, (Set.range fun n ↦ γs n t).Finite)
    {φ : ℕ → ℕ} (_hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (γ : ℕ → G), StrictMono ψ ∧
      Tendsto (fun k ↦ γs (φ (ψ k))) atTop (𝓝 γ) := by
  let K : ℕ → Set G := fun t ↦ Set.range fun n ↦ γs n t
  have hK_cpt : IsCompact (Set.pi Set.univ K) :=
    isCompact_univ_pi fun t ↦ (hfin t).isCompact
  have hmem : ∀ k : ℕ, γs (φ k) ∈ Set.pi Set.univ K := fun k t _ ↦ ⟨φ k, rfl⟩
  obtain ⟨γ, _, ψ, hψ, htend⟩ := hK_cpt.tendsto_subseq hmem
  exact ⟨ψ, γ, hψ, htend⟩

/-- **Proposition 4.1 (`\label{4.1}`)**: If $\eta_n \to \eta$ in $\partial \hat{\Gamma}$ and
$g \in G$, there exists a sequence $\gamma_n \in \mathrm{CGR}(g, \eta_n)$ such that every
subsequence of $(\gamma_n)$ admits a convergent subsequence whose limit belongs to
$\mathrm{CGR}(g, \eta)$. -/
theorem exists_seq_cgrSet_subseq_tendsto {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν)
    {ηs : ℕ → RelCayleyBoundary hrips} {η : RelCayleyBoundary hrips}
    (htend : Tendsto ηs atTop (𝓝 η)) (g : G) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    ∃ γs : ℕ → ℕ → G, (∀ n : ℕ, γs n ∈ cgrSet hrips g (ηs n)) ∧
      ∀ {φ : ℕ → ℕ}, StrictMono φ →
        ∃ (ψ : ℕ → ℕ) (γ : ℕ → G), StrictMono ψ ∧ γ ∈ cgrSet hrips g η ∧
          Tendsto (fun k ↦ γs (φ (ψ k))) atTop (𝓝 γ) := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  choose γs hγs using fun n : ℕ ↦ nonempty_cgrSet hX_fin hX_gen hslim hrips g (ηs n)
  have hclose_all : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ ρ ∈ cgrSet hrips g η,
      ∀ t ≤ m, (RelCayleyGraph X H).dist (γs n t) (ρ t) ≤ 4 * ν := by
    intro m
    have h1 := (SimpleGraph.tendsto_gromovBoundary_iff_cgrSet_close hrips 1 g
      (fun μ ↦ nonempty_cgrSet hX_fin hX_gen hslim hrips g μ)).mp htend m
    obtain ⟨N, hN⟩ := eventually_atTop.mp h1
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨γ', hγ', ρ, hρ, hdist⟩ := hN n hn
    refine ⟨ρ, hρ, fun t ht ↦ ?_⟩
    have hd1 := SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 g (hγs n) hγ' t
    have hd2 := hdist t ht
    have htri := hrips.connected.dist_triangle (u := γs n t) (v := γ' t) (w := ρ t)
    omega
  have hfin_slice : ∀ t : ℕ, (Set.range fun n ↦ γs n t).Finite := by
    intro t
    let m : ℕ := t + 5 * ν + 1
    obtain ⟨N, hN⟩ := hclose_all m
    let J : Finset ℕ := Finset.Icc (t - 5 * ν) (t + 5 * ν)
    let U : Set G := ⋃ j ∈ J, ⋃ (v : G) (_ : ∃ ρ ∈ cgrSet hrips g η, ρ j = v),
      (fun w ↦ v * w) '' closedWordBall X ν
    have hball_fin : (closedWordBall X ν).Finite := finite_closedWordBall hX_fin hX_gen ν
    have hU_fin : U.Finite := J.finite_toSet.biUnion fun j _ ↦
      (finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips g η j).1.biUnion fun _ _ ↦
        hball_fin.image _
    refine (((Finset.range N).finite_toSet.image fun n ↦ γs n t).union hU_fin).subset ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, Finset.mem_range.mpr hn, rfl⟩
    · right
      obtain ⟨ρ, hρ, hclose⟩ := hN n (Nat.le_of_not_lt hn)
      let v : Fin (m + 1) → G := fun i ↦ γs n i.1
      obtain ⟨j, hj_hi, hj_lo, hdv⟩ := exists_close_on_cgr_of_close_endpoint hX_gen hslim hrips g η
        hρ v (fun i j ↦ (hγs n).1 i.1 j.1) (hγs n).2.1 (hclose m le_rfl) le_rfl
      refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩, ?_⟩
      refine Set.mem_iUnion₂.mpr
        ⟨ρ j, ⟨ρ, hρ, rfl⟩, (ρ j)⁻¹ * γs n t, ?_, mul_inv_cancel_left _ _⟩
      rw [mem_closedWordBall_iff, Group.signedWordDist_one_left, ← Group.signedWordDist_def,
        Group.signedWordDist_comm]
      exact hdv
  refine ⟨γs, hγs, fun {φ} hφ ↦ ?_⟩
  obtain ⟨ψ, γ, hψ, hsub⟩ := exists_subseq_tendsto_of_finite_slices γs hfin_slice hφ
  have hpt : ∀ t : ℕ, ∃ K : ℕ, ∀ k ≥ K, γs (φ (ψ k)) t = γ t := fun t ↦ by
    have h := (tendsto_pi_nhds.mp hsub t) ((isOpen_discrete {γ t}).mem_nhds rfl)
    exact eventually_atTop.mp h
  have hγ0 : γ 0 = g := by
    obtain ⟨K, hK⟩ := hpt 0; rw [← hK K le_rfl]; exact (hγs _).2.1
  have hγ_ray : (RelCayleyGraph X H).IsCombGeodesicRay γ := fun a b ↦ by
    obtain ⟨Ka, hKa⟩ := hpt a; obtain ⟨Kb, hKb⟩ := hpt b
    let K := max Ka Kb
    rw [← hKa K (le_max_left _ _), ← hKb K (le_max_right _ _)]
    exact (hγs _).1 a b
  have hγ_lim : hγ_ray.limit hrips 1 = η := by
    obtain ⟨ρ₀, hρ₀⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips g η
    have hbdd : ∀ t : ℕ, (RelCayleyGraph X H).dist (γ t) (ρ₀ t) ≤ 6 * ν := by
      intro t
      obtain ⟨N, hN⟩ := hclose_all t
      obtain ⟨K, hK⟩ := hpt t
      let k := max N K
      have hk_ge : N ≤ φ (ψ k) := le_trans (le_max_left N K) ((hφ.comp hψ).id_le k)
      obtain ⟨ρ, hρ, hclose⟩ := hN (φ (ψ k)) hk_ge
      rw [← hK k (le_max_right N K)]
      have hd1 := hclose t le_rfl
      have hd2 := SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 g hρ hρ₀ t
      have htri := hrips.connected.dist_triangle
        (u := γs (φ (ψ k)) t) (v := ρ t) (w := ρ₀ t)
      omega
    exact ((hγ_ray.limit_eq_iff_bdd_dist hrips 1 hρ₀.1).mpr ⟨6 * ν, hbdd⟩).trans hρ₀.2.2
  exact ⟨ψ, γ, hψ, ⟨hγ_ray, hγ0, hγ_lim⟩, hsub⟩

/-- **Claim 4.2 (`\label{4.2}`, closedness of CGR)**: The set of combinatorial geodesic rays in
$\hat{\Gamma}$ is closed in $G^{\mathbb{N}}$. -/
theorem isClosed_cgrRaySet {X : Set G} {H : κ → Subgroup G} {ν : ℕ}
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    IsClosed {γ : ℕ → G | (RelCayleyGraph X H).IsCombGeodesicRay γ} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  have heq : {γ : ℕ → G | (RelCayleyGraph X H).IsCombGeodesicRay γ} =
      ⋂ (m : ℕ) (n : ℕ),
        {γ : ℕ → G | (RelCayleyGraph X H).dist (γ m) (γ n) = Nat.dist m n} := by
    ext γ; simp [SimpleGraph.isCombGeodesicRay_iff]
  rw [heq]
  refine isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ ?_
  have hc : Continuous fun γ : ℕ → G ↦ (γ m, γ n) :=
    (continuous_apply (A := fun _ : ℕ ↦ G) m).prodMk
      (continuous_apply (A := fun _ : ℕ ↦ G) n)
  exact (isClosed_discrete {p : G × G |
    (RelCayleyGraph X H).dist p.1 p.2 = Nat.dist m n}).preimage hc

/-- **Claim 4.2 (`\label{4.2}`, compactness of $\mathrm{CGR}(g, \eta)$)**: For every $g \in G$
and $\eta \in \partial \hat{\Gamma}$, $\mathrm{CGR}(g, \eta)$ is compact in $G^{\mathbb{N}}$. -/
theorem isCompact_cgrSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (g : G)
    (η : RelCayleyBoundary hrips) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    IsCompact (cgrSet hrips g η) :=
  SimpleGraph.isCompact_cgrSet hrips 1 g η fun i ↦ by
    obtain ⟨hfin, hle⟩ := finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips g η i
    rw [← cgrSet_def, ← hfin.cast_ncard_eq]
    exact ENat.natCast_le_natCast.mpr hle

/-- **Claim 4.3 (`\label{4.3}`)**: The set
$R = \{(\eta, g, \gamma) \in \partial \hat{\Gamma} \times G \times G^{\mathbb{N}} :
\gamma \in \mathrm{CGR}(g, \eta)\}$ is closed in $\partial \hat{\Gamma} \times G \times
G^{\mathbb{N}}$. -/
theorem isClosed_cgrRelSet [Countable G] {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) :
    let _ : MetricSpace G := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
    IsClosed {p : RelCayleyBoundary hrips × G × (ℕ → G) |
      p.2.2 ∈ cgrSet hrips p.2.1 p.1} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  have _ : PolishSpace (RelCayleyBoundary hrips) := hrips.polishSpace_gromovBoundary 1
  rw [← isSeqClosed_iff_isClosed]
  rintro seq ⟨η, g, γ⟩ hseq htend
  have hη_tend : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 η) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have hg_tend : Tendsto (fun n ↦ (seq n).2.1) atTop (𝓝 g) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htend
  have hγ_tend : Tendsto (fun n ↦ (seq n).2.2) atTop (𝓝 γ) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htend
  obtain ⟨Ng, hNg0⟩ := eventually_atTop.mp (hg_tend ((isOpen_discrete {g}).mem_nhds rfl))
  have hNg : ∀ n ≥ Ng, (seq n).2.1 = g := fun n hn ↦ hNg0 n hn
  have hpt : ∀ m : ℕ, ∃ Nm : ℕ, ∀ n ≥ Nm, (seq n).2.2 m = γ m := fun m ↦ by
    have h := (tendsto_pi_nhds.mp hγ_tend m) ((isOpen_discrete {γ m}).mem_nhds rfl)
    exact eventually_atTop.mp h
  have hγ0 : γ 0 = g := by
    obtain ⟨N0, hN0⟩ := hpt 0
    let N := max Ng N0
    rw [← hN0 N (le_max_right _ _), (hseq N).2.1, hNg N (le_max_left _ _)]
  have hγ_ray : (RelCayleyGraph X H).IsCombGeodesicRay γ := fun a b ↦ by
    obtain ⟨Na, hNa⟩ := hpt a; obtain ⟨Nb, hNb⟩ := hpt b
    let N := max Na Nb
    rw [← hNa N (le_max_left _ _), ← hNb N (le_max_right _ _)]
    exact (hseq N).1 a b
  obtain ⟨γs', hγs', hsub⟩ :=
    exists_seq_cgrSet_subseq_tendsto hX_fin hX_gen hslim hrips hη_tend g
  let φ : ℕ → ℕ := fun k ↦ Ng + k
  obtain ⟨ψ, γ', hψ, hγ', hγ'_tend⟩ := hsub (fun _ _ h ↦ Nat.add_lt_add_left h Ng)
  have hpt' : ∀ m : ℕ, ∃ Km : ℕ, ∀ k ≥ Km, γs' (φ (ψ k)) m = γ' m := fun m ↦ by
    have h := (tendsto_pi_nhds.mp hγ'_tend m) ((isOpen_discrete {γ' m}).mem_nhds rfl)
    exact eventually_atTop.mp h
  have hbdd : ∀ m : ℕ, (RelCayleyGraph X H).dist (γ m) (γ' m) ≤ 2 * ν := by
    intro m
    obtain ⟨Nm, hNm⟩ := hpt m
    obtain ⟨Km, hKm⟩ := hpt' m
    let k := max Nm Km
    have hnk_ge_Nm : Nm ≤ φ (ψ k) :=
      le_trans (le_max_left Nm Km) (le_trans (hψ.id_le k) (Nat.le_add_left _ _))
    have hnk_ge_Ng : Ng ≤ φ (ψ k) := Nat.le_add_right Ng _
    have hmem1 : (seq (φ (ψ k))).2.2 ∈ cgrSet hrips g ((seq (φ (ψ k))).1) := by
      have hm := hseq (φ (ψ k))
      change (seq (φ (ψ k))).2.2 ∈ cgrSet hrips (seq (φ (ψ k))).2.1 (seq (φ (ψ k))).1 at hm
      rwa [hNg (φ (ψ k)) hnk_ge_Ng] at hm
    have hmem2 : γs' (φ (ψ k)) ∈ cgrSet hrips g ((seq (φ (ψ k))).1) := hγs' (φ (ψ k))
    rw [← hNm (φ (ψ k)) hnk_ge_Nm, ← hKm k (le_max_right Nm Km)]
    exact SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 g hmem1 hmem2 m
  refine ⟨hγ_ray, hγ0, ?_⟩
  exact ((hγ_ray.limit_eq_iff_bdd_dist hrips 1 hγ'.1).mpr ⟨2 * ν, hbdd⟩).trans hγ'.2.2

end SequentialCompactnessAndClosedRelations

/-! ### 2. Suslin Borel Claims 4.4 and 4.5 -/

section SuslinBorelClaims

variable {G : Type*} [Group G] [Countable G] {κ : Type*}

/-- Nonempty finite vertex prefixes `G^{<ℕ}` modeled as `Σ n : ℕ, Fin (n + 1) → G`. -/
abbrev FinVertexPrefix (G : Type*) : Type _ :=
  Σ n : ℕ, Fin (n + 1) → G

/-- **Claim 4.4 (`\label{4.4}`)**: The finite-prefix relation
$F = \{(\eta, g, (\gamma(0), \dots, \gamma(n))) \in \partial \hat{\Gamma} \times G \times
G^{<\mathbb{N}} : \gamma \in \mathrm{CGR}(g, \eta)\}$ is Borel in
$\partial \hat{\Gamma} \times G \times G^{<\mathbb{N}}$. -/
theorem measurableSet_finitePrefixCgrSet {X : Set G} (hX_fin : X.Finite)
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
    MeasurableSet {p : RelCayleyBoundary hrips × G × FinVertexPrefix G |
      ∃ γ ∈ cgrSet hrips p.2.1 p.1, ∀ i : Fin (p.2.2.1 + 1), γ i.1 = p.2.2.2 i} := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  have _ : DiscreteTopology G := hrips.connected.discreteTopology
  have _ : PolishSpace G := inferInstance
  let _ : TopologicalSpace (FinVertexPrefix G) := ⊥
  have _ : DiscreteTopology (FinVertexPrefix G) := ⟨rfl⟩
  have _ : PolishSpace (FinVertexPrefix G) := inferInstance
  let _ : MeasurableSpace (RelCayleyBoundary hrips) := borel _
  have _ : BorelSpace (RelCayleyBoundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelCayleyBoundary hrips) := hrips.polishSpace_gromovBoundary 1
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  have _ : BorelSpace G := ⟨borel_eq_top_of_discrete.symm⟩
  let _ : MeasurableSpace (FinVertexPrefix G) := ⊤
  have _ : DiscreteMeasurableSpace (FinVertexPrefix G) := ⟨fun _ ↦ trivial⟩
  have _ : BorelSpace (FinVertexPrefix G) := ⟨borel_eq_top_of_discrete.symm⟩
  let F : Set (RelCayleyBoundary hrips × G × FinVertexPrefix G) :=
    {p | ∃ γ ∈ cgrSet hrips p.2.1 p.1, ∀ i : Fin (p.2.2.1 + 1), γ i.1 = p.2.2.2 i}
  let R : Set (RelCayleyBoundary hrips × G × (ℕ → G)) :=
    {q | q.2.2 ∈ cgrSet hrips q.2.1 q.1}
  have hR_closed : IsClosed R := isClosed_cgrRelSet hX_fin hX_gen hslim hrips
  let F' : Set ((RelCayleyBoundary hrips × G × FinVertexPrefix G) × (ℕ → G)) :=
    {q | (q.1.1, q.1.2.1, q.2) ∈ R ∧
      ∀ i : Fin (q.1.2.2.1 + 1), q.2 i.1 = q.1.2.2.2 i}
  have hF'_closed : IsClosed F' := by
    have heq : F' =
        (fun q : (RelCayleyBoundary hrips × G × FinVertexPrefix G) × (ℕ → G) ↦
          (q.1.1, q.1.2.1, q.2)) ⁻¹' R ∩
        ⋂ (u : FinVertexPrefix G) (i : Fin (u.1 + 1)),
          ({q : (RelCayleyBoundary hrips × G × FinVertexPrefix G) × (ℕ → G) | q.1.2.2 = u}ᶜ ∪
            {q | q.2 i.1 = u.2 i}) := by
      ext ⟨⟨η, g, u⟩, γ⟩
      simp only [F', mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_union,
        mem_compl_iff]
      constructor
      · rintro ⟨hR, hpref⟩
        refine ⟨hR, fun v i ↦ ?_⟩
        by_cases huv : u = v
        · subst huv; exact Or.inr (hpref i)
        · exact Or.inl huv
      · rintro ⟨hR, hall⟩
        refine ⟨hR, fun i ↦ ?_⟩
        rcases hall u i with hne | heq
        · exact (hne rfl).elim
        · exact heq
    rw [heq]
    refine (hR_closed.preimage (by fun_prop)).inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun i ↦ ?_)
    refine IsClosed.union ?_ ?_
    · exact (isClosed_discrete {u}ᶜ).preimage
        (continuous_snd.comp (continuous_snd.comp continuous_fst))
    · exact (isClosed_discrete {u.2 i}).preimage
        ((continuous_apply (A := fun _ : ℕ ↦ G) i.1).comp continuous_snd)
  have hF_proj : F = Prod.fst '' F' := by
    ext ⟨η, g, u⟩; simp [F, F', R]
  have hF_ana : AnalyticSet F := by
    rw [hF_proj]
    exact hF'_closed.measurableSet.analyticSet.image_of_continuous continuous_fst
  let Ψ : G → FinVertexPrefix G → (ℕ → G) → Prop := fun g u lam ↦
    ∀ (m : ℕ) (hm : u.1 ≤ m), ∃ v : Fin (m + 1) → G,
      (∀ i j : Fin (m + 1), (RelCayleyGraph X H).dist (v i) (v j) = Nat.dist i.1 j.1) ∧
      v ⟨0, Nat.succ_pos m⟩ = g ∧
      (∀ i : Fin (u.1 + 1),
        v ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) hm)⟩ = u.2 i) ∧
      (RelCayleyGraph X H).dist (v ⟨m, Nat.lt_succ_self m⟩) (lam m) ≤ 2 * ν
  have hF_iff : ∀ p : RelCayleyBoundary hrips × G × FinVertexPrefix G,
      p ∈ F ↔ ∀ lam : ℕ → G, (p.1, p.2.1, lam) ∈ R → Ψ p.2.1 p.2.2 lam := by
    rintro ⟨η, g, u⟩
    constructor
    · rintro ⟨γ, hγ, hpref⟩ lam hlam m hm
      refine ⟨fun i : Fin (m + 1) ↦ γ i.1, fun i j ↦ hγ.1 i.1 j.1, hγ.2.1, hpref, ?_⟩
      exact SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 g hγ hlam m
    · intro hall
      obtain ⟨lam, hlam⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips g η
      have hψ := hall lam hlam
      choose v hv_geod hv0 hv_pref hv_end using fun k : ℕ ↦ hψ (u.1 + k) (Nat.le_add_right u.1 k)
      let γs : ℕ → ℕ → G := fun k t ↦
        if ht : t ≤ u.1 + k then v k ⟨t, Nat.lt_succ_of_le ht⟩ else lam t
      have hfin_slice : ∀ t : ℕ, (Set.range fun k ↦ γs k t).Finite := by
        intro t
        let N : ℕ := t + 5 * ν + 1
        let J : Finset ℕ := Finset.Icc (t - 5 * ν) (t + 5 * ν)
        let U : Set G := ⋃ j ∈ J, (fun w ↦ lam j * w) '' closedWordBall X ν
        have hball_fin : (closedWordBall X ν).Finite := finite_closedWordBall hX_fin hX_gen ν
        have hU_fin : U.Finite := J.finite_toSet.biUnion fun _ _ ↦ hball_fin.image _
        refine (((Finset.range N).finite_toSet.image fun k ↦ γs k t).union hU_fin).subset ?_
        rintro _ ⟨k, rfl⟩
        by_cases hk : k < N
        · exact Or.inl ⟨k, Finset.mem_range.mpr hk, rfl⟩
        · right
          have htk : t ≤ u.1 + k := by dsimp only [N] at hk; omega
          change γs k t ∈ U
          simp only [γs, htk, ↓reduceDIte]
          obtain ⟨j, hj_hi, hj_lo, hdv⟩ :=
            exists_close_on_cgr_of_close_endpoint hX_gen hslim hrips g η
              hlam (v k) (hv_geod k) (hv0 k) ((hv_end k).trans (by omega)) (t := t) (by omega)
          refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩,
            (lam j)⁻¹ * v k ⟨t, Nat.lt_succ_of_le htk⟩, ?_, mul_inv_cancel_left _ _⟩
          rw [mem_closedWordBall_iff, Group.signedWordDist_one_left, ← Group.signedWordDist_def,
            Group.signedWordDist_comm]
          exact hdv
      obtain ⟨ψ, γ, hψ_mono, hγ_tend⟩ :=
        exists_subseq_tendsto_of_finite_slices γs hfin_slice strictMono_id
      have hpt : ∀ t : ℕ, ∃ K : ℕ, ∀ k ≥ K, γs (ψ k) t = γ t := fun t ↦ by
        have h := (tendsto_pi_nhds.mp hγ_tend t) ((isOpen_discrete {γ t}).mem_nhds rfl)
        exact eventually_atTop.mp h
      have hγ0 : γ 0 = g := by
        obtain ⟨K, hK⟩ := hpt 0; rw [← hK K le_rfl]
        simp only [γs, Nat.zero_le, ↓reduceDIte, hv0]
      have hγ_ray : (RelCayleyGraph X H).IsCombGeodesicRay γ := fun a b ↦ by
        obtain ⟨Ka, hKa⟩ := hpt a; obtain ⟨Kb, hKb⟩ := hpt b
        let K := max Ka Kb + max a b
        have haK : a ≤ u.1 + ψ K := le_trans (le_max_left a b) (le_trans (Nat.le_add_left _ _)
          (le_trans (hψ_mono.id_le K) (Nat.le_add_left _ _)))
        have hbK : b ≤ u.1 + ψ K := le_trans (le_max_right a b) (le_trans (Nat.le_add_left _ _)
          (le_trans (hψ_mono.id_le K) (Nat.le_add_left _ _)))
        rw [← hKa K (le_trans (le_max_left Ka Kb) (Nat.le_add_right _ _)),
          ← hKb K (le_trans (le_max_right Ka Kb) (Nat.le_add_right _ _))]
        simp only [γs, haK, hbK, ↓reduceDIte]
        exact hv_geod (ψ K) ⟨a, Nat.lt_succ_of_le haK⟩ ⟨b, Nat.lt_succ_of_le hbK⟩
      have hγ_pref : ∀ i : Fin (u.1 + 1), γ i.1 = u.2 i := fun i ↦ by
        obtain ⟨K, hK⟩ := hpt i.1
        rw [← hK K le_rfl]
        have hiK : i.1 ≤ u.1 + ψ K := Nat.le_trans (Nat.le_of_lt_succ i.2) (Nat.le_add_right _ _)
        simp only [γs, hiK, ↓reduceDIte]
        exact hv_pref (ψ K) i
      have hγ_lim : hγ_ray.limit hrips 1 = η := by
        have hbdd : ∀ t : ℕ, (RelCayleyGraph X H).dist (γ t) (lam t) ≤ 6 * ν := fun t ↦ by
          obtain ⟨K₀, hK₀⟩ := hpt t
          let K := max K₀ (t + 5 * ν + 1)
          have hK_ge : K ≤ ψ K := hψ_mono.id_le K
          have hK_r : t + 5 * ν + 1 ≤ K := le_max_right K₀ (t + 5 * ν + 1)
          have htk : t ≤ u.1 + ψ K := by omega
          rw [← hK₀ K (le_max_left _ _)]
          simp only [γs, htk, ↓reduceDIte]
          obtain ⟨j, hj_hi, hj_lo, hdv⟩ :=
            exists_close_on_cgr_of_close_endpoint hX_gen hslim hrips g η
              hlam (v (ψ K)) (hv_geod (ψ K)) (hv0 (ψ K)) ((hv_end (ψ K)).trans (by omega))
              (t := t) (by omega)
          have hd1 :
              (RelCayleyGraph X H).dist (v (ψ K) ⟨t, Nat.lt_succ_of_le htk⟩) (lam j) ≤ ν :=
            (Group.relCayleyGraph_dist_le_signedWordDist hX_gen H _ _).trans hdv
          have hd2 : (RelCayleyGraph X H).dist (lam j) (lam t) = Nat.dist j t := hlam.1 j t
          have htri := hrips.connected.dist_triangle
            (u := v (ψ K) ⟨t, Nat.lt_succ_of_le htk⟩) (v := lam j) (w := lam t)
          rw [hd2, Nat.dist_eq_max_sub_min] at htri
          omega
        exact ((hγ_ray.limit_eq_iff_bdd_dist hrips 1 hlam.1).mpr ⟨6 * ν, hbdd⟩).trans hlam.2.2
      exact ⟨γ, ⟨hγ_ray, hγ0, hγ_lim⟩, hγ_pref⟩
  let E : Set ((RelCayleyBoundary hrips × G × FinVertexPrefix G) × (ℕ → G)) :=
    {q | (q.1.1, q.1.2.1, q.2) ∈ R ∧ ¬ Ψ q.1.2.1 q.1.2.2 q.2}
  have hΨ_meas : MeasurableSet
      {q : (RelCayleyBoundary hrips × G × FinVertexPrefix G) × (ℕ → G) |
        Ψ q.1.2.1 q.1.2.2 q.2} := by
    have heq : {q : (RelCayleyBoundary hrips × G × FinVertexPrefix G) × (ℕ → G) |
        Ψ q.1.2.1 q.1.2.2 q.2} =
        ⋂ (u : FinVertexPrefix G) (g : G) (m : ℕ) (_ : u.1 ≤ m),
          ((fun q : (RelCayleyBoundary hrips × G × FinVertexPrefix G) × (ℕ → G) ↦
            (q.1.2.1, q.1.2.2)) ⁻¹' {(g, u)}ᶜ) ∪
          ⋃ (v : Fin (m + 1) → G)
            (_ : (∀ i j : Fin (m + 1), (RelCayleyGraph X H).dist (v i) (v j) = Nat.dist i.1 j.1) ∧
              v ⟨0, Nat.succ_pos m⟩ = g ∧
              ∀ i : Fin (u.1 + 1), v ⟨i.1, by omega⟩ = u.2 i),
            {q | (RelCayleyGraph X H).dist (v ⟨m, Nat.lt_succ_self m⟩) (q.2 m) ≤ 2 * ν} := by
      ext ⟨⟨η, g₀, u₀⟩, lam⟩
      simp only [Ψ, mem_ofPred_eq, mem_iInter, mem_union, mem_preimage, mem_compl_iff,
        mem_singleton_iff, Prod.mk.injEq, mem_iUnion]
      constructor
      · intro h u g m hum
        by_cases hgu : g₀ = g ∧ u₀ = u
        · rcases hgu with ⟨rfl, rfl⟩
          right
          obtain ⟨v, hv1, hv2, hv3, hv4⟩ := h m hum
          exact ⟨v, ⟨hv1, hv2, hv3⟩, hv4⟩
        · exact Or.inl hgu
      · intro h m hm
        rcases h u₀ g₀ m hm with hne | ⟨v, ⟨hv1, hv2, hv3⟩, hv4⟩
        · exact (hne ⟨rfl, rfl⟩).elim
        · exact ⟨v, hv1, hv2, hv3, hv4⟩
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun g ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun hum ↦ ?_
    refine MeasurableSet.union ?_ ?_
    · exact ((isClosed_discrete {(g, u)}ᶜ).preimage
        (continuous_snd.comp continuous_fst)).measurableSet
    · refine MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦ ?_
      exact ((isClosed_discrete {x : G |
        (RelCayleyGraph X H).dist (v ⟨m, Nat.lt_succ_self m⟩) x ≤ 2 * ν}).preimage
        ((continuous_apply (A := fun _ : ℕ ↦ G) m).comp continuous_snd)).measurableSet
  have hE_meas : MeasurableSet E :=
    ((hR_closed.preimage (by fun_prop)).measurableSet).inter hΨ_meas.compl
  have hFc_eq : Fᶜ = Prod.fst '' E := by
    ext p
    simp only [F, E, mem_compl_iff, hF_iff p, not_forall, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨lam, hR, hnot⟩
      exact ⟨(p, lam), ⟨hR, hnot⟩, rfl⟩
    · rintro ⟨⟨_, lam⟩, ⟨hR, hnot⟩, rfl⟩
      exact ⟨lam, hR, hnot⟩
  have hF_coana : IsCoanalyticSet F := by
    rw [isCoanalyticSet_iff, hFc_eq]
    exact hE_meas.analyticSet.image_of_continuous continuous_fst
  exact IsBiAnalyticSet.measurableSet ⟨hF_ana, hF_coana⟩

/-- **Claim 4.5 (`\label{4.5}`)**: The horofunction limit relation
$M = \{(\eta, \xi) \in \partial \hat{\Gamma} \times \partial_h \hat{\Gamma} :
\xi \in \Xi(\eta)\}$ is Borel in $\partial \hat{\Gamma} \times \partial_h \hat{\Gamma}$. -/
theorem measurableSet_horoLimitRelSet {X : Set G} (hX_fin : X.Finite)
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
    let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
    MeasurableSet {p : RelCayleyBoundary hrips × RelHoroboundary hrips |
      p.2 ∈ horoLimitSet hrips p.1} := by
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
  let _ : MeasurableSpace (RelHoroboundary hrips) := borel _
  have _ : BorelSpace (RelHoroboundary hrips) := ⟨rfl⟩
  have _ : PolishSpace (RelHoroboundary hrips) :=
    hrips.connected.polishSpace_horofunctionCompactification 1
  let M : Set (RelCayleyBoundary hrips × RelHoroboundary hrips) :=
    {p | p.2 ∈ horoLimitSet hrips p.1}
  let R : Set (RelCayleyBoundary hrips × G × (ℕ → G)) :=
    {q | q.2.2 ∈ cgrSet hrips q.2.1 q.1}
  have hR_closed : IsClosed R := isClosed_cgrRelSet hX_fin hX_gen hslim hrips
  let HoroRel : Set (RelHoroboundary hrips × (ℕ → G)) :=
    {q | ∀ z : G, ∃ N : ℕ, ∀ m ≥ N,
      ((RelCayleyGraph X H).dist z (q.2 m) : ℝ) -
        ((RelCayleyGraph X H).dist 1 (q.2 m) : ℝ) = q.1.1 z}
  have hHoroRel_meas : MeasurableSet HoroRel := by
    have heq : HoroRel = ⋂ (z : G), ⋃ (N : ℕ), ⋂ (m : ℕ) (_ : N ≤ m),
        {q : RelHoroboundary hrips × (ℕ → G) |
          ((RelCayleyGraph X H).dist z (q.2 m) : ℝ) -
            ((RelCayleyGraph X H).dist 1 (q.2 m) : ℝ) = q.1.1 z} := by
      ext ⟨ξ, γ⟩; simp [HoroRel]
    rw [heq]
    refine MeasurableSet.iInter fun z ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hc1 : Continuous fun q : RelHoroboundary hrips × (ℕ → G) ↦
        ((RelCayleyGraph X H).dist z (q.2 m) : ℝ) -
          ((RelCayleyGraph X H).dist 1 (q.2 m) : ℝ) :=
      Continuous.sub
        ((continuous_of_discreteTopology
            (f := fun g : G ↦ ((RelCayleyGraph X H).dist z g : ℝ))).comp
          ((continuous_apply (A := fun _ : ℕ ↦ G) m).comp continuous_snd))
        ((continuous_of_discreteTopology
            (f := fun g : G ↦ ((RelCayleyGraph X H).dist 1 g : ℝ))).comp
          ((continuous_apply (A := fun _ : ℕ ↦ G) m).comp continuous_snd))
    have hc2 : Continuous fun q : RelHoroboundary hrips × (ℕ → G) ↦ q.1.1 z :=
      ((continuous_eval_const z).comp continuous_subtype_val).comp continuous_fst
    exact (isClosed_eq hc1 hc2).measurableSet
  let M' : Set ((RelCayleyBoundary hrips × RelHoroboundary hrips) × (ℕ → G)) :=
    {q | (q.1.1, 1, q.2) ∈ R ∧ (q.1.2, q.2) ∈ HoroRel}
  have hM'_meas : MeasurableSet M' :=
    ((hR_closed.preimage (by fun_prop)).measurableSet).inter
      (hHoroRel_meas.preimage (by fun_prop))
  have hM_proj : M = Prod.fst '' M' := by
    ext ⟨η, ξ⟩
    simp only [M, M', R, HoroRel, horoLimitSet_def, SimpleGraph.mem_horoLimitSet_iff,
      mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨γ, hγ, hγ0, hlim, rfl⟩
      exact ⟨((η, SimpleGraph.cgrHoroLimit hrips.connected 1 hγ), γ),
        ⟨⟨hγ, hγ0, hlim⟩, fun z ↦ SimpleGraph.cgrHoroLimit_apply_eq hrips.connected 1 hγ z⟩, rfl⟩
    · rintro ⟨⟨_, γ⟩, ⟨⟨hγ, hγ0, hlim⟩, hstab⟩, rfl⟩
      refine ⟨γ, hγ, hγ0, hlim, ?_⟩
      apply Subtype.ext; apply ContinuousMap.ext; intro z
      obtain ⟨N₁, hN₁⟩ := SimpleGraph.cgrHoroLimit_apply_eq hrips.connected 1 hγ z
      obtain ⟨N₂, hN₂⟩ := hstab z
      let m := max N₁ N₂
      rw [← hN₁ m (le_max_left _ _), hN₂ m (le_max_right _ _)]
  have hM_ana : AnalyticSet M := by
    rw [hM_proj]
    exact hM'_meas.analyticSet.image_of_continuous continuous_fst
  let enumG : ℕ → G := fun n ↦ (@Encodable.decode G groupEncodable n).getD 1
  have henumG_surj : Function.Surjective enumG := fun z ↦
    ⟨@Encodable.encode G groupEncodable z, by simp [enumG]⟩
  let GoodApprox : RelHoroboundary hrips → (ℕ → G) → (r : ℕ) →
      (Fin (r + 1) → ℕ) → ℕ → Prop := fun ξ lam r N M ↦
    ∃ (k : ℕ) (v : Fin (k + 1) → G), M ≤ k ∧
      (∀ i j : Fin (k + 1), (RelCayleyGraph X H).dist (v i) (v j) = Nat.dist i.1 j.1) ∧
      v ⟨0, Nat.succ_pos k⟩ = 1 ∧
      (∀ i : Fin (k + 1), (RelCayleyGraph X H).dist (v i) (lam i.1) ≤ 2 * ν) ∧
      ∀ s : Fin (r + 1), ∀ i : Fin (k + 1), N s ≤ i.1 →
        ((RelCayleyGraph X H).dist (enumG s.1) (v i) : ℝ) -
          ((RelCayleyGraph X H).dist 1 (v i) : ℝ) = ξ.1 (enumG s.1)
  have hM_iff : ∀ p : RelCayleyBoundary hrips × RelHoroboundary hrips,
      p ∈ M ↔ ∀ lam : ℕ → G, (p.1, 1, lam) ∈ R →
        ∀ r : ℕ, ∃ N : Fin (r + 1) → ℕ, ∀ M : ℕ, GoodApprox p.2 lam r N M := by
    rintro ⟨η, ξ⟩
    constructor
    · rintro ⟨γ, hγ, hγ0, hlim, rfl⟩ lam hlam r
      have hstab : ∀ s : Fin (r + 1), ∃ N : ℕ, ∀ m ≥ N,
          ((RelCayleyGraph X H).dist (enumG s.1) (γ m) : ℝ) -
            ((RelCayleyGraph X H).dist 1 (γ m) : ℝ) =
            (SimpleGraph.cgrHoroLimit hrips.connected 1 hγ).1 (enumG s.1) :=
        fun s ↦ SimpleGraph.cgrHoroLimit_apply_eq hrips.connected 1 hγ (enumG s.1)
      choose N hN using hstab
      refine ⟨N, fun M ↦ ⟨M, fun i : Fin (M + 1) ↦ γ i.1, le_rfl,
        fun i j ↦ hγ i.1 j.1, hγ0,
        fun i ↦ SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 1 ⟨hγ, hγ0, hlim⟩ hlam i.1,
        fun s i hi ↦ hN s i.1 hi⟩⟩
    · intro hall
      obtain ⟨lam, hlam⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips 1 η
      have hlam_all := hall lam hlam
      have hray_r : ∀ r : ℕ, ∃ ξr ∈ horoLimitSet hrips η,
          ∀ s : Fin (r + 1), ξr.1 (enumG s.1) = ξ.1 (enumG s.1) := by
        intro r
        obtain ⟨N, hN⟩ := hlam_all r
        choose k v hk_ge hv_geod hv0 hv_close hv_horo using hN
        let ρs : ℕ → ℕ → G := fun M t ↦
          if ht : t ≤ k M then v M ⟨t, Nat.lt_succ_of_le ht⟩ else lam t
        have hfin_slice : ∀ t : ℕ, (Set.range fun M ↦ ρs M t).Finite := by
          intro t
          let M₀ : ℕ := t + 5 * ν + 1
          let J : Finset ℕ := Finset.Icc (t - 5 * ν) (t + 5 * ν)
          let U : Set G := ⋃ j ∈ J, (fun w ↦ lam j * w) '' closedWordBall X ν
          have hball_fin : (closedWordBall X ν).Finite := finite_closedWordBall hX_fin hX_gen ν
          have hU_fin : U.Finite := J.finite_toSet.biUnion fun _ _ ↦ hball_fin.image _
          refine (((Finset.range M₀).finite_toSet.image fun M ↦ ρs M t).union hU_fin).subset ?_
          rintro _ ⟨M, rfl⟩
          by_cases hM : M < M₀
          · exact Or.inl ⟨M, Finset.mem_range.mpr hM, rfl⟩
          · right
            have hkM := hk_ge M
            dsimp only [M₀] at hM
            have htk : t ≤ k M := by omega
            change ρs M t ∈ U
            simp only [ρs, htk, ↓reduceDIte]
            obtain ⟨j, hj_hi, hj_lo, hdv⟩ :=
              exists_close_on_cgr_of_close_endpoint hX_gen hslim hrips 1 η
                hlam (v M) (hv_geod M) (hv0 M) ((hv_close M ⟨k M, Nat.lt_succ_self _⟩).trans
                  (by omega)) (t := t) (by omega)
            refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩,
              (lam j)⁻¹ * v M ⟨t, Nat.lt_succ_of_le htk⟩, ?_, mul_inv_cancel_left _ _⟩
            rw [mem_closedWordBall_iff, Group.signedWordDist_one_left, ← Group.signedWordDist_def,
              Group.signedWordDist_comm]
            exact hdv
        obtain ⟨ψ, γ, hψ_mono, hγ_tend⟩ :=
          exists_subseq_tendsto_of_finite_slices ρs hfin_slice strictMono_id
        have hpt : ∀ t : ℕ, ∃ K : ℕ, ∀ m ≥ K, ρs (ψ m) t = γ t := fun t ↦ by
          have h := (tendsto_pi_nhds.mp hγ_tend t) ((isOpen_discrete {γ t}).mem_nhds rfl)
          exact eventually_atTop.mp h
        have hγ0 : γ 0 = 1 := by
          obtain ⟨K, hK⟩ := hpt 0; rw [← hK K le_rfl]
          simp only [ρs, Nat.zero_le, ↓reduceDIte, hv0]
        have hγ_ray : (RelCayleyGraph X H).IsCombGeodesicRay γ := fun a b ↦ by
          obtain ⟨Ka, hKa⟩ := hpt a; obtain ⟨Kb, hKb⟩ := hpt b
          let K := max Ka Kb + max a b
          have haK : a ≤ k (ψ K) := le_trans (le_max_left a b) (le_trans (Nat.le_add_left _ _)
            (le_trans (hψ_mono.id_le K) (hk_ge (ψ K))))
          have hbK : b ≤ k (ψ K) := le_trans (le_max_right a b) (le_trans (Nat.le_add_left _ _)
            (le_trans (hψ_mono.id_le K) (hk_ge (ψ K))))
          rw [← hKa K (le_trans (le_max_left Ka Kb) (Nat.le_add_right _ _)),
            ← hKb K (le_trans (le_max_right Ka Kb) (Nat.le_add_right _ _))]
          simp only [ρs, haK, hbK, ↓reduceDIte]
          exact hv_geod (ψ K) ⟨a, Nat.lt_succ_of_le haK⟩ ⟨b, Nat.lt_succ_of_le hbK⟩
        have hγ_lim : hγ_ray.limit hrips 1 = η := by
          have hbdd : ∀ t : ℕ, (RelCayleyGraph X H).dist (γ t) (lam t) ≤ 2 * ν := fun t ↦ by
            obtain ⟨K₀, hK₀⟩ := hpt t
            let K := max K₀ t
            have htk : t ≤ k (ψ K) :=
              le_trans (le_max_right K₀ t) (le_trans (hψ_mono.id_le K) (hk_ge (ψ K)))
            rw [← hK₀ K (le_max_left _ _)]
            simp only [ρs, htk, ↓reduceDIte]
            exact hv_close (ψ K) ⟨t, Nat.lt_succ_of_le htk⟩
          exact ((hγ_ray.limit_eq_iff_bdd_dist hrips 1 hlam.1).mpr ⟨2 * ν, hbdd⟩).trans hlam.2.2
        refine ⟨SimpleGraph.cgrHoroLimit hrips.connected 1 hγ_ray,
          ⟨γ, hγ_ray, hγ0, hγ_lim, rfl⟩, fun s ↦ ?_⟩
        obtain ⟨N_stab, hN_stab⟩ :=
          SimpleGraph.cgrHoroLimit_apply_eq hrips.connected 1 hγ_ray (enumG s.1)
        let t : ℕ := max (N s) N_stab
        obtain ⟨K₀, hK₀⟩ := hpt t
        let K := max K₀ t
        have htk : t ≤ k (ψ K) :=
          le_trans (le_max_right K₀ t) (le_trans (hψ_mono.id_le K) (hk_ge (ψ K)))
        have ht_eq : ρs (ψ K) t = γ t := hK₀ K (le_max_left _ _)
        simp only [ρs, htk, ↓reduceDIte] at ht_eq
        rw [← hN_stab t (le_max_right _ _), ← ht_eq]
        exact hv_horo (ψ K) s ⟨t, Nat.lt_succ_of_le htk⟩ (le_max_left _ _)
      choose ξr hξr_mem hξr_eq using hray_r
      have hΞ_fin : (horoLimitSet hrips η).Finite :=
        (SimpleGraph.finite_horoLimitSet_and_ncard_le hrips 1 η fun i ↦ by
          obtain ⟨hfin, hle⟩ := finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips 1 η i
          rw [← cgrSet_def, ← hfin.cast_ncard_eq]
          exact ENat.natCast_le_natCast.mpr hle).1
      have : Finite (horoLimitSet hrips η) := hΞ_fin.to_subtype
      obtain ⟨ξ₀, hξ₀_inf⟩ :=
        Finite.exists_infinite_fiber (f := fun r : ℕ ↦ (⟨ξr r, hξr_mem r⟩ : horoLimitSet hrips η))
      have hξ₀_set_inf : {r : ℕ | ξr r = ξ₀.1}.Infinite := by
        refine (Set.infinite_coe_iff.mp hξ₀_inf).mono ?_
        rintro r hr; exact congrArg Subtype.val hr
      have hξ_eq : ξ = ξ₀.1 := by
        apply Subtype.ext; apply ContinuousMap.ext; intro z
        obtain ⟨s, rfl⟩ := henumG_surj z
        obtain ⟨r, hr_eq, hr_gt⟩ := hξ₀_set_inf.exists_gt s
        rw [← hr_eq]
        exact (hξr_eq r ⟨s, by omega⟩).symm
      rw [hξ_eq]
      exact ξ₀.2
  let E : Set ((RelCayleyBoundary hrips × RelHoroboundary hrips) × (ℕ → G)) :=
    {q | (q.1.1, 1, q.2) ∈ R ∧
      ¬ ∀ r : ℕ, ∃ N : Fin (r + 1) → ℕ, ∀ M : ℕ, GoodApprox q.1.2 q.2 r N M}
  have hGood_meas : ∀ (r : ℕ) (N : Fin (r + 1) → ℕ) (M : ℕ),
      MeasurableSet {q : (RelCayleyBoundary hrips × RelHoroboundary hrips) × (ℕ → G) |
        GoodApprox q.1.2 q.2 r N M} := by
    intro r N M
    have heq : {q : (RelCayleyBoundary hrips × RelHoroboundary hrips) × (ℕ → G) |
        GoodApprox q.1.2 q.2 r N M} =
        ⋃ (k : ℕ) (_ : M ≤ k) (v : Fin (k + 1) → G)
          (_ : (∀ i j : Fin (k + 1), (RelCayleyGraph X H).dist (v i) (v j) = Nat.dist i.1 j.1) ∧
            v ⟨0, Nat.succ_pos k⟩ = 1),
          (⋂ (i : Fin (k + 1)),
            {q : (RelCayleyBoundary hrips × RelHoroboundary hrips) × (ℕ → G) |
              (RelCayleyGraph X H).dist (v i) (q.2 i.1) ≤ 2 * ν}) ∩
          (⋂ (s : Fin (r + 1)) (i : Fin (k + 1)) (_ : N s ≤ i.1),
            {q : (RelCayleyBoundary hrips × RelHoroboundary hrips) × (ℕ → G) |
              ((RelCayleyGraph X H).dist (enumG s.1) (v i) : ℝ) -
                ((RelCayleyGraph X H).dist 1 (v i) : ℝ) = q.1.2.1 (enumG s.1)}) := by
      ext ⟨⟨η, ξ⟩, lam⟩
      simp only [GoodApprox, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨k, v, hk, hv1, hv2, hv3, hv4⟩
        exact ⟨k, hk, v, ⟨hv1, hv2⟩, hv3, hv4⟩
      · rintro ⟨k, hk, v, ⟨hv1, hv2⟩, hv3, hv4⟩
        exact ⟨k, v, hk, hv1, hv2, hv3, hv4⟩
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦ ?_
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun i ↦ ?_
      exact ((isClosed_discrete {x : G |
        (RelCayleyGraph X H).dist (v i) x ≤ 2 * ν}).preimage
        ((continuous_apply (A := fun _ : ℕ ↦ G) i.1).comp continuous_snd)).measurableSet
    · refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun _ ↦ ?_
      have hc : Continuous fun q : (RelCayleyBoundary hrips × RelHoroboundary hrips) × (ℕ → G) ↦
          q.1.2.1 (enumG s.1) :=
        ((continuous_eval_const (enumG s.1)).comp continuous_subtype_val).comp
          (continuous_snd.comp continuous_fst)
      exact (isClosed_eq continuous_const hc).measurableSet
  have hAll_meas : MeasurableSet
      {q : (RelCayleyBoundary hrips × RelHoroboundary hrips) × (ℕ → G) |
        ∀ r : ℕ, ∃ N : Fin (r + 1) → ℕ, ∀ M : ℕ, GoodApprox q.1.2 q.2 r N M} := by
    have heq : {q : (RelCayleyBoundary hrips × RelHoroboundary hrips) × (ℕ → G) |
        ∀ r : ℕ, ∃ N : Fin (r + 1) → ℕ, ∀ M : ℕ, GoodApprox q.1.2 q.2 r N M} =
        ⋂ (r : ℕ), ⋃ (N : Fin (r + 1) → ℕ), ⋂ (M : ℕ),
          {q | GoodApprox q.1.2 q.2 r N M} := by
      ext q; simp
    rw [heq]
    exact MeasurableSet.iInter fun r ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun M ↦ hGood_meas r N M
  have hE_meas : MeasurableSet E :=
    ((hR_closed.preimage (by fun_prop)).measurableSet).inter hAll_meas.compl
  have hMc_eq : Mᶜ = Prod.fst '' E := by
    ext p
    simp only [M, E, mem_compl_iff, hM_iff p, not_forall, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨lam, hR, hnot⟩
      exact ⟨(p, lam), ⟨hR, hnot⟩, rfl⟩
    · rintro ⟨⟨_, lam⟩, ⟨hR, hnot⟩, rfl⟩
      exact ⟨lam, hR, hnot⟩
  have hM_coana : IsCoanalyticSet M := by
    rw [isCoanalyticSet_iff, hMc_eq]
    exact hE_meas.analyticSet.image_of_continuous continuous_fst
  exact IsBiAnalyticSet.measurableSet ⟨hM_ana, hM_coana⟩

end SuslinBorelClaims

end Papers.arxiv_2212_00236
