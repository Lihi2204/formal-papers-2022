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

public import Papers.arxiv_2212_00236.Defs

/-!
# Geodesic Ray Bundles in Relatively Hyperbolic Groups (`arXiv:2212.00236` §3)

Formalizes Section 3 of Chris Karpinski, *"Hyperfiniteness of boundary actions of relatively
hyperbolic groups"* (`arXiv:2212.00236`):

- **Theorem 3.0 (`\label{3.0}`)**: Osin's relative word-metric slimness of geodesic triangles in
  the relative Cayley graph $\hat{\Gamma} = \mathrm{Cay}(G, X \cup \mathcal{H})$ with respect to
  $d_X$ (`exists_relCayley_word_slim`).
- **Theorem 3.1 (`\label{3.1}`)**: uniform cardinality bound
  $|\{\gamma(i) : \gamma \in \mathrm{CGR}(x, \eta)\}| \le (6\nu + 1) |B_X^\nu(1)|$ on every
  $i$-th time slice of combinatorial geodesic rays in $\hat{\Gamma}$
  (`finite_cgrSlice_and_ncard_le`, `exists_finGenSet_cgrSlice_ncard_le`).
- **Local finiteness of ray bundles**: uniform closed-ball cardinality bound
  $|B_{\hat{\Gamma}}(z, r) \cap \mathrm{Geo}_0(x, \eta)| \le (2(r + 2\nu) + 1) B$
  (`finite_geoZeroSet_inter_closedBall_and_ncard_le`), local finiteness of $\mathrm{Geo}_0(x, \eta)$
  and $\mathrm{Geo}_1(x, \eta)$, and nonemptiness of $\mathrm{CGR}(x, \eta)$ (`nonempty_cgrSet`).
- **Theorem 3.4 (`\label{3.4}`)**: finiteness of the symmetric difference
  $\mathrm{Geo}_1(x, \eta) \triangle \mathrm{Geo}_1(y, \eta)$ for all $x, y \in G$ and
  $\eta \in \partial \hat{\Gamma}$ (`finite_symmDiff_geoOneSet`,
  `exists_finGenSet_finite_symmDiff_geoOneSet`).
-/

@[expose] public section

open Filter Set
open scoped Pointwise

namespace Papers.arxiv_2212_00236

private lemma ncard_biUnion_finset_le {α ι : Type*} (J : Finset ι)
    (f : ι → Set α) (hf : ∀ i ∈ J, (f i).Finite) :
    (⋃ i ∈ J, f i).ncard ≤ ∑ i ∈ J, (f i).ncard := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs_fin : (⋃ i ∈ s, f i).Finite := s.finite_toSet.biUnion fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    exact (Set.ncard_union_le (f a) (⋃ i ∈ s, f i)).trans
      (Nat.add_le_add_left (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

private lemma dist_start_le_of_mem_geodesic {V : Type*} {Γ : SimpleGraph V} {a b v : V}
    {p : Γ.Walk a b} (hp : p.IsGeodesic) (hv : v ∈ p.support) :
    Γ.dist a v ≤ p.length := by
  obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hv
  have ht_le : t ≤ p.length := by rw [SimpleGraph.Walk.length_support] at ht_lt; omega
  rw [← p.getVert_eq_support_getElem ht_le]
  have h1 := hp.dist_getVert (Nat.zero_le t) ht_le
  rw [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at h1
  omega

/-! ### 1. Closed Word Balls and Osin's Relative Slimness (Theorem 3.0) -/

section WordBallsAndSlimness

variable {G : Type*} [Group G]

/-- The closed ball $B_X^\nu(1) = \{g \in G : d_X(1, g) \le \nu\}$ of radius `ν` around `1` in the
word metric with respect to `X`. -/
def closedWordBall (X : Set G) (ν : ℕ) : Set G :=
  {g : G | Group.signedWordDist X 1 g ≤ ν}

theorem closedWordBall_def (X : Set G) (ν : ℕ) :
    closedWordBall X ν = {g : G | Group.signedWordDist X 1 g ≤ ν} := rfl

@[simp]
theorem mem_closedWordBall_iff {X : Set G} {ν : ℕ} {g : G} :
    g ∈ closedWordBall X ν ↔ Group.signedWordDist X 1 g ≤ ν := Iff.rfl

theorem one_mem_closedWordBall (X : Set G) (ν : ℕ) :
    (1 : G) ∈ closedWordBall X ν := by
  simp [Group.signedWordDist_self]

/-- For any finite generating set `X` of `G`, every closed word ball `closedWordBall X ν` is
finite. -/
theorem finite_closedWordBall {X : Set G} (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤) :
    ∀ ν : ℕ, (closedWordBall X ν).Finite
  | 0 => by
    refine (Set.finite_singleton (1 : G)).subset fun g hg ↦ ?_
    rw [mem_closedWordBall_iff, Group.signedWordDist_one_left, Nat.le_zero] at hg
    exact (Group.signedWordLength_eq_zero_iff hX_gen).mp hg
  | ν + 1 => by
    have hsub : closedWordBall X (ν + 1) ⊆
        closedWordBall X ν ∪ ⋃ s ∈ X ∪ X⁻¹, (· * s) '' closedWordBall X ν := by
      intro g hg
      rw [mem_closedWordBall_iff, Group.signedWordDist_one_left] at hg
      by_cases hle : Group.signedWordLength X g ≤ ν
      · exact Or.inl (by rwa [mem_closedWordBall_iff, Group.signedWordDist_one_left])
      · right
        obtain ⟨l, hl_mem, hl_len, rfl⟩ := Group.exists_list_prod_eq_signedWordLength hX_gen g
        cases hr : l.reverse with
        | nil =>
          have hlnil : l = [] := by simpa using congrArg List.reverse hr
          subst hlnil
          simp [Group.signedWordLength_one] at hle
        | cons s l₀_rev =>
          have hl_eq : l = l₀_rev.reverse ++ [s] := by
            simpa using congrArg List.reverse hr
          simp only [hl_eq, List.length_append, List.length_singleton] at hl_len hle hg
          rw [hl_eq, List.prod_append, List.prod_singleton]
          refine Set.mem_iUnion₂.mpr ⟨s, hl_mem s (by simp [hl_eq]), l₀_rev.reverse.prod, ?_, rfl⟩
          rw [mem_closedWordBall_iff, Group.signedWordDist_one_left]
          have hle₀ := Group.signedWordLength_prod_le (P := X) (l := l₀_rev.reverse)
            fun u hu ↦ hl_mem u (by simp [hl_eq, hu])
          omega
    refine ((finite_closedWordBall hX_fin hX_gen ν).union ?_).subset hsub
    exact (hX_fin.union hX_fin.inv).biUnion fun s _ ↦
      (finite_closedWordBall hX_fin hX_gen ν).image (· * s)

/-- Cardinality $|B_X^\nu(1)|$ of the closed `ν`-ball in the word metric with respect to `X`. -/
noncomputable def wordBallCard (X : Set G) (ν : ℕ) : ℕ :=
  (closedWordBall X ν).ncard

theorem one_le_wordBallCard {X : Set G} (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    (ν : ℕ) :
    1 ≤ wordBallCard X ν :=
  (Set.ncard_pos (finite_closedWordBall hX_fin hX_gen ν)).mpr ⟨1, one_mem_closedWordBall X ν⟩

/-- **Theorem 3.0 (`\label{3.0}`)**: For a finitely generated group `G` hyperbolic relative to a
finite family of subgroups `H` and a finite generating set `X`, there exists `ν : ℕ` such that
every geodesic triangle in the relative Cayley graph `RelCayleyGraph X H` is `ν`-slim in the
word metric `Group.signedWordDist X`. -/
theorem exists_relCayley_word_slim {κ : Type*} {H : κ → Subgroup G}
    (hRH : Group.IsRelativelyHyperbolic G H) {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) :
    ∃ ν : ℕ, ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν :=
  hRH.exists_relCayley_word_slim hX_fin hX_gen

end WordBallsAndSlimness

/-! ### 2. Uniform Slice Bound for Geodesic Ray Bundles (Theorem 3.1) -/

section UniformSliceBound

variable {G : Type*} [Group G] {κ : Type*}

/-- The uniform slice cardinality bound $B = (6\nu + 1) |B_X^\nu(1)|$ from Theorem 3.1. -/
noncomputable def cgrSliceBound (X : Set G) (ν : ℕ) : ℕ :=
  (6 * ν + 1) * wordBallCard X ν

/-- Key thin-triangle step in Theorem 3.1: for any two rays $\gamma_0, \gamma \in
\mathrm{CGR}(x, \eta)$ and any $i \in \mathbb{N}$, there exists $j \in \mathbb{N}$ within
$3\nu$ of $i$ such that $d_X(\gamma(i), \gamma_0(j)) \le \nu$. -/
theorem exists_close_on_cgr_of_word_slim {X : Set G} (hX_gen : Subgroup.closure X = ⊤)
    {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) {γ₀ γ : ℕ → G}
    (hγ₀ : γ₀ ∈ cgrSet hrips x η) (hγ : γ ∈ cgrSet hrips x η) (i : ℕ) :
    ∃ j : ℕ, j ≤ i + 3 * ν ∧ i ≤ j + 3 * ν ∧ Group.signedWordDist X (γ i) (γ₀ j) ≤ ν := by
  let k : ℕ := i + 3 * ν + 1
  have hdk : (RelCayleyGraph X H).dist (γ k) (γ₀ k) ≤ 2 * ν :=
    SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 x hγ hγ₀ k
  let α : (RelCayleyGraph X H).Walk (γ k) (γ₀ k) := hrips.connected.geodesicWalk (γ k) (γ₀ k)
  have hα_geod : α.IsGeodesic := hrips.connected.isGeodesic_geodesicWalk (γ k) (γ₀ k)
  have hα_len : α.length ≤ 2 * ν := by rw [hα_geod]; exact hdk
  let wγ : (RelCayleyGraph X H).Walk x (γ k) :=
    (hγ.1.walk 0 k).copy hγ.2.1 (congrArg γ (Nat.zero_add k))
  let wγ₀ : (RelCayleyGraph X H).Walk x (γ₀ k) :=
    (hγ₀.1.walk 0 k).copy hγ₀.2.1 (congrArg γ₀ (Nat.zero_add k))
  have hwγ_geod : wγ.IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_copy, hγ.1.walk_length,
      ← hγ.2.1, hγ.1.dist_of_le (Nat.zero_le k), Nat.sub_zero]
  have hwγ₀_geod : wγ₀.IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_copy, hγ₀.1.walk_length,
      ← hγ₀.2.1, hγ₀.1.dist_of_le (Nat.zero_le k), Nat.sub_zero]
  have hi_le_k : i ≤ k := by omega
  have hu_mem : γ i ∈ wγ.support := by
    rw [SimpleGraph.Walk.support_copy]
    simpa using hγ.1.mem_support_walk 0 k hi_le_k
  obtain ⟨v, hv_side, hdv_X⟩ := hslim hwγ_geod hα_geod hwγ₀_geod (γ i) hu_mem
  have hdv_rel : (RelCayleyGraph X H).dist (γ i) v ≤ ν :=
    (Group.relCayleyGraph_dist_le_signedWordDist hX_gen H (γ i) v).trans hdv_X
  rcases hv_side with hv_α | hv_γ₀
  · exfalso
    have hdv_γk : (RelCayleyGraph X H).dist v (γ k) ≤ 2 * ν := by
      rw [SimpleGraph.dist_comm]
      exact (dist_start_le_of_mem_geodesic hα_geod hv_α).trans hα_len
    have hd_ik : (RelCayleyGraph X H).dist (γ i) (γ k) = k - i := hγ.1.dist_of_le hi_le_k
    have htri := hrips.connected.dist_triangle (u := γ i) (v := v) (w := γ k)
    omega
  · rw [SimpleGraph.Walk.support_copy] at hv_γ₀
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hv_γ₀
    have hj_le : j ≤ (hγ₀.1.walk 0 k).length := by
      rw [SimpleGraph.Walk.length_support] at hj_lt; omega
    have hj_le_k : j ≤ k := by rwa [hγ₀.1.walk_length] at hj_le
    have hv_eq : γ₀ j = v := by
      have hget := (hγ₀.1.walk 0 k).getVert_eq_support_getElem hj_le
      rw [hγ₀.1.walk_getVert 0 k hj_le_k, Nat.zero_add] at hget
      exact hget.trans hj_eq
    subst hv_eq
    have hdi : (RelCayleyGraph X H).dist (γ i) (γ₀ i) ≤ 2 * ν :=
      SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 x hγ hγ₀ i
    have hd_ji : (RelCayleyGraph X H).dist (γ₀ j) (γ₀ i) ≤ 3 * ν := by
      have htri := hrips.connected.dist_triangle (u := γ₀ j) (v := γ i) (w := γ₀ i)
      rw [SimpleGraph.dist_comm (u := γ₀ j) (v := γ i)] at htri
      omega
    have hdist_nat : (RelCayleyGraph X H).dist (γ₀ j) (γ₀ i) = Nat.dist j i := hγ₀.1 j i
    rw [hdist_nat, Nat.dist_eq_max_sub_min] at hd_ji
    exact ⟨j, by omega, by omega, hdv_X⟩

/-- **Theorem 3.1 (`\label{3.1}`, quantitative slice bound)**: for any finite generating set `X`
with `ν`-word-slim triangles in $\hat{\Gamma}$, every slice
$\{\gamma(i) : \gamma \in \mathrm{CGR}(x, \eta)\}$ is finite and has cardinality at most
$B = (6\nu + 1) |B_X^\nu(1)|$. -/
theorem finite_cgrSlice_and_ncard_le {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) (i : ℕ) :
    {v : G | ∃ γ ∈ cgrSet hrips x η, γ i = v}.Finite ∧
      {v : G | ∃ γ ∈ cgrSet hrips x η, γ i = v}.ncard ≤ cgrSliceBound X ν := by
  let S : Set G := {v : G | ∃ γ ∈ cgrSet hrips x η, γ i = v}
  change S.Finite ∧ S.ncard ≤ cgrSliceBound X ν
  rcases S.eq_empty_or_nonempty with hemp | ⟨v₀, γ₀, hγ₀, hv₀⟩
  · exact ⟨hemp ▸ Set.finite_empty, by simp [hemp]⟩
  · let J : Finset ℕ := Finset.Icc (i - 3 * ν) (i + 3 * ν)
    let U : Set G := ⋃ j ∈ J, (fun w ↦ γ₀ j * w) '' closedWordBall X ν
    have hball_fin : (closedWordBall X ν).Finite := finite_closedWordBall hX_fin hX_gen ν
    have hU_fin : U.Finite := J.finite_toSet.biUnion fun j _ ↦ hball_fin.image _
    have hsub : S ⊆ U := by
      rintro v ⟨γ, hγ, rfl⟩
      obtain ⟨j, hj_hi, hj_lo, hdv⟩ :=
        exists_close_on_cgr_of_word_slim hX_gen hslim hrips x η hγ₀ hγ i
      refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩, (γ₀ j)⁻¹ * γ i, ?_, ?_⟩
      · rw [mem_closedWordBall_iff, Group.signedWordDist_one_left, ← Group.signedWordDist_def,
          Group.signedWordDist_comm]
        exact hdv
      · exact mul_inv_cancel_left (γ₀ j) (γ i)
    have hJ_card : J.card ≤ 6 * ν + 1 := by
      rw [Nat.card_Icc]; omega
    have hU_ncard : U.ncard ≤ cgrSliceBound X ν := by
      calc U.ncard
          ≤ ∑ j ∈ J, ((fun w ↦ γ₀ j * w) '' closedWordBall X ν).ncard :=
            ncard_biUnion_finset_le J _ fun _ _ ↦ hball_fin.image _
        _ = ∑ _j ∈ J, wordBallCard X ν := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact Set.ncard_image_of_injective _ (mul_right_injective (γ₀ j))
        _ = J.card * wordBallCard X ν := by simp
        _ ≤ (6 * ν + 1) * wordBallCard X ν := Nat.mul_le_mul_right _ hJ_card
    exact ⟨hU_fin.subset hsub, (Set.ncard_le_ncard hsub hU_fin).trans hU_ncard⟩

/-- **Theorem 3.1 (`\label{3.1}`)**: If `G` is finitely generated and hyperbolic relative to a
finite collection of subgroups `H`, there exist a finite generating set `X` of `G` and a uniform
constant `B : ℕ` bounding $|\{\gamma(i) : \gamma \in \mathrm{CGR}(x, \eta)\}| \le B$ for every
$x \in G$, $\eta \in \partial \hat{\Gamma}$, and $i \in \mathbb{N}$. -/
theorem exists_finGenSet_cgrSlice_ncard_le {κ : Type*} {H : κ → Subgroup G}
    (hRH : Group.IsRelativelyHyperbolic G H) :
    ∃ (X : Set G) (_ : X.Finite) (_ : Subgroup.closure X = ⊤)
      (ν B : ℕ) (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν),
      ∀ (x : G) (η : RelCayleyBoundary hrips) (i : ℕ),
        {v : G | ∃ γ ∈ cgrSet hrips x η, γ i = v}.Finite ∧
          {v : G | ∃ γ ∈ cgrSet hrips x η, γ i = v}.ncard ≤ B := by
  obtain ⟨X, hX_gen, hX_fin⟩ := Group.fg_iff.mp hRH.fg
  obtain ⟨ν, hslim⟩ := exists_relCayley_word_slim hRH hX_fin hX_gen
  let hrips := Group.isRipsHyperbolicWith_relCayleyGraph_of_word_slim hX_gen hslim
  refine ⟨X, hX_fin, hX_gen, ν, cgrSliceBound X ν, hrips, fun x η i ↦ ?_⟩
  exact finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips x η i

end UniformSliceBound

/-! ### 3. Local Finiteness and Finite Symmetric Difference of Ray Bundles (Theorem 3.4) -/

section LocalFinitenessAndSymmDiff

variable {G : Type*} [Group G] {κ : Type*}

/-- Nonemptiness of $\mathrm{CGR}(x, \eta)$ in the relative Cayley graph. -/
theorem nonempty_cgrSet {X : Set G} (hX_fin : X.Finite) (hX_gen : Subgroup.closure X = ⊤)
    {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x : G)
    (η : RelCayleyBoundary hrips) :
    (cgrSet hrips x η).Nonempty := by
  let _ : MetricSpace G := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic G := hrips.isGromovHyperbolic
  obtain ⟨z, hz, rfl⟩ := η.exists_rep
  let p : ∀ n : ℕ, (RelCayleyGraph X H).Walk x (z n) := fun n ↦ hrips.connected.geodesicWalk x (z n)
  have hp : ∀ n : ℕ, (p n).IsGeodesic := fun n ↦ hrips.connected.isGeodesic_geodesicWalk x (z n)
  refine SimpleGraph.nonempty_cgrSet_of_finite_geodesic_slice hrips 1 x hz rfl p hp fun i ↦ ?_
  let k : ℕ := i + 3 * ν + 1
  obtain ⟨N, hN⟩ := (hz.changeBasepoint x) (k : ℝ)
  refine ⟨N, ?_⟩
  let J : Finset ℕ := Finset.Icc (i - 3 * ν) (i + 3 * ν)
  let U : Set G := ⋃ j ∈ J, (fun w ↦ (p N).getVert j * w) '' closedWordBall X ν
  have hball_fin : (closedWordBall X ν).Finite := finite_closedWordBall hX_fin hX_gen ν
  have hU_fin : U.Finite := J.finite_toSet.biUnion fun j _ ↦ hball_fin.image _
  refine hU_fin.subset ?_
  rintro _ ⟨n, hn, rfl⟩
  have hgp_real := hN n hn N le_rfl
  rw [Metric.gromovProduct_eq, SimpleGraph.Connected.metricSpace_dist_eq,
    SimpleGraph.Connected.metricSpace_dist_eq,
    SimpleGraph.Connected.metricSpace_dist_eq] at hgp_real
  have hgp_nat : 2 * (i + 3 * ν + 1) ≤ (RelCayleyGraph X H).dist x (z n) +
      (RelCayleyGraph X H).dist x (z N) - (RelCayleyGraph X H).dist (z n) (z N) := by
    have h1 : (2 * k : ℝ) ≤ ((RelCayleyGraph X H).dist x (z n) : ℝ) +
        ((RelCayleyGraph X H).dist x (z N) : ℝ) -
        ((RelCayleyGraph X H).dist (z n) (z N) : ℝ) := by linarith
    have htri := hrips.connected.dist_triangle (u := z n) (v := x) (w := z N)
    have htri' := hrips.connected.dist_triangle (u := x) (v := z N) (w := z n)
    rw [SimpleGraph.dist_comm (G := RelCayleyGraph X H) (u := z n) (v := x)] at htri
    rw [SimpleGraph.dist_comm (G := RelCayleyGraph X H) (u := z N) (v := z n)] at htri'
    dsimp only [k] at h1
    exact_mod_cast h1
  have hi_le_pn : i ≤ (p n).length := by
    have htri := hrips.connected.dist_triangle (u := x) (v := z n) (w := z N)
    change (RelCayleyGraph X H).dist x (z N) ≤
      (RelCayleyGraph X H).dist x (z n) + (RelCayleyGraph X H).dist (z n) (z N) at htri
    rw [hp n]; omega
  let q := hrips.connected.geodesicWalk (z n) (z N)
  have hq : q.IsGeodesic := hrips.connected.isGeodesic_geodesicWalk (z n) (z N)
  have hq_len : q.length = (RelCayleyGraph X H).dist (z n) (z N) := hq
  obtain ⟨v, hv_side, hdv_X⟩ :=
    hslim (hp n) hq (hp N) ((p n).getVert i) ((p n).getVert_mem_support i)
  have hdv_rel : (RelCayleyGraph X H).dist ((p n).getVert i) v ≤ ν :=
    (Group.relCayleyGraph_dist_le_signedWordDist hX_gen H _ v).trans hdv_X
  rcases hv_side with hv_q | hv_pN
  · exfalso
    obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hv_q
    have ht_le : t ≤ q.length := by rw [SimpleGraph.Walk.length_support] at ht_lt; omega
    rw [← q.getVert_eq_support_getElem ht_le] at hdv_rel
    have h1 := hq.dist_getVert (Nat.zero_le t) ht_le
    have h2 := hq.dist_getVert ht_le le_rfl
    rw [SimpleGraph.Walk.getVert_zero, Nat.sub_zero,
      SimpleGraph.dist_comm (u := z n) (v := q.getVert t)] at h1
    rw [SimpleGraph.Walk.getVert_length, hq] at h2
    have hdi_x : (RelCayleyGraph X H).dist x ((p n).getVert i) = i := by
      have h := (hp n).dist_getVert (Nat.zero_le i) hi_le_pn
      rwa [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at h
    have hdi_zn : (RelCayleyGraph X H).dist ((p n).getVert i) (z n) =
        (RelCayleyGraph X H).dist x (z n) - i := by
      have h := (hp n).dist_getVert hi_le_pn le_rfl
      rwa [SimpleGraph.Walk.getVert_length, hp n] at h
    have htri1 := hrips.connected.dist_triangle (u := x) (v := (p n).getVert i) (w := q.getVert t)
    have htri2 := hrips.connected.dist_triangle (u := (p n).getVert i) (v := q.getVert t) (w := z n)
    have htri3 := hrips.connected.dist_triangle (u := x) (v := q.getVert t) (w := z N)
    omega
  · obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hv_pN
    have hj_le : j ≤ (p N).length := by rw [SimpleGraph.Walk.length_support] at hj_lt; omega
    have hv_eq : (p N).getVert j = v := (p N).getVert_eq_support_getElem hj_le |>.trans hj_eq
    subst hv_eq
    have hdi_x : (RelCayleyGraph X H).dist x ((p n).getVert i) = i := by
      have h := (hp n).dist_getVert (Nat.zero_le i) hi_le_pn
      rwa [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at h
    have hdj_x : (RelCayleyGraph X H).dist x ((p N).getVert j) = j := by
      have h := (hp N).dist_getVert (Nat.zero_le j) hj_le
      rwa [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] at h
    have htri1 :=
      hrips.connected.dist_triangle (u := x) (v := (p n).getVert i) (w := (p N).getVert j)
    have htri2 :=
      hrips.connected.dist_triangle (u := x) (v := (p N).getVert j) (w := (p n).getVert i)
    rw [SimpleGraph.dist_comm (u := (p N).getVert j) (v := (p n).getVert i)] at htri2
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ((p N).getVert j)⁻¹ * (p n).getVert i, ?_, mul_inv_cancel_left _ _⟩
    rw [mem_closedWordBall_iff, Group.signedWordDist_one_left, ← Group.signedWordDist_def,
      Group.signedWordDist_comm]
    exact hdv_X

/-- Closed balls in $\mathrm{Geo}_0(x, \eta)$ of radius `r` in $\hat{\Gamma}$ are finite with
cardinality at most $(4(r + 2\nu) + 1) B$, where $B = \mathrm{cgrSliceBound}\, X\, \nu$. -/
theorem finite_geoZeroSet_inter_closedBall_and_ncard_le {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (z x : G)
    (η : RelCayleyBoundary hrips) (r : ℕ) :
    {y ∈ geoZeroSet hrips x η | (RelCayleyGraph X H).dist z y ≤ r}.Finite ∧
      {y ∈ geoZeroSet hrips x η | (RelCayleyGraph X H).dist z y ≤ r}.ncard ≤
        (4 * (r + 2 * ν) + 1) * cgrSliceBound X ν := by
  let S : Set G := {y ∈ geoZeroSet hrips x η | (RelCayleyGraph X H).dist z y ≤ r}
  change S.Finite ∧ S.ncard ≤ (4 * (r + 2 * ν) + 1) * cgrSliceBound X ν
  rcases S.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀_geo, hy₀_d⟩
  · exact ⟨hemp ▸ Set.finite_empty, by simp [hemp]⟩
  · obtain ⟨γ₀, hγ₀⟩ := nonempty_cgrSet hX_fin hX_gen hslim hrips x η
    obtain ⟨γ₁, hγ₁, i₀, rfl⟩ := hy₀_geo
    have hi₀_d : (RelCayleyGraph X H).dist z (γ₀ i₀) ≤ r + 2 * ν := by
      have htri := hrips.connected.dist_triangle (u := z) (v := γ₁ i₀) (w := γ₀ i₀)
      have h2ν := SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 x hγ₁ hγ₀ i₀
      omega
    let J : Finset ℕ := Finset.Icc (i₀ - 2 * (r + 2 * ν)) (i₀ + 2 * (r + 2 * ν))
    let U : Set G := ⋃ i ∈ J, {v : G | ∃ γ ∈ cgrSet hrips x η, γ i = v}
    have hU_fin : U.Finite := J.finite_toSet.biUnion fun i _ ↦
      (finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips x η i).1
    have hsub : S ⊆ U := by
      rintro y ⟨⟨γ, hγ, i, rfl⟩, hy_d⟩
      have hi_d : (RelCayleyGraph X H).dist z (γ₀ i) ≤ r + 2 * ν := by
        have htri := hrips.connected.dist_triangle (u := z) (v := γ i) (w := γ₀ i)
        have h2ν := SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips 1 x hγ hγ₀ i
        omega
      have hd_i0i : (RelCayleyGraph X H).dist (γ₀ i₀) (γ₀ i) ≤ 2 * (r + 2 * ν) := by
        have htri := hrips.connected.dist_triangle (u := γ₀ i₀) (v := z) (w := γ₀ i)
        rw [SimpleGraph.dist_comm (u := γ₀ i₀) (v := z)] at htri
        omega
      have hdi0 := hγ₀.1 i₀ i
      rw [hdi0, Nat.dist_eq_max_sub_min] at hd_i0i
      rcases le_total i₀ i with hle | hle
      · rw [max_eq_right hle, min_eq_left hle] at hd_i0i
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, γ, hγ, rfl⟩
      · rw [max_eq_left hle, min_eq_right hle] at hd_i0i
        exact Set.mem_iUnion₂.mpr
          ⟨i, Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (by omega),
            Nat.le_add_right_of_le hle⟩, γ, hγ, rfl⟩
    have hJ_card : J.card ≤ 4 * (r + 2 * ν) + 1 := by
      dsimp only [J]
      rw [Nat.card_Icc]
      rcases le_or_gt (2 * (r + 2 * ν)) i₀ with hle | hlt
      · have hsub1 : 4 * (r + 2 * ν) + 1 + (i₀ - 2 * (r + 2 * ν)) =
            i₀ + 2 * (r + 2 * ν) + 1 := by omega
        exact le_of_eq (Nat.sub_eq_of_eq_add hsub1.symm)
      · rw [Nat.sub_eq_zero_of_le (le_of_lt hlt), Nat.sub_zero]
        omega
    have hU_ncard : U.ncard ≤ (4 * (r + 2 * ν) + 1) * cgrSliceBound X ν := by
      calc U.ncard
          ≤ ∑ i ∈ J, {v : G | ∃ γ ∈ cgrSet hrips x η, γ i = v}.ncard :=
            ncard_biUnion_finset_le J _ fun i _ ↦
              (finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips x η i).1
        _ ≤ ∑ _i ∈ J, cgrSliceBound X ν :=
            Finset.sum_le_sum fun i _ ↦
              (finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips x η i).2
        _ = J.card * cgrSliceBound X ν := by simp
        _ ≤ (4 * (r + 2 * ν) + 1) * cgrSliceBound X ν := Nat.mul_le_mul_right _ hJ_card
    exact ⟨hU_fin.subset hsub, (Set.ncard_le_ncard hsub hU_fin).trans hU_ncard⟩

/-- Closed balls in $\mathrm{Geo}_1(x, \eta)$ of radius `r` in $\hat{\Gamma}$ are finite. -/
theorem finite_geoOneSet_inter_closedBall {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (z x : G)
    (η : RelCayleyBoundary hrips) (r : ℕ) :
    {y ∈ geoOneSet hrips x η | (RelCayleyGraph X H).dist z y ≤ r}.Finite := by
  refine
    (finite_geoZeroSet_inter_closedBall_and_ncard_le hX_fin hX_gen hslim hrips z x η r).1.subset
      fun y ⟨hy1, hyr⟩ ↦ ⟨?_, hyr⟩
  exact SimpleGraph.modifiedGeodesicRayBundle_subset_geodesicRayBundle hrips 1 x η hy1

/-- **Theorem 3.4 (`\label{3.4}`)**: for any finite generating set `X` with `ν`-word-slim
triangles in $\hat{\Gamma}$, any $x, y \in G$, and any $\eta \in \partial \hat{\Gamma}$, the
symmetric difference $\mathrm{Geo}_1(x, \eta) \triangle \mathrm{Geo}_1(y, \eta)$ is finite. -/
theorem finite_symmDiff_geoOneSet {X : Set G} (hX_fin : X.Finite)
    (hX_gen : Subgroup.closure X = ⊤) {H : κ → Subgroup G} {ν : ℕ}
    (hslim : ∀ ⦃a b c : G⦄ ⦃p : (RelCayleyGraph X H).Walk a b⦄
      ⦃q : (RelCayleyGraph X H).Walk b c⦄ ⦃r : (RelCayleyGraph X H).Walk a c⦄,
      p.IsGeodesic → q.IsGeodesic → r.IsGeodesic →
      ∀ u ∈ p.support, ∃ v : G, (v ∈ q.support ∨ v ∈ r.support) ∧
        Group.signedWordDist X u v ≤ ν)
    (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν) (x y : G)
    (η : RelCayleyBoundary hrips) :
    (symmDiff (geoOneSet hrips x η) (geoOneSet hrips y η)).Finite := by
  rw [geoOneSet_def, geoOneSet_def]
  exact SimpleGraph.finite_symmDiff_modifiedGeodesicRayBundle hrips 1 x y η
    fun z i ↦ by
      obtain ⟨hfin, hle⟩ := finite_cgrSlice_and_ncard_le hX_fin hX_gen hslim hrips z η i
      rw [← cgrSet_def, ← hfin.cast_ncard_eq]
      exact ENat.natCast_le_natCast.mpr hle

/-- **Theorem 3.4 (`\label{3.4}`, existential form)**: if `G` is finitely generated and hyperbolic
relative to a finite collection of subgroups `H`, then there exists a finite generating set `X`
of `G` such that $\mathrm{Geo}_1(x, \eta) \triangle \mathrm{Geo}_1(y, \eta)$ is finite for all
$x, y \in G$ and $\eta \in \partial \hat{\Gamma}$. -/
theorem exists_finGenSet_finite_symmDiff_geoOneSet {κ : Type*} {H : κ → Subgroup G}
    (hRH : Group.IsRelativelyHyperbolic G H) :
    ∃ (X : Set G) (_ : X.Finite) (_ : Subgroup.closure X = ⊤)
      (ν : ℕ) (hrips : (RelCayleyGraph X H).IsRipsHyperbolicWith ν),
      ∀ (x y : G) (η : RelCayleyBoundary hrips),
        (symmDiff (geoOneSet hrips x η) (geoOneSet hrips y η)).Finite := by
  obtain ⟨X, hX_gen, hX_fin⟩ := Group.fg_iff.mp hRH.fg
  obtain ⟨ν, hslim⟩ := exists_relCayley_word_slim hRH hX_fin hX_gen
  let hrips := Group.isRipsHyperbolicWith_relCayleyGraph_of_word_slim hX_gen hslim
  exact ⟨X, hX_fin, hX_gen, ν, hrips,
    fun x y η ↦ finite_symmDiff_geoOneSet hX_fin hX_gen hslim hrips x y η⟩

end LocalFinitenessAndSymmDiff

end Papers.arxiv_2212_00236
