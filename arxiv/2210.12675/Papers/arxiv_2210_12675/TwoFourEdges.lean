module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Sandi Klavzar, R. Prabha,
   Andrew Arokiaraj, "The geodesic cover problem for butterfly networks", arXiv:2210.12675v3,
   https://arxiv.org/abs/2210.12675, DOI: https://doi.org/10.46298/fi.10201. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_12675.Preliminaries

/-!
# `(2, 4)`-Edges, Edge Geodesic Lower Bound, and Antipodal Isometry Criterion

Formalization of the `(2, 4)`-edge count, the `≤ 4` geodesic `(2, 4)`-edge bound, the `2 ^ r`
edge geodesic lower bound, and the antipodal isometry criterion from Section 4 of Paul Manuel,
Sandi Klavžar, R. Prabha, and Andrew Arokiaraj,
*The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0):

1. **`(2, 4)`-edges and exact count**: `IsTwoFourEdge`, `isTwoFourEdge_iff_boundary_level`,
   `card_twoFourEdges_eq` (`2 ^ (r + 2)`), and sharpness at `r = 1` (`twoFourEdges_empty_one`).
2. **Geodesic `(2, 4)`-edge bound and lower bound**: `card_twoFourEdges_walk_le_four` (`≤ 4`),
   `two_pow_le_edgeGeodesicCoverNum`, `two_pow_le_edgeGeodesicPartitionNum`, and sharpness witness
   `butterflyGraph_three_four_twoFourEdges_walk_witness`.
3. **Antipodal isometry criterion**: `isIsometricCycle_of_antipodal_dist` for even-length simple
   cycles.

## Main declarations

* `IsTwoFourEdge`, `isTwoFourEdge_def`, `isTwoFourEdge_iff`, `instDecidablePredIsTwoFourEdge`,
  `isTwoFourEdge_iff_boundary_level`, `card_twoFourEdges_eq`, `not_isTwoFourEdge_one`,
  `twoFourEdges_empty_one`.
* `card_twoFourEdges_walk_le_four`, `two_pow_le_edgeGeodesicCoverNum`,
  `two_pow_le_edgeGeodesicPartitionNum`, `butterflyGraph_three_four_twoFourEdges_walk_witness`.
* `isIsometricCycle_of_antipodal_dist`.

## Source correspondence

Formalizes the `(2, 4)`-edge lower-bound ingredients in  and
 of `geodesic_cover_problem.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. `(2, 4)`-Edges of `butterflyGraph r` and Their Exact Count -/

section TwoFourEdges

/-- An edge `e` of `butterflyGraph r` is a **`(2, 4)`-edge** if its endpoints have degrees
`2` and `4` (as an unordered pair `{2, 4}`). -/
def IsTwoFourEdge (r : ℕ) (e : Sym2 (Fin (r + 1) × (Fin r → Bool))) : Prop :=
  e ∈ (butterflyGraph r).edgeSet ∧ Sym2.lift
    ⟨fun u v ↦ ({(butterflyGraph r).degree u, (butterflyGraph r).degree v} : Finset ℕ) = {2, 4},
      fun _ _ ↦ propext (by simp [Finset.pair_comm])⟩ e

/-- Definitional expansion of `IsTwoFourEdge`. -/
theorem isTwoFourEdge_def (r : ℕ) (e : Sym2 (Fin (r + 1) × (Fin r → Bool))) :
    IsTwoFourEdge r e = (e ∈ (butterflyGraph r).edgeSet ∧ Sym2.lift
      ⟨fun u v ↦
        ({(butterflyGraph r).degree u, (butterflyGraph r).degree v} : Finset ℕ) = {2, 4},
        fun _ _ ↦ propext (by simp [Finset.pair_comm])⟩ e) := by rfl

/-- Characterization of `IsTwoFourEdge r s(u, v)` on unordered pairs. -/
@[simp, grind =]
theorem isTwoFourEdge_iff (r : ℕ) (u v : Fin (r + 1) × (Fin r → Bool)) :
    IsTwoFourEdge r s(u, v) ↔ (butterflyGraph r).Adj u v ∧
      ({(butterflyGraph r).degree u, (butterflyGraph r).degree v} : Finset ℕ) = {2, 4} := Iff.rfl

/-- Decidability instance for `IsTwoFourEdge r`. -/
instance instDecidablePredIsTwoFourEdge (r : ℕ) : DecidablePred (IsTwoFourEdge r) :=
  fun e ↦ e.recOnSubsingleton fun u v ↦ decidable_of_iff ((butterflyGraph r).Adj u v ∧
    ({(butterflyGraph r).degree u, (butterflyGraph r).degree v} : Finset ℕ) = {2, 4})
    (isTwoFourEdge_iff r u v).symm

/-- Every `IsTwoFourEdge r e` lies in `(butterflyGraph r).edgeSet`. -/
theorem mem_edgeSet_of_isTwoFourEdge {r : ℕ} {e : Sym2 (Fin (r + 1) × (Fin r → Bool))}
    (he : IsTwoFourEdge r e) : e ∈ (butterflyGraph r).edgeSet :=
  (isTwoFourEdge_def r e ▸ he).1

private lemma degree_four_of_adj_boundary {r : ℕ} (hr : 2 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (hadj : (butterflyGraph r).Adj u v)
    (hu : u.1.1 = 0 ∨ u.1.1 = r) : (butterflyGraph r).degree v = 4 := by
  have hdiff : v.1.1 = u.1.1 + 1 ∨ u.1.1 = v.1.1 + 1 := by
    rcases butterflyGraph_adj_iff.mp hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hv_le : v.1.1 ≤ r := Nat.le_of_lt_succ v.1.isLt
  exact degree_butterflyGraph_internal (by omega) (by omega) v.2

/-- For `2 ≤ r`, an edge `s(u, v)` of `butterflyGraph r` is a `(2, 4)`-edge if and only if it is
an edge of `butterflyGraph r` and at least one endpoint lies at level `0` or level `r`. -/
theorem isTwoFourEdge_iff_boundary_level {r : ℕ} (hr : 2 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} : IsTwoFourEdge r s(u, v) ↔
      (butterflyGraph r).Adj u v ∧ (u.1.1 = 0 ∨ u.1.1 = r ∨ v.1.1 = 0 ∨ v.1.1 = r) := by
  rw [isTwoFourEdge_iff]
  refine ⟨fun ⟨hadj, hset⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, hlev⟩ ↦ ⟨hadj, ?_⟩⟩
  · have h2mem : (2 : ℕ) ∈
        ({(butterflyGraph r).degree u, (butterflyGraph r).degree v} : Finset ℕ) :=
      hset ▸ Finset.mem_insert_self 2 {4}
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2mem
    rcases h2mem with hdu | hdv
    · rcases (degree_butterflyGraph_eq_two_iff hr u).mp hdu.symm with h | h <;>
        [exact Or.inl h; exact Or.inr (Or.inl h)]
    · rcases (degree_butterflyGraph_eq_two_iff hr v).mp hdv.symm with h | h <;>
        [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
  · rcases hlev with h | h | h | h
    · rw [(degree_butterflyGraph_eq_two_iff hr u).mpr (Or.inl h),
        degree_four_of_adj_boundary hr hadj (Or.inl h)]
    · rw [(degree_butterflyGraph_eq_two_iff hr u).mpr (Or.inr h),
        degree_four_of_adj_boundary hr hadj (Or.inr h)]
    · rw [degree_four_of_adj_boundary hr hadj.symm (Or.inl h),
        (degree_butterflyGraph_eq_two_iff hr v).mpr (Or.inl h), Finset.pair_comm]
    · rw [degree_four_of_adj_boundary hr hadj.symm (Or.inr h),
        (degree_butterflyGraph_eq_two_iff hr v).mpr (Or.inr h), Finset.pair_comm]

/-- For `2 ≤ r`, the exact number of `(2, 4)`-edges in `butterflyGraph r` is `2 ^ (r + 2)`. -/
theorem card_twoFourEdges_eq (r : ℕ) (hr : 2 ≤ r) :
    (Finset.univ.filter (IsTwoFourEdge r)).card = 2 ^ (r + 2) := by
  classical
  let B : Finset (Fin (r + 1) × (Fin r → Bool)) := Finset.univ.filter fun v ↦ v.1.1 = 0 ∨ v.1.1 = r
  have hB_card : B.card = 2 ^ (r + 1) := by
    let B₀ := Finset.univ.image fun s : Fin r → Bool ↦ ((0 : Fin (r + 1)), s)
    let B₁ := Finset.univ.image fun s : Fin r → Bool ↦ (Fin.last r, s)
    have hB_eq : B = B₀ ∪ B₁ := by
      ext v; simp only [B, B₀, B₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl ⟨v.2, Prod.ext (Fin.ext h0.symm) rfl⟩)
          (fun hr' ↦ Or.inr ⟨v.2, Prod.ext (Fin.ext hr'.symm) rfl⟩),
        by rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> simp⟩
    have hdisj : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun v hv0 hvr ↦ by
      simp only [B₀, B₁, Finset.mem_image, Finset.mem_univ, true_and] at hv0 hvr
      obtain ⟨_, rfl⟩ := hv0; obtain ⟨_, hs₂⟩ := hvr
      have h1 := congrArg (fun x ↦ x.1.1) hs₂; dsimp at h1; omega
    rw [hB_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; ring
  have hE_eq : Finset.univ.filter (IsTwoFourEdge r) =
      B.biUnion fun v ↦ (butterflyGraph r).incidenceFinset v := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        mem_incidenceFinset, mk'_mem_incidenceSet_iff, B, isTwoFourEdge_iff_boundary_level hr]
      refine ⟨fun ⟨hadj, h⟩ ↦ ?_, fun ⟨v, hv, hadj, hve⟩ ↦ ?_⟩
      · rcases h with h | h | h | h <;> [exact ⟨x, Or.inl h, hadj, Or.inl rfl⟩;
          exact ⟨x, Or.inr h, hadj, Or.inl rfl⟩; exact ⟨y, Or.inl h, hadj, Or.inr rfl⟩;
          exact ⟨y, Or.inr h, hadj, Or.inr rfl⟩]
      · rcases hv with h | h <;> rcases hve with rfl | rfl <;> [exact ⟨hadj, Or.inl h⟩;
          exact ⟨hadj, Or.inr (Or.inr (Or.inl h))⟩; exact ⟨hadj, Or.inr (Or.inl h)⟩;
          exact ⟨hadj, Or.inr (Or.inr (Or.inr h))⟩]
  have hinc_disj :
      (B : Set _).PairwiseDisjoint (fun v ↦ (butterflyGraph r).incidenceFinset v) := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint ((butterflyGraph r).incidenceFinset v₁) ((butterflyGraph r).incidenceFinset v₂)
    rw [Finset.disjoint_left]; intro e he₁ he₂; rw [mem_incidenceFinset] at he₁ he₂
    have hadj : (butterflyGraph r).Adj v₁ v₂ := by
      have hadj' := he₁.1; rwa [Sym2.eq_of_ne_mem hne he₁.2 he₂.2
        (Sym2.mem_mk_left v₁ v₂) (Sym2.mem_mk_right v₁ v₂), mem_edgeSet] at hadj'
    have hdiff : v₂.1.1 = v₁.1.1 + 1 ∨ v₁.1.1 = v₂.1.1 + 1 := by
      rcases butterflyGraph_adj_iff.mp hadj with ⟨h, _⟩ | ⟨h, _⟩ <;>
        [exact Or.inl h; exact Or.inr h]
    have hv₁B := (Finset.mem_filter.mp hv₁).2; have hv₂B := (Finset.mem_filter.mp hv₂).2; omega
  rw [hE_eq, Finset.card_biUnion hinc_disj]
  have hdeg : ∀ v ∈ B, ((butterflyGraph r).incidenceFinset v).card = 2 := fun v hv ↦ by
    rw [card_incidenceFinset_eq_degree, degree_butterflyGraph_eq_two_iff hr v]
    exact (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, hB_card]; ring

/-- Sharpness at `r = 1`: no edge of `butterflyGraph 1` is a `(2, 4)`-edge, because every vertex
of `butterflyGraph 1` has degree `2`. -/
theorem not_isTwoFourEdge_one (e : Sym2 (Fin 2 × (Fin 1 → Bool))) : ¬ IsTwoFourEdge 1 e := by
  induction e using Sym2.ind with | _ u v =>
    rw [isTwoFourEdge_iff]; rintro ⟨_, hset⟩
    have hdeg : ∀ w : Fin 2 × (Fin 1 → Bool), (butterflyGraph 1).degree w = 2 := fun w ↦ by
      rcases (by omega : w.1.1 = 0 ∨ w.1.1 = 1) with h0 | h1
      · exact (Prod.ext (Fin.ext h0) rfl : w = (0, w.2)) ▸ degree_butterflyGraph_zero le_rfl w.2
      · exact (Prod.ext (Fin.ext h1) rfl : w = (Fin.last 1, w.2)) ▸
          degree_butterflyGraph_last le_rfl w.2
    rw [hdeg u, hdeg v] at hset
    have h4 : (4 : ℕ) ∈ ({2, 2} : Finset ℕ) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 4)
    simp at h4

/-- At `r = 1`, the `Finset` of `(2, 4)`-edges in `butterflyGraph 1` is empty. -/
theorem twoFourEdges_empty_one : Finset.univ.filter (IsTwoFourEdge 1) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun e _ ↦ not_isTwoFourEdge_one e

end TwoFourEdges

/-! ### 2. Geodesic `(2, 4)`-Edge Bound and Lower Bound on `edgeGeodesicCoverNum` -/

section GeodesicLowerBound

private lemma card_filter_start_mem_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.edges.toFinset.filter fun e ↦ u ∈ e).card ≤ 1 := by
  have hsub : p.edges.toFinset.filter (fun e ↦ u ∈ e) ⊆ {s(u, p.snd)} := fun e he ↦ by
    rw [Finset.mem_filter, List.mem_toFinset] at he
    have heq : s(u, Sym2.Mem.other he.2) = e := Sym2.other_spec he.2
    have hother : Sym2.Mem.other he.2 = p.snd := hp.eq_snd_of_mem_edges (heq.symm ▸ he.1)
    rw [Finset.mem_singleton, ← heq, hother]
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

private lemma card_filter_end_mem_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.edges.toFinset.filter fun e ↦ v ∈ e).card ≤ 1 := by
  have hrev : p.edges.toFinset = p.reverse.edges.toFinset := by ext e; simp [Walk.edges_reverse]
  rw [hrev]; exact card_filter_start_mem_le_one hp.reverse

private lemma card_filter_mem_le_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (w : V) :
    (p.edges.toFinset.filter fun e ↦ w ∈ e).card ≤ 2 := by
  by_cases hw : w ∈ p.support
  · obtain ⟨q, r, hq, hr, rfl⟩ := hp.mem_support_iff_exists_append.mp hw
    have hsub : (q.append r).edges.toFinset.filter (fun e ↦ w ∈ e) ⊆
        (q.edges.toFinset.filter fun e ↦ w ∈ e) ∪
          (r.edges.toFinset.filter fun e ↦ w ∈ e) := fun e he ↦ by
      rw [Finset.mem_filter, List.mem_toFinset, Walk.edges_append, List.mem_append] at he
      rw [Finset.mem_union]; exact he.1.elim
        (fun h ↦ Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h, he.2⟩))
        (fun h ↦ Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h, he.2⟩))
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add (card_filter_end_mem_le_one hq) (card_filter_start_mem_le_one hr)))
  · have hempty : p.edges.toFinset.filter (fun e ↦ w ∈ e) = ∅ := Finset.filter_eq_empty_iff.mpr
      fun e he hwe ↦ hw (Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨e, List.mem_toFinset.mp he, hwe⟩))
    rw [hempty, Finset.card_empty]; omega

/-- Any geodesic walk in `butterflyGraph r` (`2 ≤ r`) contains at most `4` `(2, 4)`-edges. -/
theorem card_twoFourEdges_walk_le_four (r : ℕ) (hr : 2 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u v} (hp : p.IsGeodesic) :
    (p.edges.toFinset.filter (IsTwoFourEdge r)).card ≤ 4 := by
  classical
  let D : Finset (Fin (r + 1) × (Fin r → Bool)) :=
    {w ∈ p.support.toFinset | (butterflyGraph r).degree w = 2}
  let inc := fun w : Fin (r + 1) × (Fin r → Bool) ↦ p.edges.toFinset.filter fun e ↦ w ∈ e
  have hsub : p.edges.toFinset.filter (IsTwoFourEdge r) ⊆ D.biUnion inc := by
    intro e he; rw [Finset.mem_filter, List.mem_toFinset] at he
    induction e using Sym2.ind with | _ x y =>
      have h24 := (isTwoFourEdge_iff_boundary_level hr).mp he.2
      have hmem : ∀ z, z ∈ s(x, y) → (z.1.1 = 0 ∨ z.1.1 = r) → s(x, y) ∈ D.biUnion inc :=
        fun z hz hzb ↦ Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
            (Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨s(x, y), he.1, hz⟩)),
          (degree_butterflyGraph_eq_two_iff hr z).mpr hzb⟩,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he.1, hz⟩⟩
      rcases h24.2 with h | h | h | h <;> [exact hmem x (Sym2.mem_mk_left x y) (Or.inl h);
        exact hmem x (Sym2.mem_mk_left x y) (Or.inr h);
        exact hmem y (Sym2.mem_mk_right x y) (Or.inl h);
        exact hmem y (Sym2.mem_mk_right x y) (Or.inr h)]
  have hle_sum : (p.edges.toFinset.filter (IsTwoFourEdge r)).card ≤ ∑ w ∈ D, (inc w).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hD_le : D.card ≤ 3 := card_degree_two_mem_support_le_three hp
  by_cases hD2 : D.card ≤ 2
  · have hsum : ∑ w ∈ D, (inc w).card ≤ D.card * 2 :=
      (Finset.sum_le_sum fun w _ ↦ card_filter_mem_le_two hp.isPath w).trans_eq (by simp)
    omega
  · have hD3 : 3 ≤ D.card := by omega
    obtain ⟨_, huv, _⟩ := endpoints_same_boundary_of_three_degree_two hp hD3
    obtain ⟨hdu, hdv, _⟩ := endpoints_degree_two_and_isMaximalGeodesic_of_three_degree_two hp hD3
    have hpair_sub : ({u, v} : Finset _) ⊆ D := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support, hdu⟩
      · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p.end_mem_support, hdv⟩
    have hsplit : ∑ w ∈ D, (inc w).card =
        (∑ w ∈ D \ {u, v}, (inc w).card) + (inc u).card + (inc v).card := by
      rw [← Finset.sum_sdiff hpair_sub, Finset.sum_pair huv, add_assoc]
    have hsdiff_card : (D \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair huv]; omega
    have hrem_sum : ∑ w ∈ D \ {u, v}, (inc w).card ≤ 2 :=
      (Finset.sum_le_sum fun w _ ↦ card_filter_mem_le_two hp.isPath w).trans_eq
        (by simp [hsdiff_card])
    have hu_le : (inc u).card ≤ 1 := card_filter_start_mem_le_one hp.isPath
    have hv_le : (inc v).card ≤ 1 := card_filter_end_mem_le_one hp.isPath
    omega

/-- Lower bound on the edge geodesic cover number: for `2 ≤ r`,
`2 ^ r ≤ (butterflyGraph r).edgeGeodesicCoverNum`. -/
theorem two_pow_le_edgeGeodesicCoverNum (r : ℕ) (hr : 2 ≤ r) :
    2 ^ r ≤ (butterflyGraph r).edgeGeodesicCoverNum := by
  classical
  refine le_edgeGeodesicCoverNum (butterflyGraph r) fun 𝒞 h𝒞 ↦ ?_
  let E24 : Finset (Sym2 (Fin (r + 1) × (Fin r → Bool))) := Finset.univ.filter (IsTwoFourEdge r)
  have hsub : E24 ⊆ 𝒞.biUnion fun p ↦ p.2.2.edges.toFinset.filter (IsTwoFourEdge r) := fun e he ↦ by
    have he24 : IsTwoFourEdge r e := (Finset.mem_filter.mp he).2
    obtain ⟨p, hp, hep⟩ := h𝒞.2 e (mem_edgeSet_of_isTwoFourEdge he24)
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hep, he24⟩⟩
  have hsum : E24.card ≤ 4 * 𝒞.card :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun p hp ↦ card_twoFourEdges_walk_le_four r hr (h𝒞.1 p hp)).trans_eq
        (by simp [mul_comm])))
  have hE24 : E24.card = 2 ^ (r + 2) := card_twoFourEdges_eq r hr
  have hpow : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
  omega

/-- Lower bound on the edge geodesic partition number: for `2 ≤ r`,
`2 ^ r ≤ (butterflyGraph r).edgeGeodesicPartitionNum`. -/
theorem two_pow_le_edgeGeodesicPartitionNum (r : ℕ) (hr : 2 ≤ r) :
    2 ^ r ≤ (butterflyGraph r).edgeGeodesicPartitionNum :=
  (two_pow_le_edgeGeodesicCoverNum r hr).trans
    (edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum (butterflyGraph r))

private lemma crossWalk_edge_mem {r : ℕ} (s t : Fin r → Bool) {k : ℕ} (hk : k < r)
    {u v : Fin (r + 1) × (Fin r → Bool)}
    (hu : u = (⟨k, Nat.lt_succ_of_le hk.le⟩, fun i ↦ if i.1 < k then t i else s i))
    (hv : v = (⟨k + 1, Nat.lt_succ_of_le hk⟩, fun i ↦ if i.1 < k + 1 then t i else s i)) :
    s(u, v) ∈ (butterflyCrossWalk s t).edges := by
  subst hu; subst hv
  rw [← getVert_butterflyCrossWalk s t hk.le, ← getVert_butterflyCrossWalk s t hk]
  exact (Walk.mk_mem_edges_iff_exists _).mpr ⟨k, by simp [hk], rfl⟩

/-- **Sharpness witness for the `≤ 4` geodesic `(2, 4)`-edge bound**: the concatenated cross-walk
in `butterflyGraph 3` from `(0, 000)` through `(Fin.last 3, 000)` to `(0, 001)` is a geodesic
containing exactly `4` `(2, 4)`-edges. -/
theorem butterflyGraph_three_four_twoFourEdges_walk_witness :
    let s : Fin 3 → Bool := fun _ ↦ false
    let t : Fin 3 → Bool := fun i ↦ decide (i.1 = 2)
    let p : (butterflyGraph 3).Walk (0, s) (0, t) :=
      (butterflyCrossWalk s s).append (butterflyCrossWalk t s).reverse
    p.IsGeodesic ∧ (p.edges.toFinset.filter (IsTwoFourEdge 3)).card = 4 := by
  classical
  let s : Fin 3 → Bool := fun _ ↦ false; let t : Fin 3 → Bool := fun i ↦ decide (i.1 = 2)
  let p : (butterflyGraph 3).Walk (0, s) (0, t) :=
    (butterflyCrossWalk s s).append (butterflyCrossWalk t s).reverse
  have hp : p.IsGeodesic := butterflyGraph_three_maximal_geodesic_three_degree_two_witness.1
  let e1 : Sym2 (Fin 4 × (Fin 3 → Bool)) := s((0, s), (⟨1, by decide⟩, s))
  let e2 : Sym2 (Fin 4 × (Fin 3 → Bool)) := s((⟨2, by decide⟩, s), (Fin.last 3, s))
  let e3 : Sym2 (Fin 4 × (Fin 3 → Bool)) := s((Fin.last 3, s), (⟨2, by decide⟩, t))
  let e4 : Sym2 (Fin 4 × (Fin 3 → Bool)) := s((⟨1, by decide⟩, t), (0, t))
  have hsub : ({e1, e2, e3, e4} : Finset (Sym2 (Fin 4 × (Fin 3 → Bool)))) ⊆
      p.edges.toFinset.filter (IsTwoFourEdge 3) := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    have hmem : e ∈ p.edges := by
      rcases he with rfl | rfl | rfl | rfl
      · exact Walk.edges_append _ _ ▸ List.mem_append_left _ (crossWalk_edge_mem s s (k := 0)
          (by decide) (Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl))
          (Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp [s])))
      · exact Walk.edges_append _ _ ▸ List.mem_append_left _ (crossWalk_edge_mem s s (k := 2)
          (by decide) (Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp [s]))
          (Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp [s])))
      · have hm : s((⟨2, by decide⟩, t), (Fin.last 3, s)) ∈ (butterflyCrossWalk t s).edges :=
          crossWalk_edge_mem t s (k := 2) (by decide)
            (Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl))
            (Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl))
        rw [Sym2.eq_swap] at hm; exact Walk.edges_append _ _ ▸
          List.mem_append_right _ (Walk.edges_reverse _ ▸ List.mem_reverse.mpr hm)
      · have hm : s((0, t), (⟨1, by decide⟩, t)) ∈ (butterflyCrossWalk t s).edges :=
          crossWalk_edge_mem t s (k := 0) (by decide)
            (Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl))
            (Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl))
        rw [Sym2.eq_swap] at hm; exact Walk.edges_append _ _ ▸
          List.mem_append_right _ (Walk.edges_reverse _ ▸ List.mem_reverse.mpr hm)
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, ?_⟩
    rcases he with rfl | rfl | rfl | rfl
    · exact (isTwoFourEdge_iff_boundary_level (r := 3) (by decide)).mpr ⟨by decide, Or.inl rfl⟩
    · exact (isTwoFourEdge_iff_boundary_level (r := 3) (by decide)).mpr
        ⟨by decide, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact (isTwoFourEdge_iff_boundary_level (r := 3) (by decide)).mpr
        ⟨by decide, Or.inr (Or.inl rfl)⟩
    · exact (isTwoFourEdge_iff_boundary_level (r := 3) (by decide)).mpr
        ⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩
  have hcard4 : ({e1, e2, e3, e4} : Finset (Sym2 (Fin 4 × (Fin 3 → Bool)))).card = 4 := by decide
  exact ⟨hp, le_antisymm (card_twoFourEdges_walk_le_four 3 (by decide) hp)
    (hcard4 ▸ Finset.card_le_card hsub)⟩

end GeodesicLowerBound

/-! ### 3. Antipodal Isometry Criterion -/

section AntipodalIsometry

private lemma dist_getVert_le_sub {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) ≤ j - i :=
  (dist_le (((p.drop i).take (j - i)).copy rfl
    (by rw [Walk.drop_getVert, Nat.add_sub_of_le hij]))).trans_eq
    (by simp only [Walk.length_copy, Walk.take_length, Walk.drop_length]; omega)

private lemma dist_getVert_le_length_sub {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ c.length) :
    G.dist (c.getVert i) (c.getVert j) ≤ c.length - (j - i) := by
  rw [SimpleGraph.dist_comm]
  exact (dist_le ((c.drop j).append (c.take i))).trans_eq
    (by simp only [Walk.length_append, Walk.drop_length, Walk.take_length]; omega)

private lemma reachable_getVert {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (a b : ℕ) : G.Reachable (p.getVert a) (p.getVert b) :=
  (Reachable.symm ⟨p.take a⟩).trans ⟨p.take b⟩

/-- **Antipodal isometry criterion**: a simple cycle `c : G.Walk u u` of even length `2 * d` is an
isometric cycle whenever every antipodal pair `(c.getVert i, c.getVert (i + d))` (`i < d`) has
graph distance at least `d`. -/
theorem isIsometricCycle_of_antipodal_dist {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {d : ℕ} (hlen : c.length = 2 * d)
    (hant : ∀ i < d, d ≤ G.dist (c.getVert i) (c.getVert (i + d))) :
    c.IsIsometricCycle := by
  rw [Walk.isIsometricCycle_iff]; refine ⟨hc, fun i j hij hj ↦ ?_⟩
  have hup := le_min (dist_getVert_le_sub c hij hj) (dist_getVert_le_length_sub c hij hj)
  have hlow : min (j - i) (c.length - (j - i)) ≤ G.dist (c.getVert i) (c.getVert j) := by
    have hd_pos : 0 < d := by have := hc.three_le_length; omega
    by_cases hid : i < d
    · have ha := hant i hid
      have htri := (reachable_getVert c i j).dist_triangle_left (c.getVert (i + d))
      by_cases hjid : j ≤ i + d
      · have h1 := dist_getVert_le_sub c hjid (by omega)
        rw [show min (j - i) (c.length - (j - i)) = j - i by omega]; omega
      · have h1 := dist_getVert_le_sub c (by omega : i + d ≤ j) hj
        rw [SimpleGraph.dist_comm (u := c.getVert (i + d))] at h1
        rw [show min (j - i) (c.length - (j - i)) = c.length - (j - i) by omega]; omega
    · rw [show min (j - i) (c.length - (j - i)) = j - i by omega]
      by_cases hj2 : j < 2 * d
      · have ha := hant (j - d) (by omega); rw [show j - d + d = j by omega] at ha
        have h1 := dist_getVert_le_sub c (by omega : j - d ≤ i) (by omega)
        have htri := (reachable_getVert c (j - d) i).dist_triangle_left (c.getVert j); omega
      · have hend : c.getVert c.length = c.getVert 0 := by simp
        rw [show j = c.length by omega, hend]; have ha := hant 0 hd_pos; rw [Nat.zero_add] at ha
        have h1 := dist_getVert_le_sub c (by omega : d ≤ i) (by omega)
        have htri := (reachable_getVert c 0 i).dist_triangle_left (c.getVert d)
        rw [SimpleGraph.dist_comm (u := c.getVert d)] at h1
        rw [SimpleGraph.dist_comm (u := c.getVert 0) (v := c.getVert i)] at htri; omega
  exact le_antisymm hup hlow

end AntipodalIsometry

end Papers.arxiv_2210_12675
