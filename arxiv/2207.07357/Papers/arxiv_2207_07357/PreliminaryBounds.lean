module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, R. Prabha, Sandi Klavzar,
   "Generalization of edge general position problem", arXiv:2207.07357,
   https://arxiv.org/abs/2207.07357. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Papers.arxiv_2207_07357.Defs

/-!
# Preliminary General-Position, Matching, Distance, and Cover-Partition Bounds

This module formalizes Section 2 of `Generalization_of_edge_general_position_problem.tex`
(`arXiv:2207.07357`), establishing the structural relationship between edge $k$-general position
sets, matchings, geodesic packings, and edge geodesic covers and partitions:

1. **Matching characterization**: for a finite connected graph `G`
   and `k ≥ 3`, `G.diam ≤ 2 * k - 2` if and only if every matching of size `k` is an edge
   `k`-general position set.
2. **Distance criterion for edge-disjoint geodesics**: if `S` is a
   family of edge-disjoint `j`-geodesics with pairwise distance at least `ℓ` and every pair in `S`
   sharing a common geodesic has distance `< ℓ * (k - 1) + j * (k - 2)`, then at most `k - 1`
   paths from `S` lie on any common geodesic.
3. **Edge-distance corollary**: specialization of the distance
   criterion to `j = 1`, showing `S ⊆ G.edgeSet` is an edge `k`-general position set whenever
   `L < ℓ * (k - 1) + (k - 2)`.
4. **Duality inequality**: for any finite graph `G` and `k ≥ 3`
   (in fact for all `k : ℕ`), `edgeKGeneralPositionNum G k ≤ (k - 1) * edgeGeodesicCoverNum G`
   and `(k - 1) * edgeGeodesicCoverNum G ≤ (k - 1) * edgeGeodesicPartitionNum G`.

## Main declarations

* `Papers.arxiv_2207_07357.diam_le_two_mul_sub_two_iff_forall_matching_isEdgeKGP`
* `Papers.arxiv_2207_07357.isEdgeKGeneralPosition_geodesicPack`
* `Papers.arxiv_2207_07357.isEdgeKGeneralPositionSet_of_edgeDist_lt`
* `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum`
* `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum_le_partition`

## Source correspondence

Corresponds to Section 2 (`\label{sec:gpe-matching}`, `TMatchEdgek-GenPos`, `pro:verifying-k-gpe`,
`cor:verifying-k-gpe1`, `lem:gpe-gcovere-gparte`) of
`Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07357

open SimpleGraph

/-! ### 1. Isomorphism and Walk-Matching Helper Lemmas -/

section Helpers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphism preserves `edgeKGeneralPositionNum`. -/
theorem Iso.edgeKGeneralPositionNum_eq [Finite V] [Finite W] (φ : G ≃g H) (k : ℕ) :
    edgeKGeneralPositionNum G k = edgeKGeneralPositionNum H k := by
  classical
  have hsym_inj : Function.Injective (Sym2.map φ) := by
    intro a b hab
    induction a using Sym2.ind with | _ x y =>
    induction b using Sym2.ind with | _ z w =>
    rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [φ.injective h1, φ.injective h2]
    · simp [φ.injective h1, φ.injective h2, Sym2.eq_swap]
  have hsym_inj' : Function.Injective (Sym2.map φ.symm) := by
    intro a b hab
    induction a using Sym2.ind with | _ x y =>
    induction b using Sym2.ind with | _ z w =>
    rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [φ.symm.injective h1, φ.symm.injective h2]
    · simp [φ.symm.injective h1, φ.symm.injective h2, Sym2.eq_swap]
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hcard, hS⟩ := exists_finset_isEdgeKGeneralPositionSet_card_eq G k
    rw [← hcard]
    let S' : Finset (Sym2 W) := S.image (Sym2.map φ)
    have hS' : IsEdgeKGeneralPositionSet H k (S' : Set (Sym2 W)) := by
      simpa [S', Finset.coe_image] using (Iso.isEdgeKGeneralPositionSet_image_iff φ k S).mpr hS
    calc
      S.card = S'.card := (Finset.card_image_of_injective S hsym_inj).symm
      _ ≤ edgeKGeneralPositionNum H k := hS'.card_le_edgeKGeneralPositionNum
  · obtain ⟨S, hcard, hS⟩ := exists_finset_isEdgeKGeneralPositionSet_card_eq H k
    rw [← hcard]
    let S' : Finset (Sym2 V) := S.image (Sym2.map φ.symm)
    have hS' : IsEdgeKGeneralPositionSet G k (S' : Set (Sym2 V)) := by
      simpa [S', Finset.coe_image] using
        (Iso.isEdgeKGeneralPositionSet_image_iff φ.symm k S).mpr hS
    calc
      S.card = S'.card := (Finset.card_image_of_injective S hsym_inj').symm
      _ ≤ edgeKGeneralPositionNum G k := hS'.card_le_edgeKGeneralPositionNum

private lemma countP_edges_matching_le [DecidableEq V] {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    ∀ (n : ℕ) {u v : V} (w : G.Walk u v), w.length ≤ n → w.edges.Nodup →
      2 * w.edges.countP (· ∈ M) ≤ w.length + 1
  | _, _, _, .nil, _, _ => by simp
  | _, u, v, .cons h₁ .nil, _, _ => by
    simp only [Walk.edges_cons, Walk.edges_nil, Walk.length_cons, Walk.length_nil,
      List.countP_cons, List.countP_nil]
    split_ifs <;> omega
  | 0, _, _, .cons _ (.cons _ _), hlen, _ => by
    simp only [Walk.length_cons] at hlen
    omega
  | n + 1, u, v, .cons (v := b) h₁ (.cons (v := c) h₂ w'), hlen, hnodup => by
    have hnodup' : (Walk.cons h₂ w').edges.Nodup := (List.nodup_cons.mp hnodup).2
    have hnodup'' : w'.edges.Nodup := (List.nodup_cons.mp hnodup').2
    by_cases he1 : s(u, b) ∈ M
    · have hne : s(u, b) ≠ s(b, c) := by
        intro heq
        have hmem := (List.nodup_cons.mp hnodup).1
        exact hmem (by simp [heq])
      have he2 : s(b, c) ∉ M := by
        intro hc
        have hdisj := hM.2 he1 hc hne
        exact Set.disjoint_left.mp hdisj
          (by simp : b ∈ (s(u, b) : Set V)) (by simp : b ∈ (s(b, c) : Set V))
      have hih := countP_edges_matching_le hM n w'
        (by simp only [Walk.length_cons] at hlen; omega) hnodup''
      simp only [Walk.edges_cons, List.countP_cons, decide_eq_true_eq, he1, he2,
        ↓reduceIte, Walk.length_cons] at hih ⊢
      omega
    · have hih := countP_edges_matching_le hM n (.cons h₂ w')
        (by simp only [Walk.length_cons] at hlen ⊢; omega) hnodup'
      simp only [Walk.edges_cons, List.countP_cons, decide_eq_true_eq, he1,
        ↓reduceIte, Walk.length_cons] at hih ⊢
      omega

end Helpers

/-! ### 2. Matching Characterization -/

section MatchingCharacterization

/-- **Proposition (`TMatchEdgek-GenPos`)**: Let `G` be a finite connected graph and `k ≥ 3`.
Then `G.diam ≤ 2 * k - 2` if and only if every matching of size `k` in `G` is an edge `k`-general
position set. -/
theorem diam_le_two_mul_sub_two_iff_forall_matching_isEdgeKGP {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} (hk : 3 ≤ k) :
    G.diam ≤ 2 * k - 2 ↔
      ∀ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) → M.card = k →
        IsEdgeKGeneralPositionSet G k (M : Set (Sym2 V)) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  constructor
  · intro hdiam M hM _
    rw [isEdgeKGeneralPositionSet_iff]
    refine ⟨hM.1, fun u v p hp T hT hTp ↦ ?_⟩
    have hTM : G.IsMatchingSet (T : Set (Sym2 V)) := hM.mono hT
    have hnodup : p.edges.Nodup := hp.isPath.isTrail.edges_nodup
    have hcnt := countP_edges_matching_le hTM p.length p le_rfl hnodup
    have hsub : T ⊆ (p.edges.filter (· ∈ T)).toFinset := by
      intro e he
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hTp e he, decide_eq_true he⟩)
    have hcard_le : T.card ≤ p.edges.countP (· ∈ T) := by
      calc
        T.card ≤ (p.edges.filter (· ∈ T)).toFinset.card := Finset.card_le_card hsub
        _ ≤ (p.edges.filter (· ∈ T)).length := List.toFinset_card_le _
        _ = p.edges.countP (· ∈ T) := List.countP_eq_length_filter.symm
    have hdist : p.length ≤ G.diam := by
      rw [hp]
      exact dist_le_diam hediam
    omega
  · intro hall
    by_contra! hgt
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    have hp_geo : p.IsGeodesic := hp
    have hplen : 2 * k - 1 ≤ p.length := by omega
    let mkEdge : Fin k → Sym2 V := fun m ↦ s(p.getVert (2 * m.val), p.getVert (2 * m.val + 1))
    let M : Finset (Sym2 V) := Finset.univ.image mkEdge
    have hnodup : p.support.Nodup := hp_geo.isPath.support_nodup
    have hinjVert : ∀ i j : ℕ, i ≤ p.length → j ≤ p.length →
        p.getVert i = p.getVert j → i = j := by
      intro i j hi hj heq
      rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
      exact hnodup.getElem_inj_iff.mp heq
    have hmkEdge_inj : Function.Injective mkEdge := by
      intro m₁ m₂ heq
      have h1 : 2 * m₁.val + 1 ≤ p.length := by omega
      have h2 : 2 * m₂.val + 1 ≤ p.length := by omega
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hval := hinjVert _ _ (by omega) (by omega) ha
        exact Fin.ext (by omega)
      · have hval := hinjVert _ _ (by omega) (by omega) ha
        omega
    have hM_match : G.IsMatchingSet (M : Set (Sym2 V)) := by
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        have hm : 2 * m.val < p.length := by omega
        exact G.mem_edgeSet.mpr (p.adj_getVert_succ hm)
      · intro e₁ he₁ e₂ he₂ hne
        obtain ⟨m₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
        obtain ⟨m₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
        have hm12 : m₁ ≠ m₂ := fun h ↦ hne (congrArg mkEdge h)
        rw [Set.disjoint_left]
        intro x hx1 hx2
        simp only [mkEdge, SetLike.mem_coe, Sym2.mem_iff] at hx1 hx2
        have h1 : 2 * m₁.val + 1 ≤ p.length := by omega
        have h2 : 2 * m₂.val + 1 ≤ p.length := by omega
        rcases hx1 with hxu | hxu <;> rcases hx2 with hxv | hxv
        · have heq := hinjVert _ _ (by omega) (by omega) (hxu.symm.trans hxv)
          exact hm12 (Fin.ext (by omega))
        · have heq := hinjVert _ _ (by omega) (by omega) (hxu.symm.trans hxv)
          exact hm12 (Fin.ext (by omega))
        · have heq := hinjVert _ _ (by omega) (by omega) (hxu.symm.trans hxv)
          exact hm12 (Fin.ext (by omega))
        · have heq := hinjVert _ _ (by omega) (by omega) (hxu.symm.trans hxv)
          exact hm12 (Fin.ext (by omega))
    have hM_card : M.card = k := by
      rw [Finset.card_image_of_injective _ hmkEdge_inj, Finset.card_fin]
    have hM_gp := hall M hM_match hM_card
    have hM_edges : ∀ e ∈ M, e ∈ p.edges := by
      intro e he
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp he
      have hm : 2 * m.val < p.length := by omega
      change s(p.getVert (2 * m.val), p.getVert (2 * m.val + 1)) ∈ p.edges
      rw [← p.getElem_edges (by simpa [Walk.length_edges] using hm)]
      exact List.getElem_mem _
    have hle := (isEdgeKGeneralPositionSet_iff.mp hM_gp).2 p hp M Set.Subset.rfl hM_edges
    omega

end MatchingCharacterization

/-! ### 3. Geodesic-Packing Criterion (`pro:verifying-k-gpe`, `cor:verifying-k-gpe1`) -/

section GeodesicPackingCriterion

variable {V : Type*} {G : SimpleGraph V}

private lemma walk_getVert_append_left {u v w : V} (p₁ : G.Walk u v) (p₂ : G.Walk v w)
    {i : ℕ} (hi : i ≤ p₁.length) : (p₁.append p₂).getVert i = p₁.getVert i := by
  induction p₁ generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0; simp
  | cons h p₁' ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [Walk.cons_append, Walk.getVert_cons_succ]
      exact ih p₂ (by simp only [Walk.length_cons] at hi; omega)

private lemma walk_getVert_append_right {u v w : V} (p₁ : G.Walk u v) (p₂ : G.Walk v w)
    (t : ℕ) : (p₁.append p₂).getVert (p₁.length + t) = p₂.getVert t := by
  induction p₁ with
  | nil => simp
  | cons h p₁' ih =>
    simp only [Walk.length_cons, Nat.add_right_comm, Walk.cons_append, Walk.getVert_cons_succ]
    exact ih p₂

private lemma walk_getVert_append_append {u a b v : V} (ru : G.Walk u a) (w' : G.Walk a b)
    (rv : G.Walk b v) {k : ℕ} (hk : k ≤ w'.length) :
    ((ru.append w').append rv).getVert (ru.length + k) = w'.getVert k := by
  rw [walk_getVert_append_left (ru.append w') rv (by simp [Walk.length_append]; omega),
    walk_getVert_append_right ru w' k]

private lemma exists_offset_of_subwalk_or_reverse {u v x y : V} {w : G.Walk x y}
    {r : G.Walk u v} (hsub : w.IsSubwalk r ∨ w.reverse.IsSubwalk r) :
    ∃ off : ℕ, off + w.length ≤ r.length ∧
      (∀ z ∈ w.support, ∃ s, off ≤ s ∧ s ≤ off + w.length ∧ z = r.getVert s) ∧
      (∀ s, off ≤ s → s ≤ off + w.length → r.getVert s ∈ w.support) ∧
      (∀ s, off ≤ s → s < off + w.length → s(r.getVert s, r.getVert (s + 1)) ∈ w.edges) ∧
      (w.length = 0 → r.getVert off = x ∧ r.getVert off = y) := by
  have helper : ∀ {a b : V} (w' : G.Walk a b), w'.IsSubwalk r →
      ∃ off : ℕ, off + w'.length ≤ r.length ∧
        (∀ z ∈ w'.support, ∃ s, off ≤ s ∧ s ≤ off + w'.length ∧ z = r.getVert s) ∧
        (∀ s, off ≤ s → s ≤ off + w'.length → r.getVert s ∈ w'.support) ∧
        (∀ s, off ≤ s → s < off + w'.length → s(r.getVert s, r.getVert (s + 1)) ∈ w'.edges) ∧
        (w'.length = 0 → r.getVert off = a ∧ r.getVert off = b) := by
    intro a b w' ⟨ru, rv, hr⟩
    refine ⟨ru.length, ?_, ?_, ?_, ?_, ?_⟩
    · subst hr; simp [Walk.length_append]
    · intro z hz
      obtain ⟨t, ht, htz⟩ : ∃ t ≤ w'.length, w'.getVert t = z := by
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hz
        have hkt : k ≤ w'.length := by simp only [Walk.length_support] at hk; omega
        exact ⟨k, hkt, by rw [w'.getVert_eq_support_getElem hkt, hkeq]⟩
      refine ⟨ru.length + t, by omega, by omega, ?_⟩
      subst hr
      rw [walk_getVert_append_append ru w' rv ht, htz]
    · intro s hs1 hs2
      have hk : s - ru.length ≤ w'.length := by omega
      have heq : r.getVert s = w'.getVert (s - ru.length) := by
        calc
          r.getVert s = ((ru.append w').append rv).getVert (ru.length + (s - ru.length)) := by
            rw [hr, Nat.add_sub_of_le hs1]
          _ = w'.getVert (s - ru.length) := walk_getVert_append_append ru w' rv hk
      rw [heq]
      exact w'.getVert_mem_support _
    · intro s hs1 hs2
      have hlen : s - ru.length < w'.length := by omega
      have hk1 : s - ru.length ≤ w'.length := by omega
      have hk2 : s - ru.length + 1 ≤ w'.length := by omega
      have heq1 : r.getVert s = w'.getVert (s - ru.length) := by
        calc
          r.getVert s = ((ru.append w').append rv).getVert (ru.length + (s - ru.length)) := by
            rw [hr, Nat.add_sub_of_le hs1]
          _ = w'.getVert (s - ru.length) := walk_getVert_append_append ru w' rv hk1
      have heq2 : r.getVert (s + 1) = w'.getVert (s - ru.length + 1) := by
        calc
          r.getVert (s + 1) =
              ((ru.append w').append rv).getVert (ru.length + (s - ru.length + 1)) := by
            rw [hr, show ru.length + (s - ru.length + 1) = s + 1 by omega]
          _ = w'.getVert (s - ru.length + 1) := walk_getVert_append_append ru w' rv hk2
      rw [heq1, heq2, ← w'.getElem_edges (by simpa [Walk.length_edges] using hlen)]
      exact List.getElem_mem _
    · intro hw0
      cases w' with
      | nil =>
        have hnil : r.getVert ru.length = a := by
          calc
            r.getVert ru.length = ((ru.append .nil).append rv).getVert (ru.length + 0) := by
              rw [hr, Nat.add_zero]
            _ = (Walk.nil : G.Walk a a).getVert 0 :=
              walk_getVert_append_append ru (.nil : G.Walk a a) rv le_rfl
            _ = a := rfl
        exact ⟨hnil, hnil⟩
      | cons _ _ => simp at hw0
  rcases hsub with hw | hw
  · exact helper w hw
  · obtain ⟨off, h1, h2, h3, h4, h5⟩ := helper w.reverse hw
    refine ⟨off, by simpa using h1, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simpa using h2 z (by simpa [Walk.support_reverse] using hz)
    · intro s hs1 hs2
      simpa [Walk.support_reverse] using h3 s hs1 (by simpa using hs2)
    · intro s hs1 hs2
      simpa [Walk.edges_reverse] using h4 s hs1 (by simpa using hs2)
    · intro hw0
      have ⟨ha, hb⟩ := h5 (by simpa using hw0)
      exact ⟨hb, ha⟩

private lemma telescope_nat_intervals (a : ℕ → ℕ) (j : ℕ) :
    ∀ m : ℕ, 1 ≤ m → (∀ i < m, a i + j ≤ a (i + 1)) →
      a m - (a 0 + j) = (∑ i ∈ Finset.range m, (a (i + 1) - (a i + j))) + (m - 1) * j
  | 0, hm, _ => by omega
  | 1, _, _ => by simp
  | m + 2, _, hstep => by
    have hih := telescope_nat_intervals a j (m + 1) (by omega) (fun i hi ↦ hstep i (by omega))
    have hle_all : ∀ t ≤ m + 1, 1 ≤ t → a 0 + j ≤ a t := by
      intro t ht ht1
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht0 : t = 0
        · subst ht0; exact hstep 0 (by omega)
        · have hprev := ih (by omega) (by omega)
          have hn := hstep t (by omega)
          omega
    have hle1 : a 0 + j ≤ a (m + 1) := hle_all (m + 1) le_rfl (by omega)
    have hle2 : a (m + 1) + j ≤ a (m + 2) := hstep (m + 1) (by omega)
    have hsplit : a (m + 2) - (a 0 + j) =
        (a (m + 2) - (a (m + 1) + j)) + (a (m + 1) - (a 0 + j)) + j := by omega
    rw [hsplit, hih, show m + 2 - 1 = (m + 1 - 1) + 1 by omega, add_mul, one_mul]
    conv_rhs => rw [Finset.sum_range_succ]
    ring

/-- **Proposition (`pro:verifying-k-gpe`)**: Let `S` be a set of edge-disjoint geodesics in `G`
each of length `j` with pairwise walk distance at least `ℓ` between distinct walks in `S`.
If `k ≥ 2` and `walkDist G P Q < ℓ * (k - 1) + j * (k - 2)` whenever `P, Q ∈ S` lie on a common
geodesic, then no `k` distinct geodesics from `S` lie on a common geodesic. -/
theorem isEdgeKGeneralPosition_geodesicPack
    (S : Set (Σ u v : V, G.Walk u v)) {j ℓ k : ℕ}
    (hlen : ∀ p ∈ S, p.2.2.length = j)
    (hdisj : S.Pairwise fun p q ↦ ∀ e ∈ p.2.2.edges, e ∉ q.2.2.edges)
    (hℓ : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ℓ ≤ walkDist G p.2.2 q.2.2)
    (hk : 2 ≤ k)
    (hupper : ∀ p ∈ S, ∀ q ∈ S,
      (∃ u v : V, ∃ r : G.Walk u v, r.IsGeodesic ∧
        (p.2.2.IsSubwalk r ∨ p.2.2.reverse.IsSubwalk r) ∧
        (q.2.2.IsSubwalk r ∨ q.2.2.reverse.IsSubwalk r)) →
      walkDist G p.2.2 q.2.2 < ℓ * (k - 1) + j * (k - 2)) :
    ∀ ⦃u v : V⦄ (r : G.Walk u v), r.IsGeodesic →
      ∀ T : Finset (Σ x y : V, G.Walk x y), (T : Set _) ⊆ S →
        (∀ p ∈ T, p.2.2.IsSubwalk r ∨ p.2.2.reverse.IsSubwalk r) → T.card ≤ k - 1 := by
  classical
  intro u v r hr T hTS hTsub
  by_contra! hkt
  have hkT : k ≤ T.card := by omega
  have hspec : ∀ p : T, ∃ off : ℕ, off + j ≤ r.length ∧
      (∀ z ∈ p.1.2.2.support, ∃ s, off ≤ s ∧ s ≤ off + j ∧ z = r.getVert s) ∧
      (∀ s, off ≤ s → s ≤ off + j → r.getVert s ∈ p.1.2.2.support) ∧
      (∀ s, off ≤ s → s < off + j → s(r.getVert s, r.getVert (s + 1)) ∈ p.1.2.2.edges) ∧
      (j = 0 → r.getVert off = p.1.1 ∧ r.getVert off = p.1.2.1) := by
    intro p
    have hlp : p.1.2.2.length = j := hlen p.1 (hTS p.2)
    obtain ⟨off, h1, h2, h3, h4, h5⟩ := exists_offset_of_subwalk_or_reverse (hTsub p.1 p.2)
    rw [hlp] at h1 h2 h3 h4 h5
    exact ⟨off, h1, h2, h3, h4, h5⟩
  choose off hoff_le hoff_supp hoff_mem hoff_edge hoff_nil using hspec
  have hsep : ∀ p q : T, p ≠ q → off p + j ≤ off q ∨ off q + j ≤ off p := by
    intro p q hpq
    by_cases hj0 : j = 0
    · by_contra! hnot
      have heqoff : off p = off q := by omega
      have hp1 : r.getVert (off p) = p.1.1 := (hoff_nil p hj0).1
      have hp2 : r.getVert (off p) = p.1.2.1 := (hoff_nil p hj0).2
      have hq1 : r.getVert (off q) = q.1.1 := (hoff_nil q hj0).1
      have hq2 : r.getVert (off q) = q.1.2.1 := (hoff_nil q hj0).2
      have h1eq : p.1.1 = q.1.1 := by rw [← hp1, heqoff, hq1]
      have h2eq : p.1.2.1 = q.1.2.1 := by rw [← hp2, heqoff, hq2]
      have hlenp : p.1.2.2.length = 0 := by rw [hlen p.1 (hTS p.2), hj0]
      have hlenq : q.1.2.2.length = 0 := by rw [hlen q.1 (hTS q.2), hj0]
      apply hpq
      apply Subtype.ext
      rcases p with ⟨⟨px, py, pw⟩, hpT⟩
      rcases q with ⟨⟨qx, qy, qw⟩, hqT⟩
      dsimp only at h1eq h2eq hlenp hlenq
      subst h1eq h2eq
      cases pw with
      | nil =>
        cases qw with
        | nil => rfl
        | cons _ _ => simp at hlenq
      | cons _ _ => simp at hlenp
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      by_contra! hnot
      have hlt1 : off p < off q + j := by omega
      have hlt2 : off q < off p + j := by omega
      let s := max (off p) (off q)
      have hs1 : off p ≤ s ∧ s < off p + j := ⟨le_max_left _ _, max_lt (by omega) hlt2⟩
      have hs2 : off q ≤ s ∧ s < off q + j := ⟨le_max_right _ _, max_lt hlt1 (by omega)⟩
      have he1 := hoff_edge p s hs1.1 hs1.2
      have he2 := hoff_edge q s hs2.1 hs2.2
      exact hdisj (hTS p.2) (hTS q.2) (Subtype.coe_ne_coe.mpr hpq) _ he1 he2
  have hoff_inj : Function.Injective off := by
    intro p q heq
    by_contra hpq
    rcases hsep p q hpq with h | h
    · by_cases hj0 : j = 0
      · have hp1 := (hoff_nil p hj0).1
        have hp2 := (hoff_nil p hj0).2
        have hq1 := (hoff_nil q hj0).1
        have hq2 := (hoff_nil q hj0).2
        have h1eq : p.1.1 = q.1.1 := by rw [← hp1, heq, hq1]
        have h2eq : p.1.2.1 = q.1.2.1 := by rw [← hp2, heq, hq2]
        have hlenp : p.1.2.2.length = 0 := by rw [hlen p.1 (hTS p.2), hj0]
        have hlenq : q.1.2.2.length = 0 := by rw [hlen q.1 (hTS q.2), hj0]
        apply hpq; apply Subtype.ext
        rcases p with ⟨⟨px, py, pw⟩, _⟩; rcases q with ⟨⟨qx, qy, qw⟩, _⟩
        dsimp only at h1eq h2eq hlenp hlenq; subst h1eq h2eq
        cases pw <;> cases qw <;> simp_all
      · omega
    · by_cases hj0 : j = 0
      · have hp1 := (hoff_nil p hj0).1
        have hp2 := (hoff_nil p hj0).2
        have hq1 := (hoff_nil q hj0).1
        have hq2 := (hoff_nil q hj0).2
        have h1eq : p.1.1 = q.1.1 := by rw [← hp1, heq, hq1]
        have h2eq : p.1.2.1 = q.1.2.1 := by rw [← hp2, heq, hq2]
        have hlenp : p.1.2.2.length = 0 := by rw [hlen p.1 (hTS p.2), hj0]
        have hlenq : q.1.2.2.length = 0 := by rw [hlen q.1 (hTS q.2), hj0]
        apply hpq; apply Subtype.ext
        rcases p with ⟨⟨px, py, pw⟩, _⟩; rcases q with ⟨⟨qx, qy, qw⟩, _⟩
        dsimp only at h1eq h2eq hlenp hlenq; subst h1eq h2eq
        cases pw <;> cases qw <;> simp_all
      · omega
  let S_off : Finset ℕ := Finset.univ.image off
  have hS_off_card : S_off.card = T.card := by
    rw [Finset.card_image_of_injective _ hoff_inj, Finset.card_univ, Fintype.card_coe]
  let ord := S_off.orderEmbOfFin hS_off_card
  have hord_mem : ∀ i : Fin T.card, ∃ p : T, off p = ord i := fun i ↦ by
    have := Finset.mem_image.mp (S_off.orderEmbOfFin_mem hS_off_card i)
    obtain ⟨p, -, hp⟩ := this
    exact ⟨p, hp⟩
  choose g hg_off using hord_mem
  have hg_step : ∀ i : Fin T.card, ∀ hlt : i.val + 1 < T.card,
      off (g i) + j ≤ off (g ⟨i.val + 1, hlt⟩) := by
    intro i hlt
    have hlt_ord : ord i < ord ⟨i.val + 1, hlt⟩ := ord.strictMono (by exact Nat.lt_succ_self i.val)
    have hne : g i ≠ g ⟨i.val + 1, hlt⟩ := fun h ↦ by
      have := congrArg off h
      rw [hg_off, hg_off] at this
      omega
    rcases hsep (g i) (g ⟨i.val + 1, hlt⟩) hne with h | h
    · exact h
    · rw [hg_off, hg_off] at h
      omega
  have hdist_eq : ∀ p q : T, off p + j ≤ off q →
      walkDist G p.1.2.2 q.1.2.2 = off q - (off p + j) := by
    intro p q hpq
    have hx₀ : r.getVert (off p + j) ∈ p.1.2.2.support := hoff_mem p (off p + j) (by omega) le_rfl
    have hy₀ : r.getVert (off q) ∈ q.1.2.2.support := hoff_mem q (off q) le_rfl (by omega)
    have hreach : G.Reachable (r.getVert (off p + j)) (r.getVert (off q)) :=
      ⟨(r.drop (off p + j)).take (off q - (off p + j)) |>.copy rfl (by
        rw [Walk.drop_getVert, Nat.add_sub_of_le hpq])⟩
    refine le_antisymm ?_ ?_
    · rw [walkDist_def]
      calc
        setDist G {x | x ∈ p.1.2.2.support} {y | y ∈ q.1.2.2.support}
            ≤ G.dist (r.getVert (off p + j)) (r.getVert (off q)) :=
          setDist_le_dist hx₀ hy₀ hreach
        _ = off q - (off p + j) := hr.dist_getVert hpq (by have := hoff_le q; omega)
    · rw [walkDist_def]
      refine le_setDist_of_nonempty ⟨_, hx₀, _, hy₀, hreach⟩ fun x hx y hy ↦ ?_
      obtain ⟨sx, hsx1, hsx2, rfl⟩ := hoff_supp p x hx
      obtain ⟨sy, hsy1, hsy2, rfl⟩ := hoff_supp q y hy
      have hreach_xy : G.Reachable (r.getVert sx) (r.getVert sy) := by
        have hsy_le : sy ≤ r.length := by have := hoff_le q; omega
        exact ⟨(r.drop sx).take (sy - sx) |>.copy rfl (by
          rw [Walk.drop_getVert, Nat.add_sub_of_le (by omega)])⟩
      rw [← hreach_xy.coe_dist_eq_edist, Nat.cast_le,
        hr.dist_getVert (by omega) (by have := hoff_le q; omega)]
      omega
  let a : ℕ → ℕ := fun i ↦ if hi : i < T.card then off (g ⟨i, hi⟩) else 0
  have ha_eq : ∀ i (hi : i < T.card), a i = off (g ⟨i, hi⟩) := fun i hi ↦ by
    simp only [a, hi, ↓reduceDIte]
  have ha_step : ∀ i < k - 1, a i + j ≤ a (i + 1) := fun i hi ↦ by
    have hi1 : i < T.card := by omega
    have hi2 : i + 1 < T.card := by omega
    rw [ha_eq i hi1, ha_eq (i + 1) hi2]
    exact hg_step ⟨i, hi1⟩ hi2
  have htel := telescope_nat_intervals a j (k - 1) (by omega) ha_step
  have hsum_ge : (k - 1) * ℓ ≤ ∑ i ∈ Finset.range (k - 1), (a (i + 1) - (a i + j)) := by
    calc
      (k - 1) * ℓ = ∑ _i ∈ Finset.range (k - 1), ℓ := by
        simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (k - 1), (a (i + 1) - (a i + j)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i < k - 1 := Finset.mem_range.mp hi
        have hi1 : i < T.card := by omega
        have hi2 : i + 1 < T.card := by omega
        rw [ha_eq i hi1, ha_eq (i + 1) hi2]
        have hstep_i := hg_step ⟨i, hi1⟩ hi2
        rw [← hdist_eq (g ⟨i, hi1⟩) (g ⟨i + 1, hi2⟩) hstep_i]
        have hne_g : (g ⟨i, hi1⟩).1 ≠ (g ⟨i + 1, hi2⟩).1 := by
          intro heq
          have := congrArg (fun x : T ↦ off x) (Subtype.ext heq)
          rw [hg_off, hg_off] at this
          have hlt_ord : ord ⟨i, hi1⟩ < ord ⟨i + 1, hi2⟩ := ord.strictMono (by simp)
          omega
        exact hℓ _ (hTS (g ⟨i, hi1⟩).2) _ (hTS (g ⟨i + 1, hi2⟩).2) hne_g
  have h0T : 0 < T.card := by omega
  have hk1T : k - 1 < T.card := by omega
  have h0k : off (g ⟨0, h0T⟩) + j ≤ off (g ⟨k - 1, hk1T⟩) := by
    have := ha_step 0 (by omega)
    clear hsum_ge htel
    have ha0k : a 0 + j ≤ a (k - 1) := by
      have : ∀ m ≤ k - 1, 1 ≤ m → a 0 + j ≤ a m := by
        intro m hm hm1
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; exact ha_step 0 (by omega)
          · have h1 := ih (by omega) (by omega)
            have h2 := ha_step m (by omega)
            omega
      exact this (k - 1) le_rfl (by omega)
    rwa [ha_eq 0 h0T, ha_eq (k - 1) hk1T] at ha0k
  have hdist0k : walkDist G (g ⟨0, h0T⟩).1.2.2 (g ⟨k - 1, hk1T⟩).1.2.2 =
      off (g ⟨k - 1, hk1T⟩) - (off (g ⟨0, h0T⟩) + j) :=
    hdist_eq _ _ h0k
  rw [ha_eq 0 h0T, ha_eq (k - 1) hk1T] at htel
  have hge_fin : ℓ * (k - 1) + j * (k - 2) ≤
      walkDist G (g ⟨0, h0T⟩).1.2.2 (g ⟨k - 1, hk1T⟩).1.2.2 := by
    rw [hdist0k, htel, mul_comm ℓ (k - 1), mul_comm j (k - 2), show k - 1 - 1 = k - 2 by omega]
    omega
  have hlt_fin := hupper _ (hTS (g ⟨0, h0T⟩).2) _ (hTS (g ⟨k - 1, hk1T⟩).2)
    ⟨u, v, r, hr, hTsub _ (g ⟨0, h0T⟩).2, hTsub _ (g ⟨k - 1, hk1T⟩).2⟩
  omega

/-- **Corollary (`cor:verifying-k-gpe1`)**: Let `S ⊆ G.edgeSet` be an edge set such that every
pair of distinct edges in `S` has edge distance at least `ℓ`, and every pair of edges in `S` has
edge distance at most `L`. If `L < ℓ * (k - 1) + (k - 2)`, then `S` is an edge `k`-general
position set of `G`. -/
theorem isEdgeKGeneralPositionSet_of_edgeDist_lt {S : Set (Sym2 V)} (hsub : S ⊆ G.edgeSet)
    {ℓ L k : ℕ}
    (hℓ : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ℓ ≤ edgeDist G e f)
    (hL : ∀ e ∈ S, ∀ f ∈ S, edgeDist G e f ≤ L)
    (hlt : L < ℓ * (k - 1) + (k - 2)) :
    IsEdgeKGeneralPositionSet G k S := by
  classical
  by_cases hk : k < 2
  · have hzero : ℓ * (k - 1) + (k - 2) = 0 := by
      have hk1 : k - 1 = 0 := by omega
      have hk2 : k - 2 = 0 := by omega
      simp [hk1, hk2]
    omega
  have hk2 : 2 ≤ k := by omega
  have hedge : ∀ e : Sym2 V, e ∈ S →
      ∃ p : Σ u v : V, G.Walk u v, p.2.2.length = 1 ∧
        (∀ x, x ∈ p.2.2.support ↔ x ∈ e) ∧ (∀ f, f ∈ p.2.2.edges ↔ f = e) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeSet.mp (hsub he)
    refine ⟨⟨a, b, hadj.toWalk⟩, rfl, fun x ↦ ?_, fun f ↦ ?_⟩
    · simp [Sym2.mem_iff]
    · simp [Walk.edges_cons]
  choose toWalk hlen_w hsupp_w hedge_w using hedge
  let S_w : Set (Σ u v : V, G.Walk u v) :=
    {p | ∃ (e : Sym2 V) (he : e ∈ S), p = toWalk e he}
  have htoWalk_inj : ∀ {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ S) (h₂ : e₂ ∈ S),
      toWalk e₁ h₁ = toWalk e₂ h₂ → e₁ = e₂ := by
    intro e₁ e₂ h₁ h₂ heq
    have hm1 : e₁ ∈ (toWalk e₁ h₁).2.2.edges := (hedge_w e₁ h₁ e₁).mpr rfl
    have hm2 : e₁ ∈ (toWalk e₂ h₂).2.2.edges := heq ▸ hm1
    exact (hedge_w e₂ h₂ e₁).mp hm2
  have hwalkDist_eq : ∀ {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ S) (h₂ : e₂ ∈ S),
      walkDist G (toWalk e₁ h₁).2.2 (toWalk e₂ h₂).2.2 = edgeDist G e₁ e₂ := by
    intro e₁ e₂ h₁ h₂
    have hs1 : {x | x ∈ (toWalk e₁ h₁).2.2.support} = (e₁ : Set V) := by
      ext x; exact hsupp_w e₁ h₁ x
    have hs2 : {y | y ∈ (toWalk e₂ h₂).2.2.support} = (e₂ : Set V) := by
      ext y; exact hsupp_w e₂ h₂ y
    rw [walkDist_def, edgeDist_def, hs1, hs2]
  have hpack := isEdgeKGeneralPosition_geodesicPack S_w (j := 1) (ℓ := ℓ) (k := k)
    (fun _ ⟨e, he, hp⟩ ↦ hp ▸ hlen_w e he)
    (by
      rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne f hf1 hf2
      have hf1' : f = e₁ := (hedge_w e₁ he₁ f).mp hf1
      have hf2' : f = e₂ := (hedge_w e₂ he₂ f).mp hf2
      exact hne (by subst hf1' hf2'; rfl))
    (by
      rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
      rw [hwalkDist_eq]
      exact hℓ e₁ he₁ e₂ he₂ fun heq ↦ hne (by subst heq; rfl))
    hk2
    (by
      rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ _
      rw [hwalkDist_eq]
      calc
        edgeDist G e₁ e₂ ≤ L := hL e₁ he₁ e₂ he₂
        _ < ℓ * (k - 1) + 1 * (k - 2) := by simpa using hlt)
  rw [isEdgeKGeneralPositionSet_iff]
  refine ⟨hsub, fun u v p hp T hT hTp ↦ ?_⟩
  let f : Sym2 V → Σ x y : V, G.Walk x y := fun e ↦
    if he : e ∈ S then toWalk e he else ⟨u, u, .nil⟩
  have hf_inj : Set.InjOn f T := by
    intro e₁ he₁ e₂ he₂ heq
    have h1S : e₁ ∈ S := hT he₁
    have h2S : e₂ ∈ S := hT he₂
    dsimp only [f] at heq
    simp only [h1S, h2S, ↓reduceDIte] at heq
    exact htoWalk_inj h1S h2S heq
  let T_w : Finset (Σ x y : V, G.Walk x y) := T.image f
  have hT_w_sub : (T_w : Set _) ⊆ S_w := by
    intro q hq
    obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact ⟨e, hT heT, by simp only [f, hT heT, ↓reduceDIte]⟩
  have hT_w_walk : ∀ q ∈ T_w, q.2.2.IsSubwalk p ∨ q.2.2.reverse.IsSubwalk p := by
    intro q hq
    obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp hq
    have heS : e ∈ S := hT heT
    have hfe : f e = toWalk e heS := by simp only [f, heS, ↓reduceDIte]
    rw [hfe]
    have hmem_p : e ∈ p.edges := hTp e heT
    have hlen1 := hlen_w e heS
    have hedge_e := hedge_w e heS
    rcases hto : toWalk e heS with ⟨a, b, w⟩
    rw [hto] at hlen1 hedge_e
    cases w with
    | nil => simp at hlen1
    | @cons _ b₀ _ hab w' =>
      cases w' with
      | nil =>
        have hes : s(a, b) = e := (hedge_e s(a, b)).mp (by simp [Walk.edges_cons])
        have hmem' : s(a, b) ∈ p.edges := hes.symm ▸ hmem_p
        exact (Walk.isSubwalk_toWalk_iff_mem_edges (p := p) hab).mpr hmem'
      | cons _ _ => simp at hlen1
  have hcard_le := hpack p hp T_w hT_w_sub hT_w_walk
  rwa [Finset.card_image_of_injOn hf_inj] at hcard_le

end GeodesicPackingCriterion

/-! ### 4. Dual Min-Max Inequalities -/

section DualityInequalities

/-- **Lemma (`lem:gpe-gcovere-gparte`)**: For every finite graph `G` and `k : ℕ` (in particular
for `k ≥ 3`), `edgeKGeneralPositionNum G k ≤ (k - 1) * edgeGeodesicCoverNum G`. -/
theorem edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    edgeKGeneralPositionNum G k ≤ (k - 1) * edgeGeodesicCoverNum G := by
  classical
  obtain ⟨S, hScard, hS⟩ := exists_finset_isEdgeKGeneralPositionSet_card_eq G k
  obtain ⟨C, hCcard, hC⟩ := exists_finset_isEdgeGeodesicCover_card_eq G
  rw [← hScard, ← hCcard]
  have hS' := isEdgeKGeneralPositionSet_iff.mp hS
  have hC' := isEdgeGeodesicCover_iff.mp hC
  have hsub : S ⊆ C.biUnion (fun p ↦ S.filter (· ∈ p.2.2.edges)) := by
    intro e heS
    obtain ⟨p, hpC, hpe⟩ := hC'.2 e (hS'.1 heS)
    exact Finset.mem_biUnion.mpr ⟨p, hpC, Finset.mem_filter.mpr ⟨heS, hpe⟩⟩
  calc
    S.card ≤ (C.biUnion (fun p ↦ S.filter (· ∈ p.2.2.edges))).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ C, (S.filter (· ∈ p.2.2.edges)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ C, (k - 1) := Finset.sum_le_sum fun p hpC ↦ by
      exact hS'.2 p.2.2 (hC'.1 p hpC) (S.filter (· ∈ p.2.2.edges))
        (by intro e he; simp_all) (fun e he ↦ (Finset.mem_filter.mp he).2)
    _ = (k - 1) * C.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Combined duality chain: for any finite graph `G` and `k ≥ 3`
(in fact for all `k : ℕ`),
`edgeKGeneralPositionNum G k ≤ (k - 1) * edgeGeodesicCoverNum G` and
`(k - 1) * edgeGeodesicCoverNum G ≤ (k - 1) * edgeGeodesicPartitionNum G`. -/
theorem edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum_le_partition {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    edgeKGeneralPositionNum G k ≤ (k - 1) * edgeGeodesicCoverNum G ∧
      (k - 1) * edgeGeodesicCoverNum G ≤ (k - 1) * edgeGeodesicPartitionNum G :=
  ⟨edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum G k,
    Nat.mul_le_mul_left (k - 1) (edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum G)⟩

end DualityInequalities

end Papers.arxiv_2207_07357
