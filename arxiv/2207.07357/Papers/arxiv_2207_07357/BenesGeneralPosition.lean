module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, R. Prabha, Sandi Klavžar,
   "Generalization of edge general position problem", arXiv:2207.07357,
   https://arxiv.org/abs/2207.07357. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_07357.Defs
public import Papers.arxiv_2207_07357.PreliminaryBounds
public import Papers.arxiv_2207_07357.BenesMetric

/-!
# Edge General Position, Covers, and Partitions of Benes Networks

This module completes the formalization of Section 5 of
`Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`) for the $r$-dimensional
Benes network `benesGraph r` ($\mathrm{BN}(r)$):

1. **Boundary and middle edge sets**: `benesBoundaryEdges r` ($E_0 \cup E_{2r}$, size $2^{r+2}$
   for $r \ge 2$) and `benesFiveGPEdgeSet r` ($E_0 \cup E_r \cup E_{2r}$, size $2^{r+3}$ for
   $r \ge 2$).
2. **Geodesic intersection bounds**:
   * Every geodesic meets `benesLevelZeroEdges r` in at most `2` edges (`1 ≤ r`), and by mirror
     symmetry `benesLevelLastEdges r` in at most `2` edges (`1 ≤ r`).
   * Because a geodesic meeting both level `0` and level `2 * r` has length `2 * r` and strictly
     monotone levels, every geodesic meets `benesBoundaryEdges r` in at most `2` edges (`2 ≤ r`),
     making `benesBoundaryEdges r` an edge `3`-general position set.
   * Because both middle levels `r - 1 ↔ r` and `r ↔ r + 1` flip coordinate bit `r - 1`, any
     geodesic meeting `benesMiddleEdges r` in `≥ 3` edges admits a length-`2` shortcut via
     `benesBitFlipIso` and `benesReflectIso`; hence every geodesic meets `benesMiddleEdges r` in at
     most `2` edges (`1 ≤ r`), and `benesFiveGPEdgeSet r` is an edge `5`-general position set
     (`2 ≤ r`).
3. **Cover and partition numbers**: for `3 ≤ r`,
   `edgeGeodesicCoverNum (benesGraph r) = 2 ^ (r + 1)` and
   `edgeGeodesicPartitionNum (benesGraph r) = 2 ^ (r + 1)`.
4. **Edge $k$-general position number**: for `3 ≤ r` and `k ∈ {3, 5}`,
   `edgeKGeneralPositionNum (benesGraph r) k = (k - 1) * 2 ^ (r + 1)`.

## Main declarations

* `Papers.arxiv_2207_07357.benesBoundaryEdges`,
  `Papers.arxiv_2207_07357.benesFiveGPEdgeSet`
* `Papers.arxiv_2207_07357.isEdgeKGeneralPositionSet_benesBoundaryEdges`,
  `Papers.arxiv_2207_07357.isEdgeKGeneralPositionSet_benesFiveGPEdgeSet`
* `Papers.arxiv_2207_07357.edgeGeodesicCoverNum_benesGraph`,
  `Papers.arxiv_2207_07357.edgeGeodesicPartitionNum_benesGraph`,
  `Papers.arxiv_2207_07357.edgeGeodesicCoverNum_eq_edgeGeodesicPartitionNum_benesGraph`
* `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_benesGraph_three`,
  `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_benesGraph_five`,
  `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_benesGraph`,
  `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_benesGraph_mem`

## Source correspondence

Corresponds to Section 5 (`\label{sec:edge-benes}`, and
`\label{thm:benes-gpe}`) of `Generalization_of_edge_general_position_problem.tex`
(`arXiv:2207.07357`).
-/

public section

namespace Papers.arxiv_2207_07357

open SimpleGraph

/-! ### 1. Boundary and Middle Edge Sets of `benesGraph r` -/

section EdgeSets

/-- Edges of `benesGraph r` incident to level `0` or level `2 * r` (the degree-`2` boundary). -/
def benesBoundaryEdges (r : ℕ) : Finset (Sym2 ((Fin r → Bool) × Fin (2 * r + 1))) :=
  benesLevelZeroEdges r ∪ benesLevelLastEdges r

theorem benesBoundaryEdges_subset_edgeSet (r : ℕ) :
    (benesBoundaryEdges r : Set _) ⊆ (benesGraph r).edgeSet := by
  intro e he
  rw [Finset.mem_coe, benesBoundaryEdges, Finset.mem_union] at he
  rcases he with h | h
  · exact (mem_benesLevelZeroEdges.mp h).1
  · exact (mem_benesLevelLastEdges.mp h).1

theorem card_benesBoundaryEdges {r : ℕ} (hr : 2 ≤ r) :
    (benesBoundaryEdges r).card = 2 ^ (r + 2) := by
  rw [benesBoundaryEdges,
    Finset.card_union_of_disjoint (disjoint_benesLevelZeroEdges_benesLevelLastEdges hr),
    card_benesLevelZeroEdges (by omega), card_benesLevelLastEdges (by omega), pow_succ]
  ring

/-- Edges of `benesGraph r` incident to levels `0`, `r`, or `2 * r`. -/
def benesFiveGPEdgeSet (r : ℕ) : Finset (Sym2 ((Fin r → Bool) × Fin (2 * r + 1))) :=
  benesBoundaryEdges r ∪ benesMiddleEdges r

theorem benesFiveGPEdgeSet_subset_edgeSet (r : ℕ) :
    (benesFiveGPEdgeSet r : Set _) ⊆ (benesGraph r).edgeSet := by
  intro e he
  rw [Finset.mem_coe, benesFiveGPEdgeSet, Finset.mem_union] at he
  rcases he with h | h
  · exact benesBoundaryEdges_subset_edgeSet r h
  · exact (mem_benesMiddleEdges.mp h).1

theorem card_benesFiveGPEdgeSet {r : ℕ} (hr : 2 ≤ r) :
    (benesFiveGPEdgeSet r).card = 2 ^ (r + 3) := by
  have hdisj : Disjoint (benesBoundaryEdges r) (benesMiddleEdges r) := by
    rw [benesBoundaryEdges, Finset.disjoint_union_left]
    exact ⟨disjoint_benesLevelZeroEdges_benesMiddleEdges hr,
      (disjoint_benesMiddleEdges_benesLevelLastEdges hr).symm⟩
  rw [benesFiveGPEdgeSet, Finset.card_union_of_disjoint hdisj,
    card_benesBoundaryEdges hr, card_benesMiddleEdges (by omega), pow_succ]
  ring

end EdgeSets

/-! ### 2. Geodesic Edge-Intersection Helpers -/

section GeodesicHelpers

private lemma sym2_map_injective_of_iso {r : ℕ} (φ : benesGraph r ≃g benesGraph r) :
    Function.Injective (Sym2.map φ) := by
  intro a b hab
  induction a using Sym2.ind with | _ x y =>
  induction b using Sym2.ind with | _ z w =>
  rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [φ.injective h1, φ.injective h2]
  · simp [φ.injective h1, φ.injective h2, Sym2.eq_swap]

private lemma mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {e : Sym2 V} :
    e ∈ p.edges ↔ ∃ i < p.length, s(p.getVert i, p.getVert (i + 1)) = e := by
  rw [List.mem_iff_getElem]
  simp only [Walk.length_edges, Walk.getElem_edges, exists_prop]

private lemma exists_two_indices_of_card_gt_two {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (P : V → Prop)
    (T : Finset (Sym2 V)) (hTp : ∀ e ∈ T, e ∈ p.edges)
    (hP : ∀ e ∈ T, ∃ x ∈ e, P x) (hgt : 2 < T.card) :
    ∃ a b : ℕ, a < b ∧ b ≤ p.length ∧ P (p.getVert a) ∧ P (p.getVert b) ∧
      (0 < a ∨ b < p.length) := by
  classical
  let I : Finset ℕ := (Finset.range p.length).filter
    (fun i ↦ s(p.getVert i, p.getVert (i + 1)) ∈ T)
  have hsub : T ⊆ I.image (fun i ↦ s(p.getVert i, p.getVert (i + 1))) := by
    intro e he
    obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert p).mp (hTp _ he)
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, heq⟩
    rwa [heq]
  have hIcard : 2 < I.card := by
    have h1 : T.card ≤ (I.image (fun i ↦ s(p.getVert i, p.getVert (i + 1)))).card :=
      Finset.card_le_card hsub
    have h2 : (I.image (fun i ↦ s(p.getVert i, p.getVert (i + 1)))).card ≤ I.card :=
      Finset.card_image_le
    omega
  let emb := I.orderEmbOfFin rfl
  let i₁ := emb ⟨0, by omega⟩
  let i₂ := emb ⟨1, by omega⟩
  let i₃ := emb ⟨2, by omega⟩
  have hi12 : i₁ < i₂ := emb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  have hi23 : i₂ < i₃ := emb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  have hi_mem : ∀ i ∈ I, i < p.length ∧ (P (p.getVert i) ∨ P (p.getVert (i + 1))) := by
    intro i hi
    have hfilt := Finset.mem_filter.mp hi
    refine ⟨Finset.mem_range.mp hfilt.1, ?_⟩
    obtain ⟨z, hz, hzP⟩ := hP _ hfilt.2
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact Or.inl hzP
    · exact Or.inr hzP
  have hm₁ := hi_mem i₁ (I.orderEmbOfFin_mem rfl _)
  have hm₂ := hi_mem i₂ (I.orderEmbOfFin_mem rfl _)
  have hm₃ := hi_mem i₃ (I.orderEmbOfFin_mem rfl _)
  let pick : ℕ → ℕ := fun i ↦ if P (p.getVert i) then i else i + 1
  have hpick : ∀ i : ℕ, P (p.getVert i) ∨ P (p.getVert (i + 1)) →
      P (p.getVert (pick i)) ∧ i ≤ pick i ∧ pick i ≤ i + 1 := by
    intro i h
    dsimp only [pick]
    split_ifs with hPi
    · exact ⟨hPi, le_rfl, Nat.le_succ _⟩
    · exact ⟨h.resolve_left hPi, Nat.le_succ _, le_rfl⟩
  obtain ⟨hP1, hlo1, hhi1⟩ := hpick i₁ hm₁.2
  obtain ⟨hP2, hlo2, hhi2⟩ := hpick i₂ hm₂.2
  obtain ⟨hP3, hlo3, hhi3⟩ := hpick i₃ hm₃.2
  by_cases heq12 : pick i₁ = pick i₂
  · have hpos2 : 0 < pick i₂ := by omega
    have hlt23 : pick i₂ < pick i₃ := by
      have hp1 : pick i₁ = i₁ + 1 := by omega
      have hp2 : pick i₂ = i₂ := by omega
      omega
    exact ⟨pick i₂, pick i₃, hlt23, by omega, hP2, hP3, Or.inl hpos2⟩
  · have hlt12 : pick i₁ < pick i₂ := by omega
    have hlt2len : pick i₂ < p.length := by
      by_cases heq23 : pick i₂ = pick i₃
      · have hp3 : pick i₃ = i₃ := by omega
        omega
      · omega
    exact ⟨pick i₁, pick i₂, hlt12, by omega, hP1, hP2, Or.inr hlt2len⟩

private lemma exists_geodesic_two_indices_lt {r : ℕ}
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (p : (benesGraph r).Walk u v) (hp : p.IsGeodesic)
    (P : (Fin r → Bool) × Fin (2 * r + 1) → Prop)
    (hadj_ne : ∀ ⦃x y⦄, (benesGraph r).Adj x y → P x → ¬ P y)
    (T : Finset (Sym2 ((Fin r → Bool) × Fin (2 * r + 1))))
    (hTp : ∀ e ∈ T, e ∈ p.edges) (hP : ∀ e ∈ T, ∃ x ∈ e, P x) (hgt : 2 < T.card) :
    ∃ (u' v' : (Fin r → Bool) × Fin (2 * r + 1)) (q : (benesGraph r).Walk u' v'),
      q.IsGeodesic ∧ ∃ a b : ℕ, a + 2 ≤ b ∧ b < q.length ∧ P (q.getVert a) ∧ P (q.getVert b) := by
  obtain ⟨a, b, hab, hbp, haP, hbP, hpos⟩ := exists_two_indices_of_card_gt_two p P T hTp hP hgt
  by_cases hblt : b < p.length
  · have hne : b ≠ a + 1 := by
      intro heq
      subst heq
      exact hadj_ne (p.adj_getVert_succ (by omega)) haP hbP
    exact ⟨u, v, p, hp, a, b, by omega, hblt, haP, hbP⟩
  · have ha0 : 0 < a := hpos.resolve_right hblt
    let q := p.reverse
    let a' := p.length - b
    let b' := p.length - a
    have hqa : q.getVert a' = p.getVert b := by
      dsimp only [q, a']
      rw [Walk.getVert_reverse, Nat.sub_sub_self hbp]
    have hqb : q.getVert b' = p.getVert a := by
      dsimp only [q, b']
      rw [Walk.getVert_reverse, Nat.sub_sub_self (by omega)]
    have hqlen : q.length = p.length := Walk.length_reverse p
    have hne : b' ≠ a' + 1 := by
      intro heq
      have hadj : (benesGraph r).Adj (q.getVert a') (q.getVert (a' + 1)) :=
        q.adj_getVert_succ (by omega)
      rw [hqa, ← heq, hqb] at hadj
      exact hadj_ne hadj hbP haP
    exact ⟨v, u, q, hp.reverse, a', b', by omega, by omega, hqa ▸ hbP, hqb ▸ haP⟩

private lemma contradict_geodesic_shortcut {r : ℕ}
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} {p : (benesGraph r).Walk u v}
    (hp : p.IsGeodesic) {a b : ℕ} (ha2 : a + 2 ≤ b) (hb : b < p.length)
    (ψ : benesGraph r ≃g benesGraph r)
    (hadj : (benesGraph r).Adj (p.getVert a) (ψ (p.getVert (a + 1))))
    (hψb : ψ (p.getVert (b - 1)) = p.getVert (b + 1)) : False := by
  let sub : (benesGraph r).Walk (p.getVert (a + 1)) (p.getVert (b - 1)) :=
    ((p.drop (a + 1)).take (b - 1 - (a + 1))).copy rfl (by
      rw [Walk.drop_getVert, Nat.add_sub_of_le (by omega)])
  let w' : (benesGraph r).Walk (p.getVert a) (p.getVert (b + 1)) :=
    Walk.cons hadj ((sub.map ψ.toHom).copy rfl hψb)
  have hdist := hp.dist_getVert (show a ≤ b + 1 by omega) (show b + 1 ≤ p.length by omega)
  have hle : (benesGraph r).dist (p.getVert a) (p.getVert (b + 1)) ≤ w'.length := dist_le w'
  have hwlen : w'.length = b - 1 - (a + 1) + 1 := by
    simp only [w', sub, Walk.length_cons, Walk.length_copy, Walk.length_map,
      Walk.take_length, Walk.drop_length]
    omega
  omega

private lemma abs_sub_level_getVert_le {r : ℕ}
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (p : (benesGraph r).Walk u v)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ p.length) :
    (((p.getVert i).2.val : ℤ) - (p.getVert j).2.val).natAbs ≤ j - i := by
  let w : (benesGraph r).Walk (p.getVert i) (p.getVert j) :=
    ((p.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hi])
  have hlen : w.length = j - i := by
    simp only [w, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  exact (abs_sub_level_le_walk_length w).trans_eq hlen

private lemma benesGraph_adj_zero_iff {r : ℕ} (hr : 1 ≤ r)
    {u w : (Fin r → Bool) × Fin (2 * r + 1)} (hu : u.2.val = 0) :
    (benesGraph r).Adj u w ↔
      w.2.val = 1 ∧ (w.1 = u.1 ∨ w.1 = benesFlipBit r u.1 ⟨0, hr⟩) := by
  rcases u with ⟨s, i⟩
  rcases w with ⟨t, j⟩
  dsimp only at hu ⊢
  have h0 : 0 < 2 * r + 1 := by omega
  have hi0 : i = ⟨0, h0⟩ := Fin.ext hu
  subst hi0
  have hbit : (⟨benesLevelBit r (⟨0, h0⟩ : Fin (2 * r + 1)).val,
      benesLevelBit_lt (by omega)⟩ : Fin r) = ⟨0, hr⟩ := by
    apply Fin.ext
    dsimp
    rw [benesLevelBit_def]
    split_ifs <;> omega
  constructor
  · intro hadj
    rcases benesGraph_adj_level_diff hadj with hj | hj
    · have hj1 : j = ⟨1, by omega⟩ := Fin.ext hj
      rw [hj1] at hadj ⊢
      refine ⟨rfl, ?_⟩
      have h := (benesGraph_adj_succ_iff rfl).mp hadj
      rwa [hbit] at h
    · dsimp at hj; omega
  · rintro ⟨hj, hst⟩
    have hj1 : j = ⟨1, by omega⟩ := Fin.ext hj
    rw [hj1, benesGraph_adj_succ_iff rfl, hbit]
    exact hst

private lemma benesGraph_adj_middle_iff {r : ℕ} (hr : 1 ≤ r)
    {u w : (Fin r → Bool) × Fin (2 * r + 1)} (hu : u.2.val = r) :
    (benesGraph r).Adj u w ↔
      (w.2.val = r - 1 ∨ w.2.val = r + 1) ∧
        (w.1 = u.1 ∨ w.1 = benesFlipBit r u.1 ⟨r - 1, by omega⟩) := by
  rcases u with ⟨s, i⟩
  rcases w with ⟨t, j⟩
  dsimp only at hu ⊢
  have hrl : r < 2 * r + 1 := by omega
  have hir : i = ⟨r, hrl⟩ := Fin.ext hu
  subst hir
  have hbit_r : (⟨benesLevelBit r (⟨r, hrl⟩ : Fin (2 * r + 1)).val,
      benesLevelBit_lt (by omega)⟩ : Fin r) = ⟨r - 1, by omega⟩ := by
    apply Fin.ext
    dsimp
    rw [benesLevelBit_def]
    split_ifs <;> omega
  have hbit_rm1 : (⟨benesLevelBit r (⟨r - 1, by omega⟩ : Fin (2 * r + 1)).val,
      benesLevelBit_lt (by omega)⟩ : Fin r) = ⟨r - 1, by omega⟩ := by
    apply Fin.ext
    dsimp
    rw [benesLevelBit_def]
    split_ifs <;> omega
  constructor
  · intro hadj
    rcases benesGraph_adj_level_diff hadj with hj | hj
    · have hj1 : j = ⟨r + 1, by omega⟩ := Fin.ext hj
      rw [hj1] at hadj ⊢
      refine ⟨Or.inr rfl, ?_⟩
      have h := (benesGraph_adj_succ_iff rfl).mp hadj
      rwa [hbit_r] at h
    · have hj1 : j = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp at hj ⊢; omega)
      rw [hj1] at hadj ⊢
      refine ⟨Or.inl rfl, ?_⟩
      have hij : (⟨r, by omega⟩ : Fin (2 * r + 1)).val =
          (⟨r - 1, by omega⟩ : Fin (2 * r + 1)).val + 1 := by
        dsimp; omega
      have h := (benesGraph_adj_succ_iff hij).mp hadj.symm
      rw [hbit_rm1] at h
      rcases h with hst | hst
      · exact Or.inl hst.symm
      · right
        rw [hst, benesFlipBit_involutive]
  · rintro ⟨hj | hj, hst⟩
    · have hj1 : j = ⟨r - 1, by omega⟩ := Fin.ext hj
      rw [hj1]
      have hij : (⟨r, by omega⟩ : Fin (2 * r + 1)).val =
          (⟨r - 1, by omega⟩ : Fin (2 * r + 1)).val + 1 := by
        dsimp; omega
      refine SimpleGraph.Adj.symm ?_
      rw [benesGraph_adj_succ_iff hij, hbit_rm1]
      rcases hst with rfl | rfl
      · exact Or.inl rfl
      · right; exact (benesFlipBit_involutive _ _ _).symm
    · have hj1 : j = ⟨r + 1, by omega⟩ := Fin.ext hj
      rw [hj1, benesGraph_adj_succ_iff rfl, hbit_r]
      exact hst

end GeodesicHelpers

/-! ### 3. Boundary-Level and Middle-Level Geodesic Bounds -/

section GeodesicBounds

/-- Every geodesic in `benesGraph r` (`1 ≤ r`) contains at most `2` edges from
`benesLevelZeroEdges r`. -/
theorem card_filter_benesLevelZeroEdges_le_two {r : ℕ} (hr : 1 ≤ r)
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (p : (benesGraph r).Walk u v) (hp : p.IsGeodesic) :
    ((benesLevelZeroEdges r).filter (· ∈ p.edges)).card ≤ 2 := by
  by_contra! hgt
  let T := (benesLevelZeroEdges r).filter (· ∈ p.edges)
  have hadj_ne : ∀ ⦃x y : (Fin r → Bool) × Fin (2 * r + 1)⦄,
      (benesGraph r).Adj x y → x.2.val = 0 → y.2.val ≠ 0 := by
    intro x y hadj hx0
    rcases benesGraph_adj_level_diff hadj with h | h <;> omega
  obtain ⟨u', v', q, hq, a, b, ha2, hb, ha0, hb0⟩ :=
    exists_geodesic_two_indices_lt p hp (fun x ↦ x.2.val = 0) hadj_ne T
      (fun _ he ↦ (Finset.mem_filter.mp he).2)
      (fun _ he ↦ (mem_benesLevelZeroEdges.mp (Finset.mem_filter.mp he).1).2) hgt
  let k0 : Fin r := ⟨0, hr⟩
  let φ₀ : benesGraph r ≃g benesGraph r := benesBitFlipIso r (fun j ↦ decide (j.val = 0))
  have hφ₀ : ∀ w, φ₀ w = (benesFlipBit r w.1 k0, w.2) := by
    intro w
    rw [benesBitFlipIso_apply]
    refine Prod.ext ?_ rfl
    rw [benesFlipBit_eq_xor]
    funext j
    simp [k0, Fin.ext_iff]
  have hadj_a : (benesGraph r).Adj (q.getVert a) (φ₀ (q.getVert (a + 1))) := by
    obtain ⟨hlev, hst⟩ := (benesGraph_adj_zero_iff hr ha0).mp (q.adj_getVert_succ (by omega))
    rw [benesGraph_adj_zero_iff hr ha0, hφ₀]
    refine ⟨hlev, ?_⟩
    rcases hst with h | h
    · exact Or.inr (congrArg (fun s ↦ benesFlipBit r s k0) h)
    · left; rw [h, benesFlipBit_involutive]
  have hbm1_eq : q.getVert (b - 1 + 1) = q.getVert b := by
    congr 1; omega
  have hadj_bm1_raw : (benesGraph r).Adj (q.getVert b) (q.getVert (b - 1)) :=
    hbm1_eq ▸ (q.adj_getVert_succ (by omega : b - 1 < q.length)).symm
  have hadj_bm1 := (benesGraph_adj_zero_iff hr hb0).mp hadj_bm1_raw
  have hadj_bp1 := (benesGraph_adj_zero_iff hr hb0).mp (q.adj_getVert_succ hb)
  have hne : q.getVert (b - 1) ≠ q.getVert (b + 1) := by
    intro heq
    have hnodup := hq.isPath.support_nodup
    rw [q.getVert_eq_support_getElem (by omega), q.getVert_eq_support_getElem (by omega)] at heq
    have hidx := hnodup.getElem_inj_iff.mp heq
    omega
  have hφb : φ₀ (q.getVert (b - 1)) = q.getVert (b + 1) := by
    rw [hφ₀]
    refine Prod.ext ?_ (Fin.ext (by dsimp; omega))
    rcases hadj_bm1.2 with h1 | h1 <;> rcases hadj_bp1.2 with h2 | h2
    · exfalso; exact hne (Prod.ext (h1.trans h2.symm) (Fin.ext (by omega)))
    · rw [h1, h2]
    · rw [h1, h2, benesFlipBit_involutive]
    · exfalso; exact hne (Prod.ext (h1.trans h2.symm) (Fin.ext (by omega)))
  exact contradict_geodesic_shortcut hq ha2 hb φ₀ hadj_a hφb

/-- Every geodesic in `benesGraph r` (`1 ≤ r`) contains at most `2` edges from
`benesLevelLastEdges r`. -/
theorem card_filter_benesLevelLastEdges_le_two {r : ℕ} (hr : 1 ≤ r)
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (p : (benesGraph r).Walk u v) (hp : p.IsGeodesic) :
    ((benesLevelLastEdges r).filter (· ∈ p.edges)).card ≤ 2 := by
  let ρ := benesReflectIso r
  let T := (benesLevelLastEdges r).filter (· ∈ p.edges)
  let q := p.map ρ.toHom
  have hsub : T.image (Sym2.map ρ) ⊆ (benesLevelZeroEdges r).filter (· ∈ q.edges) := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨he₀_last, he₀_p⟩ := Finset.mem_filter.mp he₀
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [← map_reflect_mem_benesLevelLastEdges_iff]
      have hinv : Sym2.map ρ (Sym2.map ρ e₀) = e₀ := by
        have hρ_inv : ∀ x : (Fin r → Bool) × Fin (2 * r + 1), ρ (ρ x) = x := fun x ↦ by
          dsimp only [ρ]
          rw [benesReflectIso_apply, benesReflectIso_apply]
          exact Prod.ext rfl (Fin.ext (by dsimp; have := x.2.isLt; omega))
        induction e₀ using Sym2.ind with | _ a b =>
        simp [hρ_inv]
      rwa [hinv]
    · rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨e₀, he₀_p, rfl⟩
  calc
    T.card = (T.image (Sym2.map ρ)).card :=
      (Finset.card_image_of_injective T (sym2_map_injective_of_iso ρ)).symm
    _ ≤ ((benesLevelZeroEdges r).filter (· ∈ q.edges)).card := Finset.card_le_card hsub
    _ ≤ 2 := card_filter_benesLevelZeroEdges_le_two hr q (hp.map_iso ρ)

/-- Every geodesic in `benesGraph r` (`2 ≤ r`) contains at most `2` edges from
`benesBoundaryEdges r`. -/
theorem card_filter_benesBoundaryEdges_le_two {r : ℕ} (hr : 2 ≤ r)
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (p : (benesGraph r).Walk u v) (hp : p.IsGeodesic) :
    ((benesBoundaryEdges r).filter (· ∈ p.edges)).card ≤ 2 := by
  let T₀ := (benesLevelZeroEdges r).filter (· ∈ p.edges)
  let T₂ := (benesLevelLastEdges r).filter (· ∈ p.edges)
  have hsplit : (benesBoundaryEdges r).filter (· ∈ p.edges) = T₀ ∪ T₂ := by
    rw [benesBoundaryEdges, Finset.filter_union]
  rw [hsplit]
  by_cases h0 : T₀.Nonempty
  · by_cases h2 : T₂.Nonempty
    · obtain ⟨e₀, he₀⟩ := h0
      obtain ⟨e₂, he₂⟩ := h2
      obtain ⟨he₀_mem, he₀_p⟩ := Finset.mem_filter.mp he₀
      obtain ⟨he₂_mem, he₂_p⟩ := Finset.mem_filter.mp he₂
      obtain ⟨_, x₀, hx₀, hx₀_lvl⟩ := mem_benesLevelZeroEdges.mp he₀_mem
      obtain ⟨_, x₂, hx₂, hx₂_lvl⟩ := mem_benesLevelLastEdges.mp he₂_mem
      have hx₀_supp : x₀ ∈ p.support := Walk.mem_support_of_mem_edges he₀_p hx₀
      have hx₂_supp : x₂ ∈ p.support := Walk.mem_support_of_mem_edges he₂_p hx₂
      obtain ⟨a, ha_le, ha_eq⟩ : ∃ a ≤ p.length, p.getVert a = x₀ := by
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hx₀_supp
        have hkl : k ≤ p.length := by simp only [Walk.length_support] at hk; omega
        exact ⟨k, hkl, by rw [p.getVert_eq_support_getElem hkl, hkeq]⟩
      obtain ⟨b, hb_le, hb_eq⟩ : ∃ b ≤ p.length, p.getVert b = x₂ := by
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hx₂_supp
        have hkl : k ≤ p.length := by simp only [Walk.length_support] at hk; omega
        exact ⟨k, hkl, by rw [p.getVert_eq_support_getElem hkl, hkeq]⟩
      have hplen : p.length ≤ 2 * r := hp.symm ▸ dist_benesGraph_le r u v
      have hlevel_k : ∀ k ≤ p.length,
          (a = 0 ∧ b = 2 * r ∧ (p.getVert k).2.val = k) ∨
            (b = 0 ∧ a = 2 * r ∧ (p.getVert k).2.val = 2 * r - k) := by
        by_cases hab : a ≤ b
        · have hdiff := abs_sub_level_getVert_le p hab hb_le
          rw [ha_eq, hb_eq, hx₀_lvl, hx₂_lvl] at hdiff
          have ha0 : a = 0 := by omega
          have hb2r : b = 2 * r := by omega
          have hpl : p.length = 2 * r := by omega
          intro k hk
          left
          refine ⟨ha0, hb2r, ?_⟩
          have hk1 := abs_sub_level_getVert_le p (by omega : a ≤ k) hk
          have hk2 := abs_sub_level_getVert_le p (by omega : k ≤ b) (by omega)
          rw [ha_eq, hx₀_lvl, ha0] at hk1
          rw [hb_eq, hx₂_lvl, hb2r] at hk2
          omega
        · have hdiff := abs_sub_level_getVert_le p (by omega : b ≤ a) ha_le
          rw [ha_eq, hb_eq, hx₀_lvl, hx₂_lvl] at hdiff
          have hb0 : b = 0 := by omega
          have ha2r : a = 2 * r := by omega
          have hpl : p.length = 2 * r := by omega
          intro k hk
          right
          refine ⟨hb0, ha2r, ?_⟩
          have hk1 := abs_sub_level_getVert_le p (by omega : b ≤ k) hk
          have hk2 := abs_sub_level_getVert_le p (by omega : k ≤ a) (by omega)
          rw [hb_eq, hx₂_lvl, hb0] at hk1
          rw [ha_eq, hx₀_lvl, ha2r] at hk2
          omega
      have hT0_card : T₀.card ≤ 1 := by
        rcases hlevel_k 0 (Nat.zero_le _) with ⟨ha0, hb2r, _⟩ | ⟨hb0, ha2r, _⟩
        · have hsub0 : T₀ ⊆ {s(p.getVert 0, p.getVert 1)} := by
            intro e he
            rw [Finset.mem_singleton]
            obtain ⟨he_zero, he_p⟩ := Finset.mem_filter.mp he
            obtain ⟨_, z, hz, hz_lvl⟩ := mem_benesLevelZeroEdges.mp he_zero
            induction e using Sym2.ind with | _ x y =>
            obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert p).mp he_p
            have hz_idx : (p.getVert i).2.val = 0 ∨ (p.getVert (i + 1)).2.val = 0 := by
              have hzm : z ∈ s(p.getVert i, p.getVert (i + 1)) := heq.symm ▸ hz
              rcases Sym2.mem_iff.mp hzm with rfl | rfl
              · exact Or.inl hz_lvl
              · exact Or.inr hz_lvl
            have hi0 : i = 0 := by
              rcases hlevel_k i (by omega) with ⟨_, _, hli⟩ | ⟨_, _, hli⟩ <;>
                rcases hlevel_k (i + 1) (by omega) with ⟨_, _, hli1⟩ | ⟨_, _, hli1⟩ <;> omega
            rw [← heq, hi0]
          exact (Finset.card_le_card hsub0).trans_eq (Finset.card_singleton _)
        · have hsub0 : T₀ ⊆ {s(p.getVert (2 * r - 1), p.getVert (2 * r))} := by
            intro e he
            rw [Finset.mem_singleton]
            obtain ⟨he_zero, he_p⟩ := Finset.mem_filter.mp he
            obtain ⟨_, z, hz, hz_lvl⟩ := mem_benesLevelZeroEdges.mp he_zero
            induction e using Sym2.ind with | _ x y =>
            obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert p).mp he_p
            have hz_idx : (p.getVert i).2.val = 0 ∨ (p.getVert (i + 1)).2.val = 0 := by
              have hzm : z ∈ s(p.getVert i, p.getVert (i + 1)) := heq.symm ▸ hz
              rcases Sym2.mem_iff.mp hzm with rfl | rfl
              · exact Or.inl hz_lvl
              · exact Or.inr hz_lvl
            have hi2r : i = 2 * r - 1 := by
              rcases hlevel_k i (by omega) with ⟨_, _, hli⟩ | ⟨_, _, hli⟩ <;>
                rcases hlevel_k (i + 1) (by omega) with ⟨_, _, hli1⟩ | ⟨_, _, hli1⟩ <;> omega
            rw [← heq, hi2r, show 2 * r - 1 + 1 = 2 * r by omega]
          exact (Finset.card_le_card hsub0).trans_eq (Finset.card_singleton _)
      have hT2_card : T₂.card ≤ 1 := by
        rcases hlevel_k 0 (Nat.zero_le _) with ⟨ha0, hb2r, _⟩ | ⟨hb0, ha2r, _⟩
        · have hsub2 : T₂ ⊆ {s(p.getVert (2 * r - 1), p.getVert (2 * r))} := by
            intro e he
            rw [Finset.mem_singleton]
            obtain ⟨he_last, he_p⟩ := Finset.mem_filter.mp he
            obtain ⟨_, z, hz, hz_lvl⟩ := mem_benesLevelLastEdges.mp he_last
            induction e using Sym2.ind with | _ x y =>
            obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert p).mp he_p
            have hz_idx : (p.getVert i).2.val = 2 * r ∨ (p.getVert (i + 1)).2.val = 2 * r := by
              have hzm : z ∈ s(p.getVert i, p.getVert (i + 1)) := heq.symm ▸ hz
              rcases Sym2.mem_iff.mp hzm with rfl | rfl
              · exact Or.inl hz_lvl
              · exact Or.inr hz_lvl
            have hi2r : i = 2 * r - 1 := by
              rcases hlevel_k i (by omega) with ⟨_, _, hli⟩ | ⟨_, _, hli⟩ <;>
                rcases hlevel_k (i + 1) (by omega) with ⟨_, _, hli1⟩ | ⟨_, _, hli1⟩ <;> omega
            rw [← heq, hi2r, show 2 * r - 1 + 1 = 2 * r by omega]
          exact (Finset.card_le_card hsub2).trans_eq (Finset.card_singleton _)
        · have hsub2 : T₂ ⊆ {s(p.getVert 0, p.getVert 1)} := by
            intro e he
            rw [Finset.mem_singleton]
            obtain ⟨he_last, he_p⟩ := Finset.mem_filter.mp he
            obtain ⟨_, z, hz, hz_lvl⟩ := mem_benesLevelLastEdges.mp he_last
            induction e using Sym2.ind with | _ x y =>
            obtain ⟨i, hi, heq⟩ := (mem_edges_iff_exists_getVert p).mp he_p
            have hz_idx : (p.getVert i).2.val = 2 * r ∨ (p.getVert (i + 1)).2.val = 2 * r := by
              have hzm : z ∈ s(p.getVert i, p.getVert (i + 1)) := heq.symm ▸ hz
              rcases Sym2.mem_iff.mp hzm with rfl | rfl
              · exact Or.inl hz_lvl
              · exact Or.inr hz_lvl
            have hi0 : i = 0 := by
              rcases hlevel_k i (by omega) with ⟨_, _, hli⟩ | ⟨_, _, hli⟩ <;>
                rcases hlevel_k (i + 1) (by omega) with ⟨_, _, hli1⟩ | ⟨_, _, hli1⟩ <;> omega
            rw [← heq, hi0]
          exact (Finset.card_le_card hsub2).trans_eq (Finset.card_singleton _)
      exact (Finset.card_union_le T₀ T₂).trans (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h2, Finset.union_empty]
      exact card_filter_benesLevelZeroEdges_le_two (by omega) p hp
  · rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.empty_union]
    exact card_filter_benesLevelLastEdges_le_two (by omega) p hp

/-- For `2 ≤ r`, `benesBoundaryEdges r` is an edge `3`-general position set of `benesGraph r`. -/
theorem isEdgeKGeneralPositionSet_benesBoundaryEdges {r : ℕ} (hr : 2 ≤ r) :
    IsEdgeKGeneralPositionSet (benesGraph r) 3 (benesBoundaryEdges r : Set _) := by
  rw [isEdgeKGeneralPositionSet_finset_iff]
  refine ⟨benesBoundaryEdges_subset_edgeSet r, fun u v p hp ↦ ?_⟩
  exact card_filter_benesBoundaryEdges_le_two hr p hp

/-- Every geodesic in `benesGraph r` (`1 ≤ r`) contains at most `2` edges from
`benesMiddleEdges r`. -/
theorem card_filter_benesMiddleEdges_le_two {r : ℕ} (hr : 1 ≤ r)
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (p : (benesGraph r).Walk u v) (hp : p.IsGeodesic) :
    ((benesMiddleEdges r).filter (· ∈ p.edges)).card ≤ 2 := by
  by_contra! hgt
  let T := (benesMiddleEdges r).filter (· ∈ p.edges)
  have hadj_ne : ∀ ⦃x y : (Fin r → Bool) × Fin (2 * r + 1)⦄,
      (benesGraph r).Adj x y → x.2.val = r → y.2.val ≠ r := by
    intro x y hadj hxr
    rcases benesGraph_adj_level_diff hadj with h | h <;> omega
  obtain ⟨u', v', q, hq, a, b, ha2, hb, har, hbr⟩ :=
    exists_geodesic_two_indices_lt p hp (fun x ↦ x.2.val = r) hadj_ne T
      (fun _ he ↦ (Finset.mem_filter.mp he).2)
      (fun _ he ↦ (mem_benesMiddleEdges.mp (Finset.mem_filter.mp he).1).2) hgt
  let km : Fin r := ⟨r - 1, by omega⟩
  let φ_mid : benesGraph r ≃g benesGraph r := benesBitFlipIso r (fun j ↦ decide (j.val = r - 1))
  let ρ : benesGraph r ≃g benesGraph r := benesReflectIso r
  have hφ_mid : ∀ w, φ_mid w = (benesFlipBit r w.1 km, w.2) := by
    intro w
    rw [benesBitFlipIso_apply]
    refine Prod.ext ?_ rfl
    rw [benesFlipBit_eq_xor]
    funext j
    simp [km, Fin.ext_iff]
  have hρ : ∀ w : (Fin r → Bool) × Fin (2 * r + 1),
      ρ w = (w.1, ⟨2 * r - w.2.val, by omega⟩) :=
    fun w ↦ benesReflectIso_apply r w
  have hpres : ∀ ψ : benesGraph r ≃g benesGraph r,
      (ψ = φ_mid ∨ ψ = ρ ∨ ψ = φ_mid.trans ρ) →
      ∀ {x w}, x.2.val = r → (benesGraph r).Adj x w → (benesGraph r).Adj x (ψ w) := by
    intro ψ hψ x w hxr hadj
    obtain ⟨hlev, hst⟩ := (benesGraph_adj_middle_iff hr hxr).mp hadj
    rw [benesGraph_adj_middle_iff hr hxr]
    rcases hψ with rfl | rfl | rfl
    · rw [hφ_mid]
      refine ⟨hlev, ?_⟩
      rcases hst with h | h
      · exact Or.inr (congrArg (fun s ↦ benesFlipBit r s km) h)
      · left; rw [h, benesFlipBit_involutive]
    · rw [hρ]
      refine ⟨?_, hst⟩
      dsimp only
      rcases hlev with h | h <;> [right; left] <;> omega
    · rw [RelIso.trans_apply, hφ_mid, hρ]
      refine ⟨?_, ?_⟩
      · dsimp only
        rcases hlev with h | h <;> [right; left] <;> omega
      · dsimp only
        rcases hst with h | h
        · exact Or.inr (congrArg (fun s ↦ benesFlipBit r s km) h)
        · left; rw [h, benesFlipBit_involutive]
  have hbm1_eq : q.getVert (b - 1 + 1) = q.getVert b := by congr 1; omega
  have hadj_bm1_raw : (benesGraph r).Adj (q.getVert b) (q.getVert (b - 1)) :=
    hbm1_eq ▸ (q.adj_getVert_succ (by omega : b - 1 < q.length)).symm
  have hadj_bm1 := (benesGraph_adj_middle_iff hr hbr).mp hadj_bm1_raw
  have hadj_bp1 := (benesGraph_adj_middle_iff hr hbr).mp (q.adj_getVert_succ hb)
  have hne : q.getVert (b - 1) ≠ q.getVert (b + 1) := by
    intro heq
    have hnodup := hq.isPath.support_nodup
    rw [q.getVert_eq_support_getElem (by omega), q.getVert_eq_support_getElem (by omega)] at heq
    have hidx := hnodup.getElem_inj_iff.mp heq
    omega
  have hchoice : ∃ ψ : benesGraph r ≃g benesGraph r,
      (ψ = φ_mid ∨ ψ = ρ ∨ ψ = φ_mid.trans ρ) ∧ ψ (q.getVert (b - 1)) = q.getVert (b + 1) := by
    have hst_eq : (q.getVert (b - 1)).1 ≠ (q.getVert (b + 1)).1 →
        benesFlipBit r (q.getVert (b - 1)).1 km = (q.getVert (b + 1)).1 := by
      intro hne_st
      rcases hadj_bm1.2 with hs1 | hs1 <;> rcases hadj_bp1.2 with hs2 | hs2
      · exact (hne_st (hs1.trans hs2.symm)).elim
      · rw [hs1, hs2]
      · rw [hs1, hs2, benesFlipBit_involutive]
      · exact (hne_st (hs1.trans hs2.symm)).elim
    by_cases hlev : (q.getVert (b - 1)).2.val = (q.getVert (b + 1)).2.val
    · have hne_st : (q.getVert (b - 1)).1 ≠ (q.getVert (b + 1)).1 :=
        fun h ↦ hne (Prod.ext h (Fin.ext hlev))
      refine ⟨φ_mid, Or.inl rfl, ?_⟩
      rw [hφ_mid]
      exact Prod.ext (hst_eq hne_st) (Fin.ext (by dsimp; exact hlev))
    · have hlev_refl : 2 * r - (q.getVert (b - 1)).2.val = (q.getVert (b + 1)).2.val := by
        rcases hadj_bm1.1 with hl1 | hl1 <;> rcases hadj_bp1.1 with hl2 | hl2 <;> omega
      by_cases hrow : (q.getVert (b - 1)).1 = (q.getVert (b + 1)).1
      · refine ⟨ρ, Or.inr (Or.inl rfl), ?_⟩
        rw [hρ]
        exact Prod.ext hrow (Fin.ext (by dsimp; exact hlev_refl))
      · refine ⟨φ_mid.trans ρ, Or.inr (Or.inr rfl), ?_⟩
        rw [RelIso.trans_apply, hφ_mid, hρ]
        exact Prod.ext (hst_eq hrow) (Fin.ext (by dsimp; exact hlev_refl))
  obtain ⟨ψ, hψ, hψb⟩ := hchoice
  exact contradict_geodesic_shortcut hq ha2 hb ψ
    (hpres ψ hψ har (q.adj_getVert_succ (by omega))) hψb

/-- For `2 ≤ r`, `benesFiveGPEdgeSet r` is an edge `5`-general position set of `benesGraph r`. -/
theorem isEdgeKGeneralPositionSet_benesFiveGPEdgeSet {r : ℕ} (hr : 2 ≤ r) :
    IsEdgeKGeneralPositionSet (benesGraph r) 5 (benesFiveGPEdgeSet r : Set _) := by
  rw [isEdgeKGeneralPositionSet_finset_iff]
  refine ⟨benesFiveGPEdgeSet_subset_edgeSet r, fun u v p hp ↦ ?_⟩
  rw [benesFiveGPEdgeSet, Finset.filter_union]
  calc
    ((benesBoundaryEdges r).filter (· ∈ p.edges) ∪
        (benesMiddleEdges r).filter (· ∈ p.edges)).card
        ≤ ((benesBoundaryEdges r).filter (· ∈ p.edges)).card +
          ((benesMiddleEdges r).filter (· ∈ p.edges)).card := Finset.card_union_le _ _
    _ ≤ 2 + 2 := Nat.add_le_add
      (card_filter_benesBoundaryEdges_le_two hr p hp)
      (card_filter_benesMiddleEdges_le_two (by omega) p hp)
    _ = 5 - 1 := by norm_num

end GeodesicBounds

/-! ### 4. Main Theorems -/

section MainTheorems

private lemma benes_cover_partition_bounds {r : ℕ} (hr : 2 ≤ r) :
    edgeGeodesicCoverNum (benesGraph r) = 2 ^ (r + 1) ∧
      edgeGeodesicPartitionNum (benesGraph r) = 2 ^ (r + 1) := by
  have h5_lb : 2 ^ (r + 3) ≤ edgeKGeneralPositionNum (benesGraph r) 5 := by
    calc
      2 ^ (r + 3) = (benesFiveGPEdgeSet r).card := (card_benesFiveGPEdgeSet hr).symm
      _ ≤ edgeKGeneralPositionNum (benesGraph r) 5 :=
        (isEdgeKGeneralPositionSet_benesFiveGPEdgeSet hr).card_le_edgeKGeneralPositionNum
  have hdual := edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum_le_partition (benesGraph r) 5
  have hpart_ub := edgeGeodesicPartitionNum_benesGraph_le (show 1 ≤ r by omega)
  have hpow : 2 ^ (r + 3) = 4 * 2 ^ (r + 1) := by
    rw [show r + 3 = (r + 1) + 2 by omega, pow_add]
    ring
  have hcov_lb : 2 ^ (r + 1) ≤ edgeGeodesicCoverNum (benesGraph r) := by
    have hmul : 4 * 2 ^ (r + 1) ≤ 4 * edgeGeodesicCoverNum (benesGraph r) := by
      calc
        4 * 2 ^ (r + 1) = 2 ^ (r + 3) := hpow.symm
        _ ≤ edgeKGeneralPositionNum (benesGraph r) 5 := h5_lb
        _ ≤ (5 - 1) * edgeGeodesicCoverNum (benesGraph r) := hdual.1
        _ = 4 * edgeGeodesicCoverNum (benesGraph r) := by norm_num
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hle := edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum (benesGraph r)
  exact ⟨le_antisymm (hle.trans hpart_ub) hcov_lb, le_antisymm hpart_ub (hcov_lb.trans hle)⟩

/-- **Theorem (`thm:BenesGcovere`, cover part)**: If `r ≥ 3`, then
`edgeGeodesicCoverNum (benesGraph r) = 2 ^ (r + 1)`. -/
theorem edgeGeodesicCoverNum_benesGraph {r : ℕ} (hr : 3 ≤ r) :
    edgeGeodesicCoverNum (benesGraph r) = 2 ^ (r + 1) :=
  (benes_cover_partition_bounds (by omega)).1

/-- **Theorem (`thm:BenesGcovere`, partition part)**: If `r ≥ 3`, then
`edgeGeodesicPartitionNum (benesGraph r) = 2 ^ (r + 1)`. -/
theorem edgeGeodesicPartitionNum_benesGraph {r : ℕ} (hr : 3 ≤ r) :
    edgeGeodesicPartitionNum (benesGraph r) = 2 ^ (r + 1) :=
  (benes_cover_partition_bounds (by omega)).2

/-- **Theorem (`thm:BenesGcovere`)**: If `r ≥ 3`, then
`edgeGeodesicCoverNum (benesGraph r) = edgeGeodesicPartitionNum (benesGraph r) = 2 ^ (r + 1)`. -/
theorem edgeGeodesicCoverNum_eq_edgeGeodesicPartitionNum_benesGraph {r : ℕ} (hr : 3 ≤ r) :
    edgeGeodesicCoverNum (benesGraph r) = edgeGeodesicPartitionNum (benesGraph r) ∧
      edgeGeodesicPartitionNum (benesGraph r) = 2 ^ (r + 1) := by
  have h := benes_cover_partition_bounds (show 2 ≤ r by omega)
  exact ⟨h.1.trans h.2.symm, h.2⟩

/-- **Theorem (`thm:benes-gpe`, case `k = 3`)**: For `r ≥ 3`,
`edgeKGeneralPositionNum (benesGraph r) 3 = 2 ^ (r + 2)`. -/
theorem edgeKGeneralPositionNum_benesGraph_three {r : ℕ} (hr : 3 ≤ r) :
    edgeKGeneralPositionNum (benesGraph r) 3 = (3 - 1) * 2 ^ (r + 1) := by
  have hlb : (3 - 1) * 2 ^ (r + 1) ≤ edgeKGeneralPositionNum (benesGraph r) 3 := by
    calc
      (3 - 1) * 2 ^ (r + 1) = 2 ^ (r + 2) := by rw [pow_succ]; ring
      _ = (benesBoundaryEdges r).card := (card_benesBoundaryEdges (by omega)).symm
      _ ≤ edgeKGeneralPositionNum (benesGraph r) 3 :=
        (isEdgeKGeneralPositionSet_benesBoundaryEdges (by omega)).card_le_edgeKGeneralPositionNum
  have hub : edgeKGeneralPositionNum (benesGraph r) 3 ≤ (3 - 1) * 2 ^ (r + 1) := by
    calc
      edgeKGeneralPositionNum (benesGraph r) 3
          ≤ (3 - 1) * edgeGeodesicCoverNum (benesGraph r) :=
        edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum (benesGraph r) 3
      _ = (3 - 1) * 2 ^ (r + 1) := by rw [edgeGeodesicCoverNum_benesGraph hr]
  exact le_antisymm hub hlb

/-- **Theorem (`thm:benes-gpe`, case `k = 5`)**: For `r ≥ 3`,
`edgeKGeneralPositionNum (benesGraph r) 5 = 4 * 2 ^ (r + 1)`. -/
theorem edgeKGeneralPositionNum_benesGraph_five {r : ℕ} (hr : 3 ≤ r) :
    edgeKGeneralPositionNum (benesGraph r) 5 = (5 - 1) * 2 ^ (r + 1) := by
  have hlb : (5 - 1) * 2 ^ (r + 1) ≤ edgeKGeneralPositionNum (benesGraph r) 5 := by
    calc
      (5 - 1) * 2 ^ (r + 1) = 2 ^ (r + 3) := by
        rw [show r + 3 = (r + 1) + 2 by omega, pow_add]; ring
      _ = (benesFiveGPEdgeSet r).card := (card_benesFiveGPEdgeSet (by omega)).symm
      _ ≤ edgeKGeneralPositionNum (benesGraph r) 5 :=
        (isEdgeKGeneralPositionSet_benesFiveGPEdgeSet (by omega)).card_le_edgeKGeneralPositionNum
  have hub : edgeKGeneralPositionNum (benesGraph r) 5 ≤ (5 - 1) * 2 ^ (r + 1) := by
    calc
      edgeKGeneralPositionNum (benesGraph r) 5
          ≤ (5 - 1) * edgeGeodesicCoverNum (benesGraph r) :=
        edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum (benesGraph r) 5
      _ = (5 - 1) * 2 ^ (r + 1) := by rw [edgeGeodesicCoverNum_benesGraph hr]
  exact le_antisymm hub hlb

/-- **Theorem (`thm:benes-gpe`)**: For `r ≥ 3` and `k ∈ {3, 5}`,
`edgeKGeneralPositionNum (benesGraph r) k = (k - 1) * 2 ^ (r + 1)`. -/
theorem edgeKGeneralPositionNum_benesGraph {r k : ℕ} (hr : 3 ≤ r) (hk : k = 3 ∨ k = 5) :
    edgeKGeneralPositionNum (benesGraph r) k = (k - 1) * 2 ^ (r + 1) := by
  rcases hk with rfl | rfl
  · exact edgeKGeneralPositionNum_benesGraph_three hr
  · exact edgeKGeneralPositionNum_benesGraph_five hr

/-- Set-membership variant of `edgeKGeneralPositionNum_benesGraph` for `k ∈ ({3, 5} : Set ℕ)`. -/
theorem edgeKGeneralPositionNum_benesGraph_mem {r k : ℕ} (hr : 3 ≤ r)
    (hk : k ∈ ({3, 5} : Set ℕ)) :
    edgeKGeneralPositionNum (benesGraph r) k = (k - 1) * 2 ^ (r + 1) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  exact edgeKGeneralPositionNum_benesGraph hr hk

end MainTheorems

end Papers.arxiv_2207_07357
