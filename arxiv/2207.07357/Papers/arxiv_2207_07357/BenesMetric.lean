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

public import Papers.arxiv_2207_07357.Defs
public import Papers.arxiv_2207_07357.PreliminaryBounds

/-!
# Metric Structure, Edge Counts, and Diametral Geodesic Partition of Benes Networks

This module develops the structural, metric, and geodesic-partition theory for the $r$-dimensional
Benes network `benesGraph r` ($\mathrm{BN}(r)$) needed for Section 5 of
`Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`):

1. **Automorphisms, vertex degrees, and level edge sets**: bit-flip automorphisms
   `benesBitFlipIso`, level-$k$ edge sets `benesLevelEdges`, boundary and middle edge sets
   (`benesLevelZeroEdges`, `benesLevelLastEdges`, `benesMiddleEdges`), pairwise disjointness for
   `2 ≤ r`, vertex degrees (`2` on levels `0` and `2 * r`, `4` on interior levels for `1 ≤ r`),
   vertex count `(2 * r + 1) * 2 ^ r`, and edge count `r * 2 ^ (r + 2)`.
2. **Connectivity and diameter**: explicit shortest-path routing proving
   `(benesGraph r).Connected`, `dist_benesGraph_le` ($\le 2r$), `abs_sub_level_le_dist_benesGraph`,
   and `diam_benesGraph` ($\mathrm{diam}(\mathrm{BN}(r)) = 2r$).
3. **Explicit $2^{r+1}$ diametral edge geodesic partition**: the straight-then-cross paths
   `benesStraightCrossWalk` and cross-then-straight paths `benesCrossStraightWalk`, yielding an
   edge geodesic partition of cardinality `2 ^ (r + 1)` and `edgeGeodesicPartitionNum_benesGraph_le`
   for `1 ≤ r`.

## Main declarations

* `Papers.arxiv_2207_07357.benesBitFlipIso`
* `Papers.arxiv_2207_07357.benesLevelEdges`,
  `Papers.arxiv_2207_07357.benesLevelZeroEdges`,
  `Papers.arxiv_2207_07357.benesLevelLastEdges`,
  `Papers.arxiv_2207_07357.benesMiddleEdges`
* `Papers.arxiv_2207_07357.card_benesVertex`,
  `Papers.arxiv_2207_07357.card_edgeFinset_benesGraph`
* `Papers.arxiv_2207_07357.connected_benesGraph`,
  `Papers.arxiv_2207_07357.dist_benesGraph_le`,
  `Papers.arxiv_2207_07357.diam_benesGraph`
* `Papers.arxiv_2207_07357.benesStraightCrossWalk`,
  `Papers.arxiv_2207_07357.benesCrossStraightWalk`,
  `Papers.arxiv_2207_07357.benesDiametralPartition`,
  `Papers.arxiv_2207_07357.isEdgeGeodesicPartition_benesDiametralPartition`,
  `Papers.arxiv_2207_07357.edgeGeodesicPartitionNum_benesGraph_le`

## Source correspondence

Corresponds to the structural preliminaries and first half of the proof of
`\label{thm:BenesGcovere}` in Section 5 of
`Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07357

open SimpleGraph

/-! ### 1. Automorphisms, Adjacency Characterization, and Edge Counts -/

section StructureAndCounts

/-- Number of vertices of `benesGraph r`: `(2 * r + 1) * 2 ^ r`. -/
theorem card_benesVertex (r : ℕ) :
    Fintype.card ((Fin r → Bool) × Fin (2 * r + 1)) = (2 * r + 1) * 2 ^ r := by
  simp [Fintype.card_prod, Fintype.card_pi, mul_comm]

/-- Bit-flip graph automorphism `(s, i) ↦ (fun j ↦ xor (s j) (mask j), i)` of `benesGraph r`. -/
def benesBitFlipIso (r : ℕ) (mask : Fin r → Bool) : benesGraph r ≃g benesGraph r where
  toFun u := (fun j ↦ xor (u.1 j) (mask j), u.2)
  invFun u := (fun j ↦ xor (u.1 j) (mask j), u.2)
  left_inv u := by
    apply Prod.ext
    · funext j; simp
    · rfl
  right_inv u := by
    apply Prod.ext
    · funext j; simp
    · rfl
  map_rel_iff' {u v} := by
    have hxor : ∀ a b c : Bool, xor a c = xor b c ↔ a = b := by
      intro a b c; cases a <;> cases b <;> cases c <;> decide
    simp only [Equiv.coe_fn_mk, benesGraph_adj]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left; exact ⟨h1, h2, fun j hj ↦ (hxor _ _ _).mp (h3 j hj)⟩
      · right; exact ⟨h1, h2, fun j hj ↦ (hxor _ _ _).mp (h3 j hj)⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left; exact ⟨h1, h2, fun j hj ↦ (hxor _ _ _).mpr (h3 j hj)⟩
      · right; exact ⟨h1, h2, fun j hj ↦ (hxor _ _ _).mpr (h3 j hj)⟩

@[simp, grind =]
theorem benesBitFlipIso_apply (r : ℕ) (mask : Fin r → Bool)
    (u : (Fin r → Bool) × Fin (2 * r + 1)) :
    benesBitFlipIso r mask u = (fun j ↦ xor (u.1 j) (mask j), u.2) := by
  rfl

@[simp, grind =]
theorem benesBitFlipIso_symm (r : ℕ) (mask : Fin r → Bool) :
    (benesBitFlipIso r mask).symm = benesBitFlipIso r mask := by
  rfl

/-- Flip coordinate `k` of a binary string `s : Fin r → Bool`. -/
def benesFlipBit (r : ℕ) (s : Fin r → Bool) (k : Fin r) : Fin r → Bool :=
  Function.update s k (!(s k))

theorem benesFlipBit_def (r : ℕ) (s : Fin r → Bool) (k : Fin r) :
    benesFlipBit r s k = Function.update s k (!(s k)) := by
  rfl

@[simp]
theorem benesFlipBit_self (r : ℕ) (s : Fin r → Bool) (k : Fin r) :
    benesFlipBit r s k k = !(s k) := by
  simp [benesFlipBit_def]

@[simp]
theorem benesFlipBit_ne (r : ℕ) (s : Fin r → Bool) {k j : Fin r} (hj : j ≠ k) :
    benesFlipBit r s k j = s j := by
  simp [benesFlipBit_def, hj]

@[simp]
theorem benesFlipBit_involutive (r : ℕ) (s : Fin r → Bool) (k : Fin r) :
    benesFlipBit r (benesFlipBit r s k) k = s := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

theorem benesFlipBit_ne_self (r : ℕ) (s : Fin r → Bool) (k : Fin r) :
    benesFlipBit r s k ≠ s := by
  intro h
  have := congrFun h k
  simp at this

theorem benesFlipBit_eq_xor (r : ℕ) (s : Fin r → Bool) (k : Fin r) :
    benesFlipBit r s k = fun j ↦ xor (s j) (decide (j = k)) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

theorem benesGraph_adj_level_diff {r : ℕ} {u v : (Fin r → Bool) × Fin (2 * r + 1)}
    (hadj : (benesGraph r).Adj u v) :
    v.2.val = u.2.val + 1 ∨ u.2.val = v.2.val + 1 := by
  rw [benesGraph_adj] at hadj
  rcases hadj with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

theorem benesGraph_adj_straight {r : ℕ} {s : Fin r → Bool} {i j : Fin (2 * r + 1)}
    (hij : j.val = i.val + 1) :
    (benesGraph r).Adj (s, i) (s, j) := by
  have hi : i.val < 2 * r + 1 := i.isLt
  have hj : j.val < 2 * r + 1 := j.isLt
  rw [benesGraph_adj]
  exact Or.inl ⟨hij, by dsimp; omega, fun _ _ ↦ rfl⟩

theorem benesGraph_adj_cross {r : ℕ} {s : Fin r → Bool} {i j : Fin (2 * r + 1)}
    (hij : j.val = i.val + 1) :
    (benesGraph r).Adj (s, i)
      (benesFlipBit r s ⟨benesLevelBit r i.val, benesLevelBit_lt (by have := j.isLt; omega)⟩,
        j) := by
  have hi : i.val < 2 * r + 1 := i.isLt
  have hj : j.val < 2 * r + 1 := j.isLt
  rw [benesGraph_adj]
  refine Or.inl ⟨hij, by dsimp; omega, fun k hk ↦ ?_⟩
  have hne : k ≠ ⟨benesLevelBit r i.val, benesLevelBit_lt (by omega)⟩ :=
    fun h ↦ hk (congrArg Fin.val h)
  simp [hne]

theorem benesGraph_adj_succ_iff {r : ℕ} {s t : Fin r → Bool} {i j : Fin (2 * r + 1)}
    (hij : j.val = i.val + 1) :
    (benesGraph r).Adj (s, i) (t, j) ↔
      t = s ∨ t = benesFlipBit r s
        ⟨benesLevelBit r i.val, benesLevelBit_lt (by have := j.isLt; omega)⟩ := by
  have hi : i.val < 2 * r + 1 := i.isLt
  have hj : j.val < 2 * r + 1 := j.isLt
  constructor
  · intro hadj
    rw [benesGraph_adj] at hadj
    rcases hadj with ⟨_, _, hagree⟩ | ⟨hji, _⟩
    · let b : Fin r := ⟨benesLevelBit r i.val, benesLevelBit_lt (by omega)⟩
      by_cases hb : t b = s b
      · left; funext k
        by_cases hk : k = b
        · exact hk ▸ hb
        · exact (hagree k (fun hval ↦ hk (Fin.ext hval))).symm
      · right; funext k
        by_cases hk : k = b
        · rw [hk]
          change t b = benesFlipBit r s b b
          rw [benesFlipBit_self]
          cases htb : t b <;> cases hsb : s b <;> simp_all
        · change t k = benesFlipBit r s b k
          rw [benesFlipBit_ne r s hk]
          exact (hagree k (fun hval ↦ hk (Fin.ext hval))).symm
    · dsimp at hji; omega
  · rintro (rfl | rfl)
    · exact benesGraph_adj_straight hij
    · exact benesGraph_adj_cross hij

private def isEdgeBetweenLevels (r k : ℕ) :
    Sym2 ((Fin r → Bool) × Fin (2 * r + 1)) → Bool :=
  Sym2.lift
    ⟨fun u v ↦ decide ((u.2.val = k ∧ v.2.val = k + 1) ∨ (v.2.val = k ∧ u.2.val = k + 1)),
     fun u v ↦ by simp [or_comm]⟩

private lemma isEdgeBetweenLevels_mk (r k : ℕ) (u v : (Fin r → Bool) × Fin (2 * r + 1)) :
    isEdgeBetweenLevels r k s(u, v) =
      decide ((u.2.val = k ∧ v.2.val = k + 1) ∨ (v.2.val = k ∧ u.2.val = k + 1)) := by
  rfl

private def hasVertexAtLevel (r m : ℕ) :
    Sym2 ((Fin r → Bool) × Fin (2 * r + 1)) → Bool :=
  Sym2.lift
    ⟨fun u v ↦ decide (u.2.val = m ∨ v.2.val = m),
     fun u v ↦ by simp [or_comm]⟩

private lemma hasVertexAtLevel_mk (r m : ℕ) (u v : (Fin r → Bool) × Fin (2 * r + 1)) :
    hasVertexAtLevel r m s(u, v) = decide (u.2.val = m ∨ v.2.val = m) := by
  rfl

/-- Edges of `benesGraph r` between levels `k` and `k + 1` (`0 ≤ k < 2 * r`). -/
def benesLevelEdges (r k : ℕ) : Finset (Sym2 ((Fin r → Bool) × Fin (2 * r + 1))) :=
  (benesGraph r).edgeFinset.filter (fun e ↦ isEdgeBetweenLevels r k e = true)

theorem mem_benesLevelEdges {r k : ℕ} {e : Sym2 ((Fin r → Bool) × Fin (2 * r + 1))} :
    e ∈ benesLevelEdges r k ↔
      e ∈ (benesGraph r).edgeSet ∧ ∃ u v, e = s(u, v) ∧ u.2.val = k ∧ v.2.val = k + 1 := by
  rw [benesLevelEdges, Finset.mem_filter, mem_edgeFinset]
  refine and_congr_right fun _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  rw [isEdgeBetweenLevels_mk, decide_eq_true_eq]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, b, rfl, ha, hb⟩
    · exact ⟨b, a, Sym2.eq_swap, hb, ha⟩
  · rintro ⟨u, v, heq, hu, hv⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩

theorem benesLevelEdges_disjoint {r k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (benesLevelEdges r k₁) (benesLevelEdges r k₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨_, u₁, v₁, heq₁, hu₁, hv₁⟩ := mem_benesLevelEdges.mp he₁
  obtain ⟨_, u₂, v₂, heq₂, hu₂, hv₂⟩ := mem_benesLevelEdges.mp he₂
  have heq : s(u₁, v₁) = s(u₂, v₂) := heq₁.symm.trans heq₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem edgeFinset_benesGraph_eq_biUnion (r : ℕ) :
    (benesGraph r).edgeFinset = (Finset.range (2 * r)).biUnion (benesLevelEdges r) := by
  ext e
  rw [mem_edgeFinset, Finset.mem_biUnion]
  constructor
  · intro he
    induction e using Sym2.ind with | _ a b =>
    have hadj : (benesGraph r).Adj a b := (benesGraph r).mem_edgeSet.mp he
    rw [benesGraph_adj] at hadj
    rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact ⟨a.2.val, Finset.mem_range.mpr h2,
        mem_benesLevelEdges.mpr ⟨he, a, b, rfl, rfl, h1⟩⟩
    · exact ⟨b.2.val, Finset.mem_range.mpr h2,
        mem_benesLevelEdges.mpr ⟨he, b, a, Sym2.eq_swap, rfl, h1⟩⟩
  · rintro ⟨k, _, hk⟩
    exact (mem_benesLevelEdges.mp hk).1

/-- Each level `k < 2 * r` of `benesGraph r` contains exactly `2 ^ (r + 1)` edges. -/
theorem card_benesLevelEdges {r k : ℕ} (hk : k < 2 * r) :
    (benesLevelEdges r k).card = 2 ^ (r + 1) := by
  let mkEdge : (Fin r → Bool) × Bool → Sym2 ((Fin r → Bool) × Fin (2 * r + 1)) := fun p ↦
    let u : (Fin r → Bool) × Fin (2 * r + 1) := (p.1, ⟨k, by omega⟩)
    let v : (Fin r → Bool) × Fin (2 * r + 1) :=
      (if p.2 then benesFlipBit r p.1 ⟨benesLevelBit r k, benesLevelBit_lt hk⟩ else p.1,
        ⟨k + 1, by omega⟩)
    s(u, v)
  have hmk_inj : Function.Injective mkEdge := by
    rintro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ heq
    dsimp only [mkEdge] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs : s₁ = s₂ := congrArg Prod.fst h1
      subst hs
      have hfst := congrArg Prod.fst h2
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfst
      · rfl
      · exact (benesFlipBit_ne_self r s₁ _ hfst.symm).elim
      · exact (benesFlipBit_ne_self r s₁ _ hfst).elim
      · rfl
    · exfalso
      have := congrArg (fun x ↦ x.2.val) h1
      dsimp only at this
      omega
  have hset : benesLevelEdges r k = Finset.univ.image mkEdge := by
    ext e
    rw [mem_benesLevelEdges, Finset.mem_image]
    constructor
    · rintro ⟨he, u, v, rfl, hu, hv⟩
      have hadj : (benesGraph r).Adj u v := (benesGraph r).mem_edgeSet.mp he
      rcases u with ⟨su, iu⟩
      rcases v with ⟨sv, iv⟩
      dsimp only at hu hv
      have hk0 : k < 2 * r + 1 := by omega
      have hk1 : k + 1 < 2 * r + 1 := by omega
      have hi : iu = ⟨k, hk0⟩ := Fin.ext hu
      have hj : iv = ⟨k + 1, hk1⟩ := Fin.ext hv
      rw [hi, hj] at hadj
      rcases (benesGraph_adj_succ_iff rfl).mp hadj with hst | hst
      · refine ⟨(su, false), Finset.mem_univ _, ?_⟩
        simp [mkEdge, hi, hj, hst]
      · refine ⟨(su, true), Finset.mem_univ _, ?_⟩
        simp [mkEdge, hi, hj, hst]
    · rintro ⟨⟨s, b⟩, -, rfl⟩
      have hadj : (benesGraph r).Adj (s, ⟨k, by omega⟩)
          ((if b then benesFlipBit r s ⟨benesLevelBit r k, benesLevelBit_lt hk⟩ else s),
            ⟨k + 1, by omega⟩) := by
        cases b
        · exact benesGraph_adj_straight rfl
        · exact benesGraph_adj_cross rfl
      exact ⟨(benesGraph r).mem_edgeSet.mpr hadj, _, _, rfl, rfl, rfl⟩
  rw [hset, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_pi, Fintype.card_bool]
  simp [pow_succ, mul_comm]

/-- Total number of edges of `benesGraph r`: `r * 2 ^ (r + 2)`. -/
theorem card_edgeFinset_benesGraph (r : ℕ) :
    (benesGraph r).edgeFinset.card = r * 2 ^ (r + 2) := by
  rw [edgeFinset_benesGraph_eq_biUnion, Finset.card_biUnion]
  · calc
      ∑ k ∈ Finset.range (2 * r), (benesLevelEdges r k).card
          = ∑ _k ∈ Finset.range (2 * r), 2 ^ (r + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ card_benesLevelEdges (Finset.mem_range.mp hk)
      _ = (2 * r) * 2 ^ (r + 1) := by simp [Finset.sum_const, smul_eq_mul]
      _ = r * 2 ^ (r + 2) := by rw [pow_succ]; ring
  · intro k₁ _ k₂ _ hne
    exact benesLevelEdges_disjoint hne

/-- Edges of `benesGraph r` incident to level `0`. -/
def benesLevelZeroEdges (r : ℕ) : Finset (Sym2 ((Fin r → Bool) × Fin (2 * r + 1))) :=
  (benesGraph r).edgeFinset.filter (fun e ↦ hasVertexAtLevel r 0 e = true)

/-- Edges of `benesGraph r` incident to level `2 * r`. -/
def benesLevelLastEdges (r : ℕ) : Finset (Sym2 ((Fin r → Bool) × Fin (2 * r + 1))) :=
  (benesGraph r).edgeFinset.filter (fun e ↦ hasVertexAtLevel r (2 * r) e = true)

/-- Edges of `benesGraph r` incident to the middle level `r`. -/
def benesMiddleEdges (r : ℕ) : Finset (Sym2 ((Fin r → Bool) × Fin (2 * r + 1))) :=
  (benesGraph r).edgeFinset.filter (fun e ↦ hasVertexAtLevel r r e = true)

theorem mem_benesLevelZeroEdges {r : ℕ} {e : Sym2 ((Fin r → Bool) × Fin (2 * r + 1))} :
    e ∈ benesLevelZeroEdges r ↔ e ∈ (benesGraph r).edgeSet ∧ ∃ u ∈ e, u.2.val = 0 := by
  rw [benesLevelZeroEdges, Finset.mem_filter, mem_edgeFinset]
  refine and_congr_right fun _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  simp [hasVertexAtLevel_mk]

theorem mem_benesLevelLastEdges {r : ℕ} {e : Sym2 ((Fin r → Bool) × Fin (2 * r + 1))} :
    e ∈ benesLevelLastEdges r ↔ e ∈ (benesGraph r).edgeSet ∧ ∃ u ∈ e, u.2.val = 2 * r := by
  rw [benesLevelLastEdges, Finset.mem_filter, mem_edgeFinset]
  refine and_congr_right fun _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  simp [hasVertexAtLevel_mk]

theorem mem_benesMiddleEdges {r : ℕ} {e : Sym2 ((Fin r → Bool) × Fin (2 * r + 1))} :
    e ∈ benesMiddleEdges r ↔ e ∈ (benesGraph r).edgeSet ∧ ∃ u ∈ e, u.2.val = r := by
  rw [benesMiddleEdges, Finset.mem_filter, mem_edgeFinset]
  refine and_congr_right fun _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  simp [hasVertexAtLevel_mk]

theorem benesLevelZeroEdges_eq (r : ℕ) :
    benesLevelZeroEdges r = benesLevelEdges r 0 := by
  ext e
  rw [mem_benesLevelZeroEdges, mem_benesLevelEdges]
  refine and_congr_right fun he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hdiff := benesGraph_adj_level_diff ((benesGraph r).mem_edgeSet.mp he)
  constructor
  · rintro ⟨u, hu, hu0⟩
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨u, b, rfl, hu0, by omega⟩
    · exact ⟨u, a, Sym2.eq_swap, hu0, by omega⟩
  · rintro ⟨u, v, heq, hu0, _⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, Sym2.mem_mk_left _ _, hu0⟩
    · exact ⟨b, Sym2.mem_mk_right _ _, hu0⟩

theorem benesLevelLastEdges_eq {r : ℕ} (hr : 1 ≤ r) :
    benesLevelLastEdges r = benesLevelEdges r (2 * r - 1) := by
  ext e
  rw [mem_benesLevelLastEdges, mem_benesLevelEdges]
  refine and_congr_right fun he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hdiff := benesGraph_adj_level_diff ((benesGraph r).mem_edgeSet.mp he)
  constructor
  · rintro ⟨u, hu, hu2r⟩
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨b, u, Sym2.eq_swap, by omega, by omega⟩
    · exact ⟨a, u, rfl, by omega, by omega⟩
  · rintro ⟨u, v, heq, _, hv⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨b, Sym2.mem_mk_right _ _, by omega⟩
    · exact ⟨a, Sym2.mem_mk_left _ _, by omega⟩

theorem benesMiddleEdges_eq {r : ℕ} (hr : 1 ≤ r) :
    benesMiddleEdges r = benesLevelEdges r (r - 1) ∪ benesLevelEdges r r := by
  ext e
  rw [Finset.mem_union, mem_benesMiddleEdges, mem_benesLevelEdges, mem_benesLevelEdges]
  constructor
  · rintro ⟨he, u, hu, hur⟩
    induction e using Sym2.ind with | _ a b =>
    have hdiff := benesGraph_adj_level_diff ((benesGraph r).mem_edgeSet.mp he)
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · rcases hdiff with h | h
      · exact Or.inr ⟨he, u, b, rfl, hur, by omega⟩
      · exact Or.inl ⟨he, b, u, Sym2.eq_swap, by omega, by omega⟩
    · rcases hdiff with h | h
      · exact Or.inl ⟨he, a, u, rfl, by omega, by omega⟩
      · exact Or.inr ⟨he, u, a, Sym2.eq_swap, hur, by omega⟩
  · rintro (⟨he, u, v, rfl, _, hv⟩ | ⟨he, u, v, rfl, hu, _⟩)
    · exact ⟨he, v, Sym2.mem_mk_right _ _, by omega⟩
    · exact ⟨he, u, Sym2.mem_mk_left _ _, hu⟩

theorem card_benesLevelZeroEdges {r : ℕ} (hr : 1 ≤ r) :
    (benesLevelZeroEdges r).card = 2 ^ (r + 1) := by
  rw [benesLevelZeroEdges_eq r]
  exact card_benesLevelEdges (by omega)

theorem card_benesLevelLastEdges {r : ℕ} (hr : 1 ≤ r) :
    (benesLevelLastEdges r).card = 2 ^ (r + 1) := by
  rw [benesLevelLastEdges_eq hr]
  exact card_benesLevelEdges (by omega)

theorem card_benesMiddleEdges {r : ℕ} (hr : 1 ≤ r) :
    (benesMiddleEdges r).card = 2 ^ (r + 2) := by
  rw [benesMiddleEdges_eq hr, Finset.card_union_of_disjoint (benesLevelEdges_disjoint (by omega)),
    card_benesLevelEdges (by omega), card_benesLevelEdges (by omega), pow_succ]
  ring

theorem disjoint_benesLevelZeroEdges_benesLevelLastEdges {r : ℕ} (hr : 2 ≤ r) :
    Disjoint (benesLevelZeroEdges r) (benesLevelLastEdges r) := by
  rw [benesLevelZeroEdges_eq r, benesLevelLastEdges_eq (by omega)]
  exact benesLevelEdges_disjoint (by omega)

theorem disjoint_benesLevelZeroEdges_benesMiddleEdges {r : ℕ} (hr : 2 ≤ r) :
    Disjoint (benesLevelZeroEdges r) (benesMiddleEdges r) := by
  rw [benesLevelZeroEdges_eq r, benesMiddleEdges_eq (by omega),
    Finset.disjoint_union_right]
  exact ⟨benesLevelEdges_disjoint (by omega), benesLevelEdges_disjoint (by omega)⟩

theorem disjoint_benesMiddleEdges_benesLevelLastEdges {r : ℕ} (hr : 2 ≤ r) :
    Disjoint (benesMiddleEdges r) (benesLevelLastEdges r) := by
  rw [benesMiddleEdges_eq (by omega), benesLevelLastEdges_eq (by omega), Finset.disjoint_union_left]
  exact ⟨benesLevelEdges_disjoint (by omega), benesLevelEdges_disjoint (by omega)⟩

theorem map_reflect_mem_benesLevelLastEdges_iff {r : ℕ}
    {e : Sym2 ((Fin r → Bool) × Fin (2 * r + 1))} :
    Sym2.map (benesReflectIso r) e ∈ benesLevelLastEdges r ↔ e ∈ benesLevelZeroEdges r := by
  rw [mem_benesLevelLastEdges, mem_benesLevelZeroEdges]
  refine and_congr (benesReflectIso r).map_mem_edgeSet_iff ?_
  constructor
  · rintro ⟨v, hv, hvr⟩
    rw [Sym2.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [benesReflectIso_apply] at hvr
    dsimp only at hvr
    exact ⟨u, hu, by omega⟩
  · rintro ⟨u, hu, hur⟩
    refine ⟨benesReflectIso r u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
    rw [benesReflectIso_apply]
    dsimp only
    omega

/-- Every vertex at level `0` has degree `2` in `benesGraph r` when `1 ≤ r`. -/
theorem degree_benesGraph_zero {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    (benesGraph r).degree (s, ⟨0, by omega⟩) = 2 := by
  let b : Fin r := ⟨benesLevelBit r 0, benesLevelBit_lt (by omega)⟩
  let v₁ : (Fin r → Bool) × Fin (2 * r + 1) := (s, ⟨1, by omega⟩)
  let v₂ : (Fin r → Bool) × Fin (2 * r + 1) := (benesFlipBit r s b, ⟨1, by omega⟩)
  have hne : v₁ ≠ v₂ := fun h ↦ benesFlipBit_ne_self r s b (congrArg Prod.fst h).symm
  have hnf : (benesGraph r).neighborFinset (s, ⟨0, by omega⟩) = {v₁, v₂} := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases w with ⟨t, j⟩
    constructor
    · intro hadj
      rcases benesGraph_adj_level_diff hadj with hj | hj
      · have hj' : j = ⟨1, by omega⟩ := Fin.ext hj
        rw [hj'] at hadj ⊢
        rcases (benesGraph_adj_succ_iff rfl).mp hadj with h_eq | h_eq
        · left; exact Prod.ext h_eq rfl
        · right; exact Prod.ext h_eq rfl
      · dsimp at hj; omega
    · rintro (h | h) <;> rw [h]
      · exact benesGraph_adj_straight rfl
      · exact benesGraph_adj_cross rfl
  rw [degree, hnf, Finset.card_pair hne]

/-- Every vertex at level `2 * r` has degree `2` in `benesGraph r` when `1 ≤ r`. -/
theorem degree_benesGraph_last {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    (benesGraph r).degree (s, ⟨2 * r, by omega⟩) = 2 := by
  have hiso := (benesReflectIso r).degree_eq (s, ⟨0, by omega⟩)
  have href : benesReflectIso r (s, ⟨0, by omega⟩) = (s, ⟨2 * r, by omega⟩) := by
    rw [benesReflectIso_apply]
    exact Prod.ext rfl (Fin.ext (by simp))
  rw [href] at hiso
  rw [hiso, degree_benesGraph_zero hr s]

/-- Every interior vertex (`0 < i.val < 2 * r`) has degree `4` in `benesGraph r`. -/
theorem degree_benesGraph_interior {r : ℕ} (s : Fin r → Bool)
    {i : Fin (2 * r + 1)} (hi0 : 0 < i.val) (hilast : i.val < 2 * r) :
    (benesGraph r).degree (s, i) = 4 := by
  let b₁ : Fin r := ⟨benesLevelBit r (i.val - 1), benesLevelBit_lt (by omega)⟩
  let b₂ : Fin r := ⟨benesLevelBit r i.val, benesLevelBit_lt hilast⟩
  let w₁ : (Fin r → Bool) × Fin (2 * r + 1) := (s, ⟨i.val - 1, by omega⟩)
  let w₂ : (Fin r → Bool) × Fin (2 * r + 1) := (benesFlipBit r s b₁, ⟨i.val - 1, by omega⟩)
  let w₃ : (Fin r → Bool) × Fin (2 * r + 1) := (s, ⟨i.val + 1, by omega⟩)
  let w₄ : (Fin r → Bool) × Fin (2 * r + 1) := (benesFlipBit r s b₂, ⟨i.val + 1, by omega⟩)
  have h12 : w₁ ≠ w₂ := fun h ↦ benesFlipBit_ne_self r s b₁ (congrArg Prod.fst h).symm
  have h34 : w₃ ≠ w₄ := fun h ↦ benesFlipBit_ne_self r s b₂ (congrArg Prod.fst h).symm
  have h13 : w₁ ≠ w₃ := fun h ↦ by
    have := congrArg (fun x ↦ x.2.val) h; dsimp only [w₁, w₃] at this; omega
  have h14 : w₁ ≠ w₄ := fun h ↦ by
    have := congrArg (fun x ↦ x.2.val) h; dsimp only [w₁, w₄] at this; omega
  have h23 : w₂ ≠ w₃ := fun h ↦ by
    have := congrArg (fun x ↦ x.2.val) h; dsimp only [w₂, w₃] at this; omega
  have h24 : w₂ ≠ w₄ := fun h ↦ by
    have := congrArg (fun x ↦ x.2.val) h; dsimp only [w₂, w₄] at this; omega
  have hnf : (benesGraph r).neighborFinset (s, i) = {w₁, w₂, w₃, w₄} := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
    rcases w with ⟨t, j⟩
    constructor
    · intro hadj
      rcases benesGraph_adj_level_diff hadj with hj | hj
      · have hj' : j = ⟨i.val + 1, by omega⟩ := Fin.ext hj
        rw [hj'] at hadj ⊢
        rcases (benesGraph_adj_succ_iff rfl).mp hadj with h_eq | h_eq
        · right; right; left; exact Prod.ext h_eq rfl
        · right; right; right; exact Prod.ext h_eq rfl
      · have hj' : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp at hj ⊢; omega)
        rw [hj'] at hadj ⊢
        have hi_eq : i.val = (⟨i.val - 1, by omega⟩ : Fin (2 * r + 1)).val + 1 := by
          dsimp; omega
        rcases (benesGraph_adj_succ_iff hi_eq).mp hadj.symm with h_eq | h_eq
        · left; exact Prod.ext h_eq.symm rfl
        · right; left
          refine Prod.ext ?_ rfl
          have hb : (⟨benesLevelBit r (⟨i.val - 1, by omega⟩ : Fin (2 * r + 1)).val,
              benesLevelBit_lt (by omega)⟩ : Fin r) = b₁ := Fin.ext rfl
          change t = benesFlipBit r s b₁
          rw [h_eq, hb, benesFlipBit_involutive]
    · rintro (h | h | h | h) <;> rw [h]
      · exact (benesGraph_adj_straight (by dsimp; omega)).symm
      · have hii : i.val = (⟨i.val - 1, by omega⟩ : Fin (2 * r + 1)).val + 1 := by
          dsimp; omega
        have hcr := (benesGraph_adj_cross (s := benesFlipBit r s b₁) hii).symm
        rwa [show (⟨benesLevelBit r (⟨i.val - 1, by omega⟩ : Fin (2 * r + 1)).val,
          benesLevelBit_lt (by omega)⟩ : Fin r) = b₁ from Fin.ext rfl,
          benesFlipBit_involutive] at hcr
      · exact benesGraph_adj_straight rfl
      · exact benesGraph_adj_cross rfl
  rw [degree, hnf]
  simp [h12, h13, h14, h23, h24, h34]

end StructureAndCounts

/-! ### 2. Connectivity, Distance Bounds, and Diameter -/

section ConnectivityAndDiameter

theorem abs_sub_level_le_walk_length {r : ℕ} :
    ∀ {u v : (Fin r → Bool) × Fin (2 * r + 1)} (p : (benesGraph r).Walk u v),
      ((u.2.val : ℤ) - v.2.val).natAbs ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
    have hdiff := benesGraph_adj_level_diff hadj
    have hq := abs_sub_level_le_walk_length q
    simp only [Walk.length_cons]
    omega

theorem abs_sub_level_le_dist_benesGraph {r : ℕ}
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (hr : (benesGraph r).Reachable u v) :
    ((u.2.val : ℤ) - v.2.val).natAbs ≤ (benesGraph r).dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  exact abs_sub_level_le_walk_length p

private def benesStraightWalkUp (r : ℕ) (s : Fin r → Bool) (a : ℕ) :
    ∀ (b : ℕ) (_ : a ≤ b) (_ : b ≤ 2 * r),
      (benesGraph r).Walk (s, ⟨a, by omega⟩) (s, ⟨b, by omega⟩)
  | 0, hab, hb =>
    Walk.nil.copy rfl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  | b + 1, hab, hb =>
    if hba : a = b + 1 then
      Walk.nil.copy rfl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
    else
      (benesStraightWalkUp r s a b (by omega) (by omega)).concat
        (benesGraph_adj_straight (i := ⟨b, by omega⟩) (j := ⟨b + 1, by omega⟩) rfl)

private lemma length_benesStraightWalkUp (r : ℕ) (s : Fin r → Bool) (a : ℕ) :
    ∀ (b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 * r),
      (benesStraightWalkUp r s a b hab hb).length = b - a
  | 0, hab, _ => by
    have ha : a = 0 := by omega
    subst ha
    simp [benesStraightWalkUp]
  | b + 1, hab, hb => by
    rw [benesStraightWalkUp]
    split_ifs with hba
    · simp; omega
    · rw [Walk.length_concat, length_benesStraightWalkUp r s a b (by omega) (by omega)]
      omega

private def benesStraightWalk (r : ℕ) (s : Fin r → Bool) (a b : Fin (2 * r + 1)) :
    (benesGraph r).Walk (s, a) (s, b) :=
  if hab : a.val ≤ b.val then
    (benesStraightWalkUp r s a.val b.val hab (by omega)).copy
      (Prod.ext rfl (Fin.ext rfl)) (Prod.ext rfl (Fin.ext rfl))
  else
    (benesStraightWalkUp r s b.val a.val (by omega) (by omega)).reverse.copy
      (Prod.ext rfl (Fin.ext rfl)) (Prod.ext rfl (Fin.ext rfl))

private lemma length_benesStraightWalk (r : ℕ) (s : Fin r → Bool) (a b : Fin (2 * r + 1)) :
    (benesStraightWalk r s a b).length = ((a.val : ℤ) - b.val).natAbs := by
  rw [benesStraightWalk]
  split_ifs with hab
  · rw [Walk.length_copy, length_benesStraightWalkUp]
    omega
  · rw [Walk.length_copy, Walk.length_reverse, length_benesStraightWalkUp]
    omega

private def mixLeft (r : ℕ) (s t : Fin r → Bool) (m : ℕ) : Fin r → Bool :=
  fun j ↦ if j.val < m then t j else s j

private lemma mixLeft_zero (r : ℕ) (s t : Fin r → Bool) : mixLeft r s t 0 = s := by
  funext j; simp [mixLeft]

private lemma mixLeft_r (r : ℕ) (s t : Fin r → Bool) : mixLeft r s t r = t := by
  funext j; simp [mixLeft, j.isLt]

private lemma adj_mixLeft_succ (r : ℕ) (s t : Fin r → Bool) (m : Fin r) :
    (benesGraph r).Adj
      (mixLeft r s t m.val, ⟨m.val, by have := m.isLt; omega⟩)
      (mixLeft r s t (m.val + 1), ⟨m.val + 1, by have := m.isLt; omega⟩) := by
  have hm := m.isLt
  rw [benesGraph_adj]
  refine Or.inl ⟨rfl, by dsimp; omega, fun j hj ↦ ?_⟩
  have hbit : benesLevelBit r m.val = m.val := by simp [benesLevelBit_def, hm]
  have hne : j.val ≠ m.val := hbit ▸ hj
  simp only [mixLeft]
  have hiff : j.val < m.val + 1 ↔ j.val < m.val := by omega
  simp [hiff]

private def benesLeftHalfRoutingWalk (r : ℕ) (s t : Fin r → Bool) :
    (benesGraph r).Walk (s, ⟨0, by omega⟩) (t, ⟨r, by omega⟩) :=
  (walkOfStepSeq
    (fun m : Fin (r + 1) ↦ (mixLeft r s t m.val, ⟨m.val, by omega⟩))
    (fun m ↦ adj_mixLeft_succ r s t m)).copy
    (Prod.ext (mixLeft_zero r s t) (Fin.ext rfl))
    (Prod.ext (mixLeft_r r s t) (Fin.ext rfl))

private lemma length_benesLeftHalfRoutingWalk (r : ℕ) (s t : Fin r → Bool) :
    (benesLeftHalfRoutingWalk r s t).length = r := by
  rw [benesLeftHalfRoutingWalk, Walk.length_copy, length_walkOfStepSeq]

private lemma exists_walk_benesGraph_of_le (r : ℕ) (u v : (Fin r → Bool) × Fin (2 * r + 1))
    (huv : u.2.val ≤ v.2.val) :
    ∃ p : (benesGraph r).Walk u v, p.length ≤ 2 * r := by
  by_cases hsum : u.2.val + v.2.val ≤ 2 * r
  · let p : (benesGraph r).Walk u v :=
      ((benesStraightWalk r u.1 u.2 ⟨0, by omega⟩).append
        ((benesLeftHalfRoutingWalk r u.1 v.1).append
          (benesStraightWalk r v.1 ⟨r, by omega⟩ v.2))).copy
        (Prod.ext rfl rfl) (Prod.ext rfl rfl)
    refine ⟨p, ?_⟩
    simp only [p, Walk.length_copy, Walk.length_append, length_benesStraightWalk,
      length_benesLeftHalfRoutingWalk]
    omega
  · let u' := benesReflectIso r v
    let v' := benesReflectIso r u
    have hu' : u'.2.val = 2 * r - v.2.val := by simp [u', benesReflectIso_apply]
    have hv' : v'.2.val = 2 * r - u.2.val := by simp [v', benesReflectIso_apply]
    let q : (benesGraph r).Walk u' v' :=
      ((benesStraightWalk r u'.1 u'.2 ⟨0, by omega⟩).append
        ((benesLeftHalfRoutingWalk r u'.1 v'.1).append
          (benesStraightWalk r v'.1 ⟨r, by omega⟩ v'.2))).copy
        (Prod.ext rfl rfl) (Prod.ext rfl rfl)
    have hqlen : q.length ≤ 2 * r := by
      simp only [q, Walk.length_copy, Walk.length_append, length_benesStraightWalk,
        length_benesLeftHalfRoutingWalk]
      rw [hu', hv']
      omega
    have huv' : benesReflectIso r v' = u := by
      simp only [v', benesReflectIso_apply]
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    have hvu' : benesReflectIso r u' = v := by
      simp only [u', benesReflectIso_apply]
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    refine ⟨(q.reverse.map (benesReflectIso r).toHom).copy huv' hvu', ?_⟩
    simpa using hqlen

/-- Every pair of vertices in `benesGraph r` is joined by a walk of length at most `2 * r`. -/
theorem exists_walk_benesGraph_length_le (r : ℕ)
    (u v : (Fin r → Bool) × Fin (2 * r + 1)) :
    ∃ p : (benesGraph r).Walk u v, p.length ≤ 2 * r := by
  by_cases huv : u.2.val ≤ v.2.val
  · exact exists_walk_benesGraph_of_le r u v huv
  · obtain ⟨q, hq⟩ := exists_walk_benesGraph_of_le r v u (by omega)
    exact ⟨q.reverse, by simpa using hq⟩

/-- The Benes network `benesGraph r` is connected for every `r : ℕ`. -/
theorem connected_benesGraph (r : ℕ) : (benesGraph r).Connected := by
  refine Connected.mk fun u v ↦ ?_
  obtain ⟨p, _⟩ := exists_walk_benesGraph_length_le r u v
  exact ⟨p⟩

/-- Every pair of vertices in `benesGraph r` has distance at most `2 * r`. -/
theorem dist_benesGraph_le (r : ℕ) (u v : (Fin r → Bool) × Fin (2 * r + 1)) :
    (benesGraph r).dist u v ≤ 2 * r := by
  obtain ⟨p, hp⟩ := exists_walk_benesGraph_length_le r u v
  exact (dist_le p).trans hp

/-- Extended diameter of `benesGraph r`: `2 * r`. -/
theorem ediam_benesGraph (r : ℕ) : (benesGraph r).ediam = (2 * r : ℕ) := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [← (connected_benesGraph r u v).coe_dist_eq_edist, Nat.cast_le]
    exact dist_benesGraph_le r u v
  · let u : (Fin r → Bool) × Fin (2 * r + 1) := (fun _ ↦ false, ⟨0, by omega⟩)
    let v : (Fin r → Bool) × Fin (2 * r + 1) := (fun _ ↦ false, ⟨2 * r, by omega⟩)
    calc
      ((2 * r : ℕ) : ℕ∞) ≤ ((benesGraph r).dist u v : ℕ∞) := by
        rw [Nat.cast_le]
        have hlb := abs_sub_level_le_dist_benesGraph (connected_benesGraph r u v)
        have hval : (((u.2.val : ℤ) - v.2.val)).natAbs = 2 * r := by
          dsimp [u, v]
          omega
        omega
      _ = (benesGraph r).edist u v := (connected_benesGraph r u v).coe_dist_eq_edist
      _ ≤ (benesGraph r).ediam := edist_le_ediam

/-- Diameter of `benesGraph r`: `diam (benesGraph r) = 2 * r`. -/
theorem diam_benesGraph (r : ℕ) : (benesGraph r).diam = 2 * r := by
  rw [diam, ediam_benesGraph, ENat.toNat_natCast]

theorem isGeodesic_benesGraph_of_level_zero_to_last {r : ℕ}
    {s t : Fin r → Bool} {i j : Fin (2 * r + 1)} (hi : i.val = 0) (hj : j.val = 2 * r)
    (p : (benesGraph r).Walk (s, i) (t, j)) (hlen : p.length = 2 * r) :
    p.IsGeodesic := by
  rw [Walk.isGeodesic_iff]
  have hle : (benesGraph r).dist (s, i) (t, j) ≤ 2 * r := dist_benesGraph_le r _ _
  have hge : 2 * r ≤ (benesGraph r).dist (s, i) (t, j) := by
    have hlb := abs_sub_level_le_dist_benesGraph (connected_benesGraph r (s, i) (t, j))
    dsimp only at hlb
    omega
  omega

end ConnectivityAndDiameter

/-! ### 3. Explicit $2^{r+1}$ Diametral Edge Geodesic Partition -/

section DiametralPartition

/-- Bitstring along the straight-then-cross diametral walk `P_s` at level `k` (`0 ≤ k ≤ 2 * r`):
constant equal to `s` on `[0, r]`, then flipping bit `2 * r - 1 - k` at each step `k ∈ [r, 2r)`. -/
def benesStraightCrossRow (r : ℕ) (s : Fin r → Bool) (k : ℕ) : Fin r → Bool :=
  fun j ↦ if 2 * r - k ≤ j.val then !(s j) else s j

/-- Bitstring along the cross-then-straight diametral walk `Q_s` at level `k` (`0 ≤ k ≤ 2 * r`):
flipping bit `k` at each step `k ∈ [0, r)`, then constant equal to `fun j ↦ !(s j)` on `[r, 2r]`. -/
def benesCrossStraightRow (r : ℕ) (s : Fin r → Bool) (k : ℕ) : Fin r → Bool :=
  fun j ↦ if j.val < k then !(s j) else s j

@[simp]
theorem benesStraightCrossRow_zero (r : ℕ) (s : Fin r → Bool) :
    benesStraightCrossRow r s 0 = s := by
  funext j
  have hnot : ¬ (2 * r ≤ j.val) := by have := j.isLt; omega
  simp [benesStraightCrossRow, hnot]

@[simp]
theorem benesStraightCrossRow_last (r : ℕ) (s : Fin r → Bool) :
    benesStraightCrossRow r s (2 * r) = fun j ↦ !(s j) := by
  funext j; simp [benesStraightCrossRow]

@[simp]
theorem benesCrossStraightRow_zero (r : ℕ) (s : Fin r → Bool) :
    benesCrossStraightRow r s 0 = s := by
  funext j; simp [benesCrossStraightRow]

@[simp]
theorem benesCrossStraightRow_last (r : ℕ) (s : Fin r → Bool) :
    benesCrossStraightRow r s (2 * r) = fun j ↦ !(s j) := by
  funext j
  have hlt : j.val < 2 * r := by have := j.isLt; omega
  simp [benesCrossStraightRow, hlt]

theorem benesStraightCrossRow_eq_of_le_r {r : ℕ} (s : Fin r → Bool) {k : ℕ} (hk : k ≤ r) :
    benesStraightCrossRow r s k = s := by
  funext j
  have hnot : ¬ (2 * r - k ≤ j.val) := by have := j.isLt; omega
  simp [benesStraightCrossRow]
  omega

theorem benesCrossStraightRow_eq_of_r_le {r : ℕ} (s : Fin r → Bool) {k : ℕ} (hk : r ≤ k) :
    benesCrossStraightRow r s k = fun j ↦ !(s j) := by
  funext j
  have hlt : j.val < k := by have := j.isLt; omega
  simp [benesCrossStraightRow, hlt]

private lemma benesStraightCrossRow_succ_of_r_le {r : ℕ} (s : Fin r → Bool)
    {k : ℕ} (hkr : r ≤ k) (hk2r : k < 2 * r) :
    benesStraightCrossRow r s (k + 1) =
      benesFlipBit r (benesStraightCrossRow r s k) ⟨2 * r - 1 - k, by omega⟩ := by
  funext j
  let b : Fin r := ⟨2 * r - 1 - k, by omega⟩
  by_cases hj : j = b
  · rw [hj, benesFlipBit_self]
    dsimp only [benesStraightCrossRow, b]
    split_ifs <;> first | rfl | omega
  · rw [benesFlipBit_ne r _ hj]
    have hne : j.val ≠ 2 * r - 1 - k := fun h ↦ hj (Fin.ext h)
    dsimp only [benesStraightCrossRow]
    split_ifs <;> first | rfl | omega

private lemma benesCrossStraightRow_succ_of_lt_r {r : ℕ} (s : Fin r → Bool)
    {k : ℕ} (hk : k < r) :
    benesCrossStraightRow r s (k + 1) =
      benesFlipBit r (benesCrossStraightRow r s k) ⟨k, hk⟩ := by
  funext j
  let b : Fin r := ⟨k, hk⟩
  by_cases hj : j = b
  · rw [hj, benesFlipBit_self]
    dsimp only [benesCrossStraightRow, b]
    split_ifs <;> first | rfl | omega
  · rw [benesFlipBit_ne r _ hj]
    have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
    dsimp only [benesCrossStraightRow]
    split_ifs <;> first | rfl | omega

private lemma adj_benesStraightCrossRow_succ (r : ℕ) (s : Fin r → Bool) (k : Fin (2 * r)) :
    (benesGraph r).Adj
      (benesStraightCrossRow r s k.val, ⟨k.val, by omega⟩)
      (benesStraightCrossRow r s (k.val + 1), ⟨k.val + 1, by omega⟩) := by
  rw [benesGraph_adj_succ_iff rfl]
  by_cases hkr : k.val < r
  · left
    rw [benesStraightCrossRow_eq_of_le_r s (by omega),
      benesStraightCrossRow_eq_of_le_r s (by omega)]
  · right
    have hbit : benesLevelBit r k.val = 2 * r - 1 - k.val := by
      simp [benesLevelBit_def, hkr]
    rw [benesStraightCrossRow_succ_of_r_le s (by omega) k.isLt]
    exact congrArg (benesFlipBit r (benesStraightCrossRow r s k.val)) (Fin.ext hbit.symm)

private lemma adj_benesCrossStraightRow_succ (r : ℕ) (s : Fin r → Bool) (k : Fin (2 * r)) :
    (benesGraph r).Adj
      (benesCrossStraightRow r s k.val, ⟨k.val, by omega⟩)
      (benesCrossStraightRow r s (k.val + 1), ⟨k.val + 1, by omega⟩) := by
  rw [benesGraph_adj_succ_iff rfl]
  by_cases hkr : k.val < r
  · right
    have hbit : benesLevelBit r k.val = k.val := by simp [benesLevelBit_def, hkr]
    rw [benesCrossStraightRow_succ_of_lt_r s hkr]
    exact congrArg (benesFlipBit r (benesCrossStraightRow r s k.val)) (Fin.ext hbit.symm)
  · left
    rw [benesCrossStraightRow_eq_of_r_le s (by omega),
      benesCrossStraightRow_eq_of_r_le s (by omega)]

/-- Straight-then-cross diametral walk `P_s` in `benesGraph r` from `(s, 0)` to
`(fun j ↦ !(s j), 2 * r)`. -/
def benesStraightCrossWalk (r : ℕ) (s : Fin r → Bool) :
    (benesGraph r).Walk (s, ⟨0, by omega⟩) (fun j ↦ !(s j), ⟨2 * r, by omega⟩) :=
  (walkOfStepSeq
    (fun k : Fin (2 * r + 1) ↦ (benesStraightCrossRow r s k.val, ⟨k.val, k.isLt⟩))
    (fun k ↦ adj_benesStraightCrossRow_succ r s k)).copy
    (Prod.ext (benesStraightCrossRow_zero r s) (Fin.ext rfl))
    (Prod.ext (benesStraightCrossRow_last r s) (Fin.ext rfl))

/-- Cross-then-straight diametral walk `Q_s` in `benesGraph r` from `(s, 0)` to
`(fun j ↦ !(s j), 2 * r)`. -/
def benesCrossStraightWalk (r : ℕ) (s : Fin r → Bool) :
    (benesGraph r).Walk (s, ⟨0, by omega⟩) (fun j ↦ !(s j), ⟨2 * r, by omega⟩) :=
  (walkOfStepSeq
    (fun k : Fin (2 * r + 1) ↦ (benesCrossStraightRow r s k.val, ⟨k.val, k.isLt⟩))
    (fun k ↦ adj_benesCrossStraightRow_succ r s k)).copy
    (Prod.ext (benesCrossStraightRow_zero r s) (Fin.ext rfl))
    (Prod.ext (benesCrossStraightRow_last r s) (Fin.ext rfl))

@[simp]
theorem length_benesStraightCrossWalk (r : ℕ) (s : Fin r → Bool) :
    (benesStraightCrossWalk r s).length = 2 * r := by
  rw [benesStraightCrossWalk, Walk.length_copy, length_walkOfStepSeq]

@[simp]
theorem length_benesCrossStraightWalk (r : ℕ) (s : Fin r → Bool) :
    (benesCrossStraightWalk r s).length = 2 * r := by
  rw [benesCrossStraightWalk, Walk.length_copy, length_walkOfStepSeq]

theorem getVert_benesStraightCrossWalk (r : ℕ) (s : Fin r → Bool) {k : ℕ} (hk : k ≤ 2 * r) :
    (benesStraightCrossWalk r s).getVert k =
      (benesStraightCrossRow r s k, ⟨k, by omega⟩) := by
  rw [benesStraightCrossWalk, Walk.getVert_copy, getVert_walkOfStepSeq _ _ k hk]

theorem getVert_benesCrossStraightWalk (r : ℕ) (s : Fin r → Bool) {k : ℕ} (hk : k ≤ 2 * r) :
    (benesCrossStraightWalk r s).getVert k =
      (benesCrossStraightRow r s k, ⟨k, by omega⟩) := by
  rw [benesCrossStraightWalk, Walk.getVert_copy, getVert_walkOfStepSeq _ _ k hk]

theorem isGeodesic_benesStraightCrossWalk (r : ℕ) (s : Fin r → Bool) :
    (benesStraightCrossWalk r s).IsGeodesic :=
  isGeodesic_benesGraph_of_level_zero_to_last rfl rfl _ (length_benesStraightCrossWalk r s)

theorem isGeodesic_benesCrossStraightWalk (r : ℕ) (s : Fin r → Bool) :
    (benesCrossStraightWalk r s).IsGeodesic :=
  isGeodesic_benesGraph_of_level_zero_to_last rfl rfl _ (length_benesCrossStraightWalk r s)

private def sigmaSC (r : ℕ) (s : Fin r → Bool) :
    Σ u v : (Fin r → Bool) × Fin (2 * r + 1), (benesGraph r).Walk u v :=
  ⟨_, _, benesStraightCrossWalk r s⟩

private def sigmaCS (r : ℕ) (s : Fin r → Bool) :
    Σ u v : (Fin r → Bool) × Fin (2 * r + 1), (benesGraph r).Walk u v :=
  ⟨_, _, benesCrossStraightWalk r s⟩

private lemma sigmaSC_injective (r : ℕ) : Function.Injective (sigmaSC r) := by
  intro s₁ s₂ heq
  exact congrArg (fun p ↦ p.1.1) heq

private lemma sigmaCS_injective (r : ℕ) : Function.Injective (sigmaCS r) := by
  intro s₁ s₂ heq
  exact congrArg (fun p ↦ p.1.1) heq

private lemma sigmaSC_ne_sigmaCS {r : ℕ} (hr : 1 ≤ r) (s₁ s₂ : Fin r → Bool) :
    sigmaSC r s₁ ≠ sigmaCS r s₂ := by
  intro heq
  have hu : s₁ = s₂ := congrArg (fun p ↦ p.1.1) heq
  subst hu
  have hw : benesStraightCrossWalk r s₁ = benesCrossStraightWalk r s₁ :=
    eq_of_heq (Sigma.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp heq).2)).2
  have hv := congrArg (fun w : (benesGraph r).Walk _ _ ↦ (w.getVert 1).1) hw
  rw [getVert_benesStraightCrossWalk r s₁ (by omega),
    getVert_benesCrossStraightWalk r s₁ (by omega)] at hv
  rw [benesStraightCrossRow_eq_of_le_r s₁ hr,
    benesCrossStraightRow_succ_of_lt_r s₁ hr, benesCrossStraightRow_zero] at hv
  exact benesFlipBit_ne_self r s₁ ⟨0, hr⟩ hv.symm

/-- The canonical `2 ^ (r + 1)`-element diametral edge geodesic partition of `benesGraph r`,
consisting of `benesStraightCrossWalk r s` and `benesCrossStraightWalk r s` for all
`s : Fin r → Bool`. -/
def benesDiametralPartition (r : ℕ) :
    Finset (Σ u v : (Fin r → Bool) × Fin (2 * r + 1), (benesGraph r).Walk u v) :=
  (Finset.univ.image (sigmaSC r)) ∪ (Finset.univ.image (sigmaCS r))

theorem card_benesDiametralPartition {r : ℕ} (hr : 1 ≤ r) :
    (benesDiametralPartition r).card = 2 ^ (r + 1) := by
  rw [benesDiametralPartition, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (sigmaSC_injective r),
      Finset.card_image_of_injective _ (sigmaCS_injective r), Finset.card_univ, Fintype.card_pi]
    simp [pow_succ, mul_two]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨s₂, -, heq⟩ := Finset.mem_image.mp hp2
    exact sigmaSC_ne_sigmaCS hr s₁ s₂ heq.symm

private lemma mem_edges_benesStraightCrossWalk_iff {r : ℕ} (s : Fin r → Bool)
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (huv : v.2.val = u.2.val + 1) :
    s(u, v) ∈ (benesStraightCrossWalk r s).edges ↔
      u.2.val < 2 * r ∧ u.1 = benesStraightCrossRow r s u.2.val ∧
        v.1 = benesStraightCrossRow r s (u.2.val + 1) := by
  rw [Walk.mk_mem_edges_iff_exists, length_benesStraightCrossWalk]
  constructor
  · rintro ⟨m, hm, heq⟩
    rw [getVert_benesStraightCrossWalk r s (by omega),
      getVert_benesStraightCrossWalk r s (by omega)] at heq
    rcases Sym2.eq_iff.mp heq with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
    · have hm_eq : m = u.2.val := congrArg (fun x ↦ x.2.val) hm1
      subst hm_eq
      exact ⟨hm, (congrArg Prod.fst hm1).symm, (congrArg Prod.fst hm2).symm⟩
    · exfalso
      have h1 := congrArg (fun x ↦ x.2.val) hm1
      have h2 := congrArg (fun x ↦ x.2.val) hm2
      dsimp only at h1 h2
      omega
  · rintro ⟨hk, hu, hv⟩
    refine ⟨u.2.val, hk, ?_⟩
    rw [getVert_benesStraightCrossWalk r s (by omega),
      getVert_benesStraightCrossWalk r s (by omega)]
    exact Sym2.eq_iff.mpr
      (Or.inl ⟨Prod.ext hu.symm (Fin.ext rfl), Prod.ext hv.symm (Fin.ext huv.symm)⟩)

private lemma mem_edges_benesCrossStraightWalk_iff {r : ℕ} (s : Fin r → Bool)
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (huv : v.2.val = u.2.val + 1) :
    s(u, v) ∈ (benesCrossStraightWalk r s).edges ↔
      u.2.val < 2 * r ∧ u.1 = benesCrossStraightRow r s u.2.val ∧
        v.1 = benesCrossStraightRow r s (u.2.val + 1) := by
  rw [Walk.mk_mem_edges_iff_exists, length_benesCrossStraightWalk]
  constructor
  · rintro ⟨m, hm, heq⟩
    rw [getVert_benesCrossStraightWalk r s (by omega),
      getVert_benesCrossStraightWalk r s (by omega)] at heq
    rcases Sym2.eq_iff.mp heq with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
    · have hm_eq : m = u.2.val := congrArg (fun x ↦ x.2.val) hm1
      subst hm_eq
      exact ⟨hm, (congrArg Prod.fst hm1).symm, (congrArg Prod.fst hm2).symm⟩
    · exfalso
      have h1 := congrArg (fun x ↦ x.2.val) hm1
      have h2 := congrArg (fun x ↦ x.2.val) hm2
      dsimp only at h1 h2
      omega
  · rintro ⟨hk, hu, hv⟩
    refine ⟨u.2.val, hk, ?_⟩
    rw [getVert_benesCrossStraightWalk r s (by omega),
      getVert_benesCrossStraightWalk r s (by omega)]
    exact Sym2.eq_iff.mpr
      (Or.inl ⟨Prod.ext hu.symm (Fin.ext rfl), Prod.ext hv.symm (Fin.ext huv.symm)⟩)

private lemma existsUnique_benesDiametralPartition_of_ordered {r : ℕ}
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (hadj : (benesGraph r).Adj u v)
    (huv : v.2.val = u.2.val + 1) :
    ∃! p : Σ a b : (Fin r → Bool) × Fin (2 * r + 1), (benesGraph r).Walk a b,
      p ∈ (benesDiametralPartition r :
        Set (Σ a b : (Fin r → Bool) × Fin (2 * r + 1), (benesGraph r).Walk a b)) ∧
        s(u, v) ∈ p.2.2.edges := by
  have hk2r : u.2.val < 2 * r := by omega
  have hadj_st := (benesGraph_adj_succ_iff huv).mp hadj
  have hmemP : ∀ s : Fin r → Bool, sigmaSC r s ∈ (benesDiametralPartition r : Set _) :=
    fun s ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hmemQ : ∀ s : Fin r → Bool, sigmaCS r s ∈ (benesDiametralPartition r : Set _) :=
    fun s ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  by_cases hkr : u.2.val < r
  · rcases hadj_st with hEq | hCross
    · refine ⟨sigmaSC r u.1, ⟨hmemP u.1, ?_⟩, ?_⟩
      · rw [sigmaSC, mem_edges_benesStraightCrossWalk_iff u.1 huv]
        exact ⟨hk2r, (benesStraightCrossRow_eq_of_le_r u.1 (by omega)).symm,
          hEq.trans (benesStraightCrossRow_eq_of_le_r u.1 (by omega)).symm⟩
      · rintro q ⟨hq, hqe⟩
        rw [Finset.mem_coe, benesDiametralPartition, Finset.mem_union] at hq
        rcases hq with hqP | hqQ
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hqP
          rw [sigmaSC, mem_edges_benesStraightCrossWalk_iff s huv] at hqe
          rw [benesStraightCrossRow_eq_of_le_r s (by omega)] at hqe
          rw [hqe.2.1]
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hqQ
          rw [sigmaCS, mem_edges_benesCrossStraightWalk_iff s huv] at hqe
          have hc := hqe.2.2
          rw [benesCrossStraightRow_succ_of_lt_r s hkr, ← hqe.2.1] at hc
          exact (benesFlipBit_ne_self r _ _ (hEq.symm.trans hc).symm).elim
    · let s₀ : Fin r → Bool := fun j ↦ if j.val < u.2.val then !(u.1 j) else u.1 j
      have hs₀_eq : u.1 = benesCrossStraightRow r s₀ u.2.val := by
        funext j
        by_cases hj : j.val < u.2.val <;> simp [s₀, benesCrossStraightRow, hj]
      refine ⟨sigmaCS r s₀, ⟨hmemQ s₀, ?_⟩, ?_⟩
      · rw [sigmaCS, mem_edges_benesCrossStraightWalk_iff s₀ huv]
        refine ⟨hk2r, hs₀_eq, ?_⟩
        rw [benesCrossStraightRow_succ_of_lt_r s₀ hkr, ← hs₀_eq, hCross]
        exact congrArg (benesFlipBit r u.1)
          (Fin.ext (by simp [benesLevelBit_def, hkr]))
      · rintro q ⟨hq, hqe⟩
        rw [Finset.mem_coe, benesDiametralPartition, Finset.mem_union] at hq
        rcases hq with hqP | hqQ
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hqP
          rw [sigmaSC, mem_edges_benesStraightCrossWalk_iff s huv] at hqe
          rw [benesStraightCrossRow_eq_of_le_r s (by omega),
            benesStraightCrossRow_eq_of_le_r s (by omega)] at hqe
          have hvu : v.1 = u.1 := hqe.2.2.trans hqe.2.1.symm
          exact (benesFlipBit_ne_self r u.1 _ (hCross.symm.trans hvu)).elim
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hqQ
          rw [sigmaCS, mem_edges_benesCrossStraightWalk_iff s huv] at hqe
          have hs_eq : s = s₀ := by
            funext j
            have hju := congrFun hqe.2.1 j
            dsimp only [benesCrossStraightRow, s₀] at hju ⊢
            by_cases hj : j.val < u.2.val <;> cases hsj : s j <;> simp_all
          rw [hs_eq]
  · rcases hadj_st with hEq | hCross
    · let s₀ : Fin r → Bool := fun j ↦ !(u.1 j)
      have hs₀_eq : u.1 = benesCrossStraightRow r s₀ u.2.val := by
        rw [benesCrossStraightRow_eq_of_r_le s₀ (by omega)]
        funext j; simp [s₀]
      refine ⟨sigmaCS r s₀, ⟨hmemQ s₀, ?_⟩, ?_⟩
      · rw [sigmaCS, mem_edges_benesCrossStraightWalk_iff s₀ huv]
        refine ⟨hk2r, hs₀_eq, ?_⟩
        rw [benesCrossStraightRow_eq_of_r_le s₀ (by omega : r ≤ u.2.val + 1), hEq, hs₀_eq,
          benesCrossStraightRow_eq_of_r_le s₀ (by omega)]
      · rintro q ⟨hq, hqe⟩
        rw [Finset.mem_coe, benesDiametralPartition, Finset.mem_union] at hq
        rcases hq with hqP | hqQ
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hqP
          rw [sigmaSC, mem_edges_benesStraightCrossWalk_iff s huv] at hqe
          have hc := hqe.2.2
          rw [benesStraightCrossRow_succ_of_r_le s (by omega) hk2r, ← hqe.2.1] at hc
          exact (benesFlipBit_ne_self r _ _ (hEq.symm.trans hc).symm).elim
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hqQ
          rw [sigmaCS, mem_edges_benesCrossStraightWalk_iff s huv] at hqe
          rw [benesCrossStraightRow_eq_of_r_le s (by omega)] at hqe
          have hs_eq : s = s₀ := by
            funext j
            have hju := congrFun hqe.2.1 j
            dsimp only [s₀] at hju ⊢
            cases hsj : s j <;> simp_all
          rw [hs_eq]
    · let s₀ : Fin r → Bool := fun j ↦ if 2 * r - u.2.val ≤ j.val then !(u.1 j) else u.1 j
      have hs₀_eq : u.1 = benesStraightCrossRow r s₀ u.2.val := by
        funext j
        dsimp only [s₀, benesStraightCrossRow]
        split_ifs <;> simp
      refine ⟨sigmaSC r s₀, ⟨hmemP s₀, ?_⟩, ?_⟩
      · rw [sigmaSC, mem_edges_benesStraightCrossWalk_iff s₀ huv]
        refine ⟨hk2r, hs₀_eq, ?_⟩
        rw [benesStraightCrossRow_succ_of_r_le s₀ (by omega) hk2r, ← hs₀_eq, hCross]
        exact congrArg (benesFlipBit r u.1)
          (Fin.ext (by simp [benesLevelBit_def, hkr]))
      · rintro q ⟨hq, hqe⟩
        rw [Finset.mem_coe, benesDiametralPartition, Finset.mem_union] at hq
        rcases hq with hqP | hqQ
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hqP
          rw [sigmaSC, mem_edges_benesStraightCrossWalk_iff s huv] at hqe
          have hs_eq : s = s₀ := by
            funext j
            have hju := congrFun hqe.2.1 j
            dsimp only [benesStraightCrossRow, s₀] at hju ⊢
            split_ifs at hju ⊢ <;> cases hsj : s j <;> simp_all
          rw [hs_eq]
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hqQ
          rw [sigmaCS, mem_edges_benesCrossStraightWalk_iff s huv] at hqe
          rw [benesCrossStraightRow_eq_of_r_le s (by omega),
            benesCrossStraightRow_eq_of_r_le s (by omega)] at hqe
          have hvu : v.1 = u.1 := hqe.2.2.trans hqe.2.1.symm
          exact (benesFlipBit_ne_self r u.1 _ (hCross.symm.trans hvu)).elim

/-- For every `r : ℕ`, `benesDiametralPartition r` is an edge geodesic partition of
`benesGraph r` (having cardinality `2 ^ (r + 1)` when `1 ≤ r`). -/
theorem isEdgeGeodesicPartition_benesDiametralPartition (r : ℕ) :
    IsEdgeGeodesicPartition (benesGraph r) (benesDiametralPartition r : Set _) := by
  rw [isEdgeGeodesicPartition_iff]
  refine ⟨fun p hp ↦ ?_, fun e he ↦ ?_⟩
  · rw [Finset.mem_coe, benesDiametralPartition, Finset.mem_union] at hp
    rcases hp with hpP | hpQ
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hpP
      exact isGeodesic_benesStraightCrossWalk r s
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hpQ
      exact isGeodesic_benesCrossStraightWalk r s
  · induction e using Sym2.ind with | _ a b =>
    have hadj : (benesGraph r).Adj a b := (benesGraph r).mem_edgeSet.mp he
    rcases benesGraph_adj_level_diff hadj with h | h
    · exact existsUnique_benesDiametralPartition_of_ordered hadj h
    · simpa [Sym2.eq_swap] using existsUnique_benesDiametralPartition_of_ordered hadj.symm h

/-- Upper bound `gpart_e(BN(r)) ≤ 2 ^ (r + 1)` for `1 ≤ r`. -/
theorem edgeGeodesicPartitionNum_benesGraph_le {r : ℕ} (hr : 1 ≤ r) :
    edgeGeodesicPartitionNum (benesGraph r) ≤ 2 ^ (r + 1) := by
  calc
    edgeGeodesicPartitionNum (benesGraph r)
        ≤ (benesDiametralPartition r).card :=
      edgeGeodesicPartitionNum_le_of_isEdgeGeodesicPartition
        (isEdgeGeodesicPartition_benesDiametralPartition r)
    _ = 2 ^ (r + 1) := card_benesDiametralPartition hr

end DiametralPartition

end Papers.arxiv_2207_07357
