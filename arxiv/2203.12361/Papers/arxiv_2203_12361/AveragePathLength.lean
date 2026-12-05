module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jia-Bao Liu, Yan Bao, and Wu-Ting Zheng, "Analyses of Some Structural Properties on a Class of
Hierarchical Scale-free Networks", arXiv:2203.12361 (v1, 2022), https://arxiv.org/abs/2203.12361v1,
DOI: 10.1142/S0218348X22501365. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2203_12361.Defs

/-!
# Average Path Length of Hierarchical Scale-Free Networks

This module formalizes Section 3.5 of Liu, Bao, and Zheng (`arXiv:2203.12361v1`), deriving exact
and asymptotic formulas for the total shortest-path distance $D_t$ and average path length
$\overline{D_t}$ of the hierarchical fractal scale-free network $G_t^z$.

Starting from the actual graph metric `SimpleGraph.dist` on
`Papers.arxiv_2203_12361.hierarchicalNet z t`, we establish:

1. **Last-layer bottom diameter bound and block distance preservation**: any two last-layer bottom
   vertices in $G_t^z$ lie at distance at most $2$, every constituent block embedding
   `Papers.arxiv_2203_12361.hierarchicalBlockEmbed z t c` is isometric with respect to shortest-path
   distance, and cross-block distances factor exact shortest paths through
   `Papers.arxiv_2203_12361.largestHub` and last-layer bottom portals.
2. **Portal distance recurrences and closed forms**: exact recurrences and closed-form evaluations
   for $P_t = \sum_u p_u(t)$ (`Papers.arxiv_2203_12361.sumDistToLargestHub`) and
   $Q_t = \sum_u q_u(t)$ (`Papers.arxiv_2203_12361.sumDistToLastLayerBottom`).
3. **Inter-block and total shortest-path distance**: decomposition $D_{t+1} = z D_t + \Delta_{t+1}$,
   exact closed form for the inter-block distance sum $\Delta_{t+1}$, and exact closed form for the
   total shortest-path distance $D_t$ and average path length $\overline{D_t}$ for all $z > 2$ and
   $t \ge 0$.
4. **Asymptotics and $z = 3$ specialization**: linear growth limit
   $\lim_{t \to \infty} \overline{D_t} / t = 4 (z - 1) / z^2$, logarithmic scaling with respect to
   $\ln N_t$, and the $z = 3$ exact identity and sharp remainder asymptotics.

## Main declarations

- `Papers.arxiv_2203_12361.distToLargestHub`, `Papers.arxiv_2203_12361.distToLastLayerBottom`:
  shortest-path distance from a vertex of $G_t^z$ to the largest hub and to the set of last-layer
  bottom vertices.
- `Papers.arxiv_2203_12361.dist_le_two_of_isLastLayerBottom`,
  `Papers.arxiv_2203_12361.dist_hierarchicalBlockEmbed`,
  `Papers.arxiv_2203_12361.dist_hierarchicalBlockEmbed_zero_ne`,
  `Papers.arxiv_2203_12361.dist_hierarchicalBlockEmbed_ne_zero`: isometric block embedding and
  exact cross-block shortest-path bridge formulas in $G_{t+1}^z$.
- `Papers.arxiv_2203_12361.sumDistToLargestHub`,
  `Papers.arxiv_2203_12361.sumDistToLastLayerBottom`,
  `Papers.arxiv_2203_12361.sumDistToLargestHub_succ`,
  `Papers.arxiv_2203_12361.sumDistToLastLayerBottom_succ`,
  `Papers.arxiv_2203_12361.cast_sumDistToLargestHub`,
  `Papers.arxiv_2203_12361.cast_sumDistToLastLayerBottom`: portal distance sums $P_t$ and $Q_t$,
  their coupled recurrences, and closed forms for $t \ge 1$.
- `Papers.arxiv_2203_12361.blockPairTotalDistanceNat`,
  `Papers.arxiv_2203_12361.deltaTotalDistanceNat`, `Papers.arxiv_2203_12361.deltaTotalDistance`,
  `Papers.arxiv_2203_12361.deltaTotalDistance_hierarchicalNet`: ordered cross-block distance sums
  and unordered inter-block total distance $\Delta_{t+1}$.
- `Papers.arxiv_2203_12361.graphTotalDistance_hierarchicalNet`,
  `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet`: closed-form total shortest-path
  distance $D_t$ and average path length $\overline{D_t}$ of $G_t^z$.
- `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_div_atTop`,
  `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_div_log_card_atTop`: asymptotic growth
  rates of $\overline{D_t}$ relative to $t$ and $\ln N_t$.
- `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three`,
  `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three_eq_log_card`,
  `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three_sub_log`,
  `Papers.arxiv_2203_12361.not_isBigO_graphAveragePathLength_three_sub_log_zpow_neg`,
  `Papers.arxiv_2203_12361.isBigO_graphAveragePathLength_three_sub_log`,
  `Papers.arxiv_2203_12361.isTheta_graphAveragePathLength_three_sub_log`: exact formulas and sharp
  remainder order $\Theta(t \cdot 3^{-t})$ for $G_t^3$.

## Source correspondence

- Section 3.5 (`\label{sct3.5}`, `\label{da1}`, `\label{da2}`, `\label{D}`):
  `Papers.arxiv_2203_12361.deltaTotalDistanceNat`, `Papers.arxiv_2203_12361.deltaTotalDistance`,
  `Papers.arxiv_2203_12361.graphTotalDistanceNat_hierarchicalNet_succ`,
  `Papers.arxiv_2203_12361.graphTotalDistance_hierarchicalNet_succ`.
- Equations (14)–(16) (`\label{trsum}`, `\label{eqp}`, `\label{eqq}`) and Lemma 3.5
  (`\label{lem}`, `\label{tr}`): `Papers.arxiv_2203_12361.sumDistToLargestHub_succ`,
  `Papers.arxiv_2203_12361.sumDistToLastLayerBottom_succ`,
  `Papers.arxiv_2203_12361.cast_sumDistToLargestHub`,
  `Papers.arxiv_2203_12361.cast_sumDistToLastLayerBottom`,
  `Papers.arxiv_2203_12361.deltaTotalDistanceNat_eq_add_choose`,
  `Papers.arxiv_2203_12361.deltaTotalDistance_hierarchicalNet`.
- Theorem 3.6 (`\label{thd2}`, `\label{dd}`, `\label{tri}`, `\label{dt}`):
  `Papers.arxiv_2203_12361.graphTotalDistance_hierarchicalNet_eq_sum`,
  `Papers.arxiv_2203_12361.sum_zpow_mul_deltaTotalDistance_hierarchicalNet`,
  `Papers.arxiv_2203_12361.graphTotalDistance_hierarchicalNet`.
- Theorem 3.7 (`\label{thD}`, `\label{dm}`, `\label{lim}`):
  `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet`,
  `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_div_atTop`,
  `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_div_log_card_atTop`.
- Corollary 3.8 (`\label{corD}`, `\label{D3}`):
  `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three`,
  `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three_eq_log_card`,
  `Papers.arxiv_2203_12361.graphAveragePathLength_hierarchicalNet_three_sub_log`,
  `Papers.arxiv_2203_12361.not_isBigO_graphAveragePathLength_three_sub_log_zpow_neg`,
  `Papers.arxiv_2203_12361.isBigO_graphAveragePathLength_three_sub_log`,
  `Papers.arxiv_2203_12361.isTheta_graphAveragePathLength_three_sub_log`,
  `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_three_sub_log_nhds_zero`,
  `Papers.arxiv_2203_12361.tendsto_graphAveragePathLength_three_div_log_atTop`.
-/

@[expose] public section

open scoped Finset Asymptotics

namespace Papers.arxiv_2203_12361

open SimpleGraph

/-! ### Portal Distances to the Largest Hub and Last-Layer Bottom Vertices -/

/-- Shortest-path distance $p_u(t)$ in $G_t^z$ from a vertex `u` to
`Papers.arxiv_2203_12361.largestHub z t`. -/
noncomputable def distToLargestHub (z t : ℕ) [NeZero z] (u : HierarchicalNetVertex z t) : ℕ :=
  (hierarchicalNet z t).dist u (largestHub z t)

/-- Unfolding formula for `Papers.arxiv_2203_12361.distToLargestHub`. -/
theorem distToLargestHub_def (z t : ℕ) [NeZero z] (u : HierarchicalNetVertex z t) :
    distToLargestHub z t u = (hierarchicalNet z t).dist u (largestHub z t) :=
  rfl

/-- `Papers.arxiv_2203_12361.distToLargestHub` vanishes at `Papers.arxiv_2203_12361.largestHub`. -/
@[simp]
theorem distToLargestHub_largestHub (z t : ℕ) [NeZero z] :
    distToLargestHub z t (largestHub z t) = 0 := by
  rw [distToLargestHub_def, dist_self]

/-- At generation `0`, `Papers.arxiv_2203_12361.distToLargestHub` is `0` at the hub and `1` at the
two bottom vertices. -/
theorem distToLargestHub_zero (z : ℕ) [NeZero z] (u : HierarchicalNetVertex z 0) :
    distToLargestHub z 0 u = if u.2 = 0 then 0 else 1 := by
  rw [distToLargestHub_def]
  split_ifs with hu
  · have heq : u = largestHub z 0 :=
      (isLargestHub_iff_eq_largestHub u).mp ((isLargestHub_zero u).mpr hu)
    rw [heq, dist_self]
  · exact dist_eq_one_iff_adj.mpr (by simp [hu])

/-- For $z > 1$, the set of last-layer bottom vertices in
`Papers.arxiv_2203_12361.HierarchicalNetVertex z t` is nonempty at every iteration
$t \in \mathbb{N}$. -/
theorem exists_isLastLayerBottom {z : ℕ} (hz : 1 < z) (t : ℕ) :
    ∃ b : HierarchicalNetVertex z t, isLastLayerBottom b :=
  ⟨(fun _ ↦ ⟨1, hz⟩, 1),
    (isLastLayerBottom_def _).mpr ⟨show (1 : Fin 3) ≠ 0 by decide, fun _ ↦ Nat.one_ne_zero⟩⟩

/-- Shortest-path distance $q_u(t)$ in $G_t^z$ from a vertex `u` to the set of last-layer bottom
vertices, defined as the infimum of `d(u, b)` over all `b` satisfying
`Papers.arxiv_2203_12361.isLastLayerBottom b`. -/
noncomputable def distToLastLayerBottom (z t : ℕ) (u : HierarchicalNetVertex z t) : ℕ :=
  sInf ((hierarchicalNet z t).dist u '' {b : HierarchicalNetVertex z t | isLastLayerBottom b})

/-- Unfolding formula for `Papers.arxiv_2203_12361.distToLastLayerBottom`. -/
theorem distToLastLayerBottom_def (z t : ℕ) (u : HierarchicalNetVertex z t) :
    distToLastLayerBottom z t u =
      sInf ((hierarchicalNet z t).dist u ''
        {b : HierarchicalNetVertex z t | isLastLayerBottom b}) :=
  rfl

/-- `Papers.arxiv_2203_12361.distToLastLayerBottom` is bounded above by the distance to any
last-layer bottom vertex. -/
theorem distToLastLayerBottom_le {z t : ℕ} (u : HierarchicalNetVertex z t)
    {b : HierarchicalNetVertex z t} (hb : isLastLayerBottom b) :
    distToLastLayerBottom z t u ≤ (hierarchicalNet z t).dist u b :=
  Nat.sInf_le ⟨b, hb, rfl⟩

/-- For $z > 1$, the infimum in `Papers.arxiv_2203_12361.distToLastLayerBottom` is attained at some
last-layer bottom vertex. -/
theorem exists_isLastLayerBottom_dist_eq {z : ℕ} (hz : 1 < z) (t : ℕ)
    (u : HierarchicalNetVertex z t) :
    ∃ b : HierarchicalNetVertex z t,
      isLastLayerBottom b ∧ (hierarchicalNet z t).dist u b = distToLastLayerBottom z t u := by
  obtain ⟨b₀, hb₀⟩ := exists_isLastLayerBottom hz t
  obtain ⟨b, hb, hdist⟩ := Nat.sInf_mem
    (show ((hierarchicalNet z t).dist u ''
        {b : HierarchicalNetVertex z t | isLastLayerBottom b}).Nonempty from ⟨_, b₀, hb₀, rfl⟩)
  exact ⟨b, hb, hdist.trans (distToLastLayerBottom_def z t u).symm⟩

/-- For $z > 1$, a natural number `d` bounds `Papers.arxiv_2203_12361.distToLastLayerBottom` from
below if and only if it bounds the distance to every last-layer bottom vertex from below. -/
theorem le_distToLastLayerBottom_iff {z : ℕ} (hz : 1 < z) {t : ℕ}
    {u : HierarchicalNetVertex z t} {d : ℕ} :
    d ≤ distToLastLayerBottom z t u ↔
      ∀ b : HierarchicalNetVertex z t, isLastLayerBottom b → d ≤ (hierarchicalNet z t).dist u b :=
  ⟨fun hd _ hb ↦ hd.trans (distToLastLayerBottom_le u hb), fun hall ↦ by
    obtain ⟨b, hb, hdist⟩ := exists_isLastLayerBottom_dist_eq hz t u
    exact hdist ▸ hall b hb⟩

/-- Every last-layer bottom vertex has `Papers.arxiv_2203_12361.distToLastLayerBottom` equal to
`0`. -/
theorem distToLastLayerBottom_eq_zero_of_isLastLayerBottom {z t : ℕ}
    {b : HierarchicalNetVertex z t} (hb : isLastLayerBottom b) :
    distToLastLayerBottom z t b = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using distToLastLayerBottom_le b hb)

/-- At generation `0`, `Papers.arxiv_2203_12361.distToLastLayerBottom` is `1` at the hub and `0` at
the two bottom vertices. -/
theorem distToLastLayerBottom_zero (z : ℕ) (u : HierarchicalNetVertex z 0) :
    distToLastLayerBottom z 0 u = if u.2 = 0 then 1 else 0 := by
  split_ifs with hu
  · refine le_antisymm ?_ ?_
    · have hb : isLastLayerBottom ((Fin.elim0, 1) : HierarchicalNetVertex z 0) := by simp
      exact (distToLastLayerBottom_le u hb).trans
        (le_of_eq (dist_eq_one_iff_adj.mpr (by simp [hu])))
    · rw [distToLastLayerBottom_def]
      obtain ⟨b, hb, hdist⟩ := Nat.sInf_mem (show ((hierarchicalNet z 0).dist u ''
          {b : HierarchicalNetVertex z 0 | isLastLayerBottom b}).Nonempty from
        ⟨_, (Fin.elim0, 1), by simp, rfl⟩)
      rw [Set.mem_ofPred_eq, isLastLayerBottom_zero] at hb
      have hadj : (hierarchicalNet z 0).Adj u b := by
        rw [hierarchicalNet_adj_zero, hu]
        exact hb.symm
      rw [← hdist, dist_eq_one_iff_adj.mpr hadj]
  · exact distToLastLayerBottom_eq_zero_of_isLastLayerBottom (by simp [hu])

private theorem distToLastLayerBottom_adj_step {z t : ℕ} {x y : HierarchicalNetVertex z t}
    (hz : 1 < z) (hadj : (hierarchicalNet z t).Adj x y) :
    distToLastLayerBottom z t y ≤ distToLastLayerBottom z t x + 1 := by
  obtain ⟨b, hb, hdist⟩ := exists_isLastLayerBottom_dist_eq hz t x
  have htri : (hierarchicalNet z t).dist y b ≤
      (hierarchicalNet z t).dist y x + (hierarchicalNet z t).dist x b :=
    (connected_hierarchicalNet (Nat.zero_lt_of_lt hz) t).dist_triangle
  have hyb := distToLastLayerBottom_le y hb
  rw [dist_eq_one_iff_adj.mpr hadj.symm, hdist] at htri
  omega

/-! ### Block Distance Preservation and Shortest-Path Bridge Formulas -/

/-- Any two last-layer bottom vertices in $G_t^z$ have shortest-path distance at most `2`. -/
theorem dist_le_two_of_isLastLayerBottom {z t : ℕ} {b₁ b₂ : HierarchicalNetVertex z t}
    (hb₁ : isLastLayerBottom b₁) (hb₂ : isLastLayerBottom b₂) :
    (hierarchicalNet z t).dist b₁ b₂ ≤ 2 := by
  induction t with
  | zero =>
    by_cases h : b₁ = b₂
    · simp [h]
    · have hadj : (hierarchicalNet z 0).Adj b₁ b₂ :=
        (hierarchicalNet_adj_zero z b₁ b₂).mpr fun h2 ↦ h (Prod.ext (Subsingleton.elim _ _) h2)
      rw [dist_eq_one_iff_adj.mpr hadj]
      omega
  | succ t ih =>
    have hz : 0 < z := (b₁.1 0).pos
    have _ : NeZero z := ⟨Nat.ne_of_gt hz⟩
    let z0 : Fin z := ⟨0, hz⟩
    obtain ⟨hb₁0, hb₁'⟩ := (isLastLayerBottom_succ b₁).mp hb₁
    obtain ⟨hb₂0, hb₂'⟩ := (isLastLayerBottom_succ b₂).mp hb₂
    have hb₁_eq : b₁ = hierarchicalBlockEmbed z t (b₁.1 0) (Fin.tail b₁.1, b₁.2) :=
      Prod.ext (Fin.cons_self_tail b₁.1).symm rfl
    have hb₂_eq : b₂ = hierarchicalBlockEmbed z t (b₂.1 0) (Fin.tail b₂.1, b₂.2) :=
      Prod.ext (Fin.cons_self_tail b₂.1).symm rfl
    by_cases hc : b₁.1 0 = b₂.1 0
    · rw [hb₁_eq, hb₂_eq, ← hc]
      have hreach := (connected_hierarchicalNet hz t) (Fin.tail b₁.1, b₁.2) (Fin.tail b₂.1, b₂.2)
      exact ((hierarchicalBlockEmbed z t (b₁.1 0)).toHom.dist_le hreach).trans (ih hb₁' hb₂')
    · rw [hb₁_eq, hb₂_eq]
      have hz0_ne₁ : z0 ≠ b₁.1 0 := fun h ↦ hb₁0 (by simp [← h, z0])
      have hz0_ne₂ : z0 ≠ b₂.1 0 := fun h ↦ hb₂0 (by simp [← h, z0])
      have hadj₁ := (hierarchicalBlockEmbed_adj_iff_of_ne hz0_ne₁ (largestHub z t)
        (Fin.tail b₁.1, b₁.2)).mpr (Or.inl ⟨rfl, isLargestHub_largestHub z t, hb₁'⟩)
      have hadj₂ := (hierarchicalBlockEmbed_adj_iff_of_ne hz0_ne₂ (largestHub z t)
        (Fin.tail b₂.1, b₂.2)).mpr (Or.inl ⟨rfl, isLargestHub_largestHub z t, hb₂'⟩)
      exact dist_le (Walk.cons hadj₁.symm (Walk.cons hadj₂ Walk.nil))

private theorem le_add_walk_length_of_adj_step {V : Type*} {G : SimpleGraph V} (f : V → ℕ)
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → f y ≤ f x + 1) :
    ∀ {u v : V} (p : G.Walk u v), f v ≤ f u + p.length
  | _, _, .nil => Nat.le_add_right _ _
  | _, _, .cons h p => by
    rw [Walk.length_cons]
    have hp := le_add_walk_length_of_adj_step f hf p
    have hstep := hf h
    omega

private theorem le_add_dist_of_adj_step {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (f : V → ℕ) (hf : ∀ ⦃x y : V⦄, G.Adj x y → f y ≤ f x + 1) (u v : V) :
    f v ≤ f u + G.dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  exact hp ▸ le_add_walk_length_of_adj_step f hf p

private noncomputable def blockZeroPotential {z t : ℕ} [NeZero z]
    (u : HierarchicalNetVertex z t) (w : HierarchicalNetVertex z (t + 1)) : ℕ :=
  if (w.1 0).1 = 0 then (hierarchicalNet z t).dist u (Fin.tail w.1, w.2)
  else (hierarchicalNet z t).dist u (largestHub z t) + 1 +
    distToLastLayerBottom z t (Fin.tail w.1, w.2)

private theorem blockZeroPotential_adj_step {z t : ℕ} [NeZero z] (hz : 0 < z)
    (u : HierarchicalNetVertex z t) {x y : HierarchicalNetVertex z (t + 1)}
    (hadj : (hierarchicalNet z (t + 1)).Adj x y) :
    blockZeroPotential u y ≤ blockZeroPotential u x + 1 := by
  have hconn := connected_hierarchicalNet hz t
  dsimp only [blockZeroPotential]
  by_cases hxy : x.1 0 = y.1 0
  · have hadj' := (hierarchicalNet_adj_succ_of_eq hxy).mp hadj
    by_cases hx0 : (x.1 0).1 = 0
    · simp only [hx0, show (y.1 0).1 = 0 from hxy ▸ hx0, ↓reduceIte]
      have htri := hconn.dist_triangle (u := u) (v := (Fin.tail x.1, x.2))
        (w := (Fin.tail y.1, y.2))
      rwa [dist_eq_one_iff_adj.mpr hadj'] at htri
    · have hz1 : 1 < z := by have := (x.1 0).isLt; omega
      simp only [hx0, show (y.1 0).1 ≠ 0 from hxy ▸ hx0, ↓reduceIte]
      have hq := distToLastLayerBottom_adj_step hz1 hadj'
      omega
  · rcases (hierarchicalNet_adj_succ_of_ne hxy).mp hadj with ⟨hx0, hhub, hbot⟩ | ⟨hy0, hhub, hbot⟩
    · have hy0 : (y.1 0).1 ≠ 0 := fun h0 ↦ hxy (Fin.ext (hx0.trans h0.symm))
      simp only [hx0, hy0, ↓reduceIte, (isLargestHub_iff_eq_largestHub _).mp hhub,
        distToLastLayerBottom_eq_zero_of_isLastLayerBottom hbot, add_zero]
      exact le_rfl
    · have hx0 : (x.1 0).1 ≠ 0 := fun h0 ↦ hxy (Fin.ext (h0.trans hy0.symm))
      simp only [hx0, hy0, ↓reduceIte, (isLargestHub_iff_eq_largestHub _).mp hhub]
      omega

private noncomputable def blockNonzeroPotential {z t : ℕ} (c : Fin z)
    (u : HierarchicalNetVertex z t) (w : HierarchicalNetVertex z (t + 1)) : ℕ :=
  if w.1 0 = c then (hierarchicalNet z t).dist u (Fin.tail w.1, w.2)
  else if (w.1 0).1 = 0 then distToLastLayerBottom z t u + 1
  else distToLastLayerBottom z t u + 2 + distToLastLayerBottom z t (Fin.tail w.1, w.2)

private theorem blockNonzeroPotential_adj_step {z t : ℕ} {c : Fin z} (hc : c.1 ≠ 0)
    (u : HierarchicalNetVertex z t) {x y : HierarchicalNetVertex z (t + 1)}
    (hadj : (hierarchicalNet z (t + 1)).Adj x y) :
    blockNonzeroPotential c u y ≤ blockNonzeroPotential c u x + 1 := by
  have hz : 0 < z := c.pos
  have hz1 : 1 < z := by have := c.isLt; omega
  have hconn := connected_hierarchicalNet hz t
  dsimp only [blockNonzeroPotential]
  by_cases hxy : x.1 0 = y.1 0
  · have hadj' := (hierarchicalNet_adj_succ_of_eq hxy).mp hadj
    by_cases hxc : x.1 0 = c
    · simp only [hxc, show y.1 0 = c from hxy.symm.trans hxc, ↓reduceIte]
      have htri := hconn.dist_triangle (u := u) (v := (Fin.tail x.1, x.2))
        (w := (Fin.tail y.1, y.2))
      rwa [dist_eq_one_iff_adj.mpr hadj'] at htri
    · simp only [hxc, show y.1 0 ≠ c from hxy ▸ hxc, ↓reduceIte]
      by_cases hx0 : (x.1 0).1 = 0
      · simp only [hx0, show (y.1 0).1 = 0 from hxy ▸ hx0, ↓reduceIte]; omega
      · simp only [hx0, show (y.1 0).1 ≠ 0 from hxy ▸ hx0, ↓reduceIte]
        have hq := distToLastLayerBottom_adj_step hz1 hadj'
        omega
  · rcases (hierarchicalNet_adj_succ_of_ne hxy).mp hadj with ⟨hx0, _, hbot⟩ | ⟨hy0, _, hbot⟩
    · have hy0 : (y.1 0).1 ≠ 0 := fun h0 ↦ hxy (Fin.ext (hx0.trans h0.symm))
      simp only [show x.1 0 ≠ c from fun h ↦ hc (h ▸ hx0), hx0, ↓reduceIte]
      by_cases hyc : y.1 0 = c
      · simp only [hyc, ↓reduceIte]
        obtain ⟨b₀, hb₀, hdist₀⟩ := exists_isLastLayerBottom_dist_eq hz1 t u
        have hbb := dist_le_two_of_isLastLayerBottom hb₀ hbot
        have htri := hconn.dist_triangle (u := u) (v := b₀) (w := (Fin.tail y.1, y.2))
        omega
      · simp only [hyc, hy0, ↓reduceIte,
          distToLastLayerBottom_eq_zero_of_isLastLayerBottom hbot, add_zero]; omega
    · have hx0 : (x.1 0).1 ≠ 0 := fun h0 ↦ hxy (Fin.ext (h0.trans hy0.symm))
      simp only [show y.1 0 ≠ c from fun h ↦ hc (h ▸ hy0), hy0, ↓reduceIte]
      by_cases hxc : x.1 0 = c
      · simp only [hxc, ↓reduceIte]; have hq := distToLastLayerBottom_le u hbot; omega
      · simp only [hxc, hx0, ↓reduceIte]; omega

/-- Every constituent block embedding `hierarchicalBlockEmbed z t c` preserves
shortest-path distances in $G_{t+1}^z$ isometrically. -/
theorem dist_hierarchicalBlockEmbed (z t : ℕ) (c : Fin z)
    (u v : HierarchicalNetVertex z t) :
    (hierarchicalNet z (t + 1)).dist
        (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t c v) =
      (hierarchicalNet z t).dist u v := by
  have hz : 0 < z := c.pos
  have _ : NeZero z := ⟨Nat.ne_of_gt hz⟩
  have hreach := (connected_hierarchicalNet hz t) u v
  refine le_antisymm ((hierarchicalBlockEmbed z t c).toHom.dist_le hreach) ?_
  have hconn_succ := connected_hierarchicalNet hz (t + 1)
  by_cases hc0 : c.1 = 0
  · have hle := le_add_dist_of_adj_step hconn_succ (blockZeroPotential u)
      (fun _ _ h ↦ blockZeroPotential_adj_step hz u h)
      (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t c v)
    simpa [blockZeroPotential, hc0] using hle
  · have hle := le_add_dist_of_adj_step hconn_succ (blockNonzeroPotential c u)
      (fun _ _ h ↦ blockNonzeroPotential_adj_step hc0 u h)
      (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t c v)
    simpa [blockNonzeroPotential] using hle

/-- Exact shortest-path distance in $G_{t+1}^z$ between a vertex `u` in block `0` and a vertex `v`
in a nonzero block `c` (`c.1 ≠ 0`):
$d_{t+1}((0, u), (c, v)) = p_u(t) + 1 + q_v(t)$. -/
theorem dist_hierarchicalBlockEmbed_zero_ne {z t : ℕ} [NeZero z] {c : Fin z} (hc : c.1 ≠ 0)
    (u v : HierarchicalNetVertex z t) :
    (hierarchicalNet z (t + 1)).dist
        (hierarchicalBlockEmbed z t ⟨0, c.pos⟩ u) (hierarchicalBlockEmbed z t c v) =
      distToLargestHub z t u + 1 + distToLastLayerBottom z t v := by
  have hz : 0 < z := c.pos
  have hz1 : 1 < z := by have := c.isLt; omega
  have hz0_ne : (⟨0, c.pos⟩ : Fin z) ≠ c := fun h ↦ hc (by simp [← h])
  have hconn_succ := connected_hierarchicalNet hz (t + 1)
  refine le_antisymm ?_ ?_
  · obtain ⟨b, hb, hdist_b⟩ := exists_isLastLayerBottom_dist_eq hz1 t v
    have hadj : (hierarchicalNet z (t + 1)).Adj
        (hierarchicalBlockEmbed z t ⟨0, c.pos⟩ (largestHub z t))
        (hierarchicalBlockEmbed z t c b) :=
      (hierarchicalBlockEmbed_adj_iff_of_ne hz0_ne _ _).mpr
        (Or.inl ⟨rfl, isLargestHub_largestHub z t, hb⟩)
    have htri := (hconn_succ.dist_triangle
      (u := hierarchicalBlockEmbed z t ⟨0, c.pos⟩ u)
      (v := hierarchicalBlockEmbed z t ⟨0, c.pos⟩ (largestHub z t))
      (w := hierarchicalBlockEmbed z t c v)).trans
      (Nat.add_le_add_left (hconn_succ.dist_triangle
        (v := hierarchicalBlockEmbed z t c b)) _)
    have hbv : (hierarchicalNet z t).dist b v = distToLastLayerBottom z t v :=
      dist_comm.trans hdist_b
    rw [dist_hierarchicalBlockEmbed, ← distToLargestHub_def, dist_eq_one_iff_adj.mpr hadj,
      dist_hierarchicalBlockEmbed, hbv] at htri
    omega
  · have hle := le_add_dist_of_adj_step hconn_succ (blockZeroPotential u)
      (fun _ _ h ↦ blockZeroPotential_adj_step hz u h)
      (hierarchicalBlockEmbed z t ⟨0, c.pos⟩ u) (hierarchicalBlockEmbed z t c v)
    simpa [blockZeroPotential, hc, distToLargestHub_def] using hle

/-- Exact shortest-path distance in $G_{t+1}^z$ between vertices `u` and `v` in distinct nonzero
blocks `c ≠ d` (`c.1 ≠ 0`, `d.1 ≠ 0`):
$d_{t+1}((c, u), (d, v)) = q_u(t) + 2 + q_v(t)$. -/
theorem dist_hierarchicalBlockEmbed_ne_zero {z t : ℕ} {c d : Fin z}
    (hcd : c ≠ d) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0)
    (u v : HierarchicalNetVertex z t) :
    (hierarchicalNet z (t + 1)).dist
        (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v) =
      distToLastLayerBottom z t u + 2 + distToLastLayerBottom z t v := by
  have hz : 0 < z := c.pos
  have _ : NeZero z := ⟨Nat.ne_of_gt hz⟩
  have hz1 : 1 < z := by have := c.isLt; omega
  let z0 : Fin z := ⟨0, hz⟩
  have hz0_c : z0 ≠ c := fun h ↦ hc (by simp [← h, z0])
  have hz0_d : z0 ≠ d := fun h ↦ hd (by simp [← h, z0])
  have hconn_succ := connected_hierarchicalNet hz (t + 1)
  refine le_antisymm ?_ ?_
  · obtain ⟨bu, hbu, hdist_u⟩ := exists_isLastLayerBottom_dist_eq hz1 t u
    obtain ⟨bv, hbv, hdist_v⟩ := exists_isLastLayerBottom_dist_eq hz1 t v
    have hadj_u : (hierarchicalNet z (t + 1)).Adj
        (hierarchicalBlockEmbed z t c bu)
        (hierarchicalBlockEmbed z t z0 (largestHub z t)) :=
      (hierarchicalBlockEmbed_adj_iff_of_ne hz0_c.symm _ _).mpr
        (Or.inr ⟨rfl, isLargestHub_largestHub z t, hbu⟩)
    have hadj_v : (hierarchicalNet z (t + 1)).Adj
        (hierarchicalBlockEmbed z t z0 (largestHub z t))
        (hierarchicalBlockEmbed z t d bv) :=
      (hierarchicalBlockEmbed_adj_iff_of_ne hz0_d _ _).mpr
        (Or.inl ⟨rfl, isLargestHub_largestHub z t, hbv⟩)
    have hstep1 := hconn_succ.dist_triangle
      (u := hierarchicalBlockEmbed z t c u)
      (v := hierarchicalBlockEmbed z t c bu)
      (w := hierarchicalBlockEmbed z t d v)
    have hstep2 := (hconn_succ.dist_triangle
      (u := hierarchicalBlockEmbed z t c bu)
      (v := hierarchicalBlockEmbed z t z0 (largestHub z t))
      (w := hierarchicalBlockEmbed z t d v)).trans
      (Nat.add_le_add_left (hconn_succ.dist_triangle
        (v := hierarchicalBlockEmbed z t d bv)) _)
    have hbv_eq : (hierarchicalNet z t).dist bv v = distToLastLayerBottom z t v :=
      dist_comm.trans hdist_v
    rw [dist_hierarchicalBlockEmbed, hdist_u] at hstep1
    rw [dist_eq_one_iff_adj.mpr hadj_u, dist_eq_one_iff_adj.mpr hadj_v,
      dist_hierarchicalBlockEmbed, hbv_eq] at hstep2
    omega
  · have hle := le_add_dist_of_adj_step hconn_succ (blockNonzeroPotential c u)
      (fun _ _ h ↦ blockNonzeroPotential_adj_step hc u h)
      (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v)
    simpa [blockNonzeroPotential, hcd.symm, hd] using hle

/-! ### Recursive Portal Distance Formulas and Coupled Sums $P_t$ and $Q_t$ -/

private theorem largestHub_succ_eq_embed {z : ℕ} [NeZero z] (hz : 0 < z) (t : ℕ) :
    largestHub z (t + 1) = hierarchicalBlockEmbed z t ⟨0, hz⟩ (largestHub z t) := by
  rw [largestHub_def, hierarchicalBlockEmbed_apply, largestHub_def]
  exact Prod.ext (funext (Fin.cases (Fin.ext (Fin.val_zero z)) fun _ ↦ rfl)) rfl

/-- In block `0`, `Papers.arxiv_2203_12361.distToLargestHub` at generation `t + 1` equals
`Papers.arxiv_2203_12361.distToLargestHub` at generation `t`. -/
theorem distToLargestHub_hierarchicalBlockEmbed_zero {z : ℕ} [NeZero z] (hz : 0 < z) (t : ℕ)
    (u : HierarchicalNetVertex z t) :
    distToLargestHub z (t + 1) (hierarchicalBlockEmbed z t ⟨0, hz⟩ u) =
      distToLargestHub z t u := by
  rw [distToLargestHub_def, largestHub_succ_eq_embed hz t, dist_hierarchicalBlockEmbed,
    distToLargestHub_def]

/-- In any nonzero block `c` (`c.1 ≠ 0`), `Papers.arxiv_2203_12361.distToLargestHub` at
generation `t + 1` equals `distToLastLayerBottom z t u + 1`. -/
theorem distToLargestHub_hierarchicalBlockEmbed_of_ne_zero {z t : ℕ} [NeZero z] {c : Fin z}
    (hc : c.1 ≠ 0) (u : HierarchicalNetVertex z t) :
    distToLargestHub z (t + 1) (hierarchicalBlockEmbed z t c u) =
      distToLastLayerBottom z t u + 1 := by
  rw [distToLargestHub_def, largestHub_succ_eq_embed c.pos t, dist_comm,
    dist_hierarchicalBlockEmbed_zero_ne hc, distToLargestHub_largestHub, zero_add, add_comm]

/-- For $z > 1$, in block `0`, `Papers.arxiv_2203_12361.distToLastLayerBottom` at generation `t + 1`
equals `distToLargestHub z t u + 1`. -/
theorem distToLastLayerBottom_hierarchicalBlockEmbed_zero {z : ℕ} [NeZero z] (hz : 1 < z) (t : ℕ)
    (u : HierarchicalNetVertex z t) :
    distToLastLayerBottom z (t + 1)
        (hierarchicalBlockEmbed z t ⟨0, Nat.zero_lt_of_lt hz⟩ u) =
      distToLargestHub z t u + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨b, hb⟩ := exists_isLastLayerBottom hz t
    let c1 : Fin z := ⟨1, hz⟩
    have hc1 : c1.1 ≠ 0 := Nat.one_ne_zero
    have hbot : isLastLayerBottom (hierarchicalBlockEmbed z t c1 b) :=
      (isLastLayerBottom_cons c1 b).mpr ⟨hc1, hb⟩
    refine (distToLastLayerBottom_le _ hbot).trans ?_
    rw [dist_hierarchicalBlockEmbed_zero_ne hc1,
      distToLastLayerBottom_eq_zero_of_isLastLayerBottom hb, add_zero]
  · rw [le_distToLastLayerBottom_iff hz]
    intro w hw
    obtain ⟨hw0, hw'⟩ := (isLastLayerBottom_succ w).mp hw
    have hw_eq : w = hierarchicalBlockEmbed z t (w.1 0) (Fin.tail w.1, w.2) :=
      Prod.ext (Fin.cons_self_tail w.1).symm rfl
    rw [hw_eq, dist_hierarchicalBlockEmbed_zero_ne hw0,
      distToLastLayerBottom_eq_zero_of_isLastLayerBottom hw', add_zero]

/-- In any nonzero block `c` (`c.1 ≠ 0`), `Papers.arxiv_2203_12361.distToLastLayerBottom` at
generation `t + 1` equals `Papers.arxiv_2203_12361.distToLastLayerBottom` at generation `t`. -/
theorem distToLastLayerBottom_hierarchicalBlockEmbed_of_ne_zero {z t : ℕ} {c : Fin z}
    (hc : c.1 ≠ 0) (u : HierarchicalNetVertex z t) :
    distToLastLayerBottom z (t + 1) (hierarchicalBlockEmbed z t c u) =
      distToLastLayerBottom z t u := by
  have hz1 : 1 < z := by have := c.isLt; omega
  refine le_antisymm ?_ ?_
  · obtain ⟨b, hb, hdist⟩ := exists_isLastLayerBottom_dist_eq hz1 t u
    have hbot : isLastLayerBottom (hierarchicalBlockEmbed z t c b) :=
      (isLastLayerBottom_cons c b).mpr ⟨hc, hb⟩
    exact (distToLastLayerBottom_le _ hbot).trans (by rw [dist_hierarchicalBlockEmbed, hdist])
  · rw [le_distToLastLayerBottom_iff hz1]
    intro w hw
    obtain ⟨hw0, hw'⟩ := (isLastLayerBottom_succ w).mp hw
    have hw_eq : w = hierarchicalBlockEmbed z t (w.1 0) (Fin.tail w.1, w.2) :=
      Prod.ext (Fin.cons_self_tail w.1).symm rfl
    rw [hw_eq]
    by_cases hcw : c = w.1 0
    · rw [← hcw, dist_hierarchicalBlockEmbed]
      exact distToLastLayerBottom_le u hw'
    · rw [dist_hierarchicalBlockEmbed_ne_zero hcw hc hw0]
      omega

/-- Sum $P_t = \sum_{u \in V(G_t^z)} p_u(t)$ of shortest-path distances from all vertices of
$G_t^z$ to `Papers.arxiv_2203_12361.largestHub z t`. -/
noncomputable def sumDistToLargestHub (z t : ℕ) [NeZero z] : ℕ :=
  ∑ u : HierarchicalNetVertex z t, distToLargestHub z t u

/-- Unfolding formula for `Papers.arxiv_2203_12361.sumDistToLargestHub`. -/
theorem sumDistToLargestHub_def (z t : ℕ) [NeZero z] :
    sumDistToLargestHub z t = ∑ u : HierarchicalNetVertex z t, distToLargestHub z t u :=
  rfl

/-- At generation `0`, the sum of distances to the largest hub in the triangle $G_0^z$ is `2`. -/
@[simp]
theorem sumDistToLargestHub_zero (z : ℕ) [NeZero z] :
    sumDistToLargestHub z 0 = 2 := by
  rw [sumDistToLargestHub_def, ← (hierarchicalNetZeroIso z).symm.toEquiv.sum_comp]
  simp only [RelIso.coe_fn_toEquiv, hierarchicalNetZeroIso_symm_apply, distToLargestHub_zero]
  exact (by decide : (∑ i : Fin 3, if i = 0 then 0 else 1) = 2)

/-- Sum $Q_t = \sum_{u \in V(G_t^z)} q_u(t)$ of shortest-path distances from all vertices of
$G_t^z$ to the set of last-layer bottom vertices. -/
noncomputable def sumDistToLastLayerBottom (z t : ℕ) : ℕ :=
  ∑ u : HierarchicalNetVertex z t, distToLastLayerBottom z t u

/-- Unfolding formula for `Papers.arxiv_2203_12361.sumDistToLastLayerBottom`. -/
theorem sumDistToLastLayerBottom_def (z t : ℕ) :
    sumDistToLastLayerBottom z t = ∑ u : HierarchicalNetVertex z t, distToLastLayerBottom z t u :=
  rfl

/-- At generation `0`, the sum of distances to last-layer bottom vertices in the triangle $G_0^z$
is `1`. -/
@[simp]
theorem sumDistToLastLayerBottom_zero (z : ℕ) :
    sumDistToLastLayerBottom z 0 = 1 := by
  rw [sumDistToLastLayerBottom_def, ← (hierarchicalNetZeroIso z).symm.toEquiv.sum_comp]
  simp only [RelIso.coe_fn_toEquiv, hierarchicalNetZeroIso_symm_apply, distToLastLayerBottom_zero]
  exact (by decide : (∑ i : Fin 3, if i = 0 then 1 else 0) = 1)

private theorem sum_succ_hierarchicalNetVertex {z t : ℕ} {M : Type*} [AddCommMonoid M]
    (f : HierarchicalNetVertex z (t + 1) → M) :
    (∑ w : HierarchicalNetVertex z (t + 1), f w) =
      ∑ c : Fin z, ∑ u : HierarchicalNetVertex z t, f (hierarchicalBlockEmbed z t c u) := by
  rw [← (hierarchicalNetVertexSuccEquiv z t).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Coupled recurrence for `Papers.arxiv_2203_12361.sumDistToLargestHub` in terms of $|V(G_t^z)|$:
for $z > 1$, $P_{t+1} = (z - 1) (Q_t + |V(G_t^z)|) + P_t$. -/
theorem sumDistToLargestHub_succ_eq_card {z : ℕ} [NeZero z] (hz : 1 < z) (t : ℕ) :
    sumDistToLargestHub z (t + 1) =
      (z - 1) * (sumDistToLastLayerBottom z t + Fintype.card (HierarchicalNetVertex z t)) +
        sumDistToLargestHub z t := by
  have hz0 : 0 < z := Nat.zero_lt_of_lt hz
  let z0 : Fin z := ⟨0, hz0⟩
  rw [sumDistToLargestHub_def, sum_succ_hierarchicalNetVertex,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  have h0 := (Finset.sum_congr (s₁ := Finset.univ) rfl fun u _ ↦
    distToLargestHub_hierarchicalBlockEmbed_zero hz0 t u).trans (sumDistToLargestHub_def z t).symm
  have hne_sum : ∀ c ∈ (Finset.univ : Finset (Fin z)).erase z0,
      (∑ u : HierarchicalNetVertex z t,
        distToLargestHub z (t + 1) (hierarchicalBlockEmbed z t c u)) =
        sumDistToLastLayerBottom z t + Fintype.card (HierarchicalNetVertex z t) := fun c hc ↦ by
    have hc0 : c.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hc (Fin.ext h)
    rw [Finset.sum_congr rfl fun u _ ↦ distToLargestHub_hierarchicalBlockEmbed_of_ne_zero hc0 u,
      Finset.sum_add_distrib, ← sumDistToLastLayerBottom_def, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  rw [h0, Finset.sum_congr rfl hne_sum, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.add_comm]

/-- Coupled recurrence for `Papers.arxiv_2203_12361.sumDistToLargestHub`: for $z > 1$,
$P_{t+1} = (z - 1) (Q_t + 3 z^t) + P_t$. -/
theorem sumDistToLargestHub_succ {z : ℕ} [NeZero z] (hz : 1 < z) (t : ℕ) :
    sumDistToLargestHub z (t + 1) =
      (z - 1) * (sumDistToLastLayerBottom z t + 3 * z ^ t) + sumDistToLargestHub z t := by
  rw [sumDistToLargestHub_succ_eq_card hz t, card_hierarchicalNetVertex]

/-- Coupled recurrence for `Papers.arxiv_2203_12361.sumDistToLastLayerBottom` in terms of
$|V(G_t^z)|$: for $z > 1$, $Q_{t+1} = P_t + |V(G_t^z)| + (z - 1) Q_t$. -/
theorem sumDistToLastLayerBottom_succ_eq_card {z : ℕ} [NeZero z] (hz : 1 < z) (t : ℕ) :
    sumDistToLastLayerBottom z (t + 1) =
      sumDistToLargestHub z t + Fintype.card (HierarchicalNetVertex z t) +
        (z - 1) * sumDistToLastLayerBottom z t := by
  let z0 : Fin z := ⟨0, Nat.zero_lt_of_lt hz⟩
  rw [sumDistToLastLayerBottom_def, sum_succ_hierarchicalNetVertex,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  have h0 : (∑ u : HierarchicalNetVertex z t,
      distToLastLayerBottom z (t + 1) (hierarchicalBlockEmbed z t z0 u)) =
      sumDistToLargestHub z t + Fintype.card (HierarchicalNetVertex z t) := by
    rw [Finset.sum_congr rfl fun u _ ↦ distToLastLayerBottom_hierarchicalBlockEmbed_zero hz t u,
      Finset.sum_add_distrib, ← sumDistToLargestHub_def, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  have hne_sum : ∀ c ∈ (Finset.univ : Finset (Fin z)).erase z0,
      (∑ u : HierarchicalNetVertex z t,
        distToLastLayerBottom z (t + 1) (hierarchicalBlockEmbed z t c u)) =
        sumDistToLastLayerBottom z t := fun c hc ↦
    (Finset.sum_congr rfl fun u _ ↦
      distToLastLayerBottom_hierarchicalBlockEmbed_of_ne_zero
        (fun h ↦ Finset.ne_of_mem_erase hc (Fin.ext h)) u).trans
      (sumDistToLastLayerBottom_def z t).symm
  rw [h0, Finset.sum_congr rfl hne_sum, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Coupled recurrence for `Papers.arxiv_2203_12361.sumDistToLastLayerBottom`: for $z > 1$,
$Q_{t+1} = P_t + 3 z^t + (z - 1) Q_t$. -/
theorem sumDistToLastLayerBottom_succ {z : ℕ} [NeZero z] (hz : 1 < z) (t : ℕ) :
    sumDistToLastLayerBottom z (t + 1) =
      sumDistToLargestHub z t + 3 * z ^ t + (z - 1) * sumDistToLastLayerBottom z t := by
  rw [sumDistToLastLayerBottom_succ_eq_card hz t, card_hierarchicalNetVertex]

private theorem zpow_sub_one_eq_div {x : ℝ} (hx : x ≠ 0) (t : ℕ) :
    x ^ ((t : ℤ) - 1) = x ^ t / x := by
  rw [zpow_sub₀ hx, zpow_natCast, zpow_one]

private theorem zpow_sub_two_eq_div {x : ℝ} (hx : x ≠ 0) (t : ℕ) :
    x ^ ((t : ℤ) - 2) = x ^ t / x ^ 2 := by
  rw [zpow_sub₀ hx, zpow_natCast, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]

private theorem zpow_two_mul_sub_one_eq_div {x : ℝ} (hx : x ≠ 0) (t : ℕ) :
    x ^ (2 * (t : ℤ) - 1) = x ^ (2 * t) / x := by
  rw [show (2 * (t : ℤ) - 1) = ((2 * t : ℕ) : ℤ) - 1 by push_cast; ring,
    zpow_sub₀ hx, zpow_natCast, zpow_one]

private theorem zpow_two_mul_sub_two_eq_div {x : ℝ} (hx : x ≠ 0) (t : ℕ) :
    x ^ (2 * (t : ℤ) - 2) = x ^ (2 * t) / x ^ 2 := by
  rw [show (2 * (t : ℤ) - 2) = ((2 * t : ℕ) : ℤ) - ((2 : ℕ) : ℤ) by push_cast; ring,
    zpow_sub₀ hx, zpow_natCast, zpow_natCast]

private theorem cast_portal_linear_comb {z : ℕ} [NeZero z] (hz : 1 < z) (t : ℕ) :
    (sumDistToLargestHub z t : ℝ) + ((z : ℝ) - 1) * (sumDistToLastLayerBottom z t : ℝ) =
      (z : ℝ) ^ ((t : ℤ) - 1) * ((z : ℝ) ^ 2 + (6 * (t : ℝ) + 1) * (z : ℝ) - 6 * (t : ℝ)) := by
  have hzr : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne z)
  induction t with
  | zero =>
    rw [sumDistToLargestHub_zero, sumDistToLastLayerBottom_zero, zpow_sub_one_eq_div hzr 0]
    push_cast; field_simp; ring
  | succ t ih =>
    have hp := congrArg (Nat.cast : ℕ → ℝ) (sumDistToLargestHub_succ hz t)
    have hq := congrArg (Nat.cast : ℕ → ℝ) (sumDistToLastLayerBottom_succ hz t)
    push_cast [show 1 ≤ z by omega] at hp hq
    have ih' := eq_sub_of_add_eq ih
    rw [zpow_sub_one_eq_div hzr t] at ih'
    rw [hp, hq, ih', zpow_sub_one_eq_div hzr (t + 1), pow_succ]
    push_cast; field_simp; ring

/-- Closed-form evaluation of `Papers.arxiv_2203_12361.sumDistToLargestHub` cast to `ℝ`: for
$z > 1$ and $t \ge 1$, $P_t = z^{t - 2} (4 z^2 + (6 t - 8) z - 6 t + 6)$. -/
theorem cast_sumDistToLargestHub {z : ℕ} [NeZero z] (hz : 1 < z) {t : ℕ} (ht : 1 ≤ t) :
    (sumDistToLargestHub z t : ℝ) =
      (z : ℝ) ^ ((t : ℤ) - 2) *
        (4 * (z : ℝ) ^ 2 + (6 * (t : ℝ) - 8) * (z : ℝ) - 6 * (t : ℝ) + 6) := by
  have hzr : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne z)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hp := congrArg (Nat.cast : ℕ → ℝ) (sumDistToLargestHub_succ hz k)
  push_cast [show 1 ≤ z by omega] at hp
  have hcomb := eq_sub_of_add_eq (cast_portal_linear_comb hz k)
  rw [zpow_sub_one_eq_div hzr k] at hcomb
  rw [hp, hcomb, zpow_sub_two_eq_div hzr (k + 1), pow_succ]
  push_cast; field_simp; ring

/-- Closed-form evaluation of `Papers.arxiv_2203_12361.sumDistToLastLayerBottom` cast to `ℝ`: for
$z > 1$ and $t \ge 1$, $Q_t = z^{t - 2} (z^2 + (6 t - 2) z - 6 t + 6)$. -/
theorem cast_sumDistToLastLayerBottom {z : ℕ} (hz : 1 < z) {t : ℕ} (ht : 1 ≤ t) :
    (sumDistToLastLayerBottom z t : ℝ) =
      (z : ℝ) ^ ((t : ℤ) - 2) *
        ((z : ℝ) ^ 2 + (6 * (t : ℝ) - 2) * (z : ℝ) - 6 * (t : ℝ) + 6) := by
  have _ : NeZero z := ⟨by omega⟩
  have hzr : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hq := congrArg (Nat.cast : ℕ → ℝ) (sumDistToLastLayerBottom_succ hz k)
  push_cast [show 1 ≤ z by omega] at hq
  have hcomb := eq_sub_of_add_eq (cast_portal_linear_comb hz k)
  rw [zpow_sub_one_eq_div hzr k] at hcomb
  rw [hq, hcomb, zpow_sub_two_eq_div hzr (k + 1), pow_succ]
  push_cast; field_simp; ring

/-- At $t = 0$ and $z = 4$ ($z > 2$), `Papers.arxiv_2203_12361.sumDistToLargestHub 4 0 = 2`,
whereas the $t \ge 1$ formula $z^{t - 2} (4 z^2 + (6 t - 8) z - 6 t + 6)$ evaluates to $19 / 8$. -/
theorem sumDistToLargestHub_zero_four_ne_formula :
    (sumDistToLargestHub 4 0 : ℝ) ≠
      (4 : ℝ) ^ ((0 : ℤ) - 2) *
        (4 * (4 : ℝ) ^ 2 + (6 * ((0 : ℕ) : ℝ) - 8) * (4 : ℝ) - 6 * ((0 : ℕ) : ℝ) + 6) := by
  rw [sumDistToLargestHub_zero]
  norm_num

/-- At $t = 0$ and $z = 4$ ($z > 2$), `Papers.arxiv_2203_12361.sumDistToLastLayerBottom 4 0 = 1`,
whereas the $t \ge 1$ formula $z^{t - 2} (z^2 + (6 t - 2) z - 6 t + 6)$ evaluates to $7 / 8$. -/
theorem sumDistToLastLayerBottom_zero_four_ne_formula :
    (sumDistToLastLayerBottom 4 0 : ℝ) ≠
      (4 : ℝ) ^ ((0 : ℤ) - 2) *
        ((4 : ℝ) ^ 2 + (6 * ((0 : ℕ) : ℝ) - 2) * (4 : ℝ) - 6 * ((0 : ℕ) : ℝ) + 6) := by
  rw [sumDistToLastLayerBottom_zero]
  norm_num

/-! ### Cross-Block Distance Sums and Inter-Block Total Distance $\Delta_{t+1}$ -/

/-- Ordered sum $\Delta^{c, d}_{t+1} = \sum_{u, v \in V(G_t^z)} d_{t+1}((c, u), (d, v))$ of
shortest-path distances in $G_{t+1}^z$ between constituent blocks `c` and `d`. -/
noncomputable def blockPairTotalDistanceNat (z t : ℕ) (c d : Fin z) : ℕ :=
  ∑ u : HierarchicalNetVertex z t, ∑ v : HierarchicalNetVertex z t,
    (hierarchicalNet z (t + 1)).dist
      (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v)

/-- Unfolding formula for `Papers.arxiv_2203_12361.blockPairTotalDistanceNat`. -/
theorem blockPairTotalDistanceNat_def (z t : ℕ) (c d : Fin z) :
    blockPairTotalDistanceNat z t c d =
      ∑ u : HierarchicalNetVertex z t, ∑ v : HierarchicalNetVertex z t,
        (hierarchicalNet z (t + 1)).dist
          (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v) :=
  rfl

/-- Symmetry of `Papers.arxiv_2203_12361.blockPairTotalDistanceNat` in the two block indices. -/
theorem blockPairTotalDistanceNat_comm (z t : ℕ) (c d : Fin z) :
    blockPairTotalDistanceNat z t c d = blockPairTotalDistanceNat z t d c := by
  rw [blockPairTotalDistanceNat_def, blockPairTotalDistanceNat_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ dist_comm

/-- On a single block `c`, `Papers.arxiv_2203_12361.blockPairTotalDistanceNat` equals twice the
total distance of $G_t^z$. -/
theorem blockPairTotalDistanceNat_self (z t : ℕ) (c : Fin z) :
    blockPairTotalDistanceNat z t c c = 2 * graphTotalDistanceNat (hierarchicalNet z t) := by
  rw [blockPairTotalDistanceNat_def, two_mul_graphTotalDistanceNat]
  exact Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun v _ ↦ dist_hierarchicalBlockEmbed z t c u v

/-- Exact combinatorial identity for `Papers.arxiv_2203_12361.blockPairTotalDistanceNat` between
block `0` and any nonzero block `c` (`c.1 ≠ 0`):
$\Delta^{0, c}_{t+1} = N_t P_t + N_t^2 + N_t Q_t$. -/
theorem blockPairTotalDistanceNat_zero_ne {z t : ℕ} [NeZero z] {c : Fin z} (hc : c.1 ≠ 0) :
    blockPairTotalDistanceNat z t ⟨0, c.pos⟩ c =
      Fintype.card (HierarchicalNetVertex z t) * sumDistToLargestHub z t +
        Fintype.card (HierarchicalNetVertex z t) ^ 2 +
        Fintype.card (HierarchicalNetVertex z t) * sumDistToLastLayerBottom z t := by
  rw [blockPairTotalDistanceNat_def]
  have hinner : ∀ u : HierarchicalNetVertex z t,
      (∑ v : HierarchicalNetVertex z t,
        (hierarchicalNet z (t + 1)).dist
          (hierarchicalBlockEmbed z t ⟨0, c.pos⟩ u) (hierarchicalBlockEmbed z t c v)) =
        Fintype.card (HierarchicalNetVertex z t) * (distToLargestHub z t u + 1) +
          sumDistToLastLayerBottom z t := fun u ↦ by
    rw [Finset.sum_congr rfl fun v _ ↦ dist_hierarchicalBlockEmbed_zero_ne hc u v,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← sumDistToLastLayerBottom_def]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← sumDistToLargestHub_def,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  ring

/-- Exact combinatorial identity for `Papers.arxiv_2203_12361.blockPairTotalDistanceNat` between
distinct nonzero blocks `c ≠ d` (`c.1 ≠ 0`, `d.1 ≠ 0`):
$\Delta^{c, d}_{t+1} = 2 (N_t^2 + N_t Q_t)$. -/
theorem blockPairTotalDistanceNat_ne_zero {z t : ℕ} {c d : Fin z}
    (hcd : c ≠ d) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0) :
    blockPairTotalDistanceNat z t c d =
      2 * (Fintype.card (HierarchicalNetVertex z t) ^ 2 +
        Fintype.card (HierarchicalNetVertex z t) * sumDistToLastLayerBottom z t) := by
  rw [blockPairTotalDistanceNat_def]
  have hinner : ∀ u : HierarchicalNetVertex z t,
      (∑ v : HierarchicalNetVertex z t,
        (hierarchicalNet z (t + 1)).dist
          (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v)) =
        Fintype.card (HierarchicalNetVertex z t) * (distToLastLayerBottom z t u + 2) +
          sumDistToLastLayerBottom z t := fun u ↦ by
    rw [Finset.sum_congr rfl fun v _ ↦ dist_hierarchicalBlockEmbed_ne_zero hcd hc hd u v,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← sumDistToLastLayerBottom_def]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← sumDistToLastLayerBottom_def,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- Closed-form evaluation of `Papers.arxiv_2203_12361.blockPairTotalDistanceNat` between block
`0` and a nonzero block `c` (`c.1 ≠ 0`) for $t \ge 1$:
$\Delta^{0, c}_{t+1} = 6 z^{2 t - 2} (4 z^2 + (6 t - 5) z - 6 t + 6)$. -/
theorem cast_blockPairTotalDistanceNat_zero_ne {z t : ℕ} (ht : 1 ≤ t) {c : Fin z} (hc : c.1 ≠ 0) :
    (blockPairTotalDistanceNat z t ⟨0, c.pos⟩ c : ℝ) =
      6 * (z : ℝ) ^ (2 * (t : ℤ) - 2) *
        (4 * (z : ℝ) ^ 2 + (6 * (t : ℝ) - 5) * (z : ℝ) - 6 * (t : ℝ) + 6) := by
  have hz1 : 1 < z := by have := c.isLt; omega
  have _ : NeZero z := ⟨Nat.ne_of_gt c.pos⟩
  have hzr : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [blockPairTotalDistanceNat_zero_ne hc, card_hierarchicalNetVertex]
  push_cast
  rw [cast_sumDistToLargestHub hz1 ht, cast_sumDistToLastLayerBottom hz1 ht,
    zpow_sub_two_eq_div hzr t, zpow_two_mul_sub_two_eq_div hzr t, pow_mul]
  field_simp; ring

/-- Closed-form evaluation of `Papers.arxiv_2203_12361.blockPairTotalDistanceNat` between distinct
nonzero blocks `c ≠ d` (`c.1 ≠ 0`, `d.1 ≠ 0`) for $t \ge 1$:
$\Delta^{c, d}_{t+1} = 12 z^{2 t - 2} (2 z^2 + (3 t - 1) z - 3 t + 3)$. -/
theorem cast_blockPairTotalDistanceNat_ne_zero {z t : ℕ} (ht : 1 ≤ t) {c d : Fin z}
    (hcd : c ≠ d) (hc : c.1 ≠ 0) (hd : d.1 ≠ 0) :
    (blockPairTotalDistanceNat z t c d : ℝ) =
      12 * (z : ℝ) ^ (2 * (t : ℤ) - 2) *
        (2 * (z : ℝ) ^ 2 + (3 * (t : ℝ) - 1) * (z : ℝ) - 3 * (t : ℝ) + 3) := by
  have hz1 : 1 < z := by have := c.isLt; omega
  have hzr : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [blockPairTotalDistanceNat_ne_zero hcd hc hd, card_hierarchicalNetVertex]
  push_cast
  rw [cast_sumDistToLastLayerBottom hz1 ht, zpow_sub_two_eq_div hzr t,
    zpow_two_mul_sub_two_eq_div hzr t, pow_mul]
  field_simp; ring

/-- At $t = 0$ and $z = 4$ ($z > 2$), `blockPairTotalDistanceNat 4 0 0 1 = 18`, whereas the
$t \ge 1$ formula $6 z^{2 t - 2} (4 z^2 + (6 t - 5) z - 6 t + 6)$ evaluates to $75 / 4$. -/
theorem blockPairTotalDistanceNat_zero_four_ne_formula :
    (blockPairTotalDistanceNat 4 0 0 1 : ℝ) ≠
      6 * (4 : ℝ) ^ (2 * (0 : ℤ) - 2) *
        (4 * (4 : ℝ) ^ 2 + (6 * ((0 : ℕ) : ℝ) - 5) * (4 : ℝ) - 6 * ((0 : ℕ) : ℝ) + 6) := by
  have h0 : (0 : Fin 4) = ⟨0, (1 : Fin 4).pos⟩ := rfl
  rw [h0, blockPairTotalDistanceNat_zero_ne (by decide : (1 : Fin 4).1 ≠ 0),
    card_hierarchicalNetVertex, sumDistToLargestHub_zero, sumDistToLastLayerBottom_zero]
  norm_num

/-- At $t = 0$ and $z = 4$ ($z > 2$), `blockPairTotalDistanceNat 4 0 1 2 = 24`, whereas the
$t \ge 1$ formula $12 z^{2 t - 2} (2 z^2 + (3 t - 1) z - 3 t + 3)$ evaluates to $93 / 4$. -/
theorem blockPairTotalDistanceNat_ne_zero_four_ne_formula :
    (blockPairTotalDistanceNat 4 0 1 2 : ℝ) ≠
      12 * (4 : ℝ) ^ (2 * (0 : ℤ) - 2) *
        (2 * (4 : ℝ) ^ 2 + (3 * ((0 : ℕ) : ℝ) - 1) * (4 : ℝ) - 3 * ((0 : ℕ) : ℝ) + 3) := by
  rw [blockPairTotalDistanceNat_ne_zero (by decide : (1 : Fin 4) ≠ 2)
    (by decide : (1 : Fin 4).1 ≠ 0) (by decide : (2 : Fin 4).1 ≠ 0),
    card_hierarchicalNetVertex, sumDistToLastLayerBottom_zero]
  norm_num

/-- Unordered natural-number inter-block total distance $\Delta_{t+1}$ in $G_{t+1}^z$, summing
$d_{t+1}(u, v)$ over unordered vertex pairs belonging to distinct top-level blocks. -/
noncomputable def deltaTotalDistanceNat (z t : ℕ) : ℕ :=
  (∑ c : Fin z, ∑ d ∈ (Finset.univ : Finset (Fin z)).erase c, blockPairTotalDistanceNat z t c d) / 2

/-- Unfolding formula for `Papers.arxiv_2203_12361.deltaTotalDistanceNat`. -/
theorem deltaTotalDistanceNat_def (z t : ℕ) :
    deltaTotalDistanceNat z t =
      (∑ c : Fin z, ∑ d ∈ (Finset.univ : Finset (Fin z)).erase c,
        blockPairTotalDistanceNat z t c d) / 2 := rfl

/-- Real-valued unordered inter-block total distance $\Delta_{t+1}$ in $G_{t+1}^z$. -/
noncomputable def deltaTotalDistance (z t : ℕ) : ℝ :=
  (∑ c : Fin z, ∑ d ∈ (Finset.univ : Finset (Fin z)).erase c,
    (blockPairTotalDistanceNat z t c d : ℝ)) / 2

/-- Unfolding formula for `Papers.arxiv_2203_12361.deltaTotalDistance`. -/
theorem deltaTotalDistance_def (z t : ℕ) :
    deltaTotalDistance z t =
      (∑ c : Fin z, ∑ d ∈ (Finset.univ : Finset (Fin z)).erase c,
        (blockPairTotalDistanceNat z t c d : ℝ)) / 2 := rfl

private theorem even_sum_fin_zero_diag :
    ∀ {m : ℕ} (h : Fin m → Fin m → ℕ),
      (∀ i, h i i = 0) → (∀ i j, h i j = h j i) → Even (∑ i : Fin m, ∑ j : Fin m, h i j)
  | 0, _, _, _ => by simp
  | m + 1, h, hdiag, hsym => by
    simp_rw [Fin.sum_univ_succ]
    have hswap : (∑ x : Fin m, h x.succ 0) = ∑ x : Fin m, h 0 x.succ :=
      Finset.sum_congr rfl fun x _ ↦ hsym x.succ 0
    rw [Finset.sum_add_distrib, hdiag 0, zero_add, hswap, ← add_assoc]
    exact Even.add ⟨∑ x : Fin m, h 0 x.succ, rfl⟩
      (even_sum_fin_zero_diag (fun i j ↦ h i.succ j.succ)
        (fun i ↦ hdiag i.succ) (fun i j ↦ hsym i.succ j.succ))

private theorem even_sum_fin_off_diag {n : ℕ} (f : Fin n → Fin n → ℕ)
    (hsymm : ∀ i j, f i j = f j i) :
    Even (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, f i j) := by
  let g : Fin n → Fin n → ℕ := fun i j ↦ if i = j then 0 else f i j
  have hrew : (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, f i j) =
      ∑ i : Fin n, ∑ j : Fin n, g i j :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [g, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
  rw [hrew]
  exact even_sum_fin_zero_diag g (fun i ↦ by simp [g]) fun i j ↦ by
    dsimp only [g]; by_cases hij : i = j <;> simp [hij, Ne.symm, hsymm i j]

/-- Twice `Papers.arxiv_2203_12361.deltaTotalDistanceNat` equals the ordered sum of
`Papers.arxiv_2203_12361.blockPairTotalDistanceNat` over all pairs of distinct blocks. -/
theorem two_mul_deltaTotalDistanceNat (z t : ℕ) :
    2 * deltaTotalDistanceNat z t =
      ∑ c : Fin z, ∑ d ∈ (Finset.univ : Finset (Fin z)).erase c,
        blockPairTotalDistanceNat z t c d := by
  obtain ⟨k, hk⟩ :=
    even_sum_fin_off_diag (blockPairTotalDistanceNat z t) (blockPairTotalDistanceNat_comm z t)
  rw [deltaTotalDistanceNat_def, hk]
  omega

/-- `Papers.arxiv_2203_12361.deltaTotalDistance` coincides with the coercion of
`Papers.arxiv_2203_12361.deltaTotalDistanceNat` to `ℝ`. -/
theorem deltaTotalDistance_eq_natCast (z t : ℕ) :
    deltaTotalDistance z t = (deltaTotalDistanceNat z t : ℝ) := by
  have h2 : (2 : ℝ) * (deltaTotalDistanceNat z t : ℝ) =
      ∑ c : Fin z, ∑ d ∈ (Finset.univ : Finset (Fin z)).erase c,
        (blockPairTotalDistanceNat z t c d : ℝ) := by
    exact_mod_cast two_mul_deltaTotalDistanceNat z t
  rw [deltaTotalDistance_def, ← h2]
  ring

/-- At generation `0`, the total shortest-path distance of the triangle $G_0^z$ in `ℕ` is `3`. -/
@[simp]
theorem graphTotalDistanceNat_hierarchicalNet_zero (z : ℕ) :
    graphTotalDistanceNat (hierarchicalNet z 0) = 3 := by
  rw [graphTotalDistanceNat_def]
  have hsum : (∑ u : HierarchicalNetVertex z 0, ∑ v : HierarchicalNetVertex z 0,
      (hierarchicalNet z 0).dist u v) =
      ∑ i : Fin 3, ∑ j : Fin 3, (completeGraph (Fin 3)).dist i j := by
    rw [← (hierarchicalNetZeroIso z).symm.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (hierarchicalNetZeroIso z).symm.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa only [RelIso.coe_fn_toEquiv] using (hierarchicalNetZeroIso z).symm.dist_eq i j
  rw [hsum]
  simp only [dist_top]
  decide

/-- At generation `0`, the real-valued total shortest-path distance of $G_0^z$ is `3`. -/
@[simp]
theorem graphTotalDistance_hierarchicalNet_zero (z : ℕ) :
    graphTotalDistance (hierarchicalNet z 0) = 3 := by
  rw [graphTotalDistance_eq_natCast, graphTotalDistanceNat_hierarchicalNet_zero]
  norm_num

/-- Recursive decomposition of `Papers.arxiv_2203_12361.graphTotalDistanceNat` on $G_{t+1}^z$ into
`z` intra-block copies and the inter-block sum:
$D_{t+1} = z D_t + \Delta_{t+1}$. -/
theorem graphTotalDistanceNat_hierarchicalNet_succ (z t : ℕ) :
    graphTotalDistanceNat (hierarchicalNet z (t + 1)) =
      z * graphTotalDistanceNat (hierarchicalNet z t) + deltaTotalDistanceNat z t := by
  suffices h2 : 2 * graphTotalDistanceNat (hierarchicalNet z (t + 1)) =
      2 * (z * graphTotalDistanceNat (hierarchicalNet z t) + deltaTotalDistanceNat z t) by omega
  rw [two_mul_graphTotalDistanceNat, Nat.mul_add, ← mul_assoc, mul_comm 2 z, mul_assoc,
    two_mul_deltaTotalDistanceNat, sum_succ_hierarchicalNetVertex]
  have hinner : ∀ c : Fin z,
      (∑ u : HierarchicalNetVertex z t, ∑ w : HierarchicalNetVertex z (t + 1),
        (hierarchicalNet z (t + 1)).dist (hierarchicalBlockEmbed z t c u) w) =
        2 * graphTotalDistanceNat (hierarchicalNet z t) +
          ∑ d ∈ (Finset.univ : Finset (Fin z)).erase c, blockPairTotalDistanceNat z t c d := by
    intro c
    have hswap : (∑ u : HierarchicalNetVertex z t, ∑ w : HierarchicalNetVertex z (t + 1),
        (hierarchicalNet z (t + 1)).dist (hierarchicalBlockEmbed z t c u) w) =
        ∑ d : Fin z, blockPairTotalDistanceNat z t c d := by
      rw [Finset.sum_congr rfl fun u _ ↦ sum_succ_hierarchicalNetVertex _, Finset.sum_comm]
      rfl
    rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), blockPairTotalDistanceNat_self]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Real-valued recursive decomposition of `Papers.arxiv_2203_12361.graphTotalDistance` on
$G_{t+1}^z$:
$D_{t+1} = z D_t + \Delta_{t+1}$. -/
theorem graphTotalDistance_hierarchicalNet_succ (z t : ℕ) :
    graphTotalDistance (hierarchicalNet z (t + 1)) =
      (z : ℝ) * graphTotalDistance (hierarchicalNet z t) + deltaTotalDistance z t := by
  rw [graphTotalDistance_eq_natCast, graphTotalDistance_eq_natCast, deltaTotalDistance_eq_natCast]
  exact_mod_cast graphTotalDistanceNat_hierarchicalNet_succ z t

private theorem two_mul_choose_two : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := two_mul_choose_two (n + 1)
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih,
      show n + 1 - 1 = n from rfl, show n + 2 - 1 = n + 1 from rfl]
    ring

/-- Symmetry reduction of `Papers.arxiv_2203_12361.deltaTotalDistanceNat` for $z > 2$ into the
$(z - 1)$
hub-to-replica block pairs and the $\binom{z - 1}{2}$ replica-to-replica block pairs:
$\Delta_{t+1} = (z - 1) \Delta^{0, 1}_{t+1} + \binom{z - 1}{2} \Delta^{1, 2}_{t+1}$. -/
theorem deltaTotalDistanceNat_eq_add_choose {z : ℕ} (hz : 2 < z) (t : ℕ) :
    deltaTotalDistanceNat z t =
      (z - 1) * blockPairTotalDistanceNat z t ⟨0, by omega⟩ ⟨1, by omega⟩ +
        (z - 1).choose 2 * blockPairTotalDistanceNat z t ⟨1, by omega⟩ ⟨2, hz⟩ := by
  have _ : NeZero z := ⟨by omega⟩
  have hz1_ne : (⟨1, by omega⟩ : Fin z).1 ≠ 0 := Nat.one_ne_zero
  have hz2_ne : (⟨2, hz⟩ : Fin z).1 ≠ 0 := Nat.succ_ne_zero 1
  have hz12 : (⟨1, by omega⟩ : Fin z) ≠ ⟨2, hz⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; norm_num at hv
  suffices h2 : 2 * deltaTotalDistanceNat z t =
      2 * ((z - 1) * blockPairTotalDistanceNat z t ⟨0, by omega⟩ ⟨1, by omega⟩ +
        (z - 1).choose 2 * blockPairTotalDistanceNat z t ⟨1, by omega⟩ ⟨2, hz⟩) by omega
  let z0 : Fin z := ⟨0, by omega⟩
  let z1 : Fin z := ⟨1, by omega⟩
  let z2 : Fin z := ⟨2, hz⟩
  change 2 * deltaTotalDistanceNat z t =
    2 * ((z - 1) * blockPairTotalDistanceNat z t z0 z1 +
      (z - 1).choose 2 * blockPairTotalDistanceNat z t z1 z2)
  rw [two_mul_deltaTotalDistanceNat, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  have hrow0 : (∑ d ∈ (Finset.univ : Finset (Fin z)).erase z0,
      blockPairTotalDistanceNat z t z0 d) = (z - 1) * blockPairTotalDistanceNat z t z0 z1 := by
    have hcongr : ∀ d ∈ (Finset.univ : Finset (Fin z)).erase z0,
        blockPairTotalDistanceNat z t z0 d = blockPairTotalDistanceNat z t z0 z1 := fun d hd ↦ by
      have hd0 : d.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hd (Fin.ext h)
      rw [blockPairTotalDistanceNat_zero_ne hd0, blockPairTotalDistanceNat_zero_ne hz1_ne]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hrow_other : ∀ c ∈ (Finset.univ : Finset (Fin z)).erase z0,
      (∑ d ∈ (Finset.univ : Finset (Fin z)).erase c, blockPairTotalDistanceNat z t c d) =
        blockPairTotalDistanceNat z t z0 z1 + (z - 2) * blockPairTotalDistanceNat z t z1 z2 := by
    intro c hc
    have hcz0 : c ≠ z0 := Finset.ne_of_mem_erase hc
    have hc0 : c.1 ≠ 0 := fun h ↦ hcz0 (Fin.ext h)
    have hz0_mem : z0 ∈ (Finset.univ : Finset (Fin z)).erase c :=
      Finset.mem_erase.mpr ⟨hcz0.symm, Finset.mem_univ z0⟩
    rw [← Finset.add_sum_erase _ _ hz0_mem]
    have hc_z0 : blockPairTotalDistanceNat z t c z0 = blockPairTotalDistanceNat z t z0 z1 := by
      rw [blockPairTotalDistanceNat_comm, blockPairTotalDistanceNat_zero_ne hc0,
        blockPairTotalDistanceNat_zero_ne hz1_ne]
    have hrest : ∀ d ∈ ((Finset.univ : Finset (Fin z)).erase c).erase z0,
        blockPairTotalDistanceNat z t c d = blockPairTotalDistanceNat z t z1 z2 := fun d hd ↦ by
      have hdz0 : d ≠ z0 := Finset.ne_of_mem_erase hd
      have hd0 : d.1 ≠ 0 := fun h ↦ hdz0 (Fin.ext h)
      have hdc : d ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
      rw [blockPairTotalDistanceNat_ne_zero hdc.symm hc0 hd0,
        blockPairTotalDistanceNat_ne_zero hz12 hz1_ne hz2_ne]
    rw [hc_z0, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hz0_mem,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub, smul_eq_mul]
  rw [hrow0, Finset.sum_congr rfl hrow_other, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have hch : 2 * (z - 1).choose 2 = (z - 1) * (z - 2) := by
    rw [two_mul_choose_two, Nat.sub_sub]
  calc
    (z - 1) * blockPairTotalDistanceNat z t z0 z1 +
        ((z - 1) * blockPairTotalDistanceNat z t z0 z1 +
          (z - 1) * ((z - 2) * blockPairTotalDistanceNat z t z1 z2)) =
      2 * ((z - 1) * blockPairTotalDistanceNat z t z0 z1) +
        ((z - 1) * (z - 2)) * blockPairTotalDistanceNat z t z1 z2 := by ring
    _ = 2 * ((z - 1) * blockPairTotalDistanceNat z t z0 z1 +
          (z - 1).choose 2 * blockPairTotalDistanceNat z t z1 z2) := by rw [← hch]; ring

/-- Closed-form inter-block total shortest-path distance $\Delta_{t+1}$ for $z > 2$ and all
$t \in \mathbb{N}$:
$\Delta_{t+1} = 6 (z - 1) z^{2 t - 1} (2 z^2 + (3 t - 1) z - 3 t)$. -/
theorem deltaTotalDistance_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    deltaTotalDistance z t =
      6 * ((z : ℝ) - 1) * (z : ℝ) ^ (2 * (t : ℤ) - 1) *
        (2 * (z : ℝ) ^ 2 + (3 * (t : ℝ) - 1) * (z : ℝ) - 3 * (t : ℝ)) := by
  have _ : NeZero z := ⟨by omega⟩
  have hzr : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_ge1 : 1 ≤ z := by omega
  have hz_ge2 : 2 ≤ z := by omega
  have hz1_ne : (⟨1, by omega⟩ : Fin z).1 ≠ 0 := Nat.one_ne_zero
  have hz2_ne : (⟨2, hz⟩ : Fin z).1 ≠ 0 := Nat.succ_ne_zero 1
  have hz12 : (⟨1, by omega⟩ : Fin z) ≠ ⟨2, hz⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; norm_num at hv
  have hchoose_cast : ((z - 1).choose 2 : ℝ) * 2 = ((z : ℝ) - 1) * ((z : ℝ) - 2) := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) (two_mul_choose_two (z - 1))
    rw [Nat.sub_sub] at hc; push_cast [hz_ge1, hz_ge2] at hc; linarith
  have hcomb := cast_portal_linear_comb (by omega : 1 < z) t
  rw [zpow_sub_one_eq_div hzr t] at hcomb
  rw [deltaTotalDistance_eq_natCast, deltaTotalDistanceNat_eq_add_choose hz t,
    blockPairTotalDistanceNat_zero_ne hz1_ne,
    blockPairTotalDistanceNat_ne_zero hz12 hz1_ne hz2_ne, card_hierarchicalNetVertex]
  push_cast [hz_ge1]
  have hlin : ((z : ℝ) - 1) * (3 * (z : ℝ) ^ t * (sumDistToLargestHub z t : ℝ) +
        (3 * (z : ℝ) ^ t) ^ 2 + 3 * (z : ℝ) ^ t * (sumDistToLastLayerBottom z t : ℝ)) +
      ((z - 1).choose 2 : ℝ) * (2 * ((3 * (z : ℝ) ^ t) ^ 2 +
        3 * (z : ℝ) ^ t * (sumDistToLastLayerBottom z t : ℝ))) =
      3 * ((z : ℝ) - 1) * (z : ℝ) ^ t *
        (((sumDistToLargestHub z t : ℝ) + ((z : ℝ) - 1) * (sumDistToLastLayerBottom z t : ℝ)) +
          3 * ((z : ℝ) - 1) * (z : ℝ) ^ t) := by
    linear_combination 3 * (z : ℝ) ^ t * ((3 * (z : ℝ) ^ t + (sumDistToLastLayerBottom z t : ℝ)) *
      hchoose_cast)
  rw [hlin, hcomb, zpow_two_mul_sub_one_eq_div hzr t, pow_mul]
  field_simp
  ring

/-- Exact natural-number identity for $z \Delta_{t+1}$: for $z > 2$ and all $t \in \mathbb{N}$,
$z \Delta_{t+1} = 6 (z - 1) z^{2 t} (2 z^2 + 3 t z - z - 3 t)$. -/
theorem mul_deltaTotalDistanceNat_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    z * deltaTotalDistanceNat z t =
      6 * (z - 1) * z ^ (2 * t) * (2 * z ^ 2 + 3 * t * z - z - 3 * t) := by
  have hzr : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_ge1 : 1 ≤ z := by omega
  have hpoly_ge : z + 3 * t ≤ 2 * z ^ 2 + 3 * t * z := by nlinarith
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, ← deltaTotalDistance_eq_natCast, deltaTotalDistance_hierarchicalNet hz t,
    zpow_two_mul_sub_one_eq_div hzr t, Nat.sub_sub, Nat.cast_mul, Nat.cast_sub hpoly_ge]
  push_cast [hz_ge1]
  field_simp
  ring

/-! ### Total Shortest-Path Distance $D_t$ and Average Path Length $\overline{D_t}$ -/

/-- Iterative unrolling of `Papers.arxiv_2203_12361.graphTotalDistance` across generations:
$D_t = z^t D_0 + \sum_{i = 1}^t z^{t - i} \Delta_i$. -/
theorem graphTotalDistance_hierarchicalNet_eq_sum (z t : ℕ) :
    graphTotalDistance (hierarchicalNet z t) =
      (z : ℝ) ^ t * graphTotalDistance (hierarchicalNet z 0) +
        ∑ i ∈ Finset.Icc 1 t, (z : ℝ) ^ (t - i) * deltaTotalDistance z (i - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [graphTotalDistance_hierarchicalNet_succ, ih]
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
    have hsum_mul : (z : ℝ) *
        (∑ i ∈ Finset.Icc 1 t, (z : ℝ) ^ (t - i) * deltaTotalDistance z (i - 1)) =
        ∑ i ∈ Finset.Icc 1 t, (z : ℝ) ^ (t + 1 - i) * deltaTotalDistance z (i - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ t := (Finset.mem_Icc.mp hi).2
      rw [show t + 1 - i = (t - i) + 1 by omega, pow_succ]
      ring
    rw [mul_add, ← hsum_mul, pow_succ]
    ring

/-- Closed-form evaluation of the weighted inter-block distance sum
$\sum_{i = 1}^t z^{t - i} \Delta_i$ for $z > 2$ and all $t \in \mathbb{N}$:
$\sum_{i = 1}^t z^{t - i} \Delta_i = 6 z^{t - 2} (2 z^{t + 2} + (3 t - 4) z^{t + 1}
- 3 t z^t - 2 z^2 + 4 z)$. -/
theorem sum_zpow_mul_deltaTotalDistance_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    (∑ i ∈ Finset.Icc 1 t, (z : ℝ) ^ (t - i) * deltaTotalDistance z (i - 1)) =
      6 * (z : ℝ) ^ ((t : ℤ) - 2) *
        (2 * (z : ℝ) ^ (t + 2) + (3 * (t : ℝ) - 4) * (z : ℝ) ^ (t + 1) -
          3 * (t : ℝ) * (z : ℝ) ^ t - 2 * (z : ℝ) ^ 2 + 4 * (z : ℝ)) := by
  have hzr : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction t with
  | zero =>
    have hempty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := rfl
    rw [hempty, Finset.sum_empty]
    push_cast
    ring
  | succ t ih =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
    have hsum_mul : (∑ i ∈ Finset.Icc 1 t, (z : ℝ) ^ (t + 1 - i) * deltaTotalDistance z (i - 1)) =
        (z : ℝ) * (∑ i ∈ Finset.Icc 1 t, (z : ℝ) ^ (t - i) * deltaTotalDistance z (i - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ t := (Finset.mem_Icc.mp hi).2
      rw [show t + 1 - i = (t - i) + 1 by omega, pow_succ]
      ring
    rw [hsum_mul, ih, deltaTotalDistance_hierarchicalNet hz t, zpow_sub_two_eq_div hzr t,
      zpow_sub_two_eq_div hzr (t + 1), zpow_two_mul_sub_one_eq_div hzr t, pow_mul]
    simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Closed-form total shortest-path distance $D_t$ of $G_t^z$: for all $z > 2$ and
$t \in \mathbb{N}$,
$D_t = 3 z^{t - 2} (4 z^{t + 2} + (6 t - 8) z^{t + 1} - 6 t z^t - 3 z^2 + 8 z)$. -/
theorem graphTotalDistance_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    graphTotalDistance (hierarchicalNet z t) =
      3 * (z : ℝ) ^ ((t : ℤ) - 2) *
        (4 * (z : ℝ) ^ (t + 2) + (6 * (t : ℝ) - 8) * (z : ℝ) ^ (t + 1) -
          6 * (t : ℝ) * (z : ℝ) ^ t - 3 * (z : ℝ) ^ 2 + 8 * (z : ℝ)) := by
  have hzr : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [graphTotalDistance_hierarchicalNet_eq_sum z t, graphTotalDistance_hierarchicalNet_zero,
    sum_zpow_mul_deltaTotalDistance_hierarchicalNet hz t, zpow_sub_two_eq_div hzr t]
  field_simp
  ring

/-- Closed-form average path length $\overline{D_t}$ of $G_t^z$: for all $z > 2$ and
$t \in \mathbb{N}$,
$\overline{D_t} = 2 (4 z^{t + 2} + (6 t - 8) z^{t + 1} - 6 t z^t - 3 z^2 + 8 z)
/ (z^2 (3 z^t - 1))$. -/
theorem graphAveragePathLength_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    graphAveragePathLength (hierarchicalNet z t) =
      2 * (4 * (z : ℝ) ^ (t + 2) + (6 * (t : ℝ) - 8) * (z : ℝ) ^ (t + 1) -
        6 * (t : ℝ) * (z : ℝ) ^ t - 3 * (z : ℝ) ^ 2 + 8 * (z : ℝ)) /
        ((z : ℝ) ^ 2 * (3 * (z : ℝ) ^ t - 1)) := by
  have hzr_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzr : (z : ℝ) ≠ 0 := ne_of_gt hzr_pos
  have hpow_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ z))
  have hden : 3 * (z : ℝ) ^ t - 1 ≠ 0 := by linarith
  rw [graphAveragePathLength_def, graphTotalDistance_hierarchicalNet hz t,
    card_hierarchicalNetVertex, zpow_sub_two_eq_div hzr t]
  push_cast
  field_simp

/-! ### Asymptotic Scaling and Specialization to $z = 3$ -/

/-- Asymptotic linear growth rate of the average path length of $G_t^z$ with respect to the
iteration index $t$: for every $z > 2$,
$\lim_{t \to \infty} \overline{D_t} / t = \frac{4 (z - 1)}{z^2}$. -/
theorem tendsto_graphAveragePathLength_div_atTop {z : ℕ} (hz : 2 < z) :
    Filter.Tendsto
      (fun t : ℕ ↦ graphAveragePathLength (hierarchicalNet z t) / (t : ℝ))
      Filter.atTop
      (nhds (4 * ((z : ℝ) - 1) / (z : ℝ) ^ 2)) := by
  have hzr_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
  have hzr_pos : (0 : ℝ) < (z : ℝ) := zero_lt_one.trans hzr_gt1
  have hzr_ne : (z : ℝ) ≠ 0 := ne_of_gt hzr_pos
  have ht_inv : Filter.Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz_inv_pow : Filter.Tendsto (fun t : ℕ ↦ ((z : ℝ)⁻¹) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hzr_pos.le)
      (inv_lt_one_of_one_lt₀ hzr_gt1)
  let num : ℕ → ℝ := fun t ↦
    2 * (4 * (z : ℝ) ^ 2 * ((1 : ℝ) / (t : ℝ)) +
      (6 - 8 * ((1 : ℝ) / (t : ℝ))) * (z : ℝ) - 6 +
      (-3 * (z : ℝ) ^ 2 + 8 * (z : ℝ)) * ((1 : ℝ) / (t : ℝ)) * ((z : ℝ)⁻¹) ^ t)
  let den : ℕ → ℝ := fun t ↦ (z : ℝ) ^ 2 * (3 - ((z : ℝ)⁻¹) ^ t)
  have hnum : Filter.Tendsto num Filter.atTop (nhds (12 * ((z : ℝ) - 1))) := by
    have hlim : 2 * (4 * (z : ℝ) ^ 2 * 0 + (6 - 8 * 0) * (z : ℝ) - 6 +
        (-3 * (z : ℝ) ^ 2 + 8 * (z : ℝ)) * 0 * 0) = 12 * ((z : ℝ) - 1) := by ring
    rw [← hlim]
    exact tendsto_const_nhds.mul
      ((((tendsto_const_nhds.mul ht_inv).add
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv)).mul tendsto_const_nhds)).sub
          tendsto_const_nhds).add ((tendsto_const_nhds.mul ht_inv).mul hz_inv_pow))
  have hden : Filter.Tendsto den Filter.atTop (nhds (3 * (z : ℝ) ^ 2)) := by
    rw [show (3 : ℝ) * (z : ℝ) ^ 2 = (z : ℝ) ^ 2 * (3 - 0) by ring]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hz_inv_pow)
  have hquot : Filter.Tendsto (fun t ↦ num t / den t) Filter.atTop
      (nhds (4 * ((z : ℝ) - 1) / (z : ℝ) ^ 2)) := by
    rw [show 4 * ((z : ℝ) - 1) / (z : ℝ) ^ 2 =
        12 * ((z : ℝ) - 1) / (3 * (z : ℝ) ^ 2) by field_simp; ring]
    exact hnum.div hden (by positivity)
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (z : ℝ) ^ t ≠ 0 := ne_of_gt (pow_pos hzr_pos t)
  have hpow_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ t := one_le_pow₀ hzr_gt1.le
  have h3pow : 3 * (z : ℝ) ^ t - 1 ≠ 0 := by linarith
  rw [graphAveragePathLength_hierarchicalNet hz t]
  dsimp only [num, den]
  rw [inv_pow]
  have h3inv : 3 - ((z : ℝ) ^ t)⁻¹ ≠ 0 := fun h0 ↦ by
    have hmul := congrArg (· * (z : ℝ) ^ t) h0
    simp only [sub_mul, inv_mul_cancel₀ hpow_ne, zero_mul] at hmul; linarith
  field_simp
  ring

/-- Logarithmic scaling of the average path length of $G_t^z$ with respect to the vertex count
$N_t = |V(G_t^z)|$: for every $z > 2$,
$\lim_{t \to \infty} \overline{D_t} / \ln N_t = \frac{4 (z - 1)}{z^2 \ln z}$. -/
theorem tendsto_graphAveragePathLength_div_log_card_atTop {z : ℕ} (hz : 2 < z) :
    Filter.Tendsto
      (fun t : ℕ ↦
        graphAveragePathLength (hierarchicalNet z t) /
          Real.log (Fintype.card (HierarchicalNetVertex z t)))
      Filter.atTop
      (nhds (4 * ((z : ℝ) - 1) / ((z : ℝ) ^ 2 * Real.log (z : ℝ)))) := by
  have hzr_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
  have hzr_pos : (0 : ℝ) < (z : ℝ) := zero_lt_one.trans hzr_gt1
  have hlogz_ne : Real.log (z : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hzr_gt1)
  have hlog_div : Filter.Tendsto
      (fun t : ℕ ↦ Real.log (Fintype.card (HierarchicalNetVertex z t)) / (t : ℝ))
      Filter.atTop (nhds (Real.log (z : ℝ))) := by
    have h0 : Filter.Tendsto (fun t : ℕ ↦ Real.log 3 / (t : ℝ) + Real.log (z : ℝ))
        Filter.atTop (nhds (0 + Real.log (z : ℝ))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [card_hierarchicalNetVertex, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.log_mul (by norm_num) (ne_of_gt (pow_pos hzr_pos t)), Real.log_pow]
    field_simp
  have hdiv := (tendsto_graphAveragePathLength_div_atTop hz).div hlog_div hlogz_ne
  rw [div_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega)) _ _

/-- Exact average path length of $G_t^3$ for all $t \in \mathbb{N}$:
$\overline{D_t} = \frac{8 \cdot 3^t (t + 1) - 2}{3^{t + 2} - 3}$. -/
theorem graphAveragePathLength_hierarchicalNet_three (t : ℕ) :
    graphAveragePathLength (hierarchicalNet 3 t) =
      (8 * (3 : ℝ) ^ t * ((t : ℝ) + 1) - 2) / ((3 : ℝ) ^ (t + 2) - 3) := by
  rw [graphAveragePathLength_hierarchicalNet (by decide : 2 < 3) t]
  have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  have hden1 : (3 : ℝ) ^ 2 * (3 * (3 : ℝ) ^ t - 1) ≠ 0 := by linarith
  have hden2 : (3 : ℝ) ^ (t + 2) - 3 ≠ 0 := by rw [pow_add]; norm_num; linarith
  push_cast
  rw [div_eq_div_iff hden1 hden2]
  simp only [pow_add, pow_one]
  ring

/-- Exact expression for the average path length of $G_t^3$ in terms of the vertex count
$N_t = |V(G_t^3)| = 3^{t + 1}$:
$\overline{D_t} = \frac{8 N_t (\ln N_t / \ln 3) - 6}{9 N_t - 9}$. -/
theorem graphAveragePathLength_hierarchicalNet_three_eq_log_card (t : ℕ) :
    graphAveragePathLength (hierarchicalNet 3 t) =
      (8 * (Fintype.card (HierarchicalNetVertex 3 t) : ℝ) *
          (Real.log (Fintype.card (HierarchicalNetVertex 3 t)) / Real.log 3) - 6) /
        (9 * (Fintype.card (HierarchicalNetVertex 3 t) : ℝ) - 9) := by
  rw [graphAveragePathLength_hierarchicalNet_three t, card_hierarchicalNetVertex]
  have hcard : ((3 * 3 ^ t : ℕ) : ℝ) = (3 : ℝ) ^ (t + 1) := by push_cast; ring
  have hlog3_ne : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [hcard, Real.log_pow, mul_div_cancel_right₀ _ hlog3_ne]
  have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  have hden1 : (3 : ℝ) ^ (t + 2) - 3 ≠ 0 := by rw [pow_add]; norm_num; linarith
  have hden2 : 9 * (3 : ℝ) ^ (t + 1) - 9 ≠ 0 := by rw [pow_succ]; linarith
  push_cast
  rw [div_eq_div_iff hden1 hden2]
  simp only [pow_add, pow_one]
  ring

/-- Exact remainder between the average path length of $G_t^3$ and its leading logarithmic term
$\frac{8 \ln N_t}{9 \ln 3}$:
$\overline{D_t} - \frac{8 \ln N_t}{9 \ln 3} = \frac{8 t + 2}{9 (3^{t + 1} - 1)}$. -/
theorem graphAveragePathLength_hierarchicalNet_three_sub_log (t : ℕ) :
    graphAveragePathLength (hierarchicalNet 3 t) -
        8 * Real.log (Fintype.card (HierarchicalNetVertex 3 t)) / (9 * Real.log 3) =
      (8 * (t : ℝ) + 2) / (9 * ((3 : ℝ) ^ (t + 1) - 1)) := by
  rw [graphAveragePathLength_hierarchicalNet_three t, card_hierarchicalNetVertex]
  have hcard : ((3 * 3 ^ t : ℕ) : ℝ) = (3 : ℝ) ^ (t + 1) := by push_cast; ring
  have hlog3_ne : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [hcard, Real.log_pow]
  have hlog_simp :
      8 * (((t + 1 : ℕ) : ℝ) * Real.log 3) / (9 * Real.log 3) = 8 * ((t : ℝ) + 1) / 9 := by
    push_cast; field_simp
  rw [hlog_simp]
  have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  have hden1 : (3 : ℝ) ^ (t + 2) - 3 ≠ 0 := by rw [pow_add]; norm_num; linarith
  have hden2 : 9 * ((3 : ℝ) ^ (t + 1) - 1) ≠ 0 := by rw [pow_succ]; linarith
  rw [div_sub_div _ _ hden1 (by norm_num), div_eq_div_iff (mul_ne_zero hden1 (by norm_num)) hden2]
  simp only [pow_add, pow_one]
  ring

private theorem nine_mul_three_pow_succ_sub_one_pos (t : ℕ) :
    (0 : ℝ) < 9 * ((3 : ℝ) ^ (t + 1) - 1) := by
  have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

private theorem eighteen_mul_three_pow_le_den (t : ℕ) :
    18 * (3 : ℝ) ^ t ≤ 9 * ((3 : ℝ) ^ (t + 1) - 1) := by
  have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

private theorem norm_three_sub_log_rhs (t : ℕ) :
    ‖(8 * (t : ℝ) + 2) / (9 * ((3 : ℝ) ^ (t + 1) - 1))‖ =
      (8 * (t : ℝ) + 2) / (9 * ((3 : ℝ) ^ (t + 1) - 1)) :=
  Real.norm_of_nonneg (div_nonneg (by positivity) (nine_mul_three_pow_succ_sub_one_pos t).le)

/-- The remainder $\overline{D_t} - \frac{8 \ln N_t}{9 \ln 3}$ for $G_t^3$ is not $O(3^{-t})$ as
$t \to \infty$, because its numerator grows linearly in $t$. -/
theorem not_isBigO_graphAveragePathLength_three_sub_log_zpow_neg :
    ¬((fun t : ℕ ↦
        graphAveragePathLength (hierarchicalNet 3 t) -
          8 * Real.log (Fintype.card (HierarchicalNetVertex 3 t)) / (9 * Real.log 3))
      =O[Filter.atTop] fun t : ℕ ↦ (3 : ℝ) ^ (-(t : ℤ))) := by
  intro hO
  obtain ⟨c, hc_pos, hbound⟩ := Asymptotics.isBigO_iff'.mp hO
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  let t : ℕ := max N (Nat.ceil (27 * c) + 1)
  have ht_gt : 27 * c < (t : ℝ) := by
    have h1 : 27 * c ≤ (Nat.ceil (27 * c) : ℝ) := Nat.le_ceil (27 * c)
    have h2 : ((Nat.ceil (27 * c) : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast le_max_right N _
    linarith
  have hspec := hN t (le_max_left _ _)
  have hden_pos := nine_mul_three_pow_succ_sub_one_pos t
  rw [graphAveragePathLength_hierarchicalNet_three_sub_log t, norm_three_sub_log_rhs t,
    zpow_neg, zpow_natCast, Real.norm_of_nonneg (by positivity), div_le_iff₀ hden_pos] at hspec
  have hrhs : c * ((3 : ℝ) ^ t)⁻¹ * (9 * ((3 : ℝ) ^ (t + 1) - 1)) ≤ 27 * c := by
    have hsub : (3 : ℝ) ^ (t + 1) - 1 ≤ 3 * (3 : ℝ) ^ t := by rw [pow_succ]; linarith
    calc
      c * ((3 : ℝ) ^ t)⁻¹ * (9 * ((3 : ℝ) ^ (t + 1) - 1)) =
          9 * c * (((3 : ℝ) ^ t)⁻¹ * ((3 : ℝ) ^ (t + 1) - 1)) := by ring
      _ ≤ 9 * c * (((3 : ℝ) ^ t)⁻¹ * (3 * (3 : ℝ) ^ t)) := by gcongr
      _ = 27 * c := by field_simp; ring
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  linarith

/-- Sharp big-$O$ bound on the $z = 3$ remainder:
$\overline{D_t} - \frac{8 \ln N_t}{9 \ln 3} = O(t \cdot 3^{-t})$ as $t \to \infty$. -/
theorem isBigO_graphAveragePathLength_three_sub_log :
    (fun t : ℕ ↦
      graphAveragePathLength (hierarchicalNet 3 t) -
        8 * Real.log (Fintype.card (HierarchicalNetVertex 3 t)) / (9 * Real.log 3))
      =O[Filter.atTop] fun t : ℕ ↦ (t : ℝ) * (3 : ℝ) ^ (-(t : ℤ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden_pos := nine_mul_three_pow_succ_sub_one_pos t
  have h18 := eighteen_mul_three_pow_le_den t
  rw [graphAveragePathLength_hierarchicalNet_three_sub_log t, norm_three_sub_log_rhs t, one_mul,
    zpow_neg, zpow_natCast, Real.norm_of_nonneg (by positivity), div_le_iff₀ hden_pos]
  calc
    8 * (t : ℝ) + 2 ≤ 18 * (t : ℝ) := by linarith
    _ = (t : ℝ) * ((3 : ℝ) ^ t)⁻¹ * (18 * (3 : ℝ) ^ t) := by field_simp
    _ ≤ (t : ℝ) * ((3 : ℝ) ^ t)⁻¹ * (9 * ((3 : ℝ) ^ (t + 1) - 1)) := by gcongr

/-- Exact $\Theta(t \cdot 3^{-t})$ order of the $z = 3$ remainder
$\overline{D_t} - \frac{8 \ln N_t}{9 \ln 3}$ as $t \to \infty$. -/
theorem isTheta_graphAveragePathLength_three_sub_log :
    (fun t : ℕ ↦
      graphAveragePathLength (hierarchicalNet 3 t) -
        8 * Real.log (Fintype.card (HierarchicalNetVertex 3 t)) / (9 * Real.log 3))
      =Θ[Filter.atTop] fun t : ℕ ↦ (t : ℝ) * (3 : ℝ) ^ (-(t : ℤ)) := by
  refine ⟨isBigO_graphAveragePathLength_three_sub_log, Asymptotics.IsBigO.of_bound 4 ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden_pos := nine_mul_three_pow_succ_sub_one_pos t
  rw [graphAveragePathLength_hierarchicalNet_three_sub_log t, norm_three_sub_log_rhs t, zpow_neg,
    zpow_natCast, Real.norm_of_nonneg (by positivity), mul_div_assoc', le_div_iff₀ hden_pos]
  have h27 : 9 * ((3 : ℝ) ^ (t + 1) - 1) ≤ 27 * (3 : ℝ) ^ t := by rw [pow_succ]; linarith
  calc
    (t : ℝ) * ((3 : ℝ) ^ t)⁻¹ * (9 * ((3 : ℝ) ^ (t + 1) - 1)) ≤
        (t : ℝ) * ((3 : ℝ) ^ t)⁻¹ * (27 * (3 : ℝ) ^ t) := by gcongr
    _ = 27 * (t : ℝ) := by field_simp
    _ ≤ 4 * (8 * (t : ℝ) + 2) := by linarith

/-- The additive error $\overline{D_t} - \frac{8 \ln N_t}{9 \ln 3}$ for $G_t^3$ converges to `0` as
$t \to \infty$. -/
theorem tendsto_graphAveragePathLength_three_sub_log_nhds_zero :
    Filter.Tendsto
      (fun t : ℕ ↦
        graphAveragePathLength (hierarchicalNet 3 t) -
          8 * Real.log (Fintype.card (HierarchicalNetVertex 3 t)) / (9 * Real.log 3))
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun t : ℕ ↦ ((2 : ℝ) / 3) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with t _
    rw [graphAveragePathLength_hierarchicalNet_three_sub_log t]
    exact div_nonneg (by positivity) (nine_mul_three_pow_succ_sub_one_pos t).le
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    rw [graphAveragePathLength_hierarchicalNet_three_sub_log t, div_pow,
      div_le_div_iff₀ (nine_mul_three_pow_succ_sub_one_pos t) (by positivity)]
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht_lt_two : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    have h18 := eighteen_mul_three_pow_le_den t
    calc
      (8 * (t : ℝ) + 2) * (3 : ℝ) ^ t ≤ (18 * (t : ℝ)) * (3 : ℝ) ^ t := by gcongr; linarith
      _ ≤ (18 * (2 : ℝ) ^ t) * (3 : ℝ) ^ t := by gcongr
      _ = (2 : ℝ) ^ t * (18 * (3 : ℝ) ^ t) := by ring
      _ ≤ (2 : ℝ) ^ t * (9 * ((3 : ℝ) ^ (t + 1) - 1)) := by gcongr

/-- Logarithmic asymptotic ratio for $G_t^3$:
$\lim_{t \to \infty} \overline{D_t} / \ln N_t = \frac{8}{9 \ln 3}$. -/
theorem tendsto_graphAveragePathLength_three_div_log_atTop :
    Filter.Tendsto
      (fun t : ℕ ↦
        graphAveragePathLength (hierarchicalNet 3 t) /
          Real.log (Fintype.card (HierarchicalNetVertex 3 t)))
      Filter.atTop
      (nhds (8 / (9 * Real.log 3))) := by
  have h := tendsto_graphAveragePathLength_div_log_card_atTop (by decide : 2 < 3)
  have heq : 4 * (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) ^ 2 * Real.log ((3 : ℕ) : ℝ)) =
      8 / (9 * Real.log 3) := by norm_num
  rwa [heq] at h

end Papers.arxiv_2203_12361
