module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01436.AdversaryLowerBound
public import Papers.arxiv_2201_01436.TameSimulation

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subsection 3.1: Inapproximability Lower Bounds Against Deterministic $o(n)$-Query Algorithms

Formalization under standard Lean axioms of Subsection 3.1 (the Eq. (7) clustered metric
extension, rational distance-palette computability, Theorem 22
, and Corollary 23 refuting deterministic
$o(n)$-query $O(\log n)$-approximation algorithms) from Ching-Lueh Chang, *Deterministic metric
$1$-median selection with very few queries* (`arXiv:2201.01436`). Corollary 24 (combining
Theorem 7 and Theorem 22 to refute an asymptotically best $o(n)$-query approximation ratio) is
proved in `UpperBoundAlgorithm.lean` after Theorem 7.

## Main definitions

* `Papers.arxiv_2201_01436.clusteredMetric`: the Eq. (7) (,
  lines 1493–1508) $n$-point metric space placing all points of `[n] \ [2q + 1]` at distance
  `1 / 2 ^ n` from one another and from the good point `y ∈ [2q + 1]`.
* `Papers.arxiv_2201_01436.sublinearPalette`: computable finite rational distance palette
  `{1 / 2 ^ n, 0, 1, …, n - 1}` (lines 1589–1604).

## Main results

* `Papers.arxiv_2201_01436.sublinear_query_lower_bound`: Theorem 22
  (, lines 1436–1444) — for every
  deterministic $o(n)$-query algorithm `A : MetricQueryAlg`, there exists a computable
  `f : ℕ+ → ℕ+` with `f(n) = ω(1)` such that `A` fails to be `o(f(n) * log n)`-approximate.
* `Papers.arxiv_2201_01436.no_sublinear_query_bigO_log_approx`: Corollary 23 (lines 1696–1699) —
  metric $1$-median has no deterministic $o(n)$-query $O(\log n)$-approximation algorithm.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2201_01436

/-! ### 1. Equation (7): Clustered Metric Space and Rational Palette -/

private def clusterProj {m n : ℕ} (y : Fin m) (a : Fin n) : Fin m :=
  if h : a.val < m then ⟨a.val, h⟩ else y

private def isClusterPt {m n : ℕ} (y : Fin m) (a : Fin n) : Prop :=
  a.val = y.val ∨ m ≤ a.val

private lemma clusterProj_eq_y_iff {m n : ℕ} (y : Fin m) (a : Fin n) :
    clusterProj y a = y ↔ isClusterPt y a := by
  dsimp only [clusterProj, isClusterPt]
  split_ifs with h
  · simp [Fin.ext_iff, show ¬m ≤ a.val by omega]
  · simp [show m ≤ a.val by omega]

private lemma clusterProj_eq_iff {m n : ℕ} (y : Fin m) (a b : Fin n) :
    clusterProj y a = clusterProj y b ↔ a = b ∨ (isClusterPt y a ∧ isClusterPt y b) := by
  constructor
  · intro heq
    by_cases ha : isClusterPt y a
    · right
      exact ⟨ha, (clusterProj_eq_y_iff y b).mp (heq.symm.trans ((clusterProj_eq_y_iff y a).mpr ha))⟩
    · left
      have hlt_a : a.val < m := by dsimp only [isClusterPt] at ha; omega
      have hne_a : a.val ≠ y.val := by dsimp only [isClusterPt] at ha; omega
      by_cases hlt_b : b.val < m
      · simp only [clusterProj, hlt_a, hlt_b, ↓reduceDIte, Fin.mk.injEq] at heq
        exact Fin.ext heq
      · simp only [clusterProj, hlt_a, hlt_b, ↓reduceDIte, Fin.ext_iff] at heq
        exact absurd heq hne_a
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · rw [(clusterProj_eq_y_iff y a).mpr ha, (clusterProj_eq_y_iff y b).mpr hb]

/-- Distance formula of **Equation (7)** (,
`median_lower_bound_few_queries.tex:1493-1508`): points outside `Fin m` (`m = 2q + 1`) are placed
in a cluster of diameter `1 / 2 ^ n` around `y ∈ Fin m`, preserving `G.dist` on `Fin m`. -/
noncomputable def clusteredDist {m n : ℕ} (G : SimpleGraph (Fin m)) (y : Fin m) (a b : Fin n) : ℝ :=
  by
  classical
  exact if a = b then 0
    else if isClusterPt y a ∧ isClusterPt y b then (1 : ℝ) / (2 : ℝ) ^ n
    else (G.dist (clusterProj y a) (clusterProj y b) : ℝ)

private lemma graph_dist_le_clusteredDist {m n : ℕ} {G : SimpleGraph (Fin m)} (y : Fin m)
    (a b : Fin n) :
    (G.dist (clusterProj y a) (clusterProj y b) : ℝ) ≤ clusteredDist G y a b := by
  classical
  dsimp only [clusteredDist]
  split_ifs with h1 h2
  · subst h1
    simp
  · rw [(clusterProj_eq_y_iff y a).mpr h2.1, (clusterProj_eq_y_iff y b).mpr h2.2, G.dist_self,
      Nat.cast_zero]
    positivity
  · exact le_rfl

/-- **Equation (7) metric space** (,
`median_lower_bound_few_queries.tex:1493-1515`): for any `1 ≤ n` and connected graph `G` on
`Fin m`, `clusteredDist G y` defines a genuine `MetricSpace (Fin n)`. -/
@[instance_reducible]
noncomputable def clusteredMetric {m n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin m)}
    (hconn : G.Connected) (y : Fin m) : MetricSpace (Fin n) where
  dist := clusteredDist G y
  dist_self a := by simp [clusteredDist]
  dist_comm a b := by
    classical
    dsimp only [clusteredDist]
    by_cases hab : a = b
    · subst hab
      simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte, and_comm (a := isClusterPt y a), G.dist_comm]
  dist_triangle a b c := by
    classical
    have hsmall : (1 : ℝ) / (2 : ℝ) ^ n < 1 := by
      rw [div_lt_iff₀ (by positivity), one_mul]
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hn
      linarith
    by_cases hac : a = c
    · subst hac
      have h1 : 0 ≤ clusteredDist G y a b :=
        (Nat.cast_nonneg _).trans (graph_dist_le_clusteredDist y a b)
      have h2 : 0 ≤ clusteredDist G y b a :=
        (Nat.cast_nonneg _).trans (graph_dist_le_clusteredDist y b a)
      have h0 : clusteredDist G y a a = 0 := by simp [clusteredDist]
      linarith
    · by_cases hbc_eq : b = a
      · subst hbc_eq
        simp [clusteredDist]
      · by_cases hbc2 : b = c
        · subst hbc2
          simp [clusteredDist]
        · by_cases hcl : isClusterPt y a ∧ isClusterPt y c
          · have hlhs : clusteredDist G y a c = (1 : ℝ) / (2 : ℝ) ^ n := by
              simp [clusteredDist, hac, hcl]
            rw [hlhs]
            by_cases hcb : isClusterPt y b
            · have h1 : clusteredDist G y a b = (1 : ℝ) / (2 : ℝ) ^ n := by
                simp [clusteredDist, Ne.symm hbc_eq, hcl.1, hcb]
              have h2 : clusteredDist G y b c = (1 : ℝ) / (2 : ℝ) ^ n := by
                simp [clusteredDist, hbc2, hcb, hcl.2]
              rw [h1, h2]
              have : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ n := by positivity
              linarith
            · have hne_p : clusterProj y a ≠ clusterProj y b := fun heq ↦
                hcb (((clusterProj_eq_iff y a b).mp heq).resolve_left (Ne.symm hbc_eq)).2
              have hge1 : (1 : ℝ) ≤ clusteredDist G y a b := by
                have hpos : 1 ≤ G.dist (clusterProj y a) (clusterProj y b) :=
                  hconn.pos_dist_of_ne hne_p
                exact (by exact_mod_cast hpos : (1 : ℝ) ≤ _).trans
                  (graph_dist_le_clusteredDist y a b)
              have hnn : 0 ≤ clusteredDist G y b c :=
                (Nat.cast_nonneg _).trans (graph_dist_le_clusteredDist y b c)
              linarith
          · have hlhs : clusteredDist G y a c =
                (G.dist (clusterProj y a) (clusterProj y c) : ℝ) := by
              simp [clusteredDist, hac, hcl]
            rw [hlhs]
            have htri : (G.dist (clusterProj y a) (clusterProj y c) : ℝ) ≤
                (G.dist (clusterProj y a) (clusterProj y b) : ℝ) +
                  (G.dist (clusterProj y b) (clusterProj y c) : ℝ) := by
              exact_mod_cast hconn.dist_triangle
            linarith [graph_dist_le_clusteredDist (G := G) y a b,
              graph_dist_le_clusteredDist (G := G) y b c]
  eq_of_dist_eq_zero {a b} h0 := by
    classical
    by_contra hab
    dsimp only [clusteredDist] at h0
    simp only [hab, ↓reduceIte] at h0
    split_ifs at h0 with hcl
    · have : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ n := by positivity
      linarith
    · have hne_p : clusterProj y a ≠ clusterProj y b := fun heq ↦
        hcl (((clusterProj_eq_iff y a b).mp heq).resolve_left hab)
      have hpos : (0 : ℝ) < (G.dist (clusterProj y a) (clusterProj y b) : ℝ) :=
        Nat.cast_pos.mpr (hconn.pos_dist_of_ne hne_p)
      linarith

/-- On `Fin m × Fin m` (`m ≤ n`), `clusteredMetric` agrees identically with `G.dist`
(`median_lower_bound_few_queries.tex:1518-1520`). -/
theorem dist_clusteredMetric_embed {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n)
    {G : SimpleGraph (Fin m)} (hconn : G.Connected) (y a b : Fin m) :
    @dist (Fin n) (clusteredMetric hn hconn y).toDist
      ⟨a.val, a.isLt.trans_le hmn⟩ ⟨b.val, b.isLt.trans_le hmn⟩ = (G.dist a b : ℝ) := by
  classical
  change clusteredDist G y ⟨a.val, _⟩ ⟨b.val, _⟩ = (G.dist a b : ℝ)
  dsimp only [clusteredDist]
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : (⟨a.val, a.isLt.trans_le hmn⟩ : Fin n) ≠ ⟨b.val, b.isLt.trans_le hmn⟩ :=
      fun h ↦ hab (Fin.ext (Fin.mk.inj h))
    have hncl : ¬(isClusterPt (n := n) y ⟨a.val, a.isLt.trans_le hmn⟩ ∧
        isClusterPt (n := n) y ⟨b.val, b.isLt.trans_le hmn⟩) := by
      rintro ⟨h1, h2⟩
      dsimp only [isClusterPt] at h1 h2
      have ha : a.val = y.val := h1.resolve_right (by omega)
      have hb : b.val = y.val := h2.resolve_right (by omega)
      exact hab (Fin.ext (ha.trans hb.symm))
    simp [hne, hncl, clusterProj, a.isLt, b.isLt]

/-- **Equations (8)–(9)** (–,
`median_lower_bound_few_queries.tex:1532-1545`): the global $1$-median cost of `y` in
`clusteredMetric` equals its local graph cost on `Fin m` plus `(n - m) / 2 ^ n`. -/
theorem medianCost_clusteredMetric_center_le {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n)
    {G : SimpleGraph (Fin m)} (hconn : G.Connected) (y : Fin m) :
    @medianCost (Fin n) (clusteredMetric hn hconn y) _ ⟨y.val, y.isLt.trans_le hmn⟩ ≤
      (∑ x : Fin m, (G.dist y x : ℝ)) + (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := by
  classical
  let emb : Fin m ↪ Fin n :=
    ⟨fun x ↦ ⟨x.val, x.isLt.trans_le hmn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let S : Finset (Fin n) := univ.map emb
  have hsplit : @medianCost (Fin n) (clusteredMetric hn hconn y) _ (emb y) =
      (∑ x ∈ S, clusteredDist G y (emb y) x) + ∑ x ∈ univ \ S, clusteredDist G y (emb y) x := by
    rw [@medianCost_eq_sum (Fin n) (clusteredMetric hn hconn y),
      ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S)]
    rfl
  have hS : (∑ x ∈ S, clusteredDist G y (emb y) x) = ∑ x : Fin m, (G.dist y x : ℝ) := by
    rw [sum_map]
    exact sum_congr rfl fun x _ ↦ dist_clusteredMetric_embed hn hmn hconn y y x
  have hSc : (∑ x ∈ univ \ S, clusteredDist G y (emb y) x) ≤
      (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := by
    calc (∑ x ∈ univ \ S, clusteredDist G y (emb y) x)
        ≤ ∑ _x ∈ univ \ S, (1 : ℝ) / (2 : ℝ) ^ n := sum_le_sum fun x hx ↦ by
          have hxm : m ≤ x.val := by
            by_contra hlt
            exact (mem_sdiff.mp hx).2 (mem_map.mpr ⟨⟨x.val, by omega⟩, mem_univ _, rfl⟩)
          have hne : emb y ≠ x := fun h ↦ by
            have : y.val = x.val := congrArg Fin.val h
            omega
          have hcl : isClusterPt y (emb y) ∧ isClusterPt y x :=
            ⟨Or.inl rfl, Or.inr hxm⟩
          simp [clusteredDist, hne, hcl]
      _ = (#(univ \ S) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_le_univ (univ \ S)).trans_eq (Fintype.card_fin n))
          (by positivity)
  change @medianCost (Fin n) (clusteredMetric hn hconn y) _ (emb y) ≤ _
  linarith

/-- Lower bound on `medianCost z*` in `clusteredMetric`
(`median_lower_bound_few_queries.tex:1558-1570`): for any `z ∈ Fin m` with `z ≠ y`,
`medianCost z ≥ (n - m) * d_G(z, y)`. -/
theorem medianCost_clusteredMetric_ge_of_ne {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n)
    {G : SimpleGraph (Fin m)} (hconn : G.Connected) {y z : Fin m} (hzy : z ≠ y) :
    ((n - m : ℕ) : ℝ) * (G.dist z y : ℝ) ≤
      @medianCost (Fin n) (clusteredMetric hn hconn y) _ ⟨z.val, z.isLt.trans_le hmn⟩ := by
  classical
  let emb : Fin m ↪ Fin n :=
    ⟨fun x ↦ ⟨x.val, x.isLt.trans_le hmn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let S : Finset (Fin n) := univ.map emb
  have hcardSc : #(univ \ S) = n - m := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, card_map, card_univ,
      Fintype.card_fin]
  have hterm : ∀ x ∈ univ \ S, clusteredDist G y (emb z) x = (G.dist z y : ℝ) := fun x hx ↦ by
    have hxm : m ≤ x.val := by
      by_contra hlt
      exact (mem_sdiff.mp hx).2 (mem_map.mpr ⟨⟨x.val, by omega⟩, mem_univ _, rfl⟩)
    have hne : emb z ≠ x := fun h ↦ by
      have : z.val = x.val := congrArg Fin.val h
      omega
    have hnz : ¬isClusterPt y (emb z) := by
      rintro (h1 | h2)
      · exact hzy (Fin.ext h1)
      · exact absurd h2 (not_le.mpr z.isLt)
    have hncl : ¬(isClusterPt y (emb z) ∧ isClusterPt y x) := fun h ↦ hnz h.1
    have hpz : clusterProj y (emb z) = z := by
      dsimp only [clusterProj, emb]
      split_ifs with hlt
      · rfl
      · exact absurd z.isLt hlt
    have hpx : clusterProj y x = y := by simp [clusterProj, show ¬x.val < m by omega]
    simp [clusteredDist, hne, hncl, hpz, hpx]
  rw [@medianCost_eq_sum (Fin n) (clusteredMetric hn hconn y)]
  calc ((n - m : ℕ) : ℝ) * (G.dist z y : ℝ)
      = ∑ _x ∈ univ \ S, (G.dist z y : ℝ) := by rw [sum_const, hcardSc, nsmul_eq_mul]
    _ = ∑ x ∈ univ \ S, clusteredDist G y (emb z) x := sum_congr rfl fun x hx ↦ (hterm x hx).symm
    _ ≤ ∑ x : Fin n, clusteredDist G y (emb z) x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun a _ _ ↦ (Nat.cast_nonneg _).trans (graph_dist_le_clusteredDist y (emb z) a)

/-- Computable finite rational distance palette `{1 / 2 ^ n, 0, 1, …, n - 1}`
(`median_lower_bound_few_queries.tex:1590-1596`). -/
def sublinearPalette (n : ℕ+) : List ℚ :=
  ((1 : ℚ) / (2 : ℚ) ^ (n : ℕ)) :: (List.range (n : ℕ)).map fun k : ℕ ↦ (k : ℚ)

/-- `sublinearPalette : ℕ+ → List ℚ` is computable. -/
theorem computable_sublinearPalette : _root_.Computable sublinearPalette :=
  _root_.Computable.list_cons.comp (computable_rat_inv_two_pow.comp computable_pnat_val)
    (computable_list_map (Primrec.list_range.to_comp.comp computable_pnat_val)
      (computable_rat_ofNat.comp _root_.Computable.snd).to₂)

/-- Every pairwise distance of `clusteredMetric` (for `m ≤ n`) belongs to `sublinearPalette n`. -/
theorem clusteredMetric_mem_sublinearPalette {m : ℕ} (n : ℕ+) (hmn : m ≤ n)
    {G : SimpleGraph (Fin m)} (hconn : G.Connected) (y : Fin m) (a b : Fin n) :
    ∃ r ∈ sublinearPalette n,
      @dist (Fin n) (clusteredMetric n.pos hconn y).toDist a b = (r : ℝ) := by
  classical
  change ∃ r ∈ sublinearPalette n, clusteredDist G y a b = (r : ℝ)
  dsimp only [clusteredDist]
  split_ifs with h1 h2
  · exact ⟨0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨0, List.mem_range.mpr n.pos, rfl⟩),
      by simp⟩
  · exact ⟨(1 : ℚ) / (2 : ℚ) ^ (n : ℕ), List.mem_cons_self, by push_cast; rfl⟩
  · let k := G.dist (clusterProj y a) (clusterProj y b)
    have hk_lt : k < (n : ℕ) := by
      obtain ⟨p, hp⟩ := (hconn (clusterProj y a) (clusterProj y b)).exists_walk_length_eq_dist
      have hnd := support_nodup_of_length_eq_dist p hp
      have hsup : p.support.length ≤ m := by
        calc p.support.length = p.support.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (univ : Finset (Fin m)).card := card_le_card (subset_univ _)
          _ = m := Fintype.card_fin m
      have hlen : p.support.length = p.length + 1 := p.length_support
      omega
    exact ⟨(k : ℚ), List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩), by simp [k]⟩

/-! ### 2. Tame Domain Restriction, Theorem 22, and Corollary 23 -/

private def restrictToPrefix {m n : ℕ} (hm : 1 ≤ m) :
    OracleAlg (Fin n × Fin n) ℝ (Fin n) → OracleAlg (Fin m × Fin m) ℝ (Fin m)
  | .pure z => .pure (if h : z.val < m then ⟨z.val, h⟩ else ⟨0, hm⟩)
  | .step c k => .step c (restrictToPrefix hm k)
  | .query (a, b) k =>
    if h : a.val < m ∧ b.val < m then
      .query (⟨a.val, h.1⟩, ⟨b.val, h.2⟩) fun r ↦ restrictToPrefix hm (k r)
    else
      .pure ⟨0, hm⟩

private lemma restrictToPrefix_truncate_eq {m n q : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (T : OracleAlg (Fin n × Fin n) ℝ (Fin n)) (f : Fin n × Fin n → ℝ) (g : Fin m × Fin m → ℝ)
    (hfg : ∀ a b : Fin m, f (⟨a.val, a.isLt.trans_le hmn⟩, ⟨b.val, b.isLt.trans_le hmn⟩) = g (a, b))
    (hq : T.queries f ≤ q)
    (htameQ : ∀ p ∈ T.queryList f, p.1.val < m ∧ p.2.val < m)
    (htameR : (T.run f).val < m) :
    ⟨((restrictToPrefix hm T).truncate q ⟨0, hm⟩).run g,
      (((restrictToPrefix hm T).truncate q ⟨0, hm⟩).run g).isLt.trans_le hmn⟩ = T.run f := by
  induction T generalizing q with
  | pure z =>
    simp only [OracleAlg.run_pure] at htameR ⊢
    simp [restrictToPrefix, htameR]
  | step _ _ ih =>
    simp only [restrictToPrefix, OracleAlg.truncate_step, OracleAlg.run_step]
    exact ih hq htameQ htameR
  | query ab k ih =>
    rcases ab with ⟨a, b⟩
    simp only [OracleAlg.queries_query] at hq
    cases q with
    | zero => omega
    | succ q =>
      have hab : a.val < m ∧ b.val < m := htameQ (a, b) List.mem_cons_self
      have heq_ans : g (⟨a.val, hab.1⟩, ⟨b.val, hab.2⟩) = f (a, b) := (hfg _ _).symm
      simp only [restrictToPrefix, hab, and_self, ↓reduceDIte, OracleAlg.truncate_succ_query,
        OracleAlg.run_query, heq_ans]
      exact ih (f (a, b)) (by omega)
        (fun p hp ↦ htameQ p (List.mem_cons_of_mem _ hp)) htameR

private lemma nat_mul_inv_two_pow_le_one (n : ℕ) : (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) ≤ 1 := by
  have hnat : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hr : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hnat
  rw [mul_one_div, div_le_one (by positivity)]
  exact hr

/-- **Theorem 22** (,
`median_lower_bound_few_queries.tex:1436-1444`): for every deterministic $o(n)$-query algorithm
`A : MetricQueryAlg` for metric $1$-median, there exist a computable function `f : ℕ+ → ℕ+` with
`f(n) = ω(1)` (`Filter.Tendsto f Filter.atTop Filter.atTop`) and a constant `δ > 0` such that `A`
fails to be `(δ * f(n) * log n)`-approximate on every sufficiently large `n`, and therefore fails
to be `h(n)`-approximate for every `h` satisfying `h(n) = o(f(n) * log n)`. -/
theorem sublinear_query_lower_bound (A : MetricQueryAlg)
    (hqo : IsLittleOQuery A.tree (fun n : ℕ+ ↦ (n : ℝ))) :
    ∃ (f : ℕ+ → ℕ+) (δ : ℝ),
      _root_.Computable f ∧
      Filter.Tendsto f Filter.atTop Filter.atTop ∧
      0 < δ ∧
      (∀ᶠ n : ℕ+ in Filter.atTop, ∃ m : MetricSpace (Fin n),
        ¬@IsApproxOneMedian (Fin n) m _ (δ * (f n : ℝ) * Real.log (n : ℝ))
          ((A.tree n).evalMetric m)) ∧
      (∀ h : ℕ+ → ℝ,
        Asymptotics.IsLittleO Filter.atTop h (fun n : ℕ+ ↦ (f n : ℝ) * Real.log (n : ℝ)) →
        ¬IsApproxAlgFamily A.tree h) := by
  -- Step 1: Build the computable palette-restricted query bound `q(n) = max(p(n), ⌊√n⌋)` and `f`.
  obtain ⟨d, α, N₀, hd1, -, hα0, -, hexp⟩ := exists_constant_degree_edge_expander
  obtain ⟨q₀, hq₀_bound, hq₀_o⟩ := hqo
  let p : ℕ+ → ℕ := maxQueriesOnPalette A sublinearPalette
  let q : ℕ+ → ℕ := fun n ↦ max (p n) (Nat.sqrt (n : ℕ))
  let fNat : ℕ+ → ℕ := fun n ↦ (n : ℕ) / (q n + 1)
  let f : ℕ+ → ℕ+ := fun n ↦ ⟨max 1 (fNat n), by omega⟩
  have hcomp_p : _root_.Computable p := computable_maxQueriesOnPalette A computable_sublinearPalette
  have hcomp_q : _root_.Computable q :=
    Primrec.nat_max.to_comp.comp hcomp_p (Primrec.nat_sqrt.to_comp.comp computable_pnat_val)
  have hcomp_fNat : _root_.Computable fNat :=
    Primrec.nat_div.to_comp.comp computable_pnat_val (Primrec.succ.to_comp.comp hcomp_q)
  have hcomp_f : _root_.Computable f :=
    (computable_nat_succPNat.comp (Primrec.pred.to_comp.comp
      (Primrec.nat_max.to_comp.comp (_root_.Computable.const 1) hcomp_fNat))).of_eq fun n ↦ by
      apply PNat.eq
      change (max 1 (fNat n) - 1) + 1 = max 1 (fNat n)
      omega
  -- Step 2: Verify `q(n) = o(n)`, `q(n) → ∞`, and `f(n) = ω(1)`.
  have hp_le_q₀ : ∀ n : ℕ+, p n ≤ q₀ n :=
    fun n ↦ maxQueriesOnPalette_le_of_forall_le sublinearPalette (hq₀_bound n)
  have hq_littleO : Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ+ ↦ (q n : ℝ)) (fun n : ℕ+ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h1 := hq₀_o.bound hε
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / ε)
    have h2 : ∀ᶠ n : ℕ+ in Filter.atTop, (M₁ + 1) ^ 2 ≤ (n : ℕ) :=
      Filter.eventually_atTop.mpr ⟨⟨(M₁ + 1) ^ 2, by positivity⟩, fun _ h ↦ h⟩
    refine (h1.and h2).mono fun n ⟨hq₀n, hnsq⟩ ↦ ?_
    simp only [Real.norm_natCast] at hq₀n ⊢
    rw [show (q n : ℝ) = max (p n : ℝ) (Nat.sqrt n : ℝ) by simp [q]]
    refine max_le ((Nat.cast_le.mpr (hp_le_q₀ n)).trans hq₀n) ?_
    have hs_le : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' (n : ℕ)
    have hs_ge : (M₁ + 1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by
      exact_mod_cast Nat.le_sqrt.mpr (by simpa only [sq] using hnsq)
    have hMε : 1 < ε * (M₁ : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hM₁
    have hεs : 1 ≤ ε * (Nat.sqrt n : ℝ) := by nlinarith
    have hs_nn : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hf_tendsto : Filter.Tendsto f Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have hsmall := hq_littleO.bound (show (0 : ℝ) < 1 / (2 * ((B : ℕ) : ℝ) + 2) by positivity)
    rw [Filter.eventually_atTop] at hsmall
    obtain ⟨n₁, hn₁⟩ := hsmall
    let Nstart : ℕ+ := ⟨max (n₁ : ℕ) (2 * (B : ℕ) + 4), by omega⟩
    refine ⟨Nstart, fun n hn ↦ ?_⟩
    have hn_val : max (n₁ : ℕ) (2 * (B : ℕ) + 4) ≤ (n : ℕ) := hn
    have hq_bd := hn₁ n (show (n₁ : ℕ) ≤ (n : ℕ) from le_trans (le_max_left _ _) hn_val)
    simp only [Real.norm_natCast] at hq_bd
    have hn_ge : (2 * ((B : ℕ) : ℝ) + 4) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn_val
    have hdenom_pos : (0 : ℝ) < 2 * ((B : ℕ) : ℝ) + 2 := by positivity
    have hmul : (q n : ℝ) * (2 * ((B : ℕ) : ℝ) + 2) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq_bd hdenom_pos.le
      rw [← mul_assoc, mul_one_div_cancel hdenom_pos.ne', one_mul] at this
      linarith
    have hB_mul : ((B : ℕ) : ℝ) * ((q n : ℝ) + 1) ≤ (n : ℝ) := by
      have hq_nn : (0 : ℝ) ≤ (q n : ℝ) := Nat.cast_nonneg _
      have hB_nn : (0 : ℝ) ≤ ((B : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hB_nat : (B : ℕ) * (q n + 1) ≤ (n : ℕ) := by exact_mod_cast hB_mul
    have hB_div : (B : ℕ) ≤ fNat n := (Nat.le_div_iff_mul_le (by omega)).mpr hB_nat
    exact hB_div.trans (le_max_right 1 (fNat n))
  -- Step 3: Set constants from Section 3 adversary at linear ratio `K = 1 / 2`.
  let K : ℝ := 1 / 2
  let C : ℝ := 2 * (d : ℝ) + 4 * K + 5
  let c₁ : ℝ := 1 / (8 * Real.log ((⌊C⌋₊ : ℝ) + 3))
  let c₂ : ℝ := 1 + 1 / (2 * α)
  let δ : ℝ := c₁ / (32 * (3 * c₂ + 1))
  have hc₁_pos : 0 < c₁ := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have : 0 ≤ C := by dsimp only [C, K]; linarith
    have hfl : (0 : ℝ) ≤ (⌊C⌋₊ : ℝ) := Nat.cast_nonneg ⌊C⌋₊
    have hlog : 0 < Real.log ((⌊C⌋₊ : ℝ) + 3) := Real.log_pos (by linarith)
    dsimp only [c₁]
    positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  -- Step 4: Construct the Eq. (7) hard metric on `Fin n` for every sufficiently large `n`.
  have hev : ∀ᶠ n : ℕ+ in Filter.atTop, ∃ m : MetricSpace (Fin n),
      ¬@IsApproxOneMedian (Fin n) m _ (δ * (f n : ℝ) * Real.log (n : ℝ))
        ((A.tree n).evalMetric m) := by
    have hq_small := hq_littleO.bound (show (0 : ℝ) < 1 / 8 by norm_num)
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (Real.exp (2 * c₂ / c₁))
    let Mmin : ℕ := max (max 16 (N₀ ^ 2)) ((L₀ + 4) ^ 2)
    have hlarge : ∀ᶠ n : ℕ+ in Filter.atTop, Mmin ≤ (n : ℕ) :=
      Filter.eventually_atTop.mpr ⟨⟨Mmin, by positivity⟩, fun _ h ↦ h⟩
    refine (hq_small.and hlarge).mono fun n ⟨hq8, hnM⟩ ↦ ?_
    simp only [Real.norm_natCast] at hq8
    let mSz : ℕ := 2 * q n + 1
    have hsqrt_ge : max 4 (max N₀ (L₀ + 4)) ≤ Nat.sqrt n := by
      refine Nat.le_sqrt.mpr ?_
      have h1 : 16 ≤ (n : ℕ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnM
      have h2 : N₀ ^ 2 ≤ (n : ℕ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnM
      have h3 : (L₀ + 4) ^ 2 ≤ (n : ℕ) := le_trans (le_max_right _ _) hnM
      rcases max_choice 4 (max N₀ (L₀ + 4)) with h | h <;> rw [h]
      · nlinarith
      · rcases max_choice N₀ (L₀ + 4) with h' | h' <;> rw [h'] <;> nlinarith
    have hq_ge_sqrt : Nat.sqrt n ≤ q n := le_max_right _ _
    have hq_pos : 4 ≤ q n := le_trans (le_max_left _ _) (hsqrt_ge.trans hq_ge_sqrt)
    have hm_ge_N₀ : N₀ ≤ mSz := by
      have : N₀ ≤ q n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (hsqrt_ge.trans hq_ge_sqrt)
      omega
    have hm_ge4 : 4 ≤ mSz := by omega
    have hm_half : 2 * mSz ≤ (n : ℕ) := by
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnM
      have hr : (2 : ℝ) * (mSz : ℝ) ≤ (n : ℝ) := by
        dsimp only [mSz]
        push_cast
        linarith
      exact_mod_cast hr
    have hmn : mSz ≤ (n : ℕ) := by omega
    obtain ⟨Gexp, hGexp⟩ := hexp (Fin mSz) (by simpa only [Fintype.card_fin] using hm_ge_N₀)
    let Tsim := simOracleAlg (A.tree n)
    let Tloc := restrictToPrefix (m := mSz) (by omega) Tsim
    have hqK : (q n : ℝ) ≤ K * (mSz : ℝ) := by dsimp only [K, mSz]; push_cast; linarith
    obtain ⟨Gfin, hconnF, zLoc, yLoc, -, -, heval_loc, hz_ge, hy_le⟩ :=
      exists_adversary_final_graph hGexp hm_ge4 (by norm_num) hqK Tloc
    -- Equation (6): `d_{Gfin}(zLoc, yLoc) ≥ (c₁ / 2) * log mSz > 0`.
    have hlog_m_gt : 2 * c₂ / c₁ < Real.log (mSz : ℝ) := by
      have hLm : (L₀ : ℝ) < (mSz : ℝ) := by
        have : L₀ + 4 ≤ q n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
          (hsqrt_ge.trans hq_ge_sqrt)
        exact_mod_cast (by omega : L₀ < mSz)
      have hexp_lt : Real.exp (2 * c₂ / c₁) < (mSz : ℝ) := hL₀.trans hLm
      rwa [← Real.log_lt_log_iff (Real.exp_pos _) (by positivity), Real.log_exp] at hexp_lt
    have hlog_m_half : Real.log (n : ℝ) / 2 ≤ Real.log (mSz : ℝ) := by
      have hsq : (n : ℝ) ≤ (mSz : ℝ) ^ 2 := by
        have hlt : (n : ℕ) < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' (n : ℕ)
        have hle_m : Nat.sqrt n + 1 ≤ mSz := by omega
        exact_mod_cast hlt.le.trans (Nat.pow_le_pow_left hle_m 2)
      have hlog2 := Real.log_le_log (Nat.cast_pos.mpr n.pos) hsq
      rw [Real.log_pow, Nat.cast_ofNat] at hlog2
      linarith
    have hdist_zy : (c₁ / 4) * Real.log (n : ℝ) ≤ (Gfin.dist zLoc yLoc : ℝ) := by
      have htri_sum : (∑ x : Fin mSz, (Gfin.dist zLoc x : ℝ)) ≤
          (mSz : ℝ) * (Gfin.dist zLoc yLoc : ℝ) + ∑ x : Fin mSz, (Gfin.dist yLoc x : ℝ) := by
        simpa only [medianCost_graphMetricSpace, Fintype.card_fin, dist_graphMetricSpace] using
          @medianCost_le_card_mul_dist_add_medianCost (Fin mSz) (graphMetricSpace hconnF) _
            zLoc yLoc
      have hc₁_mul : 2 * c₂ < c₁ * Real.log (mSz : ℝ) := by
        have h0 := (div_lt_iff₀ hc₁_pos).mp hlog_m_gt
        linarith
      have hm_pos : (0 : ℝ) < (mSz : ℝ) := by positivity
      change c₁ * (mSz : ℝ) * Real.log (mSz : ℝ) ≤ _ at hz_ge
      change _ ≤ c₂ * (mSz : ℝ) at hy_le
      have h1 : (mSz : ℝ) * ((c₁ / 2) * Real.log (mSz : ℝ)) ≤
          (mSz : ℝ) * (Gfin.dist zLoc yLoc : ℝ) := by nlinarith
      have h2 : (c₁ / 2) * Real.log (mSz : ℝ) ≤ (Gfin.dist zLoc yLoc : ℝ) :=
        le_of_mul_le_mul_left h1 hm_pos
      have h3 := mul_le_mul_of_nonneg_left hlog_m_half (show 0 ≤ c₁ / 2 by positivity)
      linarith
    have hzy_ne : zLoc ≠ yLoc := by
      rintro rfl
      rw [Gfin.dist_self, Nat.cast_zero] at hdist_zy
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnM
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have : 0 < (c₁ / 4) * Real.log (n : ℝ) := by positivity
      linarith
    -- Build the Equation (7) clustered metric `mCl` on `Fin n` and verify `Tsim`'s output.
    let mCl : MetricSpace (Fin n) := clusteredMetric n.pos hconnF yLoc
    have hq_perm : ∀ σ : Equiv.Perm (Fin n),
        (A.tree n).metricQueries (MetricSpace.induced σ σ.injective mCl) ≤ q n := fun σ ↦
      (metricQueries_le_maxQueriesOnPalette A sublinearPalette n _ fun a b ↦ by
        obtain ⟨r, hr1, hr2⟩ := clusteredMetric_mem_sublinearPalette n hmn hconnF yLoc (σ a) (σ b)
        exact ⟨r, hr1, hr2⟩).trans (le_max_left _ _)
    obtain ⟨htsim_q, htsim_ql, htsim_r⟩ := simOracleAlg_tame_on_metric (A.tree n) mCl hq_perm
    have heval_sim : Tsim.evalMetric mCl = ⟨zLoc.val, zLoc.isLt.trans_le hmn⟩ := by
      have htr := restrictToPrefix_truncate_eq (m := mSz) (by omega) hmn Tsim
        (distOracle (Fin n) mCl) (distOracle (Fin mSz) (graphMetricSpace hconnF))
        (fun a b ↦ by
          simpa [distOracle_apply, mCl] using dist_clusteredMetric_embed n.pos hmn hconnF yLoc a b)
        htsim_q htsim_ql htsim_r
      have hloc : ((restrictToPrefix (m := mSz) (by omega) Tsim).truncate (q n) ⟨0, by omega⟩).run
          (distOracle (Fin mSz) (graphMetricSpace hconnF)) = zLoc := heval_loc
      refine htr.symm.trans (Fin.ext ?_)
      change (((restrictToPrefix (m := mSz) (by omega) Tsim).truncate (q n) ⟨0, by omega⟩).run
        (distOracle (Fin mSz) (graphMetricSpace hconnF))).val = zLoc.val
      exact congrArg Fin.val hloc
    -- Compare `medianCost z*` and `medianCost y` in `mCl`, then pull back from `Tsim` to `A`.
    have hcost_y : @medianCost (Fin n) mCl _ ⟨yLoc.val, yLoc.isLt.trans_le hmn⟩ ≤
        (3 * c₂ + 1) * (q n : ℝ) := by
      have h1 := medianCost_clusteredMetric_center_le n.pos hmn hconnF yLoc
      have h2 := nat_mul_inv_two_pow_le_one (n : ℕ)
      have h3 : (mSz : ℝ) ≤ 3 * (q n : ℝ) := by
        dsimp only [mSz]
        push_cast
        have : (1 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast (by omega : 1 ≤ q n)
        linarith
      have hq1 : (1 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast (by omega : 1 ≤ q n)
      nlinarith
    have hcost_z : (c₁ / 8) * (n : ℝ) * Real.log (n : ℝ) ≤
        @medianCost (Fin n) mCl _ (Tsim.evalMetric mCl) := by
      rw [heval_sim]
      have h1 := medianCost_clusteredMetric_ge_of_ne n.pos hmn hconnF hzy_ne
      have hnm : (n : ℝ) / 2 ≤ ((n - mSz : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmn]
        have : (2 : ℝ) * (mSz : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_half
        linarith
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnM
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      calc (c₁ / 8) * (n : ℝ) * Real.log (n : ℝ)
          = ((n : ℝ) / 2) * ((c₁ / 4) * Real.log (n : ℝ)) := by ring
        _ ≤ ((n - mSz : ℕ) : ℝ) * (Gfin.dist zLoc yLoc : ℝ) :=
            mul_le_mul hnm hdist_zy (by positivity) (Nat.cast_nonneg _)
        _ ≤ @medianCost (Fin n) mCl _ ⟨zLoc.val, zLoc.isLt.trans_le hmn⟩ := h1
    have hf_le_ratio : (f n : ℝ) * (q n : ℝ) ≤ (n : ℝ) := by
      have hfNat_ge1 : 1 ≤ fNat n :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hfeq : (f n : ℕ) = fNat n := max_eq_right hfNat_ge1
      have hmul_nat : (f n : ℕ) * (q n) ≤ (n : ℕ) := by
        rw [hfeq]
        exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self _ _)
      exact_mod_cast hmul_nat
    obtain ⟨σ, heval_σ, -, -, -, -⟩ := exists_perm_simOracleAlg (A.tree n) mCl
    refine ⟨MetricSpace.induced σ σ.injective mCl, fun happrox ↦ ?_⟩
    have hsim_approx :
        @IsApproxOneMedian (Fin n) mCl _ (δ * (f n : ℝ) * Real.log (n : ℝ))
          (Tsim.evalMetric mCl) := by
      rw [heval_σ]
      exact (isApproxOneMedian_induced_equiv σ mCl).mp happrox
    have hbad := (@IsApproxOneMedian.medianCost_le (Fin n) mCl _ _ _ hsim_approx)
      ⟨yLoc.val, yLoc.isLt.trans_le hmn⟩
    have h16' : (16 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnM
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hrhs : δ * (f n : ℝ) * Real.log (n : ℝ) *
          @medianCost (Fin n) mCl _ ⟨yLoc.val, yLoc.isLt.trans_le hmn⟩ ≤
        (c₁ / 32) * (n : ℝ) * Real.log (n : ℝ) := by
      calc δ * (f n : ℝ) * Real.log (n : ℝ) *
            @medianCost (Fin n) mCl _ ⟨yLoc.val, yLoc.isLt.trans_le hmn⟩
          ≤ δ * (f n : ℝ) * Real.log (n : ℝ) * ((3 * c₂ + 1) * (q n : ℝ)) :=
            mul_le_mul_of_nonneg_left hcost_y (by positivity)
        _ = (c₁ / 32) * ((f n : ℝ) * (q n : ℝ)) * Real.log (n : ℝ) := by
            dsimp only [δ]
            have h3pos : (0 : ℝ) < 3 * c₂ + 1 := by positivity
            field_simp [h3pos.ne']
        _ ≤ (c₁ / 32) * (n : ℝ) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hf_le_ratio (by positivity)) hlogn.le
    have hpos_prod : 0 < c₁ * (n : ℝ) * Real.log (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      positivity
    linarith
  -- Step 5: Deduce failure of `h(n)`-approximation for every `h = o(f(n) * log n)`.
  refine ⟨f, δ, hcomp_f, hf_tendsto, hδ_pos, hev, fun h hho hall ↦ ?_⟩
  have hbd := hho.bound hδ_pos
  have hn3 : ∀ᶠ n : ℕ+ in Filter.atTop, 3 ≤ (n : ℕ) :=
    Filter.eventually_atTop.mpr ⟨⟨3, by decide⟩, fun _ h ↦ h⟩
  obtain ⟨n, ⟨⟨m, hnot⟩, hhle⟩, h3⟩ := ((hev.and hbd).and hn3).exists
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    (Real.log_pos (by linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast h3])).le
  have hprod_nn : 0 ≤ (f n : ℝ) * Real.log (n : ℝ) := by positivity
  have hle_δ : h n ≤ δ * (f n : ℝ) * Real.log (n : ℝ) := by
    have h1 : h n ≤ ‖h n‖ := le_abs_self _
    rw [Real.norm_of_nonneg hprod_nn, ← mul_assoc] at hhle
    exact h1.trans hhle
  exact hnot ((hall n m).mono hle_δ)

/-- **Corollary 23** (`median_lower_bound_few_queries.tex:1696-1699`): metric $1$-median has no
deterministic $o(n)$-query $O(\log n)$-approximation algorithm. -/
theorem no_sublinear_query_bigO_log_approx :
    ¬∃ (A : MetricQueryAlg) (h : ℕ+ → ℝ),
      IsLittleOQuery A.tree (fun n : ℕ+ ↦ (n : ℝ)) ∧
      Asymptotics.IsBigO Filter.atTop h (fun n : ℕ+ ↦ Real.log (n : ℝ)) ∧
      IsApproxAlgFamily A.tree h := by
  rintro ⟨A, h, hqo, hhO, happrox⟩
  obtain ⟨f, -, -, hft, -, -, hfail⟩ := sublinear_query_lower_bound A hqo
  refine hfail h ?_ happrox
  rw [Asymptotics.isBigO_iff] at hhO
  obtain ⟨C, hC⟩ := hhO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt (max 0 C / ε)
  have hfB : ∀ᶠ n : ℕ+ in Filter.atTop, ⟨B + 1, by omega⟩ ≤ f n :=
    hft.eventually (Filter.eventually_ge_atTop _)
  have hn3 : ∀ᶠ n : ℕ+ in Filter.atTop, 3 ≤ (n : ℕ) :=
    Filter.eventually_atTop.mpr ⟨⟨3, by decide⟩, fun _ h ↦ h⟩
  refine ((hC.and hfB).and hn3).mono fun n ⟨⟨hCn, hfn⟩, h3⟩ ↦ ?_
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast h3])
  have hf_ge : (B + 1 : ℝ) ≤ (f n : ℝ) := by exact_mod_cast (hfn : B + 1 ≤ (f n : ℕ))
  have hC_lt : max 0 C < ε * (f n : ℝ) := by
    have : max 0 C < ε * (B : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hB
    nlinarith
  rw [Real.norm_of_nonneg hlog_pos.le] at hCn
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le)]
  calc ‖h n‖ ≤ max 0 C * Real.log (n : ℝ) :=
        hCn.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) hlog_pos.le)
    _ ≤ ε * ((f n : ℝ) * Real.log (n : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC_lt.le hlog_pos.le

/-- Concrete unconditional non-vacuity witness for **Theorem 22** on `firstPairMetricQueryAlg`. -/
theorem theorem22_nonvacuous_witness :
    IsLittleOQuery firstPairMetricQueryAlg.tree (fun n : ℕ+ ↦ (n : ℝ)) ∧
      ∃ (f : ℕ+ → ℕ+) (δ : ℝ),
        _root_.Computable f ∧
        Filter.Tendsto f Filter.atTop Filter.atTop ∧
        0 < δ ∧
        ∀ h : ℕ+ → ℝ,
          Asymptotics.IsLittleO Filter.atTop h (fun n : ℕ+ ↦ (f n : ℝ) * Real.log (n : ℝ)) →
          ¬IsApproxAlgFamily firstPairMetricQueryAlg.tree h := by
  have hqo : IsLittleOQuery firstPairMetricQueryAlg.tree (fun n : ℕ+ ↦ (n : ℝ)) := by
    refine ⟨fun _ ↦ 1, firstPairMetricQueryAlg_metricQueries_le_one, ?_⟩
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine Filter.eventually_atTop.mpr ⟨⟨N + 1, by omega⟩, fun n hn ↦ ?_⟩
    simp only [Nat.cast_one, norm_one, Real.norm_natCast]
    have hNn : (N : ℝ) < (n : ℝ) := by exact_mod_cast (by change N + 1 ≤ (n : ℕ) at hn; omega)
    have : 1 < ε * (N : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hN
    nlinarith
  obtain ⟨f, δ, hcf, hft, hδ, -, hfail⟩ := sublinear_query_lower_bound firstPairMetricQueryAlg hqo
  exact ⟨hqo, f, δ, hcf, hft, hδ, hfail⟩

end Papers.arxiv_2201_01436
