module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay, "Some
   invariants related to threshold and chain graphs", arXiv:2211.12309,
   https://arxiv.org/abs/2211.12309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12309.Defs
public import PaperLib.Combinatorics.SimpleGraph.MetricDimensionExtremal
public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Tactic.FinCases

/-!
# General Metric Dimension Bounds and Base-Block Threshold Formulas

Formalization of the general graph metric-dimension bounds and the 1-block and 2-block
creation-threshold metric-dimension formulas from §2 of Rameez Raja & Samir Ahmad Wagay,
*Some invariants related to threshold and chain graphs* (`arXiv:2211.12309`, 2022-11-22),
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_12309.leastPosMetricBound`,
  `Papers.arxiv_2211_12309.metricDim_bounds_of_diam`: diameter-based lower and upper bounds
  `leastPosMetricBound (Fintype.card V) G.diam ≤ G.metricDim ≤ Fintype.card V - G.diam` for
  connected finite graphs on `n ≥ 2` vertices.
* `Papers.arxiv_2211_12309.metricDim_eq_one_iff_iso_pathGraph`,
  `Papers.arxiv_2211_12309.metricDim_eq_card_sub_one_iff_eq_top`,
  `Papers.arxiv_2211_12309.metricDim_eq_one_and_card_sub_one_iff`: characterizations of
  `G.metricDim = 1` (paths) and `G.metricDim = Fintype.card V - 1` (complete graphs).
* `Papers.arxiv_2211_12309.metricDim_creationThresholdGraph_one_block`,
  `Papers.arxiv_2211_12309.metricDim_creationThresholdGraph_one_block_s_one`: exact metric
  dimension of 1-block creation threshold graphs `0^s 1^t`.
* `Papers.arxiv_2211_12309.prop_x_i_literal_counterexample`,
  `Papers.arxiv_2211_12309.prop_x_ii_literal_counterexample`,
  `Papers.arxiv_2211_12309.metricDim_blockThresholdGraph_two`,
  `Papers.arxiv_2211_12309.metricDim_creationThresholdGraph_two_block`,
  `Papers.arxiv_2211_12309.prop_x_repaired`: literal counterexamples to clauses `(i)` and `(ii)`
  of `Prop \ref{x}` at `(s₁, t₁) = (1, 1)` together with the sharp repaired 2-block theorem.

## Source correspondence

* `main.tex`:
  * `§2` (`main.tex:232-235`): `leastPosMetricBound`, `metricDim_bounds_of_diam`.
  * `§2` (`main.tex:236-242`): `metricDim_eq_one_iff_iso_pathGraph`,
    `metricDim_eq_card_sub_one_iff_eq_top`, `metricDim_eq_one_and_card_sub_one_iff`.
  * `§2` (`main.tex:245-250`): `metricDim_creationThresholdGraph_one_block`,
    `metricDim_creationThresholdGraph_one_block_s_one`.
  * `§2` (`main.tex:251-277`): `prop_x_i_literal_counterexample`,
    `prop_x_ii_literal_counterexample`, `metricDim_blockThresholdGraph_two`,
    `metricDim_creationThresholdGraph_two_block`, `prop_x_repaired`.

## Formalization Notes

In `Prop \ref{x}` (`main.tex:251-258`), clauses `(i)` and `(ii)` contrast `"G₁ is not a star graph"`
against `"otherwise"`. When `s₁ = 1` and `t₁ = 1`, `G₁` is `K₂`, which is a star graph with
metric dimension `1`, yet `β(G₂)` equals `α + (s₂ + t₂ - 2)` in `(i)` and `α + (s₂ - 1)` in `(ii)`,
contradicting the stated `"otherwise"` branches (`prop_x_i_literal_counterexample`,
`prop_x_ii_literal_counterexample`). The sharp condition for the exceptional branches is
`1 < s₁ ∧ t₁ = 1` (`prop_x_repaired`).
-/

public section

namespace Papers.arxiv_2211_12309

open SimpleGraph

/-! ### 1. Diameter Bounds and Extremal Characterizations -/

section GeneralBounds

private lemma dist_getVert_eq_of_length_eq_dist {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [Walk.take_length, Nat.min_eq_left hi] at hsub
  exact hsub.symm

/-- The least positive integer `k` such that `n ≤ k + d ^ k`. -/
noncomputable def leastPosMetricBound (n d : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ n ≤ k + d ^ k}

/-- Definitional expansion of `leastPosMetricBound`. -/
theorem leastPosMetricBound_def (n d : ℕ) :
    leastPosMetricBound n d = sInf {k : ℕ | 1 ≤ k ∧ n ≤ k + d ^ k} := by rfl

/-- For any finite connected graph `G` on `n ≥ 2` vertices, its metric dimension satisfies
`leastPosMetricBound n G.diam ≤ G.metricDim ≤ n - G.diam`. -/
theorem metricDim_bounds_of_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    leastPosMetricBound (Fintype.card V) G.diam ≤ G.metricDim ∧
      G.metricDim ≤ Fintype.card V - G.diam := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hntop : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hdiam_pos : 1 ≤ G.diam := Nat.pos_of_ne_zero (diam_ne_zero_of_ediam_ne_top hntop)
  constructor
  · obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
    have hS_pos : 1 ≤ S.card := hScard.symm ▸ one_le_metricDim_of_nontrivial G
    let f : ↥(Finset.univ \ S : Finset V) → (↥S → Fin G.diam) := fun v s ↦
      ⟨G.dist s.1 v.1 - 1, by
        have hne : s.1 ≠ v.1 := fun h ↦ (Finset.mem_sdiff.mp v.2).2 (h ▸ s.2)
        have hpos : 1 ≤ G.dist s.1 v.1 := hconn.pos_dist_of_ne hne
        have hle : G.dist s.1 v.1 ≤ G.diam := dist_le_diam hntop
        omega⟩
    have hf_inj : Function.Injective f := by
      intro v₁ v₂ hfv
      apply Subtype.ext
      by_contra hne
      obtain ⟨s, hs, hdiff⟩ := (hconn.isMetricGenerator_iff_dist (S : Set V)).mp hS hne
      have hcon := congrArg Fin.val (congrFun hfv ⟨s, hs⟩)
      dsimp only [f] at hcon
      have hne1 : s ≠ v₁.1 := fun h ↦ (Finset.mem_sdiff.mp v₁.2).2 (h ▸ hs)
      have hne2 : s ≠ v₂.1 := fun h ↦ (Finset.mem_sdiff.mp v₂.2).2 (h ▸ hs)
      have hp1 : 1 ≤ G.dist s v₁.1 := hconn.pos_dist_of_ne hne1
      have hp2 : 1 ≤ G.dist s v₂.1 := hconn.pos_dist_of_ne hne2
      omega
    have hcard_le : (Finset.univ \ S : Finset V).card ≤ G.diam ^ S.card := by
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hle
      exact hle
    have hsum : (Finset.univ \ S : Finset V).card + S.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    rw [leastPosMetricBound_def, ← hScard]
    exact Nat.sInf_le ⟨hS_pos, by omega⟩
  · obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    have hplen : p.length = G.diam := hp.trans huv
    let A : Finset V := (Finset.Icc 1 G.diam).image fun i ↦ p.getVert i
    let T : Finset V := Finset.univ \ A
    have hinjOn : Set.InjOn (fun i ↦ p.getVert i) (Finset.Icc 1 G.diam : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      have hdi := dist_getVert_eq_of_length_eq_dist hp (hplen.symm ▸ hi.2)
      have hdj := dist_getVert_eq_of_length_eq_dist hp (hplen.symm ▸ hj.2)
      dsimp only at hij
      rw [← hdi, ← hdj, hij]
    have hA_card : A.card = G.diam := by
      dsimp only [A]
      rw [Finset.card_image_of_injOn hinjOn, Nat.card_Icc]
      omega
    have huT : u ∈ T := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huA ↦ ?_⟩
      obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp huA
      rw [Finset.mem_Icc] at hi
      have hdi := dist_getVert_eq_of_length_eq_dist hp (hplen.symm ▸ hi.2)
      rw [hpi, SimpleGraph.dist_self] at hdi
      omega
    have hgen : G.IsMetricGenerator (T : Set V) := by
      rw [hconn.isMetricGenerator_iff_dist]
      intro x y hxy
      by_cases hx : x ∈ T
      · exact ⟨x, hx, by simp [(hconn.pos_dist_of_ne hxy).ne]⟩
      · by_cases hy : y ∈ T
        · exact ⟨y, hy, by simp [(hconn.pos_dist_of_ne hxy.symm).ne.symm]⟩
        · have hxA : x ∈ A := by
            simpa [T, Finset.mem_sdiff, Finset.mem_univ] using hx
          have hyA : y ∈ A := by
            simpa [T, Finset.mem_sdiff, Finset.mem_univ] using hy
          obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp hxA
          obtain ⟨j, hj, hpj⟩ := Finset.mem_image.mp hyA
          rw [Finset.mem_Icc] at hi hj
          have hij : i ≠ j := fun h ↦ hxy (by rw [← hpi, ← hpj, h])
          have hdi := dist_getVert_eq_of_length_eq_dist hp (hplen.symm ▸ hi.2)
          have hdj := dist_getVert_eq_of_length_eq_dist hp (hplen.symm ▸ hj.2)
          exact ⟨u, huT, by rw [← hpi, ← hpj, hdi, hdj]; exact hij⟩
    have hsum : T.card + A.card = Fintype.card V := by
      dsimp only [T]
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (by omega)

/-- A finite connected graph on `n ≥ 2` vertices has metric dimension `1` if and only if it is
isomorphic to `pathGraph n`. -/
theorem metricDim_eq_one_iff_iso_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.metricDim = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  constructor
  · intro hdim
    obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
    rw [hdim] at hScard
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hScard
    let d : V → ℕ := fun v ↦ G.dist s v
    have hd_inj : Function.Injective d := by
      intro x y hdxy
      by_contra hne
      obtain ⟨w, hw, hdiff⟩ := (hconn.isMetricGenerator_iff_dist (({s} : Finset V) : Set V)).mp hS
        hne
      rw [Finset.mem_coe, Finset.mem_singleton] at hw
      subst hw
      exact hdiff hdxy
    have hd_lt : ∀ v : V, d v < Fintype.card V := by
      intro v
      obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist s v
      have hsupp_card : p.support.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hp_path.support_nodup]
        exact Finset.card_le_univ _
      rw [Walk.length_support] at hsupp_card
      dsimp only [d]
      omega
    let f : V → Fin (Fintype.card V) := fun v ↦ ⟨d v, hd_lt v⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦ hd_inj (congrArg Fin.val hxy)
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
    let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective f hf_bij
    have he_val : ∀ v : V, (e v).1 = G.dist s v := fun _ ↦ rfl
    have hadj_of_step : ∀ a b : V, G.dist s a + 1 = G.dist s b → G.Adj a b := by
      intro a b hlt
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s b
      have hnp : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
      have hdw : G.dist s p.penultimate = G.dist s a := by
        have hlen := dist_getVert_eq_of_length_eq_dist hp (Nat.sub_le p.length 1)
        change G.dist s p.penultimate = p.length - 1 at hlen
        omega
      have hwa : p.penultimate = a := hd_inj hdw
      exact hwa ▸ p.adj_penultimate hnp
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    rw [pathGraph_adj, he_val u, he_val v]
    constructor
    · intro hstep
      rcases hstep with h | h
      · exact hadj_of_step u v h
      · exact (hadj_of_step v u h).symm
    · intro hadj
      rcases Adj.diff_dist_adj (G := G) (u := s) hadj with h0 | h1 | h2
      · exact (hadj.ne (hd_inj h0.symm)).elim
      · exact Or.inl h1.symm
      · have hne : G.dist s u ≠ G.dist s v := fun h ↦ hadj.ne (hd_inj h)
        right
        omega
  · rintro ⟨e⟩
    exact e.metricDim_eq.trans (metricDim_pathGraph hcard)

/-- A finite connected graph on `n ≥ 2` vertices has metric dimension `n - 1` if and only if it is
complete (`G = ⊤`). -/
theorem metricDim_eq_card_sub_one_iff_eq_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.metricDim = Fintype.card V - 1 ↔ G = ⊤ := by
  constructor
  · intro hdim
    by_contra hntop
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hnt : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
    have hd_pos : 1 ≤ G.diam := Nat.pos_of_ne_zero (diam_ne_zero_of_ediam_ne_top hnt)
    have hd_ne1 : G.diam ≠ 1 := fun h1 ↦ hntop (diam_eq_one.mp h1)
    have hd_ge2 : 2 ≤ G.diam := by omega
    have hle := (metricDim_bounds_of_diam hconn hcard).2
    omega
  · rintro rfl
    exact metricDim_top

/-- Combined characterization of `G.metricDim = 1` and `G.metricDim = Fintype.card V - 1` for
finite connected graphs on at least `2` vertices. -/
theorem metricDim_eq_one_and_card_sub_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (G.metricDim = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V))) ∧
      (G.metricDim = Fintype.card V - 1 ↔ G = ⊤) :=
  ⟨metricDim_eq_one_iff_iso_pathGraph hconn hcard,
    metricDim_eq_card_sub_one_iff_eq_top hconn hcard⟩

end GeneralBounds

/-! ### 2. Single-Block Threshold Graphs (`0^s 1^t`) -/

section OneBlock

private def finOneEquiv (a : ℕ) : (Σ i : Fin 1, Fin (![a] i)) ≃ Fin a where
  toFun p := Fin.cast (by rw [Fin.eq_zero p.1]; rfl) p.2
  invFun x := ⟨0, x⟩
  left_inv p := by
    rcases p with ⟨i, x⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rfl
  right_inv _ := rfl

private def blockOneIsoCompleteJoin (s t : ℕ) :
    blockThresholdGraph ![s] ![t] ≃g
      completeJoin (⊤ : SimpleGraph (Fin t)) (⊥ : SimpleGraph (Fin s)) where
  toEquiv := (Equiv.sumCongr (finOneEquiv s) (finOneEquiv t)).trans (Equiv.sumComm (Fin s) (Fin t))
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases y with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumComm_apply, Sum.map_inl,
        Sum.swap_inl, completeJoin_adj_inr, bot_adj]
      exact ⟨False.elim, not_blockThresholdGraph_adj_inl_inl ⟨i₁, a₁⟩ ⟨i₂, a₂⟩⟩
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumComm_apply, Sum.map_inl,
        Sum.map_inr, Sum.swap_inl, Sum.swap_inr, completeJoin_adj_inr_inl,
        blockThresholdGraph_adj_inl_inr, true_iff]
      exact Fin.le_of_eq (by rw [Fin.eq_zero i₁, Fin.eq_zero j₂])
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumComm_apply, Sum.map_inr,
        Sum.map_inl, Sum.swap_inr, Sum.swap_inl, completeJoin_adj_inl_inr,
        blockThresholdGraph_adj_inr_inl, true_iff]
      exact Fin.le_of_eq (by rw [Fin.eq_zero i₂, Fin.eq_zero j₁])
    · have hj1 : j₁ = 0 := Fin.eq_zero j₁
      have hj2 : j₂ = 0 := Fin.eq_zero j₂
      subst hj1; subst hj2
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumComm_apply, Sum.map_inr,
        Sum.swap_inr, completeJoin_adj_inl, top_adj, blockThresholdGraph_adj_inr_inr]
      exact (finOneEquiv t).injective.ne_iff

/-- Metric dimension of a 1-block creation threshold graph `0^s 1^t` when `1 < s` and `1 ≤ t`. -/
theorem metricDim_creationThresholdGraph_one_block {s t : ℕ} (hs : 1 < s) (ht : 1 ≤ t) :
    (creationThresholdGraph (blockBinaryString ![s] ![t])).metricDim = s + t - 2 := by
  rw [(creationThresholdGraphBlockIso ![s] ![t]).metricDim_eq,
    (blockOneIsoCompleteJoin s t).metricDim_eq,
    metricDim_completeJoin_top_bot_eq ht (by omega)]
  omega

/-- Metric dimension of a 1-block creation threshold graph `0^1 1^t` (`1 ≤ t`), which is a
complete graph on `1 + t` vertices. -/
theorem metricDim_creationThresholdGraph_one_block_s_one {t : ℕ} (ht : 1 ≤ t) :
    (creationThresholdGraph (blockBinaryString ![1] ![t])).metricDim = t := by
  have htop : blockThresholdGraph ![1] ![t] = ⊤ := by
    ext x y
    rcases x with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases y with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
    · have hi1 : i₁ = 0 := Fin.eq_zero i₁
      have hi2 : i₂ = 0 := Fin.eq_zero i₂
      subst hi1; subst hi2
      have ha : a₁ = a₂ := Fin.ext (by
        have h1 : a₁.1 < 1 := a₁.isLt
        have h2 : a₂.1 < 1 := a₂.isLt
        omega)
      subst ha
      simp only [top_adj, ne_eq, not_true_eq_false, iff_false]
      exact not_blockThresholdGraph_adj_inl_inl ⟨0, a₁⟩ ⟨0, a₁⟩
    · simp only [blockThresholdGraph_adj_inl_inr, top_adj, ne_eq, reduceCtorEq,
        not_false_eq_true, iff_true]
      exact Fin.le_of_eq (by rw [Fin.eq_zero i₁, Fin.eq_zero j₂])
    · simp only [blockThresholdGraph_adj_inr_inl, top_adj, ne_eq, reduceCtorEq,
        not_false_eq_true, iff_true]
      exact Fin.le_of_eq (by rw [Fin.eq_zero i₂, Fin.eq_zero j₁])
    · simp [blockThresholdGraph_adj_inr_inr, top_adj]
  have hconn : (blockThresholdGraph ![1] ![t]).Connected :=
    blockThresholdGraph_connected (by decide) fun i ↦ by fin_cases i; exact ht
  have hcard : 2 ≤ Fintype.card (DoubleNestedVert ![1] ![t]) := by
    rw [card_doubleNestedVert]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    omega
  have hdim := (metricDim_eq_card_sub_one_iff_eq_top hconn hcard).mpr htop
  rw [(creationThresholdGraphBlockIso ![1] ![t]).metricDim_eq, hdim, card_doubleNestedVert]
  simp

end OneBlock

/-! ### 3. Two-Block Threshold Graphs (`0^{s₁} 1^{t₁} 0^{s₂} 1^{t₂}`) and Sharp Repair -/

section TwoBlock

private abbrev BlockTwoVert (s₁ s₂ t₁ t₂ : ℕ) : Type :=
  (Fin s₁ ⊕ Fin s₂) ⊕ (Fin t₁ ⊕ Fin t₂)

private def blockTwoGraph (s₁ s₂ t₁ t₂ : ℕ) : SimpleGraph (BlockTwoVert s₁ s₂ t₁ t₂) where
  Adj
    | .inl _, .inl _ => False
    | .inl (.inl _), .inr _ => True
    | .inl (.inr _), .inr (.inl _) => False
    | .inl (.inr _), .inr (.inr _) => True
    | .inr _, .inl (.inl _) => True
    | .inr (.inl _), .inl (.inr _) => False
    | .inr (.inr _), .inl (.inr _) => True
    | .inr w₁, .inr w₂ => w₁ ≠ w₂
  symm := ⟨fun x y h ↦ by
    rcases x with (a | c) | (b | d) <;> rcases y with (a' | c') | (b' | d') <;>
      simp_all [ne_comm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with (a | c) | (b | d) <;> simp_all⟩

private def finTwoSumEquiv (a b : ℕ) :
    (Σ i : Fin 2, Fin (![a, b] i)) ≃ Fin a ⊕ Fin b where
  toFun
    | ⟨⟨0, _⟩, x⟩ => .inl x
    | ⟨⟨1, _⟩, y⟩ => .inr y
    | ⟨⟨_ + 2, h⟩, _⟩ => absurd h (by omega)
  invFun
    | .inl x => ⟨0, x⟩
    | .inr y => ⟨1, y⟩
  left_inv
    | ⟨⟨0, _⟩, _⟩ => rfl
    | ⟨⟨1, _⟩, _⟩ => rfl
    | ⟨⟨_ + 2, h⟩, _⟩ => absurd h (by omega)
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

private def blockThresholdTwoIso (s₁ s₂ t₁ t₂ : ℕ) :
    blockThresholdGraph ![s₁, s₂] ![t₁, t₂] ≃g blockTwoGraph s₁ s₂ t₁ t₂ :=
  Iso.symm {
    toEquiv := (Equiv.sumCongr (finTwoSumEquiv s₁ s₂) (finTwoSumEquiv t₁ t₂)).symm
    map_rel_iff' := fun {x y} ↦ by
      rcases x with (a | c) | (b | d) <;> rcases y with (a' | c') | (b' | d') <;>
        simp [blockTwoGraph, finTwoSumEquiv, Sigma.ext_iff] }

private lemma blockTwoGraph_connected {s₁ s₂ t₁ t₂ : ℕ} (ht₂ : 1 ≤ t₂) :
    (blockTwoGraph s₁ s₂ t₁ t₂).Connected := by
  let u₀ : BlockTwoVert s₁ s₂ t₁ t₂ := .inr (.inr ⟨0, ht₂⟩)
  refine Connected.of_isUniversal (v := u₀) fun w hw ↦ ?_
  rcases w with (a | c) | (b | d)
  · trivial
  · trivial
  · simp [u₀, blockTwoGraph]
  · exact fun h ↦ hw (congrArg Sum.inr h)

private lemma blockTwoGraph_dist_eq_one_of_adj {s₁ s₂ t₁ t₂ : ℕ}
    {x y : BlockTwoVert s₁ s₂ t₁ t₂} (hadj : (blockTwoGraph s₁ s₂ t₁ t₂).Adj x y) :
    (blockTwoGraph s₁ s₂ t₁ t₂).dist x y = 1 :=
  dist_eq_one_iff_adj.mpr hadj

private lemma blockTwoGraph_dist_eq_two_of_not_adj {s₁ s₂ t₁ t₂ : ℕ} (ht₂ : 1 ≤ t₂)
    {x y : BlockTwoVert s₁ s₂ t₁ t₂} (hxy : x ≠ y)
    (hnadj : ¬ (blockTwoGraph s₁ s₂ t₁ t₂).Adj x y) :
    (blockTwoGraph s₁ s₂ t₁ t₂).dist x y = 2 := by
  have hconn := blockTwoGraph_connected (s₁ := s₁) (s₂ := s₂) (t₁ := t₁) ht₂
  have hgt : 1 < (blockTwoGraph s₁ s₂ t₁ t₂).dist x y :=
    hconn.one_lt_dist_of_ne_of_not_adj hxy hnadj
  let u₀ : BlockTwoVert s₁ s₂ t₁ t₂ := .inr (.inr ⟨0, ht₂⟩)
  have hxu : (blockTwoGraph s₁ s₂ t₁ t₂).Adj x u₀ := by
    rcases x with (a | c) | (b | d)
    · trivial
    · trivial
    · simp [u₀, blockTwoGraph]
    · intro h
      have hd : d = ⟨0, ht₂⟩ := Sum.inr.inj h
      subst hd
      rcases y with (a' | c') | (b' | d')
      · exact hnadj trivial
      · exact hnadj trivial
      · exact hnadj (by simp [blockTwoGraph])
      · exact hnadj (by simp only [blockTwoGraph, ne_eq]; intro h'; exact hxy (congrArg Sum.inr h'))
  have huy : (blockTwoGraph s₁ s₂ t₁ t₂).Adj u₀ y := by
    rcases y with (a' | c') | (b' | d')
    · trivial
    · trivial
    · simp [u₀, blockTwoGraph]
    · intro h
      have hd : d' = ⟨0, ht₂⟩ := (Sum.inr.inj h).symm
      subst hd
      rcases x with (a | c) | (b | d)
      · exact hnadj trivial
      · exact hnadj trivial
      · exact hnadj (by simp [blockTwoGraph])
      · exact hnadj (by simp only [blockTwoGraph, ne_eq]; intro h'; exact hxy (congrArg Sum.inr h'))
  have hle : (blockTwoGraph s₁ s₂ t₁ t₂).dist x y ≤ 2 :=
    dist_le (Walk.cons hxu (Walk.cons huy .nil))
  omega

private lemma blockTwoGraph_dist_ne_of_adj_not_adj {s₁ s₂ t₁ t₂ : ℕ} (ht₂ : 1 ≤ t₂)
    {w x y : BlockTwoVert s₁ s₂ t₁ t₂} (hwx : w ≠ x) (hwy : w ≠ y)
    (hdiff : (blockTwoGraph s₁ s₂ t₁ t₂).Adj w x ↔ ¬ (blockTwoGraph s₁ s₂ t₁ t₂).Adj w y) :
    (blockTwoGraph s₁ s₂ t₁ t₂).dist w x ≠ (blockTwoGraph s₁ s₂ t₁ t₂).dist w y := by
  by_cases h1 : (blockTwoGraph s₁ s₂ t₁ t₂).Adj w x
  · have h2 : ¬ (blockTwoGraph s₁ s₂ t₁ t₂).Adj w y := hdiff.mp h1
    rw [blockTwoGraph_dist_eq_one_of_adj h1, blockTwoGraph_dist_eq_two_of_not_adj ht₂ hwy h2]
    omega
  · have h2 : (blockTwoGraph s₁ s₂ t₁ t₂).Adj w y := not_not.mp fun hn ↦ h1 (hdiff.mpr hn)
    rw [blockTwoGraph_dist_eq_two_of_not_adj ht₂ hwx h1, blockTwoGraph_dist_eq_one_of_adj h2]
    omega

private lemma blockTwoGraph_isMetricGenerator_sdiff {s₁ s₂ t₁ t₂ : ℕ} (ht₂ : 1 ≤ t₂)
    {U : Finset (BlockTwoVert s₁ s₂ t₁ t₂)}
    (hres : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ∃ w ∈ (Finset.univ \ U : Finset (BlockTwoVert s₁ s₂ t₁ t₂)),
        ((blockTwoGraph s₁ s₂ t₁ t₂).Adj w x ↔ ¬ (blockTwoGraph s₁ s₂ t₁ t₂).Adj w y)) :
    (blockTwoGraph s₁ s₂ t₁ t₂).IsMetricGenerator
      ((Finset.univ \ U : Finset (BlockTwoVert s₁ s₂ t₁ t₂)) : Set (BlockTwoVert s₁ s₂ t₁ t₂)) := by
  have hconn := blockTwoGraph_connected (s₁ := s₁) (s₂ := s₂) (t₁ := t₁) ht₂
  rw [hconn.isMetricGenerator_iff_dist]
  intro x y hxy
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · obtain ⟨w, hw, hdiff⟩ := hres x hx y hy hxy
      have hwx : w ≠ x := fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ hx)
      have hwy : w ≠ y := fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ hy)
      exact ⟨w, hw, blockTwoGraph_dist_ne_of_adj_not_adj ht₂ hwx hwy hdiff⟩
    · exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩,
        by simp [(hconn.pos_dist_of_ne hxy.symm).ne.symm]⟩
  · exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩,
      by simp [(hconn.pos_dist_of_ne hxy).ne]⟩

private lemma blockTwoGraph_upper_bound {s₁ s₂ t₁ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) :
    (blockTwoGraph s₁ s₂ t₁ t₂).metricDim ≤
      s₁ + t₁ + s₂ + t₂ -
        (if 1 < s₁ ∧ 1 < t₁ ∧ 1 < s₂ then 4 else if s₁ = 1 ∧ s₂ = 1 then 2 else 3) := by
  let H := blockTwoGraph s₁ s₂ t₁ t₂
  let x₀ : BlockTwoVert s₁ s₂ t₁ t₂ := .inl (.inl ⟨0, hs₁⟩)
  let c₀ : BlockTwoVert s₁ s₂ t₁ t₂ := .inl (.inr ⟨0, hs₂⟩)
  let y₀ : BlockTwoVert s₁ s₂ t₁ t₂ := .inr (.inl ⟨0, ht₁⟩)
  let d₀ : BlockTwoVert s₁ s₂ t₁ t₂ := .inr (.inr ⟨0, ht₂⟩)
  have hcardV : Fintype.card (BlockTwoVert s₁ s₂ t₁ t₂) = s₁ + t₁ + s₂ + t₂ := by
    simp only [BlockTwoVert, Fintype.card_sum, Fintype.card_fin]
    omega
  have hfin : ∀ U : Finset (BlockTwoVert s₁ s₂ t₁ t₂),
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ w ∈ (Finset.univ \ U : Finset _),
        (H.Adj w x ↔ ¬ H.Adj w y)) →
      H.metricDim ≤ s₁ + t₁ + s₂ + t₂ - U.card := by
    intro U hres
    have hgen := blockTwoGraph_isMetricGenerator_sdiff ht₂ hres
    have hsum : (Finset.univ \ U : Finset _).card + U.card =
        Fintype.card (BlockTwoVert s₁ s₂ t₁ t₂) := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (by omega)
  by_cases h4 : 1 < s₁ ∧ 1 < t₁ ∧ 1 < s₂
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h h4).elim)]
    let U : Finset (BlockTwoVert s₁ s₂ t₁ t₂) := {x₀, c₀, y₀, d₀}
    have hUcard : U.card = 4 := by
      have hxc : x₀ ∉ ({c₀, y₀, d₀} : Finset _) := by simp [x₀, c₀, y₀, d₀]
      have hcy : c₀ ∉ ({y₀, d₀} : Finset _) := by simp [c₀, y₀, d₀]
      have hyd : y₀ ≠ d₀ := by simp [y₀, d₀]
      simp [U, Finset.card_insert_of_notMem, hxc, hcy, Finset.card_pair hyd]
    refine (hfin U ?_).trans_eq (by omega)
    let x₁ : BlockTwoVert s₁ s₂ t₁ t₂ := .inl (.inl ⟨1, h4.1⟩)
    let y₁ : BlockTwoVert s₁ s₂ t₁ t₂ := .inr (.inl ⟨1, h4.2.1⟩)
    let c₁ : BlockTwoVert s₁ s₂ t₁ t₂ := .inl (.inr ⟨1, h4.2.2⟩)
    have hx₁S : x₁ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, by simp [U, x₁, x₀, c₀, y₀, d₀, Fin.ext_iff]⟩
    have hy₁S : y₁ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, by simp [U, y₁, x₀, c₀, y₀, d₀, Fin.ext_iff]⟩
    have hc₁S : c₁ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, by simp [U, c₁, x₀, c₀, y₀, d₀, Fin.ext_iff]⟩
    intro x hx y hy hxy
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact ⟨y₁, hy₁S, by simp [H, y₁, x₀, c₀, blockTwoGraph]⟩
    · exact ⟨x₁, hx₁S, by simp [H, x₁, x₀, y₀, blockTwoGraph]⟩
    · exact ⟨x₁, hx₁S, by simp [H, x₁, x₀, d₀, blockTwoGraph]⟩
    · exact ⟨y₁, hy₁S, by simp [H, y₁, c₀, x₀, blockTwoGraph]⟩
    · exact (hxy rfl).elim
    · exact ⟨y₁, hy₁S, by simp [H, y₁, c₀, y₀, blockTwoGraph]⟩
    · exact ⟨y₁, hy₁S, by simp [H, y₁, c₀, d₀, blockTwoGraph]⟩
    · exact ⟨x₁, hx₁S, by simp [H, x₁, y₀, x₀, blockTwoGraph]⟩
    · exact ⟨y₁, hy₁S, by simp [H, y₁, y₀, c₀, blockTwoGraph]⟩
    · exact (hxy rfl).elim
    · exact ⟨c₁, hc₁S, by simp [H, c₁, y₀, d₀, blockTwoGraph]⟩
    · exact ⟨x₁, hx₁S, by simp [H, x₁, d₀, x₀, blockTwoGraph]⟩
    · exact ⟨y₁, hy₁S, by simp [H, y₁, d₀, c₀, blockTwoGraph]⟩
    · exact ⟨c₁, hc₁S, by simp [H, c₁, d₀, y₀, blockTwoGraph]⟩
    · exact (hxy rfl).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h4 h).elim)]
    by_cases h2 : s₁ = 1 ∧ s₂ = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
      let U : Finset (BlockTwoVert s₁ s₂ t₁ t₂) := {x₀, c₀}
      have hUcard : U.card = 2 := Finset.card_pair (by simp [x₀, c₀])
      refine (hfin U ?_).trans_eq (by omega)
      have hy₀S : y₀ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, by simp [U, y₀, x₀, c₀]⟩
      intro x hx y hy hxy
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨y₀, hy₀S, by simp [H, y₀, x₀, c₀, blockTwoGraph]⟩
      · exact ⟨y₀, hy₀S, by simp [H, y₀, c₀, x₀, blockTwoGraph]⟩
      · exact (hxy rfl).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
      by_cases hs₁_gt : 1 < s₁
      · by_cases ht₁_gt : 1 < t₁
        · let U : Finset (BlockTwoVert s₁ s₂ t₁ t₂) := {x₀, c₀, y₀}
          have hUcard : U.card = 3 := by
            have hxc : x₀ ∉ ({c₀, y₀} : Finset _) := by simp [x₀, c₀, y₀]
            have hcy : c₀ ≠ y₀ := by simp [c₀, y₀]
            simp [U, Finset.card_insert_of_notMem, hxc, Finset.card_pair hcy]
          refine (hfin U ?_).trans_eq (by omega)
          let x₁ : BlockTwoVert s₁ s₂ t₁ t₂ := .inl (.inl ⟨1, hs₁_gt⟩)
          let y₁ : BlockTwoVert s₁ s₂ t₁ t₂ := .inr (.inl ⟨1, ht₁_gt⟩)
          have hx₁S : x₁ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simp [U, x₁, x₀, c₀, y₀, Fin.ext_iff]⟩
          have hy₁S : y₁ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simp [U, y₁, x₀, c₀, y₀, Fin.ext_iff]⟩
          intro x hx y hy hxy
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact ⟨y₁, hy₁S, by simp [H, y₁, x₀, c₀, blockTwoGraph]⟩
          · exact ⟨x₁, hx₁S, by simp [H, x₁, x₀, y₀, blockTwoGraph]⟩
          · exact ⟨y₁, hy₁S, by simp [H, y₁, c₀, x₀, blockTwoGraph]⟩
          · exact (hxy rfl).elim
          · exact ⟨y₁, hy₁S, by simp [H, y₁, c₀, y₀, blockTwoGraph]⟩
          · exact ⟨x₁, hx₁S, by simp [H, x₁, y₀, x₀, blockTwoGraph]⟩
          · exact ⟨y₁, hy₁S, by simp [H, y₁, y₀, c₀, blockTwoGraph]⟩
          · exact (hxy rfl).elim
        · let U : Finset (BlockTwoVert s₁ s₂ t₁ t₂) := {x₀, c₀, d₀}
          have hUcard : U.card = 3 := by
            have hxc : x₀ ∉ ({c₀, d₀} : Finset _) := by simp [x₀, c₀, d₀]
            have hcd : c₀ ≠ d₀ := by simp [c₀, d₀]
            simp [U, Finset.card_insert_of_notMem, hxc, Finset.card_pair hcd]
          refine (hfin U ?_).trans_eq (by omega)
          let x₁ : BlockTwoVert s₁ s₂ t₁ t₂ := .inl (.inl ⟨1, hs₁_gt⟩)
          have hx₁S : x₁ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simp [U, x₁, x₀, c₀, d₀, Fin.ext_iff]⟩
          have hy₀S : y₀ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simp [U, y₀, x₀, c₀, d₀]⟩
          intro x hx y hy hxy
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact ⟨y₀, hy₀S, by simp [H, y₀, x₀, c₀, blockTwoGraph]⟩
          · exact ⟨x₁, hx₁S, by simp [H, x₁, x₀, d₀, blockTwoGraph]⟩
          · exact ⟨y₀, hy₀S, by simp [H, y₀, c₀, x₀, blockTwoGraph]⟩
          · exact (hxy rfl).elim
          · exact ⟨y₀, hy₀S, by simp [H, y₀, c₀, d₀, blockTwoGraph]⟩
          · exact ⟨x₁, hx₁S, by simp [H, x₁, d₀, x₀, blockTwoGraph]⟩
          · exact ⟨y₀, hy₀S, by simp [H, y₀, d₀, c₀, blockTwoGraph]⟩
          · exact (hxy rfl).elim
      · have hs₂_gt : 1 < s₂ := by omega
        by_cases ht₁_gt : 1 < t₁
        · let U : Finset (BlockTwoVert s₁ s₂ t₁ t₂) := {c₀, y₀, d₀}
          have hUcard : U.card = 3 := by
            have hcy : c₀ ∉ ({y₀, d₀} : Finset _) := by simp [c₀, y₀, d₀]
            have hyd : y₀ ≠ d₀ := by simp [y₀, d₀]
            simp [U, Finset.card_insert_of_notMem, hcy, Finset.card_pair hyd]
          refine (hfin U ?_).trans_eq (by omega)
          let y₁ : BlockTwoVert s₁ s₂ t₁ t₂ := .inr (.inl ⟨1, ht₁_gt⟩)
          let c₁ : BlockTwoVert s₁ s₂ t₁ t₂ := .inl (.inr ⟨1, hs₂_gt⟩)
          have hy₁S : y₁ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simp [U, y₁, c₀, y₀, d₀, Fin.ext_iff]⟩
          have hc₁S : c₁ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simp [U, c₁, c₀, y₀, d₀, Fin.ext_iff]⟩
          intro x hx y hy hxy
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact ⟨y₁, hy₁S, by simp [H, y₁, c₀, y₀, blockTwoGraph]⟩
          · exact ⟨y₁, hy₁S, by simp [H, y₁, c₀, d₀, blockTwoGraph]⟩
          · exact ⟨y₁, hy₁S, by simp [H, y₁, y₀, c₀, blockTwoGraph]⟩
          · exact (hxy rfl).elim
          · exact ⟨c₁, hc₁S, by simp [H, c₁, y₀, d₀, blockTwoGraph]⟩
          · exact ⟨y₁, hy₁S, by simp [H, y₁, d₀, c₀, blockTwoGraph]⟩
          · exact ⟨c₁, hc₁S, by simp [H, c₁, d₀, y₀, blockTwoGraph]⟩
          · exact (hxy rfl).elim
        · let U : Finset (BlockTwoVert s₁ s₂ t₁ t₂) := {x₀, c₀, d₀}
          have hUcard : U.card = 3 := by
            have hxc : x₀ ∉ ({c₀, d₀} : Finset _) := by simp [x₀, c₀, d₀]
            have hcd : c₀ ≠ d₀ := by simp [c₀, d₀]
            simp [U, Finset.card_insert_of_notMem, hxc, Finset.card_pair hcd]
          refine (hfin U ?_).trans_eq (by omega)
          let c₁ : BlockTwoVert s₁ s₂ t₁ t₂ := .inl (.inr ⟨1, hs₂_gt⟩)
          have hc₁S : c₁ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simp [U, c₁, x₀, c₀, d₀, Fin.ext_iff]⟩
          have hy₀S : y₀ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simp [U, y₀, x₀, c₀, d₀]⟩
          intro x hx y hy hxy
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact ⟨y₀, hy₀S, by simp [H, y₀, x₀, c₀, blockTwoGraph]⟩
          · exact ⟨c₁, hc₁S, by simp [H, c₁, x₀, d₀, blockTwoGraph]⟩
          · exact ⟨y₀, hy₀S, by simp [H, y₀, c₀, x₀, blockTwoGraph]⟩
          · exact (hxy rfl).elim
          · exact ⟨y₀, hy₀S, by simp [H, y₀, c₀, d₀, blockTwoGraph]⟩
          · exact ⟨c₁, hc₁S, by simp [H, c₁, d₀, x₀, blockTwoGraph]⟩
          · exact ⟨y₀, hy₀S, by simp [H, y₀, d₀, c₀, blockTwoGraph]⟩
          · exact (hxy rfl).elim

private lemma blockTwoGraph_card_sdiff_inter_le_one {s₁ s₂ t₁ t₂ : ℕ}
    {S A : Finset (BlockTwoVert s₁ s₂ t₁ t₂)}
    (hS : (blockTwoGraph s₁ s₂ t₁ t₂).IsMetricGenerator (S : Set (BlockTwoVert s₁ s₂ t₁ t₂)))
    (hA : (A : Set (BlockTwoVert s₁ s₂ t₁ t₂)).Pairwise
      (fun u v ↦ ∀ w : BlockTwoVert s₁ s₂ t₁ t₂, w ≠ u → w ≠ v →
        ((blockTwoGraph s₁ s₂ t₁ t₂).Adj u w ↔ (blockTwoGraph s₁ s₂ t₁ t₂).Adj v w))) :
    ((Finset.univ \ S : Finset _) ∩ A).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  rw [Finset.mem_inter, Finset.mem_sdiff] at hx hy
  rcases mem_or_mem_of_isMetricGenerator_of_forall_adj_iff hS hne (hA hx.2 hy.2 hne) with
    hxS | hyS
  · exact hx.1.2 hxS
  · exact hy.1.2 hyS

private lemma blockTwoGraph_lower_bound {s₁ s₂ t₁ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) :
    s₁ + t₁ + s₂ + t₂ -
        (if 1 < s₁ ∧ 1 < t₁ ∧ 1 < s₂ then 4 else if s₁ = 1 ∧ s₂ = 1 then 2 else 3) ≤
      (blockTwoGraph s₁ s₂ t₁ t₂).metricDim := by
  classical
  let H := blockTwoGraph s₁ s₂ t₁ t₂
  obtain ⟨S, hScard, hS⟩ := H.exists_finset_card_eq_metricDim
  let U := Finset.univ \ S
  let I₁ : Finset (BlockTwoVert s₁ s₂ t₁ t₂) :=
    Finset.univ.image fun a : Fin s₁ ↦ (.inl (.inl a) : BlockTwoVert s₁ s₂ t₁ t₂)
  let I₂ : Finset (BlockTwoVert s₁ s₂ t₁ t₂) :=
    Finset.univ.image fun c : Fin s₂ ↦ (.inl (.inr c) : BlockTwoVert s₁ s₂ t₁ t₂)
  let J₁ : Finset (BlockTwoVert s₁ s₂ t₁ t₂) :=
    Finset.univ.image fun b : Fin t₁ ↦ (.inr (.inl b) : BlockTwoVert s₁ s₂ t₁ t₂)
  let J₂ : Finset (BlockTwoVert s₁ s₂ t₁ t₂) :=
    Finset.univ.image fun d : Fin t₂ ↦ (.inr (.inr d) : BlockTwoVert s₁ s₂ t₁ t₂)
  have hle_I₁ : (U ∩ I₁).card ≤ 1 := by
    refine blockTwoGraph_card_sdiff_inter_le_one hS ?_
    intro x hx y hy _ w _ _
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨a', _, rfl⟩ := hy
    rcases w with (aw | cw) | (bw | dw) <;> simp [blockTwoGraph]
  have hle_I₂ : (U ∩ I₂).card ≤ 1 := by
    refine blockTwoGraph_card_sdiff_inter_le_one hS ?_
    intro x hx y hy _ w _ _
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨c, _, rfl⟩ := hx
    obtain ⟨c', _, rfl⟩ := hy
    rcases w with (aw | cw) | (bw | dw) <;> simp [blockTwoGraph]
  have hle_J₁ : (U ∩ J₁).card ≤ 1 := by
    refine blockTwoGraph_card_sdiff_inter_le_one hS ?_
    intro x hx y hy _ w hwx hwy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨b, _, rfl⟩ := hx
    obtain ⟨b', _, rfl⟩ := hy
    rcases w with (aw | cw) | (bw | dw)
    · simp [blockTwoGraph]
    · simp [blockTwoGraph]
    · have h1 : b ≠ bw := fun h ↦ hwx (by subst h; rfl)
      have h2 : b' ≠ bw := fun h ↦ hwy (by subst h; rfl)
      simp [blockTwoGraph, h1, h2]
    · simp [blockTwoGraph]
  have hle_J₂ : (U ∩ J₂).card ≤ 1 := by
    refine blockTwoGraph_card_sdiff_inter_le_one hS ?_
    intro x hx y hy _ w hwx hwy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨d, _, rfl⟩ := hx
    obtain ⟨d', _, rfl⟩ := hy
    rcases w with (aw | cw) | (bw | dw)
    · simp [blockTwoGraph]
    · simp [blockTwoGraph]
    · simp [blockTwoGraph]
    · have h1 : d ≠ dw := fun h ↦ hwx (by subst h; rfl)
      have h2 : d' ≠ dw := fun h ↦ hwy (by subst h; rfl)
      simp [blockTwoGraph, h1, h2]
  have hU_sub : U ⊆ (U ∩ I₁) ∪ (U ∩ I₂) ∪ ((U ∩ J₁) ∪ (U ∩ J₂)) := fun x hx ↦ by
    rcases x with (a | c) | (b | d)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩⟩))
  have hU_le_sum : U.card ≤
      (U ∩ I₁).card + (U ∩ I₂).card + ((U ∩ J₁).card + (U ∩ J₂).card) :=
    (Finset.card_le_card hU_sub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have hconn := blockTwoGraph_connected (s₁ := s₁) (s₂ := s₂) (t₁ := t₁) ht₂
  have hsep_I₁_J₁ : (U ∩ I₁).Nonempty → (U ∩ J₁).Nonempty → 1 < s₁ := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image] at hx hy
    have hxS := hx.1.2
    have hyS := hy.1.2
    obtain ⟨a, _, rfl⟩ := hx.2
    obtain ⟨b', _, rfl⟩ := hy.2
    have hxy : (Sum.inl (.inl a) : BlockTwoVert s₁ s₂ t₁ t₂) ≠ .inr (.inl b') := by simp
    obtain ⟨w, hwS, hdiff⟩ := (hconn.isMetricGenerator_iff_dist (S : Set _)).mp hS hxy
    have hwx : w ≠ .inl (.inl a) := fun h ↦ hxS (h ▸ hwS)
    have hwy : w ≠ .inr (.inl b') := fun h ↦ hyS (h ▸ hwS)
    have hdist : H.dist w (.inl (.inl a)) ≠ H.dist w (.inr (.inl b')) := hdiff
    rcases w with (aw | cw) | (bw | dw)
    · have ha : aw ≠ a := fun h ↦ hwx (by subst h; rfl)
      have ha' : (aw : ℕ) ≠ a := fun h ↦ ha (Fin.ext h)
      omega
    · have h1 : ¬ H.Adj (.inl (.inr cw)) (.inl (.inl a)) := id
      have h2 : ¬ H.Adj (.inl (.inr cw)) (.inr (.inl b')) := id
      rw [blockTwoGraph_dist_eq_two_of_not_adj ht₂ hwx h1,
        blockTwoGraph_dist_eq_two_of_not_adj ht₂ hwy h2] at hdist
      exact (hdist rfl).elim
    · have h1 : H.Adj (.inr (.inl bw)) (.inl (.inl a)) := trivial
      have h2 : H.Adj (.inr (.inl bw)) (.inr (.inl b')) := by
        simp only [H, blockTwoGraph, ne_eq, Sum.inl.injEq]
        exact fun h ↦ hwy (by subst h; rfl)
      rw [blockTwoGraph_dist_eq_one_of_adj h1, blockTwoGraph_dist_eq_one_of_adj h2] at hdist
      exact (hdist rfl).elim
    · have h1 : H.Adj (.inr (.inr dw)) (.inl (.inl a)) := trivial
      have h2 : H.Adj (.inr (.inr dw)) (.inr (.inl b')) := by simp [H, blockTwoGraph]
      rw [blockTwoGraph_dist_eq_one_of_adj h1, blockTwoGraph_dist_eq_one_of_adj h2] at hdist
      exact (hdist rfl).elim
  have hsep_I₁_I₂ : (U ∩ I₁).Nonempty → (U ∩ I₂).Nonempty →
      ∃ b : Fin t₁, (Sum.inr (.inl b) : BlockTwoVert s₁ s₂ t₁ t₂) ∈ S := by
    rintro ⟨x, hx⟩ ⟨z, hz⟩
    rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image] at hx hz
    have hxS := hx.1.2
    have hzS := hz.1.2
    obtain ⟨a, _, rfl⟩ := hx.2
    obtain ⟨c', _, rfl⟩ := hz.2
    have hxz : (Sum.inl (.inl a) : BlockTwoVert s₁ s₂ t₁ t₂) ≠ .inl (.inr c') := by simp
    obtain ⟨w, hwS, hdiff⟩ := (hconn.isMetricGenerator_iff_dist (S : Set _)).mp hS hxz
    have hwx : w ≠ .inl (.inl a) := fun h ↦ hxS (h ▸ hwS)
    have hwz : w ≠ .inl (.inr c') := fun h ↦ hzS (h ▸ hwS)
    have hdist : H.dist w (.inl (.inl a)) ≠ H.dist w (.inl (.inr c')) := hdiff
    rcases w with (aw | cw) | (bw | dw)
    · have h1 : ¬ H.Adj (.inl (.inl aw)) (.inl (.inl a)) := id
      have h2 : ¬ H.Adj (.inl (.inl aw)) (.inl (.inr c')) := id
      rw [blockTwoGraph_dist_eq_two_of_not_adj ht₂ hwx h1,
        blockTwoGraph_dist_eq_two_of_not_adj ht₂ hwz h2] at hdist
      exact (hdist rfl).elim
    · have h1 : ¬ H.Adj (.inl (.inr cw)) (.inl (.inl a)) := id
      have h2 : ¬ H.Adj (.inl (.inr cw)) (.inl (.inr c')) := id
      rw [blockTwoGraph_dist_eq_two_of_not_adj ht₂ hwx h1,
        blockTwoGraph_dist_eq_two_of_not_adj ht₂ hwz h2] at hdist
      exact (hdist rfl).elim
    · exact ⟨bw, hwS⟩
    · have h1 : H.Adj (.inr (.inr dw)) (.inl (.inl a)) := trivial
      have h2 : H.Adj (.inr (.inr dw)) (.inl (.inr c')) := trivial
      rw [blockTwoGraph_dist_eq_one_of_adj h1, blockTwoGraph_dist_eq_one_of_adj h2] at hdist
      exact (hdist rfl).elim
  have hsep_J₁_J₂ : (U ∩ J₁).Nonempty → (U ∩ J₂).Nonempty →
      ∃ c : Fin s₂, (Sum.inl (.inr c) : BlockTwoVert s₁ s₂ t₁ t₂) ∈ S := by
    rintro ⟨y, hy⟩ ⟨u, hu⟩
    rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image] at hy hu
    have hyS := hy.1.2
    have huS := hu.1.2
    obtain ⟨b, _, rfl⟩ := hy.2
    obtain ⟨d', _, rfl⟩ := hu.2
    have hyu : (Sum.inr (.inl b) : BlockTwoVert s₁ s₂ t₁ t₂) ≠ .inr (.inr d') := by simp
    obtain ⟨w, hwS, hdiff⟩ := (hconn.isMetricGenerator_iff_dist (S : Set _)).mp hS hyu
    have hwy : w ≠ .inr (.inl b) := fun h ↦ hyS (h ▸ hwS)
    have hwu : w ≠ .inr (.inr d') := fun h ↦ huS (h ▸ hwS)
    have hdist : H.dist w (.inr (.inl b)) ≠ H.dist w (.inr (.inr d')) := hdiff
    rcases w with (aw | cw) | (bw | dw)
    · have h1 : H.Adj (.inl (.inl aw)) (.inr (.inl b)) := trivial
      have h2 : H.Adj (.inl (.inl aw)) (.inr (.inr d')) := trivial
      rw [blockTwoGraph_dist_eq_one_of_adj h1, blockTwoGraph_dist_eq_one_of_adj h2] at hdist
      exact (hdist rfl).elim
    · exact ⟨cw, hwS⟩
    · have h1 : H.Adj (.inr (.inl bw)) (.inr (.inl b)) := by
        simp only [H, blockTwoGraph, ne_eq, Sum.inl.injEq]
        exact fun h ↦ hwy (by subst h; rfl)
      have h2 : H.Adj (.inr (.inl bw)) (.inr (.inr d')) := by simp [H, blockTwoGraph]
      rw [blockTwoGraph_dist_eq_one_of_adj h1, blockTwoGraph_dist_eq_one_of_adj h2] at hdist
      exact (hdist rfl).elim
    · have h1 : H.Adj (.inr (.inr dw)) (.inr (.inl b)) := by simp [H, blockTwoGraph]
      have h2 : H.Adj (.inr (.inr dw)) (.inr (.inr d')) := by
        simp only [H, blockTwoGraph, ne_eq, Sum.inr.injEq]
        exact fun h ↦ hwu (by subst h; rfl)
      rw [blockTwoGraph_dist_eq_one_of_adj h1, blockTwoGraph_dist_eq_one_of_adj h2] at hdist
      exact (hdist rfl).elim
  have hsep_I₁_J₂ : (U ∩ I₁).Nonempty → (U ∩ J₂).Nonempty →
      (∃ a : Fin s₁, (Sum.inl (.inl a) : BlockTwoVert s₁ s₂ t₁ t₂) ∈ S) ∨
      (∃ c : Fin s₂, (Sum.inl (.inr c) : BlockTwoVert s₁ s₂ t₁ t₂) ∈ S) := by
    rintro ⟨x, hx⟩ ⟨u, hu⟩
    rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image] at hx hu
    have hxS := hx.1.2
    have huS := hu.1.2
    obtain ⟨a, _, rfl⟩ := hx.2
    obtain ⟨d', _, rfl⟩ := hu.2
    have hxu : (Sum.inl (.inl a) : BlockTwoVert s₁ s₂ t₁ t₂) ≠ .inr (.inr d') := by simp
    obtain ⟨w, hwS, hdiff⟩ := (hconn.isMetricGenerator_iff_dist (S : Set _)).mp hS hxu
    have hwx : w ≠ .inl (.inl a) := fun h ↦ hxS (h ▸ hwS)
    have hwu : w ≠ .inr (.inr d') := fun h ↦ huS (h ▸ hwS)
    have hdist : H.dist w (.inl (.inl a)) ≠ H.dist w (.inr (.inr d')) := hdiff
    rcases w with (aw | cw) | (bw | dw)
    · exact Or.inl ⟨aw, hwS⟩
    · exact Or.inr ⟨cw, hwS⟩
    · have h1 : H.Adj (.inr (.inl bw)) (.inl (.inl a)) := trivial
      have h2 : H.Adj (.inr (.inl bw)) (.inr (.inr d')) := by simp [H, blockTwoGraph]
      rw [blockTwoGraph_dist_eq_one_of_adj h1, blockTwoGraph_dist_eq_one_of_adj h2] at hdist
      exact (hdist rfl).elim
    · have h1 : H.Adj (.inr (.inr dw)) (.inl (.inl a)) := trivial
      have h2 : H.Adj (.inr (.inr dw)) (.inr (.inr d')) := by
        simp only [H, blockTwoGraph, ne_eq, Sum.inr.injEq]
        exact fun h ↦ hwu (by subst h; rfl)
      rw [blockTwoGraph_dist_eq_one_of_adj h1, blockTwoGraph_dist_eq_one_of_adj h2] at hdist
      exact (hdist rfl).elim
  have hU_bound : U.card ≤
      if 1 < s₁ ∧ 1 < t₁ ∧ 1 < s₂ then 4 else if s₁ = 1 ∧ s₂ = 1 then 2 else 3 := by
    by_cases h4 : 1 < s₁ ∧ 1 < t₁ ∧ 1 < s₂
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h4).elim)]
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h4 h).elim)]
      by_cases h2 : s₁ = 1 ∧ s₂ = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
        by_cases hI₁ : (U ∩ I₁).Nonempty
        · have hJ₁_empty : (U ∩ J₁).card = 0 := by
            rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
            intro hJ₁
            have := hsep_I₁_J₁ hI₁ hJ₁
            omega
          have hI₂_J₂ : (U ∩ I₂).card + (U ∩ J₂).card ≤ 1 := by
            by_contra hgt
            have hI₂_ne : (U ∩ I₂).Nonempty := Finset.card_pos.mp (by omega)
            have hJ₂_ne : (U ∩ J₂).Nonempty := Finset.card_pos.mp (by omega)
            rcases hsep_I₁_J₂ hI₁ hJ₂_ne with ⟨a, haS⟩ | ⟨c, hcS⟩
            · obtain ⟨x, hx⟩ := hI₁
              rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image] at hx
              have hxS := hx.1.2
              obtain ⟨a', _, rfl⟩ := hx.2
              have haeq : a = a' := Fin.ext (by have := a.isLt; have := a'.isLt; omega)
              exact hxS (haeq ▸ haS)
            · obtain ⟨z, hz⟩ := hI₂_ne
              rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image] at hz
              have hzS := hz.1.2
              obtain ⟨c', _, rfl⟩ := hz.2
              have hceq : c = c' := Fin.ext (by have := c.isLt; have := c'.isLt; omega)
              exact hzS (hceq ▸ hcS)
          omega
        · have hI₁_empty : (U ∩ I₁).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hI₁)
          have h_rest : (U ∩ I₂).card + (U ∩ J₁).card + (U ∩ J₂).card ≤ 2 := by
            by_contra hgt
            have hI₂_ne : (U ∩ I₂).Nonempty := Finset.card_pos.mp (by omega)
            have hJ₁_ne : (U ∩ J₁).Nonempty := Finset.card_pos.mp (by omega)
            have hJ₂_ne : (U ∩ J₂).Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨c, hcS⟩ := hsep_J₁_J₂ hJ₁_ne hJ₂_ne
            obtain ⟨z, hz⟩ := hI₂_ne
            rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image] at hz
            have hzS := hz.1.2
            obtain ⟨c', _, rfl⟩ := hz.2
            have hceq : c = c' := Fin.ext (by have := c.isLt; have := c'.isLt; omega)
            exact hzS (hceq ▸ hcS)
          omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
        by_contra hgt
        have hI₁_ne : (U ∩ I₁).Nonempty := Finset.card_pos.mp (by omega)
        have hI₂_ne : (U ∩ I₂).Nonempty := Finset.card_pos.mp (by omega)
        have hJ₁_ne : (U ∩ J₁).Nonempty := Finset.card_pos.mp (by omega)
        have hJ₂_ne : (U ∩ J₂).Nonempty := Finset.card_pos.mp (by omega)
        have hs₁_gt : 1 < s₁ := hsep_I₁_J₁ hI₁_ne hJ₁_ne
        have ht₁_gt : 1 < t₁ := by
          obtain ⟨b, hbS⟩ := hsep_I₁_I₂ hI₁_ne hI₂_ne
          obtain ⟨y, hy⟩ := hJ₁_ne
          rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image] at hy
          have hyS := hy.1.2
          obtain ⟨b', _, rfl⟩ := hy.2
          have hne : b ≠ b' := fun h ↦ hyS (h ▸ hbS)
          have hval : b.1 ≠ b'.1 := fun h ↦ hne (Fin.ext h)
          have := b.isLt; have := b'.isLt
          omega
        have hs₂_gt : 1 < s₂ := by
          obtain ⟨c, hcS⟩ := hsep_J₁_J₂ hJ₁_ne hJ₂_ne
          obtain ⟨z, hz⟩ := hI₂_ne
          rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image] at hz
          have hzS := hz.1.2
          obtain ⟨c', _, rfl⟩ := hz.2
          have hne : c ≠ c' := fun h ↦ hzS (h ▸ hcS)
          have hval : c.1 ≠ c'.1 := fun h ↦ hne (Fin.ext h)
          have := c.isLt; have := c'.isLt
          omega
        exact h4 ⟨hs₁_gt, ht₁_gt, hs₂_gt⟩
  have hsum : U.card + S.card = Fintype.card (BlockTwoVert s₁ s₂ t₁ t₂) := by
    dsimp only [U]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hcardV : Fintype.card (BlockTwoVert s₁ s₂ t₁ t₂) = s₁ + t₁ + s₂ + t₂ := by
    simp only [BlockTwoVert, Fintype.card_sum, Fintype.card_fin]
    omega
  rw [hcardV] at hsum
  rw [← hScard]
  split_ifs at hU_bound ⊢ <;> omega

/-- Exact metric dimension formula for a 2-block threshold graph `blockThresholdGraph ![s₁, s₂]
![t₁, t₂]` with positive block sizes. -/
theorem metricDim_blockThresholdGraph_two {s₁ s₂ t₁ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) :
    (blockThresholdGraph ![s₁, s₂] ![t₁, t₂]).metricDim = algAThresh ![s₁, s₂] ![t₁, t₂] := by
  have hdim : (blockTwoGraph s₁ s₂ t₁ t₂).metricDim =
      s₁ + t₁ + s₂ + t₂ -
        (if 1 < s₁ ∧ 1 < t₁ ∧ 1 < s₂ then 4 else if s₁ = 1 ∧ s₂ = 1 then 2 else 3) :=
    le_antisymm (blockTwoGraph_upper_bound hs₁ ht₁ hs₂ ht₂)
      (blockTwoGraph_lower_bound hs₁ ht₁ hs₂ ht₂)
  rw [(blockThresholdTwoIso s₁ s₂ t₁ t₂).metricDim_eq, hdim, algAThresh_two]
  split_ifs <;> omega

/-- Exact metric dimension formula for a 2-block creation threshold graph
`creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])` with positive block sizes. -/
theorem metricDim_creationThresholdGraph_two_block {s₁ s₂ t₁ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) :
    (creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).metricDim =
      algAThresh ![s₁, s₂] ![t₁, t₂] := by
  rw [(creationThresholdGraphBlockIso ![s₁, s₂] ![t₁, t₂]).metricDim_eq,
    metricDim_blockThresholdGraph_two hs₁ ht₁ hs₂ ht₂]

/-- Literal counterexample to clause `(i)` of the 2-block threshold metric dimension formula in
the paper: with `(s₁, t₁, s₂, t₂) = (1, 1, 2, 2)`, `G₁` is a star graph (`K₂`) with metric
dimension `1`, `1 < s₂`, and `1 < t₂`, yet `G₂` has metric dimension `3 ≠ 1 + (2 + 2 - 1)`. -/
theorem prop_x_i_literal_counterexample :
    1 < 2 ∧ 1 < 2 ∧
      Nonempty (creationThresholdGraph (blockBinaryString ![1] ![1]) ≃g starGraph (0 : Fin 2)) ∧
      (creationThresholdGraph (blockBinaryString ![1] ![1])).metricDim = 1 ∧
      (creationThresholdGraph (blockBinaryString ![1, 2] ![1, 2])).metricDim = 3 ∧
      (creationThresholdGraph (blockBinaryString ![1, 2] ![1, 2])).metricDim ≠
        (creationThresholdGraph (blockBinaryString ![1] ![1])).metricDim + (2 + 2 - 1) := by
  have hiso : creationThresholdGraph (blockBinaryString ![1] ![1]) ≃g starGraph (0 : Fin 2) := by
    have hseq : blockBinaryString ![1] ![1] = [false, true] := by decide
    rw [hseq]
    exact {
      toEquiv := Equiv.swap (0 : Fin 2) 1
      map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }
  have h1 : (creationThresholdGraph (blockBinaryString ![1] ![1])).metricDim = 1 :=
    metricDim_creationThresholdGraph_one_block_s_one (t := 1) le_rfl
  have h2 : (creationThresholdGraph (blockBinaryString ![1, 2] ![1, 2])).metricDim = 3 := by
    rw [metricDim_creationThresholdGraph_two_block (by decide) (by decide) (by decide) (by decide),
      algAThresh_two]
    decide
  refine ⟨by decide, by decide, ⟨hiso⟩, h1, h2, ?_⟩
  omega

/-- Literal counterexample to clause `(ii)` of the 2-block threshold metric dimension formula in
the paper: with `(s₁, t₁, s₂, t₂) = (1, 1, 2, 1)`, `G₁` is a star graph (`K₂`) with metric
dimension `1`, `1 < s₂`, and `t₂ = 1`, yet `G₂` has metric dimension `2 ≠ 1 + 2`. -/
theorem prop_x_ii_literal_counterexample :
    1 < 2 ∧
      Nonempty (creationThresholdGraph (blockBinaryString ![1] ![1]) ≃g starGraph (0 : Fin 2)) ∧
      (creationThresholdGraph (blockBinaryString ![1] ![1])).metricDim = 1 ∧
      (creationThresholdGraph (blockBinaryString ![1, 2] ![1, 1])).metricDim = 2 ∧
      (creationThresholdGraph (blockBinaryString ![1, 2] ![1, 1])).metricDim ≠
        (creationThresholdGraph (blockBinaryString ![1] ![1])).metricDim + 2 := by
  have hiso : creationThresholdGraph (blockBinaryString ![1] ![1]) ≃g starGraph (0 : Fin 2) :=
    prop_x_i_literal_counterexample.2.2.1.some
  have h1 : (creationThresholdGraph (blockBinaryString ![1] ![1])).metricDim = 1 :=
    prop_x_i_literal_counterexample.2.2.2.1
  have h2 : (creationThresholdGraph (blockBinaryString ![1, 2] ![1, 1])).metricDim = 2 := by
    rw [metricDim_creationThresholdGraph_two_block (by decide) (by decide) (by decide) (by decide),
      algAThresh_two]
    decide
  refine ⟨by decide, ⟨hiso⟩, h1, h2, ?_⟩
  omega

/-- Sharp repaired 2-block metric-dimension formula for creation threshold graphs
`0^{s₁} 1^{t₁} 0^{s₂} 1^{t₂}` with positive block sizes `1 ≤ s₁, t₁, s₂, t₂`, replacing
`"G₁ is not a star graph"` in clauses `(i)` and `(ii)` with `¬ (1 < s₁ ∧ t₁ = 1)`. -/
theorem prop_x_repaired {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) :
    (1 < s₂ → 1 < t₂ →
      (creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).metricDim =
        if ¬ (1 < s₁ ∧ t₁ = 1) then
          (creationThresholdGraph (blockBinaryString ![s₁] ![t₁])).metricDim + (s₂ + t₂ - 2)
        else
          (creationThresholdGraph (blockBinaryString ![s₁] ![t₁])).metricDim + (s₂ + t₂ - 1)) ∧
    (1 < s₂ → t₂ = 1 →
      (creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).metricDim =
        if ¬ (1 < s₁ ∧ t₁ = 1) then
          (creationThresholdGraph (blockBinaryString ![s₁] ![t₁])).metricDim + (s₂ - 1)
        else
          (creationThresholdGraph (blockBinaryString ![s₁] ![t₁])).metricDim + s₂) ∧
    (s₂ = 1 → 1 < t₂ →
      (creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).metricDim =
        (creationThresholdGraph (blockBinaryString ![s₁] ![t₁])).metricDim + t₂) ∧
    (s₂ = 1 → t₂ = 1 →
      (creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).metricDim =
        (creationThresholdGraph (blockBinaryString ![s₁] ![t₁])).metricDim + 1) := by
  have h1 : (creationThresholdGraph (blockBinaryString ![s₁] ![t₁])).metricDim =
      if 1 < s₁ then s₁ + t₁ - 2 else t₁ := by
    by_cases hs1 : 1 < s₁
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hs1).elim),
        metricDim_creationThresholdGraph_one_block hs1 ht₁]
    · have hs1eq : s₁ = 1 := by omega
      subst hs1eq
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        metricDim_creationThresholdGraph_one_block_s_one ht₁]
  have h2 : (creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).metricDim =
      algAThresh ![s₁, s₂] ![t₁, t₂] :=
    metricDim_creationThresholdGraph_two_block hs₁ ht₁ hs₂ ht₂
  rw [h1, h2, algAThresh_two]
  refine ⟨fun hs2 ht2 ↦ ?_, fun hs2 ht2 ↦ ?_, fun hs2 ht2 ↦ ?_, fun hs2 ht2 ↦ ?_⟩
  · by_cases hs1 : 1 < s₁ <;> by_cases ht1 : t₁ = 1 <;>
      simp [hs1, hs2, ht1] <;> omega
  · by_cases hs1 : 1 < s₁ <;> by_cases ht1 : t₁ = 1 <;>
      simp [hs1, hs2, ht1, ht2] <;> omega
  · by_cases hs1 : 1 < s₁ <;> by_cases ht1 : t₁ = 1 <;>
      simp [hs1, hs2, ht1]
  · by_cases hs1 : 1 < s₁ <;> by_cases ht1 : t₁ = 1 <;>
      simp [hs1, hs2, ht1] <;> omega

end TwoBlock

end Papers.arxiv_2211_12309
