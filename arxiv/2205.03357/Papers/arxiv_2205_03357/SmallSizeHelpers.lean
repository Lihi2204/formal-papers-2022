module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro,
   "Resolution of Yan's conjecture on entropy of graphs", arXiv:2205.03357,
   https://arxiv.org/abs/2205.03357. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03357.GraphEntropy
public import Papers.arxiv_2205_03357.SmallSizeAnalytic

import Mathlib.Tactic.Linarith

/-!
# Shared Small-Size Structural Reductions

Shared minimum-degree and pendant-leaf induction steps (`b = 1` star extension and `b ≥ 2`
`lhsBound` reduction), small-support regularity, `K_k` completeness from minimum degree, and `K_4^-`
identification used by both `SmallSizeC1` (`m ≤ 10`) and `SmallSizeCGe2` (`m ≤ 6`) in
`namespace Papers.arxiv_2205_03357`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2205_03357

section SharedSmallSizeHelpers

variable {V W U : Type*}

/-- Exact `b = 1` difference formula for `shiftedDegreeLogSum c` when isolating a degree-`1`
vertex `v` adjacent to `u`. -/
theorem shiftedDegreeLogSum_sub_deleteIncidenceSet_of_degree_one [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u : W}
    [DecidableRel (H.deleteIncidenceSet v).Adj] (hv : H.degree v = 1)
    (hadj : H.Adj v u) (c : ℝ) :
    shiftedDegreeLogSum c H - shiftedDegreeLogSum c (H.deleteIncidenceSet v) =
      shiftedMulLog c 1 - shiftedMulLog c 0 +
        deltaShiftedMulLog c (((H.deleteIncidenceSet v).degree u : ℝ) + 1) := by
  have hnf : H.neighborFinset v = {u} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(H.mem_neighborFinset v u).mpr hadj, fun w h ↦ ?_⟩
    obtain ⟨_, _, hz⟩ := (H.degree_eq_one_iff_existsUnique_adj (v := v)).mp hv
    exact (hz w ((H.mem_neighborFinset v w).mp h)).trans (hz u hadj).symm
  have hdeg_u : H.degree u = (H.deleteIncidenceSet v).degree u + 1 := by
    rw [degree_deleteIncidenceSet_of_adj hadj]
    exact (Nat.sub_add_cancel hadj.degree_pos_right).symm
  rw [shiftedDegreeLogSum_sub_deleteIncidenceSet H v c, hv, Nat.cast_one, hnf,
    Finset.sum_singleton, hdeg_u]; push_cast; rfl

/-- Strict monotonicity of `deltaShiftedMulLog c` on `Set.Ici 0` (`1 ≤ c`) bounds
`deltaShiftedMulLog c (H'.degree u + 1)` by `deltaShiftedMulLog c (#H'.edgeFinset + 1)`, with
equality iff `H'.degree u = #H'.edgeFinset`. -/
theorem deltaShiftedMulLog_degree_add_one_le [Fintype W] (H' : SimpleGraph W)
    [DecidableRel H'.Adj] (u : W) {c : ℝ} (hc : 1 ≤ c) :
    deltaShiftedMulLog c ((H'.degree u : ℝ) + 1) ≤ deltaShiftedMulLog c ((#H'.edgeFinset : ℝ) + 1) ∧
      (deltaShiftedMulLog c ((H'.degree u : ℝ) + 1) =
        deltaShiftedMulLog c ((#H'.edgeFinset : ℝ) + 1) ↔ H'.degree u = #H'.edgeFinset) := by
  have hle_nat := H'.degree_le_card_edgeFinset u
  have hle_real : (H'.degree u : ℝ) + 1 ≤ (#H'.edgeFinset : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hle_nat 1
  have hm1 : (H'.degree u : ℝ) + 1 ∈ Set.Ici (0 : ℝ) := by change 0 ≤ _; positivity
  have hm2 : (#H'.edgeFinset : ℝ) + 1 ∈ Set.Ici (0 : ℝ) := by change 0 ≤ _; positivity
  have hsm := strictMonoOn_deltaShiftedMulLog_nonneg hc
  refine ⟨hsm.monotoneOn hm1 hm2 hle_real, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  rcases eq_or_lt_of_le hle_nat with h | hlt
  · exact h
  · exact absurd heq (hsm hm1 hm2 (by exact_mod_cast Nat.add_lt_add_right hlt 1)).ne

theorem exists_adj_of_degree_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : G.degree v = 1) : ∃ u : V, G.Adj v u := by
  obtain ⟨u, hu, _⟩ := (G.degree_eq_one_iff_existsUnique_adj (v := v)).mp hv; exact ⟨u, hu⟩

private lemma deltaShiftedMulLog_nat_succ (c : ℝ) (k : ℕ) :
    deltaShiftedMulLog c ((k : ℝ) + 1) = shiftedMulLog c (k + 1 : ℕ) - shiftedMulLog c k := by
  rw [deltaShiftedMulLog_def]; push_cast; ring_nf

/-- Inductive `b = 1` star step for `c = 1`: if `G` has `k + 1` edges and a vertex `v` of degree
`1` whose edge-deleted graph `G'` satisfies the `k`-edge star bound, then `G` satisfies the
`(k + 1)`-edge star bound with equality iff
`G.induce G.support ≃g starGraph (0 : Fin (k + 2))`. -/
theorem shiftedDegreeLogSum_one_le_star_of_degree_one_step [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hcard : #G.edgeFinset = k + 1)
    {v : V} [DecidableRel (G.deleteIncidenceSet v).Adj] (hv : G.degree v = 1)
    (hle : shiftedDegreeLogSum 1 (G.deleteIncidenceSet v) ≤
      shiftedMulLog 1 k + (k : ℝ) * shiftedMulLog 1 1)
    (heq : 1 ≤ k → (∃ u, G.Adj v u ∧ (G.deleteIncidenceSet v).degree u = k) →
      shiftedDegreeLogSum 1 (G.deleteIncidenceSet v) =
        shiftedMulLog 1 k + (k : ℝ) * shiftedMulLog 1 1 →
      Nonempty ((G.deleteIncidenceSet v).induce
        (G.deleteIncidenceSet v).support ≃g starGraph (0 : Fin (k + 1)))) :
    shiftedDegreeLogSum 1 G ≤ shiftedMulLog 1 (k + 1 : ℕ) +
        ((k + 1 : ℕ) : ℝ) * shiftedMulLog 1 1 ∧
      (shiftedDegreeLogSum 1 G = shiftedMulLog 1 (k + 1 : ℕ) +
        ((k + 1 : ℕ) : ℝ) * shiftedMulLog 1 1 ↔
          Nonempty (G.induce G.support ≃g starGraph (0 : Fin (k + 2)))) := by
  classical
  let G' := G.deleteIncidenceSet v; obtain ⟨u, hadj⟩ := exists_adj_of_degree_one hv
  have hcard' : #G'.edgeFinset = k := by
    have hdel : #G'.edgeFinset = #G.edgeFinset - G.degree v := by
      convert G.card_edgeFinset_deleteIncidenceSet v
    rw [hdel, hcard, hv]; omega
  have hdiff := shiftedDegreeLogSum_sub_deleteIncidenceSet_of_degree_one G hv hadj 1
  obtain ⟨hdelta_le, hdelta_iff⟩ := deltaShiftedMulLog_degree_add_one_le G' u le_rfl
  rw [hcard'] at hdelta_le hdelta_iff
  have hsum_id : (shiftedMulLog 1 k + (k : ℝ) * shiftedMulLog 1 1) +
      (shiftedMulLog 1 1 - shiftedMulLog 1 0 + deltaShiftedMulLog 1 ((k : ℝ) + 1)) =
      shiftedMulLog 1 (k + 1 : ℕ) + ((k + 1 : ℕ) : ℝ) * shiftedMulLog 1 1 := by
    rw [deltaShiftedMulLog_nat_succ, shiftedMulLog_one_zero]; push_cast; ring
  refine ⟨by linarith, ⟨fun heqG ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · have hdeg_u : G'.degree u = k := hdelta_iff.mp (by linarith)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact exists_iso_starGraph_two_of_card_edgeFinset_one hcard
    · exact exists_iso_starGraph_of_delete_leaf hv hadj hk
        (heq hk ⟨u, hadj, hdeg_u⟩ (by linarith)) hdeg_u
  · rw [← shiftedDegreeLogSum_induce_support_one G, iso_shiftedDegreeLogSum_eq e 1,
      shiftedDegreeLogSum_starGraph]

/-- Inductive `b = 1` star step for `1 ≤ c` on `n = Fintype.card V > k + 1` vertices: if `G` has
`k + 1` edges and a vertex `v` of degree `1` whose edge-deleted graph `G'` satisfies the `k`-edge
star bound, then `G` satisfies the `(k + 1)`-edge star bound with equality iff
`G ≃g starGraph (0 : Fin (k + 2)) ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - (k + 2))))`. -/
theorem shiftedDegreeLogSum_le_star_of_degree_one_step [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 1 ≤ c) {k : ℕ}
    (hkn : k + 1 < Fintype.card V) (hcard : #G.edgeFinset = k + 1) {v : V}
    [DecidableRel (G.deleteIncidenceSet v).Adj] (hv : G.degree v = 1)
    (hle : shiftedDegreeLogSum c (G.deleteIncidenceSet v) ≤ shiftedMulLog c k +
      (k : ℝ) * shiftedMulLog c 1 + ((Fintype.card V - (k + 1) : ℕ) : ℝ) * shiftedMulLog c 0)
    (heq : 1 ≤ k → shiftedDegreeLogSum c (G.deleteIncidenceSet v) = shiftedMulLog c k +
        (k : ℝ) * shiftedMulLog c 1 + ((Fintype.card V - (k + 1) : ℕ) : ℝ) * shiftedMulLog c 0 →
      Nonempty ((G.deleteIncidenceSet v).induce
        (G.deleteIncidenceSet v).support ≃g starGraph (0 : Fin (k + 1)))) :
    shiftedDegreeLogSum c G ≤ shiftedMulLog c (k + 1 : ℕ) + ((k + 1 : ℕ) : ℝ) * shiftedMulLog c 1 +
        ((Fintype.card V - (k + 2) : ℕ) : ℝ) * shiftedMulLog c 0 ∧
      (shiftedDegreeLogSum c G = shiftedMulLog c (k + 1 : ℕ) +
        ((k + 1 : ℕ) : ℝ) * shiftedMulLog c 1 +
        ((Fintype.card V - (k + 2) : ℕ) : ℝ) * shiftedMulLog c 0 ↔
          Nonempty (G ≃g starGraph (0 : Fin (k + 2)) ⊕g
            (⊥ : SimpleGraph (Fin (Fintype.card V - (k + 2)))))) := by
  classical
  let G' := G.deleteIncidenceSet v; obtain ⟨u, hadj⟩ := exists_adj_of_degree_one hv
  have hcard' : #G'.edgeFinset = k := by
    have hdel : #G'.edgeFinset = #G.edgeFinset - G.degree v := by
      convert G.card_edgeFinset_deleteIncidenceSet v
    rw [hdel, hcard, hv]; omega
  have hdiff := shiftedDegreeLogSum_sub_deleteIncidenceSet_of_degree_one G hv hadj c
  obtain ⟨hdelta_le, hdelta_iff⟩ := deltaShiftedMulLog_degree_add_one_le G' u hc
  rw [hcard'] at hdelta_le hdelta_iff
  have hn_cast : ((Fintype.card V - (k + 1) : ℕ) : ℝ) - 1 =
      ((Fintype.card V - (k + 2) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkn.le, Nat.cast_sub hkn]; push_cast; ring
  have hsum_id : (shiftedMulLog c k + (k : ℝ) * shiftedMulLog c 1 +
      ((Fintype.card V - (k + 1) : ℕ) : ℝ) * shiftedMulLog c 0) +
      (shiftedMulLog c 1 - shiftedMulLog c 0 + deltaShiftedMulLog c ((k : ℝ) + 1)) =
      shiftedMulLog c (k + 1 : ℕ) + ((k + 1 : ℕ) : ℝ) * shiftedMulLog c 1 +
        ((Fintype.card V - (k + 2) : ℕ) : ℝ) * shiftedMulLog c 0 := by
    rw [deltaShiftedMulLog_nat_succ, ← hn_cast]; push_cast; ring
  refine ⟨by linarith, ⟨fun heqG ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · have hdeg_u : G'.degree u = k := hdelta_iff.mp (by linarith)
    have hiso_sup : Nonempty (G.induce G.support ≃g starGraph (0 : Fin (k + 2))) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact exists_iso_starGraph_two_of_card_edgeFinset_one hcard
      · exact exists_iso_starGraph_of_delete_leaf hv hadj hk (heq hk (by linarith)) hdeg_u
    obtain ⟨e⟩ := exists_iso_sum_bot_of_card_verts_ge hiso_sup
    rw [Fintype.card_fin] at e; exact ⟨e⟩
  · rw [iso_shiftedDegreeLogSum_eq e c, shiftedDegreeLogSum_sum_bot, shiftedDegreeLogSum_starGraph,
      Fintype.card_fin]

/-- Reformulation of `shiftedDegreeLogSum_sub_deleteIncidenceSet_le` in terms of `lhsBound`. -/
theorem shiftedDegreeLogSum_sub_deleteIncidenceSet_le_lhsBound [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    [DecidableRel (G.deleteIncidenceSet v).Adj] {c : ℝ} (hc : 1 ≤ c) (hv : 0 < G.degree v) :
    shiftedDegreeLogSum c G - shiftedDegreeLogSum c (G.deleteIncidenceSet v) ≤
      lhsBound #G.edgeFinset (G.degree v) c := by
  have h := shiftedDegreeLogSum_sub_deleteIncidenceSet_le G hc hv
  rw [lhsBound_def, ← cast_choose_two (G.degree v)]; exact h

theorem exists_minNonzeroDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : 0 < #G.edgeFinset) (k : ℕ)
    (hk : #G.edgeFinset < (k + 1).choose 2) :
    ∃ v : V, 0 < G.degree v ∧ G.degree v < k ∧
      (∀ w : V, 0 < G.degree w → G.degree v ≤ G.degree w) ∧
      (G.degree v + 1).choose 2 ≤ #G.edgeFinset := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  induction e using Sym2.ind with | _ a b =>
  let S : Finset V := Finset.univ.filter (fun w ↦ 0 < G.degree w)
  have hS : S.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ((G.mem_edgeFinset).mp he).degree_pos_left⟩⟩
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S (fun w ↦ G.degree w) hS
  rw [Finset.mem_filter] at hvS
  have hmin : ∀ w : V, 0 < G.degree w → G.degree v ≤ G.degree w :=
    fun w hw ↦ hvmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
  have hch := choose_add_one_le_card_edgeFinset_of_minNonzeroDegree hmin
  have hlt : G.degree v < k := by
    by_contra! hge; have := Nat.choose_le_choose 2 (Nat.add_le_add_right hge 1); omega
  exact ⟨v, hvS.2, hlt, hmin, hch⟩

theorem card_support_bounds_of_min_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm4 : 4 ≤ m) (hcard : #G.edgeFinset = m)
    (hmin : ∀ w : V, 0 < G.degree w → 2 ≤ G.degree w) :
    4 ≤ Fintype.card G.support ∧ Fintype.card G.support ≤ m := by
  classical
  have hsum : 2 * Fintype.card G.support ≤ ∑ w : G.support, (G.induce G.support).degree w := by
    calc 2 * Fintype.card G.support = ∑ _w : G.support, 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ w : G.support, (G.induce G.support).degree w := Finset.sum_le_sum fun w _ ↦ by
          exact (G.degree_induce_support w).symm ▸ hmin w.1
            ((G.degree_pos_iff_mem_support w.1).mpr w.2)
  have h2 : ∑ w : G.support, (G.induce G.support).degree w = 2 * #G.edgeFinset := by
    rw [(G.induce G.support).sum_degrees_eq_twice_card_edges, G.card_edgeFinset_induce_support]
  have hch : #G.edgeFinset ≤ (Fintype.card G.support).choose 2 := by
    rw [← G.card_edgeFinset_induce_support]
    exact (G.induce G.support).card_edgeFinset_le_card_choose_two
  have hge : 4 ≤ Fintype.card G.support := by
    by_contra! hlt; have := (Nat.choose_le_choose 2 (by omega : Fintype.card G.support ≤ 3)).trans
      (by decide : Nat.choose 3 2 ≤ 3); omega
  exact ⟨hge, by omega⟩

theorem regular_support_of_mul_card_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k b : ℕ} (hsup : Fintype.card G.support = k)
    (hmin : ∀ w : V, 0 < G.degree w → b ≤ G.degree w) (hsum_eq : k * b = 2 * #G.edgeFinset) :
    ∀ w : G.support, (G.induce G.support).degree w = b := fun w ↦ by
  classical
  have hsum : ∑ x : G.support, (G.induce G.support).degree x = ∑ _x : G.support, b := by
    rw [(G.induce G.support).sum_degrees_eq_twice_card_edges, G.card_edgeFinset_induce_support,
      ← hsum_eq, Finset.sum_const, Finset.card_univ, hsup, smul_eq_mul]
  have hle : ∀ x ∈ (Finset.univ : Finset G.support), b ≤ (G.induce G.support).degree x :=
    fun x _ ↦ by
      rw [G.degree_induce_support x]; exact hmin x.1 ((G.degree_pos_iff_mem_support x.1).mpr x.2)
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm w (Finset.mem_univ w)).symm

theorem regular_induce_support_shiftedDegreeLogSum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d : ℕ} (hk : Fintype.card G.support = k)
    (hreg : ∀ w : G.support, (G.induce G.support).degree w = d) (c : ℝ) :
    shiftedDegreeLogSum c G = (k : ℝ) * shiftedMulLog c d +
      ((Fintype.card V - k : ℕ) : ℝ) * shiftedMulLog c 0 := by
  classical
  rw [shiftedDegreeLogSum_eq_induce_support_add_bot G c, hk]; congr 1
  rw [shiftedDegreeLogSum_def]
  simp_rw [hreg, Finset.sum_const, Finset.card_univ, hk, nsmul_eq_mul]

theorem iso_top_of_min_degree_complete [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hcard : #G.edgeFinset = k.choose 2)
    (hmin : ∀ w : V, 0 < G.degree w → k - 1 ≤ G.degree w) :
    Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin k))) := by
  classical
  have h2c : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hsum : (k - 1) * Fintype.card G.support ≤ 2 * #G.edgeFinset := by
    calc (k - 1) * Fintype.card G.support = ∑ _w : G.support, (k - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ w : G.support, (G.induce G.support).degree w := Finset.sum_le_sum fun w _ ↦
          (G.degree_induce_support w).symm ▸ hmin w.1 ((G.degree_pos_iff_mem_support w.1).mpr w.2)
      _ = 2 * #G.edgeFinset := by
          rw [sum_degrees_eq_twice_card_edges, G.card_edgeFinset_induce_support]
  rw [hcard, h2c] at hsum
  have hsup_le : Fintype.card G.support ≤ k :=
    Nat.le_of_mul_le_mul_left (by rw [mul_comm k] at hsum; exact hsum) (by omega)
  have hsup_ge : k ≤ Fintype.card G.support := by
    have hch : #G.edgeFinset ≤ (Fintype.card G.support).choose 2 := by
      rw [← G.card_edgeFinset_induce_support]
      exact (G.induce G.support).card_edgeFinset_le_card_choose_two
    rw [hcard] at hch; by_contra! hlt
    have h2 : (Fintype.card G.support).choose 2 ≤ (k - 1).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    have h3 : (k - 1).choose 2 + (k - 1) = k.choose 2 := by
      have hc := Nat.choose_succ_succ (k - 1) 1
      rw [Nat.choose_one_right, show (k - 1).succ = k by omega, show Nat.succ 1 = 2 by rfl] at hc
      linarith
    omega
  have hsup_eq : Fintype.card G.support = k := le_antisymm hsup_le hsup_ge
  have hreg := regular_support_of_mul_card_eq hsup_eq hmin (by rw [hcard, h2c])
  have htop : G.induce G.support = ⊤ := by
    ext x y; exact ⟨fun h ↦ h.ne, fun h ↦ ((G.induce G.support).degree_eq_card_sub_one x).mp
      (hsup_eq ▸ hreg x) h⟩
  let eW := Fintype.equivFinOfCardEq hsup_eq
  exact ⟨{ toEquiv := eW, map_rel_iff' := fun {a b} ↦ by rw [htop]; simp [eW.injective.ne_iff] }⟩

theorem iso_diamondGraph_of_card_four_edges_five [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] (hcard : Fintype.card U = 4) (hedge : #H.edgeFinset = 5) :
    Nonempty (H ≃g diamondGraph) := by
  classical
  let eU := Fintype.equivFinOfCardEq hcard
  let K : SimpleGraph (Fin 4) := H.comap eU.symm
  let eHK : H ≃g K := { toEquiv := eU, map_rel_iff' := fun {a b} ↦ by simp [K] }
  have hcardK : #K.edgeFinset = 5 := by rw [← eHK.card_edgeFinset_eq, hedge]
  have hsub : K.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset := fun e he ↦ by
    induction e using Sym2.ind with | _ x y => rw [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he.ne
  have hsdiff_card : #((⊤ : SimpleGraph (Fin 4)).edgeFinset \ K.edgeFinset) = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_edgeFinset_top_fin_four, hcardK]
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hsdiff_card
  have he₀_mem : e₀ ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset \ K.edgeFinset := by
    rw [he₀]; exact Finset.mem_singleton_self e₀
  induction e₀ using Sym2.ind with | _ a b =>
  rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, top_adj, mem_edgeFinset, mem_edgeSet]
    at he₀_mem
  rcases he₀_mem with ⟨hab, hnadj⟩
  have hadj_iff : ∀ x y : Fin 4, K.Adj x y ↔ x ≠ y ∧ s(x, y) ≠ s(a, b) := fun x y ↦ by
    refine ⟨fun hxy ↦ ⟨hxy.ne, fun hsym ↦ hnadj ?_⟩, fun ⟨hxy, hne_e⟩ ↦ ?_⟩
    · have hmem : s(a, b) ∈ K.edgeFinset := hsym ▸ (K.mem_edgeFinset).mpr hxy
      exact (K.mem_edgeFinset).mp hmem
    · by_contra hnot
      have hsdiff : s(x, y) ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset \ K.edgeFinset :=
        Finset.mem_sdiff.mpr
          ⟨(⊤ : SimpleGraph (Fin 4)).mem_edgeFinset.mpr hxy, (K.mem_edgeFinset).not.mpr hnot⟩
      rw [he₀, Finset.mem_singleton] at hsdiff; exact hne_e hsdiff
  let τ : _root_.Equiv.Perm (Fin 4) := _root_.Equiv.swap a 0
  let σ : _root_.Equiv.Perm (Fin 4) := τ.trans (_root_.Equiv.swap (τ b) 3)
  have hτb : τ b ≠ 0 := fun h ↦
    hab.symm (τ.injective (h.trans (_root_.Equiv.swap_apply_left a 0).symm))
  have hσa : σ a = 0 := by
    dsimp [σ, τ]
    rw [_root_.Equiv.swap_apply_left, _root_.Equiv.swap_apply_of_ne_of_ne hτb.symm (by decide)]
  have hσb : σ b = 3 := _root_.Equiv.swap_apply_left (τ b) 3
  refine ⟨eHK.trans {
    toEquiv := σ
    map_rel_iff' := fun {x y} ↦ by
      rw [diamondGraph_adj, hadj_iff]; refine and_congr σ.injective.ne_iff ?_
      rw [← hσa, ← hσb, σ.injective.eq_iff, σ.injective.eq_iff,
        σ.injective.eq_iff, σ.injective.eq_iff, not_iff_not, Sym2.eq_iff] }⟩

theorem paw_upper_bound_of_delete_leaf_top3 [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : ℝ} (hc : 1 ≤ c) {v : V} (hv : G.degree v = 1)
    (htop : Nonempty ((G.deleteIncidenceSet v).induce
      (G.deleteIncidenceSet v).support ≃g (⊤ : SimpleGraph (Fin 3)))) :
    shiftedDegreeLogSum c G ≤ shiftedMulLog c 3 + 2 * shiftedMulLog c 2 + shiftedMulLog c 1 +
      ((Fintype.card V - 4 : ℕ) : ℝ) * shiftedMulLog c 0 := by
  classical
  let G' := G.deleteIncidenceSet v
  obtain ⟨u, hadj⟩ := exists_adj_of_degree_one hv; obtain ⟨e'⟩ := htop
  have hsup_card : Fintype.card G'.support = 3 := by simpa using e'.card_eq
  have hv_not : v ∉ G'.support := by
    rw [← G'.degree_eq_zero_iff_notMem_support]; exact degree_deleteIncidenceSet_self G v
  have h4V : 4 ≤ Fintype.card V := by
    have hci : (insert v G'.support.toFinset).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (Set.mem_toFinset.not.mpr hv_not),
      Set.toFinset_card, hsup_card] at hci; exact hci
  have hG'_val : shiftedDegreeLogSum c G' = 3 * shiftedMulLog c 2 +
      ((Fintype.card V - 3 : ℕ) : ℝ) * shiftedMulLog c 0 := by
    rw [shiftedDegreeLogSum_eq_induce_support_add_bot G' c, hsup_card,
      iso_shiftedDegreeLogSum_eq e' c, shiftedDegreeLogSum_top_fin_three]
  have hdeg_u : G'.degree u ≤ 2 := by
    by_cases hu : u ∈ G'.support
    · rw [← G'.degree_induce_support ⟨u, hu⟩]
      have hlt := (G'.induce G'.support).degree_lt_card_verts ⟨u, hu⟩; omega
    · rw [(G'.degree_eq_zero_iff_notMem_support u).mpr hu]; omega
  have hdiff := shiftedDegreeLogSum_sub_deleteIncidenceSet_of_degree_one G hv hadj c
  have hmono := (strictMonoOn_deltaShiftedMulLog_nonneg hc).monotoneOn
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ (G'.degree u : ℝ) + 1))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3))
    (by exact_mod_cast Nat.add_le_add_right hdeg_u 1 : (G'.degree u : ℝ) + 1 ≤ 3)
  simp only [deltaShiftedMulLog_def] at hdiff hmono
  have hn_cast : ((Fintype.card V - 3 : ℕ) : ℝ) = ((Fintype.card V - 4 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 3 ≤ Fintype.card V), Nat.cast_sub h4V]; push_cast; ring
  have hdiff' : shiftedDegreeLogSum c G - shiftedDegreeLogSum c G' =
      shiftedMulLog c 1 - shiftedMulLog c 0 +
        (shiftedMulLog c ((G'.degree u : ℝ) + 1) - shiftedMulLog c (G'.degree u : ℝ)) := by
    dsimp only [G'] at *; convert hdiff using 2; ring_nf
  rw [hG'_val, hn_cast] at hdiff'; norm_num [-shiftedMulLog_zero_right] at hmono; linarith

theorem m5_min_deg_two_cases [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 5) (hmin : ∀ w : V, 0 < G.degree w → 2 ≤ G.degree w) :
    (Fintype.card G.support = 5 ∧ ∀ c : ℝ, shiftedDegreeLogSum c G =
      5 * shiftedMulLog c 2 + ((Fintype.card V - 5 : ℕ) : ℝ) * shiftedMulLog c 0) ∨
      Nonempty (G.induce G.support ≃g diamondGraph) := by
  classical
  obtain ⟨hge4, hle5⟩ := card_support_bounds_of_min_two (by omega) hcard hmin
  rcases eq_or_lt_of_le hle5 with hsup5 | hsup_lt5
  · refine Or.inl ⟨hsup5, fun c ↦ ?_⟩
    simpa using regular_induce_support_shiftedDegreeLogSum hsup5
      (regular_support_of_mul_card_eq hsup5 hmin (by rw [hcard])) c
  · have hedge_sup : #(G.induce G.support).edgeFinset = 5 := by
      rw [G.card_edgeFinset_induce_support, hcard]
    exact Or.inr (iso_diamondGraph_of_card_four_edges_five (by omega) hedge_sup)

end SharedSmallSizeHelpers

end Papers.arxiv_2205_03357
