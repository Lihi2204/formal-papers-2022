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

public import PaperLib.Combinatorics.TopologicalIndex.Parametric
public import Papers.arxiv_2205_03357.UniversalAndDegreeList

import Mathlib.Tactic.Linarith

/-!
# First Degree-Based Graph Entropy, Shifted Degree Sums, and Extremal Predicates

Properties of `firstDegreeEntropy`, `shiftedDegreeLogSum`, `degreeLogSum`, maximizer connectedness
(Observation 3), universal-vertex existence for connected maximizers (Yan Theorem 4), incident-edge
deletion concavity upper bound, canonical graphs (`K_3`, `K_4`, `diamondGraph`, `starGraph`), and
extremal predicates/values (`IsExtremalC1`, `IsExtremalCGe2`, `extremalH1Val`, `extremalHCVal`) in
`namespace Papers.arxiv_2205_03357`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2205_03357

universe u v

section EntropyAndLogSum

variable {V W : Type*}

/-- The first degree-based entropy of any finite simple graph is nonnegative. -/
theorem firstDegreeEntropy_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    0 ≤ firstDegreeEntropy G := by
  rw [firstDegreeEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun v _ ↦ ?_
  refine Real.mul_log_nonpos (div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_
  rcases Nat.eq_zero_or_pos #G.edgeFinset with hm0 | hm
  · simp [hm0]
  · refine div_le_one_of_le₀ ?_ (by positivity)
    have hle : G.degree v ≤ 2 * #G.edgeFinset :=
      (G.degree_le_card_edgeFinset v).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact_mod_cast hle

/-- Graph isomorphisms preserve `firstDegreeEntropy`. -/
theorem iso_firstDegreeEntropy_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    firstDegreeEntropy G = firstDegreeEntropy H := by
  rw [firstDegreeEntropy_def, firstDegreeEntropy_def, e.card_edgeFinset_eq]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by
    dsimp only [RelIso.coe_fn_toEquiv]
    rw [e.degree_eq v]

/-- Graph isomorphisms preserve `shiftedDegreeLogSum`. -/
theorem iso_shiftedDegreeLogSum_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (c : ℝ) :
    shiftedDegreeLogSum c G = shiftedDegreeLogSum c H := by
  rw [shiftedDegreeLogSum_def, shiftedDegreeLogSum_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by
    dsimp only [RelIso.coe_fn_toEquiv]
    rw [e.degree_eq v]

/-- Graph isomorphisms preserve `degreeLogSum`. -/
theorem iso_degreeLogSum_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    degreeLogSum G = degreeLogSum H :=
  iso_shiftedDegreeLogSum_eq e 0

/-- For any finite graph `G` with `0 < #G.edgeFinset`,
`firstDegreeEntropy G = Real.log (2 * #G.edgeFinset) - degreeLogSum G / (2 * #G.edgeFinset)`. -/
theorem firstDegreeEntropy_eq_log_sub (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hm : 0 < #G.edgeFinset) :
    firstDegreeEntropy G = Real.log (2 * #G.edgeFinset) - degreeLogSum G / (2 * #G.edgeFinset) := by
  have hm_pos : (0 : ℝ) < 2 * (#G.edgeFinset : ℝ) := by positivity
  have hm_ne : (2 * (#G.edgeFinset : ℝ)) ≠ 0 := hm_pos.ne'
  have hterm : ∀ v : V,
      ((G.degree v : ℝ) / (2 * #G.edgeFinset)) *
          Real.log ((G.degree v : ℝ) / (2 * #G.edgeFinset)) =
        ((G.degree v : ℝ) * Real.log (G.degree v)) / (2 * #G.edgeFinset) -
          ((G.degree v : ℝ) * Real.log (2 * #G.edgeFinset)) / (2 * #G.edgeFinset) := by
    intro v
    rcases Nat.eq_zero_or_pos (G.degree v) with hd0 | hdpos
    · simp [hd0]
    · have hd_ne : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
      rw [Real.log_div hd_ne hm_ne]
      ring
  have hsum_deg : (∑ v : V, (G.degree v : ℝ)) = 2 * #G.edgeFinset := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hdeg_log : degreeLogSum G = ∑ v : V, (G.degree v : ℝ) * Real.log (G.degree v) := by
    simp only [degreeLogSum_def, shiftedDegreeLogSum_def, shiftedMulLog_zero_left]
  rw [firstDegreeEntropy_def]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hsum_deg, ← hdeg_log]
  rw [mul_div_cancel_left₀ _ hm_ne]
  ring

/-- For two finite graphs with the same positive number of edges `0 < m`, minimizing
`firstDegreeEntropy` is equivalent to maximizing `degreeLogSum`. -/
theorem firstDegreeEntropy_le_iff_degreeLogSum_ge [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (hm : 0 < m) (hG : #G.edgeFinset = m) (hH : #H.edgeFinset = m) :
    firstDegreeEntropy G ≤ firstDegreeEntropy H ↔ degreeLogSum H ≤ degreeLogSum G := by
  have hmG : 0 < #G.edgeFinset := hG.symm ▸ hm
  have hmH : 0 < #H.edgeFinset := hH.symm ▸ hm
  rw [firstDegreeEntropy_eq_log_sub G hmG, firstDegreeEntropy_eq_log_sub H hmH, hG, hH]
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  constructor <;> intro h
  · have hdiv : degreeLogSum H / (2 * (m : ℝ)) ≤ degreeLogSum G / (2 * (m : ℝ)) := by linarith
    exact (div_le_div_iff_of_pos_right hm_pos).mp hdiv
  · have hdiv : degreeLogSum H / (2 * (m : ℝ)) ≤ degreeLogSum G / (2 * (m : ℝ)) :=
      (div_le_div_iff_of_pos_right hm_pos).mpr h
    linarith

/-- Strict-inequality equivalence between `firstDegreeEntropy` and `degreeLogSum` at fixed positive
edge count `0 < m`. -/
theorem firstDegreeEntropy_lt_iff_degreeLogSum_gt [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (hm : 0 < m) (hG : #G.edgeFinset = m) (hH : #H.edgeFinset = m) :
    firstDegreeEntropy G < firstDegreeEntropy H ↔ degreeLogSum H < degreeLogSum G := by
  have hmG : 0 < #G.edgeFinset := hG.symm ▸ hm
  have hmH : 0 < #H.edgeFinset := hH.symm ▸ hm
  rw [firstDegreeEntropy_eq_log_sub G hmG, firstDegreeEntropy_eq_log_sub H hmH, hG, hH]
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  constructor <;> intro h
  · have hdiv : degreeLogSum H / (2 * (m : ℝ)) < degreeLogSum G / (2 * (m : ℝ)) := by linarith
    exact (div_lt_div_iff_of_pos_right hm_pos).mp hdiv
  · have hdiv : degreeLogSum H / (2 * (m : ℝ)) < degreeLogSum G / (2 * (m : ℝ)) :=
      (div_lt_div_iff_of_pos_right hm_pos).mpr h
    linarith

/-- Adding `Fintype.card W` isolated vertices to `G` increases `shiftedDegreeLogSum c` by
`Fintype.card W * shiftedMulLog c 0`. -/
theorem shiftedDegreeLogSum_sum_bot [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G ⊕g (⊥ : SimpleGraph W)).Adj] (c : ℝ) :
    shiftedDegreeLogSum c (G ⊕g (⊥ : SimpleGraph W)) =
      shiftedDegreeLogSum c G + Fintype.card W * shiftedMulLog c 0 := by
  rw [shiftedDegreeLogSum_def, shiftedDegreeLogSum_def, Fintype.sum_sum_type]
  have hl : ∑ v : V,
      shiftedMulLog c ((G ⊕g (⊥ : SimpleGraph W)).degree (.inl v)) =
      ∑ v : V, shiftedMulLog c (G.degree v) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [degree_sum_inl]
  have hr : ∑ w : W,
      shiftedMulLog c ((G ⊕g (⊥ : SimpleGraph W)).degree (.inr w)) =
      Fintype.card W * shiftedMulLog c 0 := by
    have hdeg : ∀ w : W, (G ⊕g (⊥ : SimpleGraph W)).degree (.inr w) = 0 := fun w ↦ by
      rw [degree_sum_inr]
      exact (IsIsolated.bot : (⊥ : SimpleGraph W).IsIsolated w).degree_eq_zero
    simp_rw [hdeg, Nat.cast_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hl, hr]

/-- For `c = 1`, restricting to the non-isolated support preserves `shiftedDegreeLogSum 1`. -/
theorem shiftedDegreeLogSum_induce_support_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    shiftedDegreeLogSum 1 (G.induce G.support) = shiftedDegreeLogSum 1 G := by
  classical
  rw [shiftedDegreeLogSum_def, shiftedDegreeLogSum_def]
  have hsub : ∑ v : G.support, shiftedMulLog 1 ((G.induce G.support).degree v) =
      ∑ v ∈ G.support.toFinset, shiftedMulLog 1 (G.degree v) := by
    rw [← Finset.sum_coe_sort G.support.toFinset]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm) _ _
      fun v ↦ ?_
    rw [G.degree_induce_support v]
    rfl
  rw [hsub, ← Finset.sum_add_sum_compl G.support.toFinset]
  have hzero : ∑ v ∈ G.support.toFinsetᶜ, shiftedMulLog 1 (G.degree v) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_compl, Set.mem_toFinset, ← G.degree_eq_zero_iff_notMem_support v] at hv
    simp [hv]
  rw [hzero, add_zero]

/-- Exact decomposition of `shiftedDegreeLogSum c G` into
`shiftedDegreeLogSum c (G.induce G.support)` and the isolated-vertex contribution. -/
theorem shiftedDegreeLogSum_eq_induce_support_add_bot [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) :
    shiftedDegreeLogSum c G = shiftedDegreeLogSum c (G.induce G.support) +
      ((Fintype.card V - Fintype.card G.support : ℕ) : ℝ) * shiftedMulLog c 0 := by
  classical
  obtain ⟨e⟩ := exists_iso_sum_bot_of_card_verts_ge (G := G) (H := G.induce G.support) ⟨Iso.refl⟩
  rw [iso_shiftedDegreeLogSum_eq e c, shiftedDegreeLogSum_sum_bot, Fintype.card_fin]

private lemma shiftedMulLog_nat_add_one (c : ℝ) (n : ℕ) :
    shiftedMulLog c (((n + 1 : ℕ) : ℝ)) = shiftedMulLog (c + 1) n := by
  rw [shiftedMulLog_def, shiftedMulLog_def]
  push_cast
  ring_nf

/-- Joining a universal vertex to `H` via `(⊤ : SimpleGraph Unit).join H` gives
`shiftedMulLog c (Fintype.card W) + shiftedDegreeLogSum (c + 1) H`. -/
theorem shiftedDegreeLogSum_join_top_unit [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (c : ℝ) :
    shiftedDegreeLogSum c ((⊤ : SimpleGraph Unit).join H) =
      shiftedMulLog c (Fintype.card W) + shiftedDegreeLogSum (c + 1) H := by
  rw [shiftedDegreeLogSum_def, shiftedDegreeLogSum_def, Fintype.sum_sum_type, Fintype.sum_unique,
    degree_join_top_unit_inl]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [degree_join_top_unit_inr, shiftedMulLog_nat_add_one]

/-- When `v` is a universal vertex of `G`,
`degreeLogSum G = shiftedMulLog 0 (Fintype.card V - 1) + shiftedDegreeLogSum 1 (G.induce {v}ᶜ)`. -/
theorem degreeLogSum_eq_add_shiftedDegreeLogSum_one_of_isUniversal [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.IsUniversal v) :
    degreeLogSum G =
      shiftedMulLog 0 (Fintype.card V - 1) +
        shiftedDegreeLogSum 1 (G.induce ({v}ᶜ : Set V)) := by
  obtain ⟨e⟩ := exists_iso_join_top_unit_of_isUniversal hv
  rw [degreeLogSum_def, iso_shiftedDegreeLogSum_eq e 0, shiftedDegreeLogSum_join_top_unit,
    card_induce_compl_singleton, zero_add,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩), Nat.cast_one]

end EntropyAndLogSum

section MaximizerStructure

variable {V : Type*}

/-- Any nonempty finite graph maximizing `shiftedDegreeLogSum c` (`0 ≤ c`) among graphs on `V`
with the same edge count has connected non-isolated support (Observation 3). -/
theorem connected_induce_support_of_maximizes_shiftedDegreeLogSum [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 0 ≤ c) (hm : 0 < #G.edgeFinset)
    (hmax : ∀ G' : SimpleGraph V, [DecidableRel G'.Adj] →
      #G'.edgeFinset = #G.edgeFinset →
        shiftedDegreeLogSum c G' ≤ shiftedDegreeLogSum c G) :
    (G.induce G.support).Connected :=
  connected_induce_support_of_maximizes_degreeSum
    (strictConvexOn_shiftedMulLog_nonneg hc) hm fun G' _ hcard ↦ by
      simpa only [shiftedDegreeLogSum_def] using hmax G' hcard

/-- Any nonempty finite graph maximizing `shiftedDegreeLogSum c` (`0 ≤ c`) among all finite graphs
(on arbitrary vertex types `W : Type u`) with the same edge count has connected non-isolated
support (Observation 3). -/
theorem connected_induce_support_of_maximizes_shiftedDegreeLogSum_all {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 0 ≤ c) (hm : 0 < #G.edgeFinset)
    (hmax : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      #H.edgeFinset = #G.edgeFinset →
        shiftedDegreeLogSum c H ≤ shiftedDegreeLogSum c G) :
    (G.induce G.support).Connected :=
  connected_induce_support_of_maximizes_shiftedDegreeLogSum hc hm fun G' _ hcard ↦ by
    classical
    let eV : ULift.{v} (Fin (Fintype.card V)) ≃ V :=
      Equiv.ulift.trans (Fintype.equivFin V).symm
    let G'U : SimpleGraph (ULift.{v} (Fin (Fintype.card V))) := G'.comap eV
    have eIso : G'U ≃g G' := { toEquiv := eV, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hle := hmax G'U (eIso.card_edgeFinset_eq.trans hcard)
    rwa [iso_shiftedDegreeLogSum_eq eIso] at hle

/-- Any connected finite graph maximizing `degreeLogSum` among connected graphs on `V` with the
same edge count possesses a universal vertex. -/
theorem exists_isUniversal_of_maximizes_connected_degreeLogSum [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hmax : ∀ G' : SimpleGraph V, [DecidableRel G'.Adj] → G'.Connected →
      #G'.edgeFinset = #G.edgeFinset → degreeLogSum G' ≤ degreeLogSum G) :
    ∃ v : V, G.IsUniversal v :=
  exists_isUniversal_of_maximizes_connected_degreeSum
    (strictConvexOn_shiftedMulLog_nonneg le_rfl) hconn
    fun G' _ hconn' hcard ↦ by
      simpa only [degreeLogSum_def, shiftedDegreeLogSum_def] using hmax G' hconn' hcard

end MaximizerStructure

section DeleteIncidenceSetBound

variable {V : Type*}

/-- Exact change in `shiftedDegreeLogSum c` when isolating a vertex `v` via
`G.deleteIncidenceSet v`. -/
theorem shiftedDegreeLogSum_sub_deleteIncidenceSet [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) [DecidableRel (G.deleteIncidenceSet v).Adj] (c : ℝ) :
    shiftedDegreeLogSum c G - shiftedDegreeLogSum c (G.deleteIncidenceSet v) =
      shiftedMulLog c (G.degree v) - shiftedMulLog c 0 +
        ∑ w ∈ G.neighborFinset v, deltaShiftedMulLog c (G.degree w) := by
  classical
  rw [shiftedDegreeLogSum_def, shiftedDegreeLogSum_def, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), degree_deleteIncidenceSet_self,
    Nat.cast_zero]
  congr 1
  have hsplit : ∑ w ∈ Finset.univ.erase v,
      (shiftedMulLog c (G.degree w) - shiftedMulLog c ((G.deleteIncidenceSet v).degree w)) =
      ∑ w ∈ Finset.univ.erase v,
        if w ∈ G.neighborFinset v then deltaShiftedMulLog c (G.degree w) else 0 := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_erase] at hw
    by_cases hvw : w ∈ G.neighborFinset v
    · simp only [hvw, ↓reduceIte]
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hvw
      have hpos : 1 ≤ G.degree w := hadj.degree_pos_right
      rw [degree_deleteIncidenceSet_of_adj hadj, Nat.cast_sub hpos, Nat.cast_one,
        deltaShiftedMulLog_def]
    · simp only [hvw, ↓reduceIte]
      have hnadj : ¬ G.Adj v w := (G.mem_neighborFinset v w).not.mp hvw
      rw [degree_deleteIncidenceSet_of_not_adj hw.1 hnadj, sub_self]
  rw [hsplit, Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
  intro w hw
  rw [mem_neighborFinset] at hw
  rw [Finset.mem_erase]
  exact ⟨hw.ne', Finset.mem_univ _⟩

/-- Concavity upper bound for the drop in `shiftedDegreeLogSum c` (`1 ≤ c`) upon isolating a
positive-degree vertex `v`. -/
theorem shiftedDegreeLogSum_sub_deleteIncidenceSet_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} [DecidableRel (G.deleteIncidenceSet v).Adj] {c : ℝ}
    (hc : 1 ≤ c) (hv : 0 < G.degree v) :
    shiftedDegreeLogSum c G - shiftedDegreeLogSum c (G.deleteIncidenceSet v) ≤
      shiftedMulLog c (G.degree v) - shiftedMulLog c 0 +
        (G.degree v : ℝ) * deltaShiftedMulLog c
          (((#G.edgeFinset : ℝ) + ((G.degree v).choose 2 : ℝ)) / (G.degree v : ℝ)) := by
  rw [shiftedDegreeLogSum_sub_deleteIncidenceSet G v c]
  refine add_le_add le_rfl ?_
  have hb_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hv
  have hb_ne : (G.degree v : ℝ) ≠ 0 := hb_pos.ne'
  have hj := (concaveOn_deltaShiftedMulLog_nonneg hc).le_map_sum
    (t := G.neighborFinset v) (w := fun _ ↦ (1 : ℝ) / (G.degree v : ℝ))
    (p := fun w ↦ (G.degree w : ℝ)) (fun _ _ ↦ by positivity) ?_ fun _ _ ↦ Nat.cast_nonneg _
  · simp only [smul_eq_mul, ← Finset.mul_sum, one_div] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hb_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul] at hmul
    have hsum_deg : ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) ≤
        (#G.edgeFinset : ℝ) + ((G.degree v).choose 2 : ℝ) := by
      exact_mod_cast sum_degree_neighborFinset_le G v
    have havg : (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) ≤
        ((#G.edgeFinset : ℝ) + ((G.degree v).choose 2 : ℝ)) / (G.degree v : ℝ) := by
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hsum_deg hb_pos.le
    have havg_mem : (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) ∈
        Set.Ici (0 : ℝ) := by
      change (0 : ℝ) ≤ _
      exact mul_nonneg (inv_nonneg.mpr hb_pos.le) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hrhs_mem : ((#G.edgeFinset : ℝ) + ((G.degree v).choose 2 : ℝ)) / (G.degree v : ℝ) ∈
        Set.Ici (0 : ℝ) := by
      change (0 : ℝ) ≤ _
      positivity
    have hmono := (strictMonoOn_deltaShiftedMulLog_nonneg hc).monotoneOn
      havg_mem hrhs_mem havg
    exact hmul.trans (mul_le_mul_of_nonneg_left hmono hb_pos.le)
  · rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ hb_ne]

end DeleteIncidenceSetBound

section CanonicalGraphs

/-- The complete graph `K₃` on `Fin 3` has `3` edges. -/
theorem card_edgeFinset_top_fin_three :
    #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- The complete graph `K₄` on `Fin 4` has `6` edges. -/
theorem card_edgeFinset_top_fin_four :
    #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

private lemma neighborFinset_diamondGraph_zero : diamondGraph.neighborFinset 0 = {1, 2} := by
  ext x; fin_cases x <;> simp [mem_neighborFinset, diamondGraph_adj]

private lemma neighborFinset_diamondGraph_one : diamondGraph.neighborFinset 1 = {0, 2, 3} := by
  ext x; fin_cases x <;> simp [mem_neighborFinset, diamondGraph_adj]

private lemma neighborFinset_diamondGraph_two : diamondGraph.neighborFinset 2 = {0, 1, 3} := by
  ext x; fin_cases x <;> simp [mem_neighborFinset, diamondGraph_adj]

private lemma neighborFinset_diamondGraph_three : diamondGraph.neighborFinset 3 = {1, 2} := by
  ext x; fin_cases x <;> simp [mem_neighborFinset, diamondGraph_adj]

private lemma degree_diamondGraph_zero : diamondGraph.degree 0 = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_diamondGraph_zero]; decide

private lemma degree_diamondGraph_one : diamondGraph.degree 1 = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_diamondGraph_one]; decide

private lemma degree_diamondGraph_two : diamondGraph.degree 2 = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_diamondGraph_two]; decide

private lemma degree_diamondGraph_three : diamondGraph.degree 3 = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_diamondGraph_three]; decide

/-- The diamond graph `K₄⁻` on `Fin 4` has `5` edges. -/
theorem card_edgeFinset_diamondGraph : #diamondGraph.edgeFinset = 5 := by
  have hsum := diamondGraph.sum_degrees_eq_twice_card_edges
  rw [Fin.sum_univ_four, degree_diamondGraph_zero, degree_diamondGraph_one,
    degree_diamondGraph_two, degree_diamondGraph_three] at hsum
  omega

/-- Every vertex of `K₃` lies in its non-isolated support. -/
theorem support_eq_univ_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).support = Set.univ :=
  support_top_of_nontrivial

/-- Every vertex of `K₄` lies in its non-isolated support. -/
theorem support_eq_univ_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).support = Set.univ :=
  support_top_of_nontrivial

/-- Every vertex of `diamondGraph` lies in its non-isolated support. -/
theorem support_eq_univ_diamondGraph : diamondGraph.support = Set.univ := by
  refine Set.eq_univ_of_forall fun v ↦ (diamondGraph.degree_pos_iff_mem_support v).mp ?_
  fin_cases v <;> simp [degree_diamondGraph_zero, degree_diamondGraph_one,
    degree_diamondGraph_two, degree_diamondGraph_three]

/-- For `1 ≤ m`, every vertex of `starGraph (0 : Fin (m + 1))` lies in its non-isolated support. -/
theorem support_eq_univ_starGraph {m : ℕ} (hm : 1 ≤ m) :
    (starGraph (0 : Fin (m + 1))).support = Set.univ := by
  refine Set.eq_univ_of_forall fun v ↦
    ((starGraph (0 : Fin (m + 1))).degree_pos_iff_mem_support v).mp ?_
  by_cases hv : v = 0
  · subst hv
    rw [degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
    exact hm
  · rw [degree_starGraph_of_ne_center hv]
    omega

/-- Exact value of `shiftedDegreeLogSum c (⊤ : SimpleGraph (Fin 3))`. -/
theorem shiftedDegreeLogSum_top_fin_three (c : ℝ) :
    shiftedDegreeLogSum c (⊤ : SimpleGraph (Fin 3)) = 3 * shiftedMulLog c 2 := by
  have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_top,
      Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  simp only [shiftedDegreeLogSum_def, hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- Exact value of `shiftedDegreeLogSum c (⊤ : SimpleGraph (Fin 4))`. -/
theorem shiftedDegreeLogSum_top_fin_four (c : ℝ) :
    shiftedDegreeLogSum c (⊤ : SimpleGraph (Fin 4)) = 4 * shiftedMulLog c 3 := by
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_top,
      Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  simp only [shiftedDegreeLogSum_def, hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- Exact value of `shiftedDegreeLogSum c diamondGraph`. -/
theorem shiftedDegreeLogSum_diamondGraph (c : ℝ) :
    shiftedDegreeLogSum c diamondGraph = 2 * shiftedMulLog c 3 + 2 * shiftedMulLog c 2 := by
  rw [shiftedDegreeLogSum_def, Fin.sum_univ_four, degree_diamondGraph_zero,
    degree_diamondGraph_one, degree_diamondGraph_two, degree_diamondGraph_three]
  norm_num; ring

/-- Exact value of `shiftedDegreeLogSum c (starGraph (0 : Fin (m + 1)))`. -/
theorem shiftedDegreeLogSum_starGraph (c : ℝ) (m : ℕ) :
    shiftedDegreeLogSum c (starGraph (0 : Fin (m + 1))) =
      shiftedMulLog c m + (m : ℝ) * shiftedMulLog c 1 := by
  rw [shiftedDegreeLogSum_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
    degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
  congr 1
  have hdeg : ∀ v ∈ Finset.univ.erase (0 : Fin (m + 1)),
      shiftedMulLog c ((starGraph (0 : Fin (m + 1))).degree v) = shiftedMulLog c 1 := fun v hv ↦ by
    rw [degree_starGraph_of_ne_center (Finset.mem_erase.mp hv).1, Nat.cast_one]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]

end CanonicalGraphs

section ExtremalPredicatesAndValues

variable {V W : Type*}

private lemma shiftedMulLog_one_diamond_eq_star :
    2 * shiftedMulLog 1 3 + 2 * shiftedMulLog 1 2 =
      shiftedMulLog 1 5 + 5 * shiftedMulLog 1 1 := by
  simp only [shiftedMulLog_def]
  have h4 : Real.log ((3 : ℝ) + 1) = 2 * Real.log 2 := by
    rw [show (3 : ℝ) + 1 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h6 : Real.log ((5 : ℝ) + 1) = Real.log 2 + Real.log 3 := by
    rw [show (5 : ℝ) + 1 = (2 : ℝ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h4, h6]; norm_num; ring

/-- Exact algebraic difference `extremalHCVal c n m - extremalHCVal c n (m - b)` when `m ≠ 3`,
`m - b ≠ 3`, `b ≤ m`, and `m < n`, matching the `RHS(m, b, c)` expression. -/
theorem extremalHCVal_sub_eq (c : ℝ) {n m b : ℕ} (hm3 : m ≠ 3) (hmb3 : m - b ≠ 3)
    (hbm : b ≤ m) (hmn : m < n) :
    extremalHCVal c n m - extremalHCVal c n (m - b) =
      shiftedMulLog c m - shiftedMulLog c ((m : ℝ) - b) +
        (b : ℝ) * deltaShiftedMulLog c 1 := by
  rw [extremalHCVal_def, extremalHCVal_def]
  simp only [hm3, hmb3, ↓reduceIte]
  have h1 : m + 1 ≤ n := hmn
  have h2 : (m - b) + 1 ≤ n := by omega
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  rw [Nat.cast_sub hbm, deltaShiftedMulLog_def, sub_self]
  ring

/-- Exact algebraic difference `extremalH1Val m - extremalH1Val (m - b)` when `m ∉ {3, 6}`,
`m - b ∉ {3, 6}`, and `b ≤ m`. -/
theorem extremalH1Val_sub_eq {m b : ℕ} (hm3 : m ≠ 3) (hm6 : m ≠ 6) (hmb3 : m - b ≠ 3)
    (hmb6 : m - b ≠ 6) (hbm : b ≤ m) :
    extremalH1Val m - extremalH1Val (m - b) =
      shiftedMulLog 1 m - shiftedMulLog 1 ((m : ℝ) - b) +
        (b : ℝ) * deltaShiftedMulLog 1 1 := by
  rw [extremalH1Val_def, extremalH1Val_def]
  simp only [hm3, hm6, hmb3, hmb6, ↓reduceIte]
  rw [Nat.cast_sub hbm, deltaShiftedMulLog_def, sub_self, shiftedMulLog_one_zero]
  ring

private lemma nonempty_iso_congr_left {V' W' X' : Type*} {A : SimpleGraph V'}
    {B : SimpleGraph W'} {C : SimpleGraph X'} (e : A ≃g B) :
    Nonempty (A ≃g C) ↔ Nonempty (B ≃g C) :=
  ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

private lemma nonempty_iso_congr_right {V' W' X' : Type*} {A : SimpleGraph V'}
    {B : SimpleGraph W'} {C : SimpleGraph X'} (e : B ≃g C) :
    Nonempty (A ≃g B) ↔ Nonempty (A ≃g C) :=
  ⟨fun ⟨f⟩ ↦ ⟨f.trans e⟩, fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩⟩

/-- `IsExtremalC1 m` is invariant under graph isomorphism. -/
theorem iso_isExtremalC1_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (m : ℕ) :
    IsExtremalC1 m G ↔ IsExtremalC1 m H := by
  have hsup := isoInduceSupport e
  simp only [isExtremalC1_def]
  split_ifs
  · exact nonempty_iso_congr_left hsup
  · exact or_congr (nonempty_iso_congr_left hsup) (nonempty_iso_congr_left hsup)
  · exact nonempty_iso_congr_left hsup
  · exact nonempty_iso_congr_left hsup

/-- For positive edge count `1 ≤ m`, the non-exceptional branch of `IsExtremalC1 m G` simplifies
directly to `G.induce G.support ≃g starGraph (0 : Fin (m + 1))`. -/
theorem isExtremalC1_iff_of_pos {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph V) :
    IsExtremalC1 m G ↔
      if m = 3 then Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 3)))
      else if m = 5 then Nonempty (G.induce G.support ≃g diamondGraph) ∨
        Nonempty (G.induce G.support ≃g starGraph (0 : Fin 6))
      else if m = 6 then Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin 4)))
      else Nonempty (G.induce G.support ≃g starGraph (0 : Fin (m + 1))) := by
  rw [isExtremalC1_def]
  split_ifs
  · rfl
  · rfl
  · rfl
  · exact nonempty_iso_congr_right (isoInduceUniv (support_eq_univ_starGraph hm))

/-- When `G` has no isolated vertices (`G.support = Set.univ`), `IsExtremalC1 m G` characterizes `G`
directly up to graph isomorphism (omitting `.induce G.support`). -/
theorem isExtremalC1_iff_of_support_eq_univ {m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph V}
    (hsupp : G.support = Set.univ) :
    IsExtremalC1 m G ↔
      if m = 3 then Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)))
      else if m = 5 then Nonempty (G ≃g diamondGraph) ∨
        Nonempty (G ≃g starGraph (0 : Fin 6))
      else if m = 6 then Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4)))
      else Nonempty (G ≃g starGraph (0 : Fin (m + 1))) := by
  rw [isExtremalC1_iff_of_pos hm G]
  have hsup := isoInduceUniv hsupp
  split_ifs
  · exact nonempty_iso_congr_left hsup
  · exact or_congr (nonempty_iso_congr_left hsup) (nonempty_iso_congr_left hsup)
  · exact nonempty_iso_congr_left hsup
  · exact nonempty_iso_congr_left hsup

/-- Any graph satisfying `IsExtremalC1 m G` has a threshold induced subgraph on its support
(and hence is a threshold graph when finite). -/
theorem isExtremalC1_isThresholdGraph [Finite V] {m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph V}
    (hG : IsExtremalC1 m G) : G.IsThresholdGraph := by
  classical
  obtain ⟨_⟩ := nonempty_fintype V
  obtain ⟨e_bot⟩ := exists_iso_sum_bot_of_card_verts_ge (G := G) (H :=
    G.induce G.support) ⟨SimpleGraph.Iso.refl⟩
  rw [isExtremalC1_iff_of_pos hm G] at hG
  have hsup_thresh : (G.induce G.support).IsThresholdGraph := by
    split_ifs at hG
    · obtain ⟨e⟩ := hG; exact (e.isThresholdGraph_iff).mpr isThresholdGraph_top
    · rcases hG with h1 | h2
      · obtain ⟨e⟩ := h1; exact (e.isThresholdGraph_iff).mpr isThresholdGraph_diamondGraph
      · obtain ⟨e⟩ := h2; exact (e.isThresholdGraph_iff).mpr (isThresholdGraph_starGraph 5)
    · obtain ⟨e⟩ := hG; exact (e.isThresholdGraph_iff).mpr isThresholdGraph_top
    · obtain ⟨e⟩ := hG; exact (e.isThresholdGraph_iff).mpr (isThresholdGraph_starGraph m)
  exact (e_bot.isThresholdGraph_iff).mpr (hsup_thresh.sum_bot _)

/-- `K₃` satisfies `IsExtremalC1 3`. -/
theorem isExtremalC1_top_fin_three : IsExtremalC1 3 (⊤ : SimpleGraph (Fin 3)) := by
  rw [isExtremalC1_def]; simp only [↓reduceIte]; exact ⟨isoInduceUniv support_eq_univ_top_fin_three⟩

/-- `diamondGraph` satisfies `IsExtremalC1 5`. -/
theorem isExtremalC1_diamondGraph : IsExtremalC1 5 diamondGraph := by
  rw [isExtremalC1_def]; simp only [Nat.reduceEqDiff, ↓reduceIte]
  exact Or.inl ⟨isoInduceUniv support_eq_univ_diamondGraph⟩

/-- `starGraph (0 : Fin 6)` satisfies `IsExtremalC1 5`. -/
theorem isExtremalC1_starGraph_six : IsExtremalC1 5 (starGraph (0 : Fin 6)) := by
  rw [isExtremalC1_def]; simp only [Nat.reduceEqDiff, ↓reduceIte]
  exact Or.inr ⟨isoInduceUniv (support_eq_univ_starGraph (m := 5) (by omega))⟩

/-- `K₄` satisfies `IsExtremalC1 6`. -/
theorem isExtremalC1_top_fin_four : IsExtremalC1 6 (⊤ : SimpleGraph (Fin 4)) := by
  rw [isExtremalC1_def]; simp only [Nat.reduceEqDiff, ↓reduceIte]
  exact ⟨isoInduceUniv support_eq_univ_top_fin_four⟩

/-- For `m ∉ {3, 6}`, `starGraph (0 : Fin (m + 1))` satisfies `IsExtremalC1 m`. -/
theorem isExtremalC1_starGraph {m : ℕ} (hm3 : m ≠ 3) (hm6 : m ≠ 6) :
    IsExtremalC1 m (starGraph (0 : Fin (m + 1))) := by
  by_cases hm5 : m = 5
  · subst hm5; exact isExtremalC1_starGraph_six
  · simp only [isExtremalC1_def, hm3, hm5, hm6, ↓reduceIte]; exact ⟨Iso.refl⟩

/-- Any graph satisfying `IsExtremalC1 m G` has exactly `m` edges. -/
theorem isExtremalC1_card_edgeFinset_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hG : IsExtremalC1 m G) : #G.edgeFinset = m := by
  classical
  rw [← G.card_edgeFinset_induce_support]
  rw [isExtremalC1_def] at hG
  split_ifs at hG with hm3 hm5 hm6
  · subst hm3; obtain ⟨e⟩ := hG; rw [e.card_edgeFinset_eq, card_edgeFinset_top_fin_three]
  · subst hm5
    rcases hG with h1 | h2
    · obtain ⟨e⟩ := h1; rw [e.card_edgeFinset_eq, card_edgeFinset_diamondGraph]
    · obtain ⟨e⟩ := h2
      rw [e.card_edgeFinset_eq, SimpleGraph.card_edgeFinset_starGraph (0 : Fin 6),
        Fintype.card_fin]
  · subst hm6; obtain ⟨e⟩ := hG; rw [e.card_edgeFinset_eq, card_edgeFinset_top_fin_four]
  · obtain ⟨e⟩ := hG
    rw [e.card_edgeFinset_eq, card_edgeFinset_induce_support,
      SimpleGraph.card_edgeFinset_starGraph (0 : Fin (m + 1)), Fintype.card_fin]
    omega

/-- Any graph satisfying `IsExtremalC1 m G` achieves `shiftedDegreeLogSum 1 G = extremalH1Val m`. -/
theorem isExtremalC1_shiftedDegreeLogSum_one_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hG : IsExtremalC1 m G) :
    shiftedDegreeLogSum 1 G = extremalH1Val m := by
  classical
  rw [← shiftedDegreeLogSum_induce_support_one G, extremalH1Val_def]
  rw [isExtremalC1_def] at hG
  split_ifs at hG with hm3 hm5 hm6
  · obtain ⟨e⟩ := hG
    simp only [hm3, ↓reduceIte, iso_shiftedDegreeLogSum_eq e 1, shiftedDegreeLogSum_top_fin_three 1]
  · subst hm5
    rcases hG with h1 | h2
    · obtain ⟨e⟩ := h1
      rw [iso_shiftedDegreeLogSum_eq e 1, shiftedDegreeLogSum_diamondGraph 1,
        shiftedMulLog_one_diamond_eq_star]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]
    · obtain ⟨e⟩ := h2
      rw [iso_shiftedDegreeLogSum_eq e 1, shiftedDegreeLogSum_starGraph 1 5]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]
  · obtain ⟨e⟩ := hG
    subst hm6
    simp only [Nat.reduceEqDiff, ↓reduceIte, iso_shiftedDegreeLogSum_eq e 1,
      shiftedDegreeLogSum_top_fin_four 1]
  · obtain ⟨e⟩ := hG
    simp only [hm3, hm6, ↓reduceIte]
    rw [iso_shiftedDegreeLogSum_eq e 1, shiftedDegreeLogSum_induce_support_one,
      shiftedDegreeLogSum_starGraph 1 m]

/-- `IsExtremalCGe2 n m` is invariant under graph isomorphism. -/
theorem iso_isExtremalCGe2_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (n m : ℕ) : IsExtremalCGe2 n m G ↔ IsExtremalCGe2 n m H := by
  simp only [isExtremalCGe2_def]
  split_ifs <;> exact nonempty_iso_congr_left e

/-- The canonical graph `K₃ ⊕g ⊥_{n-3}` satisfies `IsExtremalCGe2 n 3`. -/
theorem isExtremalCGe2_top_fin_three_sum_bot (n : ℕ) :
    IsExtremalCGe2 n 3 ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3)))) := by
  rw [isExtremalCGe2_def]; simp only [↓reduceIte]; exact ⟨Iso.refl⟩

/-- For `m ≠ 3`, the canonical graph `S_{m+1} ⊕g ⊥_{n-m-1}` satisfies `IsExtremalCGe2 n m`. -/
theorem isExtremalCGe2_starGraph_sum_bot {n m : ℕ} (hm3 : m ≠ 3) :
    IsExtremalCGe2 n m
      (starGraph (0 : Fin (m + 1)) ⊕g (⊥ : SimpleGraph (Fin (n - (m + 1))))) := by
  rw [isExtremalCGe2_def]; simp only [hm3, ↓reduceIte]; exact ⟨Iso.refl⟩

private lemma card_edgeFinset_sum_bot [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G ⊕g (⊥ : SimpleGraph W)).Adj] :
    #(G ⊕g (⊥ : SimpleGraph W)).edgeFinset = #G.edgeFinset := by
  rw [← card_edgeSet,
    Fintype.card_congr (edgeSetSumEquiv (G := G) (H := (⊥ : SimpleGraph W))),
    Fintype.card_sum, card_edgeSet, card_edgeSet, edgeFinset_bot, Finset.card_empty, add_zero]

/-- Any graph satisfying `IsExtremalCGe2 n m G` has `m` edges. -/
theorem isExtremalCGe2_card_edgeFinset_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n m : ℕ} (hG : IsExtremalCGe2 n m G) : #G.edgeFinset = m := by
  classical
  rw [isExtremalCGe2_def] at hG
  split_ifs at hG with hm3
  · obtain ⟨e⟩ := hG
    rw [e.card_edgeFinset_eq, card_edgeFinset_sum_bot, card_edgeFinset_top_fin_three, hm3]
  · obtain ⟨e⟩ := hG
    rw [e.card_edgeFinset_eq, card_edgeFinset_sum_bot,
      SimpleGraph.card_edgeFinset_starGraph (0 : Fin (m + 1)), Fintype.card_fin]
    omega

/-- Any graph satisfying `IsExtremalCGe2 n m G` with `m < n` has `n` vertices. -/
theorem isExtremalCGe2_card_verts_eq [Fintype V] {G : SimpleGraph V}
    {n m : ℕ} (hG : IsExtremalCGe2 n m G) (hmn : m < n) : Fintype.card V = n := by
  rw [isExtremalCGe2_def] at hG
  split_ifs at hG with hm3
  · obtain ⟨e⟩ := hG; have hc :=
    e.card_eq; simp only [Fintype.card_sum, Fintype.card_fin] at hc; omega
  · obtain ⟨e⟩ := hG; have hc :=
    e.card_eq; simp only [Fintype.card_sum, Fintype.card_fin] at hc; omega

/-- Any graph satisfying `IsExtremalCGe2 n m G` achieves
`shiftedDegreeLogSum c G = extremalHCVal c n m`. -/
theorem isExtremalCGe2_shiftedDegreeLogSum_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n m : ℕ} (hG : IsExtremalCGe2 n m G) (c : ℝ) :
    shiftedDegreeLogSum c G = extremalHCVal c n m := by
  classical
  rw [extremalHCVal_def]
  rw [isExtremalCGe2_def] at hG
  split_ifs at hG with hm3
  · obtain ⟨e⟩ := hG
    simp only [hm3, ↓reduceIte]
    rw [iso_shiftedDegreeLogSum_eq e c, shiftedDegreeLogSum_sum_bot,
      shiftedDegreeLogSum_top_fin_three,
      Fintype.card_fin]
  · obtain ⟨e⟩ := hG
    simp only [hm3, ↓reduceIte]
    rw [iso_shiftedDegreeLogSum_eq e c, shiftedDegreeLogSum_sum_bot, shiftedDegreeLogSum_starGraph,
      Fintype.card_fin]

/-- `diamondGraph.induce diamondGraph.support` is not isomorphic to `starGraph (0 : Fin 6)`. -/
theorem not_iso_diamondGraph_starGraph :
    ¬ Nonempty (diamondGraph.induce diamondGraph.support ≃g starGraph (0 : Fin 6)) := by
  rintro ⟨e⟩
  have hcard : Fintype.card diamondGraph.support = 6 := by
    simpa only [Fintype.card_fin] using e.card_eq
  have hle : Fintype.card diamondGraph.support ≤ 4 := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (· ∈ diamondGraph.support)
  omega

/-- `(⊤ : SimpleGraph (Fin 3))` is not isomorphic to `starGraph (0 : Fin 4)`. -/
theorem not_iso_top_fin_three_starGraph :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g starGraph (0 : Fin 4)) := by
  rintro ⟨e⟩
  have hcard : Fintype.card (Fin 3) = Fintype.card (Fin 4) := e.card_eq
  simp only [Fintype.card_fin] at hcard; omega

/-- `(⊤ : SimpleGraph (Fin 4))` is not isomorphic to `starGraph (0 : Fin 7)`. -/
theorem not_iso_top_fin_four_starGraph :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g starGraph (0 : Fin 7)) := by
  rintro ⟨e⟩
  have hcard : Fintype.card (Fin 4) = Fintype.card (Fin 7) := e.card_eq
  simp only [Fintype.card_fin] at hcard; omega

/-- `(⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3)))` is never isomorphic to
`starGraph (0 : Fin 4) ⊕g (⊥ : SimpleGraph (Fin (n - 4)))`. -/
theorem not_iso_top_fin_three_sum_bot_starGraph (n : ℕ) :
    ¬ Nonempty (((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3)))) ≃g
      (starGraph (0 : Fin 4) ⊕g (⊥ : SimpleGraph (Fin (n - 4))))) := by
  classical
  rintro ⟨e⟩
  have hdeg := e.symm.degree_eq (.inl 0)
  have hrhs : (starGraph (0 : Fin 4) ⊕g (⊥ : SimpleGraph (Fin (n - 4)))).degree (.inl 0) = 3 := by
    rw [degree_sum_inl, degree_starGraph_center, Fintype.card_fin]
  rcases hpre : e.symm (.inl 0) with v | w
  · have hlhs : ((⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊥ : SimpleGraph (Fin (n - 3)))).degree (.inl v) = 2 := by
      rw [degree_sum_inl, ← card_neighborFinset_eq_degree, neighborFinset_top,
        Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    rw [hpre, hlhs, hrhs] at hdeg; omega
  · have hlhs : ((⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊥ : SimpleGraph (Fin (n - 3)))).degree (.inr w) = 0 := by
      rw [degree_sum_inr]
      exact (IsIsolated.bot : (⊥ : SimpleGraph (Fin (n - 3))).IsIsolated w).degree_eq_zero
    rw [hpre, hlhs, hrhs] at hdeg; omega

end ExtremalPredicatesAndValues

end Papers.arxiv_2205_03357
