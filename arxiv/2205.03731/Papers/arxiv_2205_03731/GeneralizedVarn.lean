module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03731.Codes
public import Papers.arxiv_2205_03731.PerronLimits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified-Cost Channel and Generalized Varn Trees (`arXiv:2205.03731v1`, Section V.B)

This module formalizes Section V.B (`paper.tex:817, 833, 881-898`) of Liu–Li–Huang–Siegel
(`arXiv:2205.03731v1`): modified edge costs `w'(e_{ij}) = -log₂ P_{ij}` (`modifiedCostChannel`),
the unit-Kraft property `∑_{j : i → j} 2^{-w'(i,j)} = 1`, absence of cost-0 cycles when
`1 < λ(0)`, the `VarnTree` expansion and pruning construction (`varnBaseTree`, `varnExpandStep`,
`exists_varnTree_ge`, `varnPrune`), and `generalizedVarnCode : FSCode ch X q`.
See `GeneralizedVarnExamples.lean` for Lemma 10, Remark 3, and Example 2.

## Main declarations

- `modifiedCost`, `modifiedCostChannel`, `IsUnitKraftChannel`, `modifiedChannel_noCostZeroCycle`.
- `VarnTree`, `varnBaseTree`, `varnExpandStep`, `exists_varnTree_ge`, `varnPrune`,
  `generalizedVarnCode`.

## Source correspondence

- `paper.tex:817, 833, 881-898`: modified costs and the generalized
  Varn tree construction (`state::lemma::generalized_varn`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open ProbabilityTheory TauCeti
open scoped BigOperators Matrix

section ModifiedCostChannel

variable {V : Type*} [Fintype V]

/-- Modified edge cost $w'(e_{ij}) = -\log_2 P_{ij}$ along edges of `ch.graph`
(`paper.tex:817, 895`). -/
def modifiedCost (ch : CostlyChannel V) (P : Matrix V V ℝ) (i j : V) : ℝ := by
  classical exact if ch.graph.Adj i j then -Real.logb 2 (P i j) else 0

lemma modifiedCost_def (ch : CostlyChannel V) [DecidableRel ch.graph.Adj] (P : Matrix V V ℝ) :
    modifiedCost ch P = fun i j ↦ if ch.graph.Adj i j then -Real.logb 2 (P i j) else 0 := by
  classical ext i j; simp only [modifiedCost]; split_ifs <;> rfl

@[simp]
lemma modifiedCost_apply (ch : CostlyChannel V) [DecidableRel ch.graph.Adj] (P : Matrix V V ℝ)
    (i j : V) :
    modifiedCost ch P i j = if ch.graph.Adj i j then -Real.logb 2 (P i j) else 0 := by
  rw [modifiedCost_def]

lemma modifiedCost_apply_of_adj {ch : CostlyChannel V} {P : Matrix V V ℝ} {i j : V}
    (h : ch.graph.Adj i j) : modifiedCost ch P i j = -Real.logb 2 (P i j) := by
  classical simp [h]

lemma modifiedCost_apply_of_not_adj {ch : CostlyChannel V} {P : Matrix V V ℝ} {i j : V}
    (h : ¬ ch.graph.Adj i j) : modifiedCost ch P i j = 0 := by
  classical simp [h]

lemma modifiedCost_nonneg (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (i j : V) : 0 ≤ modifiedCost ch P i j := by
  classical
  rw [modifiedCost_apply]; split_ifs with hij
  · have hpos : 0 < P i j := (hP_supp i j).mpr hij
    have hle1 : P i j ≤ 1 := (Finset.single_le_sum (fun k _ ↦ hP_stoch.nonneg i k)
      (Finset.mem_univ j)).trans_eq (hP_stoch.row_sum i)
    rw [Real.logb, neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos.le hle1)
      (Real.log_pos (by norm_num)).le
  · exact le_rfl

lemma two_rpow_neg_modifiedCost_eq (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j) {i j : V} (hij : ch.graph.Adj i j) :
    (2 : ℝ) ^ (-modifiedCost ch P i j) = P i j := by
  rw [modifiedCost_apply_of_adj hij, neg_neg]
  exact Real.rpow_logb zero_lt_two (by norm_num) ((hP_supp i j).mpr hij)

lemma sum_two_rpow_neg_modifiedCost_eq_one (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    [DecidableRel ch.graph.Adj] (i : V) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ ch.graph.Adj i j),
      (2 : ℝ) ^ (-modifiedCost ch P i j) = 1 := by
  have hcongr : ∑ j ∈ Finset.univ.filter (fun j ↦ ch.graph.Adj i j),
      (2 : ℝ) ^ (-modifiedCost ch P i j) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ ch.graph.Adj i j), P i j :=
    Finset.sum_congr rfl fun j hj ↦
      two_rpow_neg_modifiedCost_eq ch hP_supp (Finset.mem_filter.mp hj).2
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ ch.graph.Adj i j), P i j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ le_antisymm
      (not_lt.mp fun hp ↦ (Finset.mem_filter.mp hj).2 ((hP_supp i j).mp hp))
      (hP_stoch.nonneg i j)
  rw [hcongr, ← add_zero (∑ j ∈ Finset.univ.filter (fun j ↦ ch.graph.Adj i j), P i j), ← hzero,
    Finset.sum_filter_add_sum_filter_not, hP_stoch.row_sum i]

/-- The modified-cost channel `w'(e_{ij}) = -log₂ P_{ij}` on `ch.graph` (`paper.tex:817, 895`). -/
@[expose] def modifiedCostChannel (ch : CostlyChannel V) (P : Matrix V V ℝ)
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j) :
    CostlyChannel V where
  graph := ch.graph
  cost := modifiedCost ch P
  cost_nonneg := modifiedCost_nonneg ch hP_stoch hP_supp
  irreducible := ch.irreducible

@[simp]
lemma modifiedCostChannel_graph (ch : CostlyChannel V) (P : Matrix V V ℝ)
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j) :
    (modifiedCostChannel ch P hP_stoch hP_supp).graph = ch.graph := rfl

@[simp]
lemma modifiedCostChannel_cost (ch : CostlyChannel V) (P : Matrix V V ℝ)
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j) :
    (modifiedCostChannel ch P hP_stoch hP_supp).cost = modifiedCost ch P := rfl

lemma walkCost_modifiedCostChannel_eq_edgeSeqCost (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    walkCost (modifiedCostChannel ch P hP_stoch hP_supp) p =
      edgeSeqCost (modifiedCostChannel ch P hP_stoch hP_supp) (walkEdges ch p) := by
  rw [← edgeSeqCost_walkEdges (modifiedCostChannel ch P hP_stoch hP_supp) p]; rfl

private lemma head_source_and_step_of_pos_walk {W : Type*} {Q : W → W → Type*} :
    ∀ {s t : W} (p : ArrowWalk Q s t), 1 ≤ p.length →
      (∃ a ∈ p.arrows, a.1 = s) ∧
        ∀ a ∈ p.arrows, a.2.1 = t ∨ ∃ b ∈ p.arrows, b.1 = a.2.1 := by
  let _ : Quiver W := ⟨Q⟩
  intro s t p hp
  induction p with
  | nil => simp at hp
  | @cons u v q e ih =>
    cases q with
    | nil =>
      refine ⟨⟨⟨s, v, e⟩, by simp, rfl⟩, fun a ha ↦ Or.inl ?_⟩
      simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_singleton] at ha
      rw [ha]
    | @cons w _ q' e' =>
      obtain ⟨⟨a₀, ha₀_mem, ha₀_src⟩, hstep⟩ := ih (by simp)
      refine ⟨⟨a₀, by rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha₀_mem, ha₀_src⟩,
        fun a ha ↦ ?_⟩
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · rcases hstep a ha with h | ⟨b, hb_mem, hb_src⟩
        · exact Or.inr ⟨⟨u, v, e⟩, by simp, h.symm⟩
        · exact Or.inr ⟨b, by rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ hb_mem,
            hb_src⟩
      · exact Or.inl rfl

private lemma arrowWalk_mem_set_of_closed {W : Type*} {Q : W → W → Type*} (S : Set W)
    (hc : ∀ x ∈ S, ∀ y, Nonempty (Q x y) → y ∈ S) :
    ∀ {s t : W}, ArrowWalk Q s t → s ∈ S → t ∈ S := by
  let _ : Quiver W := ⟨Q⟩
  intro s t p hs; induction p with | nil => exact hs | @cons u v _ e ih => exact hc u ih v ⟨e⟩

/-- Whenever `1 < λ(0)`, the modified-cost channel has no cost-0 cycle. -/
theorem modifiedChannel_noCostZeroCycle (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) :
    NoCostZeroCycle (modifiedCostChannel ch P hP_stoch hP_supp) := by
  classical
  rw [noCostZeroCycle_def, hasCostZeroCycle_def]
  rintro ⟨v, c, hc_len, hc_cost⟩; have : Nonempty V := ⟨v⟩
  have hc0 := (walkCost_eq_zero_iff (modifiedCostChannel ch P hP_stoch hP_supp) c).mp hc_cost
  have hP1 : ∀ a ∈ c.arrows, P a.1 a.2.1 = 1 := fun a ha ↦ by
    have hadj : ch.graph.Adj a.1 a.2.1 := a.2.2.down
    have h0 := hc0 a ha
    rw [modifiedCostChannel_cost, modifiedCost_apply_of_adj hadj, neg_eq_zero] at h0
    have hpow := Real.rpow_logb zero_lt_two (by norm_num) ((hP_supp a.1 a.2.1).mpr hadj)
    rw [h0, Real.rpow_zero] at hpow; exact hpow.symm
  have huniq : ∀ a ∈ c.arrows, ∀ y : V, ch.graph.Adj a.1 y → y = a.2.1 := fun a ha y hay ↦ by
    by_contra hne; have hpos : 0 < P a.1 y := (hP_supp a.1 y).mpr hay
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({a.2.1, y} : Finset V)) fun j _ _ ↦ hP_stoch.nonneg a.1 j
    rw [Finset.sum_pair (Ne.symm hne)] at hpair; linarith [hP1 a ha, hP_stoch.row_sum a.1]
  obtain ⟨⟨a₀, ha₀_mem, ha₀_src⟩, hstep⟩ := head_source_and_step_of_pos_walk c hc_len
  let S : Set V := {x : V | ∃ a ∈ c.arrows, a.1 = x}
  have hall_S : ∀ w : V, w ∈ S := fun w ↦ arrowWalk_mem_set_of_closed S (by
      rintro x ⟨a, ha_mem, rfl⟩ y ⟨hy⟩; obtain rfl := huniq a ha_mem y hy.down
      rcases hstep a ha_mem with h | ⟨b, hb_mem, hb_src⟩
      · exact ⟨a₀, ha₀_mem, ha₀_src.trans h.symm⟩
      · exact ⟨b, hb_mem, hb_src⟩) (nonempty_arrowWalk ch v w).some ⟨a₀, ha₀_mem, ha₀_src⟩
  have hmul : costEnumMatrix ch 0 *ᵥ (fun _ : V ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
    ext w; obtain ⟨a, ha_mem, rfl⟩ := hall_S w
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a.2.1]
    · exact (costEnumMatrix_apply_of_adj ch (S := 0) a.2.2.down).trans (by simp)
    · intro y _ hne; exact costEnumMatrix_apply_of_not_adj ch fun hay ↦ hne (huniq a ha_mem y hay)
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hroot : perronRootS ch 0 = 1 := by
    rw [perronRootS_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec (costEnumMatrix_isIrreducible ch 0)
      zero_le_one (fun _ ↦ zero_lt_one) hmul
  linarith

lemma modifiedCost_maxentropicKernel [Nonempty V] (ch : CostlyChannel V) (S : ℝ) {i j : V}
    (hij : ch.graph.Adj i j) :
    modifiedCost ch (maxentropicKernel ch S) i j =
      S * ch.cost i j + Real.logb 2 (perronRootS ch S) +
        Real.logb 2 (rightPerronVec ch S i) - Real.logb 2 (rightPerronVec ch S j) := by
  rw [modifiedCost_apply_of_adj hij, maxentropicKernel_apply, costEnumMatrix_apply_of_adj ch hij]
  have hnum := mul_pos (Real.rpow_pos_of_pos zero_lt_two (-S * ch.cost i j))
    (rightPerronVec_pos ch S j)
  have hden := mul_pos (perronRootS_pos ch S) (rightPerronVec_pos ch S i)
  rw [Real.logb_div hnum.ne' hden.ne',
    Real.logb_mul (Real.rpow_pos_of_pos zero_lt_two _).ne' (rightPerronVec_pos ch S j).ne',
    Real.logb_mul (perronRootS_pos ch S).ne' (rightPerronVec_pos ch S i).ne',
    Real.logb_rpow zero_lt_two (by norm_num)]
  ring

lemma walkCost_modifiedCostChannel_maxentropic [Nonempty V] (ch : CostlyChannel V) (S : ℝ)
    {s t : V} (p : ArrowWalk ch.graph.AdjHom s t) :
    walkCost (modifiedCostChannel ch (maxentropicKernel ch S)
        (isStochasticMatrix_maxentropicKernel ch S)
        (fun _ _ ↦ maxentropicKernel_pos_iff_adj ch)) p =
      S * walkCost ch p + (p.length : ℝ) * Real.logb 2 (perronRootS ch S) +
        Real.logb 2 (rightPerronVec ch S s) - Real.logb 2 (rightPerronVec ch S t) := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  induction p with
  | nil => simp [walkCost_modifiedCostChannel_eq_edgeSeqCost]
  | @cons u v q e ih =>
    have hc : walkCost (modifiedCostChannel ch (maxentropicKernel ch S)
          (isStochasticMatrix_maxentropicKernel ch S)
          (fun _ _ ↦ maxentropicKernel_pos_iff_adj ch)) (q.cons e) =
        walkCost (modifiedCostChannel ch (maxentropicKernel ch S)
          (isStochasticMatrix_maxentropicKernel ch S)
          (fun _ _ ↦ maxentropicKernel_pos_iff_adj ch)) q +
          modifiedCost ch (maxentropicKernel ch S) u v := by
      simp [walkCost_modifiedCostChannel_eq_edgeSeqCost, walkEdges_cons, edgeSeqCost_def]
    have hlen : ArrowWalk.length (q.cons e) = q.length + 1 := rfl
    rw [hc, ih, modifiedCost_maxentropicKernel ch S e.down, walkCost_cons, hlen, Nat.cast_succ]
    ring

lemma edgeFlowAvgCost_modifiedCostChannel_maxentropic [Nonempty V] (ch : CostlyChannel V) (S : ℝ)
    {P_e : V × V → ℝ} (hP : IsStationaryEdgeFlow ch P_e) :
    edgeFlowAvgCost (modifiedCostChannel ch (maxentropicKernel ch S)
        (isStochasticMatrix_maxentropicKernel ch S)
        (fun _ _ ↦ maxentropicKernel_pos_iff_adj ch)) P_e =
      S * edgeFlowAvgCost ch P_e + Real.logb 2 (perronRootS ch S) := by
  rw [edgeFlowAvgCost_def, edgeFlowAvgCost_def, Finset.mul_sum]
  have htel : ∑ i : V, ∑ j : V, P_e (i, j) *
      (Real.logb 2 (rightPerronVec ch S i) - Real.logb 2 (rightPerronVec ch S j)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hL : ∑ i : V, ∑ j : V, P_e (i, j) * Real.logb 2 (rightPerronVec ch S i) =
        ∑ i : V, (∑ j : V, P_e (i, j)) * Real.logb 2 (rightPerronVec ch S i) :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    have hR : ∑ i : V, ∑ j : V, P_e (i, j) * Real.logb 2 (rightPerronVec ch S j) =
        ∑ j : V, (∑ i : V, P_e (j, i)) * Real.logb 2 (rightPerronVec ch S j) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul, ← edgeFlowVertexMarginal_apply P_e j, ← hP.flow_conservation j]
    rw [hL, hR, sub_self]
  have hterm : ∀ i j : V, P_e (i, j) * modifiedCost ch (maxentropicKernel ch S) i j =
      S * (P_e (i, j) * ch.cost i j) + P_e (i, j) * Real.logb 2 (perronRootS ch S) +
        P_e (i, j) * (Real.logb 2 (rightPerronVec ch S i) -
          Real.logb 2 (rightPerronVec ch S j)) := fun i j ↦ by
    by_cases hij : ch.graph.Adj i j
    · rw [modifiedCost_maxentropicKernel ch S hij]; ring
    · rw [hP.eq_zero_of_not_adj hij]; simp
  have hsum1 : ∑ i : V, ∑ j : V, P_e (i, j) = 1 := by
    simpa [Fintype.sum_prod_type] using hP.isProbDist.sum_eq_one
  have hconst : ∑ i : V, ∑ j : V, P_e (i, j) * Real.logb 2 (perronRootS ch S) =
      Real.logb 2 (perronRootS ch S) := by simp_rw [← Finset.sum_mul, hsum1, one_mul]
  simp_rw [modifiedCostChannel_cost, hterm, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun i _ ↦ Finset.mul_sum _ _ _), hconst, htel, add_zero]

end ModifiedCostChannel

section GeneralizedVarnTree

variable {V : Type*} [Fintype V]

/-- A directed walk on `ch.graph` rooted at `v_k` with arbitrary target vertex. -/
abbrev RootedWalk (ch : CostlyChannel V) (v_k : V) : Type _ :=
  Σ t : V, ArrowWalk ch.graph.AdjHom v_k t

/-- Unit-Kraft transition property: for every state `i`,
$\sum_{j : i \to j} 2^{-w'(e_{ij})} = 1$. -/
def IsUnitKraftChannel (w'_ch : CostlyChannel V) : Prop := by
  classical exact
    ∀ i : V, (∑ j : V, if w'_ch.graph.Adj i j then (2 : ℝ) ^ (-w'_ch.cost i j) else 0) = 1

lemma isUnitKraftChannel_def (w'_ch : CostlyChannel V) [DecidableRel w'_ch.graph.Adj] :
    IsUnitKraftChannel w'_ch ↔
      ∀ i : V, (∑ j : V, if w'_ch.graph.Adj i j then (2 : ℝ) ^ (-w'_ch.cost i j) else 0) = 1 := by
  classical simp only [IsUnitKraftChannel]; congr!

lemma isUnitKraftChannel_modifiedCostChannel (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j) :
    IsUnitKraftChannel (modifiedCostChannel ch P hP_stoch hP_supp) := by
  classical
  rw [isUnitKraftChannel_def]
  intro i
  rw [← Finset.sum_filter (p := fun j ↦ (modifiedCostChannel ch P hP_stoch hP_supp).graph.Adj i j)]
  exact sum_two_rpow_neg_modifiedCost_eq_one ch hP_stoch hP_supp i

/-- A generalized Varn prefix-free walk tree rooted at `v_k` satisfying the Kraft equality
$\sum_{\ell \in \mathrm{leaves}} 2^{-W'(\ell)} = 1$ (`paper.tex:892-898`). -/
@[ext]
structure VarnTree (w'_ch : CostlyChannel V) (v_k : V) where
  /-- Finite nonempty set of prefix-free leaves starting at `v_k`. -/
  leaves : Finset (RootedWalk w'_ch v_k)
  /-- The leaf set is nonempty. -/
  nonempty : leaves.Nonempty
  /-- Every leaf walk has length at least `1`. -/
  pos_length : ∀ ℓ ∈ leaves, 1 ≤ ℓ.2.length
  /-- Leaves are pairwise edge-list prefix-free. -/
  prefix_free : ∀ ℓ₁ ∈ leaves, ∀ ℓ₂ ∈ leaves,
    walkEdges w'_ch ℓ₁.2 <+: walkEdges w'_ch ℓ₂.2 → ℓ₁ = ℓ₂
  /-- Kraft sum invariant $\sum_\ell 2^{-W'(\ell)} = 1$. -/
  kraft_sum : ∑ ℓ ∈ leaves, (2 : ℝ) ^ (-walkCost w'_ch ℓ.2) = 1

private lemma exists_adj_of_irreducible (ch : CostlyChannel V) (v : V) :
    ∃ j : V, ch.graph.Adj v j := by
  obtain ⟨c, hc⟩ := exists_pos_arrowWalk ch v v
  obtain ⟨⟨a, _, ha_src⟩, _⟩ := head_source_and_step_of_pos_walk c hc
  exact ⟨a.2.1, ha_src ▸ a.2.2.down⟩

/-- Base Varn tree at `v_k` consisting of all 1-step outgoing edges from `v_k` (`paper.tex:895`). -/
def varnBaseTree (w'_ch : CostlyChannel V) (hw : IsUnitKraftChannel w'_ch) (v_k : V) :
    VarnTree w'_ch v_k := by
  classical
  let nbrs := Finset.univ.filter fun j : V ↦ w'_ch.graph.Adj v_k j
  let f : nbrs → RootedWalk w'_ch v_k := fun j ↦
    ⟨j.1, (ArrowWalk.nil v_k).cons (PLift.up (Finset.mem_filter.mp j.2).2)⟩
  have hinj : Function.Injective f := fun a b h ↦ Subtype.ext (Sigma.mk.inj_iff.mp h).1
  refine ⟨nbrs.attach.image f, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := exists_adj_of_irreducible w'_ch v_k
    exact ⟨_, Finset.mem_image.mpr ⟨⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩,
      Finset.mem_attach _ _, rfl⟩⟩
  · intro ℓ hℓ; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hℓ; simp [f]
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hpref
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hℓ₁
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hℓ₂
    have he : [(v_k, j₁.1)] <+: [(v_k, j₂.1)] := by simpa [f, walkEdges_cons] using hpref
    obtain ⟨_, htail⟩ := he
    simp only [List.singleton_append, List.cons.injEq, Prod.mk.injEq] at htail
    exact congrArg f (Subtype.ext htail.1.2)
  · rw [Finset.sum_image (f := fun ℓ : RootedWalk w'_ch v_k ↦ (2 : ℝ) ^ (-walkCost w'_ch ℓ.2))
      (fun a _ b _ h ↦ hinj h)]
    have hattach : ∑ j ∈ nbrs.attach, (2 : ℝ) ^ (-walkCost w'_ch (f j).2) =
        ∑ j ∈ nbrs, (2 : ℝ) ^ (-w'_ch.cost v_k j) := by
      rw [← Finset.sum_attach (s := nbrs) (f := fun j ↦ (2 : ℝ) ^ (-w'_ch.cost v_k j))]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [f, walkCost_cons, walkCost_nil]
    rw [hattach, Finset.sum_filter]
    exact (isUnitKraftChannel_def w'_ch).mp hw v_k

private lemma varnBaseTree_card_le (w'_ch : CostlyChannel V) (hw : IsUnitKraftChannel w'_ch)
    (v_k : V) : (varnBaseTree w'_ch hw v_k).leaves.card ≤ Fintype.card V := by
  classical
  dsimp [varnBaseTree]
  exact Finset.card_image_le.trans (by rw [Finset.card_attach]; exact Finset.card_filter_le _ _)

private lemma varnBaseTree_cost_bounds (w'_ch : CostlyChannel V) (hw : IsUnitKraftChannel w'_ch)
    (v_k : V) {ℓ : RootedWalk w'_ch v_k} (hℓ : ℓ ∈ (varnBaseTree w'_ch hw v_k).leaves) :
    0 ≤ walkCost w'_ch ℓ.2 ∧ walkCost w'_ch ℓ.2 ≤ 0 + maxCost w'_ch := by
  classical
  refine ⟨walkCost_nonneg w'_ch ℓ.2, ?_⟩
  dsimp [varnBaseTree] at hℓ; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hℓ
  simp only [walkCost_cons, walkCost_nil, zero_add]; exact cost_le_maxCost w'_ch v_k j.1

private lemma prefix_of_append_singleton {α : Type*} {l r : List α} {x : α}
    (h : l <+: r ++ [x]) : l <+: r ∨ l = r ++ [x] := by
  by_cases hle : l.length ≤ r.length
  · left; obtain ⟨t, ht⟩ := h
    have htake : l = (r ++ [x]).take l.length := by rw [← ht, List.take_left]
    rw [List.take_append_of_le_length hle] at htake; exact htake ▸ List.take_prefix _ _
  · right; have hlen := h.length_le; simp at hlen; exact h.eq_of_length (by simp; omega)

/-- Expanding a leaf `p` of a `VarnTree` replaces `p` with all 1-step extensions `{p.cons e}`,
preserving nonemptiness, positive length, prefix-freeness, and the Kraft sum `= 1`
(`paper.tex:896`). -/
def varnExpandStep {w'_ch : CostlyChannel V} {v_k : V} (T : VarnTree w'_ch v_k)
    (hw : IsUnitKraftChannel w'_ch) (p : RootedWalk w'_ch v_k) (hp : p ∈ T.leaves) :
    VarnTree w'_ch v_k := by
  classical
  let nbrs := Finset.univ.filter fun j : V ↦ w'_ch.graph.Adj p.1 j
  let f : nbrs → RootedWalk w'_ch v_k := fun j ↦
    ⟨j.1, p.2.cons (PLift.up (Finset.mem_filter.mp j.2).2)⟩
  let children : Finset (RootedWalk w'_ch v_k) := nbrs.attach.image f
  have hinj : Function.Injective f := fun a b h ↦ Subtype.ext (Sigma.mk.inj_iff.mp h).1
  have hch_ne : children.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := exists_adj_of_irreducible w'_ch p.1
    exact ⟨_, Finset.mem_image.mpr ⟨⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩,
      Finset.mem_attach _ _, rfl⟩⟩
  have hdisj : Disjoint (T.leaves.erase p) children := by
    rw [Finset.disjoint_left]; intro c hc_er hc_ch
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc_ch
    have hpref : walkEdges w'_ch p.2 <+: walkEdges w'_ch (f j).2 := by
      simp only [f, walkEdges_cons]; exact List.prefix_append _ _
    have hlen := congrArg (fun x : RootedWalk w'_ch v_k ↦ x.2.length)
      (T.prefix_free p hp _ (Finset.mem_of_mem_erase hc_er) hpref)
    change p.2.length = p.2.length + 1 at hlen; omega
  refine ⟨(T.leaves.erase p) ∪ children, hch_ne.mono Finset.subset_union_right, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    rcases Finset.mem_union.mp hℓ with hℓ | hℓ
    · exact T.pos_length ℓ (Finset.mem_of_mem_erase hℓ)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hℓ; change 1 ≤ p.2.length + 1; omega
  · intro a ha b hb hpref
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact T.prefix_free a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hpref
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; simp only [f, walkEdges_cons] at hpref
      rcases prefix_of_append_singleton hpref with h1 | h2
      · exact absurd (T.prefix_free a (Finset.mem_of_mem_erase ha) p hp h1)
          (Finset.mem_erase.mp ha).1
      · exact absurd (T.prefix_free p hp a (Finset.mem_of_mem_erase ha)
          (h2 ▸ List.prefix_append _ _)).symm (Finset.mem_erase.mp ha).1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      have hpa : walkEdges w'_ch p.2 <+: walkEdges w'_ch b.2 :=
        (by simp only [f, walkEdges_cons]; exact List.prefix_append _ _ :
          walkEdges w'_ch p.2 <+: walkEdges w'_ch (f j).2).trans hpref
      exact absurd (T.prefix_free p hp b (Finset.mem_of_mem_erase hb) hpa).symm
        (Finset.mem_erase.mp hb).1
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb
      have heq := hpref.eq_of_length (by simp [f, length_walkEdges])
      simp only [f, walkEdges_cons, List.append_cancel_left_eq, List.cons.injEq,
        Prod.mk.injEq] at heq
      exact congrArg f (Subtype.ext heq.1.2)
  · rw [Finset.sum_union hdisj]
    have hch_sum : ∑ c ∈ children, (2 : ℝ) ^ (-walkCost w'_ch c.2) =
        (2 : ℝ) ^ (-walkCost w'_ch p.2) := by
      rw [Finset.sum_image (f := fun ℓ : RootedWalk w'_ch v_k ↦ (2 : ℝ) ^ (-walkCost w'_ch ℓ.2))
        (fun a _ b _ h ↦ hinj h)]
      have hterm : ∑ j ∈ nbrs.attach, (2 : ℝ) ^ (-walkCost w'_ch (f j).2) =
          ∑ j ∈ nbrs, (2 : ℝ) ^ (-walkCost w'_ch p.2) * (2 : ℝ) ^ (-w'_ch.cost p.1 j) := by
        rw [← Finset.sum_attach (s := nbrs)
          (f := fun j ↦ (2 : ℝ) ^ (-walkCost w'_ch p.2) * (2 : ℝ) ^ (-w'_ch.cost p.1 j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]; rw [walkCost_cons, neg_add, Real.rpow_add zero_lt_two]
      rw [hterm, ← Finset.mul_sum, Finset.sum_filter, (isUnitKraftChannel_def w'_ch).mp hw p.1,
        mul_one]
    rw [hch_sum, Finset.sum_erase_eq_sub hp, sub_add_cancel]; exact T.kraft_sum

private lemma varnExpandStep_card_le {w'_ch : CostlyChannel V} {v_k : V} (T : VarnTree w'_ch v_k)
    (hw : IsUnitKraftChannel w'_ch) (p : RootedWalk w'_ch v_k) (hp : p ∈ T.leaves) :
    (varnExpandStep T hw p hp).leaves.card ≤ T.leaves.card - 1 + Fintype.card V := by
  classical
  dsimp [varnExpandStep]
  refine (Finset.card_union_le _ _).trans ?_; rw [Finset.card_erase_of_mem hp]; gcongr
  exact Finset.card_image_le.trans (by rw [Finset.card_attach]; exact Finset.card_filter_le _ _)

private lemma varnExpandStep_cost_bounds {w'_ch : CostlyChannel V} {v_k : V}
    (T : VarnTree w'_ch v_k) (hw : IsUnitKraftChannel w'_ch) {cInt : ℝ}
    (hcInt : ∀ ℓ ∈ T.leaves, cInt ≤ walkCost w'_ch ℓ.2 ∧ walkCost w'_ch ℓ.2 ≤ cInt + maxCost w'_ch)
    (p : RootedWalk w'_ch v_k) (hp : p ∈ T.leaves)
    (hp_min : ∀ ℓ ∈ T.leaves, walkCost w'_ch p.2 ≤ walkCost w'_ch ℓ.2) :
    cInt ≤ walkCost w'_ch p.2 ∧ ∀ ℓ ∈ (varnExpandStep T hw p hp).leaves,
      walkCost w'_ch p.2 ≤ walkCost w'_ch ℓ.2 ∧
        walkCost w'_ch ℓ.2 ≤ walkCost w'_ch p.2 + maxCost w'_ch := by
  classical
  refine ⟨(hcInt p hp).1, fun ℓ hℓ ↦ ?_⟩
  dsimp [varnExpandStep] at hℓ
  rcases Finset.mem_union.mp hℓ with hℓ | hℓ
  · have hmem := Finset.mem_of_mem_erase hℓ
    exact ⟨hp_min ℓ hmem, by linarith [(hcInt ℓ hmem).2, (hcInt p hp).1]⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hℓ; rw [walkCost_cons]
    exact ⟨le_add_of_nonneg_right (w'_ch.cost_nonneg p.1 j.1),
      by linarith [cost_le_maxCost w'_ch p.1 j.1]⟩

private lemma min_cost_le_logb_card {w'_ch : CostlyChannel V} {v_k : V} (T : VarnTree w'_ch v_k)
    {c : ℝ} (hc : ∀ ℓ ∈ T.leaves, c ≤ walkCost w'_ch ℓ.2) :
    c ≤ Real.logb 2 (T.leaves.card : ℝ) := by
  have hsum_le : 1 ≤ (T.leaves.card : ℝ) * (2 : ℝ) ^ (-c) :=
    calc (1 : ℝ) = ∑ ℓ ∈ T.leaves, (2 : ℝ) ^ (-walkCost w'_ch ℓ.2) := T.kraft_sum.symm
      _ ≤ ∑ _ℓ ∈ T.leaves, (2 : ℝ) ^ (-c) := Finset.sum_le_sum fun ℓ hℓ ↦
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hc ℓ hℓ))
      _ = (T.leaves.card : ℝ) * (2 : ℝ) ^ (-c) := by simp
  have hpow_le : (2 : ℝ) ^ c ≤ (T.leaves.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.rpow_pos_of_pos zero_lt_two c).le
    rw [mul_one, mul_left_comm, ← Real.rpow_add zero_lt_two, add_neg_cancel,
      Real.rpow_zero, mul_one] at hmul
    exact hmul
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Real.rpow_pos_of_pos zero_lt_two c) hpow_le
  rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog

lemma varnTree_leaf_cost_le_of_bounds {w'_ch : CostlyChannel V} {v_k : V}
    (T : VarnTree w'_ch v_k) {cInt : ℝ}
    (hcInt : ∀ ℓ ∈ T.leaves, cInt ≤ walkCost w'_ch ℓ.2 ∧ walkCost w'_ch ℓ.2 ≤ cInt + maxCost w'_ch)
    {ℓ : RootedWalk w'_ch v_k} (hℓ : ℓ ∈ T.leaves) :
    walkCost w'_ch ℓ.2 ≤ Real.logb 2 (T.leaves.card : ℝ) + maxCost w'_ch := by
  linarith [(hcInt ℓ hℓ).2, min_cost_le_logb_card T fun a ha ↦ (hcInt a ha).1]

private def walksOfLen (ch : CostlyChannel V) (v_k : V) : ℕ → Finset (RootedWalk ch v_k)
  | 0 => {⟨v_k, ArrowWalk.nil v_k⟩}
  | m + 1 => by
    classical exact (walksOfLen ch v_k m).biUnion fun p ↦
      (Finset.univ.filter fun j : V ↦ ch.graph.Adj p.1 j).attach.image fun j ↦
        ⟨j.1, p.2.cons (PLift.up (Finset.mem_filter.mp j.2).2)⟩

private lemma mem_walksOfLen {ch : CostlyChannel V} {v_k : V} :
    ∀ (m : ℕ) (w : RootedWalk ch v_k), w.2.length = m → w ∈ walksOfLen ch v_k m := by
  classical
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  intro m ⟨t, p⟩ hw
  induction p generalizing m with
  | nil =>
    obtain rfl : m = 0 := by simpa using hw.symm
    exact Finset.mem_singleton_self _
  | @cons u v q e ih =>
    obtain rfl : m = q.length + 1 := by
      have h : (q.cons e).length = m := hw; change q.length + 1 = m at h; omega
    simp only [walksOfLen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    exact ⟨⟨u, q⟩, ih q.length rfl, v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, e.down⟩, rfl⟩

private lemma varnExpandStep_mem_child {w'_ch : CostlyChannel V} {v_k : V}
    (T : VarnTree w'_ch v_k) (hw : IsUnitKraftChannel w'_ch) (p : RootedWalk w'_ch v_k)
    (hp : p ∈ T.leaves) :
    ∃ c ∈ (varnExpandStep T hw p hp).leaves,
      walkEdges w'_ch p.2 <+: walkEdges w'_ch c.2 ∧ p ≠ c ∧ c.2.length = p.2.length + 1 := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_adj_of_irreducible w'_ch p.1
  let c : RootedWalk w'_ch v_k := ⟨j₀, p.2.cons (PLift.up hj₀)⟩
  refine ⟨c, ?_, by rw [walkEdges_cons]; exact List.prefix_append _ _, fun heq ↦ ?_, rfl⟩
  · dsimp [varnExpandStep]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩, Finset.mem_attach _ _, rfl⟩)
  · have hlen := congrArg (fun x : RootedWalk w'_ch v_k ↦ x.2.length) heq
    change p.2.length = p.2.length + 1 at hlen; omega

/-- Repeated min-cost leaf expansion terminates at a `VarnTree` satisfying `K ≤ leaves.card`
and `leaves.card ≤ K + |V|`, with all leaf costs bounded within `maxCost w'_ch` of `cInt`
(`paper.tex:897`). -/
theorem exists_varnTree_ge (w'_ch : CostlyChannel V) (hw : IsUnitKraftChannel w'_ch)
    (hno : NoCostZeroCycle w'_ch) (v_k : V) (K : ℕ) :
    ∃ T : VarnTree w'_ch v_k, K ≤ T.leaves.card ∧ T.leaves.card ≤ K + Fintype.card V ∧
      ∃ cInt : ℝ, 0 ≤ cInt ∧
        ∀ ℓ ∈ T.leaves, cInt ≤ walkCost w'_ch ℓ.2 ∧ walkCost w'_ch ℓ.2 ≤ cInt + maxCost w'_ch := by
  classical
  have : Nonempty V := ⟨v_k⟩
  obtain ⟨cmin, hcmin_pos, hcmin⟩ := exists_walkCost_ge_div_card_of_noCostZeroCycle w'_ch hno
  let L_max : ℕ := (Nat.floor (max 0 (Real.logb 2 K) / cmin) + 1) * Fintype.card V
  let allShort : Finset (RootedWalk w'_ch v_k) :=
    (Finset.range (L_max + 1)).biUnion (walksOfLen w'_ch v_k)
  let internalNodes (T : VarnTree w'_ch v_k) : Finset (RootedWalk w'_ch v_k) :=
    allShort.filter fun w ↦ ∃ ℓ ∈ T.leaves, walkEdges w'_ch w.2 <+: walkEdges w'_ch ℓ.2 ∧ w ≠ ℓ
  have hlen_le : ∀ w : RootedWalk w'_ch v_k, walkCost w'_ch w.2 ≤ Real.logb 2 K →
      w ∈ allShort := fun w hcost ↦ by
    have hdiv : ((w.2.length / Fintype.card V : ℕ) : ℝ) ≤ max 0 (Real.logb 2 K) / cmin :=
      (le_div_iff₀ hcmin_pos).mpr ((hcmin w.2).trans (hcost.trans (le_max_right _ _)))
    have hlt_floor : w.2.length / Fintype.card V <
        Nat.floor (max 0 (Real.logb 2 K) / cmin) + 1 := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_add, Nat.cast_one]
      exact hdiv.trans_lt (Nat.lt_floor_add_one _)
    have hlt_L := (Nat.div_lt_iff_lt_mul Fintype.card_pos).mp hlt_floor
    exact Finset.mem_biUnion.mpr ⟨w.2.length, Finset.mem_range.mpr (by omega),
      mem_walksOfLen w.2.length w rfl⟩
  have hstep : ∀ (n : ℕ) (T : VarnTree w'_ch v_k) (cInt : ℝ),
      0 ≤ cInt → T.leaves.card ≤ K + Fintype.card V →
      (∀ ℓ ∈ T.leaves, cInt ≤ walkCost w'_ch ℓ.2 ∧ walkCost w'_ch ℓ.2 ≤ cInt + maxCost w'_ch) →
      (allShort \ internalNodes T).card = n →
      ∃ T' : VarnTree w'_ch v_k, K ≤ T'.leaves.card ∧ T'.leaves.card ≤ K + Fintype.card V ∧
        ∃ c' : ℝ, 0 ≤ c' ∧
          ∀ ℓ ∈ T'.leaves, c' ≤ walkCost w'_ch ℓ.2 ∧ walkCost w'_ch ℓ.2 ≤ c' + maxCost w'_ch := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T cInt hcInt_nn hcard_le hcInt hmeas
      by_cases hK : K ≤ T.leaves.card
      · exact ⟨T, hK, hcard_le, cInt, hcInt_nn, hcInt⟩
      · have hltK : T.leaves.card < K := Nat.lt_of_not_le hK
        obtain ⟨p, hp, hp_min⟩ := T.leaves.exists_min_image (fun ℓ ↦ walkCost w'_ch ℓ.2) T.nonempty
        have hp_cost : walkCost w'_ch p.2 ≤ Real.logb 2 K := by
          have hle_R : (T.leaves.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hltK.le
          exact (min_cost_le_logb_card T hp_min).trans (Real.logb_le_logb_of_le (b := 2)
            (by norm_num) (Nat.cast_pos.mpr T.nonempty.card_pos) hle_R)
        have hp_short : p ∈ allShort := hlen_le p hp_cost
        have hp_not_int : p ∉ internalNodes T := fun hmem ↦ by
          obtain ⟨_, ℓ, hℓ, hpref, hne⟩ := Finset.mem_filter.mp hmem
          exact hne (T.prefix_free p hp ℓ hℓ hpref)
        let T' := varnExpandStep T hw p hp
        obtain ⟨c₀, hc₀, hc₀_pref, hpc₀, hc₀_len⟩ := varnExpandStep_mem_child T hw p hp
        have hp_int' : p ∈ internalNodes T' :=
          Finset.mem_filter.mpr ⟨hp_short, c₀, hc₀, hc₀_pref, hpc₀⟩
        have hsub_int : internalNodes T ⊆ internalNodes T' := fun w hw_mem ↦ by
          obtain ⟨hw_s, ℓ, hℓ, hpref, hne⟩ := Finset.mem_filter.mp hw_mem
          refine Finset.mem_filter.mpr ⟨hw_s, ?_⟩
          by_cases hℓp : ℓ = p
          · subst hℓp; refine ⟨c₀, hc₀, hpref.trans hc₀_pref, fun heq ↦ ?_⟩
            have hlen := congrArg (fun x : RootedWalk w'_ch v_k ↦ x.2.length) heq
            have hle_len := hpref.length_le; simp only [length_walkEdges] at hle_len; omega
          · exact ⟨ℓ, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hℓp, hℓ⟩), hpref, hne⟩
        have hssub : allShort \ internalNodes T' ⊂ allShort \ internalNodes T := by
          rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub_int)]
          exact ⟨p, Finset.mem_sdiff.mpr ⟨hp_short, hp_not_int⟩,
            fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hp_int'⟩
        have hcard_T' : T'.leaves.card ≤ K + Fintype.card V :=
          (varnExpandStep_card_le T hw p hp).trans (by omega)
        obtain ⟨hcInt_le, hcInt'⟩ := varnExpandStep_cost_bounds T hw hcInt p hp hp_min
        exact ih _ (hmeas ▸ Finset.card_lt_card hssub) T' (walkCost w'_ch p.2)
          (hcInt_nn.trans hcInt_le) hcard_T' hcInt' rfl
  exact hstep _ (varnBaseTree w'_ch hw v_k) 0 le_rfl
    ((varnBaseTree_card_le w'_ch hw v_k).trans (Nat.le_add_left _ _))
    (fun _ hℓ ↦ varnBaseTree_cost_bounds w'_ch hw v_k hℓ) rfl

/-- Prunes a `VarnTree` to size `K` by keeping the `K` lowest-cost leaves (`paper.tex:897`). -/
def varnPrune {w'_ch : CostlyChannel V} {v_k : V} (T : VarnTree w'_ch v_k) (K : ℕ) :
    Finset (RootedWalk w'_ch v_k) := by
  classical
  exact ((T.leaves.toList.mergeSort
    fun a b ↦ decide (walkCost w'_ch a.2 ≤ walkCost w'_ch b.2)).take K).toFinset

lemma varnPrune_subset {w'_ch : CostlyChannel V} {v_k : V} (T : VarnTree w'_ch v_k) (K : ℕ) :
    varnPrune T K ⊆ T.leaves := by
  classical
  intro ℓ hℓ; rw [varnPrune, List.mem_toFinset] at hℓ
  exact (Finset.mem_toList).mp ((List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take hℓ))

lemma varnPrune_card {w'_ch : CostlyChannel V} {v_k : V} (T : VarnTree w'_ch v_k) {K : ℕ}
    (hK : K ≤ T.leaves.card) : (varnPrune T K).card = K := by
  classical
  let le := fun a b : RootedWalk w'_ch v_k ↦ decide (walkCost w'_ch a.2 ≤ walkCost w'_ch b.2)
  let sorted := T.leaves.toList.mergeSort le
  have hperm := List.mergeSort_perm T.leaves.toList le
  have hnd : (sorted.take K).Nodup := (hperm.nodup_iff.mpr (Finset.nodup_toList _)).take
  have hlen : sorted.length = T.leaves.card := hperm.length_eq.trans (Finset.length_toList _)
  rw [varnPrune, List.toFinset_card_of_nodup hnd, List.length_take_of_le (hlen ▸ hK)]

lemma varnPrune_cost_le_of_notMem {w'_ch : CostlyChannel V} {v_k : V} (T : VarnTree w'_ch v_k)
    (K : ℕ) {x y : RootedWalk w'_ch v_k} (hx : x ∈ varnPrune T K) (hy : y ∈ T.leaves)
    (hy_not : y ∉ varnPrune T K) : walkCost w'_ch x.2 ≤ walkCost w'_ch y.2 := by
  classical
  let le := fun a b : RootedWalk w'_ch v_k ↦ decide (walkCost w'_ch a.2 ≤ walkCost w'_ch b.2)
  let sorted := T.leaves.toList.mergeSort le
  have hpair : sorted.Pairwise fun a b ↦ le a b = true :=
    List.pairwise_mergeSort
      (fun a b c h1 h2 ↦ by simp only [le, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
      (fun a b ↦ by
        simp only [le]; rcases le_total (walkCost w'_ch a.2) (walkCost w'_ch b.2) with h | h <;>
          simp [h])
      T.leaves.toList
  have hx_take : x ∈ sorted.take K := by rwa [varnPrune, List.mem_toFinset] at hx
  have hy_drop : y ∈ sorted.drop K := by
    have hy_sort : y ∈ sorted :=
      (List.mergeSort_perm T.leaves.toList le).mem_iff.mpr (Finset.mem_toList.mpr hy)
    rw [← List.take_append_drop K sorted, List.mem_append] at hy_sort
    exact hy_sort.resolve_left fun h ↦ hy_not (by rwa [varnPrune, List.mem_toFinset])
  rw [← List.take_append_drop K sorted, List.pairwise_append] at hpair
  exact of_decide_eq_true (hpair.2.2 x hx_take y hy_drop)

/-- Selected generalized Varn tree at starting state `v_k` with `|X|^q ≤ leaves.card`. -/
def varnTreeChoice (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) (v_k : V) :
    VarnTree (modifiedCostChannel ch P hP_stoch hP_supp) v_k :=
  (exists_varnTree_ge (modifiedCostChannel ch P hP_stoch hP_supp)
    (isUnitKraftChannel_modifiedCostChannel ch hP_stoch hP_supp)
    (modifiedChannel_noCostZeroCycle ch hP_stoch hP_supp hlt) v_k
    ((Fintype.card X) ^ q)).choose

lemma varnTreeChoice_spec (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) (v_k : V) :
    (Fintype.card X) ^ q ≤ (varnTreeChoice ch hP_stoch hP_supp hlt X q v_k).leaves.card ∧
      (varnTreeChoice ch hP_stoch hP_supp hlt X q v_k).leaves.card ≤
        (Fintype.card X) ^ q + Fintype.card V ∧
      ∃ cInt : ℝ, 0 ≤ cInt ∧
        ∀ ℓ ∈ (varnTreeChoice ch hP_stoch hP_supp hlt X q v_k).leaves,
          cInt ≤ walkCost (modifiedCostChannel ch P hP_stoch hP_supp) ℓ.2 ∧
            walkCost (modifiedCostChannel ch P hP_stoch hP_supp) ℓ.2 ≤
              cInt + maxCost (modifiedCostChannel ch P hP_stoch hP_supp) :=
  (exists_varnTree_ge (modifiedCostChannel ch P hP_stoch hP_supp)
    (isUnitKraftChannel_modifiedCostChannel ch hP_stoch hP_supp)
    (modifiedChannel_noCostZeroCycle ch hP_stoch hP_supp hlt) v_k
    ((Fintype.card X) ^ q)).choose_spec

/-- Maximum leaf count $M = \max_{v_k} |T_k.\mathrm{leaves}|$ across starting states in the
generalized Varn tree construction (`paper.tex:909`). -/
def varnMaxLeaves (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) : ℕ :=
  Finset.univ.sup fun v_k : V ↦ (varnTreeChoice ch hP_stoch hP_supp hlt X q v_k).leaves.card

lemma varnMaxLeaves_def (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) :
    varnMaxLeaves ch hP_stoch hP_supp hlt X q =
      Finset.univ.sup fun v_k : V ↦
        (varnTreeChoice ch hP_stoch hP_supp hlt X q v_k).leaves.card := by
  simp only [varnMaxLeaves]

lemma varnMaxLeaves_bounds [Nonempty V] (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) :
    (Fintype.card X) ^ q ≤ varnMaxLeaves ch hP_stoch hP_supp hlt X q ∧
      varnMaxLeaves ch hP_stoch hP_supp hlt X q ≤ (Fintype.card X) ^ q + Fintype.card V := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨?_, Finset.sup_le fun v _ ↦ (varnTreeChoice_spec ch hP_stoch hP_supp hlt X q v).2.1⟩
  exact (varnTreeChoice_spec ch hP_stoch hP_supp hlt X q v₀).1.trans
    (Finset.le_sup (f := fun v ↦ (varnTreeChoice ch hP_stoch hP_supp hlt X q v).leaves.card)
      (Finset.mem_univ v₀))

private def prunedEquiv (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) (v_k : V) :
    (Fin q → X) ≃
      varnPrune (varnTreeChoice ch hP_stoch hP_supp hlt X q v_k) ((Fintype.card X) ^ q) :=
  let _ : Fintype (varnPrune (varnTreeChoice ch hP_stoch hP_supp hlt X q v_k)
      ((Fintype.card X) ^ q)) := Fintype.ofFinite _
  Fintype.equivOfCardEq <| by
    rw [Fintype.card_coe, varnPrune_card _
      (varnTreeChoice_spec ch hP_stoch hP_supp hlt X q v_k).1, Fintype.card_fun, Fintype.card_fin]

/-- Generalized Varn finite-state variable-length code $\phi : \mathcal{V} \times \mathcal{X}^q
\to \mathcal{E}^*$ (`paper.tex:886-898`). -/
def generalizedVarnCode (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) (v₀ : V) :
    FSCode ch X q where
  endState v_k w := (prunedEquiv ch hP_stoch hP_supp hlt X q v_k w).1.1
  codewalk v_k w := (prunedEquiv ch hP_stoch hP_supp hlt X q v_k w).1.2
  pos_length v_k w :=
    (varnTreeChoice ch hP_stoch hP_supp hlt X q v_k).pos_length _
      (varnPrune_subset _ _ (prunedEquiv ch hP_stoch hP_supp hlt X q v_k w).2)
  prefix_free v_k := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun w₁ w₂ hpref ↦ by
    let T := varnTreeChoice ch hP_stoch hP_supp hlt X q v_k
    let e := prunedEquiv ch hP_stoch hP_supp hlt X q v_k
    exact e.injective (Subtype.ext (T.prefix_free (e w₁).1 (varnPrune_subset T _ (e w₁).2)
      (e w₂).1 (varnPrune_subset T _ (e w₂).2) hpref))
  startState := v₀

@[simp]
lemma generalizedVarnCode_startState (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) (v₀ : V) :
    (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀).startState = v₀ := by
  simp only [generalizedVarnCode]

lemma generalizedVarnCode_walkCost_le (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) (v₀ v_k : V) (w : Fin q → X) :
    walkCost (modifiedCostChannel ch P hP_stoch hP_supp)
        ((generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀).codewalk v_k w) ≤
      Real.logb 2 (varnMaxLeaves ch hP_stoch hP_supp hlt X q : ℝ) +
        maxCost (modifiedCostChannel ch P hP_stoch hP_supp) := by
  let T := varnTreeChoice ch hP_stoch hP_supp hlt X q v_k
  let e := prunedEquiv ch hP_stoch hP_supp hlt X q v_k
  obtain ⟨_, _, cInt, _, hcInt⟩ := varnTreeChoice_spec ch hP_stoch hP_supp hlt X q v_k
  have h1 := varnTree_leaf_cost_le_of_bounds T hcInt (varnPrune_subset T _ (e w).2)
  have hle_M : (T.leaves.card : ℝ) ≤ (varnMaxLeaves ch hP_stoch hP_supp hlt X q : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun v ↦
      (varnTreeChoice ch hP_stoch hP_supp hlt X q v).leaves.card) (Finset.mem_univ v_k)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr T.nonempty.card_pos) hle_M
  change walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (e w).1.2 ≤ _; linarith

lemma generalizedVarnCode_kraft_sum_le_one (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] (q : ℕ) (v₀ v_k : V) :
    ∑ w : Fin q → X, (2 : ℝ) ^ (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp)
      ((generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀).codewalk v_k w)) ≤ 1 := by
  classical
  let T := varnTreeChoice ch hP_stoch hP_supp hlt X q v_k
  let e := prunedEquiv ch hP_stoch hP_supp hlt X q v_k
  have h1 : (∑ w : Fin q → X, (2 : ℝ) ^ (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp)
      ((generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀).codewalk v_k w))) =
      ∑ ℓ ∈ varnPrune T ((Fintype.card X) ^ q),
        (2 : ℝ) ^ (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp) ℓ.2) := by
    change (∑ w : Fin q → X, (2 : ℝ) ^ (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp)
      (e w).1.2)) = _
    rw [e.sum_comp (fun ℓ ↦
      (2 : ℝ) ^ (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp) ℓ.1.2))]
    exact Finset.sum_coe_sort (varnPrune T ((Fintype.card X) ^ q))
      (fun ℓ ↦ (2 : ℝ) ^ (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp) ℓ.2))
  rw [h1]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (varnPrune_subset T ((Fintype.card X) ^ q))
    fun _ _ _ ↦ (Real.rpow_pos_of_pos zero_lt_two _).le).trans T.kraft_sum.le

end GeneralizedVarnTree

end Papers.arxiv_2205_03731

end
