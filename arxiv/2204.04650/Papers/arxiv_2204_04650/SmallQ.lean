module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Shengming Hu, Changxiang He,
   "Maximum principal ratio of the signless Laplacian of graphs", arXiv:2204.04650,
   https://arxiv.org/abs/2204.04650, DOI: https://doi.org/10.1016/j.laa.2022.08.026. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04650.DegreeVk2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tight Spectral Radius and Entry Bounds (Section 3.3: Claims 3.3–3.5 and Lemmas 3.6–3.7)

This module formalizes Claims 3.3–3.5 and Lemmas 3.6–3.7 of Subsection 3.3
(`subsection:degree-v-k1-2`) of Lele Liu, Shengming Hu, and Changxiang He,
*Maximum principal ratio of the signless Laplacian of graphs* (`arXiv:2204.04650`):

- **Claim 3.3 (`claim:xu-large`)**: `claim_xu_large`, showing `x_u ≥ 1 / 2` for every
  `u ∈ N(v_k)` when `q ≥ 2(n - k) + 3 / 2`.
- **Claim 3.4 (`claim`)**: `claim_exists_nonadj_C`, showing there exists `z ∈ C` not adjacent to
  `v_{k-1}`.
- **Claim 3.5 (`claim:xplus-x`)**: `claim_xplus_sub_x`, showing
  `x⁺_{k-1} - x_{k-1} < 4 / (n - k)` after adding the edge `v_{k-1} z`.
- **Lemma 3.6 (`lem:small-q`)**: `lem_small_q` (via `lem_small_q_of_deg_k2`), showing
  `q < 2(n - k) + 3 / 2` for all sufficiently large `n`.
- **Lemma 3.7 (`lem:xk-1-upper-bound`)**: `lem_xk_1_upper_bound` (via
  `lem_xk_1_upper_bound_of_deg_k2`), showing `x_{k-1} < n ^ (-1 / 6)` for all sufficiently
  large `n`.
-/

public section

open SimpleGraph Matrix Filter
open scoped BigOperators Matrix

namespace Papers.arxiv_2204_04650

/-! ### 1. Graph Edge-Addition and Neighborhood Helpers -/

section Helpers

private lemma sup_edge_adj_iff {V : Type*} {G : SimpleGraph V} {a b : V} (hab : a ≠ b) (i j : V) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Adj i j ↔
      G.Adj i j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro (h | ⟨h | h, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩

private lemma sup_edge_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (a b : V) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Connected := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun u w ↦ ?_⟩
  obtain ⟨p⟩ := hG u w
  exact (p.map (SimpleGraph.Hom.ofLE le_sup_left)).reachable

private lemma sup_edge_lt {V : Type*} {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) :
    G < G ⊔ SimpleGraph.fromEdgeSet {s(a, b)} := by
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  have hadj : (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Adj a b :=
    (sup_edge_adj_iff hab a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rw [← heq] at hadj
  exact hnadj hadj

private lemma sup_edge_neighborFinset_of_ne {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b u : V} (hab : a ≠ b)
    (hua : u ≠ a) (hub : u ≠ b)
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Adj] :
    (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).neighborFinset u = G.neighborFinset u := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, sup_edge_adj_iff hab, hua, hub, false_and, or_false]

private lemma sup_edge_degree_of_ne {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b u : V} (hab : a ≠ b)
    (hua : u ≠ a) (hub : u ≠ b)
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Adj] :
    (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).degree u = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    sup_edge_neighborFinset_of_ne hab hua hub]

private lemma sup_edge_neighborFinset_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : a ≠ b)
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Adj] :
    (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).neighborFinset a = insert b (G.neighborFinset a) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, sup_edge_adj_iff hab, true_and,
    hab, false_and, or_false]
  tauto

private lemma sup_edge_degree_left {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Adj] :
    (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).degree a = G.degree a + 1 := by
  classical
  have hnotmem : b ∉ G.neighborFinset a := by
    simpa [SimpleGraph.mem_neighborFinset] using hnadj
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    sup_edge_neighborFinset_left hab, Finset.card_insert_of_notMem hnotmem]

private lemma neighborFinset_vkm1_eq {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hk : 3 ≤ k) {v : Fin k → Fin n} (hv : IsShortestPath G v) :
    G.neighborFinset (v ⟨k - 2, by omega⟩) =
      insert (v ⟨k - 3, by omega⟩)
        (insert (v ⟨k - 1, by omega⟩) (G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v)) := by
  have ⟨_, hadj, _⟩ := (isShortestPath_def G v).mp hv
  ext u
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_inter, mem_offPathSet]
  constructor
  · intro hu_adj
    by_cases hmem : u ∈ Finset.univ.image v
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      have hi_lt : i.val < k := i.isLt
      have hi_ne : i.val ≠ k - 2 := fun heq ↦ by
        have : i = ⟨k - 2, by omega⟩ := Fin.ext heq
        rw [this] at hu_adj
        exact G.ne_of_adj hu_adj rfl
      have hi_ge : k - 3 ≤ i.val := by
        by_contra hlt
        exact hv.not_adj_of_add_two_le (i := i.val) (j := k - 2) (by omega) (by omega) hu_adj.symm
      by_cases hi1 : i.val = k - 3
      · exact Or.inl (congrArg v (Fin.ext hi1))
      · have hi_eq : i.val = k - 1 := by omega
        exact Or.inr (Or.inl (congrArg v (Fin.ext hi_eq)))
    · refine Or.inr (Or.inr ⟨hu_adj, fun i hi ↦ hmem ?_⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  · rintro (rfl | rfl | ⟨hu_adj, _⟩)
    · have h := (hadj (k - 3) (by omega)).symm
      simpa only [show k - 3 + 1 = k - 2 by omega] using h
    · have h := hadj (k - 2) (by omega)
      simpa only [show k - 2 + 1 = k - 1 by omega] using h
    · exact hu_adj

private lemma entry_ge_half_of_eig_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u₀ w : V} {m : ℕ}
    (hdeg : G.degree u₀ = m + 1) (hx0 : normalizedQVec G hG u₀ = 1)
    (hq : 2 * (m : ℝ) + 3 / 2 ≤ G.signlessLapSpectralRadius)
    (hw : w ∈ G.neighborFinset u₀) :
    (1 : ℝ) / 2 ≤ normalizedQVec G hG w := by
  classical
  let x := normalizedQVec G hG
  have heq := normalizedQVec_eig_eq hG u₀
  rw [hx0, mul_one, mul_one, hdeg] at heq
  have hsum_er : ∑ u ∈ (G.neighborFinset u₀).erase w, x u ≤ (m : ℝ) := by
    calc ∑ u ∈ (G.neighborFinset u₀).erase w, x u
        ≤ ∑ _u ∈ (G.neighborFinset u₀).erase w, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hG u
      _ = (((G.neighborFinset u₀).erase w).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (m : ℝ) := by
          rw [Finset.card_erase_of_mem hw, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
          simp
  have hsplit := Finset.add_sum_erase (G.neighborFinset u₀) x hw
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  linarith

private lemma entry_gt_half_of_eig_gt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u₀ w : V} {m : ℕ}
    (hdeg : G.degree u₀ = m + 1) (hx0 : normalizedQVec G hG u₀ = 1)
    (hq : 2 * (m : ℝ) + 3 / 2 < G.signlessLapSpectralRadius)
    (hw : w ∈ G.neighborFinset u₀) :
    (1 : ℝ) / 2 < normalizedQVec G hG w := by
  classical
  let x := normalizedQVec G hG
  have heq := normalizedQVec_eig_eq hG u₀
  rw [hx0, mul_one, mul_one, hdeg] at heq
  have hsum_er : ∑ u ∈ (G.neighborFinset u₀).erase w, x u ≤ (m : ℝ) := by
    calc ∑ u ∈ (G.neighborFinset u₀).erase w, x u
        ≤ ∑ _u ∈ (G.neighborFinset u₀).erase w, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hG u
      _ = (((G.neighborFinset u₀).erase w).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (m : ℝ) := by
          rw [Finset.card_erase_of_mem hw, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
          simp
  have hsplit := Finset.add_sum_erase (G.neighborFinset u₀) x hw
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  linarith

private lemma USeq_mono {q : ℝ} (hq : 4 < q) {a b : ℕ} (hab : a ≤ b) :
    USeq q a ≤ USeq q b := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega)).trans (USeq_lt_succ hq b).le

private lemma USeq_strictMono {q : ℝ} (hq : 4 < q) {a b : ℕ} (hab : a < b) :
    USeq q a < USeq q b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  exact lt_of_le_of_lt (USeq_mono hq (by omega)) (USeq_lt_succ hq m)

private lemma base_ratio_gt_one_add {q qplus : ℝ} (hq30 : 30 ≤ q)
    (hqp : q + 2 / (q + 6) < qplus) :
    1 + 3 / (2 * q ^ 2) < (qplus - 2 - (qplus - 3)⁻¹) / (q - 2 - q⁻¹) := by
  have hq0 : 0 < q := by linarith
  have hq3 : 0 < q - 3 := by linarith
  have hq6 : 0 < q + 6 := by linarith
  have hqp_gt : q < qplus := by
    have : 0 < 2 / (q + 6) := div_pos two_pos hq6
    linarith
  have hinv_lt : (qplus - 3)⁻¹ < (q - 3)⁻¹ := inv_strictAnti₀ hq3 (by linarith)
  have hden_pos : 0 < q - 2 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  rw [lt_div_iff₀ hden_pos]
  have hnum_gt : q + 2 / (q + 6) - 2 - (q - 3)⁻¹ < qplus - 2 - (qplus - 3)⁻¹ := by linarith
  have hdiff_pos :
      0 < (q + 2 / (q + 6) - 2 - (q - 3)⁻¹) - (1 + 3 / (2 * q ^ 2)) * (q - 2 - q⁻¹) := by
    have hq_inv : 0 < q⁻¹ := inv_pos.mpr hq0
    have hmul_lt : (3 / (2 * q ^ 2)) * (q - 2 - q⁻¹) < 3 / (2 * q) := by
      have h1 : (3 / (2 * q ^ 2)) * q = 3 / (2 * q) := by
        field_simp [hq0.ne']
      have h2 : q - 2 - q⁻¹ < q := by linarith
      calc (3 / (2 * q ^ 2)) * (q - 2 - q⁻¹)
          < (3 / (2 * q ^ 2)) * q := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 3 / (2 * q) := h1
    have hmain : 0 < 2 / (q + 6) - (q - 3)⁻¹ + q⁻¹ - 3 / (2 * q) := by
      have hden_all : 0 < 2 * q * (q + 6) * (q - 3) := by positivity
      have hrewrite :
          2 / (q + 6) - (q - 3)⁻¹ + q⁻¹ - 3 / (2 * q) =
            (q ^ 2 - 27 * q + 18) / (2 * q * (q + 6) * (q - 3)) := by
        field_simp [hq0.ne', hq3.ne', hq6.ne']
        ring
      rw [hrewrite]
      exact div_pos (by nlinarith) hden_all
    linarith
  linarith

private lemma tendsto_log_div_id :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h1.comp tendsto_natCast_atTop_atTop

end Helpers

/-! ### 2. Claims 3.3, 3.4, and 3.5 -/

section Claims

/-- **Claim 3.3 (`claim:xu-large`)**: Under `q ≥ 2(n - k) + 3 / 2`, every neighbor `u ∈ N(v_k)`
satisfies `x_u ≥ 1 / 2`. -/
theorem claim_xu_large {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hq_ge : 2 * ((n - k : ℕ) : ℝ) + 3 / 2 ≤ G.signlessLapSpectralRadius) :
    ∀ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), (1 : ℝ) / 2 ≤ normalizedQVec G hG u := by
  intro u hu
  have hdeg := lem_auxiliary_results_deg hn hG hmax hk hv hmin hmax_v
  exact entry_ge_half_of_eig_ge hG hdeg hmax_v hq_ge hu

/-- **Claim 3.4 (`claim`)**: For `k ≥ 3`, there exists a vertex `z ∈ C` not adjacent to `v_{k-1}`.
-/
theorem claim_exists_nonadj_C {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 3 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1) :
    ∃ z ∈ offPathSet v, ¬ G.Adj (v ⟨k - 2, by omega⟩) z := by
  classical
  by_contra hall
  push Not at hall
  have ⟨_, hkn⟩ := extremal_k_bounds hn hG hmax (by omega) hv hmin hmax_v
  have ⟨hinj, _, _⟩ := (isShortestPath_def G v).mp hv
  have ⟨hq_gt, _⟩ := lem_auxiliary_results_q hn hG hmax (by omega) hv hmin hmax_v
  have hdeg_vk := lem_auxiliary_results_deg hn hG hmax (by omega) hv hmin hmax_v
  have hnb_vk := lem_auxiliary_results_neighborFinset hn hG hmax (by omega) hv hmin hmax_v
  have hS_eq : G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v = offPathSet v := by
    refine Finset.inter_eq_right.mpr fun z hz ↦ ?_
    exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hall z hz)
  have hnb_vkm1 := neighborFinset_vkm1_eq hk hv
  rw [hS_eq] at hnb_vkm1
  have hnotmem_km2 : v ⟨k - 3, by omega⟩ ∉ offPathSet v := by
    rw [mem_offPathSet]; push Not; exact ⟨⟨k - 3, by omega⟩, rfl⟩
  have hnotmem_km1 : v ⟨k - 2, by omega⟩ ∉ offPathSet v := by
    rw [mem_offPathSet]; push Not; exact ⟨⟨k - 2, by omega⟩, rfl⟩
  have hnotmem_k : v ⟨k - 1, by omega⟩ ∉ offPathSet v := by
    rw [mem_offPathSet]; push Not; exact ⟨⟨k - 1, by omega⟩, rfl⟩
  have hne_km2_k : v ⟨k - 3, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hnotmem_km2_ins : v ⟨k - 3, by omega⟩ ∉ insert (v ⟨k - 1, by omega⟩) (offPathSet v) := by
    simp [hne_km2_k, hnotmem_km2]
  have hdeg_vkm1 : G.degree (v ⟨k - 2, by omega⟩) = n - k + 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_vkm1,
      Finset.card_insert_of_notMem hnotmem_km2_ins,
      Finset.card_insert_of_notMem hnotmem_k, card_offPathSet hinj]
  let x := normalizedQVec G hG
  let q := G.signlessLapSpectralRadius
  have heq_vkm1 := normalizedQVec_eig_eq hG (v ⟨k - 2, by omega⟩)
  rw [hdeg_vkm1, hnb_vkm1, Finset.sum_insert hnotmem_km2_ins,
    Finset.sum_insert hnotmem_k] at heq_vkm1
  have heq_vk := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
  rw [hdeg_vk, hnb_vk, Finset.sum_insert hnotmem_km1] at heq_vk
  have hcast1 : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((n - k + 2 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [hcast2] at heq_vkm1
  rw [hcast1] at heq_vk
  have hdiff : (q - (((n - k : ℕ) : ℝ) + 1)) * (x (v ⟨k - 2, by omega⟩) - x (v ⟨k - 1, by omega⟩)) =
      x (v ⟨k - 3, by omega⟩) + x (v ⟨k - 1, by omega⟩) := by
    linarith
  have hnk2 : (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - k)
  have hcoef_pos : 0 < q - (((n - k : ℕ) : ℝ) + 1) := by linarith
  have hrhs_pos : 0 < x (v ⟨k - 3, by omega⟩) + x (v ⟨k - 1, by omega⟩) :=
    add_pos (normalizedQVec_pos hG _) (normalizedQVec_pos hG _)
  have hle_one : x (v ⟨k - 2, by omega⟩) ≤ 1 := normalizedQVec_le_one hG _
  have hxk : x (v ⟨k - 1, by omega⟩) = 1 := hmax_v
  nlinarith

/-- **Claim 3.5 (`claim:xplus-x`)**: Let `G⁺ = G + v_{k-1} z` for a non-neighbor `z ∈ C` of
`v_{k-1}`. Under `q ≥ 2(n - k) + 3 / 2`, the normalized principal `Q`-eigenvectors satisfy
`x⁺_{k-1} - x_{k-1} < 4 / (n - k)`. -/
theorem claim_xplus_sub_x {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 4 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hq_ge : 2 * ((n - k : ℕ) : ℝ) + 3 / 2 ≤ G.signlessLapSpectralRadius)
    {z : Fin n} (hzC : z ∈ offPathSet v) (hz : ¬ G.Adj (v ⟨k - 2, by omega⟩) z)
    (hGplus : (G ⊔ SimpleGraph.fromEdgeSet {s(v ⟨k - 2, by omega⟩, z)}).Connected) :
    normalizedQVec (G ⊔ SimpleGraph.fromEdgeSet {s(v ⟨k - 2, by omega⟩, z)}) hGplus
        (v ⟨k - 2, by omega⟩) -
      normalizedQVec G hG (v ⟨k - 2, by omega⟩) < 4 / ((n - k : ℕ) : ℝ) := by
  classical
  let Gplus := G ⊔ SimpleGraph.fromEdgeSet {s(v ⟨k - 2, by omega⟩, z)}
  let x := normalizedQVec G hG
  let xplus := normalizedQVec Gplus hGplus
  let q := G.signlessLapSpectralRadius
  let qplus := Gplus.signlessLapSpectralRadius
  let S : Finset (Fin n) := G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v
  have ⟨_, hkn⟩ := extremal_k_bounds hn hG hmax (by omega) hv hmin hmax_v
  have ⟨hinj, _, _⟩ := (isShortestPath_def G v).mp hv
  have hdeg_vk := lem_auxiliary_results_deg hn hG hmax (by omega) hv hmin hmax_v
  have hnb_vk := lem_auxiliary_results_neighborFinset hn hG hmax (by omega) hv hmin hmax_v
  have hne_vkm1_z : v ⟨k - 2, by omega⟩ ≠ z := (mem_offPathSet v z).mp hzC ⟨k - 2, by omega⟩
  have hqp_gt : q < qplus :=
    signlessLapSpectralRadius_lt_of_lt hG (sup_edge_lt hne_vkm1_z hz)
  have hnb_vkm1 : G.neighborFinset (v ⟨k - 2, by omega⟩) =
      insert (v ⟨k - 3, by omega⟩) (insert (v ⟨k - 1, by omega⟩) S) :=
    neighborFinset_vkm1_eq (by omega) hv
  have hnotmem_km2_S : v ⟨k - 3, by omega⟩ ∉ S := fun h ↦
    (mem_offPathSet v _).mp (Finset.mem_inter.mp h).2 ⟨k - 3, by omega⟩ rfl
  have hnotmem_k_S : v ⟨k - 1, by omega⟩ ∉ S := fun h ↦
    (mem_offPathSet v _).mp (Finset.mem_inter.mp h).2 ⟨k - 1, by omega⟩ rfl
  have hne_km2_k : v ⟨k - 3, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hnotmem_km2_ins : v ⟨k - 3, by omega⟩ ∉ insert (v ⟨k - 1, by omega⟩) S := by
    simp [hne_km2_k, hnotmem_km2_S]
  have hz_not_nb : z ∉ G.neighborFinset (v ⟨k - 2, by omega⟩) := by
    simpa [SimpleGraph.mem_neighborFinset] using hz
  have hdeg_vkm1 : G.degree (v ⟨k - 2, by omega⟩) = S.card + 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_vkm1,
      Finset.card_insert_of_notMem hnotmem_km2_ins, Finset.card_insert_of_notMem hnotmem_k_S]
  have hdeg_vkm1_plus : Gplus.degree (v ⟨k - 2, by omega⟩) = S.card + 3 := by
    rw [sup_edge_degree_left hne_vkm1_z hz, hdeg_vkm1]
  have hnb_vkm1_plus : Gplus.neighborFinset (v ⟨k - 2, by omega⟩) =
      insert z (G.neighborFinset (v ⟨k - 2, by omega⟩)) :=
    sup_edge_neighborFinset_left hne_vkm1_z
  -- Eigenvalue equations for v_{k-1} in G and G⁺
  have heq_G := normalizedQVec_eig_eq hG (v ⟨k - 2, by omega⟩)
  rw [hdeg_vkm1, hnb_vkm1, Finset.sum_insert hnotmem_km2_ins,
    Finset.sum_insert hnotmem_k_S] at heq_G
  have heq_Gp := normalizedQVec_eig_eq hGplus (v ⟨k - 2, by omega⟩)
  rw [hdeg_vkm1_plus, hnb_vkm1_plus, Finset.sum_insert hz_not_nb, hnb_vkm1,
    Finset.sum_insert hnotmem_km2_ins, Finset.sum_insert hnotmem_k_S] at heq_Gp
  have hxplus_pos : 0 < xplus (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hGplus _
  have hdiff_lt : (q - (S.card : ℝ) - 2) * (xplus (v ⟨k - 2, by omega⟩) - x (v ⟨k - 2, by omega⟩)) <
      3 + ∑ u ∈ S, (xplus u - x u) := by
    have hsum_sub : ∑ u ∈ S, (xplus u - x u) = (∑ u ∈ S, xplus u) - ∑ u ∈ S, x u :=
      Finset.sum_sub_distrib _ _
    have hcast2 : ((S.card + 2 : ℕ) : ℝ) = (S.card : ℝ) + 2 := by push_cast; ring
    have hcast3 : ((S.card + 3 : ℕ) : ℝ) = (S.card : ℝ) + 3 := by push_cast; ring
    rw [hcast2] at heq_G
    rw [hcast3] at heq_Gp
    have hq_mul : q * xplus (v ⟨k - 2, by omega⟩) < qplus * xplus (v ⟨k - 2, by omega⟩) :=
      mul_lt_mul_of_pos_right hqp_gt hxplus_pos
    have h1 : xplus (v ⟨k - 3, by omega⟩) ≤ 1 := normalizedQVec_le_one hGplus _
    have h2 : 0 < x (v ⟨k - 3, by omega⟩) := normalizedQVec_pos hG _
    have h3 : xplus (v ⟨k - 1, by omega⟩) ≤ 1 := normalizedQVec_le_one hGplus _
    have h4 : xplus (v ⟨k - 2, by omega⟩) ≤ 1 := normalizedQVec_le_one hGplus _
    have h5 : xplus z ≤ 1 := normalizedQVec_le_one hGplus _
    have h6 : x (v ⟨k - 1, by omega⟩) = 1 := hmax_v
    linarith
  -- Bound ∑_{u ∈ S} (x⁺_u - x_u) ≤ 1/2
  have hS_sub_vk : S ⊆ G.neighborFinset (v ⟨k - 1, by omega⟩) := by
    intro u hu
    rw [hnb_vk]
    exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hu).2
  have hsum_S_ge : (S.card : ℝ) - 1 / 2 ≤ ∑ u ∈ S, x u := by
    have heq_vk := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
    rw [hmax_v, mul_one, mul_one, hdeg_vk] at heq_vk
    have hsum_sdiff : ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) \ S, x u ≤
        ((n - k + 1 : ℕ) : ℝ) - (S.card : ℝ) := by
      calc ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) \ S, x u
          ≤ ∑ _u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) \ S, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hG u
        _ = ((G.neighborFinset (v ⟨k - 1, by omega⟩) \ S).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ((n - k + 1 : ℕ) : ℝ) - (S.card : ℝ) := by
            rw [Finset.card_sdiff_of_subset hS_sub_vk, SimpleGraph.card_neighborFinset_eq_degree,
              hdeg_vk, Nat.cast_sub (by
                have := Finset.card_le_card hS_sub_vk
                rwa [SimpleGraph.card_neighborFinset_eq_degree, hdeg_vk] at this)]
    have hsplit : ∑ u ∈ S, x u + ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) \ S, x u =
        ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), x u := by
      rw [add_comm, Finset.sum_sdiff hS_sub_vk]
    have hcast : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith
  have hsum_Sp_le : ∑ u ∈ S, xplus u ≤ (S.card : ℝ) := by
    calc ∑ u ∈ S, xplus u ≤ ∑ _u ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hGplus u
      _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_diff_le : ∑ u ∈ S, (xplus u - x u) ≤ 1 / 2 := by
    rw [Finset.sum_sub_distrib]
    linarith
  -- Since z ∈ C \ S, |S| ≤ n - k - 1, hence q - |S| - 2 > n - k > 0
  have hS_card_le : S.card ≤ n - k - 1 := by
    have hsub_er : S ⊆ (offPathSet v).erase z := by
      intro u hu
      have ⟨hu_nb, hu_C⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_erase.mpr ⟨fun hzu ↦ hz_not_nb (hzu ▸ hu_nb), hu_C⟩
    calc S.card ≤ ((offPathSet v).erase z).card := Finset.card_le_card hsub_er
      _ = (offPathSet v).card - 1 := Finset.card_erase_of_mem hzC
      _ = n - k - 1 := by rw [card_offPathSet hinj]
  have hS_real : (S.card : ℝ) ≤ ((n - k : ℕ) : ℝ) - 1 := by
    have h1 : (S.card : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by exact_mod_cast hS_card_le
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
    exact h1
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hden_gt : ((n - k : ℕ) : ℝ) < q - (S.card : ℝ) - 2 := by linarith
  have hden_pos : 0 < q - (S.card : ℝ) - 2 := lt_trans hnk_pos hden_gt
  have hstep : xplus (v ⟨k - 2, by omega⟩) - x (v ⟨k - 2, by omega⟩) <
      (7 / 2 : ℝ) / (q - (S.card : ℝ) - 2) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hstep2 : (7 / 2 : ℝ) / (q - (S.card : ℝ) - 2) < 4 / ((n - k : ℕ) : ℝ) := by
    calc (7 / 2 : ℝ) / (q - (S.card : ℝ) - 2)
        < (7 / 2 : ℝ) / ((n - k : ℕ) : ℝ) :=
          div_lt_div_of_pos_left (by norm_num) hnk_pos hden_gt
      _ < 4 / ((n - k : ℕ) : ℝ) :=
          div_lt_div_of_pos_right (by norm_num) hnk_pos
  exact lt_trans hstep hstep2

end Claims

/-! ### 3. Lemma 3.6 (`lem:small-q`) and Lemma 3.7 (`lem:xk-1-upper-bound`) -/

section SmallQAndUpperBound

private lemma USeq_ratio_gt_one_add {q qplus : ℝ} {k : ℕ} (hq30 : 30 ≤ q)
    (hqp_gt : q + 2 / (q + 6) < qplus) (hk10 : 10 ≤ k) :
    1 + (k : ℝ) / q ^ 2 < USeq qplus (k - 2) / USeq q (k - 2) := by
  have hq4 : 4 < q := by linarith
  have hqp4 : 4 < qplus := by
    have : 0 < 2 / (q + 6) := div_pos two_pos (by linarith)
    linarith
  have hGp_bd := (lem_bound_Ui_strict hqp4 (j := k - 1) (by omega)).1
  have hG_bd := (lem_bound_Ui_strict hq4 (j := k - 1) (by omega)).2
  simp only [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] at hGp_bd hG_bd
  have hbase_G_pos : 0 < q - 2 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hbase_Gp_pos : 0 < qplus - 2 - (qplus - 3)⁻¹ := by
    have : (qplus - 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hbase_rat := base_ratio_gt_one_add hq30 hqp_gt
  have hpow_gt : (1 + 3 / (2 * q ^ 2)) ^ (k - 3) <
      ((qplus - 2 - (qplus - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) :=
    pow_lt_pow_left₀ hbase_rat (by positivity) (by omega)
  have hbern : 1 + ((k - 3 : ℕ) : ℝ) * (3 / (2 * q ^ 2)) ≤ (1 + 3 / (2 * q ^ 2)) ^ (k - 3) :=
    one_add_mul_le_pow (by linarith [show (0 : ℝ) < 3 / (2 * q ^ 2) by positivity]) (k - 3)
  have hbern_gt : 1 + (k : ℝ) / q ^ 2 < 1 + ((k - 3 : ℕ) : ℝ) * (3 / (2 * q ^ 2)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hk10' : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
    rw [add_lt_add_iff_left]
    have h1 : (k : ℝ) / q ^ 2 = (2 * (k : ℝ)) / (2 * q ^ 2) := by ring
    have h2 : ((k : ℝ) - 3) * (3 / (2 * q ^ 2)) = (3 * ((k : ℝ) - 3)) / (2 * q ^ 2) := by ring
    rw [h1, h2]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hq_sub_lt : q - 1 < qplus - 1 := by
    have : 0 < 2 / (q + 6) := div_pos two_pos (by linarith)
    linarith
  have hU_div : ((qplus - 2 - (qplus - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) <
      USeq qplus (k - 2) / USeq q (k - 2) := by
    rw [div_pow, lt_div_iff₀ (USeq_pos hq4 (k - 2))]
    have h2 : (qplus - 2 - (qplus - 3)⁻¹) ^ (k - 3) / (q - 2 - q⁻¹) ^ (k - 3) * USeq q (k - 2) <
        (qplus - 2 - (qplus - 3)⁻¹) ^ (k - 3) / (q - 2 - q⁻¹) ^ (k - 3) *
          ((q - 1) * (q - 2 - q⁻¹) ^ (k - 3)) :=
      mul_lt_mul_of_pos_left hG_bd (div_pos (pow_pos hbase_Gp_pos _) (pow_pos hbase_G_pos _))
    have h3 : (qplus - 2 - (qplus - 3)⁻¹) ^ (k - 3) / (q - 2 - q⁻¹) ^ (k - 3) *
          ((q - 1) * (q - 2 - q⁻¹) ^ (k - 3)) =
        (q - 1) * (qplus - 2 - (qplus - 3)⁻¹) ^ (k - 3) := by
      have hne : (q - 2 - q⁻¹) ^ (k - 3) ≠ 0 := (pow_pos hbase_G_pos _).ne'
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hne, mul_comm]
    have h4 : (q - 1) * (qplus - 2 - (qplus - 3)⁻¹) ^ (k - 3) <
        (qplus - 1) * (qplus - 2 - (qplus - 3)⁻¹) ^ (k - 3) :=
      mul_lt_mul_of_pos_right hq_sub_lt (pow_pos hbase_Gp_pos _)
    linarith
  linarith

private lemma xplus_vkm1_eq_one_of_vk_lt_one {n k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hk : 4 ≤ k) {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hd_k2 : G.degree (v ⟨k - 3, by omega⟩) = 2)
    (hnb_vk : G.neighborFinset (v ⟨k - 1, by omega⟩) =
      insert (v ⟨k - 2, by omega⟩) (offPathSet v))
    (hdeg_vk : G.degree (v ⟨k - 1, by omega⟩) = n - k + 1)
    {z : Fin n} (hzC : z ∈ offPathSet v)
    {Gplus : SimpleGraph (Fin n)} [DecidableRel Gplus.Adj]
    (hGplus_eq : Gplus = G ⊔ SimpleGraph.fromEdgeSet {s(v ⟨k - 2, by omega⟩, z)})
    (hGplus : Gplus.Connected)
    (hqp_gt_nk : ((n - k : ℕ) : ℝ) < Gplus.signlessLapSpectralRadius)
    (hqp4 : 4 < Gplus.signlessLapSpectralRadius)
    (hp_Gplus : IsPendantPath Gplus (fun i : Fin (k - 1) ↦ v ⟨i.val, by omega⟩))
    (hxp_vk_lt : normalizedQVec Gplus hGplus (v ⟨k - 1, by omega⟩) < 1) :
    normalizedQVec Gplus hGplus (v ⟨k - 2, by omega⟩) = 1 := by
  subst hGplus_eq
  let Gplus := G ⊔ SimpleGraph.fromEdgeSet {s(v ⟨k - 2, by omega⟩, z)}
  let xplus := normalizedQVec Gplus hGplus
  let qplus := Gplus.signlessLapSpectralRadius
  have : Nonempty (Fin n) := hGplus.nonempty
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hne_vkm1_z : v ⟨k - 2, by omega⟩ ≠ z := (mem_offPathSet v z).mp hzC ⟨k - 2, by omega⟩
  have hne_vk_z : v ⟨k - 1, by omega⟩ ≠ z := (mem_offPathSet v z).mp hzC ⟨k - 1, by omega⟩
  have hne_vk_vkm1 : v ⟨k - 1, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hnb_k2 : G.neighborFinset (v ⟨k - 3, by omega⟩) =
      {v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩} := by
    have hsub2 : ({v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩} : Finset (Fin n)) ⊆
        G.neighborFinset (v ⟨k - 3, by omega⟩) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · have h := (hadj (k - 4) (by omega)).symm
        simp only [show k - 4 + 1 = k - 3 by omega] at h
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr h
      · have h := hadj (k - 3) (by omega)
        simp only [show k - 3 + 1 = k - 2 by omega] at h
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr h
    have hne2 : v ⟨k - 4, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (hinj h); dsimp at this; omega
    refine (Finset.eq_of_subset_of_card_le hsub2 ?_).symm
    rw [SimpleGraph.card_neighborFinset_eq_degree, hd_k2, Finset.card_pair hne2]
  have hC_le_vk : ∀ u ∈ offPathSet v, xplus u ≤ xplus (v ⟨k - 1, by omega⟩) := by
    intro u huC
    have hnb_u_sub : Gplus.neighborFinset u ⊆
        insert (v ⟨k - 2, by omega⟩)
          (insert (v ⟨k - 1, by omega⟩) ((offPathSet v).erase u)) := by
      intro y hy
      have hy_adj : Gplus.Adj u y := (SimpleGraph.mem_neighborFinset Gplus u y).mp hy
      by_cases hy_path : y ∈ Finset.univ.image v
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy_path
        have hi_lt : i.val < k := i.isLt
        by_cases hi1 : i.val = k - 2
        · rw [show i = ⟨k - 2, by omega⟩ from Fin.ext hi1]
          exact Finset.mem_insert_self _ _
        · by_cases hi2 : i.val = k - 1
          · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext hi2]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exfalso
            have hy_ne_vkm1 : v i ≠ v ⟨k - 2, by omega⟩ := fun h ↦
              hi1 (by simpa using congrArg Fin.val (hinj h))
            have hu_ne_vkm1 : u ≠ v ⟨k - 2, by omega⟩ :=
              ((mem_offPathSet v u).mp huC ⟨k - 2, by omega⟩).symm
            have hG_adj : G.Adj u (v i) := by
              rcases (sup_edge_adj_iff hne_vkm1_z u (v i)).mp hy_adj with h | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h
              · exact absurd h1 hu_ne_vkm1
              · exact absurd h2 hy_ne_vkm1
            by_cases hi3 : i.val = k - 3
            · rw [show i = ⟨k - 3, by omega⟩ from Fin.ext hi3] at hG_adj
              have hu_mem : u ∈ G.neighborFinset (v ⟨k - 3, by omega⟩) :=
                (SimpleGraph.mem_neighborFinset G _ _).mpr hG_adj.symm
              rw [hnb_k2, Finset.mem_insert, Finset.mem_singleton] at hu_mem
              rcases hu_mem with rfl | rfl
              · exact (mem_offPathSet v _).mp huC ⟨k - 4, by omega⟩ rfl
              · exact (mem_offPathSet v _).mp huC ⟨k - 2, by omega⟩ rfl
            · have hu_vk : G.Adj u (v ⟨k - 1, by omega⟩) :=
                ((SimpleGraph.mem_neighborFinset G _ _).mp
                  (by rw [hnb_vk]; exact Finset.mem_insert_of_mem huC)).symm
              exact hv.not_adj_of_adj_last (i := i.val) (by omega) hu_vk hG_adj.symm
      · have hyC : y ∈ offPathSet v :=
          (mem_offPathSet v y).mpr fun i hi ↦
            hy_path (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        have hy_ne_u : y ≠ u := (Gplus.ne_of_adj hy_adj).symm
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hy_ne_u, hyC⟩))
    have hnotmem_k_er : v ⟨k - 1, by omega⟩ ∉ (offPathSet v).erase u := fun h ↦
      (mem_offPathSet v _).mp (Finset.mem_erase.mp h).2 ⟨k - 1, by omega⟩ rfl
    have hnotmem_km1_er : v ⟨k - 2, by omega⟩ ∉ (offPathSet v).erase u := fun h ↦
      (mem_offPathSet v _).mp (Finset.mem_erase.mp h).2 ⟨k - 2, by omega⟩ rfl
    have hnotmem_km1_ins :
        v ⟨k - 2, by omega⟩ ∉ insert (v ⟨k - 1, by omega⟩) ((offPathSet v).erase u) := by
      simp [hne_vk_vkm1.symm, hnotmem_km1_er]
    have hdeg_u_le : Gplus.degree u ≤ n - k + 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc (Gplus.neighborFinset u).card
          ≤ (insert (v ⟨k - 2, by omega⟩)
              (insert (v ⟨k - 1, by omega⟩) ((offPathSet v).erase u))).card :=
            Finset.card_le_card hnb_u_sub
        _ = ((offPathSet v).erase u).card + 1 + 1 := by
            rw [Finset.card_insert_of_notMem hnotmem_km1_ins,
              Finset.card_insert_of_notMem hnotmem_k_er]
        _ = n - k + 1 := by
            have hpos_C : 1 ≤ (offPathSet v).card := Finset.card_pos.mpr ⟨u, huC⟩
            rw [Finset.card_erase_of_mem huC, card_offPathSet hinj]
            rw [card_offPathSet hinj] at hpos_C
            omega
    have hsum_u_le : ∑ y ∈ Gplus.neighborFinset u, xplus y ≤
        xplus (v ⟨k - 2, by omega⟩) + xplus (v ⟨k - 1, by omega⟩) +
          (∑ y ∈ offPathSet v, xplus y) - xplus u := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hnb_u_sub
        fun y _ _ ↦ (normalizedQVec_pos hGplus y).le
      rw [Finset.sum_insert hnotmem_km1_ins, Finset.sum_insert hnotmem_k_er] at h1
      have h2 := Finset.add_sum_erase (offPathSet v) xplus huC
      linarith
    have heq_u := normalizedQVec_eig_eq hGplus u
    have heq_vk := normalizedQVec_eig_eq hGplus (v ⟨k - 1, by omega⟩)
    have hdeg_vk_plus : Gplus.degree (v ⟨k - 1, by omega⟩) = n - k + 1 := by
      rw [sup_edge_degree_of_ne hne_vkm1_z hne_vk_vkm1 hne_vk_z, hdeg_vk]
    have hnb_vk_plus : Gplus.neighborFinset (v ⟨k - 1, by omega⟩) =
        insert (v ⟨k - 2, by omega⟩) (offPathSet v) := by
      rw [sup_edge_neighborFinset_of_ne hne_vkm1_z hne_vk_vkm1 hne_vk_z, hnb_vk]
    have hnotmem_km1_C : v ⟨k - 2, by omega⟩ ∉ offPathSet v := by
      rw [mem_offPathSet]; push Not; exact ⟨⟨k - 2, by omega⟩, rfl⟩
    rw [hdeg_vk_plus, hnb_vk_plus, Finset.sum_insert hnotmem_km1_C] at heq_vk
    have hdeg_u_real : (Gplus.degree u : ℝ) ≤ ((n - k : ℕ) : ℝ) + 1 := by
      have : (Gplus.degree u : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by exact_mod_cast hdeg_u_le
      push_cast at this; linarith
    have hxpu_pos : 0 < xplus u := normalizedQVec_pos hGplus u
    have hcast : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast] at heq_vk
    have hdeg_mul : (Gplus.degree u : ℝ) * xplus u ≤ (((n - k : ℕ) : ℝ) + 1) * xplus u :=
      mul_le_mul_of_nonneg_right hdeg_u_real hxpu_pos.le
    have hdiff_le : (qplus - ((n - k : ℕ) : ℝ)) * (xplus u - xplus (v ⟨k - 1, by omega⟩)) ≤ 0 := by
      linarith
    have hcoef_pos : 0 < qplus - ((n - k : ℕ) : ℝ) := by linarith
    nlinarith only [hdiff_le, hcoef_pos]
  obtain ⟨u₀, hu₀⟩ := exists_eq_maxEntry xplus
  have hxu₀ : xplus u₀ = 1 := hu₀.trans (maxEntry_normalizedQVec hGplus)
  have hu₀_path : u₀ ∈ Finset.univ.image v := by
    by_contra hnot
    have hu₀C : u₀ ∈ offPathSet v :=
      (mem_offPathSet v u₀).mpr fun i hi ↦ hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    linarith [hC_le_vk u₀ hu₀C]
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu₀_path
  have hi_lt : i.val < k := i.isLt
  have hi_ne_k : i.val ≠ k - 1 := fun h ↦ by
    have : i = ⟨k - 1, by omega⟩ := Fin.ext h
    rw [this] at hxu₀; linarith
  have hi_ge : k - 2 ≤ i.val := by
    by_contra hlt
    have h1 := pendantPath_entry_eq hGplus hqp4 hp_Gplus i.val (by omega)
    have h2 := pendantPath_entry_eq hGplus hqp4 hp_Gplus (k - 2) (by omega)
    dsimp only at h1 h2
    have hU_lt : USeq qplus i.val < USeq qplus (k - 2) := USeq_strictMono hqp4 (by omega)
    have hlt_x : xplus (v i) < xplus (v ⟨k - 2, by omega⟩) := by
      change normalizedQVec (G ⊔ SimpleGraph.fromEdgeSet {s(v ⟨k - 2, by omega⟩, z)}) hGplus
          (v ⟨i.val, i.isLt⟩) <
        normalizedQVec (G ⊔ SimpleGraph.fromEdgeSet {s(v ⟨k - 2, by omega⟩, z)}) hGplus
          (v ⟨k - 2, by omega⟩)
      rw [h1, h2]
      exact mul_lt_mul_of_pos_right hU_lt (normalizedQVec_pos hGplus _)
    linarith [normalizedQVec_le_one hGplus (v ⟨k - 2, by omega⟩)]
  have hi_eq_val : i.val = k - 2 := by omega
  have hi_eq : i = ⟨k - 2, by omega⟩ := Fin.ext hi_eq_val
  rwa [hi_eq] at hxu₀

/-- **Lemma 3.6 (`lem:small-q`, parameterized by `d(v_{k-2}) = 2`)**: For all sufficiently large
`n`, any extremal graph `G` on `Fin n` with shortest min-to-max path `v : Fin k → Fin n` (`k ≥ 4`)
and `G.degree (v ⟨k - 3, _⟩) = 2` satisfies `q_1(G) < 2(n - k) + 3 / 2`. -/
theorem lem_small_q_of_deg_k2 :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
        (_hmax : IsMaxPrincipalRatio G hG) (k : ℕ) (hk : 4 ≤ k) (v : Fin k → Fin n)
        (_hv : IsShortestPath G v)
        (_hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
          @minEntry _ _ hG.nonempty (normalizedQVec G hG))
        (_hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
        (_hd_k2 : G.degree (v ⟨k - 3, by omega⟩) = 2),
        G.signlessLapSpectralRadius < 2 * ((n - k : ℕ) : ℝ) + 3 / 2 := by
  obtain ⟨N₁, hN₁⟩ := lem_n_k_value (1 / 4) (by norm_num)
  have hev1 : ∀ᶠ n : ℕ in atTop, (200 : ℝ) < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (200 : ℝ))
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < 1 / 200 :=
    tendsto_log_div_id.eventually (gt_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ n : ℕ in atTop, max N₁ 100 ≤ n := eventually_ge_atTop (max N₁ 100)
  have hev_all := hev1.and (hev2.and hev3)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  refine ⟨N, fun n hn G _ hG hmax k hk v hv hmin hmax_v hd_k2 ↦ ?_⟩
  classical
  obtain ⟨hlog_big, hln_small, hn_ge⟩ := hN n hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn100 : 100 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn6 : 6 ≤ n := by omega
  by_contra hq_ge
  push Not at hq_ge
  -- Quantitative bounds on m = n - k and k from lem_n_k_value
  have hnk_asymp := hN₁ n hnN₁ G hG hmax k (by omega) v hv hmin hmax_v
  rw [abs_lt] at hnk_asymp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hu_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hL_pos
  have hu_gt200 : (200 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := by
    have h1 : Real.log (n : ℝ) < (1 / 200) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hln_small
    rw [lt_div_iff₀ hL_pos]
    linarith
  let m : ℝ := ((n - k : ℕ) : ℝ)
  have hm_lo : (3 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) < m := by
    have h1 : (3 / 4 : ℝ) < m / ((n : ℝ) / Real.log (n : ℝ)) := by linarith [hnk_asymp.1]
    exact (lt_div_iff₀ hu_pos).mp h1
  have hm_hi : m < (5 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
    have h1 : m / ((n : ℝ) / Real.log (n : ℝ)) < 5 / 4 := by linarith [hnk_asymp.2]
    exact (div_lt_iff₀ hu_pos).mp h1
  have hm_gt100 : (100 : ℝ) < m := by linarith
  have ⟨_, hkn⟩ := extremal_k_bounds hn6 hG hmax (by omega) hv hmin hmax_v
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have ⟨hq_gt, hq_lt⟩ := lem_auxiliary_results_q hn6 hG hmax (by omega) hv hmin hmax_v
  have hnb_vk := lem_auxiliary_results_neighborFinset hn6 hG hmax (by omega) hv hmin hmax_v
  have hdeg_vk := lem_auxiliary_results_deg hn6 hG hmax (by omega) hv hmin hmax_v
  have hk_cast : (k : ℝ) = (n : ℝ) - m := by
    have : m = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    linarith
  have hm_lt_n160 : 160 * m < (n : ℝ) := by
    have h1 : m * Real.log (n : ℝ) < (5 / 4 : ℝ) * (n : ℝ) := by
      have := (lt_div_iff₀ hL_pos).mp (show m * (4 / 5) < (n : ℝ) / Real.log (n : ℝ) by linarith)
      linarith
    have h2 : 200 * m < m * Real.log (n : ℝ) := by nlinarith only [hm_gt100, hlog_big]
    linarith
  have hk_gt_100m : 100 * m < (k : ℝ) := by linarith
  have hk_ge10 : 10 ≤ k := by
    have : (10 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this.le
  -- Choose z ∈ C non-adjacent to v_{k-1} and form G⁺ = G + v_{k-1} z
  obtain ⟨z, hzC, hz_nadj⟩ := claim_exists_nonadj_C hn6 hG hmax (by omega) hv hmin hmax_v
  let Gplus := G ⊔ SimpleGraph.fromEdgeSet {s(v ⟨k - 2, by omega⟩, z)}
  have hGplus : Gplus.Connected := sup_edge_connected hG _ _
  let x := normalizedQVec G hG
  let xplus := normalizedQVec Gplus hGplus
  let q := G.signlessLapSpectralRadius
  let qplus := Gplus.signlessLapSpectralRadius
  have hq30 : 30 ≤ q := by linarith
  have hq4 : 4 < q := by linarith
  have hq5 : 5 < q := by linarith
  have hne_vkm1_z : v ⟨k - 2, by omega⟩ ≠ z := (mem_offPathSet v z).mp hzC ⟨k - 2, by omega⟩
  have hne_vk_z : v ⟨k - 1, by omega⟩ ≠ z := (mem_offPathSet v z).mp hzC ⟨k - 1, by omega⟩
  have hne_vk_vkm1 : v ⟨k - 1, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  -- Step 1: Rayleigh bound q⁺ > q + 2 / (q + 6)
  have hqp_gt : q + 2 / (q + 6) < qplus := by
    have hvkm1_nb : v ⟨k - 2, by omega⟩ ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) := by
      rw [hnb_vk]; exact Finset.mem_insert_self _ _
    have hz_nb : z ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) := by
      rw [hnb_vk]; exact Finset.mem_insert_of_mem hzC
    have hx_vkm1 : (1 : ℝ) / 2 ≤ x (v ⟨k - 2, by omega⟩) :=
      claim_xu_large hn6 hG hmax (by omega) hv hmin hmax_v hq_ge _ hvkm1_nb
    have hx_z : (1 : ℝ) / 2 ≤ x z :=
      claim_xu_large hn6 hG hmax (by omega) hv hmin hmax_v hq_ge _ hz_nb
    have hsq_ge : (1 : ℝ) ≤ (x (v ⟨k - 2, by omega⟩) + x z) ^ 2 := by
      nlinarith only [hx_vkm1, hx_z]
    have hquad_diff := dotProduct_signlessLapMatrix_sup_edge hne_vkm1_z hz_nadj x
    have hxQ : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) = q * (x ⬝ᵥ x) := by
      rw [signlessLapMatrix_mulVec_normalizedQVec hG, dotProduct_smul, smul_eq_mul]
    have hray := Gplus.signlessLapSpectralRadius_dotProduct_mulVec_le x
    have hxdot_pos : 0 < x ⬝ᵥ x := by
      have h1 : 0 < x (v ⟨k - 1, by omega⟩) * x (v ⟨k - 1, by omega⟩) :=
        mul_pos (normalizedQVec_pos hG _) (normalizedQVec_pos hG _)
      exact lt_of_lt_of_le h1 (Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (normalizedQVec_pos hG i).le (normalizedQVec_pos hG i).le)
        (Finset.mem_univ _))
    have hnorm_lt : x ⬝ᵥ x < q / 2 + 3 :=
      (lem_x_norm_of_bounds hn6 hG hmax hk hv hmin hmax_v hq5).2
    have hmul_ge : 1 ≤ (qplus - q) * (x ⬝ᵥ x) := by linarith
    have hdiv_ge : 1 / (x ⬝ᵥ x) ≤ qplus - q := (div_le_iff₀ hxdot_pos).mpr hmul_ge
    have hdiv_gt : 2 / (q + 6) < 1 / (x ⬝ᵥ x) := by
      rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < q + 6) hxdot_pos]
      linarith
    linarith
  have hqp4 : 4 < qplus := by
    have : 0 < 2 / (q + 6) := div_pos two_pos (by linarith)
    linarith
  -- Step 2: v_0, ..., v_{k-2} is a pendant path in both G and G⁺
  let w : Fin (k - 1) → Fin n := fun i ↦ v ⟨i.val, by omega⟩
  have hp_km2 := lem_auxiliary_results_pendant hn6 hG hmax (by omega) hv hmin hmax_v
  have hp_G : IsPendantPath G w := by
    have hp_km2' := (isPendantPath_def G _).mp hp_km2
    rw [isPendantPath_def]
    refine ⟨fun i j h ↦ Fin.ext (by simpa [w] using congrArg Fin.val (hinj h)),
      fun i hi ↦ hadj i (by omega), fun _ ↦ hp_km2'.2.2.1 (by omega), fun i hi0 hi ↦ ?_⟩
    by_cases hi_last : i = k - 3
    · have : w ⟨i, by omega⟩ = v ⟨k - 3, by omega⟩ := by
        dsimp [w]; congr 1; exact Fin.ext hi_last
      rw [this]; exact hd_k2
    · exact hp_km2'.2.2.2 i hi0 (by omega)
  have hp_Gplus : IsPendantPath Gplus w := by
    have hp_G' := (isPendantPath_def G w).mp hp_G
    rw [isPendantPath_def]
    refine ⟨hp_G'.1, fun i hi ↦ (le_sup_left : G ≤ Gplus) (hp_G'.2.1 i hi),
      fun h2 ↦ ?_, fun i hi0 hi ↦ ?_⟩
    · have hne1 : w ⟨0, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (hinj h); dsimp [w] at this; omega
      have hne2 : w ⟨0, by omega⟩ ≠ z := (mem_offPathSet v z).mp hzC ⟨0, by omega⟩
      rw [sup_edge_degree_of_ne hne_vkm1_z hne1 hne2]
      exact hp_G'.2.2.1 h2
    · have hne1 : w ⟨i, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (hinj h); dsimp [w] at this; omega
      have hne2 : w ⟨i, by omega⟩ ≠ z := (mem_offPathSet v z).mp hzC ⟨i, by omega⟩
      rw [sup_edge_degree_of_ne hne_vkm1_z hne1 hne2]
      exact hp_G'.2.2.2 i hi0 hi
  -- Step 3: γ(G⁺) / γ(G) > (1 + k / q²) * (x_{k-1} / x⁺_{k-1})
  have hgamma_G : principalRatio G hG = USeq q (k - 2) / x (v ⟨k - 2, by omega⟩) := by
    have h := lem_gamma_eq_of_pendantPath hG hq4 (by omega) hv hmin (j := k - 1) (by omega)
      (by omega) hp_G
    simpa only [show k - 1 - 1 = k - 2 by omega] using h
  have hgamma_Gp : USeq qplus (k - 2) / xplus (v ⟨k - 2, by omega⟩) ≤ principalRatio Gplus hGplus :=
    by
    have h := pendantPath_principalRatio_ge hGplus hqp4 (j := k - 1) (by omega) hp_Gplus
    simpa only [w, show k - 1 - 1 = k - 2 by omega] using h
  have hU_ratio : 1 + (k : ℝ) / q ^ 2 < USeq qplus (k - 2) / USeq q (k - 2) :=
    USeq_ratio_gt_one_add hq30 hqp_gt hk_ge10
  have hratio_gamma :
      (1 + (k : ℝ) / q ^ 2) * (x (v ⟨k - 2, by omega⟩) / xplus (v ⟨k - 2, by omega⟩)) <
        principalRatio Gplus hGplus / principalRatio G hG := by
    have hx_pos : 0 < x (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hG _
    have hxp_pos : 0 < xplus (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hGplus _
    have hUG_pos : 0 < USeq q (k - 2) := USeq_pos hq4 (k - 2)
    have hgamma_G_pos : 0 < principalRatio G hG := principalRatio_pos hG
    have hle : (USeq qplus (k - 2) / USeq q (k - 2)) *
          (x (v ⟨k - 2, by omega⟩) / xplus (v ⟨k - 2, by omega⟩)) ≤
        principalRatio Gplus hGplus / principalRatio G hG := by
      have hrew : (USeq qplus (k - 2) / USeq q (k - 2)) *
            (x (v ⟨k - 2, by omega⟩) / xplus (v ⟨k - 2, by omega⟩)) =
          (USeq qplus (k - 2) / xplus (v ⟨k - 2, by omega⟩)) /
            (USeq q (k - 2) / x (v ⟨k - 2, by omega⟩)) := by
        field_simp [hUG_pos.ne', hx_pos.ne', hxp_pos.ne']
      rw [hrew, ← hgamma_G]
      exact div_le_div_of_nonneg_right hgamma_Gp hgamma_G_pos.le
    have hlt := mul_lt_mul_of_pos_right hU_ratio (div_pos hx_pos hxp_pos)
    exact lt_of_lt_of_le hlt hle
  -- Step 4: Both cases yield x_{k-1} / x⁺_{k-1} > 1 - 8 / m
  have hsub_lt : xplus (v ⟨k - 2, by omega⟩) - x (v ⟨k - 2, by omega⟩) < 4 / m :=
    claim_xplus_sub_x hn6 hG hmax hk hv hmin hmax_v hq_ge hzC hz_nadj hGplus
  have hx_div_xplus : 1 - 8 / m < x (v ⟨k - 2, by omega⟩) / xplus (v ⟨k - 2, by omega⟩) := by
    have hm_pos : 0 < m := by linarith
    by_cases hcase : xplus (v ⟨k - 1, by omega⟩) = 1
    · -- Case 1: maximum entry of x⁺ is still attained at v_k
      have hdeg_vk_plus : Gplus.degree (v ⟨k - 1, by omega⟩) = n - k + 1 := by
        rw [sup_edge_degree_of_ne hne_vkm1_z hne_vk_vkm1 hne_vk_z, hdeg_vk]
      have hvkm1_nb_plus : v ⟨k - 2, by omega⟩ ∈ Gplus.neighborFinset (v ⟨k - 1, by omega⟩) := by
        rw [sup_edge_neighborFinset_of_ne hne_vkm1_z hne_vk_vkm1 hne_vk_z, hnb_vk]
        exact Finset.mem_insert_self _ _
      have hqp_gt_th : 2 * m + 3 / 2 < qplus := by
        have : 0 < 2 / (q + 6) := div_pos two_pos (by linarith)
        linarith
      have hxp_gt_half : (1 : ℝ) / 2 < xplus (v ⟨k - 2, by omega⟩) :=
        entry_gt_half_of_eig_gt hGplus hdeg_vk_plus hcase hqp_gt_th hvkm1_nb_plus
      have hxp_pos : 0 < xplus (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hGplus _
      rw [lt_div_iff₀ hxp_pos]
      have h1 : 4 / m < (8 / m) * xplus (v ⟨k - 2, by omega⟩) := by
        have hrew : 4 / m = (8 / m) * ((1 : ℝ) / 2) := by ring
        rw [hrew]
        exact mul_lt_mul_of_pos_left hxp_gt_half (by positivity)
      linarith
    · -- Case 2: x⁺(v_k) < 1; show x⁺(v_{k-1}) = 1
      have hxp_vk_lt : xplus (v ⟨k - 1, by omega⟩) < 1 :=
        lt_of_le_of_ne (normalizedQVec_le_one hGplus _) hcase
      have hqp_gt_nk : m < qplus := by
        have : 0 < 2 / (q + 6) := div_pos two_pos (by linarith)
        linarith
      have hxp_vkm1_eq : xplus (v ⟨k - 2, by omega⟩) = 1 :=
        xplus_vkm1_eq_one_of_vk_lt_one hk hv hd_k2 hnb_vk hdeg_vk hzC rfl hGplus hqp_gt_nk hqp4
          hp_Gplus hxp_vk_lt
      rw [hxp_vkm1_eq, div_one]
      have : 4 / m < 8 / m := div_lt_div_of_pos_right (by norm_num) hm_pos
      linarith
  -- Step 5: Combine (1 + k / q²) * (1 - 8 / m) > 1 to get γ(G⁺) > γ(G), contradiction
  have hprod_gt_one : 1 < (1 + (k : ℝ) / q ^ 2) * (1 - 8 / m) := by
    have hm_pos : 0 < m := by linarith
    have hq_upper : q < (5 / 2 : ℝ) * m := by
      have hcast : ((n - k + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
      linarith
    have hq2_lt : 16 * q ^ 2 < (k : ℝ) * m := by
      nlinarith only [hq_upper, hm_pos, hk_gt_100m, hq30]
    have h1 : (1 / 2 : ℝ) ≤ 1 - 8 / m := by
      have : 8 / m ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
      linarith
    have h2 : 8 / m < ((k : ℝ) / q ^ 2) * (1 / 2) := by
      have hrew : ((k : ℝ) / q ^ 2) * (1 / 2) = (k : ℝ) / (2 * q ^ 2) := by ring
      rw [hrew, div_lt_div_iff₀ hm_pos (by positivity : (0 : ℝ) < 2 * q ^ 2)]
      linarith
    have h3 : ((k : ℝ) / q ^ 2) * (1 / 2) ≤ ((k : ℝ) / q ^ 2) * (1 - 8 / m) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have h1_pos : 0 < 1 + (k : ℝ) / q ^ 2 := by positivity
  have hgam_gt : 1 < principalRatio Gplus hGplus / principalRatio G hG := by
    have hmul := mul_lt_mul_of_pos_left hx_div_xplus h1_pos
    exact lt_trans hprod_gt_one (lt_trans hmul hratio_gamma)
  have hgam_lt : principalRatio G hG < principalRatio Gplus hGplus :=
    (one_lt_div (principalRatio_pos hG)).mp hgam_gt
  have hmax_le := (isMaxPrincipalRatio_def G hG).mp hmax Gplus hGplus
  linarith

/-- **Lemma 3.7 (`lem:xk-1-upper-bound`, parameterized by `d(v_{k-2}) = 2`)**: For all sufficiently
large `n`, any extremal graph `G` on `Fin n` with shortest min-to-max path `v : Fin k → Fin n`
(`k ≥ 4`) and `G.degree (v ⟨k - 3, _⟩) = 2` satisfies `x_{k-1} < n ^ (-1 / 6)`. -/
theorem lem_xk_1_upper_bound_of_deg_k2 :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
        (_hmax : IsMaxPrincipalRatio G hG) (k : ℕ) (hk : 4 ≤ k) (v : Fin k → Fin n)
        (_hv : IsShortestPath G v)
        (_hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
          @minEntry _ _ hG.nonempty (normalizedQVec G hG))
        (_hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
        (_hd_k2 : G.degree (v ⟨k - 3, by omega⟩) = 2),
        normalizedQVec G hG (v ⟨k - 2, by omega⟩) < (n : ℝ) ^ (-(1 : ℝ) / 6) := by
  obtain ⟨N₁, hN₁⟩ := lem_small_q_of_deg_k2
  obtain ⟨N₂, hN₂⟩ := lem_n_k_value (1 / 10) (by norm_num)
  have hev1 : ∀ᶠ n : ℕ in atTop, (30 : ℝ) < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (30 : ℝ))
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < 1 / 200 :=
    tendsto_log_div_id.eventually (gt_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ n : ℕ in atTop, max (max N₁ N₂) 100 ≤ n :=
    eventually_ge_atTop (max (max N₁ N₂) 100)
  have hev_all := hev1.and (hev2.and hev3)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  refine ⟨N, fun n hn G _ hG hmax k hk v hv hmin hmax_v hd_k2 ↦ ?_⟩
  obtain ⟨hlog_big, hln_small, hn_ge⟩ := hN n hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
  have hn100 : 100 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn6 : 6 ≤ n := by omega
  have hq_small : G.signlessLapSpectralRadius < 2 * ((n - k : ℕ) : ℝ) + 3 / 2 :=
    hN₁ n hnN₁ G hG hmax k hk v hv hmin hmax_v hd_k2
  have hnk_asymp := hN₂ n hnN₂ G hG hmax k (by omega) v hv hmin hmax_v
  rw [abs_lt] at hnk_asymp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hu_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hL_pos
  have hu_gt200 : (200 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := by
    have h1 : Real.log (n : ℝ) < (1 / 200) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hln_small
    rw [lt_div_iff₀ hL_pos]
    linarith
  let m : ℝ := ((n - k : ℕ) : ℝ)
  have hm_lo : (9 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) < m := by
    have h1 : (9 / 10 : ℝ) < m / ((n : ℝ) / Real.log (n : ℝ)) := by linarith [hnk_asymp.1]
    exact (lt_div_iff₀ hu_pos).mp h1
  have hm_hi : m < (11 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
    have h1 : m / ((n : ℝ) / Real.log (n : ℝ)) < 11 / 10 := by linarith [hnk_asymp.2]
    exact (div_lt_iff₀ hu_pos).mp h1
  have hm_gt100 : (100 : ℝ) < m := by linarith
  have ⟨_, hkn⟩ := extremal_k_bounds hn6 hG hmax (by omega) hv hmin hmax_v
  have hq4 : 4 < G.signlessLapSpectralRadius := extremal_q_gt_four hn6 hG hmax
  -- Compare with kite graph H = P_{k-1} · K_{n - k + 2}
  obtain ⟨H, hH, hqH_gt, hqH4, hrat_H⟩ :=
    exists_kiteGraph_on_fin (n := n) (r := k - 1) (by omega) (by omega)
  let qH := (kiteGraph (k - 1) (n - (k - 1) + 1)).signlessLapSpectralRadius
  have hqH_gt' : 2 * m + 2 < qH := by
    have hsub : n - (k - 1) = n - k + 1 := by omega
    have h1 : 2 * ((n - (k - 1) : ℕ) : ℝ) < qH := hqH_gt
    rw [hsub] at h1
    have hcast : ((n - k + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    linarith
  -- Lower bound γ(H) > (2m + 1) * (2m - (2m - 1)⁻¹)^(k - 3)
  let A : ℝ := 2 * m - (2 * m - 1)⁻¹
  let B : ℝ := 2 * m - 1 / 2 - (2 * m + 3 / 2)⁻¹
  have hA_pos : 0 < A := by
    have : (2 * m - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    dsimp [A]; linarith
  have hB_pos : 0 < B := by
    have : (2 * m + 3 / 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    dsimp [B]; linarith
  have hH_lower : (2 * m + 1) * A ^ (k - 3) < principalRatio H hH := by
    rw [hrat_H]
    have hbd := (lem_bound_Ui hqH4 (j := k - 1) (by omega)).1
    simp only [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] at hbd
    have h1 : 2 * m + 1 < qH - 1 := by linarith
    have h2 : A < qH - 2 - (qH - 3)⁻¹ := by
      have hinv : (qH - 3)⁻¹ < (2 * m - 1)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
      dsimp [A]; linarith
    have hpow : A ^ (k - 3) ≤ (qH - 2 - (qH - 3)⁻¹) ^ (k - 3) :=
      pow_le_pow_left₀ hA_pos.le h2.le _
    calc (2 * m + 1) * A ^ (k - 3)
        < (qH - 1) * A ^ (k - 3) := mul_lt_mul_of_pos_right h1 (pow_pos hA_pos _)
      _ ≤ (qH - 1) * (qH - 2 - (qH - 3)⁻¹) ^ (k - 3) :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
      _ ≤ USeq qH (k - 2) := hbd
  -- Upper bound γ(G) < (2m + 1) * B^(k - 3) / x_{k-1}
  let q := G.signlessLapSpectralRadius
  have hG_upper : principalRatio G hG <
      (2 * m + 1) * B ^ (k - 3) / normalizedQVec G hG (v ⟨k - 2, by omega⟩) := by
    have hgam := lem_gamma hG hq4 (by omega) hv hmin (j := k - 1) (by omega) (by omega)
    simp only [show k - 1 - 1 = k - 2 by omega] at hgam
    have hbd := (lem_bound_Ui hq4 (j := k - 1) (by omega)).2
    simp only [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] at hbd
    have h1 : q - 1 < 2 * m + 1 := by linarith
    have h2 : q - 2 - q⁻¹ < B := by
      have hinv : (2 * m + 3 / 2)⁻¹ < q⁻¹ := inv_strictAnti₀ (by linarith) hq_small
      dsimp [B]; linarith
    have hbase_nn : 0 ≤ q - 2 - q⁻¹ := by
      have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hU_lt : USeq q (k - 2) < (2 * m + 1) * B ^ (k - 3) := by
      calc USeq q (k - 2)
          ≤ (q - 1) * (q - 2 - q⁻¹) ^ (k - 3) := hbd
        _ ≤ (q - 1) * B ^ (k - 3) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn h2.le _) (by linarith)
        _ < (2 * m + 1) * B ^ (k - 3) := mul_lt_mul_of_pos_right h1 (pow_pos hB_pos _)
    have hx_pos : 0 < normalizedQVec G hG (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hG _
    exact lt_of_le_of_lt hgam (div_lt_div_of_pos_right hU_lt hx_pos)
  -- Deduce x_{k-1} < (B / A)^(k - 3)
  have hmax_le := (isMaxPrincipalRatio_def G hG).mp hmax H hH
  have hx_lt_pow : normalizedQVec G hG (v ⟨k - 2, by omega⟩) < (B / A) ^ (k - 3) := by
    have hx_pos : 0 < normalizedQVec G hG (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hG _
    have hmul : (2 * m + 1) * A ^ (k - 3) * normalizedQVec G hG (v ⟨k - 2, by omega⟩) <
        (2 * m + 1) * B ^ (k - 3) := by
      have hcomb : (2 * m + 1) * A ^ (k - 3) <
          (2 * m + 1) * B ^ (k - 3) / normalizedQVec G hG (v ⟨k - 2, by omega⟩) :=
        lt_of_lt_of_le hH_lower (hmax_le.trans hG_upper.le)
      exact (lt_div_iff₀ hx_pos).mp hcomb
    have hcancel : A ^ (k - 3) * normalizedQVec G hG (v ⟨k - 2, by omega⟩) < B ^ (k - 3) := by
      have hpos : 0 < 2 * m + 1 := by linarith
      nlinarith
    rw [div_pow, lt_div_iff₀ (pow_pos hA_pos _)]
    linarith
  -- Show B / A < 1 - 1 / (5m)
  have hBA_lt : B / A < 1 - 1 / (5 * m) := by
    rw [div_lt_iff₀ hA_pos]
    have hinv1 : (2 * m - 1)⁻¹ < 1 / 10 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    have hinv2 : 0 < (2 * m + 3 / 2)⁻¹ := inv_pos.mpr (by linarith)
    have hterm : (1 / (5 * m)) * A < 2 / 5 := by
      have h1 : A < 2 * m := by
        have : 0 < (2 * m - 1)⁻¹ := inv_pos.mpr (by linarith)
        dsimp [A]; linarith
      have h2 : (1 / (5 * m)) * (2 * m) = 2 / 5 := by
        field_simp [(show m ≠ 0 by linarith)]
      calc (1 / (5 * m)) * A < (1 / (5 * m)) * (2 * m) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = 2 / 5 := h2
    dsimp [A, B] at hterm ⊢
    linarith
  have hBA_pow_lt : (B / A) ^ (k - 3) < (1 - 1 / (5 * m)) ^ (k - 3) :=
    pow_lt_pow_left₀ hBA_lt (div_nonneg hB_pos.le hA_pos.le) (by omega)
  -- Exponential bound: (1 - 1 / (5m))^(k - 3) ≤ exp(-(k - 3) / (5m)) < n ^ (-1/6)
  have hexp_le : (1 - 1 / (5 * m)) ^ (k - 3) ≤
      Real.exp (-(((k - 3 : ℕ) : ℝ)) / (5 * m)) := by
    have h1 : 1 - 1 / (5 * m) ≤ Real.exp (-(1 / (5 * m))) := by
      have := Real.add_one_le_exp (-(1 / (5 * m)))
      linarith
    have h1_nn : 0 ≤ 1 - 1 / (5 * m) := by
      have : 1 / (5 * m) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      linarith
    calc (1 - 1 / (5 * m)) ^ (k - 3)
        ≤ (Real.exp (-(1 / (5 * m)))) ^ (k - 3) := pow_le_pow_left₀ h1_nn h1 _
      _ = Real.exp (((k - 3 : ℕ) : ℝ) * -(1 / (5 * m))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(((k - 3 : ℕ) : ℝ)) / (5 * m)) := by congr 1; ring
  have hexp_arg : -(((k - 3 : ℕ) : ℝ)) / (5 * m) < -Real.log (n : ℝ) / 6 := by
    have hk_cast : ((k - 3 : ℕ) : ℝ) = (n : ℝ) - m - 3 := by
      have h1 : m = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; linarith
    rw [hk_cast]
    have hnm_gt : (10 / 11 : ℝ) * Real.log (n : ℝ) < (n : ℝ) / m := by
      have h1 : m * Real.log (n : ℝ) < (11 / 10 : ℝ) * (n : ℝ) := by
        have h' : m * (10 / 11) < (n : ℝ) / Real.log (n : ℝ) := by linarith
        have := (lt_div_iff₀ hL_pos).mp h'
        linarith
      rw [lt_div_iff₀ (by linarith : 0 < m)]
      linarith
    have hratio_gt : (5 / 6 : ℝ) * Real.log (n : ℝ) < ((n : ℝ) - m - 3) / m := by
      have hsplit : ((n : ℝ) - m - 3) / m = (n : ℝ) / m - 1 - 3 / m := by
        field_simp [(show m ≠ 0 by linarith)]
      rw [hsplit]
      have h3m : 3 / m < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hm_pos : 0 < m := by linarith
    have hmul : (5 / 6 : ℝ) * Real.log (n : ℝ) * m < (n : ℝ) - m - 3 :=
      (lt_div_iff₀ hm_pos).mp hratio_gt
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 5 * m) (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hexp_lt : Real.exp (-(((k - 3 : ℕ) : ℝ)) / (5 * m)) < (n : ℝ) ^ (-(1 : ℝ) / 6) := by
    rw [Real.rpow_def_of_pos hn_pos]
    have hrew : Real.log (n : ℝ) * (-(1 : ℝ) / 6) = -Real.log (n : ℝ) / 6 := by ring
    rw [hrew]
    exact Real.exp_lt_exp.mpr hexp_arg
  exact lt_trans (lt_trans hx_lt_pow hBA_pow_lt) (lt_of_le_of_lt hexp_le hexp_lt)

end SmallQAndUpperBound

end Papers.arxiv_2204_04650
