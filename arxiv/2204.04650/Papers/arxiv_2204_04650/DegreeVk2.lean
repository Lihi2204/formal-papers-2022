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

public import Papers.arxiv_2204_04650.Auxiliary

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Vertex Degree of `v_{k-2}` in Extremal Graphs (Section 3.2)

This module formalizes Subsection 3.2 (`subsection:degree-v-k2-2`) of Lele Liu, Shengming Hu,
and Changxiang He, *Maximum principal ratio of the signless Laplacian of graphs*
(`arXiv:2204.04650`), proving under standard Lean axioms that the vertex `v_{k-2}` on a shortest
path from a minimum-entry vertex to a maximum-entry vertex of the principal `Q`-eigenvector has
degree exactly `2` for all sufficiently large `n`.

## Main declarations

- `claim_sum_x_lt_one` (Claim 3.1): `∑ u ∈ N(v_{k-2}) ∩ N(v_k), x_u < 1` whenever
  `d(v_{k-2}) ≥ 3`.
- `claim_degree_k_2_le_three` (Claim 3.2): `d(v_{k-2}) ≤ 3`.
- `lem_degree_k_2_eq_two` (Lemma 3.5): for all sufficiently large `n`, `4 ≤ k` and
  `d(v_{k-2}) = 2`.
-/

public section

open SimpleGraph Matrix Filter
open scoped BigOperators Matrix

namespace Papers.arxiv_2204_04650

/-! ### 1. Structural Neighborhood Lemmas and Claims 3.1–3.2 -/

section Claims

/-- For an extremal graph `G` on `n ≥ 6` vertices with `k ≥ 4`, the neighborhood of `v_{k-2}`
(0-indexed `v ⟨k - 3, _⟩`) decomposes as `{v_{k-3}} ∪ T` where `T = N(v_{k-2}) ∩ N(v_k)`, and
`v_{k-3} ∉ T`. -/
private lemma neighborFinset_vk2_eq_insert_inter {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 4 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1) :
    let T := G.neighborFinset (v ⟨k - 3, by omega⟩) ∩ G.neighborFinset (v ⟨k - 1, by omega⟩)
    G.neighborFinset (v ⟨k - 3, by omega⟩) = insert (v ⟨k - 4, by omega⟩) T ∧
      v ⟨k - 4, by omega⟩ ∉ T := by
  intro T
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hnb_vk := lem_auxiliary_results_neighborFinset hn hG hmax (by omega) hv hmin hmax_v
  have hkm4_adj : G.Adj (v ⟨k - 3, by omega⟩) (v ⟨k - 4, by omega⟩) := by
    have h := (hadj (k - 4) (by omega)).symm
    simpa only [show k - 4 + 1 = k - 3 by omega] using h
  have hkm4_not_T : v ⟨k - 4, by omega⟩ ∉ T := by
    intro hmem
    have hvk_adj : G.Adj (v ⟨k - 1, by omega⟩) (v ⟨k - 4, by omega⟩) :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hmem).2
    exact hv.not_adj_of_add_two_le (i := k - 4) (j := k - 1) (by omega) (by omega) hvk_adj.symm
  refine ⟨?_, hkm4_not_T⟩
  ext u
  simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset, T]
  constructor
  · intro hu_adj
    by_cases hmem : u ∈ Finset.univ.image v
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      have hi_lt : i.val < k := i.isLt
      have hi_ne : i.val ≠ k - 3 := fun h ↦ by
        have : i = ⟨k - 3, by omega⟩ := Fin.ext h
        rw [this] at hu_adj
        exact G.ne_of_adj hu_adj rfl
      have hi_ge : k - 4 ≤ i.val := by
        by_contra hlt
        exact hv.not_adj_of_add_two_le (i := i.val) (j := k - 3) (by omega) (by omega) hu_adj.symm
      have hi_le : i.val ≤ k - 2 := by
        by_contra hgt
        exact hv.not_adj_of_add_two_le (i := k - 3) (j := i.val) (by omega) hi_lt hu_adj
      by_cases hi1 : i.val = k - 4
      · exact Or.inl (congrArg v (Fin.ext hi1))
      · have hi2 : i.val = k - 2 := by omega
        refine Or.inr ⟨hu_adj, ?_⟩
        rw [show i = ⟨k - 2, by omega⟩ from Fin.ext hi2]
        have h := (hadj (k - 2) (by omega)).symm
        simpa only [show k - 2 + 1 = k - 1 by omega] using h
    · refine Or.inr ⟨hu_adj, ?_⟩
      have huC : u ∈ offPathSet v :=
        (mem_offPathSet v u).mpr fun i hi ↦ hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      exact (SimpleGraph.mem_neighborFinset G _ _).mp
        (by rw [hnb_vk]; exact Finset.mem_insert_of_mem huC)
  · rintro (rfl | ⟨hu_adj, _⟩)
    · exact hkm4_adj
    · exact hu_adj

/-- **Claim 3.1 (`claim:sum-x-leq-1`)**: If `d(v_{k-2}) ≥ 3`, then for
`T := N(v_{k-2}) ∩ N(v_k)` we have `∑ u ∈ T, x_u < 1`. -/
theorem claim_sum_x_lt_one {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 4 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hdeg : 3 ≤ G.degree (v ⟨k - 3, by omega⟩)) :
    ∑ u ∈ G.neighborFinset (v ⟨k - 3, by omega⟩) ∩ G.neighborFinset (v ⟨k - 1, by omega⟩),
      normalizedQVec G hG u < 1 := by
  let x := normalizedQVec G hG
  let q := G.signlessLapSpectralRadius
  let T := G.neighborFinset (v ⟨k - 3, by omega⟩) ∩ G.neighborFinset (v ⟨k - 1, by omega⟩)
  have hq4 : 4 < q := extremal_q_gt_four hn hG hmax
  have ⟨_, hkn⟩ := extremal_k_bounds hn hG hmax (by omega) hv hmin hmax_v
  have ⟨_, hq_lt⟩ := lem_auxiliary_results_q hn hG hmax (by omega) hv hmin hmax_v
  have hp := lem_auxiliary_results_pendant hn hG hmax (by omega) hv hmin hmax_v
  have ⟨hnb_eq, hkm4_not_T⟩ := neighborFinset_vk2_eq_insert_inter hn hG hmax hk hv hmin hmax_v
  have hdeg_T : G.degree (v ⟨k - 3, by omega⟩) = T.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq,
      Finset.card_insert_of_notMem hkm4_not_T]
  have hT_ge2 : 2 ≤ T.card := by omega
  have heig := normalizedQVec_eig_eq hG (v ⟨k - 3, by omega⟩)
  rw [hnb_eq, Finset.sum_insert hkm4_not_T, hdeg_T] at heig
  have hx_km4 : x (v ⟨k - 4, by omega⟩) = USeq q (k - 4) * x (v ⟨0, by omega⟩) :=
    pendantPath_entry_eq hG hq4 hp (k - 4) (by omega)
  have hx_km3 : x (v ⟨k - 3, by omega⟩) = USeq q (k - 3) * x (v ⟨0, by omega⟩) :=
    pendantPath_entry_eq hG hq4 hp (k - 3) (by omega)
  have hrec : USeq q (k - 2) = (q - 2) * USeq q (k - 3) - USeq q (k - 4) := by
    have h := USeq_succ_succ hq4 (k - 4)
    simpa only [show k - 4 + 2 = k - 2 by omega, show k - 4 + 1 = k - 3 by omega] using h
  have hsum_eq : ∑ u ∈ T, x u =
      (USeq q (k - 2) - ((T.card : ℝ) - 1) * USeq q (k - 3)) * x (v ⟨0, by omega⟩) := by
    have hcast : ((T.card + 1 : ℕ) : ℝ) = (T.card : ℝ) + 1 := by push_cast; ring
    change q * x (v ⟨k - 3, by omega⟩) =
      ((T.card + 1 : ℕ) : ℝ) * x (v ⟨k - 3, by omega⟩) +
        (x (v ⟨k - 4, by omega⟩) + ∑ u ∈ T, x u) at heig
    rw [hcast, hx_km4, hx_km3] at heig
    rw [hrec]
    linarith
  have hgamma_eq : principalRatio G hG = (x (v ⟨0, by omega⟩))⁻¹ := by
    rw [principalRatio_eq_inv_minEntry_normalizedQVec hG, ← hmin]
  have hx0_pos : 0 < x (v ⟨0, by omega⟩) := normalizedQVec_pos hG _
  have hgamma_mul : principalRatio G hG * (∑ u ∈ T, x u) =
      USeq q (k - 2) - ((T.card : ℝ) - 1) * USeq q (k - 3) := by
    rw [hgamma_eq, hsum_eq]
    field_simp [hx0_pos.ne']
  by_contra hge
  push Not at hge
  have hU_km3_pos : 0 < USeq q (k - 3) := USeq_pos hq4 (k - 3)
  have hT_sub_pos : (0 : ℝ) < (T.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT_ge2
    linarith
  have hgamma_lt : principalRatio G hG < USeq q (k - 2) := by
    have hgamma_pos : 0 < principalRatio G hG := principalRatio_pos hG
    have h1 : principalRatio G hG ≤ principalRatio G hG * (∑ u ∈ T, x u) :=
      le_mul_of_one_le_right hgamma_pos.le hge
    nlinarith
  obtain ⟨H, hH, hqH_gt, _, hrat_H⟩ :=
    exists_kiteGraph_on_fin (n := n) (r := k - 1) (by omega) (by omega)
  have hH_le : principalRatio H hH ≤ principalRatio G hG :=
    (isMaxPrincipalRatio_def G hG).mp hmax H hH
  have hU_lt : USeq (kiteGraph (k - 1) (n - (k - 1) + 1)).signlessLapSpectralRadius (k - 2) <
      USeq q (k - 2) := by
    rw [show k - 2 = k - 1 - 1 by omega, ← hrat_H]
    exact lt_of_le_of_lt hH_le hgamma_lt
  have hqH_lt_q : (kiteGraph (k - 1) (n - (k - 1) + 1)).signlessLapSpectralRadius < q :=
    lt_of_USeq_lt hq4 (i := k - 2) (by omega) hU_lt
  have hcast_eq : ((n - (k - 1) : ℕ) : ℝ) = ((n - k + 1 : ℕ) : ℝ) := by congr 1; omega
  linarith

/-- **Claim 3.2 (`claim:degree-k-2-geq-3`)**: For an extremal graph `G` on `n ≥ 6` vertices with
`k ≥ 4`, the vertex `v_{k-2}` has degree at most `3`. -/
theorem claim_degree_k_2_le_three {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 4 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1) :
    G.degree (v ⟨k - 3, by omega⟩) ≤ 3 := by
  by_contra hgt
  push Not at hgt
  let T := G.neighborFinset (v ⟨k - 3, by omega⟩) ∩ G.neighborFinset (v ⟨k - 1, by omega⟩)
  have hlt := claim_sum_x_lt_one hn hG hmax hk hv hmin hmax_v (by omega)
  have ⟨hnb_eq, hkm4_not_T⟩ := neighborFinset_vk2_eq_insert_inter hn hG hmax hk hv hmin hmax_v
  have hdeg_T : G.degree (v ⟨k - 3, by omega⟩) = T.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq,
      Finset.card_insert_of_notMem hkm4_not_T]
  have hT_ge3 : 3 ≤ T.card := by omega
  have hU := (lem_U_bound hn hG hmax (by omega) hv hmin hmax_v (U := T)
    Finset.inter_subset_right).1
  have hT_real : (3 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT_ge3
  linarith

end Claims

/-! ### 2. Rayleigh Deletion, Connectivity, and Asymptotic Helpers for Lemma 3.5 -/

section DegreeTwoHelpers

/-- Deleting a set `E` of edges from `G` reduces `q_1(G)` by at most `8 * |E| / (q_1(G) - 4)`
whenever `q_1(G) > 4` and `‖x‖² > q_1(G) / 2 - 2`. -/
private lemma rayleigh_deleteEdges_ge {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) {E : Finset (Sym2 (Fin n))}
    [DecidableRel (G.deleteEdges (E : Set (Sym2 (Fin n)))).Adj]
    (hnorm : G.signlessLapSpectralRadius / 2 - 2 < normalizedQVec G hG ⬝ᵥ normalizedQVec G hG)
    (hq4 : 4 < G.signlessLapSpectralRadius) :
    G.signlessLapSpectralRadius - 8 * (E.card : ℝ) / (G.signlessLapSpectralRadius - 4) ≤
      (G.deleteEdges (E : Set (Sym2 (Fin n)))).signlessLapSpectralRadius := by
  let H := G.deleteEdges (E : Set (Sym2 (Fin n)))
  let x := normalizedQVec G hG
  let q := G.signlessLapSpectralRadius
  have hHG : H ≤ G := SimpleGraph.deleteEdges_le _
  have hdiff := dotProduct_signlessLapMatrix_sub_of_le hHG x
  have hbound_pairs : ∀ F : Finset (Sym2 (Fin n)),
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ s(i, j) ∈ F then (4 : ℝ) else 0) ≤
        8 * (F.card : ℝ) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert e F he ih =>
        rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
        have hstep : (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ s(i, j) ∈ insert e F then (4 : ℝ) else 0) ≤
            (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ s(i, j) ∈ F then (4 : ℝ) else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ s(i, j) = e then (4 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [Finset.mem_insert]
          by_cases hne : i ≠ j
          · by_cases h1 : s(i, j) = e
            · simp [hne, h1, he]
            · by_cases h2 : s(i, j) ∈ F <;> simp [hne, h1, h2]
          · simp [hne]
        have hsingle : (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ s(i, j) = e then (4 : ℝ) else 0) ≤ 8 := by
          refine Sym2.inductionOn e fun a b ↦ ?_
          have hle_ab : ∀ i j : Fin n,
              (if i ≠ j ∧ s(i, j) = s(a, b) then (4 : ℝ) else 0) ≤
                (if i = a ∧ j = b then (4 : ℝ) else 0) +
                (if i = b ∧ j = a then (4 : ℝ) else 0) := by
            intro i j
            by_cases h1 : i ≠ j ∧ s(i, j) = s(a, b)
            · rcases Sym2.eq_iff.mp h1.2 with h2 | h3
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
                split_ifs <;> norm_num
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
                split_ifs <;> norm_num
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
              split_ifs <;> norm_num
          have hpair : ∀ x y : Fin n,
              (∑ i : Fin n, ∑ j : Fin n, if i = x ∧ j = y then (4 : ℝ) else 0) = 4 := by
            intro x y
            rw [Finset.sum_eq_single x (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
              (fun hx ↦ absurd (Finset.mem_univ x) hx)]
            rw [Finset.sum_eq_single y (fun j _ hj ↦ by simp [hj])
              (fun hy ↦ absurd (Finset.mem_univ y) hy)]
            simp
          calc (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ s(i, j) = s(a, b) then (4 : ℝ) else 0)
              ≤ ∑ i : Fin n, ∑ j : Fin n,
                  ((if i = a ∧ j = b then (4 : ℝ) else 0) +
                    (if i = b ∧ j = a then (4 : ℝ) else 0)) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle_ab i j
            _ = (∑ i : Fin n, ∑ j : Fin n, if i = a ∧ j = b then (4 : ℝ) else 0) +
                  (∑ i : Fin n, ∑ j : Fin n, if i = b ∧ j = a then (4 : ℝ) else 0) := by
                simp only [Finset.sum_add_distrib]
            _ = 8 := by rw [hpair a b, hpair b a]; norm_num
        linarith
  have hsum_le :
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ ¬ H.Adj i j then (x i + x j) ^ 2 else 0) ≤
        8 * (E.card : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (hbound_pairs E)
    by_cases hcond : G.Adj i j ∧ ¬ H.Adj i j
    · have hne : i ≠ j := hcond.1.ne
      have hmem : s(i, j) ∈ E := by
        have hnot := hcond.2
        simp only [H, SimpleGraph.deleteEdges_adj, SetLike.mem_coe, not_and, not_not] at hnot
        exact hnot hcond.1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hne, hmem⟩ h)]
      have hxi0 : 0 < x i := normalizedQVec_pos hG i
      have hxi1 : x i ≤ 1 := normalizedQVec_le_one hG i
      have hxj0 : 0 < x j := normalizedQVec_pos hG j
      have hxj1 : x j ≤ 1 := normalizedQVec_le_one hG j
      nlinarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      split_ifs <;> norm_num
  have hQdiff : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) - x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) ≤
      4 * (E.card : ℝ) := by
    rw [hdiff]; linarith
  have hQG : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) = q * (x ⬝ᵥ x) := by
    rw [signlessLapMatrix_mulVec_normalizedQVec hG, dotProduct_smul, smul_eq_mul]
  have hx_ne : x ≠ 0 := by
    obtain ⟨v₀⟩ := hG.nonempty
    intro h0
    have hpos : 0 < x v₀ := normalizedQVec_pos hG v₀
    rw [show x v₀ = 0 from congrFun h0 v₀] at hpos
    exact lt_irrefl 0 hpos
  have hxx_pos : 0 < x ⬝ᵥ x := by linarith
  have hq4_pos : 0 < q - 4 := by linarith
  have hfrac_le : 4 * (E.card : ℝ) ≤ (8 * (E.card : ℝ) / (q - 4)) * (x ⬝ᵥ x) := by
    have h1 : 0 ≤ (E.card : ℝ) := Nat.cast_nonneg _
    have h2 : (q - 4) / 2 ≤ x ⬝ᵥ x := by linarith
    have h3 : (8 * (E.card : ℝ) / (q - 4)) * ((q - 4) / 2) = 4 * (E.card : ℝ) := by
      field_simp [hq4_pos.ne']; ring
    have h4 : (8 * (E.card : ℝ) / (q - 4)) * ((q - 4) / 2) ≤
        (8 * (E.card : ℝ) / (q - 4)) * (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  refine H.le_signlessLapSpectralRadius_of_dotProduct_mulVec hx_ne ?_
  rw [sub_mul]
  linarith

/-- Deleting any edge set `E` whose edges each have one endpoint in `offPathSet v` and neither
endpoint equal to `v_{k-1}` preserves connectedness of `G`. -/
private lemma connected_deleteEdges_of_extremal {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 4 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    {E : Finset (Sym2 (Fin n))}
    (hE_no_path : ∀ (i : ℕ) (hi : i + 1 < k), s(v ⟨i, by omega⟩, v ⟨i + 1, hi⟩) ∉ E)
    (hE_no_vk : ∀ w ∈ offPathSet v, s(w, v ⟨k - 1, by omega⟩) ∉ E) :
    (G.deleteEdges (E : Set (Sym2 (Fin n)))).Connected := by
  classical
  let H := G.deleteEdges (E : Set (Sym2 (Fin n)))
  have ⟨_, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hnb_vk := lem_auxiliary_results_neighborFinset hn hG hmax (by omega) hv hmin hmax_v
  have : Nonempty (Fin n) := hG.nonempty
  have hH_path : ∀ (i : ℕ) (hi : i + 1 < k), H.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) := by
    intro i hi
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hadj i hi, hE_no_path i hi⟩
  have hreach_vk : ∀ z : Fin n, H.Reachable z (v ⟨k - 1, by omega⟩) := by
    intro z
    by_cases hmem : z ∈ Finset.univ.image v
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      exact (pathWalkSuffix hH_path i.val i.isLt).reachable
    · have hzC : z ∈ offPathSet v :=
        (mem_offPathSet v z).mpr fun i hi ↦ hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      have hadj_G : G.Adj z (v ⟨k - 1, by omega⟩) :=
        ((SimpleGraph.mem_neighborFinset G _ _).mp
          (by rw [hnb_vk]; exact Finset.mem_insert_of_mem hzC)).symm
      have hadj_H : H.Adj z (v ⟨k - 1, by omega⟩) := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj_G, hE_no_vk z hzC⟩
      exact hadj_H.reachable
  exact ⟨fun a b ↦ (hreach_vk a).trans (hreach_vk b).symm⟩

/-- Neighborhood decomposition for `v_{k-1}` (0-indexed `v ⟨k - 2, _⟩`):
`N(v_{k-1}) = {v_{k-2}, v_k} ∪ S` where `S = N(v_{k-1}) ∩ C`. -/
private lemma neighborFinset_vk1_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {k : ℕ} (hk : 4 ≤ k) {v : Fin k → Fin n} (hv : IsShortestPath G v) :
    let S := G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v
    G.neighborFinset (v ⟨k - 2, by omega⟩) =
      insert (v ⟨k - 3, by omega⟩) (insert (v ⟨k - 1, by omega⟩) S) ∧
    v ⟨k - 3, by omega⟩ ∉ insert (v ⟨k - 1, by omega⟩) S ∧
    v ⟨k - 1, by omega⟩ ∉ S := by
  intro S
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hkm3_notS : v ⟨k - 3, by omega⟩ ∉ S := by
    intro hmem
    exact (mem_offPathSet v _).mp (Finset.mem_inter.mp hmem).2 ⟨k - 3, by omega⟩ rfl
  have hkm1_notS : v ⟨k - 1, by omega⟩ ∉ S := by
    intro hmem
    exact (mem_offPathSet v _).mp (Finset.mem_inter.mp hmem).2 ⟨k - 1, by omega⟩ rfl
  have hne : v ⟨k - 3, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  refine ⟨?_, by simp [hne, hkm3_notS], hkm1_notS⟩
  ext w
  simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset, S]
  constructor
  · intro hw_adj
    by_cases hmem : w ∈ Finset.univ.image v
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      have hi_lt : i.val < k := i.isLt
      have hi_ne : i.val ≠ k - 2 := fun h ↦ by
        have : i = ⟨k - 2, by omega⟩ := Fin.ext h
        rw [this] at hw_adj
        exact G.ne_of_adj hw_adj rfl
      have hi_ge : k - 3 ≤ i.val := by
        by_contra hlt
        exact hv.not_adj_of_add_two_le (i := i.val) (j := k - 2) (by omega) (by omega) hw_adj.symm
      by_cases hi1 : i.val = k - 3
      · exact Or.inl (congrArg v (Fin.ext hi1))
      · have hi2 : i.val = k - 1 := by omega
        exact Or.inr (Or.inl (congrArg v (Fin.ext hi2)))
    · exact Or.inr (Or.inr ⟨hw_adj,
        (mem_offPathSet v w).mpr fun i hi ↦ hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)⟩)
  · rintro (rfl | rfl | ⟨hw_adj, _⟩)
    · have h := (hadj (k - 3) (by omega)).symm
      simpa only [show k - 3 + 1 = k - 2 by omega] using h
    · have h := hadj (k - 2) (by omega)
      simpa only [show k - 2 + 1 = k - 1 by omega] using h
    · exact hw_adj

/-- Bernoulli-type lower bound on the `m`-th power of `(q' - 2 - (q' - 3)⁻¹) / (q - 2 - q⁻¹)`
when `q - q' ≤ C / (q - 4)` with `C ≤ 64`, `q > 1000`, and `m / q² < 1 / 10000`. -/
private lemma ratio_pow_gt_of_q_sub {q q' C : ℝ} {m : ℕ}
    (hq : 1000 < q) (hC_le : C ≤ 64) (hq' : q - C / (q - 4) ≤ q')
    (hm : (m : ℝ) / q ^ 2 < 1 / 10000) :
    (99 : ℝ) / 100 < ((q' - 2 - (q' - 3)⁻¹) / (q - 2 - q⁻¹)) ^ m := by
  have hq4 : 0 < q - 4 := by linarith
  have hq3 : 0 < q - 3 := by linarith
  have hC_small : C / (q - 4) < 1 := by
    rw [div_lt_one hq4]; linarith
  have hq'_gt : q - 1 < q' := by linarith
  have hq'3 : 0 < q' - 3 := by linarith
  have hq_pos : 0 < q := by linarith
  have hden_gt : q - 3 < q - 2 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hden_pos : 0 < q - 2 - q⁻¹ := by linarith
  have hinv_diff : (q' - 3)⁻¹ - q⁻¹ ≤ 4 / (q * (q - 4)) := by
    have h1 : (q' - 3)⁻¹ - q⁻¹ = (q - q' + 3) / (q * (q' - 3)) := by
      field_simp [hq'3.ne', hq_pos.ne']; ring
    rw [h1]
    have hnum : q - q' + 3 ≤ 4 := by linarith
    have hden_le : q * (q - 4) ≤ q * (q' - 3) := by nlinarith
    calc (q - q' + 3) / (q * (q' - 3))
        ≤ 4 / (q * (q' - 3)) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 4 / (q * (q - 4)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
  have hgap : (q - q') + ((q' - 3)⁻¹ - q⁻¹) ≤ (64 * q + 4) / (q * (q - 4)) := by
    have h1 : q - q' ≤ 64 / (q - 4) := by
      have h2 : C / (q - 4) ≤ 64 / (q - 4) := div_le_div_of_nonneg_right hC_le hq4.le
      linarith
    have h2 : 64 / (q - 4) + 4 / (q * (q - 4)) = (64 * q + 4) / (q * (q - 4)) := by
      field_simp [hq_pos.ne', hq4.ne']
    linarith
  have hratio_gap :
      ((q - q') + ((q' - 3)⁻¹ - q⁻¹)) / (q - 2 - q⁻¹) < 70 / q ^ 2 := by
    have h1 : ((q - q') + ((q' - 3)⁻¹ - q⁻¹)) / (q - 2 - q⁻¹) ≤
        ((64 * q + 4) / (q * (q - 4))) / (q - 3) := by
      calc ((q - q') + ((q' - 3)⁻¹ - q⁻¹)) / (q - 2 - q⁻¹)
          ≤ ((64 * q + 4) / (q * (q - 4))) / (q - 2 - q⁻¹) :=
            div_le_div_of_nonneg_right hgap hden_pos.le
        _ ≤ ((64 * q + 4) / (q * (q - 4))) / (q - 3) :=
            div_le_div_of_nonneg_left (by positivity) hq3 hden_gt.le
    have h2 : ((64 * q + 4) / (q * (q - 4))) / (q - 3) < 70 / q ^ 2 := by
      rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hbase_gt : 1 - 70 / q ^ 2 < (q' - 2 - (q' - 3)⁻¹) / (q - 2 - q⁻¹) := by
    have heq : 1 - (q' - 2 - (q' - 3)⁻¹) / (q - 2 - q⁻¹) =
        ((q - q') + ((q' - 3)⁻¹ - q⁻¹)) / (q - 2 - q⁻¹) := by
      rw [one_sub_div hden_pos.ne']; ring
    linarith
  have hbase_pos : 0 < 1 - 70 / q ^ 2 := by
    have : 70 / q ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hbern : 1 + (m : ℝ) * (-(70 / q ^ 2)) ≤ (1 + -(70 / q ^ 2)) ^ m :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(70 / q ^ 2)) m
  have hpow_le : (1 - 70 / q ^ 2) ^ m ≤ ((q' - 2 - (q' - 3)⁻¹) / (q - 2 - q⁻¹)) ^ m :=
    pow_le_pow_left₀ hbase_pos.le hbase_gt.le m
  have hlin : (99 : ℝ) / 100 < 1 - 70 * ((m : ℝ) / q ^ 2) := by linarith
  have heq_m : 1 + (m : ℝ) * (-(70 / q ^ 2)) = 1 - 70 * ((m : ℝ) / q ^ 2) := by ring
  have heq_b : 1 + -(70 / q ^ 2) = 1 - 70 / q ^ 2 := by ring
  rw [heq_m, heq_b] at hbern
  linarith

private lemma quot_factor_case1 {a₁ a₂ b₁ b₂ c₁ d₁ d₂ : ℝ} {m : ℕ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    (a₁ * a₂ ^ m * c₁ / d₁) / (b₁ * b₂ ^ m / d₂) =
      (a₁ / b₁ * c₁ * (d₂ / d₁)) * (a₂ / b₂) ^ m := by
  rw [div_pow]
  field_simp [hb₁, hb₂, hd₁, hd₂]

private lemma quot_factor_case2 {a₁ a₂ b₁ b₂ c₁ d₂ : ℝ} {m : ℕ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hd₂ : d₂ ≠ 0) :
    (a₁ * a₂ ^ m * c₁) / (b₁ * b₂ ^ m / d₂) =
      (a₁ / b₁ * c₁ * d₂) * (a₂ / b₂) ^ m := by
  rw [div_pow]
  field_simp [hb₁, hb₂, hd₂]

/-- Case 2 (`d(v_{k-1}) ≤ 9`) of the contradiction in Lemma 3.5. -/
private lemma degree_vk2_case2 {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 10 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hq_big : 1000 < G.signlessLapSpectralRadius)
    (hkm4_le : ((k - 4 : ℕ) : ℝ) / G.signlessLapSpectralRadius ^ 2 < 1 / 10000)
    (hdeg3 : G.degree (v ⟨k - 3, by omega⟩) = 3)
    {u : Fin n} (huC : u ∈ offPathSet v) (hu_adj : G.Adj (v ⟨k - 3, by omega⟩) u)
    (hx_km3_gt : 2 * normalizedQVec G hG (v ⟨k - 2, by omega⟩) <
      (G.signlessLapSpectralRadius - 3) * normalizedQVec G hG (v ⟨k - 3, by omega⟩))
    (hgamma_G_lt : principalRatio G hG <
      (G.signlessLapSpectralRadius - 1) *
        (G.signlessLapSpectralRadius - 2 - G.signlessLapSpectralRadius⁻¹) ^ (k - 4) /
        normalizedQVec G hG (v ⟨k - 3, by omega⟩))
    (hd_le9 : G.degree (v ⟨k - 2, by omega⟩) ≤ 9) :
    False := by
  classical
  let x := normalizedQVec G hG
  let q := G.signlessLapSpectralRadius
  have hq4 : 4 < q := by linarith
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hp := lem_auxiliary_results_pendant hn hG hmax (by omega) hv hmin hmax_v
  have hnorm := (lem_x_norm_of_bounds hn hG hmax (by omega) hv hmin hmax_v (by linarith)).1
  have hu_ne_v : ∀ i : Fin k, v i ≠ u := (mem_offPathSet v u).mp huC
  let S := G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v
  let d := G.degree (v ⟨k - 2, by omega⟩)
  have ⟨hnb_vk1, hkm3_not_ins, hkm1_notS⟩ := neighborFinset_vk1_eq (by omega) hv
  have hd_eq : d = S.card + 2 := by
    change G.degree (v ⟨k - 2, by omega⟩) = S.card + 2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_vk1,
      Finset.card_insert_of_notMem hkm3_not_ins, Finset.card_insert_of_notMem hkm1_notS]
  have hS_ne_v : ∀ w ∈ S, ∀ i : Fin k, v i ≠ w := fun w hw ↦
    (mem_offPathSet v w).mp (Finset.mem_inter.mp hw).2
  let E₂ : Finset (Sym2 (Fin n)) :=
    insert s(v ⟨k - 3, by omega⟩, u) (S.image fun w ↦ s(v ⟨k - 2, by omega⟩, w))
  let G₂ := G.deleteEdges (E₂ : Set (Sym2 (Fin n)))
  have hE₂_iff : ∀ a b : Fin n, s(a, b) ∈ E₂ ↔
      ((a = v ⟨k - 3, by omega⟩ ∧ b = u) ∨ (a = u ∧ b = v ⟨k - 3, by omega⟩)) ∨
      ∃ w ∈ S, (a = v ⟨k - 2, by omega⟩ ∧ b = w) ∨ (a = w ∧ b = v ⟨k - 2, by omega⟩) := by
    intro a b
    simp only [E₂, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (h | ⟨w, hwS, h⟩)
      · exact Or.inl (Sym2.eq_iff.mp h)
      · exact Or.inr ⟨w, hwS, Sym2.eq_iff.mp h.symm⟩
    · rintro (h | ⟨w, hwS, h⟩)
      · exact Or.inl (Sym2.eq_iff.mpr h)
      · exact Or.inr ⟨w, hwS, (Sym2.eq_iff.mpr h).symm⟩
  have hE₂_card : E₂.card ≤ 8 := by
    calc E₂.card
        ≤ (S.image fun w ↦ s(v ⟨k - 2, by omega⟩, w)).card + 1 := Finset.card_insert_le _ _
      _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ 8 := by omega
  have hE₂_no_vv : ∀ i j : Fin k, s(v i, v j) ∉ E₂ := by
    intro i j hmem
    rcases (hE₂_iff _ _).mp hmem with (⟨_, h⟩ | ⟨h, _⟩) | ⟨w, hwS, ⟨_, h⟩ | ⟨h, _⟩⟩
    · exact hu_ne_v j h
    · exact hu_ne_v i h
    · exact hS_ne_v w hwS j h
    · exact hS_ne_v w hwS i h
  have hG₂_conn : G₂.Connected := by
    refine connected_deleteEdges_of_extremal hn hG hmax (by omega) hv hmin hmax_v
      (fun i hi ↦ hE₂_no_vv ⟨i, by omega⟩ ⟨i + 1, hi⟩) ?_
    intro w _ hmem
    rcases (hE₂_iff _ _).mp hmem with (⟨_, h⟩ | ⟨_, h⟩) | ⟨w', hw'S, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact hu_ne_v ⟨k - 1, by omega⟩ h
    · have := congrArg Fin.val (hinj h); dsimp at this; omega
    · exact hS_ne_v w' hw'S ⟨k - 1, by omega⟩ h
    · have := congrArg Fin.val (hinj h); dsimp at this; omega
  let q₂ := G₂.signlessLapSpectralRadius
  have hq₂_ge : q - 64 / (q - 4) ≤ q₂ := by
    have h := rayleigh_deleteEdges_ge hG (E := E₂) hnorm hq4
    have hcard_real : 8 * (E₂.card : ℝ) ≤ 64 := by
      have : (E₂.card : ℝ) ≤ 8 := by exact_mod_cast hE₂_card
      linarith
    have hfrac : 8 * (E₂.card : ℝ) / (q - 4) ≤ 64 / (q - 4) :=
      div_le_div_of_nonneg_right hcard_real (by linarith)
    linarith
  have hq₂_gt : q - 1 < q₂ := by
    have : 64 / (q - 4) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hq₂4 : 4 < q₂ := by linarith
  have hdeg₂_eq : ∀ (i : Fin k), i.val ≠ k - 3 → i.val ≠ k - 2 →
      G₂.degree (v i) = G.degree (v i) := by
    intro i hi3 hi2
    have hnb : G₂.neighborFinset (v i) = G.neighborFinset (v i) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, G₂, SimpleGraph.deleteEdges_adj, SetLike.mem_coe,
        hE₂_iff, and_iff_left_iff_imp]
      intro _ hmem
      rcases hmem with (⟨h, _⟩ | ⟨h, _⟩) | ⟨w', hw'S, ⟨h, _⟩ | ⟨h, _⟩⟩
      · exact hi3 (by simpa using congrArg Fin.val (hinj h))
      · exact hu_ne_v i h
      · exact hi2 (by simpa using congrArg Fin.val (hinj h))
      · exact hS_ne_v w' hw'S i h
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, SimpleGraph.card_neighborFinset_eq_degree]
  have hp₂ : IsPendantPath G₂ v := by
    have hp' := (isPendantPath_def G _).mp hp
    rw [isPendantPath_def]
    refine ⟨hinj, fun i hi ↦ SimpleGraph.deleteEdges_adj.mpr
      ⟨hadj i hi, hE₂_no_vv ⟨i, by omega⟩ ⟨i + 1, hi⟩⟩, fun _ ↦ ?_, fun i hi0 hi ↦ ?_⟩
    · rw [hdeg₂_eq ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      exact hp'.2.2.1 (by omega)
    · by_cases hi_km2 : i = k - 2
      · subst hi_km2
        have hnb2 : G₂.neighborFinset (v ⟨k - 2, by omega⟩) =
            {v ⟨k - 3, by omega⟩, v ⟨k - 1, by omega⟩} := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, G₂,
            SimpleGraph.deleteEdges_adj, SetLike.mem_coe]
          constructor
          · rintro ⟨hadj_w, hnot⟩
            have hw_mem : w ∈ insert (v ⟨k - 3, by omega⟩) (insert (v ⟨k - 1, by omega⟩) S) := by
              rw [← hnb_vk1]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_w
            rcases Finset.mem_insert.mp hw_mem with rfl | hw_rest
            · exact Or.inl rfl
            · rcases Finset.mem_insert.mp hw_rest with rfl | hwS
              · exact Or.inr rfl
              · exact absurd ((hE₂_iff _ _).mpr (Or.inr ⟨w, hwS, Or.inl ⟨rfl, rfl⟩⟩)) hnot
          · rintro (rfl | rfl)
            · have hadj1 : G.Adj (v ⟨k - 2, by omega⟩) (v ⟨k - 3, by omega⟩) := by
                simpa only [show k - 3 + 1 = k - 2 by omega] using (hadj (k - 3) (by omega)).symm
              exact ⟨hadj1, hE₂_no_vv ⟨k - 2, by omega⟩ ⟨k - 3, by omega⟩⟩
            · have hadj2 : G.Adj (v ⟨k - 2, by omega⟩) (v ⟨k - 1, by omega⟩) := by
                simpa only [show k - 2 + 1 = k - 1 by omega] using hadj (k - 2) (by omega)
              exact ⟨hadj2, hE₂_no_vv ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩⟩
        have hne : v ⟨k - 3, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj h); dsimp at this; omega
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb2, Finset.card_pair hne]
      · by_cases hi_km3 : i = k - 3
        · subst hi_km3
          have hnb3 : G₂.neighborFinset (v ⟨k - 3, by omega⟩) =
              (G.neighborFinset (v ⟨k - 3, by omega⟩)).erase u := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, G₂,
              SimpleGraph.deleteEdges_adj, SetLike.mem_coe]
            constructor
            · rintro ⟨hadj_w, hnot⟩
              exact ⟨fun hwu ↦ hnot ((hE₂_iff _ _).mpr (Or.inl (Or.inl ⟨rfl, hwu⟩))), hadj_w⟩
            · rintro ⟨hne, hadj_w⟩
              refine ⟨hadj_w, fun hmem ↦ ?_⟩
              rcases (hE₂_iff _ _).mp hmem with (⟨_, rfl⟩ | ⟨h, _⟩) | ⟨w', hw'S, ⟨h, _⟩ | ⟨h, _⟩⟩
              · exact hne rfl
              · exact hu_ne_v ⟨k - 3, by omega⟩ h
              · have := congrArg Fin.val (hinj h); dsimp at this; omega
              · exact hS_ne_v w' hw'S ⟨k - 3, by omega⟩ h
          have hu_mem : u ∈ G.neighborFinset (v ⟨k - 3, by omega⟩) :=
            (SimpleGraph.mem_neighborFinset G _ _).mpr hu_adj
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb3, Finset.card_erase_of_mem hu_mem,
            SimpleGraph.card_neighborFinset_eq_degree, hdeg3]
        · rw [hdeg₂_eq ⟨i, by omega⟩ hi_km3 hi_km2]
          exact hp'.2.2.2 i hi0 (by omega)
  have hx_km3_lb : 2 / ((q - 2) * (q - 3)) < x (v ⟨k - 3, by omega⟩) := by
    have hx_km2_lb : 1 / (q - 2) < x (v ⟨k - 2, by omega⟩) := by
      have heig := normalizedQVec_eig_eq hG (v ⟨k - 2, by omega⟩)
      rw [hnb_vk1, Finset.sum_insert hkm3_not_ins, Finset.sum_insert hkm1_notS] at heig
      have hS_nn : 0 ≤ ∑ w ∈ S, x w :=
        Finset.sum_nonneg fun w _ ↦ (normalizedQVec_pos hG w).le
      have hx_km3_pos : 0 < x (v ⟨k - 3, by omega⟩) := normalizedQVec_pos hG _
      have hx_km2_pos : 0 < x (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hG _
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      rw [div_lt_iff₀ (by linarith)]
      change q * x (v ⟨k - 2, by omega⟩) = (d : ℝ) * x (v ⟨k - 2, by omega⟩) +
        (x (v ⟨k - 3, by omega⟩) + (x (v ⟨k - 1, by omega⟩) + ∑ w ∈ S, x w)) at heig
      have hx_vk : x (v ⟨k - 1, by omega⟩) = 1 := hmax_v
      rw [hx_vk] at heig
      nlinarith
    have hq2_pos : 0 < q - 2 := by linarith
    rw [div_lt_iff₀ (mul_pos hq2_pos (by linarith))]
    have hmul := (div_lt_iff₀ hq2_pos).mp hx_km2_lb
    nlinarith
  have hgamma_G₂_gt :
      (q₂ - 1) * (q₂ - 2 - (q₂ - 3)⁻¹) ^ (k - 4) * (q₂ - 3) ^ 2 < principalRatio G₂ hG₂_conn := by
    have hge := pendantPath_principalRatio_ge_USeq hG₂_conn hq₂4 (j := k) (by omega) hp₂
    have hbd := (lem_bound_Ui_strict hq₂4 (j := k) (by omega)).1
    have hj2 : k - 2 = (k - 4) + 2 := by omega
    rw [hj2, pow_add] at hbd
    have hbase2 : q₂ - 3 < q₂ - 2 - (q₂ - 3)⁻¹ := by
      have : (q₂ - 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hsq : (q₂ - 3) ^ 2 < (q₂ - 2 - (q₂ - 3)⁻¹) ^ 2 := sq_lt_sq' (by linarith) hbase2
    have hmul : (q₂ - 1) * (q₂ - 2 - (q₂ - 3)⁻¹) ^ (k - 4) * (q₂ - 3) ^ 2 <
        (q₂ - 1) * ((q₂ - 2 - (q₂ - 3)⁻¹) ^ (k - 4) * (q₂ - 2 - (q₂ - 3)⁻¹) ^ 2) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_left hsq (mul_pos (by linarith) (pow_pos (by linarith) _))
    exact lt_of_lt_of_le (lt_trans hmul hbd) hge
  have hpow_gt := ratio_pow_gt_of_q_sub hq_big (C := 64) (by norm_num) hq₂_ge hkm4_le
  have hpref : (3 : ℝ) / 2 < (q₂ - 1) / (q - 1) * (q₂ - 3) ^ 2 * x (v ⟨k - 3, by omega⟩) := by
    have h1 : (q₂ - 1) / (q - 1) * (q₂ - 3) ^ 2 * (2 / ((q - 2) * (q - 3))) <
        (q₂ - 1) / (q - 1) * (q₂ - 3) ^ 2 * x (v ⟨k - 3, by omega⟩) :=
      mul_lt_mul_of_pos_left hx_km3_lb
        (mul_pos (div_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith)))
    have h2 : (3 : ℝ) / 2 < (q₂ - 1) / (q - 1) * (q₂ - 3) ^ 2 * (2 / ((q - 2) * (q - 3))) := by
      have hden : 0 < (q - 1) * ((q - 2) * (q - 3)) :=
        mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
      have heq : (q₂ - 1) / (q - 1) * (q₂ - 3) ^ 2 * (2 / ((q - 2) * (q - 3))) =
          2 * (q₂ - 1) * (q₂ - 3) ^ 2 / ((q - 1) * ((q - 2) * (q - 3))) := by
        field_simp [(show q - 1 ≠ 0 by linarith), (show q - 2 ≠ 0 by linarith),
          (show q - 3 ≠ 0 by linarith)]
      rw [heq, lt_div_iff₀ hden]
      have hq₂3_sq : (q - 4) ^ 2 < (q₂ - 3) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      have hprod1 : 2 * (q - 2) * (q - 4) ^ 2 < 2 * (q₂ - 1) * (q₂ - 3) ^ 2 :=
        mul_lt_mul'' (by linarith) hq₂3_sq (by linarith) (by positivity)
      have hinner : (3 : ℝ) / 2 * ((q - 1) * (q - 3)) < 2 * (q - 4) ^ 2 := by nlinarith
      have hpoly : (3 : ℝ) / 2 * ((q - 1) * ((q - 2) * (q - 3))) < 2 * (q - 2) * (q - 4) ^ 2 := by
        have : 0 < q - 2 := by linarith
        nlinarith
      linarith
    linarith
  have hbase_pos : 0 < q - 2 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hden_G_pos : 0 < (q - 1) * (q - 2 - q⁻¹) ^ (k - 4) / x (v ⟨k - 3, by omega⟩) :=
    div_pos (mul_pos (by linarith) (pow_pos hbase_pos _)) (normalizedQVec_pos hG _)
  have hquot :
      ((q₂ - 1) * (q₂ - 2 - (q₂ - 3)⁻¹) ^ (k - 4) * (q₂ - 3) ^ 2) /
        ((q - 1) * (q - 2 - q⁻¹) ^ (k - 4) / x (v ⟨k - 3, by omega⟩)) =
      ((q₂ - 1) / (q - 1) * (q₂ - 3) ^ 2 * x (v ⟨k - 3, by omega⟩)) *
        ((q₂ - 2 - (q₂ - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 4) :=
    quot_factor_case2 (by linarith) hbase_pos.ne'
      (normalizedQVec_pos hG (v ⟨k - 3, by omega⟩)).ne'
  have hprod_gt1 : (1 : ℝ) <
      ((q₂ - 1) * (q₂ - 2 - (q₂ - 3)⁻¹) ^ (k - 4) * (q₂ - 3) ^ 2) /
        ((q - 1) * (q - 2 - q⁻¹) ^ (k - 4) / x (v ⟨k - 3, by omega⟩)) := by
    rw [hquot]
    exact lt_trans (by norm_num) (mul_lt_mul'' hpref hpow_gt (by norm_num) (by norm_num))
  have hgt_gamma : principalRatio G hG < principalRatio G₂ hG₂_conn :=
    lt_trans (lt_trans hgamma_G_lt ((one_lt_div hden_G_pos).mp hprod_gt1)) hgamma_G₂_gt
  exact not_lt_of_ge ((isMaxPrincipalRatio_def G hG).mp hmax G₂ hG₂_conn) hgt_gamma

/-- Core contradiction for Lemma 3.5 under the WLOG assumption `x(v_{k-1}) ≤ x(u)`. -/
private lemma degree_vk2_ne_three_of_le {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 10 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hq_big : 1000 < G.signlessLapSpectralRadius)
    (hkq_small : (k : ℝ) / G.signlessLapSpectralRadius ^ 2 < 1 / 10000)
    (hdeg3 : G.degree (v ⟨k - 3, by omega⟩) = 3)
    {u : Fin n} (huC : u ∈ offPathSet v) (hu_adj : G.Adj (v ⟨k - 3, by omega⟩) u)
    (hxu : normalizedQVec G hG (v ⟨k - 2, by omega⟩) ≤ normalizedQVec G hG u) :
    False := by
  classical
  let x := normalizedQVec G hG
  let q := G.signlessLapSpectralRadius
  have hq4 : 4 < q := by linarith
  have hq5 : 5 < q := by linarith
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hnb_vk := lem_auxiliary_results_neighborFinset hn hG hmax (by omega) hv hmin hmax_v
  have ⟨hq_gt, _⟩ := lem_auxiliary_results_q hn hG hmax (by omega) hv hmin hmax_v
  have hp := lem_auxiliary_results_pendant hn hG hmax (by omega) hv hmin hmax_v
  have hnorm := (lem_x_norm_of_bounds hn hG hmax (by omega) hv hmin hmax_v hq5).1
  have hu_ne_v : ∀ i : Fin k, v i ≠ u := (mem_offPathSet v u).mp huC
  have h12 : v ⟨k - 4, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  have h1u : v ⟨k - 4, by omega⟩ ≠ u := hu_ne_v ⟨k - 4, by omega⟩
  have h2u : v ⟨k - 2, by omega⟩ ≠ u := hu_ne_v ⟨k - 2, by omega⟩
  have hnb_vk2 : G.neighborFinset (v ⟨k - 3, by omega⟩) =
      {v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩, u} := by
    have hsub : ({v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩, u} : Finset (Fin n)) ⊆
        G.neighborFinset (v ⟨k - 3, by omega⟩) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · simpa only [show k - 4 + 1 = k - 3 by omega] using (hadj (k - 4) (by omega)).symm
      · simpa only [show k - 3 + 1 = k - 2 by omega] using hadj (k - 3) (by omega)
      · exact hu_adj
    have hcard : ({v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩, u} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h1u]),
        Finset.card_insert_of_notMem (by simp [h2u]), Finset.card_singleton]
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg3, hcard]
  have hx_km3_gt : 2 * x (v ⟨k - 2, by omega⟩) < (q - 3) * x (v ⟨k - 3, by omega⟩) := by
    have heig := normalizedQVec_eig_eq hG (v ⟨k - 3, by omega⟩)
    rw [hdeg3, hnb_vk2, Finset.sum_insert (by simp [h12, h1u]),
      Finset.sum_insert (by simp [h2u]), Finset.sum_singleton] at heig
    have hx_km4_pos : 0 < x (v ⟨k - 4, by omega⟩) := normalizedQVec_pos hG _
    change q * x (v ⟨k - 3, by omega⟩) = ((3 : ℕ) : ℝ) * x (v ⟨k - 3, by omega⟩) +
        (x (v ⟨k - 4, by omega⟩) + (x (v ⟨k - 2, by omega⟩) + x u)) at heig
    push_cast at heig; linarith
  have hgamma_G_lt : principalRatio G hG <
      (q - 1) * (q - 2 - q⁻¹) ^ (k - 4) / x (v ⟨k - 3, by omega⟩) := by
    have heq := lem_gamma_eq_of_pendantPath hG hq4 (by omega) hv hmin (j := k - 2)
      (by omega) (by omega) hp
    have hbd := (lem_bound_Ui_strict hq4 (j := k - 2) (by omega)).2
    have hj1 : k - 2 - 1 = k - 3 := by omega
    have hj2 : k - 2 - 2 = k - 4 := by omega
    have heq' : principalRatio G hG = USeq q (k - 3) / x (v ⟨k - 3, by omega⟩) := by
      simpa only [hj1] using heq
    rw [hj1, hj2] at hbd; rw [heq']
    exact div_lt_div_of_pos_right hbd (normalizedQVec_pos hG _)
  let S := G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v
  let d := G.degree (v ⟨k - 2, by omega⟩)
  have ⟨hnb_vk1, hkm3_not_ins, hkm1_notS⟩ := neighborFinset_vk1_eq (by omega) hv
  have hd_eq : d = S.card + 2 := by
    change G.degree (v ⟨k - 2, by omega⟩) = S.card + 2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_vk1,
      Finset.card_insert_of_notMem hkm3_not_ins, Finset.card_insert_of_notMem hkm1_notS]
  have hS_sub_vk : S ⊆ G.neighborFinset (v ⟨k - 1, by omega⟩) := fun w hw ↦ by
    rw [hnb_vk]; exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2
  have hkm4_le : ((k - 4 : ℕ) : ℝ) / q ^ 2 < 1 / 10000 := by
    have h1 : ((k - 4 : ℕ) : ℝ) / q ^ 2 ≤ (k : ℝ) / q ^ 2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k 4) (by positivity)
    linarith
  have hd_upper : (d : ℝ) < q / 2 + 2 := by
    have hS_le : S.card ≤ n - k :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_offPathSet hinj)
    have : (d : ℝ) ≤ ((n - k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ n - k + 2)
    push_cast at this; linarith
  have hbase_pos : 0 < q - 2 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hden_G_pos : 0 < (q - 1) * (q - 2 - q⁻¹) ^ (k - 4) / x (v ⟨k - 3, by omega⟩) :=
    div_pos (mul_pos (by linarith) (pow_pos hbase_pos _)) (normalizedQVec_pos hG _)
  have hbase_ne : q - 2 - q⁻¹ ≠ 0 := hbase_pos.ne'
  by_cases hd10 : 10 ≤ d
  · -- Case 1: d(v_{k-1}) ≥ 10
    let E₁ : Finset (Sym2 (Fin n)) := {s(v ⟨k - 3, by omega⟩, u)}
    let G₁ := G.deleteEdges (E₁ : Set (Sym2 (Fin n)))
    have hG₁_conn : G₁.Connected := by
      refine connected_deleteEdges_of_extremal hn hG hmax (by omega) hv hmin hmax_v ?_ ?_
      · intro i hi hmem
        simp only [E₁, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨h, _⟩
        · exact hu_ne_v ⟨i + 1, hi⟩ h
        · exact hu_ne_v ⟨i, by omega⟩ h
      · intro w _ hmem
        simp only [E₁, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
        · exact hu_ne_v ⟨k - 1, by omega⟩ h
        · have := congrArg Fin.val (hinj h); dsimp at this; omega
    let q₁ := G₁.signlessLapSpectralRadius
    have hq₁_ge : q - 8 / (q - 4) ≤ q₁ := by
      have h := rayleigh_deleteEdges_ge hG (E := E₁) hnorm hq4
      simpa [E₁, G₁, q₁, q] using h
    have hq₁_gt : q - 1 < q₁ := by
      have : 8 / (q - 4) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hq₁4 : 4 < q₁ := by linarith
    have hdeg₁_eq : ∀ (i : Fin k), i.val ≠ k - 3 → G₁.degree (v i) = G.degree (v i) := by
      intro i hi
      have hnb : G₁.neighborFinset (v i) = G.neighborFinset (v i) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, G₁, SimpleGraph.deleteEdges_adj, E₁,
          SetLike.mem_coe, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk, and_iff_left_iff_imp, not_or, not_and]
        intro _
        exact ⟨fun h _ ↦ hi (by simpa using congrArg Fin.val (hinj h)), fun h _ ↦ hu_ne_v i h⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        SimpleGraph.card_neighborFinset_eq_degree]
    have hp₁ : IsPendantPath G₁ (fun i : Fin (k - 1) ↦ v ⟨i.val, by omega⟩) := by
      have hp' := (isPendantPath_def G _).mp hp
      rw [isPendantPath_def]
      refine ⟨fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val (hinj h)),
        fun i hi ↦ ?_, fun _ ↦ ?_, fun i hi0 hi ↦ ?_⟩
      · rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hadj i (by omega), ?_⟩
        simp only [E₁, SetLike.mem_coe, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq, Prod.swap_prod_mk, not_or, not_and]
        exact ⟨fun _ h ↦ hu_ne_v ⟨i + 1, by omega⟩ h, fun h _ ↦ hu_ne_v ⟨i, by omega⟩ h⟩
      · rw [hdeg₁_eq ⟨0, by omega⟩ (by dsimp; omega)]
        exact hp'.2.2.1 (by omega)
      · by_cases hi_last : i = k - 3
        · subst hi_last
          have hnb_e : G₁.neighborFinset (v ⟨k - 3, by omega⟩) =
              (G.neighborFinset (v ⟨k - 3, by omega⟩)).erase u := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, G₁,
              SimpleGraph.deleteEdges_adj, E₁, SetLike.mem_coe, Finset.mem_singleton, Sym2.eq,
              Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
            constructor
            · rintro ⟨hadj_w, hnot⟩
              refine ⟨fun hwu ↦ hnot (by simp [hwu]), hadj_w⟩
            · rintro ⟨hne, hadj_w⟩
              refine ⟨hadj_w, ?_⟩
              rintro (⟨_, rfl⟩ | ⟨h, _⟩)
              · exact hne rfl
              · exact hu_ne_v ⟨k - 3, by omega⟩ h
          have hu_mem : u ∈ G.neighborFinset (v ⟨k - 3, by omega⟩) :=
            (SimpleGraph.mem_neighborFinset G _ _).mpr hu_adj
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_e, Finset.card_erase_of_mem hu_mem,
            SimpleGraph.card_neighborFinset_eq_degree, hdeg3]
        · rw [hdeg₁_eq ⟨i, by omega⟩ hi_last]
          exact hp'.2.2.2 i hi0 (by omega)
    let x₁ := normalizedQVec G₁ hG₁_conn
    have hx_km2_lb : ((d : ℝ) - 3) / (q - (d : ℝ)) < x (v ⟨k - 2, by omega⟩) := by
      have heig := normalizedQVec_eig_eq hG (v ⟨k - 2, by omega⟩)
      rw [hnb_vk1, Finset.sum_insert hkm3_not_ins, Finset.sum_insert hkm1_notS] at heig
      have hS_lb := (lem_U_bound hn hG hmax (by omega) hv hmin hmax_v hS_sub_vk).1
      have hx_km3_pos : 0 < x (v ⟨k - 3, by omega⟩) := normalizedQVec_pos hG _
      have hS_cast : (S.card : ℝ) = (d : ℝ) - 2 := by
        have : (d : ℝ) = (S.card : ℝ) + 2 := by exact_mod_cast hd_eq
        linarith
      rw [div_lt_iff₀ (by linarith)]
      change q * x (v ⟨k - 2, by omega⟩) = (d : ℝ) * x (v ⟨k - 2, by omega⟩) +
        (x (v ⟨k - 3, by omega⟩) + (x (v ⟨k - 1, by omega⟩) + ∑ w ∈ S, x w)) at heig
      have hx_vk : x (v ⟨k - 1, by omega⟩) = 1 := hmax_v
      rw [hx_vk] at heig
      linarith
    have hx₁_km2_ub : x₁ (v ⟨k - 2, by omega⟩) ≤ (d : ℝ) / (q₁ - (d : ℝ)) := by
      have hdeg₁ : G₁.degree (v ⟨k - 2, by omega⟩) = d :=
        hdeg₁_eq ⟨k - 2, by omega⟩ (by dsimp; omega)
      have heig₁ := normalizedQVec_eig_eq hG₁_conn (v ⟨k - 2, by omega⟩)
      have hsum₁ : ∑ w ∈ G₁.neighborFinset (v ⟨k - 2, by omega⟩), x₁ w ≤ (d : ℝ) := by
        calc ∑ w ∈ G₁.neighborFinset (v ⟨k - 2, by omega⟩), x₁ w
            ≤ ∑ _w ∈ G₁.neighborFinset (v ⟨k - 2, by omega⟩), (1 : ℝ) :=
              Finset.sum_le_sum fun w _ ↦ normalizedQVec_le_one hG₁_conn w
          _ = (d : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one,
                SimpleGraph.card_neighborFinset_eq_degree, hdeg₁]
      rw [le_div_iff₀ (by linarith)]
      change q₁ * x₁ (v ⟨k - 2, by omega⟩) =
        (G₁.degree (v ⟨k - 2, by omega⟩) : ℝ) * x₁ (v ⟨k - 2, by omega⟩) +
          ∑ w ∈ G₁.neighborFinset (v ⟨k - 2, by omega⟩), x₁ w at heig₁
      rw [hdeg₁] at heig₁
      linarith
    have hratio_km2 : (3 : ℝ) / 5 < x (v ⟨k - 2, by omega⟩) / x₁ (v ⟨k - 2, by omega⟩) := by
      have hd_ge10 : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd10
      have hx₁_pos : 0 < x₁ (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hG₁_conn _
      have hprod : (3 : ℝ) / 5 * ((d : ℝ) / (q₁ - (d : ℝ))) < ((d : ℝ) - 3) / (q - (d : ℝ)) := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by linarith)]
        have h1 : (q₁ - (d : ℝ)) * ((d : ℝ) - 3) > (q - 1 - (d : ℝ)) * ((d : ℝ) - 3) :=
          mul_lt_mul_of_pos_right (by linarith) (by linarith)
        have h2 : (3 : ℝ) / 5 * (d : ℝ) * (q - (d : ℝ)) < (q - 1 - (d : ℝ)) * ((d : ℝ) - 3) := by
          nlinarith
        linarith
      rw [lt_div_iff₀ hx₁_pos]
      have hmul : (3 : ℝ) / 5 * x₁ (v ⟨k - 2, by omega⟩) ≤
          (3 : ℝ) / 5 * ((d : ℝ) / (q₁ - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hx₁_km2_ub (by norm_num)
      linarith
    have hratio_x : 6 / (5 * (q - 3)) < x (v ⟨k - 3, by omega⟩) / x₁ (v ⟨k - 2, by omega⟩) := by
      have hq3_pos : 0 < q - 3 := by linarith
      have hx_km2_pos : 0 < x (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hG _
      have hx₁_pos : 0 < x₁ (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hG₁_conn _
      have h1 : 2 / (q - 3) < x (v ⟨k - 3, by omega⟩) / x (v ⟨k - 2, by omega⟩) := by
        rw [div_lt_div_iff₀ hq3_pos hx_km2_pos]; linarith
      have h2 := mul_lt_mul'' h1 hratio_km2 (by positivity) (by positivity)
      have heq1 : 2 / (q - 3) * (3 / 5) = 6 / (5 * (q - 3)) := by
        field_simp [hq3_pos.ne']; norm_num
      have heq2 : x (v ⟨k - 3, by omega⟩) / x (v ⟨k - 2, by omega⟩) *
          (x (v ⟨k - 2, by omega⟩) / x₁ (v ⟨k - 2, by omega⟩)) =
          x (v ⟨k - 3, by omega⟩) / x₁ (v ⟨k - 2, by omega⟩) := by
        field_simp [hx_km2_pos.ne', hx₁_pos.ne']
      linarith
    have hgamma_G₁_gt :
        (q₁ - 1) * (q₁ - 2 - (q₁ - 3)⁻¹) ^ (k - 4) * (q₁ - 3) / x₁ (v ⟨k - 2, by omega⟩) <
          principalRatio G₁ hG₁_conn := by
      have hge := pendantPath_principalRatio_ge hG₁_conn hq₁4 (j := k - 1) (by omega) hp₁
      have hbd := (lem_bound_Ui_strict hq₁4 (j := k - 1) (by omega)).1
      have hj1 : k - 1 - 1 = k - 2 := by omega
      have hj2 : k - 1 - 2 = k - 3 := by omega
      have hj3 : k - 3 = (k - 4) + 1 := by omega
      have hge' : USeq q₁ (k - 2) / x₁ (v ⟨k - 2, by omega⟩) ≤ principalRatio G₁ hG₁_conn := by
        simpa only [hj1] using hge
      rw [hj1, hj2, hj3, pow_succ] at hbd
      have hbase1 : q₁ - 3 < q₁ - 2 - (q₁ - 3)⁻¹ := by
        have : (q₁ - 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have hmul : (q₁ - 1) * (q₁ - 2 - (q₁ - 3)⁻¹) ^ (k - 4) * (q₁ - 3) <
          (q₁ - 1) * ((q₁ - 2 - (q₁ - 3)⁻¹) ^ (k - 4) * (q₁ - 2 - (q₁ - 3)⁻¹)) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_left hbase1 (mul_pos (by linarith) (pow_pos (by linarith) _))
      have hdiv : (q₁ - 1) * (q₁ - 2 - (q₁ - 3)⁻¹) ^ (k - 4) * (q₁ - 3) /
            x₁ (v ⟨k - 2, by omega⟩) <
          USeq q₁ (k - 2) / x₁ (v ⟨k - 2, by omega⟩) :=
        div_lt_div_of_pos_right (lt_trans hmul hbd) (normalizedQVec_pos hG₁_conn _)
      exact lt_of_lt_of_le hdiv hge'
    have hpow_gt := ratio_pow_gt_of_q_sub hq_big (C := 8) (by norm_num) hq₁_ge hkm4_le
    have hpref : (11 : ℝ) / 10 <
        (q₁ - 1) / (q - 1) * (q₁ - 3) * (x (v ⟨k - 3, by omega⟩) / x₁ (v ⟨k - 2, by omega⟩)) := by
      have h1 : (q₁ - 1) / (q - 1) * (q₁ - 3) * (6 / (5 * (q - 3))) <
          (q₁ - 1) / (q - 1) * (q₁ - 3) * (x (v ⟨k - 3, by omega⟩) / x₁ (v ⟨k - 2, by omega⟩)) :=
        mul_lt_mul_of_pos_left hratio_x
          (mul_pos (div_pos (by linarith) (by linarith)) (by linarith))
      have h2 : (11 : ℝ) / 10 < (q₁ - 1) / (q - 1) * (q₁ - 3) * (6 / (5 * (q - 3))) := by
        have hden : 0 < (q - 1) * (5 * (q - 3)) := mul_pos (by linarith) (by linarith)
        have heq : (q₁ - 1) / (q - 1) * (q₁ - 3) * (6 / (5 * (q - 3))) =
            6 * (q₁ - 1) * (q₁ - 3) / ((q - 1) * (5 * (q - 3))) := by
          field_simp [(show q - 1 ≠ 0 by linarith), (show q - 3 ≠ 0 by linarith)]
        rw [heq, lt_div_iff₀ hden]
        nlinarith
      linarith
    have hquot :
        ((q₁ - 1) * (q₁ - 2 - (q₁ - 3)⁻¹) ^ (k - 4) * (q₁ - 3) / x₁ (v ⟨k - 2, by omega⟩)) /
          ((q - 1) * (q - 2 - q⁻¹) ^ (k - 4) / x (v ⟨k - 3, by omega⟩)) =
        ((q₁ - 1) / (q - 1) * (q₁ - 3) * (x (v ⟨k - 3, by omega⟩) / x₁ (v ⟨k - 2, by omega⟩))) *
          ((q₁ - 2 - (q₁ - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 4) :=
      quot_factor_case1 (by linarith) hbase_ne
        (normalizedQVec_pos hG₁_conn (v ⟨k - 2, by omega⟩)).ne'
        (normalizedQVec_pos hG (v ⟨k - 3, by omega⟩)).ne'
    have hprod_gt1 : (1 : ℝ) <
        ((q₁ - 1) * (q₁ - 2 - (q₁ - 3)⁻¹) ^ (k - 4) * (q₁ - 3) / x₁ (v ⟨k - 2, by omega⟩)) /
          ((q - 1) * (q - 2 - q⁻¹) ^ (k - 4) / x (v ⟨k - 3, by omega⟩)) := by
      rw [hquot]
      exact lt_trans (by norm_num) (mul_lt_mul'' hpref hpow_gt (by norm_num) (by norm_num))
    have hgt_gamma : principalRatio G hG < principalRatio G₁ hG₁_conn :=
      lt_trans (lt_trans hgamma_G_lt ((one_lt_div hden_G_pos).mp hprod_gt1)) hgamma_G₁_gt
    exact not_lt_of_ge ((isMaxPrincipalRatio_def G hG).mp hmax G₁ hG₁_conn) hgt_gamma
  · exact degree_vk2_case2 hn hG hmax hk hv hmin hmax_v hq_big hkm4_le hdeg3 huC hu_adj
      hx_km3_gt hgamma_G_lt (by omega)

end DegreeTwoHelpers

/-! ### 3. Main Theorem of Section 3.2: Lemma 3.5 (`lem:degree-k-2-equal-2`) -/

section LemmaDegreeVk2

private lemma tendsto_log_sq_div_id :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_id' :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h1.comp tendsto_natCast_atTop_atTop

/-- **Lemma 3.5 (`lem:degree-k-2-equal-2`)**: For all sufficiently large `n`, any extremal graph
`G` on `Fin n` and any shortest path `v : Fin k → Fin n` from a minimum-entry vertex to a
maximum-entry vertex of `normalizedQVec G hG` satisfy `4 ≤ k` and `d(v_{k-2}) = 2`. -/
theorem lem_degree_k_2_eq_two :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
        (_hmax : IsMaxPrincipalRatio G hG) (k : ℕ) (hk : 1 ≤ k) (v : Fin k → Fin n)
        (_hv : IsShortestPath G v)
        (_hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
          @minEntry _ _ hG.nonempty (normalizedQVec G hG))
        (_hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1),
        4 ≤ k ∧ G.degree (v ⟨k - 3, by omega⟩) = 2 := by
  obtain ⟨N₀, hN₀⟩ := lem_n_k_value (1 / 2) (by norm_num)
  have hev1 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ 2 / (n : ℝ) < 1 / 10000 :=
    tendsto_log_sq_div_id.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < 1 / 1000 :=
    tendsto_log_div_id'.eventually (gt_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ n : ℕ in atTop, (6 : ℝ) < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop 6)
  have hev4 : ∀ᶠ n : ℕ in atTop, max N₀ 1000 ≤ n := eventually_ge_atTop (max N₀ 1000)
  have hev := hev1.and (hev2.and (hev3.and hev4))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn G _ hG hmax k hk v hv hmin hmax_v ↦ ?_⟩
  obtain ⟨hlog_sq, hlog_div, hlog6, hn_max⟩ := hN n hn
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn_max
  have hn1000 : 1000 ≤ n := le_trans (le_max_right _ _) hn_max
  have hn6 : 6 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hnk_approx := abs_lt.mp (hN₀ n hn₀ G hG hmax k hk v hv hmin hmax_v)
  have hu_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hL_pos
  have hnk_lb : (1 / 2) * ((n : ℝ) / Real.log (n : ℝ)) < ((n - k : ℕ) : ℝ) :=
    (lt_div_iff₀ hu_pos).mp (by linarith [hnk_approx.1])
  have hnk_ub : ((n - k : ℕ) : ℝ) < (3 / 2) * ((n : ℝ) / Real.log (n : ℝ)) :=
    (div_lt_iff₀ hu_pos).mp (by linarith [hnk_approx.2])
  have hu_gt1000 : (1000 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 1000)] at hlog_div
    rw [lt_div_iff₀ hL_pos]; linarith
  have ⟨hinj, hadj, hwalk_min⟩ := (isShortestPath_def G v).mp hv
  have hk_le_n : k ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective v hinj
  have hk10 : 10 ≤ k := by
    have h1 : (3 / 2) * ((n : ℝ) / Real.log (n : ℝ)) < (n : ℝ) / 4 := by
      have h3 : (3 / 2) * ((n : ℝ) / Real.log (n : ℝ)) = (3 / 2 * (n : ℝ)) / Real.log (n : ℝ) :=
        by ring
      rw [h3, div_lt_iff₀ hL_pos]; nlinarith
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
    have hn_real : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
    exact_mod_cast (by linarith : (10 : ℝ) ≤ (k : ℝ))
  refine ⟨by omega, ?_⟩
  have ⟨hq_gt, _⟩ := lem_auxiliary_results_q hn6 hG hmax hk hv hmin hmax_v
  have hq_gt_u : (n : ℝ) / Real.log (n : ℝ) < G.signlessLapSpectralRadius := by linarith
  have hq_big : 1000 < G.signlessLapSpectralRadius := by linarith
  have hkq_small : (k : ℝ) / G.signlessLapSpectralRadius ^ 2 < 1 / 10000 := by
    have hk_le_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
    have hu_sq_lt : ((n : ℝ) / Real.log (n : ℝ)) ^ 2 < G.signlessLapSpectralRadius ^ 2 :=
      sq_lt_sq' (by linarith) hq_gt_u
    have h1 : (k : ℝ) / G.signlessLapSpectralRadius ^ 2 ≤
        (n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) ^ 2 := by
      calc (k : ℝ) / G.signlessLapSpectralRadius ^ 2
          ≤ (n : ℝ) / G.signlessLapSpectralRadius ^ 2 :=
            div_le_div_of_nonneg_right hk_le_real (by positivity)
        _ ≤ (n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) hu_sq_lt.le
    have h2 : (n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne', hL_pos.ne']
    linarith
  -- Show d(v_{k-2}) ≥ 2 since v_{k-3} and v_{k-1} are distinct neighbors
  have hdeg_ge2 : 2 ≤ G.degree (v ⟨k - 3, by omega⟩) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hne : v ⟨k - 4, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (hinj h); dsimp at this; omega
    have hsub : ({v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩} : Finset (Fin n)) ⊆
        G.neighborFinset (v ⟨k - 3, by omega⟩) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · have h := (hadj (k - 4) (by omega)).symm
        simpa only [show k - 4 + 1 = k - 3 by omega] using h
      · have h := hadj (k - 3) (by omega)
        simpa only [show k - 3 + 1 = k - 2 by omega] using h
    calc 2 = ({v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩} : Finset (Fin n)).card :=
          (Finset.card_pair hne).symm
      _ ≤ (G.neighborFinset (v ⟨k - 3, by omega⟩)).card := Finset.card_le_card hsub
  by_contra hne2
  have hdeg_ge3 : 3 ≤ G.degree (v ⟨k - 3, by omega⟩) := by omega
  have hdeg_le3 : G.degree (v ⟨k - 3, by omega⟩) ≤ 3 :=
    claim_degree_k_2_le_three hn6 hG hmax (by omega) hv hmin hmax_v
  have hdeg3 : G.degree (v ⟨k - 3, by omega⟩) = 3 := by omega
  -- Extract the unique neighbor u ∈ C of v_{k-2}
  let T := G.neighborFinset (v ⟨k - 3, by omega⟩) ∩ G.neighborFinset (v ⟨k - 1, by omega⟩)
  have ⟨hnb_eq, hkm4_not_T⟩ := neighborFinset_vk2_eq_insert_inter hn6 hG hmax (by omega) hv hmin
    hmax_v
  have hT_card : T.card = 2 := by
    have : G.degree (v ⟨k - 3, by omega⟩) = T.card + 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq,
        Finset.card_insert_of_notMem hkm4_not_T]
    omega
  have hkm2_mem_T : v ⟨k - 2, by omega⟩ ∈ T := by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact ⟨by simpa only [show k - 3 + 1 = k - 2 by omega] using hadj (k - 3) (by omega),
      by simpa only [show k - 2 + 1 = k - 1 by omega] using (hadj (k - 2) (by omega)).symm⟩
  have herase_card : (T.erase (v ⟨k - 2, by omega⟩)).card = 1 := by
    rw [Finset.card_erase_of_mem hkm2_mem_T, hT_card]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp herase_card
  have hu_mem_erase : u ∈ T.erase (v ⟨k - 2, by omega⟩) := by
    rw [hu_eq]; exact Finset.mem_singleton_self u
  have ⟨hu_ne_km2, hu_mem_T⟩ := Finset.mem_erase.mp hu_mem_erase
  have hu_adj_km3 : G.Adj (v ⟨k - 3, by omega⟩) u :=
    (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hu_mem_T).1
  have hu_adj_vk : G.Adj (v ⟨k - 1, by omega⟩) u :=
    (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hu_mem_T).2
  have huC : u ∈ offPathSet v := by
    have hnb_vk := lem_auxiliary_results_neighborFinset hn6 hG hmax hk hv hmin hmax_v
    have h1 : u ∈ insert (v ⟨k - 2, by omega⟩) (offPathSet v) := by
      rw [← hnb_vk]
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr hu_adj_vk
    rcases Finset.mem_insert.mp h1 with h | h
    · exact absurd h hu_ne_km2
    · exact h
  by_cases hxu : normalizedQVec G hG (v ⟨k - 2, by omega⟩) ≤ normalizedQVec G hG u
  · exact degree_vk2_ne_three_of_le hn6 hG hmax hk10 hv hmin hmax_v hq_big hkq_small hdeg3
      huC hu_adj_km3 hxu
  · push Not at hxu
    let v' : Fin k → Fin n := fun i ↦ if i.val = k - 2 then u else v i
    have hv'0 : v' ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
      ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega
    have hv'last : v' ⟨k - 1, by omega⟩ = v ⟨k - 1, by omega⟩ :=
      ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega
    have hv'km3 : v' ⟨k - 3, by omega⟩ = v ⟨k - 3, by omega⟩ :=
      ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega
    have hv'km2 : v' ⟨k - 2, by omega⟩ = u := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hv'_sp : IsShortestPath G v' := by
      rw [isShortestPath_def]
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        dsimp [v'] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (by omega)
        · exact absurd hij.symm ((mem_offPathSet v u).mp huC j)
        · exact absurd hij ((mem_offPathSet v u).mp huC i)
        · exact hinj hij
      · intro i hi
        dsimp [v']
        split_ifs with h1 h2 h2
        · omega
        · have hi_eq : i + 1 = k - 1 := by omega
          rw [show (⟨i + 1, hi⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext hi_eq]
          exact hu_adj_vk.symm
        · have hi_eq : i = k - 3 := by omega
          rw [show (⟨i, by omega⟩ : Fin k) = ⟨k - 3, by omega⟩ from Fin.ext hi_eq]
          exact hu_adj_km3
        · exact hadj i hi
      · intro hk0 p
        have hlen := hwalk_min hk0 (p.copy hv'0 hv'last)
        rwa [Walk.length_copy] at hlen
    have hu'C : v ⟨k - 2, by omega⟩ ∈ offPathSet v' := by
      rw [mem_offPathSet]
      intro i
      dsimp [v']
      split_ifs with hi
      · exact hu_ne_km2
      · intro h
        have := congrArg Fin.val (hinj h)
        dsimp at this
        exact hi this
    have hu'_adj : G.Adj (v' ⟨k - 3, by omega⟩) (v ⟨k - 2, by omega⟩) := by
      rw [hv'km3]
      have h := hadj (k - 3) (by omega)
      simpa only [show k - 3 + 1 = k - 2 by omega] using h
    exact degree_vk2_ne_three_of_le hn6 hG hmax hk10 hv'_sp
      (by rwa [hv'0]) (by rwa [hv'last]) hq_big hkq_small (by rwa [hv'km3])
      hu'C hu'_adj (by rw [hv'km2]; exact hxu.le)

end LemmaDegreeVk2

end Papers.arxiv_2204_04650
