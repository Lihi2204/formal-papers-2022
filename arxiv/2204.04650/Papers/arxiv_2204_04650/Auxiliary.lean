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

public import Papers.arxiv_2204_04650.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Auxiliary Results for Extremal Graphs (Section 3.1)

This module formalizes Subsection 3.1 (`subsection:auxiliary-results`) of Lele Liu, Shengming Hu,
and Changxiang He, *Maximum principal ratio of the signless Laplacian of graphs*
(`arXiv:2204.04650`):

- **Lemma 3.1 (`lem:auxiliary-results`)**: `lem_auxiliary_results_deg`, `lem_auxiliary_results_q`,
  `lem_auxiliary_results_neighborFinset`, `lem_auxiliary_results_pendant`.
- **Lemma 3.2 (`lem:n-k-value`)**: `lem_n_k_value`, showing `n - k = (1 + o(1)) n / log n`,
  together with quantitative asymptotic corollaries.
- **Lemma 3.3 (`lem:x-norm`)**: `lem_x_norm` (via bounded helper `lem_x_norm_of_bounds`),
  showing `q / 2 - 2 < ‖x‖² < q / 2 + 3`.
- **Lemma 3.4 (`lem:U-bound`)**: `lem_U_bound`, showing `|U| - 2 < ∑_{v ∈ U} x_v ≤ |U|` for
  every `U ⊆ N(v_k)`.

## Main declarations

- `offPathSet`, `exists_kiteGraph_on_fin`, `extremal_k_bounds`,
- `lem_auxiliary_results_deg`, `lem_auxiliary_results_q`, `lem_auxiliary_results_neighborFinset`,
  `lem_auxiliary_results_pendant`,
- `lem_n_k_value`, `lem_x_norm_of_bounds`, `lem_x_norm`, `lem_U_bound`.
-/

public section

open SimpleGraph Matrix Filter
open scoped BigOperators Matrix

namespace Papers.arxiv_2204_04650

/-! ### 1. Off-Path Set and Kite Comparison Helper -/

section Helpers

/-- The set `C = V(G) \ {v_1, ..., v_k}` of vertices not lying on the path `v : Fin k → V`. -/
def offPathSet {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (v : Fin k → V) : Finset V :=
  Finset.univ \ Finset.univ.image v

/-- Membership in `offPathSet v`. -/
@[simp]
theorem mem_offPathSet {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (v : Fin k → V) (u : V) :
    u ∈ offPathSet v ↔ ∀ i : Fin k, v i ≠ u := by
  simp [offPathSet]

/-- Cardinality of `offPathSet v` when `v : Fin k → Fin n` is injective: `n - k`. -/
theorem card_offPathSet {n k : ℕ} {v : Fin k → Fin n} (hinj : Function.Injective v) :
    (offPathSet v).card = n - k := by
  rw [offPathSet, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Transporting `kiteGraph r (n - r + 1)` to `SimpleGraph (Fin n)` yields a connected graph `H`
on `Fin n` with `principalRatio H hH = USeq qH (r - 1)` and `2 * (n - r) < qH`. -/
theorem exists_kiteGraph_on_fin {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n) :
    ∃ (H : SimpleGraph (Fin n)) (hH : H.Connected),
      let qH := (kiteGraph r (n - r + 1)).signlessLapSpectralRadius
      2 * ((n - r : ℕ) : ℝ) < qH ∧ 4 < qH ∧ principalRatio H hH = USeq qH (r - 1) := by
  let s := n - r + 1
  have hs : 3 ≤ s := by omega
  let H₀ := kiteGraph r s
  have hH₀ : H₀.Connected := kiteGraph_connected (by omega) (by omega)
  have hdim : r + s - 1 = n := by omega
  let e : Fin (r + s - 1) ≃ Fin n := finCongr hdim
  let H : SimpleGraph (Fin n) := SimpleGraph.map e.toEmbedding H₀
  let hiso : H₀ ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨a', b', hab, ha, hb⟩
          rw [← e.injective ha, ← e.injective hb]
          exact hab
        · intro hab
          exact ⟨a, b, hab, rfl, rfl⟩ }
  have hH : H.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ⟨fun u v ↦ by
      obtain ⟨w⟩ := hH₀ (e.symm u) (e.symm v)
      have h1 : H.Reachable (hiso (e.symm u)) (hiso (e.symm v)) := w.map hiso.toHom |>.reachable
      have heu : hiso (e.symm u) = u := e.apply_symm_apply u
      have hev : hiso (e.symm v) = v := e.apply_symm_apply v
      rwa [heu, hev] at h1⟩
  have hq_gt : 2 * ((n - r : ℕ) : ℝ) < H₀.signlessLapSpectralRadius := by
    have h1 := kiteGraph_signlessLapSpectralRadius_gt hr (s := s) (by omega)
    have hs_eq : ((s : ℝ) - 1) = ((n - r : ℕ) : ℝ) := by
      simp only [s, Nat.cast_add, Nat.cast_one]; ring
    rwa [hs_eq] at h1
  have hq4 : 4 < H₀.signlessLapSpectralRadius := by
    have : (2 : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - r)
    linarith
  have hrat : principalRatio H hH = USeq H₀.signlessLapSpectralRadius (r - 1) := by
    rw [← Iso.principalRatio_eq hH₀ hH hiso]
    exact kiteGraph_principalRatio_eq hr hs
  exact ⟨H, hH, hq_gt, hq4, hrat⟩

end Helpers

/-! ### 2. Lemma 3.1 (`lem:auxiliary-results`) -/

section LemmaAuxiliaryResults

/-- For an extremal graph `G` on `n ≥ 6` vertices and any shortest path `v : Fin k → Fin n` from
a minimum-entry vertex to a maximum-entry vertex, we have `2 ≤ k` and `k + 2 ≤ n`. -/
theorem extremal_k_bounds {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) = @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1) :
    2 ≤ k ∧ k + 2 ≤ n := by
  classical
  have hq4 : 4 < G.signlessLapSpectralRadius := extremal_q_gt_four hn hG hmax
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k = 1 := by omega
    subst hk1
    have h1 : principalRatio G hG = 1 := by
      rw [principalRatio_eq_inv_minEntry_normalizedQVec hG, ← hmin]
      have : (⟨0, by omega⟩ : Fin 1) = ⟨1 - 1, by omega⟩ := rfl
      rw [this, hmax_v, inv_one]
    obtain ⟨H, hH, _, hqH4, hrat⟩ := exists_kiteGraph_on_fin (n := n) (r := 2) (by omega) (by omega)
    have hle := (isMaxPrincipalRatio_def G hG).mp hmax H hH
    rw [hrat, show 2 - 1 = 1 from rfl, USeq_one hqH4] at hle
    linarith
  have hsub : G.neighborFinset (v ⟨k - 1, by omega⟩) ⊆
      insert (v ⟨k - 2, by omega⟩) (offPathSet v) := by
    intro u hu
    have hu_adj : G.Adj (v ⟨k - 1, by omega⟩) u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
    by_cases hmem : u ∈ Finset.univ.image v
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      have hi_lt : i.val < k := i.isLt
      have hi_ne : i.val ≠ k - 1 := fun heq ↦ by
        have : i = ⟨k - 1, by omega⟩ := Fin.ext heq
        rw [this] at hu_adj
        exact G.ne_of_adj hu_adj rfl
      have hi_ge : k - 2 ≤ i.val := by
        by_contra hlt
        exact hv.not_adj_of_add_two_le (i := i.val) (j := k - 1) (by omega) (by omega) hu_adj.symm
      have hi_eq_val : i.val = k - 2 := by omega
      have hi_eq : i = ⟨k - 2, by omega⟩ := Fin.ext hi_eq_val
      rw [hi_eq]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hmem⟩)
  have hdeg_le : G.degree (v ⟨k - 1, by omega⟩) ≤ n - k + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnotmem : v ⟨k - 2, by omega⟩ ∉ offPathSet v := by
      rw [mem_offPathSet]; push Not; exact ⟨⟨k - 2, by omega⟩, rfl⟩
    calc (G.neighborFinset (v ⟨k - 1, by omega⟩)).card
        ≤ (insert (v ⟨k - 2, by omega⟩) (offPathSet v)).card := Finset.card_le_card hsub
      _ = (offPathSet v).card + 1 := Finset.card_insert_of_notMem hnotmem
      _ = n - k + 1 := by rw [card_offPathSet hinj]
  have hq_le : G.signlessLapSpectralRadius ≤ 2 * (G.degree (v ⟨k - 1, by omega⟩) : ℝ) := by
    have heq := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
    rw [hmax_v, mul_one, mul_one] at heq
    have hsum : ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), normalizedQVec G hG u ≤
        (G.degree (v ⟨k - 1, by omega⟩) : ℝ) := by
      calc ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), normalizedQVec G hG u
          ≤ ∑ _u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), (1 : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hG u
        _ = (G.degree (v ⟨k - 1, by omega⟩) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    linarith
  have hle_real : (G.degree (v ⟨k - 1, by omega⟩) : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hdeg_le
  have hnk_gt : (2 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by linarith
  have hnk_nat : 3 ≤ n - k + 1 := by
    have : (2 : ℕ) < n - k + 1 := by exact_mod_cast hnk_gt
    omega
  have hk_le_n : k ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective v hinj
  exact ⟨hk2, by omega⟩

/-- **Lemma 3.1(1) (`lem:auxiliary-results`)**: `d(v_k) = n - k + 1`, together with the exact
neighborhood `N(v_k) = {v_{k-1}} ∪ C`. -/
theorem lem_auxiliary_results_neighborFinset {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) = @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1) :
    have hk2 : 2 ≤ k := (extremal_k_bounds hn hG hmax hk hv hmin hmax_v).1
    G.neighborFinset (v ⟨k - 1, by omega⟩) = insert (v ⟨k - 2, by omega⟩) (offPathSet v) := by
  have ⟨hk2, hkn⟩ := extremal_k_bounds hn hG hmax hk hv hmin hmax_v
  have hq4 : 4 < G.signlessLapSpectralRadius := extremal_q_gt_four hn hG hmax
  have ⟨hinj, _, _⟩ := (isShortestPath_def G v).mp hv
  obtain ⟨H, hH, hqH_gt, hqH4, hrat⟩ := exists_kiteGraph_on_fin hk2 hkn
  have hle_rat : principalRatio H hH ≤ principalRatio G hG :=
    (isMaxPrincipalRatio_def G hG).mp hmax H hH
  have hG_le : principalRatio G hG ≤ USeq G.signlessLapSpectralRadius (k - 1) := by
    have h1 := lem_gamma hG hq4 hk hv hmin (j := k) hk (le_refl k)
    rwa [hmax_v, div_one] at h1
  have hqH_le_q : (kiteGraph k (n - k + 1)).signlessLapSpectralRadius ≤
      G.signlessLapSpectralRadius :=
    le_of_USeq_le hq4 (i := k - 1) (by omega) (by rw [← hrat]; exact hle_rat.trans hG_le)
  have hq_gt : 2 * ((n - k : ℕ) : ℝ) < G.signlessLapSpectralRadius := lt_of_lt_of_le hqH_gt hqH_le_q
  have hq_le : G.signlessLapSpectralRadius ≤ 2 * (G.degree (v ⟨k - 1, by omega⟩) : ℝ) := by
    have heq := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
    rw [hmax_v, mul_one, mul_one] at heq
    have hsum : ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), normalizedQVec G hG u ≤
        (G.degree (v ⟨k - 1, by omega⟩) : ℝ) := by
      calc ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), normalizedQVec G hG u
          ≤ ∑ _u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), (1 : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hG u
        _ = (G.degree (v ⟨k - 1, by omega⟩) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    linarith
  have hdeg_ge : n - k + 1 ≤ G.degree (v ⟨k - 1, by omega⟩) := by
    have : ((n - k : ℕ) : ℝ) < (G.degree (v ⟨k - 1, by omega⟩) : ℝ) := by linarith
    have hlt : n - k < G.degree (v ⟨k - 1, by omega⟩) := by exact_mod_cast this
    omega
  have hsub : G.neighborFinset (v ⟨k - 1, by omega⟩) ⊆
      insert (v ⟨k - 2, by omega⟩) (offPathSet v) := by
    intro u hu
    have hu_adj : G.Adj (v ⟨k - 1, by omega⟩) u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
    by_cases hmem : u ∈ Finset.univ.image v
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      have hi_lt : i.val < k := i.isLt
      have hi_ne : i.val ≠ k - 1 := fun heq ↦ by
        have : i = ⟨k - 1, by omega⟩ := Fin.ext heq
        rw [this] at hu_adj
        exact G.ne_of_adj hu_adj rfl
      have hi_ge : k - 2 ≤ i.val := by
        by_contra hlt
        exact hv.not_adj_of_add_two_le (i := i.val) (j := k - 1) (by omega) (by omega) hu_adj.symm
      have hi_eq_val : i.val = k - 2 := by omega
      have hi_eq : i = ⟨k - 2, by omega⟩ := Fin.ext hi_eq_val
      rw [hi_eq]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hmem⟩)
  have hnotmem : v ⟨k - 2, by omega⟩ ∉ offPathSet v := by
    rw [mem_offPathSet]; push Not; exact ⟨⟨k - 2, by omega⟩, rfl⟩
  have hcard_rhs : (insert (v ⟨k - 2, by omega⟩) (offPathSet v)).card = n - k + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem, card_offPathSet hinj]
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [hcard_rhs, SimpleGraph.card_neighborFinset_eq_degree]
  exact hdeg_ge

/-- **Lemma 3.1(1) (`lem:auxiliary-results`)**: `d(v_k) = n - k + 1`. -/
theorem lem_auxiliary_results_deg {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) = @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1) :
    G.degree (v ⟨k - 1, by omega⟩) = n - k + 1 := by
  have ⟨hk2, _⟩ := extremal_k_bounds hn hG hmax hk hv hmin hmax_v
  have ⟨hinj, _, _⟩ := (isShortestPath_def G v).mp hv
  have hnb := lem_auxiliary_results_neighborFinset hn hG hmax hk hv hmin hmax_v
  have hnotmem : v ⟨k - 2, by omega⟩ ∉ offPathSet v := by
    rw [mem_offPathSet]; push Not; exact ⟨⟨k - 2, by omega⟩, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnotmem,
    card_offPathSet hinj]

/-- **Lemma 3.1(2) (`lem:auxiliary-results`)**: `2 * (n - k) < q < 2 * (n - k + 1)`. -/
theorem lem_auxiliary_results_q {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) = @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1) :
    2 * ((n - k : ℕ) : ℝ) < G.signlessLapSpectralRadius ∧
      G.signlessLapSpectralRadius < 2 * ((n - k + 1 : ℕ) : ℝ) := by
  have ⟨hk2, hkn⟩ := extremal_k_bounds hn hG hmax hk hv hmin hmax_v
  have hq4 : 4 < G.signlessLapSpectralRadius := extremal_q_gt_four hn hG hmax
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hnb := lem_auxiliary_results_neighborFinset hn hG hmax hk hv hmin hmax_v
  have hdeg := lem_auxiliary_results_deg hn hG hmax hk hv hmin hmax_v
  -- Lower bound 2(n - k) < q
  obtain ⟨H, hH, hqH_gt, hqH4, hrat⟩ := exists_kiteGraph_on_fin hk2 hkn
  have hle_rat : principalRatio H hH ≤ principalRatio G hG :=
    (isMaxPrincipalRatio_def G hG).mp hmax H hH
  have hG_le : principalRatio G hG ≤ USeq G.signlessLapSpectralRadius (k - 1) := by
    have h1 := lem_gamma hG hq4 hk hv hmin (j := k) hk (le_refl k)
    rwa [hmax_v, div_one] at h1
  have hq_gt : 2 * ((n - k : ℕ) : ℝ) < G.signlessLapSpectralRadius :=
    lt_of_lt_of_le hqH_gt
      (le_of_USeq_le hq4 (i := k - 1) (by omega) (by rw [← hrat]; exact hle_rat.trans hG_le))
  -- Upper bound q < 2(n - k + 1)
  have hq_le : G.signlessLapSpectralRadius ≤ 2 * ((n - k + 1 : ℕ) : ℝ) := by
    have heq := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
    rw [hmax_v, mul_one, mul_one, hdeg] at heq
    have hsum : ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), normalizedQVec G hG u ≤
        ((n - k + 1 : ℕ) : ℝ) := by
      calc ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), normalizedQVec G hG u
          ≤ ∑ _u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), (1 : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hG u
        _ = ((n - k + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree,
              hdeg]
    linarith
  refine ⟨hq_gt, lt_of_le_of_ne hq_le ?_⟩
  intro hq_eq
  -- If q = 2(n - k + 1), every neighbor of v_k has entry 1
  have hnb_one : ∀ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), normalizedQVec G hG u = 1 := by
    intro u hu
    have heq := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
    rw [hmax_v, mul_one, mul_one, hdeg, hq_eq] at heq
    have hsum_eq : ∑ w ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), normalizedQVec G hG w =
        ∑ _w ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
      linarith
    have hall := (Finset.sum_eq_sum_iff_of_le
      (fun w _ ↦ normalizedQVec_le_one hG w)).mp hsum_eq
    exact hall u hu
  have hx0_lt_one : normalizedQVec G hG (v ⟨0, by omega⟩) < 1 := by
    have hgt1 : 1 < principalRatio G hG := by
      have h1 : (1 : ℝ) < USeq (kiteGraph k (n - k + 1)).signlessLapSpectralRadius (k - 1) := by
        have hU1 : USeq (kiteGraph k (n - k + 1)).signlessLapSpectralRadius 1 ≤
            USeq (kiteGraph k (n - k + 1)).signlessLapSpectralRadius (k - 1) := by
          have hmono : ∀ m : ℕ, 1 ≤ m →
              USeq (kiteGraph k (n - k + 1)).signlessLapSpectralRadius 1 ≤
                USeq (kiteGraph k (n - k + 1)).signlessLapSpectralRadius m := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ih =>
                rcases Nat.eq_or_lt_of_le hm with h1 | h1
                · have hm0 : m = 0 := by omega
                  rw [hm0]
                · exact (ih (by omega)).trans (USeq_lt_succ hqH4 m).le
          exact hmono (k - 1) (by omega)
        rw [USeq_one hqH4] at hU1
        linarith
      linarith
    rw [principalRatio_eq_inv_minEntry_normalizedQVec hG, ← hmin] at hgt1
    have hx0_pos : 0 < normalizedQVec G hG (v ⟨0, by omega⟩) := normalizedQVec_pos hG _
    simpa using (lt_inv_comm₀ zero_lt_one hx0_pos).mp (by simpa using hgt1)
  have hx_km1 : normalizedQVec G hG (v ⟨k - 2, by omega⟩) = 1 :=
    hnb_one _ (by rw [hnb]; exact Finset.mem_insert_self _ _)
  have hx_C : ∀ c ∈ offPathSet v, normalizedQVec G hG c = 1 := fun c hc ↦
    hnb_one c (by rw [hnb]; exact Finset.mem_insert_of_mem hc)
  -- Case k = 2: v 0 = v (k - 2) has x = 1, contradicting hx0_lt_one
  by_cases hk2_eq : k = 2
  · subst hk2_eq
    linarith
  -- Now k ≥ 3: analyze v (k - 2)
  have hk3 : 3 ≤ k := by omega
  have hnb_km1_sub : G.neighborFinset (v ⟨k - 2, by omega⟩) ⊆
      insert (v ⟨k - 3, by omega⟩) (insert (v ⟨k - 1, by omega⟩) (offPathSet v)) := by
    intro u hu
    have hu_adj : G.Adj (v ⟨k - 2, by omega⟩) u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
    by_cases hmem : u ∈ Finset.univ.image v
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      have hi_lt : i.val < k := i.isLt
      have hi_ne : i.val ≠ k - 2 := fun heq ↦ by
        have : i = ⟨k - 2, by omega⟩ := Fin.ext heq
        rw [this] at hu_adj; exact G.ne_of_adj hu_adj rfl
      have hi_ge : k - 3 ≤ i.val := by
        by_contra hlt
        exact hv.not_adj_of_add_two_le (i := i.val) (j := k - 2) (by omega) (by omega) hu_adj.symm
      by_cases hi1 : i.val = k - 3
      · rw [show i = ⟨k - 3, by omega⟩ from Fin.ext hi1]; exact Finset.mem_insert_self _ _
      · have hi_eq_val : i.val = k - 1 := by omega
        rw [show i = ⟨k - 1, by omega⟩ from Fin.ext hi_eq_val]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hmem⟩))
  have hkm2_mem_km1 : v ⟨k - 3, by omega⟩ ∈ G.neighborFinset (v ⟨k - 2, by omega⟩) := by
    have h_adj' := (hadj (k - 3) (by omega)).symm
    simp only [show k - 3 + 1 = k - 2 by omega] at h_adj'
    exact (SimpleGraph.mem_neighborFinset G _ _).mpr h_adj'
  have hkm1_other_one : ∀ u ∈ (G.neighborFinset (v ⟨k - 2, by omega⟩)).erase (v ⟨k - 3, by omega⟩),
      normalizedQVec G hG u = 1 := by
    intro u hu
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
    have hsub' := hnb_km1_sub hmem
    rcases Finset.mem_insert.mp hsub' with rfl | hrest
    · exact absurd rfl hne
    · rcases Finset.mem_insert.mp hrest with rfl | hc
      · exact hmax_v
      · exact hx_C u hc
  have hdeg_km1_le : G.degree (v ⟨k - 2, by omega⟩) ≤ n - k + 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc (G.neighborFinset (v ⟨k - 2, by omega⟩)).card
        ≤ (insert (v ⟨k - 3, by omega⟩) (insert (v ⟨k - 1, by omega⟩) (offPathSet v))).card :=
          Finset.card_le_card hnb_km1_sub
      _ ≤ (insert (v ⟨k - 1, by omega⟩) (offPathSet v)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (offPathSet v).card + 1 + 1 := by
          linarith [Finset.card_insert_le (v ⟨k - 1, by omega⟩) (offPathSet v)]
      _ = n - k + 2 := by rw [card_offPathSet hinj]
  have heq_km1 := normalizedQVec_eig_eq hG (v ⟨k - 2, by omega⟩)
  rw [hx_km1, mul_one, mul_one, hq_eq, ← Finset.add_sum_erase _ _ hkm2_mem_km1,
    Finset.sum_congr rfl hkm1_other_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hkm2_mem_km1, SimpleGraph.card_neighborFinset_eq_degree] at heq_km1
  have hdeg_km1_pos : 1 ≤ G.degree (v ⟨k - 2, by omega⟩) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, hkm2_mem_km1⟩
  rw [Nat.cast_sub hdeg_km1_pos, Nat.cast_one] at heq_km1
  have hx_km2_pos : 0 < normalizedQVec G hG (v ⟨k - 3, by omega⟩) := normalizedQVec_pos hG _
  have hdeg_km1_ne : G.degree (v ⟨k - 2, by omega⟩) ≠ n - k + 2 := by
    intro hdeq
    rw [hdeq] at heq_km1
    push_cast at heq_km1
    linarith
  have hx_km2_eq_one : normalizedQVec G hG (v ⟨k - 3, by omega⟩) = 1 := by
    have hdeg_le' : G.degree (v ⟨k - 2, by omega⟩) ≤ n - k + 1 := by omega
    have hdeg_real : (G.degree (v ⟨k - 2, by omega⟩) : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hdeg_le'
    have hle1 : normalizedQVec G hG (v ⟨k - 3, by omega⟩) ≤ 1 := normalizedQVec_le_one hG _
    linarith
  -- Case k = 3: v 0 = v (k - 3) has x = 1, contradicting hx0_lt_one
  by_cases hk3_eq : k = 3
  · subst hk3_eq
    linarith
  -- Case k ≥ 4: analyze v (k - 3) to deduce x (v (k - 4)) = 1, then d(v (k - 4)) ≤ 2
  have hk4 : 4 ≤ k := by omega
  have hnb_km2_sub : G.neighborFinset (v ⟨k - 3, by omega⟩) ⊆
      insert (v ⟨k - 4, by omega⟩) (insert (v ⟨k - 2, by omega⟩) (offPathSet v)) := by
    intro u hu
    have hu_adj : G.Adj (v ⟨k - 3, by omega⟩) u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
    by_cases hmem : u ∈ Finset.univ.image v
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      have hi_lt : i.val < k := i.isLt
      have hi_ne : i.val ≠ k - 3 := fun heq ↦ by
        have : i = ⟨k - 3, by omega⟩ := Fin.ext heq
        rw [this] at hu_adj; exact G.ne_of_adj hu_adj rfl
      have hi_ge : k - 4 ≤ i.val := by
        by_contra hlt
        exact hv.not_adj_of_add_two_le (i := i.val) (j := k - 3) (by omega) (by omega) hu_adj.symm
      have hi_le : i.val ≤ k - 2 := by
        by_contra hgt
        exact hv.not_adj_of_add_two_le (i := k - 3) (j := i.val) (by omega) i.isLt hu_adj
      by_cases hi1 : i.val = k - 4
      · rw [show i = ⟨k - 4, by omega⟩ from Fin.ext hi1]; exact Finset.mem_insert_self _ _
      · have hi_eq_val : i.val = k - 2 := by omega
        rw [show i = ⟨k - 2, by omega⟩ from Fin.ext hi_eq_val]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hmem⟩))
  have hkm3_mem_km2 : v ⟨k - 4, by omega⟩ ∈ G.neighborFinset (v ⟨k - 3, by omega⟩) := by
    have h_adj' := (hadj (k - 4) (by omega)).symm
    simp only [show k - 4 + 1 = k - 3 by omega] at h_adj'
    exact (SimpleGraph.mem_neighborFinset G _ _).mpr h_adj'
  have hkm2_other_one : ∀ u ∈ (G.neighborFinset (v ⟨k - 3, by omega⟩)).erase (v ⟨k - 4, by omega⟩),
      normalizedQVec G hG u = 1 := by
    intro u hu
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
    have hsub' := hnb_km2_sub hmem
    rcases Finset.mem_insert.mp hsub' with rfl | hrest
    · exact absurd rfl hne
    · rcases Finset.mem_insert.mp hrest with rfl | hc
      · exact hx_km1
      · exact hx_C u hc
  have hdeg_km2_le : G.degree (v ⟨k - 3, by omega⟩) ≤ n - k + 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc (G.neighborFinset (v ⟨k - 3, by omega⟩)).card
        ≤ (insert (v ⟨k - 4, by omega⟩) (insert (v ⟨k - 2, by omega⟩) (offPathSet v))).card :=
          Finset.card_le_card hnb_km2_sub
      _ ≤ (insert (v ⟨k - 2, by omega⟩) (offPathSet v)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (offPathSet v).card + 1 + 1 :=
          by linarith [Finset.card_insert_le (v ⟨k - 2, by omega⟩) (offPathSet v)]
      _ = n - k + 2 := by rw [card_offPathSet hinj]
  have heq_km2 := normalizedQVec_eig_eq hG (v ⟨k - 3, by omega⟩)
  rw [hx_km2_eq_one, mul_one, mul_one, hq_eq, ← Finset.add_sum_erase _ _ hkm3_mem_km2,
    Finset.sum_congr rfl hkm2_other_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hkm3_mem_km2, SimpleGraph.card_neighborFinset_eq_degree] at heq_km2
  have hdeg_km2_pos : 1 ≤ G.degree (v ⟨k - 3, by omega⟩) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, hkm3_mem_km2⟩
  rw [Nat.cast_sub hdeg_km2_pos, Nat.cast_one] at heq_km2
  have hx_km3_pos : 0 < normalizedQVec G hG (v ⟨k - 4, by omega⟩) := normalizedQVec_pos hG _
  have hdeg_km2_ne : G.degree (v ⟨k - 3, by omega⟩) ≠ n - k + 2 := by
    intro hdeq; rw [hdeq] at heq_km2; push_cast at heq_km2; linarith
  have hx_km3_eq_one : normalizedQVec G hG (v ⟨k - 4, by omega⟩) = 1 := by
    have hdeg_le' : G.degree (v ⟨k - 3, by omega⟩) ≤ n - k + 1 := by omega
    have hdeg_real : (G.degree (v ⟨k - 3, by omega⟩) : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hdeg_le'
    have hle1 : normalizedQVec G hG (v ⟨k - 4, by omega⟩) ≤ 1 := normalizedQVec_le_one hG _
    linarith
  -- Now v (k - 4) has degree ≤ 2 because it has no neighbors in C (since k - 4 + 3 < k)
  have hdeg_km3_le : G.degree (v ⟨k - 4, by omega⟩) ≤ 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub3 : G.neighborFinset (v ⟨k - 4, by omega⟩) ⊆
        (if h : 0 < k - 4 then {v ⟨k - 5, by omega⟩, v ⟨k - 3, by omega⟩}
          else {v ⟨k - 3, by omega⟩}) := by
      intro u hu
      have hu_adj : G.Adj (v ⟨k - 4, by omega⟩) u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
      have hmem : u ∈ Finset.univ.image v := by
        by_contra hnot
        have huC : u ∈ offPathSet v := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩
        have hu_vk : G.Adj u (v ⟨k - 1, by omega⟩) :=
          ((SimpleGraph.mem_neighborFinset G _ _).mp
            (by rw [hnb]; exact Finset.mem_insert_of_mem huC)).symm
        exact hv.not_adj_of_adj_last (i := k - 4) (by omega) hu_vk hu_adj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      have hi_lt : i.val < k := i.isLt
      have hi_ne : i.val ≠ k - 4 := fun heq ↦ by
        have : i = ⟨k - 4, by omega⟩ := Fin.ext heq
        rw [this] at hu_adj; exact G.ne_of_adj hu_adj rfl
      have hi_le : i.val ≤ k - 3 := by
        by_contra hgt
        exact hv.not_adj_of_add_two_le (i := k - 4) (j := i.val) (by omega) i.isLt hu_adj
      split_ifs with hpos
      · have hi_ge : k - 5 ≤ i.val := by
          by_contra hlt
          exact hv.not_adj_of_add_two_le (i := i.val) (j := k - 4) (by omega) (by omega) hu_adj.symm
        by_cases hi1 : i.val = k - 5
        · rw [show i = ⟨k - 5, by omega⟩ from Fin.ext hi1]; simp
        · have hi_eq_val : i.val = k - 3 := by omega
          rw [show i = ⟨k - 3, by omega⟩ from Fin.ext hi_eq_val]; simp
      · have hi_eq_val : i.val = k - 3 := by omega
        have hi_eq : i = ⟨k - 3, by omega⟩ := Fin.ext hi_eq_val
        rw [hi_eq]; simp
    calc (G.neighborFinset (v ⟨k - 4, by omega⟩)).card
        ≤ _ := Finset.card_le_card hsub3
      _ ≤ 2 := by
          split_ifs
          · exact Finset.card_le_two
          · simp
  have heq_km3 := normalizedQVec_eig_eq hG (v ⟨k - 4, by omega⟩)
  rw [hx_km3_eq_one, mul_one, mul_one] at heq_km3
  have hsum3 : ∑ u ∈ G.neighborFinset (v ⟨k - 4, by omega⟩), normalizedQVec G hG u ≤
      (G.degree (v ⟨k - 4, by omega⟩) : ℝ) := by
    calc ∑ u ∈ G.neighborFinset (v ⟨k - 4, by omega⟩), normalizedQVec G hG u
        ≤ ∑ _u ∈ G.neighborFinset (v ⟨k - 4, by omega⟩), (1 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hG u
      _ = (G.degree (v ⟨k - 4, by omega⟩) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  have hd3_real : (G.degree (v ⟨k - 4, by omega⟩) : ℝ) ≤ 2 := by exact_mod_cast hdeg_km3_le
  linarith

/-- **Lemma 3.1(3) (`lem:auxiliary-results`)**: The vertices `v_1, ..., v_{k-2}` form a pendant
path in `G`. -/
theorem lem_auxiliary_results_pendant {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) = @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1) :
    IsPendantPath G (fun i : Fin (k - 2) ↦ v ⟨i.val, by omega⟩) := by
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hnb := lem_auxiliary_results_neighborFinset hn hG hmax hk hv hmin hmax_v
  have hno_C : ∀ (i : ℕ) (hi : i + 3 < k) (u : Fin n),
      G.Adj (v ⟨i, by omega⟩) u → u ∈ Finset.univ.image v := by
    intro i hi u hu
    by_contra hnot
    have huC : u ∈ offPathSet v := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩
    have hu_vk : G.Adj u (v ⟨k - 1, by omega⟩) :=
      ((SimpleGraph.mem_neighborFinset G _ _).mp
        (by rw [hnb]; exact Finset.mem_insert_of_mem huC)).symm
    exact hv.not_adj_of_adj_last hi hu_vk hu
  rw [isPendantPath_def]
  refine ⟨fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val (hinj h)),
    fun i hi ↦ hadj i (by omega), fun hj ↦ ?_, fun i hi0 hi ↦ ?_⟩
  · have hnb0 : G.neighborFinset (v ⟨0, by omega⟩) = {v ⟨1, by omega⟩} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hno_C 0 (by omega) u hu)
        have hj_lt : j.val < k := j.isLt
        have hj0 : j.val ≠ 0 := fun h ↦ by
          have : j = ⟨0, by omega⟩ := Fin.ext h; rw [this] at hu; exact G.ne_of_adj hu rfl
        have hj1 : j.val ≤ 1 := by
          by_contra hgt
          exact hv.not_adj_of_add_two_le (i := 0) (j := j.val) (by omega) j.isLt hu
        have hj_eq_val : j.val = 1 := by omega
        exact congrArg v (Fin.ext hj_eq_val)
      · rintro rfl
        exact hadj 0 (by omega)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb0, Finset.card_singleton]
  · have hnbi : G.neighborFinset (v ⟨i, by omega⟩) =
        {v ⟨i - 1, by omega⟩, v ⟨i + 1, by omega⟩} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hno_C i (by omega) u hu)
        have hj_lt : j.val < k := j.isLt
        have hj_ne : j.val ≠ i := fun h ↦ by
          have : j = ⟨i, by omega⟩ := Fin.ext h; rw [this] at hu; exact G.ne_of_adj hu rfl
        have hj_le : j.val ≤ i + 1 := by
          by_contra hgt
          exact hv.not_adj_of_add_two_le (i := i) (j := j.val) (by omega) j.isLt hu
        have hj_ge : i - 1 ≤ j.val := by
          by_contra hlt
          exact hv.not_adj_of_add_two_le (i := j.val) (j := i) (by omega) (by omega) hu.symm
        by_cases hj1 : j.val = i - 1
        · exact Or.inl (congrArg v (Fin.ext hj1))
        · have hj_eq_val : j.val = i + 1 := by omega
          exact Or.inr (congrArg v (Fin.ext hj_eq_val))
      · rintro (rfl | rfl)
        · have := (hadj (i - 1) (by omega)).symm
          simpa only [show i - 1 + 1 = i by omega] using this
        · exact hadj i (by omega)
    have hne : v ⟨i - 1, by omega⟩ ≠ v ⟨i + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (hinj h); dsimp at this; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbi, Finset.card_pair hne]

end LemmaAuxiliaryResults

/-! ### 3. Lemma 3.2 (`lem:n-k-value`) -/

section LemmaNKValue

private lemma log_div_le_of_ge {a y : ℝ} (ha : 1 < a) (hy : a ≤ y) :
    Real.log y ≤ Real.log a + y / a - 1 := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hy0 : 0 < y := lt_of_lt_of_le ha0 hy
  have h1 : Real.log (y / a) ≤ y / a - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 ha0)
  rw [Real.log_div hy0.ne' ha0.ne'] at h1
  linarith

private lemma log_div_le_of_le {a y : ℝ} (ha0 : 0 < a) (hy0 : 0 < y) :
    Real.log y ≤ Real.log a + y / a - 1 := by
  have h1 : Real.log (y / a) ≤ y / a - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 ha0)
  rw [Real.log_div hy0.ne' ha0.ne'] at h1
  linarith

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h1.comp h2

private lemma tendsto_log_div_id :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h1.comp tendsto_natCast_atTop_atTop

private lemma hy_lt_aux {n m m₀ y δ η L0 : ℝ}
    (hn_pos : 0 < n) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hη_pos : 0 < η) (hη_le_δ : η ≤ δ / 8)
    (hη_le_hi : η ≤ (δ - Real.log (1 + δ)) / (4 * (1 + δ)))
    (hm_nn : 0 ≤ m) (hdiff : 0 < (n - 1 - m) * Real.log y - (m - m₀) * L0)
    (hm0_lo : (1 - η / 2) * n ≤ m₀ * L0) (hL0_hi : L0 ≤ (η / 16) * n)
    (hm_sub : m - m₀ = (y - 1) * m₀ - (3 * y + 1) / 2) :
    y < 1 + δ := by
  by_contra hy_ge
  push Not at hy_ge
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogy_le : Real.log y ≤ Real.log (1 + δ) + y / (1 + δ) - 1 :=
    log_div_le_of_ge (by linarith) hy_ge
  have hterm1 : (n - 1 - m) * Real.log y ≤ n * Real.log y :=
    mul_le_mul_of_nonneg_right (by linarith) hlogy_pos.le
  have hterm1' : n * Real.log y ≤ n * (Real.log (1 + δ) - 1) + (n / (1 + δ)) * y := by
    calc n * Real.log y
        ≤ n * (Real.log (1 + δ) + y / (1 + δ) - 1) := mul_le_mul_of_nonneg_left hlogy_le hn_pos.le
      _ = n * (Real.log (1 + δ) - 1) + (n / (1 + δ)) * y := by ring
  have hterm2 : (m - m₀) * L0 ≥
      (y - 1) * ((1 - η / 2) * n) - ((3 * y + 1) / 2) * ((η / 16) * n) := by
    rw [hm_sub, sub_mul, mul_assoc]
    have ha : (y - 1) * ((1 - η / 2) * n) ≤ (y - 1) * (m₀ * L0) :=
      mul_le_mul_of_nonneg_left hm0_lo (by linarith)
    have hb : ((3 * y + 1) / 2) * L0 ≤ ((3 * y + 1) / 2) * ((η / 16) * n) :=
      mul_le_mul_of_nonneg_left hL0_hi (by linarith)
    linarith
  have hslope : 1 / (1 + δ) ≤ 1 - η / 2 - 3 * η / 32 := by
    have h1 : 1 - 1 / (1 + δ) = δ / (1 + δ) := by
      field_simp [show (1 + δ) ≠ 0 by linarith]; ring
    have h2 : η ≤ (δ / (1 + δ)) / 2 := by
      have : δ / 8 ≤ δ / (2 * (1 + δ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      have hdiv : δ / (2 * (1 + δ)) = (δ / (1 + δ)) / 2 := by
        field_simp [show (1 + δ) ≠ 0 by linarith]
      linarith
    linarith
  have hy_lin : (1 / (1 + δ) - (1 - η / 2 - 3 * η / 32)) * y ≤
      (1 / (1 + δ) - (1 - η / 2 - 3 * η / 32)) * (1 + δ) :=
    mul_le_mul_of_nonpos_left hy_ge (by linarith)
  have hval_at_1pd : (Real.log (1 + δ) - 1) + (1 / (1 + δ)) * (1 + δ) -
      ((1 + δ) - 1) * (1 - η / 2) + ((3 * (1 + δ) + 1) / 2) * (η / 16) ≤ 0 := by
    have h1 : (1 / (1 + δ)) * (1 + δ) = 1 := by field_simp [show (1 + δ) ≠ 0 by linarith]
    rw [h1]
    have h2 : η * (1 + δ) ≤ (δ - Real.log (1 + δ)) / 4 := by
      have h' := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (1 + δ))).mp hη_le_hi
      linarith
    nlinarith
  have hcomb : (Real.log (1 + δ) - 1) + (1 / (1 + δ)) * y -
      (y - 1) * (1 - η / 2) + ((3 * y + 1) / 2) * (η / 16) ≤ 0 := by
    linarith
  have hcomb_n : n * ((Real.log (1 + δ) - 1) + (1 / (1 + δ)) * y -
      (y - 1) * (1 - η / 2) + ((3 * y + 1) / 2) * (η / 16)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hn_pos.le hcomb
  have heq_n : n * (Real.log (1 + δ) - 1) + (n / (1 + δ)) * y -
      ((y - 1) * ((1 - η / 2) * n) - ((3 * y + 1) / 2) * ((η / 16) * n)) =
      n * ((Real.log (1 + δ) - 1) + (1 / (1 + δ)) * y -
        (y - 1) * (1 - η / 2) + ((3 * y + 1) / 2) * (η / 16)) := by ring
  linarith

private lemma hy_gt_aux {n m m₀ y δ η L0 : ℝ}
    (hn_pos : 0 < n) (hy_pos : 0 < y) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hη_pos : 0 < η) (hη_le_δ : η ≤ δ / 8)
    (hη_le_lo : η ≤ (-δ - Real.log (1 - δ)) / (4 * (1 + |Real.log (1 - δ)|)))
    (hL0_nn : 0 ≤ L0)
    (hdiff : 0 < (n - 1 - m) * Real.log y - (m - m₀) * L0)
    (hnm_ge : y ≤ 1 - δ → (1 - η / 4) * n ≤ n - 1 - m)
    (hm0_hi : m₀ * L0 ≤ (1 + η / 8) * n) (hL0_hi : L0 ≤ (η / 16) * n)
    (hm_sub : m - m₀ = (y - 1) * m₀ - (3 * y + 1) / 2) :
    1 - δ < y := by
  by_contra hy_le
  push Not at hy_le
  have hlogy_neg : Real.log y < 0 := Real.log_neg hy_pos (by linarith)
  have hlogy_le : Real.log y ≤ Real.log (1 - δ) + y / (1 - δ) - 1 :=
    log_div_le_of_le (by linarith) hy_pos
  have hterm1 : (n - 1 - m) * Real.log y ≤ (1 - η / 4) * n * Real.log y :=
    mul_le_mul_of_nonpos_right (hnm_ge hy_le) hlogy_neg.le
  have hterm1' : (1 - η / 4) * n * Real.log y ≤
      (1 - η / 4) * n * (Real.log (1 - δ) + y / (1 - δ) - 1) :=
    mul_le_mul_of_nonneg_left hlogy_le (mul_nonneg (by linarith) hn_pos.le)
  have hterm2 : -(m - m₀) * L0 ≤ (1 - y) * ((1 + η / 8) * n) + 2 * ((η / 16) * n) := by
    have hneg : -(m - m₀) = (1 - y) * m₀ + (3 * y + 1) / 2 := by rw [hm_sub]; ring
    rw [hneg, add_mul, mul_assoc]
    have ha : (1 - y) * (m₀ * L0) ≤ (1 - y) * ((1 + η / 8) * n) :=
      mul_le_mul_of_nonneg_left hm0_hi (by linarith)
    have hb : ((3 * y + 1) / 2) * L0 ≤ 2 * ((η / 16) * n) :=
      mul_le_mul (by linarith) hL0_hi hL0_nn (by norm_num)
    linarith
  have hslope : 0 ≤ (1 - η / 4) / (1 - δ) - (1 + η / 8) := by
    rw [sub_nonneg, le_div_iff₀ (by linarith : (0 : ℝ) < 1 - δ)]
    nlinarith
  have hy_lin : ((1 - η / 4) / (1 - δ) - (1 + η / 8)) * y ≤
      ((1 - η / 4) / (1 - δ) - (1 + η / 8)) * (1 - δ) :=
    mul_le_mul_of_nonneg_left hy_le hslope
  have hval_at_1md : (1 - η / 4) * (Real.log (1 - δ) + (1 - δ) / (1 - δ) - 1) +
      (1 - (1 - δ)) * (1 + η / 8) + 2 * (η / 16) ≤ 0 := by
    rw [div_self (by linarith : (1 - δ) ≠ 0), add_sub_cancel_right]
    have hlog_neg' : Real.log (1 - δ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have habs : -Real.log (1 - δ) = |Real.log (1 - δ)| := (abs_of_nonpos hlog_neg').symm
    have h2 : η * (1 + |Real.log (1 - δ)|) ≤ (-δ - Real.log (1 - δ)) / 4 := by
      have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + |Real.log (1 - δ)|))).mp hη_le_lo
      linarith
    nlinarith
  have hcomb : (1 - η / 4) * (Real.log (1 - δ) + y / (1 - δ) - 1) +
      (1 - y) * (1 + η / 8) + 2 * (η / 16) ≤ 0 := by
    have heq1 : (1 - η / 4) * (y / (1 - δ)) = ((1 - η / 4) / (1 - δ)) * y := by ring
    have heq2 : (1 - η / 4) * ((1 - δ) / (1 - δ)) = ((1 - η / 4) / (1 - δ)) * (1 - δ) := by ring
    linarith
  have hcomb_n : n * ((1 - η / 4) * (Real.log (1 - δ) + y / (1 - δ) - 1) +
      (1 - y) * (1 + η / 8) + 2 * (η / 16)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hn_pos.le hcomb
  have heq_n : (1 - η / 4) * n * (Real.log (1 - δ) + y / (1 - δ) - 1) +
      ((1 - y) * ((1 + η / 8) * n) + 2 * ((η / 16) * n)) =
      n * ((1 - η / 4) * (Real.log (1 - δ) + y / (1 - δ) - 1) +
        (1 - y) * (1 + η / 8) + 2 * (η / 16)) := by ring
  linarith

/-- **Lemma 3.2 (`lem:n-k-value`)**: For an extremal graph `G` on `n` vertices and any shortest
path `v : Fin k → Fin n` from a minimum-entry vertex to a maximum-entry vertex,
`n - k = (1 + o(1)) * n / log n`, i.e., for every `ε > 0` there exists `N` such that for all
`n ≥ N`, `|(n - k) / (n / log n) - 1| < ε`. -/
theorem lem_n_k_value :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) (hG : G.Connected)
        (_hmax : IsMaxPrincipalRatio G hG) (k : ℕ) (hk : 1 ≤ k) (v : Fin k → Fin n)
        (_hv : IsShortestPath G v)
        (_hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
          @minEntry _ _ hG.nonempty (normalizedQVec G hG))
        (_hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1),
        |((n - k : ℕ) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) - 1| < ε := by
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  -- Positive gaps from strict concavity of log at 1 + δ and 1 - δ
  let gap_hi : ℝ := δ - Real.log (1 + δ)
  have hgap_hi : 0 < gap_hi := by
    have hlt := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ) (by linarith)
    dsimp [gap_hi]; linarith
  let gap_lo : ℝ := -δ - Real.log (1 - δ)
  have hgap_lo : 0 < gap_lo := by
    have hlt := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - δ) (by linarith)
    dsimp [gap_lo]; linarith
  -- Choose small η > 0 so all error terms are absorbed
  let η : ℝ := min (min (δ / 8) (gap_hi / (4 * (1 + δ))))
    (min (gap_lo / (4 * (1 + |Real.log (1 - δ)|))) (1 / 16))
  have hη_pos : 0 < η := by
    have h1 : 0 < δ / 8 := by linarith
    have h2 : 0 < gap_hi / (4 * (1 + δ)) := div_pos hgap_hi (by linarith)
    have h3 : 0 < gap_lo / (4 * (1 + |Real.log (1 - δ)|)) :=
      div_pos hgap_lo (by positivity)
    exact lt_min (lt_min h1 h2) (lt_min h3 (by norm_num))
  have hη_le_δ : η ≤ δ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_hi : η ≤ gap_hi / (4 * (1 + δ)) := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_lo : η ≤ gap_lo / (4 * (1 + |Real.log (1 - δ)|)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_16 : η ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  -- Asymptotic threshold N from log(log n)/log n → 0 and log n / n → 0
  have hev1 : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < η / 4 :=
    tendsto_log_log_div_log.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < η / 16 :=
    tendsto_log_div_id.eventually (gt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ n : ℕ in atTop, (16 : ℝ) / η < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop ((16 : ℝ) / η))
  have hev4 : ∀ᶠ n : ℕ in atTop, 100 ≤ n := eventually_ge_atTop 100
  have hev_all := hev1.and (hev2.and (hev3.and hev4))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  refine ⟨N, fun n hn G hG hmax k hk v hv hmin hmax_v ↦ ?_⟩
  classical
  obtain ⟨hll, hln, hlog_big, hn100⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_gt16 : (16 : ℝ) < Real.log (n : ℝ) := by
    have h1 : (16 : ℝ) < 16 / η := by
      rw [lt_div_iff₀ hη_pos]; linarith
    linarith
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hu_gt : (16 : ℝ) / η < (n : ℝ) / Real.log (n : ℝ) := by
    have : Real.log (n : ℝ) / (n : ℝ) < η / 16 := hln
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 16)] at this
    rw [div_lt_div_iff₀ hη_pos hL_pos]
    nlinarith
  have hu_big : (256 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := by
    have : (256 : ℝ) ≤ 16 / η := by rw [le_div_iff₀ hη_pos]; linarith
    linarith
  -- Construct comparison kite graph H = P_j · K_{n - j + 1} with j = ⌊n - n / log n⌋₊
  let u : ℝ := (n : ℝ) / Real.log (n : ℝ)
  let j : ℕ := Nat.floor ((n : ℝ) - u)
  have hu_lt_n : u < (n : ℝ) / 16 := by
    rw [div_lt_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 16)]
    nlinarith
  have hj_le : (j : ℝ) ≤ (n : ℝ) - u := Nat.floor_le (by linarith)
  have hj_gt : (n : ℝ) - u - 1 < (j : ℝ) := Nat.sub_one_lt_floor ((n : ℝ) - u)
  have hj_bounds : 2 ≤ j ∧ j + 2 ≤ n := by
    have h1 : (2 : ℝ) < (j : ℝ) := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      linarith
    have h2 : (j : ℝ) + 2 < (n : ℝ) := by linarith
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2.le⟩
  obtain ⟨H, hH, hqH_gt, hqH4, hrat_H⟩ := exists_kiteGraph_on_fin hj_bounds.1 hj_bounds.2
  let m₀ : ℕ := n - j
  have hm₀_eq : (m₀ : ℝ) = (n : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hm₀_ge : u ≤ (m₀ : ℝ) := by linarith
  have hm₀_lt : (m₀ : ℝ) < u + 1 := by linarith
  -- Derive key inequality: (2m₀ - 3)^(j - 1) < (2m + 1)^(k - 1)
  have ⟨hk2, hkn⟩ := extremal_k_bounds (by omega) hG hmax hk hv hmin hmax_v
  have hq4 : 4 < G.signlessLapSpectralRadius := extremal_q_gt_four (by omega) hG hmax
  have ⟨_, hq_lt⟩ := lem_auxiliary_results_q (by omega) hG hmax hk hv hmin hmax_v
  let m : ℕ := n - k
  have hm_ge2 : 2 ≤ m := by omega
  have hqH_lower : (2 * (m₀ : ℝ) - 3) ^ (j - 1) < principalRatio H hH := by
    rw [hrat_H]
    have hbd := (lem_bound_Ui hqH4 hj_bounds.1).1
    have h1 : 2 * (m₀ : ℝ) - 3 < (kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 1 := by
      linarith
    have h2 : 2 * (m₀ : ℝ) - 3 < (kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 2 -
        ((kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 3)⁻¹ := by
      have hinv : ((kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 3)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hpos_base : 0 < 2 * (m₀ : ℝ) - 3 := by linarith
    have hpow : (2 * (m₀ : ℝ) - 3) ^ (j - 2) ≤
        ((kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 2 -
          ((kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 3)⁻¹) ^ (j - 2) :=
      pow_le_pow_left₀ hpos_base.le h2.le _
    have hj_split : j - 1 = (j - 2) + 1 := by omega
    calc (2 * (m₀ : ℝ) - 3) ^ (j - 1)
        = (2 * (m₀ : ℝ) - 3) * (2 * (m₀ : ℝ) - 3) ^ (j - 2) := by rw [hj_split, pow_succ']
      _ < ((kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 1) *
          (2 * (m₀ : ℝ) - 3) ^ (j - 2) :=
          mul_lt_mul_of_pos_right h1 (pow_pos hpos_base _)
      _ ≤ ((kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 1) *
          ((kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 2 -
            ((kiteGraph j (n - j + 1)).signlessLapSpectralRadius - 3)⁻¹) ^ (j - 2) :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
      _ ≤ USeq (kiteGraph j (n - j + 1)).signlessLapSpectralRadius (j - 1) := hbd
  have hG_upper : principalRatio G hG < (2 * (m : ℝ) + 1) ^ (k - 1) := by
    have h1 := lem_gamma hG hq4 hk hv hmin (j := k) hk (le_refl k)
    rw [hmax_v, div_one] at h1
    have hbd := (lem_bound_Ui hq4 hk2).2
    have hq_sub1 : G.signlessLapSpectralRadius - 1 < 2 * (m : ℝ) + 1 := by
      have : ((n - k + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp [m]
      linarith
    have hbase_lt : G.signlessLapSpectralRadius - 2 - G.signlessLapSpectralRadius⁻¹ <
        2 * (m : ℝ) + 1 := by
      have : 0 < G.signlessLapSpectralRadius⁻¹ := inv_pos.mpr (by linarith)
      linarith
    have hbase_nn : 0 ≤ G.signlessLapSpectralRadius - 2 - G.signlessLapSpectralRadius⁻¹ := by
      have : G.signlessLapSpectralRadius⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hk_split : k - 1 = (k - 2) + 1 := by omega
    calc principalRatio G hG
        ≤ USeq G.signlessLapSpectralRadius (k - 1) := h1
      _ ≤ (G.signlessLapSpectralRadius - 1) *
          (G.signlessLapSpectralRadius - 2 - G.signlessLapSpectralRadius⁻¹) ^ (k - 2) := hbd
      _ ≤ (G.signlessLapSpectralRadius - 1) * (2 * (m : ℝ) + 1) ^ (k - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hbase_lt.le _) (by linarith)
      _ < (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (k - 2) :=
          mul_lt_mul_of_pos_right hq_sub1 (pow_pos (by positivity) _)
      _ = (2 * (m : ℝ) + 1) ^ (k - 1) := by rw [hk_split, pow_succ']
  have hpow_ineq : (2 * (m₀ : ℝ) - 3) ^ (j - 1) < (2 * (m : ℝ) + 1) ^ (k - 1) :=
    lt_of_lt_of_le hqH_lower (((isMaxPrincipalRatio_def G hG).mp hmax H hH).trans_lt hG_upper |>.le)
  have hlog_ineq : ((j - 1 : ℕ) : ℝ) * Real.log (2 * (m₀ : ℝ) - 3) <
      ((k - 1 : ℕ) : ℝ) * Real.log (2 * (m : ℝ) + 1) := by
    have h1 : Real.log ((2 * (m₀ : ℝ) - 3) ^ (j - 1)) <
        Real.log ((2 * (m : ℝ) + 1) ^ (k - 1)) :=
      Real.log_lt_log (pow_pos (by linarith) _) hpow_ineq
    rwa [Real.log_pow, Real.log_pow] at h1
  -- Set y := (2m + 1) / (2m₀ - 3) > 0 and rewrite hlog_ineq
  let y : ℝ := (2 * (m : ℝ) + 1) / (2 * (m₀ : ℝ) - 3)
  have h2m0_pos : 0 < 2 * (m₀ : ℝ) - 3 := by linarith
  have h2m_pos : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hy_pos : 0 < y := div_pos h2m_pos h2m0_pos
  have hlog_split : Real.log (2 * (m : ℝ) + 1) = Real.log (2 * (m₀ : ℝ) - 3) + Real.log y := by
    rw [Real.log_div h2m_pos.ne' h2m0_pos.ne']; ring
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (n : ℝ) - 1 - (m : ℝ) := by
    have hm_c : (m : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hj_cast : ((j - 1 : ℕ) : ℝ) = (n : ℝ) - 1 - (m₀ : ℝ) := by
    have hm0_c : (m₀ : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hdiff_ineq : 0 < ((n : ℝ) - 1 - (m : ℝ)) * Real.log y -
      ((m : ℝ) - (m₀ : ℝ)) * Real.log (2 * (m₀ : ℝ) - 3) := by
    rw [hlog_split, hk_cast, hj_cast] at hlog_ineq
    linarith
  -- Estimate log(2m₀ - 3) close to log n: (1 - η/2) log n ≤ log(2m₀ - 3) ≤ log n
  have hlog_m0_lo : (1 - η / 2) * Real.log (n : ℝ) ≤ Real.log (2 * (m₀ : ℝ) - 3) := by
    have hge_u : u ≤ 2 * (m₀ : ℝ) - 3 := by linarith
    have hlog_ge : Real.log u ≤ Real.log (2 * (m₀ : ℝ) - 3) :=
      Real.log_le_log (by linarith) hge_u
    have hlog_u : Real.log u = Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) :=
      Real.log_div hn_pos.ne' hL_pos.ne'
    have hll' : Real.log (Real.log (n : ℝ)) < (η / 4) * Real.log (n : ℝ) :=
      (div_lt_iff₀ hL_pos).mp hll
    have hη_le' : (η / 4) * Real.log (n : ℝ) ≤ (η / 2) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
    linarith
  have hlog_m0_hi : Real.log (2 * (m₀ : ℝ) - 3) ≤ Real.log (n : ℝ) := by
    refine Real.log_le_log h2m0_pos ?_
    have : (m₀ : ℝ) < (n : ℝ) / 16 + 1 := by linarith
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    linarith
  -- Also m₀ * log(2m₀ - 3) is close to n:
  have hm0_log_lo : (1 - η / 2) * (n : ℝ) ≤ (m₀ : ℝ) * Real.log (2 * (m₀ : ℝ) - 3) := by
    calc (1 - η / 2) * (n : ℝ)
        = u * ((1 - η / 2) * Real.log (n : ℝ)) := by
          dsimp [u]; field_simp [hL_pos.ne']
      _ ≤ (m₀ : ℝ) * Real.log (2 * (m₀ : ℝ) - 3) :=
          mul_le_mul hm₀_ge hlog_m0_lo (mul_nonneg (by linarith) hL_pos.le) (by linarith)
  have hm0_log_hi : (m₀ : ℝ) * Real.log (2 * (m₀ : ℝ) - 3) ≤ (1 + η / 8) * (n : ℝ) := by
    have h1 : (m₀ : ℝ) * Real.log (2 * (m₀ : ℝ) - 3) ≤ (u + 1) * Real.log (n : ℝ) :=
      mul_le_mul hm₀_lt.le hlog_m0_hi (Real.log_nonneg (by linarith)) (by linarith)
    have h2 : u * Real.log (n : ℝ) = (n : ℝ) := by dsimp [u]; field_simp [hL_pos.ne']
    have h3 : Real.log (n : ℝ) < (η / 16) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hln
    have h4 : (η / 16) * (n : ℝ) ≤ (η / 8) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith
  -- Relate m - m₀ to y: m - m₀ = (y - 1) * m₀ - (3y + 1) / 2
  have hm_sub_m0 : (m : ℝ) - (m₀ : ℝ) = (y - 1) * (m₀ : ℝ) - (3 * y + 1) / 2 := by
    have hy_mul : y * (2 * (m₀ : ℝ) - 3) = 2 * (m : ℝ) + 1 := div_mul_cancel₀ _ h2m0_pos.ne'
    linarith
  -- Rule out y ≥ 1 + δ and y ≤ 1 - δ
  have hL_small : Real.log (n : ℝ) < (η / 16) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hln
  have hL0_hi : Real.log (2 * (m₀ : ℝ) - 3) ≤ (η / 16) * (n : ℝ) := hlog_m0_hi.trans hL_small.le
  have hy_lt : y < 1 + δ :=
    hy_lt_aux hn_pos hδ_pos hδ_le hη_pos hη_le_δ hη_le_hi (Nat.cast_nonneg m) hdiff_ineq
      hm0_log_lo hL0_hi hm_sub_m0
  have hy_gt : 1 - δ < y := by
    refine hy_gt_aux hn_pos hy_pos hδ_pos hδ_le hη_pos hη_le_δ hη_le_lo
      (Real.log_nonneg (by linarith)) hdiff_ineq ?_ hm0_log_hi hL0_hi hm_sub_m0
    intro hy_le
    have hmy : (m : ℝ) ≤ (m₀ : ℝ) := by
      have hy1 : y < 1 := by linarith
      have : 2 * (m : ℝ) + 1 < 2 * (m₀ : ℝ) - 3 := (div_lt_one h2m0_pos).mp hy1
      linarith
    have h1 : (m₀ : ℝ) + 1 < (η / 4) * (n : ℝ) := by
      have hln' : (n : ℝ) / Real.log (n : ℝ) < (n : ℝ) / (16 / η) :=
        div_lt_div_of_pos_left hn_pos (by positivity) hlog_big
      have h2 : (n : ℝ) / (16 / η) = (η / 16) * (n : ℝ) := by field_simp [hη_pos.ne']
      have h3 : (2 : ℝ) < (η / 16) * (n : ℝ) := by
        have hgt : (16 / η) * Real.log (n : ℝ) < (n : ℝ) := (lt_div_iff₀ hL_pos).mp hu_gt
        have hmul : (η / 16) * ((16 / η) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
          field_simp [hη_pos.ne']
        have hlt := mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < η / 16)
        linarith
      linarith
    linarith
  -- Convert |y - 1| < δ into |m / u - 1| < ε
  have hm_ub : (m : ℝ) < (1 + ε) * u := by
    have h1 : 2 * (m : ℝ) + 1 < (1 + δ) * (2 * (m₀ : ℝ) - 3) := (div_lt_iff₀ h2m0_pos).mp hy_lt
    have h2 : (1 + δ) * (2 * (u + 1) - 3) < 2 * (1 + ε) * u + 1 := by
      have : (256 : ℝ) < u := hu_big
      nlinarith only [this, hδ_pos, hδ_le, hδ_le_half, hε]
    nlinarith only [h1, h2, hm₀_lt, hδ_pos]
  have hm_lb : (1 - ε) * u < (m : ℝ) := by
    have h1 : (1 - δ) * (2 * (m₀ : ℝ) - 3) < 2 * (m : ℝ) + 1 := (lt_div_iff₀ h2m0_pos).mp hy_gt
    have h2 : 2 * (1 - ε) * u + 1 < (1 - δ) * (2 * u - 3) := by
      have : 16 / η < u := hu_gt
      have : 4 / δ < u := by
        have : 4 / δ ≤ 16 / η := by rw [div_le_div_iff₀ hδ_pos hη_pos]; linarith
        linarith
      have hδu : 4 < δ * u := by linarith [(div_lt_iff₀ hδ_pos).mp this]
      nlinarith only [hδu, hδ_pos, hδ_le, hδ_le_half, hε]
    nlinarith only [h1, h2, hm₀_ge, hδ_le]
  rw [abs_lt]
  have hu_pos : 0 < u := by linarith
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hu_pos]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hu_pos]; linarith

end LemmaNKValue

/-! ### 4. Lemma 3.3 (`lem:x-norm`) and Lemma 3.4 (`lem:U-bound`) -/

section NormAndUBound

private lemma geom_sum_inv_lt {r : ℝ} (hr : 2 < r) (m : ℕ) :
    ∑ i ∈ Finset.range m, r⁻¹ ^ (i + 1) < (r - 1)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
  have hinv_lt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hsum : ∑ i ∈ Finset.range m, r⁻¹ ^ (i + 1) =
      r⁻¹ * ∑ i ∈ Finset.range m, r⁻¹ ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
  rw [hsum, geom_sum_eq hinv_lt1.ne]
  have h1 : (r⁻¹ ^ m - 1) / (r⁻¹ - 1) = (1 - r⁻¹ ^ m) / (1 - r⁻¹) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [h1]
  have hnum : 1 - r⁻¹ ^ m < 1 := by linarith [pow_pos hinv_pos m]
  have hden_pos : 0 < 1 - r⁻¹ := by linarith
  have hlt : r⁻¹ * ((1 - r⁻¹ ^ m) / (1 - r⁻¹)) < r⁻¹ * (1 / (1 - r⁻¹)) :=
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hnum hden_pos) hinv_pos
  have heq : r⁻¹ * (1 / (1 - r⁻¹)) = (r - 1)⁻¹ := by
    field_simp [hr0.ne', (show r - 1 ≠ 0 by linarith)]
  linarith

private lemma sum_insert_le_of_nonneg {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    {f : α → ℝ} (ha : 0 ≤ f a) : ∑ u ∈ insert a s, f u ≤ f a + ∑ u ∈ s, f u := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; linarith
  · rw [Finset.sum_insert h]

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ u, 0 ≤ f u) :
    ∑ u ∈ s₁ ∪ s₂, f u ≤ ∑ u ∈ s₁, f u + ∑ u ∈ s₂, f u := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ u ∈ s₁ ∩ s₂, f u := Finset.sum_nonneg fun u _ ↦ hf u
  linarith

/-- **Lemma 3.3 (`lem:x-norm`, bounded version)**: For an extremal graph `G` with `k ≥ 4` and
`q > 5`, the squared Euclidean norm of the normalized principal `Q`-eigenvector `x` satisfies
`q / 2 - 2 < x ⬝ᵥ x < q / 2 + 3`. -/
theorem lem_x_norm_of_bounds {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 4 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) = @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hq5 : 5 < G.signlessLapSpectralRadius) :
    G.signlessLapSpectralRadius / 2 - 2 < normalizedQVec G hG ⬝ᵥ normalizedQVec G hG ∧
      normalizedQVec G hG ⬝ᵥ normalizedQVec G hG < G.signlessLapSpectralRadius / 2 + 3 := by
  let x := normalizedQVec G hG
  let q := G.signlessLapSpectralRadius
  have hq4 : 4 < q := by linarith
  have ⟨hinj, _, _⟩ := (isShortestPath_def G v).mp hv
  have hdeg := lem_auxiliary_results_deg hn hG hmax (by omega) hv hmin hmax_v
  have ⟨hq_gt, hq_lt⟩ := lem_auxiliary_results_q hn hG hmax (by omega) hv hmin hmax_v
  have hnb := lem_auxiliary_results_neighborFinset hn hG hmax (by omega) hv hmin hmax_v
  have hp := lem_auxiliary_results_pendant hn hG hmax (by omega) hv hmin hmax_v
  have hsum_nb : ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), x u =
      q - ((n - k + 1 : ℕ) : ℝ) := by
    have heq := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
    rw [hmax_v, mul_one, mul_one, hdeg] at heq
    linarith
  have hv0_not_nb : v ⟨0, by omega⟩ ∉ G.neighborFinset (v ⟨k - 1, by omega⟩) := by
    rw [hnb, Finset.mem_insert, mem_offPathSet]
    push Not
    refine ⟨fun h ↦ by have := congrArg Fin.val (hinj h); dsimp at this; omega,
      ⟨⟨0, by omega⟩, rfl⟩⟩
  have hvk_not_nb : v ⟨k - 1, by omega⟩ ∉ G.neighborFinset (v ⟨k - 1, by omega⟩) :=
    SimpleGraph.notMem_neighborFinset_self G _
  have hv0_ne_vk : v ⟨0, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  constructor
  · -- Lower bound: q / 2 - 2 < x ⬝ᵥ x
    have hdisj : Disjoint ({v ⟨0, by omega⟩, v ⟨k - 1, by omega⟩} : Finset (Fin n))
        (G.neighborFinset (v ⟨k - 1, by omega⟩)) := by
      rw [Finset.disjoint_left]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hv0_not_nb
      · exact hvk_not_nb
    have hsub_sum :
        x (v ⟨0, by omega⟩) ^ 2 + x (v ⟨k - 1, by omega⟩) ^ 2 +
          ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), x u ^ 2 ≤ x ⬝ᵥ x := by
      have heq_sq : x ⬝ᵥ x = ∑ u : Fin n, x u ^ 2 := by
        simp only [dotProduct, sq]
      rw [heq_sq]
      calc x (v ⟨0, by omega⟩) ^ 2 + x (v ⟨k - 1, by omega⟩) ^ 2 +
            ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), x u ^ 2
          = ∑ u ∈ ({v ⟨0, by omega⟩, v ⟨k - 1, by omega⟩} ∪
              G.neighborFinset (v ⟨k - 1, by omega⟩)), x u ^ 2 := by
            rw [Finset.sum_union hdisj, Finset.sum_pair hv0_ne_vk]
        _ ≤ ∑ u : Fin n, x u ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun u ↦ sq_nonneg (x u)
    have hx0_sq : 0 < x (v ⟨0, by omega⟩) ^ 2 := sq_pos_of_pos (normalizedQVec_pos hG _)
    have hcs := _root_.sq_sum_le_card_mul_sum_sq (s := G.neighborFinset (v ⟨k - 1, by omega⟩))
      (f := x)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, hsum_nb] at hcs
    let t : ℝ := ((n - k + 1 : ℕ) : ℝ)
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < q / 2 + 1 := by
      have : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
      linarith
    have hcs_div : (q - t) ^ 2 / t ≤ ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), x u ^ 2 :=
      (div_le_iff₀ ht_pos).mpr (by linarith)
    have hmono : (q / 2 - 1) ^ 2 / (q / 2 + 1) < (q - t) ^ 2 / t := by
      rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < q / 2 + 1) ht_pos]
      have hfact : (q - t) ^ 2 * (q / 2 + 1) - (q / 2 - 1) ^ 2 * t =
          (q / 2 + 1 - t) *
            ((q / 2 + 1 - t) * (q / 2 + 1) + 2 * (q / 2 - 1) * (q / 2 + 1) + (q / 2 - 1) ^ 2) := by
        ring
      have hpos_diff : 0 < (q - t) ^ 2 * (q / 2 + 1) - (q / 2 - 1) ^ 2 * t := by
        rw [hfact]
        have h1 : 0 < q / 2 + 1 - t := by linarith
        have h2 : 0 < q / 2 + 1 := by linarith
        have h3 : 0 < q / 2 - 1 := by linarith
        positivity
      linarith
    have halg : q / 2 - 2 < 1 + (q / 2 - 1) ^ 2 / (q / 2 + 1) := by
      have hden : 0 < q / 2 + 1 := by linarith
      have h1 : (q / 2 - 3) * (q / 2 + 1) < (q / 2 - 1) ^ 2 := by nlinarith
      have h2 : q / 2 - 3 < (q / 2 - 1) ^ 2 / (q / 2 + 1) := (lt_div_iff₀ hden).mpr h1
      linarith
    have hx_vk : x (v ⟨k - 1, by omega⟩) = 1 := hmax_v
    rw [hx_vk, one_pow] at hsub_sum
    linarith
  · -- Upper bound: x ⬝ᵥ x < q / 2 + 3
    have hdot_le : x ⬝ᵥ x ≤ ∑ u : Fin n, x u := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hpos : 0 < x u := normalizedQVec_pos hG u
      have hle1 : x u ≤ 1 := normalizedQVec_le_one hG u
      nlinarith
    -- Partition Fin n into {v_{k-1}} ∪ N(v_{k-1}) ∪ {v_{k-3}} ∪ {v_0, ..., v_{k-4}}
    let P_init : Finset (Fin n) :=
      (Finset.range (k - 3)).image (fun i ↦ if h : i < k then v ⟨i, h⟩ else v ⟨0, by omega⟩)
    have huniv_sub : Finset.univ ⊆
        insert (v ⟨k - 1, by omega⟩) (insert (v ⟨k - 3, by omega⟩)
          (G.neighborFinset (v ⟨k - 1, by omega⟩) ∪ P_init)) := by
      intro u _
      by_cases hmem : u ∈ Finset.univ.image v
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
        by_cases h1 : i.val = k - 1
        · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext h1]; exact Finset.mem_insert_self _ _
        · by_cases h2 : i.val = k - 2
          · rw [show i = ⟨k - 2, by omega⟩ from Fin.ext h2]
            refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))
            rw [hnb]; exact Finset.mem_insert_self _ _
          · by_cases h3 : i.val = k - 3
            · rw [show i = ⟨k - 3, by omega⟩ from Fin.ext h3]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ ?_))
              refine Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr (by omega), ?_⟩
              simp [i.isLt]
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))
        rw [hnb]
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hmem⟩)
    have hsum_all : ∑ u : Fin n, x u ≤
        x (v ⟨k - 1, by omega⟩) + x (v ⟨k - 3, by omega⟩) +
          (∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), x u) +
          (∑ u ∈ P_init, x u) := by
      have h1 : ∑ u : Fin n, x u ≤
          ∑ u ∈ insert (v ⟨k - 1, by omega⟩) (insert (v ⟨k - 3, by omega⟩)
            (G.neighborFinset (v ⟨k - 1, by omega⟩) ∪ P_init)), x u :=
        Finset.sum_le_sum_of_subset_of_nonneg huniv_sub fun u _ _ ↦ (normalizedQVec_pos hG u).le
      have h2 := sum_insert_le_of_nonneg (f := x)
        (s := insert (v ⟨k - 3, by omega⟩) (G.neighborFinset (v ⟨k - 1, by omega⟩) ∪ P_init))
        (a := v ⟨k - 1, by omega⟩) (normalizedQVec_pos hG _).le
      have h3 := sum_insert_le_of_nonneg (f := x)
        (s := G.neighborFinset (v ⟨k - 1, by omega⟩) ∪ P_init) (a := v ⟨k - 3, by omega⟩)
        (normalizedQVec_pos hG _).le
      have h4 := sum_union_le_of_nonneg (f := x) (s₁ := G.neighborFinset (v ⟨k - 1, by omega⟩))
        (s₂ := P_init) fun u ↦ (normalizedQVec_pos hG u).le
      linarith
    -- Geometric decay on pendant path: x (v i) ≤ (q - 3)⁻¹ ^ (k - 3 - i) for i < k - 3
    have hstep_decay : ∀ (i : ℕ) (hi : i < k - 3),
        x (v ⟨i, by omega⟩) ≤ (q - 3)⁻¹ * x (v ⟨i + 1, by omega⟩) := by
      intro i hi
      have hp' := (isPendantPath_def G _).mp hp
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have h0 := eig_eq_deg_one hG (hp'.2.1 0 (by omega)) (hp'.2.2.1 (by omega))
        have hx0 : 0 < x (v ⟨0, by omega⟩) := normalizedQVec_pos hG _
        have hq3 : 0 < q - 3 := by linarith
        rw [← div_eq_inv_mul, le_div_iff₀ hq3]
        linarith
      · have hne : v ⟨i - 1, by omega⟩ ≠ v ⟨i + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj h); dsimp at this; omega
        have heq := eig_eq_deg_two hG
          (by simpa only [show i - 1 + 1 = i by omega] using (hp'.2.1 (i - 1) (by omega)).symm)
          (hp'.2.1 i (by omega)) hne (hp'.2.2.2 i hi_pos (by omega))
        have hlt_prev : x (v ⟨i - 1, by omega⟩) < x (v ⟨i, by omega⟩) := by
          have := pendantPath_entry_strictMono hG hq4 hp (i := i - 1) (by omega)
          simpa only [show i - 1 + 1 = i by omega] using this
        have hq3 : 0 < q - 3 := by linarith
        rw [← div_eq_inv_mul, le_div_iff₀ hq3]
        linarith
    have hdecay : ∀ (d : ℕ) (hd : d ≤ k - 3),
        x (v ⟨k - 3 - d, by omega⟩) ≤ (q - 3)⁻¹ ^ d := by
      intro d
      induction d with
      | zero =>
          intro _
          rw [pow_zero]
          exact normalizedQVec_le_one hG _
      | succ d ih =>
          intro hd
          have h1 := hstep_decay (k - 3 - (d + 1)) (by omega)
          have h2 := ih (by omega)
          have hidx : k - 3 - (d + 1) + 1 = k - 3 - d := by omega
          have h1' : x (v ⟨k - 3 - (d + 1), by omega⟩) ≤
              (q - 3)⁻¹ * x (v ⟨k - 3 - d, by omega⟩) := by
            simpa only [hidx] using h1
          have hq3_nn : 0 ≤ (q - 3)⁻¹ := inv_nonneg.mpr (by linarith)
          calc x (v ⟨k - 3 - (d + 1), by omega⟩)
              ≤ (q - 3)⁻¹ * x (v ⟨k - 3 - d, by omega⟩) := h1'
            _ ≤ (q - 3)⁻¹ * (q - 3)⁻¹ ^ d := mul_le_mul_of_nonneg_left h2 hq3_nn
            _ = (q - 3)⁻¹ ^ (d + 1) := (pow_succ' _ d).symm
    have hP_sum : ∑ u ∈ P_init, x u < 1 := by
      have h1 : ∑ u ∈ P_init, x u ≤
          ∑ i ∈ Finset.range (k - 3), x (if h : i < k then v ⟨i, h⟩ else v ⟨0, by omega⟩) :=
        Finset.sum_image_le_of_nonneg fun i _ ↦ (normalizedQVec_pos hG _).le
      have h2 : ∑ i ∈ Finset.range (k - 3), x (if h : i < k then v ⟨i, h⟩ else v ⟨0, by omega⟩) ≤
          ∑ j ∈ Finset.range (k - 3), (q - 3)⁻¹ ^ (j + 1) := by
        have hbij : ∑ i ∈ Finset.range (k - 3),
            x (if h : i < k then v ⟨i, h⟩ else v ⟨0, by omega⟩) =
            ∑ j ∈ Finset.range (k - 3),
              x (if h : k - 4 - j < k then v ⟨k - 4 - j, h⟩ else v ⟨0, by omega⟩) := by
          refine Finset.sum_bij (fun i _ ↦ k - 4 - i)
            (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
            (fun i₁ hi₁ i₂ hi₂ h ↦ by
              rw [Finset.mem_range] at hi₁ hi₂; omega)
            (fun j hj ↦ ⟨k - 4 - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
              by rw [Finset.mem_range] at hj; omega⟩)
            (fun i hi ↦ by
              rw [Finset.mem_range] at hi
              congr 1; simp only [show k - 4 - (k - 4 - i) = i by omega])
        rw [hbij]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [show k - 4 - j < k by omega, ↓reduceDIte]
        have := hdecay (j + 1) (by omega)
        simpa only [show k - 3 - (j + 1) = k - 4 - j by omega] using this
      have h3 : ∑ j ∈ Finset.range (k - 3), (q - 3)⁻¹ ^ (j + 1) < (q - 3 - 1)⁻¹ :=
        geom_sum_inv_lt (by linarith) (k - 3)
      have h4 : (q - 3 - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hnb_lt : ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), x u < q / 2 := by
      rw [hsum_nb]
      linarith
    have hxk : x (v ⟨k - 1, by omega⟩) = 1 := hmax_v
    have hxkm2 : x (v ⟨k - 3, by omega⟩) ≤ 1 := normalizedQVec_le_one hG _
    linarith

/-- **Lemma 3.3 (`lem:x-norm`)**: For all sufficiently large `n`, any extremal graph `G` on `Fin n`
and any shortest path `v : Fin k → Fin n` from a minimum-entry vertex to a maximum-entry vertex
of `normalizedQVec G hG` satisfy `q / 2 - 2 < x ⬝ᵥ x < q / 2 + 3`. -/
theorem lem_x_norm :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
        (_hmax : IsMaxPrincipalRatio G hG) (k : ℕ) (hk : 1 ≤ k) (v : Fin k → Fin n)
        (_hv : IsShortestPath G v)
        (_hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
          @minEntry _ _ hG.nonempty (normalizedQVec G hG))
        (_hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1),
        G.signlessLapSpectralRadius / 2 - 2 < normalizedQVec G hG ⬝ᵥ normalizedQVec G hG ∧
          normalizedQVec G hG ⬝ᵥ normalizedQVec G hG < G.signlessLapSpectralRadius / 2 + 3 := by
  obtain ⟨N₀, hN₀⟩ := lem_n_k_value (1 / 2) (by norm_num)
  have hev1 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < 1 / 100 :=
    tendsto_log_div_id.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ n : ℕ in atTop, (6 : ℝ) < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop 6)
  have hev3 : ∀ᶠ n : ℕ in atTop, max N₀ 100 ≤ n := eventually_ge_atTop (max N₀ 100)
  have hev := hev1.and (hev2.and hev3)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn G _ hG hmax k hk v hv hmin hmax_v ↦ ?_⟩
  classical
  obtain ⟨hlog_div, hlog6, hn_max⟩ := hN n hn
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn_max
  have hn100 : 100 ≤ n := le_trans (le_max_right _ _) hn_max
  have hn6 : 6 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hu_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hL_pos
  have hnk_approx := abs_lt.mp (hN₀ n hn₀ G hG hmax k hk v hv hmin hmax_v)
  have hnk_lb : (1 / 2) * ((n : ℝ) / Real.log (n : ℝ)) < ((n - k : ℕ) : ℝ) :=
    (lt_div_iff₀ hu_pos).mp (by linarith [hnk_approx.1])
  have hnk_ub : ((n - k : ℕ) : ℝ) < (3 / 2) * ((n : ℝ) / Real.log (n : ℝ)) :=
    (div_lt_iff₀ hu_pos).mp (by linarith [hnk_approx.2])
  have hu_gt100 : (100 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 100)] at hlog_div
    rw [lt_div_iff₀ hL_pos]
    linarith
  have ⟨hinj, _, _⟩ := (isShortestPath_def G v).mp hv
  have hk_le_n : k ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective v hinj
  have hk4 : 4 ≤ k := by
    have h1 : (3 / 2) * ((n : ℝ) / Real.log (n : ℝ)) < (n : ℝ) / 4 := by
      have h3 : (3 / 2) * ((n : ℝ) / Real.log (n : ℝ)) = (3 / 2 * (n : ℝ)) / Real.log (n : ℝ) :=
        by ring
      rw [h3, div_lt_iff₀ hL_pos]
      nlinarith
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
    have hk_gt : (4 : ℝ) < (k : ℝ) := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      linarith
    exact_mod_cast hk_gt.le
  have hnk_gt50 : 50 < n - k := by
    have h1 : (50 : ℝ) < ((n - k : ℕ) : ℝ) := by linarith
    exact_mod_cast h1
  have ⟨hq_gt, _⟩ := lem_auxiliary_results_q hn6 hG hmax hk hv hmin hmax_v
  have hq5 : 5 < G.signlessLapSpectralRadius := by
    have : (50 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk_gt50
    linarith
  exact lem_x_norm_of_bounds hn6 hG hmax hk4 hv hmin hmax_v hq5

/-- **Lemma 3.4 (`lem:U-bound`)**: For every subset `U ⊆ N(v_k)`,
`|U| - 2 < ∑_{v ∈ U} x_v ≤ |U|`. -/
theorem lem_U_bound {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) = @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    {U : Finset (Fin n)} (hU : U ⊆ G.neighborFinset (v ⟨k - 1, by omega⟩)) :
    (U.card : ℝ) - 2 < ∑ u ∈ U, normalizedQVec G hG u ∧
      ∑ u ∈ U, normalizedQVec G hG u ≤ (U.card : ℝ) := by
  let x := normalizedQVec G hG
  have hdeg := lem_auxiliary_results_deg hn hG hmax hk hv hmin hmax_v
  have ⟨hq_gt, _⟩ := lem_auxiliary_results_q hn hG hmax hk hv hmin hmax_v
  have hub : ∑ u ∈ U, x u ≤ (U.card : ℝ) := by
    calc ∑ u ∈ U, x u ≤ ∑ _u ∈ U, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hG u
      _ = (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨?_, hub⟩
  have hsum_all : ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), x u =
      G.signlessLapSpectralRadius - ((n - k + 1 : ℕ) : ℝ) := by
    have heq := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
    rw [hmax_v, mul_one, mul_one, hdeg] at heq
    linarith
  have hsum_sdiff : ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) \ U, x u ≤
      ((n - k + 1 : ℕ) : ℝ) - (U.card : ℝ) := by
    calc ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) \ U, x u
        ≤ ∑ _u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) \ U, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ normalizedQVec_le_one hG u
      _ = ((G.neighborFinset (v ⟨k - 1, by omega⟩) \ U).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ((n - k + 1 : ℕ) : ℝ) - (U.card : ℝ) := by
          rw [Finset.card_sdiff_of_subset hU, SimpleGraph.card_neighborFinset_eq_degree, hdeg,
            Nat.cast_sub (by
              have := Finset.card_le_card hU
              rwa [SimpleGraph.card_neighborFinset_eq_degree, hdeg] at this)]
  have hsplit : ∑ u ∈ U, x u + ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩) \ U, x u =
      ∑ u ∈ G.neighborFinset (v ⟨k - 1, by omega⟩), x u := by
    rw [add_comm, Finset.sum_sdiff hU]
  have hcast : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
  linarith

end NormAndUBound

end Papers.arxiv_2204_04650
