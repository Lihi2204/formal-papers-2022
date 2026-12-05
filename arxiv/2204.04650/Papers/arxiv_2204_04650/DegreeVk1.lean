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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Degree of `v_{k-1}` in Extremal Graphs (Section 3.3: Lemma 3.8)

This module formalizes Lemma 3.8 (`lem:degree-vk-1-two`) of Lele Liu, Shengming Hu, and
Changxiang He, *Maximum principal ratio of the signless Laplacian of graphs* (`arXiv:2204.04650`),
showing that for all sufficiently large `n`, the penultimate vertex `v_{k-1}` on a shortest path
from a minimum-entry vertex to a maximum-entry vertex has degree `2`, given `d(v_{k-2}) = 2` and
the subpolynomial upper bound `x_{k-1} < n ^ (-1/6)`.

## Main declarations

- `at_most_one_small_in_C`: at most one vertex `u ∈ C` satisfies `x_u ≤ (1 - x_{k-1}) / 2`.
- `lem_degree_vk_1_eq_two_of_bounds`: for sufficiently large `n`, if `d(v_{k-2}) = 2` and
  `x_{k-1} < n ^ (-1/6)`, then `d(v_{k-1}) = 2`.
-/

public section

open SimpleGraph Matrix Filter
open scoped BigOperators Matrix

namespace Papers.arxiv_2204_04650

/-! ### 1. At Most One Small Entry in `C` -/

/-- In an extremal graph `G` on `n ≥ 6` vertices with shortest path `v : Fin k → Fin n` (`k ≥ 2`)
from a minimum-entry vertex to a maximum-entry vertex, there cannot exist two distinct vertices
`u, w ∈ offPathSet v` with both `x u ≤ (1 - x_{k-1}) / 2` and `x w ≤ (1 - x_{k-1}) / 2`. -/
theorem at_most_one_small_in_C {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ} (hk : 2 ≤ k)
    {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    {u w : Fin n} (hu : u ∈ offPathSet v) (hw : w ∈ offPathSet v) (huw : u ≠ w)
    (hxu : normalizedQVec G hG u ≤ (1 - normalizedQVec G hG (v ⟨k - 2, by omega⟩)) / 2)
    (hxw : normalizedQVec G hG w ≤ (1 - normalizedQVec G hG (v ⟨k - 2, by omega⟩)) / 2) :
    False := by
  classical
  let x := normalizedQVec G hG
  have ⟨_, hkn⟩ := extremal_k_bounds hn hG hmax (by omega) hv hmin hmax_v
  have ⟨hinj, _, _⟩ := (isShortestPath_def G v).mp hv
  have hdeg := lem_auxiliary_results_deg hn hG hmax (by omega) hv hmin hmax_v
  have ⟨hq_gt, _⟩ := lem_auxiliary_results_q hn hG hmax (by omega) hv hmin hmax_v
  have hnb := lem_auxiliary_results_neighborFinset hn hG hmax (by omega) hv hmin hmax_v
  have hnotmem : v ⟨k - 2, by omega⟩ ∉ offPathSet v := by
    rw [mem_offPathSet]; push Not; exact ⟨⟨k - 2, by omega⟩, rfl⟩
  have heig := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
  rw [hmax_v, mul_one, mul_one, hdeg, hnb, Finset.sum_insert hnotmem] at heig
  have hpair_sub : ({u, w} : Finset (Fin n)) ⊆ offPathSet v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard_rest : (offPathSet v \ {u, w}).card = n - k - 2 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, card_offPathSet hinj, Finset.card_pair huw]
  have hsum_rest : ∑ z ∈ offPathSet v \ {u, w}, x z ≤ ((n - k - 2 : ℕ) : ℝ) := by
    calc ∑ z ∈ offPathSet v \ {u, w}, x z
        ≤ ∑ _z ∈ offPathSet v \ {u, w}, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ ↦ normalizedQVec_le_one hG z
      _ = ((n - k - 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_rest]
  have hsum_C : ∑ z ∈ offPathSet v, x z =
      x u + x w + ∑ z ∈ offPathSet v \ {u, w}, x z := by
    rw [← Finset.sum_sdiff hpair_sub, Finset.sum_pair huw, add_comm]
  have hcast1 : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((n - k - 2 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  linarith

/-! ### 2. Neighborhood Decomposition and Pendant Prefix -/

section StructuralHelpers

private lemma neighborFinset_vk1_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {k : ℕ} (hk : 4 ≤ k) {v : Fin k → Fin n} (hv : IsShortestPath G v) :
    G.neighborFinset (v ⟨k - 2, by omega⟩) =
      insert (v ⟨k - 3, by omega⟩)
        (insert (v ⟨k - 1, by omega⟩) (G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v)) ∧
    G.degree (v ⟨k - 2, by omega⟩) =
      (G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v).card + 2 := by
  let S := G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hset : G.neighborFinset (v ⟨k - 2, by omega⟩) =
      insert (v ⟨k - 3, by omega⟩) (insert (v ⟨k - 1, by omega⟩) S) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_inter, S]
    constructor
    · intro hu
      by_cases hmem : u ∈ Finset.univ.image v
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
        have hi_lt : i.val < k := i.isLt
        have hi_ne : i.val ≠ k - 2 := fun h ↦ by
          have : i = ⟨k - 2, by omega⟩ := Fin.ext h
          rw [this] at hu
          exact G.ne_of_adj hu rfl
        have hi_ge : k - 3 ≤ i.val := by
          by_contra hlt
          exact hv.not_adj_of_add_two_le (i := i.val) (j := k - 2) (by omega) (by omega) hu.symm
        by_cases hi1 : i.val = k - 3
        · exact Or.inl (congrArg v (Fin.ext hi1))
        · have hi2 : i.val = k - 1 := by omega
          exact Or.inr (Or.inl (congrArg v (Fin.ext hi2)))
      · refine Or.inr (Or.inr ⟨hu, (mem_offPathSet v u).mpr fun i hi ↦ ?_⟩)
        exact hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    · rintro (rfl | rfl | ⟨hu, _⟩)
      · have h1 := (hadj (k - 3) (by omega)).symm
        simpa only [show k - 3 + 1 = k - 2 by omega] using h1
      · have h1 := hadj (k - 2) (by omega)
        simpa only [show k - 2 + 1 = k - 1 by omega] using h1
      · exact hu
  have hne : v ⟨k - 3, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hnm1 : v ⟨k - 1, by omega⟩ ∉ S := fun h ↦ by
    have := (mem_offPathSet v _).mp (Finset.mem_inter.mp h).2 ⟨k - 1, by omega⟩
    exact this rfl
  have hnm2 : v ⟨k - 3, by omega⟩ ∉ insert (v ⟨k - 1, by omega⟩) S := by
    simp only [Finset.mem_insert, hne, false_or]
    intro h
    have := (mem_offPathSet v _).mp (Finset.mem_inter.mp h).2 ⟨k - 3, by omega⟩
    exact this rfl
  refine ⟨hset, ?_⟩
  calc G.degree (v ⟨k - 2, by omega⟩)
      = (G.neighborFinset (v ⟨k - 2, by omega⟩)).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ = (insert (v ⟨k - 3, by omega⟩) (insert (v ⟨k - 1, by omega⟩) S)).card := by rw [hset]
    _ = S.card + 2 := by
        rw [Finset.card_insert_of_notMem hnm2, Finset.card_insert_of_notMem hnm1]

private lemma pendantPath_prefix_k_sub_one {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ}
    (hk : 4 ≤ k) {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hd_k2 : G.degree (v ⟨k - 3, by omega⟩) = 2) :
    IsPendantPath G (fun i : Fin (k - 1) ↦ v ⟨i.val, by omega⟩) := by
  have hp2 := (isPendantPath_def G _).mp
    (lem_auxiliary_results_pendant hn hG hmax (by omega) hv hmin hmax_v)
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  rw [isPendantPath_def]
  refine ⟨fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val (hinj h)),
    fun i hi ↦ hadj i (by omega), fun _ ↦ hp2.2.2.1 (by omega), fun i hi0 hi ↦ ?_⟩
  by_cases hik : i + 1 < k - 2
  · exact hp2.2.2.2 i hi0 hik
  · have hi_eq : i = k - 3 := by omega
    subst hi_eq
    exact hd_k2

private lemma eig_vk1_gt {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) {k : ℕ} (hk : 4 ≤ k) {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1) :
    1 + ∑ u ∈ G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v, normalizedQVec G hG u <
      (G.signlessLapSpectralRadius -
          ((G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v).card : ℝ) - 2) *
        normalizedQVec G hG (v ⟨k - 2, by omega⟩) := by
  let S := G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v
  have ⟨hinj, _, _⟩ := (isShortestPath_def G v).mp hv
  have ⟨hnb, hdeg⟩ := neighborFinset_vk1_eq hk hv
  have hne : v ⟨k - 3, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hnm1 : v ⟨k - 1, by omega⟩ ∉ S := fun h ↦
    (mem_offPathSet v _).mp (Finset.mem_inter.mp h).2 ⟨k - 1, by omega⟩ rfl
  have hnm2 : v ⟨k - 3, by omega⟩ ∉ insert (v ⟨k - 1, by omega⟩) S := by
    simp only [Finset.mem_insert, hne, false_or]
    intro h
    exact (mem_offPathSet v _).mp (Finset.mem_inter.mp h).2 ⟨k - 3, by omega⟩ rfl
  have heig := normalizedQVec_eig_eq hG (v ⟨k - 2, by omega⟩)
  have hsum : ∑ u ∈ G.neighborFinset (v ⟨k - 2, by omega⟩), normalizedQVec G hG u =
      normalizedQVec G hG (v ⟨k - 3, by omega⟩) + 1 + ∑ u ∈ S, normalizedQVec G hG u := by
    rw [hnb, Finset.sum_insert hnm2, Finset.sum_insert hnm1, hmax_v]
    ring
  rw [hsum, hdeg] at heig
  have hxpos : 0 < normalizedQVec G hG (v ⟨k - 3, by omega⟩) := normalizedQVec_pos hG _
  push_cast at heig
  linarith

end StructuralHelpers

/-! ### 3. Edge-Deletion Graph `G⁻` and Rayleigh Bound (Cases 1 and 2a) -/

section DeleteEdgesFromVk1

/-- Graph obtained from `G` by deleting all edges between `u₀` and vertices in `S`. -/
private def deleteFromSet {n : ℕ} (G : SimpleGraph (Fin n)) (u₀ : Fin n) (S : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ ¬ ((a = u₀ ∧ b ∈ S) ∨ (b = u₀ ∧ a ∈ S))
  symm := ⟨fun _ _ ⟨hab, hnot⟩ ↦ ⟨hab.symm, fun h ↦ hnot h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

private lemma deleteFromSet_adj {n : ℕ} {G : SimpleGraph (Fin n)} {u₀ : Fin n}
    {S : Finset (Fin n)} {a b : Fin n} :
    (deleteFromSet G u₀ S).Adj a b ↔
      G.Adj a b ∧ ¬ ((a = u₀ ∧ b ∈ S) ∨ (b = u₀ ∧ a ∈ S)) :=
  Iff.rfl

private lemma deleteFromSet_le {n : ℕ} (G : SimpleGraph (Fin n)) (u₀ : Fin n)
    (S : Finset (Fin n)) : deleteFromSet G u₀ S ≤ G :=
  fun _ _ h ↦ h.1

private lemma deleteFromSet_connected {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ}
    (hk : 4 ≤ k) {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    {S : Finset (Fin n)} (hS : S ⊆ offPathSet v) :
    (deleteFromSet G (v ⟨k - 2, by omega⟩) S).Connected := by
  classical
  let H := deleteFromSet G (v ⟨k - 2, by omega⟩) S
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hnb := lem_auxiliary_results_neighborFinset hn hG hmax (by omega) hv hmin hmax_v
  have hv_notS : ∀ i : Fin k, v i ∉ S := fun i hi ↦
    (mem_offPathSet v _).mp (hS hi) i rfl
  have hadj_path : ∀ (i : ℕ) (hi : i + 1 < k), H.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) := by
    intro i hi
    refine ⟨hadj i hi, ?_⟩
    rintro (⟨_, h2⟩ | ⟨_, h2⟩)
    · exact hv_notS ⟨i + 1, hi⟩ h2
    · exact hv_notS ⟨i, by omega⟩ h2
  have hreach_vk : ∀ u : Fin n, H.Reachable u (v ⟨k - 1, by omega⟩) := by
    intro u
    by_cases hmem : u ∈ Finset.univ.image v
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      exact (pathWalkSuffix hadj_path i.val i.isLt).reachable
    · have huC : u ∈ offPathSet v := (mem_offPathSet v u).mpr fun i hi ↦
        hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      have hu_adj : G.Adj u (v ⟨k - 1, by omega⟩) :=
        ((SimpleGraph.mem_neighborFinset G _ _).mp
          (by rw [hnb]; exact Finset.mem_insert_of_mem huC)).symm
      have hne : v ⟨k - 1, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (hinj h); dsimp at this; omega
      have hH_adj : H.Adj u (v ⟨k - 1, by omega⟩) := by
        refine ⟨hu_adj, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact hv_notS ⟨k - 1, by omega⟩ h2
        · exact hne h1
      exact hH_adj.reachable
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun a b ↦ (hreach_vk a).trans (hreach_vk b).symm⟩

private lemma deleteFromSet_pendantPath {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ}
    (hk : 4 ≤ k) {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hd_k2 : G.degree (v ⟨k - 3, by omega⟩) = 2)
    {u₀ : Fin n} (hu₀ : u₀ = v ⟨k - 2, by omega⟩)
    {S : Finset (Fin n)} (hS : S = G.neighborFinset u₀ ∩ offPathSet v)
    [DecidableRel (deleteFromSet G u₀ S).Adj] :
    IsPendantPath (deleteFromSet G u₀ S) v := by
  subst hu₀; subst hS
  let S := G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v
  let H := deleteFromSet G (v ⟨k - 2, by omega⟩) S
  have hp1 := (isPendantPath_def G _).mp
    (pendantPath_prefix_k_sub_one hn hG hmax hk hv hmin hmax_v hd_k2)
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hv_notS : ∀ i : Fin k, v i ∉ S := fun i hi ↦
    (mem_offPathSet v _).mp (Finset.mem_inter.mp hi).2 i rfl
  have hnb_eq_of_lt : ∀ (i : ℕ) (hi : i < k - 2),
      H.neighborFinset (v ⟨i, by omega⟩) = G.neighborFinset (v ⟨i, by omega⟩) := by
    intro i hi
    ext u
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, deleteFromSet_adj]
    refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · have := congrArg Fin.val (hinj h1); dsimp at this; omega
    · exact hv_notS ⟨i, by omega⟩ h2
  have hdeg_eq_of_lt : ∀ (i : ℕ) (hi : i < k - 2),
      H.degree (v ⟨i, by omega⟩) = G.degree (v ⟨i, by omega⟩) := fun i hi ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnb_eq_of_lt i hi]
  rw [isPendantPath_def]
  refine ⟨hinj, fun i hi ↦ ?_, fun _ ↦ ?_, fun i hi0 hi ↦ ?_⟩
  · refine ⟨hadj i hi, ?_⟩
    rintro (⟨_, h2⟩ | ⟨_, h2⟩)
    · exact hv_notS ⟨i + 1, hi⟩ h2
    · exact hv_notS ⟨i, by omega⟩ h2
  · rw [hdeg_eq_of_lt 0 (by omega)]
    exact hp1.2.2.1 (by omega)
  · by_cases hik : i < k - 2
    · rw [hdeg_eq_of_lt i hik]
      exact hp1.2.2.2 i hi0 (by omega)
    · have hi_eq : i = k - 2 := by omega
      subst hi_eq
      have ⟨hnb_vk1, _⟩ := neighborFinset_vk1_eq hk hv
      have hnb_H : H.neighborFinset (v ⟨k - 2, by omega⟩) =
          {v ⟨k - 3, by omega⟩, v ⟨k - 1, by omega⟩} := by
        ext u
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          deleteFromSet_adj]
        constructor
        · rintro ⟨hu, hnot⟩
          have hu' : u ∈ insert (v ⟨k - 3, by omega⟩) (insert (v ⟨k - 1, by omega⟩) S) := by
            rw [← hnb_vk1]
            exact (SimpleGraph.mem_neighborFinset G _ _).mpr hu
          rcases Finset.mem_insert.mp hu' with rfl | hrest
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hrest with rfl | huS
            · exact Or.inr rfl
            · exact absurd (Or.inl ⟨rfl, huS⟩) hnot
        · rintro (rfl | rfl)
          · have h1 := (hadj (k - 3) (by omega)).symm
            simp only [show k - 3 + 1 = k - 2 by omega] at h1
            refine ⟨h1, ?_⟩
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact hv_notS ⟨k - 3, by omega⟩ h2
            · have := congrArg Fin.val (hinj h1); dsimp at this; omega
          · have h1 := hadj (k - 2) (by omega)
            simp only [show k - 2 + 1 = k - 1 by omega] at h1
            refine ⟨h1, ?_⟩
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact hv_notS ⟨k - 1, by omega⟩ h2
            · have := congrArg Fin.val (hinj h1); dsimp at this; omega
      have hne : v ⟨k - 3, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (hinj h); dsimp at this; omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_H, Finset.card_pair hne]

private lemma deleteFromSet_rayleigh_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) {u₀ : Fin n} {S : Finset (Fin n)}
    (hu₀ : u₀ ∉ S) (hS_nb : S ⊆ G.neighborFinset u₀)
    [DecidableRel (deleteFromSet G u₀ S).Adj] :
    (G.signlessLapSpectralRadius - (deleteFromSet G u₀ S).signlessLapSpectralRadius) *
        (normalizedQVec G hG ⬝ᵥ normalizedQVec G hG) ≤
      (S.card : ℝ) * (1 + normalizedQVec G hG u₀) ^ 2 := by
  let H := deleteFromSet G u₀ S
  let x := normalizedQVec G hG
  have hle : H ≤ G := deleteFromSet_le G u₀ S
  have hdiff := dotProduct_signlessLapMatrix_sub_of_le hle x
  have hsum_eq :
      (∑ i : Fin n, ∑ j : Fin n,
          if G.Adj i j ∧ ¬ H.Adj i j then (x i + x j) ^ 2 else 0) =
        2 * ∑ u ∈ S, (x u₀ + x u) ^ 2 := by
    have hcond : ∀ i j : Fin n,
        (G.Adj i j ∧ ¬ H.Adj i j) ↔ (i = u₀ ∧ j ∈ S) ∨ (j = u₀ ∧ i ∈ S) := by
      intro i j
      simp only [H, deleteFromSet_adj, not_and, not_not]
      constructor
      · exact fun ⟨h1, h2⟩ ↦ h2 h1
      · rintro (⟨rfl, hj⟩ | ⟨rfl, hi⟩)
        · exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mp (hS_nb hj),
            fun _ ↦ Or.inl ⟨rfl, hj⟩⟩
        · exact ⟨((SimpleGraph.mem_neighborFinset G _ _).mp (hS_nb hi)).symm,
            fun _ ↦ Or.inr ⟨rfl, hi⟩⟩
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, if G.Adj i j ∧ ¬ H.Adj i j then (x i + x j) ^ 2 else 0) =
          (if i = u₀ then ∑ u ∈ S, (x u₀ + x u) ^ 2 else 0) +
            (if i ∈ S then (x u₀ + x i) ^ 2 else 0) := by
      intro i
      by_cases hi0 : i = u₀
      · rcases hi0 with rfl
        simp only [↓reduceIte, hu₀, add_zero]
        have hterm : ∀ j : Fin n,
            (if G.Adj i j ∧ ¬ H.Adj i j then (x i + x j) ^ 2 else 0) =
              if j ∈ S then (x i + x j) ^ 2 else 0 := by
          intro j
          by_cases hj : j ∈ S
          · have hc : G.Adj i j ∧ ¬ H.Adj i j := (hcond i j).mpr (Or.inl ⟨rfl, hj⟩)
            simp [hc, hj]
          · have hc : ¬ (G.Adj i j ∧ ¬ H.Adj i j) := by
              rw [hcond]; rintro (⟨_, h⟩ | ⟨_, h⟩)
              · exact hj h
              · exact hu₀ h
            simp [hc, hj]
        simp_rw [hterm]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      · by_cases hiS : i ∈ S
        · simp only [hi0, ↓reduceIte, hiS, zero_add]
          rw [Finset.sum_eq_single u₀]
          · have hc : G.Adj i u₀ ∧ ¬ H.Adj i u₀ := (hcond i u₀).mpr (Or.inr ⟨rfl, hiS⟩)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
            ring
          · intro j _ hju
            have hc : ¬ (G.Adj i j ∧ ¬ H.Adj i j) := by
              rw [hcond]; rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact hi0 h
              · exact hju h
            simp [hc]
          · intro h; exact absurd (Finset.mem_univ u₀) h
        · simp only [hi0, hiS, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hc : ¬ (G.Adj i j ∧ ¬ H.Adj i j) := by
            rw [hcond]; rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact hi0 h
            · exact hiS h
          simp [hc]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem,
      Finset.univ_inter]
    ring
  rw [hsum_eq] at hdiff
  have hQ_G : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) = G.signlessLapSpectralRadius * (x ⬝ᵥ x) := by
    rw [signlessLapMatrix_mulVec_normalizedQVec hG, dotProduct_smul, smul_eq_mul]
  have hQ_H : x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) ≤ H.signlessLapSpectralRadius * (x ⬝ᵥ x) :=
    H.signlessLapSpectralRadius_dotProduct_mulVec_le x
  have hsum_le : ∑ u ∈ S, (x u₀ + x u) ^ 2 ≤ (S.card : ℝ) * (1 + x u₀) ^ 2 := by
    calc ∑ u ∈ S, (x u₀ + x u) ^ 2
        ≤ ∑ _u ∈ S, (1 + x u₀) ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have h1 : 0 ≤ x u₀ + x u := by
            linarith [normalizedQVec_pos hG u₀, normalizedQVec_pos hG u]
          have h2 : x u₀ + x u ≤ 1 + x u₀ := by linarith [normalizedQVec_le_one hG u]
          nlinarith only [h1, h2]
      _ = (S.card : ℝ) * (1 + x u₀) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith only [hdiff, hQ_G, hQ_H, hsum_le]

private lemma rpow_sixth_lt_div_1000 {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hL_pos : 0 < Real.log (n : ℝ)) (hq_lb : (n : ℝ) / Real.log (n : ℝ) < q)
    (hlog_rpow : Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 6) < 1 / 1000) :
    (n : ℝ) ^ ((1 : ℝ) / 6) < (1 / 1000) * q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn_pos _
  have h56_pos : 0 < (n : ℝ) ^ ((5 : ℝ) / 6) := Real.rpow_pos_of_pos hn_pos _
  have hr_le : (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (n : ℝ) ^ ((5 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hr_mul : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((5 : ℝ) / 6) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hlog_56 : Real.log (n : ℝ) / (n : ℝ) ^ ((5 : ℝ) / 6) < 1 / 1000 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hL_pos.le hr_pos hr_le) hlog_rpow
  have hlog_mul : Real.log (n : ℝ) < (1 / 1000) * (n : ℝ) ^ ((5 : ℝ) / 6) :=
    (div_lt_iff₀ h56_pos).mp hlog_56
  have hr_log : (n : ℝ) ^ ((1 : ℝ) / 6) * Real.log (n : ℝ) < (1 / 1000) * (n : ℝ) := by
    calc (n : ℝ) ^ ((1 : ℝ) / 6) * Real.log (n : ℝ)
        < (n : ℝ) ^ ((1 : ℝ) / 6) * ((1 / 1000) * (n : ℝ) ^ ((5 : ℝ) / 6)) :=
          mul_lt_mul_of_pos_left hlog_mul hr_pos
      _ = (1 / 1000) * ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((5 : ℝ) / 6)) := by ring
      _ = (1 / 1000) * (n : ℝ) := by rw [hr_mul]
  have h1 : (n : ℝ) ^ ((1 : ℝ) / 6) < (1 / 1000) * ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [mul_div_assoc', lt_div_iff₀ hL_pos]
    linarith only [hr_log]
  linarith only [h1, hq_lb]

/-- Shared contradiction for Case 1 (`2 ≤ |S|`) and Case 2a (`|S| = 1`, `x_w > (1 - x_{k-1})/2`).
-/
private lemma case_deletion_contradiction {n : ℕ} (hn : 10 ^ 12 ≤ n)
    {G G_minus : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel G_minus.Adj]
    (hG : G.Connected) (hG_minus : G_minus.Connected) (hmax : IsMaxPrincipalRatio G hG)
    {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hp_G : IsPendantPath G (fun i : Fin (k - 1) ↦ v ⟨i.val, by omega⟩))
    (hp_minus : IsPendantPath G_minus v)
    (hL_pos : 0 < Real.log (n : ℝ))
    (hq_big : (1000 : ℝ) < G.signlessLapSpectralRadius)
    (hq_lb : (n : ℝ) / Real.log (n : ℝ) < G.signlessLapSpectralRadius)
    (hlog_rpow : Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 6) < 1 / 1000)
    (hrpow_le : (n : ℝ) ^ (-(1 : ℝ) / 6) ≤ 1 / 100)
    (hq_diff : G.signlessLapSpectralRadius - G_minus.signlessLapSpectralRadius <
      5 * (n : ℝ) ^ (-(1 : ℝ) / 6))
    (hxk1_lb : 3 / (2 * G.signlessLapSpectralRadius) <
      normalizedQVec G hG (v ⟨k - 2, by omega⟩)) :
    False := by
  let q := G.signlessLapSpectralRadius
  let qm := G_minus.signlessLapSpectralRadius
  let xk1 := normalizedQVec G hG (v ⟨k - 2, by omega⟩)
  let r := (n : ℝ) ^ ((1 : ℝ) / 6)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  have hr_inv : r⁻¹ = (n : ℝ) ^ (-(1 : ℝ) / 6) := by
    rw [neg_div, Real.rpow_neg hn_pos.le]
  have hqm_gt : q - 1 < qm := by linarith only [hq_diff, hrpow_le]
  have hqm4 : 4 < qm := by linarith only [hqm_gt, hq_big]
  have hq4 : 4 < q := by linarith only [hq_big]
  -- Step 1: Upper bound on γ(G) and lower bound on γ(G⁻)
  have hγG_eq : principalRatio G hG = USeq q (k - 2) / xk1 :=
    lem_gamma_eq_of_pendantPath hG hq4 (by omega) hv hmin (j := k - 1) (by omega) (by omega) hp_G
  have hγG_lt : principalRatio G hG < (q - 1) * (q - 2 - q⁻¹) ^ (k - 3) / xk1 := by
    rw [hγG_eq]
    have hU := (lem_bound_Ui_strict hq4 (j := k - 1) (by omega)).2
    have h1 : k - 1 - 1 = k - 2 := by omega
    have h2 : k - 1 - 2 = k - 3 := by omega
    rw [h1, h2] at hU
    exact div_lt_div_of_pos_right hU (normalizedQVec_pos hG _)
  have hγm_ge : (qm - 1) * (qm - 2 - (qm - 3)⁻¹) * (qm - 2 - (qm - 3)⁻¹) ^ (k - 3) ≤
      principalRatio G_minus hG_minus := by
    have h1 := pendantPath_principalRatio_ge_USeq hG_minus hqm4 (by omega) hp_minus
    have h2 := (lem_bound_Ui hqm4 (j := k) (by omega)).1
    have hsplit : k - 2 = (k - 3) + 1 := by omega
    calc (qm - 1) * (qm - 2 - (qm - 3)⁻¹) * (qm - 2 - (qm - 3)⁻¹) ^ (k - 3)
        = (qm - 1) * (qm - 2 - (qm - 3)⁻¹) ^ (k - 2) := by rw [hsplit, pow_succ']; ring
      _ ≤ USeq qm (k - 1) := h2
      _ ≤ principalRatio G_minus hG_minus := h1
  -- Step 2: Compare bases (qm - 2 - (qm - 3)⁻¹) / (q - 2 - q⁻¹) ≥ 1 - 6 / (r * q)
  have hr_lt_q : r < (1 / 1000) * q :=
    rpow_sixth_lt_div_1000 (by omega) hL_pos hq_lb hlog_rpow
  have h2r_lt : 2 * r < qm - 3 := by linarith only [hr_lt_q, hqm_gt, hq_big]
  have hinv_qm3 : (qm - 3)⁻¹ < (1 / 2) * r⁻¹ := by
    have h1 : (qm - 3)⁻¹ < (2 * r)⁻¹ := inv_strictAnti₀ (by positivity) h2r_lt
    have h2 : (2 * r)⁻¹ = (1 / 2) * r⁻¹ := by field_simp [hr_pos.ne']
    linarith only [h1, h2]
  have hbase_q_pos : 0 < q - 2 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hq_big])
    linarith only [this, hq_big]
  have hbase_q_ge : (11 / 12) * q ≤ q - 2 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hq_big])
    linarith only [this, hq_big]
  have hbase_ratio : 1 - 6 / (r * q) ≤ (qm - 2 - (qm - 3)⁻¹) / (q - 2 - q⁻¹) := by
    rw [le_div_iff₀ hbase_q_pos]
    have hq_inv_pos : 0 < q⁻¹ := inv_pos.mpr (by linarith only [hq_big])
    have hdiff_bases : (q - 2 - q⁻¹) - (qm - 2 - (qm - 3)⁻¹) < (11 / 2) * r⁻¹ := by
      linarith only [hq_diff, hr_inv, hinv_qm3, hq_inv_pos]
    have hprod : (11 / 2) * r⁻¹ ≤ (6 / (r * q)) * (q - 2 - q⁻¹) := by
      have h1 : (6 / (r * q)) * ((11 / 12) * q) ≤ (6 / (r * q)) * (q - 2 - q⁻¹) :=
        mul_le_mul_of_nonneg_left hbase_q_ge
          (div_nonneg (by norm_num) (mul_pos hr_pos (by linarith only [hq_big])).le)
      have h2 : (6 / (r * q)) * ((11 / 12) * q) = (11 / 2) * r⁻¹ := by
        field_simp [hr_pos.ne', (show q ≠ 0 by linarith only [hq_big])]
        ring
      linarith only [h1, h2]
    linarith only [hdiff_bases, hprod]
  -- Step 3: Bernoulli lower bound on the (k - 3)-th power
  have h6rq_lt : 6 / (r * q) < 1 := by
    rw [div_lt_one (mul_pos hr_pos (by linarith only [hq_big]))]
    have hr_ge100 : (100 : ℝ) ≤ r := by
      have hle : r⁻¹ ≤ (100 : ℝ)⁻¹ := by linarith only [hr_inv, hrpow_le]
      simpa using inv_anti₀ (inv_pos.mpr hr_pos) hle
    nlinarith only [hr_ge100, hq_big]
  have hpow_ge : 9 / 10 < ((qm - 2 - (qm - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) := by
    have h1 : (1 - 6 / (r * q)) ^ (k - 3) ≤ ((qm - 2 - (qm - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) :=
      pow_le_pow_left₀ (by linarith only [h6rq_lt]) hbase_ratio _
    have hbern : 1 + ((k - 3 : ℕ) : ℝ) * (-(6 / (r * q))) ≤ (1 + (-(6 / (r * q)))) ^ (k - 3) :=
      one_add_mul_le_pow (by linarith only [h6rq_lt]) (k - 3)
    have hterm_lt : ((k - 3 : ℕ) : ℝ) * (6 / (r * q)) < 1 / 10 := by
      have hk_le : ((k - 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k - 3 ≤ n)
      have h2 : ((k - 3 : ℕ) : ℝ) * (6 / (r * q)) ≤ (n : ℝ) * (6 / (r * q)) :=
        mul_le_mul_of_nonneg_right hk_le
          (div_nonneg (by norm_num) (mul_pos hr_pos (by linarith only [hq_big])).le)
      have h3 : (n : ℝ) * (6 / (r * q)) < 6 * (Real.log (n : ℝ) / r) := by
        have hq_mul : (n : ℝ) < q * Real.log (n : ℝ) := (div_lt_iff₀ hL_pos).mp hq_lb
        have hpos : 0 < r * q := mul_pos hr_pos (by linarith only [hq_big])
        rw [show (n : ℝ) * (6 / (r * q)) = 6 * (n : ℝ) / (r * q) by ring,
          show 6 * (Real.log (n : ℝ) / r) = 6 * Real.log (n : ℝ) / r by ring,
          div_lt_div_iff₀ hpos hr_pos]
        nlinarith only [hq_mul, hr_pos]
      linarith only [h2, h3, hlog_rpow]
    have heq_sub : 1 + (-(6 / (r * q))) = 1 - 6 / (r * q) := by ring
    rw [heq_sub] at hbern
    linarith only [h1, hbern, hterm_lt]
  -- Step 4: Prefactor > 6 / 5
  have hpref : (6 / 5 : ℝ) < (qm - 1) * (qm - 2 - (qm - 3)⁻¹) * xk1 / (q - 1) := by
    rw [lt_div_iff₀ (by linarith only [hq_big] : (0 : ℝ) < q - 1)]
    have hqm_inv : (qm - 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hqm4])
    have h1 : (q - 2) * (q - 4) < (qm - 1) * (qm - 2 - (qm - 3)⁻¹) := by
      have ha : q - 2 < qm - 1 := by linarith only [hqm_gt]
      have hb : q - 4 < qm - 2 - (qm - 3)⁻¹ := by linarith only [hqm_gt, hqm_inv]
      exact mul_lt_mul'' ha hb (by linarith only [hq_big]) (by linarith only [hq_big])
    have h2 : (q - 2) * (q - 4) * (3 / (2 * q)) < (qm - 1) * (qm - 2 - (qm - 3)⁻¹) * xk1 :=
      mul_lt_mul'' h1 hxk1_lb (mul_nonneg (by linarith only [hq_big]) (by linarith only [hq_big]))
        (div_nonneg (by norm_num) (by linarith only [hq_big]))
    have h3 : (6 / 5) * (q - 1) < (q - 2) * (q - 4) * (3 / (2 * q)) := by
      rw [show (q - 2) * (q - 4) * (3 / (2 * q)) = 3 * (q - 2) * (q - 4) / (2 * q) by ring,
        lt_div_iff₀ (by linarith only [hq_big] : (0 : ℝ) < 2 * q)]
      nlinarith only [hq_big]
    linarith only [h2, h3]
  -- Step 5: Combine to get γ(G) < γ(G⁻), contradicting maximality of G
  have hprod_gt : 1 < ((qm - 1) * (qm - 2 - (qm - 3)⁻¹) * xk1 / (q - 1)) *
      ((qm - 2 - (qm - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) := by
    linarith only [mul_lt_mul'' hpref hpow_ge (by norm_num) (by norm_num)]
  have hden_pos : 0 < (q - 1) * (q - 2 - q⁻¹) ^ (k - 3) / xk1 :=
    div_pos (mul_pos (by linarith only [hq_big]) (pow_pos hbase_q_pos _))
      (normalizedQVec_pos hG _)
  have h1 := mul_lt_mul_of_pos_right hprod_gt hden_pos
  rw [one_mul] at h1
  have heq : ((qm - 1) * (qm - 2 - (qm - 3)⁻¹) * xk1 / (q - 1)) *
        ((qm - 2 - (qm - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) *
        ((q - 1) * (q - 2 - q⁻¹) ^ (k - 3) / xk1) =
      (qm - 1) * (qm - 2 - (qm - 3)⁻¹) * (qm - 2 - (qm - 3)⁻¹) ^ (k - 3) := by
    have hq1_ne : q - 1 ≠ 0 := by linarith only [hq_big]
    have hpow_ne : (q - 2 - q⁻¹) ^ (k - 3) ≠ 0 := (pow_pos hbase_q_pos (k - 3)).ne'
    have hxk1_ne : xk1 ≠ 0 := (normalizedQVec_pos hG _).ne'
    rw [div_pow]
    calc _ = ((qm - 1) * (qm - 2 - (qm - 3)⁻¹) * (qm - 2 - (qm - 3)⁻¹) ^ (k - 3)) *
          ((q - 1) / (q - 1)) * ((q - 2 - q⁻¹) ^ (k - 3) / (q - 2 - q⁻¹) ^ (k - 3)) *
          (xk1 / xk1) := by ring
      _ = _ := by rw [div_self hq1_ne, div_self hpow_ne, div_self hxk1_ne]; ring
  have hle := (isMaxPrincipalRatio_def G hG).mp hmax G_minus hG_minus
  linarith only [hγG_lt, hγm_ge, h1, heq, hle]

end DeleteEdgesFromVk1

/-! ### 4. Case 2b: `|S| = 1`, `S = {w}`, and `x_w ≤ (1 - x_{k-1}) / 2` -/

section Case2b

private lemma exists_nonadj_in_C {n : ℕ} (hn : 6 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) {k : ℕ}
    (hk : 4 ≤ k) {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hd_k2 : G.degree (v ⟨k - 3, by omega⟩) = 2)
    {w : Fin n} (hS : G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v = {w})
    (hxw : normalizedQVec G hG w ≤ (1 - normalizedQVec G hG (v ⟨k - 2, by omega⟩)) / 2) :
    ∃ z ∈ offPathSet v, z ≠ w ∧ ¬ G.Adj w z := by
  by_contra hno
  push Not at hno
  let x := normalizedQVec G hG
  let q := G.signlessLapSpectralRadius
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have ⟨_, hkn⟩ := extremal_k_bounds hn hG hmax (by omega) hv hmin hmax_v
  have hnb_vk := lem_auxiliary_results_neighborFinset hn hG hmax (by omega) hv hmin hmax_v
  have hdeg_vk := lem_auxiliary_results_deg hn hG hmax (by omega) hv hmin hmax_v
  have ⟨hq_gt, _⟩ := lem_auxiliary_results_q hn hG hmax (by omega) hv hmin hmax_v
  have hw_mem_inter : w ∈ G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v := by
    rw [hS]; exact Finset.mem_singleton_self w
  have hw_adj_vk1 : G.Adj (v ⟨k - 2, by omega⟩) w :=
    (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw_mem_inter).1
  have hwC : w ∈ offPathSet v := (Finset.mem_inter.mp hw_mem_inter).2
  have hw_adj_vk : G.Adj w (v ⟨k - 1, by omega⟩) :=
    ((SimpleGraph.mem_neighborFinset G _ _).mp
      (by rw [hnb_vk]; exact Finset.mem_insert_of_mem hwC)).symm
  -- v_{k-2} has degree 2, so its only neighbors are v_{k-3} and v_{k-1}
  have hnot_adj_vk2 : ¬ G.Adj (v ⟨k - 3, by omega⟩) w := by
    have hsub : ({v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩} : Finset (Fin n)) ⊆
        G.neighborFinset (v ⟨k - 3, by omega⟩) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr
          (by simpa only [show k - 4 + 1 = k - 3 by omega] using (hadj (k - 4) (by omega)).symm)
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr
          (by simpa only [show k - 3 + 1 = k - 2 by omega] using hadj (k - 3) (by omega))
    have hne : v ⟨k - 4, by omega⟩ ≠ v ⟨k - 2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (hinj h); dsimp at this; omega
    have hnb_k2 : G.neighborFinset (v ⟨k - 3, by omega⟩) =
        {v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩} := by
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [SimpleGraph.card_neighborFinset_eq_degree, hd_k2, Finset.card_pair hne]
    intro hadjw
    have hmem : w ∈ ({v ⟨k - 4, by omega⟩, v ⟨k - 2, by omega⟩} : Finset (Fin n)) := by
      rw [← hnb_k2]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hadjw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact (mem_offPathSet v w).mp hwC ⟨k - 4, by omega⟩ h1.symm
    · exact (mem_offPathSet v w).mp hwC ⟨k - 2, by omega⟩ h2.symm
  -- Exact neighborhood of w
  have hnb_w : G.neighborFinset w =
      insert (v ⟨k - 2, by omega⟩) (insert (v ⟨k - 1, by omega⟩) ((offPathSet v).erase w)) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hu
      by_cases hmem : u ∈ Finset.univ.image v
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
        have hi_lt : i.val < k := i.isLt
        by_cases h1 : i.val + 3 < k
        · exact absurd hu.symm (hv.not_adj_of_adj_last h1 hw_adj_vk)
        · by_cases h2 : i.val = k - 3
          · have : i = ⟨k - 3, by omega⟩ := Fin.ext h2
            rw [this] at hu
            exact absurd hu.symm hnot_adj_vk2
          · by_cases h3 : i.val = k - 2
            · exact Or.inl (congrArg v (Fin.ext h3))
            · have h4 : i.val = k - 1 := by omega
              exact Or.inr (Or.inl (congrArg v (Fin.ext h4)))
      · have huC : u ∈ offPathSet v := (mem_offPathSet v u).mpr fun i hi ↦
          hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        exact Or.inr (Or.inr ⟨G.ne_of_adj hu.symm, huC⟩)
    · rintro (rfl | rfl | ⟨hne, huC⟩)
      · exact hw_adj_vk1.symm
      · exact hw_adj_vk
      · exact hno u huC hne
  have hvk_ne_vk1 : v ⟨k - 2, by omega⟩ ≠ v ⟨k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hnm_vk : v ⟨k - 1, by omega⟩ ∉ (offPathSet v).erase w := fun h ↦
    (mem_offPathSet v _).mp (Finset.mem_erase.mp h).2 ⟨k - 1, by omega⟩ rfl
  have hnm_vk1 : v ⟨k - 2, by omega⟩ ∉
      insert (v ⟨k - 1, by omega⟩) ((offPathSet v).erase w) := by
    simp only [Finset.mem_insert, hvk_ne_vk1, false_or]
    intro h
    exact (mem_offPathSet v _).mp (Finset.mem_erase.mp h).2 ⟨k - 2, by omega⟩ rfl
  have hdeg_w : G.degree w = n - k + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_w, Finset.card_insert_of_notMem hnm_vk1,
      Finset.card_insert_of_notMem hnm_vk, Finset.card_erase_of_mem hwC, card_offPathSet hinj]
    omega
  -- Compare eigenvalue equations of w and v_k
  have heig_w := normalizedQVec_eig_eq hG w
  rw [hdeg_w, hnb_w, Finset.sum_insert hnm_vk1, Finset.sum_insert hnm_vk] at heig_w
  have heig_vk := normalizedQVec_eig_eq hG (v ⟨k - 1, by omega⟩)
  have hnm_vk1_C : v ⟨k - 2, by omega⟩ ∉ offPathSet v := fun h ↦
    (mem_offPathSet v _).mp h ⟨k - 2, by omega⟩ rfl
  rw [hdeg_vk, hnb_vk, Finset.sum_insert hnm_vk1_C, ← Finset.add_sum_erase _ _ hwC] at heig_vk
  have hdiff : (q - ((n - k : ℕ) : ℝ)) * (x w - x (v ⟨k - 1, by omega⟩)) = 0 := by
    have hcast : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
    change q * x w = ((n - k + 1 : ℕ) : ℝ) * x w +
      (x (v ⟨k - 2, by omega⟩) + (x (v ⟨k - 1, by omega⟩) + ∑ u ∈ (offPathSet v).erase w, x u))
      at heig_w
    change q * x (v ⟨k - 1, by omega⟩) = ((n - k + 1 : ℕ) : ℝ) * x (v ⟨k - 1, by omega⟩) +
      (x (v ⟨k - 2, by omega⟩) + (x w + ∑ u ∈ (offPathSet v).erase w, x u)) at heig_vk
    rw [hcast] at heig_w heig_vk
    linarith
  have hcoef_pos : 0 < q - ((n - k : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    linarith
  have hxw_eq : x w = x (v ⟨k - 1, by omega⟩) := by
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact absurd h1 hcoef_pos.ne'
    · linarith
  have hxk1_pos : 0 < x (v ⟨k - 2, by omega⟩) := normalizedQVec_pos hG _
  have hxv1 : x (v ⟨k - 1, by omega⟩) = 1 := hmax_v
  linarith

private lemma case2b_contradiction {n : ℕ} (hn : 10 ^ 12 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG)
    {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) {v : Fin k → Fin n} (hv : IsShortestPath G v)
    (hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
      @minEntry _ _ hG.nonempty (normalizedQVec G hG))
    (hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
    (hd_k2 : G.degree (v ⟨k - 3, by omega⟩) = 2)
    (hxk1_lt : normalizedQVec G hG (v ⟨k - 2, by omega⟩) < 1 / 100)
    (hL_pos : 0 < Real.log (n : ℝ))
    (hq_big : (1000 : ℝ) < G.signlessLapSpectralRadius)
    (hq_lb : (n : ℝ) / Real.log (n : ℝ) < G.signlessLapSpectralRadius)
    (hlog2_div : Real.log (n : ℝ) ^ 2 / (n : ℝ) < 1 / 100)
    {w : Fin n} (hS : G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v = {w})
    (hxw : normalizedQVec G hG w ≤ (1 - normalizedQVec G hG (v ⟨k - 2, by omega⟩)) / 2) :
    False := by
  classical
  let x := normalizedQVec G hG
  let q := G.signlessLapSpectralRadius
  let vk1 := v ⟨k - 2, by omega⟩
  have hq4 : 4 < q := by linarith
  have hw_inter : w ∈ G.neighborFinset vk1 ∩ offPathSet v := by
    rw [hS]; exact Finset.mem_singleton_self w
  have hw_adj_vk1 : G.Adj vk1 w := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_inter.mp hw_inter).1
  have hwC : w ∈ offPathSet v := (Finset.mem_inter.mp hw_inter).2
  have hS_sub : ({w} : Finset (Fin n)) ⊆ offPathSet v := Finset.singleton_subset_iff.mpr hwC
  -- Find non-neighbor z of w in C \ {w}
  obtain ⟨z, hzC, hzw, hnadj_wz⟩ := exists_nonadj_in_C (by omega) hG hmax hk hv hmin hmax_v hd_k2
    hS hxw
  have hxz_gt : (1 - x vk1) / 2 < x z := by
    by_contra hle
    push Not at hle
    exact at_most_one_small_in_C (by omega) hG hmax (by omega) hv hmin hmax_v hzC hwC hzw hle hxw
  -- Construct G_0 = G - {v_{k-1} w} and G_tilde = G_0 + {w z}
  let G_0 : SimpleGraph (Fin n) := deleteFromSet G vk1 {w}
  let G_tilde : SimpleGraph (Fin n) := G_0 ⊔ SimpleGraph.fromEdgeSet {s(w, z)}
  have hG_0_conn : G_0.Connected :=
    deleteFromSet_connected (by omega) hG hmax hk hv hmin hmax_v hS_sub
  have hG_tilde_conn : G_tilde.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ⟨fun a b ↦ (hG_0_conn a b).mono le_sup_left⟩
  -- Check IsPendantPath G_tilde v
  have hp_0 : IsPendantPath G_0 v :=
    deleteFromSet_pendantPath (by omega) hG hmax hk hv hmin hmax_v hd_k2 rfl hS.symm
  have hp_tilde : IsPendantPath G_tilde v := by
    have hp0' := (isPendantPath_def G_0 v).mp hp_0
    have hnb_eq : ∀ i : Fin k, G_tilde.neighborFinset (v i) = G_0.neighborFinset (v i) := by
      intro i
      ext u
      simp only [SimpleGraph.mem_neighborFinset, G_tilde, SimpleGraph.sup_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk]
      have hvi_ne_w : v i ≠ w := (mem_offPathSet v w).mp hwC i
      have hvi_ne_z : v i ≠ z := (mem_offPathSet v z).mp hzC i
      tauto
    have hdeg_eq : ∀ i : Fin k, G_tilde.degree (v i) = G_0.degree (v i) := by
      intro i
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        hnb_eq i]
    rw [isPendantPath_def]
    refine ⟨hp0'.1, fun i hi ↦ Or.inl (hp0'.2.1 i hi), fun h ↦ by
        rw [hdeg_eq ⟨0, by omega⟩]; exact hp0'.2.2.1 h,
      fun i hi0 hi ↦ by
        rw [hdeg_eq ⟨i, by omega⟩]; exact hp0'.2.2.2 i hi0 hi⟩
  -- Prove q < q_tilde using dotProduct_signlessLapMatrix_sup_edge twice on G_0
  have hG_eq : G = G_0 ⊔ SimpleGraph.fromEdgeSet {s(vk1, w)} := by
    ext a b
    simp only [G_0, deleteFromSet, Finset.mem_singleton, SimpleGraph.sup_adj,
      SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
      Prod.mk.injEq, Prod.swap_prod_mk]
    constructor
    · intro hab
      by_cases h : (a = vk1 ∧ b = w) ∨ (b = vk1 ∧ a = w)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, G.ne_of_adj hab⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, G.ne_of_adj hab⟩
      · exact Or.inl ⟨hab, h⟩
    · rintro (⟨hab, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact hab
      · exact hw_adj_vk1
      · exact hw_adj_vk1.symm
  have hvk1_ne_w : vk1 ≠ w := G.ne_of_adj hw_adj_vk1
  have hnadj_0_vk1w : ¬ G_0.Adj vk1 w := by
    simp [G_0, deleteFromSet]
  have hnadj_0_wz : ¬ G_0.Adj w z := fun h ↦ hnadj_wz h.1
  have hdiff1 : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) - x ⬝ᵥ (G_0.signlessLapMatrix ℝ *ᵥ x) =
      (x vk1 + x w) ^ 2 := by
    have h := dotProduct_signlessLapMatrix_sup_edge (G := G_0) hvk1_ne_w hnadj_0_vk1w x
    have hQ_eq : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) =
        x ⬝ᵥ ((G_0 ⊔ SimpleGraph.fromEdgeSet {s(vk1, w)}).signlessLapMatrix ℝ *ᵥ x) := by
      rw [G.dotProduct_signlessLapMatrix_mulVec,
        (G_0 ⊔ SimpleGraph.fromEdgeSet {s(vk1, w)}).dotProduct_signlessLapMatrix_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hadj_iff : G.Adj i j ↔ (G_0 ⊔ SimpleGraph.fromEdgeSet {s(vk1, w)}).Adj i j := by
        rw [hG_eq]
      simp only [hadj_iff]
    rw [hQ_eq]
    exact h
  have hdiff2 : x ⬝ᵥ (G_tilde.signlessLapMatrix ℝ *ᵥ x) - x ⬝ᵥ (G_0.signlessLapMatrix ℝ *ᵥ x) =
      (x w + x z) ^ 2 :=
    dotProduct_signlessLapMatrix_sup_edge (G := G_0) hzw.symm hnadj_0_wz x
  have hq_lt_qt : q < G_tilde.signlessLapSpectralRadius := by
    have hquad_lt : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) <
        x ⬝ᵥ (G_tilde.signlessLapMatrix ℝ *ᵥ x) := by
      have hfactor : (x w + x z) ^ 2 - (x vk1 + x w) ^ 2 =
          (x z - x vk1) * (x z + x vk1 + 2 * x w) := by ring
      have h1 : 0 < x z - x vk1 := by linarith only [hxz_gt, hxk1_lt]
      have h2 : 0 < x z + x vk1 + 2 * x w := by
        linarith only [normalizedQVec_pos hG z, normalizedQVec_pos hG vk1, normalizedQVec_pos hG w]
      have hpos : 0 < (x w + x z) ^ 2 - (x vk1 + x w) ^ 2 := by
        rw [hfactor]; exact mul_pos h1 h2
      linarith only [hdiff1, hdiff2, hpos]
    have hQ_G : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) = q * (x ⬝ᵥ x) := by
      rw [signlessLapMatrix_mulVec_normalizedQVec hG, dotProduct_smul, smul_eq_mul]
    have hQ_T : x ⬝ᵥ (G_tilde.signlessLapMatrix ℝ *ᵥ x) ≤
        G_tilde.signlessLapSpectralRadius * (x ⬝ᵥ x) :=
      G_tilde.signlessLapSpectralRadius_dotProduct_mulVec_le x
    have hnorm_pos : 0 < x ⬝ᵥ x := by
      have h0 := mul_pos (normalizedQVec_pos hG vk1) (normalizedQVec_pos hG vk1)
      exact lt_of_lt_of_le h0
        (Finset.single_le_sum (fun u _ ↦ mul_nonneg (normalizedQVec_pos hG u).le
          (normalizedQVec_pos hG u).le) (Finset.mem_univ vk1))
    nlinarith only [hquad_lt, hQ_G, hQ_T, hnorm_pos]
  -- Compare γ(G_tilde) and γ(G)
  have hqt4 : 4 < G_tilde.signlessLapSpectralRadius := lt_trans hq4 hq_lt_qt
  have hγt_gt : (q - 1) * (q - 2 - (q - 3)⁻¹) * (q - 2 - (q - 3)⁻¹) ^ (k - 3) <
      principalRatio G_tilde hG_tilde_conn := by
    have h1 := pendantPath_principalRatio_ge_USeq hG_tilde_conn hqt4 (by omega) hp_tilde
    have h2 := USeq_strictMono_q hq4 hq_lt_qt (i := k - 1) (by omega)
    have h3 := (lem_bound_Ui hq4 (j := k) (by omega)).1
    have hsplit : k - 2 = (k - 3) + 1 := by omega
    calc (q - 1) * (q - 2 - (q - 3)⁻¹) * (q - 2 - (q - 3)⁻¹) ^ (k - 3)
        = (q - 1) * (q - 2 - (q - 3)⁻¹) ^ (k - 2) := by rw [hsplit, pow_succ']; ring
      _ ≤ USeq q (k - 1) := h3
      _ < USeq G_tilde.signlessLapSpectralRadius (k - 1) := h2
      _ ≤ principalRatio G_tilde hG_tilde_conn := h1
  have hp_G := pendantPath_prefix_k_sub_one (by omega) hG hmax hk hv hmin hmax_v hd_k2
  have hγG_lt : principalRatio G hG < (q - 1) * (q - 2 - q⁻¹) ^ (k - 3) / x vk1 := by
    rw [lem_gamma_eq_of_pendantPath hG hq4 (by omega) hv hmin (j := k - 1) (by omega) (by omega)
      hp_G]
    have hU := (lem_bound_Ui_strict hq4 (j := k - 1) (by omega)).2
    have h1 : k - 1 - 1 = k - 2 := by omega
    have h2 : k - 1 - 2 = k - 3 := by omega
    rw [h1, h2] at hU
    exact div_lt_div_of_pos_right hU (normalizedQVec_pos hG _)
  -- (q - 3) * x_{k-1} > 1 from the eigenvalue equation at v_{k-1}
  have hxk1_lb : (q - 3)⁻¹ < x vk1 := by
    have heig := eig_vk1_gt hG hk hv hmax_v
    rw [hS, Finset.card_singleton, Finset.sum_singleton] at heig
    have hxw_pos : 0 < x w := normalizedQVec_pos hG w
    have h1 : 1 < (q - 3) * x vk1 := by
      push_cast at heig
      linarith only [heig, hxw_pos]
    rw [inv_lt_iff_one_lt_mul₀' (by linarith only [hq_big] : (0 : ℝ) < q - 3)]
    linarith only [h1]
  -- Base ratio bound: (q - 2 - (q - 3)⁻¹) / (q - 2 - q⁻¹) ≥ 1 - 4 / q^3
  have hbase_q_pos : 0 < q - 2 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hq_big])
    linarith only [this, hq_big]
  have hbase_ratio : 1 - 4 / q ^ 3 ≤ (q - 2 - (q - 3)⁻¹) / (q - 2 - q⁻¹) := by
    rw [le_div_iff₀ hbase_q_pos]
    have hdiff_inv : (q - 3)⁻¹ - q⁻¹ = 3 / (q * (q - 3)) := by
      field_simp [(show q ≠ 0 by linarith only [hq_big]),
        (show q - 3 ≠ 0 by linarith only [hq_big])]
      ring
    have hprod : 3 / (q * (q - 3)) ≤ (4 / q ^ 3) * (q - 2 - q⁻¹) := by
      rw [div_le_iff₀ (mul_pos (by linarith only [hq_big]) (by linarith only [hq_big]))]
      have h1 : (4 / q ^ 3) * (q - 2 - q⁻¹) * (q * (q - 3)) =
          4 * (q - 3) * (q ^ 2 - 2 * q - 1) / q ^ 3 := by
        field_simp [(show q ≠ 0 by linarith only [hq_big])]
      rw [h1, le_div_iff₀ (pow_pos (by linarith only [hq_big]) 3)]
      nlinarith only [hq_big, sq_nonneg q]
    linarith only [hdiff_inv, hprod]
  -- Bernoulli lower bound on ((q - 2 - (q - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3)
  have hpow_ge : 1 - 1 / (25 * q) <
      ((q - 2 - (q - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) := by
    have h4q3_lt : 4 / q ^ 3 < 1 := by
      rw [div_lt_one (pow_pos (by linarith only [hq_big]) 3)]
      nlinarith only [hq_big, sq_nonneg q]
    have h1 : (1 - 4 / q ^ 3) ^ (k - 3) ≤ ((q - 2 - (q - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) :=
      pow_le_pow_left₀ (by linarith only [h4q3_lt]) hbase_ratio _
    have hbern : 1 + ((k - 3 : ℕ) : ℝ) * (-(4 / q ^ 3)) ≤ (1 + (-(4 / q ^ 3))) ^ (k - 3) :=
      one_add_mul_le_pow (by linarith only [h4q3_lt]) (k - 3)
    have hterm_lt : ((k - 3 : ℕ) : ℝ) * (4 / q ^ 3) < 1 / (25 * q) := by
      have hk_le : ((k - 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k - 3 ≤ n)
      have h2 : ((k - 3 : ℕ) : ℝ) * (4 / q ^ 3) ≤ 4 * (n : ℝ) / q ^ 3 := by
        have h4q_nn : 0 ≤ 4 / q ^ 3 :=
          div_nonneg (by norm_num) (pow_pos (by linarith only [hq_big]) 3).le
        calc ((k - 3 : ℕ) : ℝ) * (4 / q ^ 3)
            ≤ (n : ℝ) * (4 / q ^ 3) := mul_le_mul_of_nonneg_right hk_le h4q_nn
          _ = 4 * (n : ℝ) / q ^ 3 := by ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hq2_gt : ((n : ℝ) / Real.log (n : ℝ)) ^ 2 < q ^ 2 :=
        sq_lt_sq' (by linarith only [div_pos hn_pos hL_pos, hq_big]) hq_lb
      have h3 : 4 * (n : ℝ) / q ^ 3 < 1 / (25 * q) := by
        rw [div_lt_div_iff₀ (pow_pos (by linarith only [hq_big]) 3)
          (by linarith only [hq_big] : (0 : ℝ) < 25 * q)]
        have h4 : 100 * (n : ℝ) < ((n : ℝ) / Real.log (n : ℝ)) ^ 2 := by
          rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hL_pos)]
          have h5 : Real.log (n : ℝ) ^ 2 < (1 / 100) * (n : ℝ) :=
            (div_lt_iff₀ hn_pos).mp hlog2_div
          nlinarith only [h5, hn_pos]
        have h6 : 100 * (n : ℝ) < q ^ 2 := lt_trans h4 hq2_gt
        have h7 := mul_lt_mul_of_pos_right h6 (by linarith only [hq_big] : (0 : ℝ) < q)
        linarith only [h7]
      linarith only [h2, h3]
    have heq_sub : 1 + (-(4 / q ^ 3)) = 1 - 4 / q ^ 3 := by ring
    rw [heq_sub] at hbern
    linarith only [h1, hbern, hterm_lt]
  -- Prefactor: (q - 2 - (q - 3)⁻¹) * x_{k-1} > 1 + 1 / (2 * q)
  have hpref : 1 + 1 / (2 * q) < (q - 2 - (q - 3)⁻¹) * x vk1 := by
    have hbase_q3_pos : 0 < q - 2 - (q - 3)⁻¹ := by
      have : (q - 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hq_big])
      linarith only [this, hq_big]
    have h1 : (q - 2 - (q - 3)⁻¹) * (q - 3)⁻¹ < (q - 2 - (q - 3)⁻¹) * x vk1 :=
      mul_lt_mul_of_pos_left hxk1_lb hbase_q3_pos
    have h2 : 1 + 1 / (2 * q) < (q - 2 - (q - 3)⁻¹) * (q - 3)⁻¹ := by
      have heq : (q - 2 - (q - 3)⁻¹) * (q - 3)⁻¹ = 1 + (q - 4) / (q - 3) ^ 2 := by
        field_simp [(show q - 3 ≠ 0 by linarith only [hq_big])]
        ring
      rw [heq]
      have h3 : 1 / (2 * q) < (q - 4) / (q - 3) ^ 2 := by
        rw [div_lt_div_iff₀ (by linarith only [hq_big] : (0 : ℝ) < 2 * q)
          (sq_pos_of_pos (by linarith only [hq_big]))]
        nlinarith only [hq_big]
      linarith only [h3]
    linarith only [h1, h2]
  -- Combine to obtain γ(G) < γ(G_tilde), contradicting maximality of G
  have hprod_gt : 1 < ((q - 2 - (q - 3)⁻¹) * x vk1) *
      ((q - 2 - (q - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) := by
    have hpos1 : 0 < 1 - 1 / (25 * q) := by
      have : 1 / (25 * q) < 1 := by
        rw [div_lt_one (by linarith only [hq_big])]; linarith only [hq_big]
      linarith only [this]
    have hpos2 : 0 ≤ 1 + 1 / (2 * q) :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith only [hq_big]))
    have h1 := mul_lt_mul'' hpref hpow_ge hpos2 hpos1.le
    have h2 : (1 : ℝ) < (1 + 1 / (2 * q)) * (1 - 1 / (25 * q)) := by
      have heq : (1 + 1 / (2 * q)) * (1 - 1 / (25 * q)) = 1 + (23 * q - 1) / (50 * q ^ 2) := by
        field_simp [(show q ≠ 0 by linarith only [hq_big])]; ring
      rw [heq]
      have : 0 < (23 * q - 1) / (50 * q ^ 2) :=
        div_pos (by linarith only [hq_big])
          (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hq_big])))
      linarith only [this]
    linarith only [h1, h2]
  have hden_pos : 0 < (q - 1) * (q - 2 - q⁻¹) ^ (k - 3) / x vk1 :=
    div_pos (mul_pos (by linarith only [hq_big]) (pow_pos hbase_q_pos _)) (normalizedQVec_pos hG _)
  have h1 := mul_lt_mul_of_pos_right hprod_gt hden_pos
  rw [one_mul] at h1
  have heq : ((q - 2 - (q - 3)⁻¹) * x vk1) * ((q - 2 - (q - 3)⁻¹) / (q - 2 - q⁻¹)) ^ (k - 3) *
        ((q - 1) * (q - 2 - q⁻¹) ^ (k - 3) / x vk1) =
      (q - 1) * (q - 2 - (q - 3)⁻¹) * (q - 2 - (q - 3)⁻¹) ^ (k - 3) := by
    have hpow_ne : (q - 2 - q⁻¹) ^ (k - 3) ≠ 0 := (pow_pos hbase_q_pos (k - 3)).ne'
    have hxk1_ne : x vk1 ≠ 0 := (normalizedQVec_pos hG vk1).ne'
    rw [div_pow]
    calc _ = ((q - 1) * (q - 2 - (q - 3)⁻¹) * (q - 2 - (q - 3)⁻¹) ^ (k - 3)) *
          ((q - 2 - q⁻¹) ^ (k - 3) / (q - 2 - q⁻¹) ^ (k - 3)) * (x vk1 / x vk1) := by ring
      _ = _ := by rw [div_self hpow_ne, div_self hxk1_ne]; ring
  have hle := (isMaxPrincipalRatio_def G hG).mp hmax G_tilde hG_tilde_conn
  linarith only [hγG_lt, hγt_gt, h1, heq, hle]

end Case2b

/-! ### 5. Main Theorem: Lemma 3.8 (`lem:degree-vk-1-two`) -/

/-- **Lemma 3.8 (`lem:degree-vk-1-two`)**, conditioned on `d(v_{k-2}) = 2` and
`x_{k-1} < n ^ (-1/6)`: for all sufficiently large `n`, any extremal graph `G` on `n` vertices
with shortest path `v : Fin k → Fin n` (`k ≥ 4`) from a minimum-entry vertex to a maximum-entry
vertex satisfies `d(v_{k-1}) = 2`. -/
theorem lem_degree_vk_1_eq_two_of_bounds :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
        (_hmax : IsMaxPrincipalRatio G hG) (k : ℕ) (hk : 4 ≤ k) (v : Fin k → Fin n)
        (_hv : IsShortestPath G v)
        (_hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
          @minEntry _ _ hG.nonempty (normalizedQVec G hG))
        (_hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1)
        (_hd_k2 : G.degree (v ⟨k - 3, by omega⟩) = 2)
        (_hxk1 : normalizedQVec G hG (v ⟨k - 2, by omega⟩) < (n : ℝ) ^ (-(1 : ℝ) / 6)),
        G.degree (v ⟨k - 2, by omega⟩) = 2 := by
  obtain ⟨N₁, hN₁⟩ := lem_n_k_value (1 / 2) (by norm_num)
  have hev1 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 6) < 1 / 1000 :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 6)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ 2 / (n : ℝ) < 1 / 100 := by
    have h : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    exact (h.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) < 1 / 2000 := by
    have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact (h.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
  have hev4 : ∀ᶠ n : ℕ in atTop, (10 : ℝ) < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop 10)
  have hev5 : ∀ᶠ n : ℕ in atTop, max N₁ (10 ^ 12) ≤ n := eventually_ge_atTop _
  have hev_all := hev1.and (hev2.and (hev3.and (hev4.and hev5)))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  refine ⟨N, fun n hn G _ hG hmax k hk v hv hmin hmax_v hd_k2 hxk1 ↦ ?_⟩
  classical
  obtain ⟨hlog_rpow, hlog2_div, hlog_div, hlog10, hmaxN⟩ := hN n hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hmaxN
  have hn12 : 10 ^ 12 ≤ n := le_trans (le_max_right _ _) hmaxN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Quantitative bounds from lem_n_k_value and 10^12 ≤ n
  have hrpow_le : (n : ℝ) ^ (-(1 : ℝ) / 6) ≤ 1 / 100 := by
    have h100 : (100 : ℝ) ^ (6 : ℝ) ≤ (n : ℝ) := by
      have : (100 : ℝ) ^ (6 : ℝ) = ((10 ^ 12 : ℕ) : ℝ) := by norm_num
      rw [this]
      exact_mod_cast hn12
    have hle : (100 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
      have h1 := Real.rpow_le_rpow (by positivity) h100 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 6)
      have h2 : ((100 : ℝ) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) = 100 := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    rw [neg_div, Real.rpow_neg hn_pos.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) hle
    linarith
  have hnk := hN₁ n hn1 G hG hmax k (by omega) v hv hmin hmax_v
  have hu_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hL_pos
  have hnk_gt : (1 / 2) * ((n : ℝ) / Real.log (n : ℝ)) < ((n - k : ℕ) : ℝ) := by
    have h1 := (abs_lt.mp hnk).1
    have h2 : (1 / 2 : ℝ) < ((n - k : ℕ) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) := by linarith
    have h3 := (lt_div_iff₀ hu_pos).mp h2
    linarith
  have ⟨hq_gt_2nk, _⟩ := lem_auxiliary_results_q (by omega) hG hmax (by omega) hv hmin hmax_v
  have hq_lb : (n : ℝ) / Real.log (n : ℝ) < G.signlessLapSpectralRadius := by linarith
  have hu_gt_2000 : (2000 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := by
    have h1 : Real.log (n : ℝ) < (1 / 2000) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlog_div
    rw [lt_div_iff₀ hL_pos]
    linarith
  have hq_big : (1000 : ℝ) < G.signlessLapSpectralRadius := by linarith
  have ⟨_, hkn_strict⟩ := extremal_k_bounds (by omega) hG hmax (by omega) hv hmin hmax_v
  have hkn : k ≤ n := by omega
  -- Decompose N(v_{k-1}) = {v_{k-2}, v_k} ∪ S
  let S := G.neighborFinset (v ⟨k - 2, by omega⟩) ∩ offPathSet v
  have ⟨_, hdeg_vk1⟩ := neighborFinset_vk1_eq hk hv
  suffices hS_zero : S.card = 0 by
    rw [hdeg_vk1, hS_zero]
  by_contra hS_ne
  have hS_pos : 1 ≤ S.card := Nat.pos_of_ne_zero hS_ne
  let x := normalizedQVec G hG
  let q := G.signlessLapSpectralRadius
  let xk1 := x (v ⟨k - 2, by omega⟩)
  have hxk1_pos : 0 < xk1 := normalizedQVec_pos hG _
  have hxk1_lt100 : xk1 < 1 / 100 := lt_of_lt_of_le hxk1 hrpow_le
  have hp_G := pendantPath_prefix_k_sub_one (by omega) hG hmax hk hv hmin hmax_v hd_k2
  have hS_sub_C : S ⊆ offPathSet v := Finset.inter_subset_right
  have hS_sub_nb : S ⊆ G.neighborFinset (v ⟨k - 2, by omega⟩) := Finset.inter_subset_left
  have hvk1_notS : v ⟨k - 2, by omega⟩ ∉ S := fun h ↦
    (mem_offPathSet v _).mp (hS_sub_C h) ⟨k - 2, by omega⟩ rfl
  -- Rayleigh bound on G_minus = deleteFromSet G v_{k-1} S
  let G_minus := deleteFromSet G (v ⟨k - 2, by omega⟩) S
  have hG_minus : G_minus.Connected :=
    deleteFromSet_connected (by omega) hG hmax hk hv hmin hmax_v hS_sub_C
  have hp_minus : IsPendantPath G_minus v :=
    deleteFromSet_pendantPath (by omega) hG hmax hk hv hmin hmax_v hd_k2 rfl rfl
  have hnorm_lb : q / 2 - 2 < x ⬝ᵥ x :=
    (lem_x_norm_of_bounds (by omega) hG hmax hk hv hmin hmax_v (by linarith)).1
  have hray := deleteFromSet_rayleigh_bound hG hvk1_notS hS_sub_nb
  have hq_diff_gen : q - G_minus.signlessLapSpectralRadius ≤
      2 * (S.card : ℝ) * (1 + xk1) ^ 2 / (q - 4) := by
    have h1 : q - G_minus.signlessLapSpectralRadius ≤ (S.card : ℝ) * (1 + xk1) ^ 2 / (x ⬝ᵥ x) :=
      (le_div_iff₀ (by linarith only [hq_big, hnorm_lb])).mpr hray
    have h2 : (S.card : ℝ) * (1 + xk1) ^ 2 / (x ⬝ᵥ x) ≤
        (S.card : ℝ) * (1 + xk1) ^ 2 / (q / 2 - 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (by linarith only [hq_big]) hnorm_lb.le
    have h3 : (S.card : ℝ) * (1 + xk1) ^ 2 / (q / 2 - 2) =
        2 * (S.card : ℝ) * (1 + xk1) ^ 2 / (q - 4) := by
      rw [show q / 2 - 2 = (q - 4) / 2 by ring, div_div_eq_mul_div]; ring
    linarith only [h1, h2, h3]
  -- Split into Case 1 (2 ≤ |S|) and Case 2 (|S| = 1)
  by_cases hS2 : 2 ≤ S.card
  · -- Case 1: |S| ≥ 2
    let S_big := S.filter fun u ↦ (1 - xk1) / 2 < x u
    have hsmall_le : (S \ S_big).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu w hw ↦ ?_
      by_contra huw
      have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
      have hxu : x u ≤ (1 - xk1) / 2 := by
        simpa [S_big, huS] using (Finset.mem_sdiff.mp hu).2
      have hxw : x w ≤ (1 - xk1) / 2 := by
        simpa [S_big, hwS] using (Finset.mem_sdiff.mp hw).2
      exact at_most_one_small_in_C (by omega) hG hmax (by omega) hv hmin hmax_v
        (hS_sub_C huS) (hS_sub_C hwS) huw hxu hxw
    have hbig_card : S.card - 1 ≤ S_big.card := by
      have hsub : S_big ⊆ S := Finset.filter_subset _ S
      have := Finset.card_sdiff_of_subset hsub; omega
    have hsum_S_ge : ((S.card : ℝ) - 1) * ((1 - xk1) / 2) ≤ ∑ u ∈ S, x u := by
      have h1 : ∑ u ∈ S_big, x u ≤ ∑ u ∈ S, x u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun u _ _ ↦ (normalizedQVec_pos hG u).le
      have h2 : (S_big.card : ℝ) * ((1 - xk1) / 2) ≤ ∑ u ∈ S_big, x u := by
        calc (S_big.card : ℝ) * ((1 - xk1) / 2)
            = ∑ _u ∈ S_big, ((1 - xk1) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ S_big, x u := Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.le
      have h3 : ((S.card : ℝ) - 1) ≤ (S_big.card : ℝ) := by
        have : ((S.card - 1 : ℕ) : ℝ) ≤ (S_big.card : ℝ) := by exact_mod_cast hbig_card
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      have h4 := mul_le_mul_of_nonneg_right h3 (by linarith only [hxk1_lt100] : 0 ≤ (1 - xk1) / 2)
      linarith only [h1, h2, h4]
    have heig := eig_vk1_gt hG hk hv hmax_v
    have hkey : 1 + ((S.card : ℝ) - 1) * ((1 - xk1) / 2) < (q - (S.card : ℝ) - 2) * xk1 := by
      linarith only [heig, hsum_S_ge]
    -- Upper bound on |S| gives q - q_minus < 5 * xk1 < 5 * n^(-1/6)
    have hS_ub : (S.card : ℝ) * (1 + xk1) < 2 * (q - 2) * xk1 := by linarith only [hkey, hxk1_pos]
    have hq_diff : q - G_minus.signlessLapSpectralRadius < 5 * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
      have h1 := mul_lt_mul_of_pos_right hS_ub (by linarith only [hxk1_pos] : 0 < 1 + xk1)
      have h2a : 4 * (q - 2) * (1 + xk1) < 5 * (q - 4) := by
        nlinarith only [hq_big, hxk1_lt100, hxk1_pos]
      have h2 := mul_lt_mul_of_pos_right h2a hxk1_pos
      have h3 : 2 * (S.card : ℝ) * (1 + xk1) ^ 2 / (q - 4) < 5 * xk1 := by
        rw [div_lt_iff₀ (by linarith only [hq_big] : (0 : ℝ) < q - 4)]
        linarith only [h1, h2]
      linarith only [hq_diff_gen, h3, hxk1]
    -- Lower bound on xk1: xk1 > 3 / (2 * q)
    have hS_le_nk : (S.card : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
      have ⟨hinj, _, _⟩ := (isShortestPath_def G v).mp hv
      exact_mod_cast (by rw [← card_offPathSet hinj]; exact Finset.card_le_card hS_sub_C)
    have hxk1_lb : 3 / (2 * q) < xk1 := by
      have hS2_real : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
      have h1 : ((S.card : ℝ) + 1) < (2 * q - (S.card : ℝ) - 5) * xk1 := by linarith only [hkey]
      have hden_pos : 0 < 2 * q - (S.card : ℝ) - 5 := by
        linarith only [hS_le_nk, hq_gt_2nk, hq_big]
      have h2 : 3 * (2 * q - (S.card : ℝ) - 5) ≤ (2 * q) * ((S.card : ℝ) + 1) := by
        nlinarith only [hS2_real, hq_big]
      have h3 := mul_lt_mul_of_pos_left h1 (by linarith only [hq_big] : (0 : ℝ) < 2 * q)
      rw [div_lt_iff₀ (by linarith only [hq_big] : (0 : ℝ) < 2 * q)]
      nlinarith only [h2, h3, hden_pos]
    exact case_deletion_contradiction hn12 hG hG_minus hmax hk hkn hv hmin hp_G hp_minus
      hL_pos hq_big hq_lb hlog_rpow hrpow_le hq_diff hxk1_lb
  · -- Case 2: |S| = 1
    have hS1 : S.card = 1 := by omega
    obtain ⟨w, hSw⟩ := Finset.card_eq_one.mp hS1
    by_cases hxw : (1 - xk1) / 2 < x w
    · -- Case 2a: x_w > (1 - x_{k-1}) / 2
      have heig : 1 + ∑ u ∈ S, x u < (q - (S.card : ℝ) - 2) * xk1 := eig_vk1_gt hG hk hv hmax_v
      rw [hSw, Finset.card_singleton, Finset.sum_singleton] at heig
      have hxk1_lb : 3 / (2 * q) < xk1 := by
        rw [div_lt_iff₀ (by linarith only [hq_big] : (0 : ℝ) < 2 * q)]
        push_cast at heig
        nlinarith only [heig, hxw, hxk1_pos]
      have hq_diff : q - G_minus.signlessLapSpectralRadius < 5 * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
        have h1 : 2 * (S.card : ℝ) * (1 + xk1) ^ 2 / (q - 4) < 8 / (q - 4) := by
          rw [hS1, Nat.cast_one, mul_one]
          exact div_lt_div_of_pos_right (by nlinarith only [hxk1_pos, hxk1_lt100])
            (by linarith only [hq_big])
        have h2 : 8 / (q - 4) < 5 * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
          let r := (n : ℝ) ^ ((1 : ℝ) / 6)
          have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
          have hr_lt_q := rpow_sixth_lt_div_1000 (by omega) hL_pos hq_lb hlog_rpow
          have hr_inv : (n : ℝ) ^ (-(1 : ℝ) / 6) = r⁻¹ := by rw [neg_div, Real.rpow_neg hn_pos.le]
          rw [hr_inv, show 5 * r⁻¹ = 5 / r by ring,
            div_lt_div_iff₀ (by linarith only [hq_big] : (0 : ℝ) < q - 4) hr_pos]
          linarith only [hr_lt_q, hq_big]
        linarith only [hq_diff_gen, h1, h2]
      exact case_deletion_contradiction hn12 hG hG_minus hmax hk hkn hv hmin hp_G hp_minus
        hL_pos hq_big hq_lb hlog_rpow hrpow_le hq_diff hxk1_lb
    · -- Case 2b: x_w ≤ (1 - x_{k-1}) / 2
      push Not at hxw
      exact case2b_contradiction hn12 hG hmax hk hkn hv hmin hmax_v hd_k2 hxk1_lt100
        hL_pos hq_big hq_lb hlog2_div hSw hxw

end Papers.arxiv_2204_04650
