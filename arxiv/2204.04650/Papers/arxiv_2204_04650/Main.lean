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

public import Papers.arxiv_2204_04650.SmallQ
public import Papers.arxiv_2204_04650.DegreeVk1

/-!
# Main Theorem: Extremal Graph Maximizing the Signless Laplacian Principal Ratio

This module completes the formalization of Lele Liu, Shengming Hu, and Changxiang He,
*Maximum principal ratio of the signless Laplacian of graphs* (`arXiv:2204.04650`),
assembling the unconditioned versions of Lemmas 3.6–3.8 (`lem:small-q`, `lem:xk-1-upper-bound`,
`lem:degree-vk-1-two`) and proving the main theorem (`thm:Main`): for all sufficiently large `n`,
any connected graph on `n` vertices maximizing the signless Laplacian principal ratio is a kite
graph `P_k · K_{n-k+1}`.

## Main declarations

- `lem_small_q`: unconditioned Lemma 3.6 (`q < 2(n - k) + 3 / 2` for large `n`).
- `lem_xk_1_upper_bound`: unconditioned Lemma 3.7 (`x_{k-1} < n ^ (-1 / 6)` for large `n`).
- `lem_degree_vk_1_eq_two`: unconditioned Lemma 3.8 (`d(v_{k-1}) = 2` for large `n`).
- `thm_Main`: Theorem 1.1 (`thm:Main`) on `SimpleGraph (Fin n)`.
- `thm_Main_fintype`: Theorem 1.1 generalized to arbitrary finite vertex types `V`.
- `exists_isMaxPrincipalRatio`, `exists_isMaxPrincipalRatio_isKiteGraph`: existence and
  non-vacuity witnesses for extremal connected graphs.
-/

public section

open SimpleGraph Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2204_04650

/-! ### 1. Unconditioned Lemmas 3.6, 3.7, and 3.8 -/

section UnconditionedLemmas

/-- **Lemma 3.6 (`lem:small-q`)**: For all sufficiently large `n`, any connected graph `G` on
`Fin n` maximizing the signless Laplacian principal ratio and any shortest path `v : Fin k → Fin n`
from a minimum-entry vertex to a maximum-entry vertex of `normalizedQVec G hG` satisfy
`q_1(G) < 2(n - k) + 3 / 2`. -/
theorem lem_small_q :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
        (_hmax : IsMaxPrincipalRatio G hG) (k : ℕ) (hk : 1 ≤ k) (v : Fin k → Fin n)
        (_hv : IsShortestPath G v)
        (_hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
          @minEntry _ _ hG.nonempty (normalizedQVec G hG))
        (_hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1),
        G.signlessLapSpectralRadius < 2 * ((n - k : ℕ) : ℝ) + 3 / 2 := by
  obtain ⟨N₁, hN₁⟩ := lem_degree_k_2_eq_two
  obtain ⟨N₂, hN₂⟩ := lem_small_q_of_deg_k2
  refine ⟨max N₁ N₂, fun n hn G _ hG hmax k hk v hv hmin hmax_v ↦ ?_⟩
  have ⟨hk4, hd_k2⟩ := hN₁ n (le_trans (le_max_left _ _) hn) G hG hmax k hk v hv hmin hmax_v
  exact hN₂ n (le_trans (le_max_right _ _) hn) G hG hmax k hk4 v hv hmin hmax_v hd_k2

/-- **Lemma 3.7 (`lem:xk-1-upper-bound`)**: For all sufficiently large `n`, any connected graph
`G` on `Fin n` maximizing the signless Laplacian principal ratio and any shortest path
`v : Fin k → Fin n` from a minimum-entry vertex to a maximum-entry vertex of `normalizedQVec G hG`
satisfy `4 ≤ k` and `x_{k-1} < n ^ (-1 / 6)`. -/
theorem lem_xk_1_upper_bound :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) (hG : G.Connected)
        (_hmax : IsMaxPrincipalRatio G hG) (k : ℕ) (hk : 1 ≤ k) (v : Fin k → Fin n)
        (_hv : IsShortestPath G v)
        (_hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
          @minEntry _ _ hG.nonempty (normalizedQVec G hG))
        (_hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1),
        4 ≤ k ∧ normalizedQVec G hG (v ⟨k - 2, by omega⟩) < (n : ℝ) ^ (-(1 : ℝ) / 6) := by
  classical
  obtain ⟨N₁, hN₁⟩ := lem_degree_k_2_eq_two
  obtain ⟨N₂, hN₂⟩ := lem_xk_1_upper_bound_of_deg_k2
  refine ⟨max N₁ N₂, fun n hn G hG hmax k hk v hv hmin hmax_v ↦ ?_⟩
  have ⟨hk4, hd_k2⟩ := hN₁ n (le_trans (le_max_left _ _) hn) G hG hmax k hk v hv hmin hmax_v
  exact ⟨hk4, hN₂ n (le_trans (le_max_right _ _) hn) G hG hmax k hk4 v hv hmin hmax_v hd_k2⟩

/-- **Lemma 3.8 (`lem:degree-vk-1-two`)**: For all sufficiently large `n`, any connected graph `G`
on `Fin n` maximizing the signless Laplacian principal ratio and any shortest path
`v : Fin k → Fin n` from a minimum-entry vertex to a maximum-entry vertex of `normalizedQVec G hG`
satisfy `4 ≤ k` and `d(v_{k-1}) = 2`. -/
theorem lem_degree_vk_1_eq_two :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
        (_hmax : IsMaxPrincipalRatio G hG) (k : ℕ) (hk : 1 ≤ k) (v : Fin k → Fin n)
        (_hv : IsShortestPath G v)
        (_hmin : normalizedQVec G hG (v ⟨0, by omega⟩) =
          @minEntry _ _ hG.nonempty (normalizedQVec G hG))
        (_hmax_v : normalizedQVec G hG (v ⟨k - 1, by omega⟩) = 1),
        4 ≤ k ∧ G.degree (v ⟨k - 2, by omega⟩) = 2 := by
  obtain ⟨N₁, hN₁⟩ := lem_degree_k_2_eq_two
  obtain ⟨N₂, hN₂⟩ := lem_xk_1_upper_bound
  obtain ⟨N₃, hN₃⟩ := lem_degree_vk_1_eq_two_of_bounds
  refine ⟨max N₁ (max N₂ N₃), fun n hn G _ hG hmax k hk v hv hmin hmax_v ↦ ?_⟩
  have ⟨hk4, hd_k2⟩ := hN₁ n (le_trans (le_max_left _ _) hn) G hG hmax k hk v hv hmin hmax_v
  have ⟨_, hxk1⟩ := hN₂ n (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hn)
    G hG hmax k hk v hv hmin hmax_v
  exact ⟨hk4, hN₃ n (le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hn)
    G hG hmax k hk4 v hv hmin hmax_v hd_k2 hxk1⟩

end UnconditionedLemmas

/-! ### 2. Structural Helpers and Theorem 1.1 (`thm:Main`) -/

section MainTheorem

private lemma neighborFinset_deg_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w)
    (hdeg : G.degree u = 1) :
    G.neighborFinset u = {w} := by
  classical
  have hsub : ({w} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    rw [hz, SimpleGraph.mem_neighborFinset]
    exact hadj
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_singleton]

private lemma neighborFinset_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a u b : V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hab : a ≠ b) (hdeg : G.degree u = 2) :
    G.neighborFinset u = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab]

private lemma isKiteGraph_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : IsKiteGraph H) : IsKiteGraph G := by
  rw [isKiteGraph_iff] at hH ⊢
  obtain ⟨r, s, hr, hs, ⟨hiso⟩⟩ := hH
  exact ⟨r, s, hr, hs, ⟨e.trans hiso⟩⟩

private lemma isMaxPrincipalRatio_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} (hG : G.Connected) (hmax : IsMaxPrincipalRatio G hG) (e : V ≃ W) :
    let G' := SimpleGraph.map e.toEmbedding G
    ∃ hG' : G'.Connected, IsMaxPrincipalRatio G' hG' := by
  intro G'
  let hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [G', SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨a', b', hab, ha, hb⟩
          rw [← e.injective ha, ← e.injective hb]
          exact hab
        · intro hab
          exact ⟨a, b, hab, rfl, rfl⟩ }
  have hG' : G'.Connected := by
    have : Nonempty W := ⟨e (Classical.choice hG.nonempty)⟩
    refine ⟨fun u w ↦ ?_⟩
    obtain ⟨p⟩ := hG (e.symm u) (e.symm w)
    have h1 : G'.Reachable (hiso (e.symm u)) (hiso (e.symm w)) := (p.map hiso.toHom).reachable
    have heu : hiso (e.symm u) = u := e.apply_symm_apply u
    have hev : hiso (e.symm w) = w := e.apply_symm_apply w
    rwa [heu, hev] at h1
  refine ⟨hG', (isMaxPrincipalRatio_def G' hG').mpr fun H' hH' ↦ ?_⟩
  let H : SimpleGraph V := SimpleGraph.map e.symm.toEmbedding H'
  let hisoH : H' ≃g H :=
    { toEquiv := e.symm
      map_rel_iff' := by
        intro a b
        simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨a', b', hab, ha, hb⟩
          rw [← e.symm.injective ha, ← e.symm.injective hb]
          exact hab
        · intro hab
          exact ⟨a, b, hab, rfl, rfl⟩ }
  have hH : H.Connected := by
    have : Nonempty V := hG.nonempty
    refine ⟨fun u w ↦ ?_⟩
    obtain ⟨p⟩ := hH' (e u) (e w)
    have h1 : H.Reachable (hisoH (e u)) (hisoH (e w)) := (p.map hisoH.toHom).reachable
    have heu : hisoH (e u) = u := e.symm_apply_apply u
    have hev : hisoH (e w) = w := e.symm_apply_apply w
    rwa [heu, hev] at h1
  calc principalRatio H' hH' = principalRatio H hH := Iso.principalRatio_eq hH' hH hisoH
    _ ≤ principalRatio G hG := (isMaxPrincipalRatio_def G hG).mp hmax H hH
    _ = principalRatio G' hG' := Iso.principalRatio_eq hG hG' hiso

/-- **Theorem 1.1 (`thm:Main`)**: For all sufficiently large `n`, every connected graph `G` on `n`
vertices maximizing the signless Laplacian principal ratio `γ(G)` is a kite graph `P_k · K_{n-k+1}`.
-/
theorem thm_Main :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) (hG : G.Connected),
        IsMaxPrincipalRatio G hG → IsKiteGraph G := by
  obtain ⟨N₀, hN₀⟩ := lem_degree_k_2_eq_two
  obtain ⟨N₁, hN₁⟩ := lem_degree_vk_1_eq_two
  refine ⟨max 6 (max N₀ N₁), fun n hn G hG hmax ↦ ?_⟩
  classical
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hn
  have : Nonempty (Fin n) := hG.nonempty
  let x := normalizedQVec G hG
  obtain ⟨u, hu⟩ := exists_eq_minEntry x
  obtain ⟨w, hw⟩ := exists_eq_maxEntry x
  obtain ⟨k, hk, v, hv, hv0, hvlast⟩ := exists_isShortestPath hG u w
  have hmin : x (v ⟨0, by omega⟩) = @minEntry _ _ hG.nonempty x := by rw [hv0, hu]
  have hmax_v : x (v ⟨k - 1, by omega⟩) = 1 := by
    rw [hvlast, hw, maxEntry_normalizedQVec hG]
  have ⟨hk4, hd_k2⟩ := hN₀ n hn0 G hG hmax k hk v hv hmin hmax_v
  have ⟨_, hd_vk1⟩ := hN₁ n hn1 G hG hmax k hk v hv hmin hmax_v
  have ⟨_, hkn⟩ := extremal_k_bounds hn6 hG hmax hk hv hmin hmax_v
  have ⟨hinj, hadj, _⟩ := (isShortestPath_def G v).mp hv
  have hq4 : 4 < G.signlessLapSpectralRadius := extremal_q_gt_four hn6 hG hmax
  -- Combine Lemma 3.1(3), Lemma 3.5, and Lemma 3.8 to show v_1, ..., v_k is a pendant path
  have hp_km2 := lem_auxiliary_results_pendant hn6 hG hmax hk hv hmin hmax_v
  have hp_k : IsPendantPath G v := by
    have hp' := (isPendantPath_def G _).mp hp_km2
    rw [isPendantPath_def]
    refine ⟨hinj, hadj, fun _ ↦ hp'.2.2.1 (by omega), fun i hi0 hi ↦ ?_⟩
    by_cases h1 : i < k - 3
    · exact hp'.2.2.2 i hi0 (by omega)
    · by_cases h2 : i = k - 3
      · subst h2; exact hd_k2
      · have h3 : i = k - 2 := by omega
        subst h3; exact hd_vk1
  -- Build a vertex bijection between Fin (k + (n - k + 1) - 1) and Fin n
  have hdim : k + (n - k + 1) - 1 = n := by omega
  have hcardC : Fintype.card {z : Fin n // z ∈ offPathSet v} = n - k := by
    rw [Fintype.card_coe, card_offPathSet hinj]
  let eC : Fin (n - k) ≃ {z : Fin n // z ∈ offPathSet v} :=
    (Fintype.equivFinOfCardEq hcardC).symm
  let idx : Fin (k + (n - k + 1) - 1) → Fin n := fun i ↦
    if h : i.val < k then v ⟨i.val, h⟩ else (eC ⟨i.val - k, by omega⟩).1
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    dsimp [idx] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (by simpa using congrArg Fin.val (hinj hij))
    · exfalso
      exact (mem_offPathSet v _).mp (eC ⟨j.val - k, by omega⟩).2 ⟨i.val, hi⟩ hij
    · exfalso
      exact (mem_offPathSet v _).mp (eC ⟨i.val - k, by omega⟩).2 ⟨j.val, hj⟩ hij.symm
    · have hsub : (eC ⟨i.val - k, by omega⟩) = (eC ⟨j.val - k, by omega⟩) :=
        Subtype.ext hij
      have hfin := eC.injective hsub
      have hval := congrArg Fin.val hfin
      dsimp at hval
      exact Fin.ext (by omega)
  let e : Fin (k + (n - k + 1) - 1) ≃ Fin n :=
    Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).mpr
      ⟨hidx_inj, by simp only [Fintype.card_fin]; exact hdim⟩)
  have he_lt : ∀ (i : Fin (k + (n - k + 1) - 1)) (hi : i.val < k),
      e i = v ⟨i.val, hi⟩ := by
    intro i hi
    change idx i = v ⟨i.val, hi⟩
    simp only [idx, hi, ↓reduceDIte]
  -- Define H ≃g kiteGraph k (n - k + 1) on Fin n and show G ≤ H
  let H₀ := kiteGraph k (n - k + 1)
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
  have hH₀ : H₀.Connected := kiteGraph_connected (by omega) (by omega)
  have hH : H.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := hH₀ (e.symm a) (e.symm b)
    have h1 : H.Reachable (hiso (e.symm a)) (hiso (e.symm b)) := (p.map hiso.toHom).reachable
    have hea : hiso (e.symm a) = a := e.apply_symm_apply a
    have heb : hiso (e.symm b) = b := e.apply_symm_apply b
    rwa [hea, heb] at h1
  have hGH_le : G ≤ H := by
    intro x₁ x₂ hGx
    let a := e.symm x₁
    let b := e.symm x₂
    have ha_eq : e a = x₁ := e.apply_symm_apply x₁
    have hb_eq : e b = x₂ := e.apply_symm_apply x₂
    have hab_ne : a ≠ b := fun h ↦ G.ne_of_adj hGx (by rw [← ha_eq, ← hb_eq, h])
    suffices H₀.Adj a b by
      rw [← ha_eq, ← hb_eq]
      exact (hiso.map_rel_iff).mpr this
    have hp' := (isPendantPath_def G v).mp hp_k
    have hstep_path : ∀ (c d : Fin (k + (n - k + 1) - 1)), c ≠ d → c.val < k - 1 →
        G.Adj (e c) (e d) → H₀.Adj c d := by
      intro c d hcd hck hGcd
      rw [he_lt c (by omega)] at hGcd
      by_cases hc0 : c.val = 0
      · have hnb := neighborFinset_deg_one (hadj 0 (by omega)) (hp'.2.2.1 (by omega))
        have hd_mem : e d ∈ G.neighborFinset (v ⟨0, by omega⟩) := by
          rw [SimpleGraph.mem_neighborFinset]
          rwa [show (⟨c.val, by omega⟩ : Fin k) = ⟨0, by omega⟩ from Fin.ext hc0] at hGcd
        rw [hnb, Finset.mem_singleton] at hd_mem
        have hd_eq : d = ⟨1, by omega⟩ :=
          e.injective (hd_mem.trans (he_lt ⟨1, by omega⟩ (by dsimp; omega)).symm)
        have hd_val : d.val = 1 := by simp [hd_eq]
        dsimp only [H₀]
        rw [kiteGraph_adj]
        refine ⟨hcd, Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩⟩
      · have hne_nbr : v ⟨c.val - 1, by omega⟩ ≠ v ⟨c.val + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj h); dsimp at this; omega
        have hadj_prev : G.Adj (v ⟨c.val, by omega⟩) (v ⟨c.val - 1, by omega⟩) := by
          have h := (hadj (c.val - 1) (by omega)).symm
          simpa only [show c.val - 1 + 1 = c.val by omega] using h
        have hadj_next : G.Adj (v ⟨c.val, by omega⟩) (v ⟨c.val + 1, by omega⟩) :=
          hadj c.val (by omega)
        have hnb := neighborFinset_deg_two hadj_prev hadj_next hne_nbr
          (hp'.2.2.2 c.val (by omega) (by omega))
        have hd_mem : e d ∈ G.neighborFinset (v ⟨c.val, by omega⟩) :=
          (SimpleGraph.mem_neighborFinset G _ _).mpr hGcd
        rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hd_mem
        dsimp only [H₀]
        rw [kiteGraph_adj]
        refine ⟨hcd, Or.inl ?_⟩
        rcases hd_mem with hprev | hnext
        · have hd_eq : d = ⟨c.val - 1, by omega⟩ :=
            e.injective (hprev.trans (he_lt ⟨c.val - 1, by omega⟩ (by dsimp; omega)).symm)
          have hd_val : d.val = c.val - 1 := by simp [hd_eq]
          exact ⟨by omega, by omega, Or.inr (by omega)⟩
        · have hd_eq : d = ⟨c.val + 1, by omega⟩ :=
            e.injective (hnext.trans (he_lt ⟨c.val + 1, by omega⟩ (by dsimp; omega)).symm)
          have hd_val : d.val = c.val + 1 := by simp [hd_eq]
          exact ⟨by omega, by omega, Or.inl (by omega)⟩
    by_cases ha_lt : a.val < k - 1
    · exact hstep_path a b hab_ne ha_lt (by rwa [ha_eq, hb_eq])
    · by_cases hb_lt : b.val < k - 1
      · exact (hstep_path b a hab_ne.symm hb_lt (by rw [ha_eq, hb_eq]; exact hGx.symm)).symm
      · dsimp only [H₀]
        rw [kiteGraph_adj]
        exact ⟨hab_ne, Or.inr ⟨by omega, by omega⟩⟩
  -- If G < H, strict spectral monotonicity contradicts maximality of γ(G)
  have hGH_eq : G = H := by
    by_contra hne
    have hlt : G < H := lt_of_le_of_ne hGH_le hne
    have hq_lt : G.signlessLapSpectralRadius < H.signlessLapSpectralRadius :=
      signlessLapSpectralRadius_lt_of_lt hG hlt
    have hq_eq : H₀.signlessLapSpectralRadius = H.signlessLapSpectralRadius :=
      hiso.signlessLapSpectralRadius_eq
    have hrat_G : principalRatio G hG = USeq G.signlessLapSpectralRadius (k - 1) := by
      have h := lem_gamma_eq_of_pendantPath hG hq4 (by omega) hv hmin (j := k) (by omega)
        (le_refl k) hp_k
      dsimp only [x] at hmax_v
      rw [hmax_v, div_one] at h
      exact h
    have hrat_H : principalRatio H hH = USeq H₀.signlessLapSpectralRadius (k - 1) := by
      rw [← Iso.principalRatio_eq hH₀ hH hiso]
      exact kiteGraph_principalRatio_eq (by omega) (by omega)
    have hmax_H : principalRatio H hH ≤ principalRatio G hG :=
      (isMaxPrincipalRatio_def G hG).mp hmax H hH
    rw [hrat_H, hrat_G] at hmax_H
    have hq_le := le_of_USeq_le hq4 (i := k - 1) (by omega) hmax_H
    linarith
  rw [hGH_eq, isKiteGraph_iff]
  exact ⟨k, n - k + 1, by omega, by omega, ⟨hiso.symm⟩⟩

/-- **Theorem 1.1 (`thm:Main`) on general finite vertex types**: For all sufficiently large
`|V|`, every connected graph `G` on `V` maximizing the signless Laplacian principal ratio `γ(G)`
is a kite graph. -/
theorem thm_Main_fintype :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (hG : G.Connected),
        IsMaxPrincipalRatio G hG → IsKiteGraph G := by
  obtain ⟨N, hN⟩ := thm_Main
  refine ⟨N, fun {V} _ hn G hG hmax ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.map e.toEmbedding G
  obtain ⟨hG', hmax'⟩ := isMaxPrincipalRatio_map hG hmax e
  have hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [G', SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨a', b', hab, ha, hb⟩
          rw [← e.injective ha, ← e.injective hb]
          exact hab
        · intro hab
          exact ⟨a, b, hab, rfl, rfl⟩ }
  exact isKiteGraph_of_iso hiso (hN (Fintype.card V) hn G' hG' hmax')

end MainTheorem

/-! ### 3. Existence and Non-Vacuity Witnesses -/

section NonVacuity

/-- For every nonempty finite vertex type `V`, there exists a connected simple graph maximizing
the signless Laplacian principal ratio. -/
theorem exists_isMaxPrincipalRatio {V : Type*} [Fintype V] [Nonempty V] :
    ∃ (G : SimpleGraph V) (hG : G.Connected), IsMaxPrincipalRatio G hG := by
  classical
  let _ : Fintype {G : SimpleGraph V // G.Connected} := Fintype.ofFinite _
  have htop : (⊤ : SimpleGraph V).Connected := ⟨fun u v ↦ by
    by_cases huv : u = v
    · rw [huv]
    · exact SimpleGraph.Adj.reachable huv⟩
  have hne : (Finset.univ : Finset {G : SimpleGraph V // G.Connected}).Nonempty :=
    ⟨⟨⊤, htop⟩, Finset.mem_univ _⟩
  obtain ⟨⟨G, hG⟩, _, hmax⟩ :=
    Finset.univ.exists_max_image (fun H : {G : SimpleGraph V // G.Connected} ↦
      principalRatio H.1 H.2) hne
  refine ⟨G, hG, (isMaxPrincipalRatio_def G hG).mpr fun H hH ↦ ?_⟩
  exact hmax ⟨H, hH⟩ (Finset.mem_univ _)

/-- Non-vacuity witness for `thm_Main`: for all sufficiently large `n`, there genuinely exists a
connected graph on `n` vertices maximizing the signless Laplacian principal ratio, and every such
graph is a kite graph. -/
theorem exists_isMaxPrincipalRatio_isKiteGraph :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (G : SimpleGraph (Fin n)) (hG : G.Connected),
        IsMaxPrincipalRatio G hG ∧ IsKiteGraph G := by
  obtain ⟨N, hN⟩ := thm_Main
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨G, hG, hmax⟩ := exists_isMaxPrincipalRatio (V := Fin n)
  exact ⟨G, hG, hmax, hN n (le_trans (le_max_left _ _) hn) G hG hmax⟩

end NonVacuity

end Papers.arxiv_2204_04650
