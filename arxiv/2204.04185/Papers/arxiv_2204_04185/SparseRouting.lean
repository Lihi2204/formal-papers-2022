module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.TreeRouting

import Mathlib.Tactic.Linarith

/-!
# Sparse Swap Routing (Theorem 3.5) and Collision-Free Path Delay Scheduling

Formalizes Theorem 3.5 (`th:sparse`) of *Quantum Routing with Teleportation* (`arXiv:2204.04185`)
together with a reusable collision-free greedy path delay scheduler converting bounded-length,
bounded-congestion simple path families into bounded-depth `SwapProtocol`s (used by Lemma 6.3 and
Theorem 6.5).

## Main definitions

* `Papers.arxiv_2204_04185.delayScheduleProto`: greedy collision-free delay scheduler routing a
  subset `S` of tokens along simple paths of length `≤ L` and total vertex congestion `≤ c` in depth
  `3 * (L + 1) * c + L + 1` using 2 ancilla slots.

## Main results

* `Papers.arxiv_2204_04185.sparseSwapRoutingTime_le_diam_add_card`: **Theorem 3.5**
  (`th:sparse`), `sparseSwapRoutingTime G a k ≤ 4 * G.diam + 16 * k` for connected `G` and `4 ≤ a`.
* `Papers.arxiv_2204_04185.swapRoutingTime_le_of_paths_congestion`: routes a full permutation `π`
  along simple paths of length `≤ L` and congestion `≤ c` in depth `≤ 3 * (L + 1) * c + L + 1`
  (`2 ≤ a`).
* `Papers.arxiv_2204_04185.swapRoutingTime_le_of_partial_paths`: routes `S` via delay scheduling
  and the remaining `|Sᶜ|` tokens via tree clustering + centroid routing in depth
  `≤ 3 * (L + 1) * c + L + 1 + 4 * G.diam + 32 * (Finset.univ \ S).card` (`4 ≤ a`).
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Theorem 3.5 (`th:sparse`): Sparse Permutation Routing -/

section SparseRouting

universe u

/-- **Theorem 3.5** (`th:sparse`, per-permutation): any permutation `π` moving at most `k`
vertices on a connected graph `G` with `4 ≤ a` ancillas per vertex can be routed in swap depth
`≤ 4 * G.diam + 16 * k`. -/
theorem swapRoutingTime_le_of_support_card {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {a k : ℕ} (ha : 4 ≤ a) {π : Equiv.Perm V}
    (hsupp : (Finset.univ.filter fun v : V ↦ π v ≠ v).card ≤ k) :
    swapRoutingTime G a π ≤ 4 * G.diam + 16 * k := by
  classical
  let M : Finset V := Finset.univ.filter fun v : V ↦ π v ≠ v
  by_cases hMne : M.Nonempty
  · obtain ⟨r, hrM⟩ := hMne
    let T := RootedTree.ofConnected hconn r
    let s_unm : Fin a := ⟨0, by omega⟩
    let s_park : Fin a := ⟨1, by omega⟩
    let s_done : Fin a := ⟨2, by omega⟩
    let s_train : Fin a := ⟨3, by omega⟩
    have hpd : s_park ≠ s_done := by simp [s_park, s_done]
    have hpt : s_park ≠ s_train := by simp [s_park, s_train]
    have hdt : s_done ≠ s_train := by simp [s_done, s_train]
    have hup : s_unm.succ ≠ s_park.succ := by simp [s_unm, s_park]
    have hud : s_unm.succ ≠ s_done.succ := by simp [s_unm, s_done]
    have hut : s_unm.succ ≠ s_train.succ := by simp [s_unm, s_train]
    have hu0 : s_unm.succ ≠ 0 := Fin.succ_ne_zero s_unm
    let L_unm : SwapProtocol G a :=
      SwapProtocol.ofLocal G (fun v ↦ if v ∈ M then 1 else Equiv.swap 0 s_unm.succ)
    let tc := tokenClusterFull T s_train M
    let P_clust : SwapProtocol G a := tc.1.toSwapProtocol
    let Q₁ : SwapProtocol G a := L_unm.append P_clust
    have hQ₁_depth : Q₁.depth ≤ 2 * G.diam := by
      simp only [Q₁, L_unm, P_clust, SwapProtocol.depth_append, SwapProtocol.depth_ofLocal,
        FullSwapProtocol.depth_toSwapProtocol, zero_add]
      have h1 := tc.2.2.1
      have hsup : Finset.univ.sup T.depth ≤ G.diam :=
        Finset.sup_le fun v _ ↦ RootedTree.depth_ofConnected_le_diam hconn r v
      omega
    let S : Finset V := M.image fun v ↦ (tc.1.eval (v, 0)).1
    have hS_upper : ∀ u ∈ S, u ≠ T.root → T.parent u ∈ S := tc.2.2.2.2.2
    have hS_ne : S.Nonempty := ⟨(tc.1.eval (r, 0)).1, Finset.mem_image.mpr ⟨r, hrM, rfl⟩⟩
    have hS_root : T.root ∈ S := T.root_mem_of_upperClosed hS_ne hS_upper
    have hS_card : S.card ≤ k := Finset.card_image_le.trans hsupp
    have hf_snd : ∀ v ∈ M, (tc.1.eval (v, 0)).2 = 0 := tc.2.2.2.2.1
    have hf_inj : Set.InjOn (fun v ↦ (tc.1.eval (v, 0)).1) M := by
      intro v₁ hv₁ v₂ hv₂ heq
      exact congrArg Prod.fst (tc.1.eval.injective
        (Prod.ext heq ((hf_snd v₁ hv₁).trans (hf_snd v₂ hv₂).symm)))
    have hπ_M : ∀ v : V, v ∈ M → π v ∈ M := by
      intro v hv
      have hne := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne (π.injective h)⟩
    let fMap : ↥(M : Set V) → ↥(S : Set V) :=
      fun x ↦ ⟨(tc.1.eval (x.1, 0)).1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
    have hf_bij : Function.Bijective fMap := by
      refine ⟨fun x₁ x₂ h ↦ Subtype.ext (hf_inj x₁.2 x₂.2 (congrArg Subtype.val h)), fun y ↦ ?_⟩
      rcases Finset.mem_image.mp y.2 with ⟨v, hv, hv_eq⟩
      exact ⟨⟨v, hv⟩, Subtype.ext hv_eq⟩
    let fEquiv : ↥(M : Set V) ≃ ↥(S : Set V) := Equiv.ofBijective fMap hf_bij
    let πM : Equiv.Perm ↥(M : Set V) :=
      Equiv.ofBijective (fun x ↦ ⟨π x.1, hπ_M x.1 x.2⟩)
        (Finite.injective_iff_bijective.mp fun x₁ x₂ h ↦
          Subtype.ext (π.injective (congrArg Subtype.val h)))
    let πS : Equiv.Perm ↥(S : Set V) := (fEquiv.symm.trans πM).trans fEquiv
    let T_S := T.restrictUpperClosed (S : Set V) hS_root hS_upper
    let sub := treeRoute T_S s_park s_done s_train hpd hpt hdt πS
    let Q₂ : SwapProtocol G a := sub.1.liftInduced (S : Set V)
    have hQ₂_depth : Q₂.depth ≤ 16 * k := by
      rw [SwapProtocol.depth_liftInduced]
      have hsub := sub.2.1
      have hcardS : Fintype.card ↥(S : Set V) = S.card := by
        convert Fintype.card_ofFinset S (fun _ ↦ Finset.mem_coe.symm)
      omega
    let P_all : SwapProtocol G a := Q₁.append (Q₂.append Q₁.reverse)
    have hP_depth : P_all.depth ≤ 4 * G.diam + 16 * k := by
      simp only [P_all, SwapProtocol.depth_append, SwapProtocol.depth_reverse]
      omega
    have hP_impl : P_all.Implements π := by
      rw [SwapProtocol.implements_iff]
      intro v
      change (Q₁.append (Q₂.append Q₁.reverse)).eval (v, 0) = (π v, 0)
      rw [SwapProtocol.eval_append, Equiv.trans_apply]
      by_cases hvM : v ∈ M
      · have hQ1v : Q₁.eval (v, 0) = ((fEquiv ⟨v, hvM⟩).1, 0) := by
          simp only [Q₁, L_unm, P_clust, SwapProtocol.eval_append, SwapProtocol.eval_ofLocal,
            Equiv.trans_apply, SwapLayer.localSitePerm_apply, hvM, ↓reduceIte,
            Equiv.Perm.one_apply, FullSwapProtocol.eval_toSwapProtocol, fEquiv, fMap,
            Equiv.ofBijective_apply]
          exact Prod.ext rfl (hf_snd v hvM)
        have hQ1π : Q₁.eval (π v, 0) = ((fEquiv ⟨π v, hπ_M v hvM⟩).1, 0) := by
          simp only [Q₁, L_unm, P_clust, SwapProtocol.eval_append, SwapProtocol.eval_ofLocal,
            Equiv.trans_apply, SwapLayer.localSitePerm_apply, hπ_M v hvM, ↓reduceIte,
            Equiv.Perm.one_apply, FullSwapProtocol.eval_toSwapProtocol, fEquiv, fMap,
            Equiv.ofBijective_apply]
          exact Prod.ext rfl (hf_snd (π v) (hπ_M v hvM))
        rw [hQ1v, SwapProtocol.eval_append, Equiv.trans_apply,
          SwapProtocol.eval_liftInduced_mem (S : Set V) sub.1 (fEquiv ⟨v, hvM⟩).2 0,
          (SwapProtocol.implements_iff _ _).mp sub.2.2.1 (fEquiv ⟨v, hvM⟩)]
        have hπS_eq : πS (fEquiv ⟨v, hvM⟩) = fEquiv ⟨π v, hπ_M v hvM⟩ := by
          simp only [πS, Equiv.trans_apply, Equiv.symm_apply_apply]
          rfl
        rw [hπS_eq, ← hQ1π, SwapProtocol.eval_reverse, Equiv.symm_apply_apply]
      · have hπv : π v = v := by
          by_contra hne
          exact hvM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hQ1v : Q₁.eval (v, 0) = (v, s_unm.succ) := by
          simp only [Q₁, L_unm, P_clust, SwapProtocol.eval_append, SwapProtocol.eval_ofLocal,
            Equiv.trans_apply, SwapLayer.localSitePerm_apply, hvM, ↓reduceIte,
            Equiv.swap_apply_left, FullSwapProtocol.eval_toSwapProtocol]
          exact tc.2.2.2.1 v s_unm.succ hu0 hut
        have hQ2_fix : Q₂.eval (v, s_unm.succ) = (v, s_unm.succ) := by
          by_cases hvS : v ∈ (S : Set V)
          · rw [SwapProtocol.eval_liftInduced_mem (S : Set V) sub.1 hvS s_unm.succ,
              sub.2.2.2 ⟨v, hvS⟩ s_unm.succ hu0 hup hud hut]
          · exact SwapProtocol.eval_liftInduced_not_mem (S : Set V) sub.1 hvS s_unm.succ
        rw [hQ1v, SwapProtocol.eval_append, Equiv.trans_apply, hQ2_fix, ← hQ1v,
          SwapProtocol.eval_reverse, Equiv.symm_apply_apply, hπv]
    exact (swapRoutingTime_le_of_implements P_all hP_impl).trans hP_depth
  · have hπ1 : π = 1 := by
      ext v
      by_contra hne
      exact hMne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    subst hπ1
    exact (swapRoutingTime_le_of_implements (SwapProtocol.id G a) SwapProtocol.implements_id).trans
      (by simp)

/-- **Theorem 3.5** (`th:sparse`): on any connected finite graph `G` with `4 ≤ a` ancillas per
vertex, `sparseSwapRoutingTime G a k ≤ 4 * G.diam + 16 * k`. -/
theorem sparseSwapRoutingTime_le_diam_add_card {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {a : ℕ} (ha : 4 ≤ a) (k : ℕ) :
    sparseSwapRoutingTime G a k ≤ 4 * G.diam + 16 * k :=
  sparseSwapRoutingTime_le fun _ hπ ↦ swapRoutingTime_le_of_support_card hconn ha hπ

end SparseRouting

/-! ### 2. Collision-Free Greedy Path Delay Scheduler -/

section DelayScheduler

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- Existence of a greedy delay assignment `r : V → ℕ` in `{0, ..., 3 * (L + 1) * c}` separating
every pair of distinct paths in `S` by at least 2 ticks at every shared vertex. -/
private theorem exists_separated_delays {π : Equiv.Perm V}
    (S : Finset V) (P : ∀ u : V, G.Walk u (π u)) (L c : ℕ)
    (hpath : ∀ u ∈ S, (P u).IsPath)
    (hlen : ∀ u ∈ S, (P u).length ≤ L)
    (hcong : ∀ w : V, (S.filter fun u ↦ w ∈ (P u).support).card ≤ c) :
    ∃ r : V → ℕ,
      (∀ u ∈ S, r u < 3 * (L + 1) * c + 1) ∧
      ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
        ∀ i₁ ≤ (P u₁).length, ∀ i₂ ≤ (P u₂).length,
          (P u₁).getVert i₁ = (P u₂).getVert i₂ →
          r u₁ + i₁ ≠ r u₂ + i₂ ∧
          r u₁ + i₁ + 1 ≠ r u₂ + i₂ ∧
          r u₁ + i₁ ≠ r u₂ + i₂ + 1 := by
  classical
  let B : ℕ := 3 * (L + 1) * c + 1
  suffices h : ∀ T : Finset V, T ⊆ S →
      ∃ r : V → ℕ,
        (∀ u ∈ T, r u < B) ∧
        ∀ u₁ ∈ T, ∀ u₂ ∈ T, u₁ ≠ u₂ →
          ∀ i₁ ≤ (P u₁).length, ∀ i₂ ≤ (P u₂).length,
            (P u₁).getVert i₁ = (P u₂).getVert i₂ →
            r u₁ + i₁ ≠ r u₂ + i₂ ∧
            r u₁ + i₁ + 1 ≠ r u₂ + i₂ ∧
            r u₁ + i₁ ≠ r u₂ + i₂ + 1 by
    exact h S (Finset.Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ ↦ 0, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | insert u T huT ih =>
    intro hsub
    have huS : u ∈ S := hsub (Finset.mem_insert_self u T)
    have hTS : T ⊆ S := (Finset.subset_insert u T).trans hsub
    obtain ⟨r, hrB, hrSep⟩ := ih hTS
    -- Collect all delays `d < B` conflicting with some vertex of `P u` and some `v ∈ T`
    let badPair (i₁ : Fin ((P u).length + 1)) (v : V) : Finset ℕ :=
      (Finset.range B).filter fun d ↦
        ∃ i₂ ≤ (P v).length, (P u).getVert i₁.1 = (P v).getVert i₂ ∧
          (d + i₁.1 = r v + i₂ ∨ d + i₁.1 + 1 = r v + i₂ ∨ d + i₁.1 = r v + i₂ + 1)
    have hbadPair_card : ∀ (i₁ : Fin ((P u).length + 1)) (v : V),
        v ∈ T → (badPair i₁ v).card ≤ 3 := by
      intro i₁ v hvT
      have hvS : v ∈ S := hTS hvT
      by_cases hmem : (P u).getVert i₁.1 ∈ (P v).support
      · obtain ⟨i₂, hi₂_eq, hi₂_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
        have huniq : ∀ j ≤ (P v).length, (P u).getVert i₁.1 = (P v).getVert j → j = i₂ := by
          intro j hj hjeq
          have h1 : (P v).getVert j = (P v).getVert i₂ := hjeq.symm.trans hi₂_eq.symm
          exact (hpath v hvS).getVert_injOn (by simpa using hj) (by simpa using hi₂_le) h1
        let target : Finset ℕ :=
          {r v + i₂ - i₁.1, r v + i₂ + 1 - i₁.1, r v + i₂ - (i₁.1 + 1)}
        have hsub_t : badPair i₁ v ⊆ target := by
          intro d hd
          rcases (Finset.mem_filter.mp hd).2 with ⟨j, hj, hjeq, hbad⟩
          have hj_eq : j = i₂ := huniq j hj hjeq
          subst hj_eq
          simp only [target, Finset.mem_insert, Finset.mem_singleton]
          rcases hbad with h1 | h2 | h3
          · left; omega
          · right; right; omega
          · right; left; omega
        refine (Finset.card_le_card hsub_t).trans ?_
        exact (Finset.card_insert_le _ _).trans (by
          have := Finset.card_insert_le (r v + i₂ + 1 - i₁.1) {r v + i₂ - (i₁.1 + 1)}
          simp at this ⊢; omega)
      · have hemp : badPair i₁ v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro d hd
          rcases (Finset.mem_filter.mp hd).2 with ⟨j, hj, hjeq, _⟩
          exact hmem (hjeq ▸ SimpleGraph.Walk.getVert_mem_support (P v) j)
        rw [hemp]; simp
    let hits (i₁ : Fin ((P u).length + 1)) : Finset V :=
      T.filter fun v ↦ (P u).getVert i₁.1 ∈ (P v).support
    have hhits_card : ∀ i₁ : Fin ((P u).length + 1), (hits i₁).card + 1 ≤ c := by
      intro i₁
      have hu_hit : u ∈ S.filter fun v ↦ (P u).getVert i₁.1 ∈ (P v).support :=
        Finset.mem_filter.mpr ⟨huS, SimpleGraph.Walk.getVert_mem_support (P u) i₁.1⟩
      have hsub_h : insert u (hits i₁) ⊆ S.filter fun v ↦ (P u).getVert i₁.1 ∈ (P v).support := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hu_hit
        · exact Finset.mem_filter.mpr ⟨hTS (Finset.mem_filter.mp hv').1,
            (Finset.mem_filter.mp hv').2⟩
      have hu_not_hits : u ∉ hits i₁ := fun h ↦ huT (Finset.mem_filter.mp h).1
      have hle := Finset.card_le_card hsub_h
      rw [Finset.card_insert_of_notMem hu_not_hits] at hle
      exact hle.trans (hcong ((P u).getVert i₁.1))
    let Bad : Finset ℕ := Finset.univ.biUnion fun i₁ : Fin ((P u).length + 1) ↦
      (hits i₁).biUnion fun v ↦ badPair i₁ v
    have hBad_lt : Bad.card < B := by
      have h1 : Bad.card ≤ ∑ i₁ : Fin ((P u).length + 1),
          ((hits i₁).biUnion fun v ↦ badPair i₁ v).card := Finset.card_biUnion_le
      have h2 : ∀ i₁ : Fin ((P u).length + 1),
          ((hits i₁).biUnion fun v ↦ badPair i₁ v).card ≤ 3 * (c - 1) := by
        intro i₁
        calc ((hits i₁).biUnion fun v ↦ badPair i₁ v).card
            ≤ ∑ v ∈ hits i₁, (badPair i₁ v).card := Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ hits i₁, 3 :=
              Finset.sum_le_sum fun v hv ↦ hbadPair_card i₁ v (Finset.mem_filter.mp hv).1
          _ = (hits i₁).card * 3 := by simp
          _ ≤ (c - 1) * 3 := by have := hhits_card i₁; exact Nat.mul_le_mul_right 3 (by omega)
          _ = 3 * (c - 1) := Nat.mul_comm _ _
      have h3 : Bad.card ≤ ((P u).length + 1) * (3 * (c - 1)) := by
        calc Bad.card
            ≤ ∑ _i₁ : Fin ((P u).length + 1), 3 * (c - 1) :=
              h1.trans (Finset.sum_le_sum fun i₁ _ ↦ h2 i₁)
          _ = ((P u).length + 1) * (3 * (c - 1)) := by simp
      have hlen_u : (P u).length + 1 ≤ L + 1 := Nat.add_le_add_right (hlen u huS) 1
      have hc1 : 1 ≤ c := by
        have := hhits_card ⟨0, Nat.zero_lt_succ _⟩; omega
      have hmul : ((P u).length + 1) * (3 * (c - 1)) ≤ (L + 1) * (3 * (c - 1)) :=
        Nat.mul_le_mul_right _ hlen_u
      have hB_eq : B = 3 * (L + 1) * (c - 1) + 3 * (L + 1) + 1 := by
        dsimp only [B]
        have : c = (c - 1) + 1 := by omega
        calc 3 * (L + 1) * c + 1
            = 3 * (L + 1) * ((c - 1) + 1) + 1 := by rw [← this]
          _ = 3 * (L + 1) * (c - 1) + 3 * (L + 1) + 1 := by ring
      have hlhs : (L + 1) * (3 * (c - 1)) = 3 * (L + 1) * (c - 1) := by ring
      omega
    have hrem : (Finset.range B \ Bad).Nonempty := by
      refine Finset.sdiff_nonempty.mpr fun hsub' ↦ ?_
      have := Finset.card_le_card hsub'
      rw [Finset.card_range] at this
      omega
    obtain ⟨d, hd_mem⟩ := hrem
    obtain ⟨hd_lt, hd_not_bad⟩ := Finset.mem_sdiff.mp hd_mem
    rw [Finset.mem_range] at hd_lt
    refine ⟨fun x ↦ if x = u then d else r x, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · simp [hd_lt]
      · have hxu : x ≠ u := fun h ↦ huT (h ▸ hxT)
        simp [hxu, hrB x hxT]
    · intro u₁ hu₁ u₂ hu₂ hne i₁ hi₁ i₂ hi₂ heq
      have hnot_conf : ∀ (v : V) (hvT : v ∈ T) (j₁ : ℕ) (hj₁ : j₁ ≤ (P u).length)
          (j₂ : ℕ) (hj₂ : j₂ ≤ (P v).length),
          (P u).getVert j₁ = (P v).getVert j₂ →
          d + j₁ ≠ r v + j₂ ∧ d + j₁ + 1 ≠ r v + j₂ ∧ d + j₁ ≠ r v + j₂ + 1 := by
        intro v hvT j₁ hj₁ j₂ hj₂ hveq
        have hv_hit : v ∈ hits ⟨j₁, Nat.lt_succ_of_le hj₁⟩ :=
          Finset.mem_filter.mpr ⟨hvT, hveq ▸ SimpleGraph.Walk.getVert_mem_support (P v) j₂⟩
        have hnot_in : d ∉ badPair ⟨j₁, Nat.lt_succ_of_le hj₁⟩ v := fun h ↦
          hd_not_bad (Finset.mem_biUnion.mpr ⟨⟨j₁, Nat.lt_succ_of_le hj₁⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨v, hv_hit, h⟩⟩)
        have hcond :
            ¬(d + j₁ = r v + j₂ ∨ d + j₁ + 1 = r v + j₂ ∨ d + j₁ = r v + j₂ + 1) := by
          intro hdisj
          exact hnot_in (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hd_lt, j₂, hj₂, hveq, hdisj⟩)
        tauto
      rcases Finset.mem_insert.mp hu₁ with h1 | hu₁T <;>
        rcases Finset.mem_insert.mp hu₂ with h2 | hu₂T
      · exact (hne (h1.trans h2.symm)).elim
      · have hne2 : u₂ ≠ u := fun h ↦ huT (h ▸ hu₂T)
        subst h1
        simp only [↓reduceIte, hne2]
        exact hnot_conf u₂ hu₂T i₁ hi₁ i₂ hi₂ heq
      · have hne1 : u₁ ≠ u := fun h ↦ huT (h ▸ hu₁T)
        subst h2
        simp only [↓reduceIte, hne1]
        have hsym := hnot_conf u₁ hu₁T i₂ hi₂ i₁ hi₁ heq.symm
        exact ⟨hsym.1.symm, hsym.2.2.symm, hsym.2.1.symm⟩
      · have hne1 : u₁ ≠ u := fun h ↦ huT (h ▸ hu₁T)
        have hne2 : u₂ ≠ u := fun h ↦ huT (h ▸ hu₂T)
        simp only [hne1, hne2, ↓reduceIte]
        exact hrSep u₁ hu₁T u₂ hu₂T hne i₁ hi₁ i₂ hi₂ heq

/-- **Collision-Free Greedy Delay Scheduler**: routes all tokens in `S` along simple paths
`P u : G.Walk u (π u)` of length `≤ L` and total vertex congestion `≤ c` into `(π u, s_done.succ)`
in depth `3 * (L + 1) * c + L + 1`, leaving all `v ∉ S` at `(v, 0)` and leaving every ancilla slot
`k ∉ {0, s_run.succ, s_done.succ}` pointwise fixed. -/
noncomputable def delayScheduleProto {π : Equiv.Perm V}
    (S : Finset V) (P : ∀ u : V, G.Walk u (π u)) (L c : ℕ)
    (hpath : ∀ u ∈ S, (P u).IsPath)
    (hlen : ∀ u ∈ S, (P u).length ≤ L)
    (hcong : ∀ w : V, (S.filter fun u ↦ w ∈ (P u).support).card ≤ c)
    (s_run s_done : Fin a) (hrd : s_run ≠ s_done) :
    { Q : SwapProtocol G a //
      Q.depth = 3 * (L + 1) * c + L + 1 ∧
      (∀ u ∈ S, Q.eval (u, 0) = (π u, s_done.succ)) ∧
      (∀ v ∉ S, Q.eval (v, 0) = (v, 0)) ∧
      (∀ v, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s_run.succ → k ≠ s_done.succ →
        Q.eval (v, k) = (v, k)) } := by
  classical
  have hdel := exists_separated_delays S P L c hpath hlen hcong
  let r : V → ℕ := hdel.choose
  have hrB : ∀ u ∈ S, r u < 3 * (L + 1) * c + 1 := hdel.choose_spec.1
  have hrSep : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
      ∀ i₁ ≤ (P u₁).length, ∀ i₂ ≤ (P u₂).length,
        (P u₁).getVert i₁ = (P u₂).getVert i₂ →
        r u₁ + i₁ ≠ r u₂ + i₂ ∧
        r u₁ + i₁ + 1 ≠ r u₂ + i₂ ∧
        r u₁ + i₁ ≠ r u₂ + i₂ + 1 := hdel.choose_spec.2
  have hr0 : s_run.succ ≠ 0 := Fin.succ_ne_zero s_run
  have hd0 : s_done.succ ≠ 0 := Fin.succ_ne_zero s_done
  have hrd' : s_run.succ ≠ s_done.succ := fun h ↦ hrd (Fin.succ_injective _ h)
  let S_zero : Finset V := S.filter fun u ↦ (P u).length = 0
  let S_pos : Finset V := S.filter fun u ↦ 0 < (P u).length
  let T : ℕ := 3 * (L + 1) * c + L + 1
  let SchedInv (Q : SwapProtocol G a) (t : ℕ) : Prop :=
    Q.depth = t ∧
    (∀ v, ∀ k : Fin (a + 1), k ≠ 0 → k ≠ s_run.succ → k ≠ s_done.succ →
      Q.eval (v, k) = (v, k)) ∧
    (∀ v ∉ S, Q.eval (v, 0) = (v, 0)) ∧
    (∀ u ∈ S_zero, Q.eval (u, 0) = (π u, s_done.succ)) ∧
    (∀ u ∈ S_pos,
      (t ≤ r u → Q.eval (u, 0) = (u, 0)) ∧
      (r u < t → t < r u + (P u).length →
        Q.eval (u, 0) = ((P u).getVert (t - r u), s_run.succ)) ∧
      (r u + (P u).length ≤ t → Q.eval (u, 0) = (π u, s_done.succ)))
  have hrec : ∀ t : ℕ, { Q : SwapProtocol G a // SchedInv Q t } := by
    intro t
    induction t with
    | zero =>
      let Q₀ : SwapProtocol G a :=
        SwapProtocol.ofLocal G (fun v ↦ if v ∈ S_zero then Equiv.swap 0 s_done.succ else 1)
      refine ⟨Q₀, SwapProtocol.depth_ofLocal _, ?_, ?_, ?_, ?_⟩
      · intro v k hk0 _ hkd
        simp only [Q₀, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
        split_ifs
        · simp [Equiv.swap_apply_of_ne_of_ne hk0 hkd]
        · rfl
      · intro v hv
        have hv0 : v ∉ S_zero := fun h ↦ hv (Finset.mem_filter.mp h).1
        simp [Q₀, hv0]
      · intro u hu
        have hlen0 : (P u).length = 0 := (Finset.mem_filter.mp hu).2
        have hπu : u = π u := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
        simp [Q₀, hu, ← hπu]
      · intro u hu
        have hpos : 0 < (P u).length := (Finset.mem_filter.mp hu).2
        have hu0 : u ∉ S_zero := fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
        exact ⟨fun _ ↦ by simp [Q₀, hu0], fun h1 _ ↦ by omega, fun h ↦ by omega⟩
    | succ t ih =>
      rcases ih with ⟨Q, hinv⟩
      -- 1. Depth-0 pre-launch at `u ∈ S_pos` with `r u = t`
      let L_launch : SwapProtocol G a := SwapProtocol.ofLocal G fun v ↦
        if v ∈ S_pos ∧ r v = t then Equiv.swap 0 s_run.succ else 1
      -- 2. Depth-1 disjoint edge swaps in slot `s_run.succ` for all active tokens at tick `t`
      let Act : Finset V := S_pos.filter fun u ↦ r u ≤ t ∧ t < r u + (P u).length
      let E_t : List (V × V) := Act.toList.map fun u ↦
        ((P u).getVert (t - r u), (P u).getVert (t - r u + 1))
      have hE_nodup : (E_t.flatMap fun e ↦ [e.1, e.2]).Nodup := by
        rw [List.flatMap_map, List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro u hu
          have huA := Finset.mem_toList.mp hu
          have hlt : t - r u < (P u).length := by
            have := (Finset.mem_filter.mp huA).2; omega
          have hadj := SimpleGraph.Walk.adj_getVert_succ (P u) hlt
          simp [hadj.ne]
        · refine (Finset.nodup_toList Act).pairwise_of_forall_ne fun u₁ hu₁ u₂ hu₂ hne ↦ ?_
          have hu₁A := Finset.mem_toList.mp hu₁
          have hu₂A := Finset.mem_toList.mp hu₂
          have h1 := (Finset.mem_filter.mp hu₁A).2
          have h2 := (Finset.mem_filter.mp hu₂A).2
          have hu₁S : u₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁A).1).1
          have hu₂S : u₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂A).1).1
          intro x hx₁ hx₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with heq | heq
          · have hs :=
              hrSep u₁ hu₁S u₂ hu₂S hne (t - r u₁) (by omega) (t - r u₂) (by omega) heq
            omega
          · have hs :=
              hrSep u₁ hu₁S u₂ hu₂S hne (t - r u₁) (by omega) (t - r u₂ + 1) (by omega) heq
            omega
          · have hs :=
              hrSep u₁ hu₁S u₂ hu₂S hne (t - r u₁ + 1) (by omega) (t - r u₂) (by omega) heq
            omega
          · have hs :=
              hrSep u₁ hu₁S u₂ hu₂S hne (t - r u₁ + 1) (by omega) (t - r u₂ + 1) (by omega) heq
            omega
      have hE_adj : ∀ e ∈ E_t, G.Adj e.1 e.2 := by
        intro e he
        rw [List.mem_map] at he
        rcases he with ⟨u, hu, rfl⟩
        have huA := Finset.mem_toList.mp hu
        have h1 := (Finset.mem_filter.mp huA).2
        exact SimpleGraph.Walk.adj_getVert_succ (P u) (by omega)
      let L_layer : SwapLayer G := SwapLayer.ofDisjointEdges E_t hE_nodup hE_adj
      let P_step : SwapProtocol G a :=
        (SwapProtocol.ofLayer L_layer a).conjugateLocal (fun _ ↦ Equiv.swap 0 s_run.succ)
      have hP_step_run : ∀ u ∈ Act,
          P_step.eval ((P u).getVert (t - r u), s_run.succ) =
            ((P u).getVert (t - r u + 1), s_run.succ) := by
        intro u hu
        have hmem : ((P u).getVert (t - r u), (P u).getVert (t - r u + 1)) ∈ E_t :=
          List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩
        rw [SwapProtocol.eval_conjugateLocal, SwapProtocol.eval_ofLayer]
        simp only [L_layer, Equiv.swap_apply_right, SwapLayer.toSitePerm_zero,
          SwapLayer.ofDisjointEdges_perm_fst E_t hE_nodup hE_adj hmem,
          Equiv.symm_swap, Equiv.swap_apply_left]
      have hP_step_other : ∀ (v : V) (k : Fin (a + 1)), k ≠ s_run.succ →
          P_step.eval (v, k) = (v, k) := by
        intro v k hkr
        rw [SwapProtocol.eval_conjugateLocal, SwapProtocol.eval_ofLayer]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Equiv.swap_apply_left, SwapLayer.toSitePerm_ne_zero _ _ _ hr0,
            Equiv.symm_swap, Equiv.swap_apply_right]
        · simp only [Equiv.swap_apply_of_ne_of_ne hk0 hkr, SwapLayer.toSitePerm_ne_zero _ _ _ hk0,
            Equiv.symm_swap]
      -- 3. Depth-0 post-land at `π u` for `u ∈ S_pos` with `r u + (P u).length = t + 1`
      let L_land : SwapProtocol G a := SwapProtocol.ofLocal G fun w ↦
        if ∃ u ∈ S_pos, r u + (P u).length = t + 1 ∧ π u = w then
          Equiv.swap s_run.succ s_done.succ
        else 1
      let Q₁ := ((Q.append L_launch).append P_step).append L_land
      refine ⟨Q₁, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Q₁, L_launch, P_step, L_land, SwapProtocol.depth_append,
          SwapProtocol.depth_ofLocal, SwapProtocol.depth_conjugateLocal, SwapProtocol.depth_ofLayer]
        have := hinv.1; omega
      · intro v k hk0 hkr hkd
        have hl1 : L_launch.eval (v, k) = (v, k) := by
          simp only [L_launch, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
          split_ifs
          · simp [Equiv.swap_apply_of_ne_of_ne hk0 hkr]
          · rfl
        have hl2 : L_land.eval (v, k) = (v, k) := by
          simp only [L_land, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
          split_ifs
          · simp [Equiv.swap_apply_of_ne_of_ne hkr hkd]
          · rfl
        simp only [Q₁, SwapProtocol.eval_append, Equiv.trans_apply,
          hinv.2.1 v k hk0 hkr hkd, hl1, hP_step_other v k hkr, hl2]
      · intro v hv
        have hvnot : ¬(v ∈ S_pos ∧ r v = t) := fun h ↦ hv (Finset.mem_filter.mp h.1).1
        have hl1 : L_launch.eval (v, 0) = (v, 0) := by simp [L_launch, hvnot]
        have hl2 : L_land.eval (v, 0) = (v, 0) := by
          simp only [L_land, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
          split_ifs
          · simp [Equiv.swap_apply_of_ne_of_ne hr0.symm hd0.symm]
          · rfl
        simp only [Q₁, SwapProtocol.eval_append, Equiv.trans_apply, hinv.2.2.1 v hv, hl1,
          hP_step_other v 0 hr0.symm, hl2]
      · intro u hu
        have huS : u ∈ S := (Finset.mem_filter.mp hu).1
        have hlen0 : (P u).length = 0 := (Finset.mem_filter.mp hu).2
        have hl1 : L_launch.eval (π u, s_done.succ) = (π u, s_done.succ) := by
          simp only [L_launch, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
          split_ifs
          · simp [Equiv.swap_apply_of_ne_of_ne hd0 hrd'.symm]
          · rfl
        have hnot_land : ¬∃ v ∈ S_pos, r v + (P v).length = t + 1 ∧ π v = π u := by
          rintro ⟨v, hvP, _, hπeq⟩
          have hvu : v = u := π.injective hπeq
          have := (Finset.mem_filter.mp (hvu ▸ hvP)).2
          omega
        have hl2 : L_land.eval (π u, s_done.succ) = (π u, s_done.succ) := by
          simp only [L_land, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply, hnot_land,
            ↓reduceIte, Equiv.Perm.one_apply]
        simp only [Q₁, SwapProtocol.eval_append, Equiv.trans_apply, hinv.2.2.2.1 u hu, hl1,
          hP_step_other (π u) s_done.succ hrd'.symm, hl2]
      · intro u hu
        have huS : u ∈ S := (Finset.mem_filter.mp hu).1
        have hpos : 0 < (P u).length := (Finset.mem_filter.mp hu).2
        refine ⟨?_, ?_, ?_⟩
        · intro hle
          have hrt : r u ≠ t := by omega
          have hl1 : L_launch.eval (u, 0) = (u, 0) := by simp [L_launch, hrt]
          have hl2 : L_land.eval (u, 0) = (u, 0) := by
            simp only [L_land, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
            split_ifs
            · simp [Equiv.swap_apply_of_ne_of_ne hr0.symm hd0.symm]
            · rfl
          simp only [Q₁, SwapProtocol.eval_append, Equiv.trans_apply,
            (hinv.2.2.2.2 u hu).1 (by omega), hl1, hP_step_other u 0 hr0.symm, hl2]
        · intro hgt hlt
          have huA : u ∈ Act := Finset.mem_filter.mpr ⟨hu, by omega, by omega⟩
          have hpre : (Q.append L_launch).eval (u, 0) = ((P u).getVert (t - r u), s_run.succ) := by
            rw [SwapProtocol.eval_append, Equiv.trans_apply]
            by_cases hrt : r u = t
            · rw [(hinv.2.2.2.2 u hu).1 (by omega)]
              simp [L_launch, hu, hrt]
            · rw [(hinv.2.2.2.2 u hu).2.1 (by omega) (by omega)]
              have hnot_l :
                  ¬((P u).getVert (t - r u) ∈ S_pos ∧ r ((P u).getVert (t - r u)) = t) := by
                rintro ⟨hwP, hrw⟩
                let w := (P u).getVert (t - r u)
                have hrw' : r w = t := hrw
                have hwS : w ∈ S := (Finset.mem_filter.mp hwP).1
                have hne : u ≠ w := by intro h; rw [← h] at hrw'; omega
                have h0 : (P w).getVert 0 = w := SimpleGraph.Walk.getVert_zero (P w)
                have hs := hrSep u huS w hwS hne (t - r u) (by omega) 0 (Nat.zero_le _) h0.symm
                omega
              simp [L_launch, hnot_l]
          have hsub1 : t - r u + 1 = t + 1 - r u := by omega
          have hnot_land : ¬∃ v ∈ S_pos,
              r v + (P v).length = t + 1 ∧ π v = (P u).getVert (t + 1 - r u) := by
            rintro ⟨v, hvP, hrv, hπv⟩
            have hvS : v ∈ S := (Finset.mem_filter.mp hvP).1
            have hne : u ≠ v := by intro h; subst h; omega
            have hlast : (P v).getVert (P v).length = π v := SimpleGraph.Walk.getVert_length (P v)
            have hs := hrSep u huS v hvS hne (t + 1 - r u) (by omega) (P v).length le_rfl
              (hπv.symm.trans hlast.symm)
            omega
          rw [show Q₁ = ((Q.append L_launch).append P_step).append L_land from rfl,
            SwapProtocol.eval_append, Equiv.trans_apply, SwapProtocol.eval_append,
            Equiv.trans_apply, hpre, hP_step_run u huA, hsub1]
          simp only [L_land, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply, hnot_land,
            ↓reduceIte, Equiv.Perm.one_apply]
        · intro hge
          by_cases hprev : r u + (P u).length ≤ t
          · have hq := (hinv.2.2.2.2 u hu).2.2 hprev
            have hl1 : L_launch.eval (π u, s_done.succ) = (π u, s_done.succ) := by
              simp only [L_launch, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply]
              split_ifs
              · simp [Equiv.swap_apply_of_ne_of_ne hd0 hrd'.symm]
              · rfl
            have hnot_land : ¬∃ v ∈ S_pos, r v + (P v).length = t + 1 ∧ π v = π u := by
              rintro ⟨v, _, hrv, hπeq⟩
              have hvu : v = u := π.injective hπeq
              subst hvu; omega
            have hl2 : L_land.eval (π u, s_done.succ) = (π u, s_done.succ) := by
              simp only [L_land, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply,
                hnot_land, ↓reduceIte, Equiv.Perm.one_apply]
            simp only [Q₁, SwapProtocol.eval_append, Equiv.trans_apply, hq, hl1,
              hP_step_other (π u) s_done.succ hrd'.symm, hl2]
          · have heq_t : r u + (P u).length = t + 1 := by omega
            have huA : u ∈ Act := Finset.mem_filter.mpr ⟨hu, by omega, by omega⟩
            have hpre : (Q.append L_launch).eval (u, 0) =
                ((P u).getVert (t - r u), s_run.succ) := by
              rw [SwapProtocol.eval_append, Equiv.trans_apply]
              by_cases hrt : r u = t
              · rw [(hinv.2.2.2.2 u hu).1 (by omega)]
                simp [L_launch, hu, hrt]
              · rw [(hinv.2.2.2.2 u hu).2.1 (by omega) (by omega)]
                have hnot_l :
                    ¬((P u).getVert (t - r u) ∈ S_pos ∧ r ((P u).getVert (t - r u)) = t) := by
                  rintro ⟨hwP, hrw⟩
                  let w := (P u).getVert (t - r u)
                  have hrw' : r w = t := hrw
                  have hwS : w ∈ S := (Finset.mem_filter.mp hwP).1
                  have hne : u ≠ w := by intro h; rw [← h] at hrw'; omega
                  have h0 : (P w).getVert 0 = w := SimpleGraph.Walk.getVert_zero (P w)
                  have hs := hrSep u huS w hwS hne (t - r u) (by omega) 0 (Nat.zero_le _) h0.symm
                  omega
                simp [L_launch, hnot_l]
            have hlast : (P u).getVert (t - r u + 1) = π u := by
              have hlen_eq : t - r u + 1 = (P u).length := by omega
              rw [hlen_eq, SimpleGraph.Walk.getVert_length]
            have hland : ∃ v ∈ S_pos, r v + (P v).length = t + 1 ∧ π v = π u :=
              ⟨u, hu, heq_t, rfl⟩
            rw [show Q₁ = ((Q.append L_launch).append P_step).append L_land from rfl,
              SwapProtocol.eval_append, Equiv.trans_apply, SwapProtocol.eval_append,
              Equiv.trans_apply, hpre, hP_step_run u huA, hlast]
            simp only [L_land, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply, hland,
              ↓reduceIte, Equiv.swap_apply_left]
  let res := hrec T
  refine ⟨res.1, res.2.1, ?_, res.2.2.2.1, res.2.2.1⟩
  intro u hu
  by_cases h0 : (P u).length = 0
  · exact res.2.2.2.2.1 u (Finset.mem_filter.mpr ⟨hu, h0⟩)
  · have hpos : 0 < (P u).length := Nat.pos_of_ne_zero h0
    have hle : r u + (P u).length ≤ T := by
      have h1 := hrB u hu
      have h2 := hlen u hu
      dsimp only [T]
      omega
    exact (res.2.2.2.2.2 u (Finset.mem_filter.mpr ⟨hu, hpos⟩)).2.2 hle

/-- Route a full permutation `π` along simple paths of length `≤ L` and total vertex congestion
`≤ c` in swap depth `≤ 3 * (L + 1) * c + L + 1` using `2 ≤ a` ancillas per vertex. -/
theorem swapRoutingTime_le_of_paths_congestion [Fintype V] {π : Equiv.Perm V}
    (P : ∀ u : V, G.Walk u (π u)) (L c : ℕ) {ha : 2 ≤ a}
    (hpath : ∀ u : V, (P u).IsPath)
    (hlen : ∀ u : V, (P u).length ≤ L)
    (hcong : ∀ w : V, (Finset.univ.filter fun u ↦ w ∈ (P u).support).card ≤ c) :
    swapRoutingTime G a π ≤ 3 * (L + 1) * c + L + 1 := by
  let s_run : Fin a := ⟨0, by omega⟩
  let s_done : Fin a := ⟨1, by omega⟩
  have hrd : s_run ≠ s_done := by simp [s_run, s_done]
  let sched := delayScheduleProto Finset.univ P L c (fun u _ ↦ hpath u) (fun u _ ↦ hlen u) hcong
    s_run s_done hrd
  let L_fin : SwapProtocol G a := SwapProtocol.ofLocal G (fun _ ↦ Equiv.swap 0 s_done.succ)
  let P_all := sched.1.append L_fin
  have hdepth : P_all.depth = 3 * (L + 1) * c + L + 1 := by
    simp [P_all, L_fin, sched.2.1]
  have himpl : P_all.Implements π := by
    rw [SwapProtocol.implements_iff]
    intro v
    rw [SwapProtocol.eval_append, Equiv.trans_apply, sched.2.2.1 v (Finset.mem_univ v)]
    simp [L_fin]
  exact (swapRoutingTime_le_of_implements P_all himpl).trans hdepth.le

/-- Route a subset `S` along simple paths of length `≤ L` and congestion `≤ c`, and complete the
remaining `k = |Sᶜ|` tokens via tree clustering + centroid routing in total depth
`≤ 3 * (L + 1) * c + L + 1 + 4 * G.diam + 32 * (Finset.univ \ S).card` (`4 ≤ a`). -/
theorem swapRoutingTime_le_of_partial_paths [Fintype V] (hconn : G.Connected) {π : Equiv.Perm V}
    (S : Finset V) (P : ∀ u : V, G.Walk u (π u)) (L c : ℕ) (ha : 4 ≤ a)
    (hpath : ∀ u ∈ S, (P u).IsPath)
    (hlen : ∀ u ∈ S, (P u).length ≤ L)
    (hcong : ∀ w : V, (S.filter fun u ↦ w ∈ (P u).support).card ≤ c) :
    swapRoutingTime G a π ≤
      3 * (L + 1) * c + L + 1 + 4 * G.diam + 32 * (Finset.univ \ S).card := by
  classical
  let s_run : Fin a := ⟨0, by omega⟩
  let s_done : Fin a := ⟨1, by omega⟩
  let s_park : Fin a := ⟨2, by omega⟩
  let s_train : Fin a := ⟨3, by omega⟩
  have hrd : s_run ≠ s_done := by simp [s_run, s_done]
  have hpr : s_park ≠ s_run := by simp [s_park, s_run]
  have hpt : s_park ≠ s_train := by simp [s_park, s_train]
  have hrt : s_run ≠ s_train := by simp [s_run, s_train]
  have hd0 : s_done.succ ≠ 0 := Fin.succ_ne_zero s_done
  have hdp : s_done.succ ≠ s_park.succ := by simp [s_done, s_park]
  have hdr : s_done.succ ≠ s_run.succ := by simp [s_done, s_run]
  have hdt : s_done.succ ≠ s_train.succ := by simp [s_done, s_train]
  let sched := delayScheduleProto S P L c hpath hlen hcong s_run s_done hrd
  let Rem : Finset V := Finset.univ \ S
  by_cases hRem : Rem.Nonempty
  · obtain ⟨r, hrRem⟩ := hRem
    let T := RootedTree.ofConnected hconn r
    let tcFrom := tokenClusterFull T s_train Rem
    let tcTo := tokenClusterFull T s_train (Rem.image π)
    let P_from : SwapProtocol G a := tcFrom.1.toSwapProtocol
    let P_to : SwapProtocol G a := tcTo.1.toSwapProtocol
    let A : Finset V := Rem.image fun v ↦ (tcFrom.1.eval (v, 0)).1
    let B : Finset V := (Rem.image π).image fun w ↦ (tcTo.1.eval (w, 0)).1
    let AB : Finset V := A ∪ B
    have hA_upper : ∀ u ∈ A, u ≠ T.root → T.parent u ∈ A := tcFrom.2.2.2.2.2
    have hB_upper : ∀ u ∈ B, u ≠ T.root → T.parent u ∈ B := tcTo.2.2.2.2.2
    have hAB_upper : ∀ u ∈ AB, u ≠ T.root → T.parent u ∈ AB := by
      intro u hu hne
      rcases Finset.mem_union.mp hu with hA | hB
      · exact Finset.mem_union_left _ (hA_upper u hA hne)
      · exact Finset.mem_union_right _ (hB_upper u hB hne)
    have hA_ne : A.Nonempty := ⟨(tcFrom.1.eval (r, 0)).1, Finset.mem_image.mpr ⟨r, hrRem, rfl⟩⟩
    have hAB_root : T.root ∈ AB :=
      Finset.mem_union_left _ (T.root_mem_of_upperClosed hA_ne hA_upper)
    have hA_inj : Set.InjOn (fun v ↦ (tcFrom.1.eval (v, 0)).1) Rem := by
      intro v₁ hv₁ v₂ hv₂ heq
      exact congrArg Prod.fst (tcFrom.1.eval.injective
        (Prod.ext heq ((tcFrom.2.2.2.2.1 v₁ hv₁).trans (tcFrom.2.2.2.2.1 v₂ hv₂).symm)))
    have hB_inj : Set.InjOn (fun w ↦ (tcTo.1.eval (w, 0)).1) (Rem.image π) := by
      intro w₁ hw₁ w₂ hw₂ heq
      exact congrArg Prod.fst (tcTo.1.eval.injective
        (Prod.ext heq ((tcTo.2.2.2.2.1 w₁ hw₁).trans (tcTo.2.2.2.2.1 w₂ hw₂).symm)))
    have hA_card : A.card = Rem.card := Finset.card_image_of_injOn hA_inj
    have hB_card : B.card = Rem.card :=
      (Finset.card_image_of_injOn hB_inj).trans (Finset.card_image_of_injective _ π.injective)
    have hAB_card : AB.card ≤ 2 * Rem.card := by
      dsimp only [AB]; have := Finset.card_union_le A B; omega
    -- Build bijection `g : ↥(A : Set V) ≃ ↥(B : Set V)` sending `f_from v ↦ f_to (π v)`
    let fFrom : ↥(Rem : Set V) → ↥(A : Set V) :=
      fun x ↦ ⟨(tcFrom.1.eval (x.1, 0)).1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
    have hfFrom_bij : Function.Bijective fFrom := by
      refine ⟨fun x₁ x₂ h ↦ Subtype.ext (hA_inj x₁.2 x₂.2 (congrArg Subtype.val h)), fun y ↦ ?_⟩
      rcases Finset.mem_image.mp y.2 with ⟨v, hv, hv_eq⟩
      exact ⟨⟨v, hv⟩, Subtype.ext hv_eq⟩
    let eFrom : ↥(Rem : Set V) ≃ ↥(A : Set V) := Equiv.ofBijective fFrom hfFrom_bij
    let fTo : ↥(Rem : Set V) → ↥(B : Set V) :=
      fun x ↦ ⟨(tcTo.1.eval (π x.1, 0)).1,
        Finset.mem_image.mpr ⟨π x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩, rfl⟩⟩
    have hfTo_bij : Function.Bijective fTo := by
      refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
      · have h1 := hB_inj (Finset.mem_image.mpr ⟨x₁.1, x₁.2, rfl⟩)
          (Finset.mem_image.mpr ⟨x₂.1, x₂.2, rfl⟩) (congrArg Subtype.val h)
        exact Subtype.ext (π.injective h1)
      · rcases Finset.mem_image.mp y.2 with ⟨w, hw, hw_eq⟩
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, Subtype.ext hw_eq⟩
    let eTo : ↥(Rem : Set V) ≃ ↥(B : Set V) := Equiv.ofBijective fTo hfTo_bij
    let gAB : ↥(A : Set V) ≃ ↥(B : Set V) := eFrom.symm.trans eTo
    have hcard_sdiff : Fintype.card ↥((AB \ A : Finset V) : Set V) =
        Fintype.card ↥((AB \ B : Finset V) : Set V) := by
      have h1 : Fintype.card ↥((AB \ A : Finset V) : Set V) = (AB \ A).card := by
        convert Fintype.card_ofFinset (AB \ A) (fun _ ↦ Finset.mem_coe.symm)
      have h2 : Fintype.card ↥((AB \ B : Finset V) : Set V) = (AB \ B).card := by
        convert Fintype.card_ofFinset (AB \ B) (fun _ ↦ Finset.mem_coe.symm)
      rw [h1, h2, Finset.card_sdiff_of_subset Finset.subset_union_left,
        Finset.card_sdiff_of_subset Finset.subset_union_right, hA_card, hB_card]
    let eRest : ↥((AB \ A : Finset V) : Set V) ≃ ↥((AB \ B : Finset V) : Set V) :=
      Fintype.equivOfCardEq hcard_sdiff
    let πAB_fun : ↥(AB : Set V) → ↥(AB : Set V) := fun x ↦
      if hx : x.1 ∈ A then ⟨(gAB ⟨x.1, hx⟩).1, Finset.mem_union_right _ (gAB ⟨x.1, hx⟩).2⟩
      else ⟨(eRest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).1,
        (Finset.mem_sdiff.mp (eRest ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).2).1⟩
    have hπAB_inj : Function.Injective πAB_fun := by
      intro x₁ x₂ heq
      dsimp only [πAB_fun] at heq
      by_cases h1 : x₁.1 ∈ A <;> by_cases h2 : x₂.1 ∈ A
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
        have h := gAB.injective (Subtype.ext heq)
        exact Subtype.ext (congrArg (fun z : ↥(A : Set V) ↦ z.1) h)
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
        have hB1 : (gAB ⟨x₁.1, h1⟩).1 ∈ B := (gAB ⟨x₁.1, h1⟩).2
        have hB2 : (eRest ⟨x₂.1, Finset.mem_sdiff.mpr ⟨x₂.2, h2⟩⟩).1 ∉ B :=
          (Finset.mem_sdiff.mp (eRest ⟨x₂.1, Finset.mem_sdiff.mpr ⟨x₂.2, h2⟩⟩).2).2
        exact (hB2 (heq ▸ hB1)).elim
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
        have hB1 : (eRest ⟨x₁.1, Finset.mem_sdiff.mpr ⟨x₁.2, h1⟩⟩).1 ∉ B :=
          (Finset.mem_sdiff.mp (eRest ⟨x₁.1, Finset.mem_sdiff.mpr ⟨x₁.2, h1⟩⟩).2).2
        have hB2 : (gAB ⟨x₂.1, h2⟩).1 ∈ B := (gAB ⟨x₂.1, h2⟩).2
        exact (hB1 (heq.symm ▸ hB2)).elim
      · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
        have h := eRest.injective (Subtype.ext heq)
        exact Subtype.ext (congrArg (fun z : ↥((AB \ A : Finset V) : Set V) ↦ z.1) h)
    let πAB : Equiv.Perm ↥(AB : Set V) :=
      Equiv.ofBijective πAB_fun (Finite.injective_iff_bijective.mp hπAB_inj)
    let T_AB := T.restrictUpperClosed (AB : Set V) hAB_root hAB_upper
    let sub := treeRoute T_AB s_park s_run s_train hpr hpt hrt πAB
    let Q_AB : SwapProtocol G a := sub.1.liftInduced (AB : Set V)
    let L_unpark : SwapProtocol G a :=
      SwapProtocol.ofLocal G (fun w ↦ if w ∈ S.image π then Equiv.swap 0 s_done.succ else 1)
    let P_all : SwapProtocol G a :=
      (((sched.1.append P_from).append Q_AB).append P_to.reverse).append L_unpark
    have hP_from_d : P_from.depth ≤ 2 * G.diam := by
      rw [FullSwapProtocol.depth_toSwapProtocol]
      have h1 := tcFrom.2.2.1
      have hsup : Finset.univ.sup T.depth ≤ G.diam :=
        Finset.sup_le fun v _ ↦ RootedTree.depth_ofConnected_le_diam hconn r v
      omega
    have hP_to_d : P_to.depth ≤ 2 * G.diam := by
      rw [FullSwapProtocol.depth_toSwapProtocol]
      have h1 := tcTo.2.2.1
      have hsup : Finset.univ.sup T.depth ≤ G.diam :=
        Finset.sup_le fun v _ ↦ RootedTree.depth_ofConnected_le_diam hconn r v
      omega
    have hQ_AB_d : Q_AB.depth ≤ 32 * Rem.card := by
      rw [SwapProtocol.depth_liftInduced]
      have hsub := sub.2.1
      have hcardAB : Fintype.card ↥(AB : Set V) = AB.card := by
        convert Fintype.card_ofFinset AB (fun _ ↦ Finset.mem_coe.symm)
      omega
    have hP_depth : P_all.depth ≤ 3 * (L + 1) * c + L + 1 + 4 * G.diam + 32 * Rem.card := by
      simp only [P_all, L_unpark, SwapProtocol.depth_append, SwapProtocol.depth_reverse,
        SwapProtocol.depth_ofLocal, sched.2.1]
      omega
    have hP_impl : P_all.Implements π := by
      rw [SwapProtocol.implements_iff]
      intro v
      simp only [P_all, SwapProtocol.eval_append, Equiv.trans_apply]
      by_cases hvS : v ∈ S
      · have h1 := sched.2.2.1 v hvS
        have h2 : P_from.eval (π v, s_done.succ) = (π v, s_done.succ) := by
          rw [FullSwapProtocol.eval_toSwapProtocol]
          exact tcFrom.2.2.2.1 (π v) s_done.succ hd0 hdt
        have h3 : Q_AB.eval (π v, s_done.succ) = (π v, s_done.succ) := by
          by_cases hAB : π v ∈ (AB : Set V)
          · rw [SwapProtocol.eval_liftInduced_mem (AB : Set V) sub.1 hAB s_done.succ,
              sub.2.2.2 ⟨π v, hAB⟩ s_done.succ hd0 hdp hdr hdt]
          · exact SwapProtocol.eval_liftInduced_not_mem (AB : Set V) sub.1 hAB s_done.succ
        have h4 : P_to.reverse.eval (π v, s_done.succ) = (π v, s_done.succ) := by
          rw [SwapProtocol.eval_reverse]
          exact P_to.eval.symm_apply_eq.mpr
            (by rw [FullSwapProtocol.eval_toSwapProtocol]; exact (tcTo.2.2.2.1 _ _ hd0 hdt).symm)
        have hπv_mem : π v ∈ S.image π := Finset.mem_image.mpr ⟨v, hvS, rfl⟩
        rw [h1, h2, h3, h4]
        simp only [L_unpark, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply, hπv_mem,
          ↓reduceIte, Equiv.swap_apply_right]
      · have hvRem : v ∈ Rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
        have h1 := sched.2.2.2.1 v hvS
        have h2 : P_from.eval (v, 0) = ((eFrom ⟨v, hvRem⟩).1, 0) := by
          rw [FullSwapProtocol.eval_toSwapProtocol]
          exact Prod.ext rfl (tcFrom.2.2.2.2.1 v hvRem)
        have hA_mem : (eFrom ⟨v, hvRem⟩).1 ∈ A := (eFrom ⟨v, hvRem⟩).2
        have hAB_mem : (eFrom ⟨v, hvRem⟩).1 ∈ (AB : Set V) := Finset.mem_union_left _ hA_mem
        have h3 : Q_AB.eval ((eFrom ⟨v, hvRem⟩).1, 0) = ((eTo ⟨v, hvRem⟩).1, 0) := by
          rw [SwapProtocol.eval_liftInduced_mem (AB : Set V) sub.1 hAB_mem 0,
            (SwapProtocol.implements_iff _ _).mp sub.2.2.1 ⟨(eFrom ⟨v, hvRem⟩).1, hAB_mem⟩]
          simp only [πAB, Equiv.ofBijective_apply, πAB_fun, hA_mem, ↓reduceDIte, gAB,
            Equiv.trans_apply]
          have hsub_eq :
              (⟨(eFrom ⟨v, hvRem⟩).1, hA_mem⟩ : ↥(A : Set V)) = eFrom ⟨v, hvRem⟩ := rfl
          rw [hsub_eq, Equiv.symm_apply_apply]
        have hPto_eq : P_to.eval (π v, 0) = ((eTo ⟨v, hvRem⟩).1, 0) := by
          rw [FullSwapProtocol.eval_toSwapProtocol]
          exact Prod.ext rfl (tcTo.2.2.2.2.1 (π v) (Finset.mem_image.mpr ⟨v, hvRem, rfl⟩))
        have h4 : P_to.reverse.eval ((eTo ⟨v, hvRem⟩).1, 0) = (π v, 0) := by
          rw [SwapProtocol.eval_reverse]
          exact P_to.eval.symm_apply_eq.mpr hPto_eq.symm
        have hnot_im : π v ∉ S.image π := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨u, huS, hπeq⟩
          exact hvS (π.injective hπeq ▸ huS)
        rw [h1, h2, h3, h4]
        simp only [L_unpark, SwapProtocol.eval_ofLocal, SwapLayer.localSitePerm_apply, hnot_im,
          ↓reduceIte, Equiv.Perm.one_apply]
    exact (swapRoutingTime_le_of_implements P_all hP_impl).trans hP_depth
  · have hSuniv : ∀ v : V, v ∈ S := by
      intro v; by_contra h; exact hRem ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩⟩
    let L_fin : SwapProtocol G a := SwapProtocol.ofLocal G (fun _ ↦ Equiv.swap 0 s_done.succ)
    let P_all := sched.1.append L_fin
    have hdepth : P_all.depth ≤ 3 * (L + 1) * c + L + 1 + 4 * G.diam + 32 * Rem.card := by
      simp only [P_all, L_fin, SwapProtocol.depth_append, SwapProtocol.depth_ofLocal, sched.2.1]
      omega
    have himpl : P_all.Implements π := by
      rw [SwapProtocol.implements_iff]
      intro v
      rw [SwapProtocol.eval_append, Equiv.trans_apply, sched.2.2.1 v (hSuniv v)]
      simp [L_fin]
    exact (swapRoutingTime_le_of_implements P_all himpl).trans hdepth

end DelayScheduler

end Papers.arxiv_2204_04185
