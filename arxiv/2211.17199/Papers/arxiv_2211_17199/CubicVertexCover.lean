module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_17199.CubicVertexCoverGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of Minimum Vertex Cover on Cubic Graphs (`MVCCubic`)

Completes the NP-completeness proof for `MVCCubic` (Garey, Johnson, and Stockmeyer 1974; cited in
Theorem `thm:max_sat_agents_npc`, `main.tex:2341-2365`) by establishing vertex-cover equivalence and
multi-tape TM polynomial-time computability for `toCubicVertexCover`.

## Main results

- `toCubicVertexCover_mem_iff`: `toCubicVertexCover x ∈ MVCCubic ↔ x ∈ VertexCover`.
- `computableInPolyTime_toCubicVertexCover`: `toCubicVertexCover` is polynomial-time computable.
- `polyTimeReducible_VertexCover_MVCCubic`: `VertexCover ≤_p MVCCubic`.
- `MVCCubic_npHard`, `MVCCubic_npComplete`: `MVCCubic` is NP-complete.
-/

public section

namespace Papers.arxiv_2211_17199

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

private theorem mul_add_div_right {u L t : ℕ} (ht : t < L) : (u * L + t) / L = u := by
  have hL : 0 < L := Nat.zero_lt_of_lt ht
  rw [Nat.mul_comm u L, Nat.mul_add_div hL, Nat.div_eq_of_lt ht, Nat.add_zero]

private theorem mul_add_mod_right {u L t : ℕ} (ht : t < L) : (u * L + t) % L = t := by
  rw [Nat.mul_comm u L, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-! ### Vertex cover equivalence (`VertexCover ↔ MVCCubic`) -/

private theorem nodup_deficiencies (G : Graph) : (deficiencies G).Nodup := by
  unfold deficiencies
  refine List.nodup_flatMap.2 ⟨fun z _ => (List.nodup_range).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro z₁ z₂ _ _ hne p hp₁ hp₂
  simp only [List.mem_map] at hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := hp₁
  obtain ⟨_, _, heq⟩ := hp₂
  exact hne (Prod.mk.inj heq).1.symm

private theorem path_block_lower_bound {n : ℕ} (hn : 1 ≤ n) (B : Finset ℕ)
    (hcov : ∀ t, t + 1 < 2 * n - 1 → t ∈ B ∨ t + 1 ∈ B) :
    n - 1 ≤ B.card := by
  have hinj : ∀ j ∈ Finset.range (n - 1),
      (if 2 * j ∈ B then 2 * j else 2 * j + 1) ∈ B := by
    intro j hj
    have hj' : j < n - 1 := Finset.mem_range.1 hj
    split_ifs with h
    · exact h
    · exact (hcov (2 * j) (by omega)).resolve_left h
  have h1 : (Finset.range (n - 1)).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun j => if 2 * j ∈ B then 2 * j else 2 * j + 1)
      hinj ?_
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    split_ifs at heq <;> omega
  simpa only [Finset.card_range] using h1

private theorem path_block_even_forces_n {n : ℕ} (hn : 1 ≤ n) (B : Finset ℕ)
    (hcov : ∀ t, t + 1 < 2 * n - 1 → t ∈ B ∨ t + 1 ∈ B)
    {r : ℕ} (hr : r < n) (heven : 2 * r ∈ B) :
    n ≤ B.card := by
  let f : ℕ → ℕ := fun j =>
    if j < r then (if 2 * j ∈ B then 2 * j else 2 * j + 1)
    else if j < n - 1 then (if 2 * j + 1 ∈ B then 2 * j + 1 else 2 * j + 2)
    else 2 * r
  have hf_mem : ∀ j ∈ Finset.range n, f j ∈ B := by
    intro j hj
    have hj' : j < n := Finset.mem_range.1 hj
    dsimp only [f]
    split_ifs with h1 h2 h3 h4
    · exact h2
    · exact (hcov (2 * j) (by omega)).resolve_left h2
    · exact h4
    · exact (hcov (2 * j + 1) (by omega)).resolve_left h4
    · exact heven
  have hf_inj : Set.InjOn f (Finset.range n) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Finset.mem_range.1 hj₁
    have h2 := Finset.mem_range.1 hj₂
    dsimp only [f] at heq
    split_ifs at heq <;> omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hf_mem hf_inj

private def gadgetFinset (G : Graph) (z c : ℕ) : Finset ℕ :=
  let g := gadgetBase G z c
  {g, g + 1, g + 2, g + 3, g + 4}

private theorem gadget_vc_lower_bound {G : Graph} (hn : 1 ≤ G.distinctVertices.length)
    {S : Finset ℕ} (hcov : ∀ u ∈ (toCubicGraph G).vertices, ∀ v ∈ (toCubicGraph G).vertices,
      (toCubicGraph G).toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S)
    {z c : ℕ} (hz : z < subcubicN G) (hc : c < 3 - subcubicDeg G z) :
    3 ≤ (S ∩ gadgetFinset G z c).card := by
  set g := gadgetBase G z c
  have hmem : ∀ r < 5, g + r ∈ (toCubicGraph G).vertices := fun r hr =>
    (mem_cubicVertices_iff G _).2 (Or.inr ⟨z, c, r, hz, hc, hr, rfl⟩)
  have hadj : ∀ r₁ r₂, r₁ < 5 → r₂ < 5 → j5Adj r₁ r₂ → g + r₁ ∈ S ∨ g + r₂ ∈ S :=
    fun r₁ r₂ hr₁ hr₂ hj =>
      hcov (g + r₁) (hmem r₁ hr₁) (g + r₂) (hmem r₂ hr₂)
        ((gadget_gadget_adj_iff hn hz hc hr₁ hz hc hr₂).2 ⟨rfl, rfl, hj⟩)
  have h02 := hadj 0 2 (by omega) (by omega) (by simp [j5Adj])
  have h13 := hadj 1 3 (by omega) (by omega) (by simp [j5Adj])
  have h14 := hadj 1 4 (by omega) (by omega) (by simp [j5Adj])
  have h34 := hadj 3 4 (by omega) (by omega) (by simp [j5Adj])
  set T := S ∩ gadgetFinset G z c
  have hmk : ∀ r < 5, g + r ∈ S → g + r ∈ T := fun r hr hS => by
    refine Finset.mem_inter.2 ⟨hS, ?_⟩
    dsimp only [gadgetFinset]; interval_cases r <;> simp [g]
  have hpair_tri : ∀ a b : ℕ, a < 5 → b < 5 → a ≠ b →
      g + a ∈ ({g + 1, g + 3, g + 4} : Finset ℕ) → g + b ∈ ({g + 1, g + 3, g + 4} : Finset ℕ) →
      g + a ∈ S → g + b ∈ S → 2 ≤ (T ∩ {g + 1, g + 3, g + 4}).card := by
    intro a b ha hb hab hma hmb hSa hSb
    have hsub : ({g + a, g + b} : Finset ℕ) ⊆ T ∩ {g + 1, g + 3, g + 4} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.2 ⟨hmk a ha hSa, hma⟩
      · exact Finset.mem_inter.2 ⟨hmk b hb hSb, hmb⟩
    exact (by rw [Finset.card_pair (by omega)] : 2 = ({g + a, g + b} : Finset ℕ).card) ▸
      Finset.card_le_card hsub
  have htri : 2 ≤ (T ∩ {g + 1, g + 3, g + 4}).card := by
    rcases h13 with h1 | h3
    · rcases h34 with h3 | h4
      · exact hpair_tri 1 3 (by omega) (by omega) (by omega) (by simp) (by simp) h1 h3
      · exact hpair_tri 1 4 (by omega) (by omega) (by omega) (by simp) (by simp) h1 h4
    · rcases h14 with h1 | h4
      · exact hpair_tri 1 3 (by omega) (by omega) (by omega) (by simp) (by simp) h1 h3
      · exact hpair_tri 3 4 (by omega) (by omega) (by omega) (by simp) (by simp) h3 h4
  have hedge : 1 ≤ (T ∩ {g + 0, g + 2}).card := by
    rcases h02 with h0 | h2
    · exact Finset.card_pos.2 ⟨g + 0, Finset.mem_inter.2 ⟨hmk 0 (by omega) h0, by simp⟩⟩
    · exact Finset.card_pos.2 ⟨g + 2, Finset.mem_inter.2 ⟨hmk 2 (by omega) h2, by simp⟩⟩
  have hdisj : Disjoint (T ∩ {g + 1, g + 3, g + 4}) (T ∩ {g + 0, g + 2}) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (Finset.mem_inter.1 hx₁).2; have h2 := (Finset.mem_inter.1 hx₂).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
  have hsubU : (T ∩ {g + 1, g + 3, g + 4}) ∪ (T ∩ {g + 0, g + 2}) ⊆ T :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hle := Finset.card_le_card hsubU
  rw [Finset.card_union_of_disjoint hdisj] at hle; omega

/-- Correctness of the reduction: `toCubicVertexCover x ∈ MVCCubic ↔ x ∈ VertexCover`. -/
theorem toCubicVertexCover_mem_iff (x : VertexCoverInstance) :
    toCubicVertexCover x ∈ MVCCubic ↔ x ∈ VertexCover := by
  classical
  set G := x.graph
  set V := G.distinctVertices
  set n := V.length
  unfold toCubicVertexCover
  dsimp only
  by_cases hn0 : n = 0
  · rw [ite_eq_left_iff.2 fun h => absurd hn0 h]
    have hcard0 : G.vertices.toFinset.card = 0 := by rw [← Graph.length_distinctVertices]; exact hn0
    have hVempty : ∀ v, v ∉ G.vertices := fun v hv => by
      have : 0 < G.vertices.toFinset.card := Finset.card_pos.2 ⟨v, List.mem_toFinset.2 hv⟩
      omega
    split_ifs with hk0
    · simp only [k4_three_mem_MVCCubic, true_iff, mem_VertexCover_iff]
      exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun u hu => absurd hu (hVempty u),
        hk0.symm⟩
    · simp only [k4_two_not_mem_MVCCubic, false_iff, mem_VertexCover_iff]
      rintro ⟨S, hSV, _, hcard⟩
      have hSempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun v hv => hVempty v (hSV v hv)
      rw [hSempty, Finset.card_empty] at hcard; exact hk0 hcard.symm
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hnG : 1 ≤ G.distinctVertices.length := hn
    rw [ite_eq_right_iff.2 fun h => absurd h hn0]
    by_cases hkn : x.k ≤ n
    · rw [ite_eq_left_iff.2 fun h => absurd hkn h]
      rw [mem_MVCCubic_iff, and_iff_left (isCubicGraph_toCubicGraph hnG)]
      set L := subcubicLen G
      set N := subcubicN G
      set D := (deficiencies G).length
      have hL_eq : L = 2 * n - 1 := rfl
      have hN_eq : N = n * L := rfl
      have hL : 1 ≤ L := by omega
      constructor
      · intro hVC2
        obtain ⟨S₂, hS₂V, hcov₂, hcard₂⟩ := mem_VertexCover_iff_mk.1 hVC2
        have hcard₂' : S₂.card = n * (n - 1) + 3 * D + x.k := hcard₂
        let gPart : ℕ × ℕ → Finset ℕ := fun p => S₂ ∩ gadgetFinset G p.1 p.2
        let loPart : Finset ℕ := S₂.filter fun w => w < N
        have hmem_gF : ∀ z c w, w ∈ gadgetFinset G z c → ∃ r < 5, w = gadgetBase G z c + r := by
          intro z c w hw
          simp only [gadgetFinset, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, by omega⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨4, by omega, rfl⟩
        have hdisj_g : ∀ p₁ ∈ (deficiencies G).toFinset, ∀ p₂ ∈ (deficiencies G).toFinset,
            p₁ ≠ p₂ → Disjoint (gPart p₁) (gPart p₂) := by
          intro p₁ hp₁ p₂ hp₂ hne
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          obtain ⟨r₁, hr₁, hEq₁⟩ := hmem_gF p₁.1 p₁.2 w (Finset.mem_inter.1 hw₁).2
          obtain ⟨r₂, hr₂, hEq₂⟩ := hmem_gF p₂.1 p₂.2 w (Finset.mem_inter.1 hw₂).2
          have hp₁' := (mem_deficiencies_iff G p₁.1 p₁.2).1 (List.mem_toFinset.1 hp₁)
          have hp₂' := (mem_deficiencies_iff G p₂.1 p₂.2).1 (List.mem_toFinset.1 hp₂)
          have h1 := subcubicDeg_le_three G p₁.1; have h2 := subcubicDeg_le_three G p₂.1
          obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) hr₁ (by omega) hr₂ (hEq₁.symm.trans hEq₂)
          exact hne (Prod.ext hz hc)
        have hdisj_lo : Disjoint loPart ((deficiencies G).toFinset.biUnion gPart) := by
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          have hlt : w < N := (Finset.mem_filter.1 hw₁).2
          obtain ⟨p, _, hwp⟩ := Finset.mem_biUnion.1 hw₂
          obtain ⟨r, _, rfl⟩ := hmem_gF p.1 p.2 w (Finset.mem_inter.1 hwp).2
          exact gadget_not_lt_N G p.1 p.2 r hlt
        have hsub_S₂ : loPart ∪ (deficiencies G).toFinset.biUnion gPart ⊆ S₂ := by
          refine Finset.union_subset (Finset.filter_subset _ _) fun w hw => ?_
          obtain ⟨_, _, hwp⟩ := Finset.mem_biUnion.1 hw
          exact (Finset.mem_inter.1 hwp).1
        have h3D : 3 * D ≤ ∑ p ∈ (deficiencies G).toFinset, (gPart p).card := by
          have hDcard : (deficiencies G).toFinset.card = D :=
            List.toFinset_card_of_nodup (nodup_deficiencies G)
          calc 3 * D = ∑ _p ∈ (deficiencies G).toFinset, 3 := by
                rw [Finset.sum_const, smul_eq_mul, hDcard, mul_comm]
            _ ≤ ∑ p ∈ (deficiencies G).toFinset, (gPart p).card :=
                Finset.sum_le_sum fun p hp => by
                  have hp' := (mem_deficiencies_iff G p.1 p.2).1 (List.mem_toFinset.1 hp)
                  exact gadget_vc_lower_bound hnG hcov₂ hp'.1 hp'.2
        have hlo_le : loPart.card ≤ n * (n - 1) + x.k := by
          have hle := Finset.card_le_card hsub_S₂
          rw [Finset.card_union_of_disjoint hdisj_lo,
            Finset.card_biUnion fun p₁ hp₁ p₂ hp₂ hne => hdisj_g p₁ hp₁ p₂ hp₂ hne, hcard₂'] at hle
          omega
        let B : ℕ → Finset ℕ := fun u => (Finset.range L).filter fun t => u * L + t ∈ loPart
        have hB_cov : ∀ u < n, ∀ t, t + 1 < 2 * n - 1 → t ∈ B u ∨ t + 1 ∈ B u := by
          intro u hu t ht
          have ht1 : t < L := by omega
          have ht2 : t + 1 < L := by omega
          have h1 : u * L + t < N := by nlinarith
          have h2 : u * L + (t + 1) < N := by nlinarith
          have hadj : (toCubicGraph G).toSimpleGraph.Adj (u * L + t) (u * L + (t + 1)) := by
            rw [subcubic_adj_iff hnG h1 h2]
            exact Or.inl ⟨by rw [mul_add_div_right ht1, mul_add_div_right ht2],
              Or.inl (by rw [mul_add_mod_right ht1, mul_add_mod_right ht2])⟩
          rcases hcov₂ _ ((mem_cubicVertices_iff G _).2 (Or.inl h1))
              _ ((mem_cubicVertices_iff G _).2 (Or.inl h2)) hadj with hS1 | hS2
          · exact Or.inl (Finset.mem_filter.2
              ⟨Finset.mem_range.2 ht1, Finset.mem_filter.2 ⟨hS1, h1⟩⟩)
          · exact Or.inr (Finset.mem_filter.2
              ⟨Finset.mem_range.2 ht2, Finset.mem_filter.2 ⟨hS2, h2⟩⟩)
        have hsum_B : ∑ u ∈ Finset.range n, (B u).card = loPart.card := by
          have hbi : loPart = (Finset.range n).biUnion fun u => (B u).image fun t => u * L + t := by
            ext w
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, B, Finset.mem_filter]
            constructor
            · intro hw
              have hwN : w < N := (Finset.mem_filter.1 hw).2
              refine ⟨w / L, Nat.div_lt_of_lt_mul (Nat.mul_comm n L ▸ hwN), w % L,
                ⟨Nat.mod_lt w hL, ?_⟩, ?_⟩
              · convert hw using 1; linarith [Nat.div_add_mod w L, Nat.mul_comm (w / L) L]
              · linarith [Nat.div_add_mod w L, Nat.mul_comm (w / L) L]
            · rintro ⟨_, _, _, ⟨_, hmem⟩, rfl⟩; exact hmem
          rw [hbi, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun _ _ =>
              (Finset.card_image_of_injective _ fun _ _ h => by omega).symm
          · intro u₁ _ u₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro w hw₁ hw₂
            obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.1 hw₁
            obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.1 hw₂
            have hd1 := mul_add_div_right (u := u₁) (Finset.mem_range.1 (Finset.mem_filter.1 ht₁).1)
            have hd2 := mul_add_div_right (u := u₂) (Finset.mem_range.1 (Finset.mem_filter.1 ht₂).1)
            exact hne (by rw [← hd1, ← heq, hd2])
        let U_heavy := (Finset.range n).filter fun u => n ≤ (B u).card
        let S : Finset ℕ := U_heavy.image fun u => V.getD u 0
        have hS_card : S.card ≤ x.k := by
          have hcard_le : S.card ≤ U_heavy.card := Finset.card_image_le
          have hsum_lb : n * (n - 1) + U_heavy.card ≤ ∑ u ∈ Finset.range n, (B u).card := by
            have hstep : ∀ u ∈ Finset.range n,
                (n - 1) + (if u ∈ U_heavy then 1 else 0) ≤ (B u).card := by
              intro u hu
              have hu' : u < n := Finset.mem_range.1 hu
              split_ifs with hh
              · have := (Finset.mem_filter.1 hh).2; omega
              · exact path_block_lower_bound hn (B u) (hB_cov u hu')
            calc n * (n - 1) + U_heavy.card
                = ∑ u ∈ Finset.range n, ((n - 1) + if u ∈ U_heavy then 1 else 0) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
                    Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
                    Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
              _ ≤ ∑ u ∈ Finset.range n, (B u).card := Finset.sum_le_sum hstep
          omega
        rw [mem_VertexCover_iff_exists_card_le]
        refine ⟨by rw [← Graph.length_distinctVertices]; exact hkn, S, ?_, ?_, hS_card⟩
        · intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
          have hu' : u < n := Finset.mem_range.1 (Finset.mem_filter.1 hu).1
          rw [List.getD_eq_getElem _ _ hu']
          exact Graph.mem_distinctVertices.1 (List.getElem_mem hu')
        · intro a ha b hb hadj
          obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 ha)
          obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 hb)
          have hu' : u < n := hu
          have hv' : v < n := hv
          have huv : u ≠ v := fun h => hadj.ne (by subst h; rfl)
          have h2v : 2 * v < L := by omega
          have h2u : 2 * u < L := by omega
          have hw1 : u * L + 2 * v < N := by nlinarith
          have hw2 : v * L + 2 * u < N := by nlinarith
          have hadj2 : (toCubicGraph G).toSimpleGraph.Adj (u * L + 2 * v) (v * L + 2 * u) := by
            rw [subcubic_adj_iff hnG hw1 hw2]
            have hd1 := mul_add_div_right (u := u) h2v; have hm1 := mul_add_mod_right (u := u) h2v
            have hd2 := mul_add_div_right (u := v) h2u; have hm2 := mul_add_mod_right (u := v) h2u
            refine Or.inr ⟨by rw [hd1, hd2]; exact huv, by rw [hm1, hd2], by rw [hm2, hd1], ?_⟩
            rw [hd1, hd2, List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]; exact hadj
          rcases hcov₂ _ ((mem_cubicVertices_iff G _).2 (Or.inl hw1))
              _ ((mem_cubicVertices_iff G _).2 (Or.inl hw2)) hadj2 with hS1 | hS2
          · have hBn := path_block_even_forces_n hn (B u) (hB_cov u hu') hv'
              (Finset.mem_filter.2 ⟨Finset.mem_range.2 h2v, Finset.mem_filter.2 ⟨hS1, hw1⟩⟩)
            exact Or.inl (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 hu', hBn⟩,
              List.getD_eq_getElem _ _ hu⟩)
          · have hBn := path_block_even_forces_n hn (B v) (hB_cov v hv') hu'
              (Finset.mem_filter.2 ⟨Finset.mem_range.2 h2u, Finset.mem_filter.2 ⟨hS2, hw2⟩⟩)
            exact Or.inr (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_range.2 hv', hBn⟩,
              List.getD_eq_getElem _ _ hv⟩)
      · intro hVC
        obtain ⟨S, hSV, hcov, hcard⟩ := mem_VertexCover_iff.1 hVC
        let blockSet : ℕ → Finset ℕ := fun u =>
          if V.getD u 0 ∈ S then (Finset.range n).image fun j => u * L + 2 * j
          else (Finset.range (n - 1)).image fun j => u * L + (2 * j + 1)
        let S₁ : Finset ℕ := (Finset.range n).biUnion blockSet
        let gSet : ℕ × ℕ → Finset ℕ := fun p =>
          {gadgetBase G p.1 p.2, gadgetBase G p.1 p.2 + 3, gadgetBase G p.1 p.2 + 4}
        let Sg : Finset ℕ := (deficiencies G).toFinset.biUnion gSet
        let S₂ : Finset ℕ := S₁ ∪ Sg
        rw [mem_VertexCover_iff_mk]
        refine ⟨S₂, ?_, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_union.1 hw with hw₁ | hwg
          · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.1 hw₁
            have hu' : u < n := Finset.mem_range.1 hu
            refine (mem_cubicVertices_iff G w).2 (Or.inl ?_)
            dsimp only [blockSet] at hwu
            split_ifs at hwu
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hwu
              have hj' : j < n := Finset.mem_range.1 hj
              have h2j : 2 * j < L := by omega
              change u * L + 2 * j < N
              nlinarith
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hwu
              have hj' : j < n - 1 := Finset.mem_range.1 hj
              have h2j : 2 * j + 1 < L := by omega
              change u * L + (2 * j + 1) < N
              nlinarith
          · obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.1 hwg
            have hp' := (mem_deficiencies_iff G p.1 p.2).1 (List.mem_toFinset.1 hp)
            simp only [gSet, Finset.mem_insert, Finset.mem_singleton] at hwp
            rcases hwp with rfl | rfl | rfl
            · exact (mem_cubicVertices_iff G _).2
                (Or.inr ⟨p.1, p.2, 0, hp'.1, hp'.2, by omega, by omega⟩)
            · exact (mem_cubicVertices_iff G _).2
                (Or.inr ⟨p.1, p.2, 3, hp'.1, hp'.2, by omega, rfl⟩)
            · exact (mem_cubicVertices_iff G _).2
                (Or.inr ⟨p.1, p.2, 4, hp'.1, hp'.2, by omega, rfl⟩)
        · have hpath_cov : ∀ a b, a < N → b < N → a / L = b / L → a % L + 1 = b % L →
              a ∈ S₂ ∨ b ∈ S₂ := by
            intro a b haN hbN hdiv hm
            set u := a / L
            have hu : u < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n L ▸ haN)
            have hta : a % L < L := Nat.mod_lt a hL; have htb : b % L < L := Nat.mod_lt b hL
            have ha_eq : u * L + a % L = a := by
              have hdm := Nat.div_add_mod a L
              have hmc := Nat.mul_comm (a / L) L
              change a / L * L + a % L = a; linarith
            have hb_eq : u * L + b % L = b := by
              have hdm := Nat.div_add_mod b L
              rw [← hdiv] at hdm
              have hmc := Nat.mul_comm u L
              linarith
            by_cases huS : V.getD u 0 ∈ S
            · by_cases hev : a % L % 2 = 0
              · refine Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u,
                  Finset.mem_range.2 hu, ?_⟩))
                simp only [blockSet, huS, ↓reduceIte, Finset.mem_image, Finset.mem_range]
                exact ⟨a % L / 2, by omega, by omega⟩
              · refine Or.inr (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u,
                  Finset.mem_range.2 hu, ?_⟩))
                simp only [blockSet, huS, ↓reduceIte, Finset.mem_image, Finset.mem_range]
                exact ⟨b % L / 2, by omega, by omega⟩
            · by_cases hev : a % L % 2 = 1
              · refine Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u,
                  Finset.mem_range.2 hu, ?_⟩))
                simp only [blockSet, huS, ↓reduceIte, Finset.mem_image, Finset.mem_range]
                exact ⟨a % L / 2, by omega, by omega⟩
              · refine Or.inr (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u,
                  Finset.mem_range.2 hu, ?_⟩))
                simp only [blockSet, huS, ↓reduceIte, Finset.mem_image, Finset.mem_range]
                exact ⟨b % L / 2, by omega, by omega⟩
          intro a ha b hb hadj
          rcases (mem_cubicVertices_iff G a).1 ha with haN | ⟨z₁, c₁, r₁, hz₁, hc₁, hr₁, rfl⟩
          · rcases (mem_cubicVertices_iff G b).1 hb with hbN | ⟨z₂, c₂, r₂, hz₂, hc₂, hr₂, rfl⟩
            · rw [subcubic_adj_iff hnG haN hbN] at hadj
              rcases hadj with ⟨hdiv, hm | hm⟩ | ⟨_, hma, hmb, hadjG⟩
              · exact hpath_cov a b haN hbN hdiv hm
              · exact (hpath_cov b a hbN haN hdiv.symm hm).symm
              · set u := a / L; set v := b / L
                have hu : u < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n L ▸ haN)
                have hv : v < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n L ▸ hbN)
                have huV : V.getD u 0 ∈ G.vertices := by
                  rw [List.getD_eq_getElem _ _ hu]
                  exact Graph.mem_distinctVertices.1 (List.getElem_mem hu)
                have hvV : V.getD v 0 ∈ G.vertices := by
                  rw [List.getD_eq_getElem _ _ hv]
                  exact Graph.mem_distinctVertices.1 (List.getElem_mem hv)
                rcases hcov _ huV _ hvV hadjG with huS | hvS
                · refine Or.inl (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u,
                    Finset.mem_range.2 hu, ?_⟩))
                  simp only [blockSet, huS, ↓reduceIte, Finset.mem_image, Finset.mem_range]
                  refine ⟨v, hv, ?_⟩
                  have hdm := Nat.div_add_mod a L
                  have hma' : a % L = 2 * v := hma
                  change a / L * L + 2 * v = a
                  linarith [Nat.mul_comm (a / L) L]
                · refine Or.inr (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨v,
                    Finset.mem_range.2 hv, ?_⟩))
                  simp only [blockSet, hvS, ↓reduceIte, Finset.mem_image, Finset.mem_range]
                  refine ⟨u, hu, ?_⟩
                  have hdm := Nat.div_add_mod b L
                  have hmb' : b % L = 2 * u := hmb
                  change b / L * L + 2 * u = b
                  linarith [Nat.mul_comm (b / L) L]
            · rw [subcubic_gadget_adj_iff hnG haN hz₂ hc₂ hr₂] at hadj
              rcases hadj with ⟨_, rfl⟩
              exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.2
                ⟨(z₂, c₂), List.mem_toFinset.2 ((mem_deficiencies_iff G z₂ c₂).2 ⟨hz₂, hc₂⟩),
                  by simp [gSet]⟩))
          · rcases (mem_cubicVertices_iff G b).1 hb with hbN | ⟨z₂, c₂, r₂, hz₂, hc₂, hr₂, rfl⟩
            · rw [SimpleGraph.adj_comm, subcubic_gadget_adj_iff hnG hbN hz₁ hc₁ hr₁] at hadj
              rcases hadj with ⟨_, rfl⟩
              exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.2
                ⟨(z₁, c₁), List.mem_toFinset.2 ((mem_deficiencies_iff G z₁ c₁).2 ⟨hz₁, hc₁⟩),
                  by simp [gSet]⟩))
            · rw [gadget_gadget_adj_iff hnG hz₁ hc₁ hr₁ hz₂ hc₂ hr₂] at hadj
              rcases hadj with ⟨rfl, rfl, hcase⟩
              have hp : (z₁, c₁) ∈ (deficiencies G).toFinset :=
                List.mem_toFinset.2 ((mem_deficiencies_iff G z₁ c₁).2 ⟨hz₁, hc₁⟩)
              rcases hcase with ⟨rfl, _⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
                  ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(z₁, c₁), hp,
                  by simp [gSet]⟩))
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(z₁, c₁), hp,
                  by simp [gSet]⟩))
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(z₁, c₁), hp,
                  by simp [gSet]⟩))
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(z₁, c₁), hp,
                  by simp [gSet]⟩))
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(z₁, c₁), hp,
                  by simp [gSet]⟩))
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(z₁, c₁), hp,
                  by simp [gSet]⟩))
              · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(z₁, c₁), hp,
                  by simp [gSet]⟩))
              · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(z₁, c₁), hp,
                  by simp [gSet]⟩))
              · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(z₁, c₁), hp,
                  by simp [gSet]⟩))
        · have hdisj1g : Disjoint S₁ Sg := by
            rw [Finset.disjoint_left]
            intro w hw₁ hwg
            obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.1 hw₁
            have hu' : u < n := Finset.mem_range.1 hu
            have hwN : w < N := by
              dsimp only [blockSet] at hwu
              split_ifs at hwu
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hwu
                have hj' : j < n := Finset.mem_range.1 hj
                have h2j : 2 * j < L := by omega
                nlinarith
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hwu
                have hj' : j < n - 1 := Finset.mem_range.1 hj
                have h2j : 2 * j + 1 < L := by omega
                nlinarith
            obtain ⟨p, _, hwp⟩ := Finset.mem_biUnion.1 hwg
            simp only [gSet, Finset.mem_insert, Finset.mem_singleton] at hwp
            rcases hwp with rfl | rfl | rfl
            · exact gadget_not_lt_N G p.1 p.2 0 (by omega)
            · exact gadget_not_lt_N G p.1 p.2 3 hwN
            · exact gadget_not_lt_N G p.1 p.2 4 hwN
          have hcardS₁ : S₁.card = n * (n - 1) + x.k := by
            rw [Finset.card_biUnion]
            · have hblk : ∀ u ∈ Finset.range n,
                  (blockSet u).card = (n - 1) + if V.getD u 0 ∈ S then 1 else 0 := by
                intro u _
                dsimp only [blockSet]; split_ifs <;>
                  (rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range];
                   omega)
              rw [Finset.sum_congr rfl hblk, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_range, smul_eq_mul, Finset.sum_boole]
              have hfilt : ((Finset.range n).filter fun u => V.getD u 0 ∈ S).card = S.card := by
                refine Finset.card_bij (fun u _ => V.getD u 0)
                  (fun _ hu => (Finset.mem_filter.1 hu).2) ?_ ?_
                · intro u₁ hu₁ u₂ hu₂ heq
                  have h1 : u₁ < n := Finset.mem_range.1 (Finset.mem_filter.1 hu₁).1
                  have h2 : u₂ < n := Finset.mem_range.1 (Finset.mem_filter.1 hu₂).1
                  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
                  exact (G.nodup_distinctVertices.getElem_inj_iff).1 heq
                · intro v hv
                  obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1
                    (Graph.mem_distinctVertices.2 (hSV v hv))
                  exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, by
                    rwa [List.getD_eq_getElem _ _ hu]⟩, List.getD_eq_getElem _ _ hu⟩
              rw [Nat.cast_id, hfilt, hcard]
            · intro u₁ _ u₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro w hw₁ hw₂
              have hdiv_blk : ∀ u, w ∈ blockSet u → w / L = u := by
                intro u hwu
                dsimp only [blockSet] at hwu
                split_ifs at hwu
                · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hwu
                  have := Finset.mem_range.1 hj; exact mul_add_div_right (by omega)
                · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hwu
                  have := Finset.mem_range.1 hj; exact mul_add_div_right (by omega)
              exact hne ((hdiv_blk u₁ hw₁).symm.trans (hdiv_blk u₂ hw₂))
          have hcardSg : Sg.card = 3 * D := by
            rw [Finset.card_biUnion]
            · have h3 : ∀ p ∈ (deficiencies G).toFinset, (gSet p).card = 3 := fun p _ => by
                dsimp only [gSet]
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton] <;> simp
              rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul,
                List.toFinset_card_of_nodup (nodup_deficiencies G), mul_comm]
            · intro p₁ hp₁ p₂ hp₂ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro w hw₁ hw₂
              have hp₁' := (mem_deficiencies_iff G p₁.1 p₁.2).1 (List.mem_toFinset.1 hp₁)
              have hp₂' := (mem_deficiencies_iff G p₂.1 p₂.2).1 (List.mem_toFinset.1 hp₂)
              have h1 := subcubicDeg_le_three G p₁.1; have h2 := subcubicDeg_le_three G p₂.1
              simp only [gSet, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
              rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with heq | heq | heq
              · obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) (by omega : 0 < 5)
                  (by omega) (by omega : 0 < 5) (by omega : gadgetBase G p₁.1 p₁.2 + 0 =
                    gadgetBase G p₂.1 p₂.2 + 0); exact hne (Prod.ext hz hc)
              · obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) (by omega : 0 < 5)
                  (by omega) (by omega : 3 < 5) (by omega : gadgetBase G p₁.1 p₁.2 + 0 =
                    gadgetBase G p₂.1 p₂.2 + 3); exact hne (Prod.ext hz hc)
              · obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) (by omega : 0 < 5)
                  (by omega) (by omega : 4 < 5) (by omega : gadgetBase G p₁.1 p₁.2 + 0 =
                    gadgetBase G p₂.1 p₂.2 + 4); exact hne (Prod.ext hz hc)
              · obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) (by omega : 3 < 5)
                  (by omega) (by omega : 0 < 5) (by omega : gadgetBase G p₁.1 p₁.2 + 3 =
                    gadgetBase G p₂.1 p₂.2 + 0); exact hne (Prod.ext hz hc)
              · obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) (by omega : 3 < 5)
                  (by omega) (by omega : 3 < 5) heq; exact hne (Prod.ext hz hc)
              · obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) (by omega : 3 < 5)
                  (by omega) (by omega : 4 < 5) heq; exact hne (Prod.ext hz hc)
              · obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) (by omega : 4 < 5)
                  (by omega) (by omega : 0 < 5) (by omega : gadgetBase G p₁.1 p₁.2 + 4 =
                    gadgetBase G p₂.1 p₂.2 + 0); exact hne (Prod.ext hz hc)
              · obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) (by omega : 4 < 5)
                  (by omega) (by omega : 3 < 5) heq; exact hne (Prod.ext hz hc)
              · obtain ⟨hz, hc, _⟩ := gadgetBase_inj (by omega) (by omega : 4 < 5)
                  (by omega) (by omega : 4 < 5) heq; exact hne (Prod.ext hz hc)
          rw [Finset.card_union_of_disjoint hdisj1g, hcardS₁, hcardSg]
          change n * (n - 1) + x.k + 3 * D = n * (n - 1) + 3 * D + x.k
          omega
    · rw [ite_eq_right_iff.2 fun h => absurd h hkn]
      simp only [k4_two_not_mem_MVCCubic, false_iff, mem_VertexCover_iff_exists_card_le]
      rw [← Graph.length_distinctVertices]
      rintro ⟨hle, _⟩; exact hkn hle

/-! ### Polynomial-time computability of `toCubicVertexCover` and NP-completeness -/

private theorem computableInPolyTime_subcubicLen :
    ComputableInPolyTime subcubicLen encGraph encUnary := by
  unfold subcubicLen; fun_prop

private theorem computableInPolyTime_subcubicN :
    ComputableInPolyTime subcubicN encGraph encUnary := by
  have hL := computableInPolyTime_subcubicLen
  unfold subcubicN; fun_prop

private theorem computableInPolyTime_subcubicDeg :
    ComputableInPolyTime (fun p : Graph × ℕ => subcubicDeg p.1 p.2)
      (encPair encGraph encUnary) encUnary := by
  have hL : ComputableInPolyTime (fun p : Graph × ℕ => subcubicLen p.1)
      (encPair encGraph encUnary) encUnary :=
    computableInPolyTime_subcubicLen.comp (by fun_prop)
  have hu : ComputableInPolyTime (fun p : Graph × ℕ => p.2 / subcubicLen p.1)
      (encPair encGraph encUnary) encUnary :=
    unary_div.comp ((snd encGraph encUnary).prod hL)
  have ht : ComputableInPolyTime (fun p : Graph × ℕ => p.2 % subcubicLen p.1)
      (encPair encGraph encUnary) encUnary :=
    unary_mod.comp ((snd encGraph encUnary).prod hL)
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices)
      (encPair encGraph encUnary) (encList encNat) := by fun_prop
  have hVu : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.getD (p.2 / subcubicLen p.1) 0)
      (encPair encGraph encUnary) encNat :=
    listGetDWithInput hV hu 0
  have ht2 : ComputableInPolyTime (fun p : Graph × ℕ => (p.2 % subcubicLen p.1) / 2)
      (encPair encGraph encUnary) encUnary :=
    unary_div.comp (ht.prod (const 2))
  have hVt2 : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.getD ((p.2 % subcubicLen p.1) / 2) 0)
      (encPair encGraph encUnary) encNat :=
    listGetDWithInput hV ht2 0
  have hadj : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.adjBool
        (p.1.distinctVertices.getD (p.2 / subcubicLen p.1) 0)
        (p.1.distinctVertices.getD ((p.2 % subcubicLen p.1) / 2) 0))
      (encPair encGraph encUnary) encBool :=
    Graph.computableInPolyTime_adjBool_comp (by fun_prop) hVu hVt2
  have htmod2 : ComputableInPolyTime (fun p : Graph × ℕ => (p.2 % subcubicLen p.1) % 2)
      (encPair encGraph encUnary) encUnary :=
    unary_mod.comp (ht.prod (const 2))
  have hcond3 : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        decide ((p.2 % subcubicLen p.1) % 2 = 0) &&
          p.1.adjBool (p.1.distinctVertices.getD (p.2 / subcubicLen p.1) 0)
            (p.1.distinctVertices.getD ((p.2 % subcubicLen p.1) / 2) 0))
      (encPair encGraph encUnary) encBool :=
    bool_and' (htmod2.decide_eq' (const 0)) hadj
  have hterm1 : ComputableInPolyTime
      (fun p : Graph × ℕ => if decide (0 < p.2 % subcubicLen p.1) = true then 1 else 0)
      (encPair encGraph encUnary) encUnary :=
    ComputableInPolyTime.ite (unary_lt.comp ((const 0).prod ht)) (const 1) (const 0)
  have hterm2 : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        if decide (p.2 % subcubicLen p.1 + 1 < subcubicLen p.1) = true then 1 else 0)
      (encPair encGraph encUnary) encUnary :=
    ComputableInPolyTime.ite
      (unary_lt.comp ((unary_add.comp (ht.prod (const 1))).prod hL)) (const 1) (const 0)
  have hterm3 : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        if (decide ((p.2 % subcubicLen p.1) % 2 = 0) &&
            p.1.adjBool (p.1.distinctVertices.getD (p.2 / subcubicLen p.1) 0)
              (p.1.distinctVertices.getD ((p.2 % subcubicLen p.1) / 2) 0)) = true then
          1 else 0)
      (encPair encGraph encUnary) encUnary :=
    ComputableInPolyTime.ite hcond3 (const 1) (const 0)
  have hbody : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        if decide (subcubicLen p.1 = 0) = true then 0
        else
          (if decide (0 < p.2 % subcubicLen p.1) = true then 1 else 0) +
          (if decide (p.2 % subcubicLen p.1 + 1 < subcubicLen p.1) = true then 1 else 0) +
          (if (decide ((p.2 % subcubicLen p.1) % 2 = 0) &&
              p.1.adjBool (p.1.distinctVertices.getD (p.2 / subcubicLen p.1) 0)
                (p.1.distinctVertices.getD ((p.2 % subcubicLen p.1) / 2) 0)) = true then
            1 else 0))
      (encPair encGraph encUnary) encUnary :=
    ComputableInPolyTime.ite (hL.decide_eq' (const 0)) (const 0)
      (unary_add.comp ((unary_add.comp (hterm1.prod hterm2)).prod hterm3))
  have heq : (fun p : Graph × ℕ => subcubicDeg p.1 p.2) =
      fun p : Graph × ℕ =>
        if decide (subcubicLen p.1 = 0) = true then 0
        else
          (if decide (0 < p.2 % subcubicLen p.1) = true then 1 else 0) +
          (if decide (p.2 % subcubicLen p.1 + 1 < subcubicLen p.1) = true then 1 else 0) +
          (if (decide ((p.2 % subcubicLen p.1) % 2 = 0) &&
              p.1.adjBool (p.1.distinctVertices.getD (p.2 / subcubicLen p.1) 0)
                (p.1.distinctVertices.getD ((p.2 % subcubicLen p.1) / 2) 0)) = true then
            1 else 0) := by
    funext p
    simp only [subcubicDeg, decide_eq_true_eq, Bool.and_eq_true]
  rw [heq]; exact hbody

private theorem computableInPolyTime_deficiencies :
    ComputableInPolyTime deficiencies encGraph (encList (encPair encUnary encUnary)) := by
  have hN := computableInPolyTime_subcubicN
  have hd := computableInPolyTime_subcubicDeg
  have hrange_def : ComputableInPolyTime
      (fun p : Graph × ℕ => List.range (3 - subcubicDeg p.1 p.2))
      (encPair encGraph encUnary) (encList encUnary) := by fun_prop
  have hpair_dc : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => (q.1.2, q.2))
      (encPair (encPair encGraph encUnary) encUnary) (encPair encUnary encUnary) := by fun_prop
  have hid : ComputableInPolyTime (fun p : Graph × ℕ => p)
      (encPair encGraph encUnary) (encPair encGraph encUnary) := by fun_prop
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ => (List.range (3 - subcubicDeg p.1 p.2)).map fun c => (p.2, c))
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) :=
    mapWith hpair_dc hid hrange_def
  unfold deficiencies
  exact flatMapWithInput (by fun_prop) hinner

private theorem computableInPolyTime_gadgetBase :
    ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2)
      (encPair encGraph (encPair encUnary encUnary)) encUnary := by
  have hN := computableInPolyTime_subcubicN
  unfold gadgetBase; fun_prop

private theorem list_unary_to_binary {α : Type} {enc : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encUnary)) :
    ComputableInPolyTime f enc (encList encNat) := by
  have hid : ComputableInPolyTime (fun a : α => a) enc enc := by fun_prop
  have h := mapWith (f := fun q : α × ℕ => q.2)
    (unary_to_binary.comp (snd enc encUnary)) hid hf
  simpa only [List.map_id'] using h

private theorem cons_step {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {h : α → β} {t : α → List β}
    (hh : ComputableInPolyTime h encA encB)
    (ht : ComputableInPolyTime t encA (encList encB)) :
    ComputableInPolyTime (fun a => h a :: t a) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (hh.prod ht)

private theorem computableInPolyTime_cubicVertices :
    ComputableInPolyTime cubicVertices encGraph (encList encNat) := by
  have hN := computableInPolyTime_subcubicN
  have hdef := computableInPolyTime_deficiencies
  have hg := computableInPolyTime_gadgetBase
  have hleft : ComputableInPolyTime (fun G : Graph => List.range (subcubicN G))
      encGraph (encList encNat) :=
    list_unary_to_binary (by fun_prop)
  have h1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2 + 1)
      (encPair encGraph (encPair encUnary encUnary)) encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2 + 2)
      (encPair encGraph (encPair encUnary encUnary)) encUnary := by fun_prop
  have h3 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2 + 3)
      (encPair encGraph (encPair encUnary encUnary)) encUnary := by fun_prop
  have h4 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2 + 4)
      (encPair encGraph (encPair encUnary encUnary)) encUnary := by fun_prop
  have hblkU : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        let b := gadgetBase p.1 p.2.1 p.2.2
        [b, b + 1, b + 2, b + 3, b + 4])
      (encPair encGraph (encPair encUnary encUnary)) (encList encUnary) :=
    cons_step hg (cons_step h1 (cons_step h2 (cons_step h3 (cons_step h4 (const [])))))
  have hright : ComputableInPolyTime
      (fun G : Graph => (deficiencies G).flatMap fun p =>
        let b := gadgetBase G p.1 p.2
        [b, b + 1, b + 2, b + 3, b + 4])
      encGraph (encList encNat) :=
    list_unary_to_binary (flatMapWithInput hdef hblkU)
  exact (listAppend encNat).comp (hleft.prod hright)

private theorem computableInPolyTime_pathEdges :
    ComputableInPolyTime pathEdges encGraph (encList (encPair encNat encNat)) := by
  have hL := computableInPolyTime_subcubicLen
  have hpair : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ =>
        (p.1.2 * subcubicLen p.1.1 + p.2, p.1.2 * subcubicLen p.1.1 + p.2 + 1))
      (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) :=
    (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
  have hid : ComputableInPolyTime (fun p : Graph × ℕ => p)
      (encPair encGraph encUnary) (encPair encGraph encUnary) := by fun_prop
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ => (List.range (subcubicLen p.1 - 1)).map fun t =>
        (p.2 * subcubicLen p.1 + t, p.2 * subcubicLen p.1 + t + 1))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    mapWith hpair hid (by fun_prop)
  unfold pathEdges
  exact flatMapWithInput (by fun_prop) hinner

private theorem computableInPolyTime_extEdges :
    ComputableInPolyTime extEdges encGraph (encList (encPair encNat encNat)) := by
  have hL := computableInPolyTime_subcubicLen
  have hV : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1.distinctVertices)
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := by fun_prop
  have hu : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
  have hVu : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ => p.1.1.distinctVertices.getD p.1.2 0)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    listGetDWithInput hV hu 0
  have hVv : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ => p.1.1.distinctVertices.getD p.2 0)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    listGetDWithInput hV hv 0
  have hpred : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ =>
        decide (p.1.2 < p.2) &&
          p.1.1.adjBool (p.1.1.distinctVertices.getD p.1.2 0)
            (p.1.1.distinctVertices.getD p.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool :=
    bool_and' (unary_lt.comp (hu.prod hv))
      (Graph.computableInPolyTime_adjBool_comp (by fun_prop) hVu hVv)
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ => (List.range p.1.distinctVertices.length).filter fun v =>
        decide (p.2 < v) &&
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD v 0))
      (encPair encGraph encUnary) (encList encUnary) :=
    filterWithInput (by fun_prop) hpred
  have hpair : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ =>
        (p.1.2 * subcubicLen p.1.1 + 2 * p.2, p.2 * subcubicLen p.1.1 + 2 * p.1.2))
      (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) :=
    (unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))
  have hid : ComputableInPolyTime (fun p : Graph × ℕ => p)
      (encPair encGraph encUnary) (encPair encGraph encUnary) := by fun_prop
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((List.range p.1.distinctVertices.length).filter fun v =>
          decide (p.2 < v) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD v 0)).map
          fun v => (p.2 * subcubicLen p.1 + 2 * v, v * subcubicLen p.1 + 2 * p.2))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    mapWith hpair hid hfilt
  unfold extEdges
  exact flatMapWithInput (by fun_prop) hinner

private theorem computableInPolyTime_gadgetEdges :
    ComputableInPolyTime gadgetEdges encGraph (encList (encPair encNat encNat)) := by
  have hdef := computableInPolyTime_deficiencies
  have hg := computableInPolyTime_gadgetBase
  have hb0 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2)
      (encPair encGraph (encPair encUnary encUnary)) encNat := unary_to_binary.comp hg
  have hb1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2 + 1)
      (encPair encGraph (encPair encUnary encUnary)) encNat := unary_to_binary.comp (by fun_prop)
  have hb2 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2 + 2)
      (encPair encGraph (encPair encUnary encUnary)) encNat := unary_to_binary.comp (by fun_prop)
  have hb3 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2 + 3)
      (encPair encGraph (encPair encUnary encUnary)) encNat := unary_to_binary.comp (by fun_prop)
  have hb4 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => gadgetBase p.1 p.2.1 p.2.2 + 4)
      (encPair encGraph (encPair encUnary encUnary)) encNat := unary_to_binary.comp (by fun_prop)
  have hz : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.1)
      (encPair encGraph (encPair encUnary encUnary)) encNat := unary_to_binary.comp (by fun_prop)
  have ht7 := cons_step (hb3.prod hb4) (const [])
  have ht6 := cons_step (hb2.prod hb4) ht7
  have ht5 := cons_step (hb2.prod hb3) ht6
  have ht4 := cons_step (hb1.prod hb4) ht5
  have ht3 := cons_step (hb1.prod hb3) ht4
  have ht2 := cons_step (hb0.prod hb2) ht3
  have ht1 := cons_step (hb0.prod hb1) ht2
  have hblk := cons_step (hz.prod hb0) ht1
  have hfn : gadgetEdges = fun G => (deficiencies G).flatMap fun p =>
      (p.1, gadgetBase G p.1 p.2) :: (gadgetBase G p.1 p.2, gadgetBase G p.1 p.2 + 1) ::
      (gadgetBase G p.1 p.2, gadgetBase G p.1 p.2 + 2) ::
      (gadgetBase G p.1 p.2 + 1, gadgetBase G p.1 p.2 + 3) ::
      (gadgetBase G p.1 p.2 + 1, gadgetBase G p.1 p.2 + 4) ::
      (gadgetBase G p.1 p.2 + 2, gadgetBase G p.1 p.2 + 3) ::
      (gadgetBase G p.1 p.2 + 2, gadgetBase G p.1 p.2 + 4) ::
      (gadgetBase G p.1 p.2 + 3, gadgetBase G p.1 p.2 + 4) :: [] := rfl
  rw [hfn]
  exact flatMapWithInput hdef hblk

private theorem computableInPolyTime_toCubicGraph :
    ComputableInPolyTime toCubicGraph encGraph encGraph := by
  have hv := computableInPolyTime_cubicVertices
  have he : ComputableInPolyTime
      (fun G : Graph => pathEdges G ++ extEdges G ++ gadgetEdges G)
      encGraph (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp (((listAppend (encPair encNat encNat)).comp
      (computableInPolyTime_pathEdges.prod computableInPolyTime_extEdges)).prod
      computableInPolyTime_gadgetEdges)
  exact encGraph_mk_polyTime hv he

theorem computableInPolyTime_toCubicVertexCover :
    ComputableInPolyTime toCubicVertexCover encVertexCoverInstance encVertexCoverInstance := by
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hD : ComputableInPolyTime
      (fun x : VertexCoverInstance => (deficiencies x.graph).length)
      encVertexCoverInstance encUnary :=
    (length_list (encPair encUnary encUnary)).comp
      (computableInPolyTime_deficiencies.comp (by fun_prop))
  have hbase : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
          3 * (deficiencies x.graph).length)
      encVertexCoverInstance encUnary :=
    unary_add.comp
      ((unary_mul.comp (hn.prod (unary_sub.comp (hn.prod (const 1))))).prod
        (unary_mul.comp ((const 3).prod hD)))
  have hk2 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
          3 * (deficiencies x.graph).length + x.k)
      encVertexCoverInstance encNat :=
    binary_add' (unary_to_binary.comp hbase) (by fun_prop)
  have hmain : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (⟨toCubicGraph x.graph,
          x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
            3 * (deficiencies x.graph).length + x.k⟩ : VertexCoverInstance))
      encVertexCoverInstance encVertexCoverInstance :=
    encVertexCoverInstance_mk_polyTime (computableInPolyTime_toCubicGraph.comp (by fun_prop)) hk2
  have hxk : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat := by
    fun_prop
  have hk0 : ComputableInPolyTime (fun x : VertexCoverInstance => decide (x.k = 0))
      encVertexCoverInstance encBool :=
    hxk.decide_eq' (const 0)
  have hkn : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (x.k ≤ x.graph.distinctVertices.length))
      encVertexCoverInstance encBool :=
    binary_le' (by fun_prop) (unary_to_binary.comp hn)
  have hbranch1 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        if decide (x.k = 0) = true then (⟨k4Graph, 3⟩ : VertexCoverInstance) else ⟨k4Graph, 2⟩)
      encVertexCoverInstance encVertexCoverInstance :=
    ComputableInPolyTime.ite hk0 (const (VertexCoverInstance.mk k4Graph 3))
      (const (VertexCoverInstance.mk k4Graph 2))
  have hbranch2 : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        if decide (x.k ≤ x.graph.distinctVertices.length) = true then
          (⟨toCubicGraph x.graph,
            x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
              3 * (deficiencies x.graph).length + x.k⟩ : VertexCoverInstance)
        else ⟨k4Graph, 2⟩)
      encVertexCoverInstance encVertexCoverInstance :=
    ComputableInPolyTime.ite hkn hmain (const (VertexCoverInstance.mk k4Graph 2))
  have hall : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        if decide (x.graph.distinctVertices.length = 0) = true then
          if decide (x.k = 0) = true then (⟨k4Graph, 3⟩ : VertexCoverInstance) else ⟨k4Graph, 2⟩
        else if decide (x.k ≤ x.graph.distinctVertices.length) = true then
          (⟨toCubicGraph x.graph,
            x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
              3 * (deficiencies x.graph).length + x.k⟩ : VertexCoverInstance)
        else ⟨k4Graph, 2⟩)
      encVertexCoverInstance encVertexCoverInstance :=
    ComputableInPolyTime.ite (hn.decide_eq' (const 0)) hbranch1 hbranch2
  have hfn : toCubicVertexCover = fun x : VertexCoverInstance =>
      if decide (x.graph.distinctVertices.length = 0) = true then
        if decide (x.k = 0) = true then (⟨k4Graph, 3⟩ : VertexCoverInstance) else ⟨k4Graph, 2⟩
      else if decide (x.k ≤ x.graph.distinctVertices.length) = true then
        (⟨toCubicGraph x.graph,
          x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
            3 * (deficiencies x.graph).length + x.k⟩ : VertexCoverInstance)
      else ⟨k4Graph, 2⟩ := by
    funext x
    simp only [toCubicVertexCover, decide_eq_true_eq]
  rw [hfn]; exact hall

/-- `VertexCover` polynomial-time reduces to `MVCCubic`. -/
theorem polyTimeReducible_VertexCover_MVCCubic :
    PolyTimeReducible encVertexCoverInstance encVertexCoverInstance VertexCover MVCCubic :=
  ⟨toCubicVertexCover, computableInPolyTime_toCubicVertexCover,
    fun x => (toCubicVertexCover_mem_iff x).symm⟩

/-- `MVCCubic` is NP-hard. -/
theorem MVCCubic_npHard : NPHard encVertexCoverInstance MVCCubic :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_MVCCubic

/-- **Minimum Vertex Cover on Cubic Graphs (`MVCCubic`) is NP-complete**
(Garey, Johnson, and Stockmeyer 1974; cited in `main.tex:2341-2365`). -/
theorem MVCCubic_npComplete : NPComplete encVertexCoverInstance MVCCubic :=
  ⟨MVCCubic_mem_NP, MVCCubic_npHard⟩

end Papers.arxiv_2211_17199
