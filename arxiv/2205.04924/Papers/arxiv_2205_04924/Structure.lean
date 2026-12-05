/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiling Zheng, Xian'an Jin,
   "Arithmetic-Geometric spectral radii of Unicyclic graphs", arXiv:2205.04924,
   https://arxiv.org/abs/2205.04924. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04924.Defs
public import Papers.arxiv_2205_04924.Lemmas

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Structural Classification of Unicyclic Graphs and Lemma 2.3 Upper Bound

This module formalizes the structural classification of unicyclic graphs of order $n$ with large
maximum degree $\Delta = \Delta(G)$ used in the proof of Theorem 3.1 (§3, p. 8, line 518) together
with the upper-bound half and full characterization of Lemma 2.3 (`\label{lemma 3}`, §2, p. 2) of
Ruiling Zheng and Xian'an Jin, *"Arithmetic-Geometric spectral radii of Unicyclic graphs"*
(`arXiv:2205.04924v1`):

1. **Maximum degree bounds on unicyclic graphs**:
   - `two_le_maxDegree_of_isUnicyclic`: every unicyclic graph of order $n \ge 3$ satisfies
     $2 \le \Delta(G)$.
   - `maxDegree_le_card_sub_one`: every finite simple graph of order $n \ge 1$ satisfies
     $\Delta(G) \le n - 1$.
2. **Classification for $\Delta = n - 1$**:
   - `nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq_sub_one`: any unicyclic graph $G$ of order
     $n \ge 3$ with $\Delta(G) = n - 1$ is isomorphic to $S_n + e$ (`starPlusEdgeGraph n`).
3. **Classification for $\Delta = n - 2$**:
   - `nonempty_iso_unicyclicG_of_maxDegree_eq_sub_two`: any unicyclic graph $G$ of order $n \ge 5$
     with $\Delta(G) = n - 2$ is isomorphic to one of $G_1$ (`unicyclicG1 n`), $G_2$
     (`unicyclicG2 n`), or $G_3$ (`unicyclicG3 n`).
4. **Lemma 2.3 (`\label{lemma 3}`, upper bound and full characterization)**:
   - `lemma_2_3_adjSpectralRadius_le_starPlusEdgeGraph`: for any unicyclic graph $G$ of order
     $n \ge 3$, $\rho(A(G)) \le \rho(A(S_n + e))$.
   - `lemma_2_3_adjSpectralRadius_eq_starPlusEdgeGraph_iff_nonempty_iso`: for any unicyclic graph
     $G$ of order $n \ge 3$, $\rho(A(G)) = \rho(A(S_n + e))$ if and only if $G \cong S_n + e$.
   - `lemma_2_3_full`: full statement of Lemma 2.3 combining
     $\rho(A(C_n)) = 2 \le \rho(A(G)) \le \rho(A(S_n + e))$ with both equality characterizations.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04924

open SimpleGraph

/-! ### 1. Maximum Degree Bounds on Unicyclic Graphs -/

section MaxDegreeBounds

variable {V : Type*} [Fintype V]

/-- Every unicyclic graph $G$ of order $n \ge 3$ has maximum degree $\Delta(G) \ge 2$
(§3, proof of Theorem 3.1, p. 8, line 518). -/
theorem two_le_maxDegree_of_isUnicyclic {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hn : 3 ≤ Fintype.card V) :
    2 ≤ G.maxDegree := by
  have hsum : ∑ v : V, G.degree v = 2 * Fintype.card V :=
    IsUnicyclic.sum_degrees_eq_two_mul_card hG
  have hle : ∑ v : V, G.degree v ≤ Fintype.card V * G.maxDegree := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun v ↦ G.degree v) G.maxDegree
      (fun v _ ↦ G.degree_le_maxDegree v)
  rw [hsum] at hle
  by_contra hlt
  have hmax1 : G.maxDegree ≤ 1 := by omega
  have hmul : Fintype.card V * G.maxDegree ≤ Fintype.card V * 1 :=
    Nat.mul_le_mul_left (Fintype.card V) hmax1
  omega

/-- Every finite simple graph $G$ on $n \ge 1$ vertices has maximum degree $\Delta(G) \le n - 1$
(§3, proof of Theorem 3.1, p. 8, line 518). -/
theorem maxDegree_le_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V) :
    G.maxDegree ≤ Fintype.card V - 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hlt := G.degree_lt_card_verts v
  omega

end MaxDegreeBounds

/-! ### 2. `Equiv.swap` Vertex-Pinning Helpers and Induced Single-Edge Lemma -/

section Helpers

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma equiv_trans_swap_pin {n : ℕ} (e : V ≃ Fin n)
    {k : ℕ} (hk : k < n) (v : V) :
    (e.trans (Equiv.swap (e v) ⟨k, hk⟩)) v = ⟨k, hk⟩ ∧
      ∀ {w : V} {i : ℕ} (hi : i < n),
        w ≠ v → i ≠ k → e w = ⟨i, hi⟩ →
          (e.trans (Equiv.swap (e v) ⟨k, hk⟩)) w = ⟨i, hi⟩ := by
  refine ⟨by simp, fun {w i} hi hw hik hew ↦ ?_⟩
  simp only [Equiv.trans_apply]
  have h1 : e w ≠ e v := e.injective.ne hw
  have h2 : e w ≠ ⟨k, hk⟩ := by
    rw [hew, ne_eq, Fin.ext_iff]
    exact hik
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hew]

private lemma exists_equiv_fin_three (hn : 3 ≤ Fintype.card V) {v₀ v₁ v₂ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂) :
    ∃ e : V ≃ Fin (Fintype.card V),
      e v₀ = ⟨0, by omega⟩ ∧ e v₁ = ⟨1, by omega⟩ ∧ e v₂ = ⟨2, by omega⟩ := by
  classical
  let e₀ := Fintype.equivFin V
  let e₁ := e₀.trans (Equiv.swap (e₀ v₀) ⟨0, by omega⟩)
  have h1_0 : e₁ v₀ = ⟨0, by omega⟩ := (equiv_trans_swap_pin e₀ (by omega) v₀).1
  let e₂ := e₁.trans (Equiv.swap (e₁ v₁) ⟨1, by omega⟩)
  have h2_1 : e₂ v₁ = ⟨1, by omega⟩ := (equiv_trans_swap_pin e₁ (by omega) v₁).1
  have h2_0 : e₂ v₀ = ⟨0, by omega⟩ :=
    (equiv_trans_swap_pin e₁ (by omega) v₁).2 (by omega) h01 (by omega) h1_0
  let e₃ := e₂.trans (Equiv.swap (e₂ v₂) ⟨2, by omega⟩)
  have h3_2 : e₃ v₂ = ⟨2, by omega⟩ := (equiv_trans_swap_pin e₂ (by omega) v₂).1
  have h3_0 : e₃ v₀ = ⟨0, by omega⟩ :=
    (equiv_trans_swap_pin e₂ (by omega) v₂).2 (by omega) h02 (by omega) h2_0
  have h3_1 : e₃ v₁ = ⟨1, by omega⟩ :=
    (equiv_trans_swap_pin e₂ (by omega) v₂).2 (by omega) h12 (by omega) h2_1
  exact ⟨e₃, h3_0, h3_1, h3_2⟩

private lemma exists_equiv_fin_four (hn : 4 ≤ Fintype.card V) {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    ∃ e : V ≃ Fin (Fintype.card V),
      e v₀ = ⟨0, by omega⟩ ∧ e v₁ = ⟨1, by omega⟩ ∧
        e v₂ = ⟨2, by omega⟩ ∧ e v₃ = ⟨3, by omega⟩ := by
  classical
  obtain ⟨e₃, h3_0, h3_1, h3_2⟩ := exists_equiv_fin_three (by omega) h01 h02 h12
  let e₄ := e₃.trans (Equiv.swap (e₃ v₃) ⟨3, by omega⟩)
  refine ⟨e₄, ?_, ?_, ?_, (equiv_trans_swap_pin e₃ (by omega) v₃).1⟩
  · exact (equiv_trans_swap_pin e₃ (by omega) v₃).2 (by omega) h03 (by omega) h3_0
  · exact (equiv_trans_swap_pin e₃ (by omega) v₃).2 (by omega) h13 (by omega) h3_1
  · exact (equiv_trans_swap_pin e₃ (by omega) v₃).2 (by omega) h23 (by omega) h3_2

private lemma exists_equiv_fin_five (hn : 5 ≤ Fintype.card V) {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) :
    ∃ e : V ≃ Fin (Fintype.card V),
      e v₀ = ⟨0, by omega⟩ ∧ e v₁ = ⟨1, by omega⟩ ∧ e v₂ = ⟨2, by omega⟩ ∧
        e v₃ = ⟨3, by omega⟩ ∧ e v₄ = ⟨4, by omega⟩ := by
  classical
  obtain ⟨e₄, h4_0, h4_1, h4_2, h4_3⟩ :=
    exists_equiv_fin_four (by omega) h01 h02 h03 h12 h13 h23
  let e₅ := e₄.trans (Equiv.swap (e₄ v₄) ⟨4, by omega⟩)
  refine ⟨e₅, ?_, ?_, ?_, ?_, (equiv_trans_swap_pin e₄ (by omega) v₄).1⟩
  · exact (equiv_trans_swap_pin e₄ (by omega) v₄).2 (by omega) h04 (by omega) h4_0
  · exact (equiv_trans_swap_pin e₄ (by omega) v₄).2 (by omega) h14 (by omega) h4_1
  · exact (equiv_trans_swap_pin e₄ (by omega) v₄).2 (by omega) h24 (by omega) h4_2
  · exact (equiv_trans_swap_pin e₄ (by omega) v₄).2 (by omega) h34 (by omega) h4_3

private lemma ne_of_mem_compl_pair [DecidableEq V] {a b u : V}
    (hu : u ∈ ({a, b} : Finset V)ᶜ) : a ≠ u ∧ u ≠ b := by
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hu
  exact ⟨fun h ↦ hu (Or.inl h.symm), fun h ↦ hu (Or.inr h)⟩

private lemma sum_inter_card_ge_two_of_ne_zero [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V)
    (hne : ∑ u ∈ S, (G.neighborFinset u ∩ S).card ≠ 0) :
    ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ ∧ G.Adj u₁ u₂ ∧
      2 ≤ (G.neighborFinset u₁ ∩ S).card + (G.neighborFinset u₂ ∩ S).card ∧
      (G.neighborFinset u₁ ∩ S).card + (G.neighborFinset u₂ ∩ S).card ≤
        ∑ u ∈ S, (G.neighborFinset u ∩ S).card := by
  obtain ⟨u₁, hu₁S, hu₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨u₂, hu₂_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu₁_ne)
  rw [Finset.mem_inter, G.mem_neighborFinset] at hu₂_mem
  obtain ⟨hadj, hu₂S⟩ := hu₂_mem
  have h12 : u₁ ≠ u₂ := G.ne_of_adj hadj
  have hu₁_mem : u₁ ∈ G.neighborFinset u₂ ∩ S :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr hadj.symm, hu₁S⟩
  have hc1 : 1 ≤ (G.neighborFinset u₁ ∩ S).card :=
    Finset.card_pos.mpr ⟨u₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr hadj, hu₂S⟩⟩
  have hc2 : 1 ≤ (G.neighborFinset u₂ ∩ S).card :=
    Finset.card_pos.mpr ⟨u₁, hu₁_mem⟩
  have hsub : ({u₁, u₂} : Finset V) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum_pair :
      ∑ u ∈ ({u₁, u₂} : Finset V), (G.neighborFinset u ∩ S).card =
        (G.neighborFinset u₁ ∩ S).card + (G.neighborFinset u₂ ∩ S).card := by
    rw [Finset.sum_pair h12]
  have hle_sum :
      (G.neighborFinset u₁ ∩ S).card + (G.neighborFinset u₂ ∩ S).card ≤
        ∑ u ∈ S, (G.neighborFinset u ∩ S).card := by
    rw [← hsum_pair]
    exact Finset.sum_le_sum_of_subset hsub
  exact ⟨u₁, hu₁S, u₂, hu₂S, h12, hadj, by omega, hle_sum⟩

private lemma exists_unique_edge_on_finset_of_sum_inter_card_eq_two [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hsum : ∑ u ∈ S, (G.neighborFinset u ∩ S).card = 2) :
    ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ (x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁) := by
  obtain ⟨u₁, hu₁S, u₂, hu₂S, h12, hadj, _, _⟩ :=
    sum_inter_card_ge_two_of_ne_zero G S (by omega)
  have hu₂_in : u₂ ∈ G.neighborFinset u₁ ∩ S :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr hadj, hu₂S⟩
  have hu₁_in : u₁ ∈ G.neighborFinset u₂ ∩ S :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr hadj.symm, hu₁S⟩
  have hc1_ge : 1 ≤ (G.neighborFinset u₁ ∩ S).card := Finset.card_pos.mpr ⟨u₂, hu₂_in⟩
  have hc2_ge : 1 ≤ (G.neighborFinset u₂ ∩ S).card := Finset.card_pos.mpr ⟨u₁, hu₁_in⟩
  have hsub : ({u₁, u₂} : Finset V) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsplit := Finset.sum_sdiff hsub (f := fun u ↦ (G.neighborFinset u ∩ S).card)
  rw [Finset.sum_pair h12, hsum] at hsplit
  have hc1_eq : (G.neighborFinset u₁ ∩ S).card = 1 := by omega
  have hc2_eq : (G.neighborFinset u₂ ∩ S).card = 1 := by omega
  have hrest_zero : ∑ u ∈ S \ {u₁, u₂}, (G.neighborFinset u ∩ S).card = 0 := by omega
  have hset1 : G.neighborFinset u₁ ∩ S = {u₂} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1_eq
    have : u₂ = w := Finset.mem_singleton.mp (hw ▸ hu₂_in)
    exact this ▸ hw
  have hset2 : G.neighborFinset u₂ ∩ S = {u₁} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc2_eq
    have : u₁ = w := Finset.mem_singleton.mp (hw ▸ hu₁_in)
    exact this ▸ hw
  refine ⟨u₁, hu₁S, u₂, hu₂S, h12, fun x hxS y hyS ↦ ?_⟩
  constructor
  · intro hxy
    have hy_in : y ∈ G.neighborFinset x ∩ S :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyS⟩
    by_cases hx1 : x = u₁
    · subst hx1
      rw [hset1, Finset.mem_singleton] at hy_in
      exact Or.inl ⟨rfl, hy_in⟩
    · by_cases hx2 : x = u₂
      · subst hx2
        rw [hset2, Finset.mem_singleton] at hy_in
        exact Or.inr ⟨rfl, hy_in⟩
      · have hx_sdiff : x ∈ S \ {u₁, u₂} := by
          simp [hxS, hx1, hx2]
        have hcard0 : (G.neighborFinset x ∩ S).card = 0 :=
          Finset.sum_eq_zero_iff.mp hrest_zero x hx_sdiff
        have hpos : 0 < (G.neighborFinset x ∩ S).card := Finset.card_pos.mpr ⟨y, hy_in⟩
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hadj
    · exact hadj.symm

end Helpers

/-! ### 3. Case $\Delta = n - 1$: Isomorphism with $S_n + e$ -/

section MaxDegreeSubOne

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If $G$ is a unicyclic graph of order $n \ge 3$ with maximum degree $\Delta(G) = n - 1$, then
$G \cong S_n + e$ (`starPlusEdgeGraph (Fintype.card V)`) (§3, proof of Theorem 3.1, p. 8,
line 518). -/
theorem nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq_sub_one (hG : G.IsUnicyclic)
    (hn : 3 ≤ Fintype.card V) (hΔ : G.maxDegree = Fintype.card V - 1) :
    Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, hv₀_max⟩ := G.exists_maximal_degree_vertex
  have hv₀_deg : G.degree v₀ = Fintype.card V - 1 := by omega
  let S : Finset V := ({v₀} : Finset V)ᶜ
  have hS_card : S.card = Fintype.card V - 1 := by
    rw [Finset.card_compl, Finset.card_singleton]
  have hN₀ : G.neighborFinset v₀ = S := by
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · rw [Finset.mem_compl, Finset.mem_singleton]
      exact (G.ne_of_adj ((G.mem_neighborFinset v₀ u).mp hu)).symm
    · rw [hS_card, G.card_neighborFinset_eq_degree, hv₀_deg]
  have hadj_v₀ : ∀ u : V, G.Adj v₀ u ↔ u ≠ v₀ := fun u ↦ by
    rw [← G.mem_neighborFinset, hN₀, Finset.mem_compl, Finset.mem_singleton]
  have hdeg_S : ∀ u ∈ S, G.degree u = (G.neighborFinset u ∩ S).card + 1 := fun u huS ↦ by
    have hu_ne : u ≠ v₀ := by simpa [S] using huS
    have hv₀_in : v₀ ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v₀).mpr ((hadj_v₀ u).mpr hu_ne).symm
    have hsplit : G.neighborFinset u = insert v₀ (G.neighborFinset u ∩ S) := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_inter, S, Finset.mem_compl, Finset.mem_singleton]
      by_cases hw : w = v₀
      · subst hw
        simp [hv₀_in]
      · simp [hw]
    have hv₀_notMem : v₀ ∉ G.neighborFinset u ∩ S := by
      simp [S]
    conv_lhs =>
      rw [← G.card_neighborFinset_eq_degree, hsplit, Finset.card_insert_of_notMem hv₀_notMem]
  have hsum_inter : ∑ u ∈ S, (G.neighborFinset u ∩ S).card = 2 := by
    have htot : ∑ v : V, G.degree v = 2 * Fintype.card V :=
      IsUnicyclic.sum_degrees_eq_two_mul_card hG
    have hcompl := Finset.sum_add_sum_compl ({v₀} : Finset V) (fun v ↦ G.degree v)
    rw [Finset.sum_singleton, htot, hv₀_deg] at hcompl
    have hsum_S :
        ∑ u ∈ S, G.degree u = (∑ u ∈ S, (G.neighborFinset u ∩ S).card) + S.card := by
      rw [Finset.sum_congr rfl hdeg_S, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one]
    rw [hS_card] at hsum_S
    change (Fintype.card V - 1) + ∑ u ∈ S, G.degree u = 2 * Fintype.card V at hcompl
    omega
  obtain ⟨v₁, hv₁S, v₂, hv₂S, h12, hadj_S⟩ :=
    exists_unique_edge_on_finset_of_sum_inter_card_eq_two G S hsum_inter
  have h01 : v₀ ≠ v₁ := Ne.symm (by simpa [S] using hv₁S)
  have h02 : v₀ ≠ v₂ := Ne.symm (by simpa [S] using hv₂S)
  obtain ⟨e, he0, he1, he2⟩ := exists_equiv_fin_three hn h01 h02 h12
  refine ⟨{ e with map_rel_iff' := fun {x y} ↦ ?_ }⟩
  have hval0 : ∀ w : V, (e w).val = 0 ↔ w = v₀ := fun w ↦ by
    rw [← e.injective.eq_iff, he0, Fin.ext_iff]
  have hval1 : ∀ w : V, (e w).val = 1 ↔ w = v₁ := fun w ↦ by
    rw [← e.injective.eq_iff, he1, Fin.ext_iff]
  have hval2 : ∀ w : V, (e w).val = 2 ↔ w = v₂ := fun w ↦ by
    rw [← e.injective.eq_iff, he2, Fin.ext_iff]
  simp only [starPlusEdgeGraph_adj, ne_eq, e.injective.eq_iff, hval0, hval1, hval2]
  rcases eq_or_ne x v₀ with rfl | hx0
  · rw [hadj_v₀]
    grind
  · rcases eq_or_ne y v₀ with rfl | hy0
    · rw [adj_comm, hadj_v₀]
      grind
    · have hxS : x ∈ S := by simp [S, hx0]
      have hyS : y ∈ S := by simp [S, hy0]
      rw [hadj_S x hxS y hyS]
      grind

end MaxDegreeSubOne

/-! ### 4. Case $\Delta = n - 2$: Isomorphism with $G_1$, $G_2$, or $G_3$ -/

section MaxDegreeSubTwo

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private lemma iso_unicyclicG1_of_maxDegree_sub_two_case
    (hn : 5 ≤ Fintype.card V) {v₀ z u₁ u₂ : V} {S : Finset V}
    (hz_ne : z ≠ v₀) (hadj_v₀ : ∀ u : V, G.Adj v₀ u ↔ u ≠ v₀ ∧ u ≠ z)
    (hmemS : ∀ x : V, x ≠ v₀ → x ≠ z → x ∈ S)
    (hnotMemS : ∀ x ∈ S, v₀ ≠ x ∧ x ≠ z)
    (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S) (h12 : u₁ ≠ u₂)
    (hadj_z : ∀ u : V, G.Adj z u ↔ u = u₁ ∨ u = u₂)
    (hadj_S : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    Nonempty (G ≃g unicyclicG1 (Fintype.card V)) := by
  obtain ⟨h01, h1z⟩ := hnotMemS u₁ hu₁S
  obtain ⟨h02, h2z⟩ := hnotMemS u₂ hu₂S
  obtain ⟨e, he0, he1, he2, he3⟩ :=
    exists_equiv_fin_four (by omega) h01 hz_ne.symm h02 h1z h12 h2z.symm
  refine ⟨{ e with map_rel_iff' := fun {x y} ↦ ?_ }⟩
  have hval0 : ∀ w : V, (e w).val = 0 ↔ w = v₀ := fun w ↦ by
    rw [← e.injective.eq_iff, he0, Fin.ext_iff]
  have hval1 : ∀ w : V, (e w).val = 1 ↔ w = u₁ := fun w ↦ by
    rw [← e.injective.eq_iff, he1, Fin.ext_iff]
  have hval2 : ∀ w : V, (e w).val = 2 ↔ w = z := fun w ↦ by
    rw [← e.injective.eq_iff, he2, Fin.ext_iff]
  have hval3 : ∀ w : V, (e w).val = 3 ↔ w = u₂ := fun w ↦ by
    rw [← e.injective.eq_iff, he3, Fin.ext_iff]
  have hge3 : ∀ w : V, 3 ≤ (e w).val ↔ w ≠ v₀ ∧ w ≠ u₁ ∧ w ≠ z := fun w ↦ by
    have h0 := hval0 w
    have h1 := hval1 w
    have h2 := hval2 w
    constructor
    · intro h
      exact ⟨fun hw ↦ by have := h0.mpr hw; omega,
        fun hw ↦ by have := h1.mpr hw; omega,
        fun hw ↦ by have := h2.mpr hw; omega⟩
    · rintro ⟨hw0, hw1, hw2⟩
      have : (e w).val ≠ 0 := mt h0.mp hw0
      have : (e w).val ≠ 1 := mt h1.mp hw1
      have : (e w).val ≠ 2 := mt h2.mp hw2
      omega
  simp only [unicyclicG1_adj, ne_eq, e.injective.eq_iff, hval0, hval1, hval2, hval3, hge3]
  rcases eq_or_ne x v₀ with rfl | hx0
  · rw [hadj_v₀]
    grind
  · rcases eq_or_ne y v₀ with rfl | hy0
    · rw [adj_comm, hadj_v₀]
      grind
    · rcases eq_or_ne x z with rfl | hxz
      · rw [hadj_z]
        grind
      · rcases eq_or_ne y z with rfl | hyz
        · rw [adj_comm, hadj_z]
          grind
        · have hna : ¬ G.Adj x y := hadj_S x (hmemS x hx0 hxz) y (hmemS y hy0 hyz)
          grind

omit [DecidableRel G.Adj] in
private lemma iso_unicyclicG2_of_maxDegree_sub_two_case
    (hn : 5 ≤ Fintype.card V) {v₀ z u₁ u₂ : V} {S : Finset V}
    (hz_ne : z ≠ v₀) (hadj_v₀ : ∀ u : V, G.Adj v₀ u ↔ u ≠ v₀ ∧ u ≠ z)
    (hmemS : ∀ x : V, x ≠ v₀ → x ≠ z → x ∈ S)
    (hnotMemS : ∀ x ∈ S, v₀ ≠ x ∧ x ≠ z)
    (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S) (h12 : u₁ ≠ u₂)
    (hadj_z : ∀ u : V, G.Adj z u ↔ u = u₁)
    (hadj_S : ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y ↔ (x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) :
    Nonempty (G ≃g unicyclicG2 (Fintype.card V)) := by
  obtain ⟨h01, h1z⟩ := hnotMemS u₁ hu₁S
  obtain ⟨h02, h2z⟩ := hnotMemS u₂ hu₂S
  obtain ⟨e, he0, he1, he2, he3⟩ :=
    exists_equiv_fin_four (by omega) h01 h02 hz_ne.symm h12 h1z h2z
  refine ⟨{ e with map_rel_iff' := fun {x y} ↦ ?_ }⟩
  have hval0 : ∀ w : V, (e w).val = 0 ↔ w = v₀ := fun w ↦ by
    rw [← e.injective.eq_iff, he0, Fin.ext_iff]
  have hval1 : ∀ w : V, (e w).val = 1 ↔ w = u₁ := fun w ↦ by
    rw [← e.injective.eq_iff, he1, Fin.ext_iff]
  have hval2 : ∀ w : V, (e w).val = 2 ↔ w = u₂ := fun w ↦ by
    rw [← e.injective.eq_iff, he2, Fin.ext_iff]
  have hval3 : ∀ w : V, (e w).val = 3 ↔ w = z := fun w ↦ by
    rw [← e.injective.eq_iff, he3, Fin.ext_iff]
  have hge4 : ∀ w : V, 4 ≤ (e w).val ↔ w ≠ v₀ ∧ w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ z := fun w ↦ by
    have h0 := hval0 w
    have h1 := hval1 w
    have h2 := hval2 w
    have h3 := hval3 w
    constructor
    · intro h
      exact ⟨fun hw ↦ by have := h0.mpr hw; omega,
        fun hw ↦ by have := h1.mpr hw; omega,
        fun hw ↦ by have := h2.mpr hw; omega,
        fun hw ↦ by have := h3.mpr hw; omega⟩
    · rintro ⟨hw0, hw1, hw2, hw3⟩
      have : (e w).val ≠ 0 := mt h0.mp hw0
      have : (e w).val ≠ 1 := mt h1.mp hw1
      have : (e w).val ≠ 2 := mt h2.mp hw2
      have : (e w).val ≠ 3 := mt h3.mp hw3
      omega
  simp only [unicyclicG2_adj, ne_eq, e.injective.eq_iff, hval0, hval1, hval2, hval3, hge4]
  rcases eq_or_ne x v₀ with rfl | hx0
  · rw [hadj_v₀]
    grind
  · rcases eq_or_ne y v₀ with rfl | hy0
    · rw [adj_comm, hadj_v₀]
      grind
    · rcases eq_or_ne x z with rfl | hxz
      · rw [hadj_z]
        grind
      · rcases eq_or_ne y z with rfl | hyz
        · rw [adj_comm, hadj_z]
          grind
        · rw [hadj_S x (hmemS x hx0 hxz) y (hmemS y hy0 hyz)]
          grind

omit [DecidableRel G.Adj] in
private lemma iso_unicyclicG3_of_maxDegree_sub_two_case
    (hn : 5 ≤ Fintype.card V) {v₀ z u₁ u₂ w : V} {S : Finset V}
    (hz_ne : z ≠ v₀) (hadj_v₀ : ∀ u : V, G.Adj v₀ u ↔ u ≠ v₀ ∧ u ≠ z)
    (hmemS : ∀ x : V, x ≠ v₀ → x ≠ z → x ∈ S)
    (hnotMemS : ∀ x ∈ S, v₀ ≠ x ∧ x ≠ z)
    (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S) (hwS : w ∈ S)
    (h12 : u₁ ≠ u₂) (h1w : u₁ ≠ w) (h2w : u₂ ≠ w)
    (hadj_z : ∀ u : V, G.Adj z u ↔ u = w)
    (hadj_S : ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y ↔ (x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) :
    Nonempty (G ≃g unicyclicG3 (Fintype.card V)) := by
  obtain ⟨h01, h1z⟩ := hnotMemS u₁ hu₁S
  obtain ⟨h02, h2z⟩ := hnotMemS u₂ hu₂S
  obtain ⟨h0w, hwz⟩ := hnotMemS w hwS
  obtain ⟨e, he0, he1, he2, he3, he4⟩ :=
    exists_equiv_fin_five hn h01 h02 h0w hz_ne.symm h12 h1w h1z h2w h2z hwz
  refine ⟨{ e with map_rel_iff' := fun {x y} ↦ ?_ }⟩
  have hval0 : ∀ u : V, (e u).val = 0 ↔ u = v₀ := fun u ↦ by
    rw [← e.injective.eq_iff, he0, Fin.ext_iff]
  have hval1 : ∀ u : V, (e u).val = 1 ↔ u = u₁ := fun u ↦ by
    rw [← e.injective.eq_iff, he1, Fin.ext_iff]
  have hval2 : ∀ u : V, (e u).val = 2 ↔ u = u₂ := fun u ↦ by
    rw [← e.injective.eq_iff, he2, Fin.ext_iff]
  have hval3 : ∀ u : V, (e u).val = 3 ↔ u = w := fun u ↦ by
    rw [← e.injective.eq_iff, he3, Fin.ext_iff]
  have hval4 : ∀ u : V, (e u).val = 4 ↔ u = z := fun u ↦ by
    rw [← e.injective.eq_iff, he4, Fin.ext_iff]
  simp only [unicyclicG3_adj, ne_eq, e.injective.eq_iff, hval0, hval1, hval2, hval3, hval4]
  rcases eq_or_ne x v₀ with rfl | hx0
  · rw [hadj_v₀]
    grind
  · rcases eq_or_ne y v₀ with rfl | hy0
    · rw [adj_comm, hadj_v₀]
      grind
    · rcases eq_or_ne x z with rfl | hxz
      · rw [hadj_z]
        grind
      · rcases eq_or_ne y z with rfl | hyz
        · rw [adj_comm, hadj_z]
          grind
        · rw [hadj_S x (hmemS x hx0 hxz) y (hmemS y hy0 hyz)]
          grind

/-- If $G$ is a unicyclic graph of order $n \ge 5$ with maximum degree $\Delta(G) = n - 2$, then
$G$ is isomorphic to $G_1$ (`unicyclicG1 n`), $G_2$ (`unicyclicG2 n`), or $G_3$
(`unicyclicG3 n`) (§3, proof of Theorem 3.1, p. 8, line 518). -/
theorem nonempty_iso_unicyclicG_of_maxDegree_eq_sub_two (hG : G.IsUnicyclic)
    (hn : 5 ≤ Fintype.card V) (hΔ : G.maxDegree = Fintype.card V - 2) :
    Nonempty (G ≃g unicyclicG1 (Fintype.card V)) ∨
      Nonempty (G ≃g unicyclicG2 (Fintype.card V)) ∨
      Nonempty (G ≃g unicyclicG3 (Fintype.card V)) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, hv₀_max⟩ := G.exists_maximal_degree_vertex
  have hv₀_deg : G.degree v₀ = Fintype.card V - 2 := by omega
  have hv₀_notMem : v₀ ∉ G.neighborFinset v₀ := G.notMem_neighborFinset_self v₀
  have hcompl_card : (insert v₀ (G.neighborFinset v₀))ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hv₀_notMem,
      G.card_neighborFinset_eq_degree, hv₀_deg]
    omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hz_mem_compl : z ∈ (insert v₀ (G.neighborFinset v₀))ᶜ := by
    rw [hz_eq]
    exact Finset.mem_singleton_self z
  rw [Finset.mem_compl, Finset.mem_insert, G.mem_neighborFinset, not_or] at hz_mem_compl
  have hz_ne : z ≠ v₀ := hz_mem_compl.1
  have hnot_adj_v₀_z : ¬ G.Adj v₀ z := hz_mem_compl.2
  let S : Finset V := ({v₀, z} : Finset V)ᶜ
  have hmemS : ∀ x : V, x ≠ v₀ → x ≠ z → x ∈ S := fun x hx0 hxz ↦ by simp [S, hx0, hxz]
  have hnotMemS : ∀ x ∈ S, v₀ ≠ x ∧ x ≠ z := fun x hx ↦ ne_of_mem_compl_pair hx
  have hN₀ : G.neighborFinset v₀ = S := by
    ext u
    have hu_compl : u ∈ (insert v₀ (G.neighborFinset v₀))ᶜ ↔ u = z := by
      rw [hz_eq, Finset.mem_singleton]
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, S] at hu_compl ⊢
    by_cases huv₀ : u = v₀
    · subst huv₀
      simp [hv₀_notMem]
    · tauto
  have hadj_v₀ : ∀ u : V, G.Adj v₀ u ↔ u ≠ v₀ ∧ u ≠ z := fun u ↦ by
    rw [← G.mem_neighborFinset, hN₀]
    simp [S]
  have hS_card : S.card = Fintype.card V - 2 := by
    rw [← hN₀, G.card_neighborFinset_eq_degree, hv₀_deg]
  have hNz_sub : G.neighborFinset z ⊆ S := by
    intro u hu
    have hadj := (G.mem_neighborFinset z u).mp hu
    have huz : u ≠ z := (G.ne_of_adj hadj).symm
    have huv₀ : u ≠ v₀ := fun h ↦ hnot_adj_v₀_z (h ▸ hadj.symm)
    simp [S, huv₀, huz]
  have hdeg_z_ge : 1 ≤ G.degree z := IsUnicyclic.one_le_degree hG (by omega) z
  have hdeg_S : ∀ u ∈ S,
      G.degree u =
        (G.neighborFinset u ∩ S).card + 1 + (if u ∈ G.neighborFinset z then 1 else 0) :=
    fun u huS ↦ by
      obtain ⟨h0u, huz⟩ := ne_of_mem_compl_pair huS
      have hv₀_in : v₀ ∈ G.neighborFinset u :=
        (G.mem_neighborFinset u v₀).mpr ((hadj_v₀ u).mpr ⟨h0u.symm, huz⟩).symm
      by_cases huz_adj : u ∈ G.neighborFinset z
      · have hz_in : z ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u z).mpr ((G.mem_neighborFinset z u).mp huz_adj).symm
        have hsplit : G.neighborFinset u = insert v₀ (insert z (G.neighborFinset u ∩ S)) := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_inter, S, Finset.mem_compl,
            Finset.mem_singleton]
          rcases eq_or_ne w v₀ with rfl | hw0
          · simp [hv₀_in]
          · rcases eq_or_ne w z with rfl | hwz
            · simp [hz_in]
            · simp [hw0, hwz]
        have hv₀_notMem : v₀ ∉ insert z (G.neighborFinset u ∩ S) := by
          simp [S, hz_ne.symm]
        have hz_notMem : z ∉ G.neighborFinset u ∩ S := by
          simp [S]
        simp only [huz_adj, ↓reduceIte]
        conv_lhs =>
          rw [← G.card_neighborFinset_eq_degree, hsplit,
            Finset.card_insert_of_notMem hv₀_notMem, Finset.card_insert_of_notMem hz_notMem]
      · have hz_notin : z ∉ G.neighborFinset u := fun h ↦
          huz_adj ((G.mem_neighborFinset z u).mpr ((G.mem_neighborFinset u z).mp h).symm)
        have hsplit : G.neighborFinset u = insert v₀ (G.neighborFinset u ∩ S) := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_inter, S, Finset.mem_compl,
            Finset.mem_singleton]
          rcases eq_or_ne w v₀ with rfl | hw0
          · simp [hv₀_in]
          · rcases eq_or_ne w z with rfl | hwz
            · simp [hz_notin, hw0]
            · simp [hw0, hwz]
        have hv₀_notMem : v₀ ∉ G.neighborFinset u ∩ S := by
          simp [S]
        simp only [huz_adj, ↓reduceIte, add_zero]
        conv_lhs =>
          rw [← G.card_neighborFinset_eq_degree, hsplit,
            Finset.card_insert_of_notMem hv₀_notMem]
  have hbalance : 2 * G.degree z + ∑ u ∈ S, (G.neighborFinset u ∩ S).card = 4 := by
    have htot : ∑ v : V, G.degree v = 2 * Fintype.card V :=
      IsUnicyclic.sum_degrees_eq_two_mul_card hG
    have hcompl := Finset.sum_add_sum_compl ({v₀, z} : Finset V) (fun v ↦ G.degree v)
    rw [Finset.sum_pair hz_ne.symm, htot, hv₀_deg] at hcompl
    have hsum_z :
        (∑ u ∈ S, if u ∈ G.neighborFinset z then 1 else 0) = G.degree z := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hNz_sub, G.card_neighborFinset_eq_degree]
    have hsum_S :
        ∑ u ∈ S, G.degree u =
          (∑ u ∈ S, (G.neighborFinset u ∩ S).card) + S.card + G.degree z := by
      rw [Finset.sum_congr rfl hdeg_S, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, mul_one, hsum_z]
    rw [hS_card] at hsum_S
    change (Fintype.card V - 2 + G.degree z) + ∑ u ∈ S, G.degree u = 2 * Fintype.card V at hcompl
    omega
  by_cases hsum0 : ∑ u ∈ S, (G.neighborFinset u ∩ S).card = 0
  · have hdeg_z : (G.neighborFinset z).card = 2 := by
      rw [G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨u₁, u₂, h12, hNz_eq⟩ := Finset.card_eq_two.mp hdeg_z
    have hu₁S : u₁ ∈ S := hNz_sub (by simp [hNz_eq])
    have hu₂S : u₂ ∈ S := hNz_sub (by simp [hNz_eq])
    have hadj_z : ∀ u : V, G.Adj z u ↔ u = u₁ ∨ u = u₂ := fun u ↦ by
      rw [← G.mem_neighborFinset, hNz_eq, Finset.mem_insert, Finset.mem_singleton]
    have hadj_S : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hxS y hyS hxy ↦ by
      have hcard0 : (G.neighborFinset x ∩ S).card = 0 :=
        Finset.sum_eq_zero_iff.mp hsum0 x hxS
      have hy_in : y ∈ G.neighborFinset x ∩ S :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyS⟩
      have hpos : 0 < (G.neighborFinset x ∩ S).card := Finset.card_pos.mpr ⟨y, hy_in⟩
      omega
    exact Or.inl
      (iso_unicyclicG1_of_maxDegree_sub_two_case hn hz_ne hadj_v₀ hmemS hnotMemS hu₁S hu₂S h12
        hadj_z hadj_S)
  · obtain ⟨_, _, _, _, _, _, hge2, hle_sum⟩ := sum_inter_card_ge_two_of_ne_zero G S hsum0
    have hsum2 : ∑ u ∈ S, (G.neighborFinset u ∩ S).card = 2 := by omega
    have hdeg_z : (G.neighborFinset z).card = 1 := by
      rw [G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨u₁, hu₁S, u₂, hu₂S, h12, hadj_S⟩ :=
      exists_unique_edge_on_finset_of_sum_inter_card_eq_two G S hsum2
    obtain ⟨w, hNz_eq⟩ := Finset.card_eq_one.mp hdeg_z
    have hwS : w ∈ S := hNz_sub (by simp [hNz_eq])
    have hadj_z : ∀ u : V, G.Adj z u ↔ u = w := fun u ↦ by
      rw [← G.mem_neighborFinset, hNz_eq, Finset.mem_singleton]
    rcases eq_or_ne u₁ w with rfl | h1w
    · exact Or.inr (Or.inl
        (iso_unicyclicG2_of_maxDegree_sub_two_case hn hz_ne hadj_v₀ hmemS hnotMemS hu₁S hu₂S h12
          hadj_z hadj_S))
    · rcases eq_or_ne u₂ w with rfl | h2w
      · have hadj_S' : ∀ x ∈ S, ∀ y ∈ S,
            G.Adj x y ↔ (x = u₂ ∧ y = u₁) ∨ (x = u₁ ∧ y = u₂) := fun x hxS y hyS ↦ by
          rw [hadj_S x hxS y hyS, or_comm]
        exact Or.inr (Or.inl
          (iso_unicyclicG2_of_maxDegree_sub_two_case hn hz_ne hadj_v₀ hmemS hnotMemS hu₂S hu₁S
            h12.symm hadj_z hadj_S'))
      · exact Or.inr (Or.inr
          (iso_unicyclicG3_of_maxDegree_sub_two_case hn hz_ne hadj_v₀ hmemS hnotMemS hu₁S hu₂S hwS
            h12 h1w h2w hadj_z hadj_S))

end MaxDegreeSubTwo

/-! ### 5. Lemma 2.3 (`\label{lemma 3}`, Upper Bound and Full Characterization) -/

section Lemma2_3_UpperBound

variable {V : Type*} [Fintype V]

private lemma exists_cycle_edge_not_incident {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (v₀ : V) :
    ∃ v₁ v₂ : V, G.Adj v₁ v₂ ∧ v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧
      (G.deleteEdges {s(v₁, v₂)}).IsTree := by
  classical
  obtain ⟨γ, -, -⟩ := hG.existsUnique_simpleCycle
  have hinc : (γ.edges.filter fun e ↦ v₀ ∈ e).card ≤ 2 := by
    by_cases hv : ∃ e ∈ γ.edges, v₀ ∈ e
    · exact (γ.card_edges_incident_of_mem hv).le
    · rw [Finset.filter_eq_empty_iff.mpr fun e he hve ↦ hv ⟨e, he, hve⟩, Finset.card_empty]
      exact Nat.zero_le 2
  have hcard := Finset.card_filter_add_card_filter_not (s := γ.edges) (fun e ↦ v₀ ∈ e)
  have hlen : 3 ≤ γ.edges.card := by
    simpa [SimpleCycle.length_def] using γ.three_le_length
  have hpos : 0 < (γ.edges.filter fun e ↦ v₀ ∉ e).card := by omega
  obtain ⟨e₀, he₀_filt⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at he₀_filt
  obtain ⟨he₀, hv₀_not⟩ := he₀_filt
  induction e₀ using Sym2.ind with
  | _ v₁ v₂ =>
    have hadj : G.Adj v₁ v₂ := γ.edges_subset_edgeSet he₀
    rw [Sym2.mem_iff, not_or] at hv₀_not
    exact ⟨v₁, v₂, hadj, hv₀_not.1, hv₀_not.2, hG.deleteEdge_isTree_of_mem he₀⟩

omit [Fintype V] in
private noncomputable def treeWalk {T : SimpleGraph V} (hT : T.IsTree) (v₀ w : V) :
    T.Walk w v₀ :=
  (hT.existsUnique_path w v₀).choose

omit [Fintype V] in
private lemma treeWalk_isPath {T : SimpleGraph V} (hT : T.IsTree) (v₀ w : V) :
    (treeWalk hT v₀ w).IsPath :=
  (hT.existsUnique_path w v₀).choose_spec.1

omit [Fintype V] in
private lemma treeWalk_unique {T : SimpleGraph V} (hT : T.IsTree) {v₀ w : V}
    (p : T.Walk w v₀) (hp : p.IsPath) :
    p = treeWalk hT v₀ w :=
  (hT.existsUnique_path w v₀).choose_spec.2 p hp

omit [Fintype V] in
private noncomputable def treeDist {T : SimpleGraph V} (hT : T.IsTree) (v₀ w : V) : ℕ :=
  (treeWalk hT v₀ w).length

omit [Fintype V] in
private noncomputable def treeParent {T : SimpleGraph V} (hT : T.IsTree) (v₀ w : V) : V :=
  (treeWalk hT v₀ w).snd

omit [Fintype V] in
private lemma treeWalk_cons_of_notMem_support {T : SimpleGraph V} (hT : T.IsTree) {v₀ a b : V}
    (hab : T.Adj a b) (ha : a ∉ (treeWalk hT v₀ b).support) :
    a ≠ v₀ ∧ b = treeParent hT v₀ a ∧ treeDist hT v₀ a = treeDist hT v₀ b + 1 := by
  have hcons : Walk.cons hab (treeWalk hT v₀ b) = treeWalk hT v₀ a :=
    treeWalk_unique hT (Walk.cons hab (treeWalk hT v₀ b))
      ((treeWalk_isPath hT v₀ b).cons ha)
  have hne : a ≠ v₀ := fun h ↦ ha (h ▸ Walk.end_mem_support (treeWalk hT v₀ b))
  have hpar : b = treeParent hT v₀ a := by
    rw [treeParent, ← hcons, Walk.snd_cons]
  have hdist : treeDist hT v₀ a = treeDist hT v₀ b + 1 := by
    rw [treeDist, treeDist, ← hcons, Walk.length_cons]
  exact ⟨hne, hpar, hdist⟩

omit [Fintype V] in
private lemma treeDist_lt_of_mem_support {T : SimpleGraph V} (hT : T.IsTree)
    {v₀ a b : V} (hab : a ≠ b) (ha : a ∈ (treeWalk hT v₀ b).support) :
    treeDist hT v₀ a < treeDist hT v₀ b := by
  classical
  have hdrop : (treeWalk hT v₀ b).dropUntil a ha = treeWalk hT v₀ a :=
    treeWalk_unique hT ((treeWalk hT v₀ b).dropUntil a ha)
      ((treeWalk_isPath hT v₀ b).dropUntil ha)
  have hsplit := congrArg Walk.length (Walk.take_spec (treeWalk hT v₀ b) ha)
  rw [Walk.length_append, hdrop] at hsplit
  have hnnil : ¬ ((treeWalk hT v₀ b).takeUntil a ha).Nil := by
    rw [Walk.nil_takeUntil]
    exact hab.symm
  have hpos : 0 < ((treeWalk hT v₀ b).takeUntil a ha).length :=
    Nat.pos_of_ne_zero (Walk.length_eq_zero_iff.not.mpr hnnil)
  change ((treeWalk hT v₀ b).takeUntil a ha).length + treeDist hT v₀ a = treeDist hT v₀ b at hsplit
  omega

omit [Fintype V] in
private lemma treeParent_adj_and_treeDist {T : SimpleGraph V} (hT : T.IsTree) {v₀ w : V}
    (hw : w ≠ v₀) :
    T.Adj w (treeParent hT v₀ w) ∧
      treeDist hT v₀ w = treeDist hT v₀ (treeParent hT v₀ w) + 1 := by
  have hp_path : (treeWalk hT v₀ w).IsPath := treeWalk_isPath hT v₀ w
  cases hp : treeWalk hT v₀ w with
  | nil => exact False.elim (hw rfl)
  | @cons _ p _ hadj q =>
    have hq_path : q.IsPath := (hp ▸ hp_path).of_cons
    have hq_eq : q = treeWalk hT v₀ p := treeWalk_unique hT q hq_path
    have hpar : treeParent hT v₀ w = p := by
      rw [treeParent, hp, Walk.snd_cons]
    refine ⟨hpar ▸ hadj, ?_⟩
    rw [treeDist, hp, Walk.length_cons, hpar, hq_eq, ← treeDist]

omit [Fintype V] in
private lemma tree_adj_iff_treeParent {T : SimpleGraph V} (hT : T.IsTree) (v₀ u v : V) :
    T.Adj u v ↔
      (u ≠ v₀ ∧ v = treeParent hT v₀ u) ∨ (v ≠ v₀ ∧ u = treeParent hT v₀ v) := by
  classical
  constructor
  · intro huv
    by_cases hu : u ∈ (treeWalk hT v₀ v).support
    · by_cases hv : v ∈ (treeWalk hT v₀ u).support
      · have h1 := treeDist_lt_of_mem_support hT (T.ne_of_adj huv) hu
        have h2 := treeDist_lt_of_mem_support hT (T.ne_of_adj huv.symm) hv
        omega
      · obtain ⟨hne, hpar, -⟩ := treeWalk_cons_of_notMem_support hT huv.symm hv
        exact Or.inr ⟨hne, hpar⟩
    · obtain ⟨hne, hpar, -⟩ := treeWalk_cons_of_notMem_support hT huv hu
      exact Or.inl ⟨hne, hpar⟩
  · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact (treeParent_adj_and_treeDist hT hu).1
    · exact (treeParent_adj_and_treeDist hT hv).1.symm

omit [Fintype V] in
private lemma not_treeParent_both {T : SimpleGraph V} (hT : T.IsTree) (v₀ u v : V) :
    ¬ ((u ≠ v₀ ∧ v = treeParent hT v₀ u) ∧ (v ≠ v₀ ∧ u = treeParent hT v₀ v)) := by
  rintro ⟨⟨hu, rfl⟩, ⟨hv, hvu⟩⟩
  have h1 := (treeParent_adj_and_treeDist hT hu).2
  have h2 := (treeParent_adj_and_treeDist hT hv).2
  rw [← hvu] at h2
  omega

omit [Fintype V] in
private lemma ite_four_disjoint {A B C D : Prop} [Decidable A] [Decidable B]
    [Decidable C] [Decidable D] (hAB : ¬ (A ∧ B)) (hAC : ¬ (A ∧ C)) (hAD : ¬ (A ∧ D))
    (hBC : ¬ (B ∧ C)) (hBD : ¬ (B ∧ D)) (hCD : ¬ (C ∧ D)) (r : ℝ) :
    (if A ∨ B ∨ C ∨ D then r else 0) =
      (if A then r else 0) + (if B then r else 0) +
        (if C then r else 0) + (if D then r else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
    try (exfalso; tauto)
  all_goals simp [hA, hB, hC, hD]

private lemma sum_quad_of_parent_decomp [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] {v₀ v₁ v₂ : V} (p : V → V)
    (h12 : v₁ ≠ v₂)
    (hadj : ∀ u v : V,
      R u v ↔
        (u ≠ v₀ ∧ v = p u) ∨ (v ≠ v₀ ∧ u = p v) ∨
          (u = v₁ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₁))
    (hdisj_p : ∀ u v : V, ¬ ((u ≠ v₀ ∧ v = p u) ∧ (v ≠ v₀ ∧ u = p v)))
    (hnot12 : ¬ ((v₁ ≠ v₀ ∧ v₂ = p v₁) ∨ (v₂ ≠ v₀ ∧ v₁ = p v₂)))
    (x : V → ℝ) :
    (∑ u : V, x u * ∑ v : V, (if R u v then (1 : ℝ) else 0) * x v) =
      2 * (∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x (p w)) + 2 * (x v₁ * x v₂) := by
  have hterm : ∀ u v : V,
      x u * ((if R u v then (1 : ℝ) else 0) * x v) =
        (if u ≠ v₀ then (if v = p u then x u * x v else 0) else 0) +
        (if v ≠ v₀ then (if u = p v then x u * x v else 0) else 0) +
        (if u = v₁ then (if v = v₂ then x u * x v else 0) else 0) +
        (if u = v₂ then (if v = v₁ then x u * x v else 0) else 0) := fun u v ↦ by
    have hlhs :
        x u * ((if R u v then (1 : ℝ) else 0) * x v) =
          if (u ≠ v₀ ∧ v = p u) ∨ (v ≠ v₀ ∧ u = p v) ∨
              (u = v₁ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₁) then x u * x v else 0 := by
      by_cases hR : R u v
      · have hR' := (hadj u v).mp hR
        simp [hR, hR']
      · have hR' := mt (hadj u v).mpr hR
        simp [hR, hR']
    have hAC : ¬ ((u ≠ v₀ ∧ v = p u) ∧ (u = v₁ ∧ v = v₂)) := by
      rintro ⟨h1, rfl, rfl⟩
      exact hnot12 (Or.inl h1)
    have hAD : ¬ ((u ≠ v₀ ∧ v = p u) ∧ (u = v₂ ∧ v = v₁)) := by
      rintro ⟨h1, rfl, rfl⟩
      exact hnot12 (Or.inr h1)
    have hBC : ¬ ((v ≠ v₀ ∧ u = p v) ∧ (u = v₁ ∧ v = v₂)) := by
      rintro ⟨h2, rfl, rfl⟩
      exact hnot12 (Or.inr h2)
    have hBD : ¬ ((v ≠ v₀ ∧ u = p v) ∧ (u = v₂ ∧ v = v₁)) := by
      rintro ⟨h2, rfl, rfl⟩
      exact hnot12 (Or.inl h2)
    have hCD : ¬ ((u = v₁ ∧ v = v₂) ∧ (u = v₂ ∧ v = v₁)) := by
      rintro ⟨⟨rfl, rfl⟩, ⟨heq, _⟩⟩
      exact h12 heq
    rw [hlhs, ite_four_disjoint (hdisj_p u v) hAC hAD hBC hBD hCD]
    simp only [← ite_and]
  have hmul : ∀ u : V,
      x u * (∑ v : V, (if R u v then (1 : ℝ) else 0) * x v) =
        ∑ v : V, x u * ((if R u v then (1 : ℝ) else 0) * x v) :=
    fun u ↦ Finset.mul_sum _ _ _
  simp_rw [hmul, hterm, Finset.sum_add_distrib]
  have h1 :
      (∑ u : V, ∑ v : V, if u ≠ v₀ then (if v = p u then x u * x v else 0) else 0) =
        ∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x (p w) := by
    have hinner : ∀ u : V,
        (∑ v : V, if u ≠ v₀ then (if v = p u then x u * x v else 0) else 0) =
          if u ∈ ({v₀} : Finset V)ᶜ then x u * x (p u) else 0 := fun u ↦ by
      by_cases hu : u = v₀ <;> simp [hu]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 :
      (∑ u : V, ∑ v : V, if v ≠ v₀ then (if u = p v then x u * x v else 0) else 0) =
        ∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x (p w) := by
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        (∑ u : V, if v ≠ v₀ then (if u = p v then x u * x v else 0) else 0) =
          if v ∈ ({v₀} : Finset V)ᶜ then x v * x (p v) else 0 := fun v ↦ by
      by_cases hv : v = v₀ <;> simp [hv, mul_comm]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h3 :
      (∑ u : V, ∑ v : V, if u = v₁ then (if v = v₂ then x u * x v else 0) else 0) =
        x v₁ * x v₂ := by
    have hinner : ∀ u : V,
        (∑ v : V, if u = v₁ then (if v = v₂ then x u * x v else 0) else 0) =
          if u = v₁ then x u * x v₂ else 0 := fun u ↦ by
      by_cases hu : u = v₁ <;> simp [hu]
    simp [hinner]
  have h4 :
      (∑ u : V, ∑ v : V, if u = v₂ then (if v = v₁ then x u * x v else 0) else 0) =
        x v₂ * x v₁ := by
    have hinner : ∀ u : V,
        (∑ v : V, if u = v₂ then (if v = v₁ then x u * x v else 0) else 0) =
          if u = v₂ then x u * x v₁ else 0 := fun u ↦ by
      by_cases hu : u = v₂ <;> simp [hu]
    simp [hinner]
  rw [h1, h2, h3, h4]
  ring

private lemma dotProduct_adjMatrix_mulVec_of_deleteEdge_isTree [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ v₁ v₂ : V}
    (hadj12 : G.Adj v₁ v₂) (hT : (G.deleteEdges {s(v₁, v₂)}).IsTree) (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      2 * (∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x (treeParent hT v₀ w)) + 2 * (x v₁ * x v₂) := by
  have h12 : v₁ ≠ v₂ := G.ne_of_adj hadj12
  have hadj : ∀ u v : V,
      G.Adj u v ↔
        (u ≠ v₀ ∧ v = treeParent hT v₀ u) ∨ (v ≠ v₀ ∧ u = treeParent hT v₀ v) ∨
          (u = v₁ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₁) := fun u v ↦ by
    have hT_adj := tree_adj_iff_treeParent hT v₀ u v
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hT_adj
    constructor
    · intro huv
      by_cases he : (u = v₁ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₁)
      · exact Or.inr (Or.inr he)
      · exact (hT_adj.mp ⟨huv, he⟩).elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    · rintro (h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hT_adj.mpr (Or.inl h1)).1
      · exact (hT_adj.mpr (Or.inr h2)).1
      · exact hadj12
      · exact hadj12.symm
  have hnot12 :
      ¬ ((v₁ ≠ v₀ ∧ v₂ = treeParent hT v₀ v₁) ∨ (v₂ ≠ v₀ ∧ v₁ = treeParent hT v₀ v₂)) := by
    have hT_adj := tree_adj_iff_treeParent hT v₀ v₁ v₂
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hT_adj
    exact fun h ↦ (hT_adj.mpr h).2 rfl
  simp only [dotProduct, Matrix.mulVec, adjMatrix_apply]
  exact sum_quad_of_parent_decomp G.Adj (treeParent hT v₀) h12 hadj
    (not_treeParent_both hT v₀) hnot12 x

private lemma starPlusEdgeGraph_quad_and_row_zero [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {v₀ v₁ v₂ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (e : V ≃ Fin (Fintype.card V))
    (he0 : e v₀ = ⟨0, by omega⟩) (he1 : e v₁ = ⟨1, by omega⟩) (he2 : e v₂ = ⟨2, by omega⟩)
    (x : V → ℝ) :
    ((fun i ↦ x (e.symm i)) ⬝ᵥ (fun i ↦ x (e.symm i))) = x ⬝ᵥ x ∧
      ((fun i ↦ x (e.symm i)) ⬝ᵥ
        ((starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ *ᵥ (fun i ↦ x (e.symm i)))) =
        2 * (∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x v₀) + 2 * (x v₁ * x v₂) ∧
      ((starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ *ᵥ (fun i ↦ x (e.symm i)))
        ⟨0, by omega⟩ =
        ∑ w ∈ ({v₀} : Finset V)ᶜ, x w := by
  let y : Fin (Fintype.card V) → ℝ := fun i ↦ x (e.symm i)
  have hval0 : ∀ w : V, (e w).val = 0 ↔ w = v₀ := fun w ↦ by
    rw [← e.injective.eq_iff, he0, Fin.ext_iff]
  have hval1 : ∀ w : V, (e w).val = 1 ↔ w = v₁ := fun w ↦ by
    rw [← e.injective.eq_iff, he1, Fin.ext_iff]
  have hval2 : ∀ w : V, (e w).val = 2 ↔ w = v₂ := fun w ↦ by
    rw [← e.injective.eq_iff, he2, Fin.ext_iff]
  have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
    simp only [dotProduct, y]
    rw [← e.sum_comp]
    simp
  have hadj_e : ∀ u v : V,
      (starPlusEdgeGraph (Fintype.card V)).Adj (e u) (e v) ↔
        (u ≠ v₀ ∧ v = v₀) ∨ (v ≠ v₀ ∧ u = v₀) ∨
          (u = v₁ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₁) := fun u v ↦ by
    simp only [starPlusEdgeGraph_adj, ne_eq, e.injective.eq_iff, hval0, hval1, hval2]
    grind
  have hquad :
      y ⬝ᵥ ((starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ *ᵥ y) =
        2 * (∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x v₀) + 2 * (x v₁ * x v₂) := by
    have hreindex :
        y ⬝ᵥ ((starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ *ᵥ y) =
          ∑ u : V, x u * ∑ v : V,
            (if (starPlusEdgeGraph (Fintype.card V)).Adj (e u) (e v) then (1 : ℝ) else 0) *
              x v := by
      simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, y]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← e.sum_comp]
      simp
    rw [hreindex]
    exact sum_quad_of_parent_decomp
      (fun u v ↦ (starPlusEdgeGraph (Fintype.card V)).Adj (e u) (e v))
      (fun _ ↦ v₀) h12 hadj_e
      (fun _ _ ⟨⟨_, hv⟩, ⟨hv', _⟩⟩ ↦ hv' hv)
      (fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ h02 h2.symm) (fun ⟨_, h1⟩ ↦ h01 h1.symm)) x
  have hrow0 :
      ((starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ *ᵥ y) ⟨0, by omega⟩ =
        ∑ w ∈ ({v₀} : Finset V)ᶜ, x w := by
    simp only [Matrix.mulVec, dotProduct, y]
    rw [← e.sum_comp, ← he0]
    have hterm0 : ∀ w : V,
        (starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ (e v₀) (e w) * x (e.symm (e w)) =
          if w ∈ ({v₀} : Finset V)ᶜ then x w else 0 := fun w ↦ by
      have hw : (starPlusEdgeGraph (Fintype.card V)).Adj (e v₀) (e w) ↔ w ≠ v₀ := by
        rw [hadj_e v₀ w]
        grind
      rw [adjMatrix_apply, Equiv.symm_apply_apply]
      simp only [hw, Finset.mem_compl, Finset.mem_singleton]
      split_ifs <;> ring
    simp_rw [hterm0]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact ⟨hyy, hquad, hrow0⟩

/-- **Lemma 2.3 (upper bound)** (`\label{lemma 3}`, §2, p. 2, Brualdi–Solheid 1986): for any
unicyclic graph $G$ of order $n \ge 3$, $\rho(A(G)) \le \rho(A(S_n + e))$. -/
theorem lemma_2_3_adjSpectralRadius_le_starPlusEdgeGraph
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hn : 3 ≤ Fintype.card V) :
    G.adjSpectralRadius ≤ (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx_pos, hxx, hAx⟩ := hG.1.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨v₀, -, hv₀_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  obtain ⟨v₁, v₂, hadj12, h01, h02, hT⟩ := exists_cycle_edge_not_incident hG v₀
  have h12 : v₁ ≠ v₂ := G.ne_of_adj hadj12
  obtain ⟨e, he0, he1, he2⟩ := exists_equiv_fin_three hn h01 h02 h12
  obtain ⟨hyy, hquad_S, -⟩ :=
    starPlusEdgeGraph_quad_and_row_zero hn h01 h02 h12 e he0 he1 he2 x
  have hquad_G := dotProduct_adjMatrix_mulVec_of_deleteEdge_isTree hadj12 hT (v₀ := v₀) x
  have hG_ray : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius := by
    rw [hAx, dotProduct_smul, smul_eq_mul, hxx, mul_one]
  have hsum_le :
      ∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x (treeParent hT v₀ w) ≤
        ∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x v₀ :=
    Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left (hv₀_max (treeParent hT v₀ w) (Finset.mem_univ _)) (hx_pos w).le
  have hS_ray :
      ((fun i ↦ x (e.symm i)) ⬝ᵥ
        ((starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ *ᵥ (fun i ↦ x (e.symm i)))) ≤
        (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius := by
    have hle :=
      (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius_dotProduct_mulVec_le
        (fun i ↦ x (e.symm i))
    rwa [hyy, hxx, mul_one] at hle
  linarith

/-- **Lemma 2.3 (upper-bound equality characterization)** (`\label{lemma 3}`, §2, p. 2,
Brualdi–Solheid 1986): for any unicyclic graph $G$ of order $n \ge 3$,
$\rho(A(G)) = \rho(A(S_n + e))$ if and only if $G \cong S_n + e$. -/
theorem lemma_2_3_adjSpectralRadius_eq_starPlusEdgeGraph_iff_nonempty_iso
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hn : 3 ≤ Fintype.card V) :
    G.adjSpectralRadius = (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius ↔
      Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) := by
  refine ⟨fun hρ ↦ ?_, fun ⟨iso⟩ ↦ iso.adjSpectralRadius_eq⟩
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx_pos, hxx, hAx⟩ := hG.1.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨v₀, -, hv₀_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  obtain ⟨v₁, v₂, hadj12, h01, h02, hT⟩ := exists_cycle_edge_not_incident hG v₀
  have h12 : v₁ ≠ v₂ := G.ne_of_adj hadj12
  obtain ⟨e, he0, he1, he2⟩ := exists_equiv_fin_three hn h01 h02 h12
  obtain ⟨hyy, hquad_S, hrow0⟩ :=
    starPlusEdgeGraph_quad_and_row_zero hn h01 h02 h12 e he0 he1 he2 x
  have hquad_G := dotProduct_adjMatrix_mulVec_of_deleteEdge_isTree hadj12 hT (v₀ := v₀) x
  have hG_ray : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius := by
    rw [hAx, dotProduct_smul, smul_eq_mul, hxx, mul_one]
  have hsum_le :
      ∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x (treeParent hT v₀ w) ≤
        ∑ w ∈ ({v₀} : Finset V)ᶜ, x w * x v₀ :=
    Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left (hv₀_max (treeParent hT v₀ w) (Finset.mem_univ _)) (hx_pos w).le
  have hS_ray_le :
      ((fun i ↦ x (e.symm i)) ⬝ᵥ
        ((starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ *ᵥ (fun i ↦ x (e.symm i)))) ≤
        (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius := by
    have hle :=
      (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius_dotProduct_mulVec_le
        (fun i ↦ x (e.symm i))
    rwa [hyy, hxx, mul_one] at hle
  have hS_att :
      ((fun i ↦ x (e.symm i)) ⬝ᵥ
        ((starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ *ᵥ (fun i ↦ x (e.symm i)))) =
        ((starPlusEdgeGraph (Fintype.card V)).isSymm_adjMatrix (α := ℝ)).maxEigenvalue *
          ((fun i ↦ x (e.symm i)) ⬝ᵥ (fun i ↦ x (e.symm i))) := by
    rw [← (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius_eq_maxEigenvalue, hyy, hxx,
      mul_one]
    linarith
  have heig_S :
      (starPlusEdgeGraph (Fintype.card V)).adjMatrix ℝ *ᵥ (fun i ↦ x (e.symm i)) =
        (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius • (fun i ↦ x (e.symm i)) := by
    rw [(starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius_eq_maxEigenvalue]
    exact ((starPlusEdgeGraph (Fintype.card V)).isSymm_adjMatrix
      (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hS_att
  have hy0 : x (e.symm ⟨0, by omega⟩) = x v₀ := by
    simp [← he0]
  have hS_at_0 :
      ∑ w ∈ ({v₀} : Finset V)ᶜ, x w = G.adjSpectralRadius * x v₀ := by
    have h0 := congrFun heig_S ⟨0, by omega⟩
    rw [hrow0, Pi.smul_apply, smul_eq_mul, hy0, ← hρ] at h0
    exact h0
  have hG_at_0 :
      ∑ w ∈ G.neighborFinset v₀, x w = G.adjSpectralRadius * x v₀ := by
    have h0 := congrFun hAx v₀
    rw [Pi.smul_apply, smul_eq_mul] at h0
    rw [← h0, Matrix.mulVec, dotProduct]
    simp only [adjMatrix_apply, boole_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext w
    simp [mem_neighborFinset]
  have hsub : G.neighborFinset v₀ ⊆ ({v₀} : Finset V)ᶜ := fun w hw ↦ by
    rw [Finset.mem_compl, Finset.mem_singleton]
    exact (G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hw)).symm
  have hN₀ : G.neighborFinset v₀ = ({v₀} : Finset V)ᶜ := by
    by_contra hne
    obtain ⟨w, hw_compl, hw_not⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub hne)
    have hlt :
        ∑ u ∈ G.neighborFinset v₀, x u < ∑ u ∈ ({v₀} : Finset V)ᶜ, x u :=
      Finset.sum_lt_sum_of_subset hsub hw_compl hw_not (hx_pos w) fun u _ _ ↦ (hx_pos u).le
    linarith
  have hv₀_deg : G.degree v₀ = Fintype.card V - 1 := by
    rw [← G.card_neighborFinset_eq_degree, hN₀, Finset.card_compl, Finset.card_singleton]
  have hmax_le := maxDegree_le_card_sub_one G (by omega)
  have hle_max := G.degree_le_maxDegree v₀
  exact nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq_sub_one hG hn (by omega)

/-- **Lemma 2.3 (complete statement)** (`\label{lemma 3}`, §2, p. 2, `arXiv:2205.04924v1`): for
every unicyclic graph $G$ of order $n \ge 3$,
$$2 = \rho(A(C_n)) \le \rho(A(G)) \le \rho(A(S_n + e)),$$
with lower equality if and only if $G \cong C_n$ and upper equality if and only if
$G \cong S_n + e$. -/
theorem lemma_2_3_full {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hn : 3 ≤ Fintype.card V) :
    (cycleGraph (Fintype.card V)).adjSpectralRadius = 2 ∧
      (cycleGraph (Fintype.card V)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      G.adjSpectralRadius ≤ (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius ∧
      (G.adjSpectralRadius = (cycleGraph (Fintype.card V)).adjSpectralRadius ↔
        Nonempty (G ≃g cycleGraph (Fintype.card V))) ∧
      (G.adjSpectralRadius = (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius ↔
        Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V))) := by
  have hC : (cycleGraph (Fintype.card V)).adjSpectralRadius = 2 :=
    adjSpectralRadius_cycleGraph hn
  refine ⟨hC, ?_, lemma_2_3_adjSpectralRadius_le_starPlusEdgeGraph hG hn, ?_,
    lemma_2_3_adjSpectralRadius_eq_starPlusEdgeGraph_iff_nonempty_iso hG hn⟩
  · rw [hC]
    exact lemma_2_3_two_le_adjSpectralRadius_of_isUnicyclic hG hn
  · rw [hC]
    exact lemma_2_3_adjSpectralRadius_eq_two_iff_nonempty_iso_cycleGraph hG hn

end Lemma2_3_UpperBound

end Papers.arxiv_2205_04924
