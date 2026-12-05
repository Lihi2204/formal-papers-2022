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

public import Papers.arxiv_2205_04924.CandidateGraphs
public import Papers.arxiv_2205_04924.Defs
public import Papers.arxiv_2205_04924.Lemmas

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Spectral Radius Upper Bounds for Unicyclic Graphs with $\Delta \le n - 3$ (`arxiv-2205.04924`, §3)

This module formalizes the upper bounds on the arithmetic-geometric spectral radius $\rho_{ag}(G)$
of unicyclic graphs $G$ of order $n \ge 5$ with maximum degree $\Delta \le n - 3$ (and the twelve
$\Delta = n - 3$ families $U_{n,1}, \dots, U_{n,12}$ of Fig. 2 and Table 2) from Section 3 of
Ruiling Zheng and Xian'an Jin, *"Arithmetic-Geometric spectral radii of Unicyclic graphs"*
(`arXiv:2205.04924v1`):

1. **Medium and large orders ($8 \le n \le 15$ and $n \ge 8$)**:
   - `agSpectralRadius_lt_half_sub_one_point_four_five_of_maxDegree_le_sub_three`: for any
     unicyclic graph $G$ of order $8 \le n \le 15$ with $\Delta \le n - 3$,
     $\rho_{ag}(G) < \frac{n - 1.45}{2}$.
   - `agSpectralRadius_lt_unicyclicG3_of_maxDegree_le_sub_three`: for any unicyclic graph $G$ of
     order $n \ge 8$ with $\Delta \le n - 3$, $\rho_{ag}(G) < \rho_{ag}(G_3)$.
2. **Table 2 upper bound for $U_{n,1}, \dots, U_{n,12}$ ($8 \le n \le 15$)**:
   - `agSpectralRadius_unicyclicU_lt`: for $8 \le n \le 15$ and `idx : Fin 12`,
     $\rho_{ag}(U_{n,\text{idx}+1}) < \frac{n - 1.45}{2}$.
3. **Small orders ($5 \le n \le 7$, Theorem 3.1(i))**:
   - `agSpectralRadius_lt_unicyclicG1_of_maxDegree_le_sub_three`: for any unicyclic graph $G$ of
     order $5 \le n \le 7$ with $\Delta \le n - 3$, $\rho_{ag}(G) < \rho_{ag}(G_1)$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04924

open SimpleGraph

/-! ### 1. Weighted Square-Root Degree Collatz–Wielandt Criterion and Leaf-Neighbor Degree Bound -/

private lemma agSpectralRadius_lt_of_weighted_sqrtDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (hdeg : ∀ v : V, 1 ≤ G.degree v)
    (c : V → ℝ) (hc : ∀ v : V, 0 < c v) {τ : ℝ}
    (hrow : ∀ v : V,
      ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u <
        2 * (G.degree v : ℝ) * τ * c v) :
    agSpectralRadius G < τ := by
  let X : V → ℝ := fun v ↦ c v * Real.sqrt (G.degree v : ℝ)
  have hX_pos : ∀ v : V, 0 < X v := fun v ↦
    mul_pos (hc v) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v)))
  rw [agSpectralRadius_def]
  refine realSpectralRadius_lt_of_mulVec_lt (agMatrix_entry_nonneg G) hX_pos fun v ↦ ?_
  have hdv_pos : 0 < (G.degree v : ℝ) := Nat.cast_pos.mpr (hdeg v)
  have hsqv_pos : 0 < Real.sqrt (G.degree v : ℝ) := Real.sqrt_pos.mpr hdv_pos
  have hsqv_sq : Real.sqrt (G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ) = (G.degree v : ℝ) :=
    Real.mul_self_sqrt hdv_pos.le
  have hLHS :
      2 * Real.sqrt (G.degree v : ℝ) * (agMatrix G *ᵥ X) v =
        ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u := by
    simp only [Matrix.mulVec, dotProduct, agMatrix_apply, X, ite_mul, zero_mul,
      ← Finset.sum_filter, G.neighborFinset_eq_filter]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdu_pos : 0 < (G.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
    have hsqu_ne : Real.sqrt (G.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdu_pos).ne'
    have hsqv_ne : Real.sqrt (G.degree v : ℝ) ≠ 0 := hsqv_pos.ne'
    rw [Real.sqrt_mul hdv_pos.le]
    field_simp [hsqu_ne, hsqv_ne]
  have hRHS :
      2 * Real.sqrt (G.degree v : ℝ) * (τ * X v) = 2 * (G.degree v : ℝ) * τ * c v := by
    calc
      2 * Real.sqrt (G.degree v : ℝ) * (τ * X v)
          = 2 * (Real.sqrt (G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ)) * τ * c v := by
        dsimp only [X]; ring
      _ = 2 * (G.degree v : ℝ) * τ * c v := by rw [hsqv_sq]
  have hlt : 2 * Real.sqrt (G.degree v : ℝ) * (agMatrix G *ᵥ X) v <
      2 * Real.sqrt (G.degree v : ℝ) * (τ * X v) := by
    rw [hLHS, hRHS]
    exact hrow v
  exact lt_of_mul_lt_mul_left hlt (by positivity)

private lemma sum_neighborFinset_weighted_le_of_linear {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ) (v : V) {A B : ℝ}
    (hlin : ∀ u ∈ G.neighborFinset v,
      ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u ≤ A + B * (G.degree u : ℝ)) :
    ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u ≤
      (G.degree v : ℝ) * A + B * (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) := by
  calc
    ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u
        ≤ ∑ u ∈ G.neighborFinset v, (A + B * (G.degree u : ℝ)) :=
      Finset.sum_le_sum hlin
    _ = (G.degree v : ℝ) * A + B * (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
        nsmul_eq_mul, ← Finset.mul_sum]

private lemma sum_neighborFinset_weighted_le_of_le_const {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ) (v : V) {M : ℝ}
    (hM : ∀ u ∈ G.neighborFinset v, c u ≤ M) :
    ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u ≤
      M * ((G.degree v : ℝ) ^ 2 + ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) := by
  have h1 := sum_neighborFinset_weighted_le_of_linear G c v
    (A := M * (G.degree v : ℝ)) (B := M) fun u hu ↦ by
      have hcu := hM u hu
      have hdu : 0 ≤ (G.degree v : ℝ) + (G.degree u : ℝ) := by positivity
      nlinarith
  linarith

private lemma sum_neighborFinset_degree_le_of_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hmax : ∀ u : V, G.degree u ≤ Δ) {v : V} (hv : G.degree v = 1) :
    ∑ u ∈ G.neighborFinset v, G.degree u ≤ Δ := by
  calc
    ∑ u ∈ G.neighborFinset v, G.degree u
        ≤ (G.neighborFinset v).card • Δ :=
      Finset.sum_le_card_nsmul _ _ _ fun u _ ↦ hmax u
    _ = Δ := by rw [G.card_neighborFinset_eq_degree, hv, one_nsmul]

private lemma mem_of_walk_of_neighborFinset_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V}
    (hT : ∀ x ∈ T, G.neighborFinset x ⊆ T) :
    ∀ {x y : V}, G.Walk x y → x ∈ T → y ∈ T
  | _, _, .nil, hx => hx
  | _, _, .cons hadj p, hx =>
    mem_of_walk_of_neighborFinset_subset hT p (hT _ hx ((G.mem_neighborFinset _ _).mpr hadj))

private lemma two_le_degree_of_adj_of_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 3 ≤ Fintype.card V) {v u : V} (hv : G.degree v = 1) (hvu : G.Adj v u) :
    2 ≤ G.degree u := by
  classical
  by_contra hlt
  have hu_le : G.degree u ≤ 1 := by omega
  have hnv : G.neighborFinset v = {u} := by
    refine (Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree, hv])).elim
      fun z hz ↦ ?_
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu
    rw [hz, Finset.mem_singleton] at hu_mem
    exact hu_mem ▸ hz
  have hnu : G.neighborFinset u = {v} := by
    have hu1 : G.degree u = 1 := by
      have : 1 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hvu.symm⟩
      omega
    refine (Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree, hu1])).elim
      fun z hz ↦ ?_
    have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hvu.symm
    rw [hz, Finset.mem_singleton] at hv_mem
    exact hv_mem ▸ hz
  let T : Finset V := {v, u}
  have hT_closed : ∀ x ∈ T, G.neighborFinset x ⊆ T := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [hnv]; intro z hz; simp_all [T]
    · rw [hnu]; intro z hz; simp_all [T]
  have huniv : ∀ w : V, w ∈ T := fun w ↦ by
    obtain ⟨p⟩ := hconn v w
    exact mem_of_walk_of_neighborFinset_subset hT_closed p (by simp [T])
  have hcard : Fintype.card V ≤ T.card := by
    simpa only [Finset.card_univ] using
      Finset.card_le_card (fun w _ ↦ huniv w : Finset.univ ⊆ T)
  have hT_le : T.card ≤ 2 := Finset.card_le_two
  omega

/-! ### 2. Upper Bounds for $8 \le n \le 15$, $n \ge 8$, and Table 2 ($U_{n,1..12}$) -/

private noncomputable def weightEight (d : ℕ) : ℝ :=
  if d = 1 then 23 / 25
  else if d = 2 then 24 / 25
  else if d = 3 then 113 / 125
  else if d = 4 then 37 / 40
  else 1

private lemma weightEight_pos (d : ℕ) : 0 < weightEight d := by
  unfold weightEight
  split_ifs <;> norm_num

private lemma agSpectralRadius_lt_of_card_eight {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 8)
    (hdeg1 : ∀ v : V, 1 ≤ G.degree v)
    (hmax : ∀ v : V, G.degree v ≤ 5)
    (hS : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u ≤ 9) :
    agSpectralRadius G < ((8 : ℝ) - 1.45) / 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine agSpectralRadius_lt_of_weighted_sqrtDegree hdeg1
    (fun v ↦ weightEight (G.degree v)) (fun v ↦ weightEight_pos (G.degree v)) fun v ↦ ?_
  have hd1 : 1 ≤ G.degree v := hdeg1 v
  have hd5 : G.degree v ≤ 5 := hmax v
  have hSv9 : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ 9 := by
    exact_mod_cast hS v
  generalize hdeg_v : G.degree v = d at hd1 hd5
  interval_cases d
  · have hSv5 : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ 5 := by
      exact_mod_cast sum_neighborFinset_degree_le_of_degree_eq_one hmax hdeg_v
    have hlin := sum_neighborFinset_weighted_le_of_linear G
      (fun u ↦ weightEight (G.degree u)) v (A := 4 / 5) (B := 26 / 25) fun u _ ↦ by
        rw [hdeg_v]
        have hu1 : 1 ≤ G.degree u := hdeg1 u
        have hu5 : G.degree u ≤ 5 := hmax u
        interval_cases (G.degree u) <;> norm_num [weightEight]
    rw [hdeg_v] at hlin
    norm_num [weightEight] at hlin ⊢
    linarith
  · have hcard2 : (G.neighborFinset v).card = 2 := by
      rw [G.card_neighborFinset_eq_degree, hdeg_v]
    obtain ⟨u₁, u₂, hu12, hpair⟩ := Finset.card_eq_two.mp hcard2
    rw [hpair, Finset.sum_pair hu12]
    have hsum_pair : G.degree u₁ + G.degree u₂ ≤ 9 := by
      have h9 := hS v
      rwa [hpair, Finset.sum_pair hu12] at h9
    have hd1_1 : 1 ≤ G.degree u₁ := hdeg1 u₁
    have hd1_5 : G.degree u₁ ≤ 5 := hmax u₁
    have hd2_1 : 1 ≤ G.degree u₂ := hdeg1 u₂
    have hd2_5 : G.degree u₂ ≤ 5 := hmax u₂
    interval_cases (G.degree u₁) <;> interval_cases (G.degree u₂) <;>
      first | omega | norm_num [weightEight]
  · have hlin := sum_neighborFinset_weighted_le_of_linear G
      (fun u ↦ weightEight (G.degree u)) v (A := 8 / 3) (B := 16 / 15) fun u _ ↦ by
        rw [hdeg_v]
        have hu1 : 1 ≤ G.degree u := hdeg1 u
        have hu5 : G.degree u ≤ 5 := hmax u
        interval_cases (G.degree u) <;> norm_num [weightEight]
    rw [hdeg_v] at hlin
    norm_num [weightEight] at hlin ⊢
    linarith
  · have hlin := sum_neighborFinset_weighted_le_of_linear G
      (fun u ↦ weightEight (G.degree u)) v (A := 18 / 5) (B := 27 / 25) fun u _ ↦ by
        rw [hdeg_v]
        have hu1 : 1 ≤ G.degree u := hdeg1 u
        have hu5 : G.degree u ≤ 5 := hmax u
        interval_cases (G.degree u) <;> norm_num [weightEight]
    rw [hdeg_v] at hlin
    norm_num [weightEight] at hlin ⊢
    linarith
  · have hlin := sum_neighborFinset_weighted_le_of_linear G
      (fun u ↦ weightEight (G.degree u)) v (A := 108 / 25) (B := 6 / 5) fun u _ ↦ by
        rw [hdeg_v]
        have hu1 : 1 ≤ G.degree u := hdeg1 u
        have hu5 : G.degree u ≤ 5 := hmax u
        interval_cases (G.degree u) <;> norm_num [weightEight]
    rw [hdeg_v] at hlin
    norm_num [weightEight] at hlin ⊢
    linarith

private lemma agSpectralRadius_lt_of_two_level {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn9 : 9 ≤ Fintype.card V) (hn15 : Fintype.card V ≤ 15)
    (hdeg1 : ∀ v : V, 1 ≤ G.degree v)
    (hmax : ∀ v : V, G.degree v ≤ Fintype.card V - 3)
    (hS : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u ≤ Fintype.card V + 1) :
    agSpectralRadius G <
      (if Fintype.card V ≤ 10 then ((Fintype.card V : ℝ) - 1.45) / 2
       else ((Fintype.card V : ℝ) - 1.65) / 2) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n := Fintype.card V
  have hn9' : 9 ≤ n := hn9
  have hn15' : n ≤ 15 := hn15
  let α : ℝ :=
    if n = 9 then 47 / 50
    else if n = 10 then 19 / 20
    else if n = 11 then 193 / 200
    else 39 / 40
  let τ : ℝ :=
    if n ≤ 10 then ((n : ℝ) - 1.45) / 2
    else ((n : ℝ) - 1.65) / 2
  have hα_pos : 0 < α := by unfold α; split_ifs <;> norm_num
  have hα_le : α ≤ 1 := by unfold α; split_ifs <;> norm_num
  let c : V → ℝ := fun v ↦ if G.degree v = 1 then α else 1
  have hc_pos : ∀ v : V, 0 < c v := fun v ↦ by
    dsimp only [c]; split_ifs <;> linarith
  have hc_le : ∀ v : V, c v ≤ 1 := fun v ↦ by
    dsimp only [c]; split_ifs <;> linarith
  refine agSpectralRadius_lt_of_weighted_sqrtDegree hdeg1 c hc_pos fun v ↦ ?_
  let d := G.degree v
  have hd1 : 1 ≤ d := hdeg1 v
  have hd_max : d ≤ n - 3 := hmax v
  have hSv : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ (n : ℝ) + 1 := by
    exact_mod_cast hS v
  by_cases hd_eq1 : d = 1
  · have hdeg_v : G.degree v = 1 := hd_eq1
    have hSv1 : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ ((n - 3 : ℕ) : ℝ) := by
      exact_mod_cast sum_neighborFinset_degree_le_of_degree_eq_one hmax hdeg_v
    have hle1 := sum_neighborFinset_weighted_le_of_le_const G c v (M := 1) fun u _ ↦ hc_le u
    have hcv : c v = α := by simp [c, hdeg_v]
    have hle1' :
        ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u ≤
          1 + ((n - 3 : ℕ) : ℝ) := by
      have hdv1 : (G.degree v : ℝ) = 1 := by exact_mod_cast hdeg_v
      nlinarith [hle1, hSv1, hdv1]
    have hgoal :
        2 * (1 : ℝ) * τ * α = 2 * (G.degree v : ℝ) * τ * c v := by
      rw [hdeg_v, Nat.cast_one, hcv]
    rw [← hgoal]
    dsimp only [τ, α]
    interval_cases n <;> norm_num at hle1' ⊢ <;> linarith
  · have hd2 : 2 ≤ d := by omega
    have hcv : c v = 1 := by
      dsimp only [c]
      split_ifs with h
      · exact False.elim (hd_eq1 h)
      · rfl
    have hle1 := sum_neighborFinset_weighted_le_of_le_const G c v (M := 1) fun u _ ↦ hc_le u
    have hle1' :
        ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u ≤
          (d : ℝ) ^ 2 + ((n : ℝ) + 1) := by
      have hd_eq : (G.degree v : ℝ) = (d : ℝ) := rfl
      rw [hd_eq] at hle1
      linarith [hle1, hSv]
    have hle2 := sum_neighborFinset_weighted_le_of_linear G c v
      (A := (d : ℝ) - 2 * (1 - α) * ((d : ℝ) + 1))
      (B := 1 + (1 - α) * ((d : ℝ) + 1)) fun u _ ↦ by
        dsimp only [c]
        by_cases hdu1 : G.degree u = 1
        · simp only [hdu1, ↓reduceIte, Nat.cast_one]
          linarith
        · have hdu2 : (2 : ℝ) ≤ (G.degree u : ℝ) := by
            exact_mod_cast (show 2 ≤ G.degree u by have := hdeg1 u; omega)
          simp only [hdu1, ↓reduceIte]
          have h1α : 0 ≤ (1 - α) * ((d : ℝ) + 1) :=
            mul_nonneg (by linarith) (by positivity)
          nlinarith
    have hB_nonneg : 0 ≤ 1 + (1 - α) * ((d : ℝ) + 1) := by
      have : 0 ≤ 1 - α := by linarith
      positivity
    have hle2' :
        ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u ≤
          (d : ℝ) * ((d : ℝ) - 2 * (1 - α) * ((d : ℝ) + 1)) +
            (1 + (1 - α) * ((d : ℝ) + 1)) * ((n : ℝ) + 1) := by
      calc
        ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u
            ≤ (d : ℝ) * ((d : ℝ) - 2 * (1 - α) * ((d : ℝ) + 1)) +
                (1 + (1 - α) * ((d : ℝ) + 1)) *
                  (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) := hle2
        _ ≤ (d : ℝ) * ((d : ℝ) - 2 * (1 - α) * ((d : ℝ) + 1)) +
              (1 + (1 - α) * ((d : ℝ) + 1)) * ((n : ℝ) + 1) := by
          nlinarith
    have hgoal :
        2 * (d : ℝ) * τ * 1 = 2 * (G.degree v : ℝ) * τ * c v := by
      rw [hcv]
    rw [← hgoal]
    dsimp only [τ, α] at hle2' ⊢
    interval_cases n <;> interval_cases d <;> norm_num at hle1' hle2' ⊢ <;> linarith

/-- For any unicyclic graph $G$ of order $8 \le n \le 15$ with maximum degree $\Delta \le n - 3$,
$$\rho_{ag}(G) < \frac{n - 1.45}{2}$$
(Section 3, Table 2 and proof of Theorem 3.1, pp. 9–11). -/
theorem agSpectralRadius_lt_half_sub_one_point_four_five_of_maxDegree_le_sub_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hn8 : 8 ≤ Fintype.card V) (hn15 : Fintype.card V ≤ 15)
    (hΔ : G.maxDegree ≤ Fintype.card V - 3) :
    agSpectralRadius G < ((Fintype.card V : ℝ) - 1.45) / 2 := by
  have hdeg1 : ∀ v : V, 1 ≤ G.degree v := IsUnicyclic.one_le_degree hG (by omega)
  have hmax : ∀ v : V, G.degree v ≤ Fintype.card V - 3 :=
    fun v ↦ (G.degree_le_maxDegree v).trans hΔ
  have hS : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u ≤ Fintype.card V + 1 := fun v ↦ by
    have h := sum_neighborFinset_degree_le G hdeg1 v
    rw [IsUnicyclic.card_edgeFinset_eq_card hG] at h
    omega
  by_cases h8 : Fintype.card V = 8
  · rw [h8]
    exact agSpectralRadius_lt_of_card_eight h8 hdeg1
      (fun v ↦ by have := hmax v; omega) (fun v ↦ by have := hS v; omega)
  · have hlt := agSpectralRadius_lt_of_two_level (by omega) hn15 hdeg1 hmax hS
    split_ifs at hlt
    · exact hlt
    · linarith

/-- For any unicyclic graph $G$ of order $n \ge 8$ with maximum degree $\Delta \le n - 3$,
$$\rho_{ag}(G) < \rho_{ag}(G_3)$$
(Section 3, Lemmas 3.2 and 3.3 and Table 2, pp. 3–11). -/
theorem agSpectralRadius_lt_unicyclicG3_of_maxDegree_le_sub_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hn : 8 ≤ Fintype.card V)
    (hΔ : G.maxDegree ≤ Fintype.card V - 3) :
    agSpectralRadius G < agSpectralRadius (unicyclicG3 (Fintype.card V)) := by
  by_cases hn15 : Fintype.card V ≤ 15
  · have hdeg1 : ∀ v : V, 1 ≤ G.degree v := IsUnicyclic.one_le_degree hG (by omega)
    have hmax : ∀ v : V, G.degree v ≤ Fintype.card V - 3 :=
      fun v ↦ (G.degree_le_maxDegree v).trans hΔ
    have hS : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u ≤ Fintype.card V + 1 := fun v ↦ by
      have h := sum_neighborFinset_degree_le G hdeg1 v
      rw [IsUnicyclic.card_edgeFinset_eq_card hG] at h
      omega
    by_cases h8 : Fintype.card V = 8
    · have hlt := agSpectralRadius_lt_of_card_eight h8 hdeg1
        (fun v ↦ by have := hmax v; omega) (fun v ↦ by have := hS v; omega)
      have hG3 := (lemma_3_3_i_eight_to_ten hn (by omega)).1
      rw [h8] at hG3 ⊢
      exact hlt.trans hG3
    · have hlt := agSpectralRadius_lt_of_two_level (by omega) hn15 hdeg1 hmax hS
      split_ifs at hlt with h10
      · exact hlt.trans (lemma_3_3_i_eight_to_ten hn h10).1
      · exact hlt.trans (lemma_3_3_i_repaired hn hn15).1
  · by_cases hn21 : Fintype.card V ≤ 21
    · exact (lemma_3_2_ii_agSpectralRadius_lt hG (by omega) hn21 hΔ).trans
        (lemma_3_3_ii (by omega) hn21).1
    · exact (lemma_3_2_iii_agSpectralRadius_lt hG (by omega) hΔ).trans
        (lemma_3_3_iii (by omega)).1

private lemma unicyclicU_degree_bounds_low {n : ℕ} (hn8 : 8 ≤ n) (hn11 : n ≤ 11) (idx : Fin 12) :
    (∀ v : Fin n, 1 ≤ (unicyclicU n idx).degree v) ∧
      (∀ v : Fin n, (unicyclicU n idx).degree v ≤ n - 3) ∧
      ∑ v : Fin n, (unicyclicU n idx).degree v = 2 * n := by
  interval_cases n <;> fin_cases idx <;> decide

private lemma unicyclicU_degree_bounds_high {n : ℕ} (hn12 : 12 ≤ n) (hn15 : n ≤ 15)
    (idx : Fin 12) :
    (∀ v : Fin n, 1 ≤ (unicyclicU n idx).degree v) ∧
      (∀ v : Fin n, (unicyclicU n idx).degree v ≤ n - 3) ∧
      ∑ v : Fin n, (unicyclicU n idx).degree v = 2 * n := by
  interval_cases n <;> fin_cases idx <;> decide

/-- For $8 \le n \le 15$ and any `idx : Fin 12`, the candidate graph $U_{n,\text{idx}+1}$ of Fig. 2
satisfies
$$\rho_{ag}(U_{n,\text{idx}+1}) < \frac{n - 1.45}{2}$$
(Section 3, Table 2, p. 11). -/
theorem agSpectralRadius_unicyclicU_lt {n : ℕ} (hn8 : 8 ≤ n) (hn15 : n ≤ 15) (idx : Fin 12) :
    agSpectralRadius (unicyclicU n idx) < ((n : ℝ) - 1.45) / 2 := by
  have ⟨hdeg1, hmax, hsum⟩ :
      (∀ v : Fin n, 1 ≤ (unicyclicU n idx).degree v) ∧
        (∀ v : Fin n, (unicyclicU n idx).degree v ≤ n - 3) ∧
        ∑ v : Fin n, (unicyclicU n idx).degree v = 2 * n := by
    by_cases h11 : n ≤ 11
    · exact unicyclicU_degree_bounds_low hn8 h11 idx
    · exact unicyclicU_degree_bounds_high (by omega) hn15 idx
  have hS : ∀ v : Fin n,
      ∑ u ∈ (unicyclicU n idx).neighborFinset v, (unicyclicU n idx).degree u ≤ n + 1 := fun v ↦ by
    have h := sum_neighborFinset_degree_le (unicyclicU n idx) hdeg1 v
    have hedges := (unicyclicU n idx).sum_degrees_eq_twice_card_edges
    rw [hsum] at hedges
    rw [Fintype.card_fin] at h
    omega
  by_cases h8 : n = 8
  · subst h8
    exact agSpectralRadius_lt_of_card_eight (Fintype.card_fin 8) hdeg1 hmax hS
  · have hlt := agSpectralRadius_lt_of_two_level (G := unicyclicU n idx)
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      hdeg1 (by simpa [Fintype.card_fin] using hmax)
      (by simpa [Fintype.card_fin] using hS)
    simp only [Fintype.card_fin] at hlt
    split_ifs at hlt
    · exact hlt
    · linarith

/-! ### 3. Upper Bounds for $5 \le n \le 7$ (Theorem 3.1(i)) -/

private lemma sum_neighborFinset_degree_le_of_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}
    (hw : w ∈ G.neighborFinset u) {B : ℕ}
    (hB : ∀ y ∈ G.neighborFinset u, y ≠ w → G.degree y ≤ B) :
    ∑ y ∈ G.neighborFinset u, G.degree y ≤ G.degree w + (G.degree u - 1) * B := by
  classical
  rw [← Finset.add_sum_erase _ _ hw]
  have hle : ∑ y ∈ (G.neighborFinset u).erase w, G.degree y ≤
      ((G.neighborFinset u).erase w).card • B :=
    Finset.sum_le_card_nsmul _ _ _ fun y hy ↦
      hB y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
  rw [Finset.card_erase_of_mem hw, G.card_neighborFinset_eq_degree, smul_eq_mul] at hle
  omega

private lemma le_add_of_sum_le_card_mul_add {α : Type*} {s : Finset α} {f : α → ℕ} {k r : ℕ}
    (hle : ∀ x ∈ s, k ≤ f x) (hsum : ∑ x ∈ s, f x ≤ s.card * k + r) {x : α} (hx : x ∈ s) :
    f x ≤ k + r := by
  classical
  have h1 : (s.erase x).card * k ≤ ∑ y ∈ s.erase x, f y := by
    simpa only [smul_eq_mul] using Finset.card_nsmul_le_sum (s.erase x) f k
      (fun y hy ↦ hle y (Finset.mem_of_mem_erase hy))
  have h2 := Finset.add_sum_erase s f hx
  have h3 := Finset.card_erase_add_one hx
  nlinarith

private lemma agSpectralRadius_lt_of_card_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5)
    (hdeg1 : ∀ v : V, 1 ≤ G.degree v)
    (hmax : ∀ v : V, G.degree v ≤ 2) :
    agSpectralRadius G < 22 / 10 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine agSpectralRadius_lt_of_weighted_sqrtDegree hdeg1
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) fun v ↦ ?_
  have hlin := sum_neighborFinset_weighted_le_of_linear G (fun _ ↦ 1) v
    (A := (G.degree v : ℝ) + 2) (B := 0) fun u _ ↦ by
      have hu : (G.degree u : ℝ) ≤ 2 := by exact_mod_cast hmax u
      linarith
  have hd1 : 1 ≤ G.degree v := hdeg1 v
  have hd2 : G.degree v ≤ 2 := hmax v
  generalize hdeg_v : G.degree v = d at hd1 hd2
  rw [hdeg_v] at hlin
  interval_cases d <;> norm_num at hlin ⊢ <;> linarith

private noncomputable def weightSix (d s : ℕ) : ℝ :=
  if d ≤ 2 ∧ s ≤ 4 then 791 / 1000
  else if s = 5 then 925 / 1000
  else if s = 6 then 990 / 1000
  else 1

private lemma weightSix_pos (d s : ℕ) : 0 < weightSix d s := by
  unfold weightSix
  split_ifs <;> norm_num

private lemma weightSix_le_one (d s : ℕ) : weightSix d s ≤ 1 := by
  unfold weightSix
  split_ifs <;> norm_num

private lemma agSpectralRadius_lt_of_card_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hcard : Fintype.card V = 6)
    (hdeg1 : ∀ v : V, 1 ≤ G.degree v)
    (hmax : ∀ v : V, G.degree v ≤ 3)
    (hsum_deg : ∑ v : V, G.degree v = 12)
    (hS : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u ≤ 7) :
    agSpectralRadius G < 2529 / 1000 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let S : V → ℕ := fun v ↦ ∑ u ∈ G.neighborFinset v, G.degree u
  let c : V → ℝ := fun v ↦ weightSix (G.degree v) (S v)
  have hc_pos : ∀ v : V, 0 < c v := fun v ↦ weightSix_pos (G.degree v) (S v)
  have hc_le : ∀ v : V, c v ≤ 1 := fun v ↦ weightSix_le_one (G.degree v) (S v)
  refine agSpectralRadius_lt_of_weighted_sqrtDegree hdeg1 c hc_pos fun v ↦ ?_
  have hd1 : 1 ≤ G.degree v := hdeg1 v
  have hd3 : G.degree v ≤ 3 := hmax v
  have hSv7 : S v ≤ 7 := hS v
  have hSv_le_3d : S v ≤ 3 * G.degree v := by
    have hle := Finset.sum_le_card_nsmul (G.neighborFinset v) (fun u ↦ G.degree u) 3
      (fun u _ ↦ hmax u)
    rw [G.card_neighborFinset_eq_degree, smul_eq_mul] at hle
    exact le_trans hle (by omega)
  by_cases hSv6 : S v ≤ 6
  · have hle1 := sum_neighborFinset_weighted_le_of_le_const G c v (M := 1) fun u _ ↦ hc_le u
    have hSv_cast : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) = (S v : ℝ) := by
      simp [S]
    rw [hSv_cast] at hle1
    change ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u <
      2 * (G.degree v : ℝ) * (2529 / 1000) * weightSix (G.degree v) (S v)
    generalize hdeg_v : G.degree v = d at hd1 hd3 hSv_le_3d hle1 ⊢
    generalize hS_v : S v = s at hSv6 hSv_le_3d hle1 ⊢
    interval_cases d <;> interval_cases s <;>
      first | omega | (norm_num [weightSix] at hle1 ⊢; linarith)
  · have hSv_eq : S v = 7 := by omega
    have hdeg_v : G.degree v = 3 := by omega
    have hcv : c v = 1 := by simp [c, weightSix, hdeg_v, hSv_eq]
    by_cases hex : ∃ u₀ ∈ G.neighborFinset v, G.degree u₀ ≤ 2 ∧ S u₀ ≤ 4
    · obtain ⟨u₀, hu₀_mem, hu₀_deg, hu₀_S⟩ := hex
      have hcu₀ : c u₀ = 791 / 1000 := by simp [c, weightSix, hu₀_deg, hu₀_S]
      have hsplit := Finset.add_sum_erase (G.neighborFinset v)
        (fun u ↦ ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u) hu₀_mem
      have hsplit_unweighted := Finset.add_sum_erase (G.neighborFinset v)
        (fun u ↦ (G.degree v : ℝ) + (G.degree u : ℝ)) hu₀_mem
      have herase_le :
          ∑ u ∈ (G.neighborFinset v).erase u₀, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u ≤
            ∑ u ∈ (G.neighborFinset v).erase u₀, ((G.degree v : ℝ) + (G.degree u : ℝ)) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hcu := hc_le u
        have hpos : 0 ≤ (G.degree v : ℝ) + (G.degree u : ℝ) := by positivity
        nlinarith
      have hsum_unweighted :
          ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) = 16 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
          nsmul_eq_mul]
        have hSv_real : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) = 7 := by
          exact_mod_cast hSv_eq
        rw [hdeg_v, hSv_real]
        norm_num
      have hu₀_ge1 : (1 : ℝ) ≤ (G.degree u₀ : ℝ) := by exact_mod_cast hdeg1 u₀
      rw [← hsplit, hcu₀, hdeg_v, hcv]
      rw [hdeg_v] at herase_le
      rw [hsum_unweighted, hdeg_v] at hsplit_unweighted
      norm_num at herase_le hsplit_unweighted ⊢
      linarith
    · push Not at hex
      have hdeg_ge2 : ∀ u ∈ G.neighborFinset v, 2 ≤ G.degree u := fun u hu ↦ by
        by_contra hlt
        have hu1 : G.degree u = 1 := by have := hdeg1 u; omega
        have hSu3 : S u ≤ 3 := sum_neighborFinset_degree_le_of_degree_eq_one hmax hu1
        have := hex u hu (by omega)
        omega
      let T : Finset V := insert v (G.neighborFinset v)
      have hv_notMem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
      have hT_card : T.card = 4 := by
        rw [Finset.card_insert_of_notMem hv_notMem, G.card_neighborFinset_eq_degree, hdeg_v]
      have hT_sum : ∑ x ∈ T, G.degree x = 10 := by
        rw [Finset.sum_insert hv_notMem, hdeg_v]
        exact congrArg (3 + ·) hSv_eq
      have hTc_card : Tᶜ.card = 2 := by
        rw [Finset.card_compl, hT_card, hcard]
      have hTc_sum : ∑ w ∈ Tᶜ, G.degree w = 2 := by
        have htot := Finset.sum_add_sum_compl T (fun x ↦ G.degree x)
        rw [hT_sum, hsum_deg] at htot
        omega
      have hTc_deg1 : ∀ w ∈ Tᶜ, G.degree w = 1 := fun w hw ↦ by
        have hle := le_add_of_sum_le_card_mul_add (k := 1) (r := 0)
          (fun x _ ↦ hdeg1 x) (by rw [hTc_sum, hTc_card]) hw
        have hge := hdeg1 w
        omega
      have hdeg2_sub_T :
          ∀ u ∈ G.neighborFinset v, G.degree u = 2 → G.neighborFinset u ⊆ T := by
        intro u hu hdu2 w hw
        by_contra hw_not_T
        have hw_Tc : w ∈ Tᶜ := Finset.mem_compl.mpr hw_not_T
        have hdw1 : G.degree w = 1 := hTc_deg1 w hw_Tc
        have hSu4 : S u ≤ 4 := by
          have hle : S u ≤ G.degree w + (G.degree u - 1) * 3 :=
            sum_neighborFinset_degree_le_of_mem hw (B := 3) (fun y _ _ ↦ hmax y)
          omega
        have := hex u hu (by omega)
        omega
      have hTc_adj_deg3 :
          ∀ w ∈ Tᶜ, ∃ z ∈ G.neighborFinset v, G.degree z = 3 ∧ G.Adj w z := by
        intro w hw
        have hdw1 : G.degree w = 1 := hTc_deg1 w hw
        have hcard1 : (G.neighborFinset w).card = 1 := by
          rw [G.card_neighborFinset_eq_degree, hdw1]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (by rw [hz]; simp)
        have hdz2 : 2 ≤ G.degree z :=
          two_le_degree_of_adj_of_degree_eq_one hconn (by omega) hdw1 hwz
        have hz_T : z ∈ T := by
          by_contra hz_not_T
          have := hTc_deg1 z (Finset.mem_compl.mpr hz_not_T)
          omega
        have hz_ne_v : z ≠ v := by
          intro hzv
          have hw_N : w ∈ G.neighborFinset v :=
            (G.mem_neighborFinset v w).mpr (hzv ▸ hwz.symm)
          exact Finset.mem_compl.mp hw (Finset.mem_insert_of_mem hw_N)
        have hz_N : z ∈ G.neighborFinset v := by
          rcases Finset.mem_insert.mp hz_T with hzv | hmem
          · exact False.elim (hz_ne_v hzv)
          · exact hmem
        have hdz3 : G.degree z = 3 := by
          have hdz_max := hmax z
          by_cases hdz_eq2 : G.degree z = 2
          · have hw_T := hdeg2_sub_T z hz_N hdz_eq2 ((G.mem_neighborFinset z w).mpr hwz.symm)
            exact False.elim (Finset.mem_compl.mp hw hw_T)
          · omega
        exact ⟨z, hz_N, hdz3, hwz⟩
      have hdeg3_unique :
          ∀ z ∈ G.neighborFinset v, G.degree z = 3 →
            ∀ y ∈ (G.neighborFinset v).erase z, G.degree y = 2 := by
        intro z hz hdz3 y hy
        have hsum_erase : ∑ x ∈ (G.neighborFinset v).erase z, G.degree x = 4 := by
          have hadd := Finset.add_sum_erase (G.neighborFinset v) (fun x ↦ G.degree x) hz
          change G.degree z + ∑ x ∈ (G.neighborFinset v).erase z, G.degree x = S v at hadd
          omega
        have hcard_erase : ((G.neighborFinset v).erase z).card = 2 := by
          rw [Finset.card_erase_of_mem hz, G.card_neighborFinset_eq_degree, hdeg_v]
        have hle := le_add_of_sum_le_card_mul_add (k := 2) (r := 0)
          (fun x hx ↦ hdeg_ge2 x (Finset.mem_of_mem_erase hx))
          (by rw [hsum_erase, hcard_erase]) hy
        have hge := hdeg_ge2 y (Finset.mem_of_mem_erase hy)
        omega
      have hdeg3_neighborFinset :
          ∀ z ∈ G.neighborFinset v, G.degree z = 3 → G.neighborFinset z = insert v Tᶜ := by
        intro z hz hdz3
        have hsub : insert v Tᶜ ⊆ G.neighborFinset z := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxv | hx_Tc
          · rw [hxv]
            exact (G.mem_neighborFinset z v).mpr ((G.mem_neighborFinset v z).mp hz).symm
          · obtain ⟨z', hz'_N, hz'3, hxz'⟩ := hTc_adj_deg3 x hx_Tc
            have hzz' : z' = z := by
              by_contra hne'
              have := hdeg3_unique z hz hdz3 z' (Finset.mem_erase.mpr ⟨hne', hz'_N⟩)
              omega
            exact (G.mem_neighborFinset z x).mpr (hzz' ▸ hxz'.symm)
        have hv_not_Tc : v ∉ Tᶜ := by simp [T]
        have hcard_ins : (insert v Tᶜ).card = 3 := by
          rw [Finset.card_insert_of_notMem hv_not_Tc, hTc_card]
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [G.card_neighborFinset_eq_degree, hdz3, hcard_ins])).symm
      have hc_neighbors : ∀ u ∈ G.neighborFinset v, c u ≤ 925 / 1000 := by
        intro u hu
        have hu2 := hdeg_ge2 u hu
        have hu3 := hmax u
        by_cases hdu3 : G.degree u = 3
        · have hNu := hdeg3_neighborFinset u hu hdu3
          have hv_not_Tc : v ∉ Tᶜ := by simp [T]
          have hSu5 : S u = 5 := by
            dsimp only [S]
            rw [hNu, Finset.sum_insert hv_not_Tc, hdeg_v, hTc_sum]
          simp [c, weightSix, hSu5]
        · have hdu2 : G.degree u = 2 := by omega
          have hv_mem_Nu : v ∈ G.neighborFinset u :=
            (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
          have hSu_le5 : S u ≤ 5 := by
            have hle : S u ≤ G.degree v + (G.degree u - 1) * 2 :=
              sum_neighborFinset_degree_le_of_mem hv_mem_Nu (B := 2) fun y hy hy_ne ↦ by
                have hy_T : y ∈ T := hdeg2_sub_T u hu hdu2 hy
                have hy_N : y ∈ G.neighborFinset v := by
                  rcases Finset.mem_insert.mp hy_T with hyv | hmem
                  · exact False.elim (hy_ne hyv)
                  · exact hmem
                by_contra hy_gt2
                have hy3 : G.degree y = 3 := by have := hmax y; omega
                have hNy := hdeg3_neighborFinset y hy_N hy3
                have hu_mem_Ny : u ∈ G.neighborFinset y :=
                  (G.mem_neighborFinset y u).mpr ((G.mem_neighborFinset u y).mp hy).symm
                rw [hNy] at hu_mem_Ny
                rcases Finset.mem_insert.mp hu_mem_Ny with huv | hu_Tc
                · exact hv_notMem (huv ▸ hu)
                · exact Finset.mem_compl.mp hu_Tc (Finset.mem_insert_of_mem hu)
            omega
          have hSu_ge5 : 5 ≤ S u := by
            have := hex u hu (by omega)
            omega
          have hSu5 : S u = 5 := by omega
          simp [c, weightSix, hSu5]
      have hle := sum_neighborFinset_weighted_le_of_le_const G c v (M := 925 / 1000) hc_neighbors
      have hSv_real : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) = 7 := by
        exact_mod_cast hSv_eq
      rw [hdeg_v] at hle ⊢
      rw [hcv]
      rw [hSv_real] at hle
      norm_num at hle ⊢
      linarith

private noncomputable def weightSeven (d : ℕ) : ℝ :=
  if d = 1 then 86 / 100
  else if d = 2 then 41 / 40
  else 1

private lemma weightSeven_pos (d : ℕ) : 0 < weightSeven d := by
  unfold weightSeven
  split_ifs <;> norm_num

private lemma agSpectralRadius_lt_of_card_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 7)
    (hdeg1 : ∀ v : V, 1 ≤ G.degree v)
    (hmax : ∀ v : V, G.degree v ≤ 4)
    (hsum_deg : ∑ v : V, G.degree v = 14)
    (hS : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u ≤ 8) :
    agSpectralRadius G < 293 / 100 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let F4 : Finset V := Finset.univ.filter fun u : V ↦ G.degree u = 4
  by_cases hF4 : F4.card ≤ 1
  · let c : V → ℝ := fun u ↦ if G.degree u ≤ 3 then 97 / 100 else 1
    have hc_pos : ∀ u : V, 0 < c u := fun u ↦ by dsimp only [c]; split_ifs <;> norm_num
    have hc_le : ∀ u : V, c u ≤ 1 := fun u ↦ by dsimp only [c]; split_ifs <;> norm_num
    refine agSpectralRadius_lt_of_weighted_sqrtDegree hdeg1 c hc_pos fun v ↦ ?_
    have hd1 : 1 ≤ G.degree v := hdeg1 v
    have hd4 : G.degree v ≤ 4 := hmax v
    have hSv8 : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ 8 := by exact_mod_cast hS v
    generalize hdeg_v : G.degree v = d at hd1 hd4
    interval_cases d
    · have hSv4 : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ 4 := by
        exact_mod_cast sum_neighborFinset_degree_le_of_degree_eq_one hmax hdeg_v
      have hle := sum_neighborFinset_weighted_le_of_le_const G c v (M := 1) fun u _ ↦ hc_le u
      have hcv : c v = 97 / 100 := by simp [c, hdeg_v]
      rw [hdeg_v] at hle
      rw [hcv]
      norm_num at hle ⊢
      linarith
    · have hSv7 : ∑ u ∈ G.neighborFinset v, G.degree u ≤ 7 := by
        by_contra hgt
        have hsub : G.neighborFinset v ⊆ F4 := fun u hu ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ u, ?_⟩
          by_contra hne4
          have hu3 : G.degree u ≤ 3 := by have := hmax u; omega
          have hle := sum_neighborFinset_degree_le_of_mem hu (B := 4) (fun y _ _ ↦ hmax y)
          omega
        have hcard_le := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree, hdeg_v] at hcard_le
        omega
      have hSv7' : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ 7 := by exact_mod_cast hSv7
      have hle := sum_neighborFinset_weighted_le_of_le_const G c v (M := 1) fun u _ ↦ hc_le u
      have hcv : c v = 97 / 100 := by simp [c, hdeg_v]
      rw [hdeg_v] at hle
      rw [hcv]
      norm_num at hle ⊢
      linarith
    · have hle := sum_neighborFinset_weighted_le_of_le_const G c v (M := 1) fun u _ ↦ hc_le u
      have hcv : c v = 97 / 100 := by simp [c, hdeg_v]
      rw [hdeg_v] at hle
      rw [hcv]
      norm_num at hle ⊢
      linarith
    · have hc_neighbors : ∀ u ∈ G.neighborFinset v, c u ≤ 97 / 100 := fun u hu ↦ by
        have hu_ne4 : G.degree u ≠ 4 := fun hu4 ↦ by
          have hv_F4 : v ∈ F4 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdeg_v⟩
          have hu_F4 : u ∈ F4 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu4⟩
          have huv : u ≠ v := fun h ↦ G.notMem_neighborFinset_self v (h ▸ hu)
          have hsub : ({u, v} : Finset V) ⊆ F4 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard_pair := Finset.card_le_card hsub
          rw [Finset.card_pair huv] at hcard_pair
          omega
        have hu3 : G.degree u ≤ 3 := by have := hmax u; omega
        simp [c, hu3]
      have hle := sum_neighborFinset_weighted_le_of_le_const G c v (M := 97 / 100) hc_neighbors
      have hcv : c v = 1 := by simp [c, hdeg_v]
      rw [hdeg_v] at hle
      rw [hcv]
      norm_num at hle ⊢
      linarith
  · have hF4_ge2 : 2 ≤ F4.card := by omega
    have hsum_F4 : ∑ u ∈ F4, G.degree u = F4.card * 4 := by
      have : ∀ u ∈ F4, G.degree u = 4 := fun u hu ↦ (Finset.mem_filter.mp hu).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hcard_compl : F4.card + F4ᶜ.card = 7 := by
      rw [Finset.card_add_card_compl, hcard]
    have hsum_compl : ∑ u ∈ F4ᶜ, G.degree u = 14 - F4.card * 4 := by
      have htot := Finset.sum_add_sum_compl F4 (fun u ↦ G.degree u)
      rw [hsum_F4, hsum_deg] at htot
      omega
    have hF4c_le2 : ∀ u ∈ F4ᶜ, G.degree u ≤ 2 := fun u hu ↦
      le_add_of_sum_le_card_mul_add (k := 1) (r := 1) (fun x _ ↦ hdeg1 x) (by omega) hu
    have hne3 : ∀ u : V, G.degree u ≠ 3 := fun u hu3 ↦ by
      have hu_F4c : u ∈ F4ᶜ := by
        rw [Finset.mem_compl, Finset.mem_filter]
        omega
      have := hF4c_le2 u hu_F4c
      omega
    let c : V → ℝ := fun u ↦ weightSeven (G.degree u)
    have hc_pos : ∀ u : V, 0 < c u := fun u ↦ weightSeven_pos (G.degree u)
    refine agSpectralRadius_lt_of_weighted_sqrtDegree hdeg1 c hc_pos fun v ↦ ?_
    have hd1 : 1 ≤ G.degree v := hdeg1 v
    have hd4 : G.degree v ≤ 4 := hmax v
    have hdv_ne3 : G.degree v ≠ 3 := hne3 v
    have hSv8 : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ 8 := by exact_mod_cast hS v
    generalize hdeg_v : G.degree v = d at hd1 hd4 hdv_ne3
    interval_cases d
    · have hSv4 : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ 4 := by
        exact_mod_cast sum_neighborFinset_degree_le_of_degree_eq_one hmax hdeg_v
      have hlin := sum_neighborFinset_weighted_le_of_linear G c v
        (A := 9 / 8) (B := 39 / 40) fun u _ ↦ by
          dsimp only [c]
          rw [hdeg_v]
          have hu1 := hdeg1 u
          have hu4 := hmax u
          have hu_ne3 := hne3 u
          interval_cases (G.degree u) <;> first | contradiction | norm_num [weightSeven]
      rw [hdeg_v] at hlin
      norm_num [c, hdeg_v, weightSeven] at hlin ⊢
      linarith
    · have hlin := sum_neighborFinset_weighted_le_of_linear G c v
        (A := 11 / 5) (B := 19 / 20) fun u _ ↦ by
          dsimp only [c]
          rw [hdeg_v]
          have hu1 := hdeg1 u
          have hu4 := hmax u
          have hu_ne3 := hne3 u
          interval_cases (G.degree u) <;> first | contradiction | norm_num [weightSeven]
      rw [hdeg_v] at hlin
      norm_num [c, hdeg_v, weightSeven] at hlin ⊢
      linarith
    · exact False.elim (hdv_ne3 rfl)
    · by_cases hex2 : ∃ u₀ ∈ G.neighborFinset v, G.degree u₀ = 2
      · obtain ⟨u₀, hu₀_mem, hu₀_deg⟩ := hex2
        have hu₀_F4c : u₀ ∈ F4ᶜ := by
          rw [Finset.mem_compl, Finset.mem_filter]
          omega
        have herase_ne2 : ∀ u ∈ (G.neighborFinset v).erase u₀, G.degree u ≠ 2 := by
          intro u hu hu2
          have hu_ne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
          have hu_F4c : u ∈ F4ᶜ := by
            rw [Finset.mem_compl, Finset.mem_filter]
            omega
          have hu_erase : u ∈ F4ᶜ.erase u₀ := Finset.mem_erase.mpr ⟨hu_ne, hu_F4c⟩
          have hsum_er : ∑ x ∈ F4ᶜ.erase u₀, G.degree x ≤ (F4ᶜ.erase u₀).card * 1 + 0 := by
            have hadd := Finset.add_sum_erase F4ᶜ (fun x ↦ G.degree x) hu₀_F4c
            have hcard_er := Finset.card_erase_of_mem hu₀_F4c
            omega
          have hle1 := le_add_of_sum_le_card_mul_add (k := 1) (r := 0)
            (fun x hx ↦ hdeg1 x) hsum_er hu_erase
          omega
        have hsplit := Finset.add_sum_erase (G.neighborFinset v)
          (fun u ↦ ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u) hu₀_mem
        have hsplit_lin := Finset.add_sum_erase (G.neighborFinset v)
          (fun u ↦ (46 / 15 : ℝ) + (37 / 30 : ℝ) * (G.degree u : ℝ)) hu₀_mem
        have herase_le :
            ∑ u ∈ (G.neighborFinset v).erase u₀, ((G.degree v : ℝ) + (G.degree u : ℝ)) * c u ≤
              ∑ u ∈ (G.neighborFinset v).erase u₀,
                ((46 / 15 : ℝ) + (37 / 30 : ℝ) * (G.degree u : ℝ)) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          dsimp only [c]
          rw [hdeg_v]
          have hu1 := hdeg1 u
          have hu4 := hmax u
          have hu_ne3 := hne3 u
          have hu_ne2 := herase_ne2 u hu
          interval_cases (G.degree u) <;> first | contradiction | norm_num [weightSeven]
        have hsum_lin :
            ∑ u ∈ G.neighborFinset v, ((46 / 15 : ℝ) + (37 / 30 : ℝ) * (G.degree u : ℝ)) =
              4 * (46 / 15) + (37 / 30) * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
            hdeg_v, nsmul_eq_mul, ← Finset.mul_sum]
          norm_num
        rw [hsum_lin] at hsplit_lin
        dsimp only [c] at hsplit hsplit_lin herase_le ⊢
        rw [hdeg_v] at hsplit herase_le ⊢
        rw [← hsplit]
        rw [hu₀_deg] at hsplit_lin ⊢
        norm_num [weightSeven] at hsplit_lin herase_le ⊢
        linarith
      · push Not at hex2
        have hlin := sum_neighborFinset_weighted_le_of_linear G c v
          (A := 46 / 15) (B := 37 / 30) fun u hu ↦ by
            dsimp only [c]
            rw [hdeg_v]
            have hu1 := hdeg1 u
            have hu4 := hmax u
            have hu_ne3 := hne3 u
            have hu_ne2 := hex2 u hu
            interval_cases (G.degree u) <;> first | contradiction | norm_num [weightSeven]
        rw [hdeg_v] at hlin
        norm_num [c, hdeg_v, weightSeven] at hlin ⊢
        linarith

/-- For any unicyclic graph $G$ of order $5 \le n \le 7$ with maximum degree $\Delta \le n - 3$,
$$\rho_{ag}(G) < \rho_{ag}(G_1)$$
(Section 3, Theorem 3.1(i), pp. 8–9). -/
theorem agSpectralRadius_lt_unicyclicG1_of_maxDegree_le_sub_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hn5 : 5 ≤ Fintype.card V) (hn7 : Fintype.card V ≤ 7)
    (hΔ : G.maxDegree ≤ Fintype.card V - 3) :
    agSpectralRadius G < agSpectralRadius (unicyclicG1 (Fintype.card V)) := by
  have hdeg1 : ∀ v : V, 1 ≤ G.degree v := IsUnicyclic.one_le_degree hG (by omega)
  have hmax : ∀ v : V, G.degree v ≤ Fintype.card V - 3 :=
    fun v ↦ (G.degree_le_maxDegree v).trans hΔ
  have hsum_deg : ∑ v : V, G.degree v = 2 * Fintype.card V :=
    IsUnicyclic.sum_degrees_eq_two_mul_card hG
  have hS : ∀ v : V, ∑ u ∈ G.neighborFinset v, G.degree u ≤ Fintype.card V + 1 := fun v ↦ by
    have h := sum_neighborFinset_degree_le G hdeg1 v
    rw [IsUnicyclic.card_edgeFinset_eq_card hG] at h
    omega
  have hord := (agSpectralRadius_ordering_five_to_seven hn5 hn7).1
  generalize hn : Fintype.card V = n at hn5 hn7 hmax hsum_deg hS hord
  interval_cases n
  · simp only [↓reduceIte] at hord
    exact (agSpectralRadius_lt_of_card_five hn hdeg1 hmax).trans hord
  · simp only [Nat.reduceEqDiff, ↓reduceIte] at hord
    exact (agSpectralRadius_lt_of_card_six hG.1 hn hdeg1 hmax hsum_deg hS).trans hord
  · simp only [Nat.reduceEqDiff, ↓reduceIte] at hord
    exact (agSpectralRadius_lt_of_card_seven hn hdeg1 hmax hsum_deg hS).trans hord

end Papers.arxiv_2205_04924
