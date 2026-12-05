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

/-!
# Spectral Radius Bounds and Ordering of Candidate Unicyclic Graphs (`arxiv-2205.04924`, §3)

This module formalizes the spectral analysis of the candidate unicyclic graphs $S_n + e$, $G_1$,
$G_2$, and $G_3$ from Section 3 of Ruiling Zheng and Xian'an Jin, *"Arithmetic-Geometric spectral
radii of Unicyclic graphs"* (`arXiv:2205.04924v1`):

1. **Connectivity of $G_1, G_2, G_3$**:
   - `connected_unicyclicG1`, `connected_unicyclicG2`, `connected_unicyclicG3`.
2. **Block test vectors, row-0 defect identities, and threshold criteria**:
   - `lt_agSpectralRadius_starPlusEdgeGraph_of_t1Poly_neg`,
     `agSpectralRadius_starPlusEdgeGraph_lt_of_t1Poly_pos`.
   - `lt_agSpectralRadius_unicyclicG1_of_g1Poly_neg`,
     `agSpectralRadius_unicyclicG1_lt_of_g1Poly_pos`.
   - `lt_agSpectralRadius_unicyclicG2_of_g2Poly_neg`,
     `agSpectralRadius_unicyclicG2_lt_of_g2Poly_pos`.
   - `lt_agSpectralRadius_unicyclicG3_of_g3Poly_neg`,
     `agSpectralRadius_unicyclicG3_lt_of_g3Poly_pos`.
3. **Small-order ordering for $5 \le n \le 7$ (Tables 3–5)**:
   - `agSpectralRadius_ordering_five_to_seven`.
4. **Lemma 3.3, $11 \le n \le 15$ counterexample, and sharp repair**:
   - `errata_lemma_3_3_i_counterexample`, `lemma_3_3_i_eight_to_ten`, `lemma_3_3_i_repaired`,
     `lemma_3_3_ii`, `lemma_3_3_iii`.
5. **Lemma 3.4 bounds on $\rho_{ag}(S_n + e)$**:
   - `t1Poly_eval_half_sub_one`, `t1Poly_eval_half`,
     `lemma_3_4_agSpectralRadius_starPlusEdgeGraph_bounds`,
     `half_sub_one_lt_agSpectralRadius_starPlusEdgeGraph`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2205_04924

open SimpleGraph

/-! ### 1. Connectivity of $G_1, G_2, G_3$ -/

/-- For $n \ge 4$, the unicyclic graph $G_1$ is connected. -/
theorem connected_unicyclicG1 {n : ℕ} (hn : 4 ≤ n) : (unicyclicG1 n).Connected := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have : Nonempty (Fin n) := ⟨v0⟩
  have hreach : ∀ v : Fin n, (unicyclicG1 n).Reachable v0 v := by
    intro v
    by_cases hv0 : v.val = 0
    · rw [show v = v0 from Fin.ext hv0]
    · by_cases hv2 : v.val = 2
      · have h01 : (unicyclicG1 n).Adj v0 v1 := by
          simp [unicyclicG1_adj, v0, v1, Fin.ext_iff]
        have h12 : (unicyclicG1 n).Adj v1 v := by
          simp [unicyclicG1_adj, v1, hv2, Fin.ext_iff]
        exact h01.reachable.trans h12.reachable
      · have h0v : (unicyclicG1 n).Adj v0 v := by
          rw [unicyclicG1_adj]
          refine ⟨fun h ↦ hv0 (congrArg Fin.val h.symm), Or.inl ⟨rfl, ?_⟩⟩
          omega
        exact h0v.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- For $n \ge 4$, the unicyclic graph $G_2$ is connected. -/
theorem connected_unicyclicG2 {n : ℕ} (hn : 4 ≤ n) : (unicyclicG2 n).Connected := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have : Nonempty (Fin n) := ⟨v0⟩
  have hreach : ∀ v : Fin n, (unicyclicG2 n).Reachable v0 v := by
    intro v
    by_cases hv0 : v.val = 0
    · rw [show v = v0 from Fin.ext hv0]
    · by_cases hv3 : v.val = 3
      · have h01 : (unicyclicG2 n).Adj v0 v1 := by
          simp [unicyclicG2_adj, v0, v1, Fin.ext_iff]
        have h13 : (unicyclicG2 n).Adj v1 v := by
          simp [unicyclicG2_adj, v1, hv3, Fin.ext_iff]
        exact h01.reachable.trans h13.reachable
      · have h0v : (unicyclicG2 n).Adj v0 v := by
          rw [unicyclicG2_adj]
          refine ⟨fun h ↦ hv0 (congrArg Fin.val h.symm), Or.inl ⟨rfl, ?_⟩⟩
          omega
        exact h0v.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- For $n \ge 5$, the unicyclic graph $G_3$ is connected. -/
theorem connected_unicyclicG3 {n : ℕ} (hn : 5 ≤ n) : (unicyclicG3 n).Connected := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  have : Nonempty (Fin n) := ⟨v0⟩
  have hreach : ∀ v : Fin n, (unicyclicG3 n).Reachable v0 v := by
    intro v
    by_cases hv0 : v.val = 0
    · rw [show v = v0 from Fin.ext hv0]
    · by_cases hv4 : v.val = 4
      · have h03 : (unicyclicG3 n).Adj v0 v3 := by
          simp [unicyclicG3_adj, v0, v3, Fin.ext_iff]
        have h34 : (unicyclicG3 n).Adj v3 v := by
          simp [unicyclicG3_adj, v3, hv4, Fin.ext_iff]
        exact h03.reachable.trans h34.reachable
      · have h0v : (unicyclicG3 n).Adj v0 v := by
          rw [unicyclicG3_adj]
          exact ⟨fun h ↦ hv0 (congrArg Fin.val h.symm), Or.inl ⟨rfl, hv4⟩⟩
        exact h0v.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-! ### 2. Row-0 Defect Perron Comparison and Algebraic Weight Helpers -/

private lemma agMatrix_mulVec_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V → ℝ) (u : V) :
    (agMatrix G *ᵥ v) u =
      ∑ x ∈ G.neighborFinset u, agWeight (G.degree u) (G.degree x) * v x := by
  simp only [Matrix.mulVec, dotProduct, agMatrix_def, weightedAdjMatrix_apply, ite_mul, zero_mul,
    ← Finset.sum_filter, neighborFinset_eq_filter]

private lemma agSpectralRadius_sub_mul_dotProduct_of_defect {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v w : Fin n → ℝ} {v₀ : Fin n} {ρ : ℝ}
    (hAw : agMatrix G *ᵥ w = agSpectralRadius G • w)
    (hrow : ∀ u ≠ v₀, (agMatrix G *ᵥ v) u = ρ * v u) :
    (agSpectralRadius G - ρ) * (w ⬝ᵥ v) =
      w v₀ * ((agMatrix G *ᵥ v) v₀ - ρ * v v₀) := by
  have hsymm : w ⬝ᵥ (agMatrix G *ᵥ v) = (agMatrix G *ᵥ w) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_agMatrix G).eq,
      dotProduct_comm]
  have heig : (agMatrix G *ᵥ w) ⬝ᵥ v = agSpectralRadius G * (w ⬝ᵥ v) := by
    rw [hAw, smul_dotProduct, smul_eq_mul]
  have hdiff : w ⬝ᵥ (agMatrix G *ᵥ v) - ρ * (w ⬝ᵥ v) =
      ∑ u : Fin n, w u * ((agMatrix G *ᵥ v) u - ρ * v u) := by
    simp only [dotProduct, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hsingle :
      ∑ u : Fin n, w u * ((agMatrix G *ᵥ v) u - ρ * v u) =
        w v₀ * ((agMatrix G *ᵥ v) v₀ - ρ * v v₀) := by
    refine Finset.sum_eq_single v₀ (fun u _ hu ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ v₀)))
    rw [hrow u hu, sub_self, mul_zero]
  linarith

private lemma lt_agSpectralRadius_of_row_defect_pos {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected)
    {v : Fin n → ℝ} (hv : ∀ u, 0 < v u) {v₀ : Fin n} {ρ : ℝ}
    (hrow : ∀ u ≠ v₀, (agMatrix G *ᵥ v) u = ρ * v u)
    (hdef : 0 < (agMatrix G *ᵥ v) v₀ - ρ * v v₀) :
    ρ < agSpectralRadius G := by
  obtain ⟨w, hw, hAw⟩ := Connected.exists_pos_eigenvector_agMatrix hG
  have hId := agSpectralRadius_sub_mul_dotProduct_of_defect hAw hrow
  have hdot : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun u _ ↦ mul_pos (hw u) (hv u)) ⟨v₀, Finset.mem_univ v₀⟩
  have hrhs : 0 < w v₀ * ((agMatrix G *ᵥ v) v₀ - ρ * v v₀) := mul_pos (hw v₀) hdef
  have hsub : 0 < agSpectralRadius G - ρ :=
    pos_of_mul_pos_left (hId.symm ▸ hrhs) hdot.le
  linarith

private lemma agSpectralRadius_lt_of_row_defect_neg {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected)
    {v : Fin n → ℝ} (hv : ∀ u, 0 < v u) {v₀ : Fin n} {ρ : ℝ}
    (hrow : ∀ u ≠ v₀, (agMatrix G *ᵥ v) u = ρ * v u)
    (hdef : (agMatrix G *ᵥ v) v₀ - ρ * v v₀ < 0) :
    agSpectralRadius G < ρ := by
  obtain ⟨w, hw, hAw⟩ := Connected.exists_pos_eigenvector_agMatrix hG
  have hId := agSpectralRadius_sub_mul_dotProduct_of_defect hAw hrow
  have hdot : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun u _ ↦ mul_pos (hw u) (hv u)) ⟨v₀, Finset.mem_univ v₀⟩
  have hrhs : w v₀ * ((agMatrix G *ᵥ v) v₀ - ρ * v v₀) < 0 :=
    mul_neg_of_pos_of_neg (hw v₀) hdef
  have hsub : agSpectralRadius G - ρ < 0 := by
    by_contra hge
    have hnn : 0 ≤ (agSpectralRadius G - ρ) * (w ⬝ᵥ v) :=
      mul_nonneg (not_lt.mp hge) hdot.le
    linarith
  linarith

private lemma sq_agWeight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (agWeight x y) ^ 2 = (x + y) ^ 2 / (4 * (x * y)) := by
  rw [agWeight_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma agWeight_triple_prod_g2 {d : ℝ} (hd : 0 < d) :
    agWeight d 3 * agWeight 3 2 * agWeight d 2 =
      5 * (d + 3) * (d + 2) / (48 * d) := by
  rw [agWeight_def, agWeight_def, agWeight_def]
  have hsqrt :
      Real.sqrt (d * 3) * Real.sqrt (3 * 2) * Real.sqrt (d * 2) = 6 * d := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      show d * 3 * (3 * 2) * (d * 2) = (6 * d) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hd0 : d ≠ 0 := hd.ne'
  have hden : 2 * Real.sqrt (d * 3) * (2 * Real.sqrt (3 * 2)) * (2 * Real.sqrt (d * 2)) =
      48 * d := by
    calc
      2 * Real.sqrt (d * 3) * (2 * Real.sqrt (3 * 2)) * (2 * Real.sqrt (d * 2)) =
          8 * (Real.sqrt (d * 3) * Real.sqrt (3 * 2) * Real.sqrt (d * 2)) := by ring
      _ = 48 * d := by rw [hsqrt]; ring
  rw [div_mul_div_comm, div_mul_div_comm, hden]
  field_simp [hd0]
  ring

private lemma sum_compl_of_const {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ) (c : ℝ)
    (t : Finset (Fin n)) (hst : t ⊆ s)
    (hc : ∀ x ∈ s \ t, f x = c) :
    ∑ x ∈ s, f x = ∑ x ∈ t, f x + ((s.card : ℝ) - (t.card : ℝ)) * c := by
  rw [← Finset.sum_sdiff hst, add_comm (∑ x ∈ s \ t, f x)]
  congr 1
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hst,
    Nat.cast_sub (Finset.card_le_card hst)]

/-! ### 3. Block Test Vectors and Threshold Criteria for $S_n + e, G_1, G_2, G_3$ -/

private noncomputable def starPlusEdgeVec (n : ℕ) (ρ : ℝ) (u : Fin n) : ℝ :=
  if u.val = 0 then 1
  else if u.val = 1 ∨ u.val = 2 then agWeight ((n - 1 : ℕ) : ℝ) 2 / (ρ - 1)
  else agWeight ((n - 1 : ℕ) : ℝ) 1 / ρ

private lemma starPlusEdgeVec_pos {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ : 1 < ρ) (u : Fin n) :
    0 < starPlusEdgeVec n ρ u := by
  have hd : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hw2 : 0 < agWeight ((n - 1 : ℕ) : ℝ) 2 := agWeight_pos hd (by norm_num)
  have hw1 : 0 < agWeight ((n - 1 : ℕ) : ℝ) 1 := agWeight_pos hd (by norm_num)
  unfold starPlusEdgeVec
  split_ifs <;> positivity

private lemma agMatrix_starPlusEdgeGraph_mulVec_ne_zero {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ : 1 < ρ) {u : Fin n} (hu : u ≠ ⟨0, by omega⟩) :
    (agMatrix (starPlusEdgeGraph n) *ᵥ starPlusEdgeVec n ρ) u =
      ρ * starPlusEdgeVec n ρ u := by
  have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
  rw [agMatrix_mulVec_apply]
  by_cases hu1 : u.val = 1
  · have hueq : u = ⟨1, by omega⟩ := Fin.ext hu1
    rw [hueq, neighborFinset_starPlusEdgeGraph_one (by omega),
      Finset.sum_pair (by simp [Fin.ext_iff]),
      degree_starPlusEdgeGraph_one (by omega),
      degree_starPlusEdgeGraph_zero (by omega),
      degree_starPlusEdgeGraph_two (by omega)]
    simp only [Nat.cast_ofNat, agWeight_self (by norm_num : (0 : ℝ) < 2),
      agWeight_comm 2 ((n - 1 : ℕ) : ℝ), starPlusEdgeVec, Nat.reduceEqDiff, or_true, or_false,
      ↓reduceIte]
    have hρ1 : ρ - 1 ≠ 0 := by linarith
    field_simp [hρ1]
    ring
  · by_cases hu2 : u.val = 2
    · have hueq : u = ⟨2, by omega⟩ := Fin.ext hu2
      rw [hueq, neighborFinset_starPlusEdgeGraph_two (by omega),
        Finset.sum_pair (by simp [Fin.ext_iff]),
        degree_starPlusEdgeGraph_two (by omega),
        degree_starPlusEdgeGraph_zero (by omega),
        degree_starPlusEdgeGraph_one (by omega)]
      simp only [Nat.cast_ofNat, agWeight_self (by norm_num : (0 : ℝ) < 2),
        agWeight_comm 2 ((n - 1 : ℕ) : ℝ), starPlusEdgeVec, Nat.reduceEqDiff, or_true, or_false,
        ↓reduceIte]
      have hρ1 : ρ - 1 ≠ 0 := by linarith
      field_simp [hρ1]
      ring
    · have hu3 : 3 ≤ u.val := by omega
      rw [neighborFinset_starPlusEdgeGraph_of_three_le hu3, Finset.sum_singleton,
        degree_starPlusEdgeGraph_of_three_le hu3,
        degree_starPlusEdgeGraph_zero (by omega)]
      simp only [Nat.cast_one, agWeight_comm 1 ((n - 1 : ℕ) : ℝ), starPlusEdgeVec,
        hu0, hu1, hu2, or_self, ↓reduceIte, mul_one]
      have hρ0 : ρ ≠ 0 := by linarith
      field_simp [hρ0]

private lemma agMatrix_starPlusEdgeGraph_mulVec_zero_defect {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ : 1 < ρ) :
    (agMatrix (starPlusEdgeGraph n) *ᵥ starPlusEdgeVec n ρ) ⟨0, by omega⟩ -
      ρ * starPlusEdgeVec n ρ ⟨0, by omega⟩ =
      -t1Poly ρ n / (ρ * (ρ - 1)) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let t : Finset (Fin n) := {v1, v2}
  have hst : t ⊆ (starPlusEdgeGraph n).neighborFinset v0 := by
    intro x hx
    rw [neighborFinset_starPlusEdgeGraph_zero (by omega), Finset.mem_compl,
      Finset.mem_singleton]
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [v1, v2, Fin.ext_iff]
  have hs_card : ((starPlusEdgeGraph n).neighborFinset v0).card = n - 1 := by
    rw [card_neighborFinset_eq_degree, degree_starPlusEdgeGraph_zero (by omega)]
  have ht_card : t.card = 2 := Finset.card_pair (by simp [v1, v2, Fin.ext_iff])
  rw [agMatrix_mulVec_apply,
    sum_compl_of_const ((starPlusEdgeGraph n).neighborFinset v0) _
      (agWeight ((n - 1 : ℕ) : ℝ) 1 * (agWeight ((n - 1 : ℕ) : ℝ) 1 / ρ)) t hst]
  · rw [Finset.sum_pair (by simp [v1, v2, Fin.ext_iff]), hs_card, ht_card,
      degree_starPlusEdgeGraph_zero (by omega),
      degree_starPlusEdgeGraph_one (by omega),
      degree_starPlusEdgeGraph_two (by omega)]
    dsimp only [v0, v1, v2]
    simp only [Nat.cast_ofNat, starPlusEdgeVec, Nat.reduceEqDiff, or_true, or_false, ↓reduceIte]
    have hd : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ n)
    have hsq2 := sq_agWeight hd (by norm_num : (0 : ℝ) < 2)
    have hsq1 := sq_agWeight hd (by norm_num : (0 : ℝ) < 1)
    rw [hcast] at hsq2 hsq1 ⊢
    rw [t1Poly_def]
    have hρ0 : ρ ≠ 0 := by linarith
    have hρ1 : ρ - 1 ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrew2 :
        agWeight ((n : ℝ) - 1) 2 * (agWeight ((n : ℝ) - 1) 2 / (ρ - 1)) =
          agWeight ((n : ℝ) - 1) 2 ^ 2 / (ρ - 1) := by ring
    have hrew1 :
        agWeight ((n : ℝ) - 1) 1 * (agWeight ((n : ℝ) - 1) 1 / ρ) =
          agWeight ((n : ℝ) - 1) 1 ^ 2 / ρ := by ring
    rw [hrew2, hrew1, hsq2, hsq1]
    field_simp [hρ0, hρ1, hn1]
    ring
  · intro x hx
    rw [Finset.mem_sdiff, neighborFinset_starPlusEdgeGraph_zero (by omega),
      Finset.mem_compl, Finset.mem_singleton] at hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v1, v2] at hx
    have hx3 : 3 ≤ x.val := by omega
    rw [degree_starPlusEdgeGraph_zero (by omega),
      degree_starPlusEdgeGraph_of_three_le hx3]
    simp only [Nat.cast_one, starPlusEdgeVec, show x.val ≠ 0 by omega,
      show ¬(x.val = 1 ∨ x.val = 2) by omega, ↓reduceIte]

/-- For $n \ge 4$ and $\rho > 1$, if $t_1(\rho, n) < 0$, then $\rho < \rho_{ag}(S_n + e)$. -/
theorem lt_agSpectralRadius_starPlusEdgeGraph_of_t1Poly_neg {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ : 1 < ρ) (ht : t1Poly ρ n < 0) :
    ρ < agSpectralRadius (starPlusEdgeGraph n) := by
  refine lt_agSpectralRadius_of_row_defect_pos
    (connected_starPlusEdgeGraph (by omega))
    (starPlusEdgeVec_pos hn hρ)
    (fun u hu ↦ agMatrix_starPlusEdgeGraph_mulVec_ne_zero hn hρ hu) ?_
  rw [agMatrix_starPlusEdgeGraph_mulVec_zero_defect hn hρ]
  exact div_pos (neg_pos.mpr ht) (mul_pos (by linarith) (by linarith))

/-- For $n \ge 4$ and $\rho > 1$, if $t_1(\rho, n) > 0$, then $\rho_{ag}(S_n + e) < \rho$. -/
theorem agSpectralRadius_starPlusEdgeGraph_lt_of_t1Poly_pos {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ : 1 < ρ) (ht : 0 < t1Poly ρ n) :
    agSpectralRadius (starPlusEdgeGraph n) < ρ := by
  refine agSpectralRadius_lt_of_row_defect_neg
    (connected_starPlusEdgeGraph (by omega))
    (starPlusEdgeVec_pos hn hρ)
    (fun u hu ↦ agMatrix_starPlusEdgeGraph_mulVec_ne_zero hn hρ hu) ?_
  rw [agMatrix_starPlusEdgeGraph_mulVec_zero_defect hn hρ]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos ht) (mul_pos (by linarith) (by linarith))

private noncomputable def unicyclicG1Vec (n : ℕ) (ρ : ℝ) (u : Fin n) : ℝ :=
  if u.val = 0 then 1
  else if u.val = 1 ∨ u.val = 3 then
    ρ * agWeight ((n - 2 : ℕ) : ℝ) 2 / (ρ ^ 2 - 2)
  else if u.val = 2 then
    2 * agWeight ((n - 2 : ℕ) : ℝ) 2 / (ρ ^ 2 - 2)
  else agWeight ((n - 2 : ℕ) : ℝ) 1 / ρ

private lemma unicyclicG1Vec_pos {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ} (hρ : 3 / 2 ≤ ρ) (u : Fin n) :
    0 < unicyclicG1Vec n ρ u := by
  have hd : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hw2 : 0 < agWeight ((n - 2 : ℕ) : ℝ) 2 := agWeight_pos hd (by norm_num)
  have hw1 : 0 < agWeight ((n - 2 : ℕ) : ℝ) 1 := agWeight_pos hd (by norm_num)
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 0 < ρ ^ 2 - 2 := by nlinarith
  unfold unicyclicG1Vec
  split_ifs <;> positivity

private lemma agMatrix_unicyclicG1_mulVec_ne_zero {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) {u : Fin n} (hu : u ≠ ⟨0, by omega⟩) :
    (agMatrix (unicyclicG1 n) *ᵥ unicyclicG1Vec n ρ) u =
      ρ * unicyclicG1Vec n ρ u := by
  have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
  have hρ0 : ρ ≠ 0 := by linarith
  have hρ2 : ρ ^ 2 - 2 ≠ 0 := by nlinarith
  rw [agMatrix_mulVec_apply]
  by_cases hu1 : u.val = 1
  · have hueq : u = ⟨1, by omega⟩ := Fin.ext hu1
    rw [hueq, neighborFinset_unicyclicG1_one (by omega),
      Finset.sum_pair (by simp [Fin.ext_iff]),
      degree_unicyclicG1_one (by omega),
      degree_unicyclicG1_zero (by omega),
      degree_unicyclicG1_two (by omega)]
    simp only [Nat.cast_ofNat, agWeight_self (by norm_num : (0 : ℝ) < 2),
      agWeight_comm 2 ((n - 2 : ℕ) : ℝ), unicyclicG1Vec, Nat.reduceEqDiff, or_false,
      or_self, ↓reduceIte]
    field_simp [hρ2]
    ring
  · by_cases hu2 : u.val = 2
    · have hueq : u = ⟨2, by omega⟩ := Fin.ext hu2
      rw [hueq, neighborFinset_unicyclicG1_two (by omega),
        Finset.sum_pair (by simp [Fin.ext_iff]),
        degree_unicyclicG1_two (by omega),
        degree_unicyclicG1_one (by omega),
        degree_unicyclicG1_three (by omega)]
      simp only [Nat.cast_ofNat, agWeight_self (by norm_num : (0 : ℝ) < 2),
        unicyclicG1Vec, Nat.reduceEqDiff, or_true, or_false, or_self, ↓reduceIte]
      field_simp [hρ2]
      ring
    · by_cases hu3 : u.val = 3
      · have hueq : u = ⟨3, by omega⟩ := Fin.ext hu3
        rw [hueq, neighborFinset_unicyclicG1_three (by omega),
          Finset.sum_pair (by simp [Fin.ext_iff]),
          degree_unicyclicG1_three (by omega),
          degree_unicyclicG1_zero (by omega),
          degree_unicyclicG1_two (by omega)]
        simp only [Nat.cast_ofNat, agWeight_self (by norm_num : (0 : ℝ) < 2),
          agWeight_comm 2 ((n - 2 : ℕ) : ℝ), unicyclicG1Vec, Nat.reduceEqDiff, or_true,
          or_self, ↓reduceIte]
        field_simp [hρ2]
        ring
      · have hu4 : 4 ≤ u.val := by omega
        rw [neighborFinset_unicyclicG1_of_four_le hu4, Finset.sum_singleton,
          degree_unicyclicG1_of_four_le hu4,
          degree_unicyclicG1_zero (by omega)]
        simp only [Nat.cast_one, agWeight_comm 1 ((n - 2 : ℕ) : ℝ), unicyclicG1Vec,
          hu0, hu1, hu2, hu3, or_self, ↓reduceIte, mul_one]
        field_simp [hρ0]

private lemma agMatrix_unicyclicG1_mulVec_zero_defect {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) :
    (agMatrix (unicyclicG1 n) *ᵥ unicyclicG1Vec n ρ) ⟨0, by omega⟩ -
      ρ * unicyclicG1Vec n ρ ⟨0, by omega⟩ =
      -g1Poly ρ n / (8 * ((n : ℝ) - 2) * ρ * (ρ ^ 2 - 2)) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  let t : Finset (Fin n) := {v1, v3}
  have hst : t ⊆ (unicyclicG1 n).neighborFinset v0 := by
    intro x hx
    rw [neighborFinset_unicyclicG1_zero (by omega), Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton]
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [v1, v3, Fin.ext_iff]
  have hs_card : ((unicyclicG1 n).neighborFinset v0).card = n - 2 := by
    rw [card_neighborFinset_eq_degree, degree_unicyclicG1_zero (by omega)]
  have ht_card : t.card = 2 := Finset.card_pair (by simp [v1, v3, Fin.ext_iff])
  rw [agMatrix_mulVec_apply,
    sum_compl_of_const ((unicyclicG1 n).neighborFinset v0) _
      (agWeight ((n - 2 : ℕ) : ℝ) 1 * (agWeight ((n - 2 : ℕ) : ℝ) 1 / ρ)) t hst]
  · rw [Finset.sum_pair (by simp [v1, v3, Fin.ext_iff]), hs_card, ht_card,
      degree_unicyclicG1_zero (by omega),
      degree_unicyclicG1_one (by omega),
      degree_unicyclicG1_three (by omega)]
    dsimp only [v0, v1, v3]
    simp only [Nat.cast_ofNat, unicyclicG1Vec, Nat.reduceEqDiff, or_true, or_false, ↓reduceIte]
    have hd : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      simpa using Nat.cast_sub (by omega : 2 ≤ n)
    have hsq2 := sq_agWeight hd (by norm_num : (0 : ℝ) < 2)
    have hsq1 := sq_agWeight hd (by norm_num : (0 : ℝ) < 1)
    rw [hcast] at hsq2 hsq1 ⊢
    rw [g1Poly_def]
    have hρ0 : ρ ≠ 0 := by linarith
    have hρ2 : ρ ^ 2 - 2 ≠ 0 := by nlinarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrew2 :
        agWeight ((n : ℝ) - 2) 2 * (ρ * agWeight ((n : ℝ) - 2) 2 / (ρ ^ 2 - 2)) =
          ρ * agWeight ((n : ℝ) - 2) 2 ^ 2 / (ρ ^ 2 - 2) := by ring
    have hrew1 :
        agWeight ((n : ℝ) - 2) 1 * (agWeight ((n : ℝ) - 2) 1 / ρ) =
          agWeight ((n : ℝ) - 2) 1 ^ 2 / ρ := by ring
    rw [hrew2, hrew1, hsq2, hsq1]
    field_simp [hρ0, hρ2, hn2]
    ring
  · intro x hx
    rw [Finset.mem_sdiff, neighborFinset_unicyclicG1_zero (by omega),
      Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v1, v3] at hx
    have hx4 : 4 ≤ x.val := by omega
    rw [degree_unicyclicG1_zero (by omega), degree_unicyclicG1_of_four_le hx4]
    simp only [Nat.cast_one, unicyclicG1Vec, show x.val ≠ 0 by omega,
      show ¬(x.val = 1 ∨ x.val = 3) by omega, show x.val ≠ 2 by omega, ↓reduceIte]

/-- For $n \ge 5$ and $\rho \ge 3/2$, if $g_1(\rho, n) < 0$, then $\rho < \rho_{ag}(G_1)$. -/
theorem lt_agSpectralRadius_unicyclicG1_of_g1Poly_neg {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) (hg : g1Poly ρ n < 0) :
    ρ < agSpectralRadius (unicyclicG1 n) := by
  refine lt_agSpectralRadius_of_row_defect_pos
    (connected_unicyclicG1 (by omega))
    (unicyclicG1Vec_pos hn hρ)
    (fun u hu ↦ agMatrix_unicyclicG1_mulVec_ne_zero hn hρ hu) ?_
  rw [agMatrix_unicyclicG1_mulVec_zero_defect hn hρ]
  have hn2 : 0 < (n : ℝ) - 2 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 0 < ρ ^ 2 - 2 := by nlinarith
  exact div_pos (neg_pos.mpr hg) (by positivity)

/-- For $n \ge 5$ and $\rho \ge 3/2$, if $g_1(\rho, n) > 0$, then $\rho_{ag}(G_1) < \rho$. -/
theorem agSpectralRadius_unicyclicG1_lt_of_g1Poly_pos {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) (hg : 0 < g1Poly ρ n) :
    agSpectralRadius (unicyclicG1 n) < ρ := by
  refine agSpectralRadius_lt_of_row_defect_neg
    (connected_unicyclicG1 (by omega))
    (unicyclicG1Vec_pos hn hρ)
    (fun u hu ↦ agMatrix_unicyclicG1_mulVec_ne_zero hn hρ hu) ?_
  rw [agMatrix_unicyclicG1_mulVec_zero_defect hn hρ]
  have hn2 : 0 < (n : ℝ) - 2 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 0 < ρ ^ 2 - 2 := by nlinarith
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hg) (by positivity)

private noncomputable def unicyclicG2V1 (n : ℕ) (ρ : ℝ) : ℝ :=
  8 * (ρ * agWeight ((n - 2 : ℕ) : ℝ) 3 + agWeight 3 2 * agWeight ((n - 2 : ℕ) : ℝ) 2) /
    (8 * ρ ^ 2 - 19)

private noncomputable def unicyclicG2Vec (n : ℕ) (ρ : ℝ) (u : Fin n) : ℝ :=
  if u.val = 0 then 1
  else if u.val = 1 then unicyclicG2V1 n ρ
  else if u.val = 2 then
    (agWeight ((n - 2 : ℕ) : ℝ) 2 + agWeight 3 2 * unicyclicG2V1 n ρ) / ρ
  else if u.val = 3 then
    agWeight 3 1 * unicyclicG2V1 n ρ / ρ
  else agWeight ((n - 2 : ℕ) : ℝ) 1 / ρ

private lemma unicyclicG2Vec_pos {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ} (hρ : 8 / 5 ≤ ρ) (u : Fin n) :
    0 < unicyclicG2Vec n ρ u := by
  have hd : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hw3 : 0 < agWeight ((n - 2 : ℕ) : ℝ) 3 := agWeight_pos hd (by norm_num)
  have hw2 : 0 < agWeight ((n - 2 : ℕ) : ℝ) 2 := agWeight_pos hd (by norm_num)
  have hw1 : 0 < agWeight ((n - 2 : ℕ) : ℝ) 1 := agWeight_pos hd (by norm_num)
  have hw32 : 0 < agWeight 3 2 := agWeight_pos (by norm_num) (by norm_num)
  have hw31 : 0 < agWeight 3 1 := agWeight_pos (by norm_num) (by norm_num)
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 0 < 8 * ρ ^ 2 - 19 := by nlinarith
  have hv1 : 0 < unicyclicG2V1 n ρ := by unfold unicyclicG2V1; positivity
  unfold unicyclicG2Vec
  split_ifs <;> positivity

private lemma agMatrix_unicyclicG2_mulVec_ne_zero {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 8 / 5 ≤ ρ) {u : Fin n} (hu : u ≠ ⟨0, by omega⟩) :
    (agMatrix (unicyclicG2 n) *ᵥ unicyclicG2Vec n ρ) u =
      ρ * unicyclicG2Vec n ρ u := by
  have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
  have hρ0 : ρ ≠ 0 := by linarith
  have hρ2 : 8 * ρ ^ 2 - 19 ≠ 0 := by nlinarith
  rw [agMatrix_mulVec_apply]
  by_cases hu1 : u.val = 1
  · have hueq : u = ⟨1, by omega⟩ := Fin.ext hu1
    rw [hueq, neighborFinset_unicyclicG2_one (by omega),
      Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_pair (by simp [Fin.ext_iff]),
      degree_unicyclicG2_one (by omega),
      degree_unicyclicG2_zero (by omega),
      degree_unicyclicG2_two (by omega),
      degree_unicyclicG2_three (by omega)]
    simp only [Nat.cast_ofNat, Nat.cast_one, agWeight_comm 3 ((n - 2 : ℕ) : ℝ),
      unicyclicG2Vec, Nat.reduceEqDiff, ↓reduceIte]
    have hsq32 := sq_agWeight (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)
    have hsq31 := sq_agWeight (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
    have hrew :
        agWeight ((n - 2 : ℕ) : ℝ) 3 * 1 +
          (agWeight 3 2 *
              ((agWeight ((n - 2 : ℕ) : ℝ) 2 + agWeight 3 2 * unicyclicG2V1 n ρ) / ρ) +
            agWeight 3 1 * (agWeight 3 1 * unicyclicG2V1 n ρ / ρ)) =
        agWeight ((n - 2 : ℕ) : ℝ) 3 +
          (agWeight 3 2 * agWeight ((n - 2 : ℕ) : ℝ) 2 +
            (agWeight 3 2 ^ 2 + agWeight 3 1 ^ 2) * unicyclicG2V1 n ρ) / ρ := by
      field_simp [hρ0]
      ring
    rw [hrew, hsq32, hsq31]
    unfold unicyclicG2V1
    field_simp [hρ0, hρ2]
    ring
  · by_cases hu2 : u.val = 2
    · have hueq : u = ⟨2, by omega⟩ := Fin.ext hu2
      rw [hueq, neighborFinset_unicyclicG2_two (by omega),
        Finset.sum_pair (by simp [Fin.ext_iff]),
        degree_unicyclicG2_two (by omega),
        degree_unicyclicG2_zero (by omega),
        degree_unicyclicG2_one (by omega)]
      simp only [Nat.cast_ofNat, agWeight_comm 2 ((n - 2 : ℕ) : ℝ),
        agWeight_comm 2 3, unicyclicG2Vec, Nat.reduceEqDiff, ↓reduceIte]
      field_simp [hρ0]
    · by_cases hu3 : u.val = 3
      · have hueq : u = ⟨3, by omega⟩ := Fin.ext hu3
        rw [hueq, neighborFinset_unicyclicG2_three (by omega), Finset.sum_singleton,
          degree_unicyclicG2_three (by omega),
          degree_unicyclicG2_one (by omega)]
        simp only [Nat.cast_one, Nat.cast_ofNat, agWeight_comm 1 3, unicyclicG2Vec,
          Nat.reduceEqDiff, ↓reduceIte]
        field_simp [hρ0]
      · have hu4 : 4 ≤ u.val := by omega
        rw [neighborFinset_unicyclicG2_of_four_le hu4, Finset.sum_singleton,
          degree_unicyclicG2_of_four_le hu4,
          degree_unicyclicG2_zero (by omega)]
        simp only [Nat.cast_one, agWeight_comm 1 ((n - 2 : ℕ) : ℝ), unicyclicG2Vec,
          hu0, hu1, hu2, hu3, ↓reduceIte, mul_one]
        field_simp [hρ0]

private lemma agMatrix_unicyclicG2_mulVec_zero_defect {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 8 / 5 ≤ ρ) :
    (agMatrix (unicyclicG2 n) *ᵥ unicyclicG2Vec n ρ) ⟨0, by omega⟩ -
      ρ * unicyclicG2Vec n ρ ⟨0, by omega⟩ =
      -2 * g2Poly ρ n / (((n : ℝ) - 2) * ρ * (8 * ρ ^ 2 - 19)) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let t : Finset (Fin n) := {v1, v2}
  have hst : t ⊆ (unicyclicG2 n).neighborFinset v0 := by
    intro x hx
    rw [neighborFinset_unicyclicG2_zero (by omega), Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton]
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [v1, v2, Fin.ext_iff]
  have hs_card : ((unicyclicG2 n).neighborFinset v0).card = n - 2 := by
    rw [card_neighborFinset_eq_degree, degree_unicyclicG2_zero (by omega)]
  have ht_card : t.card = 2 := Finset.card_pair (by simp [v1, v2, Fin.ext_iff])
  rw [agMatrix_mulVec_apply,
    sum_compl_of_const ((unicyclicG2 n).neighborFinset v0) _
      (agWeight ((n - 2 : ℕ) : ℝ) 1 * (agWeight ((n - 2 : ℕ) : ℝ) 1 / ρ)) t hst]
  · rw [Finset.sum_pair (by simp [v1, v2, Fin.ext_iff]), hs_card, ht_card,
      degree_unicyclicG2_zero (by omega),
      degree_unicyclicG2_one (by omega),
      degree_unicyclicG2_two (by omega)]
    dsimp only [v0, v1, v2]
    simp only [Nat.cast_ofNat, unicyclicG2Vec, unicyclicG2V1, Nat.reduceEqDiff, ↓reduceIte]
    have hd : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      simpa using Nat.cast_sub (by omega : 2 ≤ n)
    have hsq3 := sq_agWeight hd (by norm_num : (0 : ℝ) < 3)
    have hsq2 := sq_agWeight hd (by norm_num : (0 : ℝ) < 2)
    have hsq1 := sq_agWeight hd (by norm_num : (0 : ℝ) < 1)
    have hsq32 := sq_agWeight (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)
    have htrip := agWeight_triple_prod_g2 hd
    rw [hcast] at hsq3 hsq2 hsq1 htrip ⊢
    rw [g2Poly_def]
    have hρ0 : ρ ≠ 0 := by linarith
    have hρ2 : 8 * ρ ^ 2 - 19 ≠ 0 := by nlinarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hLHS :
        agWeight ((n : ℝ) - 2) 3 *
            (8 * (ρ * agWeight ((n : ℝ) - 2) 3 + agWeight 3 2 * agWeight ((n : ℝ) - 2) 2) /
              (8 * ρ ^ 2 - 19)) +
          agWeight ((n : ℝ) - 2) 2 *
            ((agWeight ((n : ℝ) - 2) 2 +
              agWeight 3 2 *
                (8 * (ρ * agWeight ((n : ℝ) - 2) 3 + agWeight 3 2 * agWeight ((n : ℝ) - 2) 2) /
                  (8 * ρ ^ 2 - 19))) / ρ) +
          ((n : ℝ) - 2 - 2) *
            (agWeight ((n : ℝ) - 2) 1 * (agWeight ((n : ℝ) - 2) 1 / ρ)) -
          ρ * 1 =
        8 * (ρ * agWeight ((n : ℝ) - 2) 3 ^ 2 +
            2 * (agWeight ((n : ℝ) - 2) 3 * agWeight 3 2 * agWeight ((n : ℝ) - 2) 2)) /
          (8 * ρ ^ 2 - 19) +
        agWeight ((n : ℝ) - 2) 2 ^ 2 / ρ +
        8 * agWeight 3 2 ^ 2 * agWeight ((n : ℝ) - 2) 2 ^ 2 / (ρ * (8 * ρ ^ 2 - 19)) +
        ((n : ℝ) - 2 - 2) * agWeight ((n : ℝ) - 2) 1 ^ 2 / ρ - ρ := by
      field_simp [hρ0, hρ2]
      ring
    rw [hLHS, hsq3, htrip, hsq2, hsq32, hsq1]
    field_simp [hρ0, hρ2, hn2]
    ring
  · intro x hx
    rw [Finset.mem_sdiff, neighborFinset_unicyclicG2_zero (by omega),
      Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v1, v2] at hx
    have hx4 : 4 ≤ x.val := by omega
    rw [degree_unicyclicG2_zero (by omega), degree_unicyclicG2_of_four_le hx4]
    simp only [Nat.cast_one, unicyclicG2Vec, show x.val ≠ 0 by omega,
      show x.val ≠ 1 by omega, show x.val ≠ 2 by omega, show x.val ≠ 3 by omega, ↓reduceIte]

/-- For $n \ge 5$ and $\rho \ge 8/5$, if $g_2(\rho, n) < 0$, then $\rho < \rho_{ag}(G_2)$. -/
theorem lt_agSpectralRadius_unicyclicG2_of_g2Poly_neg {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 8 / 5 ≤ ρ) (hg : g2Poly ρ n < 0) :
    ρ < agSpectralRadius (unicyclicG2 n) := by
  refine lt_agSpectralRadius_of_row_defect_pos
    (connected_unicyclicG2 (by omega))
    (unicyclicG2Vec_pos hn hρ)
    (fun u hu ↦ agMatrix_unicyclicG2_mulVec_ne_zero hn hρ hu) ?_
  rw [agMatrix_unicyclicG2_mulVec_zero_defect hn hρ]
  have hn2 : 0 < (n : ℝ) - 2 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 0 < 8 * ρ ^ 2 - 19 := by nlinarith
  have hnum : 0 < -2 * g2Poly ρ n := by linarith
  exact div_pos hnum (by positivity)

/-- For $n \ge 5$ and $\rho \ge 8/5$, if $g_2(\rho, n) > 0$, then $\rho_{ag}(G_2) < \rho$. -/
theorem agSpectralRadius_unicyclicG2_lt_of_g2Poly_pos {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 8 / 5 ≤ ρ) (hg : 0 < g2Poly ρ n) :
    agSpectralRadius (unicyclicG2 n) < ρ := by
  refine agSpectralRadius_lt_of_row_defect_neg
    (connected_unicyclicG2 (by omega))
    (unicyclicG2Vec_pos hn hρ)
    (fun u hu ↦ agMatrix_unicyclicG2_mulVec_ne_zero hn hρ hu) ?_
  rw [agMatrix_unicyclicG2_mulVec_zero_defect hn hρ]
  have hn2 : 0 < (n : ℝ) - 2 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 0 < 8 * ρ ^ 2 - 19 := by nlinarith
  have hnum : -2 * g2Poly ρ n < 0 := by linarith
  exact div_neg_of_neg_of_pos hnum (by positivity)

private noncomputable def unicyclicG3Vec (n : ℕ) (ρ : ℝ) (u : Fin n) : ℝ :=
  if u.val = 0 then 1
  else if u.val = 1 ∨ u.val = 2 then
    agWeight ((n - 2 : ℕ) : ℝ) 2 / (ρ - 1)
  else if u.val = 3 then
    8 * ρ * agWeight ((n - 2 : ℕ) : ℝ) 2 / (8 * ρ ^ 2 - 9)
  else if u.val = 4 then
    8 * agWeight 2 1 * agWeight ((n - 2 : ℕ) : ℝ) 2 / (8 * ρ ^ 2 - 9)
  else agWeight ((n - 2 : ℕ) : ℝ) 1 / ρ

private lemma unicyclicG3Vec_pos {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ} (hρ : 3 / 2 ≤ ρ) (u : Fin n) :
    0 < unicyclicG3Vec n ρ u := by
  have hd : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hw2 : 0 < agWeight ((n - 2 : ℕ) : ℝ) 2 := agWeight_pos hd (by norm_num)
  have hw1 : 0 < agWeight ((n - 2 : ℕ) : ℝ) 1 := agWeight_pos hd (by norm_num)
  have hw21 : 0 < agWeight 2 1 := agWeight_pos (by norm_num) (by norm_num)
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ2 : 0 < 8 * ρ ^ 2 - 9 := by nlinarith
  unfold unicyclicG3Vec
  split_ifs <;> positivity

private lemma agMatrix_unicyclicG3_mulVec_ne_zero {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) {u : Fin n} (hu : u ≠ ⟨0, by omega⟩) :
    (agMatrix (unicyclicG3 n) *ᵥ unicyclicG3Vec n ρ) u =
      ρ * unicyclicG3Vec n ρ u := by
  have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
  have hρ0 : ρ ≠ 0 := by linarith
  have hρ1 : ρ - 1 ≠ 0 := by linarith
  have hρ2 : 8 * ρ ^ 2 - 9 ≠ 0 := by nlinarith
  rw [agMatrix_mulVec_apply]
  by_cases hu1 : u.val = 1
  · have hueq : u = ⟨1, by omega⟩ := Fin.ext hu1
    rw [hueq, neighborFinset_unicyclicG3_one hn,
      Finset.sum_pair (by simp [Fin.ext_iff]),
      degree_unicyclicG3_one hn, degree_unicyclicG3_zero hn, degree_unicyclicG3_two hn]
    simp only [Nat.cast_ofNat, agWeight_self (by norm_num : (0 : ℝ) < 2),
      agWeight_comm 2 ((n - 2 : ℕ) : ℝ), unicyclicG3Vec, Nat.reduceEqDiff, or_true, or_false,
      ↓reduceIte]
    field_simp [hρ1]
    ring
  · by_cases hu2 : u.val = 2
    · have hueq : u = ⟨2, by omega⟩ := Fin.ext hu2
      rw [hueq, neighborFinset_unicyclicG3_two hn,
        Finset.sum_pair (by simp [Fin.ext_iff]),
        degree_unicyclicG3_two hn, degree_unicyclicG3_zero hn, degree_unicyclicG3_one hn]
      simp only [Nat.cast_ofNat, agWeight_self (by norm_num : (0 : ℝ) < 2),
        agWeight_comm 2 ((n - 2 : ℕ) : ℝ), unicyclicG3Vec, Nat.reduceEqDiff, or_true, or_false,
        ↓reduceIte]
      field_simp [hρ1]
      ring
    · by_cases hu3 : u.val = 3
      · have hueq : u = ⟨3, by omega⟩ := Fin.ext hu3
        rw [hueq, neighborFinset_unicyclicG3_three hn,
          Finset.sum_pair (by simp [Fin.ext_iff]),
          degree_unicyclicG3_three hn, degree_unicyclicG3_zero hn, degree_unicyclicG3_four hn]
        simp only [Nat.cast_ofNat, Nat.cast_one,
          agWeight_comm 2 ((n - 2 : ℕ) : ℝ), unicyclicG3Vec, Nat.reduceEqDiff, or_self, ↓reduceIte]
        have hsq21 := sq_agWeight (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
        have hrew :
            agWeight 2 1 *
                (8 * agWeight 2 1 * agWeight ((n - 2 : ℕ) : ℝ) 2 / (8 * ρ ^ 2 - 9)) =
              8 * agWeight 2 1 ^ 2 * agWeight ((n - 2 : ℕ) : ℝ) 2 / (8 * ρ ^ 2 - 9) := by ring
        rw [hrew, hsq21]
        field_simp [hρ2]
        ring
      · by_cases hu4 : u.val = 4
        · have hueq : u = ⟨4, by omega⟩ := Fin.ext hu4
          rw [hueq, neighborFinset_unicyclicG3_four hn, Finset.sum_singleton,
            degree_unicyclicG3_four hn, degree_unicyclicG3_three hn]
          simp only [Nat.cast_one, Nat.cast_ofNat, agWeight_comm 1 2, unicyclicG3Vec,
            Nat.reduceEqDiff, or_self, ↓reduceIte]
          ring
        · have hu5 : 5 ≤ u.val := by omega
          rw [neighborFinset_unicyclicG3_of_five_le hu5, Finset.sum_singleton,
            degree_unicyclicG3_of_five_le hu5, degree_unicyclicG3_zero hn]
          simp only [Nat.cast_one, agWeight_comm 1 ((n - 2 : ℕ) : ℝ), unicyclicG3Vec,
            hu0, hu1, hu2, hu3, hu4, or_self, ↓reduceIte, mul_one]
          field_simp [hρ0]

private lemma agMatrix_unicyclicG3_mulVec_zero_defect {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) :
    (agMatrix (unicyclicG3 n) *ᵥ unicyclicG3Vec n ρ) ⟨0, by omega⟩ -
      ρ * unicyclicG3Vec n ρ ⟨0, by omega⟩ =
      -g3Poly ρ n / (((n : ℝ) - 2) * ρ * (ρ ^ 2 - 1) * (8 * ρ ^ 2 - 9)) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  let t : Finset (Fin n) := {v1, v2, v3}
  have hst : t ⊆ (unicyclicG3 n).neighborFinset v0 := by
    intro x hx
    rw [neighborFinset_unicyclicG3_zero hn, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton]
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [v1, v2, v3, Fin.ext_iff]
  have hs_card : ((unicyclicG3 n).neighborFinset v0).card = n - 2 := by
    rw [card_neighborFinset_eq_degree, degree_unicyclicG3_zero hn]
  have ht_card : t.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [v1, v2, v3, Fin.ext_iff]),
      Finset.card_pair (by simp [v2, v3, Fin.ext_iff])]
  rw [agMatrix_mulVec_apply,
    sum_compl_of_const ((unicyclicG3 n).neighborFinset v0) _
      (agWeight ((n - 2 : ℕ) : ℝ) 1 * (agWeight ((n - 2 : ℕ) : ℝ) 1 / ρ)) t hst]
  · rw [Finset.sum_insert (by simp [v1, v2, v3, Fin.ext_iff]),
      Finset.sum_pair (by simp [v2, v3, Fin.ext_iff]), hs_card, ht_card,
      degree_unicyclicG3_zero hn, degree_unicyclicG3_one hn,
      degree_unicyclicG3_two hn, degree_unicyclicG3_three hn]
    dsimp only [v0, v1, v2, v3]
    simp only [Nat.cast_ofNat, unicyclicG3Vec, Nat.reduceEqDiff, or_true, or_false, or_self,
      ↓reduceIte]
    have hd : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      simpa using Nat.cast_sub (by omega : 2 ≤ n)
    have hsq2 := sq_agWeight hd (by norm_num : (0 : ℝ) < 2)
    have hsq1 := sq_agWeight hd (by norm_num : (0 : ℝ) < 1)
    rw [hcast] at hsq2 hsq1 ⊢
    rw [g3Poly_def]
    have hρ0 : ρ ≠ 0 := by linarith
    have hρ1 : ρ - 1 ≠ 0 := by linarith
    have hρ21 : ρ ^ 2 - 1 ≠ 0 := by nlinarith
    have hρ2 : 8 * ρ ^ 2 - 9 ≠ 0 := by nlinarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    let D : ℝ := ((n : ℝ) - 2) * ρ * (ρ ^ 2 - 1) * (8 * ρ ^ 2 - 9)
    have hden : D ≠ 0 := by dsimp [D]; positivity
    rw [eq_div_iff hden]
    have hT1 :
        agWeight ((n : ℝ) - 2) 2 * (agWeight ((n : ℝ) - 2) 2 / (ρ - 1)) * D =
          agWeight ((n : ℝ) - 2) 2 ^ 2 * ((n : ℝ) - 2) *
            (ρ * (ρ + 1) * (8 * ρ ^ 2 - 9)) := by
      calc
        agWeight ((n : ℝ) - 2) 2 * (agWeight ((n : ℝ) - 2) 2 / (ρ - 1)) * D =
            (agWeight ((n : ℝ) - 2) 2 ^ 2 / (ρ - 1)) * (ρ - 1) *
              (((n : ℝ) - 2) * ρ * (ρ + 1) * (8 * ρ ^ 2 - 9)) := by
          dsimp [D]; ring
        _ = agWeight ((n : ℝ) - 2) 2 ^ 2 * ((n : ℝ) - 2) *
              (ρ * (ρ + 1) * (8 * ρ ^ 2 - 9)) := by
          rw [div_mul_cancel₀ _ hρ1]; ring
    have hT2 :
        agWeight ((n : ℝ) - 2) 2 *
            (8 * ρ * agWeight ((n : ℝ) - 2) 2 / (8 * ρ ^ 2 - 9)) * D =
          agWeight ((n : ℝ) - 2) 2 ^ 2 * ((n : ℝ) - 2) *
            (8 * ρ ^ 2 * (ρ ^ 2 - 1)) := by
      calc
        agWeight ((n : ℝ) - 2) 2 *
            (8 * ρ * agWeight ((n : ℝ) - 2) 2 / (8 * ρ ^ 2 - 9)) * D =
            (8 * ρ * agWeight ((n : ℝ) - 2) 2 ^ 2 / (8 * ρ ^ 2 - 9)) * (8 * ρ ^ 2 - 9) *
              (((n : ℝ) - 2) * ρ * (ρ ^ 2 - 1)) := by
          dsimp [D]; ring
        _ = agWeight ((n : ℝ) - 2) 2 ^ 2 * ((n : ℝ) - 2) *
              (8 * ρ ^ 2 * (ρ ^ 2 - 1)) := by
          rw [div_mul_cancel₀ _ hρ2]; ring
    have hT3 :
        ((n : ℝ) - 2 - 3) *
            (agWeight ((n : ℝ) - 2) 1 * (agWeight ((n : ℝ) - 2) 1 / ρ)) * D =
          agWeight ((n : ℝ) - 2) 1 ^ 2 * ((n : ℝ) - 2) *
            (((n : ℝ) - 5) * (ρ ^ 2 - 1) * (8 * ρ ^ 2 - 9)) := by
      calc
        ((n : ℝ) - 2 - 3) *
            (agWeight ((n : ℝ) - 2) 1 * (agWeight ((n : ℝ) - 2) 1 / ρ)) * D =
            (((n : ℝ) - 5) * agWeight ((n : ℝ) - 2) 1 ^ 2 / ρ) * ρ *
              (((n : ℝ) - 2) * (ρ ^ 2 - 1) * (8 * ρ ^ 2 - 9)) := by
          dsimp [D]; ring
        _ = agWeight ((n : ℝ) - 2) 1 ^ 2 * ((n : ℝ) - 2) *
              (((n : ℝ) - 5) * (ρ ^ 2 - 1) * (8 * ρ ^ 2 - 9)) := by
          rw [div_mul_cancel₀ _ hρ0]; ring
    have hw2 : agWeight ((n : ℝ) - 2) 2 ^ 2 * ((n : ℝ) - 2) = (n : ℝ) ^ 2 / 8 := by
      rw [hsq2]; field_simp [hn2]; ring
    have hw1 : agWeight ((n : ℝ) - 2) 1 ^ 2 * ((n : ℝ) - 2) = ((n : ℝ) - 1) ^ 2 / 4 := by
      rw [hsq1]; field_simp [hn2]; ring
    rw [hw2] at hT1 hT2
    rw [hw1] at hT3
    dsimp [D] at hT1 hT2 hT3 ⊢
    linear_combination 2 * hT1 + hT2 + hT3
  · intro x hx
    rw [Finset.mem_sdiff, neighborFinset_unicyclicG3_zero hn,
      Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v1, v2, v3] at hx
    have hx5 : 5 ≤ x.val := by omega
    rw [degree_unicyclicG3_zero hn, degree_unicyclicG3_of_five_le hx5]
    simp only [Nat.cast_one, unicyclicG3Vec, show x.val ≠ 0 by omega,
      show ¬(x.val = 1 ∨ x.val = 2) by omega, show x.val ≠ 3 by omega,
      show x.val ≠ 4 by omega, ↓reduceIte]

/-- For $n \ge 5$ and $\rho \ge 3/2$, if $g_3(\rho, n) < 0$, then $\rho < \rho_{ag}(G_3)$. -/
theorem lt_agSpectralRadius_unicyclicG3_of_g3Poly_neg {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) (hg : g3Poly ρ n < 0) :
    ρ < agSpectralRadius (unicyclicG3 n) := by
  refine lt_agSpectralRadius_of_row_defect_pos
    (connected_unicyclicG3 hn)
    (unicyclicG3Vec_pos hn hρ)
    (fun u hu ↦ agMatrix_unicyclicG3_mulVec_ne_zero hn hρ hu) ?_
  rw [agMatrix_unicyclicG3_mulVec_zero_defect hn hρ]
  have hn2 : 0 < (n : ℝ) - 2 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ21 : 0 < ρ ^ 2 - 1 := by nlinarith
  have hρ2 : 0 < 8 * ρ ^ 2 - 9 := by nlinarith
  exact div_pos (neg_pos.mpr hg) (by positivity)

/-- For $n \ge 5$ and $\rho \ge 3/2$, if $g_3(\rho, n) > 0$, then $\rho_{ag}(G_3) < \rho$. -/
theorem agSpectralRadius_unicyclicG3_lt_of_g3Poly_pos {n : ℕ} (hn : 5 ≤ n) {ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) (hg : 0 < g3Poly ρ n) :
    agSpectralRadius (unicyclicG3 n) < ρ := by
  refine agSpectralRadius_lt_of_row_defect_neg
    (connected_unicyclicG3 hn)
    (unicyclicG3Vec_pos hn hρ)
    (fun u hu ↦ agMatrix_unicyclicG3_mulVec_ne_zero hn hρ hu) ?_
  rw [agMatrix_unicyclicG3_mulVec_zero_defect hn hρ]
  have hn2 : 0 < (n : ℝ) - 2 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ21 : 0 < ρ ^ 2 - 1 := by nlinarith
  have hρ2 : 0 < 8 * ρ ^ 2 - 9 := by nlinarith
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hg) (by positivity)

/-! ### 4. Small-Order Ordering for $5 \le n \le 7$ (Tables 3–5) -/

/-- For $5 \le n \le 7$, the arithmetic-geometric spectral radii of $G_1, G_3, G_2, S_n + e$ satisfy
$\rho_{ag}(G_1) < \rho_{ag}(G_3) < \rho_{ag}(G_2) < \rho_{ag}(S_n + e)$ together with the
Tables 3–5 lower bounds on $\rho_{ag}(G_1)$ (used in Theorem 3.1(i)). -/
theorem agSpectralRadius_ordering_five_to_seven {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7) :
    (if n = 5 then (22 / 10 : ℝ) else if n = 6 then (2529 / 1000 : ℝ) else (293 / 100 : ℝ)) <
        agSpectralRadius (unicyclicG1 n) ∧
      agSpectralRadius (unicyclicG1 n) < agSpectralRadius (unicyclicG3 n) ∧
      agSpectralRadius (unicyclicG3 n) < agSpectralRadius (unicyclicG2 n) ∧
      agSpectralRadius (unicyclicG2 n) < agSpectralRadius (starPlusEdgeGraph n) := by
  interval_cases n
  · simp only [↓reduceIte]
    refine ⟨lt_agSpectralRadius_unicyclicG1_of_g1Poly_neg (by omega) (by norm_num)
        (by norm_num [g1Poly_def]),
      (agSpectralRadius_unicyclicG1_lt_of_g1Poly_pos (by omega) (by norm_num)
        (by norm_num [g1Poly_def] : 0 < g1Poly (223 / 100) 5)).trans
        (lt_agSpectralRadius_unicyclicG3_of_g3Poly_neg (by omega) (by norm_num)
          (by norm_num [g3Poly_def])),
      (agSpectralRadius_unicyclicG3_lt_of_g3Poly_pos (by omega) (by norm_num)
        (by norm_num [g3Poly_def] : 0 < g3Poly (23 / 10) 5)).trans
        (lt_agSpectralRadius_unicyclicG2_of_g2Poly_neg (by omega) (by norm_num)
          (by norm_num [g2Poly_def])),
      (agSpectralRadius_unicyclicG2_lt_of_g2Poly_pos (by omega) (by norm_num)
        (by norm_num [g2Poly_def] : 0 < g2Poly (25 / 10) 5)).trans
        (lt_agSpectralRadius_starPlusEdgeGraph_of_t1Poly_neg (by omega) (by norm_num)
          (by norm_num [t1Poly_def]))⟩
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨lt_agSpectralRadius_unicyclicG1_of_g1Poly_neg (by omega) (by norm_num)
        (by norm_num [g1Poly_def]),
      (agSpectralRadius_unicyclicG1_lt_of_g1Poly_pos (by omega) (by norm_num)
        (by norm_num [g1Poly_def] : 0 < g1Poly (255 / 100) 6)).trans
        (lt_agSpectralRadius_unicyclicG3_of_g3Poly_neg (by omega) (by norm_num)
          (by norm_num [g3Poly_def])),
      (agSpectralRadius_unicyclicG3_lt_of_g3Poly_pos (by omega) (by norm_num)
        (by norm_num [g3Poly_def] : 0 < g3Poly (26 / 10) 6)).trans
        (lt_agSpectralRadius_unicyclicG2_of_g2Poly_neg (by omega) (by norm_num)
          (by norm_num [g2Poly_def])),
      (agSpectralRadius_unicyclicG2_lt_of_g2Poly_pos (by omega) (by norm_num)
        (by norm_num [g2Poly_def] : 0 < g2Poly (28 / 10) 6)).trans
        (lt_agSpectralRadius_starPlusEdgeGraph_of_t1Poly_neg (by omega) (by norm_num)
          (by norm_num [t1Poly_def]))⟩
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨lt_agSpectralRadius_unicyclicG1_of_g1Poly_neg (by omega) (by norm_num)
        (by norm_num [g1Poly_def]),
      (agSpectralRadius_unicyclicG1_lt_of_g1Poly_pos (by omega) (by norm_num)
        (by norm_num [g1Poly_def] : 0 < g1Poly (294 / 100) 7)).trans
        (lt_agSpectralRadius_unicyclicG3_of_g3Poly_neg (by omega) (by norm_num)
          (by norm_num [g3Poly_def])),
      (agSpectralRadius_unicyclicG3_lt_of_g3Poly_pos (by omega) (by norm_num)
        (by norm_num [g3Poly_def] : 0 < g3Poly 3 7)).trans
        (lt_agSpectralRadius_unicyclicG2_of_g2Poly_neg (by omega) (by norm_num)
          (by norm_num [g2Poly_def])),
      (agSpectralRadius_unicyclicG2_lt_of_g2Poly_pos (by omega) (by norm_num)
        (by norm_num [g2Poly_def] : 0 < g2Poly (32 / 10) 7)).trans
        (lt_agSpectralRadius_starPlusEdgeGraph_of_t1Poly_neg (by omega) (by norm_num)
          (by norm_num [t1Poly_def]))⟩

/-! ### 5. Lemma 3.3 and Case 1 Errata Counterexample -/

/-- **Case 1 Errata Counterexample to Lemma 3.3(i) for $11 \le n \le 15$**:
For every $11 \le n \le 15$, $\rho_{ag}(G_3) < \frac{n - 1.45}{2}$ (refuting the literal lower
bound $\frac{n - 1.45}{2} < \rho_{ag}(G_3)$ stated in Lemma 3.3(i) for $11 \le n \le 15$; see
`README.md#formalization-notes`). -/
theorem errata_lemma_3_3_i_counterexample {n : ℕ} (hn11 : 11 ≤ n) (hn15 : n ≤ 15) :
    agSpectralRadius (unicyclicG3 n) < ((n : ℝ) - 1.45) / 2 := by
  interval_cases n <;>
    exact agSpectralRadius_unicyclicG3_lt_of_g3Poly_pos (by omega) (by norm_num)
      (by norm_num [g3Poly_def])

private lemma g3_lt_g1_lt_g2_of_sep {n : ℕ} (hn : 5 ≤ n) {q1 q2 : ℝ}
    (hq1 : 3 / 2 ≤ q1) (hq2 : 8 / 5 ≤ q2)
    (h3 : 0 < g3Poly q1 n) (h1a : g1Poly q1 n < 0)
    (h1b : 0 < g1Poly q2 n) (h2 : g2Poly q2 n < 0) :
    agSpectralRadius (unicyclicG3 n) < agSpectralRadius (unicyclicG1 n) ∧
      agSpectralRadius (unicyclicG1 n) < agSpectralRadius (unicyclicG2 n) :=
  ⟨(agSpectralRadius_unicyclicG3_lt_of_g3Poly_pos hn hq1 h3).trans
    (lt_agSpectralRadius_unicyclicG1_of_g1Poly_neg hn hq1 h1a),
   (agSpectralRadius_unicyclicG1_lt_of_g1Poly_pos hn (by linarith) h1b).trans
    (lt_agSpectralRadius_unicyclicG2_of_g2Poly_neg hn hq2 h2)⟩

/-- **Lemma 3.3(i) (repaired, $8 \le n \le 15$)**:
For $8 \le n \le 15$, $\frac{n - 1.65}{2} < \rho_{ag}(G_3) < \rho_{ag}(G_1) < \rho_{ag}(G_2) <
\frac{n - 1}{2}$ and $\frac{n - 1.45}{2} < \rho_{ag}(G_1)$. -/
theorem lemma_3_3_i_repaired {n : ℕ} (hn8 : 8 ≤ n) (hn15 : n ≤ 15) :
    ((n : ℝ) - 1.65) / 2 < agSpectralRadius (unicyclicG3 n) ∧
      ((n : ℝ) - 1.45) / 2 < agSpectralRadius (unicyclicG1 n) ∧
      agSpectralRadius (unicyclicG3 n) < agSpectralRadius (unicyclicG1 n) ∧
      agSpectralRadius (unicyclicG1 n) < agSpectralRadius (unicyclicG2 n) ∧
      agSpectralRadius (unicyclicG2 n) < ((n : ℝ) - 1) / 2 := by
  have hlow3 : ((n : ℝ) - 1.65) / 2 < agSpectralRadius (unicyclicG3 n) := by
    interval_cases n <;>
      exact lt_agSpectralRadius_unicyclicG3_of_g3Poly_neg (by omega) (by norm_num)
        (by norm_num [g3Poly_def])
  have hlow1 : ((n : ℝ) - 1.45) / 2 < agSpectralRadius (unicyclicG1 n) := by
    interval_cases n <;>
      exact lt_agSpectralRadius_unicyclicG1_of_g1Poly_neg (by omega) (by norm_num)
        (by norm_num [g1Poly_def])
  have hhigh2 : agSpectralRadius (unicyclicG2 n) < ((n : ℝ) - 1) / 2 := by
    interval_cases n <;>
      exact agSpectralRadius_unicyclicG2_lt_of_g2Poly_pos (by omega) (by norm_num)
        (by norm_num [g2Poly_def])
  have hmid :
      agSpectralRadius (unicyclicG3 n) < agSpectralRadius (unicyclicG1 n) ∧
        agSpectralRadius (unicyclicG1 n) < agSpectralRadius (unicyclicG2 n) := by
    interval_cases n
    · exact g3_lt_g1_lt_g2_of_sep (q1 := 3376 / 1000) (q2 := 34 / 10) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g1Poly_def])
        (by norm_num [g1Poly_def]) (by norm_num [g2Poly_def])
    · exact g3_lt_g1_lt_g2_of_sep (q1 := 383 / 100) (q2 := 387 / 100) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g1Poly_def])
        (by norm_num [g1Poly_def]) (by norm_num [g2Poly_def])
    · exact g3_lt_g1_lt_g2_of_sep (q1 := 430 / 100) (q2 := 434 / 100) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g1Poly_def])
        (by norm_num [g1Poly_def]) (by norm_num [g2Poly_def])
    · exact g3_lt_g1_lt_g2_of_sep (q1 := 478 / 100) (q2 := 482 / 100) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g1Poly_def])
        (by norm_num [g1Poly_def]) (by norm_num [g2Poly_def])
    · exact g3_lt_g1_lt_g2_of_sep (q1 := 527 / 100) (q2 := 531 / 100) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g1Poly_def])
        (by norm_num [g1Poly_def]) (by norm_num [g2Poly_def])
    · exact g3_lt_g1_lt_g2_of_sep (q1 := 576 / 100) (q2 := 5797 / 1000) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g1Poly_def])
        (by norm_num [g1Poly_def]) (by norm_num [g2Poly_def])
    · exact g3_lt_g1_lt_g2_of_sep (q1 := 625 / 100) (q2 := 6288 / 1000) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g1Poly_def])
        (by norm_num [g1Poly_def]) (by norm_num [g2Poly_def])
    · exact g3_lt_g1_lt_g2_of_sep (q1 := 675 / 100) (q2 := 6782 / 1000) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g1Poly_def])
        (by norm_num [g1Poly_def]) (by norm_num [g2Poly_def])
  exact ⟨hlow3, hlow1, hmid.1, hmid.2, hhigh2⟩

/-- **Lemma 3.3(i) (literal statement on $8 \le n \le 10$)**:
For $8 \le n \le 10$, $\frac{n - 1.45}{2} < \rho_{ag}(G_3) < \rho_{ag}(G_1) < \rho_{ag}(G_2) <
\frac{n - 1}{2}$. -/
theorem lemma_3_3_i_eight_to_ten {n : ℕ} (hn8 : 8 ≤ n) (hn10 : n ≤ 10) :
    ((n : ℝ) - 1.45) / 2 < agSpectralRadius (unicyclicG3 n) ∧
      agSpectralRadius (unicyclicG3 n) < agSpectralRadius (unicyclicG1 n) ∧
      agSpectralRadius (unicyclicG1 n) < agSpectralRadius (unicyclicG2 n) ∧
      agSpectralRadius (unicyclicG2 n) < ((n : ℝ) - 1) / 2 := by
  obtain ⟨_, _, h31, h12, h2⟩ := lemma_3_3_i_repaired hn8 (by omega)
  refine ⟨?_, h31, h12, h2⟩
  interval_cases n <;>
    exact lt_agSpectralRadius_unicyclicG3_of_g3Poly_neg (by omega) (by norm_num)
      (by norm_num [g3Poly_def])

private lemma g3_lt_g2_lt_g1_of_sep {n : ℕ} (hn : 5 ≤ n) {q1 q2 : ℝ}
    (hq1 : 8 / 5 ≤ q1) (hq2 : 8 / 5 ≤ q2)
    (h3 : 0 < g3Poly q1 n) (h2a : g2Poly q1 n < 0)
    (h2b : 0 < g2Poly q2 n) (h1 : g1Poly q2 n < 0) :
    agSpectralRadius (unicyclicG3 n) < agSpectralRadius (unicyclicG2 n) ∧
      agSpectralRadius (unicyclicG2 n) < agSpectralRadius (unicyclicG1 n) :=
  ⟨(agSpectralRadius_unicyclicG3_lt_of_g3Poly_pos hn (by linarith) h3).trans
    (lt_agSpectralRadius_unicyclicG2_of_g2Poly_neg hn hq1 h2a),
   (agSpectralRadius_unicyclicG2_lt_of_g2Poly_pos hn hq2 h2b).trans
    (lt_agSpectralRadius_unicyclicG1_of_g1Poly_neg hn (by linarith) h1)⟩

/-- **Lemma 3.3(ii) ($16 \le n \le 21$)**:
For $16 \le n \le 21$, $\frac{n - 1.65}{2} < \rho_{ag}(G_3) < \rho_{ag}(G_2) < \rho_{ag}(G_1) <
\frac{n - 1}{2}$. -/
theorem lemma_3_3_ii {n : ℕ} (hn16 : 16 ≤ n) (hn21 : n ≤ 21) :
    ((n : ℝ) - 1.65) / 2 < agSpectralRadius (unicyclicG3 n) ∧
      agSpectralRadius (unicyclicG3 n) < agSpectralRadius (unicyclicG2 n) ∧
      agSpectralRadius (unicyclicG2 n) < agSpectralRadius (unicyclicG1 n) ∧
      agSpectralRadius (unicyclicG1 n) < ((n : ℝ) - 1) / 2 := by
  have hlow3 : ((n : ℝ) - 1.65) / 2 < agSpectralRadius (unicyclicG3 n) := by
    interval_cases n <;>
      exact lt_agSpectralRadius_unicyclicG3_of_g3Poly_neg (by omega) (by norm_num)
        (by norm_num [g3Poly_def])
  have hhigh1 : agSpectralRadius (unicyclicG1 n) < ((n : ℝ) - 1) / 2 := by
    interval_cases n <;>
      exact agSpectralRadius_unicyclicG1_lt_of_g1Poly_pos (by omega) (by norm_num)
        (by norm_num [g1Poly_def])
  have hmid :
      agSpectralRadius (unicyclicG3 n) < agSpectralRadius (unicyclicG2 n) ∧
        agSpectralRadius (unicyclicG2 n) < agSpectralRadius (unicyclicG1 n) := by
    interval_cases n
    · exact g3_lt_g2_lt_g1_of_sep (q1 := 726 / 100) (q2 := 7277 / 1000) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g2Poly_def])
        (by norm_num [g2Poly_def]) (by norm_num [g1Poly_def])
    · exact g3_lt_g2_lt_g1_of_sep (q1 := 77 / 10) (q2 := 777 / 100) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g2Poly_def])
        (by norm_num [g2Poly_def]) (by norm_num [g1Poly_def])
    · exact g3_lt_g2_lt_g1_of_sep (q1 := 82 / 10) (q2 := 8265 / 1000) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g2Poly_def])
        (by norm_num [g2Poly_def]) (by norm_num [g1Poly_def])
    · exact g3_lt_g2_lt_g1_of_sep (q1 := 87 / 10) (q2 := 876 / 100) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g2Poly_def])
        (by norm_num [g2Poly_def]) (by norm_num [g1Poly_def])
    · exact g3_lt_g2_lt_g1_of_sep (q1 := 92 / 10) (q2 := 926 / 100) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g2Poly_def])
        (by norm_num [g2Poly_def]) (by norm_num [g1Poly_def])
    · exact g3_lt_g2_lt_g1_of_sep (q1 := 97 / 10) (q2 := 9753 / 1000) (by omega) (by norm_num)
        (by norm_num) (by norm_num [g3Poly_def]) (by norm_num [g2Poly_def])
        (by norm_num [g2Poly_def]) (by norm_num [g1Poly_def])
  exact ⟨hlow3, hmid.1, hmid.2, hhigh1⟩

private lemma g1Poly_eval_half_sub_one_pos {n : ℕ} (hn : 7 ≤ n) :
    0 < g1Poly (((n : ℝ) - 1) / 2) n := by
  have hm7 : (0 : ℝ) ≤ (n : ℝ) - 7 := by
    have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hId :
      g1Poly (((n : ℝ) - 1) / 2) n =
        ((n : ℝ) - 7) * ((n : ℝ) ^ 3 / 2 + (n : ℝ) ^ 2 / 2 + (n : ℝ) + 19) + 126 := by
    rw [g1Poly_def]
    ring
  rw [hId]
  positivity

private lemma g1Poly_eval_half_sub_three_halves_neg {n : ℕ} (hn : 2 ≤ n) :
    g1Poly (((n : ℝ) - 1.5) / 2) n < 0 := by
  have hm2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hId :
      g1Poly (((n : ℝ) - 1.5) / 2) n =
        -(((n : ℝ) - 2) * (3 * (n : ℝ) ^ 2 / 8 + 31 * (n : ℝ) / 8 + 155 / 32) + 33 / 4) := by
    rw [g1Poly_def]
    ring
  rw [hId]
  exact neg_neg_of_pos (by positivity)

private lemma g2Poly_eval_half_sub_three_halves_pos {n : ℕ} (hn : 22 ≤ n) :
    0 < g2Poly (((n : ℝ) - 1.5) / 2) n := by
  have hm22 : (0 : ℝ) ≤ (n : ℝ) - 22 := by
    have : (22 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hId :
      g2Poly (((n : ℝ) - 1.5) / 2) n =
        (n : ℝ) ^ 3 * ((n : ℝ) - 22) / 24 +
          (n : ℝ) * ((n : ℝ) - 22) ^ 2 / 48 +
          35 * (n : ℝ) * ((n : ℝ) - 22) / 96 +
          33 * (n : ℝ) / 192 + 23 / 32 := by
    rw [g2Poly_def]
    ring
  rw [hId]
  positivity

private lemma g2Poly_eval_half_sub_eight_fifths_neg {n : ℕ} (hn : 2 ≤ n) :
    g2Poly (((n : ℝ) - 1.6) / 2) n < 0 := by
  have hm2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hId :
      g2Poly (((n : ℝ) - 1.6) / 2) n =
        -(((n : ℝ) - 2) *
            ((n : ℝ) ^ 3 / 120 + 7 * (n : ℝ) ^ 2 / 12 +
              1477 * (n : ℝ) / 750 + 12333 / 5000) +
          961 / 300) := by
    rw [g2Poly_def]
    ring
  rw [hId]
  exact neg_neg_of_pos (by positivity)

private lemma g3Poly_eval_half_sub_eight_fifths_pos {n : ℕ} (hn : 20 ≤ n) :
    0 < g3Poly (((n : ℝ) - 1.6) / 2) n := by
  have hm20 : (0 : ℝ) ≤ (n : ℝ) - 20 := by
    have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hId :
      g3Poly (((n : ℝ) - 1.6) / 2) n =
        ((n : ℝ) - 20) *
          (3 * (n : ℝ) ^ 5 / 80 + (n : ℝ) ^ 4 / 200 +
            2393 * (n : ℝ) ^ 3 / 1000 + 483173 * (n : ℝ) ^ 2 / 10000 +
            48209439 * (n : ℝ) / 50000 + 1205181312 / 62500) +
        24103623621 / 62500 := by
    rw [g3Poly_def]
    ring
  rw [hId]
  positivity

private lemma g3Poly_eval_half_sub_seven_fourths_neg {n : ℕ} (hn : 5 ≤ n) :
    g3Poly (((n : ℝ) - 1.75) / 2) n < 0 := by
  have hm5 : (0 : ℝ) ≤ (n : ℝ) - 5 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hId :
      g3Poly (((n : ℝ) - 1.75) / 2) n =
        -(((n : ℝ) - 5) * (47 * (n : ℝ) ^ 4 / 128 + 5 * (n : ℝ) ^ 3 / 8) +
          1777 * (n : ℝ) ^ 3 / 1024 + 4115 * (n : ℝ) ^ 2 / 2048 +
          43479 * (n : ℝ) / 32768 + 3105 / 16384) := by
    rw [g3Poly_def]
    ring
  rw [hId]
  exact neg_neg_of_pos (by positivity)

/-- **Lemma 3.3(iii) ($n \ge 22$)**:
For $n \ge 22$, $\frac{n - 1.75}{2} < \rho_{ag}(G_3) < \frac{n - 1.6}{2} < \rho_{ag}(G_2) <
\frac{n - 1.5}{2} < \rho_{ag}(G_1) < \frac{n - 1}{2}$. -/
theorem lemma_3_3_iii {n : ℕ} (hn22 : 22 ≤ n) :
    ((n : ℝ) - 1.75) / 2 < agSpectralRadius (unicyclicG3 n) ∧
      agSpectralRadius (unicyclicG3 n) < ((n : ℝ) - 1.6) / 2 ∧
      ((n : ℝ) - 1.6) / 2 < agSpectralRadius (unicyclicG2 n) ∧
      agSpectralRadius (unicyclicG2 n) < ((n : ℝ) - 1.5) / 2 ∧
      ((n : ℝ) - 1.5) / 2 < agSpectralRadius (unicyclicG1 n) ∧
      agSpectralRadius (unicyclicG1 n) < ((n : ℝ) - 1) / 2 := by
  have hn5 : 5 ≤ n := by omega
  have h22 : (22 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn22
  refine ⟨lt_agSpectralRadius_unicyclicG3_of_g3Poly_neg hn5 (by linarith)
      (g3Poly_eval_half_sub_seven_fourths_neg hn5),
    agSpectralRadius_unicyclicG3_lt_of_g3Poly_pos hn5 (by linarith)
      (g3Poly_eval_half_sub_eight_fifths_pos (by omega)),
    lt_agSpectralRadius_unicyclicG2_of_g2Poly_neg hn5 (by linarith)
      (g2Poly_eval_half_sub_eight_fifths_neg (by omega)),
    agSpectralRadius_unicyclicG2_lt_of_g2Poly_pos hn5 (by linarith)
      (g2Poly_eval_half_sub_three_halves_pos hn22),
    lt_agSpectralRadius_unicyclicG1_of_g1Poly_neg hn5 (by linarith)
      (g1Poly_eval_half_sub_three_halves_neg (by omega)),
    agSpectralRadius_unicyclicG1_lt_of_g1Poly_pos hn5 (by linarith)
      (g1Poly_eval_half_sub_one_pos (by omega))⟩

/-! ### 6. Lemma 3.4 Bounds on $\rho_{ag}(S_n + e)$ -/

/-- Exact evaluation of $t_1(\rho, n)$ at $\rho = \frac{n - 1}{2}$ (§3, proof of Lemma 3.4,
p. 7). -/
theorem t1Poly_eval_half_sub_one {n : ℕ} (hn : 2 ≤ n) :
    t1Poly (((n : ℝ) - 1) / 2) n =
      (-(n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 - 9 * (n : ℝ) + 4) / (8 * ((n : ℝ) - 1)) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [t1Poly_def]
  field_simp [hn1]
  ring

/-- Exact evaluation of $t_1(\rho, n)$ at $\rho = \frac{n}{2}$ (§3, proof of Lemma 3.4, p. 7). -/
theorem t1Poly_eval_half {n : ℕ} (hn : 2 ≤ n) :
    t1Poly ((n : ℝ) / 2) n =
      ((n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2 - (n : ℝ)) / (8 * ((n : ℝ) - 1)) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [t1Poly_def]
  field_simp [hn1]
  ring

/-- For every $n \ge 5$, $\frac{n - 1}{2} < \rho_{ag}(S_n + e)$ (§3, proof of Lemma 3.4, p. 7). -/
theorem half_sub_one_lt_agSpectralRadius_starPlusEdgeGraph {n : ℕ} (hn : 5 ≤ n) :
    ((n : ℝ) - 1) / 2 < agSpectralRadius (starPlusEdgeGraph n) := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine lt_agSpectralRadius_starPlusEdgeGraph_of_t1Poly_neg (by omega) (by linarith) ?_
  rw [t1Poly_eval_half_sub_one (by omega)]
  have hnum : -(n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 - 9 * (n : ℝ) + 4 < 0 := by
    have hId :
        -(n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 - 9 * (n : ℝ) + 4 =
          -(((n : ℝ) - 2) * (n : ℝ) ^ 2 + 9 * ((n : ℝ) - 1) + 5) := by ring
    rw [hId]
    have hm2 : 0 ≤ (n : ℝ) - 2 := by linarith
    have hm1 : 0 ≤ (n : ℝ) - 1 := by linarith
    exact neg_neg_of_pos (by positivity)
  exact div_neg_of_neg_of_pos hnum (by linarith)

/-- **Lemma 3.4 (`\label{lemma 5}`, p. 7)**:
For $n \ge 8$, $\frac{n - 1}{2} < \rho_{ag}(S_n + e) < \frac{n}{2}$. -/
theorem lemma_3_4_agSpectralRadius_starPlusEdgeGraph_bounds {n : ℕ} (hn : 8 ≤ n) :
    ((n : ℝ) - 1) / 2 < agSpectralRadius (starPlusEdgeGraph n) ∧
      agSpectralRadius (starPlusEdgeGraph n) < (n : ℝ) / 2 := by
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨half_sub_one_lt_agSpectralRadius_starPlusEdgeGraph (by omega),
    agSpectralRadius_starPlusEdgeGraph_lt_of_t1Poly_pos (by omega) (by linarith) ?_⟩
  rw [t1Poly_eval_half (by omega)]
  have hnum : 0 < (n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2 - (n : ℝ) := by
    have hId :
        (n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2 - (n : ℝ) =
          (n : ℝ) * (((n : ℝ) - 8) * ((n : ℝ) + 2) + 15) := by ring
    rw [hId]
    have hm8 : 0 ≤ (n : ℝ) - 8 := by linarith
    positivity
  exact div_pos hnum (by linarith)

end Papers.arxiv_2205_04924
