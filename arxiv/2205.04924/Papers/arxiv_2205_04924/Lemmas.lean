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

import Mathlib.Tactic.IntervalCases
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Spectral Radius Comparison Lemmas and Degree-Vector Bounds for `arxiv-2205.04924`

This module formalizes Section 2 (Lemmas 2.1, 2.2, and the lower-bound half of Lemma 2.3),
the introductory upper bound of Zheng et al. (Section 1, p. 2), and Lemmas 3.1 and 3.2 from
Section 3 of Ruiling Zheng and Xian'an Jin,
*"Arithmetic-Geometric spectral radii of Unicyclic graphs"* (`arXiv:2205.04924v1`):

1. **Lemma 2.1 and Collatz–Wielandt companions**:
   - `lemma_2_1_realSpectralRadius_le_of_mulVec_le`: if $M \ge 0$, $x > 0$, $k > 0$, and
     $M x \le k x$, then $\rho(M) \le k$.
   - `realSpectralRadius_lt_of_mulVec_lt`: strict version $M x < k x \implies \rho(M) < k$.
   - `le_realSpectralRadius_of_smul_le_mulVec`: lower Collatz–Wielandt bound
     $t y \le M y \implies t \le \rho(M)$.
2. **Lemma 2.2 and $A(G) \le A_{ag}(G)$ comparisons**:
   - `lemma_2_2_realSpectralRadius_mono`: $0 \le D \le B \implies \rho(D) \le \rho(B)$.
   - `adjSpectralRadius_le_agSpectralRadius`: $\rho(A(G)) \le \rho_{ag}(G)$.
   - `adjSpectralRadius_lt_agSpectralRadius_of_exists_adj_degree_ne`: for connected $G$, any edge
     joining vertices of distinct degrees forces $\rho(A(G)) < \rho_{ag}(G)$.
3. **Cycle graph $C_n$ spectrum and Lemma 2.3 (`\label{lemma 3}`, lower bound)**:
   - `isRegularOfDegree_cycleGraph_two`, `adjSpectralRadius_cycleGraph`,
     `agSpectralRadius_cycleGraph`.
   - `IsUnicyclic.card_edgeFinset_eq_card`, `IsUnicyclic.sum_degrees_eq_two_mul_card`,
     `IsUnicyclic.one_le_degree`.
   - `lemma_2_3_two_le_adjSpectralRadius_of_isUnicyclic`,
     `IsUnicyclic.isRegularOfDegree_two_of_adjSpectralRadius_eq_two`,
     `IsUnicyclic.nonempty_iso_cycleGraph_of_isRegularOfDegree_two`,
     `lemma_2_3_adjSpectralRadius_eq_two_iff_nonempty_iso_cycleGraph`.
4. **Lemma 3.1 and introductory Zheng et al. bound (§1, p. 2)**:
   - `sqrtDegreeVec`, `agMatrix_mulVec_sqrtDegreeVec_eq`,
     `sum_neighborFinset_degree_le`, `sum_neighborFinset_degree_cast_le`,
     `lemma_3_1_agMatrix_mulVec_sqrtDegreeVec_le`, and `intro_zheng_agSpectralRadius_le`.
5. **Lemma 3.2**:
   - `lemma_3_2_i_agSpectralRadius_lt`, `lemma_3_2_i_sharper_of_nine_le`,
     `lemma_3_2_ii_agSpectralRadius_lt`, and `lemma_3_2_iii_agSpectralRadius_lt`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04924

open SimpleGraph

/-! ### 1. Lemma 2.1 and Collatz–Wielandt Companions -/

section Lemma2_1

variable {V : Type*} [Fintype V]

/-- **Lemma 2.1** (`\label{lemma 1}`, §2, p. 2): if $M$ is an entrywise nonnegative real square
matrix, $x$ is a strictly positive vector, and $k > 0$ satisfies $M x \le k x$, then
$\rho(M) \le k$. -/
theorem lemma_2_1_realSpectralRadius_le_of_mulVec_le {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {x : V → ℝ} (hx : ∀ i, 0 < x i) {k : ℝ} (hk : 0 < k)
    (hMx : ∀ i, (M *ᵥ x) i ≤ k * x i) :
    M.realSpectralRadius ≤ k := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Matrix.realSpectralRadius_isEmpty]
    exact hk.le
  · obtain ⟨r, hr0, hρ, v, hv, hv0, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hM
    have hr : M.realSpectralRadius = r := by
      rw [Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ (M.map (↑) : Matrix V V ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    rw [hr]
    exact Matrix.le_of_smul_le_mulVec hM hx hMx hv hv0 hMv.ge

/-- Strict Collatz–Wielandt upper bound accompanying Lemma 2.1: on a nonempty finite index type,
if $M \ge 0$, $x > 0$, and $(M x)_i < k x_i$ for all $i$, then $\rho(M) < k$. -/
theorem realSpectralRadius_lt_of_mulVec_lt [Nonempty V] {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {x : V → ℝ} (hx : ∀ i, 0 < x i) {k : ℝ}
    (hMx : ∀ i, (M *ᵥ x) i < k * x i) :
    M.realSpectralRadius < k := by
  let k' : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (M *ᵥ x) i / x i
  have hk'_nonneg : 0 ≤ k' := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hMx0 : 0 ≤ (M *ᵥ x) i₀ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i₀ j) (hx j).le
    exact (div_nonneg hMx0 (hx i₀).le).trans
      (Finset.le_sup' (fun i ↦ (M *ᵥ x) i / x i) (Finset.mem_univ i₀))
  have hk'_lt : k' < k := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact (div_lt_iff₀ (hx i)).mpr (hMx i)
  have hmid_pos : 0 < (k' + k) / 2 := by linarith
  have hmid_lt : (k' + k) / 2 < k := by linarith
  have hle : M.realSpectralRadius ≤ (k' + k) / 2 := by
    refine lemma_2_1_realSpectralRadius_le_of_mulVec_le hM hx hmid_pos fun i ↦ ?_
    have hi : (M *ᵥ x) i / x i ≤ k' :=
      Finset.le_sup' (fun j ↦ (M *ᵥ x) j / x j) (Finset.mem_univ i)
    have hi' : (M *ᵥ x) i ≤ k' * x i := (div_le_iff₀ (hx i)).mp hi
    nlinarith [hx i]
  exact hle.trans_lt hmid_lt

/-- Lower Collatz–Wielandt bound for `Matrix.realSpectralRadius`: if $M \ge 0$ and $y \ge 0$ is a
nonzero vector satisfying $t y \le M y$, then $t \le \rho(M)$. -/
theorem le_realSpectralRadius_of_smul_le_mulVec {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) (hy0 : y ≠ 0) {t : ℝ}
    (ht : ∀ i, t * y i ≤ (M *ᵥ y) i) :
    t ≤ M.realSpectralRadius := by
  have hof : ENNReal.ofReal t ≤ spectralRadius ℂ (M.map (↑) : Matrix V V ℂ) :=
    Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hM hy hy0 ht
  have hρ :
      spectralRadius ℂ (M.map (↑) : Matrix V V ℂ) = ENNReal.ofReal M.realSpectralRadius :=
    M.ofReal_realSpectralRadius_eq.symm
  rw [hρ] at hof
  exact (ENNReal.ofReal_le_ofReal_iff M.realSpectralRadius_nonneg).mp hof

end Lemma2_1

/-! ### 2. Lemma 2.2 and Adjacency vs. Arithmetic-Geometric Spectral Radius -/

section Lemma2_2

variable {V : Type*} [Fintype V]

/-- **Lemma 2.2** (`\label{lemma 2}`, §2, p. 2): if $B$ and $D$ are nonnegative real square
matrices with $0 \le D \le B$ entrywise, then $\rho(D) \le \rho(B)$. -/
theorem lemma_2_2_realSpectralRadius_mono {B D : Matrix V V ℝ}
    (hD : ∀ i j, 0 ≤ D i j) (hBD : ∀ i j, D i j ≤ B i j) :
    D.realSpectralRadius ≤ B.realSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hD i j).trans (hBD i j)
    obtain ⟨r, hr0, hρ, v, hv, hv0, hDv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hD
    have hr : D.realSpectralRadius = r := by
      rw [Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ (D.map (↑) : Matrix V V ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    rw [hr]
    refine le_realSpectralRadius_of_smul_le_mulVec hB hv hv0 fun i ↦ ?_
    have hDi : r * v i = (D *ᵥ v) i := by
      simpa using (congrFun hDv i).symm
    rw [hDi]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hBD i j) (hv j)

/-- For every finite simple graph $G$, $\rho(A(G)) \le \rho_{ag}(G)$ (§3, p. 8). -/
theorem adjSpectralRadius_le_agSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ agSpectralRadius G := by
  rw [adjSpectralRadius_def, agSpectralRadius_def]
  refine lemma_2_2_realSpectralRadius_mono (fun i j ↦ ?_) (adjMatrix_le_agMatrix G)
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

/-- If a connected graph $G$ has an edge $u v$ whose endpoints have distinct degrees, then
$\rho(A(G)) < \rho_{ag}(G)$ (§3, proof of Theorem 3.1, p. 8). -/
theorem adjSpectralRadius_lt_agSpectralRadius_of_exists_adj_degree_ne {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} (huv : G.Adj u v)
    (hdeg : G.degree u ≠ G.degree v) :
    G.adjSpectralRadius < agSpectralRadius G := by
  obtain ⟨w, hw_pos, -, hAw⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨z, hz_pos, hAgz⟩ := Connected.exists_pos_eigenvector_agMatrix hG
  have hdu : 0 < (G.degree u : ℝ) := by
    rw [Nat.cast_pos, ← G.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  have hdv : 0 < (G.degree v : ℝ) := by
    rw [Nat.cast_pos, ← G.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
  have hstrict_entry : G.adjMatrix ℝ u v < agMatrix G u v := by
    have hle : 1 ≤ agWeight (G.degree u : ℝ) (G.degree v : ℝ) := one_le_agWeight hdu hdv
    have hne : agWeight (G.degree u : ℝ) (G.degree v : ℝ) ≠ 1 := by
      rw [ne_eq, agWeight_eq_one_iff hdu hdv, Nat.cast_inj]
      exact hdeg
    have hlt : 1 < agWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
      lt_of_le_of_ne hle (Ne.symm hne)
    simp only [agMatrix_def, weightedAdjMatrix_apply, adjMatrix_apply, huv, ↓reduceIte]
    exact hlt
  have hrow_le : ∀ x : V, (G.adjMatrix ℝ *ᵥ w) x ≤ (agMatrix G *ᵥ w) x := fun x ↦
    Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_right (adjMatrix_le_agMatrix G x y) (hw_pos y).le
  have hrow_lt : (G.adjMatrix ℝ *ᵥ w) u < (agMatrix G *ᵥ w) u := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_lt_sum
      (fun y _ ↦ mul_le_mul_of_nonneg_right (adjMatrix_le_agMatrix G u y) (hw_pos y).le)
      ⟨v, Finset.mem_univ v, mul_lt_mul_of_pos_right hstrict_entry (hw_pos v)⟩
  have hdot_lt : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) < z ⬝ᵥ (agMatrix G *ᵥ w) := by
    simp only [dotProduct]
    refine Finset.sum_lt_sum
      (fun x _ ↦ mul_le_mul_of_nonneg_left (hrow_le x) (hz_pos x).le)
      ⟨u, Finset.mem_univ u, mul_lt_mul_of_pos_left hrow_lt (hz_pos u)⟩
  have hL : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = G.adjSpectralRadius * (z ⬝ᵥ w) := by
    rw [hAw, dotProduct_smul, smul_eq_mul]
  have hR : z ⬝ᵥ (agMatrix G *ᵥ w) = agSpectralRadius G * (z ⬝ᵥ w) := by
    rw [(isSymm_agMatrix G).dotProduct_mulVec_comm, hAgz, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w z]
  have hzw_pos : 0 < z ⬝ᵥ w :=
    Finset.sum_pos (fun x _ ↦ mul_pos (hz_pos x) (hw_pos x)) ⟨u, Finset.mem_univ u⟩
  rw [hL, hR] at hdot_lt
  exact lt_of_mul_lt_mul_right hdot_lt hzw_pos.le

end Lemma2_2

/-! ### 3. Cycle Graph $C_n$ Spectrum and Lemma 2.3 (`\label{lemma 3}`, Lower Bound) -/

section Lemma2_3

/-- For $n \ge 3$, the cycle graph $C_n$ is $2$-regular. -/
theorem isRegularOfDegree_cycleGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  intro v
  exact cycleGraph_degree_three_le

/-- For $n \ge 3$, the adjacency spectral radius of $C_n$ equals $2$ (§2, Lemma 2.3, p. 2). -/
theorem adjSpectralRadius_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).adjSpectralRadius = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnn : ∀ i j : Fin n, 0 ≤ (cycleGraph n).adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  let v : Fin n → ℝ := Function.const (Fin n) 1
  have hv : ∀ i : Fin n, 0 < v i := fun _ ↦ zero_lt_one
  have hAv : (cycleGraph n).adjMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
    ext i
    have hdeg := isRegularOfDegree_cycleGraph_two hn i
    simp [v, hdeg]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn hv hAv

/-- For $n \ge 3$, the arithmetic-geometric spectral radius of $C_n$ equals $2$ (§3, p. 8). -/
theorem agSpectralRadius_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    agSpectralRadius (cycleGraph n) = 2 := by
  rw [agSpectralRadius_def,
    agMatrix_eq_adjMatrix_of_isRegularOfDegree (cycleGraph n)
      (isRegularOfDegree_cycleGraph_two hn) (by omega),
    ← adjSpectralRadius_def, adjSpectralRadius_cycleGraph hn]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A unicyclic graph has as many edges as vertices: $|E(G)| = |V(G)|$. -/
theorem IsUnicyclic.card_edgeFinset_eq_card (hG : G.IsUnicyclic) :
    G.edgeFinset.card = Fintype.card V :=
  hG.2

/-- In a unicyclic graph $G$, the sum of vertex degrees equals $2 |V(G)|$. -/
theorem IsUnicyclic.sum_degrees_eq_two_mul_card (hG : G.IsUnicyclic) :
    ∑ v : V, G.degree v = 2 * Fintype.card V := by
  rw [G.sum_degrees_eq_twice_card_edges, IsUnicyclic.card_edgeFinset_eq_card hG]

/-- In a unicyclic graph on at least $2$ vertices, every vertex has degree at least $1$. -/
theorem IsUnicyclic.one_le_degree (hG : G.IsUnicyclic) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.1 v w
  cases p with
  | nil => exact False.elim (hvw rfl)
  | @cons _ u _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

private lemma ones_dotProduct_adjMatrix_mulVec_ones (hG : G.IsUnicyclic) :
    Function.const V (1 : ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ)) =
      2 * (Function.const V (1 : ℝ) ⬝ᵥ Function.const V (1 : ℝ)) := by
  have h1 : Function.const V (1 : ℝ) ⬝ᵥ Function.const V (1 : ℝ) = (Fintype.card V : ℝ) := by
    simp
  have h2 :
      Function.const V (1 : ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ)) =
        ∑ v : V, (G.degree v : ℝ) := by
    simp [dotProduct]
  have h3 : (∑ v : V, (G.degree v : ℝ)) = 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast IsUnicyclic.sum_degrees_eq_two_mul_card hG
  rw [h1, h2, h3]

/-- **Lemma 2.3 (lower bound)** (`\label{lemma 3}`, §2, p. 2): if $G$ is a unicyclic graph of
order $n \ge 3$, then $2 \le \rho(A(G))$. -/
theorem lemma_2_3_two_le_adjSpectralRadius_of_isUnicyclic (hG : G.IsUnicyclic)
    (hn : 3 ≤ Fintype.card V) :
    2 ≤ G.adjSpectralRadius := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let c : V → ℝ := Function.const V 1
  have hc : c ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v₀, one_ne_zero⟩
  exact G.le_adjSpectralRadius_of_dotProduct_mulVec hc
    (le_of_eq (ones_dotProduct_adjMatrix_mulVec_ones hG).symm)

/-- If a unicyclic graph $G$ of order $n \ge 3$ has $\rho(A(G)) = 2$, then $G$ is $2$-regular. -/
theorem IsUnicyclic.isRegularOfDegree_two_of_adjSpectralRadius_eq_two (hG : G.IsUnicyclic)
    (hn : 3 ≤ Fintype.card V) (hρ : G.adjSpectralRadius = 2) :
    G.IsRegularOfDegree 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let c : V → ℝ := Function.const V 1
  have hmax : (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue = 2 := by
    rw [← G.adjSpectralRadius_eq_maxEigenvalue, hρ]
  have hray :
      c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (c ⬝ᵥ c) := by
    rw [hmax]
    exact ones_dotProduct_adjMatrix_mulVec_ones hG
  have heig : G.adjMatrix ℝ *ᵥ c = (2 : ℝ) • c := by
    rw [← hmax]
    exact (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hray
  intro v
  have hv := congrFun heig v
  simp only [c, adjMatrix_mulVec_const_apply, Function.const_apply, mul_one, Pi.smul_apply,
    smul_eq_mul] at hv
  exact_mod_cast hv

private lemma copy_cycleGraph_neighborFinset_eq {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree 2)
    (f : Copy (cycleGraph k) G) (i : Fin k) :
    Finset.map f.toEmbedding ((cycleGraph k).neighborFinset i) = G.neighborFinset (f i) := by
  refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
  · rw [Finset.mem_map] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    exact (G.mem_neighborFinset (f i) (f j)).mpr
      (f.toHom.map_adj (((cycleGraph k).mem_neighborFinset i j).mp hj))
  · rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      hreg (f i), isRegularOfDegree_cycleGraph_two hk i]

private lemma mem_range_copy_cycleGraph_of_walk {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree 2)
    (f : Copy (cycleGraph k) G) :
    ∀ {x y : V}, G.Walk x y → x ∈ Set.range f → y ∈ Set.range f
  | _, _, .nil, hx => hx
  | _, _, @Walk.cons _ _ _ w _ hadj p, ⟨i, hi⟩ => by
    subst hi
    have hmem : w ∈ Finset.map f.toEmbedding ((cycleGraph k).neighborFinset i) := by
      rw [copy_cycleGraph_neighborFinset_eq hk hreg f i, G.mem_neighborFinset]
      exact hadj
    rw [Finset.mem_map] at hmem
    obtain ⟨j, -, hj⟩ := hmem
    exact mem_range_copy_cycleGraph_of_walk hk hreg f p ⟨j, hj⟩

/-- Any $2$-regular unicyclic graph of order $n \ge 3$ is isomorphic to the cycle graph $C_n$. -/
theorem IsUnicyclic.nonempty_iso_cycleGraph_of_isRegularOfDegree_two (hG : G.IsUnicyclic)
    (hn : 3 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hCyc := hG.not_isAcyclic
  rw [isAcyclic_iff_forall_not_isCycle] at hCyc
  push Not at hCyc
  obtain ⟨u, p, hp⟩ := hCyc
  let k := p.length
  have hk : 3 ≤ k := hp.three_le_length
  obtain ⟨f⟩ : cycleGraph k ⊑ G :=
    (cycleGraph_isContained_iff (by omega : 2 < k)).mpr ⟨u, p, hp, rfl⟩
  have hsurj : Function.Surjective f := fun v ↦ by
    let i₀ : Fin k := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) hk⟩
    obtain ⟨q⟩ := hG.1 (f i₀) v
    exact mem_range_copy_cycleGraph_of_walk hk hreg f q ⟨i₀, rfl⟩
  have hbij : Function.Bijective f := ⟨f.injective, hsurj⟩
  have hk_eq : k = Fintype.card V := by
    have hcard := Fintype.card_of_bijective hbij
    rwa [Fintype.card_fin] at hcard
  have hk' : 3 ≤ k := hk_eq.symm ▸ hn
  have hadj_iff : ∀ i j : Fin k, G.Adj (f i) (f j) ↔ (cycleGraph k).Adj i j := fun i j ↦ by
    rw [← G.mem_neighborFinset, ← copy_cycleGraph_neighborFinset_eq hk' hreg f i]
    change f.toEmbedding j ∈ Finset.map f.toEmbedding ((cycleGraph k).neighborFinset i) ↔ _
    rw [Finset.mem_map' f.toEmbedding, (cycleGraph k).mem_neighborFinset]
  let e : cycleGraph k ≃g G :=
    { Equiv.ofBijective f hbij with
      map_rel_iff' := fun {i j} ↦ hadj_iff i j }
  exact ⟨hk_eq ▸ e.symm⟩

/-- **Lemma 2.3 (lower-bound equality characterization)** (`\label{lemma 3}`, §2, p. 2): for any
unicyclic graph $G$ of order $n \ge 3$, $\rho(A(G)) = 2$ if and only if $G \cong C_n$. -/
theorem lemma_2_3_adjSpectralRadius_eq_two_iff_nonempty_iso_cycleGraph (hG : G.IsUnicyclic)
    (hn : 3 ≤ Fintype.card V) :
    G.adjSpectralRadius = 2 ↔ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  refine ⟨fun hρ ↦ IsUnicyclic.nonempty_iso_cycleGraph_of_isRegularOfDegree_two hG hn
    (IsUnicyclic.isRegularOfDegree_two_of_adjSpectralRadius_eq_two hG hn hρ), ?_⟩
  rintro ⟨e⟩
  rw [e.adjSpectralRadius_eq, adjSpectralRadius_cycleGraph hn]

end Lemma2_3

/-! ### 4. Lemma 3.1 and Introductory Zheng et al. Bound (§1, p. 2) -/

section Lemma3_1

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The square-root degree vector $X = (\sqrt{d_v})_{v \in V(G)}$ used in Lemmas 3.1 and 3.2
(§3, p. 3). -/
noncomputable def sqrtDegreeVec : V → ℝ :=
  fun v ↦ Real.sqrt (G.degree v : ℝ)

theorem sqrtDegreeVec_def : sqrtDegreeVec G = fun v ↦ Real.sqrt (G.degree v : ℝ) := by rfl

@[simp]
theorem sqrtDegreeVec_apply (v : V) :
    sqrtDegreeVec G v = Real.sqrt (G.degree v : ℝ) := by rfl

/-- Exact row expansion of $A_{ag}(G) X$ on the square-root degree vector $X$ (§3, proof of
Lemma 3.1, lines 208–212):
$$(A_{ag}(G) X)_v = \frac{d_v \sqrt{d_v}}{2} + \frac{\sum_{u \in N_G(v)} d_u}{2\sqrt{d_v}}.$$ -/
theorem agMatrix_mulVec_sqrtDegreeVec_eq (hdeg : ∀ v : V, 1 ≤ G.degree v) (v : V) :
    (agMatrix G *ᵥ sqrtDegreeVec G) v =
      ((G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ)) / 2 +
        (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (2 * Real.sqrt (G.degree v : ℝ)) := by
  have hdv : 0 < (G.degree v : ℝ) := Nat.cast_pos.mpr (hdeg v)
  have hsqv : 0 < Real.sqrt (G.degree v : ℝ) := Real.sqrt_pos.mpr hdv
  simp only [Matrix.mulVec, dotProduct, agMatrix_apply, sqrtDegreeVec_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilt : Finset.filter (G.Adj v) Finset.univ = G.neighborFinset v := by
    ext u
    simp [G.mem_neighborFinset]
  rw [hfilt]
  have hcongr :
      ∑ u ∈ G.neighborFinset v,
          ((G.degree v : ℝ) + (G.degree u : ℝ)) /
            (2 * Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ))) *
            Real.sqrt (G.degree u : ℝ) =
        ∑ u ∈ G.neighborFinset v,
          (Real.sqrt (G.degree v : ℝ) / 2 +
            (G.degree u : ℝ) / (2 * Real.sqrt (G.degree v : ℝ))) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdu : 0 < (G.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
    have hsqu : Real.sqrt (G.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
    rw [Real.sqrt_mul hdv.le]
    have hsqv_ne : Real.sqrt (G.degree v : ℝ) ≠ 0 := hsqv.ne'
    have hprod : Real.sqrt (G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ) = (G.degree v : ℝ) :=
      Real.mul_self_sqrt hdv.le
    field_simp [hsqu, hsqv_ne]
    nlinarith [hprod]
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul, mul_div_assoc, ← Finset.sum_div]

/-- In any finite simple graph $G$ without isolated vertices ($\deg u \ge 1$ for all $u$), the sum
of neighbor degrees of any vertex $v$ satisfies
$\sum_{u \in N_G(v)} d_u \le 2 |E(G)| + 1 - |V(G)|$ (§3, proof of Lemma 3.1, lines 216–221). -/
theorem sum_neighborFinset_degree_le (hdeg : ∀ v : V, 1 ≤ G.degree v) (v : V) :
    ∑ u ∈ G.neighborFinset v, G.degree u ≤ 2 * G.edgeFinset.card + 1 - Fintype.card V := by
  classical
  let S : Finset V := insert v (G.neighborFinset v)
  have hv_notMem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have hS_card : S.card = G.degree v + 1 := by
    rw [ Finset.card_insert_of_notMem hv_notMem, G.card_neighborFinset_eq_degree]
  have hS_sum : ∑ u ∈ S, G.degree u = G.degree v + ∑ u ∈ G.neighborFinset v, G.degree u :=
    Finset.sum_insert hv_notMem
  have hSc_card : Sᶜ.card = Fintype.card V - (G.degree v + 1) := by
    rw [Finset.card_compl, hS_card]
  have hSc_sum : Sᶜ.card ≤ ∑ u ∈ Sᶜ, G.degree u := by
    simpa using Finset.card_nsmul_le_sum Sᶜ (fun u ↦ G.degree u) 1 (fun u _ ↦ hdeg u)
  have htot : (∑ u ∈ S, G.degree u) + (∑ u ∈ Sᶜ, G.degree u) = 2 * G.edgeFinset.card := by
    rw [Finset.sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges]
  have hle_card : G.degree v + 1 ≤ Fintype.card V := by
    rw [← hS_card]
    exact Finset.card_le_univ S
  omega

/-- Real-cast version of `sum_neighborFinset_degree_le`:
$\sum_{u \in N_G(v)} d_u \le 2m - n + 1$ (§3, proof of Lemma 3.1, lines 216–221). -/
theorem sum_neighborFinset_degree_cast_le (hdeg : ∀ v : V, 1 ≤ G.degree v) (v : V) :
    (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤
      2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1 := by
  have hnat := sum_neighborFinset_degree_le G hdeg v
  have hle_card : G.degree v + 1 ≤ Fintype.card V :=
    Nat.succ_le_of_lt (G.degree_lt_card_verts v)
  have hcard_le : Fintype.card V ≤ 2 * G.edgeFinset.card + 1 := by
    have hsum : Fintype.card V ≤ ∑ u : V, G.degree u := by
      simpa using Finset.card_nsmul_le_sum Finset.univ (fun u ↦ G.degree u) 1 (fun u _ ↦ hdeg u)
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    omega
  have hadd : (∑ u ∈ G.neighborFinset v, G.degree u) + Fintype.card V ≤
      2 * G.edgeFinset.card + 1 := by omega
  have hcast : ((∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) + (Fintype.card V : ℝ)) ≤
      2 * (G.edgeFinset.card : ℝ) + 1 := by
    exact_mod_cast hadd
  linarith

/-- **Lemma 3.1** (`\label{lemma 4}`, §3, p. 3): for any graph $G$ of order $n$ and size $m$
without isolated vertices and any vertex $v \in V(G)$,
$$(A_{ag}(G) X)_v \le \frac{d_v^2 + 2m - n + 1}{2\sqrt{d_v}}.$$ -/
theorem lemma_3_1_agMatrix_mulVec_sqrtDegreeVec_le (hdeg : ∀ v : V, 1 ≤ G.degree v) (v : V) :
    (agMatrix G *ᵥ sqrtDegreeVec G) v ≤
      ((G.degree v : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) /
        (2 * Real.sqrt (G.degree v : ℝ)) := by
  have hdv : 0 < (G.degree v : ℝ) := Nat.cast_pos.mpr (hdeg v)
  have hsqv : 0 < Real.sqrt (G.degree v : ℝ) := Real.sqrt_pos.mpr hdv
  have hprod : Real.sqrt (G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ) = (G.degree v : ℝ) :=
    Real.mul_self_sqrt hdv.le
  have hfirst :
      ((G.degree v : ℝ) * Real.sqrt (G.degree v : ℝ)) / 2 =
        (G.degree v : ℝ) ^ 2 / (2 * Real.sqrt (G.degree v : ℝ)) := by
    have hne : Real.sqrt (G.degree v : ℝ) ≠ 0 := hsqv.ne'
    field_simp [hne]
    nlinarith [hprod]
  rw [agMatrix_mulVec_sqrtDegreeVec_eq G hdeg v, hfirst, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [sum_neighborFinset_degree_cast_le G hdeg v]

private lemma agMatrix_entry_le_half_sqrt_add_inv_sqrt (hn : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) (u v : V) :
    agMatrix G u v ≤
      (1 / 2 : ℝ) * (Real.sqrt ((Fintype.card V : ℝ) - 1) +
        1 / Real.sqrt ((Fintype.card V : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  let c : ℝ := Real.sqrt ((Fintype.card V : ℝ) - 1)
  have hc1 : 1 ≤ c := by
    simpa [c] using Real.sqrt_le_sqrt hn1
  have hc_pos : 0 < c := by linarith
  by_cases hadj : G.Adj u v
  · simp only [agMatrix_apply, hadj, ↓reduceIte]
    let a : ℝ := Real.sqrt (G.degree u : ℝ)
    let b : ℝ := Real.sqrt (G.degree v : ℝ)
    have ha1 : 1 ≤ a := by
      have : (1 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdeg u
      simpa [a] using Real.sqrt_le_sqrt this
    have hb1 : 1 ≤ b := by
      have : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdeg v
      simpa [b] using Real.sqrt_le_sqrt this
    have hac : a ≤ c := by
      have hlt : G.degree u ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
      have hcast : (G.degree u : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
        exact_mod_cast hlt
      exact Real.sqrt_le_sqrt hcast
    have hbc : b ≤ c := by
      have hlt : G.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
      have hcast : (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
        exact_mod_cast hlt
      exact Real.sqrt_le_sqrt hcast
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have ha_sq : a * a = (G.degree u : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hb_sq : b * b = (G.degree v : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hab_sqrt : Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) = a * b :=
      Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [hab_sqrt]
    have hfac : 0 ≤ (c * b - a) * (c * a - b) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    rw [div_le_iff₀ (by positivity)]
    have hkey : ((G.degree u : ℝ) + (G.degree v : ℝ)) * c ≤ (c * c + 1) * (a * b) := by
      nlinarith [hfac, ha_sq, hb_sq]
    have hdiv :
        (1 / 2 : ℝ) * (c + 1 / c) * (2 * (a * b)) = ((c * c + 1) * (a * b)) / c := by
      field_simp [hc_pos.ne']
    change (G.degree u : ℝ) + (G.degree v : ℝ) ≤ (1 / 2 : ℝ) * (c + 1 / c) * (2 * (a * b))
    rw [hdiv, le_div_iff₀ hc_pos]
    exact hkey
  · simp only [agMatrix_apply, hadj, ↓reduceIte]
    positivity

/-- Upper bound of Zheng et al. (Section 1 display inequality, p. 2, line 157): for any graph $G$
of order $n \ge 2$ and size $m$ without isolated vertices,
$$\rho_{ag}(G) \le \frac{1}{2}\left(\sqrt{n - 1} + \frac{1}{\sqrt{n - 1}}\right)
  \sqrt{2m - n + 1}.$$ -/
theorem intro_zheng_agSpectralRadius_le (hn : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    agSpectralRadius G ≤
      (1 / 2 : ℝ) * (Real.sqrt ((Fintype.card V : ℝ) - 1) +
        1 / Real.sqrt ((Fintype.card V : ℝ) - 1)) *
        Real.sqrt (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let K : ℝ :=
    (1 / 2 : ℝ) * (Real.sqrt ((Fintype.card V : ℝ) - 1) +
      1 / Real.sqrt ((Fintype.card V : ℝ) - 1))
  have hK_nonneg : 0 ≤ K := by
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      linarith
    positivity
  obtain ⟨r, hr0, hρ, w, hw, hw_ne, hAw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (agMatrix_entry_nonneg G)
  have hr_eq : agSpectralRadius G = r := by
    rw [agSpectralRadius_def, Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ ((agMatrix G).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hrow_sq : ∀ i : V,
      (r * w i) ^ 2 ≤ K ^ 2 * (G.degree i : ℝ) * ∑ j ∈ G.neighborFinset i, w j ^ 2 := fun i ↦ by
    have hri : r * w i = ∑ j : V, agMatrix G i j * w j := by
      simpa [Matrix.mulVec, dotProduct] using (congrFun hAw i).symm
    have hsupp :
        ∑ j : V, agMatrix G i j * w j = ∑ j ∈ G.neighborFinset i, agMatrix G i j * w j := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
      intro j _ hj
      have hna : ¬ G.Adj i j := by rwa [G.mem_neighborFinset] at hj
      simp [agMatrix_apply, hna]
    have hle_K :
        r * w i ≤ K * ∑ j ∈ G.neighborFinset i, w j := by
      rw [hri, hsupp, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (agMatrix_entry_le_half_sqrt_add_inv_sqrt G hn hdeg i j) (hw j)
    have hrw_nonneg : 0 ≤ r * w i := mul_nonneg hr0 (hw i)
    have hsq1 : (r * w i) ^ 2 ≤ K ^ 2 * (∑ j ∈ G.neighborFinset i, w j) ^ 2 := by
      have := mul_le_mul hle_K hle_K hrw_nonneg
        (mul_nonneg hK_nonneg (Finset.sum_nonneg fun j _ ↦ hw j))
      linarith
    have hcs :
        (∑ j ∈ G.neighborFinset i, w j) ^ 2 ≤
          (G.degree i : ℝ) * ∑ j ∈ G.neighborFinset i, w j ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (G.neighborFinset i) (fun _ ↦ (1 : ℝ)) w
      simpa [G.card_neighborFinset_eq_degree] using h
    nlinarith
  have hsum_sq :
      r ^ 2 * (∑ i : V, w i ^ 2) ≤
        K ^ 2 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) *
          (∑ i : V, w i ^ 2) := by
    have h1 :
        r ^ 2 * (∑ i : V, w i ^ 2) = ∑ i : V, (r * w i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 :
        ∑ i : V, (r * w i) ^ 2 ≤
          ∑ i : V, K ^ 2 * (G.degree i : ℝ) * ∑ j ∈ G.neighborFinset i, w j ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hrow_sq i
    have hswap :
        (∑ i : V, K ^ 2 * (G.degree i : ℝ) * ∑ j ∈ G.neighborFinset i, w j ^ 2) =
          ∑ j : V, K ^ 2 * w j ^ 2 * ∑ i ∈ G.neighborFinset j, (G.degree i : ℝ) := by
      have hto_ite : ∀ x : V,
          K ^ 2 * (G.degree x : ℝ) * (∑ y ∈ G.neighborFinset x, w y ^ 2) =
            ∑ y : V, if G.Adj x y then K ^ 2 * (G.degree x : ℝ) * w y ^ 2 else 0 := fun x ↦ by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        ext y
        simp [G.mem_neighborFinset]
      have hfrom_ite : ∀ y : V,
          K ^ 2 * w y ^ 2 * (∑ x ∈ G.neighborFinset y, (G.degree x : ℝ)) =
            ∑ x : V, if G.Adj x y then K ^ 2 * (G.degree x : ℝ) * w y ^ 2 else 0 := fun y ↦ by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hf : Finset.filter (G.Adj · y) Finset.univ = G.neighborFinset y := by
          ext x
          simp [G.mem_neighborFinset, adj_comm]
        rw [hf]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      simp_rw [hto_ite, hfrom_ite]
      exact Finset.sum_comm
    have h3 :
        (∑ j : V, K ^ 2 * w j ^ 2 * ∑ i ∈ G.neighborFinset j, (G.degree i : ℝ)) ≤
          K ^ 2 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) *
            (∑ j : V, w j ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdeg_j := sum_neighborFinset_degree_cast_le G hdeg j
      have hKw : 0 ≤ K ^ 2 * w j ^ 2 := by positivity
      nlinarith
    linarith
  have hw_sq_pos : 0 < ∑ i : V, w i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hr_sq_le :
      r ^ 2 ≤ K ^ 2 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) :=
    le_of_mul_le_mul_right hsum_sq hw_sq_pos
  have h2m_nonneg : 0 ≤ 2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsum0 : 0 ≤ ∑ u ∈ G.neighborFinset v₀, (G.degree u : ℝ) :=
      Finset.sum_nonneg fun u _ ↦ Nat.cast_nonneg _
    exact hsum0.trans (sum_neighborFinset_degree_cast_le G hdeg v₀)
  rw [hr_eq]
  have htarget :
      r ^ 2 ≤ (K * Real.sqrt (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h2m_nonneg]
    exact hr_sq_le
  exact le_of_sq_le_sq htarget (mul_nonneg hK_nonneg (Real.sqrt_nonneg _))

end Lemma3_1

/-! ### 5. Lemma 3.2 (`\label{lemma 7}`, §3, pp. 3–4) -/

section Lemma3_2

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma agSpectralRadius_lt_of_isUnicyclic_of_maxDegree_le (hG : G.IsUnicyclic)
    (hn : 8 ≤ Fintype.card V) {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) {c : ℝ}
    (h1 : (1 + (Δ : ℝ)) / 2 < ((Fintype.card V : ℝ) - c) / 2)
    (hf2 : (2 : ℝ) ^ 2 - ((Fintype.card V : ℝ) - c) * 2 + (Fintype.card V : ℝ) + 1 < 0)
    (hfΔ : (Δ : ℝ) ^ 2 - ((Fintype.card V : ℝ) - c) * (Δ : ℝ) + (Fintype.card V : ℝ) + 1 < 0) :
    agSpectralRadius G < ((Fintype.card V : ℝ) - c) / 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg : ∀ v : V, 1 ≤ G.degree v := IsUnicyclic.one_le_degree hG (by omega)
  have hx_pos : ∀ v : V, 0 < sqrtDegreeVec G v := fun v ↦
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))
  rw [agSpectralRadius_def]
  refine realSpectralRadius_lt_of_mulVec_lt (agMatrix_entry_nonneg G) hx_pos fun v ↦ ?_
  let d : ℕ := G.degree v
  have hd_le_Δ : d ≤ Δ := (G.degree_le_maxDegree v).trans hΔ
  have hd_ge_1 : 1 ≤ d := hdeg v
  by_cases hd1 : d = 1
  · have hdeg_v : G.degree v = 1 := hd1
    have hsum_le : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ (Δ : ℝ) := by
      have hnat : ∑ u ∈ G.neighborFinset v, G.degree u ≤ Δ := by
        calc
          ∑ u ∈ G.neighborFinset v, G.degree u
              ≤ (G.neighborFinset v).card • Δ :=
            Finset.sum_le_card_nsmul _ _ _ fun u _ ↦ (G.degree_le_maxDegree u).trans hΔ
          _ = Δ := by
            rw [G.card_neighborFinset_eq_degree, hdeg_v, one_nsmul]
      exact_mod_cast hnat
    rw [agMatrix_mulVec_sqrtDegreeVec_eq G hdeg v, sqrtDegreeVec_apply, hdeg_v, Nat.cast_one,
      Real.sqrt_one, mul_one, mul_one]
    linarith
  · have hd2 : 2 ≤ d := by omega
    have hx2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hxΔ : (d : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hd_le_Δ
    have hfd_lt :
        (d : ℝ) ^ 2 - ((Fintype.card V : ℝ) - c) * (d : ℝ) + (Fintype.card V : ℝ) + 1 < 0 := by
      rcases le_or_gt ((d : ℝ) + 2 - ((Fintype.card V : ℝ) - c)) 0 with hbranch | hbranch
      · have hprod : ((d : ℝ) - 2) * ((d : ℝ) + 2 - ((Fintype.card V : ℝ) - c)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hbranch
        linarith
      · have hprod : 0 ≤ ((Δ : ℝ) - (d : ℝ)) * ((Δ : ℝ) + (d : ℝ) - ((Fintype.card V : ℝ) - c)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
    have hle := lemma_3_1_agMatrix_mulVec_sqrtDegreeVec_le G hdeg v
    rw [IsUnicyclic.card_edgeFinset_eq_card hG] at hle
    have hsq_pos : 0 < Real.sqrt (d : ℝ) := hx_pos v
    have hsq_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg d)
    have hstrict :
        ((d : ℝ) ^ 2 + 2 * (Fintype.card V : ℝ) - (Fintype.card V : ℝ) + 1) /
            (2 * Real.sqrt (d : ℝ)) <
          (((Fintype.card V : ℝ) - c) / 2) * Real.sqrt (d : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hfd_lt, hsq_sq]
    exact hle.trans_lt hstrict

/-- **Lemma 3.2(i)** (`\label{lemma 7}`, §3, p. 3): if $G$ is a unicyclic graph of order
$8 \le n \le 15$ with maximum degree $\Delta \le n - 4$, then
$$\rho_{ag}(G) < \frac{n - 1.45}{2}.$$ -/
theorem lemma_3_2_i_agSpectralRadius_lt (hG : G.IsUnicyclic)
    (hn8 : 8 ≤ Fintype.card V) (hn15 : Fintype.card V ≤ 15)
    (hΔ : G.maxDegree ≤ Fintype.card V - 4) :
    agSpectralRadius G < ((Fintype.card V : ℝ) - 1.45) / 2 := by
  refine agSpectralRadius_lt_of_isUnicyclic_of_maxDegree_le hG hn8 hΔ ?_ ?_ ?_ <;>
    (interval_cases Fintype.card V <;> norm_num)

/-- Sharper bound for **Lemma 3.2(i)** when $9 \le n \le 15$ and $\Delta \le n - 4$ (used in the
proof of Theorem 3.1, §3, p. 9):
$$\rho_{ag}(G) < \frac{n - 1.65}{2}.$$ -/
theorem lemma_3_2_i_sharper_of_nine_le (hG : G.IsUnicyclic)
    (hn9 : 9 ≤ Fintype.card V) (hn15 : Fintype.card V ≤ 15)
    (hΔ : G.maxDegree ≤ Fintype.card V - 4) :
    agSpectralRadius G < ((Fintype.card V : ℝ) - 1.65) / 2 := by
  refine agSpectralRadius_lt_of_isUnicyclic_of_maxDegree_le hG (by omega) hΔ ?_ ?_ ?_ <;>
    (interval_cases Fintype.card V <;> norm_num)

/-- **Lemma 3.2(ii)** (`\label{lemma 7}`, §3, p. 3): if $G$ is a unicyclic graph of order
$16 \le n \le 21$ with maximum degree $\Delta \le n - 3$, then
$$\rho_{ag}(G) < \frac{n - 1.65}{2}.$$ -/
theorem lemma_3_2_ii_agSpectralRadius_lt (hG : G.IsUnicyclic)
    (hn16 : 16 ≤ Fintype.card V) (hn21 : Fintype.card V ≤ 21)
    (hΔ : G.maxDegree ≤ Fintype.card V - 3) :
    agSpectralRadius G < ((Fintype.card V : ℝ) - 1.65) / 2 := by
  refine agSpectralRadius_lt_of_isUnicyclic_of_maxDegree_le hG (by omega) hΔ ?_ ?_ ?_ <;>
    (interval_cases Fintype.card V <;> norm_num)

/-- **Lemma 3.2(iii)** (`\label{lemma 7}`, §3, p. 3): if $G$ is a unicyclic graph of order
$n \ge 22$ with maximum degree $\Delta \le n - 3$, then
$$\rho_{ag}(G) < \frac{n - 1.75}{2}.$$ -/
theorem lemma_3_2_iii_agSpectralRadius_lt (hG : G.IsUnicyclic)
    (hn22 : 22 ≤ Fintype.card V) (hΔ : G.maxDegree ≤ Fintype.card V - 3) :
    agSpectralRadius G < ((Fintype.card V : ℝ) - 1.75) / 2 := by
  have hn_cast : (22 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn22
  have hsub : ((Fintype.card V - 3 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine agSpectralRadius_lt_of_isUnicyclic_of_maxDegree_le hG (by omega) hΔ ?_ ?_ ?_
  · rw [hsub]; linarith
  · linarith
  · rw [hsub]; linarith

end Lemma3_2

end Papers.arxiv_2205_04924
