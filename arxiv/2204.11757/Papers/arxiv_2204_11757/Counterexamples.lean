module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Brissette, Andy Huang, George
   Slota, "Parallel coarsening of graph data with spectral guarantees", arXiv:2204.11757 (v1),
   https://arxiv.org/abs/2204.11757. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11757.Defs
import Papers.arxiv_2204_11757.SpectralLift
import Papers.arxiv_2204_11757.SingleMergeBounds
import Papers.arxiv_2204_11757.MultiMergeBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Literal Theorems 1 & 2, Sharpness, and Non-Vacuity (`arXiv:2204.11757v1`)

This module constructs the unweighted simple connected bipartite family `bipartiteTwinLeafGraph k`
on `Fin 4 ⊕ Fin k` (`k ≥ 1`, `k + 4` vertices, `2k + 2` edges) refuting the literal `O(ε)` bounds
of Theorem 1 (`main.tex:113-116`) and Theorem 2 (`main.tex:122-125`) under all standing and local
hypotheses of `arXiv:2204.11757v1`, together with exact sharpness for
`theorem1_repaired_sqrt_loopless_nonadj` and standing-hypothesis non-vacuity witnesses.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2204_11757

/-! ### 1. Unweighted Simple Connected Bipartite Family `bipartiteTwinLeafGraph k` -/

section BipartiteFamily

/-- The unweighted simple graph `G_k` on `Fin 4 ⊕ Fin k` (`k + 4` vertices):
hubs `u = Sum.inl 0` and `v = Sum.inl 1` share `k` common neighbors `Sum.inr j` (`j : Fin k`),
plus a pendant leaf `Sum.inl 2` attached to `u` and a pendant leaf `Sum.inl 3` attached to `v`. -/
@[nolint defsWithUnderscore]
def bipartiteTwinLeafSimpleGraph (k : ℕ) : SimpleGraph (Fin 4 ⊕ Fin k) where
  Adj a b :=
    match a, b with
    | Sum.inl 0, Sum.inr _ => True
    | Sum.inr _, Sum.inl 0 => True
    | Sum.inl 1, Sum.inr _ => True
    | Sum.inr _, Sum.inl 1 => True
    | Sum.inl 0, Sum.inl 2 => True
    | Sum.inl 2, Sum.inl 0 => True
    | Sum.inl 1, Sum.inl 3 => True
    | Sum.inl 3, Sum.inl 1 => True
    | _, _ => False
  symm := ⟨by
    intro a b h
    rcases a with i | i <;> rcases b with j | j
    · fin_cases i <;> fin_cases j <;> exact h
    · fin_cases i <;> exact h
    · fin_cases j <;> exact h
    · exact h⟩
  loopless := ⟨by
    intro a h
    rcases a with i | i
    · fin_cases i <;> exact h
    · exact h⟩

/-- Adjacency characterization of `bipartiteTwinLeafSimpleGraph k`. -/
theorem bipartiteTwinLeafSimpleGraph_adj (k : ℕ) (a b : Fin 4 ⊕ Fin k) :
    (bipartiteTwinLeafSimpleGraph k).Adj a b ↔
      match a, b with
      | Sum.inl 0, Sum.inr _ | Sum.inr _, Sum.inl 0
      | Sum.inl 1, Sum.inr _ | Sum.inr _, Sum.inl 1
      | Sum.inl 0, Sum.inl 2 | Sum.inl 2, Sum.inl 0
      | Sum.inl 1, Sum.inl 3 | Sum.inl 3, Sum.inl 1 => True
      | _, _ => False := by
  change (match a, b with
    | Sum.inl 0, Sum.inr _ => True
    | Sum.inr _, Sum.inl 0 => True
    | Sum.inl 1, Sum.inr _ => True
    | Sum.inr _, Sum.inl 1 => True
    | Sum.inl 0, Sum.inl 2 => True
    | Sum.inl 2, Sum.inl 0 => True
    | Sum.inl 1, Sum.inl 3 => True
    | Sum.inl 3, Sum.inl 1 => True
    | _, _ => False) ↔ _
  rcases a with i | i <;> rcases b with j | j
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · rfl

/-- The unit-weight `SymmetricWeightGraph` embedding of `bipartiteTwinLeafSimpleGraph k`. -/
@[nolint defsWithUnderscore]
noncomputable def bipartiteTwinLeafGraph (k : ℕ) : SymmetricWeightGraph (Fin 4 ⊕ Fin k) :=
  SymmetricWeightGraph.ofSimpleGraph (bipartiteTwinLeafSimpleGraph k)

/-- Definitional characterization of `bipartiteTwinLeafGraph k`. -/
theorem bipartiteTwinLeafGraph_eq (k : ℕ) :
    bipartiteTwinLeafGraph k =
      SymmetricWeightGraph.ofSimpleGraph (bipartiteTwinLeafSimpleGraph k) := by rfl

/-- For every `k ≥ 1`, `bipartiteTwinLeafSimpleGraph k` is connected. -/
theorem bipartiteTwinLeafSimpleGraph_connected {k : ℕ} (hk : 1 ≤ k) :
    (bipartiteTwinLeafSimpleGraph k).Connected := by
  let c₀ : Fin 4 ⊕ Fin k := Sum.inr ⟨0, by omega⟩
  have hreach0 : ∀ x : Fin 4 ⊕ Fin k, (bipartiteTwinLeafSimpleGraph k).Reachable (Sum.inl 0) x := by
    intro x
    rcases x with i | j
    · fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · have h1 : (bipartiteTwinLeafSimpleGraph k).Adj (Sum.inl 0) c₀ := trivial
        have h2 : (bipartiteTwinLeafSimpleGraph k).Adj c₀ (Sum.inl 1) := trivial
        exact h1.reachable.trans h2.reachable
      · exact SimpleGraph.Adj.reachable (show (bipartiteTwinLeafSimpleGraph k).Adj _ _ from trivial)
      · have h1 : (bipartiteTwinLeafSimpleGraph k).Adj (Sum.inl 0) c₀ := trivial
        have h2 : (bipartiteTwinLeafSimpleGraph k).Adj c₀ (Sum.inl 1) := trivial
        have h3 : (bipartiteTwinLeafSimpleGraph k).Adj (Sum.inl 1) (Sum.inl 3) := trivial
        exact (h1.reachable.trans h2.reachable).trans h3.reachable
    · exact SimpleGraph.Adj.reachable (show (bipartiteTwinLeafSimpleGraph k).Adj _ _ from trivial)
  exact ⟨fun x y ↦ (hreach0 x).symm.trans (hreach0 y)⟩

/-- For every `k ≥ 1`, `bipartiteTwinLeafGraph k` is connected and has strictly positive degrees. -/
theorem bipartiteTwinLeafGraph_connected {k : ℕ} (hk : 1 ≤ k) :
    (bipartiteTwinLeafGraph k).Connected :=
  (SymmetricWeightGraph.ofSimpleGraph_connected_iff _).mpr
    (bipartiteTwinLeafSimpleGraph_connected hk)

/-- Exact weighted degrees in `bipartiteTwinLeafGraph k`:
hubs have degree `k + 1`, leaves have degree `1`, common neighbors have degree `2`. -/
theorem bipartiteTwinLeafGraph_weightedDegree (k : ℕ) (x : Fin 4 ⊕ Fin k) :
    (bipartiteTwinLeafGraph k).weightedDegree x =
      match x with
      | Sum.inl 0 => (k : ℝ) + 1
      | Sum.inl 1 => (k : ℝ) + 1
      | Sum.inl 2 => 1
      | Sum.inl 3 => 1
      | Sum.inr _ => 2 := by
  rw [SymmetricWeightGraph.weightedDegree_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_four]
  rcases x with i | j
  · fin_cases i
    · have h0 : (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inl 0) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have h1 : (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inl 1) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have h2 : (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inl 2) = 1 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
      have h3 : (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inl 3) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have hr : ∀ j : Fin k, (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inr j) = 1 :=
        fun j ↦ SymmetricWeightGraph.ofSimpleGraph_weight_of_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      simp [h0, h1, h2, h3, hr, add_comm]
    · have h0 : (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inl 0) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have h1 : (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inl 1) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have h2 : (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inl 2) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have h3 : (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inl 3) = 1 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
      have hr : ∀ j : Fin k, (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inr j) = 1 :=
        fun j ↦ SymmetricWeightGraph.ofSimpleGraph_weight_of_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      simp [h0, h1, h2, h3, hr, add_comm]
    · have h0 : (bipartiteTwinLeafGraph k).weight (Sum.inl 2) (Sum.inl 0) = 1 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
      have h1 : (bipartiteTwinLeafGraph k).weight (Sum.inl 2) (Sum.inl 1) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have h2 : (bipartiteTwinLeafGraph k).weight (Sum.inl 2) (Sum.inl 2) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have h3 : (bipartiteTwinLeafGraph k).weight (Sum.inl 2) (Sum.inl 3) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have hr : ∀ j : Fin k, (bipartiteTwinLeafGraph k).weight (Sum.inl 2) (Sum.inr j) = 0 :=
        fun j ↦ SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      simp [h0, h1, h2, h3, hr]
    · have h0 : (bipartiteTwinLeafGraph k).weight (Sum.inl 3) (Sum.inl 0) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have h1 : (bipartiteTwinLeafGraph k).weight (Sum.inl 3) (Sum.inl 1) = 1 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
      have h2 : (bipartiteTwinLeafGraph k).weight (Sum.inl 3) (Sum.inl 2) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have h3 : (bipartiteTwinLeafGraph k).weight (Sum.inl 3) (Sum.inl 3) = 0 :=
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      have hr : ∀ j : Fin k, (bipartiteTwinLeafGraph k).weight (Sum.inl 3) (Sum.inr j) = 0 :=
        fun j ↦ SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
          (by simp [bipartiteTwinLeafSimpleGraph])
      simp [h0, h1, h2, h3, hr]
  · have h0 : (bipartiteTwinLeafGraph k).weight (Sum.inr j) (Sum.inl 0) = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
    have h1 : (bipartiteTwinLeafGraph k).weight (Sum.inr j) (Sum.inl 1) = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
    have h2 : (bipartiteTwinLeafGraph k).weight (Sum.inr j) (Sum.inl 2) = 0 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by simp [bipartiteTwinLeafSimpleGraph])
    have h3 : (bipartiteTwinLeafGraph k).weight (Sum.inr j) (Sum.inl 3) = 0 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by simp [bipartiteTwinLeafSimpleGraph])
    have hr : ∀ j' : Fin k, (bipartiteTwinLeafGraph k).weight (Sum.inr j) (Sum.inr j') = 0 :=
      fun j' ↦ SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
        (by simp [bipartiteTwinLeafSimpleGraph])
    simp [h0, h1, h2, h3, hr]
    norm_num

/-- `bipartiteTwinLeafGraph k` has strictly positive degrees for all `k : ℕ`. -/
theorem bipartiteTwinLeafGraph_hasPosDegrees (k : ℕ) :
    (bipartiteTwinLeafGraph k).HasPosDegrees :=
  (SymmetricWeightGraph.hasPosDegrees_iff _).mpr fun x ↦ by
    rw [bipartiteTwinLeafGraph_weightedDegree]
    rcases x with i | j
    · fin_cases i <;> positivity
    · norm_num

/-- Exact `ℓ_1` discrepancy between the two hubs `Sum.inl 0` and `Sum.inl 1` in
`bipartiteTwinLeafGraph k`: `‖w_u/d_u - w_v/d_v‖_1 = 2 / (k + 1)`. -/
theorem bipartiteTwinLeafGraph_normAdjL1Dist (k : ℕ) :
    (bipartiteTwinLeafGraph k).normAdjL1Dist (Sum.inl 0) (Sum.inl 1) = 2 / ((k : ℝ) + 1) := by
  rw [SymmetricWeightGraph.normAdjL1Dist_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_four]
  have hd0 : (bipartiteTwinLeafGraph k).weightedDegree (Sum.inl 0) = (k : ℝ) + 1 :=
    bipartiteTwinLeafGraph_weightedDegree k (Sum.inl 0)
  have hd1 : (bipartiteTwinLeafGraph k).weightedDegree (Sum.inl 1) = (k : ℝ) + 1 :=
    bipartiteTwinLeafGraph_weightedDegree k (Sum.inl 1)
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum_r : ∑ j : Fin k,
      |(bipartiteTwinLeafGraph k).normAdjVec (Sum.inl 0) (Sum.inr j) -
        (bipartiteTwinLeafGraph k).normAdjVec (Sum.inl 1) (Sum.inr j)| = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hw0 : (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inr j) = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
    have hw1 : (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inr j) = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
    simp [SymmetricWeightGraph.normAdjVec_apply, hd0, hd1, hw0, hw1]
  rw [hsum_r, add_zero]
  have hw00 : (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inl 0) = 0 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by simp [bipartiteTwinLeafSimpleGraph])
  have hw10 : (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inl 0) = 0 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by simp [bipartiteTwinLeafSimpleGraph])
  have hw01 : (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inl 1) = 0 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by simp [bipartiteTwinLeafSimpleGraph])
  have hw11 : (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inl 1) = 0 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by simp [bipartiteTwinLeafSimpleGraph])
  have hw02 : (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inl 2) = 1 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
  have hw12 : (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inl 2) = 0 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by simp [bipartiteTwinLeafSimpleGraph])
  have hw03 : (bipartiteTwinLeafGraph k).weight (Sum.inl 0) (Sum.inl 3) = 0 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by simp [bipartiteTwinLeafSimpleGraph])
  have hw13 : (bipartiteTwinLeafGraph k).weight (Sum.inl 1) (Sum.inl 3) = 1 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (by simp [bipartiteTwinLeafSimpleGraph])
  simp only [SymmetricWeightGraph.normAdjVec_apply, hd0, hd1, hw00, hw10, hw01, hw11, hw02, hw12,
    hw03, hw13, zero_div, sub_self, abs_zero, zero_add, sub_zero, zero_sub, abs_neg,
    abs_of_pos (one_div_pos.mpr hpos)]
  ring

/-- Every pair of common neighbors `Sum.inr j₁`, `Sum.inr j₂` in `bipartiteTwinLeafGraph k` are
exact twins (`normAdjVec` identical, `ℓ_1` discrepancy `0`). -/
theorem bipartiteTwinLeafGraph_common_twins (k : ℕ) (j₁ j₂ : Fin k) :
    (bipartiteTwinLeafGraph k).normAdjVec (Sum.inr j₁) =
      (bipartiteTwinLeafGraph k).normAdjVec (Sum.inr j₂) := by
  ext x
  simp only [SymmetricWeightGraph.normAdjVec_apply, bipartiteTwinLeafGraph_weightedDegree]
  rcases x with i | j
  · fin_cases i
    · simp [bipartiteTwinLeafGraph, SymmetricWeightGraph.ofSimpleGraph_weight_of_adj,
        bipartiteTwinLeafSimpleGraph]
    · simp [bipartiteTwinLeafGraph, SymmetricWeightGraph.ofSimpleGraph_weight_of_adj,
        bipartiteTwinLeafSimpleGraph]
    · simp [bipartiteTwinLeafGraph, SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj,
        bipartiteTwinLeafSimpleGraph]
    · simp [bipartiteTwinLeafGraph, SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj,
        bipartiteTwinLeafSimpleGraph]
  · simp [bipartiteTwinLeafGraph, SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj,
      bipartiteTwinLeafSimpleGraph]

/-- Helper orthonormal `V_k × Fin 4` matrix for the rank-4 factorization of `M(G_k)`. -/
private noncomputable def twinLeafQ4 (k : ℕ) : Matrix (Fin 4 ⊕ Fin k) (Fin 4) ℝ :=
  Matrix.of fun x c ↦
    match x, c.val with
    | Sum.inl 0, 0 => 1 / Real.sqrt 2
    | Sum.inl 1, 0 => 1 / Real.sqrt 2
    | Sum.inl 2, 1 => 1 / Real.sqrt (2 * ((k : ℝ) + 1))
    | Sum.inl 3, 1 => 1 / Real.sqrt (2 * ((k : ℝ) + 1))
    | Sum.inr _, 1 => 1 / Real.sqrt ((k : ℝ) + 1)
    | Sum.inl 0, 2 => 1 / Real.sqrt 2
    | Sum.inl 1, 2 => -(1 / Real.sqrt 2)
    | Sum.inl 2, 3 => 1 / Real.sqrt 2
    | Sum.inl 3, 3 => -(1 / Real.sqrt 2)
    | _, _ => 0

/-- Helper `4 × 4` symmetric core matrix `A_4` for `M(G_k) = Q_4 A_4 Q_4ᵀ`. -/
private noncomputable def twinLeafA4 (k : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 3 => 1 / Real.sqrt ((k : ℝ) + 1)
    | 3, 2 => 1 / Real.sqrt ((k : ℝ) + 1)
    | _, _ => 0

/-- `twinLeafQ4 k` has orthonormal columns (`Q₄ᵀ * Q₄ = 1`). -/
private lemma twinLeafQ4_transpose_mul (k : ℕ) :
    (twinLeafQ4 k)ᵀ * twinLeafQ4 k = 1 := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hk_inv : (Real.sqrt ((k : ℝ) + 1))⁻¹ * (Real.sqrt ((k : ℝ) + 1))⁻¹ = 1 / ((k : ℝ) + 1) := by
    rw [← mul_inv, Real.mul_self_sqrt hk1.le]; ring
  have h2k_inv :
      (Real.sqrt ((k : ℝ) + 1))⁻¹ * (Real.sqrt 2)⁻¹ *
          ((Real.sqrt ((k : ℝ) + 1))⁻¹ * (Real.sqrt 2)⁻¹) =
        1 / (2 * ((k : ℝ) + 1)) := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsk1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1.le
    rw [← sq, mul_pow, inv_pow, inv_pow, hsk1, hs2]
    field_simp [hk1.ne']
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [twinLeafQ4, h2, hk_inv, h2k_inv] <;>
    field_simp [hk1.ne'] <;> ring

private lemma bipartiteTwinLeafGraph_weight (k : ℕ) (x y : Fin 4 ⊕ Fin k) :
    (bipartiteTwinLeafGraph k).weight x y =
      match x, y with
      | Sum.inl 0, Sum.inr _ | Sum.inr _, Sum.inl 0
      | Sum.inl 1, Sum.inr _ | Sum.inr _, Sum.inl 1
      | Sum.inl 0, Sum.inl 2 | Sum.inl 2, Sum.inl 0
      | Sum.inl 1, Sum.inl 3 | Sum.inl 3, Sum.inl 1 => 1
      | _, _ => 0 := by
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [bipartiteTwinLeafGraph, SymmetricWeightGraph.ofSimpleGraph_weight_of_adj,
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj, bipartiteTwinLeafSimpleGraph]
  · fin_cases i <;>
      simp [bipartiteTwinLeafGraph, SymmetricWeightGraph.ofSimpleGraph_weight_of_adj,
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj, bipartiteTwinLeafSimpleGraph]
  · fin_cases j <;>
      simp [bipartiteTwinLeafGraph, SymmetricWeightGraph.ofSimpleGraph_weight_of_adj,
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj, bipartiteTwinLeafSimpleGraph]
  · simp [bipartiteTwinLeafGraph, SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj,
      bipartiteTwinLeafSimpleGraph]

/-- Exact rank-4 factorization `M(G_k) = Q₄ * A₄ * Q₄ᵀ`. -/
private lemma bipartiteTwinLeafGraph_normAdjMatrix_eq (k : ℕ) :
    (bipartiteTwinLeafGraph k).normAdjMatrix =
      twinLeafQ4 k * twinLeafA4 k * (twinLeafQ4 k)ᵀ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsk1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk1).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2k : Real.sqrt (2 * ((k : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) :=
    Real.sqrt_mul (by norm_num) _
  ext x y
  rw [SymmetricWeightGraph.normAdjMatrix_apply, bipartiteTwinLeafGraph_weightedDegree,
    bipartiteTwinLeafGraph_weightedDegree, bipartiteTwinLeafGraph_weight, Matrix.mul_apply,
    Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [twinLeafQ4, twinLeafA4, hsq2k] <;>
      field_simp [hs2, hsk1] <;>
      ring_nf <;>
      simp [hsq2]
  · fin_cases i <;> simp [twinLeafQ4, twinLeafA4]
  · fin_cases j <;> simp [twinLeafQ4, twinLeafA4]
  · simp [twinLeafQ4, twinLeafA4]

/-- Exact characteristic polynomial of `ℒ(G_k)`. -/
private lemma bipartiteTwinLeafGraph_charpoly (k : ℕ) :
    (bipartiteTwinLeafGraph k).normLaplacian.charpoly =
      X * (X - C (1 - 1 / Real.sqrt ((k : ℝ) + 1))) *
        (X - C (1 + 1 / Real.sqrt ((k : ℝ) + 1))) * (X - 2) * (X - 1) ^ k := by
  have hL : (bipartiteTwinLeafGraph k).normLaplacian =
      1 - twinLeafQ4 k * twinLeafA4 k * (twinLeafQ4 k)ᵀ := by
    rw [SymmetricWeightGraph.normLaplacian_eq_one_sub (bipartiteTwinLeafGraph_hasPosDegrees k),
      bipartiteTwinLeafGraph_normAdjMatrix_eq]
  rw [hL, charpoly_one_sub_conj_isometry (twinLeafQ4_transpose_mul k) (twinLeafA4 k)]
  have hcard : Fintype.card (Fin 4 ⊕ Fin k) - Fintype.card (Fin 4) = k := by simp
  rw [hcard]
  have hblk := charpoly_fin_four_twoBlocks (1 : ℝ) (-1) (-1) 1
    1 (-(1 / Real.sqrt ((k : ℝ) + 1))) (-(1 / Real.sqrt ((k : ℝ) + 1))) 1
  dsimp only at hblk
  have h1A : (1 - twinLeafA4 k : Matrix (Fin 4) (Fin 4) ℝ) =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 1
        | 2, 2 => 1 | 2, 3 => -(1 / Real.sqrt ((k : ℝ) + 1))
        | 3, 2 => -(1 / Real.sqrt ((k : ℝ) + 1)) | 3, 3 => 1
        | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twinLeafA4]
  have hchar1A : (1 - twinLeafA4 k : Matrix (Fin 4) (Fin 4) ℝ).charpoly =
      ((X - C (1 : ℝ)) * (X - C 1) - C ((-1 : ℝ) * (-1))) *
      ((X - C (1 : ℝ)) * (X - C 1) -
        C (-(1 / Real.sqrt ((k : ℝ) + 1)) * -(1 / Real.sqrt ((k : ℝ) + 1)))) := by
    refine (congrArg Matrix.charpoly ?_).trans hblk
    rw [h1A]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hchar1A]
  simp only [map_one, map_mul, map_sub, map_add, neg_mul, mul_neg, neg_neg, mul_one]
  ring

/-- Helper orthonormal `V_k × Fin 2` matrix for the rank-2 factorization of `M(Ĝ_k)`. -/
private noncomputable def twinLeafQ2 (k : ℕ) : Matrix (Fin 4 ⊕ Fin k) (Fin 2) ℝ :=
  Matrix.of fun x c ↦ twinLeafQ4 k x ⟨c.val, by omega⟩

/-- Helper `2 × 2` symmetric core matrix `A_2` for `M(Ĝ_k) = Q_2 A_2 Q_2ᵀ`. -/
private noncomputable def twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- `twinLeafQ2 k` has orthonormal columns (`Q₂ᵀ * Q₂ = 1`). -/
private lemma twinLeafQ2_transpose_mul (k : ℕ) :
    (twinLeafQ2 k)ᵀ * twinLeafQ2 k = 1 := by
  have h4 := twinLeafQ4_transpose_mul k
  ext i j
  have hij := congr_fun (congr_fun h4 ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  simpa [twinLeafQ2, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hij

/-- Exact weights of the lifted graph `(bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)`:
still loopless, symmetric, and equal to a weighted complete bipartite graph `K_{2, k+2}`. -/
theorem bipartiteTwinLeafGraph_liftPair_weight (k : ℕ) (x y : Fin 4 ⊕ Fin k) :
    ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)).weight x y =
      match x, y with
      | Sum.inl 0, Sum.inr _ | Sum.inl 1, Sum.inr _ | Sum.inr _, Sum.inl 0 | Sum.inr _, Sum.inl 1 =>
          1
      | Sum.inl 0, Sum.inl 2 | Sum.inl 1, Sum.inl 2 | Sum.inl 2, Sum.inl 0 | Sum.inl 2, Sum.inl 1
      | Sum.inl 0, Sum.inl 3 | Sum.inl 1, Sum.inl 3 | Sum.inl 3, Sum.inl 0 | Sum.inl 3, Sum.inl 1 =>
          1 / 2
      | _, _ => 0 := by
  let π := SymmetricWeightGraph.pairMergeProj (V := Fin 4 ⊕ Fin k) (Sum.inl 0) (Sum.inl 1)
  have hfib0 : SymmetricWeightGraph.fiber π (π (Sum.inl 0)) = {Sum.inl 0, Sum.inl 1} := by
    ext z
    simp only [SymmetricWeightGraph.mem_fiber, π, SymmetricWeightGraph.pairMergeProj_eq_iff,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfib1 : SymmetricWeightGraph.fiber π (π (Sum.inl 1)) = {Sum.inl 0, Sum.inl 1} := by
    ext z
    simp only [SymmetricWeightGraph.mem_fiber, π, SymmetricWeightGraph.pairMergeProj_eq_iff,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfib_other : ∀ z : Fin 4 ⊕ Fin k, z ≠ Sum.inl 0 → z ≠ Sum.inl 1 →
      SymmetricWeightGraph.fiber π (π z) = {z} := by
    intro z hz0 hz1
    ext w
    simp only [SymmetricWeightGraph.mem_fiber, π, SymmetricWeightGraph.pairMergeProj_eq_iff,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact absurd rfl hz1
      · exact absurd rfl hz0
    · rintro rfl; exact Or.inl rfl
  have hne01 : (Sum.inl 0 : Fin 4 ⊕ Fin k) ≠ Sum.inl 1 := by simp
  rw [SymmetricWeightGraph.liftPair_eq, SymmetricWeightGraph.lift_weight,
    SymmetricWeightGraph.coarsen_weight]
  change (∑ a ∈ SymmetricWeightGraph.fiber π (π x), ∑ b ∈ SymmetricWeightGraph.fiber π (π y),
      (bipartiteTwinLeafGraph k).weight a b) /
      (((SymmetricWeightGraph.fiber π (π x)).card : ℝ) *
        ((SymmetricWeightGraph.fiber π (π y)).card : ℝ)) = _
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [hfib0, hfib1, hfib_other, hne01, bipartiteTwinLeafGraph_weight]
  · fin_cases i <;>
      simp [hfib0, hfib1, hfib_other, hne01, bipartiteTwinLeafGraph_weight]
  · fin_cases j <;>
      simp [hfib0, hfib1, hfib_other, hne01, bipartiteTwinLeafGraph_weight]
  · simp [hfib_other, bipartiteTwinLeafGraph_weight]

/-- The lifted graph `(bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)` has zero
self-loops on every vertex. -/
theorem bipartiteTwinLeafGraph_liftPair_loopless (k : ℕ) (x : Fin 4 ⊕ Fin k) :
    ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)).weight x x = 0 := by
  rw [bipartiteTwinLeafGraph_liftPair_weight]
  rcases x with i | j
  · fin_cases i <;> rfl
  · rfl

/-- Exact weighted degrees in `(bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)`:
identical to those of `bipartiteTwinLeafGraph k`. -/
private lemma bipartiteTwinLeafGraph_liftPair_weightedDegree (k : ℕ) (x : Fin 4 ⊕ Fin k) :
    ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)).weightedDegree x =
      (bipartiteTwinLeafGraph k).weightedDegree x := by
  rw [SymmetricWeightGraph.weightedDegree_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_four,
    bipartiteTwinLeafGraph_weightedDegree]
  rcases x with i | j
  · fin_cases i <;> simp [bipartiteTwinLeafGraph_liftPair_weight] <;> ring
  · simp [bipartiteTwinLeafGraph_liftPair_weight]; norm_num

/-- Exact rank-2 factorization `M(Ĝ_k) = Q₂ * A₂ * Q₂ᵀ`. -/
private lemma bipartiteTwinLeafGraph_liftPair_normAdjMatrix_eq (k : ℕ) :
    ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)).normAdjMatrix =
      twinLeafQ2 k * twinLeafA2 * (twinLeafQ2 k)ᵀ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsk1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk1).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2k : Real.sqrt (2 * ((k : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) :=
    Real.sqrt_mul (by norm_num) _
  ext x y
  rw [SymmetricWeightGraph.normAdjMatrix_apply, bipartiteTwinLeafGraph_liftPair_weightedDegree,
    bipartiteTwinLeafGraph_liftPair_weightedDegree, bipartiteTwinLeafGraph_weightedDegree,
    bipartiteTwinLeafGraph_weightedDegree, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [twinLeafQ2, twinLeafQ4, twinLeafA2, bipartiteTwinLeafGraph_liftPair_weight, hsq2k] <;>
      field_simp [hs2, hsk1] <;>
      ring_nf <;>
      simp [hsq2]
  · fin_cases i <;>
      simp [twinLeafQ2, twinLeafQ4, twinLeafA2, bipartiteTwinLeafGraph_liftPair_weight]
  · fin_cases j <;>
      simp [twinLeafQ2, twinLeafQ4, twinLeafA2, bipartiteTwinLeafGraph_liftPair_weight]
  · simp [twinLeafQ2, twinLeafQ4, twinLeafA2, bipartiteTwinLeafGraph_liftPair_weight]

/-- Exact characteristic polynomial of `ℒ(Ĝ_k)`. -/
private lemma bipartiteTwinLeafGraph_liftPair_charpoly (k : ℕ) :
    ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)).normLaplacian.charpoly =
      X * (X - 2) * (X - 1) ^ (k + 2) := by
  have hL : ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)).normLaplacian =
      1 - twinLeafQ2 k * twinLeafA2 * (twinLeafQ2 k)ᵀ := by
    rw [SymmetricWeightGraph.normLaplacian_eq_one_sub
        (SymmetricWeightGraph.liftPair_hasPosDegrees (bipartiteTwinLeafGraph_hasPosDegrees k)),
      bipartiteTwinLeafGraph_liftPair_normAdjMatrix_eq]
  rw [hL, charpoly_one_sub_conj_isometry (twinLeafQ2_transpose_mul k) twinLeafA2]
  have hcard : Fintype.card (Fin 4 ⊕ Fin k) - Fintype.card (Fin 2) = k + 2 := by
    simp; omega
  rw [hcard]
  have h2 : (1 - twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = X * (X - 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have h00 : (1 - twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ).charmatrix 0 0 = X - 1 := by
      rw [Matrix.charmatrix_apply_eq]
      have : (1 - twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by simp [twinLeafA2]
      rw [this, map_one]
    have h11 : (1 - twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ).charmatrix 1 1 = X - 1 := by
      rw [Matrix.charmatrix_apply_eq]
      have : (1 - twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by simp [twinLeafA2]
      rw [this, map_one]
    have h01 : (1 - twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ).charmatrix 0 1 = 1 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]
      have : (1 - twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -1 := by simp [twinLeafA2]
      rw [this, map_neg, map_one, neg_neg]
    have h10 : (1 - twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ).charmatrix 1 0 = 1 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]
      have : (1 - twinLeafA2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -1 := by simp [twinLeafA2]
      rw [this, map_neg, map_one, neg_neg]
    rw [h00, h11, h01, h10]
    ring
  rw [h2]

/-- Ascending vertex ordering equivalence `Fin (Fintype.card (Fin 4 ⊕ Fin k)) ≃ Fin 4 ⊕ Fin k`
placing `0 ↦ inl 0`, `1 ↦ inl 1`, `2 .. k+1 ↦ inr (i - 2)`, `k+2 ↦ inl 2`, `k+3 ↦ inl 3`. -/
@[nolint defsWithUnderscore]
def twinLeafSortEquiv (k : ℕ) :
    Fin (Fintype.card (Fin 4 ⊕ Fin k)) ≃ Fin 4 ⊕ Fin k :=
  (finCongr (by simp [add_comm] : Fintype.card (Fin 4 ⊕ Fin k) = k + 4)).trans
    { toFun := fun i ↦
        if h0 : i.val = 0 then Sum.inl 0
        else if h1 : i.val = 1 then Sum.inl 1
        else if hk : i.val < k + 2 then Sum.inr ⟨i.val - 2, by omega⟩
        else if h2 : i.val = k + 2 then Sum.inl 2
        else Sum.inl 3
      invFun := fun x ↦
        match x with
        | Sum.inl 0 => ⟨0, by omega⟩
        | Sum.inl 1 => ⟨1, by omega⟩
        | Sum.inr j => ⟨j.val + 2, by omega⟩
        | Sum.inl 2 => ⟨k + 2, by omega⟩
        | Sum.inl 3 => ⟨k + 3, by omega⟩
      left_inv := fun i ↦ by
        ext
        dsimp only
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val = 1
          · simp [h1]
          · by_cases hk : i.val < k + 2
            · simp only [h0, h1, hk, ↓reduceDIte]
              omega
            · by_cases h2 : i.val = k + 2
              · simp [h2]
              · simp only [h0, h1, hk, h2, ↓reduceDIte]
                omega
      right_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i
          · simp
          · simp
          · have hne1 : k + 2 ≠ 1 := by omega
            simp [hne1]
          · have hne1 : k + 3 ≠ 1 := by omega
            have hnk : ¬ (k + 3 < k + 2) := by omega
            simp [hne1, hnk]
        · have hne1 : j.val + 2 ≠ 1 := by omega
          have hlt : j.val + 2 < k + 2 := by omega
          simp [hne1, hlt] }

/-- Evaluation formula for `twinLeafSortEquiv`. -/
theorem twinLeafSortEquiv_apply (k : ℕ) (i : Fin (Fintype.card (Fin 4 ⊕ Fin k))) :
    twinLeafSortEquiv k i =
      if h0 : i.val = 0 then Sum.inl 0
      else if h1 : i.val = 1 then Sum.inl 1
      else if hk : i.val < k + 2 then Sum.inr ⟨i.val - 2, by omega⟩
      else if h2 : i.val = k + 2 then Sum.inl 2
      else Sum.inl 3 := by rfl

/-- Exact sorted normalized Laplacian spectrum of `bipartiteTwinLeafGraph k`. -/
theorem bipartiteTwinLeafGraph_normLapEigenvalue (k : ℕ) (i : Fin (Fintype.card (Fin 4 ⊕ Fin k))) :
    (bipartiteTwinLeafGraph k).normLapEigenvalue i =
      match twinLeafSortEquiv k i with
      | Sum.inl 0 => 0
      | Sum.inl 1 => 1 - 1 / Real.sqrt ((k : ℝ) + 1)
      | Sum.inr _ => 1
      | Sum.inl 2 => 1 + 1 / Real.sqrt ((k : ℝ) + 1)
      | Sum.inl 3 => 2 := by
  let d : Fin 4 ⊕ Fin k → ℝ := fun x ↦
    match x with
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1 - 1 / Real.sqrt ((k : ℝ) + 1)
    | Sum.inr _ => 1
    | Sum.inl 2 => 1 + 1 / Real.sqrt ((k : ℝ) + 1)
    | Sum.inl 3 => 2
  have hinv_pos : 0 < 1 / Real.sqrt ((k : ℝ) + 1) := by positivity
  have hinv_le : 1 / Real.sqrt ((k : ℝ) + 1) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
      have hs : Real.sqrt 1 ≤ Real.sqrt ((k : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rwa [Real.sqrt_one] at hs
    exact div_le_one_of_le₀ h1 (Real.sqrt_nonneg _)
  have hmono : Monotone (d ∘ twinLeafSortEquiv k) := by
    intro a b hab
    change d (twinLeafSortEquiv k a) ≤ d (twinLeafSortEquiv k b)
    have hle : a.val ≤ b.val := hab
    simp only [twinLeafSortEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      Equiv.coe_fn_mk]
    split_ifs <;> simp only [d] <;> first | linarith | omega
  have hchar : (bipartiteTwinLeafGraph k).normLaplacian.charpoly =
    (Matrix.diagonal d).charpoly := by
    rw [bipartiteTwinLeafGraph_charpoly, Matrix.charpoly_diagonal, Fintype.prod_sum_type,
      Fin.prod_univ_four]
    simp only [d, map_zero, sub_zero, map_one, map_ofNat, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hD : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _
  rw [SymmetricWeightGraph.normLapEigenvalue_apply,
    congr_fun (eigenvalues₀_eq_of_charpoly_eq _ hD hchar) i.rev]
  exact eigenvalues₀_diagonal_rev d (twinLeafSortEquiv k) hmono i

/-- Exact sorted normalized Laplacian spectrum of the lifted graph
`(bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)`. -/
theorem bipartiteTwinLeafGraph_liftPair_normLapEigenvalue (k : ℕ)
    (i : Fin (Fintype.card (Fin 4 ⊕ Fin k))) :
    ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)).normLapEigenvalue i =
      match twinLeafSortEquiv k i with
      | Sum.inl 0 => 0
      | Sum.inl 3 => 2
      | _ => 1 := by
  let d : Fin 4 ⊕ Fin k → ℝ := fun x ↦
    match x with
    | Sum.inl 0 => 0
    | Sum.inl 3 => 2
    | _ => 1
  have hmono : Monotone (d ∘ twinLeafSortEquiv k) := by
    intro a b hab
    change d (twinLeafSortEquiv k a) ≤ d (twinLeafSortEquiv k b)
    have hle : a.val ≤ b.val := hab
    simp only [twinLeafSortEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      Equiv.coe_fn_mk]
    split_ifs <;> simp only [d] <;> first | linarith | omega
  have hchar :
      ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)).normLaplacian.charpoly =
      (Matrix.diagonal d).charpoly := by
    rw [bipartiteTwinLeafGraph_liftPair_charpoly, Matrix.charpoly_diagonal, Fintype.prod_sum_type,
      Fin.prod_univ_four]
    simp only [d, map_zero, sub_zero, map_one, map_ofNat, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  have hD : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _
  rw [SymmetricWeightGraph.normLapEigenvalue_apply,
    congr_fun (eigenvalues₀_eq_of_charpoly_eq _ hD hchar) i.rev]
  exact eigenvalues₀_diagonal_rev d (twinLeafSortEquiv k) hmono i

/-- **Exact spectral shift & sharpness identity**: on `bipartiteTwinLeafGraph k`,
`‖Λ(G_k) - Λ(Ĝ_k)‖_∞ = 1 / √(k + 1) = √(‖w_u/d_u - w_v/d_v‖_1 / 2)`, attaining equality in
`theorem1_repaired_sqrt_loopless_nonadj` for every `k : ℕ`. -/
theorem bipartiteTwinLeafGraph_spectralInfDist (k : ℕ) :
    SymmetricWeightGraph.spectralInfDist (bipartiteTwinLeafGraph k)
        ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)) =
      1 / Real.sqrt ((k : ℝ) + 1) := by
  have hpos : 0 < 1 / Real.sqrt ((k : ℝ) + 1) := by positivity
  apply le_antisymm
  · rw [SymmetricWeightGraph.spectralInfDist_le_iff hpos.le]
    intro i
    rw [bipartiteTwinLeafGraph_normLapEigenvalue, bipartiteTwinLeafGraph_liftPair_normLapEigenvalue]
    cases h : twinLeafSortEquiv k i with
    | inl a =>
        fin_cases a <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    | inr _ =>
        simp
  · let i₁ : Fin (Fintype.card (Fin 4 ⊕ Fin k)) := ⟨1, by simp; omega⟩
    have hi₁ : twinLeafSortEquiv k i₁ = Sum.inl 1 := by
      simp [twinLeafSortEquiv, i₁]
    have hle := SymmetricWeightGraph.abs_normLapEigenvalue_sub_le_spectralInfDist
      (bipartiteTwinLeafGraph k)
      ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1)) i₁
    rw [bipartiteTwinLeafGraph_normLapEigenvalue, bipartiteTwinLeafGraph_liftPair_normLapEigenvalue,
      hi₁] at hle
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hle

/-- **Disproof of literal Theorem 1 (`main.tex:113-116`)** on an 8-vertex unweighted simple
connected graph (`k = 4`, no degree-0 vertices, equal degrees `d_u = d_v = 5`, loopless coarsening
and lift): `‖w_u/d_u - w_v/d_v‖_1 = 2/5`, yet `‖Λ(G) - Λ(Ĝ)‖_∞ = 1/√5 > 2/5`. -/
theorem theorem1_counterexample :
    ∃ (G : SimpleGraph (Fin 4 ⊕ Fin 4)) (u v : Fin 4 ⊕ Fin 4) (ε : ℝ),
      G.Connected ∧
      (SymmetricWeightGraph.ofSimpleGraph G).HasPosDegrees ∧
      u ≠ v ∧
      (SymmetricWeightGraph.ofSimpleGraph G).weightedDegree u =
        (SymmetricWeightGraph.ofSimpleGraph G).weightedDegree v ∧
      (SymmetricWeightGraph.ofSimpleGraph G).normAdjL1Dist u v ≤ ε ∧
      ε < SymmetricWeightGraph.spectralInfDist
        (SymmetricWeightGraph.ofSimpleGraph G)
        ((SymmetricWeightGraph.ofSimpleGraph G).liftPair u v) := by
  refine ⟨bipartiteTwinLeafSimpleGraph 4, Sum.inl 0, Sum.inl 1, 2 / 5,
    bipartiteTwinLeafSimpleGraph_connected (by omega),
    bipartiteTwinLeafGraph_hasPosDegrees 4, by decide, ?_, ?_, ?_⟩
  · change (bipartiteTwinLeafGraph 4).weightedDegree (Sum.inl 0) =
      (bipartiteTwinLeafGraph 4).weightedDegree (Sum.inl 1)
    simp [bipartiteTwinLeafGraph_weightedDegree]
  · change (bipartiteTwinLeafGraph 4).normAdjL1Dist (Sum.inl 0) (Sum.inl 1) ≤ 2 / 5
    rw [bipartiteTwinLeafGraph_normAdjL1Dist]
    norm_num
  · change 2 / 5 < SymmetricWeightGraph.spectralInfDist (bipartiteTwinLeafGraph 4)
        ((bipartiteTwinLeafGraph 4).liftPair (Sum.inl 0) (Sum.inl 1))
    rw [bipartiteTwinLeafGraph_spectralInfDist]
    have hs5 : 0 < Real.sqrt (((4 : ℕ) : ℝ) + 1) := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hs5]
    have hsq : (2 * Real.sqrt (((4 : ℕ) : ℝ) + 1)) ^ 2 < 5 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith

/-- **Unbounded-ratio disproof**: no constant linear bound `‖Λ - Λ̂‖_∞ ≤ C * ε` can hold for
Theorem 1 (`main.tex:113-116`), even restricted to unweighted simple connected graphs with equal
hub degrees and loopless lifts. -/
theorem theorem1_unbounded_ratio (C : ℝ) :
    ∃ (k : ℕ) (G : SimpleGraph (Fin 4 ⊕ Fin k)) (u v : Fin 4 ⊕ Fin k),
      G.Connected ∧
      (SymmetricWeightGraph.ofSimpleGraph G).HasPosDegrees ∧
      u ≠ v ∧
      C * (SymmetricWeightGraph.ofSimpleGraph G).normAdjL1Dist u v <
        SymmetricWeightGraph.spectralInfDist
          (SymmetricWeightGraph.ofSimpleGraph G)
          ((SymmetricWeightGraph.ofSimpleGraph G).liftPair u v) := by
  let M : ℕ := Nat.ceil (max C 0)
  let k : ℕ := 4 * (M + 1) ^ 2
  have hk1 : 1 ≤ k := by
    have h1 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos M)
    dsimp only [k]
    omega
  refine ⟨k, bipartiteTwinLeafSimpleGraph k, Sum.inl 0, Sum.inl 1,
    bipartiteTwinLeafSimpleGraph_connected hk1,
    bipartiteTwinLeafGraph_hasPosDegrees k, by simp, ?_⟩
  change C * (bipartiteTwinLeafGraph k).normAdjL1Dist (Sum.inl 0) (Sum.inl 1) <
      SymmetricWeightGraph.spectralInfDist (bipartiteTwinLeafGraph k)
        ((bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1))
  rw [bipartiteTwinLeafGraph_normAdjL1Dist, bipartiteTwinLeafGraph_spectralInfDist]
  have hC_le : C ≤ (M : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsk_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk_pos
  have h2C_lt : 2 * C < Real.sqrt ((k : ℝ) + 1) := by
    have h1 : 2 * C < 2 * ((M : ℝ) + 1) := by linarith
    have h2 : (2 * ((M : ℝ) + 1)) ^ 2 < (k : ℝ) + 1 := by
      have hk_cast : (k : ℝ) = 4 * ((M : ℝ) + 1) ^ 2 := by
        dsimp only [k]; push_cast; ring
      rw [hk_cast]; ring_nf; linarith
    have h3 : 2 * ((M : ℝ) + 1) < Real.sqrt ((k : ℝ) + 1) := by
      have hsq : (2 * ((M : ℝ) + 1)) ^ 2 < (Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
        rwa [Real.sq_sqrt hk_pos.le]
      nlinarith
    linarith
  have hmul : C * 2 < Real.sqrt ((k : ℝ) + 1) := by linarith
  have hdiv : C * (2 / ((k : ℝ) + 1)) = (C * 2) / ((k : ℝ) + 1) := by ring
  rw [hdiv, div_lt_div_iff₀ hk_pos hsk_pos]
  have hsq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
    Real.mul_self_sqrt hk_pos.le
  nlinarith [mul_lt_mul_of_pos_right hmul hsk_pos, hsq]

/-- **Disproof of literal Theorem 2 (`main.tex:122-125`) for EVERY `s ≥ 1`**:
for every positive integer `s`, there exists an unweighted simple connected graph `G` (with
strictly positive degrees) and a list of `s` distinct pairs of distinct vertices `merges` each
having `‖w_{a_i}/d_{a_i} - w_{b_i}/d_{b_i}‖_1 ≤ ε`, yet
`‖Λ(G) - Λ(Ĝ)‖_∞ > (s (s + 1) / 2) * ε`. -/
theorem theorem2_counterexample_forall_steps {s : ℕ} (hs : 1 ≤ s) :
    ∃ (k : ℕ) (G : SimpleGraph (Fin 4 ⊕ Fin k)) (merges : List ((Fin 4 ⊕ Fin k) × (Fin 4 ⊕ Fin k)))
      (ε : ℝ),
      G.Connected ∧
      (SymmetricWeightGraph.ofSimpleGraph G).HasPosDegrees ∧
      merges.length = s ∧
      merges.Nodup ∧
      (∀ p ∈ merges, p.1 ≠ p.2) ∧
      (∀ p ∈ merges, (SymmetricWeightGraph.ofSimpleGraph G).normAdjL1Dist p.1 p.2 ≤ ε) ∧
      ((s : ℝ) * ((s : ℝ) + 1) / 2) * ε <
        SymmetricWeightGraph.spectralInfDist
          (SymmetricWeightGraph.ofSimpleGraph G)
          ((SymmetricWeightGraph.ofSimpleGraph G).liftMerges merges) := by
  let k : ℕ := max (s + 1) (s ^ 2 * (s + 1) ^ 2)
  have hk_ge_s : s + 1 ≤ k := le_max_left _ _
  have hk_ge_sq : s ^ 2 * (s + 1) ^ 2 ≤ k := le_max_right _ _
  have hk1 : 1 ≤ k := by omega
  let twinMerges : List ((Fin 4 ⊕ Fin k) × (Fin 4 ⊕ Fin k)) :=
    (List.finRange (s - 1)).map fun i ↦
      (Sum.inr ⟨i.val, by omega⟩, Sum.inr ⟨i.val + 1, by omega⟩)
  let merges : List ((Fin 4 ⊕ Fin k) × (Fin 4 ⊕ Fin k)) :=
    (Sum.inl 0, Sum.inl 1) :: twinMerges
  let ε : ℝ := 2 / ((k : ℝ) + 1)
  have hlen : merges.length = s := by
    simp only [merges, twinMerges, List.length_cons, List.length_map, List.length_finRange]
    omega
  have hnodup : merges.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      simp only [twinMerges, List.mem_map, List.mem_finRange, true_and] at hmem
      obtain ⟨_, h⟩ := hmem
      exact absurd (congrArg Prod.fst h) (by simp)
    · refine List.Nodup.map ?_ (List.nodup_finRange (s - 1))
      intro a b hab
      have h1 := congrArg (fun p : (Fin 4 ⊕ Fin k) × (Fin 4 ⊕ Fin k) ↦ p.1) hab
      simp only [Sum.inr.injEq, Fin.mk.injEq] at h1
      exact Fin.ext h1
  have hne : ∀ p ∈ merges, p.1 ≠ p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp
    · simp only [twinMerges, List.mem_map, List.mem_finRange, true_and] at hmem
      obtain ⟨i, rfl⟩ := hmem
      intro hEq
      simp only [Sum.inr.injEq, Fin.mk.injEq] at hEq
      omega
  have hbound : ∀ p ∈ merges, (bipartiteTwinLeafGraph k).normAdjL1Dist p.1 p.2 ≤ ε := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · rw [bipartiteTwinLeafGraph_normAdjL1Dist]
    · simp only [twinMerges, List.mem_map, List.mem_finRange, true_and] at hmem
      obtain ⟨i, rfl⟩ := hmem
      rw [((bipartiteTwinLeafGraph k).normAdjL1Dist_eq_zero_iff _ _).mpr
        (bipartiteTwinLeafGraph_common_twins k _ _)]
      dsimp only [ε]
      positivity
  have hlift_eq : (bipartiteTwinLeafGraph k).liftMerges merges =
      (bipartiteTwinLeafGraph k).liftPair (Sum.inl 0) (Sum.inl 1) := by
    let q := SymmetricWeightGraph.mergeProj merges
    have hq01 : q (Sum.inl 0) = q (Sum.inl 1) :=
      (SymmetricWeightGraph.mergeProj_eq_iff merges _ _).mpr
        (Relation.EqvGen.rel _ _ List.mem_cons_self)
    have hclass_inl : ∀ z : Fin 4 ⊕ Fin k,
        (q z = q (Sum.inl 0) ↔ z = Sum.inl 0 ∨ z = Sum.inl 1) ∧
        (q z = q (Sum.inl 2) ↔ z = Sum.inl 2) ∧
        (q z = q (Sum.inl 3) ↔ z = Sum.inl 3) := by
      have hstep : ∀ a b : Fin 4 ⊕ Fin k, (a, b) ∈ merges →
          ((a = Sum.inl 0 ∨ a = Sum.inl 1) ↔ (b = Sum.inl 0 ∨ b = Sum.inl 1)) ∧
          (a = Sum.inl 2 ↔ b = Sum.inl 2) ∧
          (a = Sum.inl 3 ↔ b = Sum.inl 3) := by
        intro a b hab
        rcases List.mem_cons.mp hab with h | h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simp
        · simp only [twinMerges, List.mem_map, List.mem_finRange, true_and] at h
          obtain ⟨i, hi⟩ := h
          rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
          simp
      have heqv_inv : ∀ a b : Fin 4 ⊕ Fin k,
          Relation.EqvGen (fun x y ↦ (x, y) ∈ merges) a b →
          ((a = Sum.inl 0 ∨ a = Sum.inl 1) ↔ (b = Sum.inl 0 ∨ b = Sum.inl 1)) ∧
          (a = Sum.inl 2 ↔ b = Sum.inl 2) ∧
          (a = Sum.inl 3 ↔ b = Sum.inl 3) := by
        intro a b h
        induction h with
        | rel x y hxy => exact hstep x y hxy
        | refl x => simp
        | symm x y _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
        | trans x y z _ _ ih₁ ih₂ =>
            exact ⟨ih₁.1.trans ih₂.1, ih₁.2.1.trans ih₂.2.1, ih₁.2.2.trans ih₂.2.2⟩
      intro z
      refine ⟨⟨fun h ↦ (heqv_inv z (Sum.inl 0)
            ((SymmetricWeightGraph.mergeProj_eq_iff merges _ _).mp h)).1.mpr (Or.inl rfl), ?_⟩,
        ⟨fun h ↦ (heqv_inv z (Sum.inl 2)
            ((SymmetricWeightGraph.mergeProj_eq_iff merges _ _).mp h)).2.1.mpr rfl,
          fun h ↦ by subst h; rfl⟩,
        ⟨fun h ↦ (heqv_inv z (Sum.inl 3)
            ((SymmetricWeightGraph.mergeProj_eq_iff merges _ _).mp h)).2.2.mpr rfl,
          fun h ↦ by subst h; rfl⟩⟩
      rintro (rfl | rfl)
      · rfl
      · exact hq01.symm
    have hfib0 : SymmetricWeightGraph.fiber q (q (Sum.inl 0)) = {Sum.inl 0, Sum.inl 1} := by
      ext z; simp [(hclass_inl z).1, SymmetricWeightGraph.mem_fiber]
    have hfib1 : SymmetricWeightGraph.fiber q (q (Sum.inl 1)) = {Sum.inl 0, Sum.inl 1} := by
      rw [← hq01, hfib0]
    have hfib2 : SymmetricWeightGraph.fiber q (q (Sum.inl 2)) = {Sum.inl 2} := by
      ext z; simp [(hclass_inl z).2.1, SymmetricWeightGraph.mem_fiber]
    have hfib3 : SymmetricWeightGraph.fiber q (q (Sum.inl 3)) = {Sum.inl 3} := by
      ext z; simp [(hclass_inl z).2.2, SymmetricWeightGraph.mem_fiber]
    have hfib_inr : ∀ j : Fin k, ∀ z ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
        ∃ j' : Fin k, z = Sum.inr j' := by
      intro j z hz
      have hqz : q z = q (Sum.inr j) := (SymmetricWeightGraph.mem_fiber q).mp hz
      rcases z with i | j'
      · fin_cases i
        · have := ((hclass_inl (Sum.inr j)).1.mp hqz.symm); simp at this
        · have := ((hclass_inl (Sum.inr j)).1.mp (hqz.symm.trans hq01.symm)); simp at this
        · have := ((hclass_inl (Sum.inr j)).2.1.mp hqz.symm); simp at this
        · have := ((hclass_inl (Sum.inr j)).2.2.mp hqz.symm); simp at this
      · exact ⟨j', rfl⟩
    have hne01 : (Sum.inl 0 : Fin 4 ⊕ Fin k) ≠ Sum.inl 1 := by simp
    ext x y
    rw [SymmetricWeightGraph.liftMerges_eq, SymmetricWeightGraph.lift_weight,
      SymmetricWeightGraph.coarsen_weight, bipartiteTwinLeafGraph_liftPair_weight]
    change (∑ a ∈ SymmetricWeightGraph.fiber q (q x), ∑ b ∈ SymmetricWeightGraph.fiber q (q y),
        (bipartiteTwinLeafGraph k).weight a b) /
        (((SymmetricWeightGraph.fiber q (q x)).card : ℝ) *
          ((SymmetricWeightGraph.fiber q (q y)).card : ℝ)) = _
    rcases x with i | i <;> rcases y with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [hfib0, hfib1, hfib2, hfib3, hne01, bipartiteTwinLeafGraph_weight]
    · have hcard_pos : (0 : ℝ) < ((SymmetricWeightGraph.fiber q (q (Sum.inr j))).card : ℝ) :=
        Nat.cast_pos.mpr (SymmetricWeightGraph.fiber_card_pos q (Sum.inr j))
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [hfib0, Finset.card_pair hne01]
        have hsum : ∑ a ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 4 ⊕ Fin k)),
            ∑ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
              (bipartiteTwinLeafGraph k).weight a b =
            2 * ((SymmetricWeightGraph.fiber q (q (Sum.inr j))).card : ℝ) := by
          rw [Finset.sum_pair hne01]
          have h0 : ∑ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
              (bipartiteTwinLeafGraph k).weight (Sum.inl 0) b =
              ((SymmetricWeightGraph.fiber q (q (Sum.inr j))).card : ℝ) := by
            have hpt : ∀ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
                (bipartiteTwinLeafGraph k).weight (Sum.inl 0) b = 1 := fun b hb ↦ by
              obtain ⟨j', rfl⟩ := hfib_inr j b hb
              exact SymmetricWeightGraph.ofSimpleGraph_weight_of_adj
                (by simp [bipartiteTwinLeafSimpleGraph])
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h1 : ∑ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
              (bipartiteTwinLeafGraph k).weight (Sum.inl 1) b =
              ((SymmetricWeightGraph.fiber q (q (Sum.inr j))).card : ℝ) := by
            have hpt : ∀ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
                (bipartiteTwinLeafGraph k).weight (Sum.inl 1) b = 1 := fun b hb ↦ by
              obtain ⟨j', rfl⟩ := hfib_inr j b hb
              exact SymmetricWeightGraph.ofSimpleGraph_weight_of_adj
                (by simp [bipartiteTwinLeafSimpleGraph])
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h0, h1]; ring
        rw [hsum]; push_cast; field_simp [hcard_pos.ne']
      · rw [hfib1, Finset.card_pair hne01]
        have hsum : ∑ a ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 4 ⊕ Fin k)),
            ∑ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
              (bipartiteTwinLeafGraph k).weight a b =
            2 * ((SymmetricWeightGraph.fiber q (q (Sum.inr j))).card : ℝ) := by
          rw [Finset.sum_pair hne01]
          have h0 : ∑ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
              (bipartiteTwinLeafGraph k).weight (Sum.inl 0) b =
              ((SymmetricWeightGraph.fiber q (q (Sum.inr j))).card : ℝ) := by
            have hpt : ∀ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
                (bipartiteTwinLeafGraph k).weight (Sum.inl 0) b = 1 := fun b hb ↦ by
              obtain ⟨j', rfl⟩ := hfib_inr j b hb
              exact SymmetricWeightGraph.ofSimpleGraph_weight_of_adj
                (by simp [bipartiteTwinLeafSimpleGraph])
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
          have h1 : ∑ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
              (bipartiteTwinLeafGraph k).weight (Sum.inl 1) b =
              ((SymmetricWeightGraph.fiber q (q (Sum.inr j))).card : ℝ) := by
            have hpt : ∀ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
                (bipartiteTwinLeafGraph k).weight (Sum.inl 1) b = 1 := fun b hb ↦ by
              obtain ⟨j', rfl⟩ := hfib_inr j b hb
              exact SymmetricWeightGraph.ofSimpleGraph_weight_of_adj
                (by simp [bipartiteTwinLeafSimpleGraph])
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h0, h1]; ring
        rw [hsum]; push_cast; field_simp [hcard_pos.ne']
      · rw [hfib2, Finset.sum_singleton]
        have hzero : ∑ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
            (bipartiteTwinLeafGraph k).weight (Sum.inl 2) b = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            obtain ⟨j', rfl⟩ := hfib_inr j b hb
            exact SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
              (by simp [bipartiteTwinLeafSimpleGraph])
        rw [hzero, zero_div]
      · rw [hfib3, Finset.sum_singleton]
        have hzero : ∑ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
            (bipartiteTwinLeafGraph k).weight (Sum.inl 3) b = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            obtain ⟨j', rfl⟩ := hfib_inr j b hb
            exact SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
              (by simp [bipartiteTwinLeafSimpleGraph])
        rw [hzero, zero_div]
    · have hcard_pos : (0 : ℝ) < ((SymmetricWeightGraph.fiber q (q (Sum.inr i))).card : ℝ) :=
        Nat.cast_pos.mpr (SymmetricWeightGraph.fiber_card_pos q (Sum.inr i))
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [hfib0, Finset.card_pair hne01]
        have hsum : ∑ a ∈ SymmetricWeightGraph.fiber q (q (Sum.inr i)),
            ∑ b ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 4 ⊕ Fin k)),
              (bipartiteTwinLeafGraph k).weight a b =
            ((SymmetricWeightGraph.fiber q (q (Sum.inr i))).card : ℝ) * 2 := by
          have hpt : ∀ a ∈ SymmetricWeightGraph.fiber q (q (Sum.inr i)),
              ∑ b ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 4 ⊕ Fin k)),
                (bipartiteTwinLeafGraph k).weight a b = 2 := fun a ha ↦ by
            obtain ⟨i', rfl⟩ := hfib_inr i a ha
            rw [Finset.sum_pair hne01, bipartiteTwinLeafGraph_weight, bipartiteTwinLeafGraph_weight]
            norm_num
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
        rw [hsum]; push_cast; field_simp [hcard_pos.ne']
      · rw [hfib1, Finset.card_pair hne01]
        have hsum : ∑ a ∈ SymmetricWeightGraph.fiber q (q (Sum.inr i)),
            ∑ b ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 4 ⊕ Fin k)),
              (bipartiteTwinLeafGraph k).weight a b =
            ((SymmetricWeightGraph.fiber q (q (Sum.inr i))).card : ℝ) * 2 := by
          have hpt : ∀ a ∈ SymmetricWeightGraph.fiber q (q (Sum.inr i)),
              ∑ b ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 4 ⊕ Fin k)),
                (bipartiteTwinLeafGraph k).weight a b = 2 := fun a ha ↦ by
            obtain ⟨i', rfl⟩ := hfib_inr i a ha
            rw [Finset.sum_pair hne01, bipartiteTwinLeafGraph_weight, bipartiteTwinLeafGraph_weight]
            norm_num
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
        rw [hsum]; push_cast; field_simp [hcard_pos.ne']
      · rw [hfib2]
        have hzero : ∑ a ∈ SymmetricWeightGraph.fiber q (q (Sum.inr i)),
            ∑ b ∈ ({Sum.inl 2} : Finset (Fin 4 ⊕ Fin k)),
              (bipartiteTwinLeafGraph k).weight a b = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            obtain ⟨i', rfl⟩ := hfib_inr i a ha
            rw [Finset.sum_singleton]
            exact SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
              (by simp [bipartiteTwinLeafSimpleGraph])
        rw [hzero, zero_div]
      · rw [hfib3]
        have hzero : ∑ a ∈ SymmetricWeightGraph.fiber q (q (Sum.inr i)),
            ∑ b ∈ ({Sum.inl 3} : Finset (Fin 4 ⊕ Fin k)),
              (bipartiteTwinLeafGraph k).weight a b = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            obtain ⟨i', rfl⟩ := hfib_inr i a ha
            rw [Finset.sum_singleton]
            exact SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
              (by simp [bipartiteTwinLeafSimpleGraph])
        rw [hzero, zero_div]
    · have hzero : ∑ a ∈ SymmetricWeightGraph.fiber q (q (Sum.inr i)),
          ∑ b ∈ SymmetricWeightGraph.fiber q (q (Sum.inr j)),
            (bipartiteTwinLeafGraph k).weight a b = 0 :=
        Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
          obtain ⟨i', rfl⟩ := hfib_inr i a ha
          obtain ⟨j', rfl⟩ := hfib_inr j b hb
          exact SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj
            (by simp [bipartiteTwinLeafSimpleGraph])
      rw [hzero, zero_div]
  refine ⟨k, bipartiteTwinLeafSimpleGraph k, merges, ε,
    bipartiteTwinLeafSimpleGraph_connected hk1,
    bipartiteTwinLeafGraph_hasPosDegrees k, hlen, hnodup, hne, hbound, ?_⟩
  change ((s : ℝ) * ((s : ℝ) + 1) / 2) * ε <
      SymmetricWeightGraph.spectralInfDist (bipartiteTwinLeafGraph k)
        ((bipartiteTwinLeafGraph k).liftMerges merges)
  rw [hlift_eq, bipartiteTwinLeafGraph_spectralInfDist]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsk_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk_pos
  have hsq_lt : ((s : ℝ) * ((s : ℝ) + 1)) ^ 2 < (k : ℝ) + 1 := by
    have hcast : ((s ^ 2 * (s + 1) ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_sq
    push_cast at hcast
    nlinarith
  have hlt_sqrt : (s : ℝ) * ((s : ℝ) + 1) < Real.sqrt ((k : ℝ) + 1) := by
    have h1 : ((s : ℝ) * ((s : ℝ) + 1)) ^ 2 < (Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
      rwa [Real.sq_sqrt hk_pos.le]
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hlhs : ((s : ℝ) * ((s : ℝ) + 1) / 2) * ε = ((s : ℝ) * ((s : ℝ) + 1)) / ((k : ℝ) + 1) := by
    dsimp only [ε]; ring
  rw [hlhs, div_lt_div_iff₀ hk_pos hsk_pos]
  have hsq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
    Real.mul_self_sqrt hk_pos.le
  nlinarith [mul_lt_mul_of_pos_right hlt_sqrt hsk_pos, hsq]

end BipartiteFamily

/-! ### 2. Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- **Joint standing-hypothesis non-vacuity witness**: `bipartiteTwinLeafGraph 4` is a connected,
loopless, simple-graph-induced 8-vertex graph with strictly positive degrees and a nontrivial
pairwise merge witnessing the hypotheses of `theorem1_repaired_sqrt`,
`theorem1_repaired_sqrt_loopless_nonadj`, `charpoly_normLaplacian_lift`,
`mem_range_normLapEigenvalue_lift_of_mem_coarsen`, and `theorem2_repaired_sqrt`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (G : SymmetricWeightGraph (Fin 4 ⊕ Fin 4)) (u v : Fin 4 ⊕ Fin 4),
      G.Connected ∧
      G.HasPosDegrees ∧
      u ≠ v ∧
      0 < G.normAdjL1Dist u v ∧
      0 < SymmetricWeightGraph.spectralInfDist G (G.liftPair u v) := by
  refine ⟨bipartiteTwinLeafGraph 4, Sum.inl 0, Sum.inl 1,
    bipartiteTwinLeafGraph_connected (by omega),
    bipartiteTwinLeafGraph_hasPosDegrees 4, by decide, ?_, ?_⟩
  · rw [bipartiteTwinLeafGraph_normAdjL1Dist]; norm_num
  · rw [bipartiteTwinLeafGraph_spectralInfDist]; positivity

/-- **Regular-graph non-vacuity witness** for `theorem1_regular_linear`: the 4-cycle `C_4` on
`Fin 4` is a connected `2`-regular unweighted simple graph where merging adjacent vertices `(0, 1)`
has positive discrepancy `2` and satisfies `‖Λ - Λ̂‖_∞ ≤ 2`. -/
theorem regular_linear_nonvacuous :
    ∃ (G : SymmetricWeightGraph (Fin 4)) (u v : Fin 4),
      G.Connected ∧
      (∀ x : Fin 4, G.weightedDegree x = 2) ∧
      u ≠ v ∧
      0 < G.normAdjL1Dist u v ∧
      SymmetricWeightGraph.spectralInfDist G (G.liftPair u v) ≤ G.normAdjL1Dist u v := by
  let C4 : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩ }
  let G := SymmetricWeightGraph.ofSimpleGraph C4
  have hconn : C4.Connected := by
    have h01 : C4.Adj 0 1 := Or.inl (by decide)
    have h12 : C4.Adj 1 2 := Or.inl (by decide)
    have h23 : C4.Adj 2 3 := Or.inl (by decide)
    have hreach : ∀ v : Fin 4, C4.Reachable 0 v := by
      intro v; fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hreg : ∀ x : Fin 4, G.weightedDegree x = 2 := by
    intro x
    rw [SymmetricWeightGraph.weightedDegree_eq_sum, Fin.sum_univ_four]
    fin_cases x <;>
      simp [G, SymmetricWeightGraph.ofSimpleGraph_weight_of_adj,
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj, C4] <;>
      norm_num
  refine ⟨G, 0, 1, (SymmetricWeightGraph.ofSimpleGraph_connected_iff C4).mpr hconn, hreg,
    by decide, ?_, SymmetricWeightGraph.theorem1_regular_linear (by norm_num) hreg le_rfl⟩
  rw [SymmetricWeightGraph.normAdjL1Dist_eq_sum, Fin.sum_univ_four]
  simp only [SymmetricWeightGraph.normAdjVec_apply, hreg]
  have hw00 : G.weight 0 0 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
  have hw10 : G.weight 1 0 = 1 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inr (by decide))
  have hw01 : G.weight 0 1 = 1 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inl (by decide))
  have hw11 : G.weight 1 1 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
  have hw02 : G.weight 0 2 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
  have hw12 : G.weight 1 2 = 1 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inl (by decide))
  have hw03 : G.weight 0 3 = 1 :=
    SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inr (by decide))
  have hw13 : G.weight 1 3 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
  rw [hw00, hw10, hw01, hw11, hw02, hw12, hw03, hw13]
  norm_num

/-- **Regular-graph disjoint multi-merge non-vacuity witness** for
`theorem2_regular_disjoint_linear`: merging the two vertex-disjoint edges `[(0, 1), (2, 3)]` of
`C_4` gives `‖Λ - Λ̂‖_∞ ≤ 2 * 2`. -/
theorem regular_disjoint_linear_nonvacuous :
    ∃ (G : SymmetricWeightGraph (Fin 4)) (merges : List (Fin 4 × Fin 4)),
      G.Connected ∧
      (∀ x : Fin 4, G.weightedDegree x = 2) ∧
      merges.length = 2 ∧
      merges.Pairwise (fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∀ p ∈ merges, 0 < G.normAdjL1Dist p.1 p.2) ∧
      SymmetricWeightGraph.spectralInfDist G (G.liftMerges merges) ≤ 4 := by
  let C4 : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩ }
  let G := SymmetricWeightGraph.ofSimpleGraph C4
  have hconn : C4.Connected := by
    have h01 : C4.Adj 0 1 := Or.inl (by decide)
    have h12 : C4.Adj 1 2 := Or.inl (by decide)
    have h23 : C4.Adj 2 3 := Or.inl (by decide)
    have hreach : ∀ v : Fin 4, C4.Reachable 0 v := by
      intro v; fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hreg : ∀ x : Fin 4, G.weightedDegree x = 2 := by
    intro x
    rw [SymmetricWeightGraph.weightedDegree_eq_sum, Fin.sum_univ_four]
    fin_cases x <;>
      simp [G, SymmetricWeightGraph.ofSimpleGraph_weight_of_adj,
        SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj, C4] <;>
      norm_num
  have h01 : G.normAdjL1Dist 0 1 = 2 := by
    rw [SymmetricWeightGraph.normAdjL1Dist_eq_sum, Fin.sum_univ_four]
    simp only [SymmetricWeightGraph.normAdjVec_apply, hreg]
    have hw00 : G.weight 0 0 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
    have hw10 : G.weight 1 0 = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inr (by decide))
    have hw01 : G.weight 0 1 = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inl (by decide))
    have hw11 : G.weight 1 1 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
    have hw02 : G.weight 0 2 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
    have hw12 : G.weight 1 2 = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inl (by decide))
    have hw03 : G.weight 0 3 = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inr (by decide))
    have hw13 : G.weight 1 3 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
    rw [hw00, hw10, hw01, hw11, hw02, hw12, hw03, hw13]
    norm_num
  have h23 : G.normAdjL1Dist 2 3 = 2 := by
    rw [SymmetricWeightGraph.normAdjL1Dist_eq_sum, Fin.sum_univ_four]
    simp only [SymmetricWeightGraph.normAdjVec_apply, hreg]
    have hw20 : G.weight 2 0 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
    have hw30 : G.weight 3 0 = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inl (by decide))
    have hw21 : G.weight 2 1 = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inr (by decide))
    have hw31 : G.weight 3 1 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
    have hw22 : G.weight 2 2 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
    have hw32 : G.weight 3 2 = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inr (by decide))
    have hw23 : G.weight 2 3 = 1 :=
      SymmetricWeightGraph.ofSimpleGraph_weight_of_adj (Or.inl (by decide))
    have hw33 : G.weight 3 3 = 0 := SymmetricWeightGraph.ofSimpleGraph_weight_of_not_adj (by decide)
    rw [hw20, hw30, hw21, hw31, hw22, hw32, hw23, hw33]
    norm_num
  have hdisj : ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)).Pairwise
      fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    decide
  have hmerges : ∀ p ∈ ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)), G.normAdjL1Dist p.1 p.2 ≤ 2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> linarith
  have hspec :=
    SymmetricWeightGraph.theorem2_regular_disjoint_linear (by norm_num) hreg hdisj hmerges
  refine ⟨G, [(0, 1), (2, 3)], (SymmetricWeightGraph.ofSimpleGraph_connected_iff C4).mpr hconn,
    hreg, rfl, hdisj, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> linarith
  · norm_num at hspec
    exact hspec

end NonVacuity

end Papers.arxiv_2204_11757
