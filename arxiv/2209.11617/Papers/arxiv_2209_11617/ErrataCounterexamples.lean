module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Piet Van Mieghem, "Linear
   Clustering Process on Networks", arXiv:2209.11617 (v1), https://arxiv.org/abs/2209.11617.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11617.ModularityAndClustering
public import Papers.arxiv_2209_11617.SpectralConvergence

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

Compiling counterexamples on genuine connected, non-isolated simple graphs for every source
statement discrepancy in `arXiv:2209.11617v1`, together with joint intended-domain witnesses on
non-regular and non-bipartite graphs (`pathThreeGraph` and `diamondGraph`).

## Main declarations

* Concrete graph models: `pathThreeGraph` (`P_3`), `diamondGraph` (`K_4 - e`).
* Joint non-vacuity witnesses: `joint_witness_diamond_strict_triangle`,
  `joint_witness_pathThree_convergence`.
* Counterexamples: `erratum_prop1_neg_entry`, `erratum_prop1_neg_diag`,
  `erratum_prop1_under_prop3_bounds`, `erratum_prop2_disconnected_support`,
  `erratum_prop2_bipartite_zero_diag`, `erratum_generator_below_neg_one`,
  `erratum_prop3_denom_zero`, `erratum_prop3_alpha_exceeds_vertex`,
  `erratum_prop3_delta_exceeds_bound`, `erratum_spectral_expansion_sqrt_N`,
  `erratum_relabeling_transpose_order`, `erratum_alg1_suffix_index`,
  `erratum_appendixA_omitted_constants`, `erratum_continuous_endpoints_attained`,
  `erratum_continuous_positive_eigenvalue`, `erratum_deflated_generator_largest_eig`.

## Source correspondence

Disproves the unguarded or mistyped claims across Sections 3.3–3.4, 4.2, 6.1.2, and Appendices
B–D of `arXiv:2209.11617v1`, and witnesses joint satisfiability of the repaired theorems.
-/

public section

open Filter Finset Matrix Polynomial SimpleGraph
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2209_11617

section ConcreteGraphs

/-- The path graph `P_3` on `Fin 3` with edges `0-1` and `1-2`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

theorem pathThreeGraph_adj (i j : Fin 3) :
    pathThreeGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rfl

instance instDecidableRelPathThreeGraphAdj : DecidableRel pathThreeGraph.Adj := fun i j ↦
  decidable_of_iff
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    (pathThreeGraph_adj i j).symm

theorem pathThreeGraph_connected : pathThreeGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons (by decide : pathThreeGraph.Adj 0 1) Walk.nil⟩
  · exact ⟨Walk.cons (by decide : pathThreeGraph.Adj 0 1)
      (Walk.cons (by decide : pathThreeGraph.Adj 1 2) Walk.nil)⟩
  · exact ⟨Walk.cons (by decide : pathThreeGraph.Adj 1 0) Walk.nil⟩
  · exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons (by decide : pathThreeGraph.Adj 1 2) Walk.nil⟩
  · exact ⟨Walk.cons (by decide : pathThreeGraph.Adj 2 1)
      (Walk.cons (by decide : pathThreeGraph.Adj 1 0) Walk.nil)⟩
  · exact ⟨Walk.cons (by decide : pathThreeGraph.Adj 2 1) Walk.nil⟩
  · exact ⟨Walk.nil⟩

theorem pathThreeGraph_degree (i : Fin 3) :
    pathThreeGraph.degree i = if i = 1 then 2 else 1 := by
  fin_cases i <;> decide

theorem pathThreeGraph_minDegree : pathThreeGraph.minDegree = 1 := by
  refine le_antisymm ?_ ?_
  · simpa [pathThreeGraph_degree] using pathThreeGraph.minDegree_le_degree 0
  · obtain ⟨v, hv⟩ := pathThreeGraph.exists_minimal_degree_vertex
    rw [hv, pathThreeGraph_degree]; split_ifs <;> decide

theorem pathThreeGraph_maxDegree : pathThreeGraph.maxDegree = 2 := by
  refine le_antisymm ?_ ?_
  · exact pathThreeGraph.maxDegree_le_of_forall_degree_le 2 fun v ↦ by
      rw [pathThreeGraph_degree]; split_ifs <;> decide
  · simpa [pathThreeGraph_degree] using pathThreeGraph.degree_le_maxDegree 1

/-- The diamond graph `K_4 - (0, 3)` on `Fin 4`, a connected non-regular graph with triangles. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬(i = 0 ∧ j = 3) ∧ ¬(i = 3 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem diamondGraph_adj (i j : Fin 4) :
    diamondGraph.Adj i j ↔ i ≠ j ∧ ¬(i = 0 ∧ j = 3) ∧ ¬(i = 3 ∧ j = 0) := by
  rfl

instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj := fun i j ↦
  decidable_of_iff (i ≠ j ∧ ¬(i = 0 ∧ j = 3) ∧ ¬(i = 3 ∧ j = 0)) (diamondGraph_adj i j).symm

theorem diamondGraph_connected : diamondGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact ⟨Walk.nil⟩
  · by_cases hadj : diamondGraph.Adj u v
    · exact ⟨Walk.cons hadj Walk.nil⟩
    · have h1u : diamondGraph.Adj u 1 := by
        fin_cases u <;> fin_cases v <;> simp_all [diamondGraph_adj]
      have h1v : diamondGraph.Adj 1 v := by
        fin_cases u <;> fin_cases v <;> simp_all [diamondGraph_adj]
      exact ⟨Walk.cons h1u (Walk.cons h1v Walk.nil)⟩

theorem diamondGraph_not_isBipartite : ¬diamondGraph.IsBipartite := by
  rintro ⟨c⟩
  have h01 : (c 0).1 ≠ (c 1).1 := Fin.val_ne_of_ne (c.valid (by decide : diamondGraph.Adj 0 1))
  have h12 : (c 1).1 ≠ (c 2).1 := Fin.val_ne_of_ne (c.valid (by decide : diamondGraph.Adj 1 2))
  have h02 : (c 0).1 ≠ (c 2).1 := Fin.val_ne_of_ne (c.valid (by decide : diamondGraph.Adj 0 2))
  have hc0 := (c 0).isLt
  have hc1 := (c 1).isLt
  have hc2 := (c 2).isLt
  omega

theorem diamondGraph_degree (i : Fin 4) :
    diamondGraph.degree i = if i = 0 ∨ i = 3 then 2 else 3 := by
  fin_cases i <;> decide

theorem diamondGraph_minDegree : diamondGraph.minDegree = 2 := by
  refine le_antisymm ?_ ?_
  · simpa [diamondGraph_degree] using diamondGraph.minDegree_le_degree 0
  · obtain ⟨v, hv⟩ := diamondGraph.exists_minimal_degree_vertex
    rw [hv, diamondGraph_degree]; split_ifs <;> decide

theorem diamondGraph_maxDegree : diamondGraph.maxDegree = 3 := by
  refine le_antisymm ?_ ?_
  · exact diamondGraph.maxDegree_le_of_forall_degree_le 3 fun v ↦ by
      rw [diamondGraph_degree]; split_ifs <;> decide
  · simpa [diamondGraph_degree] using diamondGraph.degree_le_maxDegree 1

end ConcreteGraphs

section JointNonVacuity

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma list_ofFn_eq_of_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {L : List ℝ} (hL : L.Pairwise (· ≥ ·))
    (hchar : A.charpoly = (L.map fun r ↦ Polynomial.X - Polynomial.C r).prod) :
    List.ofFn hA.eigenvalues₀ = L := by
  have hroots : A.charpoly.roots = (L : Multiset ℝ) := by
    rw [hchar, ← Multiset.prod_coe, ← Multiset.map_coe]
    exact Polynomial.roots_multiset_prod_X_sub_C (L : Multiset ℝ)
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, hroots]
  simp only [RCLike.re_to_real, Multiset.map_id', Multiset.coe_sort]
  exact List.mergeSort_of_pairwise (by simpa [List.sortedGE_iff_pairwise] using hL)

private lemma exists_eigenvalue_of_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0)
    (heig : A *ᵥ v = μ • v) : ∃ j : V, hA.eigenvalues j = μ := by
  by_contra hne; push Not at hne
  let y : EuclideanSpace ℝ V := WithLp.toLp 2 v
  have hy_ne : y ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  have hzero : ∀ j : V, ⟪hA.eigenvectorBasis j, y⟫_ℝ = 0 := fun j ↦ by
    let bj : V → ℝ := ⇑(hA.eigenvectorBasis j)
    have h1 : bj ⬝ᵥ (A *ᵥ v) = μ * (bj ⬝ᵥ v) := by rw [heig, dotProduct_smul, smul_eq_mul]
    have h2 : bj ⬝ᵥ (A *ᵥ v) = hA.eigenvalues j * (bj ⬝ᵥ v) := by
      have hsym : bj ᵥ* A = A *ᵥ bj := by
        calc bj ᵥ* A = Aᵀ *ᵥ bj := (Matrix.mulVec_transpose A bj).symm
          _ = A *ᵥ bj := by rw [hA.isSymm.eq]
      rw [dotProduct_mulVec, hsym, hA.mulVec_eigenvectorBasis j, smul_dotProduct, smul_eq_mul]
    have hdot : bj ⬝ᵥ v = 0 :=
      (mul_eq_zero.mp (by linarith : (μ - hA.eigenvalues j) * (bj ⬝ᵥ v) = 0)).resolve_left
        (sub_ne_zero.mpr (hne j).symm)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hdot
  have hnorm0 : ‖y‖ ^ 2 = 0 := by
    rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right y]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]
  exact hy_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Joint non-vacuity witness on the non-regular, non-bipartite `diamondGraph` at
`(α = 1 / 2, δ = 1 / 8)`: all hypotheses of `prop_alpha_delta_of_triangle`,
`prop_M_eigenvalues_of_strict_triangle`, and `prop_L_eigenvalues_strict` hold jointly. -/
theorem joint_witness_diamond_strict_triangle :
    diamondGraph.Connected ∧ ¬diamondGraph.IsBipartite ∧
      diamondGraph.minDegree < diamondGraph.maxDegree ∧
      lcpOperator diamondGraph (1 / 2) (1 / 8) ∈ Matrix.rowStochastic ℝ (Fin 4) ∧
      (lcpWeightMatrix diamondGraph (1 / 2) (1 / 8)).supportSimpleGraph = diamondGraph ∧
      (∀ i : Fin 4, 0 < lcpOperator diamondGraph (1 / 2) (1 / 8) i i) ∧
      (isHermitian_lcpOperator diamondGraph (1 / 2) (1 / 8)).eigenvalues₀ 0 = 1 ∧
      (∀ k : Fin 4, 0 < k.1 →
        |(isHermitian_lcpOperator diamondGraph (1 / 2) (1 / 8)).eigenvalues₀ k| < 1) := by
  have hmin1 : 1 ≤ diamondGraph.minDegree := by rw [diamondGraph_minDegree]; decide
  have hmax1 : 1 < diamondGraph.maxDegree := by rw [diamondGraph_maxDegree]; decide
  have htri₁ : (1 / 8 : ℝ) * ((diamondGraph.maxDegree : ℝ) - 1) < (1 / 2 : ℝ) := by
    rw [diamondGraph_maxDegree]; norm_num
  have htri₂ : (1 / 2 : ℝ) + ((1 / 8 : ℝ) / 2) *
      (1 - (diamondGraph.minDegree : ℝ) / (diamondGraph.maxDegree : ℝ)) < 1 := by
    rw [diamondGraph_minDegree, diamondGraph_maxDegree]; norm_num
  have hstoch := (prop_alpha_delta_of_triangle diamondGraph hmin1 hmax1 (by norm_num) (by norm_num)
    htri₁.le htri₂.le).1
  obtain ⟨hsupp, hdiag, h0, hstrict⟩ := prop_M_eigenvalues_of_strict_triangle diamondGraph
    diamondGraph_connected (by decide) (by norm_num) (by norm_num) htri₁ htri₂
  refine ⟨diamondGraph_connected, diamondGraph_not_isBipartite,
    by rw [diamondGraph_minDegree, diamondGraph_maxDegree]; decide,
    hstoch, hsupp, hdiag, h0, hstrict⟩

private lemma pathThree_lcpWeightMatrix_apply (α δ : ℝ) (i j : Fin 3) :
    lcpWeightMatrix pathThreeGraph α δ i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        then (α - δ / 2) / 2 else 0 := by
  by_cases hij : pathThreeGraph.Adj i j
  · have hdeg : ∀ v : Fin 3, 0 < pathThreeGraph.degree v := fun v ↦ by
      rw [pathThreeGraph_degree]; split_ifs <;> decide
    have hadj_iff : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) :=
      (pathThreeGraph_adj i j).mp hij
    have hc : (commonNeighborFinset pathThreeGraph j i).card = 0 := by
      rcases hadj_iff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rw [commonNeighborFinset_def]; decide
    have hsum : pathThreeGraph.degree i + pathThreeGraph.degree j = 3 := by
      rcases hadj_iff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [pathThreeGraph_degree]
    have hprod : pathThreeGraph.degree i * pathThreeGraph.degree j = 2 := by
      rcases hadj_iff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [pathThreeGraph_degree]
    have hdi := degree_eq_card_diff_add_card_common pathThreeGraph i j
    have hdj := degree_eq_card_diff_add_card_common pathThreeGraph j i
    rw [commonNeighborFinset_comm, hc, add_zero] at hdi
    rw [hc, add_zero] at hdj
    rw [lcpWeightMatrix_apply_of_adj _ hdeg _ _ hij, hc]
    simp only [hadj_iff, ↓reduceIte]
    have hd_sum : ((diffNeighbors pathThreeGraph j i).card : ℝ) +
        (diffNeighbors pathThreeGraph i j).card = 3 := by
      exact_mod_cast (by omega :
        (diffNeighbors pathThreeGraph j i).card + (diffNeighbors pathThreeGraph i j).card = 3)
    have hd_prod : ((pathThreeGraph.degree i : ℝ) * (pathThreeGraph.degree j : ℝ)) = 2 := by
      exact_mod_cast hprod
    rw [hd_sum, hd_prod]
    ring
  · have hadj_iff : ¬((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
        (i = 2 ∧ j = 1)) := by
      simpa [pathThreeGraph_adj] using hij
    rw [lcpWeightMatrix_apply_of_not_adj _ _ _ hij]
    simp only [hadj_iff, ↓reduceIte]

/-- Joint non-vacuity witness for the main spectral convergence theorem
`tendsto_lcpTrajectory_scaled_of_strict_triangle` on `pathThreeGraph` at `(α = 1 / 2, δ = 1 / 8)`
with `x₀ = lcpInitPos 3 = [1, 2, 3]ᵀ` (distinct eigenvalues `1 > 25 / 32 > 11 / 32 > 0`). -/
theorem joint_witness_pathThree_convergence :
    pathThreeGraph.Connected ∧ pathThreeGraph.minDegree < pathThreeGraph.maxDegree ∧
      (isHermitian_lcpOperator pathThreeGraph (1 / 2) (1 / 8)).eigenvalues₀ 1 ≠ 0 ∧
      lcpEigenvector pathThreeGraph (1 / 2) (1 / 8) 1 ⬝ᵥ lcpInitPos 3 ≠ 0 ∧
      (∀ j : Fin 3, 2 ≤ j.1 →
        |(isHermitian_lcpOperator pathThreeGraph (1 / 2) (1 / 8)).eigenvalues₀ j| <
          |(isHermitian_lcpOperator pathThreeGraph (1 / 2) (1 / 8)).eigenvalues₀ 1|) ∧
      Tendsto (lcpScaledTrajectory pathThreeGraph (by decide) (1 / 2) (1 / 8) (lcpInitPos 3))
        atTop (𝓝 (lcpEigenvector pathThreeGraph (1 / 2) (1 / 8) 1)) := by
  have hM := isHermitian_lcpOperator pathThreeGraph (1 / 2) (1 / 8)
  have hM_eq : lcpOperator pathThreeGraph (1 / 2) (1 / 8) =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then (if i = 1 then 18 / 32 else 25 / 32)
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
          then 7 / 32 else 0 := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    all_goals
      first
      | (rw [lcpOperator_apply_self, Fin.sum_univ_three]
         simp_rw [pathThree_lcpWeightMatrix_apply]; norm_num)
      | (rw [lcpOperator_apply_of_ne _ _ _ (by decide), pathThree_lcpWeightMatrix_apply]
         norm_num)
  have hchar : (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charpoly =
      ([1, (25 / 32 : ℝ), 11 / 32].map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    have hcm : ∀ i j : Fin 3, (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix i j =
        if i = j then Polynomial.X - Polynomial.C (if i = 1 then 18 / 32 else 25 / 32)
        else -Polynomial.C (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
          (i = 2 ∧ j = 1) then (7 / 32 : ℝ) else 0) := fun i j ↦ by
      rw [Matrix.charmatrix_apply, hM_eq]; by_cases hij : i = j <;> simp [hij]
    have hc : (2 : ℝ[X]) * (Polynomial.C (7 / 32 : ℝ) * Polynomial.C (7 / 32 : ℝ)) =
        Polynomial.C (49 / 512 : ℝ) := by
      rw [show (2 : ℝ[X]) = Polynomial.C 2 from rfl, ← Polynomial.C_mul, ← Polynomial.C_mul]
      norm_num
    have hquad : (Polynomial.X - Polynomial.C (18 / 32 : ℝ)) *
        (Polynomial.X - Polynomial.C (25 / 32 : ℝ)) - Polynomial.C (49 / 512 : ℝ) =
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (11 / 32 : ℝ)) := by
      have hs : Polynomial.C (18 / 32 : ℝ) + Polynomial.C (25 / 32 : ℝ) =
          Polynomial.C (1 : ℝ) + Polynomial.C (11 / 32 : ℝ) := by
        rw [← Polynomial.C_add, ← Polynomial.C_add]; norm_num
      have hp : Polynomial.C (18 / 32 : ℝ) * Polynomial.C (25 / 32 : ℝ) -
          Polynomial.C (49 / 512 : ℝ) = Polynomial.C (1 : ℝ) * Polynomial.C (11 / 32 : ℝ) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_mul]; norm_num
      linear_combination -Polynomial.X * hs + hp
    have hdet :
        (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 0 0 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 1 1 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 2 2 -
          (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 0 0 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 1 2 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 2 1 -
          (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 0 1 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 1 0 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 2 2 +
          (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 0 1 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 1 2 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 2 0 +
          (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 0 2 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 1 0 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 2 1 -
          (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 0 2 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 1 1 *
            (lcpOperator pathThreeGraph (1 / 2) (1 / 8)).charmatrix 2 0 =
        (Polynomial.X - Polynomial.C (25 / 32 : ℝ)) *
          ((Polynomial.X - Polynomial.C (18 / 32 : ℝ)) *
            (Polynomial.X - Polynomial.C (25 / 32 : ℝ)) -
            (2 : ℝ[X]) * (Polynomial.C (7 / 32 : ℝ) * Polynomial.C (7 / 32 : ℝ))) := by
      simp only [hcm]; simp; ring
    rw [hdet, hc, hquad]; simp; ring
  have heigList : List.ofFn hM.eigenvalues₀ = [1, (25 / 32 : ℝ), 11 / 32] :=
    list_ofFn_eq_of_charpoly hM (by norm_num) hchar
  have hμ1 : hM.eigenvalues₀ 1 = 25 / 32 := by
    have h := congrArg (fun l : List ℝ ↦ l[1]?) heigList
    simp only [List.getElem?_ofFn, Fintype.card_fin, Nat.reduceLT, ↓reduceDIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h
  have hμ2 : hM.eigenvalues₀ 2 = 11 / 32 := by
    have h := congrArg (fun l : List ℝ ↦ l[2]?) heigList
    simp only [List.getElem?_ofFn, Fintype.card_fin, Nat.reduceLT, ↓reduceDIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h
  have hμ1_ne : hM.eigenvalues₀ 1 ≠ 0 := by rw [hμ1]; norm_num
  have hgap : ∀ j : Fin 3, 2 ≤ j.1 → |hM.eigenvalues₀ j| < |hM.eigenvalues₀ 1| := by
    intro j hj
    have hj_val : j.1 = 2 := by omega
    have hj2 : (⟨j.1, by simp⟩ : Fin (Fintype.card (Fin 3))) = 2 :=
      Fin.ext (by simp [hj_val])
    change |hM.eigenvalues₀ ⟨j.1, by simp⟩| < |hM.eigenvalues₀ 1|
    rw [hj2, hμ1, hμ2]; norm_num
  have hx₀ : lcpEigenvector pathThreeGraph (1 / 2) (1 / 8) 1 ⬝ᵥ lcpInitPos 3 ≠ 0 := by
    let v₁ := lcpEigenvector pathThreeGraph (1 / 2) (1 / 8) 1
    have hv1_eig : lcpOperator pathThreeGraph (1 / 2) (1 / 8) *ᵥ v₁ = (25 / 32 : ℝ) • v₁ := by
      have h := lcpOperator_mulVec_lcpEigenvector pathThreeGraph (1 / 2) (1 / 8) 1
      change lcpOperator pathThreeGraph (1 / 2) (1 / 8) *ᵥ v₁ = hM.eigenvalues₀ 1 • v₁ at h
      rwa [hμ1] at h
    have hrow0 : (25 / 32 : ℝ) * v₁ 0 + (7 / 32 : ℝ) * v₁ 1 = (25 / 32 : ℝ) * v₁ 0 := by
      have := congrFun hv1_eig 0; rw [hM_eq] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have hrow2 : (7 / 32 : ℝ) * v₁ 1 + (25 / 32 : ℝ) * v₁ 2 = (25 / 32 : ℝ) * v₁ 2 := by
      have := congrFun hv1_eig 2; rw [hM_eq] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have hv1_1 : v₁ 1 = 0 := by linarith
    have hsum1 : (1 : Fin 3 → ℝ) ⬝ᵥ v₁ = 0 :=
      dotProduct_one_lcpEigenvector_eq_zero_of_ne_one pathThreeGraph (by rw [hμ1]; norm_num)
    have hv1_02 : v₁ 0 + v₁ 1 + v₁ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hsum1
    have hv1_2 : v₁ 2 = -v₁ 0 := by linarith
    have hv1_norm : v₁ ⬝ᵥ v₁ = 1 := by simp [v₁, lcpEigenvector_dotProduct_eq]
    have hv1_0_ne : v₁ 0 ≠ 0 := fun h0 ↦ by
      have h20 : v₁ 2 = 0 := by linarith
      have : v₁ ⬝ᵥ v₁ = 0 := by
        simp [dotProduct, Fin.sum_univ_three, h0, hv1_1, h20]
      linarith
    have hdot : v₁ ⬝ᵥ lcpInitPos 3 = -2 * v₁ 0 := by
      simp [dotProduct, Fin.sum_univ_three, hv1_1, hv1_2]; ring
    rw [show lcpEigenvector pathThreeGraph (1 / 2) (1 / 8) 1 ⬝ᵥ lcpInitPos 3 =
      v₁ ⬝ᵥ lcpInitPos 3 from rfl, hdot]
    exact mul_ne_zero (by norm_num) hv1_0_ne
  have htri₁ : (1 / 8 : ℝ) * ((pathThreeGraph.maxDegree : ℝ) - 1) < (1 / 2 : ℝ) := by
    rw [pathThreeGraph_maxDegree]; norm_num
  have htri₂ : (1 / 2 : ℝ) + ((1 / 8 : ℝ) / 2) *
      (1 - (pathThreeGraph.minDegree : ℝ) / (pathThreeGraph.maxDegree : ℝ)) < 1 := by
    rw [pathThreeGraph_minDegree, pathThreeGraph_maxDegree]; norm_num
  exact ⟨pathThreeGraph_connected,
    by rw [pathThreeGraph_minDegree, pathThreeGraph_maxDegree]; decide,
    hμ1_ne, hx₀, hgap,
    tendsto_lcpTrajectory_scaled_of_strict_triangle pathThreeGraph pathThreeGraph_connected
      (by norm_num) (by norm_num) (by norm_num) htri₁ htri₂ hμ1_ne hx₀ hgap⟩

end JointNonVacuity

section ErrataCounterexamples

/-- **Erratum 1a (Property 1)**: on `P_3` with `α = 0, δ = 1`, `M 0 1 < 0`. -/
theorem erratum_prop1_neg_entry :
    lcpOperator pathThreeGraph 0 1 0 1 < 0 := by
  rw [lcpOperator_apply_of_ne _ _ _ (by decide), pathThree_lcpWeightMatrix_apply]
  norm_num

/-- **Erratum 1b (Property 1)**: on `P_3` with `α = 2, δ = 0`, `M 1 1 < 0`. -/
theorem erratum_prop1_neg_diag :
    lcpOperator pathThreeGraph 2 0 1 1 < 0 := by
  rw [lcpOperator_apply_self, Fin.sum_univ_three]
  simp_rw [pathThree_lcpWeightMatrix_apply]
  norm_num

/-- **Erratum 1c (Property 1 & Property 3)**: `α = 0, δ = 4 / 5` on `P_3` obeys Property 3's
uncoupled bounds `\eqref{bounds_alpha}`–`\eqref{bounds_delta}` yet `M 0 1 < 0`. -/
theorem erratum_prop1_under_prop3_bounds :
    ((0 : ℝ) ≤ (0 : ℝ) ∧
        (0 : ℝ) ≤ ((pathThreeGraph.maxDegree : ℝ) - 1) /
          ((pathThreeGraph.maxDegree : ℝ) -
            (1 + (pathThreeGraph.minDegree : ℝ) / (pathThreeGraph.maxDegree : ℝ)) / 2)) ∧
      ((0 : ℝ) ≤ (4 / 5 : ℝ) ∧
        (4 / 5 : ℝ) ≤ ((pathThreeGraph.maxDegree : ℝ) -
          (1 + (pathThreeGraph.minDegree : ℝ) / (pathThreeGraph.maxDegree : ℝ)) / 2)⁻¹) ∧
      lcpOperator pathThreeGraph 0 (4 / 5) 0 1 < 0 := by
  refine ⟨⟨le_rfl, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · rw [pathThreeGraph_minDegree, pathThreeGraph_maxDegree]; norm_num
  · rw [pathThreeGraph_minDegree, pathThreeGraph_maxDegree]; norm_num
  · rw [lcpOperator_apply_of_ne _ _ _ (by decide), pathThree_lcpWeightMatrix_apply]
    norm_num

private lemma connected_completeGraph_fin {n : ℕ} [NeZero n] :
    (completeGraph (Fin n)).Connected :=
  ⟨fun u v ↦ if huv : u = v then ⟨huv ▸ Walk.nil⟩ else ⟨Walk.cons huv Walk.nil⟩⟩

private lemma cycleFour_card_commonNeighborFinset {i j : Fin 4}
    (hij : (cycleGraph 4).Adj i j) :
    (commonNeighborFinset (cycleGraph 4) i j).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_commonNeighborFinset] at hk
  rcases hk with ⟨hik, hjk⟩
  rw [SimpleGraph.cycleGraph_adj'] at hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> revert hij hik hjk <;> decide

private lemma cycleFour_lcpWeightMatrix_diag_eq_zero (c : ℝ) :
    lcpWeightMatrix (cycleGraph 4) c c = 0 := by
  have hdeg : ∀ i : Fin 4, 0 < (cycleGraph 4).degree i := fun i ↦ by
    rw [SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)]; decide
  ext i j
  by_cases hij : (cycleGraph 4).Adj i j
  · rw [lcpWeightMatrix_apply_of_adj _ hdeg _ _ hij]
    have hd_i : (cycleGraph 4).degree i = 2 :=
      SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)
    have hd_j : (cycleGraph 4).degree j = 2 :=
      SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := j)
    have hc : (commonNeighborFinset (cycleGraph 4) j i).card = 0 :=
      cycleFour_card_commonNeighborFinset hij.symm
    have hdi := degree_eq_card_diff_add_card_common (cycleGraph 4) i j
    have hdj := degree_eq_card_diff_add_card_common (cycleGraph 4) j i
    rw [commonNeighborFinset_comm, hc, add_zero, hd_i] at hdi
    rw [hc, add_zero, hd_j] at hdj
    rw [hc, ← hdi, ← hdj, hd_i, hd_j]; simp; ring
  · rw [lcpWeightMatrix_apply_of_not_adj _ _ _ hij]; rfl

/-- **Erratum 2a (Property 2)**: on `C_4` with `α = 1, δ = 1`, `M = 1`, so `1` is not simple and
`\|μ_1\| = 1` even though `M` is nonnegative and `C_4` is connected. -/
theorem erratum_prop2_disconnected_support :
    (cycleGraph 4).Connected ∧
      lcpOperator (cycleGraph 4) 1 1 = 1 ∧
      |(isHermitian_lcpOperator (cycleGraph 4) 1 1).eigenvalues₀ 1| = 1 := by
  have hW : lcpWeightMatrix (cycleGraph 4) 1 1 = 0 :=
    cycleFour_lcpWeightMatrix_diag_eq_zero 1
  have hM1 : lcpOperator (cycleGraph 4) 1 1 = 1 := by
    simp [lcpOperator_def, lcpGenerator_def, hW]
  have heig : (isHermitian_lcpOperator (cycleGraph 4) 1 1).eigenvalues₀ 1 = 1 := by
    have hL : List.ofFn (isHermitian_lcpOperator (cycleGraph 4) 1 1).eigenvalues₀ =
        [(1 : ℝ), 1, 1, 1] := by
      refine list_ofFn_eq_of_charpoly _ (by norm_num) ?_
      rw [hM1, Matrix.charpoly_one]; simp; ring
    have h := congrArg (fun l : List ℝ ↦ l[1]?) hL
    simp only [List.getElem?_ofFn, Fintype.card_fin, Nat.reduceLT, ↓reduceDIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h
  have hconn : (cycleGraph 4).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h01 : (cycleGraph 4).Adj 0 1 := by rw [SimpleGraph.cycleGraph_adj']; decide
    have h12 : (cycleGraph 4).Adj 1 2 := by rw [SimpleGraph.cycleGraph_adj']; decide
    have h23 : (cycleGraph 4).Adj 2 3 := by rw [SimpleGraph.cycleGraph_adj']; decide
    have h03 : (cycleGraph 4).Adj 0 3 := by rw [SimpleGraph.cycleGraph_adj']; decide
    fin_cases u <;> fin_cases v
    · exact ⟨Walk.nil⟩
    · exact ⟨Walk.cons h01 Walk.nil⟩
    · exact ⟨Walk.cons h01 (Walk.cons h12 Walk.nil)⟩
    · exact ⟨Walk.cons h03 Walk.nil⟩
    · exact ⟨Walk.cons h01.symm Walk.nil⟩
    · exact ⟨Walk.nil⟩
    · exact ⟨Walk.cons h12 Walk.nil⟩
    · exact ⟨Walk.cons h12 (Walk.cons h23 Walk.nil)⟩
    · exact ⟨Walk.cons h12.symm (Walk.cons h01.symm Walk.nil)⟩
    · exact ⟨Walk.cons h12.symm Walk.nil⟩
    · exact ⟨Walk.nil⟩
    · exact ⟨Walk.cons h23 Walk.nil⟩
    · exact ⟨Walk.cons h03.symm Walk.nil⟩
    · exact ⟨Walk.cons h23.symm (Walk.cons h12.symm Walk.nil)⟩
    · exact ⟨Walk.cons h23.symm Walk.nil⟩
    · exact ⟨Walk.nil⟩
  exact ⟨hconn, hM1, by rw [heig]; norm_num⟩

/-- **Erratum 2b (Property 2 & `-1 < β_j < 0`)**: on `K_2` with `α = 1, δ = 0`, `M` is nonnegative
with connected weight support `K_2`, yet `-1` is an eigenvalue of `M` and `-2` of `L_W`. -/
theorem erratum_prop2_bipartite_zero_diag :
    (∀ i j : Fin 2, 0 ≤ lcpOperator (completeGraph (Fin 2)) 1 0 i j) ∧
      (lcpWeightMatrix (completeGraph (Fin 2)) 1 0).supportSimpleGraph.Connected ∧
      |(isHermitian_lcpOperator (completeGraph (Fin 2)) 1 0).eigenvalues₀ 1| = 1 ∧
      ∃ j : Fin 2, (isHermitian_lcpGenerator (completeGraph (Fin 2)) 1 0).eigenvalues j = -2 := by
  have hdeg : ∀ i : Fin 2, 0 < (completeGraph (Fin 2)).degree i := fun i ↦ by
    fin_cases i <;> decide
  have hc01 : (commonNeighborFinset (completeGraph (Fin 2)) 0 1).card = 0 := by
    rw [commonNeighborFinset_def]; decide
  have hc10 : (commonNeighborFinset (completeGraph (Fin 2)) 1 0).card = 0 := by
    rw [commonNeighborFinset_def]; decide
  have hd : ∀ i : Fin 2, (completeGraph (Fin 2)).degree i = 1 := fun i ↦ by
    fin_cases i <;> decide
  have hW : lcpWeightMatrix (completeGraph (Fin 2)) 1 0 = (completeGraph (Fin 2)).adjMatrix ℝ := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp
    · rw [lcpWeightMatrix_apply_of_adj _ hdeg _ _ (by decide), hc10, hd 0, hd 1]; simp
    · rw [lcpWeightMatrix_apply_of_adj _ hdeg _ _ (by decide), hc01, hd 0, hd 1]; simp
    · simp
  have hM : lcpOperator (completeGraph (Fin 2)) 1 0 = (completeGraph (Fin 2)).adjMatrix ℝ := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [lcpOperator_apply_self, lcpOperator_apply_of_ne, hW, Fin.sum_univ_two]
  have hsupp : (lcpWeightMatrix (completeGraph (Fin 2)) 1 0).supportSimpleGraph =
      completeGraph (Fin 2) := by
    rw [hW]; ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hnn : ∀ i j : Fin 2, 0 ≤ lcpOperator (completeGraph (Fin 2)) 1 0 i j := by
    intro i j; rw [hM]; simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hL_eig : lcpGenerator (completeGraph (Fin 2)) 1 0 *ᵥ ![1, -1] =
      (-2 : ℝ) • ![1, -1] := by
    ext i; rcases fin2_cases i with rfl | rfl <;>
      simp [lcpGenerator_def, hW, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hchar : (lcpOperator (completeGraph (Fin 2)) 1 0).charpoly =
      ([(1 : ℝ), -1].map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [hM, Matrix.charpoly, Matrix.det_fin_two]
    simp; ring
  have hL := list_ofFn_eq_of_charpoly
    (isHermitian_lcpOperator (completeGraph (Fin 2)) 1 0) (by norm_num) hchar
  have h1 : (isHermitian_lcpOperator (completeGraph (Fin 2)) 1 0).eigenvalues₀ 1 = -1 := by
    have h := congrArg (fun l : List ℝ ↦ l[1]?) hL
    simp only [List.getElem?_ofFn, Fintype.card_fin, Nat.reduceLT, ↓reduceDIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h
  exact ⟨hnn, by rw [hsupp]; exact connected_completeGraph_fin,
    by rw [h1]; norm_num,
    exists_eigenvalue_of_mulVec (isHermitian_lcpGenerator _ 1 0)
      (fun h ↦ by have := congrFun h 0; norm_num at this) hL_eig⟩

/-- **Erratum 2c (`-1 < β_j < 0`, L443)**: even on non-bipartite `K_3` with `α = 1, δ = 0` where
`M ≥ 0` and `W` has connected non-bipartite support, `L_W` has eigenvalue `-3 / 2 < -1`. -/
theorem erratum_generator_below_neg_one :
    (∀ i j : Fin 3, 0 ≤ lcpOperator (completeGraph (Fin 3)) 1 0 i j) ∧
      (lcpWeightMatrix (completeGraph (Fin 3)) 1 0).supportSimpleGraph.Connected ∧
      ¬(lcpWeightMatrix (completeGraph (Fin 3)) 1 0).supportSimpleGraph.IsBipartite ∧
      ∃ j : Fin 3, (isHermitian_lcpGenerator (completeGraph (Fin 3)) 1 0).eigenvalues j < -1 := by
  have hdeg : ∀ i : Fin 3, 0 < (completeGraph (Fin 3)).degree i := fun i ↦ by
    fin_cases i <;> decide
  have hW : ∀ i j : Fin 3, lcpWeightMatrix (completeGraph (Fin 3)) 1 0 i j =
      if i = j then 0 else (1 / 2 : ℝ) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [lcpWeightMatrix_apply_of_adj _ hdeg _ _ hij]
      have hc : (commonNeighborFinset (completeGraph (Fin 3)) j i).card = 1 := by
        rw [commonNeighborFinset_def]
        fin_cases i <;> fin_cases j <;> simp at hij <;> decide
      have hd : ∀ v : Fin 3, (completeGraph (Fin 3)).degree v = 2 := fun v ↦ by
        fin_cases v <;> decide
      rw [hc, hd i, hd j]; simp [hij]; norm_num
  have hnn : ∀ i j : Fin 3, 0 ≤ lcpOperator (completeGraph (Fin 3)) 1 0 i j := by
    intro i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [lcpOperator_apply_self, lcpOperator_apply_of_ne, hW, Fin.sum_univ_three] <;> norm_num
  have hsupp : (lcpWeightMatrix (completeGraph (Fin 3)) 1 0).supportSimpleGraph =
      completeGraph (Fin 3) := by
    ext i j
    rw [(isSymm_lcpWeightMatrix (completeGraph (Fin 3)) 1 0).supportSimpleGraph_adj, hW]
    by_cases hij : i = j <;> simp [hij]
  have hnbip : ¬(completeGraph (Fin 3)).IsBipartite := by
    rintro ⟨c⟩
    have h01 : (c 0).1 ≠ (c 1).1 :=
      Fin.val_ne_of_ne (c.valid (by decide : (completeGraph (Fin 3)).Adj 0 1))
    have h12 : (c 1).1 ≠ (c 2).1 :=
      Fin.val_ne_of_ne (c.valid (by decide : (completeGraph (Fin 3)).Adj 1 2))
    have h02 : (c 0).1 ≠ (c 2).1 :=
      Fin.val_ne_of_ne (c.valid (by decide : (completeGraph (Fin 3)).Adj 0 2))
    have hc0 := (c 0).isLt
    have hc1 := (c 1).isLt
    have hc2 := (c 2).isLt
    omega
  have hL_eig : lcpGenerator (completeGraph (Fin 3)) 1 0 *ᵥ ![1, -1, 0] =
      (-3 / 2 : ℝ) • ![1, -1, 0] := by
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [lcpGenerator_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hW] <;> norm_num
  obtain ⟨j, hj⟩ := exists_eigenvalue_of_mulVec (isHermitian_lcpGenerator _ 1 0)
    (fun h ↦ by have := congrFun h 0; norm_num at this) hL_eig
  exact ⟨hnn, by rw [hsupp]; exact connected_completeGraph_fin, by rwa [hsupp],
    ⟨j, by rw [hj]; norm_num⟩⟩

/-- **Erratum 3a (Property 3)**: on `K_2`, `d_max = d_min = 1`, so the denominator vanishes. -/
theorem erratum_prop3_denom_zero :
    ((completeGraph (Fin 2)).maxDegree : ℝ) -
      (1 + ((completeGraph (Fin 2)).minDegree : ℝ) /
        ((completeGraph (Fin 2)).maxDegree : ℝ)) / 2 = 0 := by
  have hmin : (completeGraph (Fin 2)).minDegree = 1 := by
    refine le_antisymm (le_trans ((completeGraph (Fin 2)).minDegree_le_degree 0) (by decide)) ?_
    obtain ⟨v, hv⟩ := (completeGraph (Fin 2)).exists_minimal_degree_vertex
    rw [hv]; fin_cases v <;> decide
  have hmax : (completeGraph (Fin 2)).maxDegree = 1 := by
    refine le_antisymm ((completeGraph (Fin 2)).maxDegree_le_of_forall_degree_le 1 fun v ↦ by
      fin_cases v <;> decide) ?_
    exact le_trans (by decide : 1 ≤ (completeGraph (Fin 2)).degree 0)
      ((completeGraph (Fin 2)).degree_le_maxDegree 0)
  rw [hmin, hmax]; norm_num

/-- **Erratum 3b (Property 3)**: on `P_3` with `α = 1, δ = 0`, `M ∈ rowStochastic` yet `α` exceeds
the upper bound `(d_max - 1) / (d_max - (1 + d_min / d_max) / 2) = 4 / 5`. -/
theorem erratum_prop3_alpha_exceeds_vertex :
    lcpOperator pathThreeGraph 1 0 ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      ((pathThreeGraph.maxDegree : ℝ) - 1) / ((pathThreeGraph.maxDegree : ℝ) -
        (1 + (pathThreeGraph.minDegree : ℝ) / (pathThreeGraph.maxDegree : ℝ)) / 2) < 1 := by
  refine ⟨(lcpOperator_mem_rowStochastic_iff pathThreeGraph 1 0).mpr ⟨fun i j _ ↦ ?_, fun i ↦ ?_⟩,
    ?_⟩
  · rw [pathThree_lcpWeightMatrix_apply]; split_ifs <;> norm_num
  · rcases fin3_cases i with rfl | rfl | rfl <;>
      · rw [Fin.sum_univ_three]; simp_rw [pathThree_lcpWeightMatrix_apply]; norm_num
  · rw [pathThreeGraph_minDegree, pathThreeGraph_maxDegree]; norm_num

/-- **Erratum 3c (Property 3)**: on `C_4` with `α = 2, δ = 2`, `M ∈ rowStochastic` yet `α > 1`
and `δ > (d_max - (1 + d_min / d_max) / 2)⁻¹`. -/
theorem erratum_prop3_delta_exceeds_bound :
    lcpOperator (cycleGraph 4) 2 2 ∈ Matrix.rowStochastic ℝ (Fin 4) ∧
      ((cycleGraph 4).maxDegree : ℝ) -
        (1 + ((cycleGraph 4).minDegree : ℝ) / ((cycleGraph 4).maxDegree : ℝ)) / 2 = 1 ∧
      (((cycleGraph 4).maxDegree : ℝ) -
        (1 + ((cycleGraph 4).minDegree : ℝ) / ((cycleGraph 4).maxDegree : ℝ)) / 2)⁻¹ < 2 := by
  have hW : lcpWeightMatrix (cycleGraph 4) 2 2 = 0 :=
    cycleFour_lcpWeightMatrix_diag_eq_zero 2
  have hmin : (cycleGraph 4).minDegree = 2 := by
    refine le_antisymm ?_ ?_
    · exact le_trans ((cycleGraph 4).minDegree_le_degree 0)
        (by rw [SimpleGraph.cycleGraph_degree_three_le (n := 1)])
    · obtain ⟨v, hv⟩ := (cycleGraph 4).exists_minimal_degree_vertex
      rw [hv, SimpleGraph.cycleGraph_degree_three_le (n := 1)]
  have hmax : (cycleGraph 4).maxDegree = 2 := by
    refine le_antisymm ((cycleGraph 4).maxDegree_le_of_forall_degree_le 2 fun v ↦ by
      rw [SimpleGraph.cycleGraph_degree_three_le (n := 1)]) ?_
    exact le_trans (by rw [SimpleGraph.cycleGraph_degree_three_le (n := 1)])
      ((cycleGraph 4).degree_le_maxDegree 0)
  refine ⟨(lcpOperator_mem_rowStochastic_iff (cycleGraph 4) 2 2).mpr
    ⟨fun i j _ ↦ by rw [hW]; simp, fun i ↦ by rw [hW]; simp⟩,
    by rw [hmin, hmax]; norm_num, by rw [hmin, hmax]; norm_num⟩

/-- **Erratum 4 (`\eqref{solution_positionvector_in_terms_eigenvalues}`)**: subtracting
`(uᵀ x[0] / √N) u` instead of `(uᵀ x[0] / N) u` fails on `K_2` with `α = 1 / 2, δ = 0, x₀ = 1`. -/
theorem erratum_spectral_expansion_sqrt_N :
    let G := completeGraph (Fin 2)
    lcpTrajectory G (1 / 2) 0 (1 : Fin 2 → ℝ) 0 -
        (((1 : Fin 2 → ℝ) ⬝ᵥ (1 : Fin 2 → ℝ)) / Real.sqrt 2) • (1 : Fin 2 → ℝ) ≠
      ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ((isHermitian_lcpOperator G (1 / 2) 0).eigenvalues₀ j ^ 0 *
          (lcpEigenvector G (1 / 2) 0 j ⬝ᵥ (1 : Fin 2 → ℝ))) • lcpEigenvector G (1 / 2) 0 j := by
  intro G hEq
  have hdeg : ∀ i : Fin 2, 0 < G.degree i := fun i ↦ by fin_cases i <;> decide
  have hd : ∀ i : Fin 2, G.degree i = 1 := fun i ↦ by fin_cases i <;> decide
  have hW01 : lcpWeightMatrix G (1 / 2) 0 0 1 = 1 / 2 := by
    rw [lcpWeightMatrix_apply_of_adj _ hdeg _ _ (by decide)]
    have hc : (commonNeighborFinset G 1 0).card = 0 := by rw [commonNeighborFinset_def]; decide
    rw [hc, hd 0, hd 1]; norm_num
  have hW10 : lcpWeightMatrix G (1 / 2) 0 1 0 = 1 / 2 :=
    ((isSymm_lcpWeightMatrix G (1 / 2) 0).apply 1 0).symm.trans hW01
  have h0 : (isHermitian_lcpOperator G (1 / 2) 0).eigenvalues₀ 0 = 1 :=
    lcpOperator_eigenvalues₀_zero_eq_one G fun i j ↦ by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · rw [lcpOperator_apply_self, Fin.sum_univ_two, lcpWeightMatrix_diag, hW01]; norm_num
      · rw [lcpOperator_apply_of_ne _ _ _ (by decide), hW01]; norm_num
      · rw [lcpOperator_apply_of_ne _ _ _ (by decide), hW10]; norm_num
      · rw [lcpOperator_apply_self, Fin.sum_univ_two, lcpWeightMatrix_diag, hW10]; norm_num
  have hsimple : ∀ v : Fin 2 → ℝ, lcpOperator G (1 / 2) 0 *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c := by
    intro v hv
    have hv0 := congrFun hv 0
    simp only [lcpOperator_def, lcpGenerator_def, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply] at hv0
    have hw : (lcpWeightMatrix G (1 / 2) 0 *ᵥ v) 0 -
        (lcpWeightMatrix G (1 / 2) 0 *ᵥ 1) 0 * v 0 = 0 := by linarith
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lcpWeightMatrix_diag, hW01,
      Pi.one_apply] at hw
    exact ⟨v 0, funext fun i ↦ by rcases fin2_cases i with rfl | rfl <;> [rfl; linarith]⟩
  have htrue := lcpTrajectory_spectral_expansion G hdeg h0 hsimple (1 : Fin 2 → ℝ) 0
  have hzero : ∀ p, (⟨0, p⟩ : Fin (Fintype.card (Fin 2))) = 0 := fun _ ↦ Fin.ext (by simp)
  simp_rw [hzero] at htrue
  have hdiff : lcpTrajectory G (1 / 2) 0 (1 : Fin 2 → ℝ) 0 -
      (((1 : Fin 2 → ℝ) ⬝ᵥ (1 : Fin 2 → ℝ)) / (Fintype.card (Fin 2) : ℝ)) • (1 : Fin 2 → ℝ) =
      lcpTrajectory G (1 / 2) 0 (1 : Fin 2 → ℝ) 0 -
        (((1 : Fin 2 → ℝ) ⬝ᵥ (1 : Fin 2 → ℝ)) / Real.sqrt 2) • (1 : Fin 2 → ℝ) :=
    htrue.trans hEq.symm
  have hval := congrArg (fun f : Fin 2 → ℝ ↦ f 0) (sub_right_inj.mp hdiff)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, dotProduct, Fin.sum_univ_two,
    Fintype.card_fin] at hval
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_eq : Real.sqrt 2 = 2 := by
    have h1 : (2 : ℝ) / 2 = 2 / Real.sqrt 2 := by linarith
    have h2 := congrArg (Real.sqrt 2 * ·) h1
    rw [mul_div_cancel₀ _ hsqrt_pos.ne'] at h2
    linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- **Erratum 5 (`\eqref{Eq_Relabeled_A_and_d}` & `\eqref{Eq_modularity_2}`)**: `Rᵀ A R` fails
to match `R d` and yields incorrect modularity under non-involution 3-cycle `σ` on `P_3`. -/
theorem erratum_relabeling_transpose_order :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let R := permMatrixOfRelabel σ
    (Rᵀ * pathThreeGraph.adjMatrix ℝ * R) *ᵥ (1 : Fin 3 → ℝ) ≠
        R *ᵥ (fun i ↦ (pathThreeGraph.degree i : ℝ)) ∧
      (2 * (pathThreeGraph.edgeFinset.card : ℝ))⁻¹ * ((1 : Fin 3 → ℝ) ⬝ᵥ
        (((Rᵀ * pathThreeGraph.adjMatrix ℝ * R) ⊙
            (Rᵀ * modularityMatrixC (fun i : Fin 3 ↦ decide (i = 2)) * R) -
          (2 * (pathThreeGraph.edgeFinset.card : ℝ))⁻¹ •
            (Matrix.vecMulVec (R *ᵥ (fun i ↦ (pathThreeGraph.degree i : ℝ)))
              (R *ᵥ (fun i ↦ (pathThreeGraph.degree i : ℝ))) ⊙
              (Rᵀ * modularityMatrixC (fun i : Fin 3 ↦ decide (i = 2)) * R))) *ᵥ
          (1 : Fin 3 → ℝ))) ≠
        modularity pathThreeGraph (fun i : Fin 3 ↦ decide (i = 2)) := by
  intro σ R
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 0 := by decide
  have hR_apply : ∀ a b : Fin 3, R a b = if σ a = b then 1 else 0 := fun a b ↦ by
    rw [show R = σ.permMatrix ℝ from permMatrixOfRelabel_def σ, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp [eq_comm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, hR_apply,
      Fin.sum_univ_three, hσ0, hσ1, hσ2, pathThreeGraph_degree] at h0
    norm_num [pathThreeGraph_adj] at h0
  · have hcard : pathThreeGraph.edgeFinset.card = 2 := by decide
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.hadamard_apply, Matrix.mul_apply, Matrix.transpose_apply, hR_apply,
      Matrix.vecMulVec_apply, modularityMatrixC_apply, Fin.sum_univ_three, hσ0, hσ1, hσ2,
      pathThreeGraph_degree, hcard, modularity_def] at h
    norm_num [pathThreeGraph_adj] at h

/-- **Erratum 6 (Algorithm `\ref{alg:cluster-estimation}`)**: `p_0 + q_0` does not equal the
split modularity at border `r = 0` on `K_2`, and `q_0 ≠ q_1` (wrong recursive threshold). -/
theorem erratum_alg1_suffix_index :
    let G := completeGraph (Fin 2)
    let A := G.adjMatrix ℝ
    let d : Fin 2 → ℝ := fun i ↦ (G.degree i : ℝ)
    let L : ℝ := (G.edgeFinset.card : ℝ)
    algPrefixMod A d L 0 + algSuffixMod A d L 0 ≠
        modularity G (fun v : Fin 2 ↦ decide (v.1 ≤ 0)) ∧
      algSuffixMod A d L 0 ≠ algSuffixMod A d L 1 := by
  intro G A d L
  have hL : L = 1 := by simp [L, show G.edgeFinset.card = 1 by decide]
  have hdeg : ∀ i : Fin 2, G.degree i = 1 := fun i ↦ by fin_cases i <;> decide
  have hd : ∀ i : Fin 2, d i = 1 := fun i ↦ by simp [d, hdeg i]
  have hp0 : algPrefixMod A d L 0 = -1 / 4 := by
    change algPrefixMod A d L ⟨0, by decide⟩ = -1 / 4
    rw [algPrefixMod_zero, hd ⟨0, by decide⟩, hL]; norm_num
  have hq1 : algSuffixMod A d L 1 = -1 / 4 := by
    have hlast : algSuffixMod A d L ⟨1, by decide⟩ = -(d ⟨1, by decide⟩ ^ 2) / (2 * L) ^ 2 := by
      simpa using algSuffixMod_last A d L (by decide)
    change algSuffixMod A d L ⟨1, by decide⟩ = -1 / 4
    rw [hlast, hd ⟨1, by decide⟩, hL]; norm_num
  have hq0 : algSuffixMod A d L 0 = 0 := by
    change algSuffixMod A d L ⟨0, by decide⟩ = 0
    rw [algSuffixMod_pred A d L (k := 0) (by decide)]
    have hq1' : algSuffixMod A d L ⟨1, by decide⟩ = -1 / 4 := hq1
    have hback : algBackwardDeg d ⟨1, by decide⟩ = d ⟨1, by decide⟩ := by
      simpa using algBackwardDeg_last d (by decide)
    have hsumA : ∑ j ∈ Finset.Ici (⟨0, by decide⟩ : Fin 2), A j ⟨0, by decide⟩ = 1 := by
      rw [show Finset.Ici (⟨0, by decide⟩ : Fin 2) = Finset.univ by ext j; simp]
      rw [Fin.sum_univ_two]
      simp [A, SimpleGraph.adjMatrix_apply]
      have h10 : G.Adj 1 0 := by decide
      simp [h10]
    rw [hq1', hback, hd ⟨0, by decide⟩, hd ⟨1, by decide⟩, hL, hsumA]
    norm_num
  have hmod : modularity G (fun v : Fin 2 ↦ decide (v.1 ≤ 0)) = -1 / 2 := by
    rw [modularity_def]
    simp [Fin.sum_univ_two, show G.edgeFinset.card = 1 by decide, hdeg]; norm_num
  exact ⟨by rw [hp0, hq0, hmod]; norm_num, by rw [hq0, hq1]; norm_num⟩

/-- **Erratum 7 (`\eqref{gov_eq_node_level_extended}`, L963)**: omitting `+1` and `-2` in
Appendix A produces `0` instead of `1` on `K_2` with `α = 1, δ = 0, x = [0, 1]ᵀ`. -/
theorem erratum_appendixA_omitted_constants :
    let G := completeGraph (Fin 2)
    let x : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    (lcpStep G 1 0 x 0 - x 0 = 1) ∧
      (∑ j : Fin 2, (G.adjMatrix ℝ 0 j / ((G.degree 0 : ℝ) * (G.degree j : ℝ))) *
        (x j - x 0) * ((1 : ℝ) * ((commonNeighborFinset G j 0).card : ℝ) -
          (1 / 2 : ℝ) * (0 : ℝ) *
            (((diffNeighbors G j 0).card : ℝ) + ((diffNeighbors G 0 j).card : ℝ)))) = 0 := by
  intro G x
  have h10 : (commonNeighborFinset G 1 0).card = 0 := by rw [commonNeighborFinset_def]; decide
  have hd : ∀ i : Fin 2, G.degree i = 1 := fun i ↦ by fin_cases i <;> decide
  have hnbr : G.neighborFinset 0 = {1} := by decide
  refine ⟨?_, ?_⟩
  · rw [lcpStep_def, hnbr, Finset.sum_singleton, h10, hd 0, hd 1]
    simp [x]
  · simp [Fin.sum_univ_two, h10]

/-- **Erratum 8a (Appendix B entry interval L920–921)**: the open interval endpoints are attained on
`K_3` (`τ = 1`, upper endpoint `τ / d_i`) and `C_4` (`τ = 0`, lower endpoint). -/
theorem erratum_continuous_endpoints_attained :
    lcpWeightMatrix (completeGraph (Fin 3)) 1 1 0 1 =
        (1 : ℝ) / ((completeGraph (Fin 3)).degree 0 : ℝ) ∧
      lcpWeightMatrix (cycleGraph 4) 0 1 0 1 =
        -((((cycleGraph 4).degree 0 : ℝ) + (cycleGraph 4).degree 1) / 2 - 1) /
          (((cycleGraph 4).degree 0 : ℝ) * ((cycleGraph 4).degree 1 : ℝ)) := by
  have hdeg3 : ∀ i : Fin 3, 0 < (completeGraph (Fin 3)).degree i := fun i ↦ by
    fin_cases i <;> decide
  have hdeg4 : ∀ i : Fin 4, 0 < (cycleGraph 4).degree i := fun i ↦ by
    rw [SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)]; decide
  refine ⟨?_, ?_⟩
  · rw [lcpWeightMatrix_apply_of_adj _ hdeg3 _ _ (by decide)]
    have hc : (commonNeighborFinset (completeGraph (Fin 3)) 1 0).card = 1 := by
      rw [commonNeighborFinset_def]; decide
    have hd1 : (diffNeighbors (completeGraph (Fin 3)) 1 0).card = 1 := by
      rw [diffNeighbors_def]; decide
    have hd0 : (diffNeighbors (completeGraph (Fin 3)) 0 1).card = 1 := by
      rw [diffNeighbors_def]; decide
    have hd3 : ∀ i : Fin 3, (completeGraph (Fin 3)).degree i = 2 := fun i ↦ by
      fin_cases i <;> decide
    rw [hc, hd1, hd0, hd3 0, hd3 1]; norm_num
  · have hadj : (cycleGraph 4).Adj 0 1 := by rw [SimpleGraph.cycleGraph_adj']; decide
    rw [lcpWeightMatrix_apply_of_adj _ hdeg4 _ _ hadj]
    have hd4 : ∀ i : Fin 4, (cycleGraph 4).degree i = 2 := fun i ↦
      SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)
    have hc : (commonNeighborFinset (cycleGraph 4) 1 0).card = 0 :=
      cycleFour_card_commonNeighborFinset hadj.symm
    have hdi := degree_eq_card_diff_add_card_common (cycleGraph 4) 0 1
    have hdj := degree_eq_card_diff_add_card_common (cycleGraph 4) 1 0
    rw [commonNeighborFinset_comm, hc, add_zero, hd4 0] at hdi
    rw [hc, add_zero, hd4 1] at hdj
    rw [hc, ← hdi, ← hdj, hd4 0, hd4 1]; norm_num

private lemma pathThree_lcpGenerator_mulVec (α δ : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    (lcpGenerator pathThreeGraph α δ *ᵥ v) i =
      ∑ j : Fin 3, lcpWeightMatrix pathThreeGraph α δ i j * (v j - v i) := by
  rw [lcpGenerator_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- **Erratum 8b (Appendix B steady state, L955)**: at `τ = 0` on `P_3`, the continuous-time
generator `H = lcpGenerator P_3 0 1` has a strictly positive eigenvalue. -/
theorem erratum_continuous_positive_eigenvalue :
    ∃ j : Fin 3, 0 < (isHermitian_lcpGenerator pathThreeGraph 0 1).eigenvalues j := by
  have hH : lcpGenerator pathThreeGraph 0 1 *ᵥ ![1, 0, -1] =
      (1 / 4 : ℝ) • ![1, 0, -1] := by
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      · rw [pathThree_lcpGenerator_mulVec, Fin.sum_univ_three]
        simp_rw [pathThree_lcpWeightMatrix_apply]
        norm_num
  obtain ⟨j, hj⟩ := exists_eigenvalue_of_mulVec (isHermitian_lcpGenerator pathThreeGraph 0 1)
    (fun h ↦ by have := congrFun h 0; norm_num at this) hH
  exact ⟨j, by rw [hj]; norm_num⟩

/-- **Erratum 8c (Section 6.1.2 deflated generator, L758)**: `L_W` has largest eigenvalue `0`
(not `1`), and `L_W - (1 / N) u uᵀ` sends `u` to `-u` whose magnitude `1` exceeds `|β_2| = 1 / 8`
on `P_3` at `α = 1 / 4, δ = 0`. -/
theorem erratum_deflated_generator_largest_eig :
    let D := lcpGenerator pathThreeGraph (1 / 4) 0 -
      ((3 : ℝ)⁻¹) • Matrix.vecMulVec (1 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)
    lcpGenerator pathThreeGraph (1 / 4) 0 *ᵥ (1 : Fin 3 → ℝ) ≠ (1 : Fin 3 → ℝ) ∧
      D *ᵥ (1 : Fin 3 → ℝ) = (-1 : ℝ) • (1 : Fin 3 → ℝ) ∧
      D *ᵥ ![1, 0, -1] = (-1 / 8 : ℝ) • ![1, 0, -1] ∧
      (|(-1 / 8 : ℝ)| < |(-1 : ℝ)|) := by
  intro D
  have hD1 : D *ᵥ (1 : Fin 3 → ℝ) = (-1 : ℝ) • (1 : Fin 3 → ℝ) := by
    rw [show D = lcpGenerator pathThreeGraph (1 / 4) 0 -
      ((3 : ℝ)⁻¹) • Matrix.vecMulVec (1 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) from rfl,
      Matrix.sub_mulVec, lcpGenerator_mulVec_one, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    ext i; simp [dotProduct]
  have hD2 : D *ᵥ ![1, 0, -1] = (-1 / 8 : ℝ) • ![1, 0, -1] := by
    rw [show D = lcpGenerator pathThreeGraph (1 / 4) 0 -
      ((3 : ℝ)⁻¹) • Matrix.vecMulVec (1 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) from rfl,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    have hdot : (1 : Fin 3 → ℝ) ⬝ᵥ ![1, 0, -1] = 0 := by
      simp [dotProduct, Fin.sum_univ_three]
    simp only [hdot, MulOpposite.op_zero, zero_smul, smul_zero, sub_zero]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      · rw [pathThree_lcpGenerator_mulVec, Fin.sum_univ_three]
        simp_rw [pathThree_lcpWeightMatrix_apply]
        norm_num
  refine ⟨fun h ↦ ?_, hD1, hD2, by norm_num⟩
  have := congrFun (h.symm.trans (lcpGenerator_mulVec_one pathThreeGraph (1 / 4) 0)) 0
  norm_num at this

end ErrataCounterexamples

end Papers.arxiv_2209_11617
