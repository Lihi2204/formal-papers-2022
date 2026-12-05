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

public import PaperLib.Combinatorics.SpectralGraph.WeightedRayleigh
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2209_11617.DiscreteLCP

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Spectral Convergence and Repaired Property 2 for the Linear Clustering Process

Formalizes repaired Property 2 (`\label{prop_M_eigenvalues}` and Appendix
`\label{sec_prop_M_eigenvalues}`), coordinate-shift invariance, and the repaired spectral
expansion and convergence (`\eqref{solution_positionvector_in_terms_eigenvalues}` and
`\eqref{position_vector_versus_y_2}`) of Jokić and Van Mieghem (`arXiv:2209.11617v1`) under
standard Lean axioms.

## Main declarations

* Nonnegativity spectral enclosure: `abs_eigenvalue_le_one_of_nonneg`,
  `abs_lcpOperator_eigenvalues_le_one`, `abs_lcpOperator_eigenvalues₀_le_one`,
  `lcpOperator_eigenvalues₀_eq_one_add`, `lcpGenerator_eigenvalues₀_bounds`,
  `lcpOperator_eigenvalues₀_zero_eq_one`, `lcpGenerator_eigenvalues₀_zero_eq_zero`.
* Quadratic forms and repaired Property 2:
  `dotProduct_one_sub_lcpOperator_mulVec`, `dotProduct_one_add_lcpOperator_mulVec`,
  `lcpOperator_eigenspace_one`, `lcpOperator_eigenspace_neg_one`, `prop_M_eigenvalues_strict`,
  `prop_L_eigenvalues_strict`, `prop_M_eigenvalues_of_strict_triangle`.
* Shift invariance and spectral convergence: `lcpStep_add_const`, `lcpTrajectory_add_const`,
  `lcpOperator_mulVec_sub`, `lcpTrajectory_succ_sub`, `lcpEigenvectorBasis`, `lcpEigenvector`,
  `lcpOperator_mulVec_lcpEigenvector`, `lcpEigenvector_dotProduct_eq`,
  `dotProduct_one_lcpEigenvector_eq_zero`, `lcpEigenvector_zero_proj`,
  `lcpTrajectory_spectral_expansion`, `lcpSubdominantRadius`, `lcpScaledTrajectory`,
  `lcpTrajectory_scaled_sub_eigenvector_bound`, `tendsto_lcpTrajectory_scaled`,
  `tendsto_lcpTrajectory_scaled_of_strict_triangle`.

## Source correspondence

Formalizes Section 3.3 (`\label{prop_M_eigenvalues}`, shift invariance, and
`\eqref{solution_positionvector_in_terms_eigenvalues}`–`\eqref{position_vector_versus_y_2}`) and
Appendix B of `arXiv:2209.11617v1`.

## Formalization Notes

Property 2 fails without connectivity and aperiodicity (positive diagonal or non-bipartite
support); it is proved under `∀ i j, 0 ≤ M i j`, `W.supportSimpleGraph.Connected`, and
`(∃ i, 0 < M i i) ∨ ¬W.supportSimpleGraph.IsBipartite`, as well as on the interior of the
linear feasibility triangle. Equations `\eqref{solution_positionvector_in_terms_eigenvalues}` and
`\eqref{position_vector_versus_y_2}` subtract `(uᵀ x[0] / N) u` rather than `(uᵀ x[0] / √N) u`.
-/

public section

open Filter Finset Matrix SimpleGraph
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2209_11617

section SpectralEnclosure

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_eigenvalue_of_mulVec_eq {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    ∃ j : V, hA.eigenvalues j = μ := by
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

private lemma eigenvalues_multiset_eq {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hA.eigenvalues₀ Finset.univ.val := by
  simpa [Function.comp_def] using
    hA.roots_charpoly_eq_eigenvalues.symm.trans hA.roots_charpoly_eq_eigenvalues₀

private lemma exists_eigenvalues_eq_of_eigenvalues₀ {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card V)) : ∃ j : V, hA.eigenvalues j = hA.eigenvalues₀ k := by
  have hmem : hA.eigenvalues₀ k ∈ Multiset.map hA.eigenvalues₀ Finset.univ.val :=
    Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
  rw [← eigenvalues_multiset_eq hA] at hmem
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
  exact ⟨j, hj⟩

private lemma exists_eigenvalues₀_eq_of_eigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (j : V) : ∃ k : Fin (Fintype.card V), hA.eigenvalues₀ k = hA.eigenvalues j := by
  have hmem : hA.eigenvalues j ∈ Multiset.map hA.eigenvalues Finset.univ.val :=
    Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  rw [eigenvalues_multiset_eq hA] at hmem
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem
  exact ⟨k, hk⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `lcpOperator G α δ` is entrywise nonnegative, every real eigenvalue `μ` satisfies
`|μ| ≤ 1`. -/
theorem abs_eigenvalue_le_one_of_nonneg {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j) {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0)
    (heig : lcpOperator G α δ *ᵥ v = μ • v) : |μ| ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have : Nonempty V := ⟨i₀⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  have hm_pos : 0 < |v m| := lt_of_lt_of_le (abs_pos.mpr hi₀) (hm i₀ (Finset.mem_univ i₀))
  have hrow : (lcpOperator G α δ *ᵥ v) m = μ * v m := congrFun heig m
  have hle : |μ| * |v m| ≤ |v m| := calc
    |μ| * |v m| = |μ * v m| := (abs_mul μ (v m)).symm
    _ = |∑ j : V, lcpOperator G α δ m j * v j| := by rw [← hrow]; rfl
    _ ≤ ∑ j : V, |lcpOperator G α δ m j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : V, lcpOperator G α δ m j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (hnn m j)]
    _ ≤ ∑ j : V, lcpOperator G α δ m j * |v m| := Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hm j hj) (hnn m j)
    _ = (∑ j : V, lcpOperator G α δ m j) * |v m| := (Finset.sum_mul _ _ _).symm
    _ = |v m| := by rw [sum_row_lcpOperator G α δ m, one_mul]
  nlinarith

/-- If `lcpOperator G α δ` is entrywise nonnegative, every eigenvalue `eigenvalues j` satisfies
`|eigenvalues j| ≤ 1`. -/
theorem abs_lcpOperator_eigenvalues_le_one {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j) (j : V) :
    |(isHermitian_lcpOperator G α δ).eigenvalues j| ≤ 1 := by
  have hM := isHermitian_lcpOperator G α δ
  have hne : (⇑(hM.eigenvectorBasis j) : V → ℝ) ≠ 0 := fun h0 ↦
    hM.eigenvectorBasis.orthonormal.ne_zero j (WithLp.ofLp_injective _ h0)
  exact abs_eigenvalue_le_one_of_nonneg G hnn hne (hM.mulVec_eigenvectorBasis j)

/-- If `lcpOperator G α δ` is entrywise nonnegative, every sorted eigenvalue `eigenvalues₀ k`
satisfies `|eigenvalues₀ k| ≤ 1`. -/
theorem abs_lcpOperator_eigenvalues₀_le_one {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j) (k : Fin (Fintype.card V)) :
    |(isHermitian_lcpOperator G α δ).eigenvalues₀ k| ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_eigenvalues_eq_of_eigenvalues₀ (isHermitian_lcpOperator G α δ) k
  exact hj ▸ abs_lcpOperator_eigenvalues_le_one G hnn j

/-- The sorted eigenvalues of `lcpOperator G α δ` equal `1` plus the sorted eigenvalues of
`lcpGenerator G α δ`, matching `μ_k = 1 + β_k`. -/
theorem lcpOperator_eigenvalues₀_eq_one_add (α δ : ℝ) (k : Fin (Fintype.card V)) :
    (isHermitian_lcpOperator G α δ).eigenvalues₀ k =
      1 + (isHermitian_lcpGenerator G α δ).eigenvalues₀ k := by
  have hM := isHermitian_lcpOperator G α δ
  have hL := isHermitian_lcpGenerator G α δ
  have hM_eq : lcpOperator G α δ = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ)
      hL.eigenvectorUnitary (Matrix.diagonal fun j ↦ 1 + hL.eigenvalues j) := by
    rw [lcpOperator_def]
    conv_lhs => rhs; rw [hL.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hL.eigenvectorUnitary), ← map_add]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hchar : (lcpOperator G α δ).charpoly =
      ∏ j : V, (Polynomial.X - Polynomial.C (1 + hL.eigenvalues j)) := by
    conv_lhs =>
      rw [hM_eq, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots : (lcpOperator G α δ).charpoly.roots =
      Multiset.map (fun j ↦ 1 + hL.eigenvalues j) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp_rw [Polynomial.roots_X_sub_C]; simp
  have hroots₀ : (lcpOperator G α δ).charpoly.roots =
      Multiset.map (fun i ↦ 1 + hL.eigenvalues₀ i) Finset.univ.val := by
    rw [hroots]
    simpa [Multiset.map_map, Function.comp_def] using
      congrArg (Multiset.map (fun x : ℝ ↦ 1 + x)) (eigenvalues_multiset_eq hL)
  have hlist_M : List.ofFn hM.eigenvalues₀ =
      (lcpOperator G α δ).charpoly.roots.sort (· ≥ ·) := by
    simpa using hM.sort_roots_charpoly_eq_eigenvalues₀.symm
  have hlist_L : List.ofFn (fun i ↦ 1 + hL.eigenvalues₀ i) =
      (lcpOperator G α δ).charpoly.roots.sort (· ≥ ·) := by
    have hanti : Antitone (fun i ↦ 1 + hL.eigenvalues₀ i) :=
      fun a b hab ↦ by have := hL.eigenvalues₀_antitone hab; linarith
    rw [hroots₀, Fin.univ_val_map, Multiset.coe_sort]
    exact (List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hanti.sortedGE_ofFn)).symm
  exact congrFun (List.ofFn_inj.mp (hlist_M.trans hlist_L.symm)) k

/-- If `lcpOperator G α δ` is entrywise nonnegative, every sorted eigenvalue `β_k` of
`lcpGenerator G α δ` lies in `[-2, 0]`. -/
theorem lcpGenerator_eigenvalues₀_bounds {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j) (k : Fin (Fintype.card V)) :
    -2 ≤ (isHermitian_lcpGenerator G α δ).eigenvalues₀ k ∧
      (isHermitian_lcpGenerator G α δ).eigenvalues₀ k ≤ 0 := by
  have h := abs_lcpOperator_eigenvalues₀_le_one G hnn k
  rw [lcpOperator_eigenvalues₀_eq_one_add, abs_le] at h
  exact ⟨by linarith, by linarith⟩

/-- On a nonempty finite graph, entrywise nonnegativity of `lcpOperator G α δ` implies its
largest eigenvalue equals `1`. -/
theorem lcpOperator_eigenvalues₀_zero_eq_one [Nonempty V] {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j) :
    (isHermitian_lcpOperator G α δ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  have hM := isHermitian_lcpOperator G α δ
  have h1_ne : (1 : V → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V))
  obtain ⟨j, hj⟩ := exists_eigenvalue_of_mulVec_eq hM h1_ne
    (by rw [one_smul, lcpOperator_mulVec_one])
  obtain ⟨k, hk⟩ := exists_eigenvalues₀_eq_of_eigenvalues hM j
  have hle : hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 :=
    (abs_le.mp (abs_lcpOperator_eigenvalues₀_le_one G hnn ⟨0, Fintype.card_pos⟩)).2
  have hge : 1 ≤ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    (hk.trans hj) ▸ hM.eigenvalues₀_antitone (Fin.zero_le k)
  linarith

/-- On a nonempty finite graph, entrywise nonnegativity of `lcpOperator G α δ` implies the
largest eigenvalue of `lcpGenerator G α δ` equals `0`. -/
theorem lcpGenerator_eigenvalues₀_zero_eq_zero [Nonempty V] {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j) :
    (isHermitian_lcpGenerator G α δ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 := by
  have h := lcpOperator_eigenvalues₀_zero_eq_one G hnn
  rw [lcpOperator_eigenvalues₀_eq_one_add] at h
  linarith

end SpectralEnclosure

section Property2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Quadratic-form Dirichlet identity for `1 - lcpOperator G α δ` (`W.outLaplacian`). -/
theorem dotProduct_one_sub_lcpOperator_mulVec (α δ : ℝ) (y : V → ℝ) :
    y ⬝ᵥ ((1 - lcpOperator G α δ) *ᵥ y) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        (if i = j then 0 else lcpWeightMatrix G α δ i j) * (y i - y j) ^ 2 := by
  have hsub : 1 - lcpOperator G α δ = (lcpWeightMatrix G α δ).outLaplacian := by
    rw [lcpOperator_def, lcpGenerator_eq_neg_outLaplacian]; abel
  rw [hsub, dotProduct_outLaplacian_mulVec_eq_dirichlet
    (isSymm_lcpWeightMatrix G α δ).isWeightBalanced, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Quadratic-form identity for `1 + lcpOperator G α δ` used to characterize the `-1`
eigenspace in Appendix `\label{sec_prop_M_eigenvalues}`. -/
theorem dotProduct_one_add_lcpOperator_mulVec (α δ : ℝ) (y : V → ℝ) :
    y ⬝ᵥ ((1 + lcpOperator G α δ) *ᵥ y) =
      2 * ∑ i : V, lcpOperator G α δ i i * y i ^ 2 +
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          (if i = j then 0 else lcpWeightMatrix G α δ i j) * (y i + y j) ^ 2 := by
  have hsymm : ∀ i j : V, lcpWeightMatrix G α δ j i = lcpWeightMatrix G α δ i j :=
    fun i j ↦ (isSymm_lcpWeightMatrix G α δ).apply i j
  have htot : y ⬝ᵥ ((1 + lcpOperator G α δ) *ᵥ y) + y ⬝ᵥ ((1 - lcpOperator G α δ) *ᵥ y) =
      2 * ∑ i : V, y i ^ 2 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec]
    have h2 : (1 + lcpOperator G α δ) + (1 - lcpOperator G α δ) = (2 : ℝ) • (1 : Matrix V V ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    rw [h2, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp [dotProduct, sq]
  have h2y : 2 * ∑ i : V, y i ^ 2 =
      2 * ∑ i : V, lcpOperator G α δ i i * y i ^ 2 +
        2 * ∑ i : V, ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) * y i ^ 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : lcpOperator G α δ i i + ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) =
        1 := by
      have heq : ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) =
          ∑ j : V, lcpWeightMatrix G α δ i j := Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [heq, lcpOperator_apply_self]; ring
    rw [← Finset.sum_mul, ← add_mul, h1, one_mul]
  have hquad :
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          (if i = j then 0 else lcpWeightMatrix G α δ i j) * (y i - y j) ^ 2 +
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          (if i = j then 0 else lcpWeightMatrix G α δ i j) * (y i + y j) ^ 2 =
        2 * ∑ i : V, ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) * y i ^ 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hadd_term :
        ∑ i : V, (∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) * (y i - y j) ^ 2 +
          ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) * (y i + y j) ^ 2) =
          ∑ i : V, ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) *
            ((y i - y j) ^ 2 + (y i + y j) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_add _ _ _).symm
    have h1 : ∑ i : V, ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) *
        ((y i - y j) ^ 2 + (y i + y j) ^ 2) =
        2 * ∑ i : V, ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) * y i ^ 2 +
          2 * ∑ i : V, ∑ j : V,
            (if i = j then 0 else lcpWeightMatrix G α δ i j) * y j ^ 2 := by
      have hexp : ∀ i j : V,
          (if i = j then 0 else lcpWeightMatrix G α δ i j) *
            ((y i - y j) ^ 2 + (y i + y j) ^ 2) =
          2 * ((if i = j then 0 else lcpWeightMatrix G α δ i j) * y i ^ 2) +
            2 * ((if i = j then 0 else lcpWeightMatrix G α δ i j) * y j ^ 2) := fun i j ↦ by
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : V, ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) * y j ^ 2 =
        ∑ i : V, ∑ j : V, (if i = j then 0 else lcpWeightMatrix G α δ i j) * y i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : (i = j) ↔ (j = i) := eq_comm
      simp_rw [hij, hsymm j i]
    rw [hadd_term, h1, h2]
    ring
  linarith [dotProduct_one_sub_lcpOperator_mulVec G α δ y]

/-- Entrywise nonnegativity of `lcpOperator G α δ` implies entrywise nonnegativity of
`lcpWeightMatrix G α δ`. -/
theorem lcpWeightMatrix_nonneg_of_lcpOperator_nonneg {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j) (i j : V) :
    0 ≤ lcpWeightMatrix G α δ i j := by
  by_cases hij : i = j
  · subst hij; rw [lcpWeightMatrix_diag]
  · rw [← lcpOperator_apply_of_ne G α δ hij]; exact hnn i j

/-- When `lcpOperator G α δ` is nonnegative and `W.supportSimpleGraph` is connected, every
`1`-eigenvector is constant. -/
theorem lcpOperator_eigenspace_one [Nonempty V] {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j)
    (hconn : (lcpWeightMatrix G α δ).supportSimpleGraph.Connected)
    {v : V → ℝ} (hv : lcpOperator G α δ *ᵥ v = v) :
    ∃ c : ℝ, v = fun _ ↦ c := by
  have hsub : (lcpWeightMatrix G α δ).outLaplacian = 1 - lcpOperator G α δ := by
    rw [lcpOperator_def, lcpGenerator_eq_neg_outLaplacian]; abel
  exact eq_const_of_outLaplacian_mulVec_eq_zero
    (lcpWeightMatrix_nonneg_of_lcpOperator_nonneg G hnn)
    ((isSymm_lcpWeightMatrix G α δ).isStronglyConnected_iff_connected.mpr hconn)
    (by rw [hsub, Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self])

/-- When `lcpOperator G α δ` is nonnegative, `W.supportSimpleGraph` is connected, and either
some diagonal entry is strictly positive or `W.supportSimpleGraph` is non-bipartite, `-1` is not
an eigenvalue of `lcpOperator G α δ`. -/
theorem lcpOperator_eigenspace_neg_one {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j)
    (hconn : (lcpWeightMatrix G α δ).supportSimpleGraph.Connected)
    (haper : (∃ i : V, 0 < lcpOperator G α δ i i) ∨
      ¬(lcpWeightMatrix G α δ).supportSimpleGraph.IsBipartite)
    {v : V → ℝ} (hv : lcpOperator G α δ *ᵥ v = -v) : v = 0 := by
  have hW_nn := lcpWeightMatrix_nonneg_of_lcpOperator_nonneg G hnn
  have hq : v ⬝ᵥ ((1 + lcpOperator G α δ) *ᵥ v) = 0 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hv, add_neg_cancel, dotProduct_zero]
  rw [dotProduct_one_add_lcpOperator_mulVec] at hq
  have hterm_nn : ∀ i j : V,
      0 ≤ (if i = j then 0 else lcpWeightMatrix G α δ i j) * (v i + v j) ^ 2 := fun i j ↦ by
    by_cases hij : i = j <;> simp [hij, mul_nonneg (hW_nn i j) (sq_nonneg _)]
  have hsum1 : ∑ i : V, lcpOperator G α δ i i * v i ^ 2 = 0 := by
    have h1 : 0 ≤ ∑ i : V, lcpOperator G α δ i i * v i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn i i) (sq_nonneg _)
    have h2 : 0 ≤ ∑ i : V, ∑ j : V,
        (if i = j then 0 else lcpWeightMatrix G α δ i j) * (v i + v j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j
    linarith
  have hsum2 : ∑ i : V, ∑ j : V,
      (if i = j then 0 else lcpWeightMatrix G α δ i j) * (v i + v j) ^ 2 = 0 := by
    linarith
  have hdiag0 : ∀ i : V, lcpOperator G α δ i i * v i ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hnn j j) (sq_nonneg _)).mp hsum1 i (Finset.mem_univ i)
  have hedge : ∀ {i j : V}, (lcpWeightMatrix G α δ).supportSimpleGraph.Adj i j →
      v j = -v i := fun {i j} hadj ↦ by
    rw [(isSymm_lcpWeightMatrix G α δ).supportSimpleGraph_adj] at hadj
    have hrow : ∑ k : V, (if i = k then 0 else lcpWeightMatrix G α δ i k) * (v i + v k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        hterm_nn k l).mp hsum2 i (Finset.mem_univ i)
    have hij0 : (if i = j then 0 else lcpWeightMatrix G α δ i j) * (v i + v j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hterm_nn i l).mp hrow j (Finset.mem_univ j)
    rw [ite_eq_right_iff.mpr fun h ↦ (hadj.1 h).elim] at hij0
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hij0).resolve_left hadj.2.ne')]
  have habs_walk : ∀ {a b : V}, (lcpWeightMatrix G α δ).supportSimpleGraph.Walk a b →
      |v b| = |v a| := fun p ↦ by
    induction p with
    | nil => rfl
    | @cons u w z huw _ ih => rw [ih, hedge huw, abs_neg]
  by_contra hv_ne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hnonzero : ∀ i : V, v i ≠ 0 := fun i hvi ↦ by
    obtain ⟨p⟩ := hconn i₀ i
    have habs := habs_walk p
    rw [hvi, abs_zero] at habs
    exact hi₀ (abs_eq_zero.mp habs.symm)
  rcases haper with ⟨i, hi_pos⟩ | hnbip
  · exact hnonzero i (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hdiag0 i)).resolve_left hi_pos.ne'))
  · refine hnbip ⟨SimpleGraph.Coloring.mk (fun i ↦ if 0 < v i then (0 : Fin 2) else 1) ?_⟩
    intro i j hij
    have heq := hedge hij
    by_cases hpos : 0 < v i
    · have hneg : ¬0 < v j := by linarith
      simp [hpos, hneg]
    · have hpos' : 0 < v j := by
        have hlt : v i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hnonzero i)
        linarith
      simp [hpos, hpos']

private lemma exists_unique_eigenvalue_one {A : Matrix V V ℝ} (hA : A.IsHermitian) [Nonempty V]
    (h1 : A *ᵥ (1 : V → ℝ) = 1)
    (hsimple : ∀ v : V → ℝ, A *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c) :
    ∃! j : V, hA.eigenvalues j = 1 := by
  have h1_ne : (1 : V → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V))
  obtain ⟨j₁, hj₁⟩ := exists_eigenvalue_of_mulVec_eq hA h1_ne (by rw [one_smul]; exact h1)
  refine ⟨j₁, hj₁, fun j₂ hj₂ ↦ ?_⟩
  by_contra hne
  obtain ⟨c₁, hc₁⟩ := hsimple _ (by simpa [hj₁] using hA.mulVec_eigenvectorBasis j₁)
  obtain ⟨c₂, hc₂⟩ := hsimple _ (by simpa [hj₂] using hA.mulVec_eigenvectorBasis j₂)
  have horth : ⟪hA.eigenvectorBasis j₁, hA.eigenvectorBasis j₂⟫_ℝ = 0 :=
    hA.eigenvectorBasis.orthonormal.2 (Ne.symm hne)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hc₁, hc₂] at horth
  have hN : (Fintype.card V : ℝ) * (c₂ * c₁) = 0 := by
    simpa [dotProduct, Finset.sum_const, nsmul_eq_mul, mul_assoc] using horth
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left hN_pos.ne') with rfl | rfl
  · exact hA.eigenvectorBasis.orthonormal.ne_zero j₂ (WithLp.ofLp_injective _ hc₂)
  · exact hA.eigenvectorBasis.orthonormal.ne_zero j₁ (WithLp.ofLp_injective _ hc₁)

private lemma eigenvalues₀_eq_one_iff {A : Matrix V V ℝ} (hA : A.IsHermitian) [Nonempty V]
    (h0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1) (h1 : A *ᵥ (1 : V → ℝ) = 1)
    (hsimple : ∀ v : V → ℝ, A *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c)
    (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k = 1 ↔ k = ⟨0, Fintype.card_pos⟩ := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ h0⟩
  by_contra hk0
  obtain ⟨j₁, hj₁, huniq⟩ := exists_unique_eigenvalue_one hA h1 hsimple
  have hcard_eq :
      (Finset.univ.filter fun j : V ↦ hA.eigenvalues j = 1).card =
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hA.eigenvalues₀ i = 1).card := by
    have hm := congrArg (fun m : Multiset ℝ ↦ (Multiset.filter (· = (1 : ℝ)) m).card)
      (eigenvalues_multiset_eq hA)
    simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def] at hm
    exact hm
  have hV1 : (Finset.univ.filter fun j : V ↦ hA.eigenvalues j = 1).card = 1 := by
    have : Finset.univ.filter (fun j : V ↦ hA.eigenvalues j = 1) = {j₁} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq j, fun h ↦ h ▸ hj₁⟩
    rw [this, Finset.card_singleton]
  have hFin2 : 2 ≤ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      hA.eigenvalues₀ i = 1).card := by
    have hsub : ({⟨0, Fintype.card_pos⟩, k} : Finset (Fin (Fintype.card V))) ⊆
        Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hA.eigenvalues₀ i = 1 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h0
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk
    calc 2 = ({⟨0, Fintype.card_pos⟩, k} : Finset (Fin (Fintype.card V))).card :=
          (Finset.card_pair (Ne.symm hk0)).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

/-- **Repaired Property 2**: when `lcpOperator G α δ` is
nonnegative with connected support and either a positive diagonal entry or non-bipartite
support, `1` is a simple largest eigenvalue and all remaining eigenvalues satisfy `|μ_k| < 1`. -/
theorem prop_M_eigenvalues_strict [Nonempty V] {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j)
    (hconn : (lcpWeightMatrix G α δ).supportSimpleGraph.Connected)
    (haper : (∃ i : V, 0 < lcpOperator G α δ i i) ∨
      ¬(lcpWeightMatrix G α δ).supportSimpleGraph.IsBipartite) :
    (isHermitian_lcpOperator G α δ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 ∧
      ∀ k : Fin (Fintype.card V), 0 < k.1 →
        |(isHermitian_lcpOperator G α δ).eigenvalues₀ k| < 1 := by
  have hM := isHermitian_lcpOperator G α δ
  have h0 := lcpOperator_eigenvalues₀_zero_eq_one G hnn
  refine ⟨h0, fun k hk ↦ ?_⟩
  have hk_ne : k ≠ ⟨0, Fintype.card_pos⟩ := fun h ↦ by
    have : k.1 = 0 := congrArg Fin.val h
    omega
  have hne1 : hM.eigenvalues₀ k ≠ 1 := fun h1 ↦ hk_ne
    ((eigenvalues₀_eq_one_iff hM h0 (lcpOperator_mulVec_one G α δ)
      (fun _ hv ↦ lcpOperator_eigenspace_one G hnn hconn hv) k).mp h1)
  have hne_neg1 : hM.eigenvalues₀ k ≠ -1 := fun hneg1 ↦ by
    obtain ⟨j, hj⟩ := exists_eigenvalues_eq_of_eigenvalues₀ hM k
    have heig : lcpOperator G α δ *ᵥ ⇑(hM.eigenvectorBasis j) =
        -(⇑(hM.eigenvectorBasis j) : V → ℝ) := by
      rw [hM.mulVec_eigenvectorBasis j, hj, hneg1, neg_one_smul]
    exact hM.eigenvectorBasis.orthonormal.ne_zero j
      (WithLp.ofLp_injective _ (lcpOperator_eigenspace_neg_one G hnn hconn haper heig))
  rcases abs_le.mp (abs_lcpOperator_eigenvalues₀_le_one G hnn k) with ⟨hlow, hhigh⟩
  exact abs_lt.mpr ⟨lt_of_le_of_ne hlow hne_neg1.symm, lt_of_le_of_ne hhigh hne1⟩

/-- Strict spectral bounds for `lcpGenerator G α δ` corresponding to Property 2:
`β_0 = 0` and `-2 < β_k < 0` for all `k > 0`. -/
theorem prop_L_eigenvalues_strict [Nonempty V] {α δ : ℝ}
    (hnn : ∀ i j, 0 ≤ lcpOperator G α δ i j)
    (hconn : (lcpWeightMatrix G α δ).supportSimpleGraph.Connected)
    (haper : (∃ i : V, 0 < lcpOperator G α δ i i) ∨
      ¬(lcpWeightMatrix G α δ).supportSimpleGraph.IsBipartite) :
    (isHermitian_lcpGenerator G α δ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 ∧
      ∀ k : Fin (Fintype.card V), 0 < k.1 →
        -2 < (isHermitian_lcpGenerator G α δ).eigenvalues₀ k ∧
          (isHermitian_lcpGenerator G α δ).eigenvalues₀ k < 0 := by
  obtain ⟨_, hstrict⟩ := prop_M_eigenvalues_strict G hnn hconn haper
  refine ⟨lcpGenerator_eigenvalues₀_zero_eq_zero G hnn, fun k hk ↦ ?_⟩
  have habs := hstrict k hk
  rw [lcpOperator_eigenvalues₀_eq_one_add] at habs
  rcases abs_lt.mp habs with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- Sufficient parameter criterion for Property 2 on a connected graph with `2 ≤ |V|`: in the
strict interior of the linear feasibility triangle, `W.supportSimpleGraph = G`, every diagonal
entry `M i i` is strictly positive, `1` is a simple eigenvalue, and all remaining eigenvalues of
`lcpOperator G α δ` satisfy `|μ_k| < 1`. -/
theorem prop_M_eigenvalues_of_strict_triangle (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (htri₁ : δ * ((G.maxDegree : ℝ) - 1) < α)
    (htri₂ : α + (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) < 1) :
    (lcpWeightMatrix G α δ).supportSimpleGraph = G ∧
      (∀ i : V, 0 < lcpOperator G α δ i i) ∧
      ((isHermitian_lcpOperator G α δ).eigenvalues₀
          ⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩ = 1 ∧
        ∀ k : Fin (Fintype.card V), 0 < k.1 →
          |(isHermitian_lcpOperator G α δ).eigenvalues₀ k| < 1) := by
  have : Nonempty V := hconn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ i : V, 0 < G.degree i := fun i ↦ hconn.preconnected.degree_pos_of_nontrivial i
  have hmin : 0 < G.minDegree := by
    obtain ⟨i, hi⟩ := G.exists_minimal_degree_vertex
    exact hi ▸ hdeg i
  have hdeg_pos : ∀ u v : V, 0 < (G.degree u : ℝ) * (G.degree v : ℝ) := fun u v ↦
    mul_pos (Nat.cast_pos.mpr (hdeg u)) (Nat.cast_pos.mpr (hdeg v))
  have hsupp : (lcpWeightMatrix G α δ).supportSimpleGraph = G := by
    ext u v
    rw [(isSymm_lcpWeightMatrix G α δ).supportSimpleGraph_adj]
    refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun huv ↦ ⟨G.ne_of_adj huv, ?_⟩⟩
    · by_contra hnot
      rw [lcpWeightMatrix_apply_of_not_adj G α δ hnot] at hpos
      exact lt_irrefl 0 hpos
    · rw [lcpWeightMatrix_apply_of_adj G hdeg α δ huv]
      refine div_pos ?_ (hdeg_pos u v)
      have hv_eq := congrArg (Nat.cast : ℕ → ℝ) (degree_eq_card_diff_add_card_common G v u)
      have hu_eq := congrArg (Nat.cast : ℕ → ℝ) (degree_eq_card_diff_add_card_common G u v)
      push_cast at hv_eq hu_eq
      rw [commonNeighborFinset_comm G u v] at hu_eq
      have hdu_le : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) :=
        Nat.cast_le.mpr (G.degree_le_maxDegree u)
      have hdv_le : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) :=
        Nat.cast_le.mpr (G.degree_le_maxDegree v)
      have hrep : δ * ((((diffNeighbors G v u).card : ℝ) + (diffNeighbors G u v).card) / 2 - 1) ≤
          δ * ((G.maxDegree : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ
      have hc_nn : (0 : ℝ) ≤ ((commonNeighborFinset G v u).card : ℝ) := Nat.cast_nonneg _
      have hatt : α ≤ α * (((commonNeighborFinset G v u).card : ℝ) + 1) := by nlinarith
      linarith
  have hdiag : ∀ i : V, 0 < lcpOperator G α δ i i := fun i ↦ by
    rw [lcpOperator_apply_self, sub_pos]
    let α' : ℝ := 1 - (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ))
    have hα_lt : α < α' := by dsimp [α']; linarith
    have hsum_le := sum_lcpWeightMatrix_le_one_of_triangle G hmin (le_trans hα hα_lt.le) hδ
      (by dsimp [α']; linarith) i
    have hne_nbr : (G.neighborFinset i).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hmt ↦
      (hdeg i).ne' (by rw [← G.card_neighborFinset_eq_degree, hmt, Finset.card_empty])
    obtain ⟨j₀, hj₀⟩ := hne_nbr
    rw [mem_neighborFinset] at hj₀
    have hle_entry : ∀ j ∈ Finset.univ, lcpWeightMatrix G α δ i j ≤ lcpWeightMatrix G α' δ i j :=
      fun j _ ↦ by
        by_cases hij : G.Adj i j
        · rw [lcpWeightMatrix_apply_of_adj G hdeg α δ hij,
            lcpWeightMatrix_apply_of_adj G hdeg α' δ hij]
          refine div_le_div_of_nonneg_right ?_ (hdeg_pos i j).le
          have : 0 < ((commonNeighborFinset G j i).card : ℝ) + 1 := by positivity
          nlinarith
        · rw [lcpWeightMatrix_apply_of_not_adj G α δ hij,
            lcpWeightMatrix_apply_of_not_adj G α' δ hij]
    have hlt_j₀ : lcpWeightMatrix G α δ i j₀ < lcpWeightMatrix G α' δ i j₀ := by
      rw [lcpWeightMatrix_apply_of_adj G hdeg α δ hj₀,
        lcpWeightMatrix_apply_of_adj G hdeg α' δ hj₀]
      refine div_lt_div_of_pos_right ?_ (hdeg_pos i j₀)
      have : 0 < ((commonNeighborFinset G j₀ i).card : ℝ) + 1 := by positivity
      nlinarith
    exact lt_of_lt_of_le (Finset.sum_lt_sum hle_entry ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩) hsum_le
  have hnn := lcpOperator_nonneg_of_triangle G hmin hα hδ htri₁.le htri₂.le
  have hconn_W : (lcpWeightMatrix G α δ).supportSimpleGraph.Connected := by rwa [hsupp]
  exact ⟨hsupp, hdiag, prop_M_eigenvalues_strict G hnn hconn_W
    (Or.inl ⟨Classical.arbitrary V, hdiag (Classical.arbitrary V)⟩)⟩

end Property2

section ShiftInvarianceAndExpansion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adding a uniform scalar shift `s` to `x` shifts one LCP step by `s`. -/
theorem lcpStep_add_const (α δ : ℝ) (x : V → ℝ) (s : ℝ) :
    lcpStep G α δ (fun i ↦ x i + s) = fun i ↦ lcpStep G α δ x i + s := by
  ext i; simp only [lcpStep_def]
  have hsub : ∀ j : V, (x j + s) - (x i + s) = x j - x i := fun j ↦ by ring
  simp_rw [hsub]; ring

/-- **Shift invariance**: adding a uniform scalar shift `s` to the initial vector shifts the
entire discrete-time trajectory by `s`. -/
theorem lcpTrajectory_add_const (α δ : ℝ) (x₀ : V → ℝ) (s : ℝ) (k : ℕ) :
    lcpTrajectory G α δ (fun i ↦ x₀ i + s) k = fun i ↦ lcpTrajectory G α δ x₀ k i + s := by
  induction k with
  | zero => simp [lcpTrajectory_zero]
  | succ k ih => rw [lcpTrajectory_succ, ih, lcpStep_add_const, lcpTrajectory_succ]

/-- Generator difference identity `M *ᵥ x - x = L *ᵥ (x - 1)`. -/
theorem lcpOperator_mulVec_sub (α δ : ℝ) (x : V → ℝ) :
    lcpOperator G α δ *ᵥ x - x = lcpGenerator G α δ *ᵥ (x - 1) := by
  rw [lcpOperator_def, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left,
    Matrix.mulVec_sub, lcpGenerator_mulVec_one, sub_zero]

/-- Trajectory difference identity `x[k+1] - x[k] = (W - diag(W *ᵥ u)) *ᵥ (x[k] - u)` when
`G` has no isolated vertices. -/
theorem lcpTrajectory_succ_sub (hdeg : ∀ i : V, 0 < G.degree i) (α δ : ℝ) (x₀ : V → ℝ) (k : ℕ) :
    lcpTrajectory G α δ x₀ (k + 1) - lcpTrajectory G α δ x₀ k =
      lcpGenerator G α δ *ᵥ (lcpTrajectory G α δ x₀ k - 1) := by
  rw [lcpTrajectory_succ, lcpStep_eq_lcpOperator_mulVec G hdeg, lcpOperator_mulVec_sub]

/-- Orthonormal basis of eigenvectors of `lcpOperator G α δ`, ordered consistently with the
antitone eigenvalues `eigenvalues₀`. -/
noncomputable def lcpEigenvectorBasis (α δ : ℝ) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  (isHermitian_lcpOperator G α δ).eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm

/-- Definitional expansion of `lcpEigenvectorBasis`. -/
theorem lcpEigenvectorBasis_def (α δ : ℝ) :
    lcpEigenvectorBasis G α δ =
      (isHermitian_lcpOperator G α δ).eigenvectorBasis.reindex
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm := by
  rfl

/-- The `i`-th normalized eigenvector `y_i : V → ℝ` of `lcpOperator G α δ`, corresponding to
`(isHermitian_lcpOperator G α δ).eigenvalues₀ i`. -/
noncomputable def lcpEigenvector (α δ : ℝ) (i : Fin (Fintype.card V)) : V → ℝ :=
  ⇑(lcpEigenvectorBasis G α δ i)

/-- Definitional expansion of `lcpEigenvector`. -/
theorem lcpEigenvector_def (α δ : ℝ) (i : Fin (Fintype.card V)) :
    lcpEigenvector G α δ i = ⇑(lcpEigenvectorBasis G α δ i) := by
  rfl

/-- `lcpEigenvector G α δ i` is an eigenvector of `lcpOperator G α δ` with eigenvalue
`(isHermitian_lcpOperator G α δ).eigenvalues₀ i`. -/
theorem lcpOperator_mulVec_lcpEigenvector (α δ : ℝ) (i : Fin (Fintype.card V)) :
    lcpOperator G α δ *ᵥ lcpEigenvector G α δ i =
      (isHermitian_lcpOperator G α δ).eigenvalues₀ i • lcpEigenvector G α δ i := by
  have hM := isHermitian_lcpOperator G α δ
  rw [lcpEigenvector_def, lcpEigenvectorBasis_def, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
    hM.mulVec_eigenvectorBasis]
  simp [Matrix.IsHermitian.eigenvalues]

/-- Orthonormality of the LCP eigenvectors under `dotProduct`. -/
theorem lcpEigenvector_dotProduct_eq (α δ : ℝ) (i j : Fin (Fintype.card V)) :
    lcpEigenvector G α δ i ⬝ᵥ lcpEigenvector G α δ j = if i = j then 1 else 0 := by
  have hdot : lcpEigenvector G α δ i ⬝ᵥ lcpEigenvector G α δ j =
      ⟪lcpEigenvectorBasis G α δ j, lcpEigenvectorBasis G α δ i⟫_ℝ := by
    simp only [lcpEigenvector_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hdot]
  by_cases hij : i = j
  · subst hij; simp [(lcpEigenvectorBasis G α δ).orthonormal.1 i]
  · simp [hij, (lcpEigenvectorBasis G α δ).orthonormal.2 (Ne.symm hij)]

/-- Every unit eigenvector `lcpEigenvector G α δ i` has sup-norm at most `1`. -/
theorem lcpEigenvector_norm_le_one (α δ : ℝ) (i : Fin (Fintype.card V)) :
    ‖lcpEigenvector G α δ i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro v
  have hsq : lcpEigenvector G α δ i v ^ 2 ≤ 1 := by
    calc lcpEigenvector G α δ i v ^ 2
        ≤ ∑ w : V, lcpEigenvector G α δ i w ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)
      _ = 1 := by simpa [dotProduct, sq] using lcpEigenvector_dotProduct_eq G α δ i i
  rwa [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]

/-- Orthogonal expansion of any vector `x : V → ℝ` in the LCP eigenvector basis. -/
theorem lcpEigenvector_expansion (α δ : ℝ) (x : V → ℝ) :
    x = ∑ i : Fin (Fintype.card V), (lcpEigenvector G α δ i ⬝ᵥ x) • lcpEigenvector G α δ i := by
  have hof := congrArg WithLp.ofLp ((lcpEigenvectorBasis G α δ).sum_repr' (WithLp.toLp 2 x))
  simpa [lcpEigenvector_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    using hof.symm

/-- Spectral power formula `(M ^ k) *ᵥ x₀ = ∑ i, (μ_i ^ k * (y_i ⬝ᵥ x₀)) • y_i`. -/
theorem lcpOperator_pow_mulVec_eq_sum (α δ : ℝ) (x₀ : V → ℝ) (k : ℕ) :
    (lcpOperator G α δ ^ k) *ᵥ x₀ =
      ∑ i : Fin (Fintype.card V),
        ((isHermitian_lcpOperator G α δ).eigenvalues₀ i ^ k *
          (lcpEigenvector G α δ i ⬝ᵥ x₀)) • lcpEigenvector G α δ i := by
  have hpow : ∀ (m : ℕ) (i : Fin (Fintype.card V)),
      (lcpOperator G α δ ^ m) *ᵥ lcpEigenvector G α δ i =
        ((isHermitian_lcpOperator G α δ).eigenvalues₀ i ^ m) • lcpEigenvector G α δ i := by
    intro m i; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        lcpOperator_mulVec_lcpEigenvector, smul_smul, pow_succ, mul_comm]
  calc
    (lcpOperator G α δ ^ k) *ᵥ x₀
        = (lcpOperator G α δ ^ k) *ᵥ (∑ i : Fin (Fintype.card V),
            (lcpEigenvector G α δ i ⬝ᵥ x₀) • lcpEigenvector G α δ i) := by
          nth_rw 1 [lcpEigenvector_expansion G α δ x₀]
    _ = ∑ i : Fin (Fintype.card V), ((isHermitian_lcpOperator G α δ).eigenvalues₀ i ^ k *
          (lcpEigenvector G α δ i ⬝ᵥ x₀)) • lcpEigenvector G α δ i := by
          rw [Matrix.mulVec_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hpow k i, smul_smul,
            mul_comm]

/-- Any eigenvector with eigenvalue `≠ 1` is orthogonal to the all-ones vector `1`. -/
theorem dotProduct_one_lcpEigenvector_eq_zero_of_ne_one {α δ : ℝ} {j : Fin (Fintype.card V)}
    (hj : (isHermitian_lcpOperator G α δ).eigenvalues₀ j ≠ 1) :
    (1 : V → ℝ) ⬝ᵥ lcpEigenvector G α δ j = 0 := by
  have h1 : (1 : V → ℝ) ⬝ᵥ (lcpOperator G α δ *ᵥ lcpEigenvector G α δ j) =
      (isHermitian_lcpOperator G α δ).eigenvalues₀ j *
        ((1 : V → ℝ) ⬝ᵥ lcpEigenvector G α δ j) := by
    rw [lcpOperator_mulVec_lcpEigenvector, dotProduct_smul, smul_eq_mul]
  have h2 : (1 : V → ℝ) ⬝ᵥ (lcpOperator G α δ *ᵥ lcpEigenvector G α δ j) =
      (1 : V → ℝ) ⬝ᵥ lcpEigenvector G α δ j := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_lcpOperator G α δ).eq,
      lcpOperator_mulVec_one]
  exact (mul_eq_zero.mp (by linarith :
    (1 - (isHermitian_lcpOperator G α δ).eigenvalues₀ j) *
      ((1 : V → ℝ) ⬝ᵥ lcpEigenvector G α δ j) = 0)).resolve_left (sub_ne_zero.mpr hj.symm)

/-- When `1` is a simple principal eigenvalue, the first normalized eigenvector `y₀` equals
`± (√N)⁻¹ • 1`. -/
theorem lcpEigenvector_zero_eq_pm_inv_sqrt [Nonempty V] {α δ : ℝ}
    (h0 : (isHermitian_lcpOperator G α δ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1)
    (hsimple : ∀ v : V → ℝ, lcpOperator G α δ *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c) :
    lcpEigenvector G α δ ⟨0, Fintype.card_pos⟩ =
        (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (1 : V → ℝ) ∨
      lcpEigenvector G α δ ⟨0, Fintype.card_pos⟩ =
        -(Real.sqrt (Fintype.card V : ℝ))⁻¹ • (1 : V → ℝ) := by
  obtain ⟨c, hc⟩ := hsimple _ (by rw [lcpOperator_mulVec_lcpEigenvector, h0, one_smul])
  have hnorm : lcpEigenvector G α δ ⟨0, Fintype.card_pos⟩ ⬝ᵥ
      lcpEigenvector G α δ ⟨0, Fintype.card_pos⟩ = 1 := by simp [lcpEigenvector_dotProduct_eq]
  rw [hc] at hnorm
  have hN_c : (Fintype.card V : ℝ) * c ^ 2 = 1 := by
    simpa [dotProduct, Finset.sum_const, nsmul_eq_mul, sq] using hnorm
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : c ^ 2 = ((Real.sqrt (Fintype.card V : ℝ))⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hN_pos.le]
    exact eq_inv_of_mul_eq_one_left (by linarith [hN_c] : c ^ 2 * (Fintype.card V : ℝ) = 1)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with rfl | rfl
  · left; rw [hc]; ext; simp
  · right; rw [hc]; ext; simp

/-- When `1` is a simple principal eigenvalue, every eigenvector `y_j` with `j > 0` is
orthogonal to the all-ones vector `1` (`u^T y_j = 0`). -/
theorem dotProduct_one_lcpEigenvector_eq_zero [Nonempty V] {α δ : ℝ}
    (h0 : (isHermitian_lcpOperator G α δ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1)
    (hsimple : ∀ v : V → ℝ, lcpOperator G α δ *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c)
    {j : Fin (Fintype.card V)} (hj : 0 < j.1) :
    (1 : V → ℝ) ⬝ᵥ lcpEigenvector G α δ j = 0 := by
  have hj_ne : j ≠ ⟨0, Fintype.card_pos⟩ := fun h ↦ by
    have : j.1 = 0 := congrArg Fin.val h
    omega
  have hdot : lcpEigenvector G α δ ⟨0, Fintype.card_pos⟩ ⬝ᵥ lcpEigenvector G α δ j = 0 := by
    rw [lcpEigenvector_dotProduct_eq, ite_eq_right_iff.mpr fun h ↦ (hj_ne h.symm).elim]
  have hsqrt_ne : (Real.sqrt (Fintype.card V : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  rcases lcpEigenvector_zero_eq_pm_inv_sqrt G h0 hsimple with hpos | hneg
  · rw [hpos, smul_dotProduct, smul_eq_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hsqrt_ne
  · rw [hneg, smul_dotProduct, smul_eq_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (neg_ne_zero.mpr hsqrt_ne)

/-- Projection onto the simple `1`-eigenspace equals `((1 ⬝ᵥ x₀) / N) • 1` (repaired `/ N`
normalization of `\eqref{solution_positionvector_in_terms_eigenvalues}`). -/
theorem lcpEigenvector_zero_proj [Nonempty V] {α δ : ℝ}
    (h0 : (isHermitian_lcpOperator G α δ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1)
    (hsimple : ∀ v : V → ℝ, lcpOperator G α δ *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c)
    (x₀ : V → ℝ) :
    (lcpEigenvector G α δ ⟨0, Fintype.card_pos⟩ ⬝ᵥ x₀) •
        lcpEigenvector G α δ ⟨0, Fintype.card_pos⟩ =
      (((1 : V → ℝ) ⬝ᵥ x₀) / (Fintype.card V : ℝ)) • (1 : V → ℝ) := by
  have hsq_inv : (Real.sqrt (Fintype.card V : ℝ))⁻¹ * (Real.sqrt (Fintype.card V : ℝ))⁻¹ =
      (Fintype.card V : ℝ)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rcases lcpEigenvector_zero_eq_pm_inv_sqrt G h0 hsimple with hpos | hneg
  · rw [hpos, smul_dotProduct, smul_smul, smul_eq_mul]
    ext v; simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, div_eq_mul_inv]
    calc
      (Real.sqrt (Fintype.card V : ℝ))⁻¹ * (1 : V → ℝ) ⬝ᵥ x₀ *
          (Real.sqrt (Fintype.card V : ℝ))⁻¹
          = (1 : V → ℝ) ⬝ᵥ x₀ *
              ((Real.sqrt (Fintype.card V : ℝ))⁻¹ * (Real.sqrt (Fintype.card V : ℝ))⁻¹) := by
            ring
      _ = (1 : V → ℝ) ⬝ᵥ x₀ * (Fintype.card V : ℝ)⁻¹ := by rw [hsq_inv]
  · rw [hneg, smul_dotProduct, smul_smul, smul_eq_mul]
    ext v; simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, div_eq_mul_inv]
    trans (1 : V → ℝ) ⬝ᵥ x₀ *
        ((Real.sqrt (Fintype.card V : ℝ))⁻¹ * (Real.sqrt (Fintype.card V : ℝ))⁻¹)
    · ring
    · rw [hsq_inv]

/-- **Repaired spectral expansion** (`\eqref{solution_positionvector_in_terms_eigenvalues}`):
when `1` is a simple principal eigenvalue and `G` has no isolated vertices,
`x[k] - ((uᵀ x[0]) / N) u = ∑_{j > 0} μ_j^k (y_jᵀ x[0]) y_j`. -/
theorem lcpTrajectory_spectral_expansion [Nonempty V]
    (hdeg : ∀ i : V, 0 < G.degree i) {α δ : ℝ}
    (h0 : (isHermitian_lcpOperator G α δ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1)
    (hsimple : ∀ v : V → ℝ, lcpOperator G α δ *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c)
    (x₀ : V → ℝ) (k : ℕ) :
    lcpTrajectory G α δ x₀ k - (((1 : V → ℝ) ⬝ᵥ x₀) / (Fintype.card V : ℝ)) • (1 : V → ℝ) =
      ∑ j ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
        ((isHermitian_lcpOperator G α δ).eigenvalues₀ j ^ k *
          (lcpEigenvector G α δ j ⬝ᵥ x₀)) • lcpEigenvector G α δ j := by
  rw [lcpTrajectory_eq_pow_mulVec G hdeg, lcpOperator_pow_mulVec_eq_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, Fintype.card_pos⟩)]
  rw [h0, one_pow, one_mul, lcpEigenvector_zero_proj G h0 hsimple x₀]
  abel

/-- Maximum magnitude among eigenvalues `μ_j` with `2 ≤ j` (the subdominant spectral radius
controlling convergence of the scaled shifted trajectory to `y₂`). -/
noncomputable def lcpSubdominantRadius (α δ : ℝ) : ℝ :=
  let S := Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1)
  if hS : S.Nonempty then S.sup' hS (fun j ↦ |(isHermitian_lcpOperator G α δ).eigenvalues₀ j|)
  else 0

/-- Definitional expansion of `lcpSubdominantRadius`. -/
theorem lcpSubdominantRadius_def (α δ : ℝ) :
    lcpSubdominantRadius G α δ =
      let S := Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1)
      if hS : S.Nonempty then
        S.sup' hS (fun j ↦ |(isHermitian_lcpOperator G α δ).eigenvalues₀ j|)
      else 0 := by
  rfl

theorem lcpSubdominantRadius_nonneg (α δ : ℝ) : 0 ≤ lcpSubdominantRadius G α δ := by
  rw [lcpSubdominantRadius_def]; dsimp only
  split_ifs with hS
  · obtain ⟨j, hj⟩ := hS
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |(isHermitian_lcpOperator G α δ).eigenvalues₀ i|) hj)
  · exact le_rfl

theorem abs_eigenvalues₀_le_lcpSubdominantRadius {α δ : ℝ} {j : Fin (Fintype.card V)}
    (hj : 2 ≤ j.1) :
    |(isHermitian_lcpOperator G α δ).eigenvalues₀ j| ≤ lcpSubdominantRadius G α δ := by
  rw [lcpSubdominantRadius_def]; dsimp only
  have hjS : j ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 2 ≤ i.1) := by simp [hj]
  split_ifs with hS
  · exact Finset.le_sup' (fun i ↦ |(isHermitian_lcpOperator G α δ).eigenvalues₀ i|) hjS
  · exact (hS ⟨j, hjS⟩).elim

theorem lcpSubdominantRadius_lt_of_forall_lt {α δ c : ℝ} (hc : 0 < c)
    (h : ∀ j : Fin (Fintype.card V), 2 ≤ j.1 →
      |(isHermitian_lcpOperator G α δ).eigenvalues₀ j| < c) :
    lcpSubdominantRadius G α δ < c := by
  rw [lcpSubdominantRadius_def]; dsimp only
  split_ifs with hS
  · rw [Finset.sup'_lt_iff]; exact fun j hj ↦ h j (Finset.mem_filter.mp hj).2
  · exact hc

/-- When `3 ≤ |V|` and the remaining eigenvalues `μ_j` (`j ≥ 2`) are nonnegative, the
subdominant radius equals `|μ_2|` (corresponding to `|1 + β_3|` in 1-based indexing). -/
theorem lcpSubdominantRadius_eq_abs_two_of_nonneg (hcard3 : 3 ≤ Fintype.card V) {α δ : ℝ}
    (hnn : ∀ j : Fin (Fintype.card V), 2 ≤ j.1 →
      0 ≤ (isHermitian_lcpOperator G α δ).eigenvalues₀ j) :
    lcpSubdominantRadius G α δ =
      |(isHermitian_lcpOperator G α δ).eigenvalues₀
        ⟨2, Nat.lt_of_lt_of_le (by decide) hcard3⟩| := by
  have hM := isHermitian_lcpOperator G α δ
  let idx₂ : Fin (Fintype.card V) := ⟨2, Nat.lt_of_lt_of_le (by decide) hcard3⟩
  refine le_antisymm ?_ (abs_eigenvalues₀_le_lcpSubdominantRadius G (j := idx₂) (by simp [idx₂]))
  rw [lcpSubdominantRadius_def]; dsimp only
  split_ifs with hS
  · rw [Finset.sup'_le_iff]; intro j hj
    have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
    rw [abs_of_nonneg (hnn j hj2), abs_of_nonneg (hnn idx₂ (by simp [idx₂]))]
    exact hM.eigenvalues₀_antitone (Fin.le_def.mpr hj2)
  · exact (hS ⟨idx₂, by simp [idx₂]⟩).elim

/-- The scaled shifted position vector `(μ₂^k (y₂ᵀ x[0]))⁻¹ (x[k] - ((uᵀ x[0]) / N) u)` from
repaired `\eqref{position_vector_versus_y_2}`. -/
noncomputable def lcpScaledTrajectory (hcard : 2 ≤ Fintype.card V) (α δ : ℝ)
    (x₀ : V → ℝ) (k : ℕ) : V → ℝ :=
  let idx₁ : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩
  (((isHermitian_lcpOperator G α δ).eigenvalues₀ idx₁ ^ k *
    (lcpEigenvector G α δ idx₁ ⬝ᵥ x₀))⁻¹) •
    (lcpTrajectory G α δ x₀ k - (((1 : V → ℝ) ⬝ᵥ x₀) / (Fintype.card V : ℝ)) • (1 : V → ℝ))

/-- Definitional expansion of `lcpScaledTrajectory`. -/
theorem lcpScaledTrajectory_def (hcard : 2 ≤ Fintype.card V) (α δ : ℝ)
    (x₀ : V → ℝ) (k : ℕ) :
    lcpScaledTrajectory G hcard α δ x₀ k =
      let idx₁ : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩
      (((isHermitian_lcpOperator G α δ).eigenvalues₀ idx₁ ^ k *
        (lcpEigenvector G α δ idx₁ ⬝ᵥ x₀))⁻¹) •
        (lcpTrajectory G α δ x₀ k -
          (((1 : V → ℝ) ⬝ᵥ x₀) / (Fintype.card V : ℝ)) • (1 : V → ℝ)) := by
  rfl

/-- Explicit exponential error bound for `\eqref{position_vector_versus_y_2}`:
`‖lcpScaledTrajectory G hcard α δ x₀ k - y₂‖ ≤ C * (r / |μ₂|) ^ k`. -/
theorem lcpTrajectory_scaled_sub_eigenvector_bound (hdeg : ∀ i : V, 0 < G.degree i)
    (hcard : 2 ≤ Fintype.card V) {α δ : ℝ}
    (h0 : (isHermitian_lcpOperator G α δ).eigenvalues₀
      ⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩ = 1)
    (hsimple : ∀ v : V → ℝ, lcpOperator G α δ *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c)
    {x₀ : V → ℝ}
    (hμ₂ : (isHermitian_lcpOperator G α δ).eigenvalues₀
      ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ ≠ 0)
    (hx₀ : lcpEigenvector G α δ ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ ⬝ᵥ x₀ ≠ 0)
    (k : ℕ) :
    ‖lcpScaledTrajectory G hcard α δ x₀ k -
        lcpEigenvector G α δ ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩‖ ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1),
        |lcpEigenvector G α δ j ⬝ᵥ x₀| /
          |lcpEigenvector G α δ ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ ⬝ᵥ x₀|) *
        (lcpSubdominantRadius G α δ /
          |(isHermitian_lcpOperator G α δ).eigenvalues₀
            ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩|) ^ k := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) hcard)
  let idx₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let idx₁ : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩
  let μ₂ := (isHermitian_lcpOperator G α δ).eigenvalues₀ idx₁
  let y₂ := lcpEigenvector G α δ idx₁
  have hsplit : Finset.univ.erase idx₀ =
      insert idx₁ (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1)) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_filter,
      true_and, ne_eq, Fin.ext_iff]
    dsimp [idx₀, idx₁]; omega
  have hexp' :
      lcpTrajectory G α δ x₀ k - (((1 : V → ℝ) ⬝ᵥ x₀) / (Fintype.card V : ℝ)) • (1 : V → ℝ) =
        (μ₂ ^ k * (y₂ ⬝ᵥ x₀)) • y₂ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1),
            ((isHermitian_lcpOperator G α δ).eigenvalues₀ j ^ k *
              (lcpEigenvector G α δ j ⬝ᵥ x₀)) • lcpEigenvector G α δ j := by
    rw [lcpTrajectory_spectral_expansion G hdeg h0 hsimple x₀ k, hsplit,
      Finset.sum_insert (by simp [idx₁])]
  have hμ₂k : μ₂ ^ k ≠ 0 := pow_ne_zero k hμ₂
  have hdiff :
      lcpScaledTrajectory G hcard α δ x₀ k - y₂ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1),
          (((isHermitian_lcpOperator G α δ).eigenvalues₀ j / μ₂) ^ k *
            ((lcpEigenvector G α δ j ⬝ᵥ x₀) / (y₂ ⬝ᵥ x₀))) • lcpEigenvector G α δ j := by
    rw [lcpScaledTrajectory_def, hexp', smul_add, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero hμ₂k hx₀), one_smul, add_sub_cancel_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; congr 1
    dsimp only [μ₂, y₂, idx₁] at *; rw [div_pow]; field_simp [hμ₂k, hx₀]
  have hr_nn := lcpSubdominantRadius_nonneg G α δ
  rw [hdiff]
  calc
    ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1),
        (((isHermitian_lcpOperator G α δ).eigenvalues₀ j / μ₂) ^ k *
          ((lcpEigenvector G α δ j ⬝ᵥ x₀) / (y₂ ⬝ᵥ x₀))) • lcpEigenvector G α δ j‖
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1),
          ‖(((isHermitian_lcpOperator G α δ).eigenvalues₀ j / μ₂) ^ k *
            ((lcpEigenvector G α δ j ⬝ᵥ x₀) / (y₂ ⬝ᵥ x₀))) • lcpEigenvector G α δ j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1),
          (|lcpEigenvector G α δ j ⬝ᵥ x₀| / |y₂ ⬝ᵥ x₀|) *
            (lcpSubdominantRadius G α δ / |μ₂|) ^ k := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_div]
      let c : ℝ := |lcpEigenvector G α δ j ⬝ᵥ x₀| / |y₂ ⬝ᵥ x₀|
      have hc_nn : 0 ≤ c := div_nonneg (abs_nonneg _) (abs_nonneg _)
      have hpow : (|(isHermitian_lcpOperator G α δ).eigenvalues₀ j| / |μ₂|) ^ k ≤
          (lcpSubdominantRadius G α δ / |μ₂|) ^ k := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (abs_eigenvalues₀_le_lcpSubdominantRadius G
          (Finset.mem_filter.mp hj).2) (abs_nonneg _)) k
      calc
        (|(isHermitian_lcpOperator G α δ).eigenvalues₀ j| / |μ₂|) ^ k * c *
            ‖lcpEigenvector G α δ j‖
            ≤ ((lcpSubdominantRadius G α δ / |μ₂|) ^ k * c) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow hc_nn)
            (lcpEigenvector_norm_le_one G α δ j) (norm_nonneg _)
            (mul_nonneg (pow_nonneg (div_nonneg hr_nn (abs_nonneg _)) k) hc_nn)
        _ = c * (lcpSubdominantRadius G α δ / |μ₂|) ^ k := by ring
    _ = (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1),
          |lcpEigenvector G α δ j ⬝ᵥ x₀| / |y₂ ⬝ᵥ x₀|) *
          (lcpSubdominantRadius G α δ / |μ₂|) ^ k :=
      (Finset.sum_mul _ _ _).symm

/-- **Exponential convergence** (`\eqref{position_vector_versus_y_2}`): the scaled shifted
trajectory converges to the Fiedler-like LCP eigenvector `y₂` as `k → ∞`. -/
theorem tendsto_lcpTrajectory_scaled (hdeg : ∀ i : V, 0 < G.degree i)
    (hcard : 2 ≤ Fintype.card V) {α δ : ℝ}
    (h0 : (isHermitian_lcpOperator G α δ).eigenvalues₀
      ⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩ = 1)
    (hsimple : ∀ v : V → ℝ, lcpOperator G α δ *ᵥ v = v → ∃ c : ℝ, v = fun _ ↦ c)
    {x₀ : V → ℝ}
    (hμ₂ : (isHermitian_lcpOperator G α δ).eigenvalues₀
      ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ ≠ 0)
    (hx₀ : lcpEigenvector G α δ ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ ⬝ᵥ x₀ ≠ 0)
    (hgap : ∀ j : Fin (Fintype.card V), 2 ≤ j.1 →
      |(isHermitian_lcpOperator G α δ).eigenvalues₀ j| <
        |(isHermitian_lcpOperator G α δ).eigenvalues₀
          ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩|) :
    Tendsto (lcpScaledTrajectory G hcard α δ x₀) atTop
      (𝓝 (lcpEigenvector G α δ ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩)) := by
  let idx₁ : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩
  let μ₂ := (isHermitian_lcpOperator G α δ).eigenvalues₀ idx₁
  let C : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ 2 ≤ j.1),
    |lcpEigenvector G α δ j ⬝ᵥ x₀| / |lcpEigenvector G α δ idx₁ ⬝ᵥ x₀|
  have hμ₂_pos : 0 < |μ₂| := abs_pos.mpr hμ₂
  have hpow : Tendsto (fun k : ℕ ↦ C * (lcpSubdominantRadius G α δ / |μ₂|) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (lcpSubdominantRadius_nonneg G α δ) hμ₂_pos.le)
      ((div_lt_one hμ₂_pos).mpr (lcpSubdominantRadius_lt_of_forall_lt G hμ₂_pos hgap)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (lcpTrajectory_scaled_sub_eigenvector_bound G hdeg hcard h0 hsimple hμ₂ hx₀) hpow

/-- End-to-end exponential convergence on the strict interior of the linear feasibility triangle
for a connected graph with `2 ≤ |V|`. -/
theorem tendsto_lcpTrajectory_scaled_of_strict_triangle (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (htri₁ : δ * ((G.maxDegree : ℝ) - 1) < α)
    (htri₂ : α + (δ / 2) * (1 - (G.minDegree : ℝ) / (G.maxDegree : ℝ)) < 1)
    {x₀ : V → ℝ}
    (hμ₂ : (isHermitian_lcpOperator G α δ).eigenvalues₀
      ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ ≠ 0)
    (hx₀ : lcpEigenvector G α δ ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩ ⬝ᵥ x₀ ≠ 0)
    (hgap : ∀ j : Fin (Fintype.card V), 2 ≤ j.1 →
      |(isHermitian_lcpOperator G α δ).eigenvalues₀ j| <
        |(isHermitian_lcpOperator G α δ).eigenvalues₀
          ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩|) :
    Tendsto (lcpScaledTrajectory G hcard α δ x₀) atTop
      (𝓝 (lcpEigenvector G α δ ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩)) := by
  have : Nonempty V := hconn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ i : V, 0 < G.degree i := fun i ↦ hconn.preconnected.degree_pos_of_nontrivial i
  have hmin : 0 < G.minDegree := by
    obtain ⟨i, hi⟩ := G.exists_minimal_degree_vertex
    exact hi ▸ hdeg i
  have hnn := lcpOperator_nonneg_of_triangle G hmin hα hδ htri₁.le htri₂.le
  obtain ⟨hsupp, _, h0, _⟩ :=
    prop_M_eigenvalues_of_strict_triangle G hconn hcard hα hδ htri₁ htri₂
  exact tendsto_lcpTrajectory_scaled G hdeg hcard h0
    (fun _ hv ↦ lcpOperator_eigenspace_one G hnn (by rwa [hsupp]) hv) hμ₂ hx₀ hgap

end ShiftInvarianceAndExpansion

end Papers.arxiv_2209_11617
