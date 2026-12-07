module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rogozin, Demyan Yarmoshik, Ksenia
   Kopylova, Alexander Gasnikov, "Decentralized Strongly-Convex Optimization with Affine
   Constraints: Primal and Dual Approaches", arXiv:2207.04555, https://arxiv.org/abs/2207.04555,
   DOI: https://doi.org/10.1007/978-3-031-22990-9_7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04555.LocallyDualApproach

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Regularized Least-Squares Objectives and Concrete Multi-Node Network Witness

Regularized least-squares local objectives
`f_i(x) = \frac{1}{2}\|C_i x - d_i\|_2^2 + \frac{\theta}{2}\|x\|_2^2` and block-diagonal lifted
objective `F(\mathbf{x}) = \frac{1}{2}\|\mathbf{C}\mathbf{x} - \mathbf{d}\|_2^2 +`
`\frac{\theta}{2}\|\mathbf{x}\|_2^2` (`arXiv:2207.04555`, Section 7, lines 401–409), together with a
concrete 3-node connected path-network instance with nonzero rank-deficient affine constraint
matrix `B` jointly satisfying Assumptions 3.1 and 3.2 and all hypotheses of the primal, globally
dual, and locally dual convergence theorems.

## Main declarations

* `Papers.arxiv_2207_04555.quadLocalObj`, `Papers.arxiv_2207_04555.quadLocalGrad`,
  `Papers.arxiv_2207_04555.quadLocalObj_strongConvexOn`,
  `Papers.arxiv_2207_04555.quadLocalObj_hasLipschitzGrad`,
  `Papers.arxiv_2207_04555.quadLiftedObj_eq_sum_norm_sq`.
* `Papers.arxiv_2207_04555.pathGraphThree`, `Papers.arxiv_2207_04555.pathGraphThree_connected`,
  `Papers.arxiv_2207_04555.witnessConstraintMatrix`, `Papers.arxiv_2207_04555.witnessTargets`,
  `Papers.arxiv_2207_04555.decentralized_affinely_constrained_joint_witness`.

## Source correspondence

* `main.tex` (Section 7, lines 400–410; joint satisfiability of Assumptions 3.1–3.2 and
  Sections 4–6).

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph Set
open scoped InnerProductSpace

namespace Papers.arxiv_2207_04555

private lemma ofLp_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin]

private lemma inner_toEuclideanLin_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm y (M.toEuclideanLin x), real_inner_comm (Mᵀ.toEuclideanLin y) x]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_toEuclideanLin_apply, dotProduct_mulVec, vecMul_transpose]

/-! ### 1. Regularized Least-Squares Objective Family (`main.tex:401–409`) -/

section QuadraticObjectives

/-- Local regularized least-squares objective
`f_i(x) = \frac{1}{2}\|C_i x - d_i\|_2^2 + \frac{\theta}{2}\|x\|_2^2` (`main.tex:403`). -/
noncomputable def quadLocalObj {q d : ℕ} (C : Matrix (Fin q) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖C.toEuclideanLin x - b‖ ^ 2 + (θ / 2) * ‖x‖ ^ 2

theorem quadLocalObj_def {q d : ℕ} (C : Matrix (Fin q) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadLocalObj C b θ x = (1 / 2 : ℝ) * ‖C.toEuclideanLin x - b‖ ^ 2 + (θ / 2) * ‖x‖ ^ 2 := by
  rfl

/-- Gradient `\nabla f_i(x) = C_i^\top (C_i x - d_i) + \theta x`. -/
noncomputable def quadLocalGrad {q d : ℕ} (C : Matrix (Fin q) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Cᵀ.toEuclideanLin (C.toEuclideanLin x - b) + θ • x

theorem quadLocalGrad_def {q d : ℕ} (C : Matrix (Fin q) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadLocalGrad C b θ x = Cᵀ.toEuclideanLin (C.toEuclideanLin x - b) + θ • x := by rfl

/-- Lifted global objective `F(\mathbf{x}) = \sum_{i=1}^m f_i(x_i)` decomposes into the block
least-squares residual plus `\frac{\theta}{2}\|\mathbf{x}\|_2^2` (`main.tex:407`). -/
theorem quadLiftedObj_eq_sum_norm_sq {m q d : ℕ}
    (C : Fin m → Matrix (Fin q) (Fin d) ℝ) (b : Fin m → EuclideanSpace ℝ (Fin q))
    (θ : ℝ) (x : StackedVec m d) :
    liftedObj (fun i ↦ quadLocalObj (C i) (b i) θ) x =
      (1 / 2 : ℝ) * ∑ i : Fin m, ‖(C i).toEuclideanLin (unstackVec x i) - b i‖ ^ 2 +
        (θ / 2) * ‖x‖ ^ 2 := by
  simp only [liftedObj_def, quadLocalObj, Finset.sum_add_distrib, ← Finset.mul_sum,
    norm_sq_eq_sum_unstackVec]

/-- Strong convexity (`\theta`-strongly convex on `Set.univ`) of `quadLocalObj C b θ`. -/
theorem quadLocalObj_strongConvexOn {q d : ℕ} (C : Matrix (Fin q) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    StrongConvexOn Set.univ θ (quadLocalObj C b θ) := by
  rw [strongConvexOn_iff_convex]
  have hsub : (fun x : EuclideanSpace ℝ (Fin d) ↦ quadLocalObj C b θ x - θ / 2 * ‖x‖ ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * ‖C.toEuclideanLin x - b‖ ^ 2 := by
    ext x; dsimp only [quadLocalObj]; ring
  rw [hsub]
  have hconv_norm : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖C.toEuclideanLin x - b‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
    dsimp only
    have haff : C.toEuclideanLin (u • x + v • y) - b =
        u • (C.toEuclideanLin x - b) + v • (C.toEuclideanLin y - b) := by
      rw [map_add, map_smul, map_smul]
      calc u • C.toEuclideanLin x + v • C.toEuclideanLin y - b
          = u • C.toEuclideanLin x + v • C.toEuclideanLin y - (u + v) • b := by rw [huv, one_smul]
        _ = _ := by module
    rw [haff]
    have htri : ‖u • (C.toEuclideanLin x - b) + v • (C.toEuclideanLin y - b)‖ ≤
        u * ‖C.toEuclideanLin x - b‖ + v * ‖C.toEuclideanLin y - b‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    have hsq1 : ‖u • (C.toEuclideanLin x - b) + v • (C.toEuclideanLin y - b)‖ ^ 2 ≤
        (u * ‖C.toEuclideanLin x - b‖ + v * ‖C.toEuclideanLin y - b‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
    set a := ‖C.toEuclideanLin x - b‖
    set c := ‖C.toEuclideanLin y - b‖
    have hconv_sq : (u * a + v * c) ^ 2 ≤ u * a ^ 2 + v * c ^ 2 := by
      have hdiff : u * a ^ 2 + v * c ^ 2 - (u * a + v * c) ^ 2 =
          (u + v) * (u * a ^ 2 + v * c ^ 2) - (u * a + v * c) ^ 2 := by rw [huv, one_mul]
      have hnonneg : 0 ≤ u * v * (a - c) ^ 2 := by positivity
      linarith [show (u + v) * (u * a ^ 2 + v * c ^ 2) - (u * a + v * c) ^ 2 =
        u * v * (a - c) ^ 2 by ring]
    simpa only [smul_eq_mul] using hsq1.trans hconv_sq
  exact hconv_norm.smul (by positivity)

/-- Lipschitz smoothness (`(symmMaxEig (Cᵀ * C) + θ)`-Lipschitz gradient `quadLocalGrad C b θ`)
of `quadLocalObj C b θ` for `0 ≤ θ`. -/
theorem quadLocalObj_hasLipschitzGrad {q d : ℕ} (C : Matrix (Fin q) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) {θ : ℝ} (hθ : 0 ≤ θ) :
    TauCeti.HasLipschitzGrad (symmMaxEig (Cᵀ * C) (isSymm_gram C) + θ)
      (quadLocalObj C b θ) (quadLocalGrad C b θ) := by
  have hmax_nn : 0 ≤ symmMaxEig (Cᵀ * C) (isSymm_gram C) := by
    by_cases hne : Nonempty (Fin d)
    · have _ : Nonempty (Fin d) := hne
      rw [symmMaxEig_of_nonempty]
      have hH := isHermitian_iff_isSymm.mpr (isSymm_gram C)
      have hG : (Cᵀ * C).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨isSymm_gram C, fun x ↦ ?_⟩
        rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      exact (hH.posSemidef_iff_minEigenvalue_nonneg.mp hG).trans hH.minEigenvalue_le_maxEigenvalue
    · have _ : IsEmpty (Fin d) := not_nonempty_iff.mp hne
      rw [symmMaxEig_of_isEmpty]
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let hC_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
      C.toEuclideanLin.toContinuousLinearMap
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖hC_clm z - b‖ ^ 2)
        (innerSL ℝ (Cᵀ.toEuclideanLin (C.toEuclideanLin x - b))) x := by
      have hsm :=
        (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin q))).hasFDerivAt
          (hC_clm x - b)
      have haff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ hC_clm z - b) hC_clm x :=
        hC_clm.hasFDerivAt.sub_const b
      have heq1 : ((fun y ↦ ‖y‖ ^ 2 / 2) ∘ fun z ↦ hC_clm z - b) =
          fun z ↦ (1 / 2 : ℝ) * ‖hC_clm z - b‖ ^ 2 := by
        ext z; simp only [Function.comp_apply]; ring
      have hcomp := (hsm.comp x haff).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq1.symm)
      refine hcomp.congr_fderiv ?_
      ext v
      change ⟪C.toEuclideanLin x - b, C.toEuclideanLin v⟫_ℝ =
        ⟪Cᵀ.toEuclideanLin (C.toEuclideanLin x - b), v⟫_ℝ
      rw [real_inner_comm, inner_toEuclideanLin_eq_transpose, real_inner_comm]
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (θ / 2) * ‖z‖ ^ 2)
        (innerSL ℝ (θ • x)) x := by
      have hsm := ((TauCeti.hasLipschitzGrad_half_norm_sq
        (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt x).const_mul θ
      have heq2 : (fun y : EuclideanSpace ℝ (Fin d) ↦ θ * (‖y‖ ^ 2 / 2)) =
          fun z ↦ (θ / 2) * ‖z‖ ^ 2 := by
        ext z; ring
      have hsm' := hsm.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq2.symm)
      refine hsm'.congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, id_eq, real_inner_smul_left]
      ring
    have heq3 : ((fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖hC_clm z - b‖ ^ 2) +
        fun z ↦ (θ / 2) * ‖z‖ ^ 2) = quadLocalObj C b θ := by
      ext z
      dsimp only [Pi.add_apply, quadLocalObj, hC_clm, LinearMap.coe_toContinuousLinearMap]
      rfl
    have hsum := (h1.add h2).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq3.symm)
    refine hsum.congr_fderiv ?_
    ext v
    simp [quadLocalGrad]
  · have hdiff : quadLocalGrad C b θ x - quadLocalGrad C b θ y =
        (Cᵀ * C).toEuclideanLin (x - y) + θ • (x - y) := by
      simp only [quadLocalGrad]
      have h1 : Cᵀ.toEuclideanLin (C.toEuclideanLin x - b) -
          Cᵀ.toEuclideanLin (C.toEuclideanLin y - b) = (Cᵀ * C).toEuclideanLin (x - y) := by
        rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub]
        ext i; simp [mulVec_mulVec]
      calc Cᵀ.toEuclideanLin (C.toEuclideanLin x - b) + θ • x -
            (Cᵀ.toEuclideanLin (C.toEuclideanLin y - b) + θ • y)
          = (Cᵀ.toEuclideanLin (C.toEuclideanLin x - b) -
              Cᵀ.toEuclideanLin (C.toEuclideanLin y - b)) + (θ • x - θ • y) := by abel
        _ = (Cᵀ * C).toEuclideanLin (x - y) + θ • (x - y) := by rw [h1, ← smul_sub]
    have hG_psd : (Cᵀ * C).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isSymm_gram C, fun z ↦ ?_⟩
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hG_norm : ‖(Cᵀ * C).toEuclideanLin (x - y)‖ ≤
        symmMaxEig (Cᵀ * C) (isSymm_gram C) * ‖x - y‖ :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmax_nn (norm_nonneg _))).1
        ((norm_toEuclideanLin_sq_le_symmMaxEig_sq hG_psd (x - y)).trans_eq (by ring))
    rw [hdiff]
    calc ‖(Cᵀ * C).toEuclideanLin (x - y) + θ • (x - y)‖
        ≤ ‖(Cᵀ * C).toEuclideanLin (x - y)‖ + ‖θ • (x - y)‖ := norm_add_le _ _
      _ ≤ symmMaxEig (Cᵀ * C) (isSymm_gram C) * ‖x - y‖ + θ * ‖x - y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hθ]
          linarith
      _ = (symmMaxEig (Cᵀ * C) (isSymm_gram C) + θ) * ‖x - y‖ := by ring

end QuadraticObjectives

/-! ### 2. Concrete 3-Node Path-Graph Network Witness -/

section NetworkWitness

/-- Undirected 3-node path communication graph `0 — 1 — 2` (`SimpleGraph (Fin 3)`). -/
@[expose] def pathGraphThree : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun i j h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

/-- `pathGraphThree` is connected. -/
theorem pathGraphThree_connected : pathGraphThree.Connected where
  preconnected i j := by
    have h01 : pathGraphThree.Reachable 0 1 := Adj.reachable (by simp [pathGraphThree])
    have h12 : pathGraphThree.Reachable 1 2 := Adj.reachable (by simp [pathGraphThree])
    have h02 : pathGraphThree.Reachable 0 2 := h01.trans h12
    fin_cases i <;> fin_cases j
    · exact Reachable.refl 0
    · exact h01
    · exact h02
    · exact h01.symm
    · exact Reachable.refl 1
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact Reachable.refl 2
  nonempty := ⟨0⟩

/-- Rank-1 constraint matrix `B = [[1, 0]] ∈ ℝ^{1 × 2}` (`B x = 0 ↔ x_0 = 0`). -/
@[expose] def witnessConstraintMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0

private lemma witnessConstraintMatrix_ne_zero : witnessConstraintMatrix ≠ 0 := by
  intro h0
  have h := congrFun (congrFun h0 0) 0
  simp [witnessConstraintMatrix] at h

private lemma witnessConstraintMatrix_ker_nontrivial :
    ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧
      witnessConstraintMatrix.toEuclideanLin u = 0 := by
  refine ⟨WithLp.toLp 2 ![0, 1], ?_, ?_⟩
  · intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) 1
    simp at h1
  · ext i; fin_cases i
    rw [ofLp_toEuclideanLin_apply]
    simp [witnessConstraintMatrix, mulVec, dotProduct]

/-- Target vectors `d_0 = (1, 2), d_1 = (3, 4), d_2 = (5, 6)` for the 3-node network witness. -/
noncomputable def witnessTargets : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 2]
  | 1 => WithLp.toLp 2 ![3, 4]
  | 2 => WithLp.toLp 2 ![5, 6]

theorem witnessTargets_def (i : Fin 3) :
    witnessTargets i = match i with
      | 0 => WithLp.toLp 2 ![1, 2]
      | 1 => WithLp.toLp 2 ![3, 4]
      | 2 => WithLp.toLp 2 ![5, 6] := by
  fin_cases i <;> rfl

/-- **Intended-domain joint non-vacuity witness**: on the 3-node connected path graph
`pathGraphThree` with Laplacian mixing matrix `W`, rank-1 constraint matrix `B = [[1, 0]]`, and
heterogeneous regularized least-squares local objectives `f_i(x) = \frac{1}{2}\|x - d_i\|^2 +`
`\frac{1}{2}\|x\|^2`, Assumptions 3.1 and 3.2 hold simultaneously with `W ≠ 0`, `\ker W ≠ {0}`,
`B ≠ 0`, `\ker B ≠ {0}`, `nullDim B = 1`, and a unique active feasible optimum
`x^* = \mathrm{col}((0, 2), (0, 2), (0, 2))` where `\nabla f_i(x^*) \ne 0`. -/
theorem decentralized_affinely_constrained_joint_witness :
    let W := @SimpleGraph.lapMatrix (Fin 3) ℝ _ pathGraphThree (Classical.decRel _)
    let B := witnessConstraintMatrix
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i ↦ quadLocalObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (witnessTargets i) 1
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ quadLocalGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) (witnessTargets i) 1
    IsMixingMatrix pathGraphThree W ∧
      W ≠ 0 ∧
      (∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ W.toEuclideanLin v = 0) ∧
      B ≠ 0 ∧
      (∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ B.toEuclideanLin u = 0) ∧
      nullDim B = 1 ∧
      IsSmoothStronglyConvexObj 1 2 f g ∧
      let xStar := stackVec (fun _ : Fin 3 ↦ (WithLp.toLp 2 ![0, 2] : EuclideanSpace ℝ (Fin 2)))
      (commMatrix W 2).toEuclideanLin xStar = 0 ∧
        (constraintMatrix 3 B).toEuclideanLin xStar = 0 ∧
        IsMinOn (liftedObj f)
          {z : StackedVec 3 2 | (commMatrix W 2).toEuclideanLin z = 0 ∧
            (constraintMatrix 3 B).toEuclideanLin z = 0} xStar ∧
        g 0 (WithLp.toLp 2 ![0, 2]) ≠ 0 := by
  let _ : DecidableRel pathGraphThree.Adj := Classical.decRel _
  let W := pathGraphThree.lapMatrix ℝ
  let B := witnessConstraintMatrix
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i ↦ quadLocalObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (witnessTargets i) 1
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ quadLocalGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) (witnessTargets i) 1
  have hW : IsMixingMatrix pathGraphThree W :=
    lapMatrix_isMixingMatrix pathGraphThree_connected
  obtain ⟨hW0, hWker⟩ := isMixingMatrix_ne_zero_and_ker (by decide : 2 ≤ 3) hW
  have hI_gram : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) = 1 := by simp
  have hI_max : symmMaxEig ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) (isSymm_gram 1) = 1 := by
    rw [symmMaxEig_of_nonempty]
    have h1 :
        (isHermitian_iff_isSymm.mpr (isSymm_gram (1 : Matrix (Fin 2) (Fin 2) ℝ))).maxEigenvalue =
        (isHermitian_iff_isSymm.mpr
          (isSymm_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm)).maxEigenvalue := by
      simp only [hI_gram]
    rw [h1]
    exact IsHermitian.maxEigenvalue_one
  have hobj : IsSmoothStronglyConvexObj 1 2 f g := by
    refine ⟨zero_lt_one, by norm_num, fun i ↦ ?_⟩
    refine ⟨quadLocalObj_strongConvexOn 1 (witnessTargets i) 1, ?_⟩
    have hsm := quadLocalObj_hasLipschitzGrad (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (witnessTargets i) zero_le_one
    rwa [hI_max, show (1 : ℝ) + 1 = 2 by norm_num] at hsm
  have hnullDim : nullDim B = 1 := by
    have h1 : Module.finrank ℝ (LinearMap.range B.toEuclideanLin) + nullDim B = 2 := by
      rw [nullDim_def]
      simpa [finrank_euclideanSpace_fin] using
        LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
    have hrange_le : Module.finrank ℝ (LinearMap.range B.toEuclideanLin) ≤ 1 := by
      simpa [finrank_euclideanSpace_fin] using
        (Submodule.finrank_le (LinearMap.range B.toEuclideanLin))
    have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range B.toEuclideanLin) := by
      by_contra h0
      push Not at h0
      have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      have hmem : B.toEuclideanLin (WithLp.toLp 2 ![1, 0]) = 0 := by
        rw [← Submodule.mem_bot (R := ℝ), ← hbot]
        exact ⟨_, rfl⟩
      have hc := congrFun (congrArg WithLp.ofLp hmem) 0
      rw [ofLp_toEuclideanLin_apply] at hc
      simp [B, witnessConstraintMatrix, mulVec, dotProduct] at hc
    omega
  refine ⟨hW, hW0, hWker, witnessConstraintMatrix_ne_zero,
    witnessConstraintMatrix_ker_nontrivial, hnullDim, hobj, ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  have hBx₀ : B.toEuclideanLin x₀ = 0 := by
    ext i; fin_cases i
    rw [ofLp_toEuclideanLin_apply]
    simp [B, witnessConstraintMatrix, x₀, mulVec, dotProduct]
  have hmin₀ : IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 3, f i u)
      {u : EuclideanSpace ℝ (Fin 2) | B.toEuclideanLin u = 0} x₀ := by
    intro u hu
    have hu0 : u.ofLp 0 = 0 := by
      have hc := congrFun (congrArg WithLp.ofLp hu) 0
      rw [ofLp_toEuclideanLin_apply] at hc
      simpa [B, witnessConstraintMatrix, mulVec, dotProduct, Fin.sum_univ_two] using hc
    change ∑ i : Fin 3, f i x₀ ≤ ∑ i : Fin 3, f i u
    simp only [Fin.sum_univ_three, f, quadLocalObj, witnessTargets, x₀,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ofLp_toEuclideanLin_apply, Matrix.one_mulVec,
      WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, hu0]
    nlinarith [sq_nonneg (u.ofLp 1 - 2)]
  have hg0 : g 0 x₀ ≠ 0 := by
    intro h0
    have hc := congrFun (congrArg WithLp.ofLp h0) 0
    simp only [g, quadLocalGrad, witnessTargets, x₀, Matrix.transpose_one,
      ofLp_toEuclideanLin_apply, Matrix.one_mulVec, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at hc
    norm_num at hc
  have hequiv := (lifted_problem_equiv_initial (by decide : 0 < 3) hW B f
    (stackVec fun _ : Fin 3 ↦ x₀)).2 ⟨x₀, rfl, hBx₀, hmin₀⟩
  exact ⟨hequiv.1, hequiv.2.1, hequiv.2.2, hg0⟩

end NetworkWitness

end Papers.arxiv_2207_04555

end
