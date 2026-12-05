module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfei Song, "Positive Invariance Condition
   for Continuous Dynamical Systems Based on Nagumo Theorem", arXiv:2207.05429,
   https://arxiv.org/abs/2207.05429. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_05429.Nagumo
public import Papers.arxiv_2207_05429.TangentCones
public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quadratic Positive Invariance Conditions for Ellipsoids and Lorentz Cones

Formalization of Section 3.2 ("Positive Invariance Condition of Ellipsoids and Lorenz Cones",
lines 674–845) of Yunfei Song, *Positive Invariance Condition for Continuous Dynamical Systems
Based on Nagumo Theorem* (`arXiv:2207.05429v1`), in Lean with standard axioms.

## Main declarations

- **Boundary invariance (Theorem 3.12, lines 674–684)**:
  `ellipsoid_isPositivelyInvariantIVP_iff`, `lorentzCone_isPositivelyInvariantIVP_iff`,
  `lorentzCone_dim1_frontier_condition_counterexample`.
- **Ellipsoid NLP, KKT `(27)`–`(38)` & Lyapunov LMI (`\label{iceq41}`–`\label{iceq46}`,
  lines 691–791)**: `ellipsoidQuadObj`, `ellipsoidQuadObj_eq_neg_dotProduct`,
  `ellipsoidQuadObj_nonneg_iff`, `ellipsoidQuadNLP`, `hasLICQ_ellipsoidQuadNLP`,
  `isKKTPoint_ellipsoidQuadNLP_iff`, `ellipsoid_kkt_firstOrder_props`,
  `ellipsoid_orthogonal_split_eigenvector_eq`, `ellipsoid_secondOrderKKT_le_zero`,
  `ellipsoid_secondOrderKKT_iff_system38`, `ellipsoid_linear_isPositivelyInvariantIVP_iff_lmi`.
- **Lorentz-cone KKT `(39)`–`(43)`, discrepancy witnesses, cross-section & $\mathcal{S}$-lemma
  (`\label{iceq51}`–`\label{iceq55555}`, lines 793–845)**:
  `lorentz_secondOrderKKT_strict_le_zero`, `lorentz_eq39_hyperboloid_counterexample`,
  `lorentz_eq43_boundary_alpha_counterexample`, `lorentzCrossSection`,
  `isCompact_lorentzCrossSection`, `lorentzCone_isPositivelyInvariantIVP_iff_crossSection`,
  `lorentzCrossSectionNLP`, `hasLICQ_lorentzCrossSectionNLP`,
  `lorentzCrossSection_firstOrderKKT`,
  `lorentzCone_linear_isPositivelyInvariantIVP_iff_exists_lmi`,
  `exists_nonDiag_lorentzCone_invariant_fin2`, `exists_nonDiag_lorentzCone_invariant_fin3`.
-/

public section

namespace Papers.arxiv_2207_05429.QuadraticOpt

noncomputable section

open Set Function Filter Optimization _root_.Matrix
open scoped Matrix MatrixOrder Gradient InnerProductSpace Topology

/-! ### Section 1: Boundary Positive Invariance Criteria (Theorem 3.12) -/

section BoundaryInvariance

private lemma dotProduct_mulVec_comm_of_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x y : Fin n → ℝ) : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq]

private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

private lemma continuousOn_matrix_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousOn
      (uncurry fun _ : ℝ ↦ (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      (Ici 0 ×ˢ univ) :=
  ((LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).comp continuous_snd).continuousOn

private lemma isSymm_transpose_mul_add_mul_sub_smul {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (η : ℝ) :
    (Aᵀ * Q + Q * A - η • Q).IsSymm := by
  change (Aᵀ * Q + Q * A - η • Q)ᵀ = Aᵀ * Q + Q * A - η • Q
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq, add_comm]

private lemma quadForm_transpose_mul_add_mul_eq {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ x) = 2 * (x ⬝ᵥ (Q *ᵥ (A *ᵥ x))) := by
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_mulVec_comm_of_isSymm hQ (A *ᵥ x) x]
  ring

private lemma continuous_quadForm_euclidean {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  have hEq : (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) =
      fun y ↦ ⟪y, M.toEuclideanLin y⟫_ℝ :=
    funext fun y ↦ (Matrix.inner_toEuclideanLin_eq_dotProduct M y y).symm
  rw [hEq]; exact continuous_id.inner (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin)

private lemma continuous_linearDot_euclidean {n : ℕ} (v : Fin n → ℝ) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ v := by
  have hEq : (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ v) = fun y ↦ ⟪y, WithLp.toLp 2 v⟫_ℝ :=
    funext fun y ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hEq]; exact continuous_id.inner continuous_const

/-- **Theorem 3.12 (Ellipsoid case)**: for a continuous non-autonomous dynamical system
`x'(t) = f(t, x(t))` (`t ≥ 0`) with globally unique forward IVP solutions on `Convex.ellipsoidSet Q`
(`Q.PosDef`), the ellipsoid is positively invariant if and only if `x^T Q f(t₀, x) ≤ 0` for all
`t₀ ≥ 0` and all boundary points `x ∈ frontier (Convex.ellipsoidSet Q)`. -/
theorem ellipsoid_isPositivelyInvariantIVP_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (huniq : ODE.HasUniqueGlobalIVPOn f (Convex.ellipsoidSet Q)) :
    ODE.IsPositivelyInvariantIVP f (Convex.ellipsoidSet Q) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x ∈ frontier (Convex.ellipsoidSet Q),
        x.ofLp ⬝ᵥ (Q *ᵥ (f t₀ x).ofLp) ≤ 0 := by
  have hQs : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  rw [ODE.isPositivelyInvariantIVP_euclideanSpace_iff_frontier
    (Convex.isClosed_ellipsoidSet Q) (Convex.convex_ellipsoidSet hQ) hf huniq]
  refine forall₂_congr fun t₀ _ ↦ forall₂_congr fun x hx ↦ ?_
  rw [Convex.mem_posTangentConeAt_ellipsoidSet_iff_of_mem_frontier hQ hx,
    dotProduct_mulVec_comm_of_isSymm hQs]

/-- **Theorem 3.12 (Lorentz cone case)**: in dimension `2 ≤ n`, for a continuous non-autonomous
dynamical system `x'(t) = f(t, x(t))` (`t ≥ 0`) with globally unique forward IVP solutions on
`Convex.lorentzConeSet Q u` (`Convex.IsLorentzMatrix Q u`), the Lorentz cone is positively
invariant if and only if `x^T Q f(t₀, x) ≤ 0` for all `t₀ ≥ 0` and all boundary points
`x ∈ frontier (Convex.lorentzConeSet Q u)`. -/
theorem lorentzCone_isPositivelyInvariantIVP_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hQ : Convex.IsLorentzMatrix Q u) (hn : 2 ≤ n)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (huniq : ODE.HasUniqueGlobalIVPOn f (Convex.lorentzConeSet Q u)) :
    ODE.IsPositivelyInvariantIVP f (Convex.lorentzConeSet Q u) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x ∈ frontier (Convex.lorentzConeSet Q u),
        x.ofLp ⬝ᵥ (Q *ᵥ (f t₀ x).ofLp) ≤ 0 := by
  have hQs : Q.IsSymm := (Convex.isLorentzMatrix_iff.mp hQ).1
  rw [ODE.isPositivelyInvariantIVP_euclideanSpace_iff_frontier
    (Convex.isClosed_lorentzConeSet Q u) hQ.convex_lorentzConeSet hf huniq]
  refine forall₂_congr fun t₀ ht₀ ↦ ⟨fun htan x hx ↦ ?_, fun hbd x hx ↦ ?_⟩
  · by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [dotProduct_mulVec_comm_of_isSymm hQs]
      exact (hQ.mem_posTangentConeAt_lorentzConeSet_iff_of_mem_frontier_ne_zero hx hx0).mp
        (htan x hx)
  · by_cases hx0 : x = 0
    · subst hx0
      rw [hQ.posTangentConeAt_lorentzConeSet_zero_eq_setOf_forall, Set.mem_ofPred_eq]
      have hbd_zero : ∀ w ∈ frontier (Convex.lorentzConeSet Q u),
          w.ofLp ⬝ᵥ (Q *ᵥ (f t₀ 0).ofLp) ≤ 0 := by
        intro w hw
        have hw' := hw; rw [hQ.frontier_lorentzConeSet, Set.mem_ofPred_eq] at hw'
        have hseq_le : ∀ k : ℕ, w.ofLp ⬝ᵥ (Q *ᵥ (f t₀ ((1 / (k + 1 : ℝ)) • w)).ofLp) ≤ 0 := by
          intro k
          have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
          have hk_bd := hbd ((1 / (k + 1 : ℝ)) • w) (by
            rw [hQ.frontier_lorentzConeSet, Set.mem_ofPred_eq]
            exact ⟨by simp [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct,
              dotProduct_smul, smul_eq_mul, hw'.1],
              by simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul];
                 exact mul_nonpos_of_nonneg_of_nonpos hk_pos.le hw'.2⟩)
          simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul] at hk_bd
          exact nonpos_of_mul_nonpos_right hk_bd hk_pos
        have hdot_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
            w.ofLp ⬝ᵥ (Q *ᵥ (f t₀ y).ofLp)) := by
          rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ w.ofLp ⬝ᵥ (Q *ᵥ (f t₀ y).ofLp)) =
              fun y ↦ (f t₀ y).ofLp ⬝ᵥ (Q *ᵥ w.ofLp) from
            funext fun y ↦ dotProduct_mulVec_comm_of_isSymm hQs w.ofLp (f t₀ y).ofLp]
          exact (continuous_linearDot_euclidean (Q *ᵥ w.ofLp)).comp
            (hf.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht₀, trivial⟩)
        exact le_of_tendsto' ((hdot_cont.tendsto 0).comp (by
          simpa only [zero_smul] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w)) hseq_le
      intro z hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hQ.exists_mem_frontier_add_eq hn hz
      rw [dotProduct_mulVec_comm_of_isSymm hQs, WithLp.ofLp_add, add_dotProduct]
      linarith [hbd_zero z₁ hz₁, hbd_zero z₂ hz₂]
    · rw [hQ.mem_posTangentConeAt_lorentzConeSet_iff_of_mem_frontier_ne_zero hx hx0,
        dotProduct_mulVec_comm_of_isSymm hQs]
      exact hbd x hx

/-- Dimension sharpness for Theorem 3.12 on Lorentz cones: in dimension `n = 1`, the standard
Lorentz cone `{x | 0 ≤ x 0}` has boundary `{0}`, so `x^T Q f(t₀, x) ≤ 0` holds vacuously at the
vertex `0` even for the outward constant vector field `f t x = -e₀`, which violates positive
invariance. -/
theorem lorentzCone_dim1_frontier_condition_counterexample :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.lorentzSignDiag 1
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ -EuclideanSpace.single 0 (1 : ℝ)
    Convex.IsLorentzMatrix Q u ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x ∈ frontier (Convex.lorentzConeSet Q u),
        x.ofLp ⬝ᵥ (Q *ᵥ (f t₀ x).ofLp) ≤ 0) ∧
      ¬ ODE.IsPositivelyInvariantIVP f (Convex.lorentzConeSet Q u) := by
  intro Q u f
  have hQ : Convex.IsLorentzMatrix Q u := Convex.isLorentzMatrix_lorentzSignDiag 1
  have hfront_eq : frontier (Convex.lorentzConeSet Q u) = {0} := by
    rw [hQ.frontier_lorentzConeSet]; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Q, u, Matrix.lorentzSignDiag_def,
      dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_one, Fin.val_zero, zero_add, ↓reduceIte,
      PiLp.ofLp_single, Pi.single_apply]
    exact ⟨fun ⟨hsq, _⟩ ↦ by ext i; fin_cases i; simp; nlinarith, by rintro rfl; simp⟩
  refine ⟨hQ, fun _ _ x hx ↦ by rw [hfront_eq, Set.mem_singleton_iff] at hx; subst hx; simp,
    fun hinv ↦ ?_⟩
  have h1_mem := hinv 0 le_rfl 0 (Convex.zero_mem_lorentzConeSet Q u) (fun t : ℝ ↦ t • (-u))
    ⟨by simp, fun t _ ↦ by simpa using ((hasDerivAt_id' t).smul_const (-u)).hasDerivWithinAt⟩
    1 (by norm_num)
  rw [Convex.mem_lorentzConeSet_iff] at h1_mem
  have hbad := h1_mem.2
  simp only [Q, u, Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_one, Fin.val_zero, zero_add, ↓reduceIte, WithLp.ofLp_smul, WithLp.ofLp_neg,
    Pi.smul_apply, Pi.neg_apply, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul] at hbad
  linarith

end BoundaryInvariance

/-! ### Section 2: Ellipsoid Boundary Optimization and Second-Order KKT -/

section EllipsoidOptimization

/-- Quadratic minimization objective `-(1 / 2) x^T (A^T Q + Q A) x` from `(29)`. -/
@[expose] def ellipsoidQuadObj {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (x ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ x))

/-- Definitional unfolding of `ellipsoidQuadObj`. -/
theorem ellipsoidQuadObj_def {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidQuadObj A Q = fun x ↦ -(1 / 2 : ℝ) * (x ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ x)) := rfl

@[simp, grind =] theorem ellipsoidQuadObj_apply {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ellipsoidQuadObj A Q x = -(1 / 2 : ℝ) * (x ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ x)) := rfl

/-- When `Q` is symmetric, `ellipsoidQuadObj A Q x = -(x^T Q (A x))`. -/
theorem ellipsoidQuadObj_eq_neg_dotProduct {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → ℝ) :
    ellipsoidQuadObj A Q x = -(x ⬝ᵥ (Q *ᵥ (A *ᵥ x))) := by
  rw [ellipsoidQuadObj_apply, quadForm_transpose_mul_add_mul_eq A Q hQ x]; ring

/-- When `Q` is symmetric, `0 ≤ ellipsoidQuadObj A Q x` holds iff `x^T Q (A x) ≤ 0`. -/
theorem ellipsoidQuadObj_nonneg_iff {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → ℝ) :
    0 ≤ ellipsoidQuadObj A Q x ↔ x ⬝ᵥ (Q *ᵥ (A *ᵥ x)) ≤ 0 := by
  rw [ellipsoidQuadObj_eq_neg_dotProduct hQ x, neg_nonneg]

/-- Nonlinear programming formulation `(29)` of ellipsoid boundary maximization. -/
@[expose] def ellipsoidQuadNLP {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin 1) (Fin 0) where
  obj x := ellipsoidQuadObj A Q x.ofLp
  eqCon _ x := x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) - 1
  ineqCon := Fin.elim0

/-- Definitional unfolding of `ellipsoidQuadNLP`. -/
theorem ellipsoidQuadNLP_def {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidQuadNLP A Q =
      { obj := fun x ↦ ellipsoidQuadObj A Q x.ofLp
        eqCon := fun _ x ↦ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) - 1
        ineqCon := Fin.elim0 } := rfl

@[simp, grind =] theorem ellipsoidQuadNLP_obj {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ellipsoidQuadNLP A Q).obj x = ellipsoidQuadObj A Q x.ofLp := rfl

@[simp, grind =] theorem ellipsoidQuadNLP_eqCon {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin 1) (x : EuclideanSpace ℝ (Fin n)) :
    (ellipsoidQuadNLP A Q).eqCon i x = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) - 1 := rfl

private lemma euclidean_inner_toLp_left {n : ℕ} (v : Fin n → ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 v, h⟫_ℝ = h.ofLp ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]

private lemma hasGradientAt_quadForm_euclidean {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp))
      (WithLp.toLp 2 ((2 : ℝ) • (M *ᵥ x.ofLp))) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  let op : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    M.toEuclideanLin.toContinuousLinearMap
  intro c hc
  filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
    (div_pos hc (by positivity : (0 : ℝ) < ‖op‖ + 1))] with h hh
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  have hrem_eq : (x + h).ofLp ⬝ᵥ (M *ᵥ (x + h).ofLp) - x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 ((2 : ℝ) • (M *ᵥ x.ofLp)))) h = ⟪h, op h⟫_ℝ := by
    simp only [InnerProductSpace.toDual_apply_apply, euclidean_inner_toLp_left,
      dotProduct_smul, smul_eq_mul]
    change _ = ⟪h, M.toEuclideanLin h⟫_ℝ
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct, WithLp.ofLp_add, Matrix.mulVec_add,
      add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_mulVec_comm_of_isSymm hM x.ofLp h.ofLp]; ring
  rw [hrem_eq, Real.norm_eq_abs]
  have h1 : |⟪h, op h⟫_ℝ| ≤ (‖op‖ * ‖h‖) * ‖h‖ :=
    (abs_real_inner_le_norm h (op h)).trans ((mul_le_mul_of_nonneg_left (op.le_opNorm h)
      (norm_nonneg h)).trans_eq (by ring))
  have h2 : ‖op‖ * ‖h‖ ≤ c := by
    have hmul : (‖op‖ + 1) * ‖h‖ ≤ c := (le_div_iff₀' (by positivity)).mp hh
    nlinarith [norm_nonneg h]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))

private lemma hasGradientAt_quadForm_const_mul_add {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (c d : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c * (y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) + d)
      (WithLp.toLp 2 ((2 * c) • (M *ᵥ x.ofLp))) x := by
  have h1 := ((hasGradientAt_quadForm_euclidean hM x).hasFDerivAt.const_mul c).add_const d
  rw [hasGradientAt_iff_hasFDerivAt]; convert h1 using 1; ext h
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, euclidean_inner_toLp_left,
    dotProduct_smul, smul_eq_mul]; ring

private lemma hasGradientAt_linearDot_add_const {n : ℕ} (v : Fin n → ℝ) (d : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ v + d)
      (WithLp.toLp 2 v) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ v + d) =
      fun y ↦ ⟪WithLp.toLp 2 v, y⟫_ℝ + d from funext fun y ↦ by rw [euclidean_inner_toLp_left],
    hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
    (WithLp.toLp 2 v)).hasFDerivAt.add_const d

private lemma contDiffAt_quadForm_euclidean {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) =
      fun y ↦ ⟪y, M.toEuclideanLin.toContinuousLinearMap y⟫_ℝ from
    funext fun y ↦ (Matrix.inner_toEuclideanLin_eq_dotProduct M y y).symm]
  exact contDiff_id.contDiffAt.inner ℝ M.toEuclideanLin.toContinuousLinearMap.contDiff.contDiffAt

private lemma gradient_ellipsoidQuadObj {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ellipsoidQuadObj A Q y.ofLp) x =
      WithLp.toLp 2 (-((Aᵀ * Q + Q * A) *ᵥ x.ofLp)) := by
  have hM : (Aᵀ * Q + Q * A).IsSymm := by
    simpa only [sub_zero, zero_smul] using isSymm_transpose_mul_add_mul_sub_smul A Q hQ 0
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ ellipsoidQuadObj A Q y.ofLp) =
      fun y ↦ (-(1 / 2 : ℝ)) * (y.ofLp ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ y.ofLp)) + 0 from
    funext fun y ↦ by simp [ellipsoidQuadObj_apply],
    (hasGradientAt_quadForm_const_mul_add hM (-(1 / 2 : ℝ)) 0 x).gradient]
  apply WithLp.ofLp_injective 2; ext i; simp

private lemma gradient_ellipsoidEqCon {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ ((ellipsoidQuadNLP A Q).eqCon 0) x = WithLp.toLp 2 ((2 : ℝ) • (Q *ᵥ x.ofLp)) := by
  rw [show (ellipsoidQuadNLP A Q).eqCon 0 =
      fun y : EuclideanSpace ℝ (Fin n) ↦ 1 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) + (-1) from
    funext fun y ↦ by simp [sub_eq_add_neg],
    (hasGradientAt_quadForm_const_mul_add hQ 1 (-1) x).gradient]; simp

/-- **LICQ on the ellipsoid boundary**: for `Q.PosDef` and any `x` on `{x | x^T Q x = 1}`,
`Q *ᵥ x ≠ 0` and `(ellipsoidQuadNLP A Q).HasLICQ x` holds. -/
theorem hasLICQ_ellipsoidQuadNLP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 1) :
    (ellipsoidQuadNLP A Q).HasLICQ x := by
  have hQs : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  rw [(ellipsoidQuadNLP A Q).hasLICQ_iff_gradient, Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_empty, add_zero] at hc
  change c (Sum.inl 0) • ∇ ((ellipsoidQuadNLP A Q).eqCon 0) x = 0 at hc
  rw [gradient_ellipsoidEqCon A hQs x] at hc
  have hdot := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⬝ᵥ x.ofLp) hc
  simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, WithLp.ofLp_zero,
    zero_dotProduct] at hdot
  rw [dotProduct_comm, hx] at hdot
  have hc0 : c (Sum.inl 0) = 0 := by linarith
  rintro (i | j)
  · fin_cases i; exact hc0
  · exact Fin.elim0 j.1

/-- Equivalence between `NonlinearProgram.IsKKTPoint` for `ellipsoidQuadNLP A Q` with multiplier
`-(η / 2)` and the paper's first-order KKT system `(31)`. -/
theorem isKKTPoint_ellipsoidQuadNLP_iff {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    (ellipsoidQuadNLP A Q).IsKKTPoint x (fun _ ↦ -(η / 2)) Fin.elim0 ↔
      (Aᵀ * Q + Q * A - η • Q) *ᵥ x.ofLp = 0 ∧ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 1 := by
  rw [(ellipsoidQuadNLP A Q).isKKTPoint_iff_gradient]
  simp only [NonlinearProgram.isFeasible_iff, ellipsoidQuadNLP_eqCon, sub_eq_zero,
    IsEmpty.forall_iff, and_true, true_and, Fin.sum_univ_one]
  change (∀ _ : Fin 1, x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 1) ∧
      ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ellipsoidQuadObj A Q y.ofLp) x -
        (-(η / 2)) • ∇ ((ellipsoidQuadNLP A Q).eqCon 0) x = 0 ↔ _
  rw [gradient_ellipsoidQuadObj hQ x, gradient_ellipsoidEqCon A hQ x]
  refine ⟨fun ⟨hx, hstat⟩ ↦ ⟨?_, hx 0⟩, fun ⟨hstat, hx⟩ ↦ ⟨fun _ ↦ hx, ?_⟩⟩
  · ext i; have hi := congrFun (congrArg WithLp.ofLp hstat) i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.sub_mulVec, Matrix.smul_mulVec, WithLp.ofLp_zero, Pi.zero_apply] at hi ⊢
    change -(((Aᵀ * Q + Q * A) *ᵥ x.ofLp) i) - -(η / 2) * (2 * (Q *ᵥ x.ofLp) i) = 0 at hi
    rw [show -(η / 2) * (2 * (Q *ᵥ x.ofLp) i) = -(η * (Q *ᵥ x.ofLp) i) by ring] at hi; linarith
  · apply WithLp.ofLp_injective 2; ext i; have hi := congrFun hstat i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_zero] at hi ⊢
    change -(((Aᵀ * Q + Q * A) *ᵥ x.ofLp) i) - -(η / 2) * (2 * (Q *ᵥ x.ofLp) i) = 0
    rw [show -(η / 2) * (2 * (Q *ᵥ x.ofLp) i) = -(η * (Q *ᵥ x.ofLp) i) by ring]; linarith

/-- **First-order KKT consequences `(31)`**: at any solution `(x, η)` of
`(A^T Q + Q A - η Q) x = 0` and `x^T Q x = 1`, we have `x ≠ 0`,
`A^T Q + Q A - η Q` is singular, `ellipsoidQuadObj A Q x = -(1 / 2) * η`, and
`0 ≤ ellipsoidQuadObj A Q x ↔ η ≤ 0`. -/
theorem ellipsoid_kkt_firstOrder_props {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} {η : ℝ}
    (hstat : (Aᵀ * Q + Q * A - η • Q) *ᵥ x = 0)
    (hx : x ⬝ᵥ (Q *ᵥ x) = 1) :
    x ≠ 0 ∧
      ¬ IsUnit (Aᵀ * Q + Q * A - η • Q).det ∧
      ellipsoidQuadObj A Q x = -(1 / 2 : ℝ) * η ∧
      (0 ≤ ellipsoidQuadObj A Q x ↔ η ≤ 0) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hmul : (Aᵀ * Q + Q * A) *ᵥ x = η • (Q *ᵥ x) := by
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hstat
  have hobj : ellipsoidQuadObj A Q x = -(1 / 2 : ℝ) * η := by
    rw [ellipsoidQuadObj_apply, hmul, dotProduct_smul, hx, smul_eq_mul, mul_one]
  refine ⟨hx0, ?_, hobj, by rw [hobj]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  rw [isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨x, hx0, hstat⟩

/-- Orthogonal eigenvector splitting identity `(36)` from lines 760–770: if `M` is symmetric,
`M *ᵥ xTil = lam • xTil`, and `xTil = dTil + Qx`, then
`dTil ⬝ᵥ (M *ᵥ dTil) = lam * (xTil ⬝ᵥ xTil) - 2 * lam * (Qx ⬝ᵥ xTil) + Qx ⬝ᵥ (M *ᵥ Qx)`. -/
theorem ellipsoid_orthogonal_split_eigenvector_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {xTil dTil Qx : Fin n → ℝ} {lam : ℝ}
    (heig : M *ᵥ xTil = lam • xTil) (hsplit : xTil = dTil + Qx) :
    dTil ⬝ᵥ (M *ᵥ dTil) =
      lam * (xTil ⬝ᵥ xTil) - 2 * lam * (Qx ⬝ᵥ xTil) + Qx ⬝ᵥ (M *ᵥ Qx) := by
  rw [eq_sub_of_add_eq hsplit.symm, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, heig, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_comm_of_isSymm hM xTil Qx, heig, dotProduct_smul, smul_eq_mul]
  ring

private lemma secondOrderKKT_le_zero_of_isSymm {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hQs : Q.IsSymm) {x : Fin n → ℝ} {η : ℝ}
    (hsec : ∀ d : Fin n → ℝ, d ⬝ᵥ (Q *ᵥ x) = 0 →
      d ⬝ᵥ ((Aᵀ * Q + Q * A - η • Q) *ᵥ d) ≤ 0)
    (hstat : (Aᵀ * Q + Q * A - η • Q) *ᵥ x = 0)
    (hx : x ⬝ᵥ (Q *ᵥ x) = 1) :
    Aᵀ * Q + Q * A - η • Q ≤ 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Aᵀ * Q + Q * A - η • Q
  have hMs : M.IsSymm := isSymm_transpose_mul_add_mul_sub_smul A Q hQs η
  rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨hMs, fun v ↦ ?_⟩
  let α : ℝ := v ⬝ᵥ (Q *ᵥ x)
  let d : Fin n → ℝ := v - α • x
  have hd_orth : d ⬝ᵥ (Q *ᵥ x) = 0 := by
    dsimp only [d, α]; rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hx, mul_one, sub_self]
  have hMv : M *ᵥ v = M *ᵥ d := by
    rw [show v = d + α • x by simp [d], Matrix.mulVec_add, Matrix.mulVec_smul,
      hstat, smul_zero, add_zero]
  have hcross : x ⬝ᵥ (M *ᵥ d) = 0 := by
    rw [dotProduct_mulVec_comm_of_isSymm hMs x d, hstat, dotProduct_zero]
  calc v ⬝ᵥ (M *ᵥ v) = (d + α • x) ⬝ᵥ (M *ᵥ d) := by rw [hMv, show v = d + α • x by simp [d]]
    _ = d ⬝ᵥ (M *ᵥ d) + α * (x ⬝ᵥ (M *ᵥ d)) := by rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    _ = d ⬝ᵥ (M *ᵥ d) := by rw [hcross, mul_zero, add_zero]
    _ ≤ 0 := hsec d hd_orth

/-- **Second-order KKT sufficiency `(32)`–`(35)` (`\label{iceq451}`–`\label{iceq454}`)**:
for `Q.PosDef`, if `(A^T Q + Q A - η Q) x = 0`, `x^T Q x = 1`, and
`d^T (A^T Q + Q A - η Q) d ≤ 0` for all `d` with `d^T Q x = 0`, then
`A^T Q + Q A - η Q ≤ 0` in the Loewner order. -/
theorem ellipsoid_secondOrderKKT_le_zero {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {x : Fin n → ℝ} {η : ℝ}
    (hsec : ∀ d : Fin n → ℝ, d ⬝ᵥ (Q *ᵥ x) = 0 →
      d ⬝ᵥ ((Aᵀ * Q + Q * A - η • Q) *ᵥ d) ≤ 0)
    (hstat : (Aᵀ * Q + Q * A - η • Q) *ᵥ x = 0)
    (hx : x ⬝ᵥ (Q *ᵥ x) = 1) :
    Aᵀ * Q + Q * A - η • Q ≤ 0 :=
  secondOrderKKT_le_zero_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hQ.1) hsec hstat hx

/-- **Equivalence with homogeneous system `(38)` (`\label{iceq46}`, lines 784–790)**: for
`Q.PosDef`, existence of `(x, η)` satisfying `(32)`–`(35)` is equivalent to existence of `(x, η)`
with `x ≠ 0` satisfying `∀ d, d^T M d ≤ 0 ∧ x^T M d = 0 ∧ M x = 0` (`M = A^T Q + Q A - η Q`). -/
theorem ellipsoid_secondOrderKKT_iff_system38 {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (η : ℝ) :
    (∃ x : Fin n → ℝ,
      (∀ d : Fin n → ℝ, d ⬝ᵥ (Q *ᵥ x) = 0 → d ⬝ᵥ ((Aᵀ * Q + Q * A - η • Q) *ᵥ d) ≤ 0) ∧
      (Aᵀ * Q + Q * A - η • Q) *ᵥ x = 0 ∧
      x ⬝ᵥ (Q *ᵥ x) = 1) ↔
    (∃ x : Fin n → ℝ, x ≠ 0 ∧
      ∀ d : Fin n → ℝ,
        d ⬝ᵥ ((Aᵀ * Q + Q * A - η • Q) *ᵥ d) ≤ 0 ∧
        x ⬝ᵥ ((Aᵀ * Q + Q * A - η • Q) *ᵥ d) = 0 ∧
        (Aᵀ * Q + Q * A - η • Q) *ᵥ x = 0) := by
  have hQs : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  let M : Matrix (Fin n) (Fin n) ℝ := Aᵀ * Q + Q * A - η • Q
  have hMs : M.IsSymm := isSymm_transpose_mul_add_mul_sub_smul A Q hQs η
  constructor
  · rintro ⟨x, hsec, hstat, hx⟩
    have hM_le : M ≤ 0 := ellipsoid_secondOrderKKT_le_zero hQ hsec hstat hx
    refine ⟨x, (ellipsoid_kkt_firstOrder_props hstat hx).1, fun d ↦
      ⟨Matrix.dotProduct_mulVec_nonpos_of_le_zero hM_le d, ?_, hstat⟩⟩
    rw [dotProduct_mulVec_comm_of_isSymm hMs x d, hstat, dotProduct_zero]
  · rintro ⟨x, hx0, hsys⟩
    have hq_pos : 0 < x ⬝ᵥ (Q *ᵥ x) := by simpa using hQ.dotProduct_mulVec_pos hx0
    let s : ℝ := (Real.sqrt (x ⬝ᵥ (Q *ᵥ x)))⁻¹
    refine ⟨s • x, fun d _ ↦ (hsys d).1, by rw [Matrix.mulVec_smul, (hsys 0).2.2, smul_zero], ?_⟩
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show s * (s * (x ⬝ᵥ (Q *ᵥ x))) = ((Real.sqrt (x ⬝ᵥ (Q *ᵥ x))) ^ 2)⁻¹ * (x ⬝ᵥ (Q *ᵥ x)) by
        dsimp [s]; ring,
      Real.sq_sqrt hq_pos.le, inv_mul_cancel₀ hq_pos.ne']

/-- **Ellipsoid positive invariance and Lyapunov LMI**: in positive dimension (`[NeZero n]`),
for `Q.PosDef` and any matrix `A`, the following four conditions are equivalent:
1. `Convex.ellipsoidSet Q` is positively invariant for `x'(t) = A x(t)`;
2. the second-order KKT system `(32)`–`(35)` holds with `η ≤ 0`;
3. there exists `η ≤ 0` such that `A^T Q + Q A - η Q ≤ 0`;
4. the Lyapunov matrix inequality `A^T Q + Q A ≤ 0` holds. -/
theorem ellipsoid_linear_isPositivelyInvariantIVP_iff_lmi {n : ℕ} [NeZero n]
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ODE.IsPositivelyInvariantIVP (fun _ ↦ A.toEuclideanLin) (Convex.ellipsoidSet Q) ↔
      (∃ (x : Fin n → ℝ) (η : ℝ), η ≤ 0 ∧
        (∀ d : Fin n → ℝ, d ⬝ᵥ (Q *ᵥ x) = 0 →
          d ⬝ᵥ ((Aᵀ * Q + Q * A - η • Q) *ᵥ d) ≤ 0) ∧
        (Aᵀ * Q + Q * A - η • Q) *ᵥ x = 0 ∧
        x ⬝ᵥ (Q *ᵥ x) = 1) ∧
      (∃ η : ℝ, η ≤ 0 ∧ Aᵀ * Q + Q * A - η • Q ≤ 0) ∧
      Aᵀ * Q + Q * A ≤ 0 := by
  have hQs : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have huniq : ODE.HasUniqueGlobalIVPOn (fun _ ↦ A.toEuclideanLin) (Convex.ellipsoidSet Q) :=
    ODE.hasUniqueGlobalIVPOn_matrix_toEuclideanLin A (Convex.ellipsoidSet Q)
  have h1_to_2 : ODE.IsPositivelyInvariantIVP (fun _ ↦ A.toEuclideanLin) (Convex.ellipsoidSet Q) →
      ∃ (x : Fin n → ℝ) (η : ℝ), η ≤ 0 ∧
        (∀ d : Fin n → ℝ, d ⬝ᵥ (Q *ᵥ x) = 0 →
          d ⬝ᵥ ((Aᵀ * Q + Q * A - η • Q) *ᵥ d) ≤ 0) ∧
        (Aᵀ * Q + Q * A - η • Q) *ᵥ x = 0 ∧
        x ⬝ᵥ (Q *ᵥ x) = 1 := by
    intro hinv
    obtain ⟨xMin, hxMin_front, hxMin_min⟩ :=
      ((Convex.isCompact_ellipsoidSet hQ).of_isClosed_subset isClosed_frontier
        (Convex.isClosed_ellipsoidSet Q).frontier_subset).exists_isMinOn
        (Convex.frontier_ellipsoidSet_nonempty hQ)
        (continuous_const.mul (continuous_quadForm_euclidean (Aᵀ * Q + Q * A))).continuousOn
    have hxMin_eq : xMin.ofLp ⬝ᵥ (Q *ᵥ xMin.ofLp) = 1 := by
      simpa [Convex.frontier_ellipsoidSet hQ] using hxMin_front
    have hfeas_eq : (ellipsoidQuadNLP A Q).feasibleSet = frontier (Convex.ellipsoidSet Q) := by
      ext y; simp only [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
        ellipsoidQuadNLP_eqCon, sub_eq_zero, IsEmpty.forall_iff, and_true,
        Convex.frontier_ellipsoidSet hQ, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
    have hobj_diff : DifferentiableAt ℝ (ellipsoidQuadNLP A Q).obj xMin := by
      have hM0 : (Aᵀ * Q + Q * A).IsSymm := by
        simpa only [sub_zero, zero_smul] using isSymm_transpose_mul_add_mul_sub_smul A Q hQs 0
      rw [show (ellipsoidQuadNLP A Q).obj = fun y : EuclideanSpace ℝ (Fin n) ↦
          (-(1 / 2 : ℝ)) * (y.ofLp ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ y.ofLp)) + 0 from
        funext fun y ↦ by simp [ellipsoidQuadObj_apply]]
      exact (hasGradientAt_quadForm_const_mul_add hM0 (-(1 / 2 : ℝ)) 0 xMin).differentiableAt
    obtain ⟨μ, lam, hkkt⟩ :=
      (ellipsoidQuadNLP A Q).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
        ((ellipsoidQuadNLP A Q).mem_feasibleSet_iff.mp (hfeas_eq.symm ▸ hxMin_front))
        (hfeas_eq.symm ▸ hxMin_min.isLocalMinOn) hobj_diff
        (fun _ ↦ (contDiffAt_quadForm_euclidean Q xMin).sub contDiffAt_const)
        (fun j ↦ Fin.elim0 j) (hasLICQ_ellipsoidQuadNLP A hQ hxMin_eq)
    rw [show lam = Fin.elim0 from funext fun j ↦ Fin.elim0 j,
      show μ = fun _ ↦ -((-(2 * μ 0)) / 2) from funext fun i ↦ by fin_cases i; dsimp; ring,
      isKKTPoint_ellipsoidQuadNLP_iff hQs] at hkkt
    let η : ℝ := -(2 * μ 0)
    have hbd := (ellipsoid_isPositivelyInvariantIVP_iff hQ
      (continuousOn_matrix_toEuclideanLin A) huniq).mp hinv 0 le_rfl xMin hxMin_front
    have hη_nonpos : η ≤ 0 := (ellipsoid_kkt_firstOrder_props hkkt.1 hxMin_eq).2.2.2.mp
      ((ellipsoidQuadObj_nonneg_iff hQs xMin.ofLp).mpr hbd)
    refine ⟨xMin.ofLp, η, hη_nonpos, fun d hd_orth ↦ ?_, hkkt.1, hxMin_eq⟩
    let M : Matrix (Fin n) (Fin n) ℝ := Aᵀ * Q + Q * A - η • Q
    let y : Fin n → ℝ := xMin.ofLp + d
    have hy_dot_x : y ⬝ᵥ (Q *ᵥ xMin.ofLp) = 1 := by
      dsimp only [y]; rw [add_dotProduct, hxMin_eq, hd_orth, add_zero]
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_dot_x
    have hy_q_pos : 0 < y ⬝ᵥ (Q *ᵥ y) := by simpa using hQ.dotProduct_mulVec_pos hy_ne
    let s : ℝ := (Real.sqrt (y ⬝ᵥ (Q *ᵥ y)))⁻¹
    have hs_inv_sq : s * s = (y ⬝ᵥ (Q *ᵥ y))⁻¹ := by
      dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt hy_q_pos.le]
    have hle_z := hxMin_min (by
      rw [Convex.frontier_ellipsoidSet hQ, Set.mem_ofPred_eq]
      change (s • y) ⬝ᵥ (Q *ᵥ (s • y)) = 1
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hs_inv_sq, inv_mul_cancel₀ hy_q_pos.ne'])
    change ellipsoidQuadObj A Q xMin.ofLp ≤ ellipsoidQuadObj A Q (s • y) at hle_z
    rw [(ellipsoid_kkt_firstOrder_props hkkt.1 hxMin_eq).2.2.1, ellipsoidQuadObj_apply,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show s * (s * (y ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ y))) =
        (s * s) * (y ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ y)) by ring,
      hs_inv_sq, inv_mul_eq_div] at hle_z
    have hmul_le := (div_le_iff₀ hy_q_pos).mp (show (y ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ y)) /
      (y ⬝ᵥ (Q *ᵥ y)) ≤ η by linarith)
    have hy_M : y ⬝ᵥ (M *ᵥ y) ≤ 0 := by
      dsimp only [M]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith
    have hy_M_eq : y ⬝ᵥ (M *ᵥ y) = d ⬝ᵥ (M *ᵥ d) := by
      dsimp only [y]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hkkt.1,
        dotProduct_zero, zero_add, dotProduct_mulVec_comm_of_isSymm
          (isSymm_transpose_mul_add_mul_sub_smul A Q hQs η) xMin.ofLp d,
        hkkt.1, dotProduct_zero, zero_add, zero_add]
    rwa [hy_M_eq] at hy_M
  refine ⟨fun h1 ↦ ?_, fun ⟨_, _, h4⟩ ↦ ?_⟩
  · obtain ⟨x, η, hη, hsec, hstat, hx⟩ := h1_to_2 h1
    have hLMI : Aᵀ * Q + Q * A - η • Q ≤ 0 := ellipsoid_secondOrderKKT_le_zero hQ hsec hstat hx
    have hηQ : η • Q ≤ 0 := by
      rw [Matrix.le_iff, zero_sub, ← neg_smul]; exact hQ.posSemidef.smul (neg_nonneg.mpr hη)
    exact ⟨⟨x, η, hη, hsec, hstat, hx⟩, ⟨η, hη, hLMI⟩,
      by simpa only [sub_add_cancel, add_zero] using add_le_add hLMI hηQ⟩
  · rw [ellipsoid_isPositivelyInvariantIVP_iff hQ (continuousOn_matrix_toEuclideanLin A) huniq]
    intro _ _ x _
    have hnonpos := Matrix.dotProduct_mulVec_nonpos_of_le_zero h4 x.ofLp
    rw [quadForm_transpose_mul_add_mul_eq A Q hQs x.ofLp] at hnonpos
    change x.ofLp ⬝ᵥ (Q *ᵥ (A *ᵥ x.ofLp)) ≤ 0; linarith

end EllipsoidOptimization

/-! ### Section 3: Lorentz-Cone KKT Models `(39)`–`(43)` and Discrepancy Witnesses -/

section LorentzKKTAndCounterexamples

/-- **Strict interior-axis case of `(43)` (`\label{iceq55555}`, lines 842–843)**: when
`x^T Q u < 0` in `(43)`, complementary slackness `α * (x^T Q u) = 0` forces `α = 0`, reducing
`(43)` to the ellipsoid second-order system and implying `A^T Q + Q A - η Q ≤ 0`. -/
theorem lorentz_secondOrderKKT_strict_le_zero {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {u x : Fin n → ℝ} {η α : ℝ}
    (hsec : ∀ d : Fin n → ℝ, d ⬝ᵥ (Q *ᵥ x) = 0 →
      d ⬝ᵥ ((Aᵀ * Q + Q * A - η • Q) *ᵥ d) ≤ 0)
    (hstat : (Aᵀ * Q + Q * A - η • Q) *ᵥ x - α • (Q *ᵥ u) = 0)
    (hx : x ⬝ᵥ (Q *ᵥ x) = 1)
    (hstrict : x ⬝ᵥ (Q *ᵥ u) < 0)
    (hcompl : α * (x ⬝ᵥ (Q *ᵥ u)) = 0) :
    α = 0 ∧ (Aᵀ * Q + Q * A - η • Q) *ᵥ x = 0 ∧ Aᵀ * Q + Q * A - η • Q ≤ 0 := by
  have hα0 : α = 0 := (mul_eq_zero.mp hcompl).resolve_right hstrict.ne
  have hstat0 : (Aᵀ * Q + Q * A - η • Q) *ᵥ x = 0 := by simpa [hα0] using hstat
  exact ⟨hα0, hstat0, secondOrderKKT_le_zero_of_isSymm hQ hsec hstat0 hx⟩

/-- **Disproof of constraint `(39)`/`(40)` (`\label{iceq51}`–`\label{iceq52}`, lines 798–809)**:
on `EuclideanSpace ℝ (Fin 2)` with `Q = Matrix.lorentzSignDiag 2`, `u = e₁`, and `A = 1`,
`Convex.lorentzConeSet Q u` is positively invariant for `x'(t) = A x(t)`, yet the hyperboloid
point `x = e₀` outside `Convex.lorentzConeSet Q u` satisfies `x^T Q x = 1` and `x^T Q u ≤ 0` while
`x^T Q (A x) = 1 > 0`. -/
theorem lorentz_eq39_hyperboloid_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.lorentzSignDiag 2
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    Convex.IsLorentzMatrix Q u ∧
      ODE.IsPositivelyInvariantIVP (fun _ ↦ A.toEuclideanLin) (Convex.lorentzConeSet Q u) ∧
      (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 1 ∧ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) ≤ 0) ∧
      (x ∉ Convex.lorentzConeSet Q u ∧ x ∉ frontier (Convex.lorentzConeSet Q u)) ∧
      0 < x.ofLp ⬝ᵥ (Q *ᵥ (A *ᵥ x.ofLp)) := by
  intro Q u A x
  have hQ : Convex.IsLorentzMatrix Q u := Convex.isLorentzMatrix_lorentzSignDiag 2
  have hx_quad : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 1 := by
    simp [Q, x, Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hx_not_cone : x ∉ Convex.lorentzConeSet Q u := by
    rw [Convex.mem_lorentzConeSet_iff]; rintro ⟨h1, _⟩; linarith
  refine ⟨hQ, ?_, ⟨hx_quad, ?_⟩, ⟨hx_not_cone, fun hf ↦
    hx_not_cone ((Convex.isClosed_lorentzConeSet Q u).frontier_subset hf)⟩, ?_⟩
  · rw [lorentzCone_isPositivelyInvariantIVP_iff hQ le_rfl (continuousOn_matrix_toEuclideanLin A)
      (ODE.hasUniqueGlobalIVPOn_matrix_toEuclideanLin A (Convex.lorentzConeSet Q u))]
    intro _ _ z hz; rw [hQ.frontier_lorentzConeSet, Set.mem_ofPred_eq] at hz
    change z.ofLp ⬝ᵥ (Q *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z.ofLp)) ≤ 0
    rw [Matrix.one_mulVec, hz.1]
  · simp [Q, x, u, Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  · change 0 < x.ofLp ⬝ᵥ (Q *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp))
    rw [Matrix.one_mulVec, hx_quad]; norm_num

/-- **Disproof of boundary-active claim in `(43)` (`\label{iceq55555}`, line 844)**: on
`EuclideanSpace ℝ (Fin 2)` with `Q = Matrix.lorentzSignDiag 2`, `u = e₁`,
`A = !![0, -1; 1, 0]`, `x = e₀`, `η = 0`, and `α = 2`, every condition of `(43)` holds with
`x^T Q u = 0` and `α > 0`, yet `A^T Q + Q A - η Q = !![0, -2; -2, 0]` is indefinite (taking value
`+4 > 0` at `(1, -1)`). -/
theorem lorentz_eq43_boundary_alpha_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.lorentzSignDiag 2
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let η : ℝ := 0
    let α : ℝ := 2
    Convex.IsLorentzMatrix Q u ∧
      (∀ d : Fin 2 → ℝ, d ⬝ᵥ (Q *ᵥ x.ofLp) = 0 →
        d ⬝ᵥ ((Aᵀ * Q + Q * A - η • Q) *ᵥ d) ≤ 0) ∧
      (Aᵀ * Q + Q * A - η • Q) *ᵥ x.ofLp - α • (Q *ᵥ u.ofLp) = 0 ∧
      x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 1 ∧
      x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) ≤ 0 ∧
      0 ≤ α ∧
      α * (x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) = 0 ∧
      ¬ (Aᵀ * Q + Q * A - η • Q ≤ 0) := by
  intro Q u A x η α
  have hx_axis : x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) = 0 := by
    simp [Q, x, u, Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  refine ⟨Convex.isLorentzMatrix_lorentzSignDiag 2, fun d hd ↦ ?_, ?_, ?_,
    hx_axis.le, by norm_num, by rw [hx_axis, mul_zero], fun hle ↦ ?_⟩
  · have hd0 : d 0 = 0 := by
      simpa [Q, x, Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal,
        Fin.sum_univ_two] using hd
    simp [Q, A, η, hd0, Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Fin.sum_univ_two]
  · ext i; fin_cases i <;>
      simp [Q, A, x, u, η, α, Matrix.lorentzSignDiag_def, Matrix.mul_apply,
        Fin.sum_univ_two]; norm_num
  · simp [Q, x, Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  · have hpos := Matrix.dotProduct_mulVec_nonpos_of_le_zero hle ![1, -1]
    simp [Q, A, Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_two] at hpos; linarith

end LorentzKKTAndCounterexamples

/-! ### Section 4: Compact Mantle Cross-Section, Stern–Wolkowicz $\mathcal{S}$-Lemma & Witnesses -/

section LorentzCrossSectionAndSLemma

/-- Compact affine cross-section `{x | x^T Q x = 0 ∧ x^T Q u = -1}` meeting every nonzero
mantle ray of `Convex.lorentzConeSet Q u`. -/
@[expose] def lorentzCrossSection {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 0 ∧ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) = -1}

/-- Definitional unfolding of `lorentzCrossSection`. -/
theorem lorentzCrossSection_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    lorentzCrossSection Q u =
      {x | x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 0 ∧ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) = -1} := rfl

@[simp, grind =] theorem mem_lorentzCrossSection_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {u x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lorentzCrossSection Q u ↔
      x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 0 ∧ x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) = -1 := Iff.rfl

/-- Every point of `lorentzCrossSection Q u` lies on `frontier (Convex.lorentzConeSet Q u)`. -/
theorem lorentzCrossSection_subset_frontier {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hQ : Convex.IsLorentzMatrix Q u) :
    lorentzCrossSection Q u ⊆ frontier (Convex.lorentzConeSet Q u) := by
  intro x hx; rw [hQ.frontier_lorentzConeSet, Set.mem_ofPred_eq]; exact ⟨hx.1, by linarith [hx.2]⟩

/-- Every point of `lorentzCrossSection Q u` is nonzero. -/
theorem ne_zero_of_mem_lorentzCrossSection {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {u x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lorentzCrossSection Q u) : x ≠ 0 := by
  intro h0; have h2 := hx.2; simp [h0] at h2

/-- `lorentzCrossSection Q u` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_lorentzCrossSection {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : IsClosed (lorentzCrossSection Q u) :=
  (isClosed_eq (continuous_quadForm_euclidean Q) continuous_const).inter
    (isClosed_eq (continuous_linearDot_euclidean (Q *ᵥ u.ofLp)) continuous_const)

/-- `lorentzCrossSection Q u` is compact whenever `Convex.IsLorentzMatrix Q u`. -/
theorem isCompact_lorentzCrossSection {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hQ : Convex.IsLorentzMatrix Q u) :
    IsCompact (lorentzCrossSection Q u) := by
  let _ : NeZero n := hQ.neZero
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  let dLast : ℝ := hQ.scaleVec lastIdx
  have hdLast_pos : 0 < dLast := hQ.scaleVec_pos lastIdx
  let R : ℝ := Real.sqrt 2 * dLast⁻¹
  let eInv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    hQ.toStandardLorentzEquiv.symm
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_lorentzCrossSection Q u)
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨‖eInv‖ * R, fun x hx ↦ ?_⟩)
  rw [mem_lorentzCrossSection_iff] at hx
  let w : EuclideanSpace ℝ (Fin n) := hQ.toStandardLorentzEquiv x
  have hw_quad : w.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ w.ofLp) = 0 :=
    (hQ.toStandardLorentzEquiv_dotProduct x x).trans hx.1
  have hw_axis : w.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ
      (dLast • EuclideanSpace.single lastIdx (1 : ℝ)).ofLp) = -1 := by
    have hdot := hQ.toStandardLorentzEquiv_dotProduct x u
    rw [hQ.toStandardLorentzEquiv_self] at hdot; exact hdot.trans hx.2
  have hl : lastIdx.val + 1 = n := Nat.sub_add_cancel hQ.pos_dim
  have hw_last : w lastIdx = dLast⁻¹ := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hw_axis
    have hsum : w.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ
        (EuclideanSpace.single lastIdx (1 : ℝ)).ofLp) = -w lastIdx := by
      simp only [Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal]
      rw [Finset.sum_eq_single lastIdx]
      · simp [hl]
      · intro i _ hi; simp [hi]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum] at hw_axis; exact eq_inv_of_mul_eq_one_right (by linarith)
  have hw_norm_sq : ‖w‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hq : ∑ i : Fin n, (if i.val + 1 = n then (-1 : ℝ) else 1) * (w i) ^ 2 = 0 := by
      simp only [Matrix.lorentzSignDiag_def, dotProduct, Matrix.mulVec_diagonal] at hw_quad
      convert hw_quad using 2 with i; ring
    have hdiff : ∑ i : Fin n,
        (‖w i‖ ^ 2 - (if i.val + 1 = n then (-1 : ℝ) else 1) * (w i) ^ 2) = 2 * dLast⁻¹ ^ 2 := by
      rw [Finset.sum_eq_single lastIdx]
      · simp [hl, hw_last]; ring
      · intro i _ hi
        simp [show i.val + 1 ≠ n from fun h ↦ hi (Fin.ext (by dsimp [lastIdx]; omega)),
          Real.norm_eq_abs, sq_abs]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [Finset.sum_sub_distrib, hq, sub_zero] at hdiff
    dsimp only [R]; rw [hdiff, mul_pow, Real.sq_sqrt (by norm_num)]
  have hw_le : ‖w‖ ≤ R := by
    simpa only [abs_of_nonneg (norm_nonneg w), abs_of_nonneg (by dsimp [R]; positivity : 0 ≤ R)]
      using sq_le_sq.mp hw_norm_sq.le
  rw [Metric.mem_closedBall, dist_zero_right, ← hQ.toStandardLorentzEquiv.symm_apply_apply x]
  exact (eInv.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg eInv))

/-- Every nonzero mantle point `x ∈ frontier (Convex.lorentzConeSet Q u)` rescales into
`lorentzCrossSection Q u`. -/
theorem exists_smul_mem_lorentzCrossSection_of_mem_frontier_ne_zero {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {u x : EuclideanSpace ℝ (Fin n)}
    (hQ : Convex.IsLorentzMatrix Q u) (hx : x ∈ frontier (Convex.lorentzConeSet Q u))
    (hx0 : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c • x ∈ lorentzCrossSection Q u := by
  rw [hQ.frontier_lorentzConeSet, Set.mem_ofPred_eq] at hx
  have ha : 0 < -(x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) := neg_pos.mpr (lt_of_le_of_ne hx.2 fun heq ↦
    hx0 (hQ.eq_zero_of_mem_of_neg_mem_lorentzConeSet
      (Convex.mem_lorentzConeSet_iff.mpr ⟨hx.1.le, hx.2⟩)
      (Convex.mem_lorentzConeSet_iff.mpr
        ⟨by simp [WithLp.ofLp_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, hx.1],
         by simp [heq]⟩)))
  let a : ℝ := -(x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp))
  refine ⟨a⁻¹, inv_pos.mpr ha,
    by simp [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hx.1], ?_⟩
  simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
  rw [show a⁻¹ * (x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) = -(a⁻¹ * a) by dsimp [a]; ring, inv_mul_cancel₀ ha.ne']

/-- In dimension `2 ≤ n`, `lorentzCrossSection Q u` is nonempty whenever
`Convex.IsLorentzMatrix Q u`. -/
theorem nonempty_lorentzCrossSection {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hQ : Convex.IsLorentzMatrix Q u) (hn : 2 ≤ n) :
    (lorentzCrossSection Q u).Nonempty := by
  obtain ⟨x, hx, hx0⟩ := hQ.exists_ne_zero_mem_frontier_lorentzConeSet hn
  obtain ⟨c, _, hcx⟩ := exists_smul_mem_lorentzCrossSection_of_mem_frontier_ne_zero hQ hx hx0
  exact ⟨c • x, hcx⟩

/-- Reduction of linear Lorentz-cone positive invariance (`2 ≤ n`) to the compact mantle
cross-section `lorentzCrossSection Q u`. -/
theorem lorentzCone_isPositivelyInvariantIVP_iff_crossSection {n : ℕ}
    {A Q : Matrix (Fin n) (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hQ : Convex.IsLorentzMatrix Q u) (hn : 2 ≤ n) :
    ODE.IsPositivelyInvariantIVP (fun _ ↦ A.toEuclideanLin) (Convex.lorentzConeSet Q u) ↔
      ∀ x ∈ lorentzCrossSection Q u, x.ofLp ⬝ᵥ (Q *ᵥ (A *ᵥ x.ofLp)) ≤ 0 := by
  rw [lorentzCone_isPositivelyInvariantIVP_iff hQ hn (continuousOn_matrix_toEuclideanLin A)
    (ODE.hasUniqueGlobalIVPOn_matrix_toEuclideanLin A (Convex.lorentzConeSet Q u))]
  refine ⟨fun h x hx ↦ h 0 le_rfl x (lorentzCrossSection_subset_frontier hQ hx),
    fun h _ _ x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp
  · obtain ⟨c, hc, hcx⟩ := exists_smul_mem_lorentzCrossSection_of_mem_frontier_ne_zero hQ hx hx0
    have hle := h (c • x) hcx
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, ← mul_assoc] at hle
    exact nonpos_of_mul_nonpos_right hle (mul_pos hc hc)

/-- Repaired nonlinear programming model on the compact mantle cross-section
`lorentzCrossSection Q u = {x | x^T Q x = 0 ∧ x^T Q u = -1}`. -/
@[expose] def lorentzCrossSectionNLP {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin 2) (Fin 0) where
  obj x := ellipsoidQuadObj A Q x.ofLp
  eqCon i x := if i = 0 then x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) else x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) + 1
  ineqCon := Fin.elim0

/-- Definitional unfolding of `lorentzCrossSectionNLP`. -/
theorem lorentzCrossSectionNLP_def {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    lorentzCrossSectionNLP A Q u =
      { obj := fun x ↦ ellipsoidQuadObj A Q x.ofLp
        eqCon := fun i x ↦ if i = 0 then x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) else x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) + 1
        ineqCon := Fin.elim0 } := rfl

@[simp, grind =] theorem lorentzCrossSectionNLP_obj {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (u x : EuclideanSpace ℝ (Fin n)) :
    (lorentzCrossSectionNLP A Q u).obj x = ellipsoidQuadObj A Q x.ofLp := rfl

@[simp, grind =] theorem lorentzCrossSectionNLP_eqCon_zero {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (u x : EuclideanSpace ℝ (Fin n)) :
    (lorentzCrossSectionNLP A Q u).eqCon 0 x = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := rfl

@[simp, grind =] theorem lorentzCrossSectionNLP_eqCon_one {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (u x : EuclideanSpace ℝ (Fin n)) :
    (lorentzCrossSectionNLP A Q u).eqCon 1 x = x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) + 1 := rfl

/-- **LICQ on the compact Lorentz cross-section**: for symmetric `Q` and every
`x ∈ lorentzCrossSection Q u`, `(lorentzCrossSectionNLP A Q u).HasLICQ x` holds. -/
theorem hasLICQ_lorentzCrossSectionNLP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {u x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ lorentzCrossSection Q u) :
    (lorentzCrossSectionNLP A Q u).HasLICQ x := by
  rw [(lorentzCrossSectionNLP A Q u).hasLICQ_iff_gradient, Fintype.linearIndependent_iff]
  intro c hc
  have hg0 : ∇ ((lorentzCrossSectionNLP A Q u).eqCon 0) x =
      WithLp.toLp 2 ((2 : ℝ) • (Q *ᵥ x.ofLp)) :=
    (hasGradientAt_quadForm_euclidean hQ x).gradient
  have hg1 : ∇ ((lorentzCrossSectionNLP A Q u).eqCon 1) x =
      WithLp.toLp 2 (Q *ᵥ u.ofLp) :=
    (hasGradientAt_linearDot_add_const (Q *ᵥ u.ofLp) 1 x).gradient
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_empty, add_zero] at hc
  change c (Sum.inl 0) • ∇ ((lorentzCrossSectionNLP A Q u).eqCon 0) x +
    c (Sum.inl 1) • ∇ ((lorentzCrossSectionNLP A Q u).eqCon 1) x = 0 at hc
  rw [hg0, hg1] at hc
  have hdot_x := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⬝ᵥ x.ofLp) hc
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
    WithLp.ofLp_zero, zero_dotProduct] at hdot_x
  rw [dotProduct_comm (Q *ᵥ x.ofLp), hx.1, dotProduct_comm (Q *ᵥ u.ofLp), hx.2] at hdot_x
  have hc1 : c (Sum.inl 1) = 0 := by linarith
  rw [hc1, zero_smul, add_zero] at hc
  have hdot_u := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⬝ᵥ u.ofLp) hc
  simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, WithLp.ofLp_zero,
    zero_dotProduct] at hdot_u
  rw [dotProduct_comm (Q *ᵥ x.ofLp), dotProduct_mulVec_comm_of_isSymm hQ u.ofLp x.ofLp,
    hx.2] at hdot_u
  have hc0 : c (Sum.inl 0) = 0 := by linarith
  rintro (i | j)
  · fin_cases i <;> [exact hc0; exact hc1]
  · exact Fin.elim0 j.1

/-- **Repaired KKT necessity on the compact Lorentz cross-section**: in dimension `2 ≤ n`, if
`Convex.lorentzConeSet Q u` (`Convex.IsLorentzMatrix Q u`) is positively invariant for
`x'(t) = A x(t)`, then there exist `x ∈ lorentzCrossSection Q u` and multipliers `η, β : ℝ` with
`0 ≤ β` and `(A^T Q + Q A - η Q) x - β Q u = 0`. -/
theorem lorentzCrossSection_firstOrderKKT {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hQ : Convex.IsLorentzMatrix Q u) (hn : 2 ≤ n)
    (hinv : ODE.IsPositivelyInvariantIVP (fun _ ↦ A.toEuclideanLin) (Convex.lorentzConeSet Q u)) :
    ∃ (x : EuclideanSpace ℝ (Fin n)) (η β : ℝ),
      x ∈ lorentzCrossSection Q u ∧
      0 ≤ β ∧
      (Aᵀ * Q + Q * A - η • Q) *ᵥ x.ofLp - β • (Q *ᵥ u.ofLp) = 0 := by
  have hQs : Q.IsSymm := (Convex.isLorentzMatrix_iff.mp hQ).1
  obtain ⟨xMin, hxMin_cs, hxMin_min⟩ := (isCompact_lorentzCrossSection hQ).exists_isMinOn
    (nonempty_lorentzCrossSection hQ hn)
    (continuous_const.mul (continuous_quadForm_euclidean (Aᵀ * Q + Q * A))).continuousOn
  have hfeas_eq : (lorentzCrossSectionNLP A Q u).feasibleSet = lorentzCrossSection Q u := by
    ext y; simp only [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
      Fin.forall_fin_two, lorentzCrossSectionNLP_eqCon_zero, lorentzCrossSectionNLP_eqCon_one,
      add_eq_zero_iff_eq_neg, IsEmpty.forall_iff, and_true, mem_lorentzCrossSection_iff]
  have hobj_diff : DifferentiableAt ℝ (lorentzCrossSectionNLP A Q u).obj xMin := by
    have hM0 : (Aᵀ * Q + Q * A).IsSymm := by
      simpa only [sub_zero, zero_smul] using isSymm_transpose_mul_add_mul_sub_smul A Q hQs 0
    rw [show (lorentzCrossSectionNLP A Q u).obj = fun y : EuclideanSpace ℝ (Fin n) ↦
        (-(1 / 2 : ℝ)) * (y.ofLp ⬝ᵥ ((Aᵀ * Q + Q * A) *ᵥ y.ofLp)) + 0 from
      funext fun y ↦ by simp [ellipsoidQuadObj_apply]]
    exact (hasGradientAt_quadForm_const_mul_add hM0 (-(1 / 2 : ℝ)) 0 xMin).differentiableAt
  have heq_c1 : ∀ i : Fin 2, ContDiffAt ℝ 1 ((lorentzCrossSectionNLP A Q u).eqCon i) xMin := by
    intro i; fin_cases i
    · exact contDiffAt_quadForm_euclidean Q xMin
    · change ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) + 1) xMin
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) + 1) =
          fun y ↦ ⟪WithLp.toLp 2 (Q *ᵥ u.ofLp), y⟫_ℝ + 1 from
        funext fun y ↦ by simp [euclidean_inner_toLp_left]]
      exact (contDiff_const.inner ℝ contDiff_id).contDiffAt.add contDiffAt_const
  obtain ⟨μ, lam, hkkt⟩ :=
    (lorentzCrossSectionNLP A Q u).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      ((lorentzCrossSectionNLP A Q u).mem_feasibleSet_iff.mp (hfeas_eq.symm ▸ hxMin_cs))
      (hfeas_eq.symm ▸ hxMin_min.isLocalMinOn) hobj_diff heq_c1 (fun j ↦ Fin.elim0 j)
      (hasLICQ_lorentzCrossSectionNLP A hQs hxMin_cs)
  rw [(lorentzCrossSectionNLP A Q u).isKKTPoint_iff_gradient] at hkkt
  have hg0 : ∇ ((lorentzCrossSectionNLP A Q u).eqCon 0) xMin =
      WithLp.toLp 2 ((2 : ℝ) • (Q *ᵥ xMin.ofLp)) :=
    (hasGradientAt_quadForm_euclidean hQs xMin).gradient
  have hg1 : ∇ ((lorentzCrossSectionNLP A Q u).eqCon 1) xMin =
      WithLp.toLp 2 (Q *ᵥ u.ofLp) :=
    (hasGradientAt_linearDot_add_const (Q *ᵥ u.ofLp) 1 xMin).gradient
  have hstat0 : ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ellipsoidQuadObj A Q y.ofLp) xMin =
      μ 0 • ∇ ((lorentzCrossSectionNLP A Q u).eqCon 0) xMin +
        μ 1 • ∇ ((lorentzCrossSectionNLP A Q u).eqCon 1) xMin := by
    have h := hkkt.2.2.2
    simp only [Fin.sum_univ_two, Fintype.sum_empty, sub_zero] at h
    exact sub_eq_zero.mp h
  rw [gradient_ellipsoidQuadObj hQs xMin, hg0, hg1] at hstat0
  let η : ℝ := -(2 * μ 0)
  let β : ℝ := -μ 1
  have hstat_vec : (Aᵀ * Q + Q * A - η • Q) *ᵥ xMin.ofLp - β • (Q *ᵥ u.ofLp) = 0 := by
    ext i; have hi := congrFun (congrArg WithLp.ofLp hstat0) i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    change -(((Aᵀ * Q + Q * A) *ᵥ xMin.ofLp) i) =
      μ 0 * (2 * (Q *ᵥ xMin.ofLp) i) + μ 1 * (Q *ᵥ u.ofLp) i at hi
    rw [show μ 0 * (2 * (Q *ᵥ xMin.ofLp) i) = 2 * μ 0 * (Q *ᵥ xMin.ofLp) i by ring] at hi
    dsimp only [η, β]; linarith
  have hbd := (lorentzCone_isPositivelyInvariantIVP_iff_crossSection hQ hn).mp hinv xMin hxMin_cs
  have hdot_x := congrArg (fun v : Fin n → ℝ ↦ xMin.ofLp ⬝ᵥ v) hstat_vec
  rw [dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, hxMin_cs.1, mul_zero, sub_zero, hxMin_cs.2,
    dotProduct_zero, quadForm_transpose_mul_add_mul_eq A Q hQs xMin.ofLp] at hdot_x
  exact ⟨xMin, η, β, hxMin_cs, by linarith, hstat_vec⟩

private def finPredSumEquiv {n : ℕ} (hn : 2 ≤ n) : Fin (n - 1) ⊕ Unit ≃ Fin n where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr () => ⟨n - 1, by omega⟩
  invFun j := if h : j.val < n - 1 then Sum.inl ⟨j.val, h⟩ else Sum.inr ()
  left_inv
    | Sum.inl i => by simp
    | Sum.inr () => by simp
  right_inv j := by
    dsimp only; split_ifs with h
    · rfl
    · ext; dsimp only; omega

private lemma submatrix_equiv_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) (y : β → ℝ) :
    y ⬝ᵥ (M *ᵥ y) = (y ∘ e) ⬝ᵥ ((M.submatrix e e) *ᵥ (y ∘ e)) := by
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply]
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.submatrix_apply]

private lemma fromBlocks_sum_elim_quadForm {m : ℕ} (A0 : Matrix (Fin m) (Fin m) ℝ)
    (b0 : Matrix (Fin m) Unit ℝ) (c0 : ℝ) (z : Fin m → ℝ) (t : ℝ) :
    Sum.elim z (fun _ : Unit ↦ t) ⬝ᵥ
      (Matrix.fromBlocks A0 b0 b0ᵀ (fun _ _ : Unit ↦ c0) *ᵥ Sum.elim z (fun _ : Unit ↦ t)) =
      z ⬝ᵥ (A0 *ᵥ z) + 2 * t * (z ⬝ᵥ fun i ↦ b0 i ()) + c0 * t ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks, Matrix.of_apply, Matrix.transpose_apply, Fintype.sum_unique,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hcross : (∑ x : Fin m, z x * (b0 x () * t)) + ∑ x : Fin m, t * (b0 x () * z x) =
      ∑ x : Fin m, 2 * t * (z x * b0 x ()) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma fromBlocks_sub_smul_J {m : ℕ} (A0 : Matrix (Fin m) (Fin m) ℝ)
    (b0 : Matrix (Fin m) Unit ℝ) (c0 r : ℝ) :
    Matrix.fromBlocks A0 b0 b0ᵀ (fun _ _ : Unit ↦ c0) -
      r • Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (-1 : Matrix Unit Unit ℝ) =
      Matrix.fromBlocks (A0 - r • 1) b0 b0ᵀ (fun _ _ : Unit ↦ c0 + r) := by
  ext (i | i) (j | j) <;> simp [Matrix.sub_apply, Matrix.fromBlocks, Matrix.of_apply]

private lemma unitary_quadForm_diag {m : ℕ} {U D : Matrix (Fin m) (Fin m) ℝ}
    (hUUT : U * Uᵀ = 1) {d : Fin m → ℝ} (hdiag : Uᵀ * D * U = Matrix.diagonal d) (z : Fin m → ℝ) :
    z ⬝ᵥ (D *ᵥ z) = ∑ i : Fin m, d i * ((Uᵀ *ᵥ z) i) ^ 2 := by
  conv_lhs => rw [show z = U *ᵥ (Uᵀ *ᵥ z) by rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]]
  rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec U, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hdiag, dotProduct]
  simp only [Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma unitary_dotProduct_transpose {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hUUT : U * Uᵀ = 1) (z b : Fin m → ℝ) :
    z ⬝ᵥ b = ∑ i : Fin m, (Uᵀ *ᵥ b) i * (Uᵀ *ᵥ z) i := by
  conv_lhs => rw [show z = U *ᵥ (Uᵀ *ᵥ z) by rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]]
  rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec U, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma unitary_conj_sub_smul {m : ℕ} {U As : Matrix (Fin m) (Fin m) ℝ}
    (hUTU : Uᵀ * U = 1) {lam : Fin m → ℝ} (hdiag : Uᵀ * As * U = Matrix.diagonal lam) (r : ℝ) :
    Uᵀ * (As - r • 1) * U = Matrix.diagonal (fun i ↦ lam i - r) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUTU, hdiag]
  ext i j; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

private lemma sum_eig_quad_linear_identity {m : ℕ} (lam β w rem_term : Fin m → ℝ)
    (r c0 : ℝ) (hw_sum : ∑ i : Fin m, (w i) ^ 2 = 1)
    (hterm : ∀ i : Fin m, lam i * (w i) ^ 2 + 2 * (β i * w i) = r * (w i) ^ 2 + rem_term i) :
    (∑ i : Fin m, lam i * (w i) ^ 2) + 2 * (∑ i : Fin m, β i * w i) + c0 =
      c0 + r + ∑ i : Fin m, rem_term i := by
  calc (∑ i : Fin m, lam i * (w i) ^ 2) + 2 * (∑ i : Fin m, β i * w i) + c0
      = (∑ i : Fin m, (lam i * (w i) ^ 2 + 2 * (β i * w i))) + c0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = (∑ i : Fin m, (r * (w i) ^ 2 + rem_term i)) + c0 := by simp_rw [hterm]
    _ = r * (∑ i : Fin m, (w i) ^ 2) + (∑ i : Fin m, rem_term i) + c0 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = c0 + r + ∑ i : Fin m, rem_term i := by rw [hw_sum]; ring

private lemma quadForm_conj_eq_zero {n : ℕ} (P T J : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (hPT : P * T = 1) (hy : y ⬝ᵥ (J *ᵥ y) = 0) :
    (T *ᵥ y) ⬝ᵥ ((Pᵀ * J * P) *ᵥ (T *ᵥ y)) = 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← mulVec_dotProduct_eq_dotProduct_transpose_mulVec P, Matrix.mulVec_mulVec, hPT,
    Matrix.one_mulVec, hy]

private lemma transpose_mul_mul_dotProduct {n : ℕ} (T M0 : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    (T *ᵥ y) ⬝ᵥ (M0 *ᵥ (T *ᵥ y)) = y ⬝ᵥ ((Tᵀ * M0 * T) *ᵥ y) := by
  rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec T, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma conj_sub_smul_eq {n : ℕ} (M0 H P T J : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (hTP : T * P = 1) (hH : H = Tᵀ * M0 * T) :
    M0 - η • (Pᵀ * J * P) = Pᵀ * (H - η • J) * P := by
  calc M0 - η • (Pᵀ * J * P)
      = (T * P)ᵀ * M0 * (T * P) - η • (Pᵀ * J * P) := by
        rw [hTP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = Pᵀ * (H - η • J) * P := by
        rw [Matrix.transpose_mul, hH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul]; simp only [Matrix.mul_assoc]

private lemma standardLorentz_sLemma {n : ℕ} (hn : 2 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hHs : H.IsSymm)
    (hnull : ∀ y : Fin n → ℝ,
      y ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ y) = 0 → y ⬝ᵥ (H *ᵥ y) ≤ 0) :
    ∃ η : ℝ, H - η • Matrix.lorentzSignDiag n ≤ 0 := by
  let m : ℕ := n - 1
  have hm_pos : 1 ≤ m := by omega
  let _ : NeZero m := ⟨by omega⟩
  let e : Fin m ⊕ Unit ≃ Fin n := finPredSumEquiv hn
  have he_inl : ∀ i : Fin m, (e (Sum.inl i)).val = i.val := fun _ ↦ rfl
  have he_inr : (e (Sum.inr ())).val = n - 1 := rfl
  let Hb : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ := H.submatrix e e
  let As : Matrix (Fin m) (Fin m) ℝ := fun i j ↦ Hb (Sum.inl i) (Sum.inl j)
  let bs : Matrix (Fin m) Unit ℝ := fun i j ↦ Hb (Sum.inl i) (Sum.inr j)
  let c0 : ℝ := Hb (Sum.inr ()) (Sum.inr ())
  have hAs_symm : As.IsSymm := by
    ext i j; exact congrFun (congrFun hHs.eq (e (Sum.inl i))) (e (Sum.inl j))
  have hHb_block : Hb = Matrix.fromBlocks As bs bsᵀ (fun _ _ ↦ c0) := by
    ext (i | i) (j | j)
    all_goals first | (cases i; cases j; rfl) |
      exact congrFun (congrFun hHs.eq (e (Sum.inl j))) (e (Sum.inr i))
  have hJb : (Matrix.lorentzSignDiag n).submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (-1 : Matrix Unit Unit ℝ) := by
    ext (i | i) (j | j)
    · have hne_n : (e (Sum.inl i)).val + 1 ≠ n := by rw [he_inl]; omega
      simp only [Matrix.submatrix_apply, Matrix.lorentzSignDiag_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, hne_n, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, e.injective.ne (Sum.inl_injective.ne hij)]
    · have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun h ↦ by
        have hv := congrArg Fin.val h; cases j; rw [he_inl, he_inr] at hv; omega
      simp [Matrix.submatrix_apply, Matrix.lorentzSignDiag_apply, hne]
    · have hne : e (Sum.inr i) ≠ e (Sum.inl j) := fun h ↦ by
        have hv := congrArg Fin.val h; cases i; rw [he_inl, he_inr] at hv; omega
      simp [Matrix.submatrix_apply, Matrix.lorentzSignDiag_apply, hne]
    · cases i; cases j
      have heq_n : (e (Sum.inr ())).val + 1 = n := by rw [he_inr]; omega
      simp [Matrix.submatrix_apply, Matrix.lorentzSignDiag_apply, heq_n]
  let bvec : Fin m → ℝ := fun i ↦ bs i ()
  have hunit_bound : ∀ z : Fin m → ℝ, z ⬝ᵥ z = 1 →
      z ⬝ᵥ (As *ᵥ z) + 2 * (z ⬝ᵥ bvec) + c0 ≤ 0 := by
    intro z hz
    let yb : Fin m ⊕ Unit → ℝ := Sum.elim z (fun _ ↦ 1)
    let y : Fin n → ℝ := yb ∘ e.symm
    have hyb_eq : y ∘ e = yb := by ext a; simp [y]
    have hy_H := hnull y (by
      rw [submatrix_equiv_dotProduct e, hyb_eq, hJb,
        ← Matrix.transpose_zero (m := Fin m) (n := Unit),
        show (-1 : Matrix Unit Unit ℝ) = fun _ _ ↦ (-1 : ℝ) by ext ⟨⟩ ⟨⟩; simp,
        fromBlocks_sum_elim_quadForm 1 (0 : Matrix (Fin m) Unit ℝ) (-1) z 1]
      simp [hz])
    rw [submatrix_equiv_dotProduct e, hyb_eq] at hy_H
    change yb ⬝ᵥ (Hb *ᵥ yb) ≤ 0 at hy_H
    rw [hHb_block, fromBlocks_sum_elim_quadForm As bs c0 z 1] at hy_H
    dsimp only [bvec]; linarith
  have hH_s : As.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hAs_symm
  let U : Matrix (Fin m) (Fin m) ℝ :=
    (Matrix.IsHermitian.eigenvectorUnitary hH_s : Matrix (Fin m) (Fin m) ℝ)
  let lam : Fin m → ℝ := Matrix.IsHermitian.eigenvalues hH_s
  have hUTU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self (Matrix.IsHermitian.eigenvectorUnitary hH_s)
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  have hdiag : Uᵀ * As * U = Matrix.diagonal lam := by
    simpa only [U, lam, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary hH_s
  let β : Fin m → ℝ := Uᵀ *ᵥ bvec
  have hw_bound : ∀ w : Fin m → ℝ, w ⬝ᵥ w = 1 →
      (∑ i : Fin m, lam i * (w i) ^ 2) + 2 * (∑ i : Fin m, β i * w i) + c0 ≤ 0 := by
    intro w hw
    let z : Fin m → ℝ := U *ᵥ w
    have hw_z : Uᵀ *ᵥ z = w := by dsimp only [z]; rw [Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec]
    have hz_b := hunit_bound z (by
      dsimp only [z]; rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec U,
        Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec, hw])
    rwa [unitary_quadForm_diag hUUT hdiag z, unitary_dotProduct_transpose hUUT z bvec, hw_z] at hz_b
  let a0 : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
  obtain ⟨i0, -, hi0_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  have ha0_ge : ∀ i : Fin m, lam i ≤ a0 := fun i ↦ Finset.le_sup' lam (Finset.mem_univ i)
  have ha0_c0 : a0 + c0 ≤ 0 := by
    have hp := hw_bound (Pi.single i0 1) (by simp [dotProduct, Pi.single_apply])
    have hm := hw_bound (-Pi.single i0 1) (by simp [dotProduct, Pi.single_apply])
    simp only [Pi.single_apply, ite_pow, one_pow, zero_pow two_ne_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.neg_apply, neg_sq,
      Finset.sum_neg_distrib, mul_neg] at hp hm
    rw [hi0_eq.symm] at hp hm; linarith
  have htransfer : ∀ η : ℝ,
      (∀ i : Fin m, lam i < η) →
      c0 + η + ∑ i : Fin m, (β i) ^ 2 / (η - lam i) ≤ 0 →
      H - η • Matrix.lorentzSignDiag n ≤ 0 := by
    intro η hη_gt hschur
    have hP_diag : Uᵀ * (η • (1 : Matrix (Fin m) (Fin m) ℝ) - As) * U =
        Matrix.diagonal (fun i ↦ η - lam i) := by
      rw [show η • (1 : Matrix (Fin m) (Fin m) ℝ) - As = -(As - η • 1) from (neg_sub _ _).symm,
        Matrix.mul_neg, Matrix.neg_mul, unitary_conj_sub_smul hUTU hdiag η]
      ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
    have hP_symm : (η • (1 : Matrix (Fin m) (Fin m) ℝ) - As).IsSymm := by
      change (η • (1 : Matrix (Fin m) (Fin m) ℝ) - As)ᵀ = η • 1 - As
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hAs_symm.eq]
    have hP_pos : (η • (1 : Matrix (Fin m) (Fin m) ℝ) - As).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr hP_symm, fun z hz ↦ ?_⟩
      let w : Fin m → ℝ := Uᵀ *ᵥ z
      have hw_ne : w ≠ 0 := fun hw0 ↦ hz (by
        have h1 : z = U *ᵥ w := by dsimp [w]; rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
        rw [h1, hw0, Matrix.mulVec_zero])
      rw [star_trivial, unitary_quadForm_diag hUUT hP_diag z]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hw_ne
      exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hη_gt i).le) (sq_nonneg _))
        ⟨k, Finset.mem_univ k, mul_pos (sub_pos.mpr (hη_gt k)) (sq_pos_of_ne_zero hk)⟩
    let S0 : Matrix Unit Unit ℝ := fun _ _ ↦ c0 + η
    have hschur_mat : S0 + bsᵀ * (η • (1 : Matrix (Fin m) (Fin m) ℝ) - As)⁻¹ * bs ≤ 0 := by
      have hinv_eq : (η • (1 : Matrix (Fin m) (Fin m) ℝ) - As)⁻¹ =
          U * Matrix.diagonal (fun i ↦ (η - lam i)⁻¹) * Uᵀ := by
        refine Matrix.inv_eq_right_inv ?_
        have hsub_eq : η • (1 : Matrix (Fin m) (Fin m) ℝ) - As =
            U * Matrix.diagonal (fun i ↦ η - lam i) * Uᵀ := by
          calc η • (1 : Matrix (Fin m) (Fin m) ℝ) - As
              = (U * Uᵀ) * (η • (1 : Matrix (Fin m) (Fin m) ℝ) - As) * (U * Uᵀ) := by
                rw [hUUT, Matrix.one_mul, Matrix.mul_one]
            _ = U * (Uᵀ * (η • (1 : Matrix (Fin m) (Fin m) ℝ) - As) * U) * Uᵀ := by
                simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun i ↦ η - lam i) * Uᵀ := by rw [hP_diag]
        have hd1 : Matrix.diagonal (fun i ↦ η - lam i) *
            Matrix.diagonal (fun i ↦ (η - lam i)⁻¹) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one (n := Fin m) (α := ℝ) with i
          exact mul_inv_cancel₀ (sub_pos.mpr (hη_gt i)).ne'
        rw [hsub_eq]
        calc (U * Matrix.diagonal (fun i ↦ η - lam i) * Uᵀ) *
              (U * Matrix.diagonal (fun i ↦ (η - lam i)⁻¹) * Uᵀ)
            = U * ((Matrix.diagonal (fun i ↦ η - lam i) *
                ((Uᵀ * U) * Matrix.diagonal (fun i ↦ (η - lam i)⁻¹))) * Uᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hUTU, Matrix.one_mul, hd1, Matrix.one_mul, hUUT]
      rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
      refine ⟨by ext ⟨⟩ ⟨⟩; rfl, fun v ↦ ?_⟩
      have hquad_u : v ⬝ᵥ ((S0 + bsᵀ * (η • (1 : Matrix (Fin m) (Fin m) ℝ) - As)⁻¹ * bs) *ᵥ v) =
          (v ()) ^ 2 * (c0 + η + ∑ i : Fin m, (β i) ^ 2 / (η - lam i)) := by
        rw [Matrix.add_mulVec, dotProduct_add, hinv_eq]
        have hS0v : v ⬝ᵥ (S0 *ᵥ v) = (v ()) ^ 2 * (c0 + η) := by
          simp only [S0, dotProduct, Fintype.sum_unique, Matrix.mulVec]; ring
        have hbs_v : bs *ᵥ v = v () • bvec := by
          ext i; simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Pi.smul_apply,
            bvec, smul_eq_mul]; ring
        have hquad2 : v ⬝ᵥ ((bsᵀ * (U * Matrix.diagonal (fun i ↦ (η - lam i)⁻¹) * Uᵀ) * bs) *ᵥ v) =
            (v ()) ^ 2 * ∑ j : Fin m, (β j) ^ 2 / (η - lam j) := by
          simp only [← Matrix.mulVec_mulVec, hbs_v, Matrix.mulVec_smul,
            dotProduct_smul, smul_eq_mul]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
            hbs_v, smul_dotProduct, smul_eq_mul, dotProduct_comm bvec,
            mulVec_dotProduct_eq_dotProduct_transpose_mulVec U, show Uᵀ *ᵥ bvec = β from rfl]
          simp only [dotProduct, Matrix.mulVec_diagonal, div_eq_mul_inv, sq]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hS0v, hquad2]; ring
      rw [hquad_u]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hschur
    have hblock_le := (Matrix.fromBlocks_le_zero_iff_of_posDef₁₁ hP_pos bs S0).mpr hschur_mat
    have hHb_sub : Hb - η • (Matrix.lorentzSignDiag n).submatrix e e =
        Matrix.fromBlocks (-(η • (1 : Matrix (Fin m) (Fin m) ℝ) - As)) bs bsᵀ S0 := by
      rw [hHb_block, hJb, fromBlocks_sub_smul_J]; congr 1
      ext i j; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply]
    rw [← hHb_sub] at hblock_le
    rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos] at hblock_le ⊢
    refine ⟨hHs.sub ((Matrix.isSymm_lorentzSignDiag n).smul η), fun y ↦ ?_⟩
    rw [submatrix_equiv_dotProduct e]; exact hblock_le.2 (y ∘ e)
  let g : ℝ → ℝ := fun η ↦ ∑ i : Fin m, (β i / (η - lam i)) ^ 2
  by_cases hex_ge : ∃ η1 : ℝ, a0 < η1 ∧ 1 ≤ g η1
  · obtain ⟨η1, hη1_gt, hg1⟩ := hex_ge
    let B : ℝ := ∑ i : Fin m, |β i|
    let η2 : ℝ := max (η1 + 1) (a0 + B + 1)
    have hη2_gt : η1 < η2 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hg2 : g η2 ≤ 1 := by
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hterm : ∀ i : Fin m, (β i / (η2 - lam i)) ^ 2 ≤ |β i| / (B + 1) := fun i ↦ by
        have hden_ge : B + 1 ≤ η2 - lam i := by
          linarith [le_max_right (η1 + 1) (a0 + B + 1), ha0_ge i]
        have hratio_le : |β i| / (η2 - lam i) ≤ |β i| / (B + 1) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
        have hratio_le1 : |β i| / (B + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by
          linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (β j)) (Finset.mem_univ i)])
        rw [div_pow, ← sq_abs, ← div_pow]
        nlinarith [div_nonneg (abs_nonneg (β i)) (by linarith : 0 ≤ η2 - lam i)]
      calc g η2 ≤ ∑ i : Fin m, |β i| / (B + 1) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = B / (B + 1) := by rw [← Finset.sum_div]
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hg_cont : ContinuousOn g (Icc η1 η2) := by
      suffices h : ∀ s : Finset (Fin m),
          ContinuousOn (fun η ↦ ∑ i ∈ s, (β i / (η - lam i)) ^ 2) (Icc η1 η2) from h Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun η hη ↦ by
          simp only [Pi.sub_apply, id_eq]
          have hη_gt : a0 < η := lt_of_lt_of_le hη1_gt hη.1; linarith [ha0_ge a]).pow 2).add ih
    obtain ⟨η, hη_icc, hgη⟩ := intermediate_value_Icc' hη2_gt.le hg_cont ⟨hg2, hg1⟩
    refine ⟨η, htransfer η
      (fun i ↦ lt_of_le_of_lt (ha0_ge i) (lt_of_lt_of_le hη1_gt hη_icc.1)) ?_⟩
    let w : Fin m → ℝ := fun i ↦ β i / (η - lam i)
    have hw1 : w ⬝ᵥ w = 1 := by simpa [w, g, dotProduct, sq] using hgη
    have hwb := hw_bound w hw1
    rwa [sum_eig_quad_linear_identity lam β w (fun i ↦ (β i) ^ 2 / (η - lam i)) η c0
      (by simpa [dotProduct, sq] using hw1) fun i ↦ by
        have hne : η - lam i ≠ 0 := by
          linarith [ha0_ge i, lt_of_lt_of_le hη1_gt hη_icc.1]
        dsimp only [w]; field_simp [hne]; ring] at hwb
  · push Not at hex_ge
    have hβ_zero : ∀ i : Fin m, lam i = a0 → β i = 0 := fun i hlam ↦ by
      by_contra hβ
      let η : ℝ := a0 + |β i|
      have hterm1 : (β i / (η - lam i)) ^ 2 = 1 := by
        dsimp [η]; rw [hlam, add_sub_cancel_left, div_pow, sq_abs,
          div_self (sq_pos_of_ne_zero hβ).ne']
      linarith [hex_ge η (by dsimp [η]; linarith [abs_pos.mpr hβ]),
        Finset.single_le_sum (f := fun j : Fin m ↦ (β j / (η - lam j)) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)]
    let w0 : Fin m → ℝ := fun i ↦ if lam i = a0 then 0 else β i / (a0 - lam i)
    have hw0_sum_le : ∑ i : Fin m, (w0 i) ^ 2 ≤ 1 := by
      let g0 : ℝ → ℝ := fun η ↦ ∑ i : Fin m, if lam i = a0 then 0 else (β i / (η - lam i)) ^ 2
      have hg0_cont : ContinuousAt g0 a0 := by
        suffices h : ∀ s : Finset (Fin m), ContinuousAt
            (fun η ↦ ∑ i ∈ s, if lam i = a0 then 0 else (β i / (η - lam i)) ^ 2) a0 from
          h Finset.univ
        intro s; induction s using Finset.induction_on with
        | empty => simp [continuousAt_const]
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]; refine ContinuousAt.add ?_ ih
          by_cases hlam : lam a = a0
          · simp [hlam, continuousAt_const]
          · simp only [hlam, ↓reduceIte]
            exact ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
              (sub_ne_zero.mpr (Ne.symm hlam))).pow 2)
      have hle_ev : ∀ᶠ η in 𝓝[>] a0, g0 η ≤ 1 := by
        filter_upwards [self_mem_nhdsWithin] with η hη
        rw [show g0 η = g η from Finset.sum_congr rfl fun i _ ↦ by
          by_cases hlam : lam i = a0 <;> simp [hlam, hβ_zero i]]
        exact (hex_ge η hη).le
      rw [show ∑ i : Fin m, (w0 i) ^ 2 = g0 a0 from
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [w0]; split_ifs <;> simp]
      exact le_of_tendsto hg0_cont.continuousWithinAt hle_ev
    let w : Fin m → ℝ := Function.update w0 i0 (Real.sqrt (1 - ∑ i : Fin m, (w0 i) ^ 2))
    have hw_dot : w ⬝ᵥ w = 1 := by
      have herase : ∑ i ∈ Finset.univ.erase i0, (w i) ^ 2 =
          ∑ i ∈ Finset.univ.erase i0, (w0 i) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [w, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hrem_sq : (w i0) ^ 2 = 1 - ∑ i : Fin m, (w0 i) ^ 2 := by
        simp only [w, Function.update_self]; exact Real.sq_sqrt (by linarith)
      have hsum : ∑ i : Fin m, (w i) ^ 2 = 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), herase, hrem_sq,
          ← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ (w0 i) ^ 2) (Finset.mem_univ i0),
          show w0 i0 = 0 by simp [w0, a0, hi0_eq]]; ring
      simpa only [dotProduct, sq] using hsum
    have hwb := hw_bound w hw_dot
    rw [sum_eig_quad_linear_identity lam β w
      (fun i ↦ if lam i = a0 then 0 else (β i) ^ 2 / (a0 - lam i)) a0 c0
      (by simpa [dotProduct, sq] using hw_dot) fun i ↦ by
        by_cases hlam : lam i = a0
        · simp [hlam, hβ_zero i hlam]
        · have hne : a0 - lam i ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
          simp only [hlam, ↓reduceIte, w, w0,
            Function.update_of_ne (show i ≠ i0 from fun h ↦ hlam (h ▸ hi0_eq.symm))]
          field_simp [hne]; ring] at hwb
    refine ⟨a0, ?_⟩
    rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨hHs.sub ((Matrix.isSymm_lorentzSignDiag n).smul a0), fun y ↦ ?_⟩
    let yb : Fin m ⊕ Unit → ℝ := y ∘ e
    let z : Fin m → ℝ := fun i ↦ yb (Sum.inl i)
    let t : ℝ := yb (Sum.inr ())
    let w_y : Fin m → ℝ := Uᵀ *ᵥ z
    have hblock_exp : y ⬝ᵥ ((H - a0 • Matrix.lorentzSignDiag n) *ᵥ y) =
        (∑ i : Fin m, ((lam i - a0) * (w_y i) ^ 2 + 2 * t * (β i * w_y i))) +
          (c0 + a0) * t ^ 2 := by
      rw [submatrix_equiv_dotProduct e]
      change yb ⬝ᵥ ((Hb - a0 • (Matrix.lorentzSignDiag n).submatrix e e) *ᵥ yb) = _
      rw [hHb_block, hJb, fromBlocks_sub_smul_J,
        show yb = Sum.elim z (fun _ ↦ t) by ext (i | ⟨⟩) <;> rfl,
        fromBlocks_sum_elim_quadForm (As - a0 • 1) bs (c0 + a0) z t,
        unitary_quadForm_diag hUUT (unitary_conj_sub_smul hUTU hdiag a0) z,
        unitary_dotProduct_transpose hUUT z bvec, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hblock_exp]
    have hterm_le : ∀ i : Fin m,
        (lam i - a0) * (w_y i) ^ 2 + 2 * t * (β i * w_y i) ≤
          (if lam i = a0 then 0 else (β i) ^ 2 / (a0 - lam i)) * t ^ 2 := fun i ↦ by
      by_cases hlam : lam i = a0
      · simp [hlam, hβ_zero i hlam]
      · simp only [hlam, ↓reduceIte]
        have hpos : 0 < a0 - lam i := sub_pos.mpr (lt_of_le_of_ne (ha0_ge i) hlam)
        have hsq_nn : 0 ≤ (a0 - lam i) * (w_y i - t * β i / (a0 - lam i)) ^ 2 :=
          mul_nonneg hpos.le (sq_nonneg _)
        have hid : (a0 - lam i) * (w_y i - t * β i / (a0 - lam i)) ^ 2 =
            ((β i) ^ 2 / (a0 - lam i)) * t ^ 2 -
              ((lam i - a0) * (w_y i) ^ 2 + 2 * t * (β i * w_y i)) := by
          field_simp [hpos.ne']; ring
        linarith
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le i
    calc (∑ i : Fin m, ((lam i - a0) * (w_y i) ^ 2 + 2 * t * (β i * w_y i))) + (c0 + a0) * t ^ 2
        ≤ (∑ i : Fin m, (if lam i = a0 then 0 else (β i) ^ 2 / (a0 - lam i)) * t ^ 2) +
            (c0 + a0) * t ^ 2 := by linarith
      _ = (c0 + a0 + ∑ i : Fin m, (if lam i = a0 then 0 else (β i) ^ 2 / (a0 - lam i))) *
            t ^ 2 := by rw [← Finset.sum_mul]; ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hwb (sq_nonneg t)

/-- **Stern–Wolkowicz $\mathcal{S}$-lemma characterization of Lorentz-cone positive invariance**:
in dimension `2 ≤ n`, for `Convex.IsLorentzMatrix Q u` and any matrix `A`,
`Convex.lorentzConeSet Q u` is positively invariant for `x'(t) = A x(t)` if and only if
there exists `η : ℝ` such that `A^T Q + Q A - η Q ≤ 0`. -/
theorem lorentzCone_linear_isPositivelyInvariantIVP_iff_exists_lmi {n : ℕ}
    {A Q : Matrix (Fin n) (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hQ : Convex.IsLorentzMatrix Q u) (hn : 2 ≤ n) :
    ODE.IsPositivelyInvariantIVP (fun _ ↦ A.toEuclideanLin) (Convex.lorentzConeSet Q u) ↔
      ∃ η : ℝ, Aᵀ * Q + Q * A - η • Q ≤ 0 := by
  let _ : NeZero n := hQ.neZero
  have hQs : Q.IsSymm := (Convex.isLorentzMatrix_iff.mp hQ).1
  let M0 : Matrix (Fin n) (Fin n) ℝ := Aᵀ * Q + Q * A
  constructor
  · intro hinv
    have hfront := (lorentzCone_isPositivelyInvariantIVP_iff hQ hn
      (continuousOn_matrix_toEuclideanLin A)
      (ODE.hasUniqueGlobalIVPOn_matrix_toEuclideanLin A (Convex.lorentzConeSet Q u))).mp
      hinv 0 le_rfl
    have hnull_Q : ∀ x : EuclideanSpace ℝ (Fin n),
        x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 0 → x.ofLp ⬝ᵥ (M0 *ᵥ x.ofLp) ≤ 0 := by
      intro x hx0
      have hquad_eq : x.ofLp ⬝ᵥ (M0 *ᵥ x.ofLp) = 2 * (x.ofLp ⬝ᵥ (Q *ᵥ (A *ᵥ x.ofLp))) :=
        quadForm_transpose_mul_add_mul_eq A Q hQs x.ofLp
      by_cases hax : x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) ≤ 0
      · have hle := hfront x (by
          rw [hQ.frontier_lorentzConeSet, Set.mem_ofPred_eq]; exact ⟨hx0, hax⟩)
        change x.ofLp ⬝ᵥ (Q *ᵥ (A *ᵥ x.ofLp)) ≤ 0 at hle; linarith
      · push Not at hax
        have hle := hfront (-x) (by
          rw [hQ.frontier_lorentzConeSet, Set.mem_ofPred_eq]
          exact ⟨by simp [WithLp.ofLp_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, hx0],
            by simp only [WithLp.ofLp_neg, neg_dotProduct]; linarith⟩)
        change (-x).ofLp ⬝ᵥ (Q *ᵥ (A *ᵥ (-x).ofLp)) ≤ 0 at hle
        simp only [WithLp.ofLp_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg,
          neg_neg] at hle; linarith
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hQ.scaleVec * hQ.orthMatrixᵀ
    let T : Matrix (Fin n) (Fin n) ℝ :=
      hQ.orthMatrix * Matrix.diagonal (fun i ↦ (hQ.scaleVec i)⁻¹)
    have hPT : P * T = 1 := by
      have hd1 : Matrix.diagonal hQ.scaleVec * Matrix.diagonal (fun i ↦ (hQ.scaleVec i)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i
        exact mul_inv_cancel₀ (hQ.scaleVec_pos i).ne'
      calc P * T = Matrix.diagonal hQ.scaleVec * (hQ.orthMatrixᵀ * hQ.orthMatrix) *
            Matrix.diagonal (fun i ↦ (hQ.scaleVec i)⁻¹) := by simp only [P, T, Matrix.mul_assoc]
        _ = 1 := by rw [hQ.transpose_orthMatrix_mul_self, Matrix.mul_one, hd1]
    have hQ_eq : Q = Pᵀ * Matrix.lorentzSignDiag n * P := by
      dsimp only [P]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      simpa only [Matrix.mul_assoc] using hQ.spectral_factorization
    let H : Matrix (Fin n) (Fin n) ℝ := Tᵀ * M0 * T
    have hHs : H.IsSymm := by
      have hM0_symm : M0.IsSymm := by
        simpa only [M0, sub_zero, zero_smul] using isSymm_transpose_mul_add_mul_sub_smul A Q hQs 0
      change (Tᵀ * M0 * T)ᵀ = Tᵀ * M0 * T
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hM0_symm.eq, Matrix.mul_assoc]
    obtain ⟨η, hH_le⟩ := standardLorentz_sLemma hn hHs fun y hy ↦ by
      have hx_M0 := hnull_Q (WithLp.toLp 2 (T *ᵥ y)) (by
        change (T *ᵥ y) ⬝ᵥ (Q *ᵥ (T *ᵥ y)) = 0
        rw [hQ_eq]; exact quadForm_conj_eq_zero P T (Matrix.lorentzSignDiag n) y hPT hy)
      change (T *ᵥ y) ⬝ᵥ (M0 *ᵥ (T *ᵥ y)) ≤ 0 at hx_M0
      rwa [transpose_mul_mul_dotProduct] at hx_M0
    refine ⟨η, ?_⟩
    rw [show M0 - η • Q = Pᵀ * (H - η • Matrix.lorentzSignDiag n) * P by
      rw [hQ_eq]; exact conj_sub_smul_eq M0 H P T (Matrix.lorentzSignDiag n) η
        (mul_eq_one_comm.mp hPT) rfl]
    exact Matrix.transpose_mul_mul_le_zero_of_le_zero hH_le P
  · rintro ⟨η, hLMI⟩
    rw [lorentzCone_isPositivelyInvariantIVP_iff_crossSection hQ hn]
    intro x hx
    have hnonpos := Matrix.dotProduct_mulVec_nonpos_of_le_zero hLMI x.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hx.1, mul_zero, sub_zero, quadForm_transpose_mul_add_mul_eq A Q hQs x.ofLp] at hnonpos
    linarith

private lemma neg_one_lmi_of_dim {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (-1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * Q + Q * (-1 : Matrix (Fin n) (Fin n) ℝ) -
      (-2 : ℝ) • Q ≤ 0 := by
  rw [show (-1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * Q + Q * (-1 : Matrix (Fin n) (Fin n) ℝ) -
    (-2 : ℝ) • Q = 0 by
      rw [Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mul, Matrix.one_mul,
        Matrix.mul_neg, Matrix.mul_one]; module]

/-- Concrete non-diagonal `2 × 2` joint intended-domain witness: `Q = !![7, 24; 24, -7]`,
`u = (3/5, -4/5)`, and `A = -1` satisfy `Convex.IsLorentzMatrix Q u`, `A^T Q + Q A - (-2) Q ≤ 0`,
and positive invariance of `Convex.lorentzConeSet Q u` for `x'(t) = A x(t)`. -/
theorem exists_nonDiag_lorentzCone_invariant_fin2 :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      (∀ d : Fin 2 → ℝ, Q ≠ Matrix.diagonal d) ∧ Convex.IsLorentzMatrix Q u ∧
      Aᵀ * Q + Q * A - η • Q ≤ 0 ∧
      ODE.IsPositivelyInvariantIVP (fun _ ↦ A.toEuclideanLin) (Convex.lorentzConeSet Q u) :=
  let ⟨Q, u, hnd, hQ⟩ := Convex.exists_nonDiag_isLorentzMatrix_fin2
  ⟨Q, -1, u, -2, hnd, hQ, neg_one_lmi_of_dim Q,
    (lorentzCone_linear_isPositivelyInvariantIVP_iff_exists_lmi hQ le_rfl).mpr
      ⟨-2, neg_one_lmi_of_dim Q⟩⟩

/-- Concrete non-diagonal `3 × 3` joint intended-domain witness:
`Q = !![25, 0, 0; 0, 7, 24; 0, 24, -7]`, `u = (0, 3/5, -4/5)`, and `A = -1` satisfy
`Convex.IsLorentzMatrix Q u`, `A^T Q + Q A - (-2) Q ≤ 0`, and positive invariance of
`Convex.lorentzConeSet Q u` for `x'(t) = A x(t)`. -/
theorem exists_nonDiag_lorentzCone_invariant_fin3 :
    ∃ (Q A : Matrix (Fin 3) (Fin 3) ℝ) (u : EuclideanSpace ℝ (Fin 3)) (η : ℝ),
      (∀ d : Fin 3 → ℝ, Q ≠ Matrix.diagonal d) ∧ Convex.IsLorentzMatrix Q u ∧
      Aᵀ * Q + Q * A - η • Q ≤ 0 ∧
      ODE.IsPositivelyInvariantIVP (fun _ ↦ A.toEuclideanLin) (Convex.lorentzConeSet Q u) :=
  let ⟨Q, u, hnd, hQ⟩ := Convex.exists_nonDiag_isLorentzMatrix_fin3
  ⟨Q, -1, u, -2, hnd, hQ, neg_one_lmi_of_dim Q,
    (lorentzCone_linear_isPositivelyInvariantIVP_iff_exists_lmi hQ (by norm_num)).mpr
      ⟨-2, neg_one_lmi_of_dim Q⟩⟩

end LorentzCrossSectionAndSLemma
end
end Papers.arxiv_2207_05429.QuadraticOpt
