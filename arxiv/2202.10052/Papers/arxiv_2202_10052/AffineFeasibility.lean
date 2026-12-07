module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2202_10052.PdmcGlobal

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# General Affine-Union-Convex Feasibility Setup and Operators

Formalizes the general Section 6 affine-union-convex feasibility framework of Jan Harold Alcantara
and Ching-pei Lee, *Global convergence and acceleration of projection methods for feasibility
problems involving union convex sets* (`arXiv:2202.10052v4`,
`pm-lcp.tex`, lines 3848–3999), under standard Lean axioms.

## Main declarations

- Affine setup and right pseudoinverse: `Papers.arxiv_2202_10052.affineSet`,
  `Papers.arxiv_2202_10052.nonempty_affineSet`,
  `Papers.arxiv_2202_10052.isClosed_affineSet`,
  `Papers.arxiv_2202_10052.convex_affineSet`,
  `Papers.arxiv_2202_10052.pinv_eq_transpose_mul_inv`,
  `Papers.arxiv_2202_10052.mul_pinv_of_hasFullRowRank`,
  `Papers.arxiv_2202_10052.nearestPointProj_affineSet`,
  `Papers.arxiv_2202_10052.infDist_sq_affineSet`.
- Unified quadratic objective and operators: `Papers.arxiv_2202_10052.quadAffineObj`,
  `Papers.arxiv_2202_10052.quadAffineGrad`, `Papers.arxiv_2202_10052.quadAffineLip`,
  `Papers.arxiv_2202_10052.convexOn_quadAffineObj`,
  `Papers.arxiv_2202_10052.hasLipschitzGrad_quadAffineObj`,
  `Papers.arxiv_2202_10052.affinePdmcOp`, `Papers.arxiv_2202_10052.affineFbOp`,
  `Papers.arxiv_2202_10052.affinePsOp`.
- Operator bridges and general Section 6 convergence under piecewise coercivity:
  `Papers.arxiv_2202_10052.affinePdmcOp_eq_pdmcOp`,
  `Papers.arxiv_2202_10052.affineFbOp_eq_fbOp`,
  `Papers.arxiv_2202_10052.affinePsOp_eq_psOp`,
  `Papers.arxiv_2202_10052.affineUcs_global_pdmc_of_coercive`,
  `Papers.arxiv_2202_10052.affineUcs_global_fb_of_coercive`,
  `Papers.arxiv_2202_10052.affineUcs_global_ps_of_coercive`.

## Source correspondence

- , , , :
  uses `Matrix.HasFullRowRank` and `Matrix.pinv`, with `affineSet`,
  `nearestPointProj_affineSet`, `infDist_sq_affineSet`, `quadAffineObj`, `quadAffineGrad`,
  `quadAffineLip`, `convexOn_quadAffineObj`, `hasLipschitzGrad_quadAffineObj`.
- , , ,
  Section 6 Remark: `affinePdmcOp`, `affineFbOp`, `affinePsOp`, `affinePdmcOp_eq_pdmcOp`,
  `affineFbOp_eq_fbOp`, `affinePsOp_eq_psOp`, `affinePdmcOp_inv_mul_transpose`,
  `affineFbOp_inv_mul_transpose`, `affinePsOp_inv_mul_transpose`,
  `affineUcs_global_pdmc_of_coercive`, `affineUcs_global_fb_of_coercive`,
  `affineUcs_global_ps_of_coercive`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### 1. General Affine-Union-Convex Setup: Full Row Rank, Affine Set, Pseudoinverse -/

section AffineSetup

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ ι), WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma inner_euclidean_eq_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simpa using inner_toLp_eq_dotProduct u.ofLp v.ofLp

private lemma norm_sq_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ^ 2 = u ⬝ᵥ u := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct]

private lemma dotProduct_mulVec_transpose (A : Matrix m n ℝ) (u : n → ℝ) (y : m → ℝ) :
    (A *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

omit [Fintype m] in
private lemma toEuclideanLin_eq_toLp_mulVec [DecidableEq n] (A : Matrix m n ℝ)
    (w : EuclideanSpace ℝ n) :
    A.toEuclideanLin w = WithLp.toLp 2 (A *ᵥ w.ofLp) :=
  Matrix.toLpLin_apply 2 2 A w

/-- Full column rank `B.rank = Fintype.card c` is equivalent to injectivity of `B.mulVec`. -/
lemma rank_eq_card_iff_mulVec_injective {r c : Type*} [Fintype c]
    (B : Matrix r c ℝ) : B.rank = Fintype.card c ↔ Function.Injective B.mulVec := by
  have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  change Module.finrank ℝ (LinearMap.range B.mulVecLin) = Fintype.card c ↔ _
  constructor
  · intro hrank
    have hker0 : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 := by omega
    have hker : LinearMap.ker B.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    exact LinearMap.ker_eq_bot.mp hker
  · intro hinj
    have hker : LinearMap.ker B.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [hker, finrank_bot, add_zero] at hrn
    exact hrn

/-- Full row rank `A.HasFullRowRank` is equivalent to `A.rank = Fintype.card m`. -/
lemma hasFullRowRank_iff_rank_eq_card {A : Matrix m n ℝ} :
    A.HasFullRowRank ↔ A.rank = Fintype.card m := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
  change Function.Surjective A.mulVecLin ↔
    Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card m
  rw [← LinearMap.range_eq_top]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
  · intro h
    exact Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)

omit [Fintype m] in
/-- The affine constraint set $S_1 = \{w \in \mathbb{R}^n : A w = b\}$. -/
def affineSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : Set (EuclideanSpace ℝ n) :=
  {w | A *ᵥ w.ofLp = b.ofLp}

omit [Fintype m] in
/-- Definitional unfolding of `affineSet`. -/
theorem affineSet_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    affineSet A b = {w | A *ᵥ w.ofLp = b.ofLp} := by rfl

omit [Fintype m] in
/-- Membership characterization of `affineSet`. -/
@[simp, grind =]
theorem mem_affineSet_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {w : EuclideanSpace ℝ n} :
    w ∈ affineSet A b ↔ A *ᵥ w.ofLp = b.ofLp := by rfl

omit [Fintype m] in
/-- When $A$ has full row rank, `affineSet A b` is nonempty for every $b$. -/
theorem nonempty_affineSet {A : Matrix m n ℝ} (hA : A.HasFullRowRank) (b : EuclideanSpace ℝ m) :
    (affineSet A b).Nonempty := by
  obtain ⟨u, hu⟩ := hA.surjective_mulVec b.ofLp
  exact ⟨WithLp.toLp 2 u, by simp [hu]⟩

omit [Fintype m] in
/-- The affine set `affineSet A b` is closed. -/
theorem isClosed_affineSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    IsClosed (affineSet A b) := by
  have heq : affineSet A b =
      ⋂ i : m, (fun w : EuclideanSpace ℝ n ↦ (A *ᵥ w.ofLp) i) ⁻¹' {b i} := by
    ext w
    simp only [mem_affineSet_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_singleton.preimage ?_
  change Continuous fun w : EuclideanSpace ℝ n ↦ ∑ j : n, A i j * w j
  fun_prop

omit [Fintype m] in
/-- The affine set `affineSet A b` is convex. -/
theorem convex_affineSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    Convex ℝ (affineSet A b) := fun x hx y hy a b' _ _ hab ↦ by
  simp only [mem_affineSet_iff, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul] at hx hy ⊢
  rw [hx, hy, ← add_smul, hab, one_smul]

/-- For a full-row-rank real matrix $A \in \mathbb{R}^{m \times n}$, its canonical Moore–Penrose
pseudoinverse `A.pinv` equals $A^\top (A A^\top)^{-1}$. -/
theorem pinv_eq_transpose_mul_inv [DecidableEq m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank) :
    A.pinv = Aᵀ * (A * Aᵀ)⁻¹ := by
  have hinj : Function.Injective A.vecMul := by
    intro x y hxy
    exact hA.transpose_mulVec_injective (by
      simpa only [← Matrix.mulVec_transpose] using hxy)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_vecMul_injective hinj

/-- Right-inverse identity $A A^{\dagger} = I_m$ when $A$ has full row rank. -/
theorem mul_pinv_of_hasFullRowRank [DecidableEq m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank) :
    A * A.pinv = 1 := by
  rw [pinv_eq_transpose_mul_inv hA, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (A * Aᵀ)
    ((Matrix.isUnit_iff_isUnit_det _).mp hA.posDef_mul_transpose.isUnit)

/-- Explicit projection onto $S_1$: $P_{S_1}(w) = w - A^{\dagger}(A w - b)$. -/
theorem nearestPointProj_affineSet {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    (b : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    Metric.nearestPointProj (affineSet A b) w =
      WithLp.toLp 2 (w.ofLp - A.pinv *ᵥ (A *ᵥ w.ofLp - b.ofLp)) := by
  classical
  set p : EuclideanSpace ℝ n := WithLp.toLp 2 (w.ofLp - A.pinv *ᵥ (A *ᵥ w.ofLp - b.ofLp))
  have hp_mem : p ∈ affineSet A b := by
    rw [mem_affineSet_iff]
    dsimp only [p]
    rw [WithLp.ofLp_toLp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, mul_pinv_of_hasFullRowRank hA,
      Matrix.one_mulVec, sub_sub_cancel]
  have hunp : w ∈ Metric.unpSet (affineSet A b) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_affineSet hA b)
      (isClosed_affineSet A b) (convex_affineSet A b)]
    exact Set.mem_univ w
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  refine Metric.mem_metricProjSet_iff.mpr ⟨hp_mem, fun q hq ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have horth : ⟪w - p, p - q⟫ = 0 := by
    rw [inner_euclidean_eq_dotProduct]
    have hwp : (w - p).ofLp = Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ w.ofLp - b.ofLp)) := by
      simp [p, pinv_eq_transpose_mul_inv hA, Matrix.mulVec_mulVec]
    have hpq : A *ᵥ (p - q).ofLp = 0 := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, mem_affineSet_iff.mp hp_mem,
        mem_affineSet_iff.mp hq, sub_self]
    rw [hwp, dotProduct_comm, ← dotProduct_mulVec_transpose, hpq, zero_dotProduct]
  have hsq : ‖w - q‖ ^ 2 = ‖w - p‖ ^ 2 + ‖p - q‖ ^ 2 := by
    rw [show w - q = (w - p) + (p - q) by abel, norm_add_sq_real, horth]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖p - q‖])

/-- Squared distance to the affine set $S_1$:
$\mathrm{dist}(w, S_1)^2 = \|A^{\dagger}(A w - b)\|^2$. -/
theorem infDist_sq_affineSet {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    (b : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    Metric.infDist w (affineSet A b) ^ 2 =
      ‖(WithLp.toLp 2 (A.pinv *ᵥ (A *ᵥ w.ofLp - b.ofLp)) : EuclideanSpace ℝ n)‖ ^ 2 := by
  classical
  have hunp : w ∈ Metric.unpSet (affineSet A b) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_affineSet hA b)
      (isClosed_affineSet A b) (convex_affineSet A b)]
    exact Set.mem_univ w
  rw [← Metric.dist_nearestPointProj_of_mem_unpSet hunp, nearestPointProj_affineSet hA b w,
    dist_eq_norm]
  congr 2; ext j; simp

end AffineSetup

/-! ### 2. Unified Quadratic Objective, Gradient, Lipschitz Constant, and Operators -/

section UnifiedQuadratic

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Unified quadratic affine objective:
$f_Q(w) = \frac{1}{2} (A w)^\top Q (A w) - (A w)^\top Q b + \frac{1}{2} b^\top Q b$. -/
def quadAffineObj (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) ⬝ᵥ (Q *ᵥ (A *ᵥ w.ofLp))) -
    (A *ᵥ w.ofLp) ⬝ᵥ (Q *ᵥ b.ofLp) + (1 / 2 : ℝ) * (b.ofLp ⬝ᵥ (Q *ᵥ b.ofLp))

/-- Definitional unfolding of `quadAffineObj`. -/
theorem quadAffineObj_def (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ n) :
    quadAffineObj A Q b w =
      (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) ⬝ᵥ (Q *ᵥ (A *ᵥ w.ofLp))) -
        (A *ᵥ w.ofLp) ⬝ᵥ (Q *ᵥ b.ofLp) + (1 / 2 : ℝ) * (b.ofLp ⬝ᵥ (Q *ᵥ b.ofLp)) := by rfl

/-- Residual quadratic form of `quadAffineObj` for symmetric $Q$. -/
theorem quadAffineObj_eq_residual {A : Matrix m n ℝ} {Q : Matrix m m ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    quadAffineObj A Q b w =
      (1 / 2 : ℝ) * ((A *ᵥ w.ofLp - b.ofLp) ⬝ᵥ (Q *ᵥ (A *ᵥ w.ofLp - b.ofLp))) := by
  have hsym : b.ofLp ⬝ᵥ (Q *ᵥ (A *ᵥ w.ofLp)) = (A *ᵥ w.ofLp) ⬝ᵥ (Q *ᵥ b.ofLp) := by
    rw [dotProduct_comm b.ofLp, dotProduct_mulVec_transpose, hQ.eq]
  rw [quadAffineObj_def, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]
  ring

/-- At $Q = I$, $f_I(w) = \frac{1}{2}\|A w - b\|^2$. -/
theorem quadAffineObj_one [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    quadAffineObj A 1 b w = (1 / 2 : ℝ) * ‖A.toEuclideanLin w - b‖ ^ 2 := by
  rw [quadAffineObj_eq_residual Matrix.isSymm_one, Matrix.one_mulVec]
  congr 1
  rw [← norm_sq_toLp_eq_dotProduct, toEuclideanLin_eq_toLp_mulVec]
  congr 2

private lemma inner_toEuclideanLin_eq [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, Aᵀ.toEuclideanLin y⟫ := by
  rw [toEuclideanLin_eq_toLp_mulVec, toEuclideanLin_eq_toLp_mulVec, inner_euclidean_eq_dotProduct,
    inner_euclidean_eq_dotProduct]
  exact dotProduct_mulVec_transpose A x.ofLp y.ofLp

/-- At $Q = (A A^\top)^{-1}$, $f_Q(w) = \frac{1}{2}\mathrm{dist}(w, S_1)^2$. -/
theorem quadAffineObj_inv_mul_transpose [DecidableEq m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    (b : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    quadAffineObj A (A * Aᵀ)⁻¹ b w = (1 / 2 : ℝ) * Metric.infDist w (affineSet A b) ^ 2 := by
  have hsym : (A * Aᵀ)⁻¹.IsSymm :=
    (show (A * Aᵀ).IsSymm by simp [Matrix.IsSymm]).inv
  rw [quadAffineObj_eq_residual hsym, infDist_sq_affineSet hA b w, norm_sq_toLp_eq_dotProduct]
  congr 1
  set r : m → ℝ := A *ᵥ w.ofLp - b.ofLp
  have hunit : IsUnit (A * Aᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA.posDef_mul_transpose.isUnit
  calc r ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ r)
      = ((A * Aᵀ) *ᵥ ((A * Aᵀ)⁻¹ *ᵥ r)) ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ r) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    _ = (A *ᵥ (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ r))) ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ r) := by
        rw [← Matrix.mulVec_mulVec]
    _ = (A.pinv *ᵥ r) ⬝ᵥ (A.pinv *ᵥ r) := by
        rw [dotProduct_mulVec_transpose, pinv_eq_transpose_mul_inv hA, Matrix.mulVec_mulVec]

/-- Gradient of `quadAffineObj`: $\nabla f_Q(w) = A^\top Q (A w - b)$. -/
def quadAffineGrad (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Aᵀ *ᵥ (Q *ᵥ (A *ᵥ w.ofLp - b.ofLp)))

/-- Definitional unfolding of `quadAffineGrad`. -/
theorem quadAffineGrad_def (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (w : EuclideanSpace ℝ n) :
    quadAffineGrad A Q b w = WithLp.toLp 2 (Aᵀ *ᵥ (Q *ᵥ (A *ᵥ w.ofLp - b.ofLp))) := by rfl

/-- Linearity of gradient differences: $\nabla f_Q(w_1) - \nabla f_Q(w_2) = A^\top Q A (w_1 - w_2)$.
-/
theorem quadAffineGrad_sub (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (w₁ w₂ : EuclideanSpace ℝ n) :
    quadAffineGrad A Q b w₁ - quadAffineGrad A Q b w₂ =
      WithLp.toLp 2 ((Aᵀ * Q * A) *ᵥ (w₁.ofLp - w₂.ofLp)) := by
  ext j
  simp only [quadAffineGrad_def, PiLp.sub_apply]
  have h : (A *ᵥ w₁.ofLp - b.ofLp) - (A *ᵥ w₂.ofLp - b.ofLp) = A *ᵥ (w₁.ofLp - w₂.ofLp) := by
    rw [Matrix.mulVec_sub]; abel
  rw [← Pi.sub_apply, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, h, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- At $Q = (A A^\top)^{-1}$, $\nabla f_Q(w) = w - P_{S_1}(w)$. -/
theorem quadAffineGrad_inv_mul_transpose [DecidableEq m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    (b : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    quadAffineGrad A (A * Aᵀ)⁻¹ b w = w - Metric.nearestPointProj (affineSet A b) w := by
  rw [quadAffineGrad_def, nearestPointProj_affineSet hA b w, pinv_eq_transpose_mul_inv hA]
  ext j; simp [Matrix.mulVec_mulVec]

/-- Gradient Lipschitz parameter: $L_Q = 1$ if $Q = (A A^\top)^{-1}$, else
$\|A\|^2$. -/
def quadAffineLip [DecidableEq m] (A : Matrix m n ℝ) (Q : Matrix m m ℝ) : ℝ := by
  classical
  exact if Q = (A * Aᵀ)⁻¹ then 1 else ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2

/-- Definitional unfolding of `quadAffineLip`. -/
theorem quadAffineLip_def [DecidableEq m] (A : Matrix m n ℝ) (Q : Matrix m m ℝ) :
    quadAffineLip A Q = (by
      classical
      exact if Q = (A * Aᵀ)⁻¹ then 1 else ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) := by rfl

/-- At $Q = (A A^\top)^{-1}$, `quadAffineLip A Q = 1`. -/
@[simp]
theorem quadAffineLip_inv_mul_transpose [DecidableEq m] (A : Matrix m n ℝ) :
    quadAffineLip A (A * Aᵀ)⁻¹ = 1 := by
  classical simp [quadAffineLip_def]

private lemma norm_toEuclideanLin_sq_eq_one_of_mul_transpose_eq_one [DecidableEq m] [DecidableEq n]
    [Nonempty m] {A : Matrix m n ℝ} (hAAt : A * Aᵀ = 1) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 1 := by
  set T := A.toEuclideanLin.toContinuousLinearMap
  have hle : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun v ↦ ?_
    rw [one_mul]
    set p : EuclideanSpace ℝ n := (Aᵀ * A).toEuclideanLin v
    have hp_sq : ‖T v‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_eq_toLp_mulVec,
        norm_sq_toLp_eq_dotProduct]
      change (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ v.ofLp) = ‖(Aᵀ * A).toEuclideanLin v‖ ^ 2
      rw [toEuclideanLin_eq_toLp_mulVec, norm_sq_toLp_eq_dotProduct, ← Matrix.mulVec_mulVec,
        dotProduct_comm (Aᵀ *ᵥ _), ← dotProduct_mulVec_transpose, Matrix.mulVec_mulVec,
        hAAt, Matrix.one_mulVec, dotProduct_comm]
    have horth : ⟪v - p, p⟫ = 0 := by
      rw [inner_euclidean_eq_dotProduct, WithLp.ofLp_sub, sub_dotProduct]
      have h1 : v.ofLp ⬝ᵥ p.ofLp = p.ofLp ⬝ᵥ p.ofLp := by
        simp only [p, toEuclideanLin_eq_toLp_mulVec, WithLp.ofLp_toLp]
        rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_transpose A v.ofLp (A *ᵥ v.ofLp),
          dotProduct_comm (Aᵀ *ᵥ (A *ᵥ v.ofLp)), ← dotProduct_mulVec_transpose A,
          Matrix.mulVec_mulVec, hAAt, Matrix.one_mulVec]
      linarith
    have hpyth : ‖v‖ ^ 2 = ‖v - p‖ ^ 2 + ‖p‖ ^ 2 := by
      conv_lhs => rw [show v = (v - p) + p by abel]
      rw [norm_add_sq_real, horth]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖v - p‖])
  have hge : 1 ≤ ‖T‖ := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    let e : EuclideanSpace ℝ m := EuclideanSpace.single i₀ (1 : ℝ)
    let v : EuclideanSpace ℝ n := Aᵀ.toEuclideanLin e
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hv_norm : ‖v‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp ?_
      dsimp only [v]
      rw [toEuclideanLin_eq_toLp_mulVec, norm_sq_toLp_eq_dotProduct,
        dotProduct_comm, ← dotProduct_mulVec_transpose A, Matrix.mulVec_mulVec, hAAt,
        Matrix.one_mulVec, ← norm_sq_toLp_eq_dotProduct, he_norm]
    have hTv : T v = e := by
      simp only [T, v, LinearMap.coe_toContinuousLinearMap', toEuclideanLin_eq_toLp_mulVec,
        Matrix.mulVec_mulVec, hAAt, Matrix.one_mulVec, WithLp.toLp_ofLp]
    have hbd := T.le_opNorm v
    rw [hTv, he_norm, hv_norm, mul_one] at hbd; exact hbd
  rw [le_antisymm hle hge, one_pow]

/-- At $Q = I$ (with nonempty $m$), `quadAffineLip A 1 = ‖A.toEuclideanLin.toContinuousLinearMap‖²`
unconditionally, even when $A A^\top = I$. -/
@[simp]
theorem quadAffineLip_one [DecidableEq m] [DecidableEq n] [Nonempty m] (A : Matrix m n ℝ) :
    quadAffineLip A 1 = ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  classical
  rw [quadAffineLip_def]
  split_ifs with h
  · rcases Matrix.nonsing_inv_cancel_or_zero (A * Aᵀ) with ⟨_, hmul⟩ | hzero
    · rw [← h, Matrix.mul_one] at hmul
      exact (norm_toEuclideanLin_sq_eq_one_of_mul_transpose_eq_one hmul).symm
    · exfalso; rw [hzero] at h
      obtain ⟨i₀⟩ := ‹Nonempty m›
      have h01 := congrFun (congrFun h i₀) i₀; simp at h01
  · congr 2

/-- Positivity of `quadAffineLip A Q` for $Q \in \{(A A^\top)^{-1}, I\}$ when $m$ is nonempty and
$A$ has full row rank. -/
theorem quadAffineLip_pos [DecidableEq m] [Nonempty m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    {Q : Matrix m m ℝ} (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) : 0 < quadAffineLip A Q := by
  classical
  rcases hQ with rfl | rfl
  · rw [quadAffineLip_inv_mul_transpose]; exact zero_lt_one
  · rw [quadAffineLip_one]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
    obtain ⟨i₀⟩ := ‹Nonempty m›
    obtain ⟨u, hu⟩ := hA.surjective_mulVec (Pi.single i₀ (1 : ℝ))
    have hval := congrFun (congrArg WithLp.ofLp (congrFun (congrArg DFunLike.coe h0)
      (WithLp.toLp 2 u))) i₀
    simp [LinearMap.coe_toContinuousLinearMap', hu] at hval

/-- Global convexity of `quadAffineObj A Q b` for $Q \in \{(A A^\top)^{-1}, I\}$. -/
theorem convexOn_quadAffineObj [DecidableEq m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    {Q : Matrix m m ℝ} (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m) :
    ConvexOn ℝ Set.univ (quadAffineObj A Q b) := by
  classical
  rcases hQ with rfl | rfl
  · rw [show quadAffineObj A (A * Aᵀ)⁻¹ b =
        fun w ↦ (1 / 2 : ℝ) * Metric.infDist w (affineSet A b) ^ 2
      from funext (quadAffineObj_inv_mul_transpose hA b)]
    exact Optimization.convexOn_half_infDist_sq (nonempty_affineSet hA b)
      (isClosed_affineSet A b) (convex_affineSet A b)
  · rw [show quadAffineObj A 1 b = fun w ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin w - b‖ ^ 2 from
      funext (quadAffineObj_one A b)]
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    set u := A.toEuclideanLin x - b; set v := A.toEuclideanLin y - b
    have hcomb : A.toEuclideanLin (a • x + c • y) - b = a • u + c • v := by
      rw [map_add, map_smul, map_smul, show b = (a + c) • b by rw [hac, one_smul], add_smul]
      simp only [u, v, smul_sub]; abel
    have hpar : ∀ p q : EuclideanSpace ℝ m,
        ‖a • p + c • q‖ ^ 2 = a * ‖p‖ ^ 2 + c * ‖q‖ ^ 2 - a * c * ‖p - q‖ ^ 2 := fun p q ↦ by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc,
        mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
      conv_rhs => rw [← mul_one (a * ‖p‖ ^ 2), ← mul_one (c * ‖q‖ ^ 2), ← hac]
      ring
    simp only [smul_eq_mul, hcomb, hpar u v]
    nlinarith [mul_nonneg (mul_nonneg ha hc) (sq_nonneg ‖u - v‖)]

/-- $L_Q$-Lipschitz gradient property of `quadAffineObj A Q b` for $Q \in \{(A A^\top)^{-1}, I\}$.
-/
theorem hasLipschitzGrad_quadAffineObj [DecidableEq m] [Nonempty m] {A : Matrix m n ℝ}
    (hA : A.HasFullRowRank) {Q : Matrix m m ℝ} (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ m) :
    TauCeti.HasLipschitzGrad (quadAffineLip A Q) (quadAffineObj A Q b) (quadAffineGrad A Q b) := by
  classical
  rcases hQ with rfl | rfl
  · rw [quadAffineLip_inv_mul_transpose,
      show quadAffineObj A (A * Aᵀ)⁻¹ b =
          fun w ↦ (1 / 2 : ℝ) * Metric.infDist w (affineSet A b) ^ 2
        from funext (quadAffineObj_inv_mul_transpose hA b),
      show quadAffineGrad A (A * Aᵀ)⁻¹ b = fun w ↦ w - Metric.nearestPointProj (affineSet A b) w
        from funext (quadAffineGrad_inv_mul_transpose hA b)]
    exact Optimization.hasLipschitzGrad_half_infDist_sq (nonempty_affineSet hA b)
      (isClosed_affineSet A b) (convex_affineSet A b)
  · rw [quadAffineLip_one]
    set T := A.toEuclideanLin.toContinuousLinearMap
    refine ⟨sq_nonneg ‖T‖, fun w ↦ ?_, fun x y ↦ ?_⟩
    · rw [show quadAffineObj A 1 b = fun z ↦ (1 / 2 : ℝ) * ‖T z - b‖ ^ 2 from
        funext (quadAffineObj_one A b)]
      have hlin : HasFDerivAt (fun z ↦ T z - b) T w :=
        T.hasFDerivAt.sub_const b
      have hquad : HasFDerivAt (fun u : EuclideanSpace ℝ m ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
          (innerSL ℝ (T w - b)) (T w - b) := by
        refine (((hasStrictFDerivAt_norm_sq (T w - b)).hasFDerivAt).const_mul
          (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
          innerSL_apply_apply]; ring
      refine (hquad.comp w hlin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      change ⟪T w - b, A.toEuclideanLin v⟫ = ⟪quadAffineGrad A 1 b w, v⟫
      rw [real_inner_comm _ (T w - b), inner_toEuclideanLin_eq, real_inner_comm v]
      congr 1; ext j
      simp [T, quadAffineGrad_def, toEuclideanLin_eq_toLp_mulVec]
    · set z : EuclideanSpace ℝ n := quadAffineGrad A 1 b x - quadAffineGrad A 1 b y
      have hz_eq : z = Aᵀ.toEuclideanLin (T (x - y)) := by
        rw [show z = WithLp.toLp 2 ((Aᵀ * (1 : Matrix m m ℝ) * A) *ᵥ (x.ofLp - y.ofLp)) from
          quadAffineGrad_sub A 1 b x y]
        ext j
        simp [T, toEuclideanLin_eq_toLp_mulVec, Matrix.mulVec_mulVec]
      have hsq : ‖z‖ ^ 2 ≤ (‖T‖ ^ 2 * ‖x - y‖) * ‖z‖ := calc
        ‖z‖ ^ 2 = ⟪z, Aᵀ.toEuclideanLin (T (x - y))⟫ := by
            rw [← real_inner_self_eq_norm_sq, ← hz_eq]
        _ = ⟪T z, T (x - y)⟫ := by
            rw [← inner_toEuclideanLin_eq]; rfl
        _ ≤ ‖T z‖ * ‖T (x - y)‖ := real_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖z‖) * (‖T‖ * ‖x - y‖) :=
            mul_le_mul (T.le_opNorm z) (T.le_opNorm (x - y)) (norm_nonneg _) (by positivity)
        _ = (‖T‖ ^ 2 * ‖x - y‖) * ‖z‖ := by ring
      rcases (norm_nonneg z).eq_or_lt with hz0 | hz_pos
      · rw [← hz0]; positivity
      · nlinarith

/-- Unified PDMC operator for the affine-union-convex problem. -/
def affinePdmcOp (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (S₂ : Set (EuclideanSpace ℝ n)) (lam : ℝ≥0) (w : EuclideanSpace ℝ n) :
    Set (EuclideanSpace ℝ n) :=
  (fun p ↦ (1 / (1 + (lam : ℝ))) • (w - (lam : ℝ) • quadAffineGrad A Q b w + (lam : ℝ) • p)) ''
    Metric.metricProjSet S₂ w

/-- Definitional unfolding of `affinePdmcOp`. -/
theorem affinePdmcOp_def (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (S₂ : Set (EuclideanSpace ℝ n)) (lam : ℝ≥0) (w : EuclideanSpace ℝ n) :
    affinePdmcOp A Q b S₂ lam w =
      (fun p ↦
          (1 / (1 + (lam : ℝ))) • (w - (lam : ℝ) • quadAffineGrad A Q b w + (lam : ℝ) • p)) ''
        Metric.metricProjSet S₂ w := by rfl

/-- Membership characterization of `affinePdmcOp`. -/
@[simp, grind =]
theorem mem_affinePdmcOp_iff {A : Matrix m n ℝ} {Q : Matrix m m ℝ} {b : EuclideanSpace ℝ m}
    {S₂ : Set (EuclideanSpace ℝ n)} {lam : ℝ≥0} {w wPlus : EuclideanSpace ℝ n} :
    wPlus ∈ affinePdmcOp A Q b S₂ lam w ↔
      ∃ p ∈ Metric.metricProjSet S₂ w,
        (1 / (1 + (lam : ℝ))) •
          (w - (lam : ℝ) • quadAffineGrad A Q b w + (lam : ℝ) • p) = wPlus :=
  by rfl

/-- Unified forward–backward operator for the affine-union-convex
problem. -/
def affineFbOp (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (S₂ : Set (EuclideanSpace ℝ n)) (lam : ℝ≥0) (w : EuclideanSpace ℝ n) :
    Set (EuclideanSpace ℝ n) :=
  (fun p ↦ ((lam : ℝ) / (1 + (lam : ℝ))) • p +
      (1 / (1 + (lam : ℝ))) • (w - (lam : ℝ) • quadAffineGrad A Q b w)) ''
    Metric.metricProjSet S₂ (w - (lam : ℝ) • quadAffineGrad A Q b w)

/-- Definitional unfolding of `affineFbOp`. -/
theorem affineFbOp_def (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (S₂ : Set (EuclideanSpace ℝ n)) (lam : ℝ≥0) (w : EuclideanSpace ℝ n) :
    affineFbOp A Q b S₂ lam w =
      (fun p ↦ ((lam : ℝ) / (1 + (lam : ℝ))) • p +
          (1 / (1 + (lam : ℝ))) • (w - (lam : ℝ) • quadAffineGrad A Q b w)) ''
        Metric.metricProjSet S₂ (w - (lam : ℝ) • quadAffineGrad A Q b w) := by rfl

/-- Membership characterization of `affineFbOp`. -/
@[simp, grind =]
theorem mem_affineFbOp_iff {A : Matrix m n ℝ} {Q : Matrix m m ℝ} {b : EuclideanSpace ℝ m}
    {S₂ : Set (EuclideanSpace ℝ n)} {lam : ℝ≥0} {w wPlus : EuclideanSpace ℝ n} :
    wPlus ∈ affineFbOp A Q b S₂ lam w ↔
      ∃ p ∈ Metric.metricProjSet S₂ (w - (lam : ℝ) • quadAffineGrad A Q b w),
        ((lam : ℝ) / (1 + (lam : ℝ))) • p +
          (1 / (1 + (lam : ℝ))) • (w - (lam : ℝ) • quadAffineGrad A Q b w) = wPlus := by rfl

/-- Unified projected subgradient operator for the
affine-union-convex problem. -/
def affinePsOp (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (S₂ : Set (EuclideanSpace ℝ n)) (lam : ℝ≥0) (w : EuclideanSpace ℝ n) :
    Set (EuclideanSpace ℝ n) :=
  Metric.metricProjSet S₂ (w - (lam : ℝ) • quadAffineGrad A Q b w)

/-- Definitional unfolding of `affinePsOp`. -/
theorem affinePsOp_def (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    (S₂ : Set (EuclideanSpace ℝ n)) (lam : ℝ≥0) (w : EuclideanSpace ℝ n) :
    affinePsOp A Q b S₂ lam w =
      Metric.metricProjSet S₂ (w - (lam : ℝ) • quadAffineGrad A Q b w) := by rfl

/-- Membership characterization of `affinePsOp`. -/
@[simp, grind =]
theorem mem_affinePsOp_iff {A : Matrix m n ℝ} {Q : Matrix m m ℝ} {b : EuclideanSpace ℝ m}
    {S₂ : Set (EuclideanSpace ℝ n)} {lam : ℝ≥0} {w wPlus : EuclideanSpace ℝ n} :
    wPlus ∈ affinePsOp A Q b S₂ lam w ↔
      wPlus ∈ Metric.metricProjSet S₂ (w - (lam : ℝ) • quadAffineGrad A Q b w) := by rfl

/-- Coincidence with $T_{\mathrm{MAveP}}^{\lambda}$ at $Q = (A A^\top)^{-1}$. -/
theorem affinePdmcOp_inv_mul_transpose [DecidableEq m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    (b : EuclideanSpace ℝ m) (S₂ : Set (EuclideanSpace ℝ n)) (lam : ℝ≥0)
    (w : EuclideanSpace ℝ n) :
    affinePdmcOp A (A * Aᵀ)⁻¹ b S₂ lam w =
      (fun p ↦ ((1 - (lam : ℝ)) / (1 + (lam : ℝ))) • w +
          ((lam : ℝ) / (1 + (lam : ℝ))) • (Metric.nearestPointProj (affineSet A b) w + p)) ''
        Metric.metricProjSet S₂ w := by
  rw [affinePdmcOp_def]
  refine Set.image_congr fun p _ ↦ ?_
  rw [quadAffineGrad_inv_mul_transpose hA b w]
  simp only [div_eq_mul_inv, one_mul]
  rw [mul_comm (1 - (lam : ℝ)), mul_comm (lam : ℝ), mul_smul, mul_smul]
  simp only [smul_add, smul_sub, sub_smul, one_smul]
  abel

/-- Coincidence with $T_{\mathrm{MARP}}^{\lambda}$ at $Q = (A A^\top)^{-1}$. -/
theorem affineFbOp_inv_mul_transpose [DecidableEq m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    (b : EuclideanSpace ℝ m) (S₂ : Set (EuclideanSpace ℝ n)) (lam : ℝ≥0)
    (w : EuclideanSpace ℝ n) :
    affineFbOp A (A * Aᵀ)⁻¹ b S₂ lam w =
      (fun p ↦ ((lam : ℝ) / (1 + (lam : ℝ))) • p +
          (1 / (1 + (lam : ℝ))) •
            ((1 - (lam : ℝ)) • w + (lam : ℝ) • Metric.nearestPointProj (affineSet A b) w)) ''
        Metric.metricProjSet S₂
          ((1 - (lam : ℝ)) • w + (lam : ℝ) • Metric.nearestPointProj (affineSet A b) w) := by
  have hstep : w - (lam : ℝ) • quadAffineGrad A (A * Aᵀ)⁻¹ b w =
      (1 - (lam : ℝ)) • w + (lam : ℝ) • Metric.nearestPointProj (affineSet A b) w := by
    rw [quadAffineGrad_inv_mul_transpose hA b w, smul_sub, sub_smul, one_smul]; abel
  rw [affineFbOp_def, hstep]

/-- Coincidence with $T_{\mathrm{MAP}}^{\lambda}$ at $Q = (A A^\top)^{-1}$. -/
theorem affinePsOp_inv_mul_transpose [DecidableEq m] {A : Matrix m n ℝ} (hA : A.HasFullRowRank)
    (b : EuclideanSpace ℝ m) (S₂ : Set (EuclideanSpace ℝ n)) (lam : ℝ≥0)
    (w : EuclideanSpace ℝ n) :
    affinePsOp A (A * Aᵀ)⁻¹ b S₂ lam w =
      Metric.metricProjSet S₂
        ((1 - (lam : ℝ)) • w + (lam : ℝ) • Metric.nearestPointProj (affineSet A b) w) := by
  have hstep : w - (lam : ℝ) • quadAffineGrad A (A * Aᵀ)⁻¹ b w =
      (1 - (lam : ℝ)) • w + (lam : ℝ) • Metric.nearestPointProj (affineSet A b) w := by
    rw [quadAffineGrad_inv_mul_transpose hA b w, smul_sub, sub_smul, one_smul]; abel
  rw [affinePsOp_def, hstep]

end UnifiedQuadratic

/-! ### 3. Operator Bridges to `pdmcOp`, `fbOp`, `psOp` and Section 6 Convergence -/

section AffineOperatorBridges

variable {m n ιJ : Type*} [Fintype m] [Fintype n] [Finite ιJ] [Nonempty ιJ]

private lemma infDist_iUnion_eq_iInf {E : Type*} [PseudoMetricSpace E] {R : ιJ → Set E}
    (hne : ∀ j, (R j).Nonempty) (x : E) :
    Metric.infDist x (⋃ j, R j) = ⨅ j, Metric.infDist x (R j) := by
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun j ↦ Metric.infDist_le_infDist_of_subset (Set.subset_iUnion R j) (hne j)
  · obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j ↦ Metric.infDist x (R j))
    rw [← hj₀]
    refine (Metric.le_infDist ⟨(hne j₀).some, Set.mem_iUnion.mpr ⟨j₀, (hne j₀).some_mem⟩⟩).mpr ?_
    intro q hq; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    exact (hj₀ ▸ ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j).trans
      (Metric.infDist_le_dist_of_mem hj)

private lemma infDist_sq_iUnion_eq_iInf {E : Type*} [PseudoMetricSpace E] {R : ιJ → Set E}
    (hne : ∀ j, (R j).Nonempty) (x : E) :
    Metric.infDist x (⋃ j, R j) ^ 2 = ⨅ j, Metric.infDist x (R j) ^ 2 := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j ↦ Metric.infDist x (R j))
  rw [infDist_iUnion_eq_iInf hne x, ← hj₀]
  refine le_antisymm (le_ciInf fun j ↦ pow_le_pow_left₀ Metric.infDist_nonneg
      (hj₀ ▸ ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j) 2)
    (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j₀)

private lemma iInf_half_infDist_sq_ereal {E : Type*} [PseudoMetricSpace E] {R : ιJ → Set E}
    (hne : ∀ j, (R j).Nonempty) (x : E) :
    (⨅ j, (((1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2 : ℝ) : EReal)) =
      (((1 / 2 : ℝ) * Metric.infDist x (⋃ j, R j) ^ 2 : ℝ) : EReal) := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j ↦ Metric.infDist x (R j) ^ 2)
  rw [infDist_sq_iUnion_eq_iInf hne x, ← hj₀]
  refine le_antisymm (iInf_le (fun j ↦ (((1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2 : ℝ) : EReal)) j₀)
    (le_iInf fun j ↦ EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left
      (hj₀ ▸ ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j) (by norm_num)))

private lemma activeMaxGrad_dist_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {R : ιJ → Set H}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j)) (w : H) :
    activeMaxGrad (fun j x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2)
      (fun j ↦ Metric.nearestPointProj (R j)) w = Metric.metricProjSet (⋃ j, R j) w := by
  have hne : ∀ j, (R j).Nonempty := fun j ↦ (hR j).1
  have hunp : ∀ j, w ∈ Metric.unpSet (R j) := fun j ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (hR j).1 (hR j).2.1 (hR j).2.2]
    exact Set.mem_univ w
  have hsup : (⨆ j, ((1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2)) =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist w (⋃ j, R j) ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j ↦ Metric.infDist w (R j) ^ 2)
    rw [infDist_sq_iUnion_eq_iInf hne w, ← hj₀]
    refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
    · linarith [hj₀ ▸ ciInf_le (Set.Finite.bddBelow (Set.finite_range fun k ↦
        Metric.infDist w (R k) ^ 2)) j]
    · exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k ↦
        (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist w (R k) ^ 2)) j₀
  ext p
  rw [mem_activeMaxGrad_iff, Metric.mem_metricProjSet_iff_dist_eq_infDist]
  constructor
  · rintro ⟨j, hj_act, rfl⟩
    rw [mem_activeMaxLocus_iff, hsup] at hj_act
    have hdj : Metric.infDist w (R j) = Metric.infDist w (⋃ k, R k) :=
      (sq_eq_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).mp (by linarith)
    exact ⟨Set.mem_iUnion.mpr ⟨j, Metric.nearestPointProj_mem_of_mem_unpSet (hunp j)⟩,
      (Metric.dist_nearestPointProj_of_mem_unpSet (hunp j)).trans hdj⟩
  · rintro ⟨hp_mem, hp_dist⟩
    obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hp_mem
    have hdj : Metric.infDist w (R j) = Metric.infDist w (⋃ k, R k) :=
      le_antisymm (hp_dist ▸ Metric.infDist_le_dist_of_mem hpj)
        (Metric.infDist_le_infDist_of_subset (Set.subset_iUnion R j) (hne j))
    refine ⟨j, ?_, ?_⟩
    · rw [mem_activeMaxLocus_iff, hsup, hdj]
    · exact Metric.eq_nearestPointProj_of_mem_unpSet (hunp j)
        (Metric.mem_metricProjSet_iff_dist_eq_infDist.mpr ⟨hpj, hp_dist.trans hdj.symm⟩)

private lemma moreauYosidaResolvent_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {lam : ℝ≥0} (hlam : 0 < lam) (z : H) :
    TauCeti.moreauYosidaResolvent (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) lam z =
      {(1 / (1 + (lam : ℝ))) • z} := by
  have heq : (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) =
      fun x ↦ (((1 / 2 : ℝ) * Metric.infDist x ({0} : Set H) ^ 2 : ℝ) : EReal) := by
    ext x; simp
  rw [heq, Optimization.moreauYosidaResolvent_half_infDist_sq_eq_image_metricProjSet
    (fun x ↦ ⟨0, by simp⟩) hlam z, Metric.metricProjSet_singleton, Set.image_singleton,
    smul_zero, zero_add]

/-- Bridge identifying `affinePdmcOp` with `pdmcOp` for any finite union of nonempty closed convex
sets `R j` and `0 < lam`. -/
theorem affinePdmcOp_eq_pdmcOp (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    {R : ιJ → Set (EuclideanSpace ℝ n)}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j))
    {lam : ℝ≥0} (hlam : 0 < lam) (w : EuclideanSpace ℝ n) :
    affinePdmcOp A Q b (⋃ j, R j) lam w =
      pdmcOp (fun _ : Fin 1 ↦ quadAffineObj A Q b) (fun _ : Fin 1 ↦ quadAffineGrad A Q b)
        (fun _ : Fin 1 ↦ fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
        (fun j x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2)
        (fun j ↦ Metric.nearestPointProj (R j)) lam w := by
  ext wPlus
  rw [mem_affinePdmcOp_iff, mem_pdmcOp_iff, activeMaxGrad_dist_decomp hR w]
  have hmin : activeMinGrad (fun _ : Fin 1 ↦ quadAffineObj A Q b)
      (fun _ : Fin 1 ↦ quadAffineGrad A Q b) w = {quadAffineGrad A Q b w} := by
    ext y; simp [mem_activeMinGrad_iff, mem_activeMinLocus_iff]
  rw [hmin]
  simp only [Set.mem_singleton_iff, exists_eq_left, ciInf_const,
    moreauYosidaResolvent_half_norm_sq hlam, Set.mem_singleton_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- Bridge identifying `affineFbOp` with `fbOp` for any finite union of nonempty closed convex
sets `R j` and `0 < lam`. -/
theorem affineFbOp_eq_fbOp (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    {R : ιJ → Set (EuclideanSpace ℝ n)}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j))
    {lam : ℝ≥0} (hlam : 0 < lam) (w : EuclideanSpace ℝ n) :
    affineFbOp A Q b (⋃ j, R j) lam w =
      fbOp (fun _ : Fin 1 ↦ quadAffineObj A Q b) (fun _ : Fin 1 ↦ quadAffineGrad A Q b)
        (fun j x ↦ (((1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2 : ℝ) : EReal)) lam w := by
  have hmin : activeMinGrad (fun _ : Fin 1 ↦ quadAffineObj A Q b)
      (fun _ : Fin 1 ↦ quadAffineGrad A Q b) w = {quadAffineGrad A Q b w} := by
    ext y; simp [mem_activeMinGrad_iff, mem_activeMinLocus_iff]
  ext wPlus
  rw [mem_affineFbOp_iff, mem_fbOp_iff, hmin]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rw [show (fun x ↦ ⨅ j, (((1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2 : ℝ) : EReal)) =
      fun x ↦ (((1 / 2 : ℝ) * Metric.infDist x (⋃ j, R j) ^ 2 : ℝ) : EReal) from
    funext (iInf_half_infDist_sq_ereal fun j ↦ (hR j).1),
    Optimization.moreauYosidaResolvent_half_infDist_sq_eq_image_metricProjSet
      (Optimization.nonempty_metricProjSet_iUnion_of_isClosed_convex hR) hlam]
  rfl

omit [Finite ιJ] in
/-- Bridge identifying `affinePsOp` with `psOp` for any finite union of nonempty closed convex
sets `R j` and `0 < lam`. -/
theorem affinePsOp_eq_psOp (A : Matrix m n ℝ) (Q : Matrix m m ℝ) (b : EuclideanSpace ℝ m)
    {R : ιJ → Set (EuclideanSpace ℝ n)}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j))
    {lam : ℝ≥0} (hlam : 0 < lam) (w : EuclideanSpace ℝ n) :
    affinePsOp A Q b (⋃ j, R j) lam w =
      psOp (fun _ : Fin 1 ↦ quadAffineObj A Q b) (fun _ : Fin 1 ↦ quadAffineGrad A Q b)
        R lam w := by
  have hne : (⋃ j, R j).Nonempty :=
    let j₀ := Classical.arbitrary ιJ
    ⟨(hR j₀).1.some, Set.mem_iUnion.mpr ⟨j₀, (hR j₀).1.some_mem⟩⟩
  have hmin : activeMinGrad (fun _ : Fin 1 ↦ quadAffineObj A Q b)
      (fun _ : Fin 1 ↦ quadAffineGrad A Q b) w = {quadAffineGrad A Q b w} := by
    ext y; simp [mem_activeMinGrad_iff, mem_activeMinLocus_iff]
  rw [psOp_eq_metricProjSet hne hlam, hmin, Set.biUnion_singleton, affinePsOp_def]

private lemma exists_mapClusterPt_of_isBounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {w : ℕ → E} (hbdd : Bornology.IsBounded (Set.range w)) :
    ∃ wStar, MapClusterPt wStar atTop w :=
  let ⟨wStar, _, hcl⟩ := hbdd.isCompact_closure.exists_mapClusterPt
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr
      (Filter.Eventually.of_forall fun k ↦ subset_closure ⟨k, rfl⟩)))
  ⟨wStar, hcl⟩

private lemma tendsto_coe_ereal_top_of_atTop {E : Type*} [TopologicalSpace E] {φ : E → ℝ}
    (hφ : Tendsto φ (cocompact E) atTop) :
    Tendsto (fun w ↦ (φ w : EReal)) (cocompact E) (𝓝 ⊤) :=
  EReal.tendsto_nhds_top_iff_real.mpr fun M ↦
    (hφ.eventually (eventually_gt_atTop M)).mono fun _ h ↦ EReal.coe_lt_coe_iff.mpr h

/-- **General Section 6 PDMC convergence under piecewise coercivity** (Section 6 Remark): for any
finite union `⋃ j, R j` of nonempty closed convex sets, $Q \in \{(A A^\top)^{-1}, I\}$, and
`0 < lam ≤ L_Q⁻¹`, every `affinePdmcOp` orbit is bounded, has a fixed-point accumulation point,
and converges fully whenever `affinePdmcOp` is single-valued at a cluster point. -/
theorem affineUcs_global_pdmc_of_coercive [DecidableEq m] [Nonempty m]
    {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m)
    {R : ιJ → Set (EuclideanSpace ℝ n)}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j))
    (hcoerc : ∀ j,
      Tendsto (fun w ↦ quadAffineObj A Q b w + (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2)
        (cocompact (EuclideanSpace ℝ n)) atTop)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ (quadAffineLip A Q)⁻¹)
    {w : ℕ → EuclideanSpace ℝ n}
    (hw : SetValuedMap.IsFixedPtSeq (affinePdmcOp A Q b (⋃ j, R j) lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (affinePdmcOp A Q b (⋃ j, R j) lam)) ∧
      (∃ wStar, MapClusterPt wStar atTop w ∧
        wStar ∈ SetValuedMap.fixedPoints (affinePdmcOp A Q b (⋃ j, R j) lam)) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        (affinePdmcOp A Q b (⋃ j, R j) lam wStar).Subsingleton →
        Tendsto w atTop (𝓝 wStar)) := by
  let fᵢ : Fin 1 → EuclideanSpace ℝ n → ℝ := fun _ ↦ quadAffineObj A Q b
  let gradfᵢ : Fin 1 → EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun _ ↦ quadAffineGrad A Q b
  let Lᵢ : Fin 1 → ℝ := fun _ ↦ quadAffineLip A Q
  let gⱼ : Fin 1 → EuclideanSpace ℝ n → EReal :=
    fun _ x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  let hₘ : ιJ → EuclideanSpace ℝ n → ℝ :=
    fun j x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2
  let gradhₘ : ιJ → EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    fun j ↦ Metric.nearestPointProj (R j)
  have hop : affinePdmcOp A Q b (⋃ j, R j) lam = pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam :=
    funext (affinePdmcOp_eq_pdmcOp A Q b hR hlam_pos)
  have hgrad_h : ∀ j, TauCeti.HasLipschitzGrad 1 (hₘ j) (gradhₘ j) := fun j ↦
    Optimization.hasLipschitzGrad_half_norm_sq_sub_half_infDist_sq (hR j).1 (hR j).2.1 (hR j).2.2
  have hassump : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ 1 hₘ gradhₘ := by
    refine isMinConvexAssump_iff.mpr ⟨fun _ ↦ ⟨quadAffineLip_pos hA hQ,
      hasLipschitzGrad_quadAffineObj hA hQ b⟩, fun _ ↦ ⟨?_, ?_, ?_⟩, fun j ↦ ?_, fun _ _ j ↦ ?_⟩
    · convert isClosed_univ using 1
      ext x; simp only [gⱼ, Set.mem_ofPred_eq, Set.mem_univ, ne_eq, EReal.coe_ne_top,
        not_false_eq_true]
    · refine isRhoConvex_iff.mpr ⟨TauCeti.isProper_coe _, fun p hp q hq a c ha hc _hac ↦ ?_⟩
      simp only [gⱼ, Set.mem_ofPred_eq, ← EReal.coe_sub, one_div, sub_self, EReal.coe_zero,
        EReal.coe_nonneg, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
      nlinarith
    · exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ n ↦
          (1 / 2 : ℝ) * ‖x‖ ^ 2).continuousOn).congr fun x _ ↦ by
        simp only [gⱼ, EReal.toReal_coe]
    · exact ⟨Optimization.convexOn_half_norm_sq_sub_half_infDist_sq
          (hR j).1 (hR j).2.1 (hR j).2.2,
        (hgrad_h j).hasFDerivAt, (hgrad_h j).continuous_grad⟩
    · have hfn : (fun x ↦ (((fᵢ 0 x - hₘ j x : ℝ) : EReal) + gⱼ 0 x)) =
          fun x ↦
            ((quadAffineObj A Q b x + (1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2 : ℝ) : EReal) := by
        ext x; simp only [fᵢ, hₘ, gⱼ, ← EReal.coe_add]; congr 1; ring
      rw [hfn]; exact tendsto_coe_ereal_top_of_atTop (hcoerc j)
  have hconv : Convex ℝ {p : EuclideanSpace ℝ n × ℝ | (⨅ k, gⱼ k p.1) ≤ (p.2 : EReal)} := by
    have hepi : {p : EuclideanSpace ℝ n × ℝ | (⨅ k, gⱼ k p.1) ≤ (p.2 : EReal)} =
        {p : EuclideanSpace ℝ n × ℝ | (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ≤ p.2} := by
      ext ⟨x, t⟩; simp only [gⱼ, ciInf_const, Set.mem_ofPred_eq, EReal.coe_le_coe_iff]
    rw [hepi]
    have hcv := Optimization.convexOn_half_infDist_sq (H := EuclideanSpace ℝ n)
      (R := {0}) ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0)
    intro p hp q hq a c ha hc hac
    have h1 := hcv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hc hac
    simp only [Metric.infDist_singleton, dist_zero_right, smul_eq_mul] at h1
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    nlinarith
  have hL_pos := quadAffineLip_pos hA hQ
  have hlamL : (lam : ℝ) * quadAffineLip A Q ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hlam_le hL_pos.le
    rw [inv_mul_cancel₀ hL_pos.ne'] at h1; linarith
  have hf_nonexp : ∀ i : Fin 1, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x) := fun _ ↦
    lipschitzWith_one_gradStep_of_convexOn (convexOn_quadAffineObj hA hQ b)
      (hasLipschitzGrad_quadAffineObj hA hQ b) lam.coe_nonneg hlamL
  have hh_nonexp : ∀ j, LipschitzWith 1 (gradhₘ j) := fun j ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using (hgrad_h j).lipschitz x y
  rw [hop] at hw ⊢
  have hsub := bounded_and_cluster_mem_fixedPoints_of_pdmcOp_of_convex
    hassump.toBaseAssump hassump.isMinRhoConvex.isProper
    hassump.isMinRhoConvex.lowerSemicontinuous hconv hlam_pos (by simpa [Lᵢ] using hlam_le) hw
  obtain ⟨wStar, hwStar⟩ := exists_mapClusterPt_of_isBounded hsub.1
  refine ⟨hsub.1, hsub.2, ⟨wStar, hwStar, hsub.2 wStar hwStar⟩, fun z hz hsingle ↦ ?_⟩
  exact (tendsto_of_pdmcOp_of_convex_g_le hassump hconv hlam_pos (by simpa [Lᵢ] using hlam_le)
    hf_nonexp hw hz hsingle (Or.inl ⟨hh_nonexp, le_rfl⟩)).1

/-- **General Section 6 FB convergence under piecewise coercivity** (Section 6 Remark): for any
finite union `⋃ j, R j` of nonempty closed convex sets, $Q \in \{(A A^\top)^{-1}, I\}$, and
`0 < lam < L_Q⁻¹`, every `affineFbOp` orbit is bounded, has a fixed-point accumulation point, and
converges fully whenever `affineFbOp` is single-valued at a cluster point. -/
theorem affineUcs_global_fb_of_coercive [DecidableEq m] [Nonempty m]
    {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m)
    {R : ιJ → Set (EuclideanSpace ℝ n)}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j))
    (hcoerc : ∀ j,
      Tendsto (fun w ↦ quadAffineObj A Q b w + (1 / 2 : ℝ) * Metric.infDist w (R j) ^ 2)
        (cocompact (EuclideanSpace ℝ n)) atTop)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < (quadAffineLip A Q)⁻¹)
    {w : ℕ → EuclideanSpace ℝ n}
    (hw : SetValuedMap.IsFixedPtSeq (affineFbOp A Q b (⋃ j, R j) lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (affineFbOp A Q b (⋃ j, R j) lam)) ∧
      (∃ wStar, MapClusterPt wStar atTop w ∧
        wStar ∈ SetValuedMap.fixedPoints (affineFbOp A Q b (⋃ j, R j) lam)) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        (affineFbOp A Q b (⋃ j, R j) lam wStar).Subsingleton →
        Tendsto w atTop (𝓝 wStar)) := by
  let fᵢ : Fin 1 → EuclideanSpace ℝ n → ℝ := fun _ ↦ quadAffineObj A Q b
  let gradfᵢ : Fin 1 → EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun _ ↦ quadAffineGrad A Q b
  let Lᵢ : Fin 1 → ℝ := fun _ ↦ quadAffineLip A Q
  let gⱼ : ιJ → EuclideanSpace ℝ n → EReal :=
    fun j x ↦ (((1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2 : ℝ) : EReal)
  have hop : affineFbOp A Q b (⋃ j, R j) lam = pdmcOp fᵢ gradfᵢ gⱼ 0 0 lam :=
    funext fun x ↦ (affineFbOp_eq_fbOp A Q b hR hlam_pos x).trans (fbOp_def fᵢ gradfᵢ gⱼ lam x)
  have hassump : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ 0
      (0 : Fin 1 → EuclideanSpace ℝ n → ℝ)
      (0 : Fin 1 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) := by
    refine isMinConvexAssump_iff.mpr ⟨fun _ ↦ ⟨quadAffineLip_pos hA hQ,
      hasLipschitzGrad_quadAffineObj hA hQ b⟩, fun j ↦ ⟨?_, ?_, ?_⟩, fun _ ↦ ?_, fun i j k ↦ ?_⟩
    · convert isClosed_univ using 1
      ext x; simp only [gⱼ, Set.mem_ofPred_eq, Set.mem_univ, ne_eq, EReal.coe_ne_top,
        not_false_eq_true]
    · refine isRhoConvex_zero_iff_convex_epigraph.mpr ⟨TauCeti.isProper_coe _, ?_⟩
      have hcv := Optimization.convexOn_half_infDist_sq (hR j).1 (hR j).2.1 (hR j).2.2
      intro p hp q hq a c ha hc hac
      have h1 := hcv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hc hac
      simp only [gⱼ, Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq h1 ⊢
      nlinarith
    · exact (((Optimization.hasLipschitzGrad_half_infDist_sq (hR j).1 (hR j).2.1
        (hR j).2.2).continuous).continuousOn).congr fun x _ ↦ by
          simp only [gⱼ, EReal.toReal_coe]
    · refine ⟨convexOn_const 0 convex_univ, fun x ↦ ?_, continuous_const⟩
      change HasFDerivAt (fun _ : EuclideanSpace ℝ n ↦ (0 : ℝ)) (innerSL ℝ 0) x
      simpa using hasFDerivAt_const (0 : ℝ) x
    · have hfn :
          (fun x ↦ (((fᵢ i x - (0 : Fin 1 → EuclideanSpace ℝ n → ℝ) k x : ℝ) : EReal) + gⱼ j x)) =
          fun x ↦
            ((quadAffineObj A Q b x + (1 / 2 : ℝ) * Metric.infDist x (R j) ^ 2 : ℝ) : EReal) := by
        ext x; simp only [fᵢ, gⱼ, Pi.zero_apply, sub_zero, ← EReal.coe_add]
      rw [hfn]; exact tendsto_coe_ereal_top_of_atTop (hcoerc j)
  have hL_pos := quadAffineLip_pos hA hQ
  have hlamL : (lam : ℝ) * quadAffineLip A Q ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hlam_lt.le hL_pos.le
    rw [inv_mul_cancel₀ hL_pos.ne'] at h1; linarith
  have hf_nonexp : ∀ i : Fin 1, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x) := fun _ ↦
    lipschitzWith_one_gradStep_of_convexOn (convexOn_quadAffineObj hA hQ b)
      (hasLipschitzGrad_quadAffineObj hA hQ b) lam.coe_nonneg hlamL
  rw [hop] at hw ⊢
  have hlam_min :
      ((lam : ℝ) : EReal) < min (rhoStepThreshold 0) (((pdmcLipMax Lᵢ)⁻¹ : ℝ) : EReal) := by
    rw [rhoStepThreshold_of_nonneg le_rfl, min_eq_right le_top, EReal.coe_lt_coe_iff]
    simpa [Lᵢ] using hlam_lt
  have hsub := bounded_and_cluster_mem_fixedPoints_of_pdmcOp hassump hlam_pos hlam_min hw
  obtain ⟨wStar, hwStar⟩ := exists_mapClusterPt_of_isBounded hsub.1
  refine ⟨hsub.1, hsub.2, ⟨wStar, hwStar, hsub.2 wStar hwStar⟩, fun z hz hsingle ↦ ?_⟩
  exact (tendsto_of_pdmcOp_of_h_eq_zero hassump hlam_pos (by simpa [Lᵢ] using hlam_lt) hf_nonexp
    (fun _ ↦ by simp) le_rfl hw hz hsingle).1

/-- **General Section 6 PS convergence with local $Q$-linear rate** under piecewise coercivity and
piecewise gradient-step contraction on each convex component $R_j$. -/
theorem affineUcs_global_ps_of_coercive [DecidableEq m] [Nonempty m]
    {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m)
    {R : ιJ → Set (EuclideanSpace ℝ n)}
    (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j))
    (hcoerc : ∀ j, Tendsto (fun w ↦ (quadAffineObj A Q b w : EReal) +
      VariationalAnalysis.charIndicator (R j) w) (cocompact (EuclideanSpace ℝ n)) (𝓝 ⊤))
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < (quadAffineLip A Q)⁻¹)
    (hκ : ∀ j, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
      LipschitzOnWith (Real.toNNReal κ) (fun x ↦ x - (lam : ℝ) • quadAffineGrad A Q b x) (R j))
    {w : ℕ → EuclideanSpace ℝ n}
    (hw : SetValuedMap.IsFixedPtSeq (affinePsOp A Q b (⋃ j, R j) lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (affinePsOp A Q b (⋃ j, R j) lam)) ∧
      (∃ wStar, MapClusterPt wStar atTop w ∧
        wStar ∈ SetValuedMap.fixedPoints (affinePsOp A Q b (⋃ j, R j) lam)) ∧
      (∀ wStar, MapClusterPt wStar atTop w →
        (affinePsOp A Q b (⋃ j, R j) lam wStar).Subsingleton →
        Tendsto w atTop (𝓝 wStar) ∧
          ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
            ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  let fᵢ : Fin 1 → EuclideanSpace ℝ n → ℝ := fun _ ↦ quadAffineObj A Q b
  let gradfᵢ : Fin 1 → EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun _ ↦ quadAffineGrad A Q b
  let Lᵢ : Fin 1 → ℝ := fun _ ↦ quadAffineLip A Q
  have hop_ps : affinePsOp A Q b (⋃ j, R j) lam = psOp fᵢ gradfᵢ R lam :=
    funext (affinePsOp_eq_psOp A Q b hR hlam_pos)
  have hop_pdmc : psOp fᵢ gradfᵢ R lam =
      pdmcOp fᵢ gradfᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) 0 0 lam :=
    funext fun x ↦ (psOp_def fᵢ gradfᵢ R lam x).trans (fbOp_def fᵢ gradfᵢ _ lam x)
  have hassump := isMinConvexAssump_charIndicator (fᵢ := fᵢ) (gradfᵢ := gradfᵢ) (Lᵢ := Lᵢ)
    (fun _ ↦ ⟨quadAffineLip_pos hA hQ, hasLipschitzGrad_quadAffineObj hA hQ b⟩) hR
    (fun _ j ↦ hcoerc j)
  have hL_pos := quadAffineLip_pos hA hQ
  have hlamL : (lam : ℝ) * quadAffineLip A Q ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hlam_lt.le hL_pos.le
    rw [inv_mul_cancel₀ hL_pos.ne'] at h1; linarith
  have hf_nonexp : ∀ i : Fin 1, LipschitzWith 1 (fun x ↦ x - (lam : ℝ) • gradfᵢ i x) := fun _ ↦
    lipschitzWith_one_gradStep_of_convexOn (convexOn_quadAffineObj hA hQ b)
      (hasLipschitzGrad_quadAffineObj hA hQ b) lam.coe_nonneg hlamL
  rw [hop_ps] at hw ⊢
  have hlam_min :
      ((lam : ℝ) : EReal) < min (rhoStepThreshold 0) (((pdmcLipMax Lᵢ)⁻¹ : ℝ) : EReal) := by
    rw [rhoStepThreshold_of_nonneg le_rfl, min_eq_right le_top, EReal.coe_lt_coe_iff]
    simpa [Lᵢ] using hlam_lt
  have hsub := bounded_and_cluster_mem_fixedPoints_of_pdmcOp hassump hlam_pos hlam_min
    (hop_pdmc ▸ hw)
  rw [← hop_pdmc] at hsub
  obtain ⟨wStar, hwStar⟩ := exists_mapClusterPt_of_isBounded hsub.1
  refine ⟨hsub.1, hsub.2, ⟨wStar, hwStar, hsub.2 wStar hwStar⟩, fun z hz hsingle ↦ ?_⟩
  exact tendsto_qLinear_of_psOp hassump hlam_pos (by simpa [Lᵢ] using hlam_lt) hf_nonexp
    (fun _ j ↦ hκ j) hw hz hsingle

end AffineOperatorBridges

end Papers.arxiv_2202_10052

end
